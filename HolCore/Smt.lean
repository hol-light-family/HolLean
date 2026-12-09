/- File: Smt.lean
A simple SMT-style prover as a derived rule (`smt.ml`).
Lean4 translation by Chris Walton 2026

The OCaml file is translated in order.  Its settings and the tables that
later files extend (smt_theories, smt_interpreted, smt_commutative,
smt_values, the simplification net, smt_lemmas, ...) are `IO.Ref`s here,
initialised as smt.ml initialises them; the load-time actions of smt.ml (its
proofs, extend_smt_convs, extend_smt_rewrites, the "functions" solver and
the first lemmas) are run by SessionCore.Smt.  The theorems and conversions
the rules close over are kept in the reference `smtThms`, so that the rules
need only `B` from their caller.

The prover state's mutable record becomes a structure of `IO.Ref`s.  Three
of OCaml's hash tables are folded over, so the order of their bindings
matters (st.leaves, st.bytype and st.binders): they are `OTbl`s, a copy of
OCaml's Hashtbl (buckets, `Hashtbl.hash`, resizing) that iterates as OCaml
does.  The other tables are only looked up and are Std.HashMaps.

OCaml's `Failure msg` is `throw msg`; `Not_found` is the error
`Sat.notFound`, which the translations of `with Failure _` let through.
-/

import HolCore.Sat

open HolCore.Kernel HolCore.Basics HolCore.Lib HolCore.Bool HolCore.Equal
     HolCore.Drule HolCore.Tactics HolCore.Simp HolCore.Sat

namespace HolCore.Smt

/-- OCaml's `compare` on lists: lexicographic, a prefix first. -/
def listCompare {α : Type} [Ord α] : List α → List α → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: as, b :: bs => match compare a b with
    | .eq => listCompare as bs
    | r => r

instance (priority := low) {α : Type} [Ord α] : Ord (List α) := ⟨listCompare⟩

/-- OCaml's `compare` on pairs: lexicographic. -/
instance (priority := low) {α β : Type} [Ord α] [Ord β] : Ord (α × β) := lexOrd

/- ------------------------------------------------------------------------- -/
/- OCaml's Hashtbl, for the tables whose iteration order matters.            -/
/- ------------------------------------------------------------------------- -/

/-- A hash table laid out as OCaml's `Hashtbl.t` (stdlib hashtbl.ml): an
    array of buckets, a new binding put at the front of its bucket, the
    array doubled (keeping the order within buckets) when there are more
    than twice as many bindings as buckets, and `fold` going through the
    buckets in index order and each bucket from the front.  `hash` is
    OCaml's `Hashtbl.hash`. -/
structure OTbl (κ α : Type) where
  hash : κ → UInt64
  data : Array (List (κ × α))
  size : Nat

namespace OTbl

/-- `Hashtbl.create n`: the size is the least power of 2 at least 16 and n. -/
def create {κ α : Type} (hash : κ → UInt64) (n : Nat) : OTbl κ α :=
  let rec p2 (x : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => x
    | f + 1 => if x >= n then x else p2 (2 * x) f
  { hash, data := Array.replicate (p2 16 64) [], size := 0 }

@[inline] def index {κ α : Type} (t : OTbl κ α) (k : κ) : Nat :=
  (t.hash k).toNat &&& (t.data.size - 1)

/-- `Hashtbl.resize` (insert_all_buckets keeps the order within buckets). -/
def resize {κ α : Type} (t : OTbl κ α) : OTbl κ α := Id.run do
  let nsize := 2 * t.data.size
  let mut nd : Array (List (κ × α)) := Array.replicate nsize []
  for b in t.data do
    for c in b do
      let i := (t.hash c.1).toNat &&& (nsize - 1)
      nd := nd.modify i (c :: ·)
  return { t with data := nd.map List.reverse }

/-- `Hashtbl.add`. -/
def add {κ α : Type} (t : OTbl κ α) (k : κ) (v : α) : OTbl κ α :=
  let i := t.index k
  let t := { t with data := t.data.modify i ((k, v) :: ·), size := t.size + 1 }
  if t.size > 2 * t.data.size then t.resize else t

/-- `Hashtbl.find` (the newest binding), as an option. -/
def find? {κ α : Type} [BEq κ] (t : OTbl κ α) (k : κ) : Option α :=
  (t.data[t.index k]!.find? (fun c => c.1 == k)).map (·.2)

/-- `Hashtbl.fold f t init`. -/
def fold {κ α β : Type} (t : OTbl κ α) (f : κ → α → β → β) (init : β) : β := Id.run do
  let mut acc := init
  for b in t.data do
    for c in b do
      acc := f c.1 c.2 acc
  return acc

/-- `Hashtbl.fold` with an effectful function. -/
def foldM {κ α β : Type} (t : OTbl κ α) (f : κ → α → β → M β) (init : β) : M β := do
  let mut acc := init
  for b in t.data do
    for c in b do
      acc ← f c.1 c.2 acc
  return acc

end OTbl

/- ========================================================================= -/
/- A simple SMT-style prover as a derived rule: a SAT solver combined with   -/
/- solvers for theories and with instantiation of quantified formulas.       -/
/-                                                                           -/
/-      SMT : thm list -> term -> thm                                        -/
/-      GEN_SMT : int -> thm list -> term -> thm                             -/
/-      SMT_TAC, ASM_SMT_TAC : thm list -> tactic                            -/
/-                                                                           -/
/- These are used like MESON, MESON_TAC and ASM_MESON_TAC, but are meant for -/
/- goals that combine propositional structure with equality and arbitrary    -/
/- functions, linear arithmetic over the natural numbers, integers and       -/
/- reals, the constructors of recursive types, and some simple reasoning     -/
/- with quantifiers. It is all done here in OCaml with no external tools,    -/
/- and the results are derived by primitive inference in the usual way, so   -/
/- nothing below needs to be trusted.                                        -/
/-                                                                           -/
/- The method is the usual "lazy" one. The negation of the goal is asserted  -/
/- and the SAT solver of "sat.ml" looks for an assignment of truth values to -/
/- the atomic formulas making it true. Each assignment found is examined by  -/
/- the theory solvers, which see the atoms as statements about their         -/
/- theories. Congruence closure, for equality and arbitrary functions, is    -/
/- done here, as is the treatment of functions given by abstractions         -/
/- (f = (\x. t[x]) gives !x. f x = t[x]). Support for other theories is set  -/
/- up as they are developed, in the files concerned:                         -/
/-                                                                           -/
/-  - pairs ("pair.ml") and lists ("lists.ml"), by lemmas;                   -/
/-  - constructors of recursive types, distinct and injective                -/
/-    ("ind_types.ml");                                                      -/
/-  - evaluation of numerals ("calc_num.ml", "calc_rat.ml", "int.ml");       -/
/-  - linear arithmetic over the reals and the natural numbers, with the     -/
/-    solver for it ("calc_rat.ml"), and over the integers ("int.ml");       -/
/-  - the basic operations on sets ("sets.ml"), by lemmas.                   -/
/-                                                                           -/
/- A solver that finds the assignment impossible returns a theorem saying    -/
/- so, which is given to the SAT solver as a new clause, and the search      -/
/- continues. When no assignments are left, the SAT solver's refutation is   -/
/- replayed as a HOL proof. Solvers may also return other clauses, e.g.      -/
/- |- x = y \/ x < y \/ y < x to make the SAT solver consider those cases,   -/
/- and this is how they cooperate in the manner of Nelson and Oppen: the     -/
/- arithmetic solver is told the equalities found by congruence closure,     -/
/- and in return reports any equalities it implies between terms that occur  -/
/- as arguments of other functions.                                          -/
/-                                                                           -/
/- A quantified formula is an atom like any other to the SAT solver. When    -/
/- (!x. P[x]) is true in an assignment, instances P[t] are added (and when   -/
/- it is false, ~P[v] for a new variable v; dually for ?). If the formula    -/
/- needing such a witness arose itself as part of an instance, say as        -/
/- (?y. Q[t,y]) from !x. ... (?y. Q[x,y]) ..., then the witness is f t for a -/
/- new function f that goes with that part of the formula (a Skolem          -/
/- function), so that equal instances have equal witnesses.                  -/
/-                                                                           -/
/- If no new terms of the type of x can arise from instances (roughly: no    -/
/- function applied to a quantified variable gives a result of that type),   -/
/- then all the terms t of that type in the problem are used, and that is    -/
/- enough: no search is needed. So for example the following is immediate:   -/
/-                                                                           -/
/-      SMT[] `(!i:A. x i < 10) ==> (!i:A. x i + 1 <= 12)`                   -/
/-                                                                           -/
/- Otherwise instances are found by matching subterms of P[x] against the    -/
/- terms that have arisen, modulo the current congruence closure, as in      -/
/- Simplify and later SMT solvers. This is incomplete but often finds what   -/
/- is wanted. Theorems given to SMT are used in the same way, with their     -/
/- type variables instantiated as well, even those that a theory solver      -/
/- could prove, since their instances bring in the terms that matter. Only   -/
/- instances that are not already true in the assignment are added. When     -/
/- matching finds none, a last resort is tried on the formulas of the        -/
/- problem and the theorems given: the hypotheses of a formula (as in        -/
/- P[x] /\ ... ==> Q[x]) are matched against the terms that have arisen,     -/
/- and other variables are given the terms of the original problem in turn;  -/
/- a variable that stands for a predicate, as in an induction scheme, also   -/
/- the bodies of the quantified formulas there. If that too finds nothing,   -/
/- instances are made as in resolution, by unifying a positive literal of    -/
/- one formula with a negative literal of another. The test against the      -/
/- assignment and these last steps follow the first-order prover of Chris    -/
/- Walton's QILean project.                                                  -/
/-                                                                           -/
/- A formula in which a hypothesis equates a quantified variable to a term,  -/
/- such as !y. (?x. y = f x /\ P x) ==> Q y, is used as well in the form     -/
/- that the one-point rule gives it, here !x. P x ==> Q (f x): the instances -/
/- wanted of the first have terms f a for y that need not occur anywhere,    -/
/- while those of the second are found by matching.                          -/
/-                                                                           -/
/- Support for a theory is added in these ways, as the files named above do: -/
/-                                                                           -/
/-  - a solver, added to the list smt_theories: a function that is given     -/
/-    the literals of an assignment and returns theorems refuting them or    -/
/-    otherwise constraining them;                                           -/
/-                                                                           -/
/-  - lemmas to be instantiated by matching, added by extend_smt_lemmas,     -/
/-    which is enough for e.g. FST and SND, or membership in a union;        -/
/-                                                                           -/
/-  - rules for the simplification that every formula gets first, added by   -/
/-    extend_smt_rewrites, extend_smt_convs and extend_smt_values.           -/
/-                                                                           -/
/- The combination of theory solvers by exchange of equalities follows the   -/
/- "decision" library for hol90 by Richard Boulton ("Combining Decision      -/
/- Procedures in the HOL System", TPHOLs 1995), itself based on Nelson and   -/
/- Oppen. The representation of clauses is that of the Minisat interface     -/
/- (Hasan Amjad), the linear arithmetic is adapted from the prover behind    -/
/- REAL_ARITH, and the treatment of quantified variables over types with     -/
/- finitely many terms is the idea of Pascal Fontaine and Pascal Gribomont.  -/
/- ========================================================================= -/

/- ------------------------------------------------------------------------- -/
/- Settings (the limit on conflicts in the search is sat_max_conflicts).     -/
/- The limit on the clauses added in a call is an argument of GEN_SMT, and   -/
/- smt_max_instances is what SMT and the tactics give it.                    -/
/- ------------------------------------------------------------------------- -/

initialize smt_verbose : IO.Ref Bool ← IO.mkRef false   -- report statistics for each call
initialize smt_trace : IO.Ref Bool ← IO.mkRef false     -- print each clause that is added
initialize smt_max_instances : IO.Ref Int ← IO.mkRef 20000  -- limit on clauses added, for SMT
initialize smt_depth : IO.Ref Nat ← IO.mkRef 5          -- limit on chains of instances
initialize smt_max_branches : IO.Ref Int ← IO.mkRef 30  -- limit on splits for integrality
initialize smt_branches : IO.Ref Int ← IO.mkRef 0       -- number of those in this call

/- ------------------------------------------------------------------------- -/
/- The prover state: the SAT solver together with a table of terms. Every    -/
/- term that arises is given a number, with combinations determined by the   -/
/- numbers of rator and rand (so the table is in effect hash-consed), and    -/
/- the propositional variable for a formula is recorded against its number.  -/
/- Abstractions and numerals are not broken down. Terms other than rators    -/
/- are also listed by type and by head function, for use in instantiation,   -/
/- and each term has a "generation": 0 for the terms of the original         -/
/- problem, and otherwise the generation of the instance introducing it.     -/
/- The abstraction under a quantifier is not listed with the terms of its    -/
/- type but kept apart, and a value that came from evaluating something in   -/
/- an instance (16 from 2 EXP 4) is not listed at all: neither is to be put  -/
/- for a variable as a matter of course, or instances would breed instances  -/
/- without end.                                                              -/
/-                                                                           -/
/- Each variable has a kind: 0 for an atom, 1-5 for a formula built by       -/
/- /\, \/, ==>, <=> or a conditional (with the literals of its parts), and   -/
/- 6 for T or F. Each asserted clause is also kept as a "root": literals     -/
/- that guard it and literals one of which must then hold.                   -/
/- ------------------------------------------------------------------------- -/

/-- `smt_quant`. -/
structure smt_quant where
  qvars : List term                     -- variables to instantiate
  qthm : thm                            -- theorem with those free
  qpats : List term                     -- subterms usable as patterns
  qfuns : List term                     -- variables used only as functions
  qpoly : Bool                          -- can types be instantiated too?
  qenum : Bool                          -- try all terms in the last resort?

/-- The key of an instance: owner, the terms put in (-1 for none) and the
    types put in. -/
abbrev InstKey := Int × List Int × List (hol_type × hol_type)

/-- A plan: the literals with their variables, the hypotheses matched for
    fixed variables, and the triggers. -/
abbrev Plan := List (term × List term) × List term × List (List term)

/-- `smt_state`: OCaml's record, one reference per mutable field (and per
    table). -/
structure smt_state where
  sat : sat_solver
  limit : Int                           -- on the clauses added in the call
  leaves : IO.Ref (OTbl term Nat)
  combs : IO.Ref (Std.HashMap (Nat × Nat) Nat)
  tids : IO.Ref (Std.HashMap TK Nat)    -- numbers of terms looked up
  nterms : IO.Ref Nat
  tterm : IO.Ref (Array term)           -- term number: the term
  trator : IO.Ref (Array Int)           -- term number: rator or -1
  trand : IO.Ref (Array Int)            -- term number: rand or -1
  tvar : IO.Ref (Array Int)             -- term number: variable or -1
  tgen : IO.Ref (Array Nat)             -- term number: generation
  tused : IO.Ref (Array Bool)           -- term number: listed below?
  bytype : IO.Ref (OTbl hol_type (IO.Ref (List Nat)))
  byhead : IO.Ref (Std.HashMap String (List Nat))
  binders : IO.Ref (OTbl hol_type (IO.Ref (List Nat)))  -- bodies of quantifiers
  computed : IO.Ref (Std.HashSet TK)    -- values that evaluation produced
  gen : IO.Ref Nat                      -- generation of terms being added
  boolargs : IO.Ref (List Nat)          -- boolean arguments of functions
  forced : IO.Ref (List Nat)            -- literals always to be relevant
  opened : IO.Ref (List term)           -- Boolean arguments made relevant
  vtid : IO.Ref (Array Nat)             -- variable: its term number
  vkind : IO.Ref (Array Nat)            -- variable: kind as above
  vargs : IO.Ref (Array (List Nat))     -- variable: literals of the parts
  roots : IO.Ref (Array (List Nat × List Nat))
  nroots : IO.Ref Nat
  known : IO.Ref (Std.HashSet (List Nat))  -- the clauses asserted so far
  growing : IO.Ref (List hol_type)      -- types that may get new terms
  quants : IO.Ref (Std.HashMap Nat smt_quant)  -- variable: how to instantiate it
  lemmas : IO.Ref (List smt_quant)      -- general lemmas to instantiate
  insts : IO.Ref (Std.HashSet InstKey)  -- instances made: owner, the terms
                                        -- and types put in
  plans : IO.Ref (Std.HashMap (Int × Bool) (List term × Plan))  -- owner: how
                                        -- to find its instances
  skolems : IO.Ref (List (term × thm))  -- witnesses with existence thms
  rules : IO.Ref (Std.HashMap String (List (List term × thm)))  -- for Skolem
                                        -- functions (newest first, as find_all)
  depth : IO.Ref Nat                    -- bound on generations matched
  postponed : IO.Ref Bool               -- were matches lost to the bound?
  fresh : IO.Ref Int                    -- number of the next new variable
  nchecks : IO.Ref Nat
  nlemmas : IO.Ref Int

/-- `smt_create limit` (smt.ml 216-228). -/
def smt_create (limit : Int) : IO smt_state := do
  return { sat := ← sat_create, limit,
           leaves := ← IO.mkRef (OTbl.create OcamlHash.hashTerm 1000),
           combs := ← IO.mkRef {}, tids := ← IO.mkRef {}, nterms := ← IO.mkRef 0,
           tterm := ← IO.mkRef #[], trator := ← IO.mkRef #[], trand := ← IO.mkRef #[],
           tvar := ← IO.mkRef #[], tgen := ← IO.mkRef #[], tused := ← IO.mkRef #[],
           bytype := ← IO.mkRef (OTbl.create OcamlHash.hashType 100),
           byhead := ← IO.mkRef {},
           binders := ← IO.mkRef (OTbl.create OcamlHash.hashType 20),
           computed := ← IO.mkRef {}, gen := ← IO.mkRef 0,
           boolargs := ← IO.mkRef [], forced := ← IO.mkRef [], opened := ← IO.mkRef [],
           vtid := ← IO.mkRef #[], vkind := ← IO.mkRef #[], vargs := ← IO.mkRef #[],
           roots := ← IO.mkRef #[], nroots := ← IO.mkRef 0, known := ← IO.mkRef {},
           growing := ← IO.mkRef [], quants := ← IO.mkRef {}, lemmas := ← IO.mkRef [],
           insts := ← IO.mkRef {}, plans := ← IO.mkRef {},
           skolems := ← IO.mkRef [], rules := ← IO.mkRef {}, depth := ← IO.mkRef 1,
           postponed := ← IO.mkRef false, fresh := ← IO.mkRef 1,
           nchecks := ← IO.mkRef 0, nlemmas := ← IO.mkRef 0 }

/- ------------------------------------------------------------------------- -/
/- The load-time values of smt.ml.                                           -/
/- ------------------------------------------------------------------------- -/

/-- The theorems smt.ml proves with tactics as it loads (proved by
    SessionCore.Smt, which has MESON). -/
structure SmtProved where
  /-- SMT_WITNESS's `!P:A->bool. ?y. (?) P ==> P y` and
      `!P:A->bool. ?y. ~((!) P) ==> ~P y`. -/
  witnessPthEx : thm
  witnessPthAll : thm
  /-- SMT_SKOLEM's `!P:A->bool. (?) P <=> P((@) P)` and
      `!P:A->bool. (!x. P x) <=> ~(?x. ~P x)`. -/
  skolemPthEx : thm
  skolemPthAll : thm

/-- What smt.ml computes as it loads, apart from its tables. -/
structure SmtThms where
  t : term
  f : term
  nt : term                             -- `~T`
  nf : term                             -- `~F`
  negTm : term                          -- `(~)`
  p : term                              -- `p:bool`
  ccPthNt : thm                         -- smt_cc's `~T <=> F`
  ccPthNf : thm                         -- smt_cc's `~F <=> T`
  witnessPthEx : thm
  witnessPthAll : thm
  witnessPthNeg : thm                   -- `UNDISCH(TAUT `(p <=> F) ==> ~p`)`
  bodyConv : ioconv                     -- `GEN_REWRITE_CONV I [NOT_EXISTS_THM]`
  skolemPthEx : thm
  skolemAllConv : ioconv                -- `GEN_REWRITE_CONV I [pth_all]`
  skolemNegConv : ioconv                -- `GEN_REWRITE_CONV I [pth_neg]`
  unwindPos : ioconv                    -- SMT_UNWIND's pos_conv
  unwindNeg : ioconv                    -- neg_conv
  unwindRefl : ioconv                   -- refl_conv
  condsElim : ioconv                    -- canon.ml's CONDS_ELIM_CONV
  ccontrPth : thm
  ccontrP : term
  deriving Nonempty

/-- The load-time values, set by SessionCore.Smt. -/
initialize smtThms : IO.Ref (Option SmtThms) ← IO.mkRef none

/-- The load-time values, or a failure if SessionCore.Smt is not loaded. -/
def getSmtThms : M SmtThms := do
  match ← smtThms.get with
  | some S => pure S
  | none => throw "SMT: smt.ml not loaded (import SessionCore.Smt)"

/- ------------------------------------------------------------------------- -/
/- A new variable. The variables made in a call are numbered upwards (as by  -/
/- genvars) from an index set at its start, which is beyond those of all the -/
/- variables of the problem and of the lemmas: so they are distinct from     -/
/- those and from each other, and the same whenever the call is repeated.    -/
/- ------------------------------------------------------------------------- -/

/-- `smt_genvar st ty` (smt.ml 237-239). -/
def smt_genvar (st : smt_state) (ty : hol_type) : IO term := do
  let n ← st.fresh.get
  st.fresh.set (n + 1); return mk_genvar n ty

/-- `smt_newterm st tm i j` (smt.ml 241-254). -/
def smt_newterm (st : smt_state) (tm : term) (i j : Int) : IO Nat := do
  let k ← st.nterms.get
  st.nterms.set (k + 1)
  st.tterm.modify (sat_grow · k tm)
  st.trator.modify (sat_grow · k (-1))
  st.trand.modify (sat_grow · k (-1))
  st.tvar.modify (sat_grow · k (-1))
  st.tgen.modify (sat_grow · k 0)
  st.tused.modify (sat_grow · k false)
  wr st.tterm k tm; wr st.trator k i; wr st.trand k j
  let g ← st.gen.get
  let gk ← if i < 0 then pure g
           else do pure (max g (max (← rd st.tgen i.toNat) (← rd st.tgen j.toNat)))
  wr st.tgen k gk
  return k

/- ------------------------------------------------------------------------- -/
/- The number of a term, entering it in the table if it is new. Abstractions -/
/- are identified up to alpha-conversion, by renaming the bound variables in -/
/- a standard way (sat_alpha) before looking them up.                        -/
/- ------------------------------------------------------------------------- -/

/-- `Comb(f,x) when f is not NUMERAL`. -/
@[inline] def isOpenComb : term → Bool
  | .Comb (.Const "NUMERAL" _) _ => false
  | .Comb _ _ => true
  | _ => false

/-- smt_tid's `add tab key`, for a table of references. -/
def addTo (tab : IO.Ref (OTbl hol_type (IO.Ref (List Nat)))) (key : hol_type) (k : Nat) :
    IO Unit := do
  match (← tab.get).find? key with
  | some r => r.modify (k :: ·)
  | none => let r ← IO.mkRef [k]; tab.modify (·.add key r)

mutual
/-- `smt_tid st tm` (smt.ml 262-273). -/
partial def smt_tid (st : smt_state) (tm : term) : IO Nat := do
  let k ← match (← st.tids.get)[TK.mk tm]? with
    | some k => pure k
    | none => do
      let k ← smt_rator_tid st tm
      st.tids.modify (·.insert (TK.mk tm) k); pure k
  if !(← rd st.tused k) then
    wr st.tused k true
    if !((← st.computed.get).contains (TK.mk tm)) then addTo st.bytype (type_of tm) k
    match (strip_comb tm).1 with
    | .Const s _ | .Var s _ =>
      if is_comb tm then st.byhead.modify (fun h => h.insert s (k :: h.getD s []))
    | _ => pure ()
  return k

/-- `smt_rator_tid st tm` (smt.ml 275-306). -/
partial def smt_rator_tid (st : smt_state) (tm : term) : IO Nat := do
  match tm with
  | .Comb f x =>
    if isOpenComb tm then
      let i ← smt_rator_tid st f
      -- The body of a quantifier is kept apart from the terms of its type
      let j ← match f with
        | .Const "!" _ | .Const "?" _ => do
          let j ← smt_rator_tid st x
          let ty := type_of x
          let r ← match (← st.binders.get).find? ty with
            | some r => pure r
            | none => do let r ← IO.mkRef []; st.binders.modify (·.add ty r); pure r
          if !(mem j (← r.get)) then r.modify (j :: ·)
          pure j
        | _ => smt_tid st x
      match (← st.combs.get)[(i, j)]? with
      | some k => return k
      | none =>
        let k ← smt_newterm st tm i j
        st.combs.modify (·.insert (i, j) k)
        let logical := match (strip_comb f).1 with
          | .Const "/\\" _ | .Const "\\/" _ | .Const "==>" _ | .Const "~" _
          | .Const "=" _ | .Const "COND" _ => true
          | _ => false
        if type_of x == bool_ty && !logical then st.boolargs.modify (j :: ·)
        return k
    else leafTid st tm
  | _ => leafTid st tm

/-- smt_rator_tid's last case: a leaf, looked up up to alpha-conversion. -/
partial def leafTid (st : smt_state) (tm : term) : IO Nat := do
  let tm' := sat_alpha tm
  match (← st.leaves.get).find? tm' with
  | some k => return k
  | none =>
    let k ← smt_newterm st tm (-1) (-1)
    st.leaves.modify (·.add tm' k)
    if is_abs tm then let _ ← smt_ground st [] tm
    return k

/- ------------------------------------------------------------------------- -/
/- Enter in the table the subterms of an abstraction that do not involve its -/
/- bound variables (nor the others in bvs): these also count as terms of the -/
/- problem. Returns whether the term itself involves those variables.        -/
/- ------------------------------------------------------------------------- -/

/-- `smt_ground st bvs tm` (smt.ml 314-327). -/
partial def smt_ground (st : smt_state) (bvs : List term) (tm : term) : IO Bool := do
  match tm with
  | .Var _ _ => return mem tm bvs
  | .Const _ _ => return false
  | .Abs v b =>
    if ← smt_ground st (v :: bvs) b then return bvs.any (fun u => vfree_in u tm)
    else let _ ← smt_tid st b; return false
  | .Comb f x =>
    let hf ← smt_ground st bvs f
    let hx ← smt_ground st bvs x
    if hf && !hx then let _ ← smt_tid st x
    else if hx && !hf then let _ ← smt_rator_tid st f
    return hf || hx
end

/- ------------------------------------------------------------------------- -/
/- The same, but only for terms already in the table (else Not_found).       -/
/- ------------------------------------------------------------------------- -/

/-- smt_tid_old's leaf case. -/
def leafOld (st : smt_state) (tm : term) : M Nat := do
  match (← st.leaves.get).find? (sat_alpha tm) with
  | some k => pure k
  | none => throw notFound

/-- `smt_tid_old st tm` (smt.ml 333-341). -/
partial def smt_tid_old (st : smt_state) (tm : term) : M Nat := do
  match (← st.tids.get)[TK.mk tm]? with
  | some k => return k
  | none =>
    let k ← match tm with
      | .Comb f x =>
        if isOpenComb tm then do
          let i ← smt_tid_old st f
          let j ← smt_tid_old st x
          match (← st.combs.get)[(i, j)]? with
          | some k => pure k
          | none => throw notFound
        else leafOld st tm
      | _ => leafOld st tm
    st.tids.modify (·.insert (TK.mk tm) k); return k

/-- `smt_lit_old st tm` (smt.ml 343-347). -/
partial def smt_lit_old (st : smt_state) (tm : term) : M Nat := do
  match tm with
  | .Comb (.Const "~" _) t => return (← smt_lit_old st t) ^^^ 1
  | _ =>
    let v ← rd st.tvar (← smt_tid_old st tm)
    if v < 0 then throw notFound else return 2 * v.toNat

/- ------------------------------------------------------------------------- -/
/- The literal for a formula: its variable is recorded against the number of -/
/- the formula as a term, and the clauses that define the variable of a      -/
/- formula built by a propositional connective are added by sat_define.      -/
/- ------------------------------------------------------------------------- -/

/-- `smt_lit st tm` (smt.ml 355-369). -/
partial def smt_lit (S : SatThms) (st : smt_state) (tm : term) : M Nat := do
  match tm with
  | .Comb (.Const "~" _) t => return (← smt_lit S st t) ^^^ 1
  | _ =>
    let i ← smt_tid st tm
    let tv ← rd st.tvar i
    if tv >= 0 then return 2 * tv.toNat
    let v ← sat_newvar st.sat tm
    wr st.tvar i v
    st.vtid.modify (sat_grow · v i); wr st.vtid v i
    st.vkind.modify (sat_grow · v 0)
    st.vargs.modify (sat_grow · v [])
    let (k, args) ← sat_define S st.sat (smt_lit S st) v tm
    wr st.vkind v k; wr st.vargs v args
    return 2 * v

/- ------------------------------------------------------------------------- -/
/- The clauses of a theorem A |- p, one for each conjunct of p. Each is      -/
/- given as the literals for the terms gs, which should be hypotheses that   -/
/- are to be part of the clause (other hypotheses are just carried along),   -/
/- the literals of the conjunct, and the corresponding theorem.              -/
/- ------------------------------------------------------------------------- -/

/-- `smt_clauses lit gs th` (smt.ml 378-385). -/
def smt_clauses (S : SatThms) (lit : term → M Nat) (gs : List term) (th : thm) :
    M (List (List Nat × List Nat × thm)) := do
  let guards ← gs.mapM lit
  (← liftExcept (SAT_CONJUNCTS S th)).mapM (fun th' => do
    let tm := concl th'
    let ds ← if tm == S.f then pure [] else (sat_disjuncts tm).mapM lit
    pure (guards, ds, th'))

/-- `smt_clause_key` (smt.ml 387-388). -/
def smt_clause_key (c : List Nat × List Nat × thm) : List Nat :=
  setify (c.1.map (· ^^^ 1) ++ c.2.1)

/- ------------------------------------------------------------------------- -/
/- Assert a theorem in that way. If "fix" is true the hypotheses gs are in   -/
/- their natural form and need converting to the form used for clauses.      -/
/- ------------------------------------------------------------------------- -/

/-- `smt_assert st gs fix th` (smt.ml 395-411). -/
def smt_assert (B : BoolThms) (S : SatThms) (st : smt_state) (gs : List term) (fix : Bool)
    (th : thm) : M Unit := do
  for c in ← smt_clauses S (smt_lit S st) gs th do
    let (guards, disjs, th') := c
    let key := smt_clause_key c
    if !((← st.known.get).contains key) then
      st.known.modify (·.insert key)
      if !disjs.isEmpty then
        let nr ← st.nroots.get
        st.roots.modify (sat_grow · nr ([], []))
        wr st.roots nr (guards, disjs)
        st.nroots.set (nr + 1)
      sat_addclause st.sat key (.Sat_thm (fun () => do
        let tm := concl th'
        let th'' ← if tm == S.f then pure th' else EQ_MP (← SAT_FALSIFY B S tm) th'
        if fix then SAT_LITFIX S th'' else pure th''))

/- ------------------------------------------------------------------------- -/
/- Would asserting a theorem, with all its hypotheses as literals, give      -/
/- anything new?                                                             -/
/- ------------------------------------------------------------------------- -/

/-- `smt_isnew st th` (smt.ml 418-421). -/
def smt_isnew (S : SatThms) (st : smt_state) (th : thm) : M Bool := do
  tryCatch (do
    let cs ← smt_clauses S (smt_lit_old st) (hyp th) th
    let known ← st.known.get
    pure (cs.any (fun c => !(known.contains (smt_clause_key c)))))
   (fun e => if e == notFound then pure true else throw e)

/- ------------------------------------------------------------------------- -/
/- Given a full assignment, find a subset of the atoms whose values are      -/
/- enough to make every root hold, working down from the roots. If a root's  -/
/- guards are all relevant (and so true), one true literal of the rest is    -/
/- made relevant; relevance of a formula passes to enough of its parts to    -/
/- determine its value. Some formulas are always relevant: those that occur  -/
/- as arguments of functions, so that congruence closure knows their values. -/
/- Returns the relevant variables with their values.                         -/
/- ------------------------------------------------------------------------- -/

/-- What smt_relevant's `mark` and `pick` read. -/
structure RelCtx where
  value : Array Int
  vkind : Array Nat
  vargs : Array (List Nat)
  rel : IO.Ref (Array Bool)

@[inline] private def RelCtx.holds (c : RelCtx) (l : Nat) : Bool := c.value[l]! == 1
@[inline] private def RelCtx.tl (c : RelCtx) (l : Nat) : Nat := if c.holds l then l else l ^^^ 1

mutual
/-- smt_relevant's `mark`. -/
partial def relMark (c : RelCtx) (l : Nat) : M Unit := do
  let v := l >>> 1
  if !(← rd c.rel v) then
    wr c.rel v true
    let pos := l &&& 1 == 0
    match c.vkind[v]!, c.vargs[v]! with
    | 1, [a, b] => if pos then do relMark c a; relMark c b
                   else relPick c [a ^^^ 1, b ^^^ 1]
    | 2, [a, b] => if pos then relPick c [a, b]
                   else do relMark c (a ^^^ 1); relMark c (b ^^^ 1)
    | 3, [a, b] => if pos then relPick c [a ^^^ 1, b]
                   else do relMark c a; relMark c (b ^^^ 1)
    | 4, [a, b] => do relMark c (c.tl a); relMark c (c.tl b)
    | 5, [a, b, cc] => do relMark c (c.tl cc); relMark c (c.tl (if c.holds cc then a else b))
    | _, _ => pure ()
/-- smt_relevant's `pick`. -/
partial def relPick (c : RelCtx) (ls : List Nat) : M Unit := do
  let ts := filter c.holds ls
  let rel ← c.rel.get
  if !(ts.any (fun l => rel[l >>> 1]!)) then
    match ts with
    | h :: _ => relMark c h
    | [] => throw "hd"
end

/-- `smt_relevant st` (smt.ml 430-469). -/
def smt_relevant (st : smt_state) : M (List (Nat × Bool)) := do
  let s := st.sat
  let nv ← s.nvars.get
  let c : RelCtx := { value := ← s.value.get, vkind := ← st.vkind.get, vargs := ← st.vargs.get,
                      rel := ← IO.mkRef (Array.replicate nv false) }
  for l in ← st.forced.get do relMark c (c.tl l)
  let mut progress := true
  while progress do
    progress := false
    for i in [0:← st.nroots.get] do
      let (guards, disjs) ← rd st.roots i
      let rel ← c.rel.get
      if guards.all (fun l => c.holds l && rel[l >>> 1]!) &&
         !(disjs.any (fun l => c.holds l && rel[l >>> 1]!))
      then relPick c disjs; progress := true
  let rel ← c.rel.get
  let mut vars : List (Nat × Bool) := []
  for k in [0:nv] do
    let v := nv - 1 - k
    if rel[v]! && c.vkind[v]! < 6 then vars := (v, c.holds (2 * v)) :: vars
  return vars

/- ------------------------------------------------------------------------- -/
/- Congruence closure of the relevant formulas, over their subterms. One of  -/
/- the form s = t that is true merges s and t; any other is merged with T or -/
/- F according to its value.                                                 -/
/- Combinations are merged when their rators and their rands are. Each merge -/
/- is recorded as an edge between the two terms in a forest, labelled with   -/
/- the atom responsible (or -1 for a congruence), from which a proof of      -/
/- equality of any two terms in a class can be read off.                     -/
/-                                                                           -/
/- Returns a function giving the representative of a term's class, a         -/
/- function proving two terms equal (with the atoms used as hypotheses), and -/
/- theorems refuting the atoms if they are contradictory: T equal to F, or   -/
/- the two sides of a false equation equal. It also returns any Boolean      -/
/- terms that are arguments of functions but are equal to neither T nor F,   -/
/- and finally functions on term numbers giving the class and its members.   -/
/- ------------------------------------------------------------------------- -/

/-- What `smt_cc` returns. -/
structure SmtCC where
  rep : term → IO term
  prove_eq : term → term → M thm
  contr : List thm
  open_bools : List term
  find : Nat → IO Nat
  members : Nat → IO (List Nat)

/-- The state of one congruence closure (smt_cc's local arrays). -/
structure CCx where
  B : BoolThms
  tterm : Array term
  trator : Array Int
  trand : Array Int
  vterm : Array term
  atoms : Array (Nat × Bool)
  ends : Array (Nat × Nat)
  extras : IO.Ref (Array (Nat × Nat × thm))
  n : Nat
  active : IO.Ref (Array Bool)
  uf : IO.Ref (Array Nat)
  size : IO.Ref (Array Nat)
  uses : IO.Ref (Array (List Nat))
  sigs : IO.Ref (Std.HashMap (Nat × Nat) Nat)
  parent : IO.Ref (Array Int)
  label : IO.Ref (Array Int)
  memo : IO.Ref (Array (Option thm))

namespace CCx

/-- `find i`, with path compression. -/
partial def find (c : CCx) (i : Nat) : IO Nat := do
  let j ← rd c.uf i
  if j == i then return i
  let k ← c.find j
  wr c.uf i k; return k

/-- `activate i`. -/
partial def activate (c : CCx) (i : Nat) : IO Unit := do
  if !(← rd c.active i) then
    wr c.active i true
    let j := c.trator[i]!
    if j >= 0 then
      let k := c.trand[i]!.toNat
      c.activate j.toNat; c.activate k
      c.uses.modify (fun u => u.set! j.toNat (i :: u[j.toNat]!))
      c.uses.modify (fun u => u.set! k (i :: u[k]!))
      c.sigs.modify (·.insert (j.toNat, k) i)

/-- `reroot i j l`. -/
partial def reroot (c : CCx) (i : Nat) (j : Int) (l : Int) : IO Unit := do
  let i' ← rd c.parent i
  let l' ← rd c.label i
  wr c.parent i j; wr c.label i l
  if i' >= 0 then c.reroot i'.toNat (Int.ofNat i) l'

/-- `merge todo`. -/
partial def merge (c : CCx) (todo : List (Nat × Nat × Int)) : IO Unit := do
  match todo with
  | [] => pure ()
  | (a, b, l) :: rest =>
    let ra ← c.find a
    let rb ← c.find b
    if ra == rb then c.merge rest else
    let (ra, rb) ← do
      if (← rd c.size ra) <= (← rd c.size rb) then pure (ra, rb) else pure (rb, ra)
    c.reroot a (Int.ofNat b) l
    wr c.uf ra rb
    let sra ← rd c.size ra
    c.size.modify (fun s => s.set! rb (s[rb]! + sra))
    -- itlist: the last of uses.(ra) first
    let mut more := rest
    for p in (← rd c.uses ra).reverse do
      let k2 ← c.find c.trand[p]!.toNat
      let k1 ← c.find c.trator[p]!.toNat
      let key := (k1, k2)
      match (← c.sigs.get)[key]? with
      | some q =>
        if (← c.find q) == (← c.find p) then pure () else more := (p, q, -1) :: more
      | none => c.sigs.modify (·.insert key p)
    let ura ← rd c.uses ra
    c.uses.modify (fun u => u.set! rb (List.reverseAux ura u[rb]!))
    c.merge more

mutual
/-- The equations along the path from a to b in the forest (`chain`). -/
partial def chain (c : CCx) (a b : Nat) : M (List thm) := do
  let parent ← c.parent.get
  let rec ancestors (i : Int) (acc : List Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => acc
    | f + 1 => if i < 0 then acc else ancestors parent[i.toNat]! (i.toNat :: acc) f
  let rec common (l1 l2 : List Nat) (cc : Int) : Int :=
    match l1, l2 with
    | h1 :: t1, h2 :: t2 => if h1 == h2 then common t1 t2 h1 else cc
    | _, _ => cc
  let cm := common (ancestors a [] (parent.size + 1)) (ancestors b [] (parent.size + 1)) (-1)
  if cm < 0 then throw "smt_cc: chain"
  let rec path (i : Nat) (fuel : Nat) : M (List thm) := do
    match fuel with
    | 0 => pure []
    | f + 1 =>
      if Int.ofNat i == cm then pure [] else do
        let e ← c.edge i
        pure (e :: (← path parent[i]!.toNat f))
  let pb ← path b (parent.size + 1)
  let pa ← path a (parent.size + 1)
  pure (pa ++ (← liftExcept (pb.mapM SYM)).reverse)

/-- `explain a b`. -/
partial def explain (c : CCx) (a b : Nat) : M thm := do
  if a == b then return REFL c.tterm[a]!
  let ths ← c.chain a b
  liftExcept (end_itlistM (fun x y => TRANS x y) ths)

/-- `edge i`. -/
partial def edge (c : CCx) (i : Nat) : M thm := do
  match (← rd c.memo i) with
  | some th => return th
  | none =>
    let j := (← rd c.parent i).toNat
    let l ← rd c.label i
    let th ← if l < -1 then do
        let (a, _, th) := (← c.extras.get)[(-2 - l).toNat]!
        if a == i then pure th else liftExcept (SYM th)
      else if l < 0 then do
        let r2 ← c.explain c.trand[i]!.toNat c.trand[j]!.toNat
        let r1 ← c.explain c.trator[i]!.toNat c.trator[j]!.toNat
        liftExcept (MK_COMB r1 r2)
      else do
        let (v, b) := c.atoms[l.toNat]!
        let tm := c.vterm[v]!
        let th ← liftExcept (if !b then do c.B.EQF_INTRO (← ASSUME (← mk_neg tm))
                 else if is_eq tm then ASSUME tm
                 else do c.B.EQT_INTRO (← ASSUME tm))
        if c.ends[l.toNat]!.1 == i then pure th else liftExcept (SYM th)
    wr c.memo i (some th); return th
end

end CCx

/-- `smt_cc st atoms` (smt.ml 486-660). -/
def smt_cc (B : BoolThms) (S : SmtThms) (st : smt_state) (atoms0 : List (Nat × Bool)) : M SmtCC := do
  let s := st.sat
  let tt ← smt_tid st S.t
  let ff ← smt_tid st S.f
  -- The Boolean arguments of functions, and what any of them negates
  let tterm0 ← st.tterm.get
  let trand0 ← st.trand.get
  let rec unneg (i : Nat) (acc : List Nat) (fuel : Nat) : List Nat :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if mem i acc then acc else
      match tterm0[i]! with
      | .Comb (.Const "~" _) _ => unneg trand0[i]!.toNat (i :: acc) f
      | _ => i :: acc
  let boolargs ← st.boolargs.get
  let bargs := itlist (fun i acc => unneg i acc (tterm0.size + 1)) boolargs []
  let negs := bargs.any (fun i => is_neg tterm0[i]!)
  let tnt ← if negs then smt_tid st S.nt else pure 0
  let tnf ← if negs then smt_tid st S.nf else pure 0
  let tterm ← st.tterm.get
  let trator ← st.trator.get
  let trand ← st.trand.get
  let vtid ← st.vtid.get
  let vterm ← s.vterm.get
  let sides (i : Nat) : Nat × Nat :=
    (trand[trator[i]!.toNat]!.toNat, trand[i]!.toNat)
  let ends := (atoms0.map (fun (v, b) =>
    let i := vtid[v]!
    if b && is_eq vterm[v]! then sides i
    else (i, if b then tt else ff))).toArray
  let atoms := atoms0.toArray
  let n ← st.nterms.get
  let c : CCx := { B, tterm, trator, trand, vterm, atoms, ends,
                   extras := ← IO.mkRef #[], n,
                   active := ← IO.mkRef (Array.replicate n false),
                   uf := ← IO.mkRef (Array.range n), size := ← IO.mkRef (Array.replicate n 1),
                   uses := ← IO.mkRef (Array.replicate n []), sigs := ← IO.mkRef {},
                   parent := ← IO.mkRef (Array.replicate n (-1)),
                   label := ← IO.mkRef (Array.replicate n (-1)),
                   memo := ← IO.mkRef (Array.replicate n none) }
  let is_diseq (i : Nat) : Bool := !atoms[i]!.2 && is_eq vterm[atoms[i]!.1]!
  c.activate tt; c.activate ff
  for (a, b) in ends do c.activate a; c.activate b
  -- A Boolean term that is an argument of a function needs the value T or
  -- F. The merges below do not give one to an equation (a true one just
  -- has its sides merged), nor to a negation, which is not an atom: so
  -- merge such an equation with its value, and ~T with F and ~F with T,
  -- when congruence does the rest. Each of these merges has a theorem,
  -- kept in "extras", and the label -2 - k for the k'th of them
  let extras ← if bargs.isEmpty then pure #[] else do
    let more ← mapfilterM (fun ((v, b) : Nat × Bool) => do
      let tm := vterm[v]!
      if !(is_eq tm) then throw ""
      let e := vtid[v]!
      if !(mem e bargs) then throw ""
      if b then pure (e, tt, ← liftExcept (B.EQT_INTRO (← liftExcept (ASSUME tm))))
      else pure (e, ff, ← liftExcept (do B.EQF_INTRO (← ASSUME (← mk_neg tm))))) atoms0
    pure ((if negs then [(tnt, ff, S.ccPthNt), (tnf, tt, S.ccPthNf)] else []) ++ more).toArray
  c.extras.set extras
  for (a, b, _) in extras do c.activate a; c.activate b
  for i in [0:ends.size] do
    let (a, b) := ends[i]!
    if a != b && !(is_diseq i) then c.merge [(a, b, Int.ofNat i)]
  for k in [0:extras.size] do
    let (a, b, _) := extras[k]!
    c.merge [(a, b, -2 - Int.ofNat k)]
  let active ← c.active.get
  let lookup (tm : term) : M Nat := do
    let i ← smt_tid_old st tm
    if i < n && active[i]! then pure i else throw notFound
  let rep (tm : term) : IO term := do
    match ← (lookup tm).run with
    | .ok i => return tterm[← c.find i]!
    | .error _ => return tm
  let prove_eq (l r : term) : M thm := do
    let ab ← tryCatch (do pure (some (← lookup l, ← lookup r)))
      (fun e => if e == notFound then pure none else throw e)
    match ab with
    | none => throw "smt_cc: prove_eq"
    | some (a, b) =>
      if (← c.find a) == (← c.find b) then c.explain a b else throw "smt_cc: prove_eq"
  let open_bools ← mapfilterM (fun (i : Nat) => do
    if !active[i]! then throw "" else
    if (← c.find i) != (← c.find tt) && (← c.find i) != (← c.find ff)
    then pure tterm[i]! else throw "") (setify boolargs)
  let contr ← if (← c.find tt) == (← c.find ff) then do
      pure [← liftExcept (EQ_MP (← c.explain tt ff) B.TRUTH)]
    else do
      let mut res : List thm := []
      for i in [0:ends.size] do
        if is_diseq i then
          let tm := vterm[atoms[i]!.1]!
          let (a, b) := sides vtid[atoms[i]!.1]!
          if (← c.find a) != (← c.find b) then continue
          if a == b then
            res := [← liftExcept (do
              EQ_MP (← B.EQF_INTRO (← ASSUME (← mk_neg tm))) (REFL (← lhand tm)))]
          else
            -- The equations a = m1, m1 = m2, ..., mk = b along the path show
            -- a = b. Return this as a sequence of steps a = m(j-1), m(j-1) =
            -- m(j) |- a = m(j), so that the intermediate equations a = m(j)
            -- become available to the SAT solver in later refutations
            let ths ← c.chain a b
            match ths with
            | [] => throw "hd"
            | th1 :: tl =>
              let (_, acc) ← liftExcept (tl.foldlM (fun (prev, acc) th => do
                  let th' ← TRANS prev th
                  pure (← ASSUME (concl th'), th' :: acc))
                (th1, if tl.isEmpty then [th1] else []))
              res := acc
          break
      pure res
  let classes ← IO.mkRef (none : Option (Array (List Nat)))
  let find' (i : Nat) : IO Nat := if i < n && active[i]! then c.find i else pure i
  let members (i : Nat) : IO (List Nat) := do
    if i < n && active[i]! then
      let cl ← match ← classes.get with
        | some cl => pure cl
        | none => do
          let mut cl : Array (List Nat) := Array.replicate n []
          for k in [0:n] do
            let i := n - 1 - k
            if active[i]! then
              let r ← c.find i
              cl := cl.set! r (i :: cl[r]!)
          classes.set (some cl); pure cl
      return cl[← c.find i]!
    else return [i]
  return { rep, prove_eq, contr, open_bools, find := find', members }

/-- `vsubst theta tm`. -/
@[inline] def vsub (theta : List (term × term)) (tm : term) : Except String term := do
  let f ← vsubst theta; pure (f tm)

/- ------------------------------------------------------------------------- -/
/- Quantifiers. A quantified formula is just an atom to the SAT solver, and  -/
/- is dealt with according to the value it is given. One that needs a        -/
/- witness, i.e. (?x. P[x]) when true or (!x. P[x]) when false, gets a new   -/
/- variable v for it and the assumption (?x. P[x]) ==> P[v] or respectively  -/
/- ~(!x. P[x]) ==> ~P[v]; since the corresponding |- ?v. ... is a theorem,   -/
/- the assumption can be removed from the final result by CHOOSE.            -/
/- ------------------------------------------------------------------------- -/

/-- `SMT_WITNESS gv tm` (smt.ml 670-697): `((v,eth),(literal,theorem))`. -/
def SMT_WITNESS (B : BoolThms) (S : SmtThms) (gv : hol_type → IO term) (tm : term) :
    M ((term × thm) × (term × thm)) := do
  let eth ← liftExcept (do
    if is_exists tm then
      CONV_RULE (BINDER_CONV (RAND_CONV BETA_CONV)) (← B.ISPEC (← rand tm) S.witnessPthEx)
    else
      CONV_RULE (BINDER_CONV (RAND_CONV (RAND_CONV BETA_CONV)))
        (← B.ISPEC (← rand tm) S.witnessPthAll))
  let (y, bod) ← liftExcept (dest_exists (concl eth))
  let v ← gv (type_of y)
  let ath ← liftExcept (ASSUME (← vsub [(v, y)] bod))
  if is_exists tm then
    pure ((v, eth), (tm, ← liftExcept (B.UNDISCH ath)))
  else
    pure ((v, eth), (← liftExcept (mk_neg tm),
                     ← liftExcept (do B.MP ath (← INST [(tm, S.p)] S.witnessPthNeg))))

/- ------------------------------------------------------------------------- -/
/- The other case, (!x. P[x]) when true or (?x. P[x]) when false, calls for  -/
/- instances. Starting from the literal, this gives a theorem with the body  -/
/- as conclusion and new variables for all the outer quantified variables.   -/
/- ------------------------------------------------------------------------- -/

/-- SMT_BODY's `conv`. -/
partial def bodyConv (S : SmtThms) : ioconv := fun tm =>
  thencIO S.bodyConv (tryConvIO (binderConvIO (bodyConv S))) tm

/-- `SMT_BODY gv tm` (smt.ml 705-713). -/
def SMT_BODY (B : BoolThms) (S : SmtThms) (gv : hol_type → IO term) (tm : term) :
    M (List term × thm) := do
  let th ← if is_neg tm then ExceptT.mk (convRuleIO (bodyConv S) (← liftExcept (ASSUME tm)))
           else liftExcept (ASSUME tm)
  let vs ← (strip_forall (concl th)).1.mapM (fun v => gv (type_of v))
  pure (vs, ← liftExcept (B.SPECL vs th))

/- ------------------------------------------------------------------------- -/
/- Skolem functions. An instance of that body may contain (?y. Q[ts,y])      -/
/- where the body has (?y. Q[xs,y]), with xs the variables bound above it,   -/
/- and if true this needs a witness in its turn (likewise (!y. Q[ts,y]) if   -/
/- false). It is better that this be f ts for a new variable f than          -/
/- another variable, so that instances with equal ts have the same witness.  -/
/- So for each such subformula of the body that may need a witness, this     -/
/- makes a rule: xs with (?y. Q[xs,y]) <=> Q[xs,f xs], or in the other case  -/
/- (!y. Q[xs,y]) <=> Q[xs,f xs], as a theorem. Its hypothesis is that        -/
/- statement for all xs, which is true for some f: f with that theorem is    -/
/- returned too, for use at the end as with SMT_WITNESS. Subformulas of      -/
/- Q[xs,f xs] are treated likewise. smt_rule_key gives a name by which to    -/
/- look for a rule that might apply to a formula, or "" if there is none.    -/
/- ------------------------------------------------------------------------- -/

/-- `smt_rule_key vs tm` (smt.ml 729-737). -/
partial def smt_rule_key (vs : List term) (tm : term) : String :=
  match tm with
  | .Comb (.Const "!" _) (.Abs v p) | .Comb (.Const "?" _) (.Abs v p) => smt_rule_key (v :: vs) p
  | .Comb (.Const "~" _) p => smt_rule_key vs p
  | .Comb (.Comb (.Const "/\\" _) p) _ | .Comb (.Comb (.Const "\\/" _) p) _
  | .Comb (.Comb (.Const "==>" _) p) _ => smt_rule_key vs p
  | _ => match (strip_comb tm).1 with
         | .Const s _ => s
         | v@(.Var s _) => if !(mem v vs) then s else ""
         | _ => ""

/-- `mk_select(y,q)`, built directly (the `@` constant at the right type). -/
def mkSelect (y q : term) : Except String term := do
  let ty := type_of y
  mk_comb (.Const "@" (.Tyapp "fun" [.Tyapp "fun" [ty, bool_ty], ty])) (← mk_abs y q)

/-- SMT_SKOLEM's `skolem scope tm`. -/
def skolemConv (B : BoolThms) (S : SmtThms) (gv : hol_type → IO term)
    (sks : IO.Ref (List (term × thm))) (scope : List term) (tm : term) : M thm := do
  let (y, q) ← liftExcept (dest_exists tm)
  let xs := filter (fun v => vfree_in v tm) scope
  let lam ← liftExcept (do list_mk_abs xs (← mkSelect y q))
  let f ← gv (type_of lam)
  let prop ← liftExcept (do
    list_mk_forall xs (safe_mk_eq tm (← vsub [(← list_mk_comb f xs, y)] q)))
  -- |- tm <=> Q[xs,lam xs], and so |- ?f. prop
  let sym ← liftExcept (do SYM (← IndDefs.RIGHT_BETAS xs (REFL lam)))
  let eth ← ExceptT.mk (convRuleIO
    (randConvIO (thencIO (fun t => pure (BETA_CONV t)) (fun t => SUBS_CONV [sym] t)))
    (← liftExcept (B.ISPEC (← liftExcept (rand tm)) S.skolemPthEx)))
  let ex ← liftExcept (do B.EXISTS (← mk_exists f prop, lam) (← B.GENL xs eth))
  sks.modify ((f, ex) :: ·)
  liftExcept (do B.SPECL xs (← ASSUME prop))

/-- SMT_SKOLEM's `walk sign scope tm`. -/
partial def skolemWalk (B : BoolThms) (S : SmtThms) (gv : hol_type → IO term)
    (rules : IO.Ref (List (String × (List term × thm)))) (sks : IO.Ref (List (term × thm)))
    (sign : Int) (scope : List term) (tm : term) : M Unit := do
  let walk := skolemWalk B S gv rules sks
  match tm with
  | .Comb (.Const "~" _) p => walk (-sign) scope p
  | .Comb (.Comb (.Const "/\\" _) p) q | .Comb (.Comb (.Const "\\/" _) p) q => do
      walk sign scope p; walk sign scope q
  | .Comb (.Comb (.Const "==>" _) p) q => do
      walk (-sign) scope p; walk sign scope q
  | .Comb (.Comb (.Const "=" _) p) q =>
      if type_of p == bool_ty then do walk 0 scope p; walk 0 scope q else pure ()
  | .Comb (.Const c _) (.Abs x p) =>
    if c == "!" || c == "?" then
      -- Instantiated if its value is d, when the body has that value
      -- too, and given a witness if -d
      let d : Int := if c == "!" then 1 else -1
      if sign != -d then walk d (union [x] scope) p
      if sign != d then
        let sk : ioconv := fun t => (skolemConv B S gv sks scope t).run
        let eq ← if c == "?" then skolemConv B S gv sks scope tm else
                   ExceptT.mk ((thencIO (thencIO S.skolemAllConv (randConvIO sk)) S.skolemNegConv) tm)
        let xs := filter (fun v => vfree_in v tm) scope
        rules.modify ((smt_rule_key xs tm, (xs, eq)) :: ·)
        walk (-d) scope (← liftExcept (rand (concl eq)))
  | _ => pure ()

/-- `SMT_SKOLEM gv vs th` (smt.ml 739-796): the rules and the witnesses. -/
def SMT_SKOLEM (B : BoolThms) (S : SmtThms) (gv : hol_type → IO term) (vs : List term)
    (th : thm) : M (List (String × (List term × thm)) × List (term × thm)) := do
  let rules ← IO.mkRef []
  let sks ← IO.mkRef []
  skolemWalk B S gv rules sks 1 vs (concl th)
  pure (← rules.get, ← sks.get)

/- ------------------------------------------------------------------------- -/
/- Subterms of tm usable as patterns to match so as to find values for the   -/
/- variables vs: applications of some function other than a logical one that -/
/- involve those variables, and no variables bound inside tm. The function   -/
/- may itself be one of the variables, but such a pattern is only of use     -/
/- once another pattern has given a value to that variable.                  -/
/- ------------------------------------------------------------------------- -/

/-- smt_patterns's logical constants. -/
def patLogical : List String := ["/\\", "\\/", "==>", "~", "!", "?", "?!"]

/-- smt_patterns's `pats bvs tm acc`. -/
partial def patsAux (vs : List term) (bvs : List term) (tm : term) (acc : List term) : List term :=
  match tm with
  | .Abs v b => patsAux vs (v :: bvs) b acc
  | .Comb _ _ =>
    let (h, args) := strip_comb tm
    let acc' := (h :: args).foldr (fun t a => patsAux vs bvs t a) acc
    let ok := match h with
      | .Const c _ => !(mem c patLogical)
      | .Var _ _ => !(mem h bvs)
      | _ => false
    if ok && (vs.isEmpty || vs.any (fun v => vfree_in v tm)) &&
       !(bvs.any (fun v => vfree_in v tm))
    then insert tm acc' else acc'
  | _ => acc

/-- `smt_patterns vs tm` (smt.ml 806-824). -/
def smt_patterns (vs : List term) (tm : term) : List term := patsAux vs [] tm []

/- ------------------------------------------------------------------------- -/
/- Does the variable v occur in tm only as a function applied to arguments?  -/
/- Such a variable stands for a predicate or the like, and it may need to be -/
/- given a formula of the problem as its value (see smt_instances).          -/
/- ------------------------------------------------------------------------- -/

/-- `smt_applied v tm` (smt.ml 832-836). -/
def smt_applied (v : term) : term → Bool
  | .Comb f x => x != v && smt_applied v x && (f == v || smt_applied v f)
  | .Abs _ b => smt_applied v b
  | _ => true

/-- `smt_quant poly th vs` (smt.ml 838-843). -/
def smt_quant_of (poly : Bool) (th : thm) (vs : List term) : smt_quant :=
  { qvars := vs, qthm := th, qpats := smt_patterns vs (concl th),
    qfuns := filter (fun v => can dest_fun_ty (type_of v) && smt_applied v (concl th)) vs,
    qpoly := poly, qenum := !poly }

/- ------------------------------------------------------------------------- -/
/- Choose patterns to cover the variables "need": if possible every minimal  -/
/- single pattern that contains them all, each of them a way of finding      -/
/- instances; otherwise one set of patterns that covers as many as possible. -/
/- Some patterns are used only if nothing else will do in either case, and   -/
/- then not one that has a larger instance among them: with m < n as a       -/
/- pattern for |- m < SUC n <=> m = n \/ m < n each instance would give rise -/
/- to another. These are the equations, and for the default lemmas           -/
/- ("strict") also the applications of functions that theory solvers         -/
/- interpret, as listed in smt_interpreted, which would otherwise match far  -/
/- too much. For the formulas of the problem and the theorems given to SMT   -/
/- such a pattern is as good a guide to the instances wanted as any other,   -/
/- provided again that it has no larger instance. The interpreted functions  -/
/- that are commutative are listed in smt_commutative.                       -/
/- ------------------------------------------------------------------------- -/

initialize smt_interpreted : IO.Ref (List String) ← IO.mkRef ["="]

initialize smt_commutative : IO.Ref (List String) ← IO.mkRef ["="]

/-- `smt_triggers strict pats need` (smt.ml 862-899). -/
def smt_triggers (strict : Bool) (pats need : List term) : M (List (List term)) := do
  let head (p : term) : term := (strip_comb p).1
  let singles (pats need : List term) : List (List term) :=
    let l := filter (fun p => !(mem (head p) need) && subset need (frees p)) pats
    (filter (fun p => !(l.any (fun p' => p' != p && free_in p' p))) l).map (fun p => [p])
  let several (pats need : List term) : List (List term) × List term :=
    let score (left : List term) (p : term) : Nat :=
      if mem (head p) left then 0 else (intersect (frees p) left).length
    let rec greedy (left acc : List term) (fuel : Nat) : List term × List term :=
      match fuel with
      | 0 => (acc.reverse, left)
      | f + 1 =>
        match pats with
        | [] => (acc.reverse, left)
        | p0 :: _ =>
          if left.isEmpty then (acc.reverse, left) else
          let best := pats.foldr (fun p b => if score left p > score left b then p else b) p0
          if score left best == 0 then (acc.reverse, left)
          else greedy (subtract left (frees best)) (best :: acc) f
    let (ps, left) := greedy need [] (need.length + 1)
    ((if ps.isEmpty then [] else [ps]), left)
  let matchesP (p q : term) : M Bool := do
    tryCatch (do let _ ← ExceptT.mk (Drule.term_match (subtract (frees p) need) p q); pure true)
      (fun _ => pure false)
  let grows (p : term) : M Bool := do
    for q in pats do
      if (← matchesP p q) then
        if !(← matchesP q p) then return true
    return false
  let interp ← smt_interpreted.get
  let plain ← filterM (fun p => do
    match head p with
    | .Const "=" _ => pure false
    | .Const c _ =>
      if mem c interp then (if strict then pure false else do pure !(← grows p)) else pure true
    | _ => pure true) pats
  match singles plain need with
  | ts@(_ :: _) => pure ts
  | [] =>
    let rest ← filterM (fun p => do pure !(← grows p)) pats
    match singles rest need with
    | ts@(_ :: _) => pure ts
    | [] =>
      let (ts, left) := several plain need
      if !ts.isEmpty && left.isEmpty then pure ts else
      let (ts', left') := several rest need
      if ts.isEmpty || left'.length < left.length then pure ts' else pure ts

/- ------------------------------------------------------------------------- -/
/- Routine simplification applied to all formulas before they are used. To   -/
/- start with it is beta-reduction, expansion of unique existence, and       -/
/- removal of truth values. More is added as theories are set                -/
/- up: rewrite rules by extend_smt_rewrites, and conversions, each with a    -/
/- pattern for the terms it applies to, by extend_smt_convs. The constants   -/
/- of a type, such as numerals, are declared by extend_smt_values, which is  -/
/- given a function that recognizes them and conversions that evaluate       -/
/- functions applied to them, e.g. 7 MOD 2.                                  -/
/-                                                                           -/
/- SMT_SIMP_AT_CONV is for a term in which only the subterms containing a    -/
/- term of the list given can need any of that, as when those terms have     -/
/- been put for variables in a formula that was simplified already: the rest -/
/- of it is not looked at. And smt_inert says of a term that putting it for  -/
/- a variable in such a formula gives nothing to do: it is not an            -/
/- abstraction or a value, and not headed by a constant that heads an        -/
/- argument in the pattern of some rule, nor is it a function headed by one  -/
/- that heads such a pattern.                                                -/
/- ------------------------------------------------------------------------- -/

/-- `smt_values`: recognizers of the constants of the theories. -/
initialize smt_values : IO.Ref (List (term → Bool)) ←
  IO.mkRef [fun tm => tm == .Const "T" bool_ty || tm == .Const "F" bool_ty]

/-- `smt_value tm` (smt.ml 925). -/
def smt_value (tm : term) : IO Bool := do
  return (← smt_values.get).any (fun p => p tm)

initialize smt_simp_net : IO.Ref (Nets.net gconv) ← IO.mkRef Nets.empty_net
initialize smt_simp_heads : IO.Ref (List String) ← IO.mkRef []
initialize smt_simp_ops : IO.Ref (List String) ← IO.mkRef []

/-- `smt_inert tm` (smt.ml 931-936). -/
def smt_inert (tm : term) : IO Bool := do
  if is_abs tm || (← smt_value tm) then return false
  match (strip_comb tm).1 with
  | .Const c _ =>
    return !(mem c (← smt_simp_heads.get) ||
             mem c (← smt_simp_ops.get) && can dest_fun_ty (type_of tm))
  | _ => return true

/-- extend_smt_convs's `inner`. -/
partial def convsInner (tm : term) : IO Unit := do
  let (h, args) := strip_comb tm
  match h with
  | .Const c _ => smt_simp_heads.modify (insert c)
  | _ => pure ()
  for a in args do convsInner a

/-- `extend_smt_convs convs` (smt.ml 938-952). -/
def extend_smt_convs (convs : List (term × ioconv)) : M Unit := do
  for (pat, conv) in convs do
    let (h, args) := strip_comb pat
    match h with
    | .Const c _ => smt_simp_ops.modify (insert c)
    | _ => pure ()
    for a in args do convsInner a
    smt_simp_net.set (← ExceptT.mk (net_of_conv pat conv (← smt_simp_net.get)))

/-- `extend_smt_rewrites ths` (smt.ml 954-957). -/
def extend_smt_rewrites (B : BoolThms) (ths : List thm) : M Unit := do
  let rws ← ths.foldrM (fun th acc => ExceptT.mk (mk_rewrites B false th acc)) []
  extend_smt_convs (← rws.mapM (fun th => do pure (← liftExcept (lhand (concl th)), REWR_CONV B th)))

/-- `extend_smt_values recognizer convs` (smt.ml 959-966).  OCaml turns
    `Division_by_zero` and `Match_failure` from a conversion into
    `Failure "evaluate"`; here those are errors of the same names. -/
def extend_smt_values (recognizer : term → Bool) (convs : List (term × ioconv)) : M Unit := do
  smt_values.modify (recognizer :: ·)
  extend_smt_convs (convs.map (fun (pat, conv) =>
    (pat, fun tm => do
      let vals ← smt_values.get
      if !((strip_comb tm).2.all (fun a => vals.any (fun p => p a))) then return .error ""
      match ← conv tm with
      | .error e =>
        if e == "Division_by_zero" || e.startsWith "Match_failure" then return .error "evaluate"
        else return .error e
      | .ok th => return .ok th)))

/-- `SMT_SIMP_CONV tm` (smt.ml 972). -/
def SMT_SIMP_CONV : ioconv := fun tm => do
  topDepthConvIO (REWRITES_CONV (← smt_simp_net.get)) tm

/-- SMT_SIMP_AT_CONV's `around tms tm` (fails if tm has none of the terms). -/
partial def simpAround (tms : List term) (tm : term) : M thm := do
  if mem tm tms then return REFL tm
  let th ← match tm with
    | .Comb f x => do
      match ← tryFail (do pure (some (← simpAround tms f))) (fun _ => pure none) with
      | some th => do
        let thx ← tryFail (simpAround tms x) (fun _ => pure (REFL x))
        liftExcept (MK_COMB th thx)
      | none => do liftExcept (AP_TERM f (← simpAround tms x))
    | .Abs v b => do liftExcept (ABS v (← simpAround tms b))
    | _ => throw ""
  let net ← smt_simp_net.get
  let th2 ← ExceptT.mk (tryConvIO (thencIO (REWRITES_CONV net) SMT_SIMP_CONV)
                          (← liftExcept (rand (concl th))))
  liftExcept (TRANS th th2)

/-- `SMT_SIMP_AT_CONV tms` (smt.ml 974-988). -/
def SMT_SIMP_AT_CONV (tms : List term) : ioconv :=
  tryConvIO (fun tm => (simpAround tms tm).run)

/- ------------------------------------------------------------------------- -/
/- The one-point rule. A formula such as !y. (?x. y = f x /\ P x) ==> Q y    -/
/- is of little use as it stands: the instances wanted have terms f a for y, -/
/- which need not occur anywhere. But it is equivalent to                    -/
/- !x. P x ==> Q (f x). Given a theorem with the variables vs to be          -/
/- instantiated, this returns such consequences of it. For each clause of    -/
/- the formula (the two directions of an equivalence count separately), the  -/
/- quantifiers that range over the clause are brought to the front:          -/
/- universal ones where the formula is to be true, existential ones where    -/
/- false. Then a variable that a hypothesis of the clause equates to a term  -/
/- is replaced by that term. The clauses where this does nothing are left    -/
/- out, as are those it makes trivial.                                       -/
/- ------------------------------------------------------------------------- -/

/-- SMT_UNWIND's `pull conv tm`. -/
partial def unwindPull (conv : ioconv) : ioconv := fun tm =>
  tryConvIO (thencIO conv (binderConvIO (unwindPull conv))) tm

mutual
/-- SMT_UNWIND's `pos`. -/
partial def unwindPosC (S : SmtThms) : ioconv := fun tm =>
  match tm with
  | .Comb (.Const "!" _) (.Abs _ _) => binderConvIO (unwindPosC S) tm
  | .Comb (.Comb (.Const "==>" _) _) _ =>
    thencIO (comb2ConvIO (randConvIO (unwindNegC S)) (unwindPosC S)) (unwindPull S.unwindPos) tm
  | .Comb (.Comb (.Const "\\/" _) _) _ =>
    thencIO (binopConvIO (unwindPosC S)) (unwindPull S.unwindPos) tm
  | .Comb (.Const "~" _) _ => thencIO (randConvIO (unwindNegC S)) (unwindPull S.unwindPos) tm
  | _ => pure (.ok (REFL tm))
/-- SMT_UNWIND's `neg`. -/
partial def unwindNegC (S : SmtThms) : ioconv := fun tm =>
  match tm with
  | .Comb (.Const "?" _) (.Abs _ _) => binderConvIO (unwindNegC S) tm
  | .Comb (.Comb (.Const "/\\" _) _) _ =>
    thencIO (binopConvIO (unwindNegC S)) (unwindPull S.unwindNeg) tm
  | .Comb (.Const "~" _) _ => thencIO (randConvIO (unwindPosC S)) (unwindPull S.unwindNeg) tm
  | _ => pure (.ok (REFL tm))
end

/-- SMT_UNWIND's `scan sign vs tm`: whether there is anything to do: a
    hypothesis that equates a variable to a term, in a formula that is to be
    true or false according to sign. -/
partial def unwindScan (sign : Bool) (vs : List term) (tm : term) : Bool :=
  match tm with
  | .Comb (.Const "~" _) p => unwindScan (!sign) vs p
  | .Comb (.Comb (.Const "==>" _) p) q =>
    if sign then unwindScan false vs p || unwindScan true vs q else false
  | .Comb (.Comb (.Const "\\/" _) p) q =>
    if sign then unwindScan true vs p || unwindScan true vs q else false
  | .Comb (.Comb (.Const "/\\" _) p) q =>
    if !sign then unwindScan false vs p || unwindScan false vs q else false
  | .Comb (.Const "!" _) (.Abs x p) => if sign then unwindScan sign (x :: vs) p else false
  | .Comb (.Const "?" _) (.Abs x p) => if !sign then unwindScan sign (x :: vs) p else false
  | .Comb (.Comb (.Const "=" _) l) r =>
    if !sign then mem l vs && !(vfree_in l r) || mem r vs && !(vfree_in r l) else false
  | _ => false

/-- SMT_UNWIND's `top vs tm`. -/
partial def unwindTop (vs : List term) (tm : term) : Bool :=
  match tm with
  | .Comb (.Comb (.Const "/\\" _) p) q => unwindTop vs p || unwindTop vs q
  | .Comb (.Comb (.Const "=" _) p) q =>
    if type_of p == bool_ty then
      unwindScan false vs p || unwindScan true vs q || unwindScan false vs q || unwindScan true vs p
    else unwindScan true vs tm
  | _ => unwindScan true vs tm

/-- SMT_UNWIND's `views th`. -/
partial def unwindViews (B : BoolThms) (th : thm) : Except String (List thm) := do
  let tm := concl th
  if is_conj tm then
    let v2 ← unwindViews B (← B.CONJUNCT2 th)
    let v1 ← unwindViews B (← B.CONJUNCT1 th)
    pure (v1 ++ v2)
  else if Bool.is_iff tm then
    let (th1, th2) ← B.EQ_IMP_RULE th
    pure [th1, th2]
  else pure [th]

/-- SMT_UNWIND's `unwind vs th`. -/
partial def unwindUnwind (vs : List term) (th : thm) : Except String (List term × thm) := do
  let pick (l : term) : Except String (term × term) := do
    let (a, b) ← dest_eq (← dest_neg l)
    if mem a vs && !(vfree_in a b) then pure (a, b)
    else if mem b vs && !(vfree_in b a) then pure (b, a)
    else throw ""
  match tryfind pick (sat_disjuncts (concl th)) with
  | .ok (x, t) => unwindUnwind (subtract vs [x]) (← INST [(t, x)] th)
  | .error _ => pure (vs, th)

/-- `SMT_UNWIND gv vs th` (smt.ml 1003-1074). -/
def SMT_UNWIND (B : BoolThms) (S : SmtThms) (gv : hol_type → IO term) (vs : List term)
    (th : thm) : M (List thm) := do
  if !(unwindTop vs (concl th)) then return []
  mapfilterM (fun th => do
    let th1 ← ExceptT.mk (convRuleIO (unwindPosC S) th)
    let ys ← (strip_forall (concl th1)).1.mapM (fun v => gv (type_of v))
    let (vs', th2) ← liftExcept (do unwindUnwind (vs ++ ys) (← B.SPECL ys th1))
    if vs'.length == vs.length + ys.length then throw ""
    let th3 ← ExceptT.mk (convRuleIO (thencIO S.unwindRefl SMT_SIMP_CONV) th2)
    if concl th3 == S.t then throw ""
    liftExcept (B.GENL (filter (fun v => vfree_in v (concl th3)) vs') th3))
   (← liftExcept (unwindViews B th))

/- ------------------------------------------------------------------------- -/
/- Which types can get new terms as instances are made? An instance of a     -/
/- formula has a new term for each subterm containing a quantified variable, -/
/- and new witnesses for any quantifier inside it that needs them. So this   -/
/- notes the types of all such things, for a formula under a quantifier that -/
/- is to be instantiated; "sign" is 1 if the formula is to be true, -1 if    -/
/- false, and 0 if it could be either.                                       -/
/-                                                                           -/
/- For a variable of any other type the terms of the original problem are    -/
/- the only possible instances, and so it suffices to try them all.          -/
/- ------------------------------------------------------------------------- -/

/-- `smt_growth st bvs sign tm` (smt.ml 1088-1105). -/
partial def smt_growth (st : smt_state) (bvs : List term) (sign : Int) (tm : term) : IO Unit := do
  let grows (ty : hol_type) : IO Unit := do
    if !(mem ty (← st.growing.get)) then st.growing.modify (ty :: ·)
  match tm with
  | .Comb (.Const "~" _) a => smt_growth st bvs (-sign) a
  | .Comb (.Comb (.Const "/\\" _) a) b | .Comb (.Comb (.Const "\\/" _) a) b => do
    smt_growth st bvs sign a; smt_growth st bvs sign b
  | .Comb (.Comb (.Const "==>" _) a) b => do
    smt_growth st bvs (-sign) a; smt_growth st bvs sign b
  | .Comb (.Const "!" _) (.Abs x b) => do
    if sign <= 0 then grows (type_of x)
    smt_growth st (x :: bvs) sign b
  | .Comb (.Const "?" _) (.Abs x b) => do
    if sign >= 0 then grows (type_of x)
    smt_growth st (x :: bvs) sign b
  | .Abs x b => smt_growth st (x :: bvs) 0 b
  | .Comb f x => do
    if bvs.any (fun v => vfree_in v tm) then grows (type_of tm)
    smt_growth st bvs 0 f; smt_growth st bvs 0 x
  | _ => pure ()

/- ------------------------------------------------------------------------- -/
/- For a lemma with type variables: the ways of instantiating them that give -/
/- its constants types with which they occur in the problem (constants that  -/
/- do not occur say nothing; [[]] if nothing is learnt).                     -/
/- ------------------------------------------------------------------------- -/

/-- smt_tyseeds's logical constants. -/
def tyseedsLogical : List String := ["/\\", "\\/", "==>", "~", "!", "?", "?!", "COND", "=", "@"]

/-- `smt_tyseeds st q` (smt.ml 1113-1128). -/
def smt_tyseeds (st : smt_state) (q : smt_quant) : IO (List (List (hol_type × hol_type))) := do
  let leaves ← st.leaves.get
  let consts := setify (find_terms (fun c =>
    is_const c && !(tyvars (type_of c)).isEmpty &&
    !(mem (match c with | .Const n _ => n | _ => "") tyseedsLogical)) (concl q.qthm))
  return consts.foldr (fun c seeds =>
    match c with
    | .Const name ty =>
      let occs := leaves.fold (fun tm _ acc =>
        match tm with
        | .Const name' ty' => if name' == name then insert ty' acc else acc
        | _ => acc) []
      let seeds' := setify (flat (seeds.map (fun tyin =>
        mapfilter (fun ty' => type_match ty ty' tyin) occs)))
      if seeds'.isEmpty || seeds'.length > 16 then seeds else seeds'
    | _ => seeds) [[]]

/- ------------------------------------------------------------------------- -/
/- A formula seen as a conjunction of clauses, each a list of literals: an   -/
/- equivalence counts as two implications.                                   -/
/- ------------------------------------------------------------------------- -/

/-- `smt_views tm` (smt.ml 1135-1140). -/
partial def smt_views (tm : term) : List (List term) :=
  match tm with
  | .Comb (.Comb (.Const "/\\" _) p) q => smt_views p ++ smt_views q
  | .Comb (.Comb (.Const "=" _) p) q =>
    if type_of p == bool_ty then
      [sat_disjuncts (match mk_imp p q with | .ok t => t | .error _ => tm),
       sat_disjuncts (match mk_imp q p with | .ok t => t | .error _ => tm)]
    else [sat_disjuncts tm]
  | _ => [sat_disjuncts tm]

/- ------------------------------------------------------------------------- -/
/- Find instances of a quantified formula or lemma, calling "found" on each  -/
/- new one with its generation and the instantiated theorem. Variables whose -/
/- types cannot get new terms are given every term of that type in turn.     -/
/- The others are found by matching patterns against the terms in the table  -/
/- of generation below the current bound. The matching is modulo the current -/
/- congruence closure (given by the functions find and members): a subterm   -/
/- of the pattern may match any member of the class of the corresponding     -/
/- subterm. If there are no patterns such variables are instead given every  -/
/- term of their type.                                                       -/
/-                                                                           -/
/- The function "truth" gives the value of a formula in the assignment (1    -/
/- true, -1 false, 0 not settled). An instance that is already true is not   -/
/- produced, since it would change nothing (it is found again in a later     -/
/- round if it is no longer true then), and a partial match is given up as   -/
/- soon as it makes true one literal of the formula seen as a clause.        -/
/-                                                                           -/
/- If "exhaust" is set, for the last resort, the patterns are instead the    -/
/- hypotheses of that clause, and the variables they leave are given the     -/
/- terms of the original problem; this is done only for the formulas of the  -/
/- problem and the theorems given to SMT (qenum), also when the latter have  -/
/- type variables, which are then instantiated to fit the terms, starting    -/
/- from the types at which their constants occur. There a variable that a    -/
/- hypothesis equates to a term is given that term, a variable of a function -/
/- type may also be given a function that is applied in the problem, and a   -/
/- variable with no candidate at all gets a term made up for the purpose.    -/
/- A variable that the formula uses only as a function may then be given     -/
/- the body of a quantified formula of the original problem as well: so P in -/
/- an induction scheme gets (\n. Q[n]) where (!n. Q[n]) is to be proved.     -/
/- ------------------------------------------------------------------------- -/

/-- smt_instances's logical constants. -/
def instLogical : List String := ["/\\", "\\/", "==>", "~", "!", "?", "?!", "COND"]

/-- A partial instance: the variables given term numbers, and the types. -/
abbrev Env := List (term × Nat) × List (hol_type × hol_type)

/-- What the local functions of smt_instances share. -/
structure InstCtx where
  B : BoolThms
  st : smt_state
  find : Nat → IO Nat
  members : Nat → IO (List Nat)
  truth : term → M Int
  exhaust : Bool
  owner : Int
  q : smt_quant
  found : Nat → thm → M Unit
  growing : List hol_type
  interp : List String
  commut : List String
  tTm : term
  fTm : term
  lits : List (term × List term)
  hfix : List term
  budget : IO.Ref Int
  maxDepth : Nat                        -- !smt_depth

namespace InstCtx

/-- `fixed v`. -/
def fixed (c : InstCtx) (v : term) : Bool :=
  let ty := type_of v
  ty == bool_ty || !(mem ty c.growing)

/-- `first i`: in the last resort only terms of the original problem are
    tried, one for each class. -/
def first (c : InstCtx) (i : Nat) : IO Bool := do
  if (← rd c.st.tgen i) != 0 then return false
  let tgen ← c.st.tgen.get
  return (← c.members i).all (fun j => tgen[j]! > 0 || j >= i)

/-- `operators ty tyin`: for a variable of a function type the functions
    applied in the problem are candidates in the last resort, though they
    are not terms of it in their own right: with the type instantiations
    that fit. -/
def operators (c : InstCtx) (ty : hol_type) (tyin : List (hol_type × hol_type)) :
    IO (List (Nat × List (hol_type × hol_type))) := do
  match ty with
  | .Tyapp "fun" _ =>
    let tused ← c.st.tused.get
    let tgen ← c.st.tgen.get
    return (← c.st.leaves.get).fold (fun tm k acc =>
      if tused[k]! || tgen[k]! > 0 then acc else
      let other (ty' : hol_type) :=
        if c.q.qpoly then
          match type_match ty ty' tyin with
          | .ok tyin' => (k, tyin') :: acc
          | .error _ => acc
        else if ty' == ty then (k, tyin) :: acc else acc
      match tm with
      | .Const cn ty' =>
        if mem cn instLogical || cn == "=" || cn == "@" || mem cn c.interp then acc
        else other ty'
      | .Var _ ty' => other ty'
      | _ => acc) []
  | _ => return []

/-- `bodies v`: the bodies of the quantified formulas of the original
    problem, by type: for a variable used only as a function, in the last
    resort. -/
def bodies (c : InstCtx) (v : term) : IO (List (hol_type × List Nat)) := do
  if c.exhaust && mem v c.q.qfuns then
    let tgen ← c.st.tgen.get
    let tab ← c.st.binders.get
    let mut acc : List (hol_type × List Nat) := []
    for b in tab.data do
      for (ty, l) in b do
        acc := (ty, filter (fun i => tgen[i]! == 0) (← l.get)) :: acc
    return acc
  else return []

/-- `all_of v`. -/
def all_of (c : InstCtx) (v : term) : M (List Nat) := do
  let st := c.st
  let ty := type_of v
  if ty == bool_ty then
    let fi ← smt_tid st c.fTm
    let ti ← smt_tid st c.tTm
    return [ti, fi]
  let l ← match (← st.bytype.get).find? ty with
    | some r => r.get
    | none => pure []
  let bs ← c.bodies v
  let ops2 := match assoc ty bs with | .ok x => x | .error _ => []
  let ops1 ← if c.fixed v || c.exhaust then do pure ((← c.operators ty []).map (·.1)) else pure []
  let ops := ops1 ++ ops2
  -- A type is not empty: if there is no term of it, make one up, unless
  -- instances may be found by matching and bring terms with them
  if l.isEmpty && ops.isEmpty && (c.fixed v || c.exhaust) then
    return [← smt_tid st (← smt_genvar st ty)]
  if c.fixed v then return l ++ ops
  if c.exhaust then
    let l' := (← filterM (fun i => do pure (← c.first i)) l) ++ ops
    if l'.isEmpty then return [← smt_tid st (← smt_genvar st ty)] else return l'
  let tgen ← st.tgen.get
  let d ← st.depth.get
  let res := filter (fun i => tgen[i]! < d) l
  if res.length != l.length then st.postponed.set true
  return res

/-- `candidates v tyin`: the terms that a variable may be given, each with
    the instantiation of types: for a lemma with type variables, any term of
    a type that is an instance of the variable's. -/
def candidates (c : InstCtx) (v : term) (tyin : List (hol_type × hol_type)) :
    M (List (Nat × List (hol_type × hol_type))) := do
  if !c.q.qpoly then return (← c.all_of v).map (fun i => (i, tyin))
  let ty := type_of v
  let bs ← c.bodies v
  let p3 := flat (bs.map (fun (ty', l) =>
    match type_match ty ty' tyin with
    | .ok tyin' => l.map (fun i => (i, tyin'))
    | .error _ => []))
  let p2 ← c.operators ty tyin
  let tab ← c.st.bytype.get
  let mut p1 : List (Nat × List (hol_type × hol_type)) := []
  for b in tab.data do
    for (ty', r) in b do
      match type_match ty ty' tyin with
      | .ok tyin' =>
        let l ← r.get
        -- itlist: the last first
        for i in l.reverse do
          if ← c.first i then p1 := (i, tyin') :: p1
      | .error _ => pure ()
  let tgen ← c.st.tgen.get
  let l := sort (fun (i, _) (j, _) => tgen[i]! <= tgen[j]!) p1 ++ p2 ++ p3
  -- If there is none, but the type is settled, make a term up
  if !l.isEmpty || (tyvars ty).any (fun tv => !(tyin.any (fun (_, tv') => tv' == tv))) then
    return l
  return [(← smt_tid c.st (← smt_genvar c.st (type_subst tyin ty)), tyin)]

/-- The substitution of an environment. -/
def subOf (c : InstCtx) (env : List (term × Nat)) (tyin' : List (hol_type × hol_type)) :
    IO (List (term × term)) := do
  let tterm ← c.st.tterm.get
  return env.map (fun (v, i) => (tterm[i]!, inst tyin' v))

/-- `finish (env,tyin) gens`. -/
def finish (c : InstCtx) (e : Env) (gens : List Nat) : M Unit := do
  let st := c.st
  let q := c.q
  let (env, tyin) := e
  let tyin' := setify (filter (fun (ty, ty') => ty != ty') tyin)
  let key : InstKey := (c.owner, q.qvars.map (fun v =>
    match assoc v env with | .ok i => Int.ofNat i | .error _ => -1), tyin')
  c.budget.modify (· - 1)
  if (← st.insts.get).contains key then return
  -- Not an instance at a type that is foreign to the problem: one of
  -- the formula's type variables left as it is, when no term has it
  let ok ← if tyin'.isEmpty && !q.qpoly then pure true
    else if q.qpoly then do
      let tvs := subtract (type_vars_in_term (concl q.qthm)) (tyin.map (·.2))
      if tvs.isEmpty then pure true else
      pure (subset tvs ((← st.bytype.get).fold (fun ty _ acc => union (tyvars ty) acc) []))
    else pure false
  if !ok then return
  let sub ← c.subOf env tyin'
  -- An instance that holds in the model already is of no use now
  if (← c.truth (← liftExcept (vsub sub (inst tyin' (concl q.qthm))))) == 1 then return
  st.insts.modify (·.insert key)
  let th ← liftExcept (INSTANTIATE ([], sub, tyin') q.qthm)
  -- The formulas instantiated are already simplified, so an
  -- instance needs simplifying only around terms put in that
  -- could give something to do
  let tms ← filterM (fun t => do pure !(← smt_inert t)) (sub.map (·.1))
  let th' ← if tms.isEmpty then pure th else do
    let th' ← ExceptT.mk (convRuleIO (SMT_SIMP_AT_CONV tms) th)
    -- The values that evaluation has produced are not to be
    -- put for variables in their turn
    let vals ← smt_values.get
    let isv (t : term) : Bool := vals.any (fun p => p t)
    for v in subtract (find_terms isv (concl th')) (find_terms isv (concl th)) do
      st.computed.modify (·.insert (TK.mk v))
    pure th'
  c.found (itlist max gens 0) th'

/-- `dead (env,tyin)`: a partial instance in which one of the literals is
    already true in the model cannot lead to an instance that fails there,
    and is given up. -/
def dead (c : InstCtx) (e : Env) : M Bool := do
  let (env, tyin) := e
  let tyin' := filter (fun (ty, ty') => ty != ty') tyin
  if !(tyin'.isEmpty || c.q.qpoly) then return false
  let sub ← c.subOf env tyin'
  for (l, vs) in c.lits do
    if vs.all (fun v => can (assoc v) env) then
      if (← c.truth (← liftExcept (vsub sub (inst tyin' l)))) == 1 then return true
  return false

/-- `enumerate vs e gens`: give values to the variables vs in all ways. -/
partial def enumerate (c : InstCtx) (vs : List term) (e : Env) (gens : List Nat) : M Unit := do
  match vs with
  | [] => c.finish e gens
  | v :: rest =>
    for (i, tyin') in ← c.candidates v e.2 do
      if !c.exhaust || (← c.budget.get) > 0 then
        let e' : Env := ((v, i) :: e.1, tyin')
        let go ← if rest.isEmpty && !c.exhaust then pure true else do pure !(← c.dead e')
        if go then
          let g ← rd c.st.tgen i
          c.enumerate rest e'
            ((if c.fixed v && !c.q.qpoly && !(c.exhaust && mem v c.q.qfuns) then g else g + 1) :: gens)

mutual
/-- `ematch pat i e k`: match pattern against term number i, modulo
    congruence. A variable is given the oldest term of the class, so that
    instances that are the same modulo congruence coincide: but not a truth
    value or a numeral, which could be simplified away with what is said
    about the term. Of the combinations in a class, those with the same
    classes of function and argument match in the same ways, so one of them
    is enough. -/
partial def ematch (c : InstCtx) (pat : term) (i : Nat) (e : Env) (k : Env → M Unit) : M Unit := do
  let (env, tyin) := e
  match pat with
  | .Var _ ty =>
    if mem pat c.q.qvars then
      tryFail (do
          let a ← liftExcept (assoc pat env)
          if (← c.find a) == (← c.find i) then k e)
        (fun _ => do
          match type_match ty (type_of (← rd c.st.tterm i)) tyin with
          | .ok tyin' =>
            let tterm ← c.st.tterm.get
            let vals ← smt_values.get
            let ms ← c.members i
            let i' := match ms.find? (fun j => !(vals.any (fun p => p tterm[j]!))) with
              | some j => j
              | none => i
            k ((pat, i') :: env, tyin')
          | .error _ => pure ())
    else c.ematchOther pat i e k
  | .Comb _ _ =>
    if isOpenComb pat then
      let seen ← IO.mkRef ([] : List (Nat × Nat))
      for j in ← c.members i do
        let j1 ← rd c.st.trator j
        if j1 >= 0 then
          let k2 ← c.find (← rd c.st.trand j).toNat
          let k1 ← c.find j1.toNat
          let key := (k1, k2)
          if !(mem key (← seen.get)) then
            seen.modify (key :: ·); c.ematch_comb pat j e k
    else c.ematchOther pat i e k
  | .Const cn ty =>
    if c.q.qpoly then
      for j in ← c.members i do
        match ← rd c.st.tterm j with
        | .Const c' ty' =>
          if c' == cn then
            match type_match ty ty' tyin with
            | .ok tyin' => k (env, tyin')
            | .error _ => pure ()
        | _ => pure ()
    else c.ematchOther pat i e k
  | _ => c.ematchOther pat i e k

/-- ematch's last case. -/
partial def ematchOther (c : InstCtx) (pat : term) (i : Nat) (e : Env) (k : Env → M Unit) :
    M Unit := do
  let j ← tryCatch (do pure (some (← smt_tid_old c.st pat)))
    (fun err => if err == notFound then pure none else throw err)
  match j with
  | some j => if (← c.find j) == (← c.find i) then k e
  | none => pure ()

/-- `ematch_comb pat j e k`: match a combination against the combination
    with number j itself, trying the arguments of a commutative operator
    both ways round. -/
partial def ematch_comb (c : InstCtx) (pat : term) (j : Nat) (e : Env) (k : Env → M Unit) :
    M Unit := do
  let j1 ← rd c.st.trator j
  if j1 >= 0 then
    let j1 := j1.toNat
    let jr := (← rd c.st.trand j).toNat
    match pat with
    | .Comb (.Comb op@(.Const cn _) pa) pb =>
      if mem cn c.commut && (← rd c.st.trator j1) >= 0 then
        let x := (← rd c.st.trand j1).toNat
        let y := jr
        c.ematch op (← rd c.st.trator j1).toNat e (fun e' => do
          c.ematch pa x e' (fun e'' => c.ematch pb y e'' k)
          c.ematch pa y e' (fun e'' => c.ematch pb x e'' k))
      else c.ematchPlain pat j1 jr e k
    | _ => c.ematchPlain pat j1 jr e k

/-- ematch_comb's last case. -/
partial def ematchPlain (c : InstCtx) (pat : term) (j1 jr : Nat) (e : Env) (k : Env → M Unit) :
    M Unit := do
  let pr ← liftExcept (rator pat)
  let pd ← liftExcept (rand pat)
  c.ematch pr j1 e (fun e' => c.ematch pd jr e' k)
end

/-- The terms listed under a head name. -/
def byheadOf (st : smt_state) (name : String) : IO (List Nat) := do
  return (← st.byhead.get).getD name []

/-- `matching pats e gens`: match the patterns in turn, then deal with any
    variables left. -/
partial def matching (c : InstCtx) (pats : List term) (e : Env) (gens : List Nat) : M Unit := do
  let st := c.st
  let q := c.q
  let env := e.1
  let vs := if !pats.isEmpty || q.qpoly && !c.exhaust then []
            else filter (fun v => !(can (assoc v) env)) q.qvars
  -- A complete instance is checked against the model when it turns out
  -- to be new, so not here as well (but in the last resort those that
  -- fail the check do not count against the budget)
  if pats.isEmpty && vs.isEmpty && !c.exhaust then return ← c.finish e gens
  if ← c.dead e then return
  match pats with
  | [] => c.enumerate vs e gens
  | p :: rest =>
    if c.exhaust && is_eq p then
      -- A negated equation among the hypotheses: only an instance that
      -- makes the two sides equal fails in the model, so match one
      -- side, then the other with a term in the same class
      let next (i : Nat) (e' : Env) : M Unit := do
        c.matching rest e' (((← rd st.tgen i) + 1) :: gens)
      let side (a b : term) : M Unit := do
        let avs := filter (fun v => vfree_in v a) q.qvars
        if avs.isEmpty then
          tryCatch (do let i ← smt_tid_old st a; c.ematch b i e (next i))
            (fun err => if err == notFound then pure () else throw err)
        else if avs.all (fun v => can (assoc v) env) && mem b q.qvars && !(can (assoc b) env) then
          -- The other side is a variable: give it this very term
          let tyin' := filter (fun (ty, ty') => ty != ty') e.2
          let sub ← c.subOf env tyin'
          let tm ← liftExcept (vsub sub (inst tyin' a))
          let g ← st.gen.get
          st.gen.set 1
          let i ← smt_tid st tm
          st.gen.set g
          c.ematch b i e (next i)
        else if is_comb a then
          match (strip_comb a).1 with
          | h@(.Const name _) | h@(.Var name _) =>
            if !(mem h q.qvars) then
              for i in ← byheadOf st name do
                if (← rd st.tgen i) < c.maxDepth then
                  c.ematch_comb a i e (fun e' => c.ematch b i e' (next i))
          | _ => pure ()
      let l ← liftExcept (lhand p)
      let r ← liftExcept (rand p)
      side l r; side r l
    else
      let h := (strip_comb p).1
      let h' ← match assoc h env with
        | .ok i => do pure (strip_comb (← rd st.tterm i)).1
        | .error _ => pure h
      let name := match h' with | .Const s _ | .Var s _ => s | _ => ""
      let fx := mem p c.hfix
      for i in ← byheadOf st name do
        let g ← rd st.tgen i
        if !fx && !c.exhaust && g >= (← st.depth.get) then st.postponed.set true
        else if g < c.maxDepth then
          c.ematch_comb p i e (fun e' => c.matching rest e' ((if fx then g else g + 1) :: gens))

/-- `start vs e gens`. -/
partial def start (c : InstCtx) (triggers : List (List term)) (vs : List term) (e : Env)
    (gens : List Nat) : M Unit := do
  match vs with
  | [] => for ps in triggers do c.matching ps e gens
  | v :: rest =>
    for i in ← c.all_of v do
      c.start triggers rest ((v, i) :: e.1, e.2) ((← rd c.st.tgen i) :: gens)

end InstCtx

/-- `smt_instances st (find,members) truth exhaust owner q found`
    (smt.ml 1170-1462). -/
def smt_instances (B : BoolThms) (S : SmtThms) (st : smt_state) (cc : SmtCC)
    (truth : term → M Int) (exhaust : Bool) (owner : Int) (q : smt_quant)
    (found : Nat → thm → M Unit) : M Unit := do
  let growing ← st.growing.get
  let interp ← smt_interpreted.get
  let fixed (v : term) : Bool := let ty := type_of v; ty == bool_ty || !(mem ty growing)
  -- Variables of types with finitely many terms are given all of them,
  -- except those in hypotheses usable as patterns, which are matched.
  -- The rest of the plan depends only on the formula and on which
  -- variables those are, and is kept from one round to the next
  let fixedvs := if q.qpoly then [] else filter fixed q.qvars
  let plan ← match (← st.plans.get)[(owner, exhaust)]? with
    | some (fvs, plan) => if fvs == fixedvs then pure (some plan) else pure none
    | none => pure none
  let (lits, hfix, triggers) ← match plan with
    | some p => pure p
    | none => do
      -- The literals of the formula seen as a clause, with their variables
      let lits := (sat_disjuncts (concl q.qthm)).map (fun l =>
        (l, filter (fun v => vfree_in v l) q.qvars))
      -- Its hypotheses, i.e. its negated atoms with variables: those usable
      -- as patterns (see smt_triggers), and equations between terms. An
      -- instance fails in the model only if its hypotheses are true there,
      -- and for the first kind that means they match terms that exist (or
      -- it is likely enough), so matching finds what is needed
      let negs := mapfilter (fun ((l, vs) : term × List term) =>
        if vs.isEmpty then .error "" else dest_neg l) lits
      let usable (a : term) : Bool :=
        mem a q.qpats &&
        (match (strip_comb a).1 with
         | .Const cn _ => !(mem cn instLogical || cn == "=" || !q.qenum && mem cn interp)
         | _ => true)
      let equation (a : term) : Bool :=
        is_eq a && (match rand a with | .ok r => type_of r != bool_ty | .error _ => false)
      let hyps := filter usable negs
      let eqs := filter equation negs
      let hfix := filter (fun a => fixedvs.any (fun v => vfree_in v a)) hyps
      let need := subtract q.qvars fixedvs
      let triggers ← if exhaust then
          -- In the last resort match all the hypotheses, with terms of any
          -- generation, and also try all the terms of the original problem
          -- for the variables (as many as the budget allows)
          if !q.qenum then pure [] else
          pure (mapfilter (fun (view : List term) => do
            let negs := mapfilter (fun l =>
              if q.qvars.any (fun v => vfree_in v l) then dest_neg l else .error "") view
            let hs := filter (fun a => mem a hyps || mem a eqs || usable a || equation a) negs
            if hs.isEmpty then .error "" else pure hs) (smt_views (concl q.qthm)) ++ [[]])
        else do
          let tss ← if need.isEmpty && !q.qpoly then pure [[]] else do
            let ts ← smt_triggers (!q.qenum) q.qpats need
            if ts.isEmpty && !q.qpoly then pure [[]] else pure ts
          pure (tss.map (fun ps => hfix ++ ps))
      st.plans.modify (·.insert (owner, exhaust) (fixedvs, (lits, hfix, triggers)))
      pure (lits, hfix, triggers)
  let c : InstCtx := { B, st, find := cc.find, members := cc.members, truth, exhaust, owner, q,
                       found, growing, interp, commut := ← smt_commutative.get,
                       tTm := S.t, fTm := S.f, lits, hfix, budget := ← IO.mkRef 1000,
                       maxDepth := ← smt_depth.get }
  let vs := filter (fun v => !(hfix.any (fun a => vfree_in v a))) fixedvs
  let tyseeds ← if exhaust && q.qpoly then smt_tyseeds st q else pure [[]]
  for tyin in (if tyseeds == [[]] then tyseeds else tyseeds ++ [[]]) do
    c.start triggers vs ([], tyin) []

/- ------------------------------------------------------------------------- -/
/- The last resort of all, when even that finds nothing: instances as in     -/
/- resolution. Where a positive literal of one quantified formula and a      -/
/- negative literal of another (both seen as clauses, and "active" lists the -/
/- formulas with their owners) are atoms that can be unified, both formulas  -/
/- are instantiated accordingly, with an arbitrary term for any variable     -/
/- left over. Unlike matching, this can give instances with terms that have  -/
/- not arisen: from P(f x) and ~P y, the instance of the latter with f a.    -/
/- ------------------------------------------------------------------------- -/

/-- smt_unify's logical constants. -/
def unifyLogical : List String := ["/\\", "\\/", "==>", "~", "!", "?", "?!", "COND", "="]

/-- An entry of smt_unify's `cls`: the index of its formula in `active`
    (OCaml compares the formulas physically), the owner, the formula and
    `fix`, the types, the variables, the usable atoms and the equated
    variables. -/
structure UnifyCl where
  idx : Nat
  owner : Int
  q : smt_quant
  fix : Bool
  tyin : List (hol_type × hol_type)
  vs : List term
  ats : List (Bool × term)
  eqd : List (term × term)

/-- `smt_unify st truth active add` (smt.ml 1474-1574). -/
def smt_unify (st : smt_state) (truth : term → M Int) (active : List (Int × smt_quant × Bool))
    (add : Bool → Nat → thm → M Unit) : M Unit := do
  let interp ← smt_interpreted.get
  let atoms (q : smt_quant) : List (Bool × term) :=
    mapfilter (fun l => do
      let pos := !(is_neg l)
      let a ← if pos then pure l else dest_neg l
      if !(mem a q.qpats) then throw ""
      match (strip_comb a).1 with
      | .Const cn _ => if !(mem cn unifyLogical || mem cn interp) then pure (pos, a) else throw ""
      | h@(.Var _ _) => if !(mem h q.qvars) then pure (pos, a) else throw ""
      | _ => throw "")
     (flat (smt_views (concl q.qthm)))
  -- A variable that a hypothesis equates to a term is best given it
  let equated (q : smt_quant) : List (term × term) :=
    mapfilter (fun l => do
      let (x, t) ← dest_eq (← dest_neg l)
      if mem x q.qvars && !(vfree_in x t) then pure (x, t)
      else if mem t q.qvars && !(vfree_in t x) then pure (t, x)
      else throw "")
     (flat (smt_views (concl q.qthm)))
  -- An arbitrary term of a type: the first of the original problem, or
  -- one made up (and kept as such a term)
  let arbs ← IO.mkRef ([] : List (hol_type × term))
  let arb (ty : hol_type) : IO term := do
    match assoc ty (← arbs.get) with
    | .ok tm => return tm
    | .error _ =>
      let l0 ← match (← st.bytype.get).find? ty with
        | some r => r.get
        | none => pure []
      let tgen ← st.tgen.get
      let l := filter (fun i => tgen[i]! == 0) l0
      let tm ← match l.getLast? with
        | none => do let v ← smt_genvar st ty; let _ ← smt_tid st v; pure v
        | some i => rd st.tterm i
      arbs.modify ((ty, tm) :: ·); return tm
  -- Terms made here are not terms of the original problem
  let tid (tm : term) : IO Nat := do
    let g ← st.gen.get
    st.gen.set 1
    let i ← smt_tid st tm
    st.gen.set g; return i
  let count ← IO.mkRef (0 : Nat)
  let inst1 (c : UnifyCl) (tyin : List (hol_type × hol_type)) (vs tms : List term) :
      M Unit := do
    let ids ← tms.mapM (fun t => (tid t : IO Nat))
    let key : InstKey := (c.owner, ids.map Int.ofNat, setify tyin)
    if !((← st.insts.get).contains key) && (← count.get) < 300 then
      let sub := tms.zip vs
      if (← truth (← liftExcept (vsub sub (inst tyin (concl c.q.qthm))))) != 1 then
        st.insts.modify (·.insert key)
        count.modify (· + 1)
        let th ← ExceptT.mk (convRuleIO SMT_SIMP_CONV
                   (← liftExcept (INSTANTIATE ([], sub, tyin) c.q.qthm)))
        let tgen ← st.tgen.get
        add c.fix (1 + itlist (fun i m => max tgen[i]! m) ids 0) th
  -- Each formula with its variables, usable atoms and equated variables;
  -- one with type variables in each way that fits the problem
  let mut cls : List UnifyCl := []
  let mut idx := 0
  for (owner, q, fix) in active do
    let ats := atoms q
    let eqd := equated q
    let seeds ← if q.qpoly then smt_tyseeds st q else pure [[]]
    let these := mapfilter (fun (tyin : List (hol_type × hol_type)) =>
      if !(subset (type_vars_in_term (concl q.qthm)) (tyin.map (·.2))) then .error "" else
      let tyin' := filter (fun (x, y) => x != y) tyin
      .ok { idx, owner, q, fix, tyin := tyin', vs := q.qvars.map (inst tyin'),
            ats := ats.map (fun (p, a) => (p, inst tyin' a)),
            eqd := eqd.map (fun (x, t) => (inst tyin' x, inst tyin' t)) : UnifyCl }) seeds
    cls := cls ++ these
    idx := idx + 1
  for c1 in cls do
    for c2 in cls do
      for (p1, a1) in c1.ats do
        if p1 then
          for (p2, a2) in c2.ats do
            if !p2 && !(c1.idx == c2.idx && a1 == a2) then
              tryFail (do
                let vs2' ← c2.vs.mapM (fun v => smt_genvar st (type_of v))
                let ren := vs2'.zip c2.vs
                let (_, ins, _) ← ExceptT.mk (Drule.term_unify (c1.vs ++ vs2') a1
                                    (← liftExcept (vsub ren a2)))
                let eqd := c1.eqd ++ (← liftExcept (c2.eqd.mapM (fun (x, t) => do
                  pure (← vsub ren x, ← vsub ren t))))
                let allv := c1.vs ++ vs2'
                let rec fill (n : Nat) (tm : term) : M term := do
                  let tm' ← liftExcept (vsub ins tm)
                  let us := intersect (frees tm') allv
                  let theta ← us.mapM (fun u => do
                    match n with
                    | m + 1 =>
                      if can (assoc u) eqd then
                        pure (← fill m (← liftExcept (assoc u eqd)), u)
                      else pure (← arb (type_of u), u)
                    | 0 => pure (← arb (type_of u), u))
                  liftExcept (vsub theta tm')
                let t1 ← c1.vs.mapM (fill 3)
                inst1 c1 c1.tyin c1.vs t1
                let t2 ← vs2'.mapM (fill 3)
                inst1 c2 c2.tyin c2.vs t2)
                (fun _ => pure ())

/- ------------------------------------------------------------------------- -/
/- Deal with the quantified formulas among the relevant atoms, and with the  -/
/- general lemmas, returning what is to be asserted as a list of items       -/
/- (generation,literal hypotheses,whether to fix them,theorem).              -/
/- ------------------------------------------------------------------------- -/

/-- An item to assert: generation, literal hypotheses, whether to fix them,
    theorem. -/
abbrev Item := Nat × List term × Bool × thm

/-- `smt_quantifiers st cc truth exhaust atoms` (smt.ml 1582-1651). -/
def smt_quantifiers (B : BoolThms) (S : SmtThms) (st : smt_state) (cc : SmtCC)
    (truth : term → M Int) (exhaust : Bool) (atoms : List (Nat × Bool)) : M (List Item) := do
  let s := st.sat
  let results ← IO.mkRef ([] : List Item)
  let count ← IO.mkRef (← st.nlemmas.get)
  let add (fix : Bool) (g : Nat) (th : thm) : M Unit := do
    count.modify (· + 1)
    if (← count.get) > st.limit then throw "too many instances"
    results.modify ((g, hyp th, fix, th) :: ·)
  let active ← IO.mkRef ([] : List (Int × smt_quant × Bool))
  let instances (owner : Int) (q : smt_quant) (fix : Bool) : M Unit := do
    if exhaust && q.qenum then active.modify ((owner, q, fix) :: ·)
    smt_instances B S st cc truth exhaust owner q (add fix)
  let gv := smt_genvar st
  for (v, b) in atoms do
    let tm ← rd s.vterm v
    if is_forall tm || is_exists tm then
      if is_forall tm == b then
        let q ← match (← st.quants.get)[v]? with
          | some q => pure q
          | none => do
            let (vs, th) ← SMT_BODY B S gv (← if b then pure tm else liftExcept (mk_neg tm))
            -- What the one-point rule gives is asserted as a formula
            -- in its own right
            for th' in ← SMT_UNWIND B S gv vs th do
              let g ← rd st.tgen (← smt_tid st tm)
              results.modify ((g, hyp th', true, th') :: ·)
            let th ← ExceptT.mk (convRuleIO SMT_SIMP_CONV th)
            let q := smt_quant_of false th vs
            -- Skolem functions for the witnesses that instances will
            -- need, which count as terms of the problem
            let (rules, sks) ← SMT_SKOLEM B S gv vs th
            for (k, r) in rules do
              st.rules.modify (fun h => h.insert k (r :: h.getD k []))
            st.skolems.modify (sks ++ ·)
            for (f, _) in sks do let _ ← smt_rator_tid st f
            smt_growth st [] (if b then 1 else -1) tm
            st.quants.modify (·.insert v q); pure q
        instances (Int.ofNat v) q true
      else if !((← st.insts.get).contains (Int.ofNat v, [], [])) then
        st.insts.modify (·.insert (Int.ofNat v, [], []))
        -- The witness: by a Skolem function if the formula is an instance
        -- of the left-hand side of a rule, and otherwise a new variable
        let rs ← st.rules.get
        let cands := rs.getD (smt_rule_key [] tm) [] ++ rs.getD "" []
        let (g, fix, th) ← tryFail (Sat.tryfindM (fun ((xs, eq) : List term × thm) => do
            let pat ← liftExcept (lhand (concl eq))
            let i ← ExceptT.mk (Drule.term_match (subtract (frees pat) xs) pat tm)
            let (_, _, tyin) := i
            if tyin.any (fun (ty, ty') => ty != ty') then throw ""
            let eq' ← liftExcept (INSTANTIATE i eq)
            if is_exists tm then pure (tm, true, ← liftExcept (do EQ_MP eq' (← ASSUME tm)))
            else
              let g ← liftExcept (mk_neg tm)
              pure (g, true, ← liftExcept (do EQ_MP (← AP_TERM S.negTm eq') (← ASSUME g))))
            cands)
          (fun _ => do
            let (w, (g, th)) ← SMT_WITNESS B S gv tm
            st.skolems.modify (w :: ·)
            if can dest_fun_ty (type_of w.1) then let _ ← smt_rator_tid st w.1
            pure (g, false, th))
        let gn ← rd st.tgen (← smt_tid st tm)
        results.modify ((gn, [g], fix, th) :: ·)
  let mut n : Int := 0
  for q in ← st.lemmas.get do
    n := n - 1; instances n q false
  if exhaust && (← results.get).isEmpty then
    smt_unify st truth (← active.get).reverse add
  results.get

/- ------------------------------------------------------------------------- -/
/- Lemmas that are always available. These are used by matching patterns in  -/
/- them against the terms that arise (never by trying every term), and their -/
/- type variables may be instantiated too. So e.g. |- !x y. FST(x,y) = x is  -/
/- instantiated for each pair (x,y) that turns up. This is a simple way of   -/
/- supporting a theory when a few such instances are all that is needed.     -/
/- What the one-point rule gives for a lemma is used as a further lemma.     -/
/- ------------------------------------------------------------------------- -/

/-- smt_lemma_quants's `split`. -/
partial def lemmaSplit (B : BoolThms) (th : thm) : Except String (List thm) := do
  let th' ← B.SPEC_ALL th
  if is_conj (concl th') then do
    let parts ← (B.CONJUNCTS th').mapM (lemmaSplit B)
    pure (flat parts)
  else pure [th']

/-- `smt_lemma_quants gv th` (smt.ml 1662-1675). -/
def smt_lemma_quants (B : BoolThms) (S : SmtThms) (gv : hol_type → IO term) (th : thm) :
    M (List smt_quant) := do
  let quant (th : thm) : M smt_quant := do
    let th' ← liftExcept (B.GEN_ALL th)
    let vs ← (strip_forall (concl th')).1.mapM (fun v => gv (type_of v))
    let th2 ← ExceptT.mk (convRuleIO SMT_SIMP_CONV (← liftExcept (B.SPECL vs th')))
    pure (smt_quant_of true th2 vs)
  let parts ← (← liftExcept (lemmaSplit B th)).mapM (fun th => do
    let q ← quant th
    let more ← (← SMT_UNWIND B S gv q.qvars q.qthm).mapM quant
    pure (q :: filter (fun q' => !q'.qvars.isEmpty) more))
  pure (flat parts)

/- ------------------------------------------------------------------------- -/
/- The lemmas, and the index beyond those of all their variables: the        -/
/- variables put for the quantified variables of each lemma are numbered on  -/
/- from those of the lemmas before, and apart from any in the lemma itself.  -/
/- ------------------------------------------------------------------------- -/

initialize smt_lemmas : IO.Ref (List smt_quant) ← IO.mkRef []

initialize smt_lemma_index : IO.Ref Int ← IO.mkRef 1

/-- `extend_smt_lemmas ths` (smt.ml 1687-1692). -/
def extend_smt_lemmas (B : BoolThms) (ths : List thm) : M Unit := do
  let S ← getSmtThms
  for th in ths do
    let next ← IO.mkRef (max (← smt_lemma_index.get) (genvar_index [concl th]))
    let gv (ty : hol_type) : IO term := do
      let n ← next.get
      next.set (n + 1); return mk_genvar n ty
    let qs ← smt_lemma_quants B S gv th
    smt_lemmas.modify (· ++ qs)
    smt_lemma_index.set (← next.get)

/- ------------------------------------------------------------------------- -/
/- Theory solvers. A solver is given a function mapping a term to a          -/
/- representative of its class under congruence closure, and the literals    -/
/- that currently hold. It returns theorems of the form A |- p where each    -/
/- hypothesis in A is one of those literals or an equation between terms     -/
/- with the same representative: a refutation A |- F, or something else it   -/
/- wants taken into account, e.g. a case split |- x = y \/ x < y \/ y < x.   -/
/- It should return nothing if the literals look consistent to it. If it     -/
/- fails, it is taken to have given up on these literals: the search goes    -/
/- on, but should nothing else refute them, SMT fails saying so.             -/
/- ------------------------------------------------------------------------- -/

/-- A theory solver: `(term->term) -> term list -> thm list` in OCaml; the
    representative function runs in IO here. -/
abbrev SmtSolver := (term → IO term) → List term → M (List thm)

initialize smt_theories : IO.Ref (List (String × SmtSolver)) ← IO.mkRef []

/- ------------------------------------------------------------------------- -/
/- The check made on each full assignment. The relevant atoms are closed     -/
/- under congruence; unless that gives a contradiction, each theory solver   -/
/- in turn is tried until one produces a clause not already present. If none -/
/- does, quantified formulas are instantiated, raising the bound on the      -/
/- generations of terms used (up to smt_depth) if that gives nothing, and    -/
/- as a last resort trying all the terms of the original problem.            -/
/- ------------------------------------------------------------------------- -/

initialize smt_times : IO.Ref (List (String × Float)) ← IO.mkRef []

/-- `smt_time name f x` (smt.ml 1724-1733): `f x`, timed when smt_verbose
    is set (OCaml's Sys.time is CPU time; this is the monotonic clock). -/
def smt_time {α : Type} (name : String) (x : M α) : M α := do
  if !(← smt_verbose.get) then return ← x
  let t0 ← IO.monoNanosNow
  let finish : IO Unit := do
    let t := (Float.ofNat ((← IO.monoNanosNow) - t0)) / 1.0e9
    let ts ← smt_times.get
    let t' := match assoc name ts with | .ok v => v | .error _ => 0.0
    smt_times.set ((name, t + t') :: filter (fun (n, _) => n != name) ts)
  tryCatch (do let y ← x; finish; pure y) (fun e => do finish; throw e)

/-- `smt_final st ()` (smt.ml 1735-1830). -/
partial def smt_final (B : BoolThms) (SS : SatThms) (S : SmtThms) (st : smt_state) (_ : Unit) : M Bool := do
  let s := st.sat
  st.nchecks.modify (· + 1)
  let vars ← smt_time "relevancy" (smt_relevant st)
  let vkind ← st.vkind.get
  let atoms := filter (fun (v, _) => vkind[v]! == 0) vars
  let vterm ← s.vterm.get
  let lits ← liftExcept (atoms.mapM (fun (v, b) =>
    if b then pure vterm[v]! else mk_neg vterm[v]!))
  let cc ← smt_time "congruence" (smt_cc B S st vars)
  let discharge (th : thm) : M thm :=
    (hyp th).foldrM (fun h th => do
      if mem h lits || !(is_eq h) then pure th else
      tryFail (do
          let l ← liftExcept (lhand h)
          let r ← liftExcept (rand h)
          liftExcept (PROVE_HYP (← cc.prove_eq l r) th))
        (fun _ => pure th)) th
  let gaveup ← IO.mkRef ""
  let theory (p : String × SmtSolver) : M (List Item) := do
    let (name, solver) := p
    let ths ← tryFail (smt_time name (solver cc.rep lits))
      (fun msg => do gaveup.set (name ++ ": " ++ msg); pure [])
    let ths ← filterM (smt_isnew SS st) (← ths.mapM discharge)
    if ths.isEmpty then throw "" else pure (ths.map (fun th => (0, hyp th, true, th)))
  -- The value of a formula in the assignment: 1 if true, -1 if false and 0
  -- if not settled by the relevant atoms and the equalities among terms
  let rel : Std.HashMap Nat Bool := vars.foldl (fun h (v, b) => h.insert v b) {}
  let find := cc.find
  let atom (tm : term) : M Int := do
    let lo ← tryCatch (do pure (some (← smt_lit_old st tm)))
      (fun e => if e == notFound then pure none else throw e)
    match lo.bind (fun l => rel[l >>> 1]?) with
    | some b => return (if b == ((lo.getD 0) &&& 1 == 0) then 1 else -1)
    | none =>
      match tm with
      | .Comb (.Comb (.Const "=" _) l) r =>
        tryCatch (do
            if (← find (← smt_tid_old st l)) == (← find (← smt_tid_old st r)) then pure 1
            else pure 0)
          (fun e => if e == notFound then pure 0 else throw e)
      | _ => return 0
  let rec truth (tm : term) : M Int := do
    match tm with
    | .Const "T" _ => return 1
    | .Const "F" _ => return -1
    | .Comb (.Const "~" _) p => return - (← truth p)
    | .Comb (.Comb (.Const "/\\" _) p) q => do
      let b ← truth q; let a ← truth p; return min a b
    | .Comb (.Comb (.Const "\\/" _) p) q => do
      let b ← truth q; let a ← truth p; return max a b
    | .Comb (.Comb (.Const "==>" _) p) q => do
      let b ← truth q; let a ← truth p; return max (-a) b
    | .Comb (.Comb (.Const "=" _) p) q =>
      if type_of p == bool_ty then
        let a ← truth p
        let b ← truth q
        if a == 0 || b == 0 then atom tm else if a == b then return 1 else return -1
      else atom tm
    | _ => atom tm
  let maxd ← smt_depth.get
  let rec quantifiers (fuel : Nat) : M (List Item) := do
    st.postponed.set false
    let l ← smt_time "quantifiers" (smt_quantifiers B S st cc truth false atoms)
    if !l.isEmpty then return l
    let more ← do pure ((← st.postponed.get) && (← st.depth.get) < maxd)
    match fuel, more with
    | f + 1, true => st.depth.modify (· + 1); quantifiers f
    | _, _ =>
      let l ← smt_time "enumeration" (smt_quantifiers B S st cc truth true atoms)
      if !l.isEmpty then return l else throw ""
  -- A Boolean argument with no value is made relevant, once; if that does
  -- not give it a value, carry on without one
  let open_new := subtract cc.open_bools (← st.opened.get)
  tryFail (do
      let l ← if !cc.contr.isEmpty then pure (cc.contr.map (fun th => (0, hyp th, true, th)))
              else if !open_new.isEmpty then pure [] else
              tryFail (Sat.tryfindM theory (← smt_theories.get)) (fun _ => quantifiers (maxd + 1))
      -- The limit is on the clauses from all these sources together (the
      -- instances are also counted while they are made, in smt_quantifiers,
      -- so that no more are made than can be used)
      if (← st.nlemmas.get) + Int.ofNat l.length > st.limit then throw "too many instances"
      sat_backtrack s 0
      for tm in open_new do
        let fl ← st.forced.get
        st.forced.set ((← smt_lit SS st tm) :: fl)
        st.opened.modify (tm :: ·)
      for (g, gs, fix, th) in l.reverse do
        if ← smt_trace.get then Printer.print_thm th; IO.println ""
        st.gen.set g; smt_assert B SS st gs fix th
      st.gen.set 0
      st.nlemmas.modify (· + Int.ofNat l.length)
      pure true)
    (fun msg => do
      if msg == "too many instances" then throw msg
      let gu ← gaveup.get
      if gu != "" then throw ("gave up (" ++ gu ++ ")")
      if ← smt_trace.get then
        IO.println ("SMT: no more to do (" ++ msg ++ "); literals:")
        for tm in lits do Printer.print_term tm; IO.println ""
      pure false)

/- ------------------------------------------------------------------------- -/
/- The main rule, with a given limit on the clauses that may be added during -/
/- the search (instances of quantified formulas and of lemmas, and what the  -/
/- theory solvers return); SMT is this with the limit smt_max_instances. A   -/
/- small limit gives an attempt that either succeeds soon or gives up.       -/
/- ------------------------------------------------------------------------- -/

/-- SMT_PRESIMP_CONV's `is_term_cond`. -/
def is_term_cond (tm : term) : Bool := Classic.is_cond tm && type_of tm != bool_ty

/-- SMT_PRESIMP_CONV's `conds`. -/
partial def presimpConds (S : SmtThms) : ioconv := fun tm => do
  let conds := presimpConds S
  match tm with
  | .Comb (.Const "~" _) _ => randConvIO conds tm
  | .Comb (.Comb (.Const "/\\" _) _) _ | .Comb (.Comb (.Const "\\/" _) _) _
  | .Comb (.Comb (.Const "==>" _) _) _ => binopConvIO conds tm
  | .Comb (.Comb (.Const "=" _) l) _ =>
    if type_of l == bool_ty then binopConvIO conds tm else other conds tm
  | .Comb (.Const "!" _) (.Abs _ _) | .Comb (.Const "?" _) (.Abs _ _) => binderConvIO conds tm
  | _ => other conds tm
where
  other (conds : ioconv) (tm : term) : IO (Except String thm) := ExceptT.run do
    if Classic.is_cond tm && !(is_term_cond tm) then
      ExceptT.mk (comb2ConvIO (binopConvIO conds) conds tm)
    else if can (find_term is_term_cond) tm then
      let th ← ExceptT.mk (S.condsElim tm)
      let tm' ← liftExcept (rand (concl th))
      if tm' == tm then pure th else liftExcept (TRANS th (← ExceptT.mk (conds tm')))
    else pure (REFL tm)

/-- `SMT_PRESIMP_CONV` (smt.ml 1846-1868). -/
def SMT_PRESIMP_CONV (S : SmtThms) : ioconv := fun tm => ExceptT.run do
  let th ← ExceptT.mk (SMT_SIMP_CONV tm)
  let tm' ← liftExcept (rand (concl th))
  if can (find_term is_term_cond) tm' then liftExcept (TRANS th (← ExceptT.mk (presimpConds S tm')))
  else pure th

/-- `GEN_SMT limit ths tm` (smt.ml 1870-1914). -/
def GEN_SMT (B : BoolThms) (limit : Int) (ths : List thm) (tm : term) : M thm := do
  let SS ← getSatThms
  let S ← getSmtThms
  let st ← smt_create limit
  st.lemmas.set (← smt_lemmas.get)
  let li ← smt_lemma_index.get
  st.fresh.set (itlist (fun th n => max n (genvar_index (concl th :: hyp th))) ths
                  (max li (genvar_index [tm])))
  for th in ths do
    let th0 ← ExceptT.mk (convRuleIO (SMT_PRESIMP_CONV S) (← liftExcept (B.GEN_ALL th)))
    -- A fact such as |- inv(&1) = &1 that evaluates to T is kept as it
    -- is, for the sake of the terms in it
    let th' := if concl th0 == S.t && !(can (find_term is_abs) (concl th)) then th else th0
    if (type_vars_in_term (concl th')).isEmpty || !(hyp th').isEmpty then
      smt_assert B SS st [] false th'
    else
      let qs ← smt_lemma_quants B S (smt_genvar st) th'
      st.lemmas.modify (fun ls => qs.map (fun q => { q with qenum := true }) ++ ls)
  smt_assert B SS st [] false
    (← ExceptT.mk (convRuleIO (SMT_PRESIMP_CONV S) (← liftExcept (do ASSUME (← mk_neg tm)))))
  let s := st.sat
  let report : IO Unit := do
    if ← smt_verbose.get then
      IO.print s!"SMT: {← s.nvars.get} variables, {← s.nclauses.get} clauses, {← s.ndecisions.get} decisions, {← s.nconflicts.get} conflicts, {← st.nchecks.get} checks, {← st.nlemmas.get} lemmas, {← st.nterms.get} terms\n"
      for (n, t) in (← smt_times.get).reverse do
        IO.print s!"  {n} {t}"
      IO.println ""
  smt_times.set []; smt_branches.set 0
  let k ← tryCatch (smt_time "search" (sat_solve s (smt_final B SS S st)))
    (fun msg => do
      report
      if msg == notFound then throw msg
      throw (if msg == "satisfiable" then "SMT: no proof found" else "SMT: " ++ msg))
  let pth ← smt_time "proof" (sat_prove B SS s k)
  let chosen ← liftExcept ((← st.skolems.get).foldlM (fun th w => B.CHOOSE w th) pth)
  let th ← liftExcept (Classic.CCONTR B S.ccontrPth S.ccontrP tm chosen)
  report
  if subset (hyp th) (unions (ths.map hyp)) then pure th
  else throw "SMT: unexpected hypotheses in result"

/-- `SMT ths tm = GEN_SMT (!smt_max_instances) ths tm` (smt.ml 1916). -/
def SMT (B : BoolThms) (ths : List thm) (tm : term) : M thm := do
  GEN_SMT B (← smt_max_instances.get) ths tm

/- ------------------------------------------------------------------------- -/
/- Functions given by abstractions, which are otherwise just atomic terms:   -/
/- a true equation f = (\x. t[x]) yields !x. f x = t[x], and a false one     -/
/- ?x. ~(f x = t[x]).                                                        -/
/- ------------------------------------------------------------------------- -/

/-- `SMT_FUNCTIONS rep lits` (smt.ml 1924-1935), with its theorem `pth` and
    FUN_EQ_THM. -/
def SMT_FUNCTIONS (B : BoolThms) (pth FUN_EQ_THM : thm) : SmtSolver := fun _ lits =>
  mapfilterM (fun lit => do
    let (l, r) ← liftExcept (dest_eq (← if is_neg lit then liftExcept (rand lit) else pure lit))
    if !(is_abs l || is_abs r) then throw ""
    let th ← liftExcept (if is_neg lit then do B.MP (← B.ISPECL [l, r] pth) (← ASSUME lit)
                         else do EQ_MP (← B.ISPECL [l, r] FUN_EQ_THM) (← ASSUME lit))
    ExceptT.mk (convRuleIO SMT_SIMP_CONV th)) lits

/- ------------------------------------------------------------------------- -/
/- Tactics.                                                                  -/
/- ------------------------------------------------------------------------- -/

/-- `SMT_TAC ths` (smt.ml 1873). -/
def SMT_TAC (B : BoolThms) (ths : List thm) : tactic := fun (asl, w) => do
  match ← (SMT B ths w).run with
  | .error e => return .error e
  | .ok th => ACCEPT_TAC B th (asl, w)

/-- `ASM_SMT_TAC ths` (smt.ml 1875). -/
def ASM_SMT_TAC (B : BoolThms) (ths : List thm) : tactic := fun (asl, w) => do
  match ← (SMT B (asl.map Prod.snd ++ ths) w).run with
  | .error e => return .error e
  | .ok th => ACCEPT_TAC B th (asl, w)

/- ------------------------------------------------------------------------- -/
/- The load-time values and actions, in smt.ml's order (SessionCore.Smt     -/
/- runs them; the proofs by tactics are done there).                         -/
/- ------------------------------------------------------------------------- -/

/-- Make smt.ml's load-time values (smt.ml 486-1010) from the theorems it
    proves by tactics, set `smtThms`, and run its first extensions:
    `extend_smt_convs [`(\x:A. s:B) t`,BETA_CONV]` and
    `extend_smt_rewrites [EXISTS_UNIQUE_THM; SAT_TRUTH_CLAUSES; COND_CLAUSES]`. -/
def setupSmt (B : BoolThms) (C : Classic.ClassThms) (T : Theorems.TheoremThms)
    (condsElim : ioconv) (P : SmtProved) : M Unit := do
  let SS ← getSatThms
  let parse (s : String) : M term := ExceptT.mk (Parser.parse_term s)
  let TAUT (s : String) : M thm := do ExceptT.mk (Classic.TAUT B C.BOOL_CASES_AX (← parse s))
  let rw1 (th : thm) : M ioconv := ExceptT.mk (GEN_REWRITE_CONV B id [th])
  -- smt_cc (486)
  let t ← parse "T"
  let f ← parse "F"
  let nt ← parse "~T"
  let nf ← parse "~F"
  let ccPthNt ← TAUT "~T <=> F"
  let ccPthNf ← TAUT "~F <=> T"
  -- SMT_WITNESS (670)
  let witnessPthNeg ← liftExcept (B.UNDISCH (← TAUT "(p <=> F) ==> ~p"))
  let p ← parse "p:bool"
  -- SMT_BODY (705)
  let bodyConv ← rw1 C.NOT_EXISTS_THM
  -- SMT_SKOLEM (739)
  let skolemPthNeg ← TAUT "~ ~p <=> p"
  let skolemAllConv ← rw1 P.skolemPthAll
  let skolemNegConv ← rw1 skolemPthNeg
  -- smt_values (921), extend_smt_convs and extend_smt_rewrites (968-970)
  let beta ← parse "(\\x:A. s:B) t"
  extend_smt_convs [(beta, fun tm => pure (BETA_CONV tm))]
  extend_smt_rewrites B [T.EXISTS_UNIQUE_THM, SS.SAT_TRUTH_CLAUSES, C.COND_CLAUSES]
  -- SMT_UNWIND (1003)
  let unwindPos ← ExceptT.mk (GEN_REWRITE_CONV B id
    [T.LEFT_IMP_EXISTS_THM, T.RIGHT_IMP_FORALL_THM, C.LEFT_OR_FORALL_THM,
     C.RIGHT_OR_FORALL_THM, C.NOT_EXISTS_THM])
  let unwindNeg ← ExceptT.mk (GEN_REWRITE_CONV B id
    [T.LEFT_AND_EXISTS_THM, T.RIGHT_AND_EXISTS_THM, C.NOT_FORALL_THM])
  let unwindRefl ← ExceptT.mk (GEN_REWRITE_CONV B onceDepthConvIO [T.REFL_CLAUSE])
  -- smt_quantifiers (1582)
  let negTm ← parse "(~)"
  smtThms.set (some { t, f, nt, nf, negTm, p, ccPthNt, ccPthNf,
                      witnessPthEx := P.witnessPthEx, witnessPthAll := P.witnessPthAll,
                      witnessPthNeg, bodyConv, skolemPthEx := P.skolemPthEx,
                      skolemAllConv, skolemNegConv, unwindPos, unwindNeg, unwindRefl,
                      condsElim, ccontrPth := C.ccontrPth, ccontrP := mk_var "P" bool_ty })

/-- `smt_theories := (!smt_theories) @ ["functions",SMT_FUNCTIONS]`
    (smt.ml 1937), given SMT_FUNCTIONS's theorem. -/
def addFunctionsTheory (B : BoolThms) (C : Classic.ClassThms) (pth : thm) : IO Unit :=
  smt_theories.modify (· ++ [("functions", SMT_FUNCTIONS B pth C.FUN_EQ_THM)])

end HolCore.Smt

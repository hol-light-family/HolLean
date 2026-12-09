/- File: Sat.lean
A SAT solver as a derived rule (`sat.ml`).
Lean4 translation by Chris Walton 2026

The OCaml file is translated in order.  Its load-time values (the parsed
terms and the tautologies the rules close over) are made by `setupSat` and
kept in the reference `satThms`, which SessionCore.Sat sets when it is
imported; the rules read it, so that any module importing HolCore can call
them with only `B` in hand.  The solver's mutable record becomes a
structure of `IO.Ref`s, one per field, with OCaml's arrays as Lean arrays
updated in place.  OCaml's `Failure` is the error of `ExceptT String IO`.
-/

import HolCore.ImpConv
import Std.Data.HashMap
import Std.Data.HashSet

open HolCore.Kernel HolCore.Basics HolCore.Lib HolCore.Bool HolCore.Equal
     HolCore.Drule HolCore.Tactics HolCore.Simp

namespace HolCore.Sat

/-- The monad of the derived rules: OCaml's `Failure msg` is `throw msg`. -/
abbrev M := ExceptT String IO

/- ========================================================================= -/
/- A SAT solver as a derived rule.                                           -/
/-                                                                           -/
/-      SAT_RULE : term -> thm                                               -/
/-      SAT_TAC, ASM_SAT_TAC : tactic                                        -/
/-                                                                           -/
/- SAT_RULE proves a formula that is a propositional tautology when its      -/
/- subformulas not built by the propositional connectives (and conditionals  -/
/- between formulas) are taken as atoms, like TAUT but by the method of      -/
/- modern SAT solvers, which copes with much larger problems. The formula is -/
/- negated and put into clauses, a search is made for an assignment of truth -/
/- values to the atoms that satisfies them, and when it has shown that there -/
/- is none, the steps of resolution that show it are replayed as a HOL       -/
/- proof. Everything is done here in OCaml by primitive inference, with no   -/
/- external tools.                                                           -/
/-                                                                           -/
/- The solver itself (sat_create, sat_newvar, sat_addclause, sat_solve and   -/
/- sat_prove below) works on clauses of numbered literals, each clause with  -/
/- a theorem or a derivation from other clauses, and calls a given function  -/
/- on each full assignment that it finds. That is how the SMT rule of        -/
/- "smt.ml" is built on it: there the function consults solvers for theories -/
/- and adds clauses that rule the assignment out.                            -/
/-                                                                           -/
/- The representation of clauses as theorems is that of the Minisat          -/
/- interface (Hasan Amjad).                                                  -/
/- ========================================================================= -/

/-- `sat_max_conflicts`: limit on conflicts in a search. -/
initialize sat_max_conflicts : IO.Ref Int ← IO.mkRef 200000

/- -- Helpers for OCaml's library functions with effects ------------------- -/

/-- OCaml's `Not_found`, carried as a distinguished error string so that the
    translations of `try ... with Failure _ -> ...` can let it pass. -/
def notFound : String := "Not_found"

/-- `try a with Failure _ -> b` (a `Not_found` passes through). -/
@[inline] def tryFail {α : Type} (a : M α) (b : String → M α) : M α :=
  tryCatch a (fun e => if e == notFound then throw e else b e)

/-- `can f x` for an effectful `f` (catching only `Failure`). -/
def canM {α β : Type} (f : α → M β) (x : α) : M Bool :=
  tryFail (do let _ ← f x; pure true) (fun _ => pure false)

/-- lib.ml's `mapfilter`, with OCaml's order: the tail is done first. -/
def mapfilterM {α β : Type} (f : α → M β) : List α → M (List β)
  | [] => pure []
  | h :: t => do
    let rest ← mapfilterM f t
    tryFail (do let y ← f h; pure (y :: rest)) (fun _ => pure rest)

/-- lib.ml's `tryfind` for an effectful function. -/
def tryfindM {α β : Type} (f : α → M β) : List α → M β
  | [] => throw "tryfind"
  | h :: t => tryFail (f h) (fun _ => tryfindM f t)

/-- lib.ml's `filter`, with OCaml's order: the predicate is applied to the
    tail first. -/
def filterM {α : Type} (p : α → M Bool) : List α → M (List α)
  | [] => pure []
  | h :: t => do
    let t' ← filterM p t
    if ← p h then pure (h :: t') else pure t'

/-- Read an array cell held in a reference. -/
@[inline] def rd {α : Type} {m : Type → Type} [Monad m] [MonadLiftT IO m] [Inhabited α]
    (r : IO.Ref (Array α)) (i : Nat) : m α := do
  let a ← (r.get : IO (Array α))
  return a[i]!

/-- Write an array cell held in a reference (in place). -/
@[inline] def wr {α : Type} {m : Type → Type} [MonadLiftT IO m] (r : IO.Ref (Array α)) (i : Nat)
    (x : α) : m Unit :=
  monadLift (r.modify (·.set! i x) : IO Unit)

/- ------------------------------------------------------------------------- -/
/- The load-time values of sat.ml.                                           -/
/- ------------------------------------------------------------------------- -/

/-- What sat.ml computes when it is loaded: the terms it parses and the
    theorems it proves, in its order. -/
structure SatThms where
  /-- `p:bool`, `q:bool`, `r:bool`, `F`, `T`. -/
  p : term
  q : term
  r : term
  f : term
  t : term
  /-- SAT_RESOLVE's `UNDISCH(TAUT `F ==> p`)`. -/
  resolvePth : thm
  /-- SAT_LITFIX's `UNDISCH(TAUT `(p <=> F) ==> ~p`)` and
      `UNDISCH(TAUT `p ==> (~p <=> F)`)`. -/
  litfixNeg : thm
  litfixPos : thm
  /-- SAT_FALSIFY's `F \/ F <=> F`, `T ==> F <=> F`, `T /\ T <=> T`,
      `~T <=> F`, `~F <=> T`. -/
  falsifyOr : thm
  falsifyImp : thm
  falsifyAnd : thm
  falsifyNt : thm
  falsifyNf : thm
  /-- SAT_CONJUNCTS's rules (`UNDISCH(TAUT ...)`): and1, and2, or1, or2,
      imp1, imp2, nn. -/
  conjAnd1 : thm
  conjAnd2 : thm
  conjOr1 : thm
  conjOr2 : thm
  conjImp1 : thm
  conjImp2 : thm
  conjNn : thm
  /-- `sat_definitions`: for each connective, its kind, the pattern and the
      defining clauses with their theorems. -/
  definitions : List (String × (Nat × term × List (List term × thm)))
  /-- sat_define's `UNDISCH(TAUT `(T <=> F) ==> F`)` and `ASSUME `F``. -/
  defineT : thm
  defineF : thm
  /-- `SAT_TRUTH_CLAUSES`. -/
  SAT_TRUTH_CLAUSES : thm
  /-- SAT_RULE's `GEN_REWRITE_CONV TOP_DEPTH_CONV [SAT_TRUTH_CLAUSES;
      COND_CLAUSES]`. -/
  ruleConv : ioconv
  /-- CCONTR's theorem and variable (class.ml). -/
  ccontrPth : thm
  ccontrP : term
  deriving Nonempty

/-- The load-time values, set by SessionCore.Sat. -/
initialize satThms : IO.Ref (Option SatThms) ← IO.mkRef none

/-- The load-time values, or a failure if SessionCore.Sat is not loaded. -/
def getSatThms : M SatThms := do
  match ← satThms.get with
  | some S => pure S
  | none => throw "SAT_RULE: sat.ml not loaded (import SessionCore.Sat)"

/- ------------------------------------------------------------------------- -/
/- Clauses as theorems. A clause is represented by a theorem A |- F with one -/
/- hypothesis for each literal, saying that the literal is false: for a      -/
/- literal `p` the hypothesis is `p <=> F`, and for a literal `~p` it is `p` -/
/- (the same "dual" form as the Minisat interface uses). Resolution of two   -/
/- clauses on `v` is then just three primitive inferences. Here th_pos is    -/
/- the clause containing `v` and th_neg the one containing `~v`.             -/
/- ------------------------------------------------------------------------- -/

/-- `SAT_RESOLVE v th_pos th_neg` (sat.ml 40-45). -/
def SAT_RESOLVE (S : SatThms) (v : term) (th_pos th_neg : thm) : Except String thm := do
  let b := DEDUCT_ANTISYM_RULE (← INST [(v, S.p)] S.resolvePth) th_neg
  let a := DEDUCT_ANTISYM_RULE (← INST [(← mk_iff v S.f, S.p)] S.resolvePth) th_pos
  EQ_MP a b

/- ------------------------------------------------------------------------- -/
/- Put literal hypotheses into that form: `~p` becomes `p <=> F`, and        -/
/- `~p <=> F` becomes `p`. To be used only on theorems all of whose          -/
/- hypotheses are literals of a clause.                                      -/
/- ------------------------------------------------------------------------- -/

/-- SAT_LITFIX's `fix` (sat.ml 57-65). -/
partial def litfix (S : SatThms) (th : thm) (hs : List term) : Except String thm :=
  match hs with
  | [] => .ok th
  | .Comb (.Const "~" _) r :: _ => do
      let th' ← PROVE_HYP (← INST [(r, S.p)] S.litfixNeg) th
      litfix S th' (hyp th')
  | .Comb (.Comb (.Const "=" _) (.Comb (.Const "~" _) r)) (.Const "F" _) :: _ => do
      let th' ← PROVE_HYP (← INST [(r, S.p)] S.litfixPos) th
      litfix S th' (hyp th')
  | _ :: hs' => litfix S th hs'

/-- `SAT_LITFIX th` (sat.ml 53-66). -/
def SAT_LITFIX (S : SatThms) (th : thm) : Except String thm := litfix S th (hyp th)

/- ------------------------------------------------------------------------- -/
/- View a formula as a clause: sat_disjuncts gives its literals, breaking up -/
/- disjunctions, implications and negated conjunctions, and SAT_FALSIFY      -/
/- proves it false under the assumption that all those literals are, with    -/
/- the assumptions in the dual form above: A |- tm <=> F.                    -/
/- ------------------------------------------------------------------------- -/

mutual
/-- sat_disjuncts's `fl`. -/
def disjFl (tm : term) (acc : List term) : List term :=
  match tm with
  | .Comb (.Comb (.Const "\\/" _) l) r => disjFl l (disjFl r acc)
  | .Comb (.Comb (.Const "==>" _) l) r => disjVl l (disjFl r acc)
  | .Comb (.Const "~" _) l => disjVl l acc
  | _ => tm :: acc
/-- sat_disjuncts's `vl` (`mk_neg tm` of a formula cannot fail). -/
def disjVl (tm : term) (acc : List term) : List term :=
  match tm with
  | .Comb (.Comb (.Const "/\\" _) l) r => disjVl l (disjVl r acc)
  | .Comb (.Const "~" _) l => disjFl l acc
  | _ => (match mk_neg tm with | .ok n => n | .error _ => tm) :: acc
end

/-- `sat_disjuncts tm` (sat.ml 75-86). -/
def sat_disjuncts (tm : term) : List term := disjFl tm []

mutual
/-- SAT_FALSIFY's `fl`. -/
def falsFl (B : BoolThms) (S : SatThms) (tm : term) : Except String thm :=
  match tm with
  | .Comb (.Comb (.Const "\\/" _ ) l) r => do
      let op := match tm with | .Comb (.Comb op _) _ => op | _ => tm
      let fr ← falsFl B S r
      TRANS (← MK_COMB (← AP_TERM op (← falsFl B S l)) fr) S.falsifyOr
  | .Comb (.Comb (.Const "==>" _) l) r => do
      let op := match tm with | .Comb (.Comb op _) _ => op | _ => tm
      let fr ← falsFl B S r
      TRANS (← MK_COMB (← AP_TERM op (← falsVl B S l)) fr) S.falsifyImp
  | .Comb (op@(.Const "~" _)) l => do
      TRANS (← AP_TERM op (← falsVl B S l)) S.falsifyNt
  | _ => do ASSUME (← mk_iff tm S.f)
/-- SAT_FALSIFY's `vl`. -/
def falsVl (B : BoolThms) (S : SatThms) (tm : term) : Except String thm :=
  match tm with
  | .Comb (.Comb (.Const "/\\" _) l) r => do
      let op := match tm with | .Comb (.Comb op _) _ => op | _ => tm
      let vr ← falsVl B S r
      TRANS (← MK_COMB (← AP_TERM op (← falsVl B S l)) vr) S.falsifyAnd
  | .Comb (op@(.Const "~" _)) l => do
      TRANS (← AP_TERM op (← falsFl B S l)) S.falsifyNf
  | _ => do B.EQT_INTRO (← ASSUME tm)
end

/-- `SAT_FALSIFY tm` (sat.ml 88-108). -/
def SAT_FALSIFY (B : BoolThms) (S : SatThms) (tm : term) : Except String thm := falsFl B S tm

/- ------------------------------------------------------------------------- -/
/- Split a theorem into "conjuncts" in a general sense.                      -/
/- ------------------------------------------------------------------------- -/

/-- SAT_CONJUNCTS's `rule pth a b th = PROVE_HYP th (INST [a,p; b,q] pth)`. -/
private def conjRule (S : SatThms) (pth : thm) (a b : term) (th : thm) : Except String thm := do
  PROVE_HYP th (← INST [(a, S.p), (b, S.q)] pth)

/-- SAT_CONJUNCTS's `split` (sat.ml 124-135). -/
partial def conjSplit (S : SatThms) (th : thm) (acc : List thm) : Except String (List thm) :=
  match concl th with
  | .Comb (.Comb (.Const "/\\" _) a) b => do
      conjSplit S (← conjRule S S.conjAnd1 a b th) (← conjSplit S (← conjRule S S.conjAnd2 a b th) acc)
  | .Comb (.Const "~" _) (.Comb (.Comb (.Const "\\/" _) a) b) => do
      conjSplit S (← conjRule S S.conjOr1 a b th) (← conjSplit S (← conjRule S S.conjOr2 a b th) acc)
  | .Comb (.Const "~" _) (.Comb (.Comb (.Const "==>" _) a) b) => do
      conjSplit S (← conjRule S S.conjImp1 a b th) (← conjSplit S (← conjRule S S.conjImp2 a b th) acc)
  | .Comb (.Const "~" _) (.Comb (.Const "~" _) a) => do
      conjSplit S (← conjRule S S.conjNn a a th) acc
  | _ => .ok (th :: acc)

/-- `SAT_CONJUNCTS th` (sat.ml 114-136). -/
def SAT_CONJUNCTS (S : SatThms) (th : thm) : Except String (List thm) := conjSplit S th []

/- ------------------------------------------------------------------------- -/
/- The SAT solver: conflict-driven clause learning with two watched          -/
/- literals, first-UIP learning, a move-to-front decision queue, phase       -/
/- saving, restarts, and forgetting of the less useful learned clauses.      -/
/- Variables are numbered from 0; the literals of variable v are 2 * v       -/
/- (positive) and 2 * v + 1 (negative).                                      -/
/-                                                                           -/
/- Each clause has a proof: either a theorem (made only if needed) or a      -/
/- resolution chain: a starting clause, then a list of (literal,clause)      -/
/- where the clause contains the literal and is resolved on it with the      -/
/- result so far. Every variable set at decision level 0 has a one-literal   -/
/- clause as its reason, so that such variables can be resolved away.        -/
/- ------------------------------------------------------------------------- -/

/-- `sat_proof`.  OCaml's `thm Lazy.t` is a thunk: each clause's theorem is
    forced at most once, by the one `sat_prove` of a call. -/
inductive sat_proof where
  | Sat_thm (l : Unit → Except String thm)
  | Sat_chain (j : Nat) (steps : List (Nat × Nat))

instance : Inhabited sat_proof := ⟨.Sat_chain 0 []⟩

/-- `sat_solver`: OCaml's mutable record, one reference per field.  Literal
    and variable numbers are `Nat`; the fields that hold -1 for "none" are
    `Int`. -/
structure sat_solver where
  nvars : IO.Ref Nat
  vterm : IO.Ref (Array term)           -- variable: its HOL term
  value : IO.Ref (Array Int)            -- literal: 1 true, -1 false, 0
  level : IO.Ref (Array Nat)            -- variable: decision level
  reason : IO.Ref (Array Int)           -- variable: implying clause or -1
  phase : IO.Ref (Array Nat)            -- variable: literal last true
  tpos : IO.Ref (Array Nat)             -- variable: position on the trail
  seen : IO.Ref (Array Bool)            -- variable: mark for analysis
  trail : IO.Ref (Array Nat)            -- literals in order of assignment
  ntrail : IO.Ref Nat
  qhead : IO.Ref Nat                    -- next literal to propagate
  tlim : IO.Ref (Array Nat)             -- trail size at each decision
  dlevel : IO.Ref Nat
  clauses : IO.Ref (Array (Array Nat))
  proofs : IO.Ref (Array sat_proof)
  nclauses : IO.Ref Nat
  watches : IO.Ref (Array (List Nat))   -- literal: clauses watching it
  learnts : IO.Ref (List (Nat × Nat))   -- learned clauses, with a measure
  nlearnts : IO.Ref Nat                 --   of how useful each should be
  vprev : IO.Ref (Array Int)            -- decision queue, newest first
  vnext : IO.Ref (Array Int)
  vstamp : IO.Ref (Array Nat)
  vhead : IO.Ref Int
  vsearch : IO.Ref Int                  -- all newer variables are assigned
  nstamp : IO.Ref Nat
  empty : IO.Ref Int                    -- the empty clause, or -1
  nconflicts : IO.Ref Nat
  ndecisions : IO.Ref Nat
  restart : IO.Ref Nat                  -- conflicts until next restart

/-- `sat_grow a n d` (sat.ml 182-185). -/
def sat_grow {α : Type} (a : Array α) (n : Nat) (d : α) : Array α :=
  if n < a.size then a else a ++ Array.replicate (2 * n + 16 - a.size) d

/-- `sat_create()` (sat.ml 187-194). -/
def sat_create : IO sat_solver := do
  return { nvars := ← IO.mkRef 0, vterm := ← IO.mkRef #[], value := ← IO.mkRef #[],
           level := ← IO.mkRef #[], reason := ← IO.mkRef #[], phase := ← IO.mkRef #[],
           tpos := ← IO.mkRef #[], seen := ← IO.mkRef #[], trail := ← IO.mkRef #[],
           ntrail := ← IO.mkRef 0, qhead := ← IO.mkRef 0, tlim := ← IO.mkRef #[],
           dlevel := ← IO.mkRef 0, clauses := ← IO.mkRef #[], proofs := ← IO.mkRef #[],
           nclauses := ← IO.mkRef 0, learnts := ← IO.mkRef [], nlearnts := ← IO.mkRef 0,
           watches := ← IO.mkRef #[], vprev := ← IO.mkRef #[], vnext := ← IO.mkRef #[],
           vstamp := ← IO.mkRef #[], vhead := ← IO.mkRef (-1), vsearch := ← IO.mkRef (-1),
           nstamp := ← IO.mkRef 0, empty := ← IO.mkRef (-1), nconflicts := ← IO.mkRef 0,
           ndecisions := ← IO.mkRef 0, restart := ← IO.mkRef 100 }

/-- `sat_newvar s tm` (sat.ml 196-216). -/
def sat_newvar (s : sat_solver) (tm : term) : IO Nat := do
  let v ← s.nvars.get
  s.nvars.set (v + 1)
  s.vterm.modify (sat_grow · v tm)
  s.value.modify (sat_grow · (2 * v + 1) 0)
  s.watches.modify (sat_grow · (2 * v + 1) [])
  s.level.modify (sat_grow · v 0)
  s.reason.modify (sat_grow · v (-1))
  s.phase.modify (sat_grow · v 0)
  s.tpos.modify (sat_grow · v 0)
  s.seen.modify (sat_grow · v false)
  s.trail.modify (sat_grow · v 0)
  s.tlim.modify (sat_grow · (v + 1) 0)
  s.vprev.modify (sat_grow · v (-1))
  s.vnext.modify (sat_grow · v (-1))
  s.vstamp.modify (sat_grow · v 0)
  wr s.vterm v tm; wr s.phase v (2 * v + 1)
  let vhead ← s.vhead.get
  wr s.vprev v (-1); wr s.vnext v vhead
  if vhead >= 0 then wr s.vprev vhead.toNat (Int.ofNat v)
  s.vhead.set v; s.nstamp.modify (· + 1); wr s.vstamp v (← s.nstamp.get)
  s.vsearch.set v; return v

/-- `sat_newclause s c prf` (sat.ml 218-223). -/
def sat_newclause (s : sat_solver) (c : Array Nat) (prf : sat_proof) : IO Nat := do
  let i ← s.nclauses.get
  s.nclauses.set (i + 1)
  s.clauses.modify (sat_grow · i #[])
  s.proofs.modify (sat_grow · i prf)
  wr s.clauses i c; wr s.proofs i prf; return i

/- ------------------------------------------------------------------------- -/
/- Resolve a clause, all of whose literals except possibly "keep" are false  -/
/- at level 0, with the unit clauses for those literals.                     -/
/- ------------------------------------------------------------------------- -/

/-- `sat_units s i keep` (sat.ml 230-234); `keep` is a literal or -1. -/
def sat_units (s : sat_solver) (i : Nat) (keep : Int) : IO sat_proof := do
  let c ← rd s.clauses i
  let reason ← s.reason.get
  return .Sat_chain i (c.toList.foldr (fun q acc =>
    if Int.ofNat q == keep then acc else (q ^^^ 1, reason[q >>> 1]!.toNat) :: acc) [])

/-- `sat_enqueue s l r` (sat.ml 236-244). -/
def sat_enqueue (s : sat_solver) (l r : Nat) : IO Unit := do
  let v := l >>> 1
  let dl ← s.dlevel.get
  let r' ← if dl == 0 && (← rd s.clauses r).size > 1
           then do sat_newclause s #[l] (← sat_units s r (Int.ofNat l)) else pure r
  wr s.value l 1; wr s.value (l ^^^ 1) (-1)
  wr s.level v dl; wr s.reason v (Int.ofNat r'); wr s.phase v l
  let nt ← s.ntrail.get
  wr s.tpos v nt
  wr s.trail nt l; s.ntrail.set (nt + 1)

/-- `sat_backtrack s lev` (sat.ml 246-256). -/
def sat_backtrack (s : sat_solver) (lev : Nat) : IO Unit := do
  if (← s.dlevel.get) > lev then
    let n ← rd s.tlim lev
    let nt ← s.ntrail.get
    let mut i := nt
    while i > n do
      i := i - 1
      let l ← rd s.trail i
      let v := l >>> 1
      wr s.value l 0; wr s.value (l ^^^ 1) 0
      let vs ← s.vsearch.get
      if vs < 0 then s.vsearch.set v
      else if (← rd s.vstamp v) > (← rd s.vstamp vs.toNat) then s.vsearch.set v
    s.ntrail.set n; s.qhead.set n; s.dlevel.set lev

/- ------------------------------------------------------------------------- -/
/- Add a clause, given as a list of literals perhaps with repetitions: but   -/
/- nothing is done if it contains both a literal and its negation. This is   -/
/- to be used only at decision level 0.                                      -/
/- ------------------------------------------------------------------------- -/

/-- `sat_addclause s lits prf` (sat.ml 264-279). -/
def sat_addclause (s : sat_solver) (lits : List Nat) (prf : sat_proof) : IO Unit := do
  let lits := setify lits
  if lits.any (fun l => l &&& 1 == 0 && mem (l + 1) lits) then return
  let value ← s.value.get
  let c := (sort (fun l l' => value[l]! >= value[l']!) lits).toArray
  let i ← sat_newclause s c prf
  let n := c.size
  if n == 0 then s.empty.set i
  else if value[c[0]!]! == -1 then
    s.empty.set (← sat_newclause s #[] (← sat_units s i (-1)))
  else if value[c[0]!]! == 1 then pure ()
  else if n == 1 || value[c[1]!]! == -1 then sat_enqueue s c[0]! i
  else
    s.watches.modify (fun w => w.set! c[0]! (i :: w[c[0]!]!))
    s.watches.modify (fun w => w.set! c[1]! (i :: w[c[1]!]!))

/- ------------------------------------------------------------------------- -/
/- Unit propagation; returns a clause that has become false, or -1.          -/
/- ------------------------------------------------------------------------- -/

/-- Push clause `i` on the watch list of literal `l`. -/
@[inline] private def watch (s : sat_solver) (l i : Nat) : IO Unit :=
  s.watches.modify (fun w => w.set! l (i :: w[l]!))

/-- `sat_propagate s` (sat.ml 285-314).  The OCaml `scan` over the watch
    list is a loop; a clause is taken out of the table while it is changed
    (so that it is changed in place) and put back before anything else
    reads it. -/
def sat_propagate (s : sat_solver) : IO Int := do
  let mut confl : Int := -1
  while confl < 0 && (← s.qhead.get) < (← s.ntrail.get) do
    let qh ← s.qhead.get
    let fl := (← rd s.trail qh) ^^^ 1
    s.qhead.set (qh + 1)
    let ws0 ← rd s.watches fl
    wr s.watches fl []
    let mut ws := ws0
    let mut go := true
    while go do
      match ws with
      | [] => go := false
      | i :: rest =>
        let mut c ← s.clauses.modifyGet (fun a => (a[i]!, a.set! i #[]))
        if c[0]! == fl then c := (c.set! 0 c[1]!).set! 1 fl
        if (← rd s.value c[0]!) == 1 then
          wr s.clauses i c
          watch s fl i; ws := rest
        else
          let n := c.size
          let mut k := 2
          let value ← s.value.get
          while k < n && value[c[k]!]! == -1 do k := k + 1
          if k < n then
            let ck := c[k]!
            c := (c.set! 1 ck).set! k fl
            wr s.clauses i c
            watch s ck i; ws := rest
          else if (← rd s.value c[0]!) == -1 then
            wr s.clauses i c
            confl := i
            s.watches.modify (fun w => w.set! fl (List.reverseAux ws w[fl]!))
            go := false
          else
            let c0 := c[0]!
            wr s.clauses i c
            watch s fl i
            sat_enqueue s c0 i; ws := rest
  return confl

/- ------------------------------------------------------------------------- -/
/- Move a variable to the front of the decision queue.                       -/
/- ------------------------------------------------------------------------- -/

/-- `sat_bump s v` (sat.ml 320-328). -/
def sat_bump (s : sat_solver) (v : Nat) : IO Unit := do
  let vh ← s.vhead.get
  if vh != Int.ofNat v then
    let p ← rd s.vprev v
    let n ← rd s.vnext v
    wr s.vnext p.toNat n
    if n >= 0 then wr s.vprev n.toNat p
    wr s.vprev v (-1); wr s.vnext v vh
    wr s.vprev vh.toNat (Int.ofNat v); s.vhead.set v
  s.nstamp.modify (· + 1); wr s.vstamp v (← s.nstamp.get)
  if (← rd s.value (2 * v)) == 0 then s.vsearch.set v

/- ------------------------------------------------------------------------- -/
/- Learn a clause from a conflict by resolving back to the first unique      -/
/- implication point, then backjump and assert it. A literal of the clause   -/
/- is then dropped if all the other literals of its reason are in the clause -/
/- (or false at level 0): that is one more resolution step. Taking the       -/
/- literals latest first means such a step never brings back a literal that  -/
/- was dropped earlier. A clause of more than two literals is recorded with  -/
/- the number of decision levels its literals come from: the fewer, the more -/
/- useful it tends to be later.                                              -/
/- ------------------------------------------------------------------------- -/

/-- `sat_analyze s confl` (sat.ml 341-390). -/
def sat_analyze (s : sat_solver) (confl : Nat) : IO Unit := do
  let learnt ← IO.mkRef ([] : List Nat)
  let chain ← IO.mkRef ([] : List (Nat × Nat))
  let units ← IO.mkRef ([] : List (Nat × Nat))
  let marked ← IO.mkRef ([] : List Nat)
  let count ← IO.mkRef (0 : Int)
  let dl ← s.dlevel.get
  let visit (i : Nat) (p : Int) : IO Unit := do
    for q in (← rd s.clauses i) do
      let v := q >>> 1
      if Int.ofNat q != p && !(← rd s.seen v) then
        wr s.seen v true; marked.modify (v :: ·)
        let lv ← rd s.level v
        if lv == 0 then units.modify ((q ^^^ 1, (← rd s.reason v).toNat) :: ·)
        else if lv == dl then count.modify (· + 1)
        else learnt.modify (q :: ·)
  visit confl (-1)
  let mut i := (← s.ntrail.get) - 1
  let mut uip : Int := -1
  while uip < 0 do
    while !(← rd s.seen ((← rd s.trail i) >>> 1)) do i := i - 1
    let p ← rd s.trail i
    i := i - 1; count.modify (· - 1)
    if (← count.get) == 0 then uip := p else
      let r := (← rd s.reason (p >>> 1)).toNat
      chain.modify ((p, r) :: ·); visit r p
  let redundant (q : Nat) : IO Bool := do
    let r ← rd s.reason (q >>> 1)
    if r < 0 then return false
    let cl ← rd s.clauses r.toNat
    let seen ← s.seen.get
    let level ← s.level.get
    if !(cl.all (fun u => seen[u >>> 1]! || level[u >>> 1]! == 0)) then return false
    chain.modify ((q ^^^ 1, r.toNat) :: ·); visit r.toNat (Int.ofNat (q ^^^ 1)); return true
  let tpos ← s.tpos.get
  let sorted := sort (fun l l' => tpos[l >>> 1]! >= tpos[l' >>> 1]!) (← learnt.get)
  let mut rest0 : List Nat := []
  for q in sorted do
    if !(← redundant q) then rest0 := q :: rest0
  let rest := rest0.reverse
  let level ← s.level.get
  let vstamp ← s.vstamp.get
  let toBump := sort (fun v v' => vstamp[v]! <= vstamp[v']!)
                     (filter (fun v => level[v]! > 0) (← marked.get))
  for v in toBump do sat_bump s v
  for v in (← marked.get) do wr s.seen v false
  let c := ((uip.toNat ^^^ 1) :: rest).toArray
  let k ← sat_newclause s c (.Sat_chain confl (List.reverseAux (← chain.get) (← units.get)))
  if c.size > 2 then
    let level ← s.level.get
    let levels := setify (c.toList.map (fun q => level[q >>> 1]!))
    s.learnts.modify ((levels.length, k) :: ·)
    s.nlearnts.modify (· + 1)
  match rest with
  | [] => sat_backtrack s 0
  | h :: _ => sat_backtrack s (← rd s.level (h >>> 1))
  if !rest.isEmpty then
    watch s c[0]! k; watch s c[1]! k
  sat_enqueue s c[0]! k

/- ------------------------------------------------------------------------- -/
/- Forget the less useful half of the recorded learned clauses. This is to   -/
/- be used at decision level 0, when none of them is the reason for an       -/
/- assignment. They stay in the table of clauses, since the proofs of later  -/
/- clauses may depend on them, but are no longer watched.                    -/
/- ------------------------------------------------------------------------- -/

/-- `sat_reduce s` (sat.ml 400-409). -/
def sat_reduce (s : sat_solver) : IO Unit := do
  let l := sort (fun (m, _) (m', _) => m <= m') (← s.learnts.get)
  let keep := l.take (l.length / 2)
  let drop := l.drop (l.length / 2)
  let dropped : Std.HashSet Nat := drop.foldl (fun h (_, k) => h.insert k) {}
  let nv ← s.nvars.get
  for lit in [0:2 * nv] do
    s.watches.modify (fun w => w.set! lit (filter (fun k => !(dropped.contains k)) w[lit]!))
  s.learnts.set keep; s.nlearnts.set keep.length

/- ------------------------------------------------------------------------- -/
/- The main loop. When all variables are assigned, "final" is called; it     -/
/- may backtrack to level 0 and add clauses, returning true, or accept the   -/
/- assignment by returning false. Returns the index of the empty clause, or  -/
/- fails if an assignment is accepted. Learned clauses are forgotten when    -/
/- there are too many compared with the clauses given, the allowance being   -/
/- raised a little each time.                                                -/
/- ------------------------------------------------------------------------- -/

/-- `sat_solve s final` (sat.ml 420-452). -/
def sat_solve (s : sat_solver) (final : Unit → M Bool) : M Nat := do
  let mut limit := 1000 + (← s.nclauses.get) / 3
  let maxc ← sat_max_conflicts.get
  repeat
    let e ← s.empty.get
    if e >= 0 then return e.toNat
    let confl ← sat_propagate s
    if confl >= 0 then
      if (← s.dlevel.get) == 0 then
        return ← sat_newclause s #[] (← sat_units s confl.toNat (-1))
      sat_analyze s confl.toNat
      s.nconflicts.modify (· + 1)
      let nc ← s.nconflicts.get
      if Int.ofNat nc > maxc then throw "too many conflicts"
      if nc >= (← s.restart.get) then
        s.restart.set (nc + 100 + nc / 2)
        sat_backtrack s 0
      if (← s.nlearnts.get) > limit then
        sat_backtrack s 0; sat_reduce s; limit := limit + 500
    else
      let mut vs ← s.vsearch.get
      let value ← s.value.get
      let vnext ← s.vnext.get
      while vs >= 0 && value[2 * vs.toNat]! != 0 do
        vs := vnext[vs.toNat]!
      s.vsearch.set vs
      if vs >= 0 then
        let v0 := vs.toNat
        let dl ← s.dlevel.get
        let nt ← s.ntrail.get
        wr s.tlim dl nt; s.dlevel.set (dl + 1)
        s.ndecisions.modify (· + 1)
        wr s.reason v0 (-1)
        let l ← rd s.phase v0
        let v := l >>> 1
        wr s.value l 1; wr s.value (l ^^^ 1) (-1)
        wr s.level v (dl + 1); wr s.tpos v nt
        wr s.trail nt l; s.ntrail.set (nt + 1)
      else if ← final () then pure ()
      else throw "satisfiable"
  throw "satisfiable"

/- ------------------------------------------------------------------------- -/
/- Construct the theorem for a clause, replaying just the resolution steps   -/
/- that it depends on.                                                       -/
/- ------------------------------------------------------------------------- -/

/-- `sat_prove s k` (sat.ml 459-483). -/
def sat_prove (B : BoolThms) (S : SatThms) (s : sat_solver) (k : Nat) : M thm := do
  let proofs ← s.proofs.get
  let mut need := Array.replicate (k + 1) false
  let mut todo : List Nat := [k]
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | i :: rest =>
      if need[i]! then todo := rest else
        need := need.set! i true
        match proofs[i]! with
        | .Sat_chain j steps => todo := j :: steps.map (·.2) ++ rest
        | _ => todo := rest
  let vterm ← s.vterm.get
  let mut ths := Array.replicate (k + 1) B.TRUTH
  for i in [0:k + 1] do
    if need[i]! then
      let th ← match proofs[i]! with
        | .Sat_thm l => liftExcept (l ())
        | .Sat_chain j steps =>
          liftExcept (steps.foldlM (fun th (p, d) =>
            let v := vterm[p >>> 1]!
            if p &&& 1 == 0 then SAT_RESOLVE S v ths[d]! th
            else SAT_RESOLVE S v th ths[d]!) ths[j]!)
      ths := ths.set! i th
  return ths[k]!

/- ------------------------------------------------------------------------- -/
/- Variables for formulas. A formula built by a propositional connective     -/
/- gets a variable defined by clauses in the usual (Tseitin) way; each such  -/
/- clause is an instance of a tautology proved in advance. But there is no   -/
/- need for new symbols in the logic: the variable simply stands for the     -/
/- formula itself. Anything else is an atom.                                 -/
/-                                                                           -/
/- Given the variable v made for a formula tm and a function for the         -/
/- literals of other formulas, sat_define adds the clauses that define v and -/
/- returns the kind of formula (0 for an atom, 1-5 for one built by /\, \/,  -/
/- ==>, <=> or a conditional, and 6 for T or F) with the literals of its     -/
/- parts.                                                                    -/
/- ------------------------------------------------------------------------- -/

/-- `sat_definitions` (sat.ml 498-523), made by `setupSat`: for a pattern
    and its clauses, each clause with `UNDISCH_ALL(TAUT(itlist (curry mk_imp
    o dual) c f))`. -/
def satDefinition (B : BoolThms) (TAUT : term → M thm) (f : term) (k : Nat) (tm : term)
    (cls : List (List term)) : M (String × (Nat × term × List (List term × thm))) := do
  let dual (l : term) : Except String term := if is_neg l then rand l else mk_iff l f
  let clause (c : List term) : M (List term × thm) := do
    let body ← liftExcept (c.foldrM (fun l acc => do mk_imp (← dual l) acc) f)
    pure (c, ← liftExcept (B.UNDISCH_ALL (← TAUT body)))
  let name := match (strip_comb tm).1 with | .Const n _ => n | _ => ""
  pure (name, (k, tm, ← cls.mapM clause))

/-- `sat_define s lit v tm` (sat.ml 525-555). -/
def sat_define (S : SatThms) (s : sat_solver) (lit : term → M Nat) (v : Nat) (tm : term) :
    M (Nat × List Nat) := do
  let define (name : String) (args : List term) : M (Nat × List Nat) := do
    let (k, ptm, cls) ← liftExcept (assoc name S.definitions)
    let ilist := args.zip ([S.p, S.q, S.r].take args.length)
    let ls ← ilist.mapM (fun (t, x) => do pure (x, ← lit t))
    let lit' (tm : term) : Except String Nat :=
      if tm == ptm then .ok (2 * v) else assoc tm ls
    let litf (tm : term) : Except String Nat :=
      if is_neg tm then do pure ((← lit' (← rand tm)) ^^^ 1) else lit' tm
    for (c, th) in cls do
      sat_addclause s (← liftExcept (c.mapM litf))
        (.Sat_thm (fun () => do SAT_LITFIX S (← INST ilist th)))
    pure (k, ls.map (·.2))
  match tm with
  | .Comb (.Comb (.Const "/\\" _) a) b => define "/\\" [a, b]
  | .Comb (.Comb (.Const "\\/" _) a) b => define "\\/" [a, b]
  | .Comb (.Comb (.Const "==>" _) a) b => define "==>" [a, b]
  | .Comb (.Comb (.Const "=" (.Tyapp "fun" [.Tyapp "bool" [], _])) a) b => define "=" [a, b]
  | .Comb (.Comb (.Comb (.Const "COND"
      (.Tyapp "fun" [_, .Tyapp "fun" [.Tyapp "bool" [], _]])) c) a) b => define "COND" [a, b, c]
  | .Const "T" _ => do sat_addclause s [2 * v] (.Sat_thm (fun () => .ok S.defineT)); pure (6, [])
  | .Const "F" _ => do sat_addclause s [2 * v + 1] (.Sat_thm (fun () => .ok S.defineF)); pure (6, [])
  | _ => pure (0, [])

/- ------------------------------------------------------------------------- -/
/- A standard form of a term under alpha-conversion, so that terms differing -/
/- only in the names of bound variables can be looked up as the same thing:  -/
/- each bound variable is renamed according to the number of binders around  -/
/- it, passing over any name that a free variable of the term has (with the  -/
/- same type), so that none is captured.                                     -/
/- ------------------------------------------------------------------------- -/

/-- sat_alpha's `has_abs`. -/
def has_abs : term → Bool
  | .Abs _ _ => true
  | .Comb f x => has_abs f || has_abs x
  | _ => false

/-- sat_alpha's `canon`. -/
partial def alphaCanon (fvs : List term) (n : Nat) (env : List (term × term)) (tm : term) : term :=
  match tm with
  | .Var _ _ => match assoc tm env with | .ok t => t | .error _ => tm
  | .Comb f x => .Comb (alphaCanon fvs n env f) (alphaCanon fvs n env x)
  | .Abs v b =>
    let v' := mk_var ("%" ++ toString n) (type_of v)
    if mem v' fvs then alphaCanon fvs (n + 1) env tm
    else .Abs v' (alphaCanon fvs (n + 1) ((v, v') :: env) b)
  | _ => tm

/-- `sat_alpha tm` (sat.ml 565-579).  `mk_comb` and `mk_abs` of the parts of
    a well-typed term cannot fail, so the term is rebuilt directly. -/
def sat_alpha (tm : term) : term := if has_abs tm then alphaCanon (frees tm) 0 [] tm else tm

/- ------------------------------------------------------------------------- -/
/- The rule. The truth values T and F are first simplified away, together    -/
/- with double negations. (This is also needed for the theorems of clauses   -/
/- to be put together correctly: a formula `p <=> F` would be confused with  -/
/- the hypothesis saying that the literal `p` is false.) Bound variables are -/
/- given standard names, so that atoms differing only in those are the same  -/
/- atom. Then the negation of the formula is asserted, as one clause for     -/
/- each of its conjuncts, and the refutation found gives the formula itself. -/
/- ------------------------------------------------------------------------- -/

/-- The text of `SAT_TRUTH_CLAUSES` (sat.ml 592-601). -/
def satTruthClausesText : String :=
  "((p <=> F) <=> ~p) /\\ ((F <=> p) <=> ~p) /\\
  ((p <=> T) <=> p) /\\ ((T <=> p) <=> p) /\\
  (T /\\ p <=> p) /\\ (p /\\ T <=> p) /\\
  (F /\\ p <=> F) /\\ (p /\\ F <=> F) /\\
  (T \\/ p <=> T) /\\ (p \\/ T <=> T) /\\
  (F \\/ p <=> p) /\\ (p \\/ F <=> p) /\\
  (T ==> p <=> p) /\\ (p ==> T <=> T) /\\
  (F ==> p <=> T) /\\ (p ==> F <=> ~p) /\\
  (~T <=> F) /\\ (~F <=> T) /\\ (~ ~p <=> p)"

/-- A term key hashed by OCaml's (bounded) `Hashtbl.hash`, for the tables
    whose terms can be large: Lean's derived hash walks the whole term. -/
structure TK where
  t : term
  deriving BEq

instance : Hashable TK := ⟨fun k => OcamlHash.hashTerm k.t⟩

/-- SAT_RULE's `lit` (sat.ml 609-617). -/
partial def ruleLit (S : SatThms) (s : sat_solver) (vars : IO.Ref (Std.HashMap TK Nat))
    (tm : term) : M Nat := do
  match tm with
  | .Comb (.Const "~" _) t => return (← ruleLit S s vars t) ^^^ 1
  | _ =>
    match (← vars.get)[TK.mk tm]? with
    | some v => return 2 * v
    | none =>
      let v ← sat_newvar s tm
      vars.modify (·.insert (TK.mk tm) v)
      let _ ← sat_define S s (ruleLit S s vars) v tm
      return 2 * v

/-- SAT_RULE's `prove` (sat.ml 606-626). -/
def ruleProve (B : BoolThms) (S : SatThms) (tm : term) : M thm := do
  let s ← sat_create
  let vars ← IO.mkRef ({} : Std.HashMap TK Nat)
  for th in ← liftExcept (SAT_CONJUNCTS S (← liftExcept (ASSUME (← liftExcept (mk_neg tm))))) do
    let c := concl th
    let lits ← if c == S.f then pure [] else (sat_disjuncts c).mapM (ruleLit S s vars)
    sat_addclause s lits
      (.Sat_thm (fun () => if c == S.f then .ok th else do EQ_MP (← SAT_FALSIFY B S c) th))
  let k ← tryCatch (sat_solve s (fun () => pure false)) (fun msg =>
    throw (if msg == "satisfiable" then "SAT_RULE: not a tautology" else "SAT_RULE: " ++ msg))
  liftExcept (Classic.CCONTR B S.ccontrPth S.ccontrP tm (← sat_prove B S s k))

/-- `SAT_RULE tm` (sat.ml 603-630). -/
def SAT_RULE (B : BoolThms) (tm : term) : M thm := do
  let S ← getSatThms
  let eth ← ExceptT.mk (S.ruleConv tm)
  let tm' ← liftExcept (rand (concl eth))
  let th ← if tm' == S.t then pure B.TRUTH else ruleProve B S (sat_alpha tm')
  liftExcept (EQ_MP (← liftExcept (SYM eth)) th)

/- ------------------------------------------------------------------------- -/
/- Tactics: for a goal that is a tautology in itself, or given the           -/
/- assumptions.                                                              -/
/- ------------------------------------------------------------------------- -/

/-- `SAT_TAC` (sat.ml 637). -/
def SAT_TAC (B : BoolThms) : tactic := fun g => do
  match ← (SAT_RULE B g.2).run with
  | .error e => return .error e
  | .ok th => ACCEPT_TAC B th g

/-- `ASM_SAT_TAC` (sat.ml 639). -/
def ASM_SAT_TAC (B : BoolThms) : tactic :=
  THEN B (REPEAT B (POP_ASSUM (MP_TAC B))) (SAT_TAC B)

/- ------------------------------------------------------------------------- -/
/- The load-time values, in sat.ml's order.                                  -/
/- ------------------------------------------------------------------------- -/

/-- Make sat.ml's load-time values (sat.ml 40-630, in its order). -/
def setupSat (B : BoolThms) (C : Classic.ClassThms) : M SatThms := do
  let parse (s : String) : M term := ExceptT.mk (Parser.parse_term s)
  let TAUT (tm : term) : M thm := ExceptT.mk (Classic.TAUT B C.BOOL_CASES_AX tm)
  let tautS (s : String) : M thm := do TAUT (← parse s)
  let und (s : String) : M thm := do liftExcept (B.UNDISCH (← tautS s))
  -- SAT_RESOLVE (40)
  let p ← parse "p:bool"
  let f ← parse "F"
  let resolvePth ← und "F ==> p"
  -- SAT_LITFIX (53)
  let litfixNeg ← und "(p <=> F) ==> ~p"
  let litfixPos ← und "p ==> (~p <=> F)"
  -- SAT_FALSIFY (88)
  let falsifyOr ← tautS "F \\/ F <=> F"
  let falsifyImp ← tautS "T ==> F <=> F"
  let falsifyAnd ← tautS "T /\\ T <=> T"
  let falsifyNt ← tautS "~T <=> F"
  let falsifyNf ← tautS "~F <=> T"
  -- SAT_CONJUNCTS (114)
  let q ← parse "q:bool"
  let conjAnd1 ← und "p /\\ q ==> p"
  let conjAnd2 ← und "p /\\ q ==> q"
  let conjOr1 ← und "~(p \\/ q) ==> ~p"
  let conjOr2 ← und "~(p \\/ q) ==> ~q"
  let conjImp1 ← und "~(p ==> q) ==> p"
  let conjImp2 ← und "~(p ==> q) ==> ~q"
  let conjNn ← und "~ ~p ==> p"
  -- sat_definitions (498)
  let pl (l : List String) : M (List term) := l.mapM parse
  let d1 ← satDefinition B TAUT f 1 (← parse "p /\\ q")
    [← pl ["~(p /\\ q)", "p:bool"], ← pl ["~(p /\\ q)", "q:bool"],
     ← pl ["p /\\ q", "~p", "~q"]]
  let d2 ← satDefinition B TAUT f 2 (← parse "p \\/ q")
    [← pl ["p \\/ q", "~p"], ← pl ["p \\/ q", "~q"], ← pl ["~(p \\/ q)", "p:bool", "q:bool"]]
  let d3 ← satDefinition B TAUT f 3 (← parse "p ==> q")
    [← pl ["p ==> q", "p:bool"], ← pl ["p ==> q", "~q"],
     ← pl ["~(p ==> q)", "~p", "q:bool"]]
  let d4 ← satDefinition B TAUT f 4 (← parse "(p:bool) = q")
    [← pl ["~(p <=> q)", "~p", "q:bool"], ← pl ["~(p <=> q)", "p:bool", "~q"],
     ← pl ["p <=> q", "p:bool", "q:bool"], ← pl ["p <=> q", "~p", "~q"]]
  let d5 ← satDefinition B TAUT f 5 (← parse "if r then p:bool else q")
    [← pl ["~(if r then p:bool else q)", "~r", "p:bool"],
     ← pl ["~(if r then p:bool else q)", "r:bool", "q:bool"],
     ← pl ["if r then p:bool else q", "~r", "~p"],
     ← pl ["if r then p:bool else q", "r:bool", "~q"],
     ← pl ["~(if r then p:bool else q)", "p:bool", "q:bool"],
     ← pl ["if r then p:bool else q", "~p", "~q"]]
  -- sat_define (525)
  let r ← parse "r:bool"
  let defineT ← und "(T <=> F) ==> F"
  let defineF ← liftExcept (ASSUME (← parse "F"))
  -- SAT_TRUTH_CLAUSES (592), SAT_RULE (603)
  let SAT_TRUTH_CLAUSES ← tautS satTruthClausesText
  let t ← parse "T"
  let ruleConv ← ExceptT.mk (GEN_REWRITE_CONV B topDepthConvIO [SAT_TRUTH_CLAUSES, C.COND_CLAUSES])
  pure { p, q, r, f, t, resolvePth, litfixNeg, litfixPos, falsifyOr, falsifyImp, falsifyAnd,
         falsifyNt, falsifyNf, conjAnd1, conjAnd2, conjOr1, conjOr2, conjImp1, conjImp2, conjNn,
         definitions := [d1, d2, d3, d4, d5], defineT, defineF, SAT_TRUTH_CLAUSES, ruleConv,
         ccontrPth := C.ccontrPth, ccontrP := mk_var "P" bool_ty }

end HolCore.Sat

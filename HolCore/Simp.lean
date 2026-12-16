/- File: Simp.lean
Simplification and rewriting.
Original       John Harrison, University of Cambridge Computer Laboratory
Original (c) Copyright, University of Cambridge 1998
Original (c) Copyright, John Harrison 1998-2007
Lean4 translation by Chris Walton 2026
-/

import HolCore.Bool
import HolCore.Basics
import HolCore.Fusion
import HolCore.Nets
import HolCore.Equal
import HolCore.Drule
import HolCore.Tactics
import HolCore.Itab
import HolCore.Parser

open HolCore.Kernel HolCore.Basics HolCore.Lib HolCore.Bool HolCore.Nets
     HolCore.Equal HolCore.Drule HolCore.Tactics HolCore.Itab HolCore.Parser

namespace HolCore.Simp

/- ---------------------------------------------------------------------- -/
/- Generalized conversion (conversion plus a priority).                   -/
/- ---------------------------------------------------------------------- -/

/-- A generalized conversion: a priority together with an (IO) conversion. -/
abbrev gconv := Int × ioconv

/-- nets.ml's `enter` on `(priority, conv)` pairs: OCaml's `compare` orders
    them by priority and raises on the conversions, so equal priorities keep
    insertion order and an entry is never a duplicate. -/
def enter_gconv (lconsts : List term) (tmelem : term × gconv) (nt : net gconv) :
    IO (Except String (net gconv)) :=
  enterBy (fun _ _ => false) (fun x h => x.1 < h.1) lconsts tmelem nt

/- ---------------------------------------------------------------------- -/
/- Primitive rewriting conversions: unconditional and conditional equations. -/
/- ---------------------------------------------------------------------- -/

/-- Rewrite with an equational theorem by matching its LHS. -/
def REWR_CONV (B : BoolThms) (th : thm) : ioconv :=
  fun tm => PART_MATCH B lhs th tm

/-- Rewrite with a conditional equation `|- c ==> (l = r)` by matching `l`. -/
def IMP_REWR_CONV (B : BoolThms) (th : thm) : ioconv :=
  fun tm => PART_MATCH B (fun t => do lhs (← Basics.dest_imp t).2) th tm

/-- `REWR_CONV th` with PART_MATCH's set-up done now (`PART_MATCH_STAGED`),
    for conversions that are kept and applied many times (net elements). -/
def REWR_CONV_STAGED (B : BoolThms) (th : thm) : IO ioconv :=
  PART_MATCH_STAGED B lhs th

/-- `IMP_REWR_CONV th`, staged as `REWR_CONV_STAGED`. -/
def IMP_REWR_CONV_STAGED (B : BoolThms) (th : thm) : IO ioconv :=
  PART_MATCH_STAGED B (fun t => do lhs (← Basics.dest_imp t).2) th

/- ---------------------------------------------------------------------- -/
/- Versions with ordered rewriting. We must have l' > r' for the rewrite  -/
/- |- l = r (or |- c ==> (l = r)) to apply.                               -/
/- ---------------------------------------------------------------------- -/

/-- Ordered rewrite: apply `REWR_CONV th` only if the result `l = r` has
    `ord l r`. -/
def ORDERED_REWR_CONV (B : BoolThms) (ord : term → term → Bool) (th : thm) :
    ioconv := fun tm => do
  match ← (REWR_CONV B th tm : IO (Except String thm)) with
  | .error e => return .error e
  | .ok thm =>
    match dest_eq (concl thm) with
    | .error e => return .error e
    | .ok (l, r) =>
      if ord l r then return .ok thm
      else return .error "ORDERED_REWR_CONV: wrong orientation"

/-- Ordered conditional rewrite (checks the orientation of the equation under
    the antecedent). -/
def ORDERED_IMP_REWR_CONV (B : BoolThms) (ord : term → term → Bool) (th : thm) :
    ioconv := fun tm => do
  match ← (IMP_REWR_CONV B th tm : IO (Except String thm)) with
  | .error e => return .error e
  | .ok thm =>
    match (do dest_eq (← rand (concl thm)) : Except String (term × term)) with
    | .error e => return .error e
    | .ok (l, r) =>
      if ord l r then return .ok thm
      else return .error "ORDERED_IMP_REWR_CONV: wrong orientation"

/-- `ORDERED_REWR_CONV ord th` with the rewrite staged. -/
def ORDERED_REWR_CONV_STAGED (B : BoolThms) (ord : term → term → Bool) (th : thm) :
    IO ioconv := do
  let c ← REWR_CONV_STAGED B th
  return fun tm => do
    match ← c tm with
    | .error e => return .error e
    | .ok thm =>
      match dest_eq (concl thm) with
      | .error e => return .error e
      | .ok (l, r) =>
        if ord l r then return .ok thm
        else return .error "ORDERED_REWR_CONV: wrong orientation"

/-- `ORDERED_IMP_REWR_CONV ord th` with the rewrite staged. -/
def ORDERED_IMP_REWR_CONV_STAGED (B : BoolThms) (ord : term → term → Bool) (th : thm) :
    IO ioconv := do
  let c ← IMP_REWR_CONV_STAGED B th
  return fun tm => do
    match ← c tm with
    | .error e => return .error e
    | .ok thm =>
      match (do dest_eq (← rand (concl thm)) : Except String (term × term)) with
      | .error e => return .error e
      | .ok (l, r) =>
        if ord l r then return .ok thm
        else return .error "ORDERED_IMP_REWR_CONV: wrong orientation"

/- ---------------------------------------------------------------------- -/
/- Standard AC-compatible term ordering: a "dynamic" lexicographic ordering. -/
/-                                                                        -/
/- This is a slight hack to make AC normalization work. However I *think* -/
/- it's properly AC compatible, i.e. monotonic and total, WF on ground terms -/
/- (over necessarily finite signature) and with the properties for any    -/
/- binary operator +:                                                     -/
/-                                                                        -/
/-         (x + y) + z > x + (y + z)                                      -/
/-         x + y > y + x                   iff x > y                       -/
/-         x + (y + z) > y + (x + z)       iff x > y                       -/
/-                                                                        -/
/- The idea is that when invoking lex ordering with identical head operator -/
/- "f", one sticks "f" at the head of an otherwise arbitrary ordering on   -/
/- subterms (the built-in CAML one). This avoids the potentially inefficient -/
/- calculation of term size in the standard orderings.                    -/
/- ---------------------------------------------------------------------- -/

/-- Lexicographic extension of an ordering to argument lists. -/
private def lexify (ord : term → term → Bool) : List term → List term → Bool
  | [], _ => false
  | _, [] => true
  | h1 :: t1, h2 :: t2 => ord h1 h2 || (h1 == h2 && lexify ord t1 t2)

/-- Dynamic lexicographic term ordering with distinguished top constant. -/
private partial def dyn_order (top : term) (tm1 tm2 : term) : Bool :=
  let (f1, args1) := strip_comb tm1
  let (f2, args2) := strip_comb tm2
  if f1 == f2 then lexify (dyn_order f1) args1 args2
  else if f2 == top then false
  else if f1 == top then true
  else compare f1 f2 == Ordering.gt

/-- The AC-compatible dynamic term ordering used for ordered rewriting. -/
def term_order : term → term → Bool := dyn_order (.Const "T" bool_ty)

/- ---------------------------------------------------------------------- -/
/- Create a gconv net for a theorem as a (cond) rewrite. The "rep" flag   -/
/- will cause any trivially looping rewrites to be modified, and any that  -/
/- are permutative to be ordered w.r.t. the standard order. The idea is that -/
/- this flag will be set iff the conversion is going to get repeated.     -/
/- This includes a completely ad hoc but useful special case for ETA_AX,  -/
/- which forces a first order match (otherwise it would loop on a lambda). -/
/- ---------------------------------------------------------------------- -/

/-- Add `th` (as a rewrite, possibly conditional) to a gconv net. -/
def net_of_thm (B : BoolThms) (rep : Bool) (th : thm) (sofar : net gconv) :
    IO (Except String (net gconv)) := do
  let tm := concl th
  let lconsts := freesl (hyp th)
  let matchable (l r : term) : IO Bool := do
    match ← (term_match lconsts l r : IO (Except String instantiation)) with
    | .ok _ => return true | .error _ => return false
  -- `rep && matchable l r && matchable r l`, short-circuiting as in OCaml.
  -- (A `(← ..)` inside a condition runs before the condition is tested, and
  -- `term_match` draws genvars on higher-order patterns.)
  let bothMatch (l r : term) : IO Bool := do
    if !rep then return false
    if ← matchable l r then matchable r l else return false
  match tm with
  -- ETA_AX special case: |- (\x. v x) = v (falls through to plain eq otherwise).
  -- `v` must be a variable: simp.ml 96 patterns `Abs(x,Comb(Var(s,ty) as v,x'))`,
  -- so e.g. `|- (\x. SUC x) = SUC` takes the plain-equation arm instead.
  | .Comb (.Comb (.Const "=" _) (.Abs x (.Comb v x'))) v' =>
      if is_var v && x' == x && v' == v && !(x == v) then
        let conv : ioconv := fun t => do
          match t with
          | .Abs y (.Comb tf y') =>
              if y == y' && !(free_in y tf) then
                match ← (term_match [] v tf : IO (Except String instantiation)) with
                | .ok i => return INSTANTIATE i th
                | .error e => return .error e
              else return .error "REWR_CONV (ETA_AX special case)"
          | _ => return .error "REWR_CONV (ETA_AX special case)"
        enter_gconv lconsts (.Abs x (.Comb v x'), (1, conv)) sofar
      else
        -- LHS is an abstraction but not the eta shape: treat as a plain equation.
        let l := term.Abs x (.Comb v x')
        if rep && free_in l v' then
          match B.EQT_INTRO th with
          | .error e => return .error e
          | .ok th' => enter_gconv lconsts (l, (1, ← REWR_CONV_STAGED B th')) sofar
        else if ← bothMatch l v' then
          enter_gconv lconsts (l, (1, ← ORDERED_REWR_CONV_STAGED B term_order th)) sofar
        else enter_gconv lconsts (l, (1, ← REWR_CONV_STAGED B th)) sofar
  -- plain equation |- l = r
  | .Comb (.Comb (.Const "=" _) l) r =>
      if rep && free_in l r then
        match B.EQT_INTRO th with
        | .error e => return .error e
        | .ok th' => enter_gconv lconsts (l, (1, ← REWR_CONV_STAGED B th')) sofar
      else if ← bothMatch l r then
        enter_gconv lconsts (l, (1, ← ORDERED_REWR_CONV_STAGED B term_order th)) sofar
      else enter_gconv lconsts (l, (1, ← REWR_CONV_STAGED B th)) sofar
  -- conditional |- c ==> (l = r)
  | .Comb (.Comb _ _t) (.Comb (.Comb (.Const "=" _) l) r) =>
      if rep && free_in l r then
        match (do B.DISCH _t (← B.EQT_INTRO (← B.UNDISCH th)) : Except String thm) with
        | .error e => return .error e
        | .ok th' => enter_gconv lconsts (l, (3, ← IMP_REWR_CONV_STAGED B th')) sofar
      else if ← bothMatch l r then
        enter_gconv lconsts (l, (3, ← ORDERED_IMP_REWR_CONV_STAGED B term_order th)) sofar
      else enter_gconv lconsts (l, (3, ← IMP_REWR_CONV_STAGED B th)) sofar
  | _ => return .error "net_of_thm"

/-- Create a gconv net for a conversion with a term index. -/
def net_of_conv (tm : term) (conv : ioconv) (sofar : net gconv) :
    IO (Except String (net gconv)) :=
  enter_gconv [] (tm, (2, conv)) sofar

/-- Create a gconv net for a congruence rule (in canonical form!) -/
def net_of_cong (B : BoolThms) (th : thm) (sofar : net gconv) :
    IO (Except String (net gconv)) := do
  -- repeat (fun (tm,m) => (snd(dest_imp tm), m+1)) (concl th, 0)
  let step (p : term × Nat) : Except String (term × Nat) := do
    return ((← Basics.dest_imp p.1).2, p.2 + 1)
  let (conc, n) := repeat' step (concl th, 0)
  if n == 0 then return .error "net_of_cong: Non-implicational congruence"
  else
    match lhs conc with
    | .error e => return .error e
    | .ok pat =>
        -- conv = GEN_PART_MATCH (lhand o funpow n rand) th   (simp.ml 134).
        -- The selector type `term → Except String term` can carry the failure,
        -- so propagate `rand`'s failure (via `funpowM`) exactly as OCaml's
        -- `funpow n rand` raises, instead of stopping at a failed `rand`.
        let partfn : term → Except String term :=
          fun x => do lhand (← funpowM n rand x)
        let conv ← GEN_PART_MATCH_STAGED B partfn th
        enter_gconv [] (pat, (4, conv)) sofar

/- ---------------------------------------------------------------------- -/
/- Rewriting (and application of other conversions) based on a convnet.   -/
/- ---------------------------------------------------------------------- -/

/-- Apply the first applicable conversion found in the net for `tm`. -/
def REWRITES_CONV (net : net gconv) (tm : term) : IO (Except String thm) :=
  -- `tryfind (fun (_,cnv) -> cnv tm) pconvs`, failing with REWRITES_CONV's
  -- message; a loop over the candidates (no closure per call)
  let rec go : List gconv → IO (Except String thm)
    | [] => return .error "REWRITES_CONV"
    | (_, cnv) :: rest => do
      match ← cnv tm with
      | r@(.ok _) => return r
      | .error _ => go rest
  go (lookup tm net)

/- ---------------------------------------------------------------------- -/
/- IO-conversion combinators (the simp layer's convs are IO-valued).      -/
/- ---------------------------------------------------------------------- -/

/-- Sequencing of IO conversions (`THENC` for `ioconv`). -/
def thencIO (c1 c2 : ioconv) : ioconv := fun tm => do
  match ← (c1 tm : IO (Except String thm)) with
  | .error e => return .error e
  | .ok th1 =>
    match rand (concl th1) with
    | .error e => return .error e
    | .ok r =>
      match ← (c2 r : IO (Except String thm)) with
      | .error e => return .error e
      | .ok th2 => return (TRANS th1 th2)

/-- Alternation of IO conversions (`ORELSEC` for `ioconv`). -/
def orelsecIO (c1 c2 : ioconv) : ioconv := fun tm => do
  match ← (c1 tm : IO (Except String thm)) with
  | .ok r => return .ok r
  | .error _ => (c2 tm : IO (Except String thm))

/-- Identity IO conversion. -/
def allConvIO : ioconv := fun tm => return .ok (REFL tm)

/-- Repeat an IO conversion until it fails (`REPEATC` for `ioconv`). -/
partial def repeatcIO (c : ioconv) : ioconv := fun t =>
  orelsecIO (thencIO c (repeatcIO c)) allConvIO t

/-- `CONV_RULE` for an IO conversion. -/
def convRuleIO (c : ioconv) (th : thm) : IO (Except String thm) := do
  match ← (c (concl th) : IO (Except String thm)) with
  | .error e => return .error e
  | .ok eq => return (EQ_MP eq th)

/- ---------------------------------------------------------------------- -/
/- Rewrite maker for ordinary and conditional rewrites (via "cf" flag).   -/
/-                                                                        -/
/- We follow Don in going from ~(s = t) to (s = t) = F *and* (t = s) = F. -/
/- Well, why not? However, we don't abandon s = t where FV(t) is not a    -/
/- subset of FV(s) in favour of (s = t) = T, as he does.                  -/
/- Note: looping rewrites are not discarded here, only when netted.       -/
/- ---------------------------------------------------------------------- -/

/-- Cache for `mk_rewrites`' two `ITAUT` helper lemmas (computed once). -/
initialize theMkRewritesLemmas : IO.Ref (Option (thm × thm)) ← IO.mkRef none

/-- Get (computing and caching once) the two helper lemmas used by
    `mk_rewrites`: `|- (p ==> q ==> r) <=> (p /\ q ==> r)` and
    `|- (!x. P x ==> Q) <=> ((?x. P x) ==> Q)`. -/
def mkRewritesLemmas (B : BoolThms) : IO (Except String (thm × thm)) := do
  match ← theMkRewritesLemmas.get with
  | some p => return .ok p
  | none => do
    match ← (parse_term "p ==> q ==> r <=> p /\\ q ==> r" : IO (Except String term)) with
    | .error e => return .error e
    | .ok t1 =>
      match ← (parse_term "(!x. P x ==> Q) <=> (?x. P x) ==> Q" : IO (Except String term)) with
      | .error e => return .error e
      | .ok t2 =>
        match ← (ITAUT B t1 : IO (Except String thm)) with
        | .error e => return .error e
        | .ok l1 =>
          match ← (ITAUT B t2 : IO (Except String thm)) with
          | .error e => return .error e
          | .ok l2 => do theMkRewritesLemmas.set (some (l1, l2)); return .ok (l1, l2)

/-- Turn a theorem into a list of rewrite rules (splitting conjunctions,
    stripping universals/implications, handling negations and non-equations).
    `cf` enables conditional-rewrite (context) collection. IO-valued (uses
    `ITAUT` for its helper lemmas and the IO rewriting conversions). -/
partial def mk_rewrites (B : BoolThms) (cf : Bool) (th : thm) (sofar : List thm) :
    IO (Except String (List thm)) := ExceptT.run do
  -- helper lemmas via ITAUT (computed once, cached)
  let (l1, l2) ← (mkRewritesLemmas B : IO (Except String (thm × thm)))
  let IMP_CONJ_CONV : ioconv := REWR_CONV B l1
  let IMP_EXISTS_RULE (v : term) (th : thm) : IO (Except String thm) := do
    match B.GEN v th with
    | .error e => return .error e
    | .ok gth => (convRuleIO (REWR_CONV B l2) gth : IO (Except String thm))
  -- collect_condition
  let collect_condition (oldhyps : List term) (th : thm) : ExceptT String IO thm := do
    let conds := subtract (hyp th) oldhyps
    if conds == [] then return th
    else
      let jth ← liftExcept (itlistM B.DISCH conds th)
      let kth ← (convRuleIO (repeatcIO IMP_CONJ_CONV) jth : IO (Except String thm))
      let (cond, eqn) ← liftExcept (Basics.dest_imp (concl kth))
      let fvs := subtract (subtract (frees cond) (frees eqn)) (freesl oldhyps)
      -- itlist IMP_EXISTS_RULE fvs kth
      let rec go : List term → thm → ExceptT String IO thm
        | [], t => return t
        | v :: vs, t => do
            let t' ← go vs t
            (IMP_EXISTS_RULE v t' : IO (Except String thm))
      go fvs kth
  -- split_rewrites
  let rec split_rewrites (oldhyps : List term) (cf : Bool) (th : thm)
      (sofar : List thm) : ExceptT String IO (List thm) := do
    let tm := concl th
    if is_forall tm then
      split_rewrites oldhyps cf (← liftExcept (B.SPEC_ALL th)) sofar
    else if is_conj tm then do
      let c2 ← liftExcept (B.CONJUNCT2 th)
      let rest ← split_rewrites oldhyps cf c2 sofar
      let c1 ← liftExcept (B.CONJUNCT1 th)
      split_rewrites oldhyps cf c1 rest
    else if is_imp tm && cf then
      split_rewrites oldhyps cf (← liftExcept (B.UNDISCH th)) sofar
    else if is_eq tm then do
      if cf then
        let cth ← collect_condition oldhyps th
        return (cth :: sofar)
      else return (th :: sofar)
    else if is_neg tm then do
      let ths ← split_rewrites oldhyps cf (← liftExcept (B.EQF_INTRO th)) sofar
      if is_eq (← liftExcept (rand tm)) then
        split_rewrites oldhyps cf (← liftExcept (B.EQF_INTRO (← liftExcept (GSYM th)))) ths
      else return ths
    else
      split_rewrites oldhyps cf (← liftExcept (B.EQT_INTRO th)) sofar
  split_rewrites (hyp th) cf th sofar

/- ---------------------------------------------------------------------- -/
/- Decision procedures may accumulate their state in different ways (e.g. -/
/- term nets and predicate-indexed lists of Horn clauses). To allow mixing -/
/- of arbitrary types for state storage, we use a trick due to RJB via DRS. -/
/- ---------------------------------------------------------------------- -/

/-- A prover bundles an (IO) conversion with a way to augment its state with
    new theorems, yielding a new prover.
    The augmentor is an IO function because OCaml's can make a `lazy` value
    (satisfy_prover), which here is a memo cell (`LazyFacts`).  `IO` cannot
    appear in the constructor (the kernel does not unfold it in the
    positivity check), so `Prover` takes its unfolding
    `ST.Internal.Void IO.RealWorld → EST.Out IO.Error IO.RealWorld _`, which is the same
    type by definition (as `WithContext.raw` in ImpConv). -/
inductive prover where
  | NoProver : prover
  | Prover : ioconv → (List thm → ST.Internal.Void IO.RealWorld → EST.Out IO.Error IO.RealWorld prover) → prover

instance : Inhabited prover := ⟨.NoProver⟩

/-- Build a prover from an applicator and an augmentor over a state. -/
partial def mk_prover {σ : Type} (applicator : σ → ioconv)
    (augmentor : σ → List thm → IO σ) : σ → prover :=
  fun state =>
    .Prover (applicator state)
      ((fun thms => do return mk_prover applicator augmentor (← augmentor state thms)) :
        List thm → IO prover)

/-- Augment a prover with additional theorems. -/
def augment : prover → List thm → IO prover
  | .NoProver, _ => pure .NoProver
  | .Prover _ aug, thms => (aug thms : IO prover)

/-- Apply a prover's conversion to a term. -/
def apply_prover : prover → ioconv
  | .NoProver, _ => pure (.error "apply_prover")
  | .Prover conv _, tm => conv tm

/- ---------------------------------------------------------------------- -/
/- A prover for existential goals ?x1 ... xn. p1 /\ ... /\ pk that picks  -/
/- the witnesses so that each pi is a fact from the context, in the style -/
/- of Don Syme's SATISFY in hol98. It works constructively: the theorem   -/
/- it returns is the instance |- p1' /\ ... /\ pk' with the witnesses     -/
/- plugged in, not the existential itself, so the witnesses can be read   -/
/- off by matching. This is used to instantiate extra variables in        -/
/- conditions. The facts are only extracted from the context theorems     -/
/- when first needed.                                                     -/
/- ---------------------------------------------------------------------- -/

/-- satisfy_prover's `t_tm = \`T\`` (simp.ml 218), parsed once when simp.ml
    defines satisfy_prover; SessionCore/Simp.lean sets it at that point. -/
initialize theSatisfyTTm : IO.Ref (Option term) ← IO.mkRef none

/-- satisfy_prover's `facts_of` (simp.ml 219-225). -/
partial def satisfy_facts_of (B : BoolThms) (th : thm) (acc : List thm) :
    ExceptT String IO (List thm) := do
  let tm := concl th
  if is_forall tm then satisfy_facts_of B (← liftExcept (B.SPEC_ALL th)) acc
  else if is_conj tm then
    -- `facts_of (CONJUNCT1 th) (facts_of (CONJUNCT2 th) acc)`, right to left
    let acc' ← satisfy_facts_of B (← liftExcept (B.CONJUNCT2 th)) acc
    satisfy_facts_of B (← liftExcept (B.CONJUNCT1 th)) acc'
  else if is_imp tm then pure acc
  else if tm == ((← (theSatisfyTTm.get : IO _)).getD (.Const "T" bool_ty)) then pure acc
  else pure (th :: acc)
where liftExcept {α : Type} (x : Except String α) : ExceptT String IO α := ExceptT.mk (pure x)

/-- OCaml's `Lazy.t` for satisfy_prover's facts: a cell holding the result
    once forced (a failure is kept too, as OCaml re-raises it). -/
structure LazyFacts where
  cell : IO.Ref (Option (Except String (List thm)))
  compute : IO (Except String (List thm))

/-- `Lazy.force`; `none` is satisfy_prover's initial `lazy []`. -/
def LazyFacts.force : Option LazyFacts → IO (Except String (List thm))
  | none => pure (.ok [])
  | some l => do
  match ← l.cell.get with
  | some v => pure v
  | none => do
    let v ← l.compute
    l.cell.set (some v)
    pure v

/-- `lazy e`: a new unforced cell. -/
def LazyFacts.mk' (compute : IO (Except String (List thm))) : IO LazyFacts := do
  return { cell := ← IO.mkRef none, compute }

/-- satisfy_prover's `satisfy` (simp.ml 225-233): instantiate the variables
    `vs` so that each conjunct is a fact, backtracking over the facts. -/
partial def satisfy_go (facts : List thm) (vs : List term) (i : instantiation) :
    List term → IO (Except String instantiation)
  | [] => pure (.ok i)
  | c :: ocjs => do
    match instantiate i c with
    | .error e => pure (.error e)
    | .ok c' =>
      let lconsts := subtract (frees c') vs
      let (bcs, insts, _) := i
      -- `tryfind (fun th -> ...) facts`
      let rec tf : List thm → IO (Except String instantiation)
        | [] => pure (.error "tryfind")
        | th :: rest => do
          match ← term_match lconsts c' (concl th) with
          | .error _ => tf rest
          | .ok (bcs', insts', tyin) =>
            if tyin.any (fun (ty, v) => ty != v) then tf rest
            else
              match ← satisfy_go facts vs (bcs' ++ bcs, insts' ++ insts, []) ocjs with
              | .ok r => pure (.ok r)
              | .error _ => tf rest
      tf facts

/-- satisfy_prover's `prove` (simp.ml 234-236). -/
partial def satisfy_prove (B : BoolThms) (facts : List thm) (tm : term) : Except String thm :=
  if is_conj tm then do
    -- `CONJ (prove facts (lhand tm)) (prove facts (rand tm))`, right to left
    let r ← satisfy_prove B facts (← rand tm)
    let l ← satisfy_prove B facts (← lhand tm)
    B.CONJ l r
  else match facts.find? (fun th => aconv (concl th) tm) with
    | some th => .ok th
    | none => .error "find"

/-- satisfy_prover's `apply` (simp.ml 237-244). -/
def satisfy_apply (B : BoolThms) (lfacts : Option LazyFacts) : ioconv :=
  fun tm => do
    let (vs, bod) := strip_exists tm
    if vs.isEmpty then return .error "satisfy_prover"
    match ← LazyFacts.force lfacts with
    | .error e => return .error e
    | .ok facts =>
      -- The vs are renamed apart from the term and the facts, so that the
      -- matching cannot confuse them with variables of the facts.
      let gvs := genvars (tm :: facts.map concl) (vs.map type_of)
      match (do return (← vsubst (List.zip gvs vs)) bod : Except String term) with
      | .error e => return .error e
      | .ok gbod =>
        match ← satisfy_go facts gvs ([], [], []) (conjuncts gbod) with
        | .error e => return .error e
        | .ok i => return (do satisfy_prove B facts (← instantiate i gbod))

/-- `itlist facts_of thl acc`. -/
def satisfy_facts_list (B : BoolThms) : List thm → List thm → ExceptT String IO (List thm)
  | [], acc => pure acc
  | t :: ts, acc => do satisfy_facts_of B t (← satisfy_facts_list B ts acc)

/-- simp.ml's `satisfy_prover` (207-247).  OCaml's `lazy` state is a
    `LazyFacts` cell, forced once by `satisfy_apply`; the initial `lazy []`
    is `none`. -/
def satisfy_prover (B : BoolThms) : prover :=
  mk_prover (satisfy_apply B)
    (fun lfacts thl => do return some (← LazyFacts.mk' (do
      match ← LazyFacts.force lfacts with
      | .error e => pure (.error e)
      | .ok fs => (satisfy_facts_list B thl fs).run)))
    none

/- ---------------------------------------------------------------------- -/
/- Find an instantiation of the variables vs in a term tm by getting one  -/
/- of the provers to prove "?vs. <the conjuncts of tm involving vs>" in   -/
/- that constructive way. Any existential quantifiers round tm are        -/
/- treated in the same way, so they can be "seen through" when choosing   -/
/- the instantiation. Proving the instance of tm is left to the caller.   -/
/- ---------------------------------------------------------------------- -/

/-- simp.ml's `find_witnesses` (257-268). -/
def find_witnesses (provers : List prover) (vs : List term) (tm : term) :
    IO (Except String instantiation) := do
  let (evs, bod) := strip_exists tm
  let avs := vs ++ evs
  match list_mk_conj ((conjuncts bod).filter (fun c => avs.any (fun v => vfree_in v c))) with
  | .error e => return .error e
  | .ok p =>
    match list_mk_exists avs p with
    | .error e => return .error e
    | .ok q =>
      let lconsts := subtract (frees p) avs
      -- `tryfind (fun pr -> ...) provers`
      let rec tf : List prover → IO (Except String instantiation)
        | [] => return .error "tryfind"
        | pr :: rest => do
          match ← apply_prover pr q with
          | .error _ => tf rest
          | .ok th =>
            match ← term_match lconsts p (concl th) with
            | .error _ => tf rest
            | .ok (bcs, insts, tyin) =>
              if tyin.any (fun (ty, v) => ty != v) then tf rest
              else return .ok (bcs.filter (fun (_, v) => mem v vs),
                               insts.filter (fun (_, v) => mem v vs), [])
      tf provers

/- ---------------------------------------------------------------------- -/
/- Type of simpsets. We have a convnet containing rewrites (implicational -/
/- and otherwise), other term-indexed context-free conversions like       -/
/- BETA_CONV, and congruence rules. Then there is a list of provers that   -/
/- have their own way of storing and using context, and finally a rewrite  -/
/- maker function, to allow customization.                                -/
/-                                                                        -/
/- We also have a type of (traversal) strategy, following Konrad.         -/
/- ---------------------------------------------------------------------- -/

/-- A simpset: rewrite/congruence net, subprover list, and a rewrite maker.

    HOL Light's simpset also stores a condition-prover transformer
    (`strategy → strategy`), but that makes the type non-strictly-positive,
    which Lean rejects. Since every library simpset uses the default
    `basic_prover`, we drop the field and call `basic_prover` directly from
    `IMP_REWRITES_CONV`; `ss_of_prover` is kept as a no-op. -/
inductive simpset where
  | Simpset : net gconv →                                         -- Rewrites & congruences
              List prover →                                       -- Subprovers for prover
              (thm → List thm → IO (Except String (List thm))) →  -- Rewrite maker
              simpset

/-- A traversal strategy: given a simpset, a depth level, and a term, produce a
    rewrite theorem (IO-valued). -/
abbrev strategy := simpset → Int → term → IO (Except String thm)

/- ---------------------------------------------------------------------- -/
/- Very simple prover: recursively simplify then try provers. For a goal  -/
/- ?x1 ... xn. p we first try to find witnesses using the provers and     -/
/- then prove the instance of p recursively. Since provers may return     -/
/- instances for existential goals, EXISTS_INSTANCE turns these into the  -/
/- existential.                                                           -/
/- ---------------------------------------------------------------------- -/

/-- basic_prover's `EXISTS_INSTANCE` (simp.ml 296-305). -/
def EXISTS_INSTANCE (B : BoolThms) (tm : term) (th : thm) : IO (Except String thm) := do
  if aconv (concl th) tm then return .ok th
  let (vs, bod) := strip_exists tm
  match ← term_match (subtract (frees bod) vs) bod (concl th) with
  | .error e => return .error e
  | .ok i =>
    let rec build (tm : term) : List term → Except String thm
      | [] => if aconv (concl th) tm then .ok th else .error ""
      | w :: ows => do
        let (v, b) ← dest_exists tm
        let b' := (← vsubst [(w, v)]) b
        B.EXISTS (tm, w) (← build b' ows)
    return (do build tm (← vs.mapM (instantiate i)))

/-- The basic condition-prover (simp.ml 306-320): for an existential goal,
    find witnesses with the provers and prove the instance; otherwise
    simplify with `strat`, then either read off the proof (`EQT_ELIM`) or
    discharge via a subprover. -/
partial def basic_prover (B : BoolThms) (strat : strategy) (ss : simpset)
    (lev : Int) (tm : term) : IO (Except String thm) := do
  let (.Simpset _ provers _) := ss
  -- `try let vs,bod = strip_exists tm in ... with Failure _ -> ...`: the
  -- recursive call's failure falls through too
  let viaWitnesses : IO (Except String thm) := do
    let (vs, bod) := strip_exists tm
    if vs.isEmpty then return .error ""
    match ← find_witnesses provers vs bod with
    | .error e => return .error e
    | .ok i =>
      match instantiate i bod with
      | .error e => return .error e
      | .ok ibod =>
        match ← basic_prover B strat ss lev ibod with
        | .error e => return .error e
        | .ok th => EXISTS_INSTANCE B tm th
  match ← viaWitnesses with
  | .ok r => return .ok r
  | .error _ =>
  -- sth = try strat ss lev tm with _ -> REFL tm
  let sth ← (do
    match ← (strat ss lev tm : IO (Except String thm)) with
    | .ok r => pure r
    | .error _ => pure (REFL tm))
  match B.EQT_ELIM sth with
  | .ok r => return .ok r
  | .error _ => do
    match rand (concl sth) with
    | .error e => return .error e
    | .ok rhs =>
      -- tth = tryfind (fun pr -> EXISTS_INSTANCE tm' (apply_prover pr tm')) provers
      let rec tryProvers : List prover → IO (Except String thm)
        | [] => return .error "basic_prover"
        | pr :: rest => do
            match ← (apply_prover pr rhs : IO (Except String thm)) with
            | .ok tth0 =>
              match ← EXISTS_INSTANCE B rhs tth0 with
              | .ok tth => return (do EQ_MP (← SYM sth) tth)
              | .error _ => tryProvers rest
            | .error _ => tryProvers rest
      tryProvers provers

/- ---------------------------------------------------------------------- -/
/- Functions for changing or augmenting components of simpsets.           -/
/- ---------------------------------------------------------------------- -/

/-- Add rewrite theorems to a simpset's net. -/
def ss_of_thms (B : BoolThms) (thms : List thm) (ss : simpset) :
    IO (Except String simpset) := do
  let (.Simpset nt provers rewmaker) := ss
  -- cthms = itlist rewmaker thms []
  let rec mkAll : List thm → List thm → IO (Except String (List thm))
    | [], acc => return .ok acc
    | t :: ts, acc => do
        match ← (mkAll ts acc : IO (Except String (List thm))) with
        | .error e => return .error e
        | .ok acc' => (rewmaker t acc' : IO (Except String (List thm)))
  match ← (mkAll thms [] : IO (Except String (List thm))) with
  | .error e => return .error e
  | .ok cthms =>
    -- net' = itlist (net_of_thm true) cthms net   (right fold: last first)
    let rec addAll : List thm → net gconv → IO (Except String (net gconv))
      | [], n => return .ok n
      | t :: ts, n => do
          match ← (addAll ts n : IO (Except String (net gconv))) with
          | .error e => return .error e
          | .ok n' => (net_of_thm B true t n' : IO (Except String (net gconv)))
    match ← (addAll cthms nt : IO (Except String (net gconv))) with
    | .error e => return .error e
    | .ok nt' => return .ok (.Simpset nt' provers rewmaker)

/-- Add a term-indexed conversion to a simpset. -/
def ss_of_conv (keytm : term) (conv : ioconv) (ss : simpset) :
    IO (Except String simpset) := do
  let (.Simpset nt provers rewmaker) := ss
  match ← (net_of_conv keytm conv nt : IO (Except String (net gconv))) with
  | .error e => return .error e
  | .ok nt' => return .ok (.Simpset nt' provers rewmaker)

/-- Add congruence rules to a simpset. -/
def ss_of_congs (B : BoolThms) (thms : List thm) (ss : simpset) :
    IO (Except String simpset) := do
  let (.Simpset nt provers rewmaker) := ss
  -- net' = itlist net_of_cong thms net   (right fold: last first)
  let rec addAll : List thm → net gconv → IO (Except String (net gconv))
    | [], n => return .ok n
    | t :: ts, n => do
        match ← (addAll ts n : IO (Except String (net gconv))) with
        | .error e => return .error e
        | .ok n' => (net_of_cong B t n' : IO (Except String (net gconv)))
  match ← (addAll thms nt : IO (Except String (net gconv))) with
  | .error e => return .error e
  | .ok nt' => return .ok (.Simpset nt' provers rewmaker)

/-- Replace the condition-prover of a simpset. A no-op in this port (see the
    `simpset` type comment); the default `basic_prover` is always used. -/
def ss_of_prover (_newprover : strategy → strategy) (ss : simpset) : simpset := ss

/-- Prepend subprovers to a simpset. -/
def ss_of_provers (newprovers : List prover) (ss : simpset) : simpset :=
  let (.Simpset nt provers rewmaker) := ss
  .Simpset nt (newprovers ++ provers) rewmaker

/-- Replace the rewrite maker of a simpset. -/
def ss_of_maker (newmaker : thm → List thm → IO (Except String (List thm)))
    (ss : simpset) : simpset :=
  let (.Simpset nt provers _) := ss
  .Simpset nt provers newmaker

/- ---------------------------------------------------------------------- -/
/- Perform a context-augmentation operation on a simpset.                 -/
/- ---------------------------------------------------------------------- -/

/-- Augment a simpset with a context theorem `cth` (augment subprovers, add
    `cth`'s rewrites to the net). -/
def AUGMENT_SIMPSET (B : BoolThms) (cth : thm) (ss : simpset) :
    IO (Except String simpset) := do
  let (.Simpset nt provers rewmaker) := ss
  let provers' ← provers.mapM (fun pr => augment pr [cth])
  match ← (rewmaker cth [] : IO (Except String (List thm))) with
  | .error e => return .error e
  | .ok cthms =>
    -- net' = itlist (net_of_thm true) cthms net   (right fold: last first)
    let rec addAll : List thm → net gconv → IO (Except String (net gconv))
      | [], n => return .ok n
      | t :: ts, n => do
          match ← (addAll ts n : IO (Except String (net gconv))) with
          | .error e => return .error e
          | .ok n' => (net_of_thm B true t n' : IO (Except String (net gconv)))
    match ← (addAll cthms nt : IO (Except String (net gconv))) with
    | .error e => return .error e
    | .ok nt' => return .ok (.Simpset nt' provers' rewmaker)

/- ---------------------------------------------------------------------- -/
/- Depth conversions (squash conversions).                                -/
/- ---------------------------------------------------------------------- -/

/- simp.ml 367-385: abandoning a pass that is going to be redone.  The body
   of an abstraction `\v. b` is simplified with `v` as it is and, if the
   result has a hypothesis in which `v` is free (so that ABS fails), again
   with a variable `_vk` for `v`, numbered apart from the variables of `b`
   and of the hypotheses at hand (as in ABS_CONV); under n such binders that
   took up to 2^n passes.
   The first pass is abandoned as soon as a step that is sure to be part of
   its result has such a hypothesis.  The passes under way are a stack of
   frames `(vs, cxts, stop)`; `commit th` raises `Simp_abandon f` for the
   nearest frame `f` whose variables are free in a hypothesis of `th` not
   discharged on the way (a context `cxts` of the frames in between),
   scanning outwards until a frame with `stop`.  OCaml's exception passes
   every `with Failure _` handler; here it is an IO exception (the `.error`
   results of the conversions are those handlers), caught only by the frame
   it names (OCaml's `f' == f`; frames carry a unique id). -/

/-- A pass in progress: the variables it is about, the context assumptions
    it discharges, whether a scan stops at it, and its identity. -/
structure SimpFrame where
  vs : List term
  cxts : List term
  stop : Bool
  id : Nat

/-- The stack of passes in progress (simp.ml's `frames`). -/
initialize theSimpFrames : IO.Ref (List SimpFrame) ← IO.mkRef []
/-- The source of frame identities. -/
initialize theSimpFrameId : IO.Ref Nat ← IO.mkRef 0

/-- A new frame (a new OCaml tuple: physically distinct from every other). -/
def mkSimpFrame (vs cxts : List term) (stop : Bool) : IO SimpFrame := do
  let n ← theSimpFrameId.modifyGet (fun n => (n + 1, n + 1))
  return { vs, cxts, stop, id := n }

/-- The message of the IO exception that stands for `Simp_abandon f`. -/
def simpAbandonMsg (f : SimpFrame) : String := s!"Simp_abandon {f.id}"

/-- Is `e` the `Simp_abandon` exception for frame `f`? -/
def isSimpAbandon (f : SimpFrame) (e : IO.Error) : Bool :=
  toString e == simpAbandonMsg f

/-- `within f g x`: run `g x` with `f` pushed, restoring the stack after,
    also when `g` raises. -/
def simpWithin {α : Type} (f : SimpFrame) (g : IO α) : IO α := do
  let old ← theSimpFrames.get
  theSimpFrames.set (f :: old)
  try
    let y ← g
    theSimpFrames.set old
    return y
  catch e =>
    theSimpFrames.set old
    throw e

/-- `within barrier`: a frame that stops every scan (simp.ml's `barrier`). -/
def simpBarrier {α : Type} (g : IO α) : IO α := do
  simpWithin (← mkSimpFrame [] [] true) g

/-- `commit th` (simp.ml 395-406). -/
def simpCommit (th : thm) : IO Unit := do
  let hs := hyp th
  if hs.isEmpty then return
  let rec scan (inner : List term) : List SimpFrame → IO Unit
    | [] => pure ()
    | f :: ofs => do
      let inner' := f.cxts ++ inner
      if hs.any (fun h => f.vs.any (fun v => vfree_in v h) && !(inner'.any (aconv h))) then
        throw (IO.userError (simpAbandonMsg f))
      else if f.stop then pure ()
      else scan inner' ofs
  scan [] (← theSimpFrames.get)

/-- Apply implicational rewrites from the net, discharging side-conditions via
    the simpset's condition-prover. -/
def IMP_REWRITES_CONV (B : BoolThms) (strat : strategy) (ss : simpset)
    (lev : Int) (pconvs : List gconv) (tm : term) : IO (Except String thm) := do
  let (.Simpset _ provers _) := ss
  -- `nonlooping th` (simp.ml 407-411): checked much as net_of_thm checks
  -- rewrites, the LHS must not occur in the RHS, and a permutative instance
  -- must decrease in the term ordering (`&&`/`||` short-circuit, as OCaml)
  let nonlooping (th : thm) : IO (Except String Bool) := do
    match (do dest_eq (← rand (concl th)) : Except String (term × term)) with
    | .error e => return .error e
    | .ok (l, r) =>
      let matchable (a b : term) : IO Bool := do
        match ← term_match (freesl (hyp th)) a b with
        | .ok _ => return true
        | .error _ => return false
      if free_in l r then return .ok false
      if ← matchable l r then
        if ← matchable r l then return .ok (term_order l r)
      return .ok true
  -- `tryfind (fun (n,cnv) -> ...) pconvs` (simp.ml 415-435).  EVERY step of
  -- the branch - including the final `MP th cth` - is inside the `tryfind`, so
  -- any Failure moves on to the next conversion, and exhaustion raises
  -- `tryfind`'s own message.  (A branch's specific message, such as
  -- "IMP_REWRITES_CONV: Too deep", is caught by `tryfind` and never escapes.)
  -- `commit`'s Simp_abandon is not a Failure: it leaves the `tryfind`.
  let rec go : List gconv → IO (Except String thm)
    | [] => return .error "tryfind"
    | (n, cnv) :: rest => do
        if n >= 4 then go rest
        else
          match ← (cnv tm : IO (Except String thm)) with
          | .error _ => go rest
          | .ok th =>
            let etm := concl th
            if is_eq etm then do simpCommit th; return .ok th
            else if lev <= 0 then go rest
            else
              match lhand etm with
              | .error _ => go rest
              | .ok cnd =>
                -- the condition's variables not fixed by matching the LHS
                -- (nor free in the term or the hypotheses) are instantiated
                -- with find_witnesses first, if that gives a non-looping
                -- rewrite (simp.ml 420-430)
                let mvs := subtract (frees cnd) (union (frees tm) (freesl (hyp th)))
                let th'? : Except String thm ← if mvs.isEmpty then pure (.ok th) else do
                  -- `try INSTANTIATE (within barrier (find_witnesses provers
                  -- mvs) cnd) th with Failure _ -> th`; `th1 != th`
                  -- (physically) holds just when INSTANTIATE substituted
                  -- (insts non-empty)
                  let (th1, changed) ← do
                    match ← simpBarrier (find_witnesses provers mvs cnd) with
                    | .error _ => pure (th, false)
                    | .ok i =>
                      match INSTANTIATE i th with
                      | .ok r => pure (r, !i.2.1.isEmpty)
                      | .error _ => pure (th, false)
                  match ← nonlooping th1 with
                  | .error e => pure (.error e)
                  | .ok true => pure (.ok th1)
                  | .ok false =>
                    if !changed then pure (.error "IMP_REWRITES_CONV: looping instance") else do
                    match ← nonlooping th with
                    | .error e => pure (.error e)
                    | .ok true => pure (.ok th)
                    | .ok false => pure (.error "IMP_REWRITES_CONV: looping instance")
                match th'? with
                | .error _ => go rest
                | .ok th' =>
                match lhand (concl th') with
                | .error _ => go rest
                | .ok l =>
                -- default condition-prover (see `simpset` note), within a barrier
                match ← simpBarrier (basic_prover B strat ss (lev - 1) l : IO (Except String thm)) with
                | .error _ => go rest
                | .ok cth =>
                  match B.MP th' cth with
                  | .ok r => do simpCommit r; return .ok r
                  | .error _ => go rest
  go pconvs

/-- `dest_antecedent` (simp.ml 436-439): an antecedent `!avs. t = t'` or
    `!avs. cxt ==> t = t'`. -/
def dest_antecedent (ant : term) : Except String (List term × Option term × (term × term)) :=
  let (avs, bod) := strip_forall ant
  match dest_eq bod with
  | .ok p => .ok (avs, none, p)
  | .error _ => do
    let (cxt, deq) ← Basics.dest_imp bod
    return (avs, some cxt, ← dest_eq deq)

/-- `safe_antecedents th` (simp.ml 440-445), as `can`: every antecedent has
    no bound variables and a variable right-hand side, all different.  Then
    no congruence step can fail after a successful simplification. -/
def safe_antecedents (th : thm) : Bool :=
  let ants := (splitlist Basics.dest_imp (concl th)).1
  match ants.mapM (fun a => do
      let (avs, _, (_, t')) ← dest_antecedent a
      if avs.isEmpty && is_var t' then pure t' else (Except.error "fail" : Except String term)) with
  | .error _ => false
  | .ok rhss => (setify rhss).length == rhss.length

/-- Traverse into an implicational congruence, simplifying its premises
    (simp.ml 446-465). -/
partial def RUN_SUB_CONV (B : BoolThms) (strat : strategy) (ss : simpset)
    (lev : Int) (safe triv : Bool) (th : thm) : IO (Except String thm) := ExceptT.run do
  let tm := concl th
  if is_imp tm then do
    let (avs, cxto, (t, t')) ← liftExcept (dest_antecedent (← liftExcept (lhand tm)))
    let dat : (simpset × (thm → Except String thm) × List term) ←
      match cxto with
      | none => pure (ss, (fun x => (Except.ok x : Except String thm)), [])
      | some cxt => do
          let ass ← liftExcept (ASSUME cxt)
          let ss' ← (AUGMENT_SIMPSET B ass ss : IO (Except String simpset))
          pure (ss', (fun x => B.DISCH cxt x), [cxt])
    let (ss', mk_fun, cxts) := dat
    let f ← liftM (mkSimpFrame avs cxts (!safe))
    -- `try within f (fun t -> try strat ss' lev t,false with Failure _ ->
    -- REFL t,triv) t with Simp_abandon f' when f' == f -> failwith ...`
    let r : Except String (thm × Bool) ← liftM (do
      try
        let e ← simpWithin f (do
          match ← (strat ss' lev t : IO (Except String thm)) with
          | .ok e => pure (e, false)
          | .error _ => pure (REFL t, triv))
        pure (.ok e)
      catch err =>
        if isSimpAbandon f err then
          pure (.error "RUN_SUB_CONV: bound variable free in a hypothesis")
        else throw err : IO (Except String (thm × Bool)))
    let (eth, triv') ← liftExcept r
    let eth' ← liftExcept (do B.GENL avs (← mk_fun eth))
    let th' ←
      if is_var t' then liftExcept (do INST [((← rand (concl eth)), t')] th)
      else (GEN_PART_MATCH B lhand th (concl eth') : IO (Except String thm))
    let th'' ← liftExcept (B.MP th' eth')
    (RUN_SUB_CONV B strat ss lev safe triv' th'' : IO (Except String thm))
  else if triv then throw "RUN_SUB_CONV"
  else return th

/-- Congruence-based descent: try congruence rules, else structural descent
    (simp.ml 466-497). -/
def GEN_SUB_CONV (B : BoolThms) (strat : strategy) (ss : simpset)
    (lev : Int) (pconvs : List gconv) (tm : term) : IO (Except String thm) := do
  let rec tryCong : List gconv → IO (Except String thm)
    | [] => return .error "GEN_SUB_CONV"
    | (n, cnv) :: rest => do
        if n < 4 then tryCong rest
        else
          match ← (cnv tm : IO (Except String thm)) with
          | .error _ => tryCong rest
          | .ok th =>
            let safe := safe_antecedents th
            match ← (RUN_SUB_CONV B strat ss lev safe true th : IO (Except String thm)) with
            | .ok r => do simpCommit r; return .ok r
            | .error _ => tryCong rest
  match ← (tryCong pconvs : IO (Except String thm)) with
  | .ok r => return .ok r
  | .error _ =>
    if is_comb tm then
      match dest_comb tm with
      | .error e => return .error e
      | .ok (l, r) =>
        match ← (strat ss lev l : IO (Except String thm)) with
        | .ok th1 =>
            match ← (strat ss lev r : IO (Except String thm)) with
            | .ok th2 => return (MK_COMB th1 th2)
            | .error _ => return (AP_THM th1 r)
        | .error _ =>
            match ← (strat ss lev r : IO (Except String thm)) with
            | .ok th2 => return (AP_TERM l th2)
            | .error e => return .error e
    else if is_abs tm then
      match dest_abs tm with
      | .error e => return .error e
      | .ok (v, bod) => do
        -- via_fresh avoid (simp.ml a4e3638 484-498)
        let attempt (avoid : List term) : IO (Except String (term × thm)) := do
          let gv := mk_genvar (genvar_index avoid) (type_of v)
          match (vsubst [(gv, v)]) with
          | .error e => return .error e
          | .ok gsub =>
            match ← (strat ss lev (gsub bod) : IO (Except String thm)) with
            | .error e => return .error e
            | .ok gth => return .ok (gv, gth)
        let via_fresh (avoid : List term) : IO (Except String thm) := do
          match ← attempt avoid with
          | .error e => return .error e
          | .ok (gv, gth0) =>
            let gthE ← (match ABS gv gth0 with
              | .ok r => pure (.ok r)
              | .error _ => do
                match ← attempt (avoid ++ hyp gth0) with
                | .error e => pure (.error e)
                | .ok (gv', gth') => pure (ABS gv' gth') : IO (Except String thm))
            match gthE with
            | .error e => return .error e
            | .ok gth =>
              return (do
                let gtm := concl gth
                let (l, r) ← dest_eq gtm
                let v' ← variant (frees gtm) v
                let l' ← alpha v' l
                let r' ← alpha v' r
                EQ_MP (← ALPHA gtm (safe_mk_eq l' r')) gth)
        -- simp.ml a4e3638 (773ffb3): the frame of an abstraction no longer stops
        -- the scan.
        let f ← mkSimpFrame [v] [] false
        -- `match (try Some(within f (strat ss lev) bod) with Simp_abandon f'
        -- when f' == f -> None)`; a Failure of `strat` fails GEN_SUB_CONV
        let first : Option (Except String thm) ← do
          try
            let r ← simpWithin f (strat ss lev bod : IO (Except String thm))
            pure (some r)
          catch err =>
            if isSimpAbandon f err then pure none else throw err
        let res : Except String thm ← match first with
          | some (.error e) => pure (.error e)
          | some (.ok th) =>
            match ABS v th with
            | .ok r => pure (.ok r)
            | .error _ => via_fresh (bod :: hyp th)
          | none => via_fresh [bod]
        match res with
        | .ok th => do simpCommit th; return .ok th
        | .error e => return .error e
    else return .error "GEN_SUB_CONV"

/- The five traversal strategies (simp.ml 498-557).  Each passes itself as
   the sub-strategy; the exported ones (below) run it within a barrier
   (simp.ml's `shield`). -/

/-- Rewrite once at the outermost applicable position. -/
partial def onceDepthSq (B : BoolThms) : strategy := fun ss lev tm => do
  let (.Simpset nt _ _) := ss
  let pconvs := lookup tm nt
  match ← (IMP_REWRITES_CONV B (onceDepthSq B) ss lev pconvs tm : IO (Except String thm)) with
  | .ok r => return .ok r
  | .error _ => (GEN_SUB_CONV B (onceDepthSq B) ss lev pconvs tm : IO (Except String thm))

/-- Rewrite bottom-up, once at each position. -/
partial def depthSq (B : BoolThms) : strategy := fun ss lev tm => do
  let (.Simpset nt _ _) := ss
  let pconvs := lookup tm nt
  match ← (GEN_SUB_CONV B (depthSq B) ss lev pconvs tm : IO (Except String thm)) with
  | .ok th1 =>
    match rand (concl th1) with
    | .error _ => return .ok th1
    | .ok tm1 =>
      let pconvs1 := lookup tm1 nt
      match ← (IMP_REWRITES_CONV B (depthSq B) ss lev pconvs1 tm1 : IO (Except String thm)) with
      | .ok th2 => return (TRANS th1 th2)
      | .error _ => return .ok th1
  | .error _ =>
    (IMP_REWRITES_CONV B (depthSq B) ss lev pconvs tm : IO (Except String thm))

/-- Rewrite bottom-up, repeatedly, until no change. -/
partial def redepthSq (B : BoolThms) : strategy := fun ss lev tm => do
  let (.Simpset nt _ _) := ss
  let pconvs := lookup tm nt
  let thR ← (do
    match ← (GEN_SUB_CONV B (redepthSq B) ss lev pconvs tm : IO (Except String thm)) with
    | .ok th1 =>
      match rand (concl th1) with
      | .error _ => return (Except.ok th1 : Except String thm)
      | .ok tm1 =>
        let pconvs1 := lookup tm1 nt
        match ← (IMP_REWRITES_CONV B (redepthSq B) ss lev pconvs1 tm1 : IO (Except String thm)) with
        | .ok th2 => return (TRANS th1 th2)
        | .error _ => return (Except.ok th1)
    | .error _ =>
      (IMP_REWRITES_CONV B (redepthSq B) ss lev pconvs tm : IO (Except String thm)))
  match thR with
  | .error e => return .error e
  | .ok th =>
    match rand (concl th) with
    | .error _ => return .ok th
    | .ok r =>
      match ← (redepthSq B ss lev r : IO (Except String thm)) with
      | .ok th' => return (TRANS th th')
      | .error _ => return .ok th

/-- Rewrite top-down, repeatedly (simp.ml 526-547).  After simplifying the
    operator and operand of a combination with no congruence rule stored
    for it or for the result, only the rewrites at the top of the result
    are tried; otherwise the result is simplified again from the top (a
    congruence rule may leave a subterm alone or give it a new context). -/
partial def topDepthSq (B : BoolThms) : strategy := fun ss lev tm => do
  let (.Simpset nt _ _) := ss
  let pconvs := lookup tm nt
  match ← (IMP_REWRITES_CONV B (topDepthSq B) ss lev pconvs tm : IO (Except String thm)) with
  | .ok th1 =>
    match rand (concl th1) with
    | .error _ => return .ok th1
    | .ok r =>
      match ← (topDepthSq B ss lev r : IO (Except String thm)) with
      | .ok th2 => return (TRANS th1 th2)
      | .error _ => return .ok th1
  | .error _ =>
    match ← (GEN_SUB_CONV B (topDepthSq B) ss lev pconvs tm : IO (Except String thm)) with
    | .error e => return .error e
    | .ok th1 =>
      match rand (concl th1) with
      | .error e => return .error e
      | .ok tm1 =>
        let pconvs1 := lookup tm1 nt
        if is_comb tm && (pconvs ++ pconvs1).all (fun (n, _) => n < 4) then
          match ← (IMP_REWRITES_CONV B (topDepthSq B) ss lev pconvs1 tm1 : IO (Except String thm)) with
          | .error _ => return .ok th1
          | .ok th2 =>
            match rand (concl th2) with
            | .error _ => return (TRANS th1 th2)
            | .ok tm2 =>
              match ← (topDepthSq B ss lev tm2 : IO (Except String thm)) with
              | .ok th3 => return (do TRANS th1 (← TRANS th2 th3))
              | .error _ => return (TRANS th1 th2)
        else
          match ← (topDepthSq B ss lev tm1 : IO (Except String thm)) with
          | .ok th2 => return (TRANS th1 th2)
          | .error _ => return .ok th1

/-- Rewrite top-down in a single sweep, recursing on rewritten results. -/
partial def topSweepSq (B : BoolThms) : strategy := fun ss lev tm => do
  let (.Simpset nt _ _) := ss
  let pconvs := lookup tm nt
  match ← (IMP_REWRITES_CONV B (topSweepSq B) ss lev pconvs tm : IO (Except String thm)) with
  | .ok th1 =>
    match rand (concl th1) with
    | .error _ => return .ok th1
    | .ok r =>
      match ← (topSweepSq B ss lev r : IO (Except String thm)) with
      | .ok th2 => return (TRANS th1 th2)
      | .error _ => return .ok th1
  | .error _ =>
    (GEN_SUB_CONV B (topSweepSq B) ss lev pconvs tm : IO (Except String thm))

/-- `shield strat` (simp.ml 555): run a strategy within a barrier. -/
def simpShield (strat : strategy) : strategy := fun ss lev tm =>
  simpBarrier (strat ss lev tm)

/-- `ONCE_DEPTH_SQCONV` (simp.ml): rewrite once at the outermost position. -/
def ONCE_DEPTH_SQCONV (B : BoolThms) : strategy := simpShield (onceDepthSq B)
/-- `DEPTH_SQCONV` (simp.ml): bottom-up, once at each position. -/
def DEPTH_SQCONV (B : BoolThms) : strategy := simpShield (depthSq B)
/-- `REDEPTH_SQCONV` (simp.ml): bottom-up, repeatedly. -/
def REDEPTH_SQCONV (B : BoolThms) : strategy := simpShield (redepthSq B)
/-- `TOP_DEPTH_SQCONV` (simp.ml): top-down, repeatedly. -/
def TOP_DEPTH_SQCONV (B : BoolThms) : strategy := simpShield (topDepthSq B)
/-- `TOP_SWEEP_SQCONV` (simp.ml): top-down in one sweep. -/
def TOP_SWEEP_SQCONV (B : BoolThms) : strategy := simpShield (topSweepSq B)

/- ---------------------------------------------------------------------- -/
/- Maintenence of basic rewrites and conv nets for rewriting.             -/
/- ---------------------------------------------------------------------- -/

/-- The current basic rewrite theorems. -/
initialize theRewrites : IO.Ref (List thm) ← IO.mkRef []
/-- The current basic (named, term-indexed) conversions. -/
initialize theConvs : IO.Ref (List (String × (term × ioconv))) ← IO.mkRef []
/-- The compiled basic conversion net. -/
initialize theConvNet : IO.Ref (net gconv) ← IO.mkRef empty_net
/-- The current basic congruence theorems. -/
initialize theCongs : IO.Ref (List thm) ← IO.mkRef []
/-- Bumped whenever `theConvNet` or `theCongs` is set: stands for OCaml's
    physical-equality test `congs0 == congs && net0 == net` in basic_ss's
    `cong_net` memo (a stale test only recomputes the same net). -/
initialize theBasicGen : IO.Ref Nat ← IO.mkRef 0
/-- basic_ss's `cong_net` memo (simp.ml a4e3638 705-714): the generation
    it was made at and the basic net with the basic congruences. -/
initialize theCongNetMemo : IO.Ref (Option (Nat × net gconv)) ← IO.mkRef none

/-- Recompute `theConvNet` from `theRewrites` and `theConvs`. -/
def rehash_convnet (B : BoolThms) : IO (Except String Unit) := do
  let rewrites ← theRewrites.get
  let convs ← theConvs.get
  -- itlist (net_of_conv pat cnv) conversions empty_net
  let rec addConvs : List (String × (term × ioconv)) → net gconv →
      IO (Except String (net gconv))
    | [], n => return .ok n
    | (_, (pat, cnv)) :: rest, n => do
        match ← (addConvs rest n : IO (Except String (net gconv))) with
        | .error e => return .error e
        | .ok n' => (net_of_conv pat cnv n' : IO (Except String (net gconv)))
  match ← (addConvs convs empty_net : IO (Except String (net gconv))) with
  | .error e => return .error e
  | .ok net0 =>
    -- itlist (net_of_thm true) rewrites net0
    let rec addThms : List thm → net gconv → IO (Except String (net gconv))
      | [], n => return .ok n
      | t :: rest, n => do
          match ← (addThms rest n : IO (Except String (net gconv))) with
          | .error e => return .error e
          | .ok n' => (net_of_thm B true t n' : IO (Except String (net gconv)))
    match ← (addThms rewrites net0 : IO (Except String (net gconv))) with
    | .error e => return .error e
    | .ok net' => do theConvNet.set net'; theBasicGen.modify (· + 1); return .ok ()

/-- Canonicalize a list of theorems via `mk_rewrites false`. -/
private def canonRewrites (B : BoolThms) (thl : List thm) :
    IO (Except String (List thm)) := do
  let rec go : List thm → List thm → IO (Except String (List thm))
    | [], acc => return .ok acc
    | t :: ts, acc => do
        match ← (go ts acc : IO (Except String (List thm))) with
        | .error e => return .error e
        | .ok acc' => (mk_rewrites B false t acc' : IO (Except String (List thm)))
  go thl []

/-- Replace the basic rewrites. -/
def set_basic_rewrites (B : BoolThms) (thl : List thm) : IO (Except String Unit) := do
  match ← (canonRewrites B thl : IO (Except String (List thm))) with
  | .error e => return .error e
  | .ok canon => do theRewrites.set canon; rehash_convnet B

/-- Extend the basic rewrites. -/
def extend_basic_rewrites (B : BoolThms) (thl : List thm) : IO (Except String Unit) := do
  match ← (canonRewrites B thl : IO (Except String (List thm))) with
  | .error e => return .error e
  | .ok canon => do theRewrites.modify (canon ++ ·); rehash_convnet B

/-- The current basic rewrites. -/
def basic_rewrites : IO (List thm) := theRewrites.get

/-- Replace the basic conversions. -/
def set_basic_convs (B : BoolThms) (cnvs : List (String × (term × ioconv))) :
    IO (Except String Unit) := do
  theConvs.set cnvs; rehash_convnet B

/-- Extend the basic conversions (replacing any with the same name). -/
def extend_basic_convs (B : BoolThms) (name : String) (patcong : term × ioconv) :
    IO (Except String Unit) := do
  theConvs.modify (fun cs => (name, patcong) :: cs.filter (fun (n, _) => n != name))
  rehash_convnet B

/-- The current basic conversions. -/
def basic_convs : IO (List (String × (term × ioconv))) := theConvs.get

/-- The current basic conversion net. -/
def basic_net : IO (net gconv) := theConvNet.get

/- ---------------------------------------------------------------------- -/
/- Same thing for the default congruences.                                -/
/- ---------------------------------------------------------------------- -/

/-- Replace the basic congruences. -/
def set_basic_congs (thl : List thm) : IO Unit := do
  theCongs.set thl; theBasicGen.modify (· + 1)

/-- Extend the basic congruences. -/
def extend_basic_congs (thl : List thm) : IO Unit :=
  do theCongs.modify (fun cs => union' equals_thm thl cs); theBasicGen.modify (· + 1)

/-- The current basic congruences. -/
def basic_congs : IO (List thm) := theCongs.get

/- ---------------------------------------------------------------------- -/
/- IO depth-conversion combinators (mirror Equal's *_QCONV, for ioconv).  -/
/- ---------------------------------------------------------------------- -/

/-- `THENQC`: sequence, succeeding if either does (IO). -/
def thenqcIO (c1 c2 : ioconv) : ioconv := fun tm => do
  match ← (c1 tm : IO (Except String thm)) with
  | .error _ => (c2 tm : IO (Except String thm))
  | .ok th1 =>
    match rand (concl th1) with
    | .error _ => return .ok th1
    | .ok r =>
      match ← (c2 r : IO (Except String thm)) with
      | .ok th2 => return (TRANS th1 th2)
      | .error _ => return .ok th1

/-- `THENCQC`: sequence requiring the first (IO). -/
def thencqcIO (c1 c2 : ioconv) : ioconv := fun tm => do
  match ← (c1 tm : IO (Except String thm)) with
  | .error e => return .error e
  | .ok th1 =>
    match rand (concl th1) with
    | .error _ => return .ok th1
    | .ok r =>
      match ← (c2 r : IO (Except String thm)) with
      | .ok th2 => return (TRANS th1 th2)
      | .error _ => return .ok th1

/-- `COMB_QCONV` (IO). -/
def combQconvIO (c : ioconv) : ioconv := fun tm => do
  match tm with
  | .Comb l r =>
      -- equal.ml 210-216:
      --   (try let th1 = conv l in
      --        try let th2 = conv r in MK_COMB(th1,th2)
      --        with Failure _ -> AP_THM th1 r
      --    with Failure _ -> AP_TERM l (conv r))
      -- The INNER `try` covers `conv r` AND `MK_COMB`; the OUTER covers
      -- `conv l` AND the whole inner expression, so an `AP_THM` failure also
      -- falls to `AP_TERM l (conv r)` (class #9).
      let outer : IO (Except String thm) := do
        match ← (c l : IO (Except String thm)) with
        | .error e => return .error e
        | .ok th1 =>
          let inner : IO (Except String thm) := do
            match ← (c r : IO (Except String thm)) with
            | .error e => return .error e
            | .ok th2 => return (MK_COMB th1 th2)
          match ← inner with
          | .ok th => return .ok th
          | .error _ => return (AP_THM th1 r)
      match ← outer with
      | .ok th => return .ok th
      | .error _ =>
          match ← (c r : IO (Except String thm)) with
          | .ok th2 => return (AP_TERM l th2)
          | .error e => return .error e
  | _ => return .error "COMB_QCONV: Not a combination"

/-- `ABS_CONV` over IO, with failures of any type `ε` (equal.ml 155-183;
    see `HolCore.Equal.absConvG`). -/
def absConvGIO {ε : Type} (fail : String → ε) (c : term → IO (Except ε thm)) (tm : term) :
    IO (Except ε thm) := ExceptT.run do
  let lift {α : Type} (x : Except String α) : ExceptT ε IO α := liftExcept (x.mapError fail)
  let (v, bod) ← lift (dest_abs tm)
  let th ← ExceptT.mk (c bod)
  match ABS v th with
  | .ok res => pure res
  | .error _ =>
      let renamed (avoid : List term) : ExceptT ε IO (term × thm) := do
        let gv := mk_genvar (genvar_index avoid) (type_of v)
        let sub ← lift (vsubst [(gv, v)])
        pure (gv, ← ExceptT.mk (c (sub bod)))
      let avoid := bod :: hyp th
      let (gv, gth0) ← renamed avoid
      let gth ← match ABS gv gth0 with
        | .ok r => pure r
        | .error _ => do
            let (gv', gth') ← renamed (avoid ++ hyp gth0)
            lift (ABS gv' gth')
      let gtm := concl gth
      let (l, r) ← lift (dest_eq gtm)
      let v' ← lift (variant (frees gtm) v)
      let eqth ← lift (do ALPHA gtm (safe_mk_eq (← alpha v' l) (← alpha v' r)))
      lift (EQ_MP eqth gth)

/-- `ABS_CONV` (IO). -/
def absConvIO (c : ioconv) : ioconv := absConvGIO id c

/-- `SUB_QCONV` without the depth conversions' bound-variable check. -/
def subQconvIO (c : ioconv) : ioconv := fun tm =>
  match tm with
  | .Abs _ _ => absConvIO c tm
  | _ => combQconvIO c tm

/-- `REPEATQC` (IO, equal.ml 236). -/
partial def repeatqcIO (c : ioconv) : ioconv := fun tm =>
  thencqcIO c (repeatqcIO c) tm

/- The depth conversions (equal.ml 212-287), in IO: failures are
   `HolCore.Equal.DepthErr` (`Failure`, or `Abs_abandon`, which no
   `Failure` handler catches). -/

private abbrev dioconv := term → IO (Except HolCore.Equal.DepthErr thm)

@[inline] private def dorelseIO {α : Type} (a : IO (Except HolCore.Equal.DepthErr α))
    (b : Unit → IO (Except HolCore.Equal.DepthErr α)) : IO (Except HolCore.Equal.DepthErr α) := do
  match ← a with
  | .error .fail => b ()
  | r => return r

@[inline] private def dliftIO {α : Type} (x : Except String α) :
    IO (Except HolCore.Equal.DepthErr α) :=
  return (match x with
    | .ok a => .ok a
    | .error _ => .error .fail)

/- The qconv combinators take the term and are inlined, so that the depth
   conversions below, which pass them lambdas, build no closure per node
   (equal.ml's THENQC etc. allocate nothing either). -/
@[inline] private def dThenqc (c1 c2 : dioconv) (tm : term) :
    IO (Except HolCore.Equal.DepthErr thm) := do
  match ← c1 tm with
  | .error .fail => c2 tm
  | r@(.error _) => return r
  | .ok th1 =>
    match rand (concl th1) with
    | .error _ => return .ok th1
    | .ok r =>
      match ← c2 r with
      | .error .fail => return .ok th1
      | r@(.error _) => return r
      | .ok th2 =>
        match TRANS th1 th2 with
        | .ok th => return .ok th
        | .error _ => return .ok th1
@[inline] private def dThencqc (c1 c2 : dioconv) (tm : term) :
    IO (Except HolCore.Equal.DepthErr thm) := do
  match ← c1 tm with
  | r@(.error _) => return r
  | .ok th1 =>
    match rand (concl th1) with
    | .error _ => return .ok th1
    | .ok r =>
      match ← c2 r with
      | .error .fail => return .ok th1
      | r@(.error _) => return r
      | .ok th2 =>
        match TRANS th1 th2 with
        | .ok th => return .ok th
        | .error _ => return .ok th1
@[inline] private def dOrelsec (c1 c2 : dioconv) (tm : term) :
    IO (Except HolCore.Equal.DepthErr thm) := do
  match ← c1 tm with
  | .error .fail => c2 tm
  | r => return r
/-- `COMB_QCONV` (equal.ml 229-235; see combQconvIO for the nesting of the
    handlers), its conversion inlined. -/
@[inline] private def dCombQconv (c : dioconv) (tm : term) :
    IO (Except HolCore.Equal.DepthErr thm) :=
  match tm with
  | .Comb l r => do
      let viaR : IO (Except HolCore.Equal.DepthErr thm) := do
        match ← c r with
        | r'@(.error _) => return r'
        | .ok th2 => dliftIO (AP_TERM l th2)
      match ← c l with
      | .error .fail => viaR
      | r'@(.error _) => return r'
      | .ok th1 =>
        match ← c r with
        | .error .fail =>
          match AP_THM th1 r with
          | .ok th => return .ok th
          | .error _ => viaR
        | r'@(.error _) => return r'
        | .ok th2 =>
          match MK_COMB th1 th2 with
          | .ok th => return .ok th
          | .error _ =>
            match AP_THM th1 r with
            | .ok th => return .ok th
            | .error _ => viaR
  | _ => return .error .fail
/-- `CHECKQC bvs conv` (equal.ml 243). -/
@[inline] private def dCheckqc (bvs : List term) (c : ioconv) (tm : term) :
    IO (Except HolCore.Equal.DepthErr thm) := do
  match ← (c tm : IO (Except String thm)) with
  | .error _ => return .error .fail
  | .ok th =>
    if (hyp th).isEmpty then return .ok th
    else match bvs.filter (fun v => (hyp th).any (vfree_in v)) with
      | [] => return .ok th
      | v :: _ => return .error (.abandon v (hyp th))
/-- `REPEATQC (CHECKQC bvs c)`. -/
private partial def dRepeatCheck (bvs : List term) (c : ioconv) (tm : term) :
    IO (Except HolCore.Equal.DepthErr thm) :=
  dThencqc (fun t => dCheckqc bvs c t) (fun t => dRepeatCheck bvs c t) tm

/-- The depth conversions (equal.ml 268-282). -/
private inductive DKind where
  | once | top | depth | redepth | sweep

mutual
/-- The depth conversion `k` with conversion `c` and bound variables `bvs`. -/
private partial def dq (k : DKind) (c : ioconv) (bvs : List term) (tm : term) :
    IO (Except HolCore.Equal.DepthErr thm) :=
  match k with
  | .once =>
    dOrelsec (fun t => dCheckqc bvs c t) (fun t => dSub k c bvs t) tm
  | .top =>
    dThenqc (fun t => dRepeatCheck bvs c t)
      (fun t => dThencqc (fun u => dSub k c bvs u)
        (fun u => dThencqc (fun w => dCheckqc bvs c w) (fun w => dq k c bvs w) u) t) tm
  | .depth =>
    dThenqc (fun t => dSub k c bvs t) (fun t => dRepeatCheck bvs c t) tm
  | .redepth =>
    dThenqc (fun t => dSub k c bvs t)
      (fun t => dThencqc (fun u => dCheckqc bvs c u) (fun u => dq k c bvs u) t) tm
  | .sweep =>
    dThenqc (fun t => dRepeatCheck bvs c t) (fun t => dSub k c bvs t) tm
/-- `SUB_QCONV bvs (k c)` (equal.ml 249-266). -/
private partial def dSub (k : DKind) (c : ioconv) (bvs : List term) (tm : term) :
    IO (Except HolCore.Equal.DepthErr thm) :=
  match tm with
  | .Abs v bod => do
      match ← absConvGIO (fun _ => HolCore.Equal.DepthErr.fail) (dq k c (v :: bvs)) tm with
      | .error (.abandon v' hyps) =>
          if v' == v then ExceptT.run do
            let gv := mk_genvar (genvar_index (bod :: hyps)) (type_of v)
            let sub ← ExceptT.mk (dliftIO (vsubst [(gv, v)]))
            let gth ← ExceptT.mk (absConvGIO (fun _ => HolCore.Equal.DepthErr.fail) (dq k c bvs) (.Abs gv (sub bod)))
            let gtm := concl gth
            ExceptT.mk (dliftIO (do
              let v' ← variant (frees gtm) v
              let l' ← alpha v' (← lhand gtm)
              let r' ← alpha v' (← rand gtm)
              EQ_MP (← ALPHA gtm (safe_mk_eq l' r')) gth))
          else return .error (.abandon v' hyps)
      | r => return r
  | _ => dCombQconv (fun t => dq k c bvs t) tm
end

/-- `DEPTH qconv conv` (equal.ml 284). -/
private def dRun (k : DKind) (c : ioconv) : ioconv := fun tm => do
  match ← dq k c [] tm with
  | .ok th => return .ok th
  | .error .fail => return .ok (REFL tm)
  | .error (.abandon _ _) => return .error "Abs_abandon"

/-- `ONCE_DEPTH_CONV` (IO). -/
def onceDepthConvIO (c : ioconv) : ioconv := dRun .once c
/-- `TOP_DEPTH_CONV` (IO). -/
def topDepthConvIO (c : ioconv) : ioconv := dRun .top c
/-- `DEPTH_CONV` (IO). -/
def depthConvIO (c : ioconv) : ioconv := dRun .depth c
/-- `REDEPTH_CONV` (IO). -/
def redepthConvIO (c : ioconv) : ioconv := dRun .redepth c
/-- `TOP_SWEEP_CONV` (IO). -/
def topSweepConvIO (c : ioconv) : ioconv := dRun .sweep c

/-- `TRY_CONV` (IO): apply `c`, or `REFL` on failure. -/
def tryConvIO (c : ioconv) : ioconv := orelsecIO c allConvIO

/-- `RAND_CONV` (IO): apply `c` to the operand of an application. -/
def randConvIO (c : ioconv) : ioconv := fun tm => do
  match dest_comb tm with
  | .error e => return .error e
  | .ok (l, r) =>
    match ← (c r : IO (Except String thm)) with
    | .error e => return .error e
    | .ok th => return (AP_TERM l th)

/-- `RATOR_CONV` (IO): apply `c` to the operator of an application. -/
def ratorConvIO (c : ioconv) : ioconv := fun tm => do
  match dest_comb tm with
  | .error e => return .error e
  | .ok (l, r) =>
    match ← (c l : IO (Except String thm)) with
    | .error e => return .error e
    | .ok th => return (AP_THM th r)

/-- `LAND_CONV` (IO): apply `c` to the left operand of a binary application. -/
def landConvIO (c : ioconv) : ioconv := ratorConvIO (randConvIO c)

/-- `BINDER_CONV` (IO): apply `c` under a binder (`!x. _`, `?x. _`, …). -/
def binderConvIO (c : ioconv) : ioconv := fun tm =>
  -- equal.ml's BINDER_CONV is CONDITIONAL:
  --   if is_abs tm then ABS_CONV conv tm else RAND_CONV(ABS_CONV conv) tm
  -- A bare abstraction must take the ABS_CONV path; only a quantified term
  -- `!x. _` / `?x. _` (a binder constant applied to an abstraction) takes the
  -- RAND_CONV path, so the conversion reaches the correct subterm.
  if is_abs tm then absConvIO c tm else randConvIO (absConvIO c) tm

/-- `PATH_CONV` (equal.ml) for an `ioconv`. -/
def pathConvIO (s : String) (cnv : ioconv) : ioconv :=
  let rec path_conv : List String → ioconv
    | []       => cnv
    | "l" :: t => ratorConvIO (path_conv t)
    | "r" :: t => randConvIO (path_conv t)
    | _ :: t   => absConvIO (path_conv t)
  path_conv (explode s)

/-- `BINOP_CONV` (IO): apply `c` to both operands of a binary application. -/
def binopConvIO (c : ioconv) : ioconv := fun tm => do
  match dest_comb tm with
  | .error e => return .error e
  | .ok (lop, r) =>
    match dest_comb lop with
    | .error e => return .error e
    | .ok (op, l) =>
      -- OCaml: `MK_COMB(AP_TERM op (conv l),conv r)`, arguments right to left.
      match ← (c r : IO (Except String thm)) with
      | .error e => return .error e
      | .ok rth =>
        match ← (c l : IO (Except String thm)) with
        | .error e => return .error e
        | .ok lth =>
          return (do MK_COMB (← AP_TERM op lth) rth)

/-- `COMB2_CONV` (IO): apply `lconv` to operator, `rconv` to operand. -/
def comb2ConvIO (lconv rconv : ioconv) : ioconv := fun tm => do
  match tm with
  | .Comb l r =>
      -- OCaml: `MK_COMB(lconv l,rconv r)`, arguments right to left.
      match ← (rconv r : IO (Except String thm)) with
      | .error e => return .error e
      | .ok rth =>
        match ← (lconv l : IO (Except String thm)) with
        | .error e => return .error e
        | .ok lth => return (MK_COMB lth rth)
  | _ => return (.error "COMB2_CONV: Not a combination")

/-- `COMB_CONV` (IO): apply `c` to both the operator and operand. -/
def combConvIO (c : ioconv) : ioconv := comb2ConvIO c c

/-- `DEPTH_BINOP_CONV op c` (IO): apply `c` at the leaves of the `op`-tree. -/
partial def depthBinopConvIO (op : term) (c : ioconv) : ioconv := fun tm => do
  match tm with
  | .Comb (.Comb op' _) _ =>
      if op' == op then
        match dest_binop op tm with
        | .error e => return .error e
        | .ok (l, r) =>
          match ← (depthBinopConvIO op c l : IO (Except String thm)) with
          | .error e => return .error e
          | .ok lth =>
            match ← (depthBinopConvIO op c r : IO (Except String thm)) with
            | .error e => return .error e
            | .ok rth => return (do MK_COMB (← AP_TERM op' lth) rth)
      else (c tm : IO (Except String thm))
  | _ => (c tm : IO (Except String thm))

/- ---------------------------------------------------------------------- -/
/- Main rewriting conversions.                                            -/
/- ---------------------------------------------------------------------- -/

/-- The general rewriting conversion: canonicalize `thl`, add to `builtin_net`,
    and traverse with `cnvl`. -/
def GENERAL_REWRITE_CONV (B : BoolThms) (rep : Bool) (cnvl : ioconv → ioconv)
    (builtin_net : net gconv) (thl : List thm) : IO (Except String ioconv) := do
  match ← (canonRewrites B thl : IO (Except String (List thm))) with
  | .error e => return .error e
  | .ok thl_canon =>
    -- itlist (net_of_thm rep) thl_canon builtin_net
    let rec addAll : List thm → net gconv → IO (Except String (net gconv))
      | [], n => return .ok n
      | t :: ts, n => do
          match ← (addAll ts n : IO (Except String (net gconv))) with
          | .error e => return .error e
          | .ok n' => (net_of_thm B rep t n' : IO (Except String (net gconv)))
    match ← (addAll thl_canon builtin_net : IO (Except String (net gconv))) with
    | .error e => return .error e
    | .ok final_net => return .ok (cnvl (fun tm => REWRITES_CONV final_net tm))

/-- `GEN_REWRITE_CONV cnvl thl`. -/
def GEN_REWRITE_CONV (B : BoolThms) (cnvl : ioconv → ioconv) (thl : List thm) :
    IO (Except String ioconv) :=
  GENERAL_REWRITE_CONV B false cnvl empty_net thl

/-- `PURE_REWRITE_CONV thl`. -/
def PURE_REWRITE_CONV (B : BoolThms) (thl : List thm) : IO (Except String ioconv) :=
  GENERAL_REWRITE_CONV B true topDepthConvIO empty_net thl

/-- `REWRITE_CONV thl` (uses the basic net). -/
def REWRITE_CONV (B : BoolThms) (thl : List thm) : IO (Except String ioconv) := do
  GENERAL_REWRITE_CONV B true topDepthConvIO (← basic_net) thl

/-- `PURE_ONCE_REWRITE_CONV thl`. -/
def PURE_ONCE_REWRITE_CONV (B : BoolThms) (thl : List thm) : IO (Except String ioconv) :=
  GENERAL_REWRITE_CONV B false onceDepthConvIO empty_net thl

/-- `ONCE_REWRITE_CONV thl` (uses the basic net). -/
def ONCE_REWRITE_CONV (B : BoolThms) (thl : List thm) : IO (Except String ioconv) := do
  GENERAL_REWRITE_CONV B false onceDepthConvIO (← basic_net) thl

/- ---------------------------------------------------------------------- -/
/- Rewriting rules and tactics.                                           -/
/- ---------------------------------------------------------------------- -/

/-- Apply an (IO) rewrite conversion as a rule. -/
def REWRITE_RULE (B : BoolThms) (thl : List thm) (th : thm) : IO (Except String thm) := do
  match ← (REWRITE_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (convRuleIO cnv th : IO (Except String thm))

/-- Apply a pure (IO) rewrite conversion as a rule. -/
def PURE_REWRITE_RULE (B : BoolThms) (thl : List thm) (th : thm) : IO (Except String thm) := do
  match ← (PURE_REWRITE_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (convRuleIO cnv th : IO (Except String thm))

/-- Rewrite tactic (uses the basic net). -/
def REWRITE_TAC (B : BoolThms) (thl : List thm) : tactic := fun g => do
  match ← (REWRITE_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (Tactics.CONV_TAC B cnv g : IO (Except String goalstate))

/-- Pure rewrite tactic. -/
def PURE_REWRITE_TAC (B : BoolThms) (thl : List thm) : tactic := fun g => do
  match ← (PURE_REWRITE_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (Tactics.CONV_TAC B cnv g : IO (Except String goalstate))

/-- Once-rewrite tactic (uses the basic net). -/
def ONCE_REWRITE_TAC (B : BoolThms) (thl : List thm) : tactic := fun g => do
  match ← (ONCE_REWRITE_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (Tactics.CONV_TAC B cnv g : IO (Except String goalstate))

/-- Rewrite tactic including the goal's assumptions. -/
def ASM_REWRITE_TAC (B : BoolThms) (thl : List thm) : tactic :=
  Tactics.ASM (REWRITE_TAC B) thl

/-- Generic rewrite rule with an explicit traversal `cnvl`. -/
def GEN_REWRITE_RULE (B : BoolThms) (cnvl : ioconv → ioconv) (thl : List thm)
    (th : thm) : IO (Except String thm) := do
  match ← (GEN_REWRITE_CONV B cnvl thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (convRuleIO cnv th : IO (Except String thm))

/-- Once-rewrite rule (uses the basic net). -/
def ONCE_REWRITE_RULE (B : BoolThms) (thl : List thm) (th : thm) : IO (Except String thm) := do
  match ← (ONCE_REWRITE_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (convRuleIO cnv th : IO (Except String thm))

/-- `PURE_ONCE_REWRITE_RULE` (simp.ml): rewrite ONCE at each subterm, with
    NO basic rewrites. -/
def PURE_ONCE_REWRITE_RULE (B : BoolThms) (thl : List thm) (th : thm) :
    IO (Except String thm) := do
  match ← (PURE_ONCE_REWRITE_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (convRuleIO cnv th : IO (Except String thm))

/-- Rewrite rule including the theorem's own hypotheses. -/
def ASM_REWRITE_RULE (B : BoolThms) (thl : List thm) (th : thm) : IO (Except String thm) := do
  match (hyp th).mapM (fun h => ASSUME h) with
  | .error e => return .error e
  | .ok asmThs => (REWRITE_RULE B (asmThs ++ thl) th : IO (Except String thm))

/-- Pure rewrite rule including the theorem's own hypotheses. -/
def PURE_ASM_REWRITE_RULE (B : BoolThms) (thl : List thm) (th : thm) :
    IO (Except String thm) := do
  match (hyp th).mapM (fun h => ASSUME h) with
  | .error e => return .error e
  | .ok asmThs => (PURE_REWRITE_RULE B (asmThs ++ thl) th : IO (Except String thm))

/-- Pure once-rewrite rule including the theorem's own hypotheses. -/
def PURE_ONCE_ASM_REWRITE_RULE (B : BoolThms) (thl : List thm) (th : thm) :
    IO (Except String thm) := do
  match (hyp th).mapM (fun h => ASSUME h) with
  | .error e => return .error e
  | .ok asmThs => (PURE_ONCE_REWRITE_RULE B (asmThs ++ thl) th : IO (Except String thm))

/-- Once-rewrite rule including the theorem's own hypotheses. -/
def ONCE_ASM_REWRITE_RULE (B : BoolThms) (thl : List thm) (th : thm) :
    IO (Except String thm) := do
  match (hyp th).mapM (fun h => ASSUME h) with
  | .error e => return .error e
  | .ok asmThs => (ONCE_REWRITE_RULE B (asmThs ++ thl) th : IO (Except String thm))

/-- Generic rewrite tactic with an explicit traversal `cnvl`. -/
def GEN_REWRITE_TAC (B : BoolThms) (cnvl : ioconv → ioconv) (thl : List thm) :
    tactic := fun g => do
  match ← (GEN_REWRITE_CONV B cnvl thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (Tactics.CONV_TAC B cnv g : IO (Except String goalstate))

/-- Pure once-rewrite tactic. -/
def PURE_ONCE_REWRITE_TAC (B : BoolThms) (thl : List thm) : tactic := fun g => do
  match ← (PURE_ONCE_REWRITE_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (Tactics.CONV_TAC B cnv g : IO (Except String goalstate))

/-- Pure rewrite tactic including assumptions. -/
def PURE_ASM_REWRITE_TAC (B : BoolThms) (thl : List thm) : tactic :=
  Tactics.ASM (PURE_REWRITE_TAC B) thl

/-- Once-rewrite tactic including assumptions. -/
def ONCE_ASM_REWRITE_TAC (B : BoolThms) (thl : List thm) : tactic :=
  Tactics.ASM (ONCE_REWRITE_TAC B) thl

/-- Pure once-rewrite tactic including assumptions. -/
def PURE_ONCE_ASM_REWRITE_TAC (B : BoolThms) (thl : List thm) : tactic :=
  Tactics.ASM (PURE_ONCE_REWRITE_TAC B) thl

/- ---------------------------------------------------------------------- -/
/- Simplification functions.                                              -/
/- ---------------------------------------------------------------------- -/

/-- The general simplification conversion: augment the simpset with `thl`, then
    traverse with `strat` at depth `lev` (wrapped in `TRY_CONV`). -/
def GEN_SIMPLIFY_CONV (B : BoolThms) (strat : strategy) (ss : simpset)
    (lev : Int) (thl : List thm) : IO (Except String ioconv) := do
  -- ss' = itlist AUGMENT_SIMPSET thl ss   (right fold, IO)
  let rec augAll : List thm → simpset → IO (Except String simpset)
    | [], s => return .ok s
    | t :: ts, s => do
        match ← (augAll ts s : IO (Except String simpset)) with
        | .error e => return .error e
        | .ok s' => (AUGMENT_SIMPSET B t s' : IO (Except String simpset))
  match ← (augAll thl ss : IO (Except String simpset)) with
  | .error e => return .error e
  | .ok ss' => return .ok (orelsecIO (fun tm => strat ss' lev tm) allConvIO)

/-- Simplify, rewriting once at each position. -/
def ONCE_SIMPLIFY_CONV (B : BoolThms) (ss : simpset) (thl : List thm) :
    IO (Except String ioconv) :=
  GEN_SIMPLIFY_CONV B (ONCE_DEPTH_SQCONV B) ss 1 thl

/-- Full simplification. -/
def SIMPLIFY_CONV (B : BoolThms) (ss : simpset) (thl : List thm) :
    IO (Except String ioconv) :=
  GEN_SIMPLIFY_CONV B (TOP_DEPTH_SQCONV B) ss 3 thl

/- ---------------------------------------------------------------------- -/
/- Simple but useful default version.                                     -/
/- ---------------------------------------------------------------------- -/

/-- The empty simpset (basic prover, no rewrites/congruences). -/
def empty_ss (B : BoolThms) : simpset :=
  .Simpset empty_net [satisfy_prover B] (fun th sofar => mk_rewrites B true th sofar)

/-- The default simpset seeded with the basic net/congruences plus `thl`. -/
def basic_ss (B : BoolThms) (thl : List thm) : IO (Except String simpset) := do
  let rewmaker : thm → List thm → IO (Except String (List thm)) :=
    fun th sofar => mk_rewrites B true th sofar
  -- cthms = itlist rewmaker thl []
  let rec mkAll : List thm → List thm → IO (Except String (List thm))
    | [], acc => return .ok acc
    | t :: ts, acc => do
        match ← (mkAll ts acc : IO (Except String (List thm))) with
        | .error e => return .error e
        | .ok acc' => (rewmaker t acc' : IO (Except String (List thm)))
  match ← (mkAll thl [] : IO (Except String (List thm))) with
  | .error e => return .error e
  | .ok cthms =>
    -- The basic net with the basic congruences, made again only when one of
    -- them has changed, instead of entering the congruences at every call.
    let cong_net : IO (Except String (net gconv)) := do
      let congs ← basic_congs
      let bnet ← basic_net
      let gen ← theBasicGen.get
      match ← theCongNetMemo.get with
      | some (g, cnet0) => if g == gen then return .ok cnet0 else build congs bnet gen
      | none => build congs bnet gen
    match ← cong_net with
    | .error e => return .error e
    | .ok cnet =>
    -- net' = itlist (net_of_thm true) cthms (cong_net())
    let rec addThms : List thm → net gconv → IO (Except String (net gconv))
      | [], n => return .ok n
      | t :: ts, n => do
          match ← (addThms ts n : IO (Except String (net gconv))) with
          | .error e => return .error e
          | .ok n' => (net_of_thm B true t n' : IO (Except String (net gconv)))
    match ← (addThms cthms cnet : IO (Except String (net gconv))) with
    | .error e => return .error e
    | .ok net' => return .ok (.Simpset net' [satisfy_prover B] rewmaker)
where
  /-- `itlist net_of_cong congs net`, memoised. -/
  build (congs : List thm) (bnet : net gconv) (gen : Nat) : IO (Except String (net gconv)) := do
    let rec addCongs : List thm → net gconv → IO (Except String (net gconv))
      | [], n => return .ok n
      | t :: ts, n => do
          match ← (addCongs ts n : IO (Except String (net gconv))) with
          | .error e => return .error e
          | .ok n' => (net_of_cong B t n' : IO (Except String (net gconv)))
    match ← addCongs congs bnet with
    | .error e => return .error e
    | .ok cnet => do theCongNetMemo.set (some (gen, cnet)); return .ok cnet

/-- Simplify with the basic simpset and extra rewrites `thl`. -/
def SIMP_CONV (B : BoolThms) (thl : List thm) : IO (Except String ioconv) := do
  match ← (basic_ss B [] : IO (Except String simpset)) with
  | .error e => return .error e
  | .ok ss => (SIMPLIFY_CONV B ss thl : IO (Except String ioconv))

/-- Simplify with only the given rewrites (no basic net). -/
def PURE_SIMP_CONV (B : BoolThms) (thl : List thm) : IO (Except String ioconv) :=
  SIMPLIFY_CONV B (empty_ss B) thl

/-- Simplify once with the basic simpset. -/
def ONCE_SIMP_CONV (B : BoolThms) (thl : List thm) : IO (Except String ioconv) := do
  match ← (basic_ss B [] : IO (Except String simpset)) with
  | .error e => return .error e
  | .ok ss => (ONCE_SIMPLIFY_CONV B ss thl : IO (Except String ioconv))

/-- Simplification rule. -/
def SIMP_RULE (B : BoolThms) (thl : List thm) (th : thm) : IO (Except String thm) := do
  match ← (SIMP_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (convRuleIO cnv th : IO (Except String thm))

/-- Pure simplification rule. -/
def PURE_SIMP_RULE (B : BoolThms) (thl : List thm) (th : thm) : IO (Except String thm) := do
  match ← (PURE_SIMP_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (convRuleIO cnv th : IO (Except String thm))

/-- Once-simplification rule. -/
def ONCE_SIMP_RULE (B : BoolThms) (thl : List thm) (th : thm) : IO (Except String thm) := do
  match ← (ONCE_SIMP_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (convRuleIO cnv th : IO (Except String thm))

/-- Simplification tactic. -/
def SIMP_TAC (B : BoolThms) (thl : List thm) : tactic := fun g => do
  match ← (SIMP_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (Tactics.CONV_TAC B cnv g : IO (Except String goalstate))

/-- Pure simplification tactic. -/
def PURE_SIMP_TAC (B : BoolThms) (thl : List thm) : tactic := fun g => do
  match ← (PURE_SIMP_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (Tactics.CONV_TAC B cnv g : IO (Except String goalstate))

/-- Once-simplification tactic. -/
def ONCE_SIMP_TAC (B : BoolThms) (thl : List thm) : tactic := fun g => do
  match ← (ONCE_SIMP_CONV B thl : IO (Except String ioconv)) with
  | .error e => return .error e
  | .ok cnv => (Tactics.CONV_TAC B cnv g : IO (Except String goalstate))

/-- Simplification tactic including assumptions. -/
def ASM_SIMP_TAC (B : BoolThms) (thl : List thm) : tactic :=
  Tactics.ASM (SIMP_TAC B) thl

/-- Pure simplification tactic including assumptions. -/
def PURE_ASM_SIMP_TAC (B : BoolThms) (thl : List thm) : tactic :=
  Tactics.ASM (PURE_SIMP_TAC B) thl

/-- Once-simplification tactic including assumptions. -/
def ONCE_ASM_SIMP_TAC (B : BoolThms) (thl : List thm) : tactic :=
  Tactics.ASM (ONCE_SIMP_TAC B) thl

/- ---------------------------------------------------------------------- -/
/- Apply-and-go variants: build the conversion and apply it to a term in  -/
/- one step (HOL Light style, where a *_CONV is directly a conversion).   -/
/- ---------------------------------------------------------------------- -/

/-- Run a conversion-builder and apply the resulting conversion to `tm`. -/
def applyConv (builder : IO (Except String ioconv)) (tm : term) :
    IO (Except String thm) := do
  match ← builder with
  | .error e => return .error e
  | .ok cnv => (cnv tm : IO (Except String thm))

/-- `REWRITE_CONV thl tm` in one step. -/
def REWRITE_CONV' (B : BoolThms) (thl : List thm) (tm : term) : IO (Except String thm) :=
  applyConv (REWRITE_CONV B thl) tm
/-- `PURE_REWRITE_CONV thl tm` in one step. -/
def PURE_REWRITE_CONV' (B : BoolThms) (thl : List thm) (tm : term) : IO (Except String thm) :=
  applyConv (PURE_REWRITE_CONV B thl) tm
/-- `ONCE_REWRITE_CONV thl tm` in one step. -/
def ONCE_REWRITE_CONV' (B : BoolThms) (thl : List thm) (tm : term) : IO (Except String thm) :=
  applyConv (ONCE_REWRITE_CONV B thl) tm
/-- `PURE_ONCE_REWRITE_CONV thl tm` in one step. -/
def PURE_ONCE_REWRITE_CONV' (B : BoolThms) (thl : List thm) (tm : term) : IO (Except String thm) :=
  applyConv (PURE_ONCE_REWRITE_CONV B thl) tm
/-- `GEN_REWRITE_CONV cnvl thl tm` in one step. -/
def GEN_REWRITE_CONV' (B : BoolThms) (cnvl : ioconv → ioconv) (thl : List thm)
    (tm : term) : IO (Except String thm) :=
  applyConv (GEN_REWRITE_CONV B cnvl thl) tm
/-- `SIMP_CONV thl tm` in one step. -/
def SIMP_CONV' (B : BoolThms) (thl : List thm) (tm : term) : IO (Except String thm) :=
  applyConv (SIMP_CONV B thl) tm
/-- `PURE_SIMP_CONV thl tm` in one step. -/
def PURE_SIMP_CONV' (B : BoolThms) (thl : List thm) (tm : term) : IO (Except String thm) :=
  applyConv (PURE_SIMP_CONV B thl) tm
/-- `ONCE_SIMP_CONV thl tm` in one step. -/
def ONCE_SIMP_CONV' (B : BoolThms) (thl : List thm) (tm : term) : IO (Except String thm) :=
  applyConv (ONCE_SIMP_CONV B thl) tm

/- ---------------------------------------------------------------------- -/
/- Abbreviation tactics.                                                  -/
/- ---------------------------------------------------------------------- -/

/-- Introduce an abbreviation `v = t` (with `v` applied to `vs`), rewriting the
    goal and assumptions to use the new variable. -/
def ABBREV_TAC (B : BoolThms) (tm : term) : tactic := fun g => ExceptT.run do
  let (cvs, t) ← liftExcept (dest_eq tm)
  let (v, vs) := strip_comb cvs
  let rs ← liftExcept (list_mk_abs vs t)
  let mkEq ← (mk_eq : IO (Except String ((term × term) → Except String term)))
  let eq ← liftExcept (mkEq (rs, v))
  -- th1 = itlist (fun v th => CONV_RULE(LAND_CONV BETA_CONV)(AP_THM th v)) (rev vs) (ASSUME eq)
  let step (v : term) (th : thm) : Except String thm := do
    CONV_RULE (LAND_CONV BETA_CONV) (← AP_THM th v)
  let th1 ← liftExcept (do itlistM step vs.reverse (← ASSUME eq))
  let th2 ← liftExcept (do B.SIMPLE_CHOOSE v (← B.SIMPLE_EXISTS v (← B.GENL vs th1)))
  let exq ← liftExcept (mk_exists v eq)
  let existsThm ← liftExcept (B.EXISTS (exq, rs) (REFL rs))
  let th3 ← liftExcept (PROVE_HYP existsThm th2)
  let (asl, w) := g
  let avoids := itlist (fun (p : String × thm) acc => union (frees (concl p.2)) acc)
                       asl (frees w)
  if mem v avoids then throw "ABBREV_TAC: variable already used"
  else
    -- `RULE_ASSUM_TAC(PURE_ONCE_REWRITE_RULE[th]) THEN
    --  PURE_ONCE_REWRITE_TAC[th] THEN ASSUME_TAC th`: OCaml builds each
    -- rewrite net once, when the tactic is built, the THEN operands right
    -- to left (the tactic's net, then the rule's).  Building a net can draw
    -- genvars (nets.ml label_to_store, when the abbreviated variable is
    -- also the bound variable of the abbreviated term).
    (Tactics.CHOOSE_THEN B
       (fun th g' => do
          match ← (PURE_ONCE_REWRITE_CONV B [th] : IO (Except String ioconv)) with
          | .error e => return .error e
          | .ok tacConv =>
          match ← (PURE_ONCE_REWRITE_CONV B [th] : IO (Except String ioconv)) with
          | .error e => return .error e
          | .ok ruleConv =>
          (Tactics.THEN B
             (Tactics.RULE_ASSUM_TAC B (fun a => convRuleIO ruleConv a))
             (Tactics.THEN B
               (Tactics.CONV_TAC B tacConv)
               (Tactics.ASSUME_TAC B th)) g' : IO (Except String goalstate)))
       th3 g
      : IO (Except String goalstate))

/-- Expand an abbreviation named `s` (substitute its definition back and beta). -/
def EXPAND_TAC (B : BoolThms) (s : String) : tactic :=
  Tactics.THEN B
    (Tactics.FIRST_ASSUM (fun th => fun g => do
      -- SUBST1_TAC o SYM o check((=) s o fst o dest_var o rhs o concl)
      match (do
        let r ← rhs (concl th)
        let (nm, _) ← dest_var r
        if nm == s then .ok th else failwith "EXPAND_TAC" : Except String thm) with
      | .error e => return .error e
      | .ok th' =>
        match SYM th' with
        | .error e => return .error e
        | .ok sth => (Tactics.SUBST1_TAC B sth g : IO (Except String goalstate))))
    (Tactics.BETA_TAC B)

end HolCore.Simp

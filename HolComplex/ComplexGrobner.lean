/- ========================================================================= -/
/- Grobner basis algorithm.                                                -/
/- ========================================================================= -/
/- File: HolComplex/ComplexGrobner.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Complex/complex_grobner.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/analysis.ml, Library/transc.ml, Complex/complexnumbers.ml, Library/floor.ml, Complex/complex_transc.ml, Complex/cpoly.ml, Complex/fundamental.ml, Complex/quelim.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionComplex.ComplexGrobner fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left, so in a proof the rules nearer the end are
  evaluated first.  Where one proof applies two or more rules that print or
  use counters (MESON, ARITH_RULE, INT_ARITH, TAUT, SET_RULE, ...) they are
  bound first, in OCaml's order.
-/

import HolLibrary.Analysis
import HolLibrary.Transc
import HolComplex.ComplexNumbers
import HolLibrary.Floor
import HolComplex.ComplexTransc
import HolComplex.CPoly
import HolComplex.Fundamental
import HolComplex.Quelim

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolComplex.ComplexGrobner

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (AND_FORALL_THM LEFT_AND_EXISTS_THM LEFT_AND_FORALL_THM LEFT_OR_EXISTS_THM
   LEFT_OR_FORALL_THM OR_EXISTS_THM RIGHT_AND_EXISTS_THM RIGHT_AND_FORALL_THM
   RIGHT_OR_EXISTS_THM RIGHT_OR_FORALL_THM TRUTH : thm)
  deriving Inhabited

/-- What complex_grobner.ml uses from Session besides theorems. -/
structure ComplexGrobnerDeps where
  new_definition : String → ExceptT String IO thm
  define : String → ExceptT String IO thm
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  ASM_ARITH_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  METIS_TAC : List thm → tactic
  ASM_METIS_TAC : List thm → tactic
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
  INDUCT_TAC : tactic
  INT_ARITH : term → ExceptT String IO thm
  INT_ARITH_TAC : tactic
  ASM_INT_ARITH_TAC : tactic
  INTEGER_RULE : term → ExceptT String IO thm  -- ints.ml's INTEGER_RULE
  INTEGER_TAC : tactic
  NUMBER_RULE : ioconv  -- ints.ml's NUMBER_RULE
  NUM_REDUCE_CONV : ioconv
  INT_REDUCE_CONV : ioconv
  INT_RED_CONV : ioconv
  INT_REM_DOWN_CONV : ioconv
  HAS_SIZE_CONV : ioconv  -- card.ml's HAS_SIZE_CONV
  let_CONV : ioconv
  num_CONV : ioconv
  mk_numeral : Rat → Except String term
  LET_TAC : tactic
  basic_ss : List thm → IO (Except String HolCore.Simp.simpset)
  NUM_SUB_CONV : ioconv
  NUM_EQ_CONV : ioconv
  NUM_DIV_CONV : ioconv
  EXP_MOD_CONV : ioconv
  EXPAND_CASES_CONV : ioconv
  prioritize_complex : ExceptT String IO Unit  -- complexnumbers.ml's
  SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm  -- cpoly.ml's (the latest binding)
  is_complex_const : term → Bool
  COMPLEX_POLY_CONV : ioconv  -- complexnumbers.ml's
  COMPLEX_RAT_EQ_CONV : ioconv  -- cpoly.ml's (the latest binding)
  FULL_COMPLEX_QUELIM_CONV : ioconv  -- quelim.ml's
  NNF_CONV : ioconv
  DNF_CONV : ioconv
  ratSyntax : HolMath.CalcInt.RatSyntax  -- calc_int.ml's syntax record
  mk_small_numeral : Int → Except String term
  core1 : CoreThms1

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)

/-- tactics.ml's NO_TAC. -/
def NO_TAC : tactic := HolCore.Tactics.NO_TAC


/- ------------------------------------------------------------------------- -/
/- The OCaml procedure code of complex_grobner.ml that needs no HOL terms    -/
/- built at load: utility functions, the history type, monomial ordering,   -/
/- polynomial arithmetic, Buchberger's algorithm, the printer, proof        -/
/- resolution and dependency tracking.  (complex_grobner.ml 1-276, 342-371, -/
/- 401-414)  One `def` per OCaml top-level `let`, in .ml order; the ones    -/
/- that close over quoted terms are in the next bundle.                     -/
/- ------------------------------------------------------------------------- -/

-- `prioritize_complex();;` (complex_grobner.ml 8) is run by the next
-- bundle's setup, before its first quotation.

/- Utility functions.  This file defines its own `allpairs`, `merge` and
   `sort`, shadowing lib.ml's; they are this module's own functions (refer to
   them as `ComplexGrobner.merge` etc.).  OCaml's `merge` and `sort` take an
   ordering that can raise (`forder` is `morder_lt`, which fails on monomials
   of different lengths), so here the ordering returns `Except`. -/

/-- `allpairs f l1 l2 = itlist ((@) o C map l2 o f) l1 []`
    (complex_grobner.ml 14-15). -/
def allpairs {α β γ : Type} (f : α → β → γ) (l1 : List α) (l2 : List β) : List γ :=
  itlist (fun x acc => map' (f x) l2 ++ acc) l1 []

/-- `merge ord l1 l2` (complex_grobner.ml 17-23). -/
partial def merge {α : Type} (ord : α → α → Except String Bool) :
    List α → List α → Except String (List α)
  | [], l2 => pure l2
  | l1@(h1 :: t1), l2 =>
    match l2 with
    | [] => pure l1
    | h2 :: t2 => do
      if ← ord h1 h2 then return h1 :: (← merge ord t1 l2)
      else return h2 :: (← merge ord l1 t2)

/-- `sort`'s `mergepairs` (complex_grobner.ml 25-32). -/
partial def sortMergepairs {α : Type} (ord : α → α → Except String Bool) :
    List (List α) → List (List α) → Except String (List α)
  | [s], [] => pure s
  | l, [] => sortMergepairs ord [] l
  | l, [s1] => sortMergepairs ord (s1 :: l) []
  | l, s1 :: s2 :: ss => do sortMergepairs ord ((← ComplexGrobner.merge ord s1 s2) :: l) ss

/-- `sort ord` (complex_grobner.ml 25-32). -/
def sort {α : Type} (ord : α → α → Except String Bool) (l : List α) :
    Except String (List α) :=
  if l.isEmpty then pure [] else sortMergepairs ord [] (map' (fun x => [x]) l)

/-- `type history = Start of int | Mmul of (num * (int list)) * history
    | Add of history * history` (complex_grobner.ml 38-41). -/
inductive history where
  | Start : Int → history
  | Mmul : (Rat × List Int) → history → history
  | Add : history → history → history
  deriving Inhabited, Repr, BEq

/-- A monomial `num * int list` (a coefficient and the exponents). -/
abbrev cmon := Rat × List Int
/-- A canonical polynomial `(num * int list) list`. -/
abbrev cpoly := List cmon

/-- `grob_var vars tm` (complex_grobner.ml 47-49). -/
def grob_var (vars : List term) (tm : term) : Except String cpoly :=
  let res := map' (fun i => if i == tm then (1 : Int) else 0) vars
  if exists' (fun x => x != 0) res then pure [(1, res)] else failwith "grob_var"

-- `grob_const` (complex_grobner.ml 51-59) closes over `Cx`: next bundle.

/-- `morder_lt`'s `lexorder` (complex_grobner.ml 65-69). -/
partial def lexorder : List Int → List Int → Except String Bool
  | [], [] => pure false
  | x1 :: o1, x2 :: o2 => do
    if x1 > x2 then return true
    if x1 == x2 then lexorder o1 o2 else return false
  | _, _ => failwith "morder: inconsistent monomial lengths"

/-- `morder_lt m1 m2` (complex_grobner.ml 65-73). -/
def morder_lt (m1 m2 : List Int) : Except String Bool := do
  let n1 := itlist (· + ·) m1 (0 : Int)
  let n2 := itlist (· + ·) m2 (0 : Int)
  if n1 < n2 then return true
  if n1 == n2 then lexorder m1 m2 else return false

/-- `morder_le m1 m2 = morder_lt m1 m2 || (m1 = m2)` (complex_grobner.ml 75). -/
def morder_le (m1 m2 : List Int) : Except String Bool := do
  if ← morder_lt m1 m2 then return true
  return m1 == m2

/-- `morder_gt m1 m2 = morder_lt m2 m1` (complex_grobner.ml 77). -/
def morder_gt (m1 m2 : List Int) : Except String Bool := morder_lt m2 m1

/-- `grob_neg = map (fun (c,m) -> (minus_num c,m))` (complex_grobner.ml 83). -/
def grob_neg (l : cpoly) : cpoly := map' (fun (c, m) => (-c, m)) l

/-- `grob_add l1 l2` (complex_grobner.ml 85-94). -/
partial def grob_add : cpoly → cpoly → Except String cpoly
  | [], l2 => pure l2
  | l1, [] => pure l1
  | l1@((c1, m1) :: o1), l2@((c2, m2) :: o2) => do
    if m1 == m2 then
      let c := c1 + c2
      let rest ← grob_add o1 o2
      if c == 0 then return rest else return (c, m1) :: rest
    else if ← morder_lt m2 m1 then return (c1, m1) :: (← grob_add o1 l2)
    else return (c2, m2) :: (← grob_add l1 o2)

/-- `grob_sub l1 l2 = grob_add l1 (grob_neg l2)` (complex_grobner.ml 96). -/
def grob_sub (l1 l2 : cpoly) : Except String cpoly := grob_add l1 (grob_neg l2)

/-- `grob_mmul (c1,m1) (c2,m2) = (c1*/c2,map2 (+) m1 m2)`
    (complex_grobner.ml 98). -/
def grob_mmul : cmon → cmon → Except String cmon
  | (c1, m1), (c2, m2) => do
    let m ← map2 (· + ·) m1 m2
    return (c1 * c2, m)

/-- `grob_cmul cm pol = map (grob_mmul cm) pol` (complex_grobner.ml 100). -/
def grob_cmul (cm : cmon) (pol : cpoly) : Except String cpoly :=
  pol.mapM (grob_mmul cm)

/-- `grob_mul l1 l2` (complex_grobner.ml 102-105). -/
partial def grob_mul : cpoly → cpoly → Except String cpoly
  | [], _ => pure []
  | h1 :: t1, l2 => do
    -- arguments right to left: the recursive product first
    let r ← grob_mul t1 l2
    grob_add (← grob_cmul h1 l2) r

/-- `grob_pow vars l n` (complex_grobner.ml 107-110). -/
partial def grob_pow {α : Type} (vars : List α) (l : cpoly) (n : Int) :
    Except String cpoly :=
  if n < 0 then failwith "grob_pow: negative power"
  else if n == 0 then pure [(1, map' (fun _ => (0 : Int)) vars)]
  else do grob_mul l (← grob_pow vars l (n - 1))

/-- lib.ml's `map2` for a function that can fail: left to right, failing at
    the first failure or on a length mismatch as `map2` does. -/
def map2E {α β γ : Type} (f : α → β → Except String γ) :
    List α → List β → Except String (List γ)
  | [], [] => pure []
  | h1 :: t1, h2 :: t2 => do
    let h ← f h1 h2
    return h :: (← map2E f t1 t2)
  | _, _ => failwith "map2: length mismatch"

/-- `mdiv (c1,m1) (c2,m2)` (complex_grobner.ml 116-118). -/
def mdiv : cmon → cmon → Except String cmon
  | (c1, m1), (c2, m2) => do
    -- the tuple right to left: the exponents first
    let m ← map2E (fun n1 n2 => if n1 < n2 then failwith "mdiv" else pure (n1 - n2)) m1 m2
    return (c1 / c2, m)

/-- `mlcm (c1,m1) (c2,m2) = (num 1,map2 max m1 m2)` (complex_grobner.ml 124). -/
def mlcm : cmon → cmon → Except String cmon
  | (_, m1), (_, m2) => do return (1, ← map2 max m1 m2)

/-- `reduce1 cm (pol,hpol)` (complex_grobner.ml 130-136). -/
def reduce1 (cm : cmon) : cpoly × history → Except String (cpoly × history)
  | ([], _) => failwith "reduce1"
  | (cm1 :: cms, hpol) =>
    match (do
      let (c, m) ← mdiv cm cm1
      return (← grob_cmul (-c, m) cms, history.Mmul (-c, m) hpol) : Except String (cpoly × history)) with
    | .ok r => pure r
    | .error _ => failwith "reduce1"

/-- `reduceb cm basis = tryfind (fun p -> reduce1 cm p) basis`
    (complex_grobner.ml 142). -/
def reduceb (cm : cmon) (basis : List (cpoly × history)) :
    Except String (cpoly × history) :=
  tryfind (fun p => reduce1 cm p) basis

/-- `reduce basis (pol,hist)` (complex_grobner.ml 148-155).  The OCaml `try`
    covers the recursive call too. -/
partial def reduce (basis : List (cpoly × history)) :
    cpoly × history → Except String (cpoly × history)
  | ([], hist) => pure ([], hist)
  | (cm :: ptl, hist) =>
    match (do
      let (q, hnew) ← reduceb cm basis
      reduce basis (← grob_add q ptl, history.Add hnew hist) : Except String (cpoly × history)) with
    | .ok r => pure r
    | .error _ => do
      let (q, hist') ← reduce basis (ptl, hist)
      return (cm :: q, hist')

/-- `orthogonal l p1 p2 = snd l = snd(grob_mmul (hd p1) (hd p2))`
    (complex_grobner.ml 161-162). -/
def orthogonal (l : cmon) (p1 p2 : cpoly) : Except String Bool := do
  -- arguments right to left
  let h2 ← hd p2
  let h1 ← hd p1
  return l.2 == (← grob_mmul h1 h2).2

/-- `spoly cm ph1 ph2` (complex_grobner.ml 168-176). -/
def spoly (cm : cmon) : cpoly × history → cpoly × history →
    Except String (cpoly × history)
  | ([], h), _ => pure ([], h)
  | _, ([], h) => pure ([], h)
  | (cm1 :: ptl1, his1), (cm2 :: ptl2, his2) => do
    -- the tuple right to left: the history first (each constructor's
    -- arguments right to left), then the polynomial
    let d2' ← mdiv (-cm.1, cm.2) cm2
    let d1' ← mdiv cm cm1
    let h := history.Add (history.Mmul d1' his1) (history.Mmul d2' his2)
    let b ← grob_cmul (← mdiv cm cm2) ptl2
    let a ← grob_cmul (← mdiv cm cm1) ptl1
    return (← grob_sub a b, h)

/-- `monic (pol,hist)` (complex_grobner.ml 182-186). -/
def monic : cpoly × history → Except String (cpoly × history)
  | ([], hist) => pure ([], hist)
  | (pol@((c', m') :: _), hist) =>
    pure (map' (fun (c, m) => (c / c', m)) pol,
          history.Mmul (1 / c', map' (fun _ => (0 : Int)) m') hist)

/-- `forder ((c1,m1),_) ((c2,m2),_) = morder_lt m1 m2`
    (complex_grobner.ml 192). -/
def forder {β : Type} (a b : cmon × β) : Except String Bool := morder_lt a.1.2 b.1.2

/-- OCaml's polymorphic `<` on `int list`: lexicographic, a proper prefix
    smaller. -/
def intListLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x1 :: o1, x2 :: o2 => x1 < x2 || x1 == x2 && intListLt o1 o2

/-- `poly_lt p q` (complex_grobner.ml 197-203). -/
def poly_lt : cpoly → cpoly → Bool
  | _, [] => false
  | [], _ => true
  | (c1, m1) :: o1, (c2, m2) :: o2 =>
    c1 < c2 || c1 == c2 && (intListLt m1 m2 || m1 == m2 && poly_lt o1 o2)

/-- `align ((p,hp),(q,hq))` (complex_grobner.ml 206-207). -/
def align (pq : (cpoly × history) × (cpoly × history)) :
    (cpoly × history) × (cpoly × history) :=
  let ((p, hp), (q, hq)) := pq
  if poly_lt p q then ((p, hp), (q, hq)) else ((q, hq), (p, hp))

/-- `poly_eq p1 p2` (complex_grobner.ml 209-210). -/
def poly_eq (p1 p2 : cpoly) : Bool :=
  forall2 (fun (c1, m1) (c2, m2) => c1 == c2 && m1 == m2) p1 p2

/-- `memx ((p1,h1),(p2,h2)) ppairs` (complex_grobner.ml 212-213): true when
    the pair is NOT in `ppairs`. -/
def memx (pp : (cpoly × history) × (cpoly × history))
    (ppairs : List ((cpoly × history) × (cpoly × history))) : Bool :=
  let ((p1, _), (p2, _)) := pp
  !(exists' (fun ((q1, _), (q2, _)) => poly_eq p1 q1 && poly_eq p2 q2) ppairs)

/-- `criterion2 basis (lcm,((p1,h1),(p2,h2))) opairs`
    (complex_grobner.ml 219-223).  `hd(fst g)` can fail, as in OCaml, once
    the two tests before it hold. -/
def criterion2 (basis : List (cpoly × history))
    (lp : cmon × ((cpoly × history) × (cpoly × history)))
    (opairs : List (cmon × ((cpoly × history) × (cpoly × history)))) :
    Except String Bool := do
  let (lcm, ((p1, h1), (p2, h2))) := lp
  let rec go : List (cpoly × history) → Except String Bool
    | [] => pure false
    | g :: gs => do
      let r ← (do
        if !(!(poly_eq g.1 p1) && !(poly_eq g.1 p2)) then return false
        if !(can (mdiv lcm) (← hd g.1)) then return false
        if !(!(memx (align (g, (p1, h1))) (map' (fun x => x.2) opairs))) then return false
        return !(memx (align (g, (p2, h2))) (map' (fun x => x.2) opairs)) : Except String Bool)
      if r then return true else go gs
  go basis

/-- `constant_poly p = length p = 1 && forall ((=) 0) (snd(hd p))`
    (complex_grobner.ml 229-230). -/
def constant_poly (p : cpoly) : Bool :=
  match p with
  | [(_, m)] => m.all (fun x => x == 0)
  | _ => false

/-- A critical pair `(l,(p1,p2))`. -/
abbrev ccpair := cmon × ((cpoly × history) × (cpoly × history))

/-- lib.ml's `filter` for a predicate that can fail (it tests the tail
    first, as lib.ml's does). -/
def filterE {α : Type} (p : α → Except String Bool) : List α → Except String (List α)
  | [] => pure []
  | h :: t => do
    let t' ← filterE p t
    if ← p h then return h :: t' else return t'

/-- `grobner histories basis pairs` (complex_grobner.ml 236-254).  It prints
    its progress unconditionally, as HOL Light does. -/
partial def grobner (histories : List (cpoly × history))
    (basis : List (cpoly × history)) (pairs : List ccpair) :
    ExceptT String IO (List (cpoly × history) × List (cpoly × history)) := do
  IO.print (toString (length basis) ++ " basis elements and " ++
            toString (length pairs) ++ " critical pairs")
  IO.println ""
  match pairs with
  | [] => return (rev histories, basis)
  | (l, (p1, p2)) :: opairs =>
    let (sp, hist) ← liftExcept (do monic (← reduce basis (← spoly l p1 p2)))
    -- `||` short-circuits: criterion2 only when sp is not []
    let skip ← if sp == [] then pure true
      else liftExcept (criterion2 basis (l, (p1, p2)) opairs)
    if skip then grobner histories basis opairs
    else
      let sph : cpoly × history := (sp, history.Start (Int.ofNat (length histories)))
      if constant_poly sp
      then grobner ((sp, hist) :: histories) (sph :: basis) []
      else
        let rawcps ← liftExcept (basis.mapM (fun p => do
          -- the tuple right to left
          let a := align (p, sph)
          return ((← mlcm (← hd p.1) (← hd sp)), a)))
        let newcps ← liftExcept (filterE
          (fun (cp : ccpair) => do return !(← orthogonal cp.1 cp.2.1.1 cp.2.2.1)) rawcps)
        grobner ((sp, hist) :: histories) (sph :: basis)
          (← liftExcept (do ComplexGrobner.merge forder opairs (← ComplexGrobner.sort forder newcps)))

/-- `groebner pols` (complex_grobner.ml 260-270).  lib.ml's `mergesort`
    needs a `Bool` ordering: `forder` fails only on monomials of different
    lengths, which `groebner`'s polynomials never have; such a failure is
    read as `false` (shortcut: the failure would propagate in OCaml; if it
    ever matters, write an `Except` mergesort). -/
def groebner (pols : List cpoly) :
    ExceptT String IO (List (cpoly × history) × List (cpoly × history)) := do
  let (phists, bas0, bas, prs3) ← liftExcept (do
    let npols ← map2 (fun p n => (p, history.Start n)) pols
      (upto 0 (Int.ofNat (length pols) - 1))
    let phists := filter (fun (x : cpoly × history) => x.1 != []) npols
    let bas0 ← phists.mapM monic
    let bas ← map2 (fun (ph : cpoly × history) n => (ph.1, history.Start n)) bas0
      (upto (Int.ofNat (length bas0)) (2 * Int.ofNat (length bas0) - 1))
    let prs0 := ComplexGrobner.allpairs (fun x y => (x, y)) bas bas
    let prs1 := filter (fun (xy : (cpoly × history) × (cpoly × history)) =>
      poly_lt xy.1.1 xy.2.1) prs0
    let prs2 ← prs1.mapM (fun (pq : (cpoly × history) × (cpoly × history)) => do
      return ((← mlcm (← hd pq.1.1) (← hd pq.2.1)), pq))
    let prs3 ← filterE (fun (cp : ccpair) => do
      return !(← orthogonal cp.1 cp.2.1.1 cp.2.2.1)) prs2
    return (phists, bas0, bas, prs3))
  grobner (rev bas0 ++ rev phists) bas
    (mergesort (fun a b => match forder a b with | .ok r => r | .error _ => false) prs3)

/-- `gr'o'bner = groebner` (complex_grobner.ml 276). -/
def gr'o'bner (pols : List cpoly) :
    ExceptT String IO (List (cpoly × history) × List (cpoly × history)) :=
  groebner pols

-- `grobify_term`, `grobvars`, `grobify_equations` (complex_grobner.ml
-- 280-338) close over quoted terms: next bundle.

/-- OCaml's `Num.string_of_num` on a rational: `n` or `n/d`. -/
def numString (c : Rat) : String :=
  if c.den == 1 then toString c.num else toString c.num ++ "/" ++ toString c.den

/-- `string_of_monomial vars (c,m)` (complex_grobner.ml 342-348). -/
def string_of_monomial (vars : List String) (cm : cmon) : Except String String := do
  let (c, m) := cm
  let xns := filter (fun (_, y) => y != 0) (← map2 (fun x y => (x, y)) vars m)
  let xnstrs := map' (fun (x, n) => x ++ (if n == 1 then "" else "^" ++ toString n)) xns
  if xns.isEmpty then return numString c
  let basstr := if c == 1 then "" else numString c ++ " * "
  return basstr ++ (← HolCore.Lib.end_itlist (fun s t => s ++ " * " ++ t) xnstrs)

/-- `string_of_polynomial vars l` (complex_grobner.ml 350-352). -/
def string_of_polynomial (vars : List String) (l : cpoly) : Except String String := do
  if l.isEmpty then return "0"
  HolCore.Lib.end_itlist (fun s t => s ++ " + " ++ t) (← l.mapM (string_of_monomial vars))

/-- `resolve_proof vars prf` (complex_grobner.ml 358-371). -/
partial def resolve_proof {α : Type} (vars : List α) :
    history → Except String (List (Int × cpoly))
  | .Start n => pure [(n, [(1, map' (fun _ => (0 : Int)) vars)])]
  | .Mmul pol lin => do
    let lis ← resolve_proof vars lin
    lis.mapM (fun (n, p) => do return (n, ← grob_cmul pol p))
  | .Add lin1 lin2 => do
    let lis1 ← resolve_proof vars lin1
    let lis2 ← resolve_proof vars lin2
    let dom := setify (union (map' (fun x => x.1) lis1) (map' (fun x => x.1) lis2))
    dom.mapM (fun n => do
      let a := match assoc n lis1 with | .ok v => v | .error _ => []
      let b := match assoc n lis2 with | .ok v => v | .error _ => []
      return (n, ← grob_add a b))

-- `holify_polynomial` (complex_grobner.ml 377-395) closes over quoted
-- terms: next bundle.

/-- `dependencies`'s recursion (complex_grobner.ml 401-407). -/
def dependenciesAux : history → List Int → List Int
  | .Start n, acc => n :: acc
  | .Mmul _ lin, acc => dependenciesAux lin acc
  | .Add lin1 lin2, acc => dependenciesAux lin1 (dependenciesAux lin2 acc)

/-- `dependencies prf = setify(dependencies prf [])`
    (complex_grobner.ml 401-407). -/
def dependencies (prf : history) : List Int := setify (dependenciesAux prf [])

/-- lib.ml's `el n l` with an OCaml int `n` (a negative one runs off the
    list, failing as `tl` would). -/
def elI {α : Type} (n : Int) (l : List α) : Except String α :=
  if n < 0 then failwith "tl" else el n.toNat l

/-- `involved deps sofar todo` (complex_grobner.ml 409-414): `sort (<)` is
    this module's `sort`; `el h deps` with an int index. -/
partial def involved (deps : List (List Int)) (sofar : List Int) :
    List Int → Except String (List Int)
  | [] => ComplexGrobner.sort (fun x y => pure (x < y)) sofar
  | h :: hs => do
    if mem h sofar then involved deps sofar hs
    else involved deps (h :: sofar) ((← elI h deps) ++ hs)


/- ------------------------------------------------------------------------- -/
/- The lets of complex_grobner.ml that close over quoted terms: conversion   -/
/- from HOL terms, conversion back, the HOL refutation and the overall rule  -/
/- COMPLEX_ARITH.  (complex_grobner.ml 51-59, 282-338, 377-395, 420-501)    -/
/- ------------------------------------------------------------------------- -/

/-- The operator constants `grobify_term` and `grobvars` close over. -/
structure GrobOps where
  (neg_tm add_tm sub_tm mul_tm pow_tm : term)

/-- `grobify_term`'s recursion (complex_grobner.ml 282-301). -/
partial def grobifyTermAux (grob_const : List term → term → Except String cpoly)
    (K : GrobOps) (vars : List term) (tm : term) : Except String cpoly :=
  match grob_var vars tm with
  | .ok p => .ok p
  | .error _ =>
  match grob_const vars tm with
  | .ok p => .ok p
  | .error _ => do
    let (lop, r) ← dest_comb tm
    if lop == K.neg_tm then return grob_neg (← grobifyTermAux grob_const K vars r)
    let (op, l) ← dest_comb lop
    if op == K.pow_tm then
      -- arguments right to left
      let n ← HolMath.Nums.dest_small_numeral r
      grob_pow vars (← grobifyTermAux grob_const K vars l) n
    else
      -- `(if ... ) (grobify_term vars l) (grobify_term vars r)`: the
      -- arguments right to left, then the function
      let pr ← grobifyTermAux grob_const K vars r
      let pl ← grobifyTermAux grob_const K vars l
      let f ← (if op == K.add_tm then pure grob_add else if op == K.sub_tm then pure grob_sub
               else if op == K.mul_tm then pure grob_mul else failwith "unknown term" :
               Except String (cpoly → cpoly → Except String cpoly))
      f pl pr

/-- `grobvars`'s recursion (complex_grobner.ml 303-320). -/
partial def grobvarsAux (is_complex_const : term → Bool) (K : GrobOps) (tm : term)
    (acc : List term) : Except String (List term) := do
  if is_complex_const tm then return acc
  else if !(is_comb tm) then return tm :: acc
  let (lop, r) ← dest_comb tm
  if lop == K.neg_tm then grobvarsAux is_complex_const K r acc
  else if !(is_comb lop) then return tm :: acc
  else
    let (op, l) ← dest_comb lop
    if op == K.pow_tm then grobvarsAux is_complex_const K l acc
    else if op == K.mul_tm || op == K.sub_tm || op == K.add_tm then
      grobvarsAux is_complex_const K l (← grobvarsAux is_complex_const K r acc)
    else return tm :: acc

/-- `GROBNER_REFUTE`'s `holify_lincombs` (complex_grobner.ml 420-452). -/
partial def holifyLincombs [HolBase] (mul_tm : term)
    (MK_ADD : thm → thm → ExceptT String IO thm)
    (holify_polynomial : List term → cpoly → Except String term)
    (COMPLEX_POLY_CONV : ioconv) (TRUTH : thm) (vars : List term) (cjs : List thm) :
    List (List (Int × cpoly)) → ExceptT String IO (List thm)
  | [] => pure cjs
  | p :: ps => do
    if p.isEmpty then
      holifyLincombs mul_tm MK_ADD holify_polynomial COMPLEX_POLY_CONV TRUTH vars
        (cjs ++ [TRUTH]) ps
    else
      let holis ← liftExcept (p.mapM (fun (n, q) => do return (n, ← holify_polynomial vars q)))
      let ths ← holis.mapM (fun (n, m) => do
        -- arguments right to left
        let th ← liftExcept (elI n cjs)
        AP_TERM (← liftExcept (mk_comb mul_tm m)) th)
      let th ← CONV_RULE (BINOP_CONV COMPLEX_POLY_CONV) (← HolLight.end_itlist MK_ADD ths)
      holifyLincombs mul_tm MK_ADD holify_polynomial COMPLEX_POLY_CONV TRUTH vars
        (cjs ++ [th]) ps

/-- A rule `term → thm`. -/
abbrev CGRule := term → ExceptT String IO thm

structure Grob where
  -- @@FIELDS
  grob_const : List term → term → Except String cpoly
  grobify_term : List term → term → Except String cpoly
  grobvars : term → Except String (List term)
  grobify_equations : term → Except String (List term × List cpoly)
  holify_polynomial : List term → cpoly → Except String term
  GROBNER_REFUTE : CGRule
  COMPLEX_ARITH : CGRule
  deriving Inhabited

@[nospecialize]
def setupGrob [HolBase] (D : ComplexGrobnerDeps) :
    ExceptT String IO Grob := do
  -- @@SCOPE BEGIN
  let { COMPLEX_POLY_CONV, COMPLEX_RAT_EQ_CONV, DNF_CONV, FULL_COMPLEX_QUELIM_CONV,
        NNF_CONV, SIMPLE_COMPLEX_ARITH, TAUT, is_complex_const, mk_small_numeral,
        prioritize_complex, ratSyntax, .. } := D
  let { AND_FORALL_THM, LEFT_AND_EXISTS_THM, LEFT_AND_FORALL_THM, LEFT_OR_EXISTS_THM,
        LEFT_OR_FORALL_THM, OR_EXISTS_THM, RIGHT_AND_EXISTS_THM, RIGHT_AND_FORALL_THM,
        RIGHT_OR_EXISTS_THM, RIGHT_OR_FORALL_THM, TRUTH, .. } := D.core1
  -- @@SCOPE END

  -- prioritize_complex();;
  prioritize_complex

  /- Conversion of leaves, i.e. variables and constant rational constants. -/

  let grob_const : List term → term → Except String cpoly ← do
    let loc_cx_tm ← q r"Cx"
    pure (fun vars tm =>
      match (do
        let (l, r) ← dest_comb tm
        if l == loc_cx_tm then
          let x ← HolMath.CalcInt.rat_of_term r
          if x == 0 then pure [] else pure [(x, map' (fun _ => (0 : Int)) vars)]
        else failwith "" : Except String cpoly) with
      | .ok p => .ok p
      | .error _ => failwith "grob_const")

  /- Conversion from HOL term. -/

  let grobify_term : List term → term → Except String cpoly ← do
    let loc_neg_tm ← q r"(--):complex->complex"
    let loc_add_tm ← q r"(+):complex->complex->complex"
    let loc_sub_tm ← q r"(-):complex->complex->complex"
    let loc_mul_tm ← q r"(*):complex->complex->complex"
    let loc_pow_tm ← q r"(pow):complex->num->complex"
    let K : GrobOps := ⟨loc_neg_tm, loc_add_tm, loc_sub_tm, loc_mul_tm, loc_pow_tm⟩
    pure (fun vars tm =>
      match grobifyTermAux grob_const K vars tm with
      | .ok p => .ok p
      | .error _ => failwith "grobify_term")

  let grobvars : term → Except String (List term) ← do
    let loc_neg_tm ← q r"(--):complex->complex"
    let loc_add_tm ← q r"(+):complex->complex->complex"
    let loc_sub_tm ← q r"(-):complex->complex->complex"
    let loc_mul_tm ← q r"(*):complex->complex->complex"
    let loc_pow_tm ← q r"(pow):complex->num->complex"
    let K : GrobOps := ⟨loc_neg_tm, loc_add_tm, loc_sub_tm, loc_mul_tm, loc_pow_tm⟩
    pure (fun tm => do return setify (← grobvarsAux is_complex_const K tm []))

  let grobify_equations : term → Except String (List term × List cpoly) ← do
    let loc_zero_tm ← q r"Cx(&0)"
    let loc_sub_tm ← q r"(-):complex->complex->complex"
    let _loc_complex_ty ← qty "complex"
    let loc_grobify_equation : List term → term → Except String cpoly := fun vars tm => do
      let (l, r) ← dest_eq tm
      if r != loc_zero_tm then grobify_term vars (← mk_comb (← mk_comb loc_sub_tm l) r)
      else grobify_term vars l
    pure (fun tm => do
      let cjs := conjuncts tm
      let rawvars ← itlistM (fun eq acc => do
        let (l, r) ← dest_eq eq
        -- arguments right to left
        let vr ← grobvars r
        let vl ← grobvars l
        return union (union vl vr) acc) cjs []
      let vars ← ComplexGrobner.sort (fun x y => pure (compare x y == .lt)) rawvars
      return (vars, ← cjs.mapM (loc_grobify_equation vars)))

  /- Convert a polynomial back to HOL. -/

  let holify_polynomial : List term → cpoly → Except String term ← do
    let _loc_complex_ty ← qty "complex"
    let loc_pow_tm ← q r"(pow):complex->num->complex"
    let loc_mul_op ← q r"(*):complex->complex->complex"
    let loc_mk_mul : term → term → Except String term := fun a b => do (← mk_binop loc_mul_op a) b
    let loc_add_op ← q r"(+):complex->complex->complex"
    let loc_mk_add : term → term → Except String term := fun a b => do (← mk_binop loc_add_op a) b
    let loc_zero_tm ← q r"Cx(&0)"
    let _loc_add_tm ← q r"(+):complex->complex->complex"
    let _loc_mul_tm ← q r"(*):complex->complex->complex"
    let loc_cx ← q r"Cx"
    let loc_complex_term_of_rat : Rat → Except String term := fun x => do
      mk_comb loc_cx (← HolMath.CalcInt.term_of_rat ratSyntax x)
    let loc_holify_varpow : term × Int → Except String term := fun (v, n) => do
      if n == 1 then return v
      else list_mk_comb loc_pow_tm [v, ← mk_small_numeral n]
    let loc_holify_monomial : List term → cmon → Except String term := fun vars (c, m) => do
      let xps ← (filter (fun (x : term × Int) => x.2 != 0) (← zip vars m)).mapM loc_holify_varpow
      end_itlistM loc_mk_mul ((← loc_complex_term_of_rat c) :: xps)
    pure (fun vars p => do
      if p.isEmpty then return loc_zero_tm
      else end_itlistM loc_mk_add (← p.mapM (loc_holify_monomial vars)))

  /- Refute a conjunction of equations in HOL. -/

  let GROBNER_REFUTE : CGRule ← do
    let loc_add_tm ← q r"(+):complex->complex->complex"
    let loc_mul_tm ← q r"(*):complex->complex->complex"
    let loc_pth ← SIMPLE_COMPLEX_ARITH
      (← q r"(x = y) ==> (x + Cx(--(&1)) * (y + Cx(&1)) = Cx(&0)) ==> F")
    let _loc_APPLY_pth : thm → ExceptT String IO thm := MATCH_MP loc_pth
    let loc_MK_ADD : thm → thm → ExceptT String IO thm := fun th1 th2 => do
      MK_COMB (← AP_TERM loc_add_tm th1, th2)
    pure (fun tm => do
      let (vars, pols) ← liftExcept (grobify_equations tm)
      let (prfs, gb) ← groebner pols
      let (_, prf) ← liftExcept (find (fun (ph : cpoly × history) =>
        match ph.1 with
        | [(_, m)] => m.all (fun x => x == 0)
        | _ => false) gb)
      let deps := map' (fun (p : cpoly × history) => dependencies p.2) prfs
      let depl := dependencies prf
      let need ← liftExcept (involved deps [] depl)
      let pprfs ← liftExcept (map2E (fun (p : cpoly × history) n =>
          if mem n need then resolve_proof vars p.2 else pure [])
        prfs (upto 0 (Int.ofNat (length prfs) - 1)))
      let ppr ← liftExcept (resolve_proof vars prf)
      let ths := CONJUNCTS (← ASSUME tm)
      let rest ← liftExcept (chop_list (length ths) (pprfs ++ [ppr]))
      let th ← liftExcept (last (← holifyLincombs loc_mul_tm loc_MK_ADD holify_polynomial
        COMPLEX_POLY_CONV TRUTH vars ths rest.2))
      CONV_RULE COMPLEX_RAT_EQ_CONV th)

  /- Overall conversion. -/

  let COMPLEX_ARITH : CGRule ← do
    let loc_pth0 ← SIMPLE_COMPLEX_ARITH (← q r"(x = y) <=> (x - y = Cx(&0))")
    let loc_pth1 ← prove
     r"!x. ~(x = Cx(&0)) <=> ?z. z * x + Cx(&1) = Cx(&0)"
     (CONV_TAC (fun t => HolCore.Lib.time FULL_COMPLEX_QUELIM_CONV t))
    let loc_pth2a ← prove
     r"!x y u v. ~(x = y) \/ ~(u = v) <=>
                ?w z. w * (x - y) + z * (u - v) + Cx(&1) = Cx(&0)"
     (CONV_TAC (fun t => HolCore.Lib.time FULL_COMPLEX_QUELIM_CONV t))
    let loc_pth2b ← prove
     r"!x y. ~(x = y) <=> ?z. z * (x - y) + Cx(&1) = Cx(&0)"
     (CONV_TAC (fun t => HolCore.Lib.time FULL_COMPLEX_QUELIM_CONV t))
    let loc_pth3 ← TAUT (← q r"(p ==> F) ==> (~q <=> p) ==> q")
    let loc_GEN_PRENEX_CONV ← GEN_REWRITE_CONV_NET REDEPTH_CONV
     [AND_FORALL_THM,
      LEFT_AND_FORALL_THM,
      RIGHT_AND_FORALL_THM,
      LEFT_OR_FORALL_THM,
      RIGHT_OR_FORALL_THM,
      OR_EXISTS_THM,
      LEFT_OR_EXISTS_THM,
      RIGHT_OR_EXISTS_THM,
      LEFT_AND_EXISTS_THM,
      RIGHT_AND_EXISTS_THM]
    let loc_INITIAL_CONV : ioconv ← do
      -- the THENC operands right to left
      let c6 := loc_GEN_PRENEX_CONV THENC DNF_CONV
      -- `GEN_REWRITE_CONV I [pth0] o check ((<>) `Cx(&0)` o rand)`: the
      -- operands of `o` right to left
      let z ← q r"Cx(&0)"
      let r0 ← GEN_REWRITE_CONV_NET I [loc_pth0]
      let c5 : ioconv := ONCE_DEPTH_CONV (fun t =>
        match (do
          let rt ← rand t
          if rt != z then pure t else failwith "check" : Except String term) with
        | .ok t' => r0 t'
        | .error e => pure (.error e))
      let c4 ← GEN_REWRITE_CONV_NET ONCE_DEPTH_CONV [loc_pth2b]
      let c3 ← GEN_REWRITE_CONV_NET ONCE_DEPTH_CONV [loc_pth2a]
      let c2 ← GEN_REWRITE_CONV_NET ONCE_DEPTH_CONV [loc_pth1]
      pure (NNF_CONV THENC c2 THENC c3 THENC c4 THENC c5 THENC c6)
    pure (fun tm => do
      let avs := frees tm
      let tm' ← liftExcept (HolCore.Bool.list_mk_forall avs tm)
      let th1 ← ExceptT.mk (loc_INITIAL_CONV (← liftExcept (HolCore.Bool.mk_neg tm')))
      let (evs, bod) := strip_exists (← liftExcept (rand (concl th1)))
      if is_forall bod then throw "COMPLEX_ARITH: non-universal formula"
      let djs := disjuncts bod
      let th2 ← HolLight.end_itlist (fun a b => liftExcept ((HolBase.B).SIMPLE_DISJ_CASES a b))
        (← djs.mapM GROBNER_REFUTE)
      let th3 ← evs.foldrM (fun v th => SIMPLE_CHOOSE v th) th2
      SPECL avs (← MATCH_MP (← MATCH_MP loc_pth3 (← DISCH_ALL th3)) th1))

  -- @@RETURN BEGIN
  return { grob_const, grobify_term, grobvars, grobify_equations, holify_polynomial,
           GROBNER_REFUTE, COMPLEX_ARITH }
  -- @@RETURN END

end HolComplex.ComplexGrobner

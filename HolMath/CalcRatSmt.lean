/- File: HolMath/CalcRatSmt.lean
The SMT rule's support for arithmetic (calc_rat.ml 754-1453): rational
constants as values, the normalizer SMT_POLY_CONV, the linear solver
smt_linear (Gaussian elimination and Fourier-Motzkin elimination, giving a
refutation or a model), the theory solver SMT_ARITH, extend_smt_arith, and
its use for the reals and the natural numbers, with the final lemmas.
Lean4 translation by Chris Walton 2026

This is the end of calc_rat.ml, kept apart from HolMath/CalcRat.lean, and
it is imported straight after it.  SessionMath.CalcRat runs the setups at
the end of its load, in calc_rat.ml's order.  The four tables of
extend_smt_arith and the values SMT_ARITH needs (`smtArithEnv`) are
`IO.Ref`s here, so int.ml's translation (HolMath/Int.lean) can call
`extend_smt_arith` from its pure setup.

OCaml's hash tables here are only looked up, never iterated, so they are
Std.HashMaps.  The finite partial functions (lib.ml's Patricia trees, with
OCaml's hash) are iterated, and their order decides the variable that
Gaussian elimination picks and the order in which model values are invented,
so they are HolCore.Lib's `Func`, as in OCaml.  OCaml's evaluation order
(right to left for arguments, tail first in lib.ml's `filter`, `partition`,
`mapfilter`, `itlist`) is kept wherever a step has an effect: the table of
invented values in smt_linear and the table of representatives in SMT_ARITH.
-/

import HolMath.CalcRat
import HolMath.Base

namespace HolMath.CalcRatSmt

open HolCore HolCore.Basics
open HolCore.Lib hiding rev end_itlist F_F
open HolCore.Kernel hiding ASSUME INST INST_TYPE TRANS EQ_MP MK_COMB
open HolCore.Equal (ioconv lhand)
open HolCore.Bool (mk_neg)
open HolCore.Tactics (tactic)
open HolCore.Sat (M tryFail mapfilterM filterM)
open HolLight HolLight.Syntax

/- ------------------------------------------------------------------------- -/
/- Rational constants (and decimals) are values for the SMT rule, which      -/
/- evaluates these operations on them (calc_rat.ml 759-764).                 -/
/- ------------------------------------------------------------------------- -/

/-- The recognizer given to extend_smt_values (calc_rat.ml 760-763). -/
def smt_rat_value (tm : term) : Bool :=
  HolMath.CalcInt.is_ratconst tm ||
  (match tm with
   | .Comb (.Comb (.Const "DECIMAL" _) _) _ => true
   | _ => false)

/-- `extend_smt_values (...) real_rat_red_conv_list` (calc_rat.ml 759-764). -/
def setupSmtRatValues (real_rat_red_conv_list : List (term × ioconv)) : M Unit :=
  HolCore.Smt.extend_smt_values smt_rat_value real_rat_red_conv_list

/- ------------------------------------------------------------------------- -/
/- SMT_POLY_CONV (calc_rat.ml 791-796).                                      -/
/- ------------------------------------------------------------------------- -/

/-- `SMT_POLY_CONV`: the semiring normalizer with arithmetic on integer
    coefficients only, then REAL_POLY_CONV. -/
@[nospecialize]
def setupSmtPolyConv [HolBase] (TRUTH SEMIRING_PTHS REAL_POLY_CLAUSES REAL_POLY_NEG_CLAUSES : thm)
    (REAL_INT_ADD_CONV REAL_INT_MUL_CONV REAL_INT_POW_CONV : ioconv)
    (num_CONV : term → IO (Except String thm)) (NUM_ADD_CONV NUM_SUC_CONV NUM_MULT_CONV : ioconv)
    (REAL_POLY_CONV : ioconv) : M ioconv := do
  let sctx ← HolMath.Normalizer.setupSemiringCtx TRUTH SEMIRING_PTHS
    REAL_POLY_CLAUSES REAL_POLY_NEG_CLAUSES HolMath.CalcInt.is_realintconst
    REAL_INT_ADD_CONV REAL_INT_MUL_CONV REAL_INT_POW_CONV HolMath.RealArith.term_lt
  let polys := HolMath.Normalizer.SEMIRING_NORMALIZERS_CONV sctx
    NUM_ADD_CONV NUM_SUC_CONV NUM_MULT_CONV num_CONV
  return polys.POLYNOMIAL_CONV THENC REAL_POLY_CONV

/- ------------------------------------------------------------------------- -/
/- smt_linear (calc_rat.ml 798-1021).                                        -/
/- ------------------------------------------------------------------------- -/

/-- OCaml's `type smt_linear`: a refutation certificate (a linear form over
    the numbers of the constraints, worked out only when wanted) or a model. -/
inductive SmtLinear where
  | refuted (cert : Thunk (Func Int Rat))
  | model (m : Func term Rat)

/-- The terms and theorems smt_linear binds before its functions
    (calc_rat.ml 802-822), and what it calls. -/
structure SmtLinearEnv where
  one_tm : term
  zero_tm : term
  add_tm : term
  mul_tm : term
  x_tm : term
  y_tm : term
  c_tm : term
  n_tm : term
  pth : thm
  pth_0 : thm
  pth_eq : thm
  pth_ge : thm
  pth_gt : thm
  pth_strict : thm
  SMT_POLY_CONV : ioconv
  REAL_RAT_REDUCE_CONV : ioconv
  term_of_rat : Rat → Except String term
  mk_numeral : Rat → Except String term

/-- calc_rat.ml 802-822, in OCaml's order (a `let ... and ...` is evaluated
    left to right; in `prove(goal,tac)` the tactic, so pth_strict's
    REAL_ARITH, comes before the goal). -/
@[nospecialize]
def setupSmtLinear [HolBase] (SMT_POLY_CONV REAL_RAT_REDUCE_CONV : ioconv)
    (term_of_rat mk_numeral : Rat → Except String term)
    (REAL_POS real_ge real_gt REAL_MUL_RZERO REAL_ADD_LID REAL_LE_ADD REAL_LE_MUL
     REAL_LT_IMP_LE REAL_LTE_ADD REAL_LT_MUL : thm)
    (REAL_ARITH : term → IO (Except String thm)) : M SmtLinearEnv := do
  let one_tm ← q r"&1:real"
  let zero_tm ← q r"&0:real"
  let add_tm ← q r"(+):real->real->real"
  let mul_tm ← q r"(*):real->real->real"
  let x_tm ← q r"x:real"
  let y_tm ← q r"y:real"
  let c_tm ← q r"c:real"
  let n_tm ← q r"n:num"
  let pth ← REWRITE_RULE [← GSYM real_ge] (← SPEC n_tm REAL_POS)
  let pth_0 ← ExceptT.mk (REAL_ARITH (← q r"&0:real >= &0"))
  let pth_eq ← prove
   r"x:real = &0 ==> y >= &0 ==> c * x + y >= &0"
   (SIMP_TAC [REAL_MUL_RZERO, REAL_ADD_LID])
  let pth_ge ← prove
   r"x:real >= &0 ==> y >= &0 ==> &n * x + y >= &0"
   (SIMP_TAC [real_ge, REAL_LE_ADD, REAL_LE_MUL, REAL_POS])
  let pth_gt ← prove
   r"x:real > &0 ==> y >= &0 ==> &n * x + y >= &0"
   (SIMP_TAC [real_ge, real_gt, REAL_LE_ADD, REAL_LE_MUL, REAL_POS,
              REAL_LT_IMP_LE])
  let lt1 ← ExceptT.mk (REAL_ARITH (← q r"&0:real < &n + &1"))
  let pth_strict ← prove
   r"x:real > &0 ==> y >= &0 ==> (&n + &1) * x + y > &0"
   (SIMP_TAC [real_ge, real_gt, REAL_LTE_ADD, REAL_LT_MUL, lt1])
  return { one_tm, zero_tm, add_tm, mul_tm, x_tm, y_tm, c_tm, n_tm,
           pth, pth_0, pth_eq, pth_ge, pth_gt, pth_strict,
           SMT_POLY_CONV, REAL_RAT_REDUCE_CONV, term_of_rat, mk_numeral }

/-- A constraint: its linear form and its certificate. -/
abbrev Cons := Func term Rat × Thunk (Func Int Rat)

/-- `linear_add` (calc_rat.ml 825). -/
def linear_add {α : Type} [Ord α] (e1 e2 : Func α Rat) : Func α Rat :=
  Lib.combine (· + ·) (fun z => z == 0) e1 e2

/-- `coeff v e` (calc_rat.ml 826). -/
def coeff {α : Type} [Hashable α] [Ord α] (v : α) (e : Func α Rat) : Rat :=
  Lib.tryapplyd e v 0

/-- `mix c1 e1 c2 e2` (calc_rat.ml 827-829). -/
def mix {α : Type} [Ord α] (c1 : Rat) (e1 : Func α Rat) (c2 : Rat) (e2 : Func α Rat) :
    Func α Rat :=
  let scale (c : Rat) (e : Func α Rat) : Func α Rat :=
    if c == 1 then e else Lib.mapf (fun x => c * x) e
  linear_add (scale c1 e1) (scale c2 e2)

/-- `lin_of_hol` (calc_rat.ml 830-840). -/
partial def lin_of_hol (E : SmtLinearEnv) (tm : term) : Except String (Func term Rat) := do
  if tm == E.zero_tm then return Lib.undefined
  if !is_comb tm then return Lib.pointFun tm (1 : Rat)
  if HolMath.CalcInt.is_ratconst tm then
    return Lib.pointFun E.one_tm (← HolMath.CalcInt.rat_of_term tm)
  match tm with
  | .Comb lop r =>
    match lop with
    | .Comb op l =>
      if op == E.add_tm then
        let er ← lin_of_hol E r
        let el ← lin_of_hol E l
        return linear_add el er
      else if op == E.mul_tm && HolMath.CalcInt.is_ratconst l then
        return Lib.pointFun r (← HolMath.CalcInt.rat_of_term l)
      else return Lib.pointFun tm (1 : Rat)
    | _ => return Lib.pointFun tm (1 : Rat)
  | _ => return Lib.pointFun tm (1 : Rat)

/-- The bindings of a finite partial function in `foldl`'s order. -/
def fpfItems {α β : Type} (e : Func α β) : List (α × β) :=
  (Lib.foldl (fun a x c => (x, c) :: a) [] e).reverse

/-- `eval value e` (calc_rat.ml 841-843): `value` may invent a value, so the
    bindings are visited in foldl's order. -/
def eval (E : SmtLinearEnv) (value : term → M Rat) (e : Func term Rat) : M Rat := do
  let mut a : Rat := 0
  for (x, c) in fpfItems e do
    if x == E.one_tm then a := a + c
    else
      let v ← value x
      a := a + c * v
  return a

/-- `contradictory p (e,_)` (calc_rat.ml 845-846). -/
def contradictory (E : SmtLinearEnv) (p : Rat → Bool) (c : Cons) : Bool :=
  is_undefined (Lib.undefine E.one_tm c.1) && !(p (coeff E.one_tm c.1))

/-- `floor_num`. -/
def floorQ (x : Rat) : Rat := Rat.ofInt (Int.ediv x.num (Int.ofNat x.den))

/-- `ceiling_num`. -/
def ceilQ (x : Rat) : Rat := - floorQ (- x)

/-- `pick k lo hi off` (calc_rat.ml 849-861). -/
def pick (k : Int) (lo hi : List (Rat × Bool)) (off : Rat) : Rat :=
  match k, lo, hi with
  | 1, (l, false) :: _, _ => l
  | 2, _, (h, false) :: _ => h
  | _, [], [] => off
  | _, (l, _) :: _, [] => floorQ l + 1 + off
  | _, [], (h, _) :: _ => ceilQ h - 1 - off
  | _, (l, sl) :: _, (h, sh) :: _ =>
    let ok (x : Rat) : Bool := (if sl then x > l else x >= l) && (if sh then x < h else x <= h)
    let m := (l + h) / 2
    let c := floorQ m
    if ok c then c else if ok (c + 1) then c + 1 else m

/-- `refuted (les,lts) k` (calc_rat.ml 863-867). -/
def refuted (E : SmtLinearEnv) (les lts : List Cons) (k : Unit → M SmtLinear) : M SmtLinear :=
  match lts.find? (contradictory E (fun x => x > 0)) with
  | some (_, p) => pure (.refuted p)
  | none =>
    match les.find? (contradictory E (fun x => x >= 0)) with
    | some (_, p) => pure (.refuted p)
    | none => k ()

/-- `count counts d l` (calc_rat.ml 870-875). -/
def count (counts : IO.Ref (Std.HashMap term (Int × Int))) (d : Int) (l : List Cons) : IO Unit := do
  for (e, _) in l do
    for (x, c) in fpfItems e do
      counts.modify fun m =>
        let (p, n) := m.getD x (0, 0)
        m.insert x (if c > 0 then (p + d, n) else (p, n + d))

/-- `inequalities kind gen counts vars (les,lts)` (calc_rat.ml 876-925). -/
partial def inequalities (E : SmtLinearEnv) (kind : term → Int) (gen : term → IO Rat)
    (counts : IO.Ref (Std.HashMap term (Int × Int))) (vars : List term) (les lts : List Cons) :
    M SmtLinear := do
  if vars.isEmpty then return .model Lib.undefined
  if les.length + lts.length > 5000 then throw "too many inequalities"
  -- Eliminate the variable giving fewest new inequalities
  let cm ← counts.get
  let blowup (v : term) : Int := let (p, n) := cm.getD v (0, 0); p * n
  let special := vars.filter (fun v => kind v != 0)
  let v ← if !special.isEmpty then
      liftExcept (Lib.find (fun v => !(special.any (fun w => w != v && free_in v w))) special)
    else
      match vars with
      | h :: t => pure (Lib.itlist (fun v b => if blowup v < blowup b then v else b) t h)
      | [] => throw "hd"
  let addup (ep1 ep2 : Cons) (acc : List Cons) : List Cons :=
    let (e1, p1) := ep1
    let (e2, p2) := ep2
    let c1 := abs_num (coeff v e2)
    let c2 := abs_num (coeff v e1)
    (mix c1 e1 c2 e2, Thunk.mk fun _ => mix c1 p1.get c2 p2.get) :: acc
  let (les0, les1) := Lib.partition (fun (c : Cons) => coeff v c.1 == 0) les
  let (lts0, lts1) := Lib.partition (fun (c : Cons) => coeff v c.1 == 0) lts
  let (lesp, lesn) := Lib.partition (fun (c : Cons) => coeff v c.1 > 0) les1
  let (ltsp, ltsn) := Lib.partition (fun (c : Cons) => coeff v c.1 > 0) lts1
  let les' := Lib.itlist (fun ep1 acc => Lib.itlist (addup ep1) lesp acc) lesn []
  let lts' := Lib.itlist (fun ep1 acc => Lib.itlist (addup ep1) (lesp ++ ltsp) acc) ltsn
                (Lib.itlist (fun ep1 acc => Lib.itlist (addup ep1) lesn acc) ltsp [])
  refuted E les' lts' fun () => do
    -- Only the new ones with variables in them need be kept
    let proper := List.filter (fun (c : Cons) => !(is_undefined (Lib.undefine E.one_tm c.1)))
    let les' := proper les'
    let lts' := proper lts'
    count counts (-1) (les1 ++ lts1)
    count counts 1 (les' ++ lts')
    match ← inequalities E kind gen counts (Lib.subtract vars [v]) (les' ++ les0) (lts' ++ lts0) with
    | .model m =>
      let value (x : term) : M Rat := do
        let g ← gen x
        pure (Lib.tryapplyd m x g)
      let bounds (strict : Bool) (l : List Cons) : M (List (Rat × Bool)) :=
        l.mapM (fun (c : Cons) => do
          let ev ← eval E value (Lib.undefine v c.1)
          pure (-ev / coeff v c.1, strict))
      -- `bounds false lesp @ bounds true ltsp`: the right operand first
      let lob ← bounds true ltsp
      let loa ← bounds false lesp
      let lo := Lib.sort (fun (x, s) (y, _) => x > y || x == y && s) (loa ++ lob)
      let hib ← bounds true ltsn
      let hia ← bounds false lesn
      let hi := Lib.sort (fun (x, s) (y, _) => x < y || x == y && s) (hia ++ hib)
      let gv ← gen v
      return .model (Lib.update v (pick (kind v) lo hi gv) m)
    | r => return r

/-- `equations kind gen (eqs,les,lts)` (calc_rat.ml 926-953). -/
partial def equations (E : SmtLinearEnv) (kind : term → Int) (gen : term → IO Rat)
    (eqs les lts : List Cons) : M SmtLinear := do
  match eqs with
  | [] =>
    refuted E les lts fun () => do
      let vars := Lib.subtract
        (Lib.itlist (fun (c : Cons) acc => Lib.union (Lib.dom c.1) acc) (les ++ lts) [])
        [E.one_tm]
      let counts ← IO.mkRef ({} : Std.HashMap term (Int × Int))
      count counts 1 (les ++ lts)
      inequalities E kind gen counts vars les lts
  | (e, p) :: es =>
    if is_undefined e then return ← equations E kind gen es les lts
    let e' := Lib.undefine E.one_tm e
    -- A false equation between numbers: make the constant negative
    if is_undefined e' then
      let k := - (← liftExcept (Lib.apply e E.one_tm))
      return .refuted (Thunk.mk fun _ => Lib.mapf (fun x => k * x) p.get)
    let (x, c) ← liftExcept (Lib.choose e')
    let xform (inp : Cons) : Cons :=
      let (t, q) := inp
      let d := coeff x t
      if d == 0 then inp else
      let k := - d * abs_num c / c
      let c' := abs_num c
      (mix k e c' t, Thunk.mk fun _ => mix k p.get c' q.get)
    match ← equations E kind gen (es.map xform) (les.map xform) (lts.map xform) with
    | .model m =>
      let value (y : term) : M Rat := do
        let g ← gen y
        pure (Lib.tryapplyd m y g)
      let ev ← eval E value (Lib.undefine x e)
      return .model (Lib.update x (- ev / c) m)
    | r => return r

/-- The relation at the head of a constraint (`fst(dest_const(rator(rator
    (concl th))))`, which OCaml would fail on a constraint of another shape;
    smt_linear is only given p = &0, p >= &0 and p > &0). -/
def relName (th : thm) : String :=
  match concl th with
  | .Comb (.Comb (.Const r _) _) _ => r
  | _ => ""

/-- lib.ml's `graph` for a function over constraint numbers: the keys are
    distinct, so sorting the bindings by key is `setify`. -/
def graphInt (f : Func Int Rat) : List (Int × Rat) :=
  (Lib.foldl (fun a x y => (x, y) :: a) [] f).mergeSort (fun a b => a.1 <= b.1)

/-- `refutation ths cert` (calc_rat.ml 954-981). -/
def refutation [HolBase] (E : SmtLinearEnv) (ths : Array thm) (cert : Func Int Rat) : M thm := do
  let d := Lib.foldl (fun a _ c => lcm_num a (Rat.ofInt (denominator c))) (1 : Rat) cert
  let thAt (i : Int) : M thm :=
    match ths[i.toNat]? with
    | some th => pure th
    | none => throw "index out of bounds"
  let add (strict : Bool) (ic : Int × Rat) (acc : thm) : M thm := do
    let (i, c) := ic
    let th ← thAt i
    let k := c * d
    let (pth, inst) ← match concl th with
      | .Comb (.Comb (.Const "=" _) _) _ => do
        pure (E.pth_eq, (← liftExcept (E.term_of_rat k), E.c_tm))
      | .Comb (.Comb (.Const "real_ge" _) _) _ => do
        pure (E.pth_ge, (← liftExcept (E.mk_numeral k), E.n_tm))
      | _ =>
        if strict then do pure (E.pth_strict, (← liftExcept (E.mk_numeral (k - 1)), E.n_tm))
        else do pure (E.pth_gt, (← liftExcept (E.mk_numeral k), E.n_tm))
    let l1 ← liftExcept (lhand (concl th))
    let l2 ← liftExcept (lhand (concl acc))
    MP (← MP (← INST [(l1, E.x_tm), (l2, E.y_tm), inst] pth) th) acc
  let gr := graphInt cert
  let isGt (ic : Int × Rat) : Bool :=
    match ths[ic.1.toNat]? with
    | some th => relName th == "real_gt"
    | none => false
  let (lts, rest) := Lib.partition isGt gr
  let th ← match lts with
    | [] => rest.foldrM (fun ic acc => add false ic acc) E.pth_0
    | l :: ls => do add true l (← (ls ++ rest).foldrM (fun ic acc => add false ic acc) E.pth_0)
  CONV_RULE (LAND_CONV E.SMT_POLY_CONV THENC E.REAL_RAT_REDUCE_CONV) th

/-- `smt_linear kind ths` (calc_rat.ml 982-1021): a refutation of the
    constraints, or none and the function evaluating a polynomial in the
    model found. -/
def smt_linear [HolBase] (E : SmtLinearEnv) (kind : term → Int) (ths : List thm) :
    M (Option thm × (term → M Rat)) := do
  let is_alien (tm : term) : Bool :=
    match tm with
    | .Comb (.Const "real_of_num" _) n => !(HolMath.Nums.is_numeral n)
    | _ => false
  let (eq, ineq) := Lib.partition (fun th => is_eq (concl th)) ths
  let (le, lt) := Lib.partition (fun th => relName th == "real_ge") ineq
  let pols (l : List thm) : M (List (Func term Rat)) :=
    l.mapM (fun th => do liftExcept (lin_of_hol E (← liftExcept (lhand (concl th)))))
  let eq_pols ← pols eq
  let le_pols ← pols le
  let lt_pols ← pols lt
  let aliens := (Lib.itlist (fun e acc => Lib.union (Lib.dom e) acc)
                   (eq_pols ++ le_pols ++ lt_pols) []).filter is_alien
  let le' := le ++ (← aliens.mapM (fun a => do INST [(← liftExcept (rand a), E.n_tm)] E.pth))
  let le_pols' := le_pols ++ aliens.map (fun v => Lib.pointFun v (1 : Rat))
  let number (k : Nat) (l : List (Func term Rat)) : List Cons :=
    l.zipIdx.map (fun (p, i) => (p, Thunk.mk fun _ => Lib.pointFun (Int.ofNat (k + i)) (1 : Rat)))
  let table ← IO.mkRef ({} : Std.HashMap term Rat)
  let gen (x : term) : IO Rat := do
    let t ← table.get
    match t[x]? with
    | some v => pure v
    | none =>
      let v : Rat := Rat.ofInt (10007 + 9973 * Int.ofNat t.size)
      table.set (t.insert x v)
      pure v
  match ← equations E kind gen (number 0 eq_pols) (number eq.length le_pols')
            (number (eq.length + le'.length) lt_pols) with
  | .refuted cert =>
    return (some (← refutation E (eq ++ le' ++ lt).toArray cert.get), fun _ => pure 0)
  | .model m =>
    return (none, fun p => do
      let e ← liftExcept (lin_of_hol E p)
      eval E (fun x => do let g ← gen x; pure (Lib.tryapplyd m x g)) e)

/- ------------------------------------------------------------------------- -/
/- SMT_ARITH (calc_rat.ml 1023-1324).                                        -/
/- ------------------------------------------------------------------------- -/

/-- The five lists of constant names: relations, binary operations other
    than multiplication, multiplications, powers, unary operations. -/
abbrev ArithSyntax := List String × List String × List String × List String × List String
/-- A theorem |- x = y \/ x < y \/ y < x, the zero, and for a discrete type
    |- x <= k \/ k < x with the function making the constant for k. -/
abbrev ArithCases := thm × term × Option (thm × (Rat → Except String term))
/-- A type: its name, the conversion of its literals to the reals, its cases. -/
abbrev ArithType := String × (ioconv × ArithCases)
/-- A function given by cases: its name, bounds, cases and kind (1 or 2). -/
abbrev ArithSpecial := String × (thm × thm × Int)

/-- What SMT_ARITH binds from its arguments (calc_rat.ml 1063-1066). -/
structure ArithCtx where
  relations : List String
  binops : List String
  muls : List String
  pows : List String
  unops : List String
  tynames : List String
  types : List ArithType
  special : List ArithSpecial

namespace ArithCtx

/-- `is_arith_type`. -/
def is_arith_type (X : ArithCtx) (ty : hol_type) : Bool :=
  match ty with
  | .Tyapp s [] => Lib.mem s X.tynames
  | _ => false

/-- `dest_arith`: negated?, relation, the two sides, type name. -/
def dest_arith (X : ArithCtx) (tm : term) :
    Except String (Bool × String × term × term × String) := do
  let (neg, atm) ← if is_neg tm then do pure (true, ← rand tm) else pure (false, tm)
  match atm with
  | .Comb (.Comb (.Const r (.Tyapp "fun" [.Tyapp ty [], _])) s) t =>
    if Lib.mem r X.relations && Lib.mem ty X.tynames then pure (neg, r, s, t, ty)
    else failwith "dest_arith"
  | _ => failwith "dest_arith"

/-- `is_special`. -/
def is_special (X : ArithCtx) (tm : term) : Bool :=
  match (strip_comb tm).1 with
  | .Const c _ => can (fun c => Lib.assoc c X.special) c
  | _ => false

/-- `kind` (calc_rat.ml 1095-1103). -/
def kind (X : ArithCtx) (tm : term) : Int :=
  let tm' := match tm with
    | .Comb (.Const op _) t => if Lib.mem op X.unops then t else tm
    | _ => tm
  match (strip_comb tm').1 with
  | .Const c _ =>
    match Lib.assoc c X.special with
    | .ok (_, _, k) => k
    | .error _ => 0
  | _ => 0

end ArithCtx

/-- `aliens ins tm acc` (calc_rat.ml 1077-1090), with the accumulator of the
    function `ins` threaded through. -/
partial def aliens {σ : Type} (X : ArithCtx) (ins : term → σ → σ) (tm : term) (acc : σ) : σ :=
  let dflt (_ : Unit) : σ :=
    ins tm (if X.is_special tm then Lib.itlist (aliens X ins) (strip_comb tm).2 acc else acc)
  match tm with
  | .Comb (.Comb (.Const op _) l) r =>
    if Lib.mem op X.binops then
      let acc' := aliens X ins l (aliens X ins r acc)
      if Lib.mem op X.muls && !(aliens X Lib.insert l ([] : List term)).isEmpty &&
         !(aliens X Lib.insert r ([] : List term)).isEmpty
      then ins tm acc' else acc'
    else if Lib.mem op X.pows && HolMath.Nums.is_numeral r then aliens X ins l acc
    else if op == "DECIMAL" then acc
    else dflt ()
  | .Comb (.Const op _) x =>
    if Lib.mem op X.unops then (if op == "NUMERAL" then acc else aliens X ins x acc)
    else dflt ()
  | _ => dflt ()

/-- `atoms tm acc`: the atoms of a polynomial over the reals. -/
partial def atoms (tm : term) (acc : List term) : List term :=
  if HolMath.CalcInt.is_ratconst tm then acc else
  match tm with
  | .Comb (.Comb (.Const c _) l) r =>
    if c == "real_add" || c == "real_mul" || c == "real_sub" || c == "real_div" then
      atoms l (atoms r acc)
    else if c == "real_pow" then atoms l acc
    else Lib.insert tm acc
  | .Comb (.Const "real_neg" _) l => atoms l acc
  | _ => Lib.insert tm acc

/-- apps's `pairs`. -/
partial def appPairs (X : ArithCtx) (tm : term) (acc : List (term × term)) : List (term × term) :=
  match tm with
  | .Comb f x =>
    let acc' := appPairs X f acc
    if X.is_arith_type (type_of x) then Lib.insert (f, x) acc' else acc'
  | _ => acc

mutual
/-- `apps tm acc` (calc_rat.ml 1134-1155): the pairs (f,x) such that f is
    applied to x somewhere in tm, where x is of an arithmetic type and the
    function at the head is not arithmetic. -/
partial def apps (X : ArithCtx) (tm : term) (acc : List (term × term)) : List (term × term) :=
  match tm with
  | .Comb _ _ =>
    if HolMath.Nums.is_numeral tm then acc else
    let free := match (strip_comb tm).1 with
      | .Const c _ => !(Lib.mem c X.binops || Lib.mem c X.unops || Lib.mem c X.relations)
      | .Var _ _ => true
      | _ => false
    if free then appPairs X tm (appsInside X tm acc) else appsInside X tm acc
  | _ => acc

/-- apps's `inside`. -/
partial def appsInside (X : ArithCtx) (tm : term) (acc : List (term × term)) : List (term × term) :=
  match tm with
  | .Comb f x => appsInside X f (apps X x acc)
  | _ => acc
end

/-- `mk_eq(l,r)`. -/
def mkEq (l r : term) : Except String term :=
  if type_of l == type_of r then .ok (safe_mk_eq l r) else failwith "mk_eq"

/-- `binary conv tm` (calc_rat.ml 1157-1165): the second argument first; it
    fails if it would change nothing. -/
def binary [HolBase] (conv : term → M thm) (tm : term) : M thm := do
  let (fl, r) ← liftExcept (dest_comb tm)
  let left (_ : Unit) : M thm := do
    let th ← conv (← liftExcept (rand fl))
    AP_TERM (← liftExcept (rator fl)) th
  match ← tryFail (do pure (some (← conv r))) (fun _ => pure none) with
  | some th => tryFail (do MK_COMB (← left (), th)) (fun _ => AP_TERM fl th)
  | none => do AP_THM (← left ()) r

/-- `reduce tm` (calc_rat.ml 1180-1193): one term for the aliens of each
    congruence class, the first met unless a constant is known. -/
partial def reduce [HolBase] (X : ArithCtx) (rep : term → IO term)
    (firsts : IO.Ref (Std.HashMap term term)) (tm : term) : M thm := do
  let dflt (_ : Unit) : M thm := do
    let r ← rep tm
    let a ← match (← firsts.get)[r]? with
      | some a => pure a
      | none => do firsts.modify (·.insert r tm); pure tm
    if a == tm then throw "" else ASSUME (← liftExcept (mkEq tm a))
  let case1 := match tm with
    | .Comb (.Comb (.Const op _) _) r =>
      Lib.mem op X.binops || Lib.mem op X.relations || Lib.mem op X.pows && HolMath.Nums.is_numeral r
    | _ => false
  if case1 then return ← binary (reduce X rep firsts) tm
  match tm with
  | .Comb (.Const op ty) x =>
    if op == "~" || Lib.mem op X.unops && op != "NUMERAL" then
      return ← AP_TERM (.Const op ty) (← reduce X rep firsts x)
    if op == "NUMERAL" then throw ""
    dflt ()
  | .Comb (.Comb (.Const "DECIMAL" _) _) _ => throw ""
  | _ => dflt ()

mutual
/-- `replace path tm` (calc_rat.ml 1236-1243). -/
partial def replace [HolBase] (X : ArithCtx) (rep : term → IO term) (sums : Std.HashMap term term)
    (path : List term) (tm : term) : M thm := do
  let c ← rep tm
  match sums[c]? with
  | some r =>
    if r != tm && !(Lib.mem c path) then
      let th ← ASSUME (← liftExcept (mkEq tm r))
      tryFail (do TRANS th (← descend X rep sums (c :: path) r)) (fun _ => pure th)
    else descend X rep sums path tm
  | none => descend X rep sums path tm

/-- `descend path tm` (calc_rat.ml 1244-1249). -/
partial def descend [HolBase] (X : ArithCtx) (rep : term → IO term) (sums : Std.HashMap term term)
    (path : List term) (tm : term) : M thm := do
  match tm with
  | .Comb (.Comb (.Const op _) _) _ =>
    if Lib.mem op X.binops then binary (replace X rep sums path) tm else throw ""
  | .Comb (.Const op ty) x =>
    if Lib.mem op X.unops && op != "NUMERAL" then
      AP_TERM (.Const op ty) (← replace X rep sums path x)
    else throw ""
  | _ => throw ""
end

/-- `memo f` (calc_rat.ml 1108-1114): results kept for later calls, the
    table emptied when it has more than 20000 entries. -/
def memoM {α : Type} (tbl : IO.Ref (Std.HashMap term α)) (f : term → M α) (tm : term) : M α := do
  match (← tbl.get)[tm]? with
  | some y => pure y
  | none =>
    let y ← f tm
    if (← tbl.get).size > 20000 then tbl.set {}
    tbl.modify (·.insert tm y)
    pure y

/-- `forall p l` for an effectful predicate (left to right, stopping at the
    first false). -/
def forallM {α : Type} (p : α → M Bool) : List α → M Bool
  | [] => pure true
  | h :: t => do if ← p h then forallM p t else pure false

/-- The values SMT_ARITH needs from calc_rat.ml: smt_linear's, and the
    final REAL_ARITH for its theorem pth_real. -/
structure SmtArithEnv where
  lin : SmtLinearEnv
  REAL_ARITH : term → IO (Except String thm)

/-- Set by SessionMath.CalcRat when calc_rat.ml's SMT part is loaded. -/
initialize smtArithEnv : IO.Ref (Option SmtArithEnv) ← IO.mkRef none

/-- The environment, or a failure if calc_rat.ml's SMT part is not loaded. -/
def getSmtArithEnv : M SmtArithEnv := do
  match ← smtArithEnv.get with
  | some e => pure e
  | none => throw "SMT_ARITH: calc_rat.ml not loaded"

/-- `SMT_ARITH (rels,bins,muls,pows,unops) types pushes special`
    (calc_rat.ml 1054-1324): the theory solver for linear arithmetic. -/
def SMT_ARITH [HolBase] (Env : SmtArithEnv) (syn : ArithSyntax) (types : List ArithType)
    (pushes : List thm) (special : List ArithSpecial) : M HolCore.Smt.SmtSolver := do
  let pth_real ← prove
   r"(x < y <=> y - x > &0) /\ (x <= y <=> y - x >= &0) /\
     (x > y <=> x - y > &0) /\ (x >= y <=> x - y >= &0) /\
     (x:real = y <=> x - y = &0) /\
     (~(x < y) <=> x - y >= &0) /\ (~(x <= y) <=> x - y > &0) /\
     (~(x > y) <=> y - x >= &0) /\ (~(x >= y) <=> y - x > &0)"
    (CONV_TAC (fun t => Env.REAL_ARITH t))
  let (rels, bins, muls, pows, unops) := syn
  let X : ArithCtx :=
    { relations := "=" :: rels, binops := bins ++ muls, muls, pows, unops,
      tynames := types.map (·.1), types, special }
  let E := Env.lin
  let kind := X.kind
  let rw2 ← GEN_REWRITE_CONV_NET TOP_DEPTH_CONV pushes
  let rw1 ← GEN_REWRITE_CONV_NET I [pth_real]
  let real_conv := rw1 THENC rw2 THENC LAND_CONV E.SMT_POLY_CONV
  -- From A |- lit to A |- p = &0, p >= &0 or p > &0
  let norm_rule (th : thm) : M thm := do
    let tm := concl th
    let (neg, r, _, _, ty) ← liftExcept (X.dest_arith tm)
    if neg && r == "=" then throw "norm"
    let (conv, _) ← liftExcept (Lib.assoc ty types)
    EQ_MP (← ExceptT.mk ((conv THENC real_conv) tm)) th
  let normTbl ← IO.mkRef ({} : Std.HashMap term thm)
  let norm := memoM normTbl (fun tm => do norm_rule (← ASSUME tm))
  -- The bounds for a term built by one of the special functions, and the
  -- theorem giving its possible values
  let sbTbl ← IO.mkRef ({} : Std.HashMap term (List thm))
  let special_bounds := memoM sbTbl (fun tm => do
    let (c, _) ← liftExcept (dest_const (strip_comb tm).1)
    let (bth, _, _) ← liftExcept (Lib.assoc c special)
    (CONJUNCTS bth).mapM (fun th => PART_MATCH rand th tm))
  let special_cases (tm : term) : M thm := do
    let (c, _) ← liftExcept (dest_const (strip_comb tm).1)
    let (_, cth, _) ← liftExcept (Lib.assoc c special)
    PART_MATCH (fun t => do lhand (← lhand t)) cth tm
  let appsTbl ← IO.mkRef ({} : Std.HashMap term (List (term × term)))
  let appsM := memoM appsTbl (fun tm => pure (apps X tm []))
  return fun rep lits => do
    let arith := Lib.mapfilter (fun l => do pure (l, ← X.dest_arith l)) lits
    let (pos, neqs) := Lib.partition (fun (_, (neg, r, _, _, _)) => !(neg && r == "=")) arith
    -- The equalities found by congruence closure are applied by putting
    -- one term for all the aliens of each class
    let firsts ← IO.mkRef ({} : Std.HashMap term term)
    let sums ← IO.mkRef ({} : Std.HashMap term term)
    for (_, (_, r, s, t, _)) in pos do
      if r == "=" then
        for u in [s, t] do
          let al := aliens X Lib.insert u ([] : List term)
          if al.isEmpty then
            let ru ← rep u
            firsts.modify (·.insert ru u)
          else if al != [u] then
            let ru ← rep u
            sums.modify (·.insert ru u)
    let normal (th : thm) : M thm := do
      let th' ← tryFail (do EQ_MP (← reduce X rep firsts (concl th)) th) (fun _ => pure th)
      PROVE_HYP th' (← norm (concl th'))
    let poly (tm : term) : M term := do
      let t ← tryFail (do liftExcept (rand (concl (← reduce X rep firsts tm)))) (fun _ => pure tm)
      liftExcept (lhand (concl (← norm t)))
    let valof (value : term → M Rat) (tm : term) : M Rat := do
      let tyn := (← liftExcept (dest_type (type_of tm))).1
      let (_, (_, zero, _)) ← liftExcept (Lib.assoc tyn types)
      value (← poly (← liftExcept (mkEq tm zero)))
    -- Terms whose equality matters: the sides of false equations, and the
    -- arguments of functions in the same congruence class
    let neqpairs := neqs.map (fun (_, (_, _, s, t, _)) => (s, t))
    let seenA ← IO.mkRef ({} : Std.HashSet (term × term))
    let args ← lits.foldrM (fun lit acc => do
        let ap ← appsM lit
        ap.foldrM (fun (f, x) acc => do
          let rx ← rep x
          let rf ← rep f
          if (← seenA.get).contains (rf, rx) then pure acc
          else
            seenA.modify (·.insert (rf, rx))
            pure ((rf, x) :: acc)) acc) []
    let insS (tm : term) (st : Std.HashSet term × List term) : Std.HashSet term × List term :=
      if st.1.contains tm then st else (st.1.insert tm, tm :: st.2)
    let st0 := Lib.itlist (fun (a : term × term) st => aliens X insS a.2 st) args ({}, [])
    let st1 := Lib.itlist (fun (p : term × term) st => aliens X insS p.1 (aliens X insS p.2 st))
      (pos.map (fun (_, (_, _, s, t, _)) => (s, t)) ++ neqpairs) st0
    let als := st1.2
    -- A product is equal to the same thing with each term in it that is
    -- equated with a sum or product replaced by that
    let sumsM ← sums.get
    let products ← if sumsM.size == 0 then pure [] else
      mapfilterM (fun a => do normal (← descend X rep sumsM [] a)) als
    -- The special functions with their bounds
    let specials ← (als.filter X.is_special).mapM (fun tm => do
      let bs ← special_bounds tm
      pure (tm, ← bs.mapM normal))
    let csPos ← pos.mapM (fun (l, _) => do normal (← ASSUME l))
    let cs := csPos ++ products ++ Lib.flat (specials.map (·.2))
    -- Those of the special functions that have the wrong value in a model
    let wrong (sps : List (term × List thm)) (value : term → M Rat) : M (List thm) :=
      mapfilterM (fun (sp : term × List thm) => do
        let th ← special_cases sp.1
        if ← forallM (fun eq => do pure ((← value (← poly eq)) != 0)) (disjuncts (concl th))
        then pure th else throw "") sps
    let (r0, value) ← smt_linear E kind cs
    if let some th := r0 then return [th]
    let ths ← wrong specials value
    if !ths.isEmpty then return ths
    -- The constraints p >= &0 with p zero in the model, in groups with no
    -- atoms in common (OCaml's lazy value)
    let groupsRef ← IO.mkRef (none : Option (List (List term × List thm)))
    let groups : M (List (List term × List thm)) := do
      match ← groupsRef.get with
      | some g => pure g
      | none =>
        let zs ← filterM (fun th => do pure ((← value (← liftExcept (lhand (concl th)))) == 0)) cs
        let g ← zs.foldrM (fun th gs => do
          let a := atoms (← liftExcept (lhand (concl th))) []
          let (yes, no) := Lib.partition (fun (b : List term × List thm) => !(Lib.intersect a b.1).isEmpty) gs
          pure ((Lib.itlist (fun (y : List term × List thm) acc => Lib.union y.1 acc) yes a,
                 th :: Lib.flat (yes.map (·.2))) :: no)) []
        groupsRef.set (some g)
        pure g
    let connected (th : thm) : M (List thm) := do
      let a := atoms (← liftExcept (lhand (concl th))) []
      if a.isEmpty then return [th]
      let gs ← groups
      return th :: Lib.flat (Lib.mapfilter (fun (b : List term × List thm) =>
        if !(Lib.intersect a b.1).isEmpty then pure b.2 else Lib.fail) gs)
    -- Pairs of such arguments with the same value in the model, not yet
    -- known to be different
    let tbl ← IO.mkRef ({} : Std.HashMap (term × Int × Nat) (List term))
    let ap ← args.foldrM (fun (rf, x) acc => do
      let v ← valof value x
      let key := (rf, v.num, v.den)
      let xs := (← tbl.get).getD key []
      tbl.modify (·.insert key (x :: xs))
      xs.foldrM (fun x' acc => do
        let n1 ← liftExcept (do mk_neg (← mkEq x x'))
        let known ← if Lib.mem n1 lits then pure true else do
          let n2 ← liftExcept (do mk_neg (← mkEq x' x))
          pure (Lib.mem n2 lits)
        if known then pure acc
        else pure ((if compare x x' == .lt then (x, x') else (x', x)) :: acc)) acc) []
    let argpairs := Lib.setify ap
    -- For each such pair that the model makes equal consider s < t and
    -- t < s, and return a trichotomy with whatever was ruled out
    let ths ← (neqpairs ++ argpairs).foldrM (fun (s, t) acc => do
      let tyn := (← liftExcept (dest_type (type_of s))).1
      let (_, (tri, _, branch)) ← liftExcept (Lib.assoc tyn types)
      let dense := branch.isNone
      let vt ← valof value t
      let vs ← valof value s
      let d := vs - vt
      if d != 0 && (dense || is_integer_num d || !(Lib.mem (s, t) neqpairs)) then return acc
      let (x, y) ← liftExcept (dest_eq (← liftExcept (lhand (concl tri))))
      let th ← INST [(s, x), (t, y)] tri
      let (lt1, lt2) ← liftExcept (dest_disj (← liftExcept (rand (concl th))))
      if Lib.mem lt1 lits || Lib.mem lt2 lits then return acc
      if d != 0 then return th :: acc
      let rule (lt : term) : M (List thm × List thm) := do
        let cths ← connected (← normal (← ASSUME lt))
        match ← smt_linear E kind cths with
        | (some th, _) => return ([← NOT_INTRO (← DISCH lt th)], [])
        | (none, value') =>
          -- Only the special functions constrained here matter
          return ([], ← wrong (specials.filter (fun sp => !(Lib.intersect sp.2 cths).isEmpty)) value')
      let (ths1, ws1) ← rule lt1
      let (ths2, ws2) ← rule lt2
      let ths := ths1 ++ ths2
      if !ws1.isEmpty || !ws2.isEmpty then return ws1 ++ ws2 ++ acc
      if dense && ths.length < 2 then return acc
      return th :: ths ++ acc) []
    if !ths.isEmpty || (← HolCore.Smt.smt_branches.get) >= (← HolCore.Smt.smt_max_branches.get) then
      return ths
    -- Branch and bound on a term of type num or int with a value that is
    -- not an integer
    let branch (a : term) : Except String (thm × (Rat → Except String term)) := do
      let tyn := (← dest_type (type_of a)).1
      match ← Lib.assoc tyn types with
      | (_, (_, _, some b)) => pure b
      | _ => Lib.fail
    let fracs ← mapfilterM (fun a => do
      let _ ← liftExcept (branch a)
      let v ← valof value a
      if is_integer_num v then throw "" else pure (a, v)) als
    let fracs := Lib.sort (fun (p : term × Rat) (q : term × Rat) => abs_num p.2 < abs_num q.2)
      (fracs.filter (fun (p : term × Rat) => !(fracs.any (fun (b : term × Rat) => b.1 != p.1 && free_in b.1 p.1))))
    tryFail (do
        if fracs.isEmpty then throw ""
        let nb ← HolCore.Smt.smt_branches.get
        let (a, v) ← match fracs[(nb % Int.ofNat fracs.length).toNat]? with
          | some p => pure p
          | none => throw "el"
        let (th, mk) ← liftExcept (branch a)
        let le ← liftExcept (lhand (concl th))
        HolCore.Smt.smt_branches.modify (· + 1)
        let k ← liftExcept (mk (floorQ v))
        let kv ← liftExcept (rand le)
        let av ← liftExcept (lhand le)
        return [← INST [(a, av), (k, kv)] th])
      (fun _ => pure [])

/- ------------------------------------------------------------------------- -/
/- extend_smt_arith (calc_rat.ml 1326-1372).                                 -/
/- ------------------------------------------------------------------------- -/

/-- extend_smt_arith's `syntax`. -/
initialize smtArithSyntax : IO.Ref ArithSyntax ← IO.mkRef ([], [], [], [], [])
/-- extend_smt_arith's `types`. -/
initialize smtArithTypes : IO.Ref (List ArithType) ← IO.mkRef []
/-- extend_smt_arith's `pushes`. -/
initialize smtArithPushes : IO.Ref (List thm) ← IO.mkRef []
/-- extend_smt_arith's `specials`. -/
initialize smtArithSpecials : IO.Ref (List ArithSpecial) ← IO.mkRef []

/-- `extend_smt_arith name (rels,bins,muls,pows,unops) (conv,push) cases
    special` (calc_rat.ml 1355-1369): add a type to those the arithmetic
    solver deals with, and put the rebuilt solver last in smt_theories. -/
def extend_smt_arith [HolBase] (name : String) (syn : ArithSyntax)
    (convPush : ioconv × List thm) (cases : ArithCases) (special : List ArithSpecial) :
    M Unit := do
  let Env ← getSmtArithEnv
  let (rels, bins, muls, pows, unops) := syn
  let (rels0, bins0, muls0, pows0, unops0) ← smtArithSyntax.get
  smtArithSyntax.set (rels0 ++ rels, bins0 ++ bins, muls0 ++ muls, pows0 ++ pows, unops0 ++ unops)
  smtArithTypes.modify (· ++ [(name, (convPush.1, cases))])
  smtArithPushes.modify (· ++ convPush.2)
  smtArithSpecials.modify (· ++ special)
  HolCore.Smt.smt_interpreted.modify (fun l => rels ++ bins ++ muls ++ pows ++ unops ++ l)
  -- `SMT_ARITH (!syntax) (!types) (!pushes) (!specials)`
  let sp ← smtArithSpecials.get
  let pu ← smtArithPushes.get
  let ty ← smtArithTypes.get
  let sy ← smtArithSyntax.get
  let solver ← SMT_ARITH Env sy ty pu sp
  HolCore.Smt.smt_theories.modify
    (fun l => l.filter (fun (s, _) => s != "arith") ++ [("arith", solver)])

/- ------------------------------------------------------------------------- -/
/- The reals (calc_rat.ml 1374-1391).                                        -/
/- ------------------------------------------------------------------------- -/

/-- `extend_smt_arith "real" ...` (calc_rat.ml 1379-1391).  The arguments
    are evaluated right to left: the special functions (the last first, the
    cases before the bounds), then the cases (the zero before the
    trichotomy). -/
@[nospecialize]
def setupSmtArithReal [HolBase] (DECIMAL : thm) (REAL_ARITH : term → IO (Except String thm)) :
    M Unit := do
  let RA (s : String) : M thm := do ExceptT.mk (REAL_ARITH (← q s))
  let mn2 ← RA r"min x y:real = x \/ min x y = y"
  let mn1 ← RA r"x:real >= min x y /\ y >= min x y"
  let mx2 ← RA r"max x y:real = x \/ max x y = y"
  let mx1 ← RA r"x:real <= max x y /\ y <= max x y"
  let ab2 ← RA r"abs x:real = x \/ abs x = --x"
  let ab1 ← RA r"x:real <= abs x /\ --x <= abs x"
  let zero ← q r"&0:real"
  let tri ← RA r"x:real = y \/ x < y \/ y < x"
  extend_smt_arith "real"
   (["real_lt", "real_le", "real_gt", "real_ge"],
    ["real_add", "real_sub", "real_div"], ["real_mul"], ["real_pow"],
    ["real_neg", "real_of_num"])
   (ALL_CONV, [DECIMAL])
   (tri, zero, none)
   [("real_abs", (ab1, ab2, 1)), ("real_max", (mx1, mx2, 1)), ("real_min", (mn1, mn2, 2))]

/- ------------------------------------------------------------------------- -/
/- The natural numbers (calc_rat.ml 1393-1440).                              -/
/- ------------------------------------------------------------------------- -/

/-- `suc_conv` (calc_rat.ml 1416-1421): SUC x written x + 1. -/
partial def sucConv (add1 : ioconv) : ioconv := fun tm =>
  match tm with
  | .Comb (.Const "SUC" _) _ => (RAND_CONV (sucConv add1) THENC add1) tm
  | .Comb (.Comb (.Const op _) _) _ =>
    if op == "+" || op == "*" then BINOP_CONV (sucConv add1) tm else pure (.ok (REFL tm))
  | _ => pure (.ok (REFL tm))

/-- calc_rat.ml 1401-1436: pth, pth_mul, suc_conv, conv and
    `extend_smt_arith "num" ...`; then `smt_commutative` (1438) and the final
    `extend_smt_lemmas` (1445-1450).  The arguments of extend_smt_arith are
    evaluated right to left; so is the list given to extend_smt_lemmas (the
    second `prove` runs first). -/
@[nospecialize]
def setupSmtArithNum [HolBase]
    (REAL_OF_NUM_ADD REAL_OF_NUM_LE REAL_OF_NUM_EQ REAL_OF_NUM_MUL REAL_OF_NUM_SUC : thm)
    (ADD1 LE_SUC_LT GT GE NOT_LT NOT_LE LT_CASES LET_CASES MAX MIN LE_CASES LE_REFL : thm)
    (SUB_ADD SUB_EQ_0 PRE NOT_SUC DIVISION DIV_ZERO MOD_ZERO EVEN_MOD ODD_MOD : thm)
    (NUM_NORMALIZE_CONV : ioconv) (mk_numeral : Rat → Except String term)
    (MESON_TAC : List thm → tactic) (INDUCT_TAC : tactic) : M Unit := do
  let pth ← prove
   r"(m < n <=> real_of_num m + &1 <= real_of_num n) /\
     (m <= n <=> real_of_num m <= real_of_num n) /\
     (m > n <=> real_of_num n + &1 <= real_of_num m) /\
     (m >= n <=> real_of_num n <= real_of_num m) /\
     (m = n <=> real_of_num m = real_of_num n) /\
     (~(m < n) <=> real_of_num n <= real_of_num m) /\
     (~(m <= n) <=> real_of_num n + &1 <= real_of_num m) /\
     (~(m > n) <=> real_of_num m <= real_of_num n) /\
     (~(m >= n) <=> real_of_num m + &1 <= real_of_num n)"
    (REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_EQ] THEN
     REWRITE_TAC [← GSYM ADD1, LE_SUC_LT, GT, GE, NOT_LT, NOT_LE])
  let pth_mul ← prove
   r"real_of_num(NUMERAL k * n) = real_of_num(NUMERAL k) * real_of_num n /\
     real_of_num(n * NUMERAL k) = real_of_num n * real_of_num(NUMERAL k)"
    (REWRITE_TAC [REAL_OF_NUM_MUL])
  -- `GEN_REWRITE_CONV I [ADD1]` and `GEN_REWRITE_CONV I [pth]`, with their
  -- nets built once (OCaml builds them at each application)
  let add1 ← GEN_REWRITE_CONV_NET I [ADD1]
  let pthConv ← GEN_REWRITE_CONV_NET I [pth]
  let conv : ioconv := fun tm =>
    (((if is_neg tm then RAND_CONV else I)
        (BINOP_CONV (sucConv add1 THENC NUM_NORMALIZE_CONV))) THENC pthConv) tm
  let min2 ← prove r"MIN x y = x \/ MIN x y = y" (REWRITE_TAC [MIN] THEN MESON_TAC [])
  let min1 ← prove r"x >= MIN x y /\ y >= MIN x y"
    (REWRITE_TAC [MIN, GE] THEN MESON_TAC [LE_CASES, LE_REFL])
  let max2 ← prove r"MAX x y = x \/ MAX x y = y" (REWRITE_TAC [MAX] THEN MESON_TAC [])
  let max1 ← prove r"x <= MAX x y /\ y <= MAX x y"
    (REWRITE_TAC [MAX] THEN MESON_TAC [LE_CASES, LE_REFL])
  let br ← prove r"x:num <= k \/ k < x" (REWRITE_TAC [LET_CASES])
  let zero ← q r"0"
  let tri ← prove r"x:num = y \/ x < y \/ y < x" (MESON_TAC [LT_CASES])
  let gsuc ← GSYM REAL_OF_NUM_SUC
  let gadd ← GSYM REAL_OF_NUM_ADD
  extend_smt_arith "num"
   (["<", "<=", ">", ">="], ["+"], ["*"], [], ["SUC", "NUMERAL"])
   (conv, [gadd, gsuc, pth_mul])
   (tri, zero, some (br, mk_numeral))
   [("MAX", (max1, max2, 1)), ("MIN", (min1, min2, 2))]
  HolCore.Smt.smt_commutative.modify (fun l => ["real_add", "real_mul", "+", "*"] ++ l)
  -- Lemmas for the SMT rule to instantiate by matching, about the
  -- operations on natural numbers that the solver sees as atomic
  let l2 ← prove r"!n. (n = 0 ==> PRE n = 0) /\ (~(n = 0) ==> PRE n + 1 = n)"
    (INDUCT_TAC THEN REWRITE_TAC [PRE, NOT_SUC, ADD1])
  let l1 ← prove r"!m n:num. (n <= m ==> (m - n) + n = m) /\ (m <= n ==> m - n = 0)"
    (REWRITE_TAC [SUB_ADD, SUB_EQ_0])
  HolCore.Smt.extend_smt_lemmas HolBase.B
    [l1, l2, DIVISION, DIV_ZERO, MOD_ZERO, EVEN_MOD, ODD_MOD]

end HolMath.CalcRatSmt

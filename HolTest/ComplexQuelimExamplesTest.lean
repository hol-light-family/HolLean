/- File: HolTest/ComplexQuelimExamplesTest.lean
Runtime test suite: Complex/quelim_examples.ml (examples of full complex
quantifier elimination, FULL_COMPLEX_QUELIM_CONV of HolComplex/Quelim.lean,
wired by SessionComplex/Quelim.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(fefc2bf: Complex/make.ml's prerequisites Library/analysis.ml, transc.ml,
floor.ml and Complex/complexnumbers.ml .. complex_real.ml, then each phrase
of Complex/quelim_examples.ml followed by `string_of_thm` of its result,
newlines joined).  Each live phrase of the file, in file order, is one
`#eval` making the same `prove` call with the same tactic; the phrases the
file keeps inside comments are not run (in HOL Light either).  `time` is kept
as the OCaml has it; it prints nothing here (CommonTest turns off
`report_timing`), and only the theorems are compared.  The module imports
SessionComplex.ComplexReal, so the examples run after the whole of
Complex/make.ml's library, as in HOL Light. -/

import HolTest.CommonTest
import SessionComplex.ComplexReal

open HolCore.Kernel HolLight.Syntax
open Session (CONV_TAC REWRITE_TAC ASM_REWRITE_TAC ONCE_REWRITE_TAC ASM_CASES_TAC
  REAL_OF_NUM_EQ ARITH EQ_SYM_EQ REAL_RAT_REDUCE_CONV)
open SessionComplex.ComplexNumbers (COMPLEX_MUL_RZERO COMPLEX_ADD_LID COMPLEX_ADD_RID
  COMPLEX_ENTIRE CX_INJ COMPLEX_MUL_LZERO COMPLEX_SUB_0 COMPLEX_POW_2)
open SessionComplex.CPoly (poly SIMPLE_COMPLEX_ARITH)
open SessionComplex.Quelim (FULL_COMPLEX_QUELIM_CONV)

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def check (lbl : String) (r : IO (Except String thm)) (expected : String) :
    IO Unit := do
  let got ← match ← r with
    | .ok th => pure (squash (← HolCore.Printer.string_of_thm th))
    | .error e => pure s!"FAIL {e}"
  if got == squash expected || got == expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

private unsafe def thm' (lbl : String) (r : ExceptT String IO thm) (expected : String) :
    IO Unit :=
  check lbl r.run expected

/-- A term quotation. -/
private def q (s : String) : ExceptT String IO term := ExceptT.mk (HolCore.Parser.parse_term s)
/-- OCaml's `prove (goal, tac)`. -/
private def prove : term × HolCore.Tactics.tactic → ExceptT String IO thm
  | (g, tac) => ExceptT.mk (Session.prove g tac)
/-- lib.ml's `time f x`. -/
private def time {α : Type} (f : α → ExceptT String IO thm) (x : α) : ExceptT String IO thm :=
  ExceptT.mk (HolCore.Lib.time (fun a => (f a).run) x)

namespace T

-- quelim_examples.ml 5
#eval thm' "quelim_examples.1 th" (do
  time prove
   ((← q r"!x y. (x pow 2 = Cx(&2)) /\ (y pow 2 = Cx(&3))
         ==> ((x * y) pow 2 = Cx(&6))"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall x y.        x pow 2 = Cx (&2) /\\ y pow 2 = Cx (&3) ==> (x * y) pow 2 = Cx (&6)"

-- quelim_examples.ml 10
#eval thm' "quelim_examples.2 th" (do
  time prove
   ((← q r"!x a. (a pow 2 = Cx(&2)) /\ (x pow 2 + a * x + Cx(&1) = Cx(&0))
         ==> (x pow 4 + Cx(&1) = Cx(&0))"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall x a.        a pow 2 = Cx (&2) /\\ x pow 2 + a * x + Cx (&1) = Cx (&0)        ==> x pow 4 + Cx (&1) = Cx (&0)"

-- quelim_examples.ml 15
#eval thm' "quelim_examples.3 th" (do
  time prove
   ((← q r"!a x. (a pow 2 = Cx(&2)) /\ (x pow 2 + a * x + Cx(&1) = Cx(&0))
         ==> (x pow 4 + Cx(&1) = Cx(&0))"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall a x.        a pow 2 = Cx (&2) /\\ x pow 2 + a * x + Cx (&1) = Cx (&0)        ==> x pow 4 + Cx (&1) = Cx (&0)"

-- quelim_examples.ml 20
#eval thm' "quelim_examples.4 th" (do
  time prove
   ((← q r"~(?a x y. (a pow 2 = Cx(&2)) /\
             (x pow 2 + a * x + Cx(&1) = Cx(&0)) /\
             (y * (x pow 4 + Cx(&1)) + Cx(&1) = Cx(&0)))"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- ~(exists a x y.          a pow 2 = Cx (&2) /\\          x pow 2 + a * x + Cx (&1) = Cx (&0) /\\          y * (x pow 4 + Cx (&1)) + Cx (&1) = Cx (&0))"

-- quelim_examples.ml 26
#eval thm' "quelim_examples.5 th" (do
  time prove
   ((← q r"!x. ?y. x pow 2 = y pow 3"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall x. exists y. x pow 2 = y pow 3"

-- quelim_examples.ml 30
#eval thm' "quelim_examples.6 th" (do
  time prove
   ((← q r"!x y z a b. (a + b) * (x - y + z) - (a - b) * (x + y + z) =
               Cx(&2) * (b * x + b * z - a * y)"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall x y z a b.        (a + b) * (x - y + z) - (a - b) * (x + y + z) =        Cx (&2) * (b * x + b * z - a * y)"

-- quelim_examples.ml 35
#eval thm' "quelim_examples.7 th" (do
  time prove
   ((← q r"!a b. ~(a = b) ==> ?x y. (y * x pow 2 = a) /\ (y * x pow 2 + x = b)"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall a b.        ~(a = b) ==> (exists x y. y * x pow 2 = a /\\ y * x pow 2 + x = b)"

-- quelim_examples.ml 39
#eval thm' "quelim_examples.8 th" (do
  time prove
   ((← q r"!a b c x y. (a * x pow 2 + b * x + c = Cx(&0)) /\
               (a * y pow 2 + b * y + c = Cx(&0)) /\
               ~(x = y)
               ==> (a * x * y = c) /\ (a * (x + y) + b = Cx(&0))"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall a b c x y.        a * x pow 2 + b * x + c = Cx (&0) /\\        a * y pow 2 + b * y + c = Cx (&0) /\\        ~(x = y)        ==> a * x * y = c /\\ a * (x + y) + b = Cx (&0)"

-- quelim_examples.ml 46
#eval thm' "quelim_examples.9 th" (do
  time prove
   ((← q r"~(!a b c x y. (a * x pow 2 + b * x + c = Cx(&0)) /\
                 (a * y pow 2 + b * y + c = Cx(&0))
                 ==> (a * x * y = c) /\ (a * (x + y) + b = Cx(&0)))"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- ~(forall a b c x y.          a * x pow 2 + b * x + c = Cx (&0) /\\          a * y pow 2 + b * y + c = Cx (&0)          ==> a * x * y = c /\\ a * (x + y) + b = Cx (&0))"

/- geometric example from ``Algorithms for Computer Algebra'':
   right triangle where perp. bisector of hypotenuse passes through the
   right angle is isoseles. -/

-- quelim_examples.ml 57
#eval thm' "quelim_examples.10 th" (do
  time prove
   ((← q r"!y_1 y_2 y_3 y_4.
     (y_1 = Cx(&2) * y_3) /\
     (y_2 = Cx(&2) * y_4) /\
     (y_1 * y_3 = y_2 * y_4)
     ==> (y_1 pow 2 = y_2 pow 2)"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall y_1 y_2 y_3 y_4.        y_1 = Cx (&2) * y_3 /\\ y_2 = Cx (&2) * y_4 /\\ y_1 * y_3 = y_2 * y_4        ==> y_1 pow 2 = y_2 pow 2"

/- geometric example: gradient condition for two lines to be non-parallel. -/

-- quelim_examples.ml 68
#eval thm' "quelim_examples.11 th" (do
  time prove
   ((← q r"!a1 b1 c1 a2 b2 c2.
        ~(a1 * b2 = a2 * b1)
        ==> ?x y. (a1 * x + b1 * y = c1) /\ (a2 * x + b2 * y = c2)"),
    CONV_TAC FULL_COMPLEX_QUELIM_CONV))
  "|- forall a1 b1 c1 a2 b2 c2.        ~(a1 * b2 = a2 * b1)        ==> (exists x y. a1 * x + b1 * y = c1 /\\ a2 * x + b2 * y = c2)"

/- quelim_examples.ml 74-84 ("Apparently takes too long") and 90-100 (any
   three points determine a circle, "it takes a lot of memory") are inside
   comments in the .ml file. -/

/- ------------------------------------------------------------------------- -/
/- To show we don't need to consider only closed formulas.                   -/
/- Can eliminate some, then deal with the rest manually and painfully.       -/
/- ------------------------------------------------------------------------- -/

-- quelim_examples.ml 107
#eval thm' "quelim_examples.12 th" (do
  time prove
   ((← q r"(?x y. (a * x pow 2 + b * x + c = Cx(&0)) /\
          (a * y pow 2 + b * y + c = Cx(&0)) /\
          ~(x = y)) <=>
   (a = Cx(&0)) /\ (b = Cx(&0)) /\ (c = Cx(&0)) \/
   ~(a = Cx(&0)) /\ ~(b pow 2 = Cx(&4) * a * c)"),
    CONV_TAC (HolLight.LAND_CONV FULL_COMPLEX_QUELIM_CONV) THEN
    REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_LID, COMPLEX_ADD_RID] THEN
    REWRITE_TAC [COMPLEX_ENTIRE, CX_INJ, REAL_OF_NUM_EQ, ARITH] THEN
    ASM_CASES_TAC (← q r"a = Cx(&0)") THEN
    ASM_REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO] THENL
     [ASM_CASES_TAC (← q r"b = Cx(&0)") THEN
      ASM_REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO],
      ONCE_REWRITE_TAC [← SIMPLE_COMPLEX_ARITH
       (← q r"b * b * c * Cx(--(&1)) + a * c * c * Cx(&4) =
        c * (Cx(&4) * a * c - b * b)")] THEN
      ONCE_REWRITE_TAC [← SIMPLE_COMPLEX_ARITH
       (← q r"b * b * b * Cx(--(&1)) + a * b * c * Cx (&4) =
        b * (Cx(&4) * a * c - b * b)")] THEN
      ONCE_REWRITE_TAC [← SIMPLE_COMPLEX_ARITH
       (← q r"b * b * Cx (&1) + a * c * Cx(--(&4)) =
        Cx(--(&1)) * (Cx(&4) * a * c - b * b)")] THEN
      REWRITE_TAC [COMPLEX_ENTIRE, COMPLEX_SUB_0, CX_INJ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      ASM_CASES_TAC (← q r"b = Cx(&0)") THEN ASM_REWRITE_TAC [] THEN
      ASM_CASES_TAC (← q r"c = Cx(&0)") THEN ASM_REWRITE_TAC [] THEN
      REWRITE_TAC [COMPLEX_POW_2, COMPLEX_MUL_RZERO, COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC [EQ_SYM_EQ]]))
  "|- (exists x y.         a * x pow 2 + b * x + c = Cx (&0) /\\         a * y pow 2 + b * y + c = Cx (&0) /\\         ~(x = y)) <=>    a = Cx (&0) /\\ b = Cx (&0) /\\ c = Cx (&0) \\/    ~(a = Cx (&0)) /\\ ~(b pow 2 = Cx (&4) * a * c)"

/- quelim_examples.ml 140-151 (the same directly, "barely feasible"),
   158-173 (a unique circle) and 179-185 (Kapur survey 5.1) are inside
   comments in the .ml file. -/

end T

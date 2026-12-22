/- File: HolTest/ComplexGrobnerExamplesTest.lean
Runtime test suite: Complex/grobner_examples.ml (examples of the Grobner
basis procedure: COMPLEX_ARITH of HolComplex/ComplexGrobner.lean and
GROBNER_REAL_ARITH of HolComplex/ComplexReal.lean, wired by
SessionComplex/ComplexGrobner.lean and SessionComplex/ComplexReal.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(fefc2bf: Complex/make.ml's prerequisites Library/analysis.ml, transc.ml,
floor.ml and Complex/complexnumbers.ml .. complex_real.ml, then
Complex/quelim_examples.ml, then each phrase of Complex/grobner_examples.ml
followed by `string_of_thm` of its result, newlines joined).  Each live phrase
of the file, in file order, is one `#eval` making the same call (COMPLEX_ARITH,
`prove` with the same tactic, `new_definition`, `prioritize_real`); the
phrases the file keeps inside comments are not run (in HOL Light either).
A toplevel `let` whose value a later phrase uses is kept with
HolToplevel.keepPut and read back with keepGet, so it is evaluated once, as
OCaml's `let`.  `time` is kept as the OCaml has it; it prints nothing here
(CommonTest turns off `report_timing`), and only the theorems are compared.
PAIR_BETA_THM prints with `?NNN` invented type variables, so it is checked
against its `prove` statement (CommonTest.stmtOK) instead.  COMPLEX_ARITH
prints its "N basis elements and M critical pairs" progress lines, as in
HOL Light.  The module imports SessionComplex.ComplexReal, so the examples
run after the whole of Complex/make.ml's library, as in HOL Light. -/

import HolTest.CommonTest
import HolToplevel
import SessionComplex.ComplexReal

open HolCore.Kernel HolLight.Syntax
open Session (CONV_TAC REWRITE_TAC GEN_REWRITE_TAC REPEAT GEN_TAC MAP_EVERY SPEC_TAC
  REFL_TAC FORALL_PAIR_THM EXISTS_PAIR_THM PAIR_EQ FST SND BETA_THM GEN_BETA_CONV)
open SessionComplex.ComplexGrobner (COMPLEX_ARITH)
open SessionComplex.ComplexReal (GROBNER_REAL_ARITH)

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

/-- OCaml's `let name = e;;` for a theorem a later phrase uses: run `e`,
    check it, and keep it under `name` (read back by `kept`). -/
private unsafe def keepThm (lbl name : String) (r : ExceptT String IO thm)
    (expected : String) : IO Unit := do
  let res ← r.run
  check lbl (pure res) expected
  if let .ok th := res then HolToplevel.keepPut ("ComplexGrobnerExamplesTest." ++ name) th

/-- The theorem kept under `name` by `keepThm`. -/
private def kept (name : String) : thm := HolToplevel.keepGet ("ComplexGrobnerExamplesTest." ++ name)

/-- A term quotation. -/
private def q (s : String) : ExceptT String IO term := ExceptT.mk (HolCore.Parser.parse_term s)
/-- OCaml's `prove (goal, tac)`. -/
private def prove : term × HolCore.Tactics.tactic → ExceptT String IO thm
  | (g, tac) => ExceptT.mk (Session.prove g tac)
/-- drule.ml's `new_definition` (pair.ml's version, as in HOL Light). -/
private def new_definition (t : term) : ExceptT String IO thm :=
  ExceptT.mk (Session.new_definition t)
/-- lib.ml's `time f x`. -/
private def time {α : Type} (f : α → ExceptT String IO thm) (x : α) : ExceptT String IO thm :=
  ExceptT.mk (HolCore.Lib.time (fun a => (f a).run) x)
/-- A rule `term -> thm` used as a conversion (in OCaml it is one). -/
private def cv (r : term → ExceptT String IO thm) : HolCore.Equal.ioconv := fun t => (r t).run

namespace T

-- grobner_examples.ml 5
#eval thm' "grobner_examples.1" (do
  time COMPLEX_ARITH
   (← q r"!a b c.
        (a * x pow 2 + b * x + c = Cx(&0)) /\
        (a * y pow 2 + b * y + c = Cx(&0)) /\
        ~(x = y)
        ==> (a * (x + y) + b = Cx(&0))"))
  "|- forall a b c.        a * x pow 2 + b * x + c = Cx (&0) /\\        a * y pow 2 + b * y + c = Cx (&0) /\\        ~(x = y)        ==> a * (x + y) + b = Cx (&0)"

-- grobner_examples.ml 12
#eval thm' "grobner_examples.2" (do
  time COMPLEX_ARITH
   (← q r"!a b c.
        (a * x pow 2 + b * x + c = Cx(&0)) /\
        (Cx(&2) * a * y pow 2 + Cx(&2) * b * y + Cx(&2) * c = Cx(&0)) /\
        ~(x = y)
        ==> (a * (x + y) + b = Cx(&0))"))
  "|- forall a b c.        a * x pow 2 + b * x + c = Cx (&0) /\\        Cx (&2) * a * y pow 2 + Cx (&2) * b * y + Cx (&2) * c = Cx (&0) /\\        ~(x = y)        ==> a * (x + y) + b = Cx (&0)"

/- ------------------------------------------------------------------------- -/
/- Another example.                                                          -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 23
#eval thm' "grobner_examples.3" (do
  time COMPLEX_ARITH
   (← q r"~((y_1 = Cx(&2) * y_3) /\
    (y_2 = Cx(&2) * y_4) /\
    (y_1 * y_3 = y_2 * y_4) /\
    ((y_1 pow 2 - y_2 pow 2) * z = Cx(&1)))"))
  "|- ~(y_1 = Cx (&2) * y_3 /\\      y_2 = Cx (&2) * y_4 /\\      y_1 * y_3 = y_2 * y_4 /\\      (y_1 pow 2 - y_2 pow 2) * z = Cx (&1))"

-- grobner_examples.ml 29
#eval thm' "grobner_examples.4" (do
  time COMPLEX_ARITH
   (← q r"!y_1 y_2 y_3 y_4.
       (y_1 = Cx(&2) * y_3) /\
       (y_2 = Cx(&2) * y_4) /\
       (y_1 * y_3 = y_2 * y_4)
       ==> (y_1 pow 2 = y_2 pow 2)"))
  "|- forall y_1 y_2 y_3 y_4.        y_1 = Cx (&2) * y_3 /\\ y_2 = Cx (&2) * y_4 /\\ y_1 * y_3 = y_2 * y_4        ==> y_1 pow 2 = y_2 pow 2"

/- ------------------------------------------------------------------------- -/
/- Angle at centre vs. angle at circumference.                               -/
/- Formulation from "Real quantifier elimination in practice" paper.         -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 41
#eval thm' "grobner_examples.5" (do
  time COMPLEX_ARITH
   (← q r"~((c pow 2 = a pow 2 + b pow 2) /\
     (c pow 2 = x0 pow 2 + (y0 - b) pow 2) /\
     (y0 * t1 = a + x0) /\
     (y0 * t2 = a - x0) /\
     ((Cx(&1) - t1 * t2) * t = t1 + t2) /\
     (u * (b * t - a) = Cx(&1)) /\
     (v1 * a + v2 * x0 + v3 * y0 = Cx(&1)))"))
  "|- ~(c pow 2 = a pow 2 + b pow 2 /\\      c pow 2 = x0 pow 2 + (y0 - b) pow 2 /\\      y0 * t1 = a + x0 /\\      y0 * t2 = a - x0 /\\      (Cx (&1) - t1 * t2) * t = t1 + t2 /\\      u * (b * t - a) = Cx (&1) /\\      v1 * a + v2 * x0 + v3 * y0 = Cx (&1))"

-- grobner_examples.ml 50
#eval thm' "grobner_examples.6" (do
  time COMPLEX_ARITH
   (← q r"(c pow 2 = a pow 2 + b pow 2) /\
   (c pow 2 = x0 pow 2 + (y0 - b) pow 2) /\
   (y0 * t1 = a + x0) /\
   (y0 * t2 = a - x0) /\
   ((Cx(&1) - t1 * t2) * t = t1 + t2) /\
   (~(a = Cx(&0)) \/ ~(x0 = Cx(&0)) \/ ~(y0 = Cx(&0)))
   ==> (b * t = a)"))
  "|- c pow 2 = a pow 2 + b pow 2 /\\    c pow 2 = x0 pow 2 + (y0 - b) pow 2 /\\    y0 * t1 = a + x0 /\\    y0 * t2 = a - x0 /\\    (Cx (&1) - t1 * t2) * t = t1 + t2 /\\    (~(a = Cx (&0)) \\/ ~(x0 = Cx (&0)) \\/ ~(y0 = Cx (&0)))    ==> b * t = a"

-- grobner_examples.ml 59
#eval thm' "grobner_examples.7" (do
  time COMPLEX_ARITH
   (← q r"(c pow 2 = a pow 2 + b pow 2) /\
   (c pow 2 = x0 pow 2 + (y0 - b) pow 2) /\
   (y0 * t1 = a + x0) /\
   (y0 * t2 = a - x0) /\
   ((Cx(&1) - t1 * t2) * t = t1 + t2) /\
   (~(a = Cx(&0)) /\ ~(x0 = Cx(&0)) /\ ~(y0 = Cx(&0)))
   ==> (b * t = a)"))
  "|- c pow 2 = a pow 2 + b pow 2 /\\    c pow 2 = x0 pow 2 + (y0 - b) pow 2 /\\    y0 * t1 = a + x0 /\\    y0 * t2 = a - x0 /\\    (Cx (&1) - t1 * t2) * t = t1 + t2 /\\    ~(a = Cx (&0)) /\\    ~(x0 = Cx (&0)) /\\    ~(y0 = Cx (&0))    ==> b * t = a"

/- ------------------------------------------------------------------------- -/
/- Another example (note we rule out points 1, 2 or 3 coinciding).           -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 72
#eval thm' "grobner_examples.8" (do
  time COMPLEX_ARITH
   (← q r"((x1 - x0) pow 2 + (y1 - y0) pow 2 =
   (x2 - x0) pow 2 + (y2 - y0) pow 2) /\
  ((x2 - x0) pow 2 + (y2 - y0) pow 2 =
   (x3 - x0) pow 2 + (y3 - y0) pow 2) /\
  ((x1 - x0') pow 2 + (y1 - y0') pow 2 =
   (x2 - x0') pow 2 + (y2 - y0') pow 2) /\
  ((x2 - x0') pow 2 + (y2 - y0') pow 2 =
   (x3 - x0') pow 2 + (y3 - y0') pow 2) /\
  (a12 * (x1 - x2) + b12 * (y1 - y2) = Cx(&1)) /\
  (a13 * (x1 - x3) + b13 * (y1 - y3) = Cx(&1)) /\
  (a23 * (x2 - x3) + b23 * (y2 - y3) = Cx(&1)) /\
  ~((x1 - x0) pow 2 + (y1 - y0) pow 2 = Cx(&0))
  ==> (x0' = x0) /\ (y0' = y0)"))
  "|- (x1 - x0) pow 2 + (y1 - y0) pow 2 = (x2 - x0) pow 2 + (y2 - y0) pow 2 /\\    (x2 - x0) pow 2 + (y2 - y0) pow 2 = (x3 - x0) pow 2 + (y3 - y0) pow 2 /\\    (x1 - x0') pow 2 + (y1 - y0') pow 2 = (x2 - x0') pow 2 + (y2 - y0') pow 2 /\\    (x2 - x0') pow 2 + (y2 - y0') pow 2 = (x3 - x0') pow 2 + (y3 - y0') pow 2 /\\    a12 * (x1 - x2) + b12 * (y1 - y2) = Cx (&1) /\\    a13 * (x1 - x3) + b13 * (y1 - y3) = Cx (&1) /\\    a23 * (x2 - x3) + b23 * (y2 - y3) = Cx (&1) /\\    ~((x1 - x0) pow 2 + (y1 - y0) pow 2 = Cx (&0))    ==> x0' = x0 /\\ y0' = y0"

-- grobner_examples.ml 87
#eval thm' "grobner_examples.9" (do
  time COMPLEX_ARITH
   (← q r"~(((x1 - x0) pow 2 + (y1 - y0) pow 2 =
   (x2 - x0) pow 2 + (y2 - y0) pow 2) /\
  ((x2 - x0) pow 2 + (y2 - y0) pow 2 =
   (x3 - x0) pow 2 + (y3 - y0) pow 2) /\
  ((x1 - x0') pow 2 + (y1 - y0') pow 2 =
   (x2 - x0') pow 2 + (y2 - y0') pow 2) /\
  ((x2 - x0') pow 2 + (y2 - y0') pow 2 =
   (x3 - x0') pow 2 + (y3 - y0') pow 2) /\
  (a12 * (x1 - x2) + b12 * (y1 - y2) = Cx(&1)) /\
  (a13 * (x1 - x3) + b13 * (y1 - y3) = Cx(&1)) /\
  (a23 * (x2 - x3) + b23 * (y2 - y3) = Cx(&1)) /\
  (z * (x0' - x0) = Cx(&1)) /\
  (z' * (y0' - y0) = Cx(&1)) /\
  (z'' * ((x1 - x0) pow 2 + (y1 - y0) pow 2) = Cx(&1)) /\
  (z''' * ((x1 - x09) pow 2 + (y1 - y09) pow 2) = Cx(&1)))"))
  "|- ~((x1 - x0) pow 2 + (y1 - y0) pow 2 = (x2 - x0) pow 2 + (y2 - y0) pow 2 /\\      (x2 - x0) pow 2 + (y2 - y0) pow 2 = (x3 - x0) pow 2 + (y3 - y0) pow 2 /\\      (x1 - x0') pow 2 + (y1 - y0') pow 2 =      (x2 - x0') pow 2 + (y2 - y0') pow 2 /\\      (x2 - x0') pow 2 + (y2 - y0') pow 2 =      (x3 - x0') pow 2 + (y3 - y0') pow 2 /\\      a12 * (x1 - x2) + b12 * (y1 - y2) = Cx (&1) /\\      a13 * (x1 - x3) + b13 * (y1 - y3) = Cx (&1) /\\      a23 * (x2 - x3) + b23 * (y2 - y3) = Cx (&1) /\\      z * (x0' - x0) = Cx (&1) /\\      z' * (y0' - y0) = Cx (&1) /\\      z'' * ((x1 - x0) pow 2 + (y1 - y0) pow 2) = Cx (&1) /\\      z''' * ((x1 - x09) pow 2 + (y1 - y09) pow 2) = Cx (&1))"

/- ------------------------------------------------------------------------- -/
/- These are pure algebraic simplification.                                  -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 108
#eval thm' "grobner_examples.10 LAGRANGE_4" (do
  time COMPLEX_ARITH
   (← q r"(((x1 pow 2) + (x2 pow 2) + (x3 pow 2) + (x4 pow 2)) *
   ((y1 pow 2) + (y2 pow 2) + (y3 pow 2) + (y4 pow 2))) =
  ((((((x1*y1) - (x2*y2)) - (x3*y3)) - (x4*y4)) pow 2)  +
   (((((x1*y2) + (x2*y1)) + (x3*y4)) - (x4*y3)) pow 2)  +
   (((((x1*y3) - (x2*y4)) + (x3*y1)) + (x4*y2)) pow 2)  +
   (((((x1*y4) + (x2*y3)) - (x3*y2)) + (x4*y1)) pow 2))"))
  "|- (x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) *    (y1 pow 2 + y2 pow 2 + y3 pow 2 + y4 pow 2) =    (x1 * y1 - x2 * y2 - x3 * y3 - x4 * y4) pow 2 +    (((x1 * y2 + x2 * y1) + x3 * y4) - x4 * y3) pow 2 +    ((x1 * y3 - x2 * y4 + x3 * y1) + x4 * y2) pow 2 +    ((x1 * y4 + x2 * y3) - x3 * y2 + x4 * y1) pow 2"

-- grobner_examples.ml 116
#eval thm' "grobner_examples.11 LAGRANGE_8" (do
  time COMPLEX_ARITH
   (← q r"((p1 pow 2 + q1 pow 2 + r1 pow 2 + s1 pow 2 + t1 pow 2 + u1 pow 2 + v1 pow 2 + w1 pow 2) *
   (p2 pow 2 + q2 pow 2 + r2 pow 2 + s2 pow 2 + t2 pow 2 + u2 pow 2 + v2 pow 2 + w2 pow 2)) =
   ((p1 * p2 - q1 * q2 - r1 * r2 - s1 * s2 - t1 * t2 - u1 * u2 - v1 * v2 - w1* w2) pow 2 +
    (p1 * q2 + q1 * p2 + r1 * s2 - s1 * r2 + t1 * u2 - u1 * t2 - v1 * w2 + w1* v2) pow 2 +
    (p1 * r2 - q1 * s2 + r1 * p2 + s1 * q2 + t1 * v2 + u1 * w2 - v1 * t2 - w1* u2) pow 2 +
    (p1 * s2 + q1 * r2 - r1 * q2 + s1 * p2 + t1 * w2 - u1 * v2 + v1 * u2 - w1* t2) pow 2 +
    (p1 * t2 - q1 * u2 - r1 * v2 - s1 * w2 + t1 * p2 + u1 * q2 + v1 * r2 + w1* s2) pow 2 +
    (p1 * u2 + q1 * t2 - r1 * w2 + s1 * v2 - t1 * q2 + u1 * p2 - v1 * s2 + w1* r2) pow 2 +
    (p1 * v2 + q1 * w2 + r1 * t2 - s1 * u2 - t1 * r2 + u1 * s2 + v1 * p2 - w1* q2) pow 2 +
    (p1 * w2 - q1 * v2 + r1 * u2 + s1 * t2 - t1 * s2 - u1 * r2 + v1 * q2 + w1* p2) pow 2)"))
  "|- (p1 pow 2 +     q1 pow 2 +     r1 pow 2 +     s1 pow 2 +     t1 pow 2 +     u1 pow 2 +     v1 pow 2 +     w1 pow 2) *    (p2 pow 2 +     q2 pow 2 +     r2 pow 2 +     s2 pow 2 +     t2 pow 2 +     u2 pow 2 +     v2 pow 2 +     w2 pow 2) =    (p1 * p2 -     q1 * q2 -     r1 * r2 -     s1 * s2 -     t1 * t2 -     u1 * u2 -     v1 * v2 -     w1 * w2) pow    2 +    (p1 * q2 +     q1 * p2 +     r1 * s2 - s1 * r2 +     t1 * u2 - u1 * t2 - v1 * w2 +     w1 * v2) pow    2 +    (p1 * r2 - q1 * s2 +     r1 * p2 +     s1 * q2 +     t1 * v2 +     u1 * w2 - v1 * t2 - w1 * u2) pow    2 +    (p1 * s2 +     q1 * r2 - r1 * q2 +     s1 * p2 +     t1 * w2 - u1 * v2 +     v1 * u2 - w1 * t2) pow    2 +    (p1 * t2 - q1 * u2 - r1 * v2 - s1 * w2 +     t1 * p2 +     u1 * q2 +     v1 * r2 +     w1 * s2) pow    2 +    (p1 * u2 +     q1 * t2 - r1 * w2 +     s1 * v2 - t1 * q2 +     u1 * p2 - v1 * s2 +     w1 * r2) pow    2 +    (p1 * v2 +     q1 * w2 +     r1 * t2 - s1 * u2 - t1 * r2 +     u1 * s2 +     v1 * p2 - w1 * q2) pow    2 +    (p1 * w2 - q1 * v2 +     r1 * u2 +     s1 * t2 - t1 * s2 - u1 * r2 +     v1 * q2 +     w1 * p2) pow    2"

-- grobner_examples.ml 128
#eval thm' "grobner_examples.12 LIOUVILLE" (do
  time COMPLEX_ARITH
   (← q r"((x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 2) =
  (Cx(&1 / &6) * ((x1 + x2) pow 4 + (x1 + x3) pow 4 + (x1 + x4) pow 4 +
                (x2 + x3) pow 4 + (x2 + x4) pow 4 + (x3 + x4) pow 4) +
   Cx(&1 / &6) * ((x1 - x2) pow 4 + (x1 - x3) pow 4 + (x1 - x4) pow 4 +
                (x2 - x3) pow 4 + (x2 - x4) pow 4 + (x3 - x4) pow 4))"))
  "|- (x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 2 =    Cx (&1 / &6) *    ((x1 + x2) pow 4 +     (x1 + x3) pow 4 +     (x1 + x4) pow 4 +     (x2 + x3) pow 4 +     (x2 + x4) pow 4 +     (x3 + x4) pow 4) +    Cx (&1 / &6) *    ((x1 - x2) pow 4 +     (x1 - x3) pow 4 +     (x1 - x4) pow 4 +     (x2 - x3) pow 4 +     (x2 - x4) pow 4 +     (x3 - x4) pow 4)"

-- grobner_examples.ml 135
#eval thm' "grobner_examples.13 FLECK" (do
  time COMPLEX_ARITH
   (← q r"((x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 3) =
  (Cx(&1 / &60) * ((x1 + x2 + x3) pow 6 + (x1 + x2 - x3) pow 6 +
                 (x1 - x2 + x3) pow 6 + (x1 - x2 - x3) pow 6 +
                 (x1 + x2 + x4) pow 6 + (x1 + x2 - x4) pow 6 +
                 (x1 - x2 + x4) pow 6 + (x1 - x2 - x4) pow 6 +
                 (x1 + x3 + x4) pow 6 + (x1 + x3 - x4) pow 6 +
                 (x1 - x3 + x4) pow 6 + (x1 - x3 - x4) pow 6 +
                 (x2 + x3 + x4) pow 6 + (x2 + x3 - x4) pow 6 +
                 (x2 - x3 + x4) pow 6 + (x2 - x3 - x4) pow 6) +
   Cx(&1 / &30) * ((x1 + x2) pow 6 + (x1 - x2) pow 6 +
                 (x1 + x3) pow 6 + (x1 - x3) pow 6 +
                 (x1 + x4) pow 6 + (x1 - x4) pow 6 +
                 (x2 + x3) pow 6 + (x2 - x3) pow 6 +
                 (x2 + x4) pow 6 + (x2 - x4) pow 6 +
                 (x3 + x4) pow 6 + (x3 - x4) pow 6) +
   Cx(&3 / &5) *  (x1 pow 6 + x2 pow 6 + x3 pow 6 + x4 pow 6))"))
  "|- (x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 3 =    Cx (&1 / &60) *    ((x1 + x2 + x3) pow 6 +     (x1 + x2 - x3) pow 6 +     (x1 - x2 + x3) pow 6 +     (x1 - x2 - x3) pow 6 +     (x1 + x2 + x4) pow 6 +     (x1 + x2 - x4) pow 6 +     (x1 - x2 + x4) pow 6 +     (x1 - x2 - x4) pow 6 +     (x1 + x3 + x4) pow 6 +     (x1 + x3 - x4) pow 6 +     (x1 - x3 + x4) pow 6 +     (x1 - x3 - x4) pow 6 +     (x2 + x3 + x4) pow 6 +     (x2 + x3 - x4) pow 6 +     (x2 - x3 + x4) pow 6 +     (x2 - x3 - x4) pow 6) +    Cx (&1 / &30) *    ((x1 + x2) pow 6 +     (x1 - x2) pow 6 +     (x1 + x3) pow 6 +     (x1 - x3) pow 6 +     (x1 + x4) pow 6 +     (x1 - x4) pow 6 +     (x2 + x3) pow 6 +     (x2 - x3) pow 6 +     (x2 + x4) pow 6 +     (x2 - x4) pow 6 +     (x3 + x4) pow 6 +     (x3 - x4) pow 6) +    Cx (&3 / &5) * (x1 pow 6 + x2 pow 6 + x3 pow 6 + x4 pow 6)"

-- grobner_examples.ml 153
#eval thm' "grobner_examples.14 HURWITZ" (do
  time COMPLEX_ARITH
   (← q r"!x1 x2 x3 x4.
    (x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 4 =
    Cx(&1 / &840) * ((x1 + x2 + x3 + x4) pow 8 +
                     (x1 + x2 + x3 - x4) pow 8 +
                     (x1 + x2 - x3 + x4) pow 8 +
                     (x1 + x2 - x3 - x4) pow 8 +
                     (x1 - x2 + x3 + x4) pow 8 +
                     (x1 - x2 + x3 - x4) pow 8 +
                     (x1 - x2 - x3 + x4) pow 8 +
                     (x1 - x2 - x3 - x4) pow 8) +
    Cx(&1 / &5040) * ((Cx(&2) * x1 + x2 + x3) pow 8 +
                      (Cx(&2) * x1 + x2 - x3) pow 8 +
                      (Cx(&2) * x1 - x2 + x3) pow 8 +
                      (Cx(&2) * x1 - x2 - x3) pow 8 +
                      (Cx(&2) * x1 + x2 + x4) pow 8 +
                      (Cx(&2) * x1 + x2 - x4) pow 8 +
                      (Cx(&2) * x1 - x2 + x4) pow 8 +
                      (Cx(&2) * x1 - x2 - x4) pow 8 +
                      (Cx(&2) * x1 + x3 + x4) pow 8 +
                      (Cx(&2) * x1 + x3 - x4) pow 8 +
                      (Cx(&2) * x1 - x3 + x4) pow 8 +
                      (Cx(&2) * x1 - x3 - x4) pow 8 +
                      (Cx(&2) * x2 + x3 + x4) pow 8 +
                      (Cx(&2) * x2 + x3 - x4) pow 8 +
                      (Cx(&2) * x2 - x3 + x4) pow 8 +
                      (Cx(&2) * x2 - x3 - x4) pow 8 +
                      (x1 + Cx(&2) * x2 + x3) pow 8 +
                      (x1 + Cx(&2) * x2 - x3) pow 8 +
                      (x1 - Cx(&2) * x2 + x3) pow 8 +
                      (x1 - Cx(&2) * x2 - x3) pow 8 +
                      (x1 + Cx(&2) * x2 + x4) pow 8 +
                      (x1 + Cx(&2) * x2 - x4) pow 8 +
                      (x1 - Cx(&2) * x2 + x4) pow 8 +
                      (x1 - Cx(&2) * x2 - x4) pow 8 +
                      (x1 + Cx(&2) * x3 + x4) pow 8 +
                      (x1 + Cx(&2) * x3 - x4) pow 8 +
                      (x1 - Cx(&2) * x3 + x4) pow 8 +
                      (x1 - Cx(&2) * x3 - x4) pow 8 +
                      (x2 + Cx(&2) * x3 + x4) pow 8 +
                      (x2 + Cx(&2) * x3 - x4) pow 8 +
                      (x2 - Cx(&2) * x3 + x4) pow 8 +
                      (x2 - Cx(&2) * x3 - x4) pow 8 +
                      (x1 + x2 + Cx(&2) * x3) pow 8 +
                      (x1 + x2 - Cx(&2) * x3) pow 8 +
                      (x1 - x2 + Cx(&2) * x3) pow 8 +
                      (x1 - x2 - Cx(&2) * x3) pow 8 +
                      (x1 + x2 + Cx(&2) * x4) pow 8 +
                      (x1 + x2 - Cx(&2) * x4) pow 8 +
                      (x1 - x2 + Cx(&2) * x4) pow 8 +
                      (x1 - x2 - Cx(&2) * x4) pow 8 +
                      (x1 + x3 + Cx(&2) * x4) pow 8 +
                      (x1 + x3 - Cx(&2) * x4) pow 8 +
                      (x1 - x3 + Cx(&2) * x4) pow 8 +
                      (x1 - x3 - Cx(&2) * x4) pow 8 +
                      (x2 + x3 + Cx(&2) * x4) pow 8 +
                      (x2 + x3 - Cx(&2) * x4) pow 8 +
                      (x2 - x3 + Cx(&2) * x4) pow 8 +
                      (x2 - x3 - Cx(&2) * x4) pow 8) +
     Cx(&1 / &84) * ((x1 + x2) pow 8 + (x1 - x2) pow 8 +
                     (x1 + x3) pow 8 + (x1 - x3) pow 8 +
                     (x1 + x4) pow 8 + (x1 - x4) pow 8 +
                     (x2 + x3) pow 8 + (x2 - x3) pow 8 +
                     (x2 + x4) pow 8 + (x2 - x4) pow 8 +
                     (x3 + x4) pow 8 + (x3 - x4) pow 8) +
     Cx(&1 / &840) * ((Cx(&2) * x1) pow 8 + (Cx(&2) * x2) pow 8 +
                      (Cx(&2) * x3) pow 8 + (Cx(&2) * x4) pow 8)"))
  "|- forall x1 x2 x3 x4.        (x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 4 =        Cx (&1 / &840) *        ((x1 + x2 + x3 + x4) pow 8 +         (x1 + x2 + x3 - x4) pow 8 +         (x1 + x2 - x3 + x4) pow 8 +         (x1 + x2 - x3 - x4) pow 8 +         (x1 - x2 + x3 + x4) pow 8 +         (x1 - x2 + x3 - x4) pow 8 +         (x1 - x2 - x3 + x4) pow 8 +         (x1 - x2 - x3 - x4) pow 8) +        Cx (&1 / &5040) *        ((Cx (&2) * x1 + x2 + x3) pow 8 +         (Cx (&2) * x1 + x2 - x3) pow 8 +         (Cx (&2) * x1 - x2 + x3) pow 8 +         (Cx (&2) * x1 - x2 - x3) pow 8 +         (Cx (&2) * x1 + x2 + x4) pow 8 +         (Cx (&2) * x1 + x2 - x4) pow 8 +         (Cx (&2) * x1 - x2 + x4) pow 8 +         (Cx (&2) * x1 - x2 - x4) pow 8 +         (Cx (&2) * x1 + x3 + x4) pow 8 +         (Cx (&2) * x1 + x3 - x4) pow 8 +         (Cx (&2) * x1 - x3 + x4) pow 8 +         (Cx (&2) * x1 - x3 - x4) pow 8 +         (Cx (&2) * x2 + x3 + x4) pow 8 +         (Cx (&2) * x2 + x3 - x4) pow 8 +         (Cx (&2) * x2 - x3 + x4) pow 8 +         (Cx (&2) * x2 - x3 - x4) pow 8 +         (x1 + Cx (&2) * x2 + x3) pow 8 +         (x1 + Cx (&2) * x2 - x3) pow 8 +         (x1 - Cx (&2) * x2 + x3) pow 8 +         (x1 - Cx (&2) * x2 - x3) pow 8 +         (x1 + Cx (&2) * x2 + x4) pow 8 +         (x1 + Cx (&2) * x2 - x4) pow 8 +         (x1 - Cx (&2) * x2 + x4) pow 8 +         (x1 - Cx (&2) * x2 - x4) pow 8 +         (x1 + Cx (&2) * x3 + x4) pow 8 +         (x1 + Cx (&2) * x3 - x4) pow 8 +         (x1 - Cx (&2) * x3 + x4) pow 8 +         (x1 - Cx (&2) * x3 - x4) pow 8 +         (x2 + Cx (&2) * x3 + x4) pow 8 +         (x2 + Cx (&2) * x3 - x4) pow 8 +         (x2 - Cx (&2) * x3 + x4) pow 8 +         (x2 - Cx (&2) * x3 - x4) pow 8 +         (x1 + x2 + Cx (&2) * x3) pow 8 +         (x1 + x2 - Cx (&2) * x3) pow 8 +         (x1 - x2 + Cx (&2) * x3) pow 8 +         (x1 - x2 - Cx (&2) * x3) pow 8 +         (x1 + x2 + Cx (&2) * x4) pow 8 +         (x1 + x2 - Cx (&2) * x4) pow 8 +         (x1 - x2 + Cx (&2) * x4) pow 8 +         (x1 - x2 - Cx (&2) * x4) pow 8 +         (x1 + x3 + Cx (&2) * x4) pow 8 +         (x1 + x3 - Cx (&2) * x4) pow 8 +         (x1 - x3 + Cx (&2) * x4) pow 8 +         (x1 - x3 - Cx (&2) * x4) pow 8 +         (x2 + x3 + Cx (&2) * x4) pow 8 +         (x2 + x3 - Cx (&2) * x4) pow 8 +         (x2 - x3 + Cx (&2) * x4) pow 8 +         (x2 - x3 - Cx (&2) * x4) pow 8) +        Cx (&1 / &84) *        ((x1 + x2) pow 8 +         (x1 - x2) pow 8 +         (x1 + x3) pow 8 +         (x1 - x3) pow 8 +         (x1 + x4) pow 8 +         (x1 - x4) pow 8 +         (x2 + x3) pow 8 +         (x2 - x3) pow 8 +         (x2 + x4) pow 8 +         (x2 - x4) pow 8 +         (x3 + x4) pow 8 +         (x3 - x4) pow 8) +        Cx (&1 / &840) *        ((Cx (&2) * x1) pow 8 +         (Cx (&2) * x2) pow 8 +         (Cx (&2) * x3) pow 8 +         (Cx (&2) * x4) pow 8)"

-- grobner_examples.ml 221
#eval thm' "grobner_examples.15 SCHUR" (do
  time COMPLEX_ARITH
   (← q r"Cx(&22680) * (x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 5 =
  Cx(&9) * ((Cx(&2) * x1) pow 10 +
            (Cx(&2) * x2) pow 10 +
            (Cx(&2) * x3) pow 10 +
            (Cx(&2) * x4) pow 10) +
  Cx(&180) * ((x1 + x2) pow 10 + (x1 - x2) pow 10 +
              (x1 + x3) pow 10 + (x1 - x3) pow 10 +
              (x1 + x4) pow 10 + (x1 - x4) pow 10 +
              (x2 + x3) pow 10 + (x2 - x3) pow 10 +
              (x2 + x4) pow 10 + (x2 - x4) pow 10 +
              (x3 + x4) pow 10 + (x3 - x4) pow 10) +
  ((Cx(&2) * x1 + x2 + x3) pow 10 +
   (Cx(&2) * x1 + x2 - x3) pow 10 +
   (Cx(&2) * x1 - x2 + x3) pow 10 +
   (Cx(&2) * x1 - x2 - x3) pow 10 +
   (Cx(&2) * x1 + x2 + x4) pow 10 +
   (Cx(&2) * x1 + x2 - x4) pow 10 +
   (Cx(&2) * x1 - x2 + x4) pow 10 +
   (Cx(&2) * x1 - x2 - x4) pow 10 +
   (Cx(&2) * x1 + x3 + x4) pow 10 +
   (Cx(&2) * x1 + x3 - x4) pow 10 +
   (Cx(&2) * x1 - x3 + x4) pow 10 +
   (Cx(&2) * x1 - x3 - x4) pow 10 +
   (Cx(&2) * x2 + x3 + x4) pow 10 +
   (Cx(&2) * x2 + x3 - x4) pow 10 +
   (Cx(&2) * x2 - x3 + x4) pow 10 +
   (Cx(&2) * x2 - x3 - x4) pow 10 +
   (x1 + Cx(&2) * x2 + x3) pow 10 +
   (x1 + Cx(&2) * x2 - x3) pow 10 +
   (x1 - Cx(&2) * x2 + x3) pow 10 +
   (x1 - Cx(&2) * x2 - x3) pow 10 +
   (x1 + Cx(&2) * x2 + x4) pow 10 +
   (x1 + Cx(&2) * x2 - x4) pow 10 +
   (x1 - Cx(&2) * x2 + x4) pow 10 +
   (x1 - Cx(&2) * x2 - x4) pow 10 +
   (x1 + Cx(&2) * x3 + x4) pow 10 +
   (x1 + Cx(&2) * x3 - x4) pow 10 +
   (x1 - Cx(&2) * x3 + x4) pow 10 +
   (x1 - Cx(&2) * x3 - x4) pow 10 +
   (x2 + Cx(&2) * x3 + x4) pow 10 +
   (x2 + Cx(&2) * x3 - x4) pow 10 +
   (x2 - Cx(&2) * x3 + x4) pow 10 +
   (x2 - Cx(&2) * x3 - x4) pow 10 +
   (x1 + x2 + Cx(&2) * x3) pow 10 +
   (x1 + x2 - Cx(&2) * x3) pow 10 +
   (x1 - x2 + Cx(&2) * x3) pow 10 +
   (x1 - x2 - Cx(&2) * x3) pow 10 +
   (x1 + x2 + Cx(&2) * x4) pow 10 +
   (x1 + x2 - Cx(&2) * x4) pow 10 +
   (x1 - x2 + Cx(&2) * x4) pow 10 +
   (x1 - x2 - Cx(&2) * x4) pow 10 +
   (x1 + x3 + Cx(&2) * x4) pow 10 +
   (x1 + x3 - Cx(&2) * x4) pow 10 +
   (x1 - x3 + Cx(&2) * x4) pow 10 +
   (x1 - x3 - Cx(&2) * x4) pow 10 +
   (x2 + x3 + Cx(&2) * x4) pow 10 +
   (x2 + x3 - Cx(&2) * x4) pow 10 +
   (x2 - x3 + Cx(&2) * x4) pow 10 +
   (x2 - x3 - Cx(&2) * x4) pow 10) +
  Cx(&9) * ((x1 + x2 + x3 + x4) pow 10 +
            (x1 + x2 + x3 - x4) pow 10 +
            (x1 + x2 - x3 + x4) pow 10 +
            (x1 + x2 - x3 - x4) pow 10 +
            (x1 - x2 + x3 + x4) pow 10 +
            (x1 - x2 + x3 - x4) pow 10 +
            (x1 - x2 - x3 + x4) pow 10 +
            (x1 - x2 - x3 - x4) pow 10)"))
  "|- Cx (&22680) * (x1 pow 2 + x2 pow 2 + x3 pow 2 + x4 pow 2) pow 5 =    Cx (&9) *    ((Cx (&2) * x1) pow 10 +     (Cx (&2) * x2) pow 10 +     (Cx (&2) * x3) pow 10 +     (Cx (&2) * x4) pow 10) +    Cx (&180) *    ((x1 + x2) pow 10 +     (x1 - x2) pow 10 +     (x1 + x3) pow 10 +     (x1 - x3) pow 10 +     (x1 + x4) pow 10 +     (x1 - x4) pow 10 +     (x2 + x3) pow 10 +     (x2 - x3) pow 10 +     (x2 + x4) pow 10 +     (x2 - x4) pow 10 +     (x3 + x4) pow 10 +     (x3 - x4) pow 10) +    ((Cx (&2) * x1 + x2 + x3) pow 10 +     (Cx (&2) * x1 + x2 - x3) pow 10 +     (Cx (&2) * x1 - x2 + x3) pow 10 +     (Cx (&2) * x1 - x2 - x3) pow 10 +     (Cx (&2) * x1 + x2 + x4) pow 10 +     (Cx (&2) * x1 + x2 - x4) pow 10 +     (Cx (&2) * x1 - x2 + x4) pow 10 +     (Cx (&2) * x1 - x2 - x4) pow 10 +     (Cx (&2) * x1 + x3 + x4) pow 10 +     (Cx (&2) * x1 + x3 - x4) pow 10 +     (Cx (&2) * x1 - x3 + x4) pow 10 +     (Cx (&2) * x1 - x3 - x4) pow 10 +     (Cx (&2) * x2 + x3 + x4) pow 10 +     (Cx (&2) * x2 + x3 - x4) pow 10 +     (Cx (&2) * x2 - x3 + x4) pow 10 +     (Cx (&2) * x2 - x3 - x4) pow 10 +     (x1 + Cx (&2) * x2 + x3) pow 10 +     (x1 + Cx (&2) * x2 - x3) pow 10 +     (x1 - Cx (&2) * x2 + x3) pow 10 +     (x1 - Cx (&2) * x2 - x3) pow 10 +     (x1 + Cx (&2) * x2 + x4) pow 10 +     (x1 + Cx (&2) * x2 - x4) pow 10 +     (x1 - Cx (&2) * x2 + x4) pow 10 +     (x1 - Cx (&2) * x2 - x4) pow 10 +     (x1 + Cx (&2) * x3 + x4) pow 10 +     (x1 + Cx (&2) * x3 - x4) pow 10 +     (x1 - Cx (&2) * x3 + x4) pow 10 +     (x1 - Cx (&2) * x3 - x4) pow 10 +     (x2 + Cx (&2) * x3 + x4) pow 10 +     (x2 + Cx (&2) * x3 - x4) pow 10 +     (x2 - Cx (&2) * x3 + x4) pow 10 +     (x2 - Cx (&2) * x3 - x4) pow 10 +     (x1 + x2 + Cx (&2) * x3) pow 10 +     (x1 + x2 - Cx (&2) * x3) pow 10 +     (x1 - x2 + Cx (&2) * x3) pow 10 +     (x1 - x2 - Cx (&2) * x3) pow 10 +     (x1 + x2 + Cx (&2) * x4) pow 10 +     (x1 + x2 - Cx (&2) * x4) pow 10 +     (x1 - x2 + Cx (&2) * x4) pow 10 +     (x1 - x2 - Cx (&2) * x4) pow 10 +     (x1 + x3 + Cx (&2) * x4) pow 10 +     (x1 + x3 - Cx (&2) * x4) pow 10 +     (x1 - x3 + Cx (&2) * x4) pow 10 +     (x1 - x3 - Cx (&2) * x4) pow 10 +     (x2 + x3 + Cx (&2) * x4) pow 10 +     (x2 + x3 - Cx (&2) * x4) pow 10 +     (x2 - x3 + Cx (&2) * x4) pow 10 +     (x2 - x3 - Cx (&2) * x4) pow 10) +    Cx (&9) *    ((x1 + x2 + x3 + x4) pow 10 +     (x1 + x2 + x3 - x4) pow 10 +     (x1 + x2 - x3 + x4) pow 10 +     (x1 + x2 - x3 - x4) pow 10 +     (x1 - x2 + x3 + x4) pow 10 +     (x1 - x2 + x3 - x4) pow 10 +     (x1 - x2 - x3 + x4) pow 10 +     (x1 - x2 - x3 - x4) pow 10)"

/- ------------------------------------------------------------------------- -/
/- Intersection of diagonals of a parallelogram is their midpoint.           -/
/- Kapur "...Dixon resultants, Groebner Bases, and Characteristic Sets", 3.1 -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 295
#eval thm' "grobner_examples.16" (do
  time COMPLEX_ARITH
   (← q r"(x1 = u3) /\
  (x1 * (u2 - u1) = x2 * u3) /\
  (x4 * (x2 - u1) = x1 * (x3 - u1)) /\
  (x3 * u3 = x4 * u2) /\
  ~(u1 = Cx(&0)) /\
  ~(u3 = Cx(&0))
  ==> (x3 pow 2 + x4 pow 2 = (u2 - x3) pow 2 + (u3 - x4) pow 2)"))
  "|- x1 = u3 /\\    x1 * (u2 - u1) = x2 * u3 /\\    x4 * (x2 - u1) = x1 * (x3 - u1) /\\    x3 * u3 = x4 * u2 /\\    ~(u1 = Cx (&0)) /\\    ~(u3 = Cx (&0))    ==> x3 pow 2 + x4 pow 2 = (u2 - x3) pow 2 + (u3 - x4) pow 2"

/- ------------------------------------------------------------------------- -/
/- Chou's formulation of same property.                                      -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 308
#eval thm' "grobner_examples.17" (do
  time COMPLEX_ARITH
   (← q r"(u1 * x1 - u1 * u3 = Cx(&0)) /\
  (u3 * x2 - (u2 - u1) * x1 = Cx(&0)) /\
  (x1 * x4 - (x2 - u1) * x3 - u1 * x1 = Cx(&0)) /\
  (u3 * x4 - u2 * x3 = Cx(&0)) /\
  ~(u1 = Cx(&0)) /\
  ~(u3 = Cx(&0))
  ==> (Cx(&2) * u2 * x4 + Cx(&2) * u3 * x3 - u3 pow 2 - u2 pow 2 = Cx(&0))"))
  "|- u1 * x1 - u1 * u3 = Cx (&0) /\\    u3 * x2 - (u2 - u1) * x1 = Cx (&0) /\\    x1 * x4 - (x2 - u1) * x3 - u1 * x1 = Cx (&0) /\\    u3 * x4 - u2 * x3 = Cx (&0) /\\    ~(u1 = Cx (&0)) /\\    ~(u3 = Cx (&0))    ==> Cx (&2) * u2 * x4 + Cx (&2) * u3 * x3 - u3 pow 2 - u2 pow 2 = Cx (&0)"

/- ------------------------------------------------------------------------- -/
/- Perpendicular lines property; from Kapur's earlier paper.                 -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 321
#eval thm' "grobner_examples.18" (do
  time COMPLEX_ARITH
   (← q r"(y1 * y3 + x1 * x3 = Cx(&0)) /\
  (y3 * (y2 - y3) + (x2 - x3) * x3 = Cx(&0)) /\
  ~(x3 = Cx(&0)) /\
  ~(y3 = Cx(&0))
  ==> (y1 * (x2 - x3) = x1 * (y2 - y3))"))
  "|- y1 * y3 + x1 * x3 = Cx (&0) /\\    y3 * (y2 - y3) + (x2 - x3) * x3 = Cx (&0) /\\    ~(x3 = Cx (&0)) /\\    ~(y3 = Cx (&0))    ==> y1 * (x2 - x3) = x1 * (y2 - y3)"

/- ------------------------------------------------------------------------- -/
/- Simson's theorem (Chou, p7).                                              -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 332
#eval thm' "grobner_examples.19" (do
  time COMPLEX_ARITH
   (← q r"(Cx(&2) * u2 * x2 + Cx(&2) * u3 * x1 - u3 pow 2 - u2 pow 2 = Cx(&0)) /\
  (Cx(&2) * u1 * x2 - u1 pow 2 = Cx(&0)) /\
  (--(x3 pow 2) + Cx(&2) * x2 * x3 + Cx(&2) * u4 * x1 - u4 pow 2 = Cx(&0)) /\
  (u3 * x5 + (--u2 + u1) * x4 - u1 * u3 = Cx(&0)) /\
  ((u2 - u1) * x5 + u3 * x4 + (--u2 + u1) * x3 - u3 * u4 = Cx(&0)) /\
  (u3 * x7 - u2 * x6 = Cx(&0)) /\
  (u2 * x7 + u3 * x6 - u2 * x3 - u3 * u4 = Cx(&0)) /\
  ~(Cx(&4) * u1 * u3 = Cx(&0)) /\
  ~(Cx(&2) * u1 = Cx(&0)) /\
  ~(--(u3 pow 2) - u2 pow 2 + Cx(&2) * u1 * u2 - u1 pow 2 = Cx(&0)) /\
  ~(u3 = Cx(&0)) /\
  ~(--(u3 pow 2) - u2 pow 2 = Cx(&0)) /\
  ~(u2 = Cx(&0))
  ==> (x4 * x7 + (--x5 + x3) * x6 - x3 * x4 = Cx(&0))"))
  "|- Cx (&2) * u2 * x2 + Cx (&2) * u3 * x1 - u3 pow 2 - u2 pow 2 = Cx (&0) /\\    Cx (&2) * u1 * x2 - u1 pow 2 = Cx (&0) /\\    --(x3 pow 2) + Cx (&2) * x2 * x3 + Cx (&2) * u4 * x1 - u4 pow 2 = Cx (&0) /\\    u3 * x5 + (--u2 + u1) * x4 - u1 * u3 = Cx (&0) /\\    (u2 - u1) * x5 + u3 * x4 + (--u2 + u1) * x3 - u3 * u4 = Cx (&0) /\\    u3 * x7 - u2 * x6 = Cx (&0) /\\    u2 * x7 + u3 * x6 - u2 * x3 - u3 * u4 = Cx (&0) /\\    ~(Cx (&4) * u1 * u3 = Cx (&0)) /\\    ~(Cx (&2) * u1 = Cx (&0)) /\\    ~(--(u3 pow 2) - u2 pow 2 + Cx (&2) * u1 * u2 - u1 pow 2 = Cx (&0)) /\\    ~(u3 = Cx (&0)) /\\    ~(--(u3 pow 2) - u2 pow 2 = Cx (&0)) /\\    ~(u2 = Cx (&0))    ==> x4 * x7 + (--x5 + x3) * x6 - x3 * x4 = Cx (&0)"

/- ------------------------------------------------------------------------- -/
/- Determinants from Coq convex hull paper (some require reals or order).    -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 352
#eval keepThm "grobner_examples.20 det3" "det3" (do
  new_definition
   (← q r"det3(a11,a12,a13,
        a21,a22,a23,
        a31,a32,a33) =
    a11 * (a22 * a33 - a32 * a23) -
    a12 * (a21 * a33 - a31 * a23) +
    a13 * (a21 * a32 - a31 * a22)"))
  "|- forall a11 a12 a33 a23 a13 a21 a32 a31 a22.        det3 (a11,a12,a13,a21,a22,a23,a31,a32,a33) =        a11 * (a22 * a33 - a32 * a23) - a12 * (a21 * a33 - a31 * a23) +        a13 * (a21 * a32 - a31 * a22)"

private def det3 : thm := kept "det3"

-- grobner_examples.ml 360
#eval thm' "grobner_examples.21 DET_TRANSPOSE" (do
  prove
   ((← q r"det3(a1,b1,c1,a2,b2,c2,a3,b3,c3) =
   det3(a1,a2,a3,b1,b2,b3,c1,c2,c3)"),
    REWRITE_TAC [det3] THEN CONV_TAC (cv (time COMPLEX_ARITH))))
  "|- det3 (a1,b1,c1,a2,b2,c2,a3,b3,c3) = det3 (a1,a2,a3,b1,b2,b3,c1,c2,c3)"

-- grobner_examples.ml 365
#eval keepThm "grobner_examples.22 sdet3" "sdet3" (do
  new_definition
   (← q r"sdet3(p,q,r) = det3(FST p,SND p,Cx(&1),
                       FST q,SND q,Cx(&1),
                       FST r,SND r,Cx(&1))"))
  "|- forall p q r.        sdet3 (p,q,r) =        det3 (FST p,SND p,Cx (&1),FST q,SND q,Cx (&1),FST r,SND r,Cx (&1))"

private def sdet3 : thm := kept "sdet3"

-- grobner_examples.ml 370
#eval thm' "grobner_examples.23 SDET3_PERMUTE_1" (do
  prove
   ((← q r"sdet3(p,q,r) = sdet3(q,r,p)"),
    REWRITE_TAC [sdet3, det3] THEN CONV_TAC (cv (time COMPLEX_ARITH))))
  "|- sdet3 (p,q,r) = sdet3 (q,r,p)"

-- grobner_examples.ml 374
#eval thm' "grobner_examples.24 SDET3_PERMUTE_2" (do
  prove
   ((← q r"sdet3(p,q,r) = --(sdet3(p,r,q))"),
    REWRITE_TAC [sdet3, det3] THEN CONV_TAC (cv (time COMPLEX_ARITH))))
  "|- sdet3 (p,q,r) = --sdet3 (p,r,q)"

-- grobner_examples.ml 378
#eval thm' "grobner_examples.25 SDET_SUM" (do
  prove
   ((← q r"sdet3(p,q,r) - sdet3(t,q,r) - sdet3(p,t,r) - sdet3(p,q,t) = Cx(&0)"),
    REWRITE_TAC [sdet3, det3] THEN CONV_TAC (cv (time COMPLEX_ARITH))))
  "|- sdet3 (p,q,r) - sdet3 (t,q,r) - sdet3 (p,t,r) - sdet3 (p,q,t) = Cx (&0)"

-- grobner_examples.ml 382
#eval thm' "grobner_examples.26 SDET_CRAMER" (do
  prove
   ((← q r"sdet3(s,t,q) * sdet3(t,p,r) = sdet3(t,q,r) * sdet3(s,t,p) +
                                 sdet3(t,p,q) * sdet3(s,t,r)"),
    REWRITE_TAC [sdet3, det3] THEN CONV_TAC (cv (time COMPLEX_ARITH))))
  "|- sdet3 (s,t,q) * sdet3 (t,p,r) =    sdet3 (t,q,r) * sdet3 (s,t,p) + sdet3 (t,p,q) * sdet3 (s,t,r)"

-- grobner_examples.ml 387
#eval thm' "grobner_examples.27 SDET_NZ" (do
  prove
   ((← q r"!p q r. ~(sdet3(p,q,r) = Cx(&0))
           ==> ~(p = q) /\ ~(q = r) /\ ~(r = p)"),
    REWRITE_TAC [FORALL_PAIR_THM, PAIR_EQ, sdet3, det3] THEN
    CONV_TAC (cv (time COMPLEX_ARITH))))
  "|- forall p q r.        ~(sdet3 (p,q,r) = Cx (&0)) ==> ~(p = q) /\\ ~(q = r) /\\ ~(r = p)"

-- grobner_examples.ml 393
#eval thm' "grobner_examples.28 SDET_LINCOMB" (do
  prove
   ((← q r"(FST p * sdet3(i,j,k) =
    FST i * sdet3(j,k,p) + FST j * sdet3(k,i,p) + FST k * sdet3(i,j,p)) /\
   (SND p * sdet3(i,j,k) =
    SND i * sdet3(j,k,p) + SND j * sdet3(k,i,p) + SND k * sdet3(i,j,p))"),
    REWRITE_TAC [sdet3, det3] THEN CONV_TAC (cv (time COMPLEX_ARITH))))
  "|- FST p * sdet3 (i,j,k) =    FST i * sdet3 (j,k,p) + FST j * sdet3 (k,i,p) + FST k * sdet3 (i,j,p) /\\    SND p * sdet3 (i,j,k) =    SND i * sdet3 (j,k,p) + SND j * sdet3 (k,i,p) + SND k * sdet3 (i,j,p)"

/- grobner_examples.ml 400-419 ("I'm not sure if this is true") are inside a
   comment in the .ml file. -/

/- ------------------------------------------------------------------------- -/
/- Some geometry concepts (just "axiomatic" in this file).                   -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 425
#eval Session.prioritize_real

-- grobner_examples.ml 427
#eval keepThm "grobner_examples.30 collinear" "collinear" (do
  new_definition
   (← q r"collinear (a:real#real) b c <=>
        ((FST a - FST b) * (SND b - SND c) =
         (SND a - SND b) * (FST b - FST c))"))
  "|- forall a b c.        collinear a b c <=>        (FST a - FST b) * (SND b - SND c) = (SND a - SND b) * (FST b - FST c)"

private def collinear : thm := kept "collinear"

-- grobner_examples.ml 432
#eval keepThm "grobner_examples.31 parallel" "parallel" (do
  new_definition
   (← q r"parallel (a,b) (c,d) <=>
     ((FST a - FST b) * (SND c - SND d) = (SND a - SND b) * (FST c - FST d))"))
  "|- forall a b c d.        parallel (a,b) (c,d) <=>        (FST a - FST b) * (SND c - SND d) = (SND a - SND b) * (FST c - FST d)"

private def parallel : thm := kept "parallel"

-- grobner_examples.ml 436
#eval keepThm "grobner_examples.32 perpendicular" "perpendicular" (do
  new_definition
   (← q r"perpendicular (a,b) (c,d) <=>
     ((FST a - FST b) * (FST c - FST d) + (SND a - SND b) * (SND c - SND d) =
      &0)"))
  "|- forall a b c d.        perpendicular (a,b) (c,d) <=>        (FST a - FST b) * (FST c - FST d) + (SND a - SND b) * (SND c - SND d) =        &0"

private def perpendicular : thm := kept "perpendicular"

-- grobner_examples.ml 441
#eval keepThm "grobner_examples.33 oncircle_with_diagonal" "oncircle_with_diagonal" (do
  new_definition
   (← q r"oncircle_with_diagonal a (b,c) = perpendicular (b,a) (c,a)"))
  "|- forall b c a. oncircle_with_diagonal a (b,c) <=> perpendicular (b,a) (c,a)"

private def oncircle_with_diagonal : thm := kept "oncircle_with_diagonal"

-- grobner_examples.ml 444
#eval keepThm "grobner_examples.34 length" "length" (do
  new_definition
   (← q r"length (a,b) = sqrt((FST a - FST b) pow 2 + (SND a - SND b) pow 2)"))
  "|- forall a b.        length (a,b) = sqrt ((FST a - FST b) pow 2 + (SND a - SND b) pow 2)"

private def length : thm := kept "length"

-- grobner_examples.ml 447
#eval keepThm "grobner_examples.35 lengths_eq" "lengths_eq" (do
  new_definition
   (← q r"lengths_eq (a,b) (c,d) <=>
        ((FST a - FST b) pow 2 + (SND a - SND b) pow 2 =
         (FST c - FST d) pow 2 + (SND c - SND d) pow 2)"))
  "|- forall a b c d.        lengths_eq (a,b) (c,d) <=>        (FST a - FST b) pow 2 + (SND a - SND b) pow 2 =        (FST c - FST d) pow 2 + (SND c - SND d) pow 2"

private def lengths_eq : thm := kept "lengths_eq"

-- grobner_examples.ml 452
#eval keepThm "grobner_examples.36 is_midpoint" "is_midpoint" (do
  new_definition
   (← q r"is_midpoint b (a,c) <=>
     (&2 * FST b = FST a + FST c) /\
     (&2 * SND b = SND a + SND c)"))
  "|- forall b a c.        is_midpoint b (a,c) <=>        &2 * FST b = FST a + FST c /\\ &2 * SND b = SND a + SND c"

private def is_midpoint : thm := kept "is_midpoint"

/- ------------------------------------------------------------------------- -/
/- Chou isn't explicit about this.                                           -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 461
#eval keepThm "grobner_examples.37 is_intersection" "is_intersection" (do
  new_definition
   (← q r"is_intersection p (a,b) (c,d) <=>
      collinear a p b /\ collinear c p d"))
  "|- forall a b c p d.        is_intersection p (a,b) (c,d) <=> collinear a p b /\\ collinear c p d"

private def is_intersection : thm := kept "is_intersection"

/- ------------------------------------------------------------------------- -/
/- This is used in some degenerate conditions. See Chou, p18.                -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 469
#eval keepThm "grobner_examples.38 isotropic" "isotropic" (do
  new_definition
   (← q r"isotropic (a,b) = perpendicular (a,b) (a,b)"))
  "|- forall a b. isotropic (a,b) <=> perpendicular (a,b) (a,b)"

private def isotropic : thm := kept "isotropic"

/- ------------------------------------------------------------------------- -/
/- This increases degree, but sometimes makes complex assertion useful.      -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 476
#eval keepThm "grobner_examples.39 distinctpairs" "distinctpairs" (do
  new_definition
   (← q r"distinctpairs pprs <=>
     ~(ITLIST (\(a,b) pr. ((FST a - FST b) pow 2 + (SND a - SND b) pow 2) * pr)
              pprs (&1) = &0)"))
  "|- forall pprs.        distinctpairs pprs <=>        ~(ITLIST          (\\(a,b) pr. ((FST a - FST b) pow 2 + (SND a - SND b) pow 2) * pr)          pprs          (&1) =          &0)"

private def distinctpairs : thm := kept "distinctpairs"

/- ------------------------------------------------------------------------- -/
/- Simple tactic to remove defined concepts and expand coordinates.          -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 485
#eval show IO Unit from do
  let EXPAND_COORDS_TAC : HolCore.Tactics.tactic ←
    IO.ofExcept (← (do
      let complex2_ty ← ExceptT.mk (HolCore.Parser.parse_type "real#real")
      pure fun (asl, w) =>
        (let fvs := HolCore.Lib.filter (fun v => type_of v == complex2_ty) (frees w)
         MAP_EVERY (fun v => SPEC_TAC (v, v)) fvs THEN
         GEN_REWRITE_TAC HolLight.DEPTH_CONV [FORALL_PAIR_THM, EXISTS_PAIR_THM] THEN
         REPEAT GEN_TAC) (asl, w) : ExceptT String IO HolCore.Tactics.tactic).run)
  HolToplevel.keepPut "ComplexGrobnerExamplesTest.EXPAND_COORDS_TAC" EXPAND_COORDS_TAC

private def EXPAND_COORDS_TAC : HolCore.Tactics.tactic :=
  HolToplevel.keepGet "ComplexGrobnerExamplesTest.EXPAND_COORDS_TAC"

-- grobner_examples.ml 493 (prints with invented type variables: its statement is checked)
#eval show IO Unit from do
  let r ← (do
    prove
     ((← q r"(\(x,y). P x y) (a,b) = P a b"),
      CONV_TAC (HolLight.LAND_CONV GEN_BETA_CONV) THEN REFL_TAC) : ExceptT String IO thm).run
  match r with
  | .error e => IO.println s!"grobner_examples.41 PAIR_BETA_THM -> MISMATCH failed: {e}"
  | .ok th =>
    HolTest.CommonTest.stmtOK "grobner_examples.41 PAIR_BETA_THM" th
      r"(\(x,y). P x y) (a,b) = P a b"
    HolToplevel.keepPut "ComplexGrobnerExamplesTest.PAIR_BETA_THM" th

private def PAIR_BETA_THM : thm := kept "PAIR_BETA_THM"

-- grobner_examples.ml 497
#eval show IO Unit from do
  let GEOM_TAC : HolCore.Tactics.tactic :=
    EXPAND_COORDS_TAC THEN
    GEN_REWRITE_TAC HolLight.TOP_DEPTH_CONV
     [collinear, parallel, perpendicular, oncircle_with_diagonal,
      length, lengths_eq, is_midpoint, is_intersection, distinctpairs,
      isotropic, Session.listDefs.ITLIST, PAIR_BETA_THM, BETA_THM, PAIR_EQ, FST, SND]
  HolToplevel.keepPut "ComplexGrobnerExamplesTest.GEOM_TAC" GEOM_TAC

private def GEOM_TAC : HolCore.Tactics.tactic :=
  HolToplevel.keepGet "ComplexGrobnerExamplesTest.GEOM_TAC"

/- ------------------------------------------------------------------------- -/
/- Centroid (Chou, example 142).                                             -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 508
#eval thm' "grobner_examples.43 CENTROID" (do
  time prove
   ((← q r"is_midpoint d (b,c) /\
   is_midpoint e (a,c) /\
   is_midpoint f (a,b) /\
   is_intersection m (b,e) (a,d)
   ==> collinear c f m"),
    GEOM_TAC THEN CONV_TAC (cv GROBNER_REAL_ARITH)))
  "|- is_midpoint d (b,c) /\\    is_midpoint e (a,c) /\\    is_midpoint f (a,b) /\\    is_intersection m (b,e) (a,d)    ==> collinear c f m"

/- ------------------------------------------------------------------------- -/
/- Gauss's theorem (Chou, example 15).                                       -/
/- ------------------------------------------------------------------------- -/

-- grobner_examples.ml 520
#eval thm' "grobner_examples.44 GAUSS" (do
  time prove
   ((← q r"collinear x a0 a3 /\
   collinear x a1 a2 /\
   collinear y a2 a3 /\
   collinear y a1 a0 /\
   is_midpoint m1 (a1,a3) /\
   is_midpoint m2 (a0,a2) /\
   is_midpoint m3 (x,y)
   ==> collinear m1 m2 m3"),
    GEOM_TAC THEN CONV_TAC (cv GROBNER_REAL_ARITH)))
  "|- collinear x a0 a3 /\\    collinear x a1 a2 /\\    collinear y a2 a3 /\\    collinear y a1 a0 /\\    is_midpoint m1 (a1,a3) /\\    is_midpoint m2 (a0,a2) /\\    is_midpoint m3 (x,y)    ==> collinear m1 m2 m3"

/- ------------------------------------------------------------------------- -/
/- Simson's theorem (Chou, example 288).                                     -/
/- ------------------------------------------------------------------------- -/

/- grobner_examples.ml 535-589 (three SIMSON proofs, "all hideously slow")
   are inside a comment in the .ml file. -/

end T

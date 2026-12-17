/- File: HolTest/PythagoreanTest.lean
Runtime test suite: Library/pythagorean.ml (HolLibrary/Pythagorean.lean, wired by
SessionLibrary/Pythagorean.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Library/pythagorean.ml"`, then `string_of_thm`, newlines joined).
tools/pythagoreandiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 9 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionLibrary.Pythagorean

open HolCore.Kernel HolTest.CommonTest

#eval SessionLibrary.Pythagorean.ensurePythagorean

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "SUM_ODD_SQUARES_NOT_SQUARE" SessionLibrary.Pythagorean.«SUM_ODD_SQUARES_NOT_SQUARE»
  "|- forall a b c. ODD a /\\ ODD b ==> ~(a EXP 2 + b EXP 2 = c EXP 2)"
#eval thm' "PYTHAGOREAN_TRIPLE_PRIMITIVE" SessionLibrary.Pythagorean.«PYTHAGOREAN_TRIPLE_PRIMITIVE»
  "|- forall a b c.        coprime (a,b) /\\ ODD a /\\ a EXP 2 + b EXP 2 = c EXP 2        ==> (exists m n.                 coprime (m,n) /\\                 (ODD m <=> EVEN n) /\\                 a + n EXP 2 = m EXP 2 /\\                 b = 2 * m * n /\\                 c = m EXP 2 + n EXP 2)"
#eval thm' "PYTHAGOREAN_TRIPLE_CONVERSE" SessionLibrary.Pythagorean.«PYTHAGOREAN_TRIPLE_CONVERSE»
  "|- forall a m n.        a + n EXP 2 = m EXP 2        ==> a EXP 2 + (2 * m * n) EXP 2 = (m EXP 2 + n EXP 2) EXP 2"
#eval thm' "PYTHAGOREAN_TRIPLE" SessionLibrary.Pythagorean.«PYTHAGOREAN_TRIPLE»
  "|- forall a b c.        a EXP 2 + b EXP 2 = c EXP 2 <=>        (exists k m n.             n <= m /\\             (a = k * (m EXP 2 - n EXP 2) /\\ b = k * 2 * m * n \\/              a = k * 2 * m * n /\\ b = k * (m EXP 2 - n EXP 2)) /\\             c = k * (m EXP 2 + n EXP 2))"
#eval thm' "FERMAT_QUARTIC_DESCENT_STEP" SessionLibrary.Pythagorean.«FERMAT_QUARTIC_DESCENT_STEP»
  "|- forall x y z.        coprime (x,y) /\\ ~(x = 0) /\\ ~(y = 0) /\\ x EXP 4 + y EXP 4 = z EXP 2        ==> (exists a b c.                 ~(a = 0) /\\ ~(b = 0) /\\ a EXP 4 + b EXP 4 = c EXP 2 /\\ c < z)"
#eval thm' "FERMAT_QUARTIC" SessionLibrary.Pythagorean.«FERMAT_QUARTIC»
  "|- forall x y z. x EXP 4 + y EXP 4 = z EXP 2 ==> x = 0 \\/ y = 0"
#eval thm' "FERMAT_QUARTIC_INT" SessionLibrary.Pythagorean.«FERMAT_QUARTIC_INT»
  "|- forall x y z. x pow 4 + y pow 4 = z pow 2 ==> x = &0 \\/ y = &0"
#eval thm' "FLT4" SessionLibrary.Pythagorean.«FLT4»
  "|- forall x y z. x EXP 4 + y EXP 4 = z EXP 4 ==> x = 0 \\/ y = 0"
#eval thm' "FLT4_INT" SessionLibrary.Pythagorean.«FLT4_INT»
  "|- forall x y z. x pow 4 + y pow 4 = z pow 4 ==> x = &0 \\/ y = &0"

end T

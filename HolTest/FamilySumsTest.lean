/- File: HolTest/FamilySumsTest.lean
Runtime test suite: Multivariate/family_sums.ml (HolMultiLib/FamilySums.lean, wired by
SessionMultiLib/FamilySums.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Multivariate/family_sums.ml"`, then `string_of_thm`, newlines joined).
tools/familysumsdiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionMultiLib.FamilySums

open HolCore.Kernel HolTest.CommonTest

#eval SessionMultiLib.FamilySums.ensureFamilySums

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "family_sums" SessionMultiLib.FamilySums.«family_sums»
  "|- forall s f l.        (f family_sums l) s <=>        (forall e.             &0 < e             ==> (exists t.                      FINITE t /\\                      t SUBSET s /\\                      (forall u.                           FINITE u /\\ t SUBSET u /\\ u SUBSET s                           ==> dist (vsum u f,l) < e)))"
#eval thm' "FAMILY_SUMS_TRIVIAL" SessionMultiLib.FamilySums.«FAMILY_SUMS_TRIVIAL»
  "|- forall f. (f family_sums vec 0) {}"
#eval thm' "FAMILY_SUM_0" SessionMultiLib.FamilySums.«FAMILY_SUM_0»
  "|- forall s. family_sum s (\\x. vec 0) = vec 0"
#eval thm' "FAMILY_SUMS_RESTRICT" SessionMultiLib.FamilySums.«FAMILY_SUMS_RESTRICT»
  "|- forall s f l.        ((\\x. if x IN s then f x else vec 0) family_sums l) (:A) <=>        (f family_sums l) s"
#eval thm' "FAMILY_SUMMABLE_LINEAR" SessionMultiLib.FamilySums.«FAMILY_SUMMABLE_LINEAR»
  "|- forall s f h.        family_summable s f /\\ linear h ==> family_summable s (\\x. h (f x))"
#eval thm' "FAMILY_SUMS_COMPLEX_RMUL" SessionMultiLib.FamilySums.«FAMILY_SUMS_COMPLEX_RMUL»
  "|- forall s f l c.        (f family_sums l) s ==> ((\\x. f x * c) family_sums l * c) s"
#eval thm' "FAMILY_SUMMABLE_RE" SessionMultiLib.FamilySums.«FAMILY_SUMMABLE_RE»
  "|- forall s f.        family_summable s f ==> family_summable s (\\x. lift (Re (f x)))"
#eval thm' "FAMILY_SUMMABLE_NORM" SessionMultiLib.FamilySums.«FAMILY_SUMMABLE_NORM»
  "|- forall s f.        family_summable s (\\x. lift (norm (f x))) <=> family_summable s f"
#eval thm' "FAMILY_SUMMABLE_COUNTABLE_SUPPORT" SessionMultiLib.FamilySums.«FAMILY_SUMMABLE_COUNTABLE_SUPPORT»
  "|- forall s f.        family_summable s f ==> COUNTABLE {x | x IN s /\\ ~(f x = vec 0)}"
#eval thm' "FAMILY_SUM_UNION" SessionMultiLib.FamilySums.«FAMILY_SUM_UNION»
  "|- forall s t f.        family_summable s f /\\ family_summable t f /\\ DISJOINT s t        ==> family_sum (s UNION t) f = family_sum s f + family_sum t f"
#eval thm' "FAMILY_SUMS_FIBRES_FINITE" SessionMultiLib.FamilySums.«FAMILY_SUMS_FIBRES_FINITE»
  "|- forall p s f k.        family_summable s f /\\ FINITE k        ==> (f family_sums vsum k (\\i. family_sum {x | x IN s /\\ p x = i} f))            {x | x IN s /\\ p x IN k}"
#eval thm' "FAMILY_SUMMABLE_ROW" SessionMultiLib.FamilySums.«FAMILY_SUMMABLE_ROW»
  "|- forall s t f i.        family_summable (s CROSS t) f /\\ i IN s        ==> family_summable t (\\j. f (i,j))"
#eval thm' "FAMILY_SUMMABLE_COMPARISON_SERIES" SessionMultiLib.FamilySums.«FAMILY_SUMMABLE_COMPARISON_SERIES»
  "|- forall s f g.        summable s (\\n. lift (g n)) /\\        (forall n. n IN s ==> norm (f n) <= g n)        ==> family_summable s f"
#eval thm' "FINITE_INT_BOUNDED" SessionMultiLib.FamilySums.«FINITE_INT_BOUNDED»
  "|- forall t. FINITE t ==> (exists N. forall i. i IN t ==> abs i <= &N)"
#eval thm' "SYMMETRIC_SUMS_CMUL" SessionMultiLib.FamilySums.«SYMMETRIC_SUMS_CMUL»
  "|- forall s f c l.        (f symmetric_sums l) s ==> ((\\i. c % f i) symmetric_sums c % l) s"
#eval thm' "SYMMETRIC_SUMS_SERIES" SessionMultiLib.FamilySums.«SYMMETRIC_SUMS_SERIES»
  "|- forall f l.        (f symmetric_sums l) (:int) <=>        ((\\k. if k = 0 then f (&0) else f (&k) + f (-- &k)) sums l) (from 0)"
#eval thm' "FAMILY_PRODUCTS_UNIQUE" SessionMultiLib.FamilySums.«FAMILY_PRODUCTS_UNIQUE»
  "|- forall s f z z'.        (f family_products z) s /\\ (f family_products z') s ==> z = z'"
#eval thm' "FAMILY_MULTIPLIABLE_EQ" SessionMultiLib.FamilySums.«FAMILY_MULTIPLIABLE_EQ»
  "|- forall s f h.        (forall x. x IN s ==> f x = h x) /\\ family_multipliable s f        ==> family_multipliable s h"
#eval thm' "FAMILY_MULTIPLIABLE_CAUCHY" SessionMultiLib.FamilySums.«FAMILY_MULTIPLIABLE_CAUCHY»
  "|- forall s f.        family_multipliable s f <=>        (forall e.             &0 < e             ==> (exists t.                      FINITE t /\\                      t SUBSET s /\\                      (forall u.                           FINITE u /\\ t SUBSET u /\\ u SUBSET s                           ==> dist (cproduct u f,cproduct t f) < e)))"
#eval thm' "FAMILY_PRODUCTS_SEQUENTIALLY" SessionMultiLib.FamilySums.«FAMILY_PRODUCTS_SEQUENTIALLY»
  "|- forall s f z u.        (f family_products z) s /\\        (forall n. FINITE (u n) /\\ u n SUBSET s /\\ u n SUBSET u (n + 1)) /\\        (forall x. x IN s ==> (exists n. x IN u n))        ==> ((\\n. cproduct (u n) f) --> z) sequentially"

end T

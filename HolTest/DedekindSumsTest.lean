/- File: HolTest/DedekindSumsTest.lean
Runtime test suite: Library/dedekind_sums.ml (HolLibrary/DedekindSums.lean, wired by
SessionLibrary/DedekindSums.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Library/dedekind_sums.ml"`, then `string_of_thm`, newlines joined).
tools/dedekindsumsdiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionLibrary.DedekindSums

open HolCore.Kernel HolTest.CommonTest

#eval SessionLibrary.DedekindSums.ensureDedekindSums

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "dedekind_saw" SessionLibrary.DedekindSums.«dedekind_saw»
  "|- forall x. dedekind_saw x = (if frac x = &0 then &0 else frac x - &1 / &2)"
#eval thm' "DEDEKIND_SAW_INT" SessionLibrary.DedekindSums.«DEDEKIND_SAW_INT»
  "|- forall n. dedekind_saw (real_of_int n) = &0"
#eval thm' "DEDEKIND_SAW_1" SessionLibrary.DedekindSums.«DEDEKIND_SAW_1»
  "|- dedekind_saw (&1) = &0"
#eval thm' "DEDEKIND_SAW_ADD_NUM" SessionLibrary.DedekindSums.«DEDEKIND_SAW_ADD_NUM»
  "|- forall x n. dedekind_saw (x + &n) = dedekind_saw x"
#eval thm' "REAL_ABS_DEDEKIND_SAW_LT_HALF" SessionLibrary.DedekindSums.«REAL_ABS_DEDEKIND_SAW_LT_HALF»
  "|- forall x. abs (dedekind_saw x) < &1 / &2"
#eval thm' "dedekind_sum" SessionLibrary.DedekindSums.«dedekind_sum»
  "|- forall h k.        dedekind_sum h k =        sum {r | r < k}        (\\r. dedekind_saw (&r / &k) * dedekind_saw (real_of_int h * &r / &k))"
#eval thm' "DEDEKIND_SUM_0_LEFT" SessionLibrary.DedekindSums.«DEDEKIND_SUM_0_LEFT»
  "|- forall k. dedekind_sum (&0) k = &0"
#eval thm' "DEDEKIND_SUM_CONG" SessionLibrary.DedekindSums.«DEDEKIND_SUM_CONG»
  "|- forall h h' k. (h == h') (mod &k) ==> dedekind_sum h k = dedekind_sum h' k"
#eval thm' "SUM_MUL_MOD_PERMUTE" SessionLibrary.DedekindSums.«SUM_MUL_MOD_PERMUTE»
  "|- forall f h k.        coprime (h,k)        ==> sum {r | r < k} (\\r. f ((h * r) MOD k)) = sum {r | r < k} f"
#eval thm' "DEDEKIND_SUM_INVERSE_EQ" SessionLibrary.DedekindSums.«DEDEKIND_SUM_INVERSE_EQ»
  "|- forall h h' k.        (h * h' == 1) (mod k) ==> dedekind_sum (&h') k = dedekind_sum (&h) k"
#eval thm' "DEDEKIND_SUM_NUM_SUB_1" SessionLibrary.DedekindSums.«DEDEKIND_SUM_NUM_SUB_1»
  "|- forall k. dedekind_sum (&k - &1) k = --dedekind_sum (&1) k"
#eval thm' "DEDEKIND_SAW_MUL_NUM_DIV" SessionLibrary.DedekindSums.«DEDEKIND_SAW_MUL_NUM_DIV»
  "|- forall h r k.        ~(k = 0)        ==> dedekind_saw (&h * &r / &k) =            &h * &r / &k - &((h * r) DIV k) - &1 / &2 +            (if (h * r) MOD k = 0 then &1 / &2 else &0)"
#eval thm' "DEDEKIND_SUM_SWAP_COUNT" SessionLibrary.DedekindSums.«DEDEKIND_SUM_SWAP_COUNT»
  "|- forall h k.        0 < h /\\ 0 < k /\\ coprime (h,k)        ==> &2 * sum (1..k - 1) (\\i. &i * &((h * i) DIV k)) =            (&h - &1) * &k * (&k - &1) -            sum (1..h - 1) (\\j. &((k * j) DIV h) * &((k * j) DIV h)) -            sum (1..h - 1) (\\j. &((k * j) DIV h))"
#eval thm' "DEDEKIND_SUM_RECIPROCITY_ALT" SessionLibrary.DedekindSums.«DEDEKIND_SUM_RECIPROCITY_ALT»
  "|- forall h k.        0 < h /\\ 0 < k /\\ coprime (h,k)        ==> &12 * &h * &k * (dedekind_sum (&h) k + dedekind_sum (&k) h) =            &h pow 2 + &k pow 2 - &3 * &h * &k + &1"
#eval thm' "DEDEKIND_SUM_1_3" SessionLibrary.DedekindSums.«DEDEKIND_SUM_1_3»
  "|- dedekind_sum (&1) 3 = &1 / &18"
#eval thm' "DEDEKIND_SUM_3_5" SessionLibrary.DedekindSums.«DEDEKIND_SUM_3_5»
  "|- dedekind_sum (&3) 5 = &0"
#eval thm' "DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME" SessionLibrary.DedekindSums.«DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME»
  "|- forall h k.        0 < k /\\ coprime (h,&k)        ==> ((exists t. &12 * &k * dedekind_sum h k = &3 * real_of_int t) <=>             ~(3 divides k))"
#eval thm' "DEDEKIND_SUM_JACOBI_MOD_8" SessionLibrary.DedekindSums.«DEDEKIND_SUM_JACOBI_MOD_8»
  "|- forall h k.        ODD k /\\ coprime (h,k)        ==> (exists t.                 &12 * &k * dedekind_sum (&h) k =                 &k +                 &1 - &2 * real_of_int (jacobi (h,k)) +                 &8 * real_of_int t)"
#eval thm' "RADEMACHER_PHI_BASE" SessionLibrary.DedekindSums.«RADEMACHER_PHI_BASE»
  "|- forall a d.        real_of_int (a + d) / &1 - &12 * dedekind_sum d 1 =        real_of_int a + real_of_int d"
#eval thm' "RADEMACHER_PHI_CONG_3" SessionLibrary.DedekindSums.«RADEMACHER_PHI_CONG_3»
  "|- forall c a b d.        0 < c /\\ a * d - b * &c = &1        ==> (exists m.                 real_of_int (a + d) / &c - &12 * dedekind_sum d c =                 real_of_int ((a + d) * &c - b * d * (&c pow 2 - &1) + &3 * m))"

end T

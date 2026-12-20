/- File: HolTest/QSeriesTest.lean
Runtime test suite: Multivariate/qseries.ml (HolMultiLib/QSeries.lean, wired by
SessionMultiLib/QSeries.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Multivariate/qseries.ml"`, then `string_of_thm`, newlines joined).
tools/qseriesdiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionMultiLib.QSeries

open HolCore.Kernel HolTest.CommonTest

#eval SessionMultiLib.QSeries.ensureQSeries

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "CSIN_PRODUCT_UNIFORM" SessionMultiLib.QSeries.«CSIN_PRODUCT_UNIFORM»
  "|- forall s e.        bounded s /\\ &0 < e        ==> eventually            (\\n.                 forall z.                     z IN s                     ==> norm                         (z *                          cproduct (1..n)                          (\\m. Cx (&1) - (z / Cx (pi * &m)) pow 2) -                          csin z) <                         e)            sequentially"
#eval thm' "CSIN_PI_EQ_0" SessionMultiLib.QSeries.«CSIN_PI_EQ_0»
  "|- forall w. csin (Cx pi * w) = Cx (&0) <=> (exists n. integer n /\\ w = Cx n)"
#eval thm' "CCOT_PI_CEXP" SessionMultiLib.QSeries.«CCOT_PI_CEXP»
  "|- forall w.        ~(csin (Cx pi * w) = Cx (&0))        ==> Cx pi * ccos (Cx pi * w) / csin (Cx pi * w) =            --(Cx pi * ii) *            (Cx (&1) +             Cx (&2) *             cexp (Cx (&2) * Cx pi * ii * w) /             (Cx (&1) - cexp (Cx (&2) * Cx pi * ii * w)))"
#eval thm' "CCOT_PI_UPPER_HALFPLANE_SERIES" SessionMultiLib.QSeries.«CCOT_PI_UPPER_HALFPLANE_SERIES»
  "|- forall w.        &0 < Im w        ==> ((\\n. cexp (Cx (&2) * Cx pi * ii * w) pow n) sums             (ii * ccos (Cx pi * w) / csin (Cx pi * w) - Cx (&1)) / Cx (&2))            (from 1)"
#eval thm' "HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP" SessionMultiLib.QSeries.«HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP»
  "|- forall s k w.        &0 < Im w        ==> ((\\w.                  infsum s                  (\\n. Cx (&n) pow k * cexp (Cx (&2) * Cx pi * ii * w) pow n)) has_complex_derivative             Cx (&2) *             Cx pi *             ii *             infsum s             (\\n. Cx (&n) pow (k + 1) * cexp (Cx (&2) * Cx pi * ii * w) pow n))            (at w)"
#eval thm' "SUMMABLE_INV_POW_SHIFT_PAIR" SessionMultiLib.QSeries.«SUMMABLE_INV_POW_SHIFT_PAIR»
  "|- forall k w.        1 <= k        ==> summable (from 1)            (\\n. inv ((w + Cx (&n)) pow k) + inv ((w - Cx (&n)) pow k))"
#eval thm' "INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS" SessionMultiLib.QSeries.«INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS»
  "|- forall w.        ~(csin (Cx pi * w) = Cx (&0))        ==> ((\\n. inv ((w + Cx (&n)) pow 2) + inv ((w - Cx (&n)) pow 2)) sums             Cx pi pow 2 / csin (Cx pi * w) pow 2 - inv (w pow 2))            (from 1)"
#eval thm' "INV_CSIN_PI_POW_2_FAMILY_SUMS" SessionMultiLib.QSeries.«INV_CSIN_PI_POW_2_FAMILY_SUMS»
  "|- forall w.        ~(csin (Cx pi * w) = Cx (&0))        ==> ((\\n. inv ((w + Cx (real_of_int n)) pow 2)) family_sums             Cx pi pow 2 / csin (Cx pi * w) pow 2)            (:int)"
#eval thm' "SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE" SessionMultiLib.QSeries.«SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE»
  "|- forall w.        ((\\n.              inv (w + Cx (real_of_int n)) -              inv (w + Cx (real_of_int (n + &1)))) symmetric_sums         Cx (&0))        (:int)"
#eval thm' "FAMILY_SUM_INV_POW_LINEAR_INVERSION" SessionMultiLib.QSeries.«FAMILY_SUM_INV_POW_LINEAR_INVERSION»
  "|- forall k z c.        2 <= k /\\ ~(z = Cx (&0))        ==> family_sum (:int)            (\\d.                 inv                 ((Cx (real_of_int c) * --inv z + Cx (real_of_int d)) pow k)) =            z pow k *            family_sum (:int)            (\\d.                 inv ((Cx (real_of_int d) * z + Cx (real_of_int (--c))) pow k))"
#eval thm' "LAMBERT_SERIES_DIVISORS" SessionMultiLib.QSeries.«LAMBERT_SERIES_DIVISORS»
  "|- forall a q.        norm q < &1 /\\ summable (from 1) (\\m. lift (norm (a m * q pow m)))        ==> ((\\n. vsum {d | d divides n} a * q pow n) sums             infsum (from 1) (\\m. a m * q pow m / (Cx (&1) - q pow m)))            (from 1)"
#eval thm' "LAMBERT_SERIES_DIVISOR_SUM" SessionMultiLib.QSeries.«LAMBERT_SERIES_DIVISOR_SUM»
  "|- forall k q.        norm q < &1        ==> ((\\n. Cx (&(divisor_sum k n)) * q pow n) sums             infsum (from 1)             (\\m. Cx (&m) pow k * q pow m / (Cx (&1) - q pow m)))            (from 1)"
#eval thm' "LAMBERT_SERIES_MOBIUS" SessionMultiLib.QSeries.«LAMBERT_SERIES_MOBIUS»
  "|- forall q.        norm q < &1        ==> ((\\m. Cx (mobius m) * q pow m / (Cx (&1) - q pow m)) sums q)            (from 1)"
#eval thm' "LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS" SessionMultiLib.QSeries.«LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS»
  "|- forall a b q B.        norm q < &1 /\\        summable (from 1) (\\m. lift (norm (a m * q pow m))) /\\        (forall c. 1 <= c ==> norm (b c) <= B)        ==> ((\\c. b c * infsum (from 1) (\\m. a m * q pow c pow m)) sums             family_sum (from 1 CROSS from 1)             (\\x. a (FST x) * b (SND x) * q pow (FST x * SND x)))            (from 1) /\\            ((\\n. vsum {d | d divides n} (\\d. a d * b (n DIV d)) * q pow n) sums             family_sum (from 1 CROSS from 1)             (\\x. a (FST x) * b (SND x) * q pow (FST x * SND x)))            (from 1)"
#eval thm' "SUMMABLE_NORM_CLOG" SessionMultiLib.QSeries.«SUMMABLE_NORM_CLOG»
  "|- forall f s.        summable s (\\n. lift (norm (f n - Cx (&1))))        ==> summable s (\\n. lift (norm (clog (f n))))"
#eval thm' "EULER_FUNCTION_PRODUCT" SessionMultiLib.QSeries.«EULER_FUNCTION_PRODUCT»
  "|- forall q.        norm q < &1        ==> ((\\n. cproduct (1..n) (\\m. Cx (&1) - q pow m)) -->             euler_function q)            sequentially"
#eval thm' "EULER_FUNCTION_0" SessionMultiLib.QSeries.«EULER_FUNCTION_0»
  "|- euler_function (Cx (&0)) = Cx (&1)"
#eval thm' "EULER_FUNCTION_POS" SessionMultiLib.QSeries.«EULER_FUNCTION_POS»
  "|- forall q. real q /\\ norm q < &1 ==> &0 < Re (euler_function q)"
#eval thm' "COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION" SessionMultiLib.QSeries.«COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION»
  "|- forall q. norm q < &1 ==> euler_function complex_differentiable at q"
#eval thm' "CONTINUOUS_ON_EULER_FUNCTION" SessionMultiLib.QSeries.«CONTINUOUS_ON_EULER_FUNCTION»
  "|- euler_function continuous_on ball (Cx (&0),&1)"

end T

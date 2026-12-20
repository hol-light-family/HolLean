/- File: HolTest/PoissonSummationTest.lean
Runtime test suite: Multivariate/poisson_summation.ml (HolMultiLib/PoissonSummation.lean, wired by
SessionMultiLib/PoissonSummation.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Multivariate/poisson_summation.ml"`, then `string_of_thm`, newlines joined).
tools/poissonsummationdiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionMultiLib.PoissonSummation

open HolCore.Kernel HolTest.CommonTest

#eval SessionMultiLib.PoissonSummation.ensurePoissonSummation

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "REALLIM_CESARO" SessionMultiLib.PoissonSummation.«REALLIM_CESARO»
  "|- forall a l m k.        (a ---> l) sequentially        ==> ((\\n. inv (&n + k) * sum (m..n) a) ---> l) sequentially"
#eval thm' "REAL_SUMMABLE_INV_ONE_PLUS_SQUARE" SessionMultiLib.PoissonSummation.«REAL_SUMMABLE_INV_ONE_PLUS_SQUARE»
  "|- forall k. real_summable (from k) (\\n. inv (&1 + &n pow 2))"
#eval thm' "INV_ONE_PLUS_SQUARE_SHIFT" SessionMultiLib.PoissonSummation.«INV_ONE_PLUS_SQUARE_SHIFT»
  "|- forall x y.        inv (&1 + (x + y) pow 2) <= (&2 + &2 * x pow 2) * inv (&1 + y pow 2)"
#eval thm' "QUADRATIC_DECAY_SHIFT_BOUND" SessionMultiLib.PoissonSummation.«QUADRATIC_DECAY_SHIFT_BOUND»
  "|- forall f C.        (forall x. abs (f x) <= C / (&1 + x pow 2))        ==> &0 <= C /\\            (forall r x y.                 abs x <= r                 ==> abs (f (x + y)) <=                     (&2 * C * (&1 + r pow 2)) * inv (&1 + y pow 2))"
#eval thm' "ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY" SessionMultiLib.PoissonSummation.«ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY»
  "|- forall f C.        f real_measurable_on (:real) /\\        (forall x. abs (f x) <= C / (&1 + x pow 2))        ==> f absolutely_real_integrable_on (:real)"
#eval thm' "PERIODIZATION_CONTINUOUS" SessionMultiLib.PoissonSummation.«PERIODIZATION_CONTINUOUS»
  "|- forall f C.        f real_continuous_on (:real) /\\        (forall x. abs (f x) <= C / (&1 + x pow 2))        ==> (exists g.                 g real_continuous_on (:real) /\\                 (forall x. g (x + &1) = g x) /\\                 (forall x.                      ((\\n. f (x + &n) + f (x - (&n + &1))) real_sums g x)                      (from 0)))"
#eval thm' "PERIODIZATION_INTEGRAL" SessionMultiLib.PoissonSummation.«PERIODIZATION_INTEGRAL»
  "|- forall f g C i.        (forall x. abs (f x) <= C / (&1 + x pow 2)) /\\        (forall x.             ((\\n. f (x + &n) + f (x - (&n + &1))) real_sums g x) (from 0)) /\\        (f has_real_integral i) (:real)        ==> (g has_real_integral i) (real_interval [--(&1 / &2),&1 / &2])"
#eval thm' "FOURIER_COSINE_SERIES_UNIT_PERIOD" SessionMultiLib.PoissonSummation.«FOURIER_COSINE_SERIES_UNIT_PERIOD»
  "|- forall g l.        g real_continuous_on (:real) /\\        (forall x. g (x + &1) = g x) /\\        ((\\k.              real_integral (real_interval [--(&1 / &2),&1 / &2])              (\\x. g x * cos (&2 * pi * &k * x))) real_sums         l)        (from 1)        ==> g (&0) =            real_integral (real_interval [--(&1 / &2),&1 / &2]) g + &2 * l"
#eval thm' "POISSON_SUMMATION_EXPLICIT" SessionMultiLib.PoissonSummation.«POISSON_SUMMATION_EXPLICIT»
  "|- forall f C a c.        f real_continuous_on (:real) /\\        (forall x. abs (f x) <= C / (&1 + x pow 2)) /\\        (forall k.             ((\\x. f x * cos (&2 * pi * &k * (x - a))) has_real_integral c k)             (:real)) /\\        real_summable (from 1) c        ==> ((\\n. f (a + &n) + f (a - (&n + &1))) real_sums             c 0 + &2 * real_infsum (from 1) c)            (from 0)"
#eval thm' "POISSON_SUMMATION" SessionMultiLib.PoissonSummation.«POISSON_SUMMATION»
  "|- forall f C a.        f real_continuous_on (:real) /\\        (forall x. abs (f x) <= C / (&1 + x pow 2)) /\\        real_summable (from 1)        (\\k. real_integral (:real) (\\x. f x * cos (&2 * pi * &k * (x - a))))        ==> ((\\n. f (a + &n) + f (a - (&n + &1))) real_sums             real_integral (:real) f +             &2 *             real_infsum (from 1)             (\\k.                  real_integral (:real)                  (\\x. f x * cos (&2 * pi * &k * (x - a)))))            (from 0)"
#eval thm' "GAUSSIAN_HLINE_DECAY" SessionMultiLib.PoissonSummation.«GAUSSIAN_HLINE_DECAY»
  "|- forall c y e.        &0 < c /\\ &0 < e        ==> (exists B.                 forall z.                     B <= abs (Re z) /\\ abs (Im z) <= y                     ==> norm (cexp (--(Cx c * z pow 2))) < e)"
#eval thm' "GAUSSIAN_HLINE_LIMITS" SessionMultiLib.PoissonSummation.«GAUSSIAN_HLINE_LIMITS»
  "|- forall c w.        &0 < c        ==> ((\\x. cexp (--(Cx c * (Cx x + w) pow 2))) --> Cx (&0))            at_posinfinity /\\            ((\\x. cexp (--(Cx c * (Cx x + w) pow 2))) --> Cx (&0))            at_neginfinity"
#eval thm' "GAUSSIAN_MOMENT_COMPLEX_SHIFT" SessionMultiLib.PoissonSummation.«GAUSSIAN_MOMENT_COMPLEX_SHIFT»
  "|- forall c w.        &0 < c        ==> ((\\x.                  (Cx (drop x) + w) *                  cexp (--(Cx c * (Cx (drop x) + w) pow 2))) has_integral             Cx (&0))            (:real^1)"
#eval thm' "GAUSSIAN_INTEGRAL_COMPLEX_SHIFT" SessionMultiLib.PoissonSummation.«GAUSSIAN_INTEGRAL_COMPLEX_SHIFT»
  "|- forall c w.        &0 < c        ==> ((\\x. cexp (--(Cx c * (Cx (drop x) + w) pow 2))) has_integral             Cx (sqrt (pi / c)))            (:real^1)"
#eval thm' "GAUSSIAN_FOURIER_INTEGRALS" SessionMultiLib.PoissonSummation.«GAUSSIAN_FOURIER_INTEGRALS»
  "|- forall t k.        &0 < t        ==> ((\\x. exp (--(pi * t * x pow 2)) * cos (&2 * pi * k * x)) has_real_integral             exp (--(pi * k pow 2 / t)) / sqrt t)            (:real) /\\            ((\\x. exp (--(pi * t * x pow 2)) * sin (&2 * pi * k * x)) has_real_integral             &0)            (:real) /\\            ((\\x. x * exp (--(pi * t * x pow 2)) * sin (&2 * pi * k * x)) has_real_integral             k / t * exp (--(pi * k pow 2 / t)) / sqrt t)            (:real) /\\            ((\\x. x * exp (--(pi * t * x pow 2)) * cos (&2 * pi * k * x)) has_real_integral             &0)            (:real)"
#eval thm' "GAUSSIAN_FOURIER_TRANSFORM" SessionMultiLib.PoissonSummation.«GAUSSIAN_FOURIER_TRANSFORM»
  "|- forall t k.        &0 < t        ==> ((\\x. exp (--(pi * t * x pow 2)) * cos (&2 * pi * k * x)) has_real_integral             exp (--(pi * k pow 2 / t)) / sqrt t)            (:real)"
#eval thm' "GAUSSIAN_SHIFT_INTEGRALS" SessionMultiLib.PoissonSummation.«GAUSSIAN_SHIFT_INTEGRALS»
  "|- forall t k a.        &0 < t        ==> ((\\x. exp (--(pi * t * x pow 2)) * cos (&2 * pi * k * (x - a))) has_real_integral             cos (&2 * pi * k * a) * exp (--(pi * k pow 2 / t)) / sqrt t)            (:real) /\\            ((\\x.                  x * exp (--(pi * t * x pow 2)) * cos (&2 * pi * k * (x - a))) has_real_integral             sin (&2 * pi * k * a) *             k / t *             exp (--(pi * k pow 2 / t)) / sqrt t)            (:real)"
#eval thm' "GAUSSIAN_MOMENT_DECAY" SessionMultiLib.PoissonSummation.«GAUSSIAN_MOMENT_DECAY»
  "|- forall c x.        &0 < c        ==> abs (x * exp (--(c * x pow 2))) <=            (&1 + &2 / c) pow 2 / (&1 + x pow 2)"
#eval thm' "THETA_INVERSION_EVEN" SessionMultiLib.PoissonSummation.«THETA_INVERSION_EVEN»
  "|- forall t a.        &0 < t        ==> real_summable (from 1)            (\\n. exp (--(pi * &n pow 2 / t)) * cos (&2 * pi * &n * a)) /\\            ((\\n.                  exp (--(pi * t * (&n + a) pow 2)) +                  exp (--(pi * t * (&n + &1 - a) pow 2))) real_sums             inv (sqrt t) *             (&1 +              &2 *              real_infsum (from 1)              (\\n. exp (--(pi * &n pow 2 / t)) * cos (&2 * pi * &n * a))))            (from 0)"
#eval thm' "THETA_INVERSION_ODD" SessionMultiLib.PoissonSummation.«THETA_INVERSION_ODD»
  "|- forall t a.        &0 < t        ==> real_summable (from 1)            (\\n. &n * exp (--(pi * &n pow 2 / t)) * sin (&2 * pi * &n * a)) /\\            ((\\n.                  (&n + a) * exp (--(pi * t * (&n + a) pow 2)) -                  (&n + &1 - a) * exp (--(pi * t * (&n + &1 - a) pow 2))) real_sums             &2 *             inv (t * sqrt t) *             real_infsum (from 1)             (\\n. &n * exp (--(pi * &n pow 2 / t)) * sin (&2 * pi * &n * a)))            (from 0)"

end T

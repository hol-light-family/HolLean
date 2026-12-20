/- File: HolTest/FourierTest.lean
Runtime test suite: 100/fourier.ml (HolMultiLib/Fourier.lean, wired by
SessionMultiLib/Fourier.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "100/fourier.ml"`, then `string_of_thm`, newlines joined).
tools/fourierdiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionMultiLib.Fourier

open HolCore.Kernel HolTest.CommonTest

#eval SessionMultiLib.Fourier.ensureFourier

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "SUM_NUMBERS" SessionMultiLib.Fourier.«SUM_NUMBERS»
  "|- forall n. sum (0..n) (\\r. &r) = (&n * (&n + &1)) / &2"
#eval thm' "SQUARE_INTEGRABLE_NEG_EQ" SessionMultiLib.Fourier.«SQUARE_INTEGRABLE_NEG_EQ»
  "|- forall f s.        (\\x. --f x) square_integrable_on s <=> f square_integrable_on s"
#eval thm' "REAL_CONTINUOUS_IMP_SQUARE_INTEGRABLE" SessionMultiLib.Fourier.«REAL_CONTINUOUS_IMP_SQUARE_INTEGRABLE»
  "|- forall f a b.        f real_continuous_on real_interval [a,b]        ==> f square_integrable_on real_interval [a,b]"
#eval thm' "L2NORM_POW_2" SessionMultiLib.Fourier.«L2NORM_POW_2»
  "|- forall s f.        f square_integrable_on s ==> l2norm s f pow 2 = l2product s f f"
#eval thm' "L2PRODUCT_LADD" SessionMultiLib.Fourier.«L2PRODUCT_LADD»
  "|- forall s f g h.        f square_integrable_on s /\\        g square_integrable_on s /\\        h square_integrable_on s        ==> l2product s (\\x. f x + g x) h = l2product s f h + l2product s g h"
#eval thm' "L2NORM_LMUL" SessionMultiLib.Fourier.«L2NORM_LMUL»
  "|- forall f s c.        f square_integrable_on s        ==> l2norm s (\\x. c * f x) = abs c * l2norm s f"
#eval thm' "SCHWARZ_BOUND" SessionMultiLib.Fourier.«SCHWARZ_BOUND»
  "|- forall f s.        real_measurable s /\\ f square_integrable_on s        ==> f absolutely_real_integrable_on s /\\            real_integral s f pow 2 <=            real_measure s * real_integral s (\\x. f x pow 2)"
#eval thm' "HAS_REAL_INTEGRAL_SIN_NX" SessionMultiLib.Fourier.«HAS_REAL_INTEGRAL_SIN_NX»
  "|- forall n.        ((\\x. sin (&n * x)) has_real_integral &0) (real_interval [--pi,pi])"
#eval thm' "trigonometric_set_def" SessionMultiLib.Fourier.«trigonometric_set_def»
  "|- forall n.        trigonometric_set n =        (if n = 0         then \\x. &1 / sqrt (&2 * pi)         else if ODD n              then \\x. sin (&(n DIV 2 + 1) * x) / sqrt pi              else \\x. cos (&(n DIV 2) * x) / sqrt pi)"
#eval thm' "SQUARE_INTEGRABLE_APPROXIMATE_CONTINUOUS_ENDS" SessionMultiLib.Fourier.«SQUARE_INTEGRABLE_APPROXIMATE_CONTINUOUS_ENDS»
  "|- forall f a b e.        f square_integrable_on real_interval [a,b] /\\ a < b /\\ &0 < e        ==> (exists g.                 g real_continuous_on real_interval [a,b] /\\                 g b = g a /\\                 g square_integrable_on real_interval [a,b] /\\                 l2norm (real_interval [a,b]) (\\x. f x - g x) < e)"
#eval thm' "ABSOLUTELY_INTEGRABLE_COS_PRODUCT" SessionMultiLib.Fourier.«ABSOLUTELY_INTEGRABLE_COS_PRODUCT»
  "|- forall f k.        f absolutely_real_integrable_on real_interval [--pi,pi]        ==> (\\x. cos (k * x) * f x) absolutely_real_integrable_on            real_interval [--pi,pi]"
#eval thm' "RIEMANN_LEBESGUE_COS" SessionMultiLib.Fourier.«RIEMANN_LEBESGUE_COS»
  "|- forall f.        f absolutely_real_integrable_on real_interval [--pi,pi]        ==> ((\\n.                  real_integral (real_interval [--pi,pi])                  (\\x. cos (&n * x) * f x)) --->             &0)            sequentially"
#eval thm' "FOURIER_COEFFICIENT_CONST" SessionMultiLib.Fourier.«FOURIER_COEFFICIENT_CONST»
  "|- forall c i.        fourier_coefficient (\\x. c) i =        (if i = 0 then c * sqrt (&2 * pi) else &0)"
#eval thm' "REAL_INTEGRAL_PERIODIC_OFFSET" SessionMultiLib.Fourier.«REAL_INTEGRAL_PERIODIC_OFFSET»
  "|- forall f a b c.        (forall x. f (x + b - a) = f x) /\\        f real_integrable_on real_interval [a,b]        ==> real_integral (real_interval [a,b]) (\\x. f (x + c)) =            real_integral (real_interval [a,b]) f"
#eval thm' "DIRICHLET_KERNEL_CONTINUOUS" SessionMultiLib.Fourier.«DIRICHLET_KERNEL_CONTINUOUS»
  "|- forall n. dirichlet_kernel n real_continuous_on real_interval [--pi,pi]"
#eval thm' "SIMPLE_FOURIER_CONVERGENCE_PERIODIC" SessionMultiLib.Fourier.«SIMPLE_FOURIER_CONVERGENCE_PERIODIC»
  "|- forall f t.        f absolutely_real_integrable_on real_interval [--pi,pi] /\\        (\\x. (f (x + t) - f t) / sin (x / &2)) absolutely_real_integrable_on        real_interval [--pi,pi] /\\        (forall x. f (x + &2 * pi) = f x)        ==> ((\\n.                  sum (0..n)                  (\\k. fourier_coefficient f k * trigonometric_set k t)) --->             f t)            sequentially"
#eval thm' "ABSOLUTELY_REAL_INTEGRABLE_MUL_DIRICHLET_KERNEL_REFLECTED_PART" SessionMultiLib.Fourier.«ABSOLUTELY_REAL_INTEGRABLE_MUL_DIRICHLET_KERNEL_REFLECTED_PART»
  "|- forall f n d c.        f absolutely_real_integrable_on real_interval [--pi,pi] /\\        (forall x. f (x + &2 * pi) = f x) /\\        d <= pi        ==> (\\x. dirichlet_kernel n x * f (t + x)) absolutely_real_integrable_on            real_interval [&0,d] /\\            (\\x. dirichlet_kernel n x * f (t - x)) absolutely_real_integrable_on            real_interval [&0,d] /\\            (\\x. dirichlet_kernel n x * c) absolutely_real_integrable_on            real_interval [&0,d] /\\            (\\x. dirichlet_kernel n x * (f (t + x) + f (t - x))) absolutely_real_integrable_on            real_interval [&0,d] /\\            (\\x. dirichlet_kernel n x * ((f (t + x) + f (t - x)) - c)) absolutely_real_integrable_on            real_interval [&0,d]"
#eval thm' "REAL_INTEGRAL_DIRICHLET_KERNEL_MUL_EXPAND" SessionMultiLib.Fourier.«REAL_INTEGRAL_DIRICHLET_KERNEL_MUL_EXPAND»
  "|- forall f n s.        real_integral s (\\x. dirichlet_kernel n x * f x) =        real_integral s        (\\x. sin ((&n + &1 / &2) * x) / (&2 * sin (x / &2)) * f x)"
#eval thm' "REAL_INTEGRAL_SIN_OVER_X_BOUND" SessionMultiLib.Fourier.«REAL_INTEGRAL_SIN_OVER_X_BOUND»
  "|- forall a b c.        &0 <= a /\\ &0 < c        ==> (\\x. sin (c * x) / x) real_integrable_on real_interval [a,b] /\\            abs (real_integral (real_interval [a,b]) (\\x. sin (c * x) / x)) <=            &4"
#eval thm' "ABSOLUTELY_REAL_INTEGRABLE_MUL_FEJER_KERNEL_REFLECTED" SessionMultiLib.Fourier.«ABSOLUTELY_REAL_INTEGRABLE_MUL_FEJER_KERNEL_REFLECTED»
  "|- forall f n c.        f absolutely_real_integrable_on real_interval [--pi,pi] /\\        (forall x. f (x + &2 * pi) = f x)        ==> (\\x. fejer_kernel n x * f (t + x)) absolutely_real_integrable_on            real_interval [--pi,pi] /\\            (\\x. fejer_kernel n x * f (t - x)) absolutely_real_integrable_on            real_interval [--pi,pi] /\\            (\\x. fejer_kernel n x * c) absolutely_real_integrable_on            real_interval [--pi,pi]"

end T

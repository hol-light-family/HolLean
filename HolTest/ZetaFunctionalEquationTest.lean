/- File: HolTest/ZetaFunctionalEquationTest.lean
Runtime test suite: Multivariate/zeta_functional_equation.ml (HolMultiLib/ZetaFunctionalEquation.lean, wired by
SessionMultiLib/ZetaFunctionalEquation.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Multivariate/zeta_functional_equation.ml"`, then `string_of_thm`, newlines joined).
tools/zetafunctionalequationdiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionMultiLib.ZetaFunctionalEquation

open HolCore.Kernel HolTest.CommonTest

#eval SessionMultiLib.ZetaFunctionalEquation.ensureZetaFunctionalEquation

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "HECKE_FUNCTIONAL_EQUATION" SessionMultiLib.ZetaFunctionalEquation.«HECKE_FUNCTIONAL_EQUATION»
  "|- forall X LA LB A B eps k K r.        X holomorphic_on (:real^2) /\\        ~(eps = Cx (&0)) /\\        FINITE K /\\        LA holomorphic_on (:real^2) DIFF K /\\        LB holomorphic_on (:real^2) DIFF K /\\        (forall u.             r < Re u ==> cgamma u * LA u = X u - A / u - eps * B / (Cx k - u)) /\\        (forall u.             r < Re u             ==> cgamma u * LB u =                 inv eps * (X (Cx k - u) - A / (Cx k - u)) - B / u)        ==> (forall u.                 (forall n. ~(u + Cx (&n) = Cx (&0))) /\\                 (forall n. ~(Cx k - u + Cx (&n) = Cx (&0))) /\\                 ~(u IN K) /\\                 ~(Cx k - u IN K)                 ==> cgamma (Cx k - u) * LB (Cx k - u) =                     inv eps * cgamma u * LA u)"
#eval thm' "REAL_SUMMABLE_QUADRATIC_EXPONENTS" SessionMultiLib.ZetaFunctionalEquation.«REAL_SUMMABLE_QUADRATIC_EXPONENTS»
  "|- forall q a B j x.        ~(q = 0) /\\        (forall n. 1 <= n ==> norm (a n) <= B * &n pow j) /\\        &j + &1 < &2 * x        ==> real_summable (from 1)            (\\n. norm (a n) / (pi * &n pow 2 / &q) rpow x)"
#eval thm' "QUADRATIC_EXPONENT_CPOW" SessionMultiLib.ZetaFunctionalEquation.«QUADRATIC_EXPONENT_CPOW»
  "|- forall q n u.        ~(q = 0) /\\ 1 <= n        ==> inv (Cx (pi * &n pow 2 / &q) cpow u) =            Cx (&q / pi) cpow u * inv (Cx (&n) cpow (Cx (&2) * u))"
#eval thm' "PERIODIC_COSINE_TRANSFORM" SessionMultiLib.ZetaFunctionalEquation.«PERIODIC_COSINE_TRANSFORM»
  "|- forall q c chat.        ~(q = 0) /\\        (forall n.             chat n =             vsum (1..q) (\\r. c r * Cx (cos (&2 * pi * &r * &n / &q))))        ==> (forall n. chat (n + q) = chat n) /\\            (forall n. norm (chat n) <= sum (1..q) (\\r. norm (c r)))"
#eval thm' "ODD_PERIODIC_VSUM_ZERO" SessionMultiLib.ZetaFunctionalEquation.«ODD_PERIODIC_VSUM_ZERO»
  "|- forall q c.        ~(q = 0) /\\        (forall n. c (n + q) = c n) /\\        (forall n. n <= q ==> c (q - n) = --c n)        ==> vsum (1..q) c = Cx (&0)"
#eval thm' "EVEN_PERIODIC_SINE_SUM" SessionMultiLib.ZetaFunctionalEquation.«EVEN_PERIODIC_SINE_SUM»
  "|- forall q c n.        ~(q = 0) /\\        (forall m. c (m + q) = c m) /\\        (forall m. m <= q ==> c (q - m) = c m)        ==> vsum (1..q) (\\r. c r * Cx (sin (&2 * pi * &r * &n / &q))) =            Cx (&0)"
#eval thm' "THETA_INVERSION_EVEN_RESIDUE" SessionMultiLib.ZetaFunctionalEquation.«THETA_INVERSION_EVEN_RESIDUE»
  "|- forall q r t.        ~(q = 0) /\\ r <= q /\\ &0 < t        ==> real_summable (from 1)            (\\k.                 cos (&2 * pi * &r * &k / &q) *                 exp (--((pi * &k pow 2 / &q) * inv t))) /\\            ((\\m.                  exp (--((pi * &(r + m * q) pow 2 / &q) * t)) +                  exp (--((pi * &(q - r + m * q) pow 2 / &q) * t))) real_sums             inv (sqrt (&q * t)) *             (&1 +              &2 *              real_infsum (from 1)              (\\k.                   cos (&2 * pi * &r * &k / &q) *                   exp (--((pi * &k pow 2 / &q) * inv t)))))            (from 0)"
#eval thm' "DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN" SessionMultiLib.ZetaFunctionalEquation.«DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN»
  "|- forall q c chat s.        ~(q = 0) /\\        (forall n. c (n + q) = c n) /\\        (forall n. n <= q ==> c (q - n) = c n) /\\        (forall n.             chat n =             vsum (1..q) (\\r. c r * Cx (cos (&2 * pi * &r * &n / &q)))) /\\        (forall n. ~(s = --Cx (&(2 * n)))) /\\        (forall n. ~(s = Cx (&(2 * n + 1))))        ==> cgamma ((Cx (&1) - s) / Cx (&2)) *            Cx (&q / pi) cpow ((Cx (&1) - s) / Cx (&2)) *            dirichlet_lfunction q chat (Cx (&1) - s) =            Cx (sqrt (&q)) *            cgamma (s / Cx (&2)) *            Cx (&q / pi) cpow (s / Cx (&2)) *            dirichlet_lfunction q c s"
#eval thm' "RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT" SessionMultiLib.ZetaFunctionalEquation.«RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT»
  "|- forall s.        (forall n. ~(s = Cx (&n)))        ==> riemann_zeta s =            Cx (&2) cpow s *            Cx pi cpow (s - Cx (&1)) *            csin (Cx pi * s / Cx (&2)) *            cgamma (Cx (&1) - s) *            riemann_zeta (Cx (&1) - s)"
#eval thm' "RIEMANN_ZETA_EQ_0_RE_NEG" SessionMultiLib.ZetaFunctionalEquation.«RIEMANN_ZETA_EQ_0_RE_NEG»
  "|- forall s.        Re s < &0        ==> (riemann_zeta s = Cx (&0) <=>             (exists n. 1 <= n /\\ s = --Cx (&(2 * n))))"
#eval thm' "DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_ODD" SessionMultiLib.ZetaFunctionalEquation.«DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_ODD»
  "|- forall q c chat s.        ~(q = 0) /\\        (forall n. c (n + q) = c n) /\\        (forall n. n <= q ==> c (q - n) = --c n) /\\        (forall n.             chat n =             vsum (1..q) (\\r. c r * Cx (sin (&2 * pi * &r * &n / &q)))) /\\        (forall n. ~(s = --Cx (&(2 * n + 1)))) /\\        (forall n. ~(s = Cx (&(2 * n + 2))))        ==> cgamma ((Cx (&2) - s) / Cx (&2)) *            Cx (&q / pi) cpow ((Cx (&2) - s) / Cx (&2)) *            dirichlet_lfunction q chat (Cx (&1) - s) =            Cx (sqrt (&q)) *            cgamma ((s + Cx (&1)) / Cx (&2)) *            Cx (&q / pi) cpow ((s + Cx (&1)) / Cx (&2)) *            dirichlet_lfunction q c s"
#eval thm' "DIRICHLET_LFUNCTION_NEG_ODD" SessionMultiLib.ZetaFunctionalEquation.«DIRICHLET_LFUNCTION_NEG_ODD»
  "|- forall q c m.        ~(q = 0) /\\        (forall n. c (n + q) = c n) /\\        (forall n. n <= q ==> c (q - n) = --c n)        ==> dirichlet_lfunction q c (--Cx (&(2 * m + 1))) = Cx (&0)"
#eval thm' "DIRICHLET_LFUNCTION_0_EVEN" SessionMultiLib.ZetaFunctionalEquation.«DIRICHLET_LFUNCTION_0_EVEN»
  "|- forall q c.        ~(q = 0) /\\ (forall n. n <= q ==> c (q - n) = c n)        ==> dirichlet_lfunction q c (Cx (&0)) = --(c q / Cx (&2))"
#eval thm' "REAL_SUMS_ZETA_EVEN" SessionMultiLib.ZetaFunctionalEquation.«REAL_SUMS_ZETA_EVEN»
  "|- forall n.        1 <= n        ==> ((\\k. inv (&k pow (2 * n))) real_sums             -- &1 pow (n + 1) *             &2 pow (2 * n - 1) *             pi pow (2 * n) *             bernoulli (2 * n) (&0) / &(FACT (2 * n)))            (from 1)"
#eval thm' "RIEMANN_ZETA_4" SessionMultiLib.ZetaFunctionalEquation.«RIEMANN_ZETA_4»
  "|- riemann_zeta (Cx (&4)) = Cx (pi pow 4 / &90)"
#eval thm' "RIEMANN_XI_RE_POS" SessionMultiLib.ZetaFunctionalEquation.«RIEMANN_XI_RE_POS»
  "|- forall s.        &0 < Re s        ==> riemann_xi s =            s / Cx (&2) *            Cx pi cpow --(s / Cx (&2)) *            cgamma (s / Cx (&2)) *            ((s - Cx (&1)) * (riemann_zeta s - inv (s - Cx (&1))) + Cx (&1))"
#eval thm' "RIEMANN_XI" SessionMultiLib.ZetaFunctionalEquation.«RIEMANN_XI»
  "|- forall s.        (forall n. ~(s = --Cx (&(2 * n)))) /\\ ~(s = Cx (&1))        ==> riemann_xi s =            s *            (s - Cx (&1)) / Cx (&2) *            Cx pi cpow --(s / Cx (&2)) *            cgamma (s / Cx (&2)) *            riemann_zeta s"
#eval thm' "HOLOMORPHIC_ON_RIEMANN_XI" SessionMultiLib.ZetaFunctionalEquation.«HOLOMORPHIC_ON_RIEMANN_XI»
  "|- riemann_xi holomorphic_on (:real^2)"
#eval thm' "RIEMANN_XI_0" SessionMultiLib.ZetaFunctionalEquation.«RIEMANN_XI_0»
  "|- riemann_xi (Cx (&0)) = Cx (&1 / &2)"
#eval thm' "REAL_RIEMANN_XI" SessionMultiLib.ZetaFunctionalEquation.«REAL_RIEMANN_XI»
  "|- forall s. real s ==> real (riemann_xi s)"

end T

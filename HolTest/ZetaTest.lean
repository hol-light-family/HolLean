/- File: HolTest/ZetaTest.lean
Runtime test suite: Multivariate/zeta.ml (HolMultiLib/Zeta.lean, wired by
SessionMultiLib/Zeta.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Multivariate/zeta.ml"`, then `string_of_thm`, newlines joined).
tools/zetadiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionMultiLib.Zeta

open HolCore.Kernel HolTest.CommonTest

#eval SessionMultiLib.Zeta.ensureZeta

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "NORM_CPOW_OFFSET_LE" SessionMultiLib.Zeta.«NORM_CPOW_OFFSET_LE»
  "|- forall a z x y.        &0 <= Re a /\\ Re z <= &0 /\\ &0 < y /\\ y <= x        ==> norm ((a + Cx x) cpow z) <=            exp (pi / &2 * abs (Im z)) * y rpow Re z"
#eval thm' "ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW" SessionMultiLib.Zeta.«ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW»
  "|- forall a z k u v.        &0 < Re a /\\ &0 <= drop u        ==> (\\x. Cx (bernoulli k (frac (drop x))) * (a + Cx (drop x)) cpow z) absolutely_integrable_on            interval [u,v]"
#eval thm' "HURWITZ_ZETA_EM_UNIFORM" SessionMultiLib.Zeta.«HURWITZ_ZETA_EM_UNIFORM»
  "|- forall p a s0.        &0 < Re a /\\ &1 - &2 * &p < Re s0        ==> (exists d l.                 &0 < d /\\                 (forall s. s IN cball (s0,d) ==> &1 - &2 * &p < Re s) /\\                 (forall e.                      &0 < e                      ==> (exists N.                               forall n s.                                   N <= n /\\ s IN cball (s0,d)                                   ==> dist (hurwitz_zeta_em p a s n,l s) < e)))"
#eval thm' "HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE" SessionMultiLib.Zeta.«HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE»
  "|- forall a.        &0 < Re a        ==> (\\s. hurwitz_zeta a s - inv (s - Cx (&1))) holomorphic_on            (:real^2)"
#eval thm' "HURWITZ_ZETA_POLE" SessionMultiLib.Zeta.«HURWITZ_ZETA_POLE»
  "|- forall a.        &0 < Re a        ==> ((\\s. (s - Cx (&1)) * hurwitz_zeta a s) --> Cx (&1))            (at (Cx (&1)))"
#eval thm' "HURWITZ_ZETA_0" SessionMultiLib.Zeta.«HURWITZ_ZETA_0»
  "|- forall a. &0 < Re a ==> hurwitz_zeta a (Cx (&0)) = Cx (&1) / Cx (&2) - a"
#eval thm' "riemann_zeta" SessionMultiLib.Zeta.«riemann_zeta»
  "|- forall s. riemann_zeta s = hurwitz_zeta (Cx (&1)) s"
#eval thm' "CONTINUOUS_ON_RIEMANN_ZETA" SessionMultiLib.Zeta.«CONTINUOUS_ON_RIEMANN_ZETA»
  "|- forall t. ~(Cx (&1) IN t) ==> riemann_zeta continuous_on t"
#eval thm' "RIEMANN_ZETA_NEG_NUM_ALT" SessionMultiLib.Zeta.«RIEMANN_ZETA_NEG_NUM_ALT»
  "|- forall m.        1 <= m        ==> riemann_zeta (--Cx (&m)) =            --Cx (bernoulli (m + 1) (&0) / &(m + 1))"
#eval thm' "CNJ_RIEMANN_ZETA" SessionMultiLib.Zeta.«CNJ_RIEMANN_ZETA»
  "|- forall s. cnj (riemann_zeta s) = riemann_zeta (cnj s)"
#eval thm' "DIRICHLET_LFUNCTION_HURWITZ" SessionMultiLib.Zeta.«DIRICHLET_LFUNCTION_HURWITZ»
  "|- forall d c s.        ~(s = Cx (&1))        ==> dirichlet_lfunction d c s =            vsum (1..d) (\\r. c r * hurwitz_zeta (Cx (&r / &d)) s) /            Cx (&d) cpow s"
#eval thm' "HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE" SessionMultiLib.Zeta.«HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE»
  "|- forall d c.        ~(d = 0)        ==> (\\s.                 dirichlet_lfunction d c s -                 vsum (1..d) c / Cx (&d) * inv (s - Cx (&1))) holomorphic_on            (:real^2)"
#eval thm' "HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM" SessionMultiLib.Zeta.«HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM»
  "|- forall d c t.        ~(d = 0) /\\ vsum (1..d) c = Cx (&0)        ==> dirichlet_lfunction d c holomorphic_on t"
#eval thm' "CNJ_DIRICHLET_LFUNCTION" SessionMultiLib.Zeta.«CNJ_DIRICHLET_LFUNCTION»
  "|- forall d c s.        ~(d = 0)        ==> cnj (dirichlet_lfunction d c s) =            dirichlet_lfunction d (\\n. cnj (c n)) (cnj s)"
#eval thm' "DIRICHLET_LFUNCTION_SUB" SessionMultiLib.Zeta.«DIRICHLET_LFUNCTION_SUB»
  "|- forall d c c' s.        dirichlet_lfunction d (\\n. c n - c' n) s =        dirichlet_lfunction d c s - dirichlet_lfunction d c' s"
#eval thm' "VSUM_MULTIPLES" SessionMultiLib.Zeta.«VSUM_MULTIPLES»
  "|- forall f p d.        ~(p = 0)        ==> vsum (1..p * d) (\\n. if p divides n then f n else vec 0) =            vsum (1..d) (\\r. f (p * r))"
#eval thm' "RIEMANN_ZETA_NUM_GE_1" SessionMultiLib.Zeta.«RIEMANN_ZETA_NUM_GE_1»
  "|- forall k. 2 <= k ==> &1 <= Re (riemann_zeta (Cx (&k)))"
#eval thm' "DIRICHLET_SERIES_MUL" SessionMultiLib.Zeta.«DIRICHLET_SERIES_MUL»
  "|- forall a b s.        real_summable (from 1) (\\n. norm (a n / Cx (&n) cpow s)) /\\        real_summable (from 1) (\\n. norm (b n / Cx (&n) cpow s))        ==> real_summable (from 1)            (\\n.                 norm                 (vsum {d | d divides n} (\\d. a d * b (n DIV d)) /                  Cx (&n) cpow s)) /\\            ((\\n.                  vsum {d | d divides n} (\\d. a d * b (n DIV d)) /                  Cx (&n) cpow s) sums             infsum (from 1) (\\n. a n / Cx (&n) cpow s) *             infsum (from 1) (\\n. b n / Cx (&n) cpow s))            (from 1)"
#eval thm' "EULER_PRODUCT_FINITE" SessionMultiLib.Zeta.«EULER_PRODUCT_FINITE»
  "|- forall u P.        (forall m n. coprime (m,n) ==> u (m * n) = u m * u n) /\\        u 1 = Cx (&1) /\\        real_summable (from 1) (\\n. norm (u n)) /\\        FINITE P /\\        (forall p. p IN P ==> prime p)        ==> (u family_sums cproduct P (\\p. infsum (from 0) (\\r. u (p EXP r))))            {n | ~(n = 0) /\\ (forall p. prime p /\\ p divides n ==> p IN P)}"
#eval thm' "DIRICHLET_SERIES_ABSCONV_IMP_BOUND" SessionMultiLib.Zeta.«DIRICHLET_SERIES_ABSCONV_IMP_BOUND»
  "|- forall a c.        real_summable (from 1) (\\m. norm (a m / Cx (&m) cpow Cx c))        ==> (exists B. forall m. 1 <= m ==> norm (a m) <= B * &m rpow c)"

end T

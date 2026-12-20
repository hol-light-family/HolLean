/- File: HolTest/MellinTest.lean
Runtime test suite: Multivariate/mellin.ml (HolMultiLib/Mellin.lean, wired by
SessionMultiLib/Mellin.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Multivariate/mellin.ml"`, then `string_of_thm`, newlines joined).
tools/mellindiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionMultiLib.Mellin

open HolCore.Kernel HolTest.CommonTest

#eval SessionMultiLib.Mellin.ensureMellin

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "CONTINUOUS_ON_CX_DROP_CPOW" SessionMultiLib.Mellin.«CONTINUOUS_ON_CX_DROP_CPOW»
  "|- forall w. (\\t. Cx (drop t) cpow w) continuous_on {t | &0 < drop t}"
#eval thm' "HAS_INTEGRAL_CPOW_UNIT_INTERVAL" SessionMultiLib.Mellin.«HAS_INTEGRAL_CPOW_UNIT_INTERVAL»
  "|- forall z.        &0 < Re z        ==> ((\\t. Cx (drop t) cpow (z - Cx (&1))) has_integral inv z)            (interval [vec 0,vec 1])"
#eval thm' "ABSOLUTELY_INTEGRABLE_MELLIN_EXP" SessionMultiLib.Mellin.«ABSOLUTELY_INTEGRABLE_MELLIN_EXP»
  "|- forall c z.        &0 < c /\\ &0 < Re z        ==> (\\t. Cx (drop t) cpow (z - Cx (&1)) * cexp (--Cx (c * drop t))) absolutely_integrable_on            {t | &0 <= drop t}"
#eval thm' "SUMMABLE_EXP_SERIES" SessionMultiLib.Mellin.«SUMMABLE_EXP_SERIES»
  "|- forall c l s t.        real_summable s (\\n. norm (c n) * exp (--(l n * t)))        ==> summable s (\\n. c n * cexp (--Cx (l n * t)))"
#eval thm' "MELLIN_EXP_SERIES" SessionMultiLib.Mellin.«MELLIN_EXP_SERIES»
  "|- forall c l s z.        (forall n. n IN s ==> &0 < l n) /\\        &0 < Re z /\\        real_summable s (\\n. norm (c n) / l n rpow Re z)        ==> (\\t.                 Cx (drop t) cpow (z - Cx (&1)) *                 infsum s (\\n. c n * cexp (--Cx (l n * drop t)))) absolutely_integrable_on            {t | &0 <= drop t} /\\            ((\\t.                  Cx (drop t) cpow (z - Cx (&1)) *                  infsum s (\\n. c n * cexp (--Cx (l n * drop t)))) has_integral             cgamma z * infsum s (\\n. c n / Cx (l n) cpow z))            {t | &0 <= drop t}"
#eval thm' "MELLIN_TAIL_MAJORANT" SessionMultiLib.Mellin.«MELLIN_TAIL_MAJORANT»
  "|- forall C c b.        &0 < c        ==> (exists h.                 h integrable_on {t | &1 <= drop t} /\\                 (forall f w t.                      norm (f t) <= C * exp (--(c * t)) /\\                      Re w <= b /\\                      &1 <= t                      ==> norm (Cx t cpow w * f t) <= drop (h (lift t))))"
#eval thm' "HOLOMORPHIC_ON_MELLIN_TAIL" SessionMultiLib.Mellin.«HOLOMORPHIC_ON_MELLIN_TAIL»
  "|- forall f C c p s.        (\\t. f (drop t)) measurable_on {t | &1 <= drop t} /\\        &0 < c /\\        (forall t. &1 <= t ==> norm (f t) <= C * exp (--(c * t))) /\\        p holomorphic_on s        ==> (\\u.                 integral {t | &1 <= drop t}                 (\\t. Cx (drop t) cpow p u * f (drop t))) holomorphic_on            s"
#eval thm' "HECKE_MELLIN_GEN" SessionMultiLib.Mellin.«HECKE_MELLIN_GEN»
  "|- forall f g A B eps k X.        ~(eps = Cx (&0)) /\\        (\\t. f (drop t)) measurable_on {t | &1 <= drop t} /\\        (\\t. g (drop t)) measurable_on {t | &1 <= drop t} /\\        (exists C c.             &0 < c /\\             (forall t. &1 <= t ==> norm (f t) <= C * exp (--(c * t)))) /\\        (exists C c.             &0 < c /\\             (forall t. &1 <= t ==> norm (g t) <= C * exp (--(c * t)))) /\\        (forall t.             &0 < t ==> f t + A = eps * Cx t cpow --Cx k * (g (inv t) + B)) /\\        (forall u.             X u =             integral {t | &1 <= drop t}             (\\t. Cx (drop t) cpow (u - Cx (&1)) * f (drop t)) +             eps *             integral {t | &1 <= drop t}             (\\t. Cx (drop t) cpow (Cx k - u - Cx (&1)) * g (drop t)))        ==> X holomorphic_on (:real^2) /\\            (forall a b. bounded (IMAGE X {u | a <= Re u /\\ Re u <= b})) /\\            (forall u.                 (A = Cx (&0) \\/ &0 < Re u) /\\ (B = Cx (&0) \\/ k < Re u)                 ==> ((\\t. Cx (drop t) cpow (u - Cx (&1)) * f (drop t)) has_integral                      X u - A / u - eps * B / (Cx k - u))                     {t | &0 <= drop t}) /\\            (forall u.                 (B = Cx (&0) \\/ &0 < Re u) /\\ (A = Cx (&0) \\/ k < Re u)                 ==> ((\\t. Cx (drop t) cpow (u - Cx (&1)) * g (drop t)) has_integral                      inv eps * (X (Cx k - u) - A / (Cx k - u)) - B / u)                     {t | &0 <= drop t})"
#eval thm' "HECKE_MELLIN_SYMMETRIC_EXPLICIT" SessionMultiLib.Mellin.«HECKE_MELLIN_SYMMETRIC_EXPLICIT»
  "|- forall f A k X.        &0 < k /\\        (\\t. f (drop t)) continuous_on {t | &0 < drop t} /\\        (exists C c.             &0 < c /\\             (forall t. &1 <= t ==> norm (f t) <= C * exp (--(c * t)))) /\\        (forall t. &0 < t ==> f t + A = Cx t cpow --Cx k * (f (inv t) + A)) /\\        (forall u.             X u =             integral {t | &1 <= drop t}             (\\t. Cx (drop t) cpow (u - Cx (&1)) * f (drop t)) +             integral {t | &1 <= drop t}             (\\t. Cx (drop t) cpow (Cx k - u - Cx (&1)) * f (drop t)))        ==> X holomorphic_on (:real^2) /\\            (forall a b. bounded (IMAGE X {u | a <= Re u /\\ Re u <= b})) /\\            (forall u. X (Cx k - u) = X u) /\\            (forall u.                 k < Re u                 ==> ((\\t. Cx (drop t) cpow (u - Cx (&1)) * f (drop t)) has_integral                      X u - A / u - A / (Cx k - u))                     {t | &0 <= drop t})"
#eval thm' "NORM_CGAMMA_VERTICAL_STRIP" SessionMultiLib.Mellin.«NORM_CGAMMA_VERTICAL_STRIP»
  "|- forall a b z.        &0 < a /\\ a <= Re z /\\ Re z <= b        ==> norm (cgamma z) <= gamma a + gamma b"
#eval thm' "CGAMMA_DECAY_VERTICAL_STRIP" SessionMultiLib.Mellin.«CGAMMA_DECAY_VERTICAL_STRIP»
  "|- forall a b.        exists C.            forall z.                a <= Re z /\\ Re z <= b /\\ &1 <= abs (Im z)                ==> norm (cgamma z) * (&1 + Im z pow 2) <= C"
#eval thm' "VERTICAL_LINE_INTEGRAL_SHIFT" SessionMultiLib.Mellin.«VERTICAL_LINE_INTEGRAL_SHIFT»
  "|- forall f a b.        a <= b /\\        f continuous_on {s | a <= Re s /\\ Re s <= b} /\\        f holomorphic_on {s | a < Re s /\\ Re s < b} /\\        (\\t. f (Cx a + ii * Cx (drop t))) integrable_on (:real^1) /\\        (\\t. f (Cx b + ii * Cx (drop t))) integrable_on (:real^1) /\\        (forall e.             &0 < e             ==> (exists h.                      forall s.                          a <= Re s /\\ Re s <= b /\\ h <= abs (Im s)                          ==> norm (f s) < e))        ==> integral (:real^1) (\\t. f (Cx a + ii * Cx (drop t))) =            integral (:real^1) (\\t. f (Cx b + ii * Cx (drop t)))"
#eval thm' "VERTICAL_LINE_INTEGRAL_SHIFT_POLES" SessionMultiLib.Mellin.«VERTICAL_LINE_INTEGRAL_SHIFT_POLES»
  "|- forall f g p r k a b.        a <= b /\\        FINITE k /\\        (forall i. i IN k ==> a < Re (p i) /\\ Re (p i) < b) /\\        g continuous_on {s | a <= Re s /\\ Re s <= b} /\\        g holomorphic_on {s | a < Re s /\\ Re s < b} /\\        (forall s.             a <= Re s /\\ Re s <= b /\\ (forall i. i IN k ==> ~(s = p i))             ==> f s = g s + vsum k (\\i. r i / (s - p i))) /\\        (\\t. f (Cx a + ii * Cx (drop t))) integrable_on (:real^1) /\\        (\\t. f (Cx b + ii * Cx (drop t))) integrable_on (:real^1) /\\        (forall e.             &0 < e             ==> (exists h.                      forall s.                          a <= Re s /\\ Re s <= b /\\ h <= abs (Im s)                          ==> norm (f s) < e))        ==> integral (:real^1) (\\t. f (Cx b + ii * Cx (drop t))) -            integral (:real^1) (\\t. f (Cx a + ii * Cx (drop t))) =            Cx (&2 * pi) * vsum k r"
#eval thm' "VERTICAL_STRIP_DECAY" SessionMultiLib.Mellin.«VERTICAL_STRIP_DECAY»
  "|- forall f a b B C D.        a <= b /\\        f continuous_on {s | a <= Re s /\\ Re s <= b} /\\        f holomorphic_on {s | a < Re s /\\ Re s < b} /\\        (forall s.             a <= Re s /\\ Re s <= b ==> norm (f s) <= C * exp (D * abs (Im s))) /\\        (forall s.             Re s = a \\/ Re s = b ==> norm (f s) * (&1 + abs (Im s)) <= B)        ==> (forall e.                 &0 < e                 ==> (exists h.                          forall s.                              a <= Re s /\\ Re s <= b /\\ h <= abs (Im s)                              ==> norm (f s) < e))"
#eval thm' "VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER" SessionMultiLib.Mellin.«VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER»
  "|- forall f a b B C D.        a <= b /\\        f continuous_on {s | a <= Re s /\\ Re s <= b} /\\        f holomorphic_on {s | a < Re s /\\ Re s < b} /\\        (forall s.             a <= Re s /\\ Re s <= b ==> norm (f s) <= C * exp (D * abs (Im s))) /\\        (forall s.             Re s = a \\/ Re s = b ==> norm (f s) * (&1 + Im s pow 2) <= B)        ==> (\\t. f (Cx a + ii * Cx (drop t))) absolutely_integrable_on            (:real^1) /\\            (\\t. f (Cx b + ii * Cx (drop t))) absolutely_integrable_on            (:real^1) /\\            integral (:real^1) (\\t. f (Cx a + ii * Cx (drop t))) =            integral (:real^1) (\\t. f (Cx b + ii * Cx (drop t)))"
#eval thm' "NORM_CGAMMA_EXP_DECAY" SessionMultiLib.Mellin.«NORM_CGAMMA_EXP_DECAY»
  "|- forall n z.        &1 / &2 <= Re z /\\ Re z <= &3 / &2 + &n        ==> norm (cgamma z) <=            &3 *            (norm z + &n + &2) pow (n + 1) *            exp (--(pi / &2) * abs (Im z))"
#eval thm' "ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN" SessionMultiLib.Mellin.«ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN»
  "|- forall x c.        &0 < x /\\ &0 < c        ==> (\\t.                 cgamma (Cx c + ii * Cx (drop t)) *                 Cx x cpow --(Cx c + ii * Cx (drop t))) absolutely_integrable_on            (:real^1)"
#eval thm' "MELLIN_EXP_SERIES_DECAY" SessionMultiLib.Mellin.«MELLIN_EXP_SERIES_DECAY»
  "|- forall c l s x.        (forall n. n IN s ==> &0 < l n) /\\        &0 < x /\\        real_summable s (\\n. norm (c n) / l n rpow x)        ==> (exists B.                 forall z.                     Re z = x                     ==> norm                         (cgamma z * infsum s (\\n. c n / Cx (l n) cpow z)) *                         (&1 + Im z pow 2) <=                         B)"
#eval thm' "HECKE_MELLIN_CONVERSE_GEN" SessionMultiLib.Mellin.«HECKE_MELLIN_CONVERSE_GEN»
  "|- forall a b l m s t X A B e k x.        (forall n. n IN s ==> &0 < l n) /\\        (forall n. n IN t ==> &0 < m n) /\\        &0 < x /\\        k < x /\\        real_summable s (\\n. norm (a n) / l n rpow x) /\\        real_summable t (\\n. norm (b n) / m n rpow x) /\\        X holomorphic_on (:real^2) /\\        (forall u v.             exists C D.                 forall z.                     u <= Re z /\\ Re z <= v                     ==> norm (X z) <= C * exp (D * abs (Im z))) /\\        (forall z.             Re z = x             ==> X z - A / z - e * B / (Cx k - z) =                 cgamma z * infsum s (\\n. a n / Cx (l n) cpow z)) /\\        (forall z.             Re z = x             ==> X (Cx k - z) - A / (Cx k - z) - e * B / z =                 e * cgamma z * infsum t (\\n. b n / Cx (m n) cpow z))        ==> (forall y.                 &0 < y                 ==> infsum s (\\n. a n * cexp (--Cx (l n * y))) + A =                     e *                     Cx y cpow --Cx k *                     (infsum t (\\n. b n * cexp (--Cx (m n * inv y))) + B))"
#eval thm' "HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES" SessionMultiLib.Mellin.«HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES»
  "|- forall a b l La Lb e k c.        &0 < l /\\        &0 < c /\\        real_summable (from 1) (\\n. norm (a n / Cx (&n) cpow Cx c)) /\\        real_summable (from 1) (\\n. norm (b n / Cx (&n) cpow Cx c)) /\\        La holomorphic_on (:real^2) /\\        (forall u v.             exists C D.                 forall s.                     u <= Re s /\\ Re s <= v                     ==> norm (La s) <= C * exp (D * abs (Im s))) /\\        (forall s.             c <= Re s             ==> La s =                 cgamma s *                 infsum (from 1) (\\n. a n / Cx (&n) cpow s) / Cx l cpow s) /\\        (forall s.             c <= Re s             ==> Lb s =                 cgamma s *                 infsum (from 1) (\\n. b n / Cx (&n) cpow s) / Cx l cpow s) /\\        (forall s. La (Cx k - s) = e * Lb s)        ==> (forall y.                 &0 < y                 ==> infsum (from 1) (\\n. a n * cexp (--Cx (l * &n * y))) =                     e *                     Cx y cpow --Cx k *                     infsum (from 1) (\\n. b n * cexp (--Cx (l * &n / y))))"

end T

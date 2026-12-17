/- File: HolTest/SymmetricSumsTest.lean
Runtime test suite: Library/symmetric_sums.ml (HolLibrary/SymmetricSums.lean, wired by
SessionLibrary/SymmetricSums.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Library/symmetric_sums.ml"`, then `string_of_thm`, newlines joined).
tools/symmetricsumsdiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionLibrary.SymmetricSums

open HolCore.Kernel HolTest.CommonTest

#eval SessionLibrary.SymmetricSums.ensureSymmetricSums

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "RING_PRODUCT_ADD_POWERSET" SessionLibrary.SymmetricSums.«RING_PRODUCT_ADD_POWERSET»
  "|- forall r a b s.        FINITE s /\\        (forall i. i IN s ==> a i IN ring_carrier r /\\ b i IN ring_carrier r)        ==> ring_product r s (\\i. ring_add r (a i) (b i)) =            ring_sum r {t | t SUBSET s}            (\\t.                 ring_mul r (ring_product r t a) (ring_product r (s DIFF t) b))"
#eval thm' "RING_SUM_POWERSET_HAS_SIZE" SessionLibrary.SymmetricSums.«RING_SUM_POWERSET_HAS_SIZE»
  "|- forall r s f.        FINITE s        ==> ring_sum r {t | t SUBSET s} f =            ring_sum r (0..CARD s)            (\\k. ring_sum r {t | t SUBSET s /\\ t HAS_SIZE k} f)"
#eval thm' "RING_ESYMM" SessionLibrary.SymmetricSums.«RING_ESYMM»
  "|- forall r s x k. ring_esymm r s x k IN ring_carrier r"
#eval thm' "RING_ESYMM_0" SessionLibrary.SymmetricSums.«RING_ESYMM_0»
  "|- forall r s x. ring_esymm r s x 0 = ring_1 r"
#eval thm' "RING_ESYMM_EMPTY" SessionLibrary.SymmetricSums.«RING_ESYMM_EMPTY»
  "|- forall r x k. ring_esymm r {} x k = (if k = 0 then ring_1 r else ring_0 r)"
#eval thm' "RING_ESYMM_DELETE" SessionLibrary.SymmetricSums.«RING_ESYMM_DELETE»
  "|- forall r s x a k.        FINITE s /\\ a IN s /\\ x a IN ring_carrier r        ==> ring_esymm r s x (SUC k) =            ring_add r (ring_esymm r (s DELETE a) x (SUC k))            (ring_mul r (x a) (ring_esymm r (s DELETE a) x k))"
#eval thm' "RING_ESYMM_CARD" SessionLibrary.SymmetricSums.«RING_ESYMM_CARD»
  "|- forall r s x. FINITE s ==> ring_esymm r s x (CARD s) = ring_product r s x"
#eval thm' "RING_ESYMM_IMAGE" SessionLibrary.SymmetricSums.«RING_ESYMM_IMAGE»
  "|- forall r f x s k.        (forall i j. i IN s /\\ j IN s /\\ f i = f j ==> i = j)        ==> ring_esymm r (IMAGE f s) x k = ring_esymm r s (x o f) k"
#eval thm' "RING_ESYMM_NEG" SessionLibrary.SymmetricSums.«RING_ESYMM_NEG»
  "|- forall r s x k.        FINITE s /\\ (forall i. i IN s ==> x i IN ring_carrier r)        ==> ring_esymm r s (\\i. ring_neg r (x i)) k =            ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)            (ring_esymm r s x k)"
#eval thm' "RING_HOMOMORPHISM_ESYMM" SessionLibrary.SymmetricSums.«RING_HOMOMORPHISM_ESYMM»
  "|- forall r r' f s x k.        ring_homomorphism (r,r') f /\\        FINITE s /\\        (forall i. i IN s ==> x i IN ring_carrier r)        ==> f (ring_esymm r s x k) = ring_esymm r' s (f o x) k"
#eval thm' "RING_PRODUCT_SUB_ESYMM" SessionLibrary.SymmetricSums.«RING_PRODUCT_SUB_ESYMM»
  "|- forall r s x y.        FINITE s /\\        y IN ring_carrier r /\\        (forall i. i IN s ==> x i IN ring_carrier r)        ==> ring_product r s (\\i. ring_sub r y (x i)) =            ring_sum r (0..CARD s)            (\\k.                 ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)                 (ring_mul r (ring_esymm r s x k) (ring_pow r y (CARD s - k))))"
#eval thm' "RING_ESYMM_UNION" SessionLibrary.SymmetricSums.«RING_ESYMM_UNION»
  "|- forall r s t x.        FINITE s /\\        FINITE t /\\        DISJOINT s t /\\        (forall i. i IN s UNION t ==> x i IN ring_carrier r)        ==> (forall k.                 ring_esymm r (s UNION t) x k =                 ring_sum r (0..k)                 (\\j.                      ring_mul r (ring_esymm r s x j)                      (ring_esymm r t x (k - j))))"
#eval thm' "RING_SUM_MUL_ESYMM_DELETE" SessionLibrary.SymmetricSums.«RING_SUM_MUL_ESYMM_DELETE»
  "|- forall r s x.        FINITE s /\\ (forall i. i IN s ==> x i IN ring_carrier r)        ==> (forall k.                 ring_sum r s                 (\\a. ring_mul r (x a) (ring_esymm r (s DELETE a) x k)) =                 ring_mul r (ring_of_num r (SUC k)) (ring_esymm r s x (SUC k)))"
#eval thm' "RING_ESYMM_NEWTON" SessionLibrary.SymmetricSums.«RING_ESYMM_NEWTON»
  "|- forall r s x k.        FINITE s /\\ (forall i. i IN s ==> x i IN ring_carrier r)        ==> ring_mul r (ring_of_num r k) (ring_esymm r s x k) =            ring_sum r (1..k)            (\\i.                 ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))                 (ring_mul r (ring_esymm r s x (k - i))                 (ring_sum r s (\\a. ring_pow r (x a) i))))"
#eval thm' "RING_ESYMM_NEWTON_INV" SessionLibrary.SymmetricSums.«RING_ESYMM_NEWTON_INV»
  "|- forall r s x k.        FINITE s /\\        (forall i. i IN s ==> x i IN ring_carrier r) /\\        ring_unit r (ring_of_num r k)        ==> ring_esymm r s x k =            ring_mul r (ring_inv r (ring_of_num r k))            (ring_sum r (1..k)            (\\i.                 ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))                 (ring_mul r (ring_esymm r s x (k - i))                 (ring_sum r s (\\a. ring_pow r (x a) i)))))"
#eval thm' "RING_ESYMM_NEWTON_UNIQUE" SessionLibrary.SymmetricSums.«RING_ESYMM_NEWTON_UNIQUE»
  "|- forall r s x e m.        FINITE s /\\        (forall i. i IN s ==> x i IN ring_carrier r) /\\        e 0 = ring_1 r /\\        (forall n.             1 <= n /\\ n <= m             ==> e n IN ring_carrier r /\\                 ring_regular r (ring_of_num r n) /\\                 ring_mul r (ring_of_num r n) (e n) =                 ring_sum r (1..n)                 (\\i.                      ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))                      (ring_mul r (e (n - i))                      (ring_sum r s (\\a. ring_pow r (x a) i)))))        ==> (forall n. n <= m ==> e n = ring_esymm r s x n)"
#eval thm' "NSUM_WEIGHTED_TERM_LE" SessionLibrary.SymmetricSums.«NSUM_WEIGHTED_TERM_LE»
  "|- forall w N n i. nsum (1..N) (\\i. i * w i) <= n /\\ i IN 1..N ==> w i <= n"
#eval thm' "RING_EXPONENTIAL_SHIFT" SessionLibrary.SymmetricSums.«RING_EXPONENTIAL_SHIFT»
  "|- forall r f q N n i.        i IN 1..N /\\        i <= n /\\        n <= N /\\        q IN ring_carrier r /\\        (forall m. m <= N ==> f i m IN ring_carrier r) /\\        (forall m.             SUC m <= N             ==> ring_mul r (ring_of_num r (i * SUC m)) (f i (SUC m)) =                 ring_mul r q (f i m))        ==> ring_sum r            {w | (forall j. ~(j IN 1..N) ==> w j = 0) /\\                 nsum (1..N) (\\j. j * w j) = n}            (\\w.                 ring_mul r (ring_of_num r (i * w i))                 (ring_product r (1..N) (\\j. f j (w j)))) =            ring_mul r q            (ring_sum r             {w | (forall j. ~(j IN 1..N) ==> w j = 0) /\\                  nsum (1..N) (\\j. j * w j) = n - i}            (\\w. ring_product r (1..N) (\\j. f j (w j))))"
#eval thm' "RING_EXPONENTIAL_FORMULA" SessionLibrary.SymmetricSums.«RING_EXPONENTIAL_FORMULA»
  "|- forall r q e N.        (forall i.             1 <= i /\\ i <= N             ==> q i IN ring_carrier r /\\ ring_unit r (ring_of_num r i)) /\\        e 0 = ring_1 r /\\        (forall n.             1 <= n /\\ n <= N             ==> e n IN ring_carrier r /\\                 ring_mul r (ring_of_num r n) (e n) =                 ring_sum r (1..n) (\\i. ring_mul r (q i) (e (n - i))))        ==> (forall n.                 n <= N                 ==> e n =                     ring_sum r                     {w | (forall j. ~(j IN 1..N) ==> w j = 0) /\\                          nsum (1..N) (\\j. j * w j) = n}                     (\\w.                          ring_product r (1..N)                          (\\j.                               ring_mul r                               (ring_pow r                                (ring_mul r (ring_inv r (ring_of_num r j))                                (q j))                               (w j))                               (ring_inv r (ring_of_num r (FACT (w j)))))))"
#eval thm' "RING_ESYMM_POWER_SUM_EXPANSION" SessionLibrary.SymmetricSums.«RING_ESYMM_POWER_SUM_EXPANSION»
  "|- forall r s x N.        FINITE s /\\        (forall a. a IN s ==> x a IN ring_carrier r) /\\        (forall i. 1 <= i /\\ i <= N ==> ring_unit r (ring_of_num r i))        ==> (forall n.                 n <= N                 ==> ring_esymm r s x n =                     ring_sum r                     {w | (forall j. ~(j IN 1..N) ==> w j = 0) /\\                          nsum (1..N) (\\j. j * w j) = n}                     (\\w.                          ring_product r (1..N)                          (\\j.                               ring_mul r                               (ring_pow r                                (ring_mul r (ring_inv r (ring_of_num r j))                                (ring_mul r                                 (ring_pow r (ring_neg r (ring_1 r)) (j - 1))                                (ring_sum r s (\\a. ring_pow r (x a) j))))                               (w j))                               (ring_inv r (ring_of_num r (FACT (w j)))))))"

end T

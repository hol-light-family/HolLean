/- File: HolTest/ComplexTest.lean
Runtime test suite: HOL Light's Complex/ library files (complexnumbers.ml,
complex_transc.ml, cpoly.ml, fundamental.ml, quelim.ml, complex_grobner.ml;
HolComplex/, wired by SessionComplex/).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Complex/<file>.ml"`, then `string_of_thm`, newlines joined).
tools/cx<file>diff compares every theorem structurally and as printed, and
the constants and definitions after loading.  Theorems that print with `?NNN`
invented type variables are omitted.  The procedures of quelim.ml,
complex_grobner.ml and complex_real.ml are tested by
HolTest/ComplexQuelimExamplesTest.lean and ComplexGrobnerExamplesTest.lean. -/

import HolTest.CommonTest
import SessionComplex.ComplexNumbers
import SessionComplex.ComplexTransc
import SessionComplex.CPoly
import SessionComplex.Fundamental
import SessionComplex.Quelim
import SessionComplex.ComplexGrobner

open HolCore.Kernel HolTest.CommonTest

#eval SessionComplex.ComplexNumbers.ensureComplexNumbers
#eval SessionComplex.ComplexTransc.ensureComplexTransc
#eval SessionComplex.CPoly.ensureCPoly
#eval SessionComplex.Fundamental.ensureFundamental
#eval SessionComplex.Quelim.ensureQuelim
#eval SessionComplex.ComplexGrobner.ensureComplexGrobner

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

-- ComplexNumbers
#eval thm' "ComplexNumbers.complex_tybij_raw" SessionComplex.ComplexNumbers.«complex_tybij_raw»
  "|- (forall a. complex (coords a) = a) /\\    (forall r. true <=> coords (complex r) = r)"
#eval thm' "ComplexNumbers.COMPLEX_MUL_SYM" SessionComplex.ComplexNumbers.«COMPLEX_MUL_SYM»
  "|- forall x y. x * y = y * x"
#eval thm' "ComplexNumbers.COMPLEX_NEG_LMUL" SessionComplex.ComplexNumbers.«COMPLEX_NEG_LMUL»
  "|- forall x y. --(x * y) = --x * y"
#eval thm' "ComplexNumbers.COMPLEX_ADD_SUB2" SessionComplex.ComplexNumbers.«COMPLEX_ADD_SUB2»
  "|- forall x y. x - (x + y) = --y"
#eval thm' "ComplexNumbers.COMPLEX_POW_MUL" SessionComplex.ComplexNumbers.«COMPLEX_POW_MUL»
  "|- forall x y n. (x * y) pow n = x pow n * y pow n"
#eval thm' "ComplexNumbers.CNJ_INV" SessionComplex.ComplexNumbers.«CNJ_INV»
  "|- forall z. cnj (inv z) = inv (cnj z)"

-- ComplexTransc
#eval thm' "ComplexTransc.csqrt" SessionComplex.ComplexTransc.«csqrt»
  "|- forall z.        csqrt z =        (if Im z = &0         then if &0 <= Re z              then complex (sqrt (Re z),&0)              else complex (&0,sqrt (--Re z))         else complex              (sqrt ((norm z + Re z) / &2),               Im z / abs (Im z) * sqrt ((norm z - Re z) / &2)))"
#eval thm' "ComplexTransc.CEXP_ADD" SessionComplex.ComplexTransc.«CEXP_ADD»
  "|- forall w z. cexp (w + z) = cexp w * cexp z"
#eval thm' "ComplexTransc.ccos" SessionComplex.ComplexTransc.«ccos»
  "|- forall z. ccos z = (cexp (ii * z) + cexp (--ii * z)) / Cx (&2)"
#eval thm' "ComplexTransc.CSIN_ADD" SessionComplex.ComplexTransc.«CSIN_ADD»
  "|- forall w z. csin (w + z) = csin w * ccos z + ccos w * csin z"
#eval thm' "ComplexTransc.CEXP_EULER" SessionComplex.ComplexTransc.«CEXP_EULER»
  "|- forall z. cexp (ii * z) = ccos z + ii * csin z"
#eval thm' "ComplexTransc.clog" SessionComplex.ComplexTransc.«clog»
  "|- forall z. clog z = (@w. cexp w = z /\\ --pi < Im w /\\ Im w <= pi)"

-- CPoly
#eval thm' "CPoly.poly" SessionComplex.CPoly.«poly»
  "|- poly [] x = Cx (&0) /\\ poly (CONS h t) x = h + x * poly t x"
#eval thm' "CPoly.POLY_NEG" SessionComplex.CPoly.«POLY_NEG»
  "|- forall p x. poly (neg p) x = --poly p x"
#eval thm' "CPoly.FINITE_LEMMA" SessionComplex.CPoly.«FINITE_LEMMA»
  "|- forall i N P.        (forall x. P x ==> (exists n. n < N /\\ x = i n))        ==> (exists a. forall x. P x ==> norm x < a)"
#eval thm' "CPoly.POLY_DIVIDES_TRANS" SessionComplex.CPoly.«POLY_DIVIDES_TRANS»
  "|- forall p q r. p divides q /\\ q divides r ==> p divides r"
#eval thm' "CPoly.ORDER_UNIQUE" SessionComplex.CPoly.«ORDER_UNIQUE»
  "|- forall p a n.        ~(poly p = poly []) /\\        [--a; Cx (&1)] exp n divides p /\\        ~([--a; Cx (&1)] exp SUC n divides p)        ==> n = order a p"
#eval thm' "CPoly.POLY_NORMALIZE_ZERO" SessionComplex.CPoly.«POLY_NORMALIZE_ZERO»
  "|- forall p. poly p = poly [] <=> normalize p = []"

-- Fundamental
#eval thm' "Fundamental.SQRT_SOS_LT_1" SessionComplex.Fundamental.«SQRT_SOS_LT_1»
  "|- forall x y. sqrt (x pow 2 + y pow 2) < &1 <=> x pow 2 + y pow 2 < &1"
#eval thm' "Fundamental.REDUCE_POLY_SIMPLE" SessionComplex.Fundamental.«REDUCE_POLY_SIMPLE»
  "|- forall b n.        ~(b = Cx (&0)) /\\ ~(n = 0)        ==> (exists z. norm (Cx (&1) + b * z pow n) < &1)"
#eval thm' "Fundamental.POLY_OFFSET_LEMMA" SessionComplex.Fundamental.«POLY_OFFSET_LEMMA»
  "|- forall a p.        exists b q.            LENGTH q = LENGTH p /\\            (forall x. poly (CONS b q) x = (a + x) * poly p x)"
#eval thm' "Fundamental.BOLZANO_WEIERSTRASS_COMPLEX_DISC" SessionComplex.Fundamental.«BOLZANO_WEIERSTRASS_COMPLEX_DISC»
  "|- forall s r.        (forall n. norm (s n) <= r)        ==> (exists f z.                 subseq f /\\                 (forall e.                      &0 < e                      ==> (exists N.                               forall n. n >= N ==> norm (s (f n) - z) < e)))"
#eval thm' "Fundamental.POLY_MINIMUM_MODULUS" SessionComplex.Fundamental.«POLY_MINIMUM_MODULUS»
  "|- forall p. exists z. forall w. norm (poly p z) <= norm (poly p w)"
#eval thm' "Fundamental.POLY_DECOMPOSE" SessionComplex.Fundamental.«POLY_DECOMPOSE»
  "|- forall p.        ~constant (poly p)        ==> (exists k a q.                 ~(a = Cx (&0)) /\\                 ~(k = 0) /\\                 LENGTH q + k + 1 = LENGTH p /\\                 (forall z.                      poly p z =                      poly p (Cx (&0)) + z pow k * poly (CONS a q) z))"

-- Quelim
#eval thm' "Quelim.NULLSTELLENSATZ_LEMMA" SessionComplex.Quelim.«NULLSTELLENSATZ_LEMMA»
  "|- forall n p q.        (forall x. poly p x = Cx (&0) ==> poly q x = Cx (&0)) /\\        degree p = n /\\        ~(n = 0)        ==> p divides q exp n"
#eval thm' "Quelim.NULLSTELLENSATZ_UNIVARIATE" SessionComplex.Quelim.«NULLSTELLENSATZ_UNIVARIATE»
  "|- forall p q.        (forall x. poly p x = Cx (&0) ==> poly q x = Cx (&0)) <=>        p divides q exp degree p \\/ poly p = poly [] /\\ poly q = poly []"
#eval thm' "Quelim.CONSTANT_DEGREE" SessionComplex.Quelim.«CONSTANT_DEGREE»
  "|- forall p. constant (poly p) <=> degree p = 0"
#eval thm' "Quelim.DIVIDES_DEGREE_LEMMA" SessionComplex.Quelim.«DIVIDES_DEGREE_LEMMA»
  "|- forall n p q.        degree p = n ==> n <= degree (p ** q) \\/ poly (p ** q) = poly []"
#eval thm' "Quelim.DIVIDES_DEGREE" SessionComplex.Quelim.«DIVIDES_DEGREE»
  "|- forall p q. p divides q ==> degree p <= degree q \\/ poly q = poly []"

end T

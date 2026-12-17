/- ========================================================================= -/
/- Pythagorean triples, and Fermat's theorem that the sum of two nonzero     -/
/- fourth powers is not a square (FLT for the exponent 4).                   -/
/- ========================================================================= -/
/- File: HolLibrary/Pythagorean.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Library/pythagorean.ml`, by hand, in file
  order, in the style of HolLibrary/FiniteFields.lean (see there and
  HolMath/Base.lean for the conventions).  pythagorean.ml begins with
  `needs "Library/prime.ml"`; the theorems it uses from it and from the core
  library are supplied via the CoreThms structures (SessionLibrary.Pythagorean
  fills them).  Each section is a bundle (a `structure`) built by a `setup`
  function; SessionLibrary/Pythagorean.lean builds the bundles in order and
  exports every name under its HOL Light name.
-/

import HolLibrary.Prime

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolLibrary.Pythagorean

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD1 ADD_CLAUSES ADD_SYM ARITH ARITH_EQ ARITH_EVEN CONJ_ASSOC COPRIME_EXP2
   COPRIME_ODD_CASES COPRIME_POW COPRIME_SYM DIVIDES_EXP2_REV EVEN_ADD
   EVEN_EXISTS EVEN_EXP EVEN_MULT EVEN_OR_ODD EXP_2 EXP_EQ_0 EXP_EXP EXP_MONO_EQ
   EXP_MONO_LE EXP_ZERO GCD_COPRIME_EXISTS INT_IMAGE INT_NEG_EQ_0 INT_OF_NUM_ADD
   INT_OF_NUM_EQ INT_OF_NUM_POW INT_POW_NEG INT_POW_POW LEFT_IMP_EXISTS_THM
   LE_ADD LE_EXISTS LE_MULT2 LE_REFL LE_SQUARE_REFL LT_NZ MONO_EXISTS MULT_AC
   MULT_CLAUSES MULT_EQ_0 MULT_EXP MULT_SYM NOT_EVEN NOT_ODD ODD_ADD ODD_EXISTS
   ODD_EXP divides num_WF : thm)
  deriving Inhabited

/-- What pythagorean.ml uses from Session besides theorems. -/
structure PythagoreanDeps where
  NUM_RING : term → ExceptT String IO thm
  NUMBER_RULE : term → ExceptT String IO thm
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  ASM_ARITH_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
  INDUCT_TAC : tactic
  NUM_REDUCE_CONV : ioconv  -- calc_num.ml's NUM_REDUCE_CONV
  core1 : CoreThms1

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)

/- ------------------------------------------------------------------------- -/
/- Two parity lemmas; primitive Pythagorean triples; Euclid's formula.       -/
/- (pythagorean.ml 35-198)                                                    -/
/- ------------------------------------------------------------------------- -/

structure Triples where
  -- @@FIELDS
  SUM_ODD_SQUARES_NOT_SQUARE : thm
  PYTHAGOREAN_TRIPLE_PRIMITIVE : thm
  PYTHAGOREAN_TRIPLE_CONVERSE : thm
  PYTHAGOREAN_TRIPLE : thm
  deriving Inhabited

@[nospecialize]
def setupTriples [HolBase] (D : PythagoreanDeps) :
    ExceptT String IO Triples := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, MESON, MESON_TAC, NUMBER_RULE, NUM_RING,
        TAUT, .. } := D
  let { ADD1, ADD_CLAUSES, ADD_SYM, ARITH, ARITH_EQ, COPRIME_EXP2, COPRIME_ODD_CASES,
        COPRIME_POW, COPRIME_SYM, DIVIDES_EXP2_REV, EVEN_ADD, EVEN_EXISTS, EVEN_EXP,
        EVEN_MULT, EVEN_OR_ODD, EXP_2, EXP_EQ_0, EXP_MONO_EQ, EXP_MONO_LE, EXP_ZERO,
        GCD_COPRIME_EXISTS, LEFT_IMP_EXISTS_THM, LE_ADD, LE_EXISTS, LE_REFL,
        MONO_EXISTS, MULT_AC, MULT_CLAUSES, MULT_EXP, MULT_SYM, NOT_EVEN, NOT_ODD,
        ODD_ADD, ODD_EXISTS, ODD_EXP, divides, .. } := D.core1
  -- @@SCOPE END

  -- The sum of two odd squares is 2 modulo 4, so it is not a square.
  let SUM_ODD_SQUARES_NOT_SQUARE ← prove
   r"!a b c:num. ODD a /\ ODD b ==> ~(a EXP 2 + b EXP 2 = c EXP 2)"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [ODD_EXISTS, ADD1] THEN
      DISCH_THEN (CONJUNCTS_THEN2
       (X_CHOOSE_THEN (← q "i:num") SUBST1_TAC) (X_CHOOSE_THEN (← q "j:num") SUBST1_TAC)) THEN
      DISJ_CASES_THEN MP_TAC (← SPEC (← q "c:num") EVEN_OR_ODD) THENL
       [REWRITE_TAC [EVEN_EXISTS] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "k:num") SUBST1_TAC) THEN
        DISCH_THEN (MP_TAC o MATCH_MP (← NUM_RING
         (← q r"(2 * i + 1) EXP 2 + (2 * j + 1) EXP 2 = (2 * k) EXP 2
          ==> 2 * (i EXP 2 + i + j EXP 2 + j) + 1 = 2 * k EXP 2"))) THEN
        DISCH_THEN (MP_TAC o AP_TERM (← q "EVEN")) THEN
        REWRITE_TAC [EVEN_ADD, EVEN_MULT, ARITH],
        DISCH_TAC THEN DISCH_THEN (MP_TAC o AP_TERM (← q "EVEN")) THEN
        REWRITE_TAC [EVEN_ADD, EVEN_EXP, EVEN_MULT, ARITH] THEN
        ASM_REWRITE_TAC [← GSYM NOT_ODD]]))

  let PYTHAGOREAN_TRIPLE_PRIMITIVE ← prove
   r"!a b c:num.
        coprime(a,b) /\ ODD a /\ a EXP 2 + b EXP 2 = c EXP 2
        ==> ?m n. coprime(m,n) /\ (ODD m <=> EVEN n) /\
                  a + n EXP 2 = m EXP 2 /\ b = 2 * m * n /\
                  c = m EXP 2 + n EXP 2"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"EVEN b") MP_TAC THENL
       [REWRITE_TAC [← GSYM NOT_ODD] THEN
        ASM_MESON_TAC [SUM_ODD_SQUARES_NOT_SQUARE],
        GEN_REWRITE_TAC LAND_CONV [EVEN_EXISTS] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "w:num") SUBST_ALL_TAC)] THEN
      SUBGOAL_THEN (← q r"a:num <= c") MP_TAC THENL
       [MATCH_MP_TAC (← MESON [EXP_MONO_LE, (← ARITH_RULE (← q r"~(2 = 0)"))]
         (← q r"a EXP 2 <= c EXP 2 ==> a <= c")) THEN
        FIRST_ASSUM (SUBST1_TAC o SYM) THEN REWRITE_TAC [LE_ADD],
        GEN_REWRITE_TAC LAND_CONV [LE_EXISTS] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "d:num") SUBST_ALL_TAC)] THEN
      SUBGOAL_THEN (← q r"~EVEN a") ASSUME_TAC THENL
       [ASM_REWRITE_TAC [NOT_EVEN], ALL_TAC] THEN
      SUBGOAL_THEN (← q r"EVEN d") MP_TAC THENL
       [FIRST_ASSUM (MP_TAC o AP_TERM (← q "EVEN")) THEN
        ASM_REWRITE_TAC [EVEN_ADD, EVEN_EXP, EVEN_MULT, ARITH] THEN
        CONV_TAC TAUT,
        GEN_REWRITE_TAC LAND_CONV [EVEN_EXISTS] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "u:num") SUBST_ALL_TAC)] THEN
      SUBGOAL_THEN (← q r"u * (a + u) = w EXP 2") ASSUME_TAC THENL
       [UNDISCH_TAC (← q r"a EXP 2 + (2 * w) EXP 2 = (a + 2 * u) EXP 2") THEN
        CONV_TAC NUM_RING,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"coprime(u:num,a + u)") ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [← q r"u * (a + u) = w EXP 2", ← q r"coprime(a,2 * w)"] THEN
        REWRITE_TAC [EXP_2] THEN CONV_TAC NUMBER_RULE,
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "2", ← q "u:num", ← q r"a + u:num", ← q "w:num"] COPRIME_POW) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "n:num") (X_CHOOSE_THEN (← q "m:num")
       (fun th => tactic_of do
          pure (ASSUME_TAC (← CONJUNCT2 th) THEN SUBST_ALL_TAC (← CONJUNCT1 th))))) THEN
      MAP_EVERY EXISTS_TAC [← q "m:num", ← q "n:num"] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC (← q r"coprime(n EXP 2,a + n EXP 2)") THEN
        ASM_REWRITE_TAC [COPRIME_EXP2, ARITH_EQ] THEN MESON_TAC [COPRIME_SYM],
        MP_TAC (← AP_TERM (← q "ODD") (← ASSUME (← q r"a + n EXP 2 = m EXP 2"))) THEN
        REWRITE_TAC [ODD_ADD, ODD_EXP, ARITH_EQ, (← ASSUME (← q r"ODD a")), ← GSYM NOT_ODD] THEN
        CONV_TAC TAUT,
        ASM_REWRITE_TAC [],
        AP_TERM_TAC THEN
        SUBGOAL_THEN (← q r"w EXP 2 = (m * n) EXP 2") MP_TAC THENL
         [UNDISCH_TAC (← q r"n EXP 2 * (a + n EXP 2) = w EXP 2") THEN
          ASM_REWRITE_TAC [MULT_EXP] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
          REWRITE_TAC [MULT_SYM],
          REWRITE_TAC [EXP_MONO_EQ, ARITH_EQ]],
        FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN ARITH_TAC]))

  -- Conversely the three numbers of the formula form a triple.
  let PYTHAGOREAN_TRIPLE_CONVERSE ← prove
   r"!a m n:num.
        a + n EXP 2 = m EXP 2
        ==> a EXP 2 + (2 * m * n) EXP 2 = (m EXP 2 + n EXP 2) EXP 2"
   (CONV_TAC NUM_RING)

  let PYTHAGOREAN_TRIPLE ← prove
   r"!a b c:num.
        a EXP 2 + b EXP 2 = c EXP 2 <=>
        ?k m n. n <= m /\
                (a = k * (m EXP 2 - n EXP 2) /\ b = k * 2 * m * n \/
                 a = k * 2 * m * n /\ b = k * (m EXP 2 - n EXP 2)) /\
                c = k * (m EXP 2 + n EXP 2)"
   (← do
    let lemma ← prove
     r"!u v w h:num.
        coprime(u,v) /\ ODD u /\ u EXP 2 + v EXP 2 = w EXP 2
        ==> ?m n. n <= m /\ u * h = h * (m EXP 2 - n EXP 2) /\
                  v * h = h * 2 * m * n /\ h * w = h * (m EXP 2 + n EXP 2)"
     (← do
      pure (REPEAT GEN_TAC THEN
        DISCH_THEN (MP_TAC o MATCH_MP PYTHAGOREAN_TRIPLE_PRIMITIVE) THEN
        REPEAT (MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
        SUBGOAL_THEN (← q r"n <= m /\ m EXP 2 - n EXP 2 = u") STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC (← MESON [EXP_MONO_LE, (← ARITH_RULE (← q r"~(2 = 0)"))]
             (← q r"n EXP 2 <= m EXP 2 ==> n <= m")),
            ALL_TAC] THEN
          UNDISCH_TAC (← q r"u + n EXP 2 = m EXP 2") THEN ARITH_TAC,
          ASM_REWRITE_TAC [MULT_AC]]))
    pure (REPEAT GEN_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN MP_TAC (← SPECL [← q "a:num", ← q "b:num"] GCD_COPRIME_EXISTS) THEN
        SPEC_TAC (← q r"gcd(a:num,b)", ← q "h:num") THEN GEN_TAC THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "u:num") (X_CHOOSE_THEN (← q "v:num")
         (CONJUNCTS_THEN2 SUBST_ALL_TAC
           (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
        ASM_CASES_TAC (← q r"h = 0") THENL
         [UNDISCH_THEN (← q r"h = 0") SUBST_ALL_TAC THEN
          MAP_EVERY EXISTS_TAC [← q "0", ← q "0", ← q "0"] THEN
          REWRITE_TAC [MULT_CLAUSES, LE_REFL] THEN
          FIRST_X_ASSUM (MP_TAC o SYM o check (is_eq o concl)) THEN
          REWRITE_TAC [MULT_CLAUSES, EXP_ZERO, ARITH_EQ, ADD_CLAUSES, EXP_EQ_0],
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"(h:num) divides c") MP_TAC THENL
         [MATCH_MP_TAC DIVIDES_EXP2_REV THEN EXISTS_TAC (← q "2") THEN
          REWRITE_TAC [ARITH_EQ] THEN
          FIRST_X_ASSUM (SUBST1_TAC o SYM o check (is_eq o concl)) THEN
          REWRITE_TAC [divides] THEN EXISTS_TAC (← q r"u EXP 2 + v EXP 2") THEN
          CONV_TAC NUM_RING,
          GEN_REWRITE_TAC LAND_CONV [divides] THEN
          DISCH_THEN (X_CHOOSE_THEN (← q "w:num") SUBST_ALL_TAC)] THEN
        SUBGOAL_THEN (← q r"u EXP 2 + v EXP 2 = w EXP 2") ASSUME_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [← q r"(u * h) EXP 2 + (v * h) EXP 2 = (h * w) EXP 2", ← q r"~(h = 0)"] THEN
          CONV_TAC NUM_RING,
          ALL_TAC] THEN
        EXISTS_TAC (← q "h:num") THEN
        FIRST_ASSUM (DISJ_CASES_TAC o MATCH_MP COPRIME_ODD_CASES) THENL
         [MP_TAC (← SPECL [← q "u:num", ← q "v:num", ← q "w:num", ← q "h:num"] lemma),
          MP_TAC (← SPECL [← q "v:num", ← q "u:num", ← q "w:num", ← q "h:num"] lemma) THEN
          ONCE_REWRITE_TAC [COPRIME_SYM, ADD_SYM]] THEN
        ASM_REWRITE_TAC [] THEN MESON_TAC [],
        REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
        MAP_EVERY X_GEN_TAC [← q "k:num", ← q "m:num", ← q "n:num"] THEN
        DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 MP_TAC SUBST1_TAC)) THEN
        DISCH_THEN (DISJ_CASES_THEN (CONJUNCTS_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
        DISCH_THEN (MP_TAC o MATCH_MP (← MESON [EXP_MONO_LE, LE_EXISTS]
         (← q r"n <= m ==> ?d. m EXP 2 = n EXP 2 + d"))) THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "d:num") (fun th => tactic_of do
          pure (SUBST1_TAC (← MATCH_MP (← ARITH_RULE (← q r"x:num = y + d ==> x - y = d")) th) THEN
            MP_TAC th))) THEN
        CONV_TAC NUM_RING]))

  -- @@RETURN BEGIN
  return { SUM_ODD_SQUARES_NOT_SQUARE, PYTHAGOREAN_TRIPLE_PRIMITIVE,
           PYTHAGOREAN_TRIPLE_CONVERSE, PYTHAGOREAN_TRIPLE }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Fermat's descent; the sum of two nonzero fourth powers is not a square;   -/
/- Fermat's Last Theorem for the exponent 4.  (pythagorean.ml 200-355)       -/
/- ------------------------------------------------------------------------- -/

structure Quartic where
  -- @@FIELDS
  FERMAT_QUARTIC_DESCENT_STEP : thm
  FERMAT_QUARTIC : thm
  FERMAT_QUARTIC_INT : thm
  FLT4 : thm
  FLT4_INT : thm
  deriving Inhabited

@[nospecialize]
def setupQuartic [HolBase] (D : PythagoreanDeps) (BTriples : Triples) :
    ExceptT String IO Quartic := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, MESON_TAC, NUMBER_RULE, NUM_REDUCE_CONV, NUM_RING, TAUT, .. } := D
  let { ADD_SYM, ARITH, ARITH_EQ, ARITH_EVEN, CONJ_ASSOC, COPRIME_EXP2,
        COPRIME_ODD_CASES, COPRIME_POW, COPRIME_SYM, DIVIDES_EXP2_REV, EVEN_EXISTS,
        EVEN_EXP, EVEN_MULT, EXP_2, EXP_EQ_0, EXP_EXP, GCD_COPRIME_EXISTS, INT_IMAGE,
        INT_NEG_EQ_0, INT_OF_NUM_ADD, INT_OF_NUM_EQ, INT_OF_NUM_POW, INT_POW_NEG,
        INT_POW_POW, LE_MULT2, LE_REFL, LE_SQUARE_REFL, LT_NZ, MULT_CLAUSES, MULT_EQ_0,
        ODD_EXP, divides, num_WF, .. } := D.core1
  let { PYTHAGOREAN_TRIPLE_PRIMITIVE, .. } := BTriples
  -- @@SCOPE END

  let FERMAT_QUARTIC_DESCENT_STEP ← prove
   r"!x y z:num.
        coprime(x,y) /\ ~(x = 0) /\ ~(y = 0) /\ x EXP 4 + y EXP 4 = z EXP 2
        ==> ?a b c. ~(a = 0) /\ ~(b = 0) /\
                    a EXP 4 + b EXP 4 = c EXP 2 /\ c < z"
   (← do
    let lemma ← prove
     r"!x y z:num.
        coprime(x,y) /\ ODD x /\ ~(y = 0) /\ x EXP 4 + y EXP 4 = z EXP 2
        ==> ?a b c. ~(a = 0) /\ ~(b = 0) /\
                    a EXP 4 + b EXP 4 = c EXP 2 /\ c < z"
     (← do
      pure (REPEAT STRIP_TAC THEN
        MP_TAC (← SPECL [← q r"x EXP 2", ← q r"y EXP 2", ← q "z:num"]
          PYTHAGOREAN_TRIPLE_PRIMITIVE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC [COPRIME_EXP2, ODD_EXP, EXP_EXP] THEN
          CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC [],
          ALL_TAC] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "m:num") (X_CHOOSE_THEN (← q "n:num")
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC : thm → tactic)
           STRIP_ASSUME_TAC)))) THEN
        SUBGOAL_THEN (← q r"0 < n EXP 2") ASSUME_TAC THENL
         [REWRITE_TAC [LT_NZ, EXP_EQ_0, ARITH_EQ] THEN
          DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC (← q r"y EXP 2 = 2 * m * 0") THEN
          ASM_REWRITE_TAC [MULT_CLAUSES, EXP_EQ_0, ARITH_EQ],
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"EVEN y") MP_TAC THENL
         [MP_TAC (← AP_TERM (← q "EVEN") (← ASSUME (← q r"y EXP 2 = 2 * m * n"))) THEN
          REWRITE_TAC [EVEN_EXP, EVEN_MULT, ARITH],
          GEN_REWRITE_TAC LAND_CONV [EVEN_EXISTS] THEN
          DISCH_THEN (X_CHOOSE_THEN (← q "w:num") SUBST_ALL_TAC)] THEN
        MP_TAC (← SPECL [← q "x:num", ← q "n:num", ← q "m:num"]
          PYTHAGOREAN_TRIPLE_PRIMITIVE) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC [] THEN
          MAP_EVERY UNDISCH_TAC
           [← q r"x EXP 2 + n EXP 2 = m EXP 2", ← q r"coprime(m:num,n)"] THEN
          REWRITE_TAC [EXP_2] THEN CONV_TAC NUMBER_RULE,
          ALL_TAC] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "r:num") (X_CHOOSE_THEN (← q "s:num")
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC : thm → tactic)
           (CONJUNCTS_THEN2 (K ALL_TAC : thm → tactic) STRIP_ASSUME_TAC))))) THEN
        SUBGOAL_THEN (← q r"(r * s) * (r EXP 2 + s EXP 2) = w EXP 2") ASSUME_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [← q r"(2 * w) EXP 2 = 2 * m * n", ← q r"n = 2 * r * s",
            ← q r"m = r EXP 2 + s EXP 2"] THEN
          CONV_TAC NUM_RING,
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"coprime(r * s,r EXP 2 + s EXP 2)") ASSUME_TAC THENL
         [UNDISCH_TAC (← q r"coprime(r:num,s)") THEN REWRITE_TAC [EXP_2] THEN
          CONV_TAC NUMBER_RULE,
          ALL_TAC] THEN
        MP_TAC (← SPECL [← q "2", ← q r"r * s:num", ← q r"r EXP 2 + s EXP 2", ← q "w:num"]
          COPRIME_POW) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "t:num") (X_CHOOSE_THEN (← q "c:num")
          STRIP_ASSUME_TAC)) THEN
        MP_TAC (← SPECL [← q "2", ← q "r:num", ← q "s:num", ← q "t:num"] COPRIME_POW) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "a:num") (X_CHOOSE_THEN (← q "b:num")
          STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [← q "a:num", ← q "b:num", ← q "c:num"] THEN
        REWRITE_TAC [CONJ_ASSOC] THEN CONJ_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [← q r"0 < n EXP 2", ← q r"n = 2 * r * s", ← q r"r = a EXP 2", ← q r"s = b EXP 2",
            ← q r"r EXP 2 + s EXP 2 = c EXP 2"] THEN
          REWRITE_TAC [LT_NZ] THEN CONV_TAC NUM_RING,
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"z = (c EXP 2) EXP 2 + n EXP 2") SUBST1_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [← q r"z = m EXP 2 + n EXP 2", ← q r"m = r EXP 2 + s EXP 2",
            ← q r"r EXP 2 + s EXP 2 = c EXP 2"] THEN
          MESON_TAC [],
          ALL_TAC] THEN
        MP_TAC (← SPEC (← q "c:num") LE_SQUARE_REFL) THEN
        MP_TAC (← SPEC (← q r"c EXP 2") LE_SQUARE_REFL) THEN
        UNDISCH_TAC (← q r"0 < n EXP 2") THEN REWRITE_TAC [← GSYM EXP_2] THEN
        ARITH_TAC))
    pure (REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma THEN
      FIRST_ASSUM (DISJ_CASES_TAC o MATCH_MP COPRIME_ODD_CASES) THENL
       [MAP_EVERY EXISTS_TAC [← q "x:num", ← q "y:num"] THEN ASM_REWRITE_TAC [],
        MAP_EVERY EXISTS_TAC [← q "y:num", ← q "x:num"] THEN
        ONCE_REWRITE_TAC [COPRIME_SYM, ADD_SYM] THEN ASM_REWRITE_TAC []]))

  let FERMAT_QUARTIC ← prove
   r"!x y z:num. x EXP 4 + y EXP 4 = z EXP 2 ==> x = 0 \/ y = 0"
   (← do
    pure (SUBGOAL_THEN
       (← q r"!z x y:num. ~(x = 0) /\ ~(y = 0) ==> ~(x EXP 4 + y EXP 4 = z EXP 2)")
       (fun th => MESON_TAC [th]) THEN
      MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q "z:num") THEN DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC [← q "x:num", ← q "y:num"] THEN STRIP_TAC THEN DISCH_TAC THEN
      MP_TAC (← SPECL [← q "x:num", ← q "y:num"] GCD_COPRIME_EXISTS) THEN
      SPEC_TAC (← q r"gcd(x:num,y)", ← q "h:num") THEN GEN_TAC THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "u:num") (X_CHOOSE_THEN (← q "v:num")
       (CONJUNCTS_THEN2 SUBST_ALL_TAC
         (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)))) THEN
      SUBGOAL_THEN (← q r"(h EXP 2) divides z") MP_TAC THENL
       [MATCH_MP_TAC DIVIDES_EXP2_REV THEN EXISTS_TAC (← q "2") THEN
        REWRITE_TAC [ARITH_EQ] THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        REWRITE_TAC [divides] THEN EXISTS_TAC (← q r"u EXP 4 + v EXP 4") THEN
        CONV_TAC NUM_RING,
        GEN_REWRITE_TAC LAND_CONV [divides] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "w:num") SUBST_ALL_TAC)] THEN
      SUBGOAL_THEN (← q r"~(h = 0) /\ ~(u = 0) /\ ~(v = 0)") STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [← q r"~(u * h = 0)", ← q r"~(v * h = 0)"] THEN
        REWRITE_TAC [MULT_EQ_0] THEN CONV_TAC TAUT,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"u EXP 4 + v EXP 4 = w EXP 2") ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [← q r"(u * h) EXP 4 + (v * h) EXP 4 = (h EXP 2 * w) EXP 2",
          ← q r"~(h = 0)"] THEN
        CONV_TAC NUM_RING,
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "u:num", ← q "v:num", ← q "w:num"] FERMAT_QUARTIC_DESCENT_STEP) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "a:num") (X_CHOOSE_THEN (← q "b:num")
       (X_CHOOSE_THEN (← q "c:num") STRIP_ASSUME_TAC))) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q "c:num")) THEN ANTS_TAC THENL
       [MP_TAC (← SPECL [← q "1", ← q r"h EXP 2", ← q "w:num", ← q "w:num"] LE_MULT2) THEN
        ASM_REWRITE_TAC [LE_REFL, MULT_CLAUSES, EXP_EQ_0, ARITH_EQ,
                         (← ARITH_RULE (← q r"1 <= n <=> ~(n = 0)"))] THEN
        UNDISCH_TAC (← q r"c:num < w") THEN ARITH_TAC,
        DISCH_THEN (MP_TAC o SPECL [← q "a:num", ← q "b:num"]) THEN ASM_REWRITE_TAC []]))

  -- The same for integers: the fourth power and the square of -n are those
  -- of n.
  let FERMAT_QUARTIC_INT ← prove
   r"!x y z:int. x pow 4 + y pow 4 = z pow 2 ==> x = &0 \/ y = &0"
   (← do
    pure (REPEAT GEN_TAC THEN
      EVERY (← [← q "x:int", ← q "y:int", ← q "z:int"].mapM (fun t => do
        pure (STRIP_ASSUME_TAC (← SPEC t INT_IMAGE)))) THEN
      ASM_REWRITE_TAC [INT_POW_NEG, INT_NEG_EQ_0, ARITH_EVEN] THEN
      REWRITE_TAC [INT_OF_NUM_POW, INT_OF_NUM_ADD, INT_OF_NUM_EQ,
                   FERMAT_QUARTIC]))

  let FLT4 ← prove
   r"!x y z:num. x EXP 4 + y EXP 4 = z EXP 4 ==> x = 0 \/ y = 0"
   (← do
    pure (REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC FERMAT_QUARTIC THEN
      EXISTS_TAC (← q r"z EXP 2") THEN ASM_REWRITE_TAC [EXP_EXP] THEN
      CONV_TAC NUM_REDUCE_CONV))

  let FLT4_INT ← prove
   r"!x y z:int. x pow 4 + y pow 4 = z pow 4 ==> x = &0 \/ y = &0"
   (← do
    pure (REPEAT GEN_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC FERMAT_QUARTIC_INT THEN
      EXISTS_TAC (← q r"(z:int) pow 2") THEN ASM_REWRITE_TAC [INT_POW_POW] THEN
      CONV_TAC NUM_REDUCE_CONV))

  -- @@RETURN BEGIN
  return { FERMAT_QUARTIC_DESCENT_STEP, FERMAT_QUARTIC, FERMAT_QUARTIC_INT, FLT4,
           FLT4_INT }
  -- @@RETURN END

end HolLibrary.Pythagorean

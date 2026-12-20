/- ========================================================================= -/
/- Series and products in q = exp(2 pi i w): the partial fractions of the    -/
/- cotangent and the Lipschitz summation formula, Lambert series, and        -/
/- Euler's function, the infinite product of 1 - q^n (qseries.ml).          -/
/- ========================================================================= -/
/- File: HolMultiLib/QSeries.lean

  Original (c) Copyright, John Harrison (see qseries.ml).
  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Multivariate/qseries.ml`, in the style of
  HolMultiLib/Gamma.lean: pure, the proofs translated by hand, one `let`
  per OCaml `let`, in file order.  The load-time effects are at their file
  positions.  What qseries.ml uses from earlier files is passed in `QSeriesDeps`.
  SessionMultiLib/QSeries.lean supplies it.
-/

import HolMultiLib.Gamma
import HolMultiLib.FamilySums

open HolCore HolCore.Lib
open HolCore.Kernel hiding ASSUME INST
open HolCore.Equal (ioconv lhs rhs lhand)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal)
open HolLight HolLight.Syntax

namespace HolMultiLib.QSeries

/- The theorems qseries.ml uses that the deps chain does not carry, grouped
   by the file that proves them. -/

structure QMiscThms where
  (FROM_INTER_NUMSEG_GEN : thm)
  deriving Inhabited

structure QSessionThms where
  (EQ_MULT_LCANCEL FST int_add_th LE_MULT_LCANCEL LE_MULT_RCANCEL REAL_OF_NUM_SUM : thm)
  deriving Inhabited

structure QMultThms where
  (DIVISORSUM_MOBIUS PHI_DIVISORSUM REAL_ABS_MOBIUS REAL_OF_NUM_DIVISOR_SUM : thm)
  deriving Inhabited

structure QPrimeThms where
  (FINITE_DIVISORS : thm)
  deriving Inhabited

structure QPocklingtonThms where
  (PHI_LIMIT : thm)
  deriving Inhabited

structure QTopThms where
  (SERIES_NEG SUMMABLE_CMUL SUMS_SUMMABLE TENDSTO_LIM : thm)
  deriving Inhabited


structure QSeriesDeps where
  gm : HolMultiLib.Gamma.GammaDeps
  gma : HolMultiLib.Gamma.GMA
  gmb : HolMultiLib.Gamma.GMB
  gmc : HolMultiLib.Gamma.GMC
  gmd : HolMultiLib.Gamma.GMD
  gme : HolMultiLib.Gamma.GME
  gmf : HolMultiLib.Gamma.GMF
  gmg : HolMultiLib.Gamma.GMG
  gmh : HolMultiLib.Gamma.GMH
  gmi : HolMultiLib.Gamma.GMI
  gmj : HolMultiLib.Gamma.GMJ
  gmk : HolMultiLib.Gamma.GMK
  fs : HolMultiLib.FamilySums.FamilySumsDeps
  fsa : HolMultiLib.FamilySums.FSA
  fsb : HolMultiLib.FamilySums.FSB
  fsc : HolMultiLib.FamilySums.FSC
  fsd : HolMultiLib.FamilySums.FSD
  fse : HolMultiLib.FamilySums.FSE
  fsf : HolMultiLib.FamilySums.FSF
  fsg : HolMultiLib.FamilySums.FSG
  fsh : HolMultiLib.FamilySums.FSH
  -- theorems
  qmisc : QMiscThms
  qsession : QSessionThms
  qmult : QMultThms
  qprime : QPrimeThms
  qpock : QPocklingtonThms
  qtop : QTopThms

/- ------------------------------------------------------------------------- -/
/- prioritize_complex(); the partial products of the sine product converge   -/
/- uniformly on bounded sets; the logarithmic derivative of a finite         -/
/- product (qseries.ml 1-262).                                               -/
/- ------------------------------------------------------------------------- -/

structure QSA where
  -- @@FIELDS
  CSIN_PRODUCT_UNIFORM : thm
  HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG : thm
  CCOT_PARTIAL_FRACTIONS : thm
  CSIN_PI_EQ_0 : thm
  OPEN_COMPLEX_NONINTEGERS : thm
  CCOT_PI_PARTIAL_FRACTIONS : thm
  CCOT_PI_CEXP : thm
  NORM_CEXP_2PII_LT_1 : thm
  NORM_CEXP_2PII : thm
  CCOT_PI_UPPER_HALFPLANE : thm
  CCOT_PI_UPPER_HALFPLANE_SERIES : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupQSA [HolBase] (D : QSeriesDeps) :
    ExceptT String IO QSA := do
  -- @@SCOPE BEGIN
  let { CSIN_PRODUCT, .. } := D.gmk
  let { FROM_INTER_NUMSEG_GEN, .. } := D.qmisc
  let { HAS_COMPLEX_DERIVATIVE_UNIFORM_SEQUENCE, .. } := D.gm.kyap
  let { REAL_PARTIAL_SUMS_LE_INFSUM, REAL_SUMMABLE_CAUCHY, .. } := D.fs.rzc
  let { REAL_SUMMABLE_LMUL, .. } := D.fs.rzd
  let { REAL_SUMMABLE_ZETA_INTEGER, .. } := D.fs.rze
  let { CEXP_ADD, CEXP_NEG, CEXP_NZ, .. } := D.fs.ra.tsa
  let { ccos, csin, REAL_EXP_0, REAL_EXP_BOUND_LEMMA, REAL_EXP_MONO_LE, REAL_EXP_MONO_LT,
        REAL_EXP_POS_LT, .. } := D.fs.ra.tsb
  let { CONTINUOUS_AT_CSIN, HAS_COMPLEX_DERIVATIVE_CSIN, .. } := D.fs.ra.tsc
  let { PI_NZ, PI_POS, .. } := D.fs.ra.tse
  let { CSIN_EQ_0, NORM_CEXP, .. } := D.fs.ra.tsf
  let { PRODUCT_ADD_1_LE_EXP, .. } := D.fs.ra.tsag
  let { LIM_COMPLEX_DIV, .. } := D.fs.ra.ts.knb
  let { SERIES_COMPLEX_LMUL, .. } := D.fs.ra.ts.knc
  let { COMPLEX_DERIVATIVE_UNIQUE_AT, HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT,
        .. } := D.fs.ra.ts.kne
  let { HAS_COMPLEX_DERIVATIVE_CONST, HAS_COMPLEX_DERIVATIVE_ID,
        HAS_COMPLEX_DERIVATIVE_MUL_AT, .. } := D.fs.ra.ts.knf
  let { COMPLEX_DIFF_TAC, .. } := D.fs.ra.ts.knk
  let { SUMS_GP, .. } := D.fs.ra.ts.knn
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { PRODUCT_LE, .. } := D.fs.ra.ts.qproducts
  let { prioritize_complex, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_MUL_LNEG, COMPLEX_MUL_RZERO, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_ENTIRE, COMPLEX_NORM_CX, COMPLEX_POW_1, COMPLEX_POW_2, COMPLEX_POW_II_2,
        COMPLEX_VEC_0, CX_INJ, CX_MUL, CX_NEG, IM_CX, RE_MUL_CX, RE_MUL_II,
        .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, COMPLEX_NORM_POW, .. } := D.fs.ra.ts.cn.cxf
  let { CPRODUCT_CLAUSES, CPRODUCT_EQ_0, CPRODUCT_UNION, .. } := D.fs.ra.ts.cn.cxk
  let { NORM_CPRODUCT_SUB_1_LE, .. } := D.fs.ra.ts.cn.cxo
  let { FROM_INTER_NUMSEG, .. } := D.fs.ra.ts.cn.ms.qmisc
  let { SUMS_EQ, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON,
        NORM_ARITH, NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD,
        REAL_RAT_REDUCE_CONV, SET_RULE, .. } := D.fs.ra.ts.cn.cx.cvx
  let { LE_EXISTS, REAL_LE_SQUARE, .. } := D.fs.ra.ts.cn.cx.cpx
  let { INTEGER_CLOSED, .. } := D.fs.ra.ts.cn.ms.ig.qfloor
  let { CONTINUOUS_OPEN_PREIMAGE_UNIV, .. } := D.fs.ra.ts.cn.ms.ig.qtopology
  let { ARITH, DISJOINT_NUMSEG, EQ_IMP, FINITE_INDUCT_STRONG, FINITE_NUMSEG,
        .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_INSERT, FUN_EQ_THM, IMP_CONJ, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_NUMSEG, LE_REFL, MONO_EXISTS, NOT_EXISTS_THM, NOT_IN_EMPTY,
        NUMSEG_ADD_SPLIT, REAL_ABS_NUM, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_ENTIRE, REAL_EQ_IMP_LE, REAL_INV_MUL, REAL_LE_DIV, REAL_LE_INV_EQ,
        REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_DIV,
        REAL_LT_IMP_LE, REAL_LT_MIN, REAL_LT_MUL, REAL_LT_MUL_EQ, REAL_LT_REFL,
        .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_MUL_LNEG, REAL_MUL_LZERO, REAL_MUL_SYM, REAL_OF_NUM_EQ,
        REAL_OF_NUM_LT, REAL_POS, REAL_POW_2, REAL_POW_INV, REAL_POW_LE2, REAL_POW_MUL,
        .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { real_div, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { NORM_NEG, NORM_POS_LE, NORM_SUB, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_CLAUSES, .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY,
        .. } := D.fs.ra.ts.cn.cx.cvx.met
  let { BOUNDED_CBALL, BOUNDED_POS, .. } := D.fs.ra.ts.cn.cx.cvx.top1
  let { LIM_CONST, LIM_SUB, OPEN_CONTAINS_CBALL, .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { OPEN_UNIV, .. } := D.fs.ra.ts.cn.cx.cvx.top5
  let { LIM_NORM_UBOUND, sums, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology2
  let { SUM_POS_LE_NUMSEG, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  let { OPEN_DELETE, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qtopology2
  -- @@SCOPE END

  prioritize_complex

  -- The partial products of the sine product (CSIN_PRODUCT) converge
  -- uniformly on bounded sets.

  let CSIN_PRODUCT_UNIFORM ← (do
    let lemma1 ← prove
     r"!r z m. norm z <= r /\ 1 <= m
             ==> norm(--((z / Cx(pi * &m)) pow 2)) <=
                 (r / pi) pow 2 * inv(&m pow 2)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      REWRITE_TAC [NORM_NEG, COMPLEX_NORM_POW, COMPLEX_NORM_DIV,
                   COMPLEX_NORM_CX] THEN
      SUBGOAL_THEN (← q r"&0 < pi * &m") ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC [PI_POS, REAL_OF_NUM_LT] THEN
        ASM_ARITH_TAC,
        ALL_TAC] THEN
      ASM_SIMP_TAC [← REAL_ARITH (← q r"&0 < x ==> abs x = (x:real)")] THEN
      REWRITE_TAC [← GSYM REAL_POW_INV, ← GSYM REAL_POW_MUL] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_SIMP_TAC [REAL_LE_DIV, NORM_POS_LE, REAL_LT_IMP_LE] THEN
      REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC [REAL_LE_INV_EQ, REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_SIMP_TAC [REAL_LE_INV_EQ, REAL_LT_IMP_LE, PI_POS]))
    let lemma2 ← prove
     r"!r z k. FINITE k /\ (!m. m IN k ==> 1 <= m) /\ norm z <= r
             ==> norm(cproduct k (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2) -
                      Cx(&1)) <=
                 exp(sum k (\m. (r / pi) pow 2 * inv(&m pow 2))) - &1"
     (← do pure (
      REPEAT STRIP_TAC THEN
      ONCE_REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx(&1) - w = Cx(&1) + --w"))] THEN
      W (MP_TAC o PART_MATCH (lhand o rand) NORM_CPRODUCT_SUB_1_LE o
        lhand o snd) THEN
      ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC (← REAL_ARITH
       (← q r"y <= z ==> x <= y - &1 ==> x <= (z:real) - &1")) THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC (← q r"product k (\m. &1 + (r / pi) pow 2 * inv(&m pow 2))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC [] THEN
        X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN
        MP_TAC (← ISPEC (← q r"--((z / Cx(pi * &m)) pow 2)") NORM_POS_LE) THEN
        MP_TAC (← SPECL [← q r"r:real", ← q r"z:complex", ← q r"m:num"] lemma1) THEN
        ASM_SIMP_TAC [] THEN REAL_ARITH_TAC,
        MATCH_MP_TAC PRODUCT_ADD_1_LE_EXP THEN ASM_REWRITE_TAC [] THEN
        REPEAT STRIP_TAC THEN
        MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> -- &1 <= (x:real)")) THEN
        SIMP_TAC [REAL_LE_MUL, REAL_POW_2, REAL_LE_SQUARE, REAL_LE_INV_EQ,
                  REAL_POS]]))
    prove
     r"!s e. bounded s /\ &0 < e
         ==> eventually
              (\n. !z. z IN s
                       ==> norm(z * cproduct(1..n)
                                     (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2) -
                                csin z) < e)
              sequentially"
     (← do pure (
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [BOUNDED_POS]) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"r:real") STRIP_ASSUME_TAC) THEN
      ABBREV_TAC (← q r"b = \m. (r / pi) pow 2 * inv(&m pow 2)") THEN
      SUBGOAL_THEN (← q r"!m. &0 <= (b:num->real) m") ASSUME_TAC THENL
       [EXPAND_TAC "b" THEN
        SIMP_TAC [REAL_LE_MUL, REAL_POW_2, REAL_LE_SQUARE, REAL_LE_INV_EQ,
                  REAL_POS],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"real_summable (from 1) b") ASSUME_TAC THENL
       [EXPAND_TAC "b" THEN MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
        MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC,
        ALL_TAC] THEN
      ABBREV_TAC (← q r"c = real_infsum (from 1) b") THEN
      SUBGOAL_THEN (← q r"!n. sum(1..n) b <= c") ASSUME_TAC THENL
       [GEN_TAC THEN EXPAND_TAC "c" THEN
        SUBGOAL_THEN (← q r"1..n = from 1 INTER (0..n)") SUBST1_TAC THENL
         [REWRITE_TAC [FROM_INTER_NUMSEG], ALL_TAC] THEN
        MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      ABBREV_TAC (← q r"d = r * exp c") THEN
      SUBGOAL_THEN (← q r"&0 < (d:real)") ASSUME_TAC THENL
       [EXPAND_TAC "d" THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC [REAL_EXP_POS_LT],
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE_CAUCHY]) THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"min (inv(&2)) (e / (&4 * d))")) THEN
      ANTS_TAC THENL
       [REWRITE_TAC [REAL_LT_MIN] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        ASM_SIMP_TAC [REAL_LT_DIV, REAL_LT_MUL, REAL_OF_NUM_LT, ARITH],
        ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN
      REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"N:num") THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN X_GEN_TAC (← q r"z:complex") THEN
      DISCH_TAC THEN
      SUBGOAL_THEN (← q r"norm(z:complex) <= r") ASSUME_TAC THENL
       [ASM_SIMP_TAC [], ALL_TAC] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"&0 < e /\ x <= e / &2 ==> x < (e:real)")) THEN
      ASM_REWRITE_TAC [] THEN ONCE_REWRITE_TAC [NORM_SUB] THEN
      MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_NORM_UBOUND) THEN
      EXISTS_TAC
       (← q r"\p. z * cproduct(1..p) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2) -
            z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)") THEN
      REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC [CSIN_PRODUCT, LIM_CONST],
        ALL_TAC] THEN
      REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"n:num") THEN
      X_GEN_TAC (← q r"p:num") THEN REWRITE_TAC [LE_EXISTS] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"q:num") SUBST1_TAC) THEN
      SIMP_TAC [NUMSEG_ADD_SPLIT, ← ARITH_RULE (← q r"1 <= n + 1"), CPRODUCT_UNION,
                FINITE_NUMSEG, DISJOINT_NUMSEG, ← ARITH_RULE (← q r"n < n + 1")] THEN
      REWRITE_TAC [← ExceptT.mk (COMPLEX_RING
        (← q r"z * p * q - z * p = z * p * (q - Cx(&1))"))] THEN
      REWRITE_TAC [COMPLEX_NORM_MUL] THEN
      ABBREV_TAC (← q r"t = sum(n+1..n+q) b") THEN
      SUBGOAL_THEN (← q r"&0 <= t /\ t < min (inv(&2)) (e / (&4 * d))")
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "t" THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC [],
          FIRST_X_ASSUM (MP_TAC o SPECL [← q r"n + 1", ← q r"n + q:num"]) THEN
          ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
          REWRITE_TAC [FROM_INTER_NUMSEG_GEN] THEN
          REWRITE_TAC [← ARITH_RULE (← q r"~(n + 1 < 1)")] THEN
          MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> abs x < d ==> (x:real) < d")) THEN
          MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC []],
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC (← q r"r * exp c * (&2 * t)") THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC [NORM_POS_LE, REAL_LE_MUL] THEN
        ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [NORM_POS_LE] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC (← q r"exp(sum(1..n) b)") THEN
          ASM_REWRITE_TAC [REAL_EXP_MONO_LE] THEN
          MP_TAC (← SPECL [← q r"r:real", ← q r"z:complex", ← q r"1..n"] lemma2) THEN
          ASM_SIMP_TAC [FINITE_NUMSEG, IN_NUMSEG] THEN
          MATCH_MP_TAC (← NORM_ARITH
           (← q r"norm(a:complex) = &1
            ==> norm(p - a) <= x - &1 ==> norm p <= x")) THEN
          REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NUM],
          MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp t - &1") THEN
          CONJ_TAC THENL
           [EXPAND_TAC "t" THEN EXPAND_TAC "b" THEN
            MATCH_MP_TAC lemma2 THEN
            ASM_REWRITE_TAC [FINITE_NUMSEG, IN_NUMSEG] THEN ARITH_TAC,
            MP_TAC (← SPEC (← q r"t:real") REAL_EXP_BOUND_LEMMA) THEN
            ANTS_TAC THENL [ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]]],
        REWRITE_TAC [REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"(d * &2) * (e / (&4 * d))") THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC,
          MATCH_MP_TAC REAL_EQ_IMP_LE THEN
          UNDISCH_TAC (← q r"&0 < (d:real)") THEN CONV_TAC REAL_FIELD]])))

  -- The logarithmic derivative of a finite product, and the partial fraction
  -- expansion of the cotangent as the limit of the logarithmic derivatives
  -- of the partial products of the sine product.

  let HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG ← prove
   r"!f:A->complex->complex g s z.
        FINITE s /\
        (!i. i IN s ==> (f i has_complex_derivative f i z * g i) (at z))
        ==> ((\z. cproduct s (\i. f i z)) has_complex_derivative
             cproduct s (\i. f i z) * vsum s g) (at z)"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN
    SPEC_TAC (← q r"s:A->bool", ← q r"s:A->bool") THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC [CPRODUCT_CLAUSES, VSUM_CLAUSES, FORALL_IN_INSERT] THEN
    REWRITE_TAC [COMPLEX_VEC_0, COMPLEX_MUL_RZERO, HAS_COMPLEX_DERIVATIVE_CONST,
                 NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [← q r"a:A", ← q r"s:A->bool"] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC : thm → tactic)) THEN STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"(f:A->complex->complex) a", ← q r"(f:A->complex->complex) a z * g a",
      ← q r"\z. cproduct s (\i. (f:A->complex->complex) i z)",
      ← q r"cproduct s (\i. (f:A->complex->complex) i z) * vsum s g", ← q r"z:complex"]
     HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
    ASM_SIMP_TAC [] THEN
    MATCH_MP_TAC (← MESON []
     (← q r"d = d' ==> (h has_complex_derivative d) net
                 ==> (h has_complex_derivative d') net")) THEN
    CONV_TAC COMPLEX_RING))

  let CCOT_PARTIAL_FRACTIONS ← (do
    let lemma1 ← prove
     r"!z m. ~(csin z = Cx(&0)) /\ 1 <= m
           ==> ~(Cx(pi * &m) = Cx(&0)) /\
               ~(z = Cx(&0)) /\
               ~(Cx(&1) - (z / Cx(pi * &m)) pow 2 = Cx(&0)) /\
               ~(z pow 2 - Cx(pi * &m) pow 2 = Cx(&0))"
     (← do pure (
      REPEAT GEN_TAC THEN REWRITE_TAC [CSIN_EQ_0, NOT_EXISTS_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       (← q r"~(z = Cx(&0)) /\ ~(z = Cx(pi * &m)) /\ ~(z = --Cx(pi * &m))")
      MP_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&0:real")) THEN
          REWRITE_TAC [INTEGER_CLOSED, REAL_MUL_LZERO],
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&m:real")) THEN
          REWRITE_TAC [INTEGER_CLOSED, REAL_MUL_SYM],
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"--(&m):real")) THEN
          SIMP_TAC [INTEGER_CLOSED, ← GSYM CX_NEG, REAL_MUL_LNEG] THEN
          REWRITE_TAC [REAL_MUL_SYM]],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"~(Cx(pi * &m) = Cx(&0))") MP_TAC THENL
       [REWRITE_TAC [CX_INJ, REAL_ENTIRE, PI_NZ, REAL_OF_NUM_EQ] THEN
        ASM_ARITH_TAC,
        CONV_TAC COMPLEX_FIELD]))
    let lemma2 ← prove
     r"!n z. ~(csin z = Cx(&0))
           ==> ((\z. z * cproduct(1..n)
                           (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2))
                has_complex_derivative
                (z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)) *
                (inv z +
                 vsum(1..n)
                  (\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)))) (at z)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"\m z. Cx(&1) - (z / Cx(pi * &m)) pow 2",
        ← q r"\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)",
        ← q r"1..n", ← q r"z:complex"] HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG) THEN
      REWRITE_TAC [FINITE_NUMSEG, IN_NUMSEG] THEN ANTS_TAC THENL
       [X_GEN_TAC (← q r"m:num") THEN STRIP_TAC THEN
        MP_TAC (← SPECL [← q r"z:complex", ← q r"m:num"] lemma1) THEN ASM_REWRITE_TAC [] THEN
        SPEC_TAC (← q r"Cx(pi * &m)", ← q r"c:complex") THEN GEN_TAC THEN STRIP_TAC THEN
        COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
        MAP_EVERY UNDISCH_TAC
         [← q r"~(z pow 2 - c pow 2 = Cx(&0))", ← q r"~(c = Cx(&0))"] THEN
        CONV_TAC COMPLEX_FIELD,
        ALL_TAC] THEN
      DISCH_THEN (MP_TAC o CONJ
       (← ISPEC (← q r"at(z:complex)") HAS_COMPLEX_DERIVATIVE_ID)) THEN
      DISCH_THEN (MP_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_MUL_AT) THEN
      REWRITE_TAC [] THEN
      MATCH_MP_TAC (← MESON []
       (← q r"d = d' ==> (h has_complex_derivative d) net
                   ==> (h has_complex_derivative d') net")) THEN
      MATCH_MP_TAC (← ExceptT.mk (COMPLEX_FIELD
       (← q r"~(z = Cx(&0))
        ==> z * p * s + Cx(&1) * p = (z * p) * (inv z + s)"))) THEN
      ASM_MESON_TAC [lemma1, LE_REFL]))
    prove
     r"!z. ~(csin z = Cx(&0))
       ==> ((\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)) sums
            (ccos z / csin z - inv z)) (from 1)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"open {w | ~(csin w = Cx(&0))}") ASSUME_TAC THENL
       [REWRITE_TAC [← SET_RULE
         (← q r"{w | ~(csin w = a)} = {w | csin w IN (:complex) DELETE a}")] THEN
        MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
        SIMP_TAC [CONTINUOUS_AT_CSIN, OPEN_DELETE, OPEN_UNIV],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"\n z. z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)",
        ← q r"\n z. (z * cproduct(1..n) (\m. Cx(&1) - (z / Cx(pi * &m)) pow 2)) *
               (inv z +
                vsum(1..n) (\m. Cx(&2) * z / (z pow 2 - Cx(pi * &m) pow 2)))",
        ← q r"csin", ← q r"{w | ~(csin w = Cx(&0))}"]
       HAS_COMPLEX_DERIVATIVE_UNIFORM_SEQUENCE) THEN
      ASM_REWRITE_TAC [IN_ELIM_THM] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [MATCH_ACCEPT_TAC lemma2, ALL_TAC] THEN
        X_GEN_TAC (← q r"x:complex") THEN DISCH_TAC THEN
        FIRST_ASSUM (MP_TAC o SPEC (← q r"x:complex") o
          GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
        ASM_REWRITE_TAC [IN_ELIM_THM] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"d:real") THEN STRIP_TAC THEN
        ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        MATCH_MP_TAC CSIN_PRODUCT_UNIFORM THEN
        ASM_REWRITE_TAC [BOUNDED_CBALL],
        ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"g':complex->complex")
       (MP_TAC o SPEC (← q r"z:complex"))) THEN
      ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"(g':complex->complex) z = ccos z") SUBST_ALL_TAC THENL
       [MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
        MAP_EVERY EXISTS_TAC [← q r"csin", ← q r"z:complex"] THEN
        ASM_REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_CSIN],
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o MATCH_MP
       (← REWRITE_RULE [IMP_CONJ] LIM_COMPLEX_DIV)) THEN
      DISCH_THEN (MP_TAC o C MATCH_MP (← SPEC (← q r"z:complex") CSIN_PRODUCT)) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (MP_TAC o C CONJ (← ISPECL [← q r"sequentially", ← q r"inv z:complex"]
        LIM_CONST)) THEN
      DISCH_THEN (MP_TAC o MATCH_MP LIM_SUB) THEN
      REWRITE_TAC [sums, FROM_INTER_NUMSEG] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
      MATCH_MP_TAC (← ExceptT.mk (COMPLEX_FIELD
       (← q r"~(a = Cx(&0)) ==> (a * (i + v)) / a - i = v"))) THEN
      SIMP_TAC [COMPLEX_ENTIRE, CPRODUCT_EQ_0, FINITE_NUMSEG, IN_NUMSEG] THEN
      ASM_MESON_TAC [lemma1, LE_REFL])))

  -- The cotangent of pi w: its poles are the integers, and its partial
  -- fraction expansion is the sum of 1 / (w + n) over all integers n, taken
  -- symmetrically.

  let CSIN_PI_EQ_0 ← prove
   r"!w. csin(Cx pi * w) = Cx(&0) <=> ?n. integer n /\ w = Cx n"
   (← do pure (
    GEN_TAC THEN REWRITE_TAC [CSIN_EQ_0, CX_MUL] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    MP_TAC (← REWRITE_RULE [← GSYM CX_INJ] PI_NZ) THEN CONV_TAC COMPLEX_FIELD))

  let OPEN_COMPLEX_NONINTEGERS ← prove
   r"open {z | ~(?n. integer n /\ z = Cx n)}"
   (← do pure (
    REWRITE_TAC [← GSYM CSIN_PI_EQ_0] THEN
    REWRITE_TAC [← SET_RULE
     (← q r"{z | ~(csin(Cx pi * z) = a)} =
      {z | csin(Cx pi * z) IN (:complex) DELETE a}")] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    SIMP_TAC [OPEN_DELETE, OPEN_UNIV] THEN X_GEN_TAC (← q r"z:complex") THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_IMP_CONTINUOUS_AT THEN
    EXISTS_TAC (← q r"ccos(Cx pi * z) * Cx pi") THEN COMPLEX_DIFF_TAC THEN
    CONV_TAC COMPLEX_RING))

  let CCOT_PI_PARTIAL_FRACTIONS ← prove
   r"!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> ((\n. inv(w + Cx(&n)) + inv(w - Cx(&n))) sums
            (Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w)) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(Cx pi = Cx(&0))") ASSUME_TAC THENL
     [REWRITE_TAC [CX_INJ, PI_NZ], ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"~(w = Cx(&0)) /\
      !n. ~(w + Cx(&n) = Cx(&0)) /\ ~(w - Cx(&n) = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE RAND_CONV [CSIN_PI_EQ_0]) THEN
      REWRITE_TAC [NOT_EXISTS_THM] THEN DISCH_TAC THEN CONJ_TAC THENL
       [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&0:real")) THEN
        REWRITE_TAC [INTEGER_CLOSED],
        X_GEN_TAC (← q r"n:num") THEN CONJ_TAC THENL
         [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"--(&n):real")) THEN
          SIMP_TAC [INTEGER_CLOSED, CX_NEG] THEN CONV_TAC COMPLEX_RING,
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&n:real")) THEN
          REWRITE_TAC [INTEGER_CLOSED] THEN CONV_TAC COMPLEX_RING]],
      ALL_TAC] THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"Cx pi") o MATCH_MP SERIES_COMPLEX_LMUL o
      MATCH_MP CCOT_PARTIAL_FRACTIONS) THEN
    SUBGOAL_THEN
     (← q r"Cx pi * (ccos(Cx pi * w) / csin(Cx pi * w) - inv(Cx pi * w)) =
      Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) - inv w")
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [← q r"~(w = Cx(&0))", ← q r"~(Cx pi = Cx(&0))"] THEN
      CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM, CX_MUL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num")) THEN
    UNDISCH_TAC (← q r"~(Cx pi = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD))

  -- The cotangent of pi w as a rational function of exp(2 pi i w), and on
  -- the upper half-plane as a series in powers of exp(2 pi i w).

  let CCOT_PI_CEXP ← prove
   r"!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) =
           --(Cx pi * ii) *
           (Cx(&1) +
            Cx(&2) * cexp(Cx(&2) * Cx pi * ii * w) /
            (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * w)))"
   (← do pure (
    GEN_TAC THEN
    SUBGOAL_THEN
     (← q r"cexp(Cx(&2) * Cx pi * ii * w) = cexp(ii * Cx pi * w) pow 2")
    SUBST1_TAC THENL
     [REWRITE_TAC [COMPLEX_POW_2, ← GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
      CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    REWRITE_TAC [ccos, csin, COMPLEX_MUL_LNEG, CEXP_NEG] THEN
    MP_TAC (← SPEC (← q r"ii * Cx pi * w") CEXP_NZ) THEN
    SPEC_TAC (← q r"cexp(ii * Cx pi * w)", ← q r"u:complex") THEN GEN_TAC THEN
    MP_TAC COMPLEX_POW_II_2 THEN MP_TAC (← REWRITE_RULE [← GSYM CX_INJ] PI_NZ) THEN
    CONV_TAC COMPLEX_FIELD))

  let NORM_CEXP_2PII_LT_1 ← prove
   r"!w. norm(cexp(Cx(&2) * Cx pi * ii * w)) < &1 <=> &0 < Im w"
   (← do pure (
    GEN_TAC THEN REWRITE_TAC [NORM_CEXP, RE_MUL_CX, RE_MUL_II] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [← GSYM REAL_EXP_0] THEN
    REWRITE_TAC [REAL_EXP_MONO_LT] THEN
    REWRITE_TAC [← REAL_ARITH (← q r"&2 * pi * --y < &0 <=> &0 < pi * y")] THEN
    SIMP_TAC [REAL_LT_MUL_EQ, PI_POS]))

  let NORM_CEXP_2PII ← prove
   r"!w. norm(cexp(Cx(&2) * Cx pi * ii * w)) = exp(--(&2 * pi * Im w))"
   (← do pure (
    GEN_TAC THEN REWRITE_TAC [NORM_CEXP, RE_MUL_CX, RE_MUL_II] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC))

  let CCOT_PI_UPPER_HALFPLANE ← prove
   r"!w. &0 < Im w
       ==> Cx pi * ccos(Cx pi * w) / csin(Cx pi * w) =
           --(Cx pi * ii) *
           (Cx(&1) +
            Cx(&2) * cexp(Cx(&2) * Cx pi * ii * w) /
            (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * w)))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CCOT_PI_CEXP THEN
    REWRITE_TAC [CSIN_PI_EQ_0] THEN STRIP_TAC THEN
    UNDISCH_TAC (← q r"&0 < Im w") THEN ASM_REWRITE_TAC [IM_CX, REAL_LT_REFL]))

  let CCOT_PI_UPPER_HALFPLANE_SERIES ← prove
   r"!w. &0 < Im w
       ==> ((\n. cexp(Cx(&2) * Cx pi * ii * w) pow n) sums
            (ii * ccos(Cx pi * w) / csin(Cx pi * w) - Cx(&1)) / Cx(&2))
           (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"1", ← q r"cexp(Cx(&2) * Cx pi * ii * w)"] SUMS_GP) THEN
    ASM_REWRITE_TAC [NORM_CEXP_2PII_LT_1, COMPLEX_POW_1] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_ASSUM (MP_TAC o MATCH_MP CCOT_PI_UPPER_HALFPLANE) THEN
    SPEC_TAC (← q r"ccos(Cx pi * w) / csin(Cx pi * w)", ← q r"x:complex") THEN
    SPEC_TAC (← q r"cexp(Cx(&2) * Cx pi * ii * w) /
              (Cx(&1) - cexp(Cx(&2) * Cx pi * ii * w))", ← q r"y:complex") THEN
    REPEAT GEN_TAC THEN
    MP_TAC COMPLEX_POW_II_2 THEN MP_TAC (← REWRITE_RULE [← GSYM CX_INJ] PI_NZ) THEN
    CONV_TAC COMPLEX_FIELD))

  -- @@RETURN BEGIN
  pure { CSIN_PRODUCT_UNIFORM, HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG, CCOT_PARTIAL_FRACTIONS,
         CSIN_PI_EQ_0, OPEN_COMPLEX_NONINTEGERS, CCOT_PI_PARTIAL_FRACTIONS, CCOT_PI_CEXP,
         NORM_CEXP_2PII_LT_1, NORM_CEXP_2PII, CCOT_PI_UPPER_HALFPLANE,
         CCOT_PI_UPPER_HALFPLANE_SERIES }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The power series with coefficients n^k in the unit disc and its          -/
/- derivative; bounds and convergence for the sums of (w + n)^-k            -/
/- (qseries.ml 498-762).                                                     -/
/- ------------------------------------------------------------------------- -/

structure QSB where
  -- @@FIELDS
  SUMMABLE_POW_MUL_GP : thm
  HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP : thm
  HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP : thm
  NORM_INV_POW_SHIFT_LE : thm
  NORM_INV_POW_SHIFT_PAIR_LE : thm
  SUMMABLE_INV_POW_SHIFT_PAIR : thm
  SUMMABLE_NORM_INV_POW_SHIFT : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupQSB [HolBase] (D : QSeriesDeps) (BQSA : QSA) :
    ExceptT String IO QSB := do
  -- @@SCOPE BEGIN
  let { NORM_CEXP_2PII_LT_1, .. } := BQSA
  let { POWER_SERIES_AND_DERIVATIVE_0, .. } := D.gm.kyaq
  let { REAL_SUMMABLE, .. } := D.fs.rzc
  let { REAL_SUMMABLE_LMUL, .. } := D.fs.rzd
  let { REAL_SUMMABLE_ZETA_INTEGER, .. } := D.fs.rze
  let { CEXP_NZ, .. } := D.fs.ra.tsa
  let { SUMMABLE_COMPARISON, .. } := D.fs.ra.qtopology
  let { SERIES_COMPLEX_LMUL, .. } := D.fs.ra.ts.knc
  let { COMPLEX_DIFF_CHAIN_AT, HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT, .. } := D.fs.ra.ts.kne
  let { COMPLEX_DIFF_TAC, .. } := D.fs.ra.ts.knk
  let { SUMMABLE_GP, .. } := D.fs.ra.ts.knn
  let { complex_pow, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO,
        .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_POW_1, .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_NORM_INV, COMPLEX_NORM_MUL, COMPLEX_NORM_POW, COMPLEX_NORM_ZERO,
        .. } := D.fs.ra.ts.cn.cxf
  let { INFSUM_UNIQUE, summable, SUMS_INFSUM, .. } := D.fs.ra.ts.cn.qtopology
  let { SUC_SUB1, .. } := D.fs.ra.ts.cn.ms.qsession
  let { SUMS_EQ, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON, NORM_ARITH,
        REAL_ARITH, REAL_RAT_REDUCE_CONV, .. } := D.fs.ra.ts.cn.cx.cvx
  let { REAL_LE_SQUARE, REAL_POW_MONO, .. } := D.fs.ra.ts.cn.cx.cpx
  let { ADD1, CONJ_SYM, .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { GE, IMP_CONJ, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { MONO_EXISTS, REAL_ABS_NUM, REAL_ARCH_SIMPLE, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_DIV, REAL_INV_MUL, REAL_LE_INV2, REAL_LE_INV_EQ, REAL_LE_LMUL,
        REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS,
        .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_LE, REAL_POS, REAL_POW_2, REAL_POW_DIV, REAL_POW_LE2, REAL_POW_LT,
        REAL_SUB_LT, .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { NORM_LIFT, NORM_POS_LE, REAL_ABS_NORM, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  -- @@SCOPE END

  -- The power series with coefficients n^k in the unit disc, and its
  -- derivative: in z, and in w for z = exp(2 pi i w) on the upper half-plane.

  let SUMMABLE_POW_MUL_GP ← prove
   r"!s k z. norm z < &1 ==> summable s (\n. Cx(&n) pow k * z pow n)"
   (← do pure (
    GEN_TAC THEN INDUCT_TAC THENL
     [SIMP_TAC [complex_pow, COMPLEX_MUL_LID, SUMMABLE_GP], ALL_TAC] THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    ABBREV_TAC (← q r"r = (norm(z:complex) + &1) / &2") THEN
    SUBGOAL_THEN (← q r"norm(z:complex) < r /\ r < &1") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"s:num->bool", ← q r"\n. Cx(&n) pow k", ← q r"r:real"]
      POWER_SERIES_AND_DERIVATIVE_0) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [COMPLEX_NORM_CX] THEN
      MP_TAC (← ISPEC (← q r"z:complex") NORM_POS_LE) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex")
     (X_CHOOSE_THEN (← q r"g':complex->complex") (MP_TAC o SPEC (← q r"z:complex")))) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"z:complex") o MATCH_MP SERIES_COMPLEX_LMUL) THEN
    REWRITE_TAC [summable] THEN DISCH_TAC THEN
    EXISTS_TAC (← q r"z * (g':complex->complex) z") THEN
    FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
      (← ONCE_REWRITE_RULE [CONJ_SYM] SUMS_EQ))) THEN
    X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
    ASM_CASES_TAC (← q r"n = 0") THENL
     [ASM_REWRITE_TAC [complex_pow, COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO],
      ALL_TAC] THEN
    FIRST_X_ASSUM (SUBST1_TAC o
      MATCH_MP (← ARITH_RULE (← q r"~(n = 0) ==> n = SUC(n - 1)"))) THEN
    REWRITE_TAC [SUC_SUB1, complex_pow] THEN CONV_TAC COMPLEX_RING))

  let HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP ← prove
   r"!s k z. norm z < &1
           ==> ((\z. infsum s (\n. Cx(&n) pow k * z pow n))
                has_complex_derivative
                infsum s (\n. Cx(&n) pow (k + 1) * z pow (n - 1))) (at z)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ABBREV_TAC (← q r"r = (norm(z:complex) + &1) / &2") THEN
    SUBGOAL_THEN (← q r"norm(z:complex) < r /\ r < &1") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"s:num->bool", ← q r"\n. Cx(&n) pow k", ← q r"r:real"]
      POWER_SERIES_AND_DERIVATIVE_0) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [MATCH_MP_TAC SUMMABLE_POW_MUL_GP THEN REWRITE_TAC [COMPLEX_NORM_CX] THEN
      MP_TAC (← ISPEC (← q r"z:complex") NORM_POS_LE) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex")
     (X_CHOOSE_THEN (← q r"g':complex->complex") ASSUME_TAC)) THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [← q r"g:complex->complex", ← q r"r - norm(z:complex)"] THEN
    ASM_REWRITE_TAC [REAL_SUB_LT] THEN CONJ_TAC THENL
     [X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:complex")) THEN ANTS_TAC THENL
       [UNDISCH_TAC (← q r"dist(u:complex,z) < r - norm z") THEN
        CONV_TAC (fun t => NORM_ARITH t),
        SIMP_TAC []],
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex")) THEN ASM_REWRITE_TAC [] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       (← q r"infsum s (\n. Cx(&n) pow (k + 1) * z pow (n - 1)) = g' z")
       (fun th => ASM_REWRITE_TAC [th]) THEN
      MATCH_MP_TAC INFSUM_UNIQUE THEN
      ASM_REWRITE_TAC [← GSYM ADD1, complex_pow, ← GSYM COMPLEX_MUL_ASSOC]]))

  let HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP ← prove
   r"!s k w.
        &0 < Im w
        ==> ((\w. infsum s
                   (\n. Cx(&n) pow k * cexp(Cx(&2) * Cx pi * ii * w) pow n))
             has_complex_derivative
             Cx(&2) * Cx pi * ii *
             infsum s
              (\n. Cx(&n) pow (k + 1) * cexp(Cx(&2) * Cx pi * ii * w) pow n))
            (at w)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ABBREV_TAC (← q r"q = cexp(Cx(&2) * Cx pi * ii * w)") THEN
    SUBGOAL_THEN (← q r"norm(q:complex) < &1 /\ ~(q = Cx(&0))") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN ASM_REWRITE_TAC [NORM_CEXP_2PII_LT_1, CEXP_NZ],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\w. cexp(Cx(&2) * Cx pi * ii * w)",
      ← q r"\z. infsum s (\n. Cx(&n) pow k * z pow n)",
      ← q r"Cx(&2) * Cx pi * ii * q",
      ← q r"infsum s (\n. Cx(&n) pow (k + 1) * q pow (n - 1))",
      ← q r"w:complex"] COMPLEX_DIFF_CHAIN_AT) THEN
    ASM_REWRITE_TAC [o_DEF] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [EXPAND_TAC "q" THEN COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING,
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP THEN
        ASM_REWRITE_TAC []],
      ALL_TAC] THEN
    MATCH_MP_TAC (← MESON []
     (← q r"d = d' ==> (h has_complex_derivative d) net
                 ==> (h has_complex_derivative d') net")) THEN
    SUBGOAL_THEN
     (← q r"infsum s (\n. Cx(&n) pow (k + 1) * q pow (n - 1)) =
      inv q * infsum s (\n. Cx(&n) pow (k + 1) * q pow n)")
    SUBST1_TAC THENL
     [MATCH_MP_TAC INFSUM_UNIQUE THEN
      MP_TAC (← SPECL [← q r"s:num->bool", ← q r"k + 1", ← q r"q:complex"]
        SUMMABLE_POW_MUL_GP) THEN
      ASM_REWRITE_TAC [← GSYM SUMS_INFSUM] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"inv q:complex") o
        MATCH_MP SERIES_COMPLEX_LMUL) THEN
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
      ASM_CASES_TAC (← q r"n = 0") THENL
       [ASM_REWRITE_TAC [← GSYM ADD1, complex_pow, COMPLEX_MUL_LZERO,
                         COMPLEX_MUL_RZERO],
        ALL_TAC] THEN
      FIRST_X_ASSUM (SUBST1_TAC o
        MATCH_MP (← ARITH_RULE (← q r"~(n = 0) ==> n = SUC(n - 1)"))) THEN
      REWRITE_TAC [SUC_SUB1, complex_pow] THEN
      UNDISCH_TAC (← q r"~(q = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD,
      UNDISCH_TAC (← q r"~(q = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD]))

  -- The sum of (w + n)^-k over all integers n, for k >= 1: bounds for the
  -- terms that are uniform for w in a disc, convergence of the series of
  -- paired terms, absolute convergence for k >= 2, and termwise
  -- differentiation.

  let NORM_INV_POW_SHIFT_LE ← prove
   r"!k r w n. 2 <= k /\ norm w <= r /\ &2 * r + &2 <= &n
             ==> norm(inv((w + Cx(&n)) pow k)) <= &4 / &n pow 2 /\
                 norm(inv((w - Cx(&n)) pow k)) <= &4 / &n pow 2"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"&2 <= (&n:real) /\
      &n / &2 <= norm(w + Cx(&n)) /\ &n / &2 <= norm(w - Cx(&n))")
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN (← q r"norm(Cx(&n)) = &n") MP_TAC THENL
       [REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NUM], ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [← q r"norm(w:complex) <= r", ← q r"&2 * (r:real) + &2 <= &n"] THEN
      CONV_TAC (fun t => NORM_ARITH t),
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!a:complex. &n / &2 <= norm a
                  ==> norm(inv(a pow k)) <= &4 / &n pow 2")
     (fun th => ASM_SIMP_TAC [th]) THEN
    X_GEN_TAC (← q r"a:complex") THEN DISCH_TAC THEN
    REWRITE_TAC [COMPLEX_NORM_INV, COMPLEX_NORM_POW] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv((&n / &2) pow 2)") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(&n / &2) pow k") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC [] THEN
        ASM_REAL_ARITH_TAC,
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC [] THEN
        ASM_REAL_ARITH_TAC],
      REWRITE_TAC [REAL_POW_DIV, REAL_INV_DIV] THEN
      REWRITE_TAC [real_div] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [REAL_LE_REFL]]))

  let NORM_INV_POW_SHIFT_PAIR_LE ← prove
   r"!k r w n. 1 <= k /\ norm w <= r /\ &2 * r + &2 <= &n
             ==> norm(inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k)) <=
                 (&8 * r + &8) / &n pow 2"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 <= (r:real) /\ &2 <= (&n:real)") STRIP_ASSUME_TAC THENL
     [MP_TAC (← ISPEC (← q r"w:complex") NORM_POS_LE) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    ASM_CASES_TAC (← q r"k = 1") THENL
     [ALL_TAC,
      MP_TAC (← SPECL [← q r"k:num", ← q r"r:real", ← q r"w:complex", ← q r"n:num"]
        NORM_INV_POW_SHIFT_LE) THEN
      ASM_REWRITE_TAC [← ARITH_RULE (← q r"2 <= k <=> 1 <= k /\ ~(k = 1)")] THEN
      REWRITE_TAC [real_div] THEN
      MATCH_MP_TAC (← NORM_ARITH
       (← q r"&8 * t <= c
        ==> norm(x:complex) <= &4 * t /\ norm(y:complex) <= &4 * t
            ==> norm(x + y) <= c")) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC [REAL_LE_INV_EQ, REAL_POW_2, REAL_LE_SQUARE] THEN
      ASM_REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC [COMPLEX_POW_1] THEN
    SUBGOAL_THEN
     (← q r"&n / &2 <= norm(w + Cx(&n)) /\ &n / &2 <= norm(w - Cx(&n))")
    STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN (← q r"norm(Cx(&n)) = &n") MP_TAC THENL
       [REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NUM], ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [← q r"norm(w:complex) <= r", ← q r"&2 * (r:real) + &2 <= &n"] THEN
      CONV_TAC (fun t => NORM_ARITH t),
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"~(w + Cx(&n) = Cx(&0)) /\ ~(w - Cx(&n) = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC [← GSYM COMPLEX_NORM_ZERO] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"inv(w + Cx(&n)) + inv(w - Cx(&n)) =
      Cx(&2) * w * inv(w + Cx(&n)) * inv(w - Cx(&n))")
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [← q r"~(w + Cx(&n) = Cx(&0))", ← q r"~(w - Cx(&n) = Cx(&0))"] THEN
      CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_INV, COMPLEX_NORM_CX,
                 REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"&2 * r * inv(&n / &2) * inv(&n / &2)") THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC [NORM_POS_LE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_LE_INV_EQ, NORM_POS_LE],
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        REWRITE_TAC [REAL_LE_INV_EQ, NORM_POS_LE] THEN
        CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC],
      REWRITE_TAC [REAL_INV_DIV, REAL_POW_2, real_div, REAL_INV_MUL] THEN
      MATCH_MP_TAC (← REAL_ARITH
       (← q r"&0 <= x * y * y /\ &0 <= y * y
        ==> &2 * x * (&2 * y) * &2 * y <= (&8 * (x:real) + &8) * y * y")) THEN
      ASM_SIMP_TAC [REAL_LE_MUL, REAL_LE_INV_EQ, REAL_POS]]))

  let SUMMABLE_INV_POW_SHIFT_PAIR ← prove
   r"!k w. 1 <= k
         ==> summable (from 1)
              (\n. inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
    EXISTS_TAC (← q r"\n. (&8 * norm(w:complex) + &8) / &n pow 2") THEN
    REWRITE_TAC [] THEN CONJ_TAC THENL
     [REWRITE_TAC [← GSYM REAL_SUMMABLE, real_div] THEN
      MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
      MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC,
      MP_TAC (← SPEC (← q r"&2 * norm(w:complex) + &2") REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
      X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [GE] THEN STRIP_TAC THEN
      MATCH_MP_TAC NORM_INV_POW_SHIFT_PAIR_LE THEN
      ASM_REWRITE_TAC [REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N:real") THEN
      ASM_REWRITE_TAC [REAL_OF_NUM_LE]]))

  let SUMMABLE_NORM_INV_POW_SHIFT ← prove
   r"!k w. 2 <= k
         ==> summable (from 1) (\n. lift(norm(inv((w + Cx(&n)) pow k)))) /\
             summable (from 1) (\n. lift(norm(inv((w - Cx(&n)) pow k))))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
    EXISTS_TAC (← q r"\n. &4 / &n pow 2") THEN
    REWRITE_TAC [NORM_LIFT, REAL_ABS_NORM] THEN
    (CONJ_TAC THENL
      [REWRITE_TAC [← GSYM REAL_SUMMABLE, real_div] THEN
       MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
       MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC,
       ALL_TAC]) THEN
    MP_TAC (← SPEC (← q r"&2 * norm(w:complex) + &2") REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [GE] THEN STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"k:num", ← q r"norm(w:complex)", ← q r"w:complex", ← q r"n:num"]
      NORM_INV_POW_SHIFT_LE) THEN
    ASM_REWRITE_TAC [REAL_LE_REFL] THEN
    MATCH_MP_TAC (← TAUT (← q r"p /\ (q ==> r) ==> (p ==> q) ==> r")) THEN
    SIMP_TAC [] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N:real") THEN
    ASM_REWRITE_TAC [REAL_OF_NUM_LE]))

  -- @@RETURN BEGIN
  pure { SUMMABLE_POW_MUL_GP, HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP,
         HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP, NORM_INV_POW_SHIFT_LE,
         NORM_INV_POW_SHIFT_PAIR_LE, SUMMABLE_INV_POW_SHIFT_PAIR,
         SUMMABLE_NORM_INV_POW_SHIFT }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Termwise differentiation of the sums of (w + n)^-k; the Lipschitz         -/
/- summation formula (qseries.ml 763-947).                                   -/
/- ------------------------------------------------------------------------- -/

structure QSC where
  -- @@FIELDS
  HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT : thm
  LIPSCHITZ_FORMULA : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupQSC [HolBase] (D : QSeriesDeps) (BQSA : QSA) (BQSB : QSB) :
    ExceptT String IO QSC := do
  -- @@SCOPE BEGIN
  let { CCOT_PI_PARTIAL_FRACTIONS, CCOT_PI_UPPER_HALFPLANE_SERIES, CSIN_PI_EQ_0,
        OPEN_COMPLEX_NONINTEGERS, .. } := BQSA
  let { HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP, NORM_INV_POW_SHIFT_PAIR_LE,
        SUMMABLE_INV_POW_SHIFT_PAIR, .. } := BQSB
  let { SERIES_AND_DERIVATIVE_COMPARISON_LOCAL, .. } := D.gm.kyap
  let { REAL_SUMMABLE, .. } := D.fs.rzc
  let { REAL_SUMMABLE_LMUL, .. } := D.fs.rzd
  let { REAL_SUMMABLE_ZETA_INTEGER, .. } := D.fs.rze
  let { num_CASES, .. } := D.fs.ra.qsession
  let { OPEN_HALFSPACE_IM_GT, .. } := D.fs.ra.ts.kna
  let { SERIES_COMPLEX_LMUL, .. } := D.fs.ra.ts.knc
  let { COMPLEX_DERIVATIVE_UNIQUE_WITHIN_OPEN,
        HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN, .. } := D.fs.ra.ts.kne
  let { HAS_COMPLEX_DERIVATIVE_ADD, HAS_COMPLEX_DERIVATIVE_CONST,
        HAS_COMPLEX_DERIVATIVE_LMUL_AT, .. } := D.fs.ra.ts.knf
  let { COMPLEX_DIFF_TAC, .. } := D.fs.ra.ts.knk
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { complex_pow, complex_sub, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_LDISTRIB, COMPLEX_ADD_LID, COMPLEX_ADD_RID, COMPLEX_MUL_LID,
        COMPLEX_MUL_LZERO, COMPLEX_MUL_RID, COMPLEX_NEG_0, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_POW_EQ_0, COMPLEX_POW_II_2, COMPLEX_POW_ONE, CX_INJ, CX_MUL, CX_NEG, IM_CX,
        .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_DIV_1, .. } := D.fs.ra.ts.cn.cxf
  let { INFSUM_UNIQUE, summable, SUMS_INFSUM, .. } := D.fs.ra.ts.cn.qtopology
  let { FACT, .. } := D.fs.ra.ts.cn.qsession
  let { FACT_NZ, SUC_SUB1, .. } := D.fs.ra.ts.cn.ms.qsession
  let { SERIES_UNIQUE, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, INDUCT_TAC, NORM_ARITH,
        .. } := D.fs.ra.ts.cn.cx.cvx
  let { NOT_SUC, .. } := D.fs.ra.ts.cn.cx.cpx
  let { INTEGER_CLOSED, .. } := D.fs.ra.ts.cn.ms.ig.qfloor
  let { ADD1, CONTRAPOS_THM, .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { IMP_CONJ, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, MONO_EXISTS, NOT_EXISTS_THM, REAL_ARCH_SIMPLE,
        .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_TRANS, REAL_LT_01, REAL_LT_REFL, .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_OF_NUM_MUL, .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { real_div, real_gt, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { IN_BALL, .. } := D.fs.ra.ts.cn.cx.cvx.top4
  -- @@SCOPE END

  let HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT ← (do
    let lemma ← prove
     r"!k c z. ~(z + c = Cx(&0))
             ==> ((\z. inv((z + c) pow k)) has_complex_derivative
                  --Cx(&k) * inv((z + c) pow (k + 1))) (at z)"
     (← do pure (
      REPEAT STRIP_TAC THEN COMPLEX_DIFF_TAC THEN
      ASM_REWRITE_TAC [COMPLEX_POW_EQ_0] THEN
      ABBREV_TAC (← q r"u:complex = z + c") THEN
      STRUCT_CASES_TAC (← SPEC (← q r"k:num") num_CASES) THEN
      REWRITE_TAC [complex_pow, COMPLEX_MUL_LZERO, COMPLEX_NEG_0, COMPLEX_DIV_1,
                   COMPLEX_MUL_LID, COMPLEX_POW_ONE] THEN
      TRY (CONV_TAC COMPLEX_RING THEN HolCore.Tactics.NO_TAC) THEN
      REWRITE_TAC [SUC_SUB1, ← ARITH_RULE (← q r"SUC m + 1 = SUC(SUC m)"),
                   complex_pow] THEN
      SUBGOAL_THEN (← q r"~(u pow n = Cx(&0))") MP_TAC THENL
       [ASM_REWRITE_TAC [COMPLEX_POW_EQ_0], ALL_TAC] THEN
      UNDISCH_TAC (← q r"~(u = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD))
    prove
     r"!k w. ~(?n. integer n /\ w = Cx n)
         ==> ((\w. inv(w pow k) +
                   infsum (from 1)
                    (\n. inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k)))
              has_complex_derivative
              --Cx(&k) *
              (inv(w pow (k + 1)) +
               infsum (from 1)
                (\n. inv((w + Cx(&n)) pow (k + 1)) +
                     inv((w - Cx(&n)) pow (k + 1))))) (at w)"
     (← do pure (
      REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"k = 0") THENL
       [ASM_REWRITE_TAC [complex_pow, COMPLEX_NEG_0, COMPLEX_MUL_LZERO,
                         HAS_COMPLEX_DERIVATIVE_CONST],
        FIRST_X_ASSUM (ASSUME_TAC o MATCH_MP
         (← ARITH_RULE (← q r"~(k = 0) ==> 1 <= k")))] THEN
      REWRITE_TAC [COMPLEX_ADD_LDISTRIB] THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THENL
       [MP_TAC (← REWRITE_RULE [COMPLEX_ADD_RID]
         (← SPECL [← q r"k:num", ← q r"Cx(&0)", ← q r"w:complex"] lemma)) THEN
        DISCH_THEN MATCH_MP_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&0:real") o
          GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
        REWRITE_TAC [INTEGER_CLOSED],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"\n w. inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k)",
        ← q r"\n w. --Cx(&k) *
               (inv((w + Cx(&n)) pow (k + 1)) + inv((w - Cx(&n)) pow (k + 1)))",
        ← q r"{w | ~(?n. integer n /\ w = Cx n)}", ← q r"from 1"]
       SERIES_AND_DERIVATIVE_COMPARISON_LOCAL) THEN
      REWRITE_TAC [OPEN_COMPLEX_NONINTEGERS, IN_ELIM_THM, IN_FROM] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MAP_EVERY X_GEN_TAC [← q r"n:num", ← q r"x:complex"] THEN STRIP_TAC THEN
          REWRITE_TAC [COMPLEX_ADD_LDISTRIB] THEN
          MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
          REWRITE_TAC [complex_sub] THEN CONJ_TAC THEN MATCH_MP_TAC lemma THEN
          UNDISCH_TAC (← q r"~(?n. integer n /\ x = Cx n)") THEN
          REWRITE_TAC [CONTRAPOS_THM] THEN DISCH_TAC THENL
           [EXISTS_TAC (← q r"--(&n):real"), EXISTS_TAC (← q r"&n:real")] THEN
          SIMP_TAC [INTEGER_CLOSED, CX_NEG] THEN
          POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING,
          X_GEN_TAC (← q r"x:complex") THEN DISCH_TAC THEN
          MAP_EVERY EXISTS_TAC
           [← q r"&1:real", ← q r"\n. (&8 * (norm(x:complex) + &1) + &8) / &n pow 2"] THEN
          MP_TAC (← SPEC (← q r"&2 * (norm(x:complex) + &1) + &2") REAL_ARCH_SIMPLE) THEN
          MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
          REWRITE_TAC [REAL_LT_01] THEN CONJ_TAC THENL
           [REWRITE_TAC [← GSYM summable, ← GSYM REAL_SUMMABLE, real_div] THEN
            MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
            MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN ARITH_TAC,
            MAP_EVERY X_GEN_TAC [← q r"n:num", ← q r"y:complex"] THEN STRIP_TAC THEN
            MATCH_MP_TAC NORM_INV_POW_SHIFT_PAIR_LE THEN
            ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
             [UNDISCH_TAC (← q r"y IN ball(x:complex,&1)") THEN
              REWRITE_TAC [IN_BALL] THEN CONV_TAC (fun t => NORM_ARITH t),
              MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N:real") THEN
              ASM_REWRITE_TAC [REAL_OF_NUM_LE]]]],
        ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex")
       (X_CHOOSE_THEN (← q r"g':complex->complex") ASSUME_TAC)) THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
      MAP_EVERY EXISTS_TAC
       [← q r"g:complex->complex", ← q r"{w | ~(?n. integer n /\ w = Cx n)}"] THEN
      ASM_REWRITE_TAC [OPEN_COMPLEX_NONINTEGERS, IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC (← q r"y:complex") THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC [],
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"w:complex")) THEN ASM_REWRITE_TAC [] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN
         (← q r"--Cx(&k) *
          infsum (from 1)
           (\n. inv((w + Cx(&n)) pow (k + 1)) + inv((w - Cx(&n)) pow (k + 1))) =
          g' w")
         (fun th => ASM_REWRITE_TAC [th]) THEN
        MATCH_MP_TAC SERIES_UNIQUE THEN
        MAP_EVERY EXISTS_TAC
         [← q r"\n. --Cx(&k) *
               (inv((w + Cx(&n)) pow (k + 1)) + inv((w - Cx(&n)) pow (k + 1)))",
          ← q r"from 1"] THEN
        ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
        REWRITE_TAC [SUMS_INFSUM] THEN
        MATCH_MP_TAC SUMMABLE_INV_POW_SHIFT_PAIR THEN ARITH_TAC])))

  -- The Lipschitz summation formula, and the sum for k = 2 in closed form
  -- away from the integers.

  let LIPSCHITZ_FORMULA ← (do
    let lemma ← prove
     r"!m w. &0 < Im w
           ==> inv(w pow (SUC m)) +
               infsum (from 1)
                (\n. inv((w + Cx(&n)) pow (SUC m)) +
                     inv((w - Cx(&n)) pow (SUC m))) =
               (if m = 0 then --(Cx pi * ii) else Cx(&0)) +
               (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
               infsum (from 1)
                (\n. Cx(&n) pow m * cexp(Cx(&2) * Cx pi * ii * w) pow n)"
     (← do pure (
      INDUCT_TAC THEN X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN
      (SUBGOAL_THEN (← q r"~(?n. integer n /\ w = Cx n)") ASSUME_TAC THENL
        [STRIP_TAC THEN UNDISCH_TAC (← q r"&0 < Im w") THEN
         ASM_REWRITE_TAC [IM_CX, REAL_LT_REFL],
         ALL_TAC]) THENL
       [REWRITE_TAC [complex_pow, COMPLEX_MUL_RID, COMPLEX_MUL_LID, FACT,
                     COMPLEX_DIV_1] THEN
        FIRST_ASSUM (ASSUME_TAC o
          GEN_REWRITE_RULE RAND_CONV [← GSYM CSIN_PI_EQ_0]) THEN
        FIRST_ASSUM (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE o
          MATCH_MP CCOT_PI_PARTIAL_FRACTIONS) THEN
        FIRST_ASSUM (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE o
          MATCH_MP CCOT_PI_UPPER_HALFPLANE_SERIES) THEN
        SPEC_TAC (← q r"ccos(Cx pi * w) / csin(Cx pi * w)", ← q r"x:complex") THEN
        GEN_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD,
        ALL_TAC] THEN
      REWRITE_TAC [NOT_SUC, COMPLEX_ADD_LID] THEN
      MP_TAC (← SPECL [← q r"SUC m", ← q r"w:complex"]
        HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT) THEN
      ASM_REWRITE_TAC [← ARITH_RULE (← q r"SUC m + 1 = SUC(SUC m)")] THEN
      DISCH_THEN (MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
        COMPLEX_DERIVATIVE_UNIQUE_WITHIN_OPEN)) THEN
      DISCH_THEN (MP_TAC o SPECL
       [← q r"\w. (if m = 0 then --(Cx pi * ii) else Cx(&0)) +
             (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
             infsum (from 1)
              (\n. Cx(&n) pow m * cexp(Cx(&2) * Cx pi * ii * w) pow n)",
        ← q r"Cx(&0) +
         (--(Cx(&2) * Cx pi * ii)) pow (SUC m) / Cx(&(FACT m)) *
         Cx(&2) * Cx pi * ii *
         infsum (from 1)
          (\n. Cx(&n) pow (SUC m) * cexp(Cx(&2) * Cx pi * ii * w) pow n)",
        ← q r"{w | &0 < Im w}"]) THEN
      ASM_REWRITE_TAC [IN_ELIM_THM,
                       ← REWRITE_RULE [real_gt] OPEN_HALFSPACE_IM_GT] THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
        REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_CONST] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_LMUL_AT THEN
        MP_TAC (← SPECL [← q r"from 1", ← q r"m:num", ← q r"w:complex"]
          HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP) THEN
        ASM_REWRITE_TAC [← GSYM ADD1],
        ALL_TAC] THEN
      REWRITE_TAC [FACT, ← GSYM REAL_OF_NUM_MUL, CX_MUL] THEN
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV)
       [complex_pow] THEN
      MATCH_MP_TAC (← ExceptT.mk (COMPLEX_FIELD
       (← q r"~(a = Cx(&0)) /\ ~(b = Cx(&0))
        ==> --a * x = Cx(&0) + c / b * Cx(&2) * p * ii * q
            ==> x = (--(Cx(&2) * p * ii) * c) / (a * b) * q"))) THEN
      REWRITE_TAC [CX_INJ, REAL_OF_NUM_EQ, NOT_SUC, FACT_NZ]))
    prove
     r"!k w. 2 <= k /\ &0 < Im w
         ==> ((\n. inv((w + Cx(&n)) pow k) + inv((w - Cx(&n)) pow k)) sums
              ((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
               infsum (from 1)
                (\m. Cx(&m) pow (k - 1) *
                     cexp(Cx(&2) * Cx pi * ii * w) pow m) -
               inv(w pow k))) (from 1)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"?m. k = SUC m /\ ~(m = 0)") STRIP_ASSUME_TAC THENL
       [EXISTS_TAC (← q r"k - 1") THEN ASM_ARITH_TAC, ALL_TAC] THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC (← SPECL [← q r"m:num", ← q r"w:complex"] lemma) THEN
      ASM_REWRITE_TAC [COMPLEX_ADD_LID, SUC_SUB1] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN
      REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"(a + b) - a:complex = b")), SUMS_INFSUM] THEN
      MATCH_MP_TAC SUMMABLE_INV_POW_SHIFT_PAIR THEN ARITH_TAC)))

  -- @@RETURN BEGIN
  pure { HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT, LIPSCHITZ_FORMULA }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The sum for k = 2 in closed form; two-sided forms: sums over all          -/
/- integers n (qseries.ml 948-1130).                                         -/
/- ------------------------------------------------------------------------- -/

structure QSD where
  -- @@FIELDS
  INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS : thm
  CCOT_PI_SYMMETRIC_SUMS : thm
  FAMILY_SUMMABLE_INV_POW_SHIFT : thm
  INV_CSIN_PI_POW_2_FAMILY_SUMS : thm
  LIPSCHITZ_FORMULA_FAMILY_SUMS : thm
  FAMILY_SUMS_INV_POW_SHIFT_NEG : thm
  SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE : thm
  SYMMETRIC_SUMS_INV_POW_2_SHIFT_CORRECTED : thm
  CCOT_PI_SYMMETRIC_SUMS_LINEAR : thm
  FAMILY_SUMMABLE_INV_POW_LINEAR : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupQSD [HolBase] (D : QSeriesDeps) (BQSA : QSA) (BQSB : QSB) (BQSC : QSC) :
    ExceptT String IO QSD := do
  -- @@SCOPE BEGIN
  let { CCOT_PI_PARTIAL_FRACTIONS, CSIN_PI_EQ_0, OPEN_COMPLEX_NONINTEGERS, .. } := BQSA
  let { SUMMABLE_INV_POW_SHIFT_PAIR, SUMMABLE_NORM_INV_POW_SHIFT, .. } := BQSB
  let { HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT, LIPSCHITZ_FORMULA, .. } := BQSC
  let { FAMILY_SUMMABLE_EQ, FAMILY_SUMS_EQ, FAMILY_SUMS_FAMILY_SUM, .. } := D.fsa
  let { FAMILY_SUMMABLE_COMPLEX_LMUL, FAMILY_SUMS_COMPLEX_LMUL, .. } := D.fsb
  let { FAMILY_SUMS_BIJECTION, .. } := D.fsd
  let { FAMILY_SUMMABLE_INT, FAMILY_SUMS_IMP_SYMMETRIC_SUMS, FAMILY_SUMS_SYMMETRIC_SUMS_EQ,
        SYMMETRIC_SUMS_COMPLEX_LMUL, SYMMETRIC_SUMS_EQ, SYMMETRIC_SUMS_SERIES_ALT,
        SYMMETRIC_SUMS_SUB, SYMMETRIC_SUMS_TELESCOPE, .. } := D.fsf
  let { int_add_th, .. } := D.qsession
  let { EXISTS_UNIQUE_THM, .. } := D.fs.qsession
  let { CSIN_CIRCLE, .. } := D.fs.ra.tsb
  let { LIM_INV_N_OFFSET, .. } := D.fs.ra.tsx
  let { COMPLEX_DERIVATIVE_UNIQUE_WITHIN_OPEN, .. } := D.fs.ra.ts.kne
  let { COMPLEX_DIFF_TAC, .. } := D.fs.ra.ts.knk
  let { complex_div, complex_sub, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_RID, COMPLEX_SUB_RZERO, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_POW_1, COMPLEX_POW_MUL, CX_ADD, CX_NEG, .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_1, COMPLEX_INV_MUL, COMPLEX_POW_INV,
        .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_INV_NEG, .. } := D.fs.ra.ts.cn.cxf
  let { INFSUM_UNIQUE, SUMS_INFSUM, .. } := D.fs.ra.ts.cn.qtopology
  let { ARITH_TAC, INT_ARITH_TAC, NUM_REDUCE_CONV, .. } := D.fs.ra.ts.cn.cx.cvx
  let { LIM_NEG, .. } := D.fs.ra.ts.cn.ms.ig.qtopology
  let { FUN_EQ_THM, IMP_CONJ, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_UNIV, LE_REFL, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { o_THM, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { LIM_SUB, .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { int_neg_th, int_of_num_th, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  let INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS ← prove
   r"!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> ((\n. inv((w + Cx(&n)) pow 2) + inv((w - Cx(&n)) pow 2)) sums
            (Cx pi pow 2 / csin(Cx pi * w) pow 2 - inv(w pow 2))) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM (ASSUME_TAC o GEN_REWRITE_RULE RAND_CONV [CSIN_PI_EQ_0]) THEN
    MP_TAC (← SPECL [← q r"1", ← q r"w:complex"]
      HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT) THEN
    ASM_REWRITE_TAC [COMPLEX_POW_1] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN (MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
      COMPLEX_DERIVATIVE_UNIQUE_WITHIN_OPEN)) THEN
    DISCH_THEN (MP_TAC o SPECL
     [← q r"\w. Cx pi * ccos(Cx pi * w) / csin(Cx pi * w)",
      ← q r"--(Cx pi pow 2 / csin(Cx pi * w) pow 2)",
      ← q r"{w | ~(?n. integer n /\ w = Cx n)}"]) THEN
    ASM_REWRITE_TAC [OPEN_COMPLEX_NONINTEGERS, IN_ELIM_THM] THEN
    ANTS_TAC THENL
     [COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC [] THEN
      MP_TAC (← SPEC (← q r"Cx pi * w") CSIN_CIRCLE) THEN
      UNDISCH_TAC (← q r"~(csin(Cx pi * w) = Cx(&0))") THEN
      CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    ANTS_TAC THENL
     [X_GEN_TAC (← q r"y:complex") THEN REWRITE_TAC [← GSYM CSIN_PI_EQ_0] THEN
      DISCH_THEN (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE o
        MATCH_MP CCOT_PI_PARTIAL_FRACTIONS) THEN
      CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o MATCH_MP (← ExceptT.mk (COMPLEX_RING
     (← q r"--Cx(&1) * (a + b) = --c ==> c - a = b")))) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [SUMS_INFSUM] THEN
    MATCH_MP_TAC SUMMABLE_INV_POW_SHIFT_PAIR THEN ARITH_TAC))

  -- Two-sided forms: sums over all integers n. The partial fractions of the
  -- cotangent converge in symmetric order only, those of the higher powers
  -- are summable families.

  let CCOT_PI_SYMMETRIC_SUMS ← prove
   r"!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> ((\n. inv(w + Cx(real_of_int n))) symmetric_sums
            (Cx pi * ccos(Cx pi * w) / csin(Cx pi * w))) (:int)"
   (← do pure (
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [SYMMETRIC_SUMS_SERIES_ALT] THEN
    REWRITE_TAC [int_neg_th, int_of_num_th, CX_NEG, ← GSYM complex_sub] THEN
    ASM_SIMP_TAC [COMPLEX_ADD_RID, CCOT_PI_PARTIAL_FRACTIONS]))

  let FAMILY_SUMMABLE_INV_POW_SHIFT ← prove
   r"!k w. 2 <= k
         ==> family_summable (:int) (\n. inv((w + Cx(real_of_int n)) pow k))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC [← ISPECL [← q r"f:int->complex", ← q r"1", ← q r"1"]
      FAMILY_SUMMABLE_INT] THEN
    REWRITE_TAC [int_neg_th, int_of_num_th, CX_NEG, ← GSYM complex_sub] THEN
    ASM_SIMP_TAC [SUMMABLE_NORM_INV_POW_SHIFT]))

  let INV_CSIN_PI_POW_2_FAMILY_SUMS ← prove
   r"!w. ~(csin(Cx pi * w) = Cx(&0))
       ==> ((\n. inv((w + Cx(real_of_int n)) pow 2)) family_sums
            (Cx pi pow 2 / csin(Cx pi * w) pow 2)) (:int)"
   (← do pure (
    GEN_TAC THEN DISCH_TAC THEN
    SIMP_TAC [FAMILY_SUMS_SYMMETRIC_SUMS_EQ, FAMILY_SUMMABLE_INV_POW_SHIFT,
              LE_REFL] THEN
    REWRITE_TAC [SYMMETRIC_SUMS_SERIES_ALT] THEN
    REWRITE_TAC [int_neg_th, int_of_num_th, CX_NEG, ← GSYM complex_sub] THEN
    ASM_SIMP_TAC [COMPLEX_ADD_RID, INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS]))

  let LIPSCHITZ_FORMULA_FAMILY_SUMS ← prove
   r"!k w. 2 <= k /\ &0 < Im w
         ==> ((\n. inv((w + Cx(real_of_int n)) pow k)) family_sums
              ((--(Cx(&2) * Cx pi * ii)) pow k / Cx(&(FACT(k - 1))) *
               infsum (from 1)
                 (\m. Cx(&m) pow (k - 1) *
                      cexp(Cx(&2) * Cx pi * ii * w) pow m))) (:int)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC [FAMILY_SUMS_SYMMETRIC_SUMS_EQ,
                  FAMILY_SUMMABLE_INV_POW_SHIFT] THEN
    REWRITE_TAC [SYMMETRIC_SUMS_SERIES_ALT] THEN
    REWRITE_TAC [int_neg_th, int_of_num_th, CX_NEG, ← GSYM complex_sub] THEN
    ASM_SIMP_TAC [COMPLEX_ADD_RID, LIPSCHITZ_FORMULA]))

  -- More two-sided sums: the sum of the (w + n)^-k at -w; the differences 1 /
  -- (w + n) - 1 / (w + n + 1) telescope to 0 in symmetric order; the sums
  -- over n of 1 / (n z + w) and of (n z + w)^-k, for z not 0, and the effect
  -- of z |-> -1/z on them.

  let FAMILY_SUMS_INV_POW_SHIFT_NEG ← prove
   r"!k w l. ((\n. inv((w + Cx(real_of_int n)) pow k)) family_sums l) (:int)
           ==> ((\n. inv((--w + Cx(real_of_int n)) pow k)) family_sums
                (--Cx(&1)) pow k * l) (:int)"
   (← do pure (
    REPEAT GEN_TAC THEN
    MP_TAC (← ISPECL
     [← q r"(--):int->int", ← q r"(:int)",
      ← q r"\n. inv((w + Cx(real_of_int n)) pow k)", ← q r"l:complex"]
     FAMILY_SUMS_BIJECTION) THEN
    REWRITE_TAC [IN_UNIV] THEN ANTS_TAC THENL
     [X_GEN_TAC (← q r"i:int") THEN REWRITE_TAC [EXISTS_UNIQUE_THM] THEN
      CONJ_TAC THENL
       [EXISTS_TAC (← q r"--i:int") THEN INT_ARITH_TAC, INT_ARITH_TAC],
      DISCH_THEN (SUBST1_TAC o SYM)] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"(--Cx(&1)) pow k") o
      MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] FAMILY_SUMS_EQ) THEN
    REWRITE_TAC [IN_UNIV, o_THM, int_neg_th, CX_NEG] THEN X_GEN_TAC (← q r"n:int") THEN
    SUBST1_TAC (← ExceptT.mk (COMPLEX_RING
     (← q r"--w + Cx(real_of_int n) = --Cx(&1) * (w + --Cx(real_of_int n))"))) THEN
    REWRITE_TAC [COMPLEX_POW_MUL, COMPLEX_INV_MUL, ← GSYM COMPLEX_POW_INV,
                 COMPLEX_INV_NEG, COMPLEX_INV_1]))

  let SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE ← prove
   r"!w. ((\n. inv(w + Cx(real_of_int n)) - inv(w + Cx(real_of_int(n + &1))))
        symmetric_sums Cx(&0)) (:int)"
   (← do pure (
    GEN_TAC THEN
    MP_TAC (← ISPECL [← q r"\n:int. inv(w + Cx(real_of_int n))", ← q r"Cx(&0)"]
      SYMMETRIC_SUMS_TELESCOPE) THEN
    REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [int_neg_th, int_add_th, int_of_num_th, CX_NEG, CX_ADD] THEN
    SUBGOAL_THEN (← q r"Cx(&0) = --Cx(&0) - Cx(&0)") SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING, ALL_TAC] THEN
    MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       (← q r"(\n. inv(w + --Cx(&n))) = (\n. --inv(Cx(&n) + --w))")
      SUBST1_TAC THENL
       [REWRITE_TAC [FUN_EQ_THM, ← GSYM COMPLEX_INV_NEG] THEN GEN_TAC THEN
        AP_TERM_TAC THEN CONV_TAC COMPLEX_RING,
        MATCH_MP_TAC LIM_NEG THEN REWRITE_TAC [LIM_INV_N_OFFSET]],
      SUBGOAL_THEN
       (← q r"(\n. inv(w + Cx(&n) + Cx(&1))) = (\n. inv(Cx(&n) + (w + Cx(&1))))")
      SUBST1_TAC THENL
       [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
        CONV_TAC COMPLEX_RING,
        REWRITE_TAC [LIM_INV_N_OFFSET]]]))

  let SYMMETRIC_SUMS_INV_POW_2_SHIFT_CORRECTED ← prove
   r"!w. ((\n. inv((w + Cx(real_of_int n)) pow 2) -
             (inv(w + Cx(real_of_int n)) - inv(w + Cx(real_of_int(n + &1)))))
        symmetric_sums
        family_sum (:int) (\n. inv((w + Cx(real_of_int n)) pow 2))) (:int)"
   (← do pure (
    GEN_TAC THEN
    GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [← GSYM COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC SYMMETRIC_SUMS_SUB THEN
    REWRITE_TAC [SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE] THEN
    MATCH_MP_TAC FAMILY_SUMS_IMP_SYMMETRIC_SUMS THEN
    REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM] THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_INV_POW_SHIFT THEN REWRITE_TAC [LE_REFL]))

  let CCOT_PI_SYMMETRIC_SUMS_LINEAR ← prove
   r"!z w. ~(z = Cx(&0)) /\ ~(csin(Cx pi * w / z) = Cx(&0))
         ==> ((\n. inv(Cx(real_of_int n) * z + w)) symmetric_sums
              (Cx pi / z * ccos(Cx pi * w / z) / csin(Cx pi * w / z)))
             (:int)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"inv z:complex") o
      MATCH_MP SYMMETRIC_SUMS_COMPLEX_LMUL o
      MATCH_MP CCOT_PI_SYMMETRIC_SUMS) THEN
    SUBGOAL_THEN
     (← q r"Cx pi / z * ccos(Cx pi * w / z) / csin(Cx pi * w / z) =
      inv z * Cx pi * ccos(Cx pi * w / z) / csin(Cx pi * w / z)")
    SUBST1_TAC THENL
     [REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING, ALL_TAC] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SYMMETRIC_SUMS_EQ) THEN
    X_GEN_TAC (← q r"n:int") THEN DISCH_TAC THEN
    REWRITE_TAC [← GSYM COMPLEX_INV_MUL] THEN AP_TERM_TAC THEN
    UNDISCH_TAC (← q r"~(z = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD))

  let FAMILY_SUMMABLE_INV_POW_LINEAR ← prove
   r"!k z w. 2 <= k /\ ~(z = Cx(&0))
           ==> family_summable (:int)
                 (\n. inv((Cx(real_of_int n) * z + w) pow k))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"k:num", ← q r"w / z:complex"] FAMILY_SUMMABLE_INV_POW_SHIFT) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"inv(z pow k)") o
      MATCH_MP FAMILY_SUMMABLE_COMPLEX_LMUL) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] FAMILY_SUMMABLE_EQ) THEN
    X_GEN_TAC (← q r"n:int") THEN DISCH_TAC THEN
    REWRITE_TAC [← GSYM COMPLEX_INV_MUL, ← GSYM COMPLEX_POW_MUL] THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC (← q r"~(z = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD))

  -- @@RETURN BEGIN
  pure { INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS, CCOT_PI_SYMMETRIC_SUMS,
         FAMILY_SUMMABLE_INV_POW_SHIFT, INV_CSIN_PI_POW_2_FAMILY_SUMS,
         LIPSCHITZ_FORMULA_FAMILY_SUMS, FAMILY_SUMS_INV_POW_SHIFT_NEG,
         SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE, SYMMETRIC_SUMS_INV_POW_2_SHIFT_CORRECTED,
         CCOT_PI_SYMMETRIC_SUMS_LINEAR, FAMILY_SUMMABLE_INV_POW_LINEAR }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The inversion of the linear family sums; Lambert series: the double       -/
/- family and its sum in three ways, the coefficients m^k (divisor power     -/
/- sums), evaluation from divisor sums (qseries.ml 1131-1455).               -/
/- ------------------------------------------------------------------------- -/

structure QSE where
  -- @@FIELDS
  FAMILY_SUM_INV_POW_LINEAR_INVERSION : thm
  LAMBERT_FAMILY_SUMMABLE : thm
  LAMBERT_SERIES_SUMS : thm
  LAMBERT_SERIES_DIVISORS : thm
  LAMBERT_SERIES_POWERS : thm
  SUMMABLE_NORM_POW_MUL_GP : thm
  LAMBERT_SERIES_DIVISOR_SUM : thm
  SUMMABLE_DIVISOR_SUM_MUL_POW : thm
  LAMBERT_SERIES_DIVISOR_SUM_POWERS : thm
  LAMBERT_SERIES_SUMS_EQ : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupQSE [HolBase] (D : QSeriesDeps) (BQSB : QSB) (BQSD : QSD) :
    ExceptT String IO QSE := do
  -- @@SCOPE BEGIN
  let { SUMMABLE_POW_MUL_GP, .. } := BQSB
  let { FAMILY_SUMMABLE_INV_POW_LINEAR, .. } := BQSD
  let { FAMILY_SUM_EQ, FAMILY_SUM_FINITE, FAMILY_SUM_UNIQUE, FAMILY_SUMMABLE_EQ,
        .. } := D.fsa
  let { FAMILY_SUM_COMPLEX_LMUL, .. } := D.fsb
  let { FAMILY_SUMMABLE_COMPARISON, FAMILY_SUMMABLE_CX, .. } := D.fsc
  let { FAMILY_SUMMABLE_COLUMN, FAMILY_SUMMABLE_COMPLEX_MUL, FAMILY_SUMMABLE_ROW,
        FAMILY_SUMS_FST, FAMILY_SUMS_PARTITION, FAMILY_SUMS_SND, .. } := D.fse
  let { FAMILY_SUM_INFSUM, FAMILY_SUMMABLE_SERIES, FAMILY_SUMS_SERIES,
        FAMILY_SUMS_SERIES_EQ, .. } := D.fsf
  let { EQ_MULT_LCANCEL, FST, LE_MULT_LCANCEL, LE_MULT_RCANCEL, .. } := D.qsession
  let { REAL_OF_NUM_DIVISOR_SUM, .. } := D.qmult
  let { SUMS_SUMMABLE, .. } := D.qtop
  let { REAL_SUMMABLE, REAL_SUMMABLE_COMPLEX, .. } := D.fs.rzc
  let { REAL_SUMMABLE_GP, .. } := D.fs.rze
  let { SUMMABLE_REINDEX, .. } := D.gm.ky.qtopology
  let { divides, .. } := D.gm.ky.mt.qsession
  let { SERIES_COMPLEX_LMUL, .. } := D.fs.ra.ts.knc
  let { SUMS_GP, .. } := D.fs.ra.ts.knn
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { complex_div, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_MUL_ASSOC, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_POW_ADD, COMPLEX_POW_MUL, COMPLEX_POW_POW, CX_MUL, CX_NEG,
        CX_POW, .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_INV, COMPLEX_INV_MUL, COMPLEX_POW_INV,
        .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_NORM_MUL, COMPLEX_NORM_POW, .. } := D.fs.ra.ts.cn.cxf
  let { VSUM_COMPLEX_RMUL, VSUM_CX, .. } := D.fs.ra.ts.cn.cxi
  let { INFSUM_UNIQUE, .. } := D.fs.ra.ts.cn.qtopology
  let { REAL_POW_1_LT, .. } := D.fs.ra.ts.cn.qsession
  let { MULT_EQ_0, MULT_SYM, .. } := D.fs.ra.ts.cn.ms.qsession
  let { SERIES_UNIQUE, SUMS_EQ, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, .. } := D.fs.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, .. } := D.fs.ra.ts.cn.cx.cpx
  let { FINITE_CROSS, IN_CROSS, SND, .. } := D.fs.ra.ts.cn.ms.ig.qsession
  let { DE_MORGAN_THM, EQ_IMP, EXISTS_PAIR_THM, EXTENSION, FINITE_NUMSEG, FINITE_SUBSET,
        .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FORALL_PAIR_THM, IMP_CONJ, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, LE_1, LEFT_IMP_EXISTS_THM, MULT_CLAUSES, PAIR_EQ,
        REAL_ABS_NUM, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_LMUL, REAL_LT_IMP_LE, .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { SUBSET, .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, o_THM, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { NORM_POS_LE, REAL_ABS_NORM, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_EQ, VSUM_IMAGE, .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { REAL_POW_MONO_INV, .. } := D.fs.ra.ts.cn.ms.ig.dv.qsession
  let { ADD_SUB, int_neg_th, REAL_ABS_POW, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  let FAMILY_SUM_INV_POW_LINEAR_INVERSION ← prove
   r"!k z c. 2 <= k /\ ~(z = Cx(&0))
           ==> family_sum (:int)
                 (\d. inv((Cx(real_of_int c) * --inv z + Cx(real_of_int d))
                          pow k)) =
               z pow k *
               family_sum (:int)
                 (\d. inv((Cx(real_of_int d) * z + Cx(real_of_int(--c)))
                          pow k))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"k:num", ← q r"z:complex", ← q r"Cx(real_of_int(--c))"]
      FAMILY_SUMMABLE_INV_POW_LINEAR) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (SUBST1_TAC o SYM o SPEC (← q r"z pow k") o
      MATCH_MP FAMILY_SUM_COMPLEX_LMUL) THEN
    MATCH_MP_TAC FAMILY_SUM_EQ THEN X_GEN_TAC (← q r"d:int") THEN DISCH_TAC THEN
    REWRITE_TAC [int_neg_th, CX_NEG] THEN
    SUBGOAL_THEN
     (← q r"Cx(real_of_int c) * --inv z + Cx(real_of_int d) =
      (Cx(real_of_int d) * z + --Cx(real_of_int c)) * inv z")
    SUBST1_TAC THENL
     [UNDISCH_TAC (← q r"~(z = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD, ALL_TAC] THEN
    REWRITE_TAC [COMPLEX_POW_MUL, COMPLEX_INV_MUL, COMPLEX_POW_INV,
                 COMPLEX_INV_INV] THEN
    CONV_TAC COMPLEX_RING))

  -- Lambert series.  The double family, and its sum in three ways.

  let LAMBERT_FAMILY_SUMMABLE ← prove
   r"!a q. norm q < &1 /\
         summable (from 1) (\m. lift(norm(a m * q pow m)))
         ==> family_summable (from 1 CROSS from 1)
              (\x:num#num. a(FST x) * q pow (FST x * SND x))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
    EXISTS_TAC
     (← q r"\x:num#num. norm(a(FST x) * q pow (FST x)) *
                norm(q:complex) pow (SND x - 1)") THEN
    CONJ_TAC THENL
     [REWRITE_TAC [← GSYM FAMILY_SUMMABLE_CX, CX_MUL] THEN
      MP_TAC (← ISPECL
       [← q r"from 1", ← q r"from 1",
        ← q r"\m. Cx(norm((a:num->complex) m * q pow m))",
        ← q r"\n. Cx(norm(q:complex) pow (n - 1))"]
       FAMILY_SUMMABLE_COMPLEX_MUL) THEN
      ANTS_TAC THENL
       [ALL_TAC,
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] FAMILY_SUMMABLE_EQ) THEN
        REWRITE_TAC [FORALL_PAIR_THM]] THEN
      REWRITE_TAC [FAMILY_SUMMABLE_SERIES, COMPLEX_NORM_CX, REAL_ABS_NORM] THEN
      ASM_REWRITE_TAC [] THEN
      MP_TAC (← ISPECL [← q r"1", ← q r"\n. lift(abs(norm(q:complex) pow (n - 1)))", ← q r"0"]
        SUMMABLE_REINDEX) THEN
      REWRITE_TAC [ADD_CLAUSES, ADD_SUB] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
      REWRITE_TAC [REAL_ABS_POW, REAL_ABS_NORM] THEN
      MP_TAC (← ISPECL [← q r"norm(q:complex)", ← q r"from 0"] REAL_SUMMABLE_GP) THEN
      ASM_REWRITE_TAC [REAL_ABS_NORM, REAL_SUMMABLE, o_DEF],
      REWRITE_TAC [FORALL_PAIR_THM, IN_CROSS, IN_FROM] THEN
      MAP_EVERY X_GEN_TAC [← q r"m:num", ← q r"n:num"] THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"m * n = m + m * (n - 1)") SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM (← CONJUNCT2 MULT_CLAUSES)] THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC,
        ALL_TAC] THEN
      REWRITE_TAC [COMPLEX_POW_ADD, COMPLEX_MUL_ASSOC] THEN
      GEN_REWRITE_TAC LAND_CONV [COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE] THEN
      REWRITE_TAC [COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
      ASM_SIMP_TAC [NORM_POS_LE, REAL_LT_IMP_LE] THEN
      GEN_REWRITE_TAC LAND_CONV [← ARITH_RULE (← q r"x = 1 * x")] THEN
      ASM_REWRITE_TAC [LE_MULT_RCANCEL]]))

  let LAMBERT_SERIES_SUMS ← (do
    let lemma ← prove
     r"!n. ~(n = 0)
         ==> FINITE {x:num#num | x IN from 1 CROSS from 1 /\
                                 FST x * SND x = n} /\
             IMAGE FST {x:num#num | x IN from 1 CROSS from 1 /\
                                    FST x * SND x = n} =
             {d | d divides n} /\
             (!x y. x IN {x:num#num | x IN from 1 CROSS from 1 /\
                                      FST x * SND x = n} /\
                    y IN {x:num#num | x IN from 1 CROSS from 1 /\
                                      FST x * SND x = n} /\
                    FST x = FST y
                    ==> x = y)"
     (← do pure (
      GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC (← q r"(1..n) CROSS (1..n)") THEN
        SIMP_TAC [FINITE_CROSS, FINITE_NUMSEG] THEN
        REWRITE_TAC [SUBSET, FORALL_PAIR_THM, IN_ELIM_THM, IN_CROSS, IN_FROM,
                     IN_NUMSEG] THEN
        MAP_EVERY X_GEN_TAC [← q r"a:num", ← q r"b:num"] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        CONJ_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [← ARITH_RULE (← q r"a = a * 1")] THEN
          ASM_REWRITE_TAC [LE_MULT_LCANCEL],
          GEN_REWRITE_TAC LAND_CONV [← ARITH_RULE (← q r"b = 1 * b")] THEN
          ASM_REWRITE_TAC [LE_MULT_RCANCEL]],
        REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM, EXISTS_PAIR_THM,
                     IN_CROSS, IN_FROM, divides] THEN
        X_GEN_TAC (← q r"d:num") THEN EQ_TAC THENL
         [REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
          MAP_EVERY X_GEN_TAC [← q r"a:num", ← q r"b:num"] THEN STRIP_TAC THEN
          EXISTS_TAC (← q r"b:num") THEN ASM_REWRITE_TAC [],
          DISCH_THEN (X_CHOOSE_TAC (← q r"t:num")) THEN
          MAP_EVERY EXISTS_TAC [← q r"d:num", ← q r"t:num"] THEN
          UNDISCH_TAC (← q r"~(n = 0)") THEN
          ASM_REWRITE_TAC [MULT_EQ_0, DE_MORGAN_THM] THEN ARITH_TAC],
        REWRITE_TAC [FORALL_PAIR_THM, IN_ELIM_THM, IN_CROSS, IN_FROM,
                     PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [← q r"a:num", ← q r"b:num", ← q r"c:num", ← q r"d:num"] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
        UNDISCH_TAC (← q r"c * d:num = n") THEN
        FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
        UNDISCH_TAC (← q r"a * b:num = n") THEN
        DISCH_THEN (SUBST1_TAC o SYM) THEN
        REWRITE_TAC [EQ_MULT_LCANCEL] THEN ASM_ARITH_TAC]))
    prove
     r"!a q. norm q < &1 /\
         summable (from 1) (\m. lift(norm(a m * q pow m)))
         ==> ((\m. a m * q pow m / (Cx(&1) - q pow m)) sums
              family_sum (from 1 CROSS from 1)
               (\x:num#num. a(FST x) * q pow (FST x * SND x))) (from 1) /\
             ((\n. vsum {d | d divides n} a * q pow n) sums
              family_sum (from 1 CROSS from 1)
               (\x:num#num. a(FST x) * q pow (FST x * SND x))) (from 1) /\
             ((\c. infsum (from 1) (\m. a m * (q pow c) pow m)) sums
              family_sum (from 1 CROSS from 1)
               (\x:num#num. a(FST x) * q pow (FST x * SND x))) (from 1)"
     (← do pure (
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP LAMBERT_FAMILY_SUMMABLE) THEN
      FIRST_X_ASSUM (CONJUNCTS_THEN ASSUME_TAC) THEN REPEAT CONJ_TAC THENL
       [MP_TAC (← ISPECL
         [← q r"from 1", ← q r"from 1",
          ← q r"\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)"]
         FAMILY_SUMS_FST) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        X_GEN_TAC (← q r"m:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
        REWRITE_TAC [FST, SND] THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
        MP_TAC (← ISPECL
         [← q r"from 1", ← q r"from 1",
          ← q r"\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)",
          ← q r"m:num"] FAMILY_SUMMABLE_ROW) THEN
        ASM_REWRITE_TAC [IN_FROM, FST, SND] THEN
        REWRITE_TAC [FAMILY_SUMMABLE_SERIES] THEN
        DISCH_THEN (fun th => tactic_of do
          pure (REWRITE_TAC [(← MATCH_MP FAMILY_SUMS_SERIES_EQ th)])) THEN
        REWRITE_TAC [complex_div, ← GSYM COMPLEX_MUL_ASSOC] THEN
        MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
        MP_TAC (← ISPECL [← q r"1", ← q r"(q:complex) pow m"] SUMS_GP) THEN
        REWRITE_TAC [COMPLEX_POW_POW, MULT_CLAUSES, complex_div] THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [COMPLEX_NORM_POW] THEN
        MATCH_MP_TAC REAL_POW_1_LT THEN
        ASM_SIMP_TAC [NORM_POS_LE, LE_1],
        MP_TAC (← ISPECL
         [← q r"\x:num#num. FST x * SND x", ← q r"from 1 CROSS from 1", ← q r"from 1",
          ← q r"\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)"]
         FAMILY_SUMS_PARTITION) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC [FORALL_PAIR_THM, IN_CROSS, IN_FROM] THEN
          REWRITE_TAC [← ARITH_RULE (← q r"1 <= n <=> ~(n = 0)"), MULT_EQ_0] THEN
          CONV_TAC (fun t => TAUT t),
          ALL_TAC] THEN
        DISCH_THEN (MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN
        MP_TAC (← SPEC (← q r"n:num") lemma) THEN
        ASM_SIMP_TAC [LE_1, FAMILY_SUM_FINITE] THEN STRIP_TAC THEN
        FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        W (MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o rand o snd) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC [← GSYM VSUM_COMPLEX_RMUL] THEN
        MATCH_MP_TAC VSUM_EQ THEN
        SIMP_TAC [FORALL_PAIR_THM, IN_ELIM_THM, o_THM],
        MP_TAC (← ISPECL
         [← q r"from 1", ← q r"from 1",
          ← q r"\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)"]
         FAMILY_SUMS_SND) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        X_GEN_TAC (← q r"c:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
        REWRITE_TAC [FST, SND] THEN
        MP_TAC (← ISPECL
         [← q r"from 1", ← q r"from 1",
          ← q r"\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)",
          ← q r"c:num"] FAMILY_SUMMABLE_COLUMN) THEN
        ASM_REWRITE_TAC [IN_FROM, FST, SND] THEN
        DISCH_THEN (SUBST1_TAC o MATCH_MP FAMILY_SUM_INFSUM) THEN
        REWRITE_TAC [COMPLEX_POW_POW] THEN
        GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [MULT_SYM] THEN
        REWRITE_TAC []])))

  let LAMBERT_SERIES_DIVISORS ← prove
   r"!a q. norm q < &1 /\
         summable (from 1) (\m. lift(norm(a m * q pow m)))
         ==> ((\n. vsum {d | d divides n} a * q pow n) sums
              infsum (from 1) (\m. a m * q pow m / (Cx(&1) - q pow m)))
             (from 1)"
   (REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE)
      (ACCEPT_TAC o CONJUNCT1) o MATCH_MP LAMBERT_SERIES_SUMS))

  let LAMBERT_SERIES_POWERS ← prove
   r"!a q. norm q < &1 /\
         summable (from 1) (\m. lift(norm(a m * q pow m)))
         ==> ((\c. infsum (from 1) (\m. a m * (q pow c) pow m)) sums
              infsum (from 1) (\m. a m * q pow m / (Cx(&1) - q pow m)))
             (from 1)"
   (REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE)
      (ACCEPT_TAC o CONJUNCT2) o MATCH_MP LAMBERT_SERIES_SUMS))

  -- The coefficients a(m) = m^k: divisor power sums.

  let SUMMABLE_NORM_POW_MUL_GP ← prove
   r"!s k z. norm z < &1
           ==> summable s (\n. lift(norm(Cx(&n) pow k * z pow n)))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_POW, COMPLEX_NORM_CX,
                 REAL_ABS_NUM] THEN
    MP_TAC (← ISPECL [← q r"s:num->bool", ← q r"k:num", ← q r"Cx(norm(z:complex))"]
      SUMMABLE_POW_MUL_GP) THEN
    ASM_REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NORM] THEN
    REWRITE_TAC [← GSYM CX_POW, ← GSYM CX_MUL] THEN
    REWRITE_TAC [← REWRITE_RULE [o_DEF] (← GSYM REAL_SUMMABLE_COMPLEX),
                 ← REWRITE_RULE [o_DEF] (← GSYM REAL_SUMMABLE)]))

  let LAMBERT_SERIES_DIVISOR_SUM ← prove
   r"!k q. norm q < &1
         ==> ((\n. Cx(&(divisor_sum k n)) * q pow n) sums
              infsum (from 1)
                (\m. Cx(&m) pow k * q pow m / (Cx(&1) - q pow m))) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\m. Cx(&m) pow k", ← q r"q:complex"] LAMBERT_SERIES_DIVISORS) THEN
    ASM_SIMP_TAC [SUMMABLE_NORM_POW_MUL_GP] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
    REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC [REAL_OF_NUM_DIVISOR_SUM, LE_1, ← GSYM CX_POW, VSUM_CX]))

  let SUMMABLE_DIVISOR_SUM_MUL_POW ← prove
   r"!k q. norm q < &1
         ==> summable (from 1) (\n. Cx(&(divisor_sum k n)) * q pow n)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMS_SUMMABLE THEN
    EXISTS_TAC
     (← q r"infsum (from 1) (\m. Cx(&m) pow k * q pow m / (Cx(&1) - q pow m))") THEN
    ASM_SIMP_TAC [LAMBERT_SERIES_DIVISOR_SUM]))

  let LAMBERT_SERIES_DIVISOR_SUM_POWERS ← prove
   r"!k q. norm q < &1
         ==> ((\c. infsum (from 1) (\m. Cx(&m) pow k * (q pow c) pow m)) sums
              infsum (from 1) (\n. Cx(&(divisor_sum k n)) * q pow n))
             (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\m. Cx(&m) pow k", ← q r"q:complex"] LAMBERT_SERIES_POWERS) THEN
    ASM_SIMP_TAC [SUMMABLE_NORM_POW_MUL_GP] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
    ASM_SIMP_TAC [LAMBERT_SERIES_DIVISOR_SUM]))

  -- Evaluating a Lambert series from the sums of its coefficients over
  -- divisors; the Moebius function.

  let LAMBERT_SERIES_SUMS_EQ ← prove
   r"!a q l. norm q < &1 /\
           summable (from 1) (\m. lift(norm(a m * q pow m))) /\
           ((\n. vsum {d | d divides n} a * q pow n) sums l) (from 1)
           ==> ((\m. a m * q pow m / (Cx(&1) - q pow m)) sums l) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"q:complex"] LAMBERT_SERIES_SUMS) THEN
    ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"l = family_sum (from 1 CROSS from 1)
                   (\x:num#num. a(FST x) * q pow (FST x * SND x))")
     (fun th => ASM_REWRITE_TAC [th]) THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [← q r"\n. vsum {d | d divides n} (a:num->complex) * q pow n", ← q r"from 1"] THEN
    ASM_REWRITE_TAC []))

  -- @@RETURN BEGIN
  pure { FAMILY_SUM_INV_POW_LINEAR_INVERSION, LAMBERT_FAMILY_SUMMABLE, LAMBERT_SERIES_SUMS,
         LAMBERT_SERIES_DIVISORS, LAMBERT_SERIES_POWERS, SUMMABLE_NORM_POW_MUL_GP,
         LAMBERT_SERIES_DIVISOR_SUM, SUMMABLE_DIVISOR_SUM_MUL_POW,
         LAMBERT_SERIES_DIVISOR_SUM_POWERS, LAMBERT_SERIES_SUMS_EQ }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The Moebius and totient Lambert series; Lambert series with a second      -/
/- sequence of coefficients (qseries.ml 1455-1767).                          -/
/- ------------------------------------------------------------------------- -/

structure QSF where
  -- @@FIELDS
  LAMBERT_SERIES_MOBIUS : thm
  SUMS_NUM_MUL_GP : thm
  LAMBERT_SERIES_PHI : thm
  LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS : thm
  LAMBERT_SERIES_DIRICHLET_CONVOLUTION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupQSF [HolBase] (D : QSeriesDeps) (BQSE : QSE) :
    ExceptT String IO QSF := do
  -- @@SCOPE BEGIN
  let { LAMBERT_FAMILY_SUMMABLE, LAMBERT_SERIES_SUMS_EQ, SUMMABLE_NORM_POW_MUL_GP,
        .. } := BQSE
  let { FAMILY_SUM_FINITE, FAMILY_SUM_UNIQUE, FAMILY_SUMS_FAMILY_SUM, .. } := D.fsa
  let { FAMILY_SUMMABLE_CMUL, FAMILY_SUMS_COMPLEX_LMUL, .. } := D.fsb
  let { FAMILY_SUMMABLE_COMPARISON, FAMILY_SUMMABLE_NORM, .. } := D.fsc
  let { FAMILY_SUMMABLE_COLUMN, FAMILY_SUMS_PARTITION, FAMILY_SUMS_SND, .. } := D.fse
  let { FAMILY_SUM_INFSUM, FAMILY_SUMS_SERIES, .. } := D.fsf
  let { EQ_MULT_LCANCEL, FST, LE_MULT_LCANCEL, LE_MULT_RCANCEL, REAL_OF_NUM_SUM,
        .. } := D.qsession
  let { DIVISORSUM_MOBIUS, PHI_DIVISORSUM, REAL_ABS_MOBIUS, .. } := D.qmult
  let { FINITE_DIVISORS, .. } := D.qprime
  let { PHI_LIMIT, .. } := D.qpock
  let { LIM_N_TIMES_POWN, LIM_POWN, .. } := D.fs.ra.tsx
  let { SUMMABLE_COMPARISON, .. } := D.fs.ra.qtopology
  let { DIV_MULT, .. } := D.fs.ra.qsession
  let { divides, .. } := D.gm.ky.mt.qsession
  let { LIM_COMPLEX_LMUL, .. } := D.fs.ra.ts.knb
  let { SERIES_FINITE_SUPPORT, .. } := D.fs.ra.ts.qtopology
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { complex_pow, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_POW_1, COMPLEX_POW_POW, COMPLEX_VEC_0, CX_ADD,
        .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_NORM_MUL, COMPLEX_NORM_POW, .. } := D.fs.ra.ts.cn.cxf
  let { VSUM_COMPLEX_RMUL, VSUM_CX, .. } := D.fs.ra.ts.cn.cxi
  let { INFSUM_UNIQUE, .. } := D.fs.ra.ts.cn.qtopology
  let { FROM_INTER_NUMSEG, .. } := D.fs.ra.ts.cn.ms.qmisc
  let { MULT_EQ_0, MULT_SYM, .. } := D.fs.ra.ts.cn.ms.qsession
  let { SUMS_EQ, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, INDUCT_TAC, REAL_ARITH, REAL_ARITH_TAC,
        .. } := D.fs.ra.ts.cn.cx.cvx
  let { REAL_POW_1, .. } := D.fs.ra.ts.cn.cx.cpx
  let { FINITE_CROSS, IN_CROSS, SND, .. } := D.fs.ra.ts.cn.ms.ig.qsession
  let { ARITH_EQ, DE_MORGAN_THM, EQ_IMP, ETA_AX, EXISTS_PAIR_THM, EXTENSION, FINITE_NUMSEG,
        FINITE_SING, FINITE_SUBSET, .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FORALL_PAIR_THM, FUN_EQ_THM, IMP_CONJ, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_INTER, IN_NUMSEG, IN_SING, LE_1, LEFT_IMP_EXISTS_THM,
        PAIR_EQ, REAL_ABS_MUL, REAL_ABS_NUM, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_MUL, REAL_LE_RMUL, .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LID, REAL_OF_NUM_LE, REAL_OF_NUM_SUC, REAL_POW_LE, SUBSET,
        .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, o_THM, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { LIFT_CMUL, .. } := D.fs.ra.ts.cn.cx.cvx.vec2
  let { NORM_LIFT, NORM_POS_LE, REAL_ABS_NORM, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_CLAUSES_NUMSEG, VSUM_EQ, VSUM_IMAGE, VSUM_SING,
        .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { LIM_CONST, LIM_SUB, .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { REAL_ABS_ABS, .. } := D.fs.ra.ts.cn.ms.ig.dv.qsession
  let { sums, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology2
  let { REAL_ABS_POW, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  let LAMBERT_SERIES_MOBIUS ← prove
   r"!q. norm q < &1
       ==> ((\m. Cx(mobius m) * q pow m / (Cx(&1) - q pow m)) sums q)
           (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAMBERT_SERIES_SUMS_EQ THEN
    ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUMMABLE_COMPARISON THEN
      EXISTS_TAC (← q r"\m. norm(q:complex) pow m") THEN CONJ_TAC THENL
       [MP_TAC (← ISPECL [← q r"from 1", ← q r"0", ← q r"q:complex"]
          SUMMABLE_NORM_POW_MUL_GP) THEN
        ASM_REWRITE_TAC [complex_pow, COMPLEX_MUL_LID, COMPLEX_NORM_POW, o_DEF],
        EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN
        REWRITE_TAC [NORM_LIFT, COMPLEX_NORM_MUL, COMPLEX_NORM_CX,
                     COMPLEX_NORM_POW, REAL_ABS_MUL, REAL_ABS_ABS,
                     REAL_ABS_POW, REAL_ABS_NORM] THEN
        GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC [REAL_ABS_MOBIUS, REAL_POW_LE, NORM_POS_LE]],
      MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC (← q r"\n. (if n = 1 then Cx(&1) else Cx(&0)) * q pow n") THEN
      CONJ_TAC THENL
       [X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC [VSUM_CX, (← REWRITE_RULE [ETA_AX] DIVISORSUM_MOBIUS)] THEN
        COND_CASES_TAC THEN REWRITE_TAC [],
        MP_TAC (← ISPECL
         [← q r"\n. (if n = 1 then Cx(&1) else Cx(&0)) * (q:complex) pow n",
          ← q r"{1}", ← q r"from 1"] SERIES_FINITE_SUPPORT) THEN
        SUBGOAL_THEN (← q r"{1} INTER from 1 = {1}") SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_INTER, IN_SING, IN_FROM] THEN ARITH_TAC,
          ALL_TAC] THEN
        REWRITE_TAC [FINITE_SING, VSUM_SING, IN_SING, COMPLEX_POW_1,
                     COMPLEX_MUL_LID] THEN
        DISCH_THEN MATCH_MP_TAC THEN
        SIMP_TAC [COMPLEX_MUL_LZERO, COMPLEX_VEC_0]]]))

  -- The series of n z^n in closed form, and the Lambert series of Euler's
  -- totient function.

  let SUMS_NUM_MUL_GP ← prove
   r"!z. norm z < &1
       ==> ((\n. Cx(&n) * z pow n) sums z / (Cx(&1) - z) pow 2) (from 1)"
   (← do pure (
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"~(z = Cx(&1))") ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC (← q r"norm(Cx(&1)) < &1") THEN
      REWRITE_TAC [COMPLEX_NORM_CX] THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!N. vsum (1..N) (\n. Cx(&n) * z pow n) =
        z / (Cx(&1) - z) pow 2 -
        z / (Cx(&1) - z) * (Cx(&N) * z pow N) -
        z / (Cx(&1) - z) pow 2 * z pow N")
    ASSUME_TAC THENL
     [INDUCT_TAC THEN
      ASM_REWRITE_TAC [VSUM_CLAUSES_NUMSEG, ← ARITH_RULE (← q r"1 <= SUC n")] THEN
      REWRITE_TAC [ARITH_EQ, complex_pow, ← GSYM REAL_OF_NUM_SUC, CX_ADD,
                   COMPLEX_VEC_0] THEN
      UNDISCH_TAC (← q r"~(z = Cx(&1))") THEN CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    ASM_REWRITE_TAC [sums, FROM_INTER_NUMSEG] THEN
    SUBGOAL_THEN
     (← q r"z / (Cx(&1) - z) pow 2 =
      z / (Cx(&1) - z) pow 2 - z / (Cx(&1) - z) * Cx(&0) -
      z / (Cx(&1) - z) pow 2 * Cx(&0)")
     (fun th => GEN_REWRITE_TAC LAND_CONV [th])
    THENL [CONV_TAC COMPLEX_RING, ALL_TAC] THEN
    MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC [LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_SIMP_TAC [LIM_N_TIMES_POWN],
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_SIMP_TAC [LIM_POWN]]))

  let LAMBERT_SERIES_PHI ← prove
   r"!q. norm q < &1
       ==> ((\m. Cx(&(phi m)) * q pow m / (Cx(&1) - q pow m)) sums
            q / (Cx(&1) - q) pow 2) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LAMBERT_SERIES_SUMS_EQ THEN
    ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUMMABLE_COMPARISON THEN
      EXISTS_TAC (← q r"\m. &m * norm(q:complex) pow m") THEN CONJ_TAC THENL
       [MP_TAC (← ISPECL [← q r"from 1", ← q r"1", ← q r"q:complex"]
          SUMMABLE_NORM_POW_MUL_GP) THEN
        ASM_REWRITE_TAC [COMPLEX_POW_1, COMPLEX_NORM_MUL, COMPLEX_NORM_CX,
                         REAL_ABS_NUM, COMPLEX_NORM_POW, REAL_POW_1, o_DEF],
        EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN
        REWRITE_TAC [NORM_LIFT, COMPLEX_NORM_MUL, COMPLEX_NORM_CX,
                     COMPLEX_NORM_POW, REAL_ABS_MUL, REAL_ABS_ABS,
                     REAL_ABS_POW, REAL_ABS_NORM, REAL_ABS_NUM] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC [REAL_OF_NUM_LE, PHI_LIMIT, REAL_POW_LE, NORM_POS_LE]],
      MATCH_MP_TAC SUMS_EQ THEN
      EXISTS_TAC (← q r"\n. Cx(&n) * (q:complex) pow n") THEN
      ASM_SIMP_TAC [SUMS_NUM_MUL_GP] THEN
      X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
      REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC [VSUM_CX, ← GSYM REAL_OF_NUM_SUM, FINITE_DIVISORS, LE_1,
                    (← REWRITE_RULE [ETA_AX] PHI_DIVISORSUM)]]))

  -- Lambert series with a second sequence of coefficients.

  let LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS ← (do
    let lemma ← prove
     r"!n. ~(n = 0)
         ==> FINITE {x:num#num | x IN from 1 CROSS from 1 /\
                                 FST x * SND x = n} /\
             IMAGE FST {x:num#num | x IN from 1 CROSS from 1 /\
                                    FST x * SND x = n} =
             {d | d divides n} /\
             (!x y. x IN {x:num#num | x IN from 1 CROSS from 1 /\
                                      FST x * SND x = n} /\
                    y IN {x:num#num | x IN from 1 CROSS from 1 /\
                                      FST x * SND x = n} /\
                    FST x = FST y
                    ==> x = y)"
     (← do pure (
      GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC (← q r"(1..n) CROSS (1..n)") THEN
        SIMP_TAC [FINITE_CROSS, FINITE_NUMSEG] THEN
        REWRITE_TAC [SUBSET, FORALL_PAIR_THM, IN_ELIM_THM, IN_CROSS, IN_FROM,
                     IN_NUMSEG] THEN
        MAP_EVERY X_GEN_TAC [← q r"i:num", ← q r"j:num"] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        CONJ_TAC THENL
         [GEN_REWRITE_TAC LAND_CONV [← ARITH_RULE (← q r"i = i * 1")] THEN
          ASM_REWRITE_TAC [LE_MULT_LCANCEL],
          GEN_REWRITE_TAC LAND_CONV [← ARITH_RULE (← q r"j = 1 * j")] THEN
          ASM_REWRITE_TAC [LE_MULT_RCANCEL]],
        REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM, EXISTS_PAIR_THM,
                     IN_CROSS, IN_FROM, divides] THEN
        X_GEN_TAC (← q r"d:num") THEN EQ_TAC THENL
         [REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
          MAP_EVERY X_GEN_TAC [← q r"i:num", ← q r"j:num"] THEN STRIP_TAC THEN
          EXISTS_TAC (← q r"j:num") THEN ASM_REWRITE_TAC [],
          DISCH_THEN (X_CHOOSE_TAC (← q r"t:num")) THEN
          MAP_EVERY EXISTS_TAC [← q r"d:num", ← q r"t:num"] THEN
          UNDISCH_TAC (← q r"~(n = 0)") THEN
          ASM_REWRITE_TAC [MULT_EQ_0, DE_MORGAN_THM] THEN ARITH_TAC],
        REWRITE_TAC [FORALL_PAIR_THM, IN_ELIM_THM, IN_CROSS, IN_FROM,
                     PAIR_EQ] THEN
        MAP_EVERY X_GEN_TAC [← q r"i:num", ← q r"j:num", ← q r"i':num", ← q r"j':num"] THEN
        STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
        UNDISCH_TAC (← q r"i' * j':num = n") THEN
        FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
        UNDISCH_TAC (← q r"i * j:num = n") THEN
        DISCH_THEN (SUBST1_TAC o SYM) THEN
        REWRITE_TAC [EQ_MULT_LCANCEL] THEN ASM_ARITH_TAC]))
    prove
     r"!a b q B.
        norm q < &1 /\
        summable (from 1) (\m. lift(norm(a m * q pow m))) /\
        (!c. 1 <= c ==> norm(b c) <= B)
        ==> ((\c. b c * infsum (from 1) (\m. a m * (q pow c) pow m)) sums
             family_sum (from 1 CROSS from 1)
              (\x:num#num. a(FST x) * b(SND x) * q pow (FST x * SND x)))
            (from 1) /\
            ((\n. vsum {d | d divides n} (\d. a d * b(n DIV d)) * q pow n)
             sums
             family_sum (from 1 CROSS from 1)
              (\x:num#num. a(FST x) * b(SND x) * q pow (FST x * SND x)))
            (from 1)"
     (← do pure (
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"q:complex"] LAMBERT_FAMILY_SUMMABLE) THEN
      ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       (← q r"family_summable (from 1 CROSS from 1)
         (\x:num#num. a(FST x) * b(SND x) * q pow (FST x * SND x))")
      ASSUME_TAC THENL
       [MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
        EXISTS_TAC
         (← q r"\x:num#num. B * norm((a:num->complex)(FST x) *
                               q pow (FST x * SND x))") THEN
        CONJ_TAC THENL
         [REWRITE_TAC [LIFT_CMUL] THEN MATCH_MP_TAC FAMILY_SUMMABLE_CMUL THEN
          ASM_REWRITE_TAC [FAMILY_SUMMABLE_NORM],
          REWRITE_TAC [FORALL_PAIR_THM, IN_CROSS, IN_FROM, FST, SND] THEN
          MAP_EVERY X_GEN_TAC [← q r"m:num", ← q r"c:num"] THEN STRIP_TAC THEN
          REWRITE_TAC [COMPLEX_NORM_MUL] THEN
          GEN_REWRITE_TAC LAND_CONV
           [← REAL_ARITH (← q r"x * y * z:real = y * x * z")] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [NORM_POS_LE]],
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MP_TAC (← ISPECL
         [← q r"from 1", ← q r"from 1",
          ← q r"\x:num#num. (a:num->complex)(FST x) * b(SND x) *
                   q pow (FST x * SND x)"]
         FAMILY_SUMS_SND) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        X_GEN_TAC (← q r"c:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
        REWRITE_TAC [FST, SND] THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
        MP_TAC (← ISPECL
         [← q r"from 1", ← q r"from 1",
          ← q r"\x:num#num. (a:num->complex)(FST x) * q pow (FST x * SND x)",
          ← q r"c:num"] FAMILY_SUMMABLE_COLUMN) THEN
        ASM_REWRITE_TAC [IN_FROM, FST, SND] THEN
        DISCH_THEN (fun th => tactic_of do
          pure (MP_TAC (← GEN_REWRITE_RULE I [← GSYM FAMILY_SUMS_FAMILY_SUM] th) THEN
                SUBST1_TAC (← MATCH_MP FAMILY_SUM_INFSUM th))) THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"(b:num->complex) c") o
          MATCH_MP FAMILY_SUMS_COMPLEX_LMUL) THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
         [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING,
          AP_TERM_TAC THEN AP_TERM_TAC THEN
          REWRITE_TAC [FUN_EQ_THM, COMPLEX_POW_POW] THEN GEN_TAC THEN
          AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC MULT_SYM],
        MP_TAC (← ISPECL
         [← q r"\x:num#num. FST x * SND x", ← q r"from 1 CROSS from 1", ← q r"from 1",
          ← q r"\x:num#num. (a:num->complex)(FST x) * b(SND x) *
                   q pow (FST x * SND x)"]
         FAMILY_SUMS_PARTITION) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC [FORALL_PAIR_THM, IN_CROSS, IN_FROM] THEN
          REWRITE_TAC [← ARITH_RULE (← q r"1 <= n <=> ~(n = 0)"), MULT_EQ_0] THEN
          CONV_TAC (fun t => TAUT t),
          ALL_TAC] THEN
        DISCH_THEN (MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN
        MP_TAC (← SPEC (← q r"n:num") lemma) THEN
        ASM_SIMP_TAC [LE_1, FAMILY_SUM_FINITE] THEN STRIP_TAC THEN
        FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        W (MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o rand o snd) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC [← GSYM VSUM_COMPLEX_RMUL] THEN
        MATCH_MP_TAC VSUM_EQ THEN
        REWRITE_TAC [FORALL_PAIR_THM, IN_ELIM_THM, IN_CROSS, IN_FROM, o_THM] THEN
        MAP_EVERY X_GEN_TAC [← q r"i:num", ← q r"j:num"] THEN STRIP_TAC THEN
        FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC [DIV_MULT, LE_1, COMPLEX_MUL_ASSOC]])))

  let LAMBERT_SERIES_DIRICHLET_CONVOLUTION ← prove
   r"!a b q B.
        norm q < &1 /\
        summable (from 1) (\m. lift(norm(a m * q pow m))) /\
        (!c. 1 <= c ==> norm(b c) <= B)
        ==> ((\c. b c * infsum (from 1) (\m. a m * (q pow c) pow m)) sums
             infsum (from 1)
              (\n. vsum {d | d divides n} (\d. a d * b(n DIV d)) * q pow n))
            (from 1)"
   (REPEAT GEN_TAC THEN
    DISCH_THEN (MP_TAC o MATCH_MP LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE)) THEN
    ASM_REWRITE_TAC [])

  -- @@RETURN BEGIN
  pure { LAMBERT_SERIES_MOBIUS, SUMS_NUM_MUL_GP, LAMBERT_SERIES_PHI,
         LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS, LAMBERT_SERIES_DIRICHLET_CONVOLUTION }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Euler's function, the infinite product of 1 - q^n over n >= 1: infinite   -/
/- products with absolutely summable terms, the product, its exponential     -/
/- form, simple properties, the series of logarithms and the derivative      -/
/- (qseries.ml 1768-2171).                                                   -/
/- ------------------------------------------------------------------------- -/

structure QSG where
  -- @@FIELDS
  NORM_CPRODUCT_LE_EXP : thm
  SUMMABLE_NORM_CLOG : thm
  LIM_CPRODUCT_ABSCONV : thm
  CPRODUCT_ABSCONV_IMP_CONV : thm
  euler_function : thm
  EULER_FUNCTION_PRODUCT : thm
  EULER_FUNCTION_CEXP : thm
  EULER_FUNCTION_NONZERO : thm
  EULER_FUNCTION_0 : thm
  CNJ_EULER_FUNCTION : thm
  REAL_EULER_FUNCTION : thm
  EULER_FUNCTION_POS : thm
  NORM_EULER_FUNCTION_LE : thm
  EULER_FUNCTION_LOG_SERIES : thm
  HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION : thm
  COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION : thm
  HOLOMORPHIC_ON_EULER_FUNCTION : thm
  CONTINUOUS_AT_EULER_FUNCTION : thm
  CONTINUOUS_ON_EULER_FUNCTION : thm
  LIM_EULER_FUNCTION_AT_ZERO : thm
  COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM : thm
  HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupQSG [HolBase] (D : QSeriesDeps) (BQSE : QSE) :
    ExceptT String IO QSG := do
  -- @@SCOPE BEGIN
  let { LAMBERT_SERIES_DIVISOR_SUM, .. } := BQSE
  let { SERIES_NEG, SUMMABLE_CMUL, SUMS_SUMMABLE, TENDSTO_LIM, .. } := D.qtop
  let { SERIES_AND_DERIVATIVE_COMPARISON_LOCAL, .. } := D.gm.kyap
  let { TAYLOR_CLOG, TAYLOR_CLOG_NEG, .. } := D.gm.kyar
  let { lim, .. } := D.gm.qtopology
  let { REAL_SUMMABLE, .. } := D.fs.rzc
  let { REAL_SUMMABLE_RMUL, .. } := D.fs.rzd
  let { REAL_SUMMABLE_GP, .. } := D.fs.rze
  let { SERIES_LIFT_ABSCONV_IMP_CONV, .. } := D.fs.qtopology
  let { CEXP_NZ, CEXP_VSUM, CONTINUOUS_AT_CEXP, HAS_COMPLEX_DERIVATIVE_CEXP,
        .. } := D.fs.ra.tsa
  let { REAL_EXP_MONO_LE, .. } := D.fs.ra.tsb
  let { CEXP_CLOG, .. } := D.fs.ra.tsm
  let { PRODUCT_ADD_1_LE_EXP, .. } := D.fs.ra.tsag
  let { SUMMABLE_COMPARISON, SUMMABLE_IMP_TOZERO, .. } := D.fs.ra.qtopology
  let { COMPLEX_IN_BALL_0, .. } := D.fs.ra.ts.kna
  let { LIM_RE_LBOUND, .. } := D.fs.ra.ts.knb
  let { SERIES_COMPLEX_LMUL, .. } := D.fs.ra.ts.knc
  let { COMPLEX_DIFF_CHAIN_AT, complex_differentiable,
        COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
        HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN, HOLOMORPHIC_ON_IMP_CONTINUOUS_ON,
        HOLOMORPHIC_ON_OPEN, .. } := D.fs.ra.ts.kne
  let { HAS_COMPLEX_DERIVATIVE_DERIVATIVE, .. } := D.fs.ra.ts.knh
  let { COMPLEX_DIFF_TAC, .. } := D.fs.ra.ts.knk
  let { LIM_CNJ, .. } := D.fs.ra.ts.knm
  let { REAL_POW_1_LE, .. } := D.fs.ra.ts.qsession
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { PRODUCT_LE, .. } := D.fs.ra.ts.qproducts
  let { complex_div, COMPLEX_EQ, complex_pow, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, COMPLEX_MUL_RNEG, COMPLEX_MUL_RZERO,
        COMPLEX_NEG_NEG, COMPLEX_SUB_0, COMPLEX_SUB_RZERO, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_POW_1, COMPLEX_POW_ZERO, COMPLEX_VEC_0, CX_POW, CX_SUB,
        IM_CX, RE_CX, RE_SUB, .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_DIV_1, COMPLEX_NORM_0, COMPLEX_NORM_POW, COMPLEX_POW_EQ_1,
        .. } := D.fs.ra.ts.cn.cxf
  let { CNJ_CX, CNJ_POW, CNJ_SUB, COMPLEX_NORM_CNJ, COMPLEX_NORM_GE_RE_IM,
        .. } := D.fs.ra.ts.cn.cxg
  let { REAL, real, REAL_CNJ, .. } := D.fs.ra.ts.cn.cxi
  let { CNJ_CPRODUCT, CPRODUCT_EQ, CPRODUCT_EQ_0, CPRODUCT_EQ_1, CX_PRODUCT, NORM_CPRODUCT,
        .. } := D.fs.ra.ts.cn.cxk
  let { INFSUM_UNIQUE, SERIES_VSUM, summable, SUMS_INFSUM, .. } := D.fs.ra.ts.cn.qtopology
  let { REAL_POW_1_LT, .. } := D.fs.ra.ts.cn.qsession
  let { FROM_INTER_NUMSEG, .. } := D.fs.ra.ts.cn.ms.qmisc
  let { SUC_SUB1, .. } := D.fs.ra.ts.cn.ms.qsession
  let { LIM_CONTINUOUS_FUNCTION, SUMS_EQ, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, new_definition,
        NORM_ARITH, NUM_REDUCE_CONV, REAL_ARITH, SELECT_CONV, .. } := D.fs.ra.ts.cn.cx.cvx
  let { LE_0, REAL_POW_1, .. } := D.fs.ra.ts.cn.cx.cpx
  let { PRODUCT_POS_LE_NUMSEG, .. } := D.fs.ra.ts.cn.ms.ig.qproducts
  let { SUM_GP, .. } := D.fs.ra.ts.cn.ms.ig.qmisc
  let { LIM_CONST_EQ, .. } := D.fs.ra.ts.cn.ms.ig.qtopology
  let { ARITH, EQ_IMP, FINITE_NUMSEG, FINITE_SING, .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, GE, IMP_CONJ, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_INTER, IN_NUMSEG, IN_SING, LE_1, LE_REFL, LEFT_IMP_EXISTS_THM, MONO_EXISTS,
        REAL_ABS_NUM, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_DIV, REAL_LE_INV2, REAL_LE_INV_EQ, REAL_LE_LMUL, REAL_LE_MUL2,
        REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_01, REAL_LT_IMP_NE,
        .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_SYM, REAL_POW_LE, REAL_POW_LE2, REAL_SUB_LE, SING_SUBSET,
        .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { DIST_0, .. } := D.fs.ra.ts.cn.cx.cvx.vec1
  let { LIFT_CMUL, .. } := D.fs.ra.ts.cn.cx.cvx.vec2
  let { NORM_LIFT, NORM_NEG, NORM_POS_LE, REAL_ABS_NORM, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  let { VECTOR_ADD_RID, VECTOR_SUB_RZERO, VSUM_CLAUSES_NUMSEG, VSUM_SING,
        .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY,
        .. } := D.fs.ra.ts.cn.cx.cvx.met
  let { IN_BALL, LIM_SEQUENTIALLY, LIM_UNIQUE, OPEN_BALL, .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { ALWAYS_EVENTUALLY, .. } := D.fs.ra.ts.cn.ms.ig.dv.qmetric
  let { FINITE_INTER_NUMSEG, .. } := D.fs.ra.ts.cn.ms.ig.dv.qmisc
  let { REAL_INV_INV, REAL_POW_MONO_INV, .. } := D.fs.ra.ts.cn.ms.ig.dv.qsession
  let { CONTINUOUS_AT, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology1
  let { LIM_EVENTUALLY, LIM_NORM_UBOUND, sums, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology2
  let { REAL_ABS_POW, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  -- A bound for finite products, and infinite products with absolutely
  -- summable terms.

  let NORM_CPRODUCT_LE_EXP ← prove
   r"!f:A->complex s.
        FINITE s
        ==> norm(cproduct s f) <= exp(sum s (\i. norm(f i - Cx(&1))))"
   (← do pure (
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC [NORM_CPRODUCT] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"product s (\i:A. &1 + norm(f i - Cx(&1)))") THEN CONJ_TAC THENL
     [MATCH_MP_TAC PRODUCT_LE THEN ASM_REWRITE_TAC [NORM_POS_LE] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC (← NORM_ARITH
       (← q r"norm(a:complex) = &1 ==> norm x <= &1 + norm(x - a)")) THEN
      REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NUM],
      MATCH_MP_TAC PRODUCT_ADD_1_LE_EXP THEN ASM_REWRITE_TAC [] THEN
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> -- &1 <= (x:real)")) THEN
      REWRITE_TAC [NORM_POS_LE]]))

  let SUMMABLE_NORM_CLOG ← (do
    let lemma ← prove
     r"!z. norm(z - Cx(&1)) <= &1 / &2
         ==> norm(clog z) <= &2 * norm(z - Cx(&1))"
     (← do pure (
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC (← SPECL [← q r"0", ← q r"z - Cx(&1)"] TAYLOR_CLOG) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [VSUM_CLAUSES_NUMSEG, ARITH, VECTOR_SUB_RZERO, REAL_POW_1,
                   ← ExceptT.mk (COMPLEX_RING (← q r"Cx(&1) + z - Cx(&1) = z"))] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"b <= c ==> a <= b ==> a <= (c:real)")) THEN
      REWRITE_TAC [real_div] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE] THEN
      GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_INV_INV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC))
    prove
     r"!f s. summable s (\n. lift(norm(f n - Cx(&1))))
         ==> summable s (\n. lift(norm(clog(f n))))"
     (← do pure (
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
      EXISTS_TAC (← q r"\n. &2 * norm((f:num->complex) n - Cx(&1))") THEN CONJ_TAC THENL
       [REWRITE_TAC [o_DEF, LIFT_CMUL] THEN MATCH_MP_TAC SUMMABLE_CMUL THEN
        ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      FIRST_ASSUM (MP_TAC o MATCH_MP SUMMABLE_IMP_TOZERO) THEN
      REWRITE_TAC [LIM_SEQUENTIALLY] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"&1 / &2")) THEN
      REWRITE_TAC [← REAL_ARITH (← q r"&0 < &1 / &2")] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
      X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [GE] THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num")) THEN
      ASM_REWRITE_TAC [DIST_0, NORM_LIFT, REAL_ABS_NORM] THEN DISCH_TAC THEN
      MATCH_MP_TAC lemma THEN ASM_REAL_ARITH_TAC)))

  let LIM_CPRODUCT_ABSCONV ← prove
   r"!f s. summable s (\n. lift(norm(f n - Cx(&1)))) /\
         (!n. n IN s ==> ~(f n = Cx(&0)))
         ==> ((\n. cproduct (s INTER (0..n)) f) -->
              cexp(infsum s (\n. clog(f n)))) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"(\n. cproduct (s INTER (0..n)) f) =
      (\n. cexp(vsum (s INTER (0..n)) (\m. clog((f:num->complex) m))))")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
      SIMP_TAC [CEXP_VSUM, FINITE_INTER_NUMSEG] THEN
      MATCH_MP_TAC CPRODUCT_EQ THEN ASM_SIMP_TAC [CEXP_CLOG, IN_INTER],
      ALL_TAC] THEN
    MATCH_MP_TAC (← ISPEC (← q r"cexp") LIM_CONTINUOUS_FUNCTION) THEN
    REWRITE_TAC [CONTINUOUS_AT_CEXP, ← GSYM sums, SUMS_INFSUM] THEN
    MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN REWRITE_TAC [] THEN
    MATCH_MP_TAC SUMMABLE_NORM_CLOG THEN ASM_REWRITE_TAC []))

  let CPRODUCT_ABSCONV_IMP_CONV ← prove
   r"!f s. summable s (\n. lift(norm(f n - Cx(&1))))
         ==> ?l. ((\n. cproduct (s INTER (0..n)) f) --> l) sequentially /\
                 (l = Cx(&0) <=> ?n. n IN s /\ f n = Cx(&0))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ASM_CASES_TAC (← q r"?n. n IN s /\ (f:num->complex) n = Cx(&0)") THENL
     [EXISTS_TAC (← q r"Cx(&0)") THEN ASM_REWRITE_TAC [] THEN
      FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC LIM_EVENTUALLY THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN
      EXISTS_TAC (← q r"m:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      SIMP_TAC [CPRODUCT_EQ_0, FINITE_INTER_NUMSEG] THEN
      EXISTS_TAC (← q r"m:num") THEN ASM_REWRITE_TAC [IN_INTER, IN_NUMSEG, LE_0],
      EXISTS_TAC (← q r"cexp(infsum s (\n. clog((f:num->complex) n)))") THEN
      ASM_REWRITE_TAC [CEXP_NZ] THEN MATCH_MP_TAC LIM_CPRODUCT_ABSCONV THEN
      ASM_MESON_TAC []]))

  -- Euler's function: the product, its exponential form, simple properties.

  let euler_function ← new_definition
   r"euler_function q =
        lim sequentially (\n. cproduct (1..n) (\m. Cx(&1) - q pow m))"

  let EULER_FUNCTION_PRODUCT ← prove
   r"!q. norm q < &1
       ==> ((\n. cproduct (1..n) (\m. Cx(&1) - q pow m)) -->
            euler_function q) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [euler_function, lim] THEN
    CONV_TAC SELECT_CONV THEN
    MP_TAC (← ISPECL [← q r"\n. Cx(&1) - (q:complex) pow n", ← q r"from 1"]
      CPRODUCT_ABSCONV_IMP_CONV) THEN
    REWRITE_TAC [FROM_INTER_NUMSEG] THEN ANTS_TAC THENL
     [REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"(Cx(&1) - w) - Cx(&1) = --w")),
                   NORM_NEG] THEN
      REWRITE_TAC [COMPLEX_NORM_POW] THEN
      MP_TAC (← ISPECL [← q r"norm(q:complex)", ← q r"from 1"] REAL_SUMMABLE_GP) THEN
      ASM_REWRITE_TAC [REAL_ABS_NORM, REAL_SUMMABLE, o_DEF],
      MESON_TAC []]))

  let EULER_FUNCTION_CEXP ← prove
   r"!q. norm q < &1
       ==> euler_function q =
           cexp(infsum (from 1) (\n. clog(Cx(&1) - q pow n)))"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [euler_function] THEN
    MATCH_MP_TAC TENDSTO_LIM THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MP_TAC (← ISPECL [← q r"\n. Cx(&1) - (q:complex) pow n", ← q r"from 1"]
      LIM_CPRODUCT_ABSCONV) THEN
    REWRITE_TAC [FROM_INTER_NUMSEG, IN_FROM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"(Cx(&1) - w) - Cx(&1) = --w")),
                 NORM_NEG] THEN
    REWRITE_TAC [COMPLEX_SUB_0, COMPLEX_NORM_POW] THEN CONJ_TAC THENL
     [MP_TAC (← ISPECL [← q r"norm(q:complex)", ← q r"from 1"] REAL_SUMMABLE_GP) THEN
      ASM_REWRITE_TAC [REAL_ABS_NORM, REAL_SUMMABLE, o_DEF],
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      DISCH_THEN (MP_TAC o MATCH_MP COMPLEX_POW_EQ_1 o SYM) THEN
      ASM_SIMP_TAC [LE_1, REAL_LT_IMP_NE]]))

  let EULER_FUNCTION_NONZERO ← prove
   r"!q. norm q < &1 ==> ~(euler_function q = Cx(&0))"
   (SIMP_TAC [EULER_FUNCTION_CEXP, CEXP_NZ])

  let EULER_FUNCTION_0 ← prove
   r"euler_function (Cx(&0)) = Cx(&1)"
   (← do pure (
    MP_TAC (← SPEC (← q r"Cx(&0)") EULER_FUNCTION_PRODUCT) THEN
    REWRITE_TAC [COMPLEX_NORM_0, REAL_LT_01] THEN
    SUBGOAL_THEN
     (← q r"(\n. cproduct (1..n) (\m. Cx(&1) - Cx(&0) pow m)) = (\n. Cx(&1))")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC CPRODUCT_EQ_1 THEN
      SIMP_TAC [IN_NUMSEG, COMPLEX_POW_ZERO, LE_1, COMPLEX_SUB_RZERO],
      REWRITE_TAC [LIM_CONST_EQ, TRIVIAL_LIMIT_SEQUENTIALLY] THEN MESON_TAC []]))

  let CNJ_EULER_FUNCTION ← prove
   r"!q. norm q < &1 ==> cnj(euler_function q) = euler_function(cnj q)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
    EXISTS_TAC (← q r"\n. cproduct (1..n) (\m. Cx(&1) - cnj q pow m)") THEN
    ASM_SIMP_TAC [EULER_FUNCTION_PRODUCT, COMPLEX_NORM_CNJ,
                  TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MP_TAC (← SPEC (← q r"q:complex") EULER_FUNCTION_PRODUCT) THEN ASM_REWRITE_TAC [] THEN
    GEN_REWRITE_TAC LAND_CONV [← GSYM LIM_CNJ] THEN
    SIMP_TAC [CNJ_CPRODUCT, FINITE_NUMSEG, CNJ_SUB, CNJ_CX, CNJ_POW]))

  let REAL_EULER_FUNCTION ← prove
   r"!q. real q /\ norm q < &1 ==> real(euler_function q)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_CNJ] THEN
    ASM_SIMP_TAC [CNJ_EULER_FUNCTION] THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC [← GSYM REAL_CNJ])

  let EULER_FUNCTION_POS ← prove
   r"!q. real q /\ norm q < &1 ==> &0 < Re(euler_function q)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x /\ ~(x = &0) ==> &0 < (x:real)")) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_RE_LBOUND) THEN
      EXISTS_TAC (← q r"\n. cproduct (1..n) (\m. Cx(&1) - (q:complex) pow m)") THEN
      ASM_SIMP_TAC [EULER_FUNCTION_PRODUCT, TRIVIAL_LIMIT_SEQUENTIALLY] THEN
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"n:num") THEN
      REWRITE_TAC [] THEN UNDISCH_TAC (← q r"norm(q:complex) < &1") THEN
      FIRST_X_ASSUM (SUBST1_TAC o SYM o GEN_REWRITE_RULE I [REAL]) THEN
      REWRITE_TAC [COMPLEX_NORM_CX] THEN DISCH_TAC THEN
      SIMP_TAC [← GSYM CX_POW, ← GSYM CX_SUB, ← GSYM CX_PRODUCT, FINITE_NUMSEG,
                RE_CX] THEN
      MATCH_MP_TAC PRODUCT_POS_LE_NUMSEG THEN X_GEN_TAC (← q r"m:num") THEN
      STRIP_TAC THEN REWRITE_TAC [REAL_SUB_LE] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"abs x <= &1 ==> x <= (&1:real)")) THEN
      REWRITE_TAC [REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      ASM_REAL_ARITH_TAC,
      MP_TAC (← SPEC (← q r"q:complex") EULER_FUNCTION_NONZERO) THEN
      MP_TAC (← SPEC (← q r"q:complex") REAL_EULER_FUNCTION) THEN
      ASM_REWRITE_TAC [real, COMPLEX_EQ, RE_CX, IM_CX] THEN SIMP_TAC []]))

  let NORM_EULER_FUNCTION_LE ← prove
   r"!q. norm q < &1
       ==> norm(euler_function q) <= exp(norm q / (&1 - norm q))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_NORM_UBOUND) THEN
    EXISTS_TAC (← q r"\n. cproduct (1..n) (\m. Cx(&1) - (q:complex) pow m)") THEN
    ASM_SIMP_TAC [EULER_FUNCTION_PRODUCT, TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [] THEN
    W (MP_TAC o PART_MATCH (lhand o rand) NORM_CPRODUCT_LE_EXP o lhand o snd) THEN
    REWRITE_TAC [FINITE_NUMSEG] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"y <= z ==> x <= y ==> x <= (z:real)")) THEN
    REWRITE_TAC [REAL_EXP_MONO_LE, NORM_NEG, COMPLEX_NORM_POW, SUM_GP,
                 ← ExceptT.mk (COMPLEX_RING (← q r"(Cx(&1) - w) - Cx(&1) = --w"))] THEN
    ASM_SIMP_TAC [REAL_LT_IMP_NE, REAL_POW_1] THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [NORM_POS_LE] THEN
      ASM_REAL_ARITH_TAC,
      REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC [REAL_LE_INV_EQ,
                   ← REAL_ARITH (← q r"x - y <= x <=> &0 <= (y:real)")] THEN
      SIMP_TAC [REAL_POW_LE, NORM_POS_LE] THEN ASM_REAL_ARITH_TAC]))

  -- The series of logarithms and its derivative; Euler's function is
  -- holomorphic on the unit disc.

  let EULER_FUNCTION_LOG_SERIES ← (do
    let lemma1 ← prove
     r"!x n. norm x < &1 /\ 1 <= n
           ==> ((\x. clog(Cx(&1) - x pow n)) has_complex_derivative
                --(Cx(&n) * x pow (n - 1) / (Cx(&1) - x pow n))) (at x)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"norm((x:complex) pow n) < &1") ASSUME_TAC THENL
       [REWRITE_TAC [COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_1_LT THEN
        ASM_SIMP_TAC [NORM_POS_LE, LE_1],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&0 < Re(Cx(&1) - x pow n)") ASSUME_TAC THENL
       [REWRITE_TAC [RE_SUB, RE_CX] THEN
        MP_TAC (← SPEC (← q r"(x:complex) pow n") COMPLEX_NORM_GE_RE_IM) THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"~(Cx(&1) - x pow n = Cx(&0))") ASSUME_TAC THENL
       [DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN REWRITE_TAC [RE_CX] THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC [] THEN
      UNDISCH_TAC (← q r"~(Cx(&1) - x pow n = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD))
    let lemma2 ← prove
     r"!x r n. norm x <= r /\ r < &1 /\ 1 <= n
             ==> norm(clog(Cx(&1) - x pow n)) <= r pow n / (&1 - r)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"&0 <= (r:real)") ASSUME_TAC THENL
       [MP_TAC (← ISPEC (← q r"x:complex") NORM_POS_LE) THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"norm((x:complex) pow n) <= r pow n /\ r pow n <= r")
      STRIP_ASSUME_TAC THENL
       [REWRITE_TAC [COMPLEX_NORM_POW] THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC [NORM_POS_LE],
          GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_POW_1] THEN
          MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC [] THEN
          ASM_REAL_ARITH_TAC],
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q r"0", ← q r"(x:complex) pow n"] TAYLOR_CLOG_NEG) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [VSUM_CLAUSES_NUMSEG, ARITH, VECTOR_ADD_RID, REAL_POW_1] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"b <= c ==> a <= b ==> a <= (c:real)")) THEN
      REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC [NORM_POS_LE, REAL_LE_INV_EQ] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC,
        MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]))
    prove
     r"!q. norm q < &1
       ==> summable (from 1) (\n. clog(Cx(&1) - q pow n)) /\
           summable (from 1)
             (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n)) /\
           ((\q. infsum (from 1) (\n. clog(Cx(&1) - q pow n)))
            has_complex_derivative
            --infsum (from 1)
                (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n))) (at q)"
     (← do pure (
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC (← ISPECL
       [← q r"\n x. clog(Cx(&1) - x pow n)",
        ← q r"\n x. --(Cx(&n) * x pow (n - 1) / (Cx(&1) - x pow n))",
        ← q r"ball(Cx(&0),&1)", ← q r"from 1"]
       SERIES_AND_DERIVATIVE_COMPARISON_LOCAL) THEN
      REWRITE_TAC [OPEN_BALL, IN_FROM, COMPLEX_IN_BALL_0] THEN ANTS_TAC THENL
       [CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC [],
          ALL_TAC] THEN
        X_GEN_TAC (← q r"x:complex") THEN DISCH_TAC THEN
        MAP_EVERY EXISTS_TAC
         [← q r"(&1 - norm(x:complex)) / &2",
          ← q r"\n. ((&1 + norm(x:complex)) / &2) pow n /
           (&1 - (&1 + norm x) / &2)",
          ← q r"0"] THEN
        REPEAT CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC,
          REWRITE_TAC [← GSYM summable, ← GSYM REAL_SUMMABLE] THEN
          REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_SUMMABLE_RMUL THEN
          MATCH_MP_TAC REAL_SUMMABLE_GP THEN
          MP_TAC (← ISPEC (← q r"x:complex") NORM_POS_LE) THEN ASM_REAL_ARITH_TAC,
          MAP_EVERY X_GEN_TAC [← q r"n:num", ← q r"y:complex"] THEN STRIP_TAC THEN
          REWRITE_TAC [] THEN MATCH_MP_TAC lemma2 THEN ASM_REWRITE_TAC [] THEN
          UNDISCH_TAC (← q r"y IN ball(x:complex,(&1 - norm x) / &2)") THEN
          REWRITE_TAC [IN_BALL] THEN UNDISCH_TAC (← q r"norm(x:complex) < &1") THEN
          CONV_TAC (fun t => NORM_ARITH t)],
        ALL_TAC] THEN
      REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [← q r"g:complex->complex", ← q r"g':complex->complex"] THEN
      DISCH_TAC THEN FIRST_ASSUM (MP_TAC o SPEC (← q r"q:complex")) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
       (ASSUME_TAC o REWRITE_RULE [COMPLEX_NEG_NEG] o MATCH_MP SERIES_NEG)
       ASSUME_TAC)) THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM (ACCEPT_TAC o MATCH_MP SUMS_SUMMABLE),
        FIRST_ASSUM (ACCEPT_TAC o MATCH_MP SUMS_SUMMABLE),
        MP_TAC (← ISPECL
         [← q r"\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n)",
          ← q r"--((g':complex->complex) q)", ← q r"from 1"] INFSUM_UNIQUE) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC [COMPLEX_NEG_NEG] THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
        MAP_EVERY EXISTS_TAC [← q r"g:complex->complex", ← q r"ball(Cx(&0),&1)"] THEN
        ASM_REWRITE_TAC [OPEN_BALL, COMPLEX_IN_BALL_0] THEN
        X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC []])))

  let HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION ← prove
   r"!q. norm q < &1
       ==> (euler_function has_complex_derivative
            --(euler_function q *
               infsum (from 1)
                 (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n))))
           (at q)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    MAP_EVERY EXISTS_TAC
     [← q r"\q. cexp(infsum (from 1) (\n. clog(Cx(&1) - q pow n)))",
      ← q r"ball(Cx(&0),&1)"] THEN
    ASM_SIMP_TAC [OPEN_BALL, COMPLEX_IN_BALL_0, EULER_FUNCTION_CEXP] THEN
    REWRITE_TAC [← GSYM COMPLEX_MUL_RNEG] THEN
    MP_TAC (← ISPECL
     [← q r"\q. infsum (from 1) (\n. clog(Cx(&1) - q pow n))", ← q r"cexp",
      ← q r"--infsum (from 1) (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n))",
      ← q r"cexp(infsum (from 1) (\n. clog(Cx(&1) - q pow n)))", ← q r"q:complex"]
     COMPLEX_DIFF_CHAIN_AT) THEN
    ASM_SIMP_TAC [o_DEF, HAS_COMPLEX_DERIVATIVE_CEXP,
                  EULER_FUNCTION_LOG_SERIES]))

  let COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION ← prove
   r"!q. norm q < &1 ==> euler_function complex_differentiable at q"
   (REWRITE_TAC [complex_differentiable] THEN
    MESON_TAC [HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION])

  let HOLOMORPHIC_ON_EULER_FUNCTION ← prove
   r"euler_function holomorphic_on ball(Cx(&0),&1)"
   (SIMP_TAC [HOLOMORPHIC_ON_OPEN, OPEN_BALL, COMPLEX_IN_BALL_0] THEN
    MESON_TAC [HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION])

  let CONTINUOUS_AT_EULER_FUNCTION ← prove
   r"!q. norm q < &1 ==> euler_function continuous at q"
   (SIMP_TAC [COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION,
              COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT])

  let CONTINUOUS_ON_EULER_FUNCTION ← prove
   r"euler_function continuous_on ball(Cx(&0),&1)"
   (SIMP_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_EULER_FUNCTION])

  let LIM_EULER_FUNCTION_AT_ZERO ← prove
   r"(euler_function --> Cx(&1)) (at (Cx(&0)))"
   (← do pure (
    MP_TAC (← SPEC (← q r"Cx(&0)") CONTINUOUS_AT_EULER_FUNCTION) THEN
    REWRITE_TAC [COMPLEX_NORM_0, REAL_LT_01, CONTINUOUS_AT, EULER_FUNCTION_0]))

  -- The logarithmic derivative as a Lambert series: divisor sums.

  let COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM ← prove
   r"!q. norm q < &1
       ==> q * complex_derivative euler_function q =
           --(euler_function q *
              infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * q pow n))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE o
      MATCH_MP HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION) THEN
    SUBGOAL_THEN
     (← q r"infsum (from 1) (\n. Cx(&(divisor_sum 1 n)) * q pow n) =
      q * infsum (from 1) (\n. Cx(&n) * q pow (n - 1) / (Cx(&1) - q pow n))")
    SUBST1_TAC THENL [ALL_TAC, CONV_TAC COMPLEX_RING] THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC (← SPECL [← q r"1", ← q r"q:complex"] LAMBERT_SERIES_DIVISOR_SUM) THEN
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC (← SPEC (← q r"q:complex") EULER_FUNCTION_LOG_SERIES) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"q:complex") o MATCH_MP SERIES_COMPLEX_LMUL o
      REWRITE_RULE [← GSYM SUMS_INFSUM] o CONJUNCT1 o CONJUNCT2) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM (SUBST1_TAC o MATCH_MP
      (← ARITH_RULE (← q r"1 <= n ==> n = SUC(n - 1)"))) THEN
    REWRITE_TAC [SUC_SUB1, complex_pow, COMPLEX_POW_1, complex_div] THEN
    CONV_TAC COMPLEX_RING))

  -- The derivative at 0 is -1.

  let HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO ← prove
   r"(euler_function has_complex_derivative --Cx(&1)) (at(Cx(&0)))"
   (← do pure (
    MP_TAC (← SPEC (← q r"Cx(&0)") HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION) THEN
    REWRITE_TAC [COMPLEX_NORM_0, REAL_LT_01, EULER_FUNCTION_0,
                 COMPLEX_MUL_LID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC SERIES_VSUM THEN
    EXISTS_TAC (← q r"{1}") THEN
    REWRITE_TAC [FINITE_SING, SING_SUBSET, IN_FROM, LE_REFL, IN_SING,
                 VSUM_SING] THEN
    CONJ_TAC THENL
     [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      REWRITE_TAC [COMPLEX_VEC_0, COMPLEX_POW_ZERO] THEN
      ASM_CASES_TAC (← q r"n = 0") THEN ASM_REWRITE_TAC [COMPLEX_MUL_LZERO] THEN
      ASM_SIMP_TAC [← ARITH_RULE (← q r"~(n = 0) /\ ~(n = 1) ==> ~(n - 1 = 0)")] THEN
      REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO],
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC [complex_pow, COMPLEX_POW_1, COMPLEX_SUB_RZERO,
                   COMPLEX_DIV_1, COMPLEX_MUL_LID]]))

  -- @@RETURN BEGIN
  pure { NORM_CPRODUCT_LE_EXP, SUMMABLE_NORM_CLOG, LIM_CPRODUCT_ABSCONV,
         CPRODUCT_ABSCONV_IMP_CONV, euler_function, EULER_FUNCTION_PRODUCT,
         EULER_FUNCTION_CEXP, EULER_FUNCTION_NONZERO, EULER_FUNCTION_0, CNJ_EULER_FUNCTION,
         REAL_EULER_FUNCTION, EULER_FUNCTION_POS, NORM_EULER_FUNCTION_LE,
         EULER_FUNCTION_LOG_SERIES, HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION,
         COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION, HOLOMORPHIC_ON_EULER_FUNCTION,
         CONTINUOUS_AT_EULER_FUNCTION, CONTINUOUS_ON_EULER_FUNCTION,
         LIM_EULER_FUNCTION_AT_ZERO, COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM,
         HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO }
  -- @@RETURN END

end HolMultiLib.QSeries

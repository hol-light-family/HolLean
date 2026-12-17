/- ========================================================================= -/
/- The Hurwitz zeta function, the Riemann zeta function and the L-functions  -/
/- of periodic sequences on the whole complex plane; Dirichlet series:       -/
/- absolute convergence, products and Euler products (zeta.ml).              -/
/- ========================================================================= -/
/- File: HolMultiLib/Zeta.lean

  Original (c) Copyright, John Harrison (see zeta.ml).
  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Multivariate/zeta.ml`, in the style of
  HolMultiLib/Gamma.lean: pure, the proofs translated by hand, one `let`
  per OCaml `let`, in file order.  The load-time effects are at their file
  positions.  What zeta.ml uses from earlier files is passed in `ZetaDeps`.
  SessionMultiLib/Zeta.lean supplies it.
-/

import HolMultiLib.Gamma
import HolMultiLib.FamilySums

open HolCore HolCore.Lib
open HolCore.Kernel hiding ASSUME INST
open HolCore.Equal (ioconv lhs rhs lhand)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal)
open HolLight HolLight.Syntax

namespace HolMultiLib.Zeta

/- The theorems zeta.ml uses that the deps chain does not carry, grouped
   by the file that proves them. -/

structure QBinomialThms where
  (BINOM_FACT : thm)
  deriving Inhabited

structure QSessionThms where
  (DIVIDES_LE DIVIDES_ONE DIVISION EQ_EXP EQ_MULT_LCANCEL LE_MULT_LCANCEL LE_MULT_RCANCEL
   LT_ADD_RCANCEL LT_MULT_RCANCEL : thm)
  deriving Inhabited

structure QMultiplicativeThms where
  (DIVISORSUM_MOBIUS REAL_ABS_MOBIUS REAL_OF_NUM_DIVISOR_SUM : thm)
  deriving Inhabited

structure QPrimeThms where
  (COPRIME_1 COPRIME_LEXP COPRIME_LMUL DIVIDES_LMUL DIVIDES_PRIME_PRIME
   INDEX_DECOMPOSITION_PRIME INDEX_UNIQUE PRIME_0 PRIME_1 PRIME_COPRIME_EQ PRIME_DIVEXP
   PRIME_DIVPROD PRIME_FACTOR PRIME_IMP_NZ : thm)
  deriving Inhabited

structure QComplexAlgebraThms where
  (CPRODUCT_SING_NUMSEG : thm)
  deriving Inhabited

structure QTopologyThms where
  (SERIES_DILATION : thm)
  deriving Inhabited


structure ZetaDeps where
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
  qbinomial : QBinomialThms
  qsession : QSessionThms
  qmultiplicative : QMultiplicativeThms
  qprime : QPrimeThms
  qcomplexalgebra : QComplexAlgebraThms
  qtopology : QTopologyThms

/- ------------------------------------------------------------------------- -/
/- prioritize_complex(); complex powers with the base in the right half-     -/
/- plane; the Euler-Maclaurin approximants and the definition; the           -/
/- approximants are entire functions of s; local uniform convergence.      -/
/- (zeta.ml 1-894); the Dirichlet series, the shift, the values at 1, 0. -/
/- ------------------------------------------------------------------------- -/

structure ZTA where
  -- @@FIELDS
  NORM_CPOW_OFFSET_LE : thm
  LIM_CPOW_OFFSET : thm
  hurwitz_zeta_em : thm
  hurwitz_zeta : thm
  HURWITZ_ZETA_EM_DERIVATIVES : thm
  ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW : thm
  HURWITZ_ZETA_EM_DIFF : thm
  HURWITZ_ZETA_EM_INCREMENT : thm
  HOLOMORPHIC_ON_CPOW_PRIMITIVE : thm
  HOLOMORPHIC_ON_HURWITZ_ZETA_EM : thm
  HURWITZ_ZETA_EM_UNIFORM : thm
  HURWITZ_ZETA_EM_STEP : thm
  HURWITZ_ZETA_EM_MONO : thm
  HURWITZ_ZETA_EM_WEAK : thm
  HURWITZ_ZETA_EM : thm
  HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE : thm
  HOLOMORPHIC_ON_HURWITZ_ZETA : thm
  COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA : thm
  CONTINUOUS_AT_HURWITZ_ZETA : thm
  CONTINUOUS_ON_HURWITZ_ZETA : thm
  HURWITZ_ZETA_POLE : thm
  HURWITZ_ZETA_SUMS : thm
  HURWITZ_ZETA_EM_SHIFT : thm
  HURWITZ_ZETA_SHIFT : thm
  HURWITZ_ZETA_1 : thm
  HURWITZ_ZETA_0 : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZTA [HolBase] (D : ZetaDeps) :
    ExceptT String IO ZTA := do
  -- @@SCOPE BEGIN
  let { CPRODUCT_SING_NUMSEG, .. } := D.qcomplexalgebra
  let { HOLOMORPHIC_UNIFORM_SEQUENCE, .. } := D.gm.kyap
  let { POLE_LEMMA_OPEN, .. } := D.gm.kyav
  let { lim, .. } := D.gm.qtopology
  let { VSUM_OFFSET, .. } := D.gm.qvectors
  let { REAL_SUMMABLE, .. } := D.fs.rzc
  let { REAL_SUMMABLE_LMUL, .. } := D.fs.rzd
  let { REAL_SUMMABLE_ZETA_INTEGER, .. } := D.fs.rze
  let { BERNOULLI_BOUND, .. } := D.fs.rzbp
  let { ABSOLUTELY_INTEGRABLE_ON_MUL_BERNOULLI_FRAC, .. } := D.fs.rzbq
  let { COMPLEX_EULER_MACLAURIN_ANTIDERIVATIVE, .. } := D.fs.rzbr
  let { LIM_TRANSFORM_AT, .. } := D.gm.ky.qtopology
  let { REAL_ABS_EXP, REAL_EXP_MONO_LE, REAL_EXP_NEG, REAL_EXP_POS_LE, .. } := D.fs.ra.tsb
  let { LOG_MONO_LE_IMP, .. } := D.fs.ra.tsd
  let { PI_POS, .. } := D.fs.ra.tse
  let { CPOW_N, CPOW_NEG, HAS_COMPLEX_DERIVATIVE_CPOW, HAS_COMPLEX_DERIVATIVE_CPOW_RIGHT,
        HOLOMORPHIC_ON_CPOW_RIGHT, NORM_CPOW_REAL, .. } := D.fs.ra.tso
  let { LIM_1_OVER_POWER, .. } := D.fs.ra.tsx
  let { rpow, RPOW_MONO_LE, RPOW_NEG, RPOW_POW, .. } := D.fs.ra.tsab
  let { NORM_CPOW_RE_POS, .. } := D.fs.ra.tsag
  let { IN_REAL_INTERVAL, .. } := D.fs.ra.qmisc
  let { EVEN_SUB, num_CASES, .. } := D.fs.ra.qsession
  let { HAS_INTEGRAL_BOUND, .. } := D.fs.ra.qintegration
  let { OPEN_HALFSPACE_RE_GT, .. } := D.fs.ra.ts.kna
  let { LIM_COMPLEX_MUL, LIM_COMPLEX_RMUL, LIM_NULL_COMPLEX_LMUL, .. } := D.fs.ra.ts.knb
  let { CONTINUOUS_CX_DROP, .. } := D.fs.ra.ts.knd
  let { complex_differentiable, COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
        HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_OPEN, HOLOMORPHIC_ON_SUBSET,
        .. } := D.fs.ra.ts.kne
  let { HAS_COMPLEX_DERIVATIVE_DERIVATIVE, HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_COMPOSE_GEN,
        HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_CPRODUCT, HOLOMORPHIC_ON_ID,
        HOLOMORPHIC_ON_INV, HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_NEG, HOLOMORPHIC_ON_SUB,
        HOLOMORPHIC_ON_VSUM, .. } := D.fs.ra.ts.knh
  let { COMPLEX_DIFF_TAC, .. } := D.fs.ra.ts.knk
  let { LIM_NULL_COMPARISON_COMPLEX, .. } := D.fs.ra.ts.knm
  let { INTEGRAL_COMPLEX_LMUL, .. } := D.fs.ra.ts.kno
  let { CONTINUOUS_AT_COMPOSE, .. } := D.fs.ra.ts.qtopology
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { complex_div, complex_pow, prioritize_complex, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_LID, COMPLEX_ADD_RID, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO,
        COMPLEX_MUL_RID, COMPLEX_NEG_0, COMPLEX_SUB_0, COMPLEX_SUB_REFL, COMPLEX_SUB_RZERO,
        .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_CMUL, COMPLEX_NORM_CX, COMPLEX_POW_1, COMPLEX_VEC_0, CX_ADD, CX_INJ,
        CX_MUL, CX_NEG, IM_CX, IM_NEG, IM_SUB, RE_ADD, RE_CX, RE_NEG, RE_SUB,
        .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_0, .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, .. } := D.fs.ra.ts.cn.cxf
  let { COMPLEX_NORM_GE_RE_IM, .. } := D.fs.ra.ts.cn.cxg
  let { REAL_CX, .. } := D.fs.ra.ts.cn.cxi
  let { CPRODUCT_CLAUSES_LEFT, CPRODUCT_CLAUSES_NUMSEG, .. } := D.fs.ra.ts.cn.cxk
  let { SERIES_COMPARISON_UNIFORM, summable, .. } := D.fs.ra.ts.cn.qtopology
  let { VSUM_COMBINE_R, VSUM_SING_NUMSEG, .. } := D.fs.ra.ts.cn.qvectors
  let { FACT_LT, .. } := D.fs.ra.ts.cn.qsession
  let { INTEGRABLE_INTEGRAL, .. } := D.fs.ra.ts.cn.qintegration
  let { ABSOLUTELY_INTEGRABLE_CONTINUOUS, ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, CONTENT_1,
        .. } := D.fs.ra.ts.cn.ms.qintegration1
  let { FLOOR_FRAC, .. } := D.fs.ra.ts.cn.ms.qfloor
  let { FROM_INTER_NUMSEG, .. } := D.fs.ra.ts.cn.ms.qmisc
  let { ADD_EQ_0, FACT_NZ, REAL_ARCH_LT, SUC_SUB1, .. } := D.fs.ra.ts.cn.ms.qsession
  let { LIM_AT_ID, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, new_definition, NORM_ARITH, NUM_REDUCE_CONV, REAL_ARITH,
        REAL_ARITH_TAC, SELECT_CONV, .. } := D.fs.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, LE_0, LE_EXISTS, VSUM_CLAUSES_LEFT, VSUM_DIFFS_ALT, VSUM_SUB_NUMSEG,
        .. } := D.fs.ra.ts.cn.cx.cpx
  let { ADD1, ARITH, CONJ_SYM, EQ_IMP, ETA_AX, FINITE_NUMSEG,
        .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, FUN_EQ_THM, IMP_CONJ, IMP_CONJ_ALT, IMP_IMP, IN_DELETE,
        .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_UNIV, LE_1, LE_ADD, LE_REFL, LEFT_IMP_EXISTS_THM, MONO_EXISTS,
        REAL_ABS_NEG, REAL_ABS_NUM, REAL_ABS_POS, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_DIV, REAL_LE_INV_EQ, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL,
        REAL_LE_MUL2, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_01,
        REAL_LT_IMP_LE, REAL_LT_REFL, .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_RID, REAL_MUL_RZERO, REAL_NEG_0,
        REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_MUL,
        REAL_OF_NUM_SUC, REAL_POS, REAL_POW_LE, REAL_POW_ONE, REAL_SUB_RZERO, SUBSET,
        .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, o_THM, real_div, real_gt, real_pow, SUBSET_UNIV,
        .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { DIST_NZ, .. } := D.fs.ra.ts.cn.cx.cvx.vec1
  let { FORALL_LIFT, LIFT_DROP, .. } := D.fs.ra.ts.cn.cx.cvx.vec2
  let { NORM_NEG, NORM_POS_LE, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  let { dist, VSUM_CLAUSES_NUMSEG, .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY,
        .. } := D.fs.ra.ts.cn.cx.cvx.met
  let { BOUNDED_POS, CENTRE_IN_CBALL, .. } := D.fs.ra.ts.cn.cx.cvx.top1
  let { COMPACT_CBALL, COMPACT_CONTINUOUS_IMAGE, COMPACT_IMP_BOUNDED, CONTINUOUS_ADD,
        CONTINUOUS_AT_ID, CONTINUOUS_AT_IMP_CONTINUOUS_ON, .. } := D.fs.ra.ts.cn.cx.cvx.top2
  let { CONTINUOUS_CONST, .. } := D.fs.ra.ts.cn.cx.cvx.top3
  let { IN_CBALL, IN_INTERVAL_1, LIM_ADD, LIM_CONST, LIM_SEQUENTIALLY, LIM_SUB, LIM_UNIQUE,
        .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { OPEN_UNIV, SEQ_OFFSET, .. } := D.fs.ra.ts.cn.cx.cvx.top5
  let { ALWAYS_EVENTUALLY, .. } := D.fs.ra.ts.cn.ms.ig.dv.qmetric
  let { CONTINUOUS_AT, CONTINUOUS_ON_EQ_CONTINUOUS_AT,
        .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology1
  let { LIM_EVENTUALLY, sums, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology2
  let { ADD_SUB, EVEN_ADD, EVEN_MULT, REAL_POW_NEG,
        .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  let { OPEN_DELETE, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qtopology2
  -- @@SCOPE END

  prioritize_complex

  -- Complex powers with the base in the right half-plane.

  let NORM_CPOW_OFFSET_LE ← prove
   r"!a z x y. &0 <= Re a /\ Re z <= &0 /\ &0 < y /\ y <= x
             ==> norm((a + Cx x) cpow z) <=
                 exp(pi / &2 * abs(Im z)) * y rpow (Re z)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"a + Cx x", ← q r"z:complex"] NORM_CPOW_RE_POS) THEN
    REWRITE_TAC [RE_ADD, RE_CX] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
    SUBGOAL_THEN (← q r"y <= norm(a + Cx x)") ASSUME_TAC THENL
     [MP_TAC (← SPEC (← q r"a + Cx x") COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC [RE_ADD, RE_CX] THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"&0 < norm(a + Cx x)") ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    ASM_REWRITE_TAC [rpow, REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC (← REAL_ARITH
     (← q r"(--z) * l1 <= (--z) * l2 ==> z * l2 <= z * l1")) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC []))

  let LIM_CPOW_OFFSET ← prove
   r"!a z. &0 <= Re a /\ Re z < &0
         ==> ((\n. (a + Cx(&n)) cpow z) --> Cx(&0)) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_NULL_COMPARISON_COMPLEX THEN
    EXISTS_TAC (← q r"\n. Cx(exp(pi / &2 * abs(Im z))) *
                  Cx(&1) / Cx(&n) cpow Cx(--Re z)") THEN
    CONJ_TAC THENL
     [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"1") THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      MP_TAC (← ISPECL [← q r"a:complex", ← q r"z:complex", ← q r"&n", ← q r"&n"]
        NORM_CPOW_OFFSET_LE) THEN
      ASM_SIMP_TAC [REAL_LT_IMP_LE, REAL_LE_REFL, REAL_OF_NUM_LT, LE_1] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_DIV, COMPLEX_NORM_CX] THEN
      REWRITE_TAC [REAL_ABS_EXP, REAL_ABS_NUM] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, REAL_OF_NUM_LT, LE_1,
                    rpow] THEN
      REWRITE_TAC [real_div, REAL_MUL_LID, ← GSYM REAL_EXP_NEG] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC,
      MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
      MATCH_MP_TAC LIM_1_OVER_POWER THEN
      REWRITE_TAC [RE_CX] THEN ASM_REAL_ARITH_TAC]))

  -- The Euler-Maclaurin approximants and the definition.

  let hurwitz_zeta_em ← new_definition
   r"hurwitz_zeta_em p a s n =
        vsum(0..n) (\i. (a + Cx(&i)) cpow (--s)) -
        ((a + Cx(&n)) cpow (--s) / Cx(&2) +
         (if s = Cx(&1) then clog(a + Cx(&n))
          else ((a + Cx(&n)) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)) -
         vsum(1..p) (\k. Cx(bernoulli (2 * k) (&0) / &(FACT(2 * k))) *
                         cproduct(1..2 * k - 1) (\i. s + Cx(&i) - Cx(&1)) *
                         (a + Cx(&n)) cpow (--s - Cx(&(2 * k - 1)))))"

  let hurwitz_zeta ← new_definition
   r"hurwitz_zeta a s =
        inv(s - Cx(&1)) +
        lim sequentially (hurwitz_zeta_em (@p. &1 - &2 * &p < Re s) a s)"

  let HURWITZ_ZETA_EM_DERIVATIVES ← prove
   r"!a s x k.
     &0 < Re a /\ &0 <= x
     ==> ((\w. if k = 0
               then if s = Cx(&1) then clog(a + w)
                    else ((a + w) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)
               else Cx(--(&1) pow (k - 1)) *
                    cproduct(1..k - 1) (\i. s + Cx(&i) - Cx(&1)) *
                    (a + w) cpow (--s - Cx(&(k - 1))))
          has_complex_derivative
          (Cx(--(&1) pow k) *
           cproduct(1..k) (\i. s + Cx(&i) - Cx(&1)) *
           (a + Cx x) cpow (--s - Cx(&k)))) (at(Cx x))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 < Re(a + Cx x) /\ ~(a + Cx x = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC (← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")) THEN CONJ_TAC THENL
       [REWRITE_TAC [RE_ADD, RE_CX] THEN ASM_REAL_ARITH_TAC,
        MESON_TAC [RE_CX, REAL_LT_REFL]],
      ALL_TAC] THEN
    ASM_CASES_TAC (← q r"k = 0") THEN ASM_REWRITE_TAC [] THENL
     [REWRITE_TAC [real_pow, CPRODUCT_CLAUSES_NUMSEG, ARITH] THEN
      REWRITE_TAC [COMPLEX_SUB_RZERO, COMPLEX_MUL_LID] THEN
      ASM_CASES_TAC (← q r"s = Cx(&1)") THEN ASM_REWRITE_TAC [] THEN
      COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC [] THENL
       [ASM_REWRITE_TAC [CPOW_NEG, CPOW_N, COMPLEX_POW_1] THEN
        CONV_TAC COMPLEX_RING,
        REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx(&1) - s - Cx(&1) = --s"))] THEN
        UNDISCH_TAC (← q r"~(s = Cx(&1))") THEN CONV_TAC COMPLEX_FIELD],
      MP_TAC (← SPEC (← q r"k:num") num_CASES) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") SUBST_ALL_TAC) THEN
      REWRITE_TAC [SUC_SUB1] THEN COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC [] THEN
      REWRITE_TAC [real_pow, CPRODUCT_CLAUSES_NUMSEG,
                   ← ARITH_RULE (← q r"1 <= SUC j")] THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_SUC, CX_ADD, CX_MUL, CX_NEG] THEN
      REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"--s - (j + Cx(&1)) = --s - j - Cx(&1)"))] THEN
      CONV_TAC COMPLEX_RING]))

  let ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW ← prove
   r"!a z k u v.
        &0 < Re a /\ &0 <= drop u
        ==> (\x. Cx(bernoulli k (frac(drop x))) * (a + Cx(drop x)) cpow z)
            absolutely_integrable_on interval[u,v]"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\x:real^1. (a + Cx(drop x)) cpow z",
                      ← q r"interval[u:real^1,v]", ← q r"k:num"]
          ABSOLUTELY_INTEGRABLE_ON_MUL_BERNOULLI_FRAC) THEN
    REWRITE_TAC [COMPLEX_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC (← q r"x:real^1") THEN REWRITE_TAC [IN_INTERVAL_1] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"(\x:real^1. (a + Cx(drop x)) cpow z) =
      (\w. w cpow z) o (\x. a + Cx(drop x))")
    SUBST1_TAC THENL [REWRITE_TAC [o_DEF], ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ADD THEN REWRITE_TAC [CONTINUOUS_CONST] THEN
      MP_TAC (← ISPECL [← q r"at (x:real^1)", ← q r"\x:real^1. x"] CONTINUOUS_CX_DROP) THEN
      REWRITE_TAC [CONTINUOUS_AT_ID],
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      REWRITE_TAC [complex_differentiable] THEN
      EXISTS_TAC (← q r"z * (a + Cx(drop x)) cpow (z - Cx(&1))") THEN
      MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_CPOW THEN
      REWRITE_TAC [RE_ADD, RE_CX] THEN ASM_REAL_ARITH_TAC]))

  let HURWITZ_ZETA_EM_DIFF ← prove
   r"!p a s m n.
     &0 < Re a /\ m <= n
     ==> hurwitz_zeta_em p a s n - hurwitz_zeta_em p a s m =
         --(cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1)) /
            Cx(&(FACT(2 * p + 1)))) *
         integral (interval[lift(&m),lift(&n)])
                  (\x. Cx(bernoulli (2 * p + 1) (frac(drop x))) *
                       (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1))))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\k w. if k = 0
           then if s = Cx(&1) then clog(a + w)
                else ((a + w) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)
           else Cx(--(&1) pow (k - 1)) *
                cproduct(1..k - 1) (\i. s + Cx(&i) - Cx(&1)) *
                (a + w) cpow (--s - Cx(&(k - 1)))",
      ← q r"m:num", ← q r"n:num", ← q r"p:num"] COMPLEX_EULER_MACLAURIN_ANTIDERIVATIVE) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [MAP_EVERY X_GEN_TAC [← q r"k:num", ← q r"x:real"] THEN STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"a:complex", ← q r"s:complex", ← q r"x:real", ← q r"k:num"]
        HURWITZ_ZETA_EM_DERIVATIVES) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [] THEN
        MP_TAC (← SPEC (← q r"m:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
        REWRITE_TAC [ADD_EQ_0, ARITH, ADD_SUB]],
      ALL_TAC] THEN
    REWRITE_TAC [ADD_EQ_0, ARITH, ← ARITH_RULE (← q r"(2 * p + 2) - 1 = 2 * p + 1")] THEN
    REWRITE_TAC [real_pow, CPRODUCT_CLAUSES_NUMSEG, ARITH, COMPLEX_SUB_RZERO,
                 COMPLEX_MUL_LID] THEN
    REWRITE_TAC [REAL_POW_NEG, EVEN_ADD, EVEN_MULT, ARITH, REAL_POW_ONE] THEN
    DISCH_THEN (MP_TAC o CONJUNCT2) THEN
    SIMP_TAC [EVEN_SUB, EVEN_MULT, ARITH, ← ARITH_RULE
              (← q r"1 <= k ==> ~(2 * k = 0) /\ ~(2 * k <= 1) /\ ~(k = 0)")] THEN
    SUBGOAL_THEN
     (← q r"(\x. Cx(bernoulli (2 * p + 1) (frac(drop x))) * Cx(-- &1) *
           cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1)) *
           (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1)))) =
      (\x. (Cx(-- &1) * cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1))) *
           Cx(bernoulli (2 * p + 1) (frac(drop x))) *
           (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1))))")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    ASM_SIMP_TAC [INTEGRAL_COMPLEX_LMUL, ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE,
                  ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW, LIFT_DROP,
                  REAL_POS] THEN
    REWRITE_TAC [hurwitz_zeta_em] THEN
    REWRITE_TAC [← ExceptT.mk (COMPLEX_RING
     (← q r"c * (Cx(-- &1) * x - Cx(-- &1) * y) = c * y - c * x"))] THEN
    REWRITE_TAC [VSUM_SUB_NUMSEG] THEN
    MP_TAC (← ISPECL [← q r"\i. (a + Cx(&i)) cpow (--s)", ← q r"0", ← q r"m:num", ← q r"n:num"]
      VSUM_COMBINE_R) THEN
    MP_TAC (← ISPECL [← q r"\i. (a + Cx(&i)) cpow (--s)", ← q r"m:num", ← q r"n:num"]
      VSUM_CLAUSES_LEFT) THEN
    ASM_REWRITE_TAC [LE_0] THEN
    MP_TAC (← SPEC (← q r"2 * p + 1") FACT_NZ) THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_EQ, ← GSYM CX_INJ] THEN
    CONV_TAC COMPLEX_FIELD))

  let HURWITZ_ZETA_EM_INCREMENT ← prove
   r"!p. ?M. &0 < M /\
           !a s n. &0 < Re a /\ 1 <= n /\ &1 - &2 * &p <= Re s
                   ==> norm(hurwitz_zeta_em p a s (n + 1) -
                            hurwitz_zeta_em p a s n) <=
                       M * norm(cproduct(1..2 * p + 1)
                                  (\i. s + Cx(&i) - Cx(&1))) *
                       exp(pi / &2 * abs(Im s)) / &n pow 2"
   (← do pure (
    GEN_TAC THEN
    ABBREV_TAC (← q r"M = max (&(2 * p + 1) / &2) (&1) *
                    abs(bernoulli (2 * (2 * p + 1) DIV 2) (&0)) + &1") THEN
    EXISTS_TAC (← q r"M:real") THEN
    SUBGOAL_THEN (← q r"!x. abs(bernoulli (2 * p + 1) (frac x)) <= M") ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "M" THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"x <= y ==> x <= y + &1")) THEN
      MATCH_MP_TAC BERNOULLI_BOUND THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN
      MP_TAC (← SPEC (← q r"x:real") FLOOR_FRAC) THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"&0 < M") ASSUME_TAC THENL
     [EXPAND_TAC "M" THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> &0 < x + &1")) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"p:num", ← q r"a:complex", ← q r"s:complex", ← q r"n:num",
                      ← q r"n + 1"]
      HURWITZ_ZETA_EM_DIFF) THEN
    ASM_REWRITE_TAC [LE_ADD] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [COMPLEX_NORM_MUL, NORM_NEG, COMPLEX_NORM_DIV, COMPLEX_NORM_CX,
                 REAL_ABS_NUM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     (← q r"norm(cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1))) *
      (M * exp(pi / &2 * abs(Im s)) / &n pow 2)") THEN
    CONJ_TAC THENL [ALL_TAC, REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    SIMP_TAC [NORM_POS_LE, REAL_LE_DIV, REAL_POS] THEN CONJ_TAC THENL
     [SIMP_TAC [REAL_LE_LDIV_EQ, REAL_OF_NUM_LT, FACT_LT] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x /\ x * &1 <= x * y ==> x <= x * y")) THEN
      REWRITE_TAC [NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC [NORM_POS_LE, REAL_OF_NUM_LE] THEN
      MP_TAC (← SPEC (← q r"2 * p + 1") FACT_LT) THEN ARITH_TAC,
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\x. Cx(bernoulli (2 * p + 1) (frac(drop x))) *
           (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1)))",
      ← q r"lift(&n)", ← q r"lift(&(n + 1))",
      ← q r"integral (interval[lift(&n),lift(&(n + 1))])
         (\x. Cx(bernoulli (2 * p + 1) (frac(drop x))) *
              (a + Cx(drop x)) cpow (--s - Cx(&(2 * p + 1))))",
      ← q r"M * exp(pi / &2 * abs(Im s)) / &n pow 2"] HAS_INTEGRAL_BOUND) THEN
    SIMP_TAC [CONTENT_1, LIFT_DROP, REAL_OF_NUM_LE, LE_ADD] THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, ← REAL_ARITH (← q r"(n + &1) - n = &1"),
                 REAL_MUL_RID] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC [REAL_POS],
      MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW THEN
      ASM_REWRITE_TAC [LIFT_DROP, REAL_POS],
      ALL_TAC] THEN
    REWRITE_TAC [FORALL_LIFT, IN_INTERVAL_1, LIFT_DROP] THEN
    X_GEN_TAC (← q r"x:real") THEN STRIP_TAC THEN
    REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC [REAL_ABS_POS, NORM_POS_LE] THEN
    MP_TAC (← ISPECL [← q r"a:complex", ← q r"--s - Cx(&(2 * p) + &1)", ← q r"x:real",
                      ← q r"&n"]
      NORM_CPOW_OFFSET_LE) THEN
    ASM_SIMP_TAC [REAL_LT_IMP_LE, REAL_OF_NUM_LT, LE_1] THEN
    REWRITE_TAC [RE_SUB, RE_NEG, RE_CX, IM_SUB, IM_NEG, IM_CX] THEN
    REWRITE_TAC [REAL_SUB_RZERO, REAL_ABS_NEG] THEN
    ANTS_TAC THENL
     [REWRITE_TAC [← GSYM REAL_OF_NUM_MUL] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS) THEN
    REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC [REAL_EXP_POS_LE] THEN
    SUBGOAL_THEN (← q r"inv(&n pow 2) = &n rpow (--(&2))") SUBST1_TAC THENL
     [SIMP_TAC [RPOW_NEG, RPOW_POW, REAL_POS], ALL_TAC] THEN
    MATCH_MP_TAC RPOW_MONO_LE THEN
    ASM_REWRITE_TAC [REAL_OF_NUM_LE] THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_MUL] THEN ASM_REAL_ARITH_TAC))

  -- The approximants are entire functions of s.

  let HOLOMORPHIC_ON_CPOW_PRIMITIVE ← prove
   r"!w t. ~(w = Cx(&0))
         ==> (\s. if s = Cx(&1) then clog w
                  else (w cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s))
             holomorphic_on t"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC (← q r"(:complex)") THEN REWRITE_TAC [SUBSET_UNIV] THEN
    MP_TAC (← ISPECL [← q r"\u. (w:complex) cpow u", ← q r"(:complex)", ← q r"Cx(&0)"]
          POLE_LEMMA_OPEN) THEN
    REWRITE_TAC [OPEN_UNIV] THEN ANTS_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
      REWRITE_TAC [HOLOMORPHIC_ON_ID],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"complex_derivative (\u. (w:complex) cpow u) (Cx(&0)) = clog w")
    SUBST1_TAC THENL
     [MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
      MP_TAC (← ISPECL [← q r"w:complex", ← q r"Cx(&0)"]
        HAS_COMPLEX_DERIVATIVE_CPOW_RIGHT) THEN
      ASM_REWRITE_TAC [CPOW_N, complex_pow, COMPLEX_MUL_RID],
      ALL_TAC] THEN
    ASM_REWRITE_TAC [CPOW_N, complex_pow, COMPLEX_SUB_RZERO] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (← q r"(\s. if s = Cx(&1) then clog w
           else (w cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)) =
      (\u. if u = Cx(&0) then clog w else (w cpow u - Cx(&1)) / u) o
      (\s. Cx(&1) - s)")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, o_THM] THEN GEN_TAC THEN
      REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx(&1) - s = Cx(&0) <=> s = Cx(&1)"))],
      MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
      EXISTS_TAC (← q r"(:complex)") THEN ASM_REWRITE_TAC [IN_UNIV] THEN
      SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID]]))

  let HOLOMORPHIC_ON_HURWITZ_ZETA_EM ← (do
    let lemma ← prove
     r"!t. ((--):complex->complex) holomorphic_on t"
     (← do pure (
      GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [← GSYM ETA_AX] THEN
      MP_TAC (← ISPECL [← q r"\z:complex. z", ← q r"t:complex->bool"]
        HOLOMORPHIC_ON_NEG) THEN
      REWRITE_TAC [HOLOMORPHIC_ON_ID]))
    prove
     r"!p a n t. &0 < Re a
             ==> (\s. hurwitz_zeta_em p a s n) holomorphic_on t"
     (← do pure (
      REPEAT STRIP_TAC THEN REWRITE_TAC [hurwitz_zeta_em] THEN
      SUBGOAL_THEN (← q r"~(a + Cx(&n) = Cx(&0))") ASSUME_TAC THENL
       [DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
        REWRITE_TAC [RE_ADD, RE_CX] THEN
        MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC [FINITE_NUMSEG] THEN
        REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
        REWRITE_TAC [lemma],
        ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
       [REWRITE_TAC [complex_div] THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
        REWRITE_TAC [lemma],
        ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
      ASM_SIMP_TAC [HOLOMORPHIC_ON_CPOW_PRIMITIVE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN REWRITE_TAC [FINITE_NUMSEG] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
        REWRITE_TAC [FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
        SIMP_TAC [HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_SUB,
                  HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID],
        MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN
        REWRITE_TAC [lemma, HOLOMORPHIC_ON_CONST]])))

  -- Local uniform convergence, and the limit.

  let HURWITZ_ZETA_EM_UNIFORM ← prove
   r"!p a s0.
        &0 < Re a /\ &1 - &2 * &p < Re s0
        ==> ?d l. &0 < d /\
                  (!s. s IN cball(s0,d) ==> &1 - &2 * &p < Re s) /\
                  !e. &0 < e
                      ==> ?N. !n s. N <= n /\ s IN cball(s0,d)
                                    ==> dist(hurwitz_zeta_em p a s n,l s) < e"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ABBREV_TAC (← q r"d = (Re s0 - (&1 - &2 * &p)) / &2") THEN
    SUBGOAL_THEN (← q r"&0 < d") ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!s. s IN cball(s0,d)
          ==> &1 - &2 * &p < Re s /\ abs(Im s) <= abs(Im s0) + d")
    ASSUME_TAC THENL
     [REWRITE_TAC [IN_CBALL, dist] THEN X_GEN_TAC (← q r"s:complex") THEN DISCH_TAC THEN
      MP_TAC (← SPEC (← q r"s0 - s:complex") COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC [RE_SUB, IM_SUB] THEN EXPAND_TAC "d" THEN
      ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    X_CHOOSE_THEN (← q r"M:real") STRIP_ASSUME_TAC
     (← SPEC (← q r"p:num") HURWITZ_ZETA_EM_INCREMENT) THEN
    SUBGOAL_THEN
     (← q r"?B. &0 < B /\
          !s. s IN cball(s0,d)
              ==> norm(cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1))) <= B")
    (X_CHOOSE_THEN (← q r"B:real") STRIP_ASSUME_TAC) THENL
     [MP_TAC (← ISPECL
       [← q r"\s. cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1))",
        ← q r"cball(s0:complex,d)"] COMPACT_CONTINUOUS_IMAGE) THEN
      REWRITE_TAC [COMPACT_CBALL] THEN ANTS_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_CPRODUCT THEN
        REWRITE_TAC [FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
        SIMP_TAC [HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_SUB,
                  HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID],
        DISCH_THEN (MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
        REWRITE_TAC [BOUNDED_POS, FORALL_IN_IMAGE]],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\s n. hurwitz_zeta_em p a s (n + 1) - hurwitz_zeta_em p a s n",
      ← q r"\n. (M * B * exp(pi / &2 * (abs(Im s0) + d))) * inv(&n pow 2)",
      ← q r"\s:complex. s IN cball(s0,d)", ← q r"from 1"]
     SERIES_COMPARISON_UNIFORM) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC [← GSYM summable, ← GSYM REAL_SUMMABLE] THEN
        MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN
        MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN REWRITE_TAC [LE_REFL],
        EXISTS_TAC (← q r"1") THEN
        MAP_EVERY X_GEN_TAC [← q r"n:num", ← q r"s:complex"] THEN
        REWRITE_TAC [IN_FROM] THEN STRIP_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPECL [← q r"a:complex", ← q r"s:complex", ← q r"n:num"]) THEN
        ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_TRANS) THEN
        REWRITE_TAC [real_div, REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        SIMP_TAC [REAL_LE_INV_EQ, REAL_POW_LE, REAL_POS] THEN
        REWRITE_TAC [← GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC [NORM_POS_LE, REAL_EXP_POS_LE, REAL_EXP_MONO_LE] THEN
        REPEAT (MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [MP_TAC PI_POS THEN REAL_ARITH_TAC, ALL_TAC]) THEN
        ASM_SIMP_TAC []],
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"l:complex->complex") (LABEL_TAC "*")) THEN
    MAP_EVERY EXISTS_TAC [← q r"d:real", ← q r"\s. l s + hurwitz_zeta_em p a s 1"] THEN
    ASM_SIMP_TAC [] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    REMOVE_THEN "*" (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N + 2") THEN
    MAP_EVERY X_GEN_TAC [← q r"n:num", ← q r"s:complex"] THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [← q r"n - 1", ← q r"s:complex"]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ALL_TAC] THEN
    REWRITE_TAC [FROM_INTER_NUMSEG, VSUM_DIFFS_ALT] THEN
    ASM_SIMP_TAC [← ARITH_RULE (← q r"N + 2 <= n ==> 1 <= n - 1 /\ n - 1 + 1 = n")] THEN
    CONV_TAC (fun t => NORM_ARITH t)))

  let HURWITZ_ZETA_EM_STEP ← prove
   r"!p a s. &0 < Re a /\ --(&2 * &p + &1) < Re s
           ==> ((\n. hurwitz_zeta_em (p + 1) a s n - hurwitz_zeta_em p a s n)
                --> Cx(&0)) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    REWRITE_TAC [hurwitz_zeta_em, ← GSYM ADD1, VSUM_CLAUSES_NUMSEG,
                 ← ARITH_RULE (← q r"1 <= SUC p")] THEN
    REWRITE_TAC [← ExceptT.mk (COMPLEX_RING
     (← q r"(v - (h + x - (s + t))) - (v - (h + x - s)):complex = t"))] THEN
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
    MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
    MATCH_MP_TAC LIM_CPOW_OFFSET THEN
    ASM_SIMP_TAC [REAL_LT_IMP_LE, RE_SUB, RE_NEG, RE_CX] THEN
    REWRITE_TAC [← ARITH_RULE (← q r"2 * SUC p - 1 = 2 * p + 1")] THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
    ASM_REAL_ARITH_TAC))

  let HURWITZ_ZETA_EM_MONO ← prove
   r"!p q a s l.
        &0 < Re a /\ &1 - &2 * &p < Re s /\ p <= q /\
        (hurwitz_zeta_em p a s --> l) sequentially
        ==> (hurwitz_zeta_em q a s --> l) sequentially"
   (← do pure (
    REPEAT GEN_TAC THEN
    REWRITE_TAC [LE_EXISTS, IMP_CONJ, LEFT_IMP_EXISTS_THM] THEN
    DISCH_TAC THEN DISCH_TAC THEN X_GEN_TAC (← q r"d:num") THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    SPEC_TAC (← q r"d:num", ← q r"d:num") THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [ADD_CLAUSES] THEN
    MP_TAC (← SPECL [← q r"p + d:num", ← q r"a:complex", ← q r"s:complex"]
      HURWITZ_ZETA_EM_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [← GSYM REAL_OF_NUM_ADD] THEN
      MP_TAC (← SPEC (← q r"d:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC [IMP_IMP] THEN
    DISCH_THEN (MP_TAC o MATCH_MP LIM_ADD) THEN
    REWRITE_TAC [COMPLEX_ADD_RID, ADD1] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING))

  let HURWITZ_ZETA_EM_WEAK ← prove
   r"!p a s. &0 < Re a /\ &1 - &2 * &p < Re s
           ==> (hurwitz_zeta_em p a s -->
                hurwitz_zeta a s - inv(s - Cx(&1))) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    REWRITE_TAC [hurwitz_zeta, ← ExceptT.mk (COMPLEX_RING (← q r"(i + l) - i:complex = l"))] THEN
    ABBREV_TAC (← q r"q = @p. &1 - &2 * &p < Re s") THEN
    SUBGOAL_THEN (← q r"&1 - &2 * &q < Re s") ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!p. &1 - &2 * &p < Re s
          ==> ?l. (hurwitz_zeta_em p a s --> l) sequentially")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"r:num") THEN DISCH_TAC THEN
      MP_TAC (← SPECL [← q r"r:num", ← q r"a:complex", ← q r"s:complex"]
        HURWITZ_ZETA_EM_UNIFORM) THEN
      ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [← q r"d:real", ← q r"l:complex->complex"] THEN STRIP_TAC THEN
      EXISTS_TAC (← q r"(l:complex->complex) s") THEN
      REWRITE_TAC [LIM_SEQUENTIALLY] THEN
      ASM_MESON_TAC [CENTRE_IN_CBALL, REAL_LT_IMP_LE],
      ALL_TAC] THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"p:num")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"q:num")) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"l:complex")) THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"m:complex")) THEN
    SUBGOAL_THEN (← q r"lim sequentially (hurwitz_zeta_em q a s) = l") SUBST1_TAC THENL
     [MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
      EXISTS_TAC (← q r"hurwitz_zeta_em q a s") THEN
      ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN
      REWRITE_TAC [lim] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"m:complex = l") (fun th => ASM_MESON_TAC [th]) THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
    EXISTS_TAC (← q r"hurwitz_zeta_em (MAX p q) a s") THEN
    REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THEN
    MATCH_MP_TAC HURWITZ_ZETA_EM_MONO THENL
     [EXISTS_TAC (← q r"p:num"), EXISTS_TAC (← q r"q:num")] THEN
    ASM_REWRITE_TAC [] THEN ARITH_TAC))

  let HURWITZ_ZETA_EM ← prove
   r"!p a s. &0 < Re a /\ --(&2 * &p) < Re s
           ==> (hurwitz_zeta_em p a s -->
                hurwitz_zeta a s - inv(s - Cx(&1))) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"p + 1", ← q r"a:complex", ← q r"s:complex"] HURWITZ_ZETA_EM_WEAK) THEN
    MP_TAC (← SPECL [← q r"p:num", ← q r"a:complex", ← q r"s:complex"] HURWITZ_ZETA_EM_STEP) THEN
    ASM_REWRITE_TAC [← GSYM REAL_OF_NUM_ADD] THEN
    REPEAT (ANTS_TAC THENL [ASM_REAL_ARITH_TAC, DISCH_TAC]) THEN
    POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC [IMP_IMP] THEN
    ONCE_REWRITE_TAC [CONJ_SYM] THEN
    DISCH_THEN (MP_TAC o MATCH_MP LIM_SUB) THEN
    REWRITE_TAC [COMPLEX_SUB_RZERO] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING))

  -- Analytic continuation: the function minus its pole is entire.

  let HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE ← prove
   r"!a. &0 < Re a
       ==> (\s. hurwitz_zeta a s - inv(s - Cx(&1))) holomorphic_on (:complex)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!p. (\s. hurwitz_zeta a s - inv(s - Cx(&1))) holomorphic_on
          {s | Re s > &1 - &2 * &p}")
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC HOLOMORPHIC_UNIFORM_SEQUENCE THEN
      EXISTS_TAC (← q r"\n s. hurwitz_zeta_em p a s n") THEN
      ASM_SIMP_TAC [OPEN_HALFSPACE_RE_GT, HOLOMORPHIC_ON_HURWITZ_ZETA_EM] THEN
      X_GEN_TAC (← q r"s0:complex") THEN REWRITE_TAC [IN_ELIM_THM, real_gt] THEN
      DISCH_TAC THEN
      MP_TAC (← SPECL [← q r"p:num", ← q r"a:complex", ← q r"s0:complex"]
        HURWITZ_ZETA_EM_UNIFORM) THEN
      ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [← q r"d:real", ← q r"l:complex->complex"] THEN STRIP_TAC THEN
      EXISTS_TAC (← q r"d:real") THEN
      ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM, real_gt] THEN
      SUBGOAL_THEN
       (← q r"!s. s IN cball(s0,d)
            ==> (l:complex->complex) s = hurwitz_zeta a s - inv(s - Cx(&1))")
      ASSUME_TAC THENL
       [X_GEN_TAC (← q r"s:complex") THEN DISCH_TAC THEN
        MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
        EXISTS_TAC (← q r"hurwitz_zeta_em p a s") THEN
        ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, HURWITZ_ZETA_EM_WEAK] THEN
        REWRITE_TAC [LIM_SEQUENTIALLY] THEN ASM_MESON_TAC [],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
      REWRITE_TAC [EVENTUALLY_SEQUENTIALLY, ← GSYM dist] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN
      DISCH_TAC THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      X_GEN_TAC (← q r"y:complex") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPECL [← q r"n:num", ← q r"y:complex"]) THEN
      ASM_SIMP_TAC [],
      ALL_TAC] THEN
    SIMP_TAC [HOLOMORPHIC_ON_OPEN, OPEN_UNIV, IN_UNIV] THEN
    X_GEN_TAC (← q r"z:complex") THEN
    MP_TAC (← SPEC (← q r"&1 - Re z") REAL_ARCH_LT) THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"p:num")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"p:num")) THEN
    SIMP_TAC [HOLOMORPHIC_ON_OPEN, OPEN_HALFSPACE_RE_GT] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN
    MP_TAC (← SPEC (← q r"p:num") REAL_POS) THEN ASM_REAL_ARITH_TAC))

  let HOLOMORPHIC_ON_HURWITZ_ZETA ← prove
   r"!a t. &0 < Re a /\ ~(Cx(&1) IN t) ==> (hurwitz_zeta a) holomorphic_on t"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"hurwitz_zeta a =
      \s. (hurwitz_zeta a s - inv(s - Cx(&1))) + inv(s - Cx(&1))")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC (← q r"(:complex)") THEN
      ASM_SIMP_TAC [HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE, SUBSET_UNIV],
      MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
      SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_CONST] THEN
      REWRITE_TAC [COMPLEX_SUB_0] THEN ASM_MESON_TAC []]))

  let COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA ← prove
   r"!a s. &0 < Re a /\ ~(s = Cx(&1))
           ==> (hurwitz_zeta a) complex_differentiable at s"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"a:complex", ← q r"(:complex) DELETE Cx(&1)"]
      HOLOMORPHIC_ON_HURWITZ_ZETA) THEN
    ASM_REWRITE_TAC [IN_DELETE] THEN
    SIMP_TAC [HOLOMORPHIC_ON_OPEN, OPEN_DELETE, OPEN_UNIV,
              complex_differentiable] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [IN_DELETE, IN_UNIV]))

  let CONTINUOUS_AT_HURWITZ_ZETA ← prove
   r"!a s. &0 < Re a /\ ~(s = Cx(&1)) ==> (hurwitz_zeta a) continuous at s"
   (← do pure (
    SIMP_TAC [COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
              COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA]))

  let CONTINUOUS_ON_HURWITZ_ZETA ← prove
   r"!a t. &0 < Re a /\ ~(Cx(&1) IN t) ==> (hurwitz_zeta a) continuous_on t"
   (← do pure (
    SIMP_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_HURWITZ_ZETA]))

  let HURWITZ_ZETA_POLE ← prove
   r"!a. &0 < Re a
       ==> ((\s. (s - Cx(&1)) * hurwitz_zeta a s) --> Cx(&1)) (at(Cx(&1)))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC
     (← q r"\s. (s - Cx(&1)) * (hurwitz_zeta a s - inv(s - Cx(&1))) + Cx(&1)") THEN
    EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [REAL_LT_01] THEN CONJ_TAC THENL
     [X_GEN_TAC (← q r"s:complex") THEN REWRITE_TAC [← GSYM DIST_NZ] THEN
      DISCH_THEN (MP_TAC o CONJUNCT1) THEN CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    MP_TAC (← SPEC (← q r"a:complex") HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
    SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT, OPEN_UNIV, IN_UNIV] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&1)")) THEN REWRITE_TAC [CONTINUOUS_AT] THEN
    DISCH_TAC THEN
    GEN_REWRITE_TAC LAND_CONV
     [← SPEC (← q r"hurwitz_zeta a (Cx(&1)) - inv(Cx(&1) - Cx(&1))") (← ExceptT.mk (COMPLEX_RING
       (← q r"!x. Cx(&1) = (Cx(&1) - Cx(&1)) * x + Cx(&1)")))] THEN
    MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC [LIM_CONST] THEN
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC [LIM_CONST, LIM_AT_ID]))

  -- The Dirichlet series, the shift, and the values at 1 and 0.

  let HURWITZ_ZETA_SUMS ← prove
   r"!a s. &0 < Re a /\ &1 < Re s
           ==> ((\n. (a + Cx(&n)) cpow (--s)) sums hurwitz_zeta a s) (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [sums, FROM_INTER_NUMSEG] THEN
    SUBGOAL_THEN (← q r"~(s = Cx(&1))") ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC [RE_CX, REAL_LT_REFL],
      ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"0", ← q r"a:complex", ← q r"s:complex"] HURWITZ_ZETA_EM_WEAK) THEN
    ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_SUB_RZERO] THEN
    MP_TAC (← SPECL [← q r"a:complex", ← q r"--s"] LIM_CPOW_OFFSET) THEN
    MP_TAC (← SPECL [← q r"a:complex", ← q r"Cx(&1) - s"] LIM_CPOW_OFFSET) THEN
    ASM_SIMP_TAC [REAL_LT_IMP_LE, RE_NEG, RE_SUB, RE_CX] THEN
    REPEAT (ANTS_TAC THENL [ASM_REAL_ARITH_TAC, DISCH_TAC]) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     (← q r"((\n. hurwitz_zeta_em 0 a s n +
            (a + Cx(&n)) cpow (--s) / Cx(&2) +
            ((a + Cx(&n)) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s))
       --> (hurwitz_zeta a s - inv(s - Cx(&1))) +
           Cx(&0) / Cx(&2) + (Cx(&0) - Cx(&1)) / (Cx(&1) - s)) sequentially")
    MP_TAC THENL
     [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN
      MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THEN
      REWRITE_TAC [complex_div] THEN MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC LIM_SUB THEN
      ASM_REWRITE_TAC [LIM_CONST],
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
      ASM_REWRITE_TAC [hurwitz_zeta_em, VSUM_CLAUSES_NUMSEG, ARITH,
                       COMPLEX_VEC_0] THEN
      SPEC_TAC (← q r"vsum (0..n) (\i. (a + Cx (&i)) cpow --s)", ← q r"v:complex") THEN
      UNDISCH_TAC (← q r"~(s = Cx(&1))") THEN CONV_TAC COMPLEX_FIELD,
      UNDISCH_TAC (← q r"~(s = Cx(&1))") THEN CONV_TAC COMPLEX_FIELD]))

  let HURWITZ_ZETA_EM_SHIFT ← prove
   r"!p a s n. hurwitz_zeta_em p a s (n + 1) =
               a cpow (--s) + hurwitz_zeta_em p (a + Cx(&1)) s n"
   (← do pure (
    REWRITE_TAC [FUN_EQ_THM, hurwitz_zeta_em] THEN REPEAT GEN_TAC THEN
    REWRITE_TAC [← MATCH_MP VSUM_CLAUSES_LEFT (← ARITH_RULE (← q r"0 <= n + 1"))] THEN
    REWRITE_TAC [VSUM_OFFSET, COMPLEX_ADD_RID] THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, CX_ADD] THEN
    REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"a + n + Cx(&1) = (a + Cx(&1)) + n"))] THEN
    CONV_TAC COMPLEX_RING))

  let HURWITZ_ZETA_SHIFT ← prove
   r"!a s. &0 < Re a
           ==> hurwitz_zeta a s = a cpow (--s) + hurwitz_zeta (a + Cx(&1)) s"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"&1 - Re s") REAL_ARCH_LT) THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"p:num")) THEN
    SUBGOAL_THEN (← q r"&1 - &2 * &p < Re s") ASSUME_TAC THENL
     [MP_TAC (← SPEC (← q r"p:num") REAL_POS) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"hurwitz_zeta a s - inv(s - Cx(&1)) =
      a cpow (--s) + (hurwitz_zeta (a + Cx(&1)) s - inv(s - Cx(&1)))")
    MP_TAC THENL
     [ALL_TAC,
      SPEC_TAC (← q r"inv(s - Cx(&1))", ← q r"i:complex") THEN CONV_TAC COMPLEX_RING] THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
    EXISTS_TAC (← q r"\n. hurwitz_zeta_em p a s (n + 1)") THEN
    REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC (← ISPEC (← q r"hurwitz_zeta_em p a s") SEQ_OFFSET) THEN
      ASM_SIMP_TAC [HURWITZ_ZETA_EM_WEAK],
      REWRITE_TAC [HURWITZ_ZETA_EM_SHIFT] THEN
      MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC [LIM_CONST, ETA_AX] THEN
      MATCH_MP_TAC HURWITZ_ZETA_EM_WEAK THEN
      ASM_REWRITE_TAC [RE_ADD, RE_CX] THEN ASM_REAL_ARITH_TAC]))

  let HURWITZ_ZETA_1 ← (do
    let lemma ← prove
     r"!z. z cpow (--Cx(&1)) = inv z"
     (← do pure (
      GEN_TAC THEN REWRITE_TAC [CPOW_NEG, CPOW_N, COMPLEX_POW_1] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC [COMPLEX_INV_0]))
    prove
     r"!a. &0 < Re a
         ==> ((\n. vsum(0..n) (\i. inv(a + Cx(&i))) - clog(a + Cx(&n)))
              --> hurwitz_zeta a (Cx(&1))) sequentially"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"0", ← q r"a:complex", ← q r"Cx(&1)"] HURWITZ_ZETA_EM) THEN
      ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_NEG_0, RE_CX, REAL_LT_01] THEN
      REWRITE_TAC [COMPLEX_SUB_REFL, COMPLEX_INV_0, COMPLEX_SUB_RZERO] THEN
      MP_TAC (← SPECL [← q r"a:complex", ← q r"--Cx(&1)"] LIM_CPOW_OFFSET) THEN
      ASM_SIMP_TAC [REAL_LT_IMP_LE, RE_NEG, RE_CX] THEN
      ANTS_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"inv(Cx(&2))") o MATCH_MP LIM_COMPLEX_RMUL) THEN
      REWRITE_TAC [COMPLEX_MUL_LZERO, IMP_IMP] THEN
      DISCH_THEN (MP_TAC o MATCH_MP LIM_ADD) THEN
      REWRITE_TAC [COMPLEX_ADD_LID] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
      REWRITE_TAC [hurwitz_zeta_em, VSUM_CLAUSES_NUMSEG, ARITH, COMPLEX_VEC_0,
                   lemma, complex_div] THEN
      CONV_TAC COMPLEX_RING)))

  let HURWITZ_ZETA_0 ← prove
   r"!a. &0 < Re a ==> hurwitz_zeta a (Cx(&0)) = Cx(&1) / Cx(&2) - a"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(a = Cx(&0))") ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC [RE_CX, REAL_LT_REFL],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"hurwitz_zeta a (Cx(&0)) - inv(Cx(&0) - Cx(&1)) =
      hurwitz_zeta_em 1 a (Cx(&0)) 0")
    MP_TAC THENL
     [MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
      EXISTS_TAC (← q r"hurwitz_zeta_em 1 a (Cx(&0))") THEN
      REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC HURWITZ_ZETA_EM THEN
        ASM_REWRITE_TAC [RE_CX] THEN REAL_ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC LIM_EVENTUALLY THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
      X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [] THEN
      ONCE_REWRITE_TAC [← GSYM COMPLEX_SUB_0] THEN
      MP_TAC (← SPECL [← q r"1", ← q r"a:complex", ← q r"Cx(&0)", ← q r"0", ← q r"n:num"]
        HURWITZ_ZETA_EM_DIFF) THEN
      ASM_REWRITE_TAC [LE_0] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      SIMP_TAC [CPRODUCT_CLAUSES_LEFT, ARITH] THEN
      REWRITE_TAC [COMPLEX_ADD_LID, COMPLEX_SUB_REFL, COMPLEX_MUL_LZERO,
                   complex_div, COMPLEX_NEG_0],
      ALL_TAC] THEN
    REWRITE_TAC [hurwitz_zeta_em, VSUM_SING_NUMSEG, COMPLEX_ADD_RID] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC [VSUM_SING_NUMSEG, CPRODUCT_SING_NUMSEG] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC [CX_INJ, REAL_OF_NUM_EQ, ARITH, COMPLEX_NEG_0,
                 COMPLEX_SUB_RZERO] THEN
    ASM_REWRITE_TAC [CPOW_N, complex_pow, COMPLEX_POW_1] THEN
    CONV_TAC COMPLEX_FIELD))

  -- @@RETURN BEGIN
  pure { NORM_CPOW_OFFSET_LE, LIM_CPOW_OFFSET, hurwitz_zeta_em, hurwitz_zeta,
         HURWITZ_ZETA_EM_DERIVATIVES, ABSOLUTELY_INTEGRABLE_BERNOULLI_FRAC_CPOW,
         HURWITZ_ZETA_EM_DIFF, HURWITZ_ZETA_EM_INCREMENT, HOLOMORPHIC_ON_CPOW_PRIMITIVE,
         HOLOMORPHIC_ON_HURWITZ_ZETA_EM, HURWITZ_ZETA_EM_UNIFORM, HURWITZ_ZETA_EM_STEP,
         HURWITZ_ZETA_EM_MONO, HURWITZ_ZETA_EM_WEAK, HURWITZ_ZETA_EM,
         HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE, HOLOMORPHIC_ON_HURWITZ_ZETA,
         COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA, CONTINUOUS_AT_HURWITZ_ZETA,
         CONTINUOUS_ON_HURWITZ_ZETA, HURWITZ_ZETA_POLE, HURWITZ_ZETA_SUMS,
         HURWITZ_ZETA_EM_SHIFT, HURWITZ_ZETA_SHIFT, HURWITZ_ZETA_1, HURWITZ_ZETA_0 }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The values at the negative integers; the Riemann zeta function; complex  -/
/- conjugation, and real values at real arguments.  (zeta.ml 895-1261)      -/
/- ------------------------------------------------------------------------- -/

structure ZTB where
  -- @@FIELDS
  HURWITZ_ZETA_TERMINATING : thm
  VSUM_BERNOULLI_EVEN : thm
  CPRODUCT_NEG_NUM_SHIFT : thm
  HURWITZ_ZETA_NEG_NUM : thm
  riemann_zeta : thm
  RIEMANN_ZETA_SUMS : thm
  HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE : thm
  HOLOMORPHIC_ON_RIEMANN_ZETA : thm
  COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA : thm
  CONTINUOUS_AT_RIEMANN_ZETA : thm
  CONTINUOUS_ON_RIEMANN_ZETA : thm
  RIEMANN_ZETA_POLE : thm
  RIEMANN_ZETA_0 : thm
  RIEMANN_ZETA_1 : thm
  RIEMANN_ZETA_NEG_NUM : thm
  RIEMANN_ZETA_NEG_NUM_ALT : thm
  RIEMANN_ZETA_NEG_EVEN : thm
  CNJ_HURWITZ_ZETA_EM : thm
  CNJ_HURWITZ_ZETA : thm
  REAL_HURWITZ_ZETA : thm
  CNJ_RIEMANN_ZETA : thm
  REAL_RIEMANN_ZETA : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZTB [HolBase] (D : ZetaDeps) (BZTA : ZTA) :
    ExceptT String IO ZTB := do
  -- @@SCOPE BEGIN
  let { COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA, HOLOMORPHIC_ON_HURWITZ_ZETA,
        HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE, HURWITZ_ZETA_0, HURWITZ_ZETA_1,
        HURWITZ_ZETA_EM, hurwitz_zeta_em, HURWITZ_ZETA_EM_DIFF, HURWITZ_ZETA_POLE,
        HURWITZ_ZETA_SUMS, .. } := BZTA
  let { EULER_MASCHERONI, .. } := D.gma
  let { BINOM_FACT, .. } := D.qbinomial
  let { REAL_SEQ_OFFSET, REALLIM_COMPLEX, .. } := D.fs.rza
  let { bernoulli, BERNOULLI_1, BERNOULLI_CONV, BERNOULLI_EXPANSION, .. } := D.fs.rzbn
  let { BERNOULLI_NUMBER_ZERO, .. } := D.fs.rzbo
  let { BERNOULLI_NUMBER_EQ_0, .. } := D.fs.rzbp
  let { SUMS_REINDEX, .. } := D.gm.ky.qtopology
  let { CX_LOG, .. } := D.fs.ra.tsm
  let { CNJ_CLOG, .. } := D.fs.ra.tsn
  let { CPOW_N, CPOW_NEG, .. } := D.fs.ra.tso
  let { CNJ_CPOW, .. } := D.fs.ra.tsag
  let { EVEN_SUB, .. } := D.fs.ra.qsession
  let { binom, BINOM_1, .. } := D.fs.ra.qbinomial
  let { COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT, HOLOMORPHIC_ON_IMP_CONTINUOUS_ON,
        .. } := D.fs.ra.ts.kne
  let { LIM_CNJ, .. } := D.fs.ra.ts.knm
  let { NOT_EVEN, ODD, ODD_ADD, ODD_MULT, .. } := D.fs.ra.ts.qsession
  let { complex_div, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_ASSOC, COMPLEX_ADD_RID, COMPLEX_ADD_SYM, COMPLEX_MUL_LID,
        COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO, COMPLEX_NEG_0, COMPLEX_NEG_NEG,
        COMPLEX_SUB_0, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_VEC_0, CX_ADD, CX_DIV, CX_INJ, CX_INV, CX_MUL, CX_NEG, CX_POW, CX_SUB,
        RE_ADD, RE_CX, RE_NEG, .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { CNJ_ADD, CNJ_CX, CNJ_DIV, CNJ_EQ_CX, CNJ_INV, CNJ_MUL, CNJ_NEG, CNJ_SUB, RE_CNJ,
        .. } := D.fs.ra.ts.cn.cxg
  let { CNJ_VSUM, REAL_CNJ, REAL_CX, VSUM_CX, .. } := D.fs.ra.ts.cn.cxi
  let { CNJ_CPRODUCT, CPRODUCT_CLAUSES_NUMSEG, .. } := D.fs.ra.ts.cn.cxk
  let { VSUM_COMBINE_R, VSUM_SING_NUMSEG, .. } := D.fs.ra.ts.cn.qvectors
  let { FACT, .. } := D.fs.ra.ts.cn.qsession
  let { FACT_NZ, REAL_ARCH_LT, SUM_EQ_NUMSEG, .. } := D.fs.ra.ts.cn.ms.qsession
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON, new_definition, NUM_REDUCE_CONV, REAL_ARITH_TAC, REAL_FIELD,
        .. } := D.fs.ra.ts.cn.cx.cvx
  let { LE_0, REAL_POW_1, REAL_POW_ADD, SUB_0, SUB_ADD, VSUM_EQ_NUMSEG, VSUM_TRIV_NUMSEG,
        .. } := D.fs.ra.ts.cn.cx.cpx
  let { ADD1, ARITH, EQ_IMP, ETA_AX, FINITE_NUMSEG, .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_NUMSEG, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LT_01, .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_NEG_0, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ,
        REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_OF_NUM_SUB, REAL_OF_NUM_SUC, REAL_POS,
        REAL_POW_ONE, .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, real_pow, SUM_CLAUSES_LEFT, SUM_NEG, SUM_RMUL,
        .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { VSUM_CLAUSES_NUMSEG, VSUM_EQ_0, .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { TRIVIAL_LIMIT_SEQUENTIALLY, .. } := D.fs.ra.ts.cn.cx.cvx.met
  let { LIM_UNIQUE, .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { ALWAYS_EVENTUALLY, .. } := D.fs.ra.ts.cn.ms.ig.dv.qmetric
  let { LIM_EVENTUALLY, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology2
  let { ADD_SUB, REAL_POW_NEG, SUM_OFFSET, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  -- The values at the negative integers.

  let HURWITZ_ZETA_TERMINATING ← prove
   r"!p a s. &0 < Re a /\ --(&2 * &p) < Re s /\
             cproduct(1..2 * p + 1) (\i. s + Cx(&i) - Cx(&1)) = Cx(&0)
             ==> hurwitz_zeta a s = inv(s - Cx(&1)) + hurwitz_zeta_em p a s 0"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"hurwitz_zeta a s - inv(s - Cx(&1)) = hurwitz_zeta_em p a s 0")
    MP_TAC THENL
     [ALL_TAC,
      SPEC_TAC (← q r"inv(s - Cx(&1))", ← q r"i:complex") THEN CONV_TAC COMPLEX_RING] THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
    EXISTS_TAC (← q r"hurwitz_zeta_em p a s") THEN
    ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, HURWITZ_ZETA_EM] THEN
    MATCH_MP_TAC LIM_EVENTUALLY THEN MATCH_MP_TAC ALWAYS_EVENTUALLY THEN
    X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [] THEN
    ONCE_REWRITE_TAC [← GSYM COMPLEX_SUB_0] THEN
    MP_TAC (← SPECL [← q r"p:num", ← q r"a:complex", ← q r"s:complex", ← q r"0", ← q r"n:num"]
      HURWITZ_ZETA_EM_DIFF) THEN
    ASM_REWRITE_TAC [LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO, COMPLEX_NEG_0]))

  let VSUM_BERNOULLI_EVEN ← prove
   r"!g:num->complex p.
          vsum(1..p) (\k. Cx(bernoulli (2 * k) (&0) / &(FACT(2 * k))) *
                          g(2 * k)) =
          vsum(2..2 * p + 1) (\j. Cx(bernoulli j (&0) / &(FACT j)) * g j)"
   (← do pure (
    GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC [VSUM_CLAUSES_NUMSEG, ARITH] THEN
      SIMP_TAC [VSUM_TRIV_NUMSEG, ARITH],
      ALL_TAC] THEN
    REWRITE_TAC [← ARITH_RULE (← q r"2 * SUC p + 1 = SUC(SUC(2 * p + 1))")] THEN
    ASM_REWRITE_TAC [VSUM_CLAUSES_NUMSEG, ← ARITH_RULE (← q r"1 <= SUC p"),
                     ← ARITH_RULE (← q r"2 <= SUC(SUC(2 * p + 1)) /\
                                2 <= SUC(2 * p + 1)")] THEN
    REWRITE_TAC [← ARITH_RULE (← q r"SUC(2 * p + 1) = 2 * SUC p")] THEN
    SUBGOAL_THEN (← q r"bernoulli (SUC(2 * SUC p)) (&0) = &0") SUBST1_TAC THENL
     [MATCH_MP_TAC BERNOULLI_NUMBER_ZERO THEN CONJ_TAC THENL
       [REWRITE_TAC [ODD, ODD_MULT, ARITH], ARITH_TAC],
      REWRITE_TAC [real_div, REAL_MUL_LZERO, COMPLEX_MUL_LZERO,
                   COMPLEX_ADD_RID, ← GSYM COMPLEX_ADD_ASSOC, COMPLEX_VEC_0]]))

  let CPRODUCT_NEG_NUM_SHIFT ← prove
   r"!m j. cproduct(1..j) (\i. --Cx(&m) + Cx(&i) - Cx(&1)) =
           if j <= m then Cx(--(&1) pow j * &(FACT m) / &(FACT(m - j)))
           else Cx(&0)"
   (← do pure (
    GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC [CPRODUCT_CLAUSES_NUMSEG, ARITH, LE_0, SUB_0, real_pow] THEN
      AP_TERM_TAC THEN MP_TAC (← SPEC (← q r"m:num") FACT_NZ) THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD,
      ALL_TAC] THEN
    ASM_REWRITE_TAC [CPRODUCT_CLAUSES_NUMSEG, ← ARITH_RULE (← q r"1 <= SUC j")] THEN
    ASM_CASES_TAC (← q r"SUC j <= m") THENL
     [ASM_SIMP_TAC [← ARITH_RULE (← q r"SUC j <= m ==> j <= m")] THEN
      SUBGOAL_THEN (← q r"m - j = SUC(m - SUC j)") SUBST1_TAC THENL
       [ASM_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [FACT, real_pow, ← GSYM REAL_OF_NUM_MUL, ← GSYM REAL_OF_NUM_SUC,
                   ← GSYM CX_NEG, ← GSYM CX_ADD, ← GSYM CX_SUB, ← GSYM CX_MUL] THEN
      AP_TERM_TAC THEN
      SUBGOAL_THEN (← q r"&m = &(m - SUC j) + &j + &1") SUBST1_TAC THENL
       [REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC,
        ALL_TAC] THEN
      MP_TAC (← SPEC (← q r"m - SUC j") FACT_NZ) THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
      MP_TAC (← SPEC (← q r"m - SUC j") REAL_POS) THEN CONV_TAC REAL_FIELD,
      ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN
      REWRITE_TAC [COMPLEX_MUL_LZERO] THEN
      SUBGOAL_THEN (← q r"j:num = m") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_SUC, CX_ADD] THEN
      CONV_TAC COMPLEX_RING]))

  let HURWITZ_ZETA_NEG_NUM ← prove
   r"!a m. &0 < a
           ==> hurwitz_zeta (Cx a) (--Cx(&m)) =
               --Cx(bernoulli (m + 1) a / &(m + 1))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"m + 1", ← q r"Cx a", ← q r"--Cx(&m)"] HURWITZ_ZETA_TERMINATING) THEN
    ASM_REWRITE_TAC [RE_CX, RE_NEG, CPRODUCT_NEG_NUM_SHIFT] THEN
    ANTS_TAC THENL
     [REWRITE_TAC [← ARITH_RULE (← q r"~(2 * (m + 1) + 1 <= m)")] THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_ADD] THEN
      MP_TAC (← SPEC (← q r"m:num") REAL_POS) THEN REAL_ARITH_TAC,
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN (← q r"~(--Cx(&m) = Cx(&1)) /\ ~(Cx a = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC [← GSYM CX_NEG, CX_INJ] THEN
      MP_TAC (← SPEC (← q r"m:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    ASM_REWRITE_TAC [hurwitz_zeta_em, VSUM_SING_NUMSEG, COMPLEX_ADD_RID,
                     COMPLEX_NEG_NEG] THEN
    MP_TAC (← ISPECL
     [← q r"\j. cproduct(1..j - 1) (\i. --Cx(&m) + Cx(&i) - Cx(&1)) *
           Cx a cpow (Cx(&m) - Cx(&(j - 1)))", ← q r"m + 1"]
     VSUM_BERNOULLI_EVEN) THEN
    REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [CPRODUCT_NEG_NUM_SHIFT] THEN
    MP_TAC (← ISPECL
     [← q r"\j. Cx(bernoulli j (&0) / &(FACT j)) *
           (if j - 1 <= m
            then Cx(-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1))))
            else Cx(&0)) *
           Cx a cpow (Cx(&m) - Cx(&(j - 1)))",
      ← q r"2", ← q r"m + 1", ← q r"2 * (m + 1) + 1"] VSUM_COMBINE_R) THEN
    ANTS_TAC THENL [ARITH_TAC, DISCH_THEN (SUBST1_TAC o SYM)] THEN
    SUBGOAL_THEN
     (← q r"vsum ((m + 1) + 1..2 * (m + 1) + 1)
       (\j. Cx(bernoulli j (&0) / &(FACT j)) *
           (if j - 1 <= m
            then Cx(-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1))))
            else Cx(&0)) *
           Cx a cpow (Cx(&m) - Cx(&(j - 1)))) = Cx(&0)")
    SUBST1_TAC THENL
     [REWRITE_TAC [← GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      REWRITE_TAC [IN_NUMSEG, COMPLEX_VEC_0] THEN X_GEN_TAC (← q r"j:num") THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC [← ARITH_RULE (← q r"(m + 1) + 1 <= j ==> ~(j - 1 <= m)")] THEN
      REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO],
      REWRITE_TAC [COMPLEX_ADD_RID]] THEN
    SUBGOAL_THEN
     (← q r"vsum (2..m + 1)
       (\j. Cx(bernoulli j (&0) / &(FACT j)) *
           (if j - 1 <= m
            then Cx(-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1))))
            else Cx(&0)) *
           Cx a cpow (Cx(&m) - Cx(&(j - 1)))) =
      Cx(sum (2..m + 1)
       (\j. bernoulli j (&0) / &(FACT j) *
            (-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1)))) *
            a pow (m - (j - 1))))")
    SUBST1_TAC THENL
     [SIMP_TAC [← GSYM VSUM_CX, FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"j:num") THEN STRIP_TAC THEN
      ASM_SIMP_TAC [← ARITH_RULE (← q r"j <= m + 1 ==> j - 1 <= m")] THEN
      REWRITE_TAC [CX_MUL] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC [← GSYM CX_SUB, REAL_OF_NUM_SUB,
                    ← ARITH_RULE (← q r"j <= m + 1 ==> j - 1 <= m")] THEN
      ASM_REWRITE_TAC [CPOW_N, CX_POW],
      ALL_TAC] THEN
    REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx(&1) - --x = x + Cx(&1)"))] THEN
    REWRITE_TAC [← GSYM CX_ADD, REAL_OF_NUM_ADD] THEN
    ASM_REWRITE_TAC [CPOW_N, ← GSYM CX_POW] THEN
    REWRITE_TAC [← GSYM CX_NEG, ← GSYM CX_SUB, ← GSYM CX_ADD, ← GSYM CX_DIV,
                 ← GSYM CX_INV, CX_INJ] THEN
    SUBGOAL_THEN
     (← q r"sum (2..m + 1)
       (\j. bernoulli j (&0) / &(FACT j) *
            (-- &1 pow (j - 1) * &(FACT m) / &(FACT(m - (j - 1)))) *
            a pow (m - (j - 1))) =
      sum (2..m + 1)
       (\j. --(&(binom(m + 1,j)) * bernoulli j (&0) * a pow ((m + 1) - j)) /
            &(m + 1))")
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"j:num") THEN STRIP_TAC THEN
      REWRITE_TAC [] THEN
      ASM_SIMP_TAC [← ARITH_RULE
       (← q r"2 <= j /\ j <= m + 1 ==> m - (j - 1) = (m + 1) - j")] THEN
      ASM_CASES_TAC (← q r"bernoulli j (&0) = &0") THENL
       [ASM_REWRITE_TAC [real_div, REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_NEG_0],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"-- &1 pow (j - 1) = -- &1") SUBST1_TAC THENL
       [REWRITE_TAC [REAL_POW_NEG, REAL_POW_ONE, EVEN_SUB, ARITH] THEN
        UNDISCH_TAC (← q r"~(bernoulli j (&0) = &0)") THEN
        REWRITE_TAC [BERNOULLI_NUMBER_EQ_0, ← GSYM NOT_EVEN] THEN
        ASM_CASES_TAC (← q r"EVEN j") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC,
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q r"(m + 1) - j", ← q r"j:num"] BINOM_FACT) THEN
      ASM_SIMP_TAC [SUB_ADD] THEN
      REWRITE_TAC [← GSYM ADD1, FACT] THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_EQ, ← GSYM REAL_OF_NUM_MUL,
                   ← GSYM REAL_OF_NUM_SUC] THEN
      MAP_EVERY (MP_TAC o C SPEC FACT_NZ) [← q r"SUC m - j", ← q r"j:num", ← q r"m:num"] THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
      MP_TAC (← SPEC (← q r"m:num") REAL_POS) THEN CONV_TAC REAL_FIELD,
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV)
     [BERNOULLI_EXPANSION] THEN
    REWRITE_TAC [← MATCH_MP SUM_CLAUSES_LEFT (← ARITH_RULE (← q r"0 <= m + 1"))] THEN
    REWRITE_TAC [← MATCH_MP SUM_CLAUSES_LEFT (← ARITH_RULE (← q r"0 + 1 <= m + 1"))] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC [binom, BINOM_1, SUB_0, ADD_SUB, ← CONJUNCT1 bernoulli] THEN
    REWRITE_TAC [← ExceptT.mk (BERNOULLI_CONV (← q r"bernoulli 1 (&0)"))] THEN
    REWRITE_TAC [real_div, SUM_RMUL, SUM_NEG] THEN
    SPEC_TAC (← q r"sum (2..m + 1)
       (\j. &(binom (m + 1,j)) * bernoulli j (&0) * a pow ((m + 1) - j))",
      ← q r"s:real") THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, REAL_POW_ADD, REAL_POW_1] THEN
    MP_TAC (← SPEC (← q r"m:num") REAL_POS) THEN CONV_TAC REAL_FIELD))

  -- The Riemann zeta function.

  let riemann_zeta ← new_definition
   r"riemann_zeta s = hurwitz_zeta (Cx(&1)) s"

  let RIEMANN_ZETA_SUMS ← prove
   r"!s. &1 < Re s
         ==> ((\n. Cx(&1) / Cx(&n) cpow s) sums riemann_zeta s) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"Cx(&1)", ← q r"s:complex"] HURWITZ_ZETA_SUMS) THEN
    ASM_REWRITE_TAC [RE_CX, REAL_LT_01, riemann_zeta] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV)
     [← ARITH_RULE (← q r"1 = 0 + 1")] THEN
    REWRITE_TAC [← GSYM SUMS_REINDEX] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN
    REWRITE_TAC [CPOW_NEG, complex_div, COMPLEX_MUL_LID] THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, CX_ADD] THEN
    REWRITE_TAC [COMPLEX_ADD_SYM]))

  let HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE ← prove
   r"(\s. riemann_zeta s - inv(s - Cx(&1))) holomorphic_on (:complex)"
   (← do pure (
    REWRITE_TAC [riemann_zeta] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE THEN
    REWRITE_TAC [RE_CX, REAL_LT_01]))

  let HOLOMORPHIC_ON_RIEMANN_ZETA ← prove
   r"!t. ~(Cx(&1) IN t) ==> riemann_zeta holomorphic_on t"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"riemann_zeta = hurwitz_zeta (Cx(&1))") SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, riemann_zeta], ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_HURWITZ_ZETA THEN
    ASM_REWRITE_TAC [RE_CX, REAL_LT_01]))

  let COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA ← prove
   r"!s. ~(s = Cx(&1)) ==> riemann_zeta complex_differentiable at s"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"riemann_zeta = hurwitz_zeta (Cx(&1))") SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, riemann_zeta], ALL_TAC] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_AT_HURWITZ_ZETA THEN
    ASM_REWRITE_TAC [RE_CX, REAL_LT_01]))

  let CONTINUOUS_AT_RIEMANN_ZETA ← prove
   r"!s. ~(s = Cx(&1)) ==> riemann_zeta continuous at s"
   (← do pure (
    SIMP_TAC [COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
              COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA]))

  let CONTINUOUS_ON_RIEMANN_ZETA ← prove
   r"!t. ~(Cx(&1) IN t) ==> riemann_zeta continuous_on t"
   (← do pure (
    SIMP_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_RIEMANN_ZETA]))

  let RIEMANN_ZETA_POLE ← prove
   r"((\s. (s - Cx(&1)) * riemann_zeta s) --> Cx(&1)) (at(Cx(&1)))"
   (← do pure (
    REWRITE_TAC [riemann_zeta] THEN MATCH_MP_TAC HURWITZ_ZETA_POLE THEN
    REWRITE_TAC [RE_CX, REAL_LT_01]))

  let RIEMANN_ZETA_0 ← prove
   r"riemann_zeta(Cx(&0)) = --(Cx(&1) / Cx(&2))"
   (← do pure (
    SIMP_TAC [riemann_zeta, HURWITZ_ZETA_0, RE_CX, REAL_LT_01] THEN
    CONV_TAC COMPLEX_RING))

  let RIEMANN_ZETA_1 ← prove
   r"riemann_zeta(Cx(&1)) = Cx euler_mascheroni"
   (← do pure (
    REWRITE_TAC [riemann_zeta] THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
    EXISTS_TAC (← q r"\n. vsum(0..n) (\i. inv(Cx(&1) + Cx(&i))) -
                    clog(Cx(&1) + Cx(&n))") THEN
    SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, HURWITZ_ZETA_1, RE_CX, REAL_LT_01] THEN
    MP_TAC (← SPEC (← q r"1") (← MATCH_MP REAL_SEQ_OFFSET EULER_MASCHERONI)) THEN
    REWRITE_TAC [REALLIM_COMPLEX, o_DEF] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
    REWRITE_TAC [CX_SUB] THEN BINOP_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV)
       [← ARITH_RULE (← q r"1 = 0 + 1")] THEN
      REWRITE_TAC [SUM_OFFSET] THEN
      SIMP_TAC [← GSYM VSUM_CX, FINITE_NUMSEG] THEN
      REWRITE_TAC [CX_INV, ← GSYM REAL_OF_NUM_ADD, CX_ADD] THEN
      REWRITE_TAC [COMPLEX_ADD_SYM],
      REWRITE_TAC [← GSYM CX_ADD, REAL_OF_NUM_ADD] THEN
      REWRITE_TAC [← ARITH_RULE (← q r"1 + n = n + 1")] THEN
      MATCH_MP_TAC CX_LOG THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC]))

  let RIEMANN_ZETA_NEG_NUM ← prove
   r"!m. riemann_zeta(--Cx(&m)) = --Cx(bernoulli (m + 1) (&1) / &(m + 1))"
   (← do pure (
    SIMP_TAC [riemann_zeta, HURWITZ_ZETA_NEG_NUM, REAL_LT_01]))

  let RIEMANN_ZETA_NEG_NUM_ALT ← prove
   r"!m. 1 <= m
         ==> riemann_zeta(--Cx(&m)) = --Cx(bernoulli (m + 1) (&0) / &(m + 1))"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [RIEMANN_ZETA_NEG_NUM, BERNOULLI_1] THEN
    ASM_SIMP_TAC [← ARITH_RULE (← q r"1 <= m ==> ~(m + 1 = 1)")]))

  let RIEMANN_ZETA_NEG_EVEN ← prove
   r"!n. 1 <= n ==> riemann_zeta(--Cx(&(2 * n))) = Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [RIEMANN_ZETA_NEG_NUM, BERNOULLI_1] THEN
    ASM_SIMP_TAC [← ARITH_RULE (← q r"1 <= n ==> ~(2 * n + 1 = 1)")] THEN
    SUBGOAL_THEN (← q r"bernoulli (2 * n + 1) (&0) = &0") SUBST1_TAC THENL
     [MATCH_MP_TAC BERNOULLI_NUMBER_ZERO THEN
      REWRITE_TAC [ODD_ADD, ODD_MULT, ARITH] THEN ASM_ARITH_TAC,
      REWRITE_TAC [real_div, REAL_MUL_LZERO, COMPLEX_NEG_0]]))

  -- Complex conjugation, and real values at real arguments.

  let CNJ_HURWITZ_ZETA_EM ← prove
   r"!p a s n. &0 < Re a
               ==> cnj(hurwitz_zeta_em p a s n) =
                   hurwitz_zeta_em p (cnj a) (cnj s) n"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!i z. cnj((a + Cx(&i)) cpow z) = (cnj a + Cx(&i)) cpow (cnj z)")
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      MP_TAC (← ISPECL [← q r"a + Cx(&i)", ← q r"z:complex"] CNJ_CPOW) THEN
      REWRITE_TAC [CNJ_ADD, CNJ_CX] THEN DISCH_THEN MATCH_MP_TAC THEN
      DISCH_THEN (K ALL_TAC) THEN REWRITE_TAC [RE_ADD, RE_CX] THEN
      MP_TAC (← SPEC (← q r"i:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"cnj(clog(a + Cx(&n))) = clog(cnj a + Cx(&n))")
    ASSUME_TAC THENL
     [MP_TAC (← ISPEC (← q r"a + Cx(&n)") CNJ_CLOG) THEN
      REWRITE_TAC [CNJ_ADD, CNJ_CX] THEN DISCH_THEN MATCH_MP_TAC THEN
      DISCH_THEN (K ALL_TAC) THEN REWRITE_TAC [RE_ADD, RE_CX] THEN
      MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    REWRITE_TAC [hurwitz_zeta_em, CNJ_SUB, CNJ_ADD, CNJ_DIV, CNJ_MUL, CNJ_CX] THEN
    SIMP_TAC [CNJ_VSUM, CNJ_CPRODUCT, FINITE_NUMSEG] THEN
    ASM_REWRITE_TAC [CNJ_SUB, CNJ_ADD, CNJ_DIV, CNJ_MUL, CNJ_CX, CNJ_NEG] THEN
    REWRITE_TAC [CNJ_EQ_CX] THEN
    REWRITE_TAC [← MESON []
     (← q r"cnj(if b then x else y) = if b then cnj x else cnj y")] THEN
    SIMP_TAC [CNJ_CPRODUCT, FINITE_NUMSEG] THEN
    ASM_REWRITE_TAC [CNJ_SUB, CNJ_ADD, CNJ_DIV, CNJ_MUL, CNJ_CX, CNJ_NEG]))

  let CNJ_HURWITZ_ZETA ← prove
   r"!a s. &0 < Re a
           ==> cnj(hurwitz_zeta a s) = hurwitz_zeta (cnj a) (cnj s)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"--Re s") REAL_ARCH_LT) THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"p:num")) THEN
    SUBGOAL_THEN (← q r"--(&2 * &p) < Re s") ASSUME_TAC THENL
     [MP_TAC (← SPEC (← q r"p:num") REAL_POS) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"cnj(hurwitz_zeta a s - inv(s - Cx(&1))) =
      hurwitz_zeta (cnj a) (cnj s) - inv(cnj s - Cx(&1))")
    MP_TAC THENL
     [ALL_TAC,
      REWRITE_TAC [CNJ_SUB, CNJ_INV, CNJ_CX] THEN
      SPEC_TAC (← q r"inv(cnj s - Cx(&1))", ← q r"i:complex") THEN
      CONV_TAC COMPLEX_RING] THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
    EXISTS_TAC (← q r"hurwitz_zeta_em p (cnj a) (cnj s)") THEN
    REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MP_TAC (← SPECL [← q r"p:num", ← q r"a:complex", ← q r"s:complex"] HURWITZ_ZETA_EM) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (MP_TAC o ONCE_REWRITE_RULE [← GSYM LIM_CNJ]) THEN
      ASM_SIMP_TAC [CNJ_HURWITZ_ZETA_EM, ETA_AX],
      MATCH_MP_TAC HURWITZ_ZETA_EM THEN ASM_REWRITE_TAC [RE_CNJ]]))

  let REAL_HURWITZ_ZETA ← prove
   r"!a s. real a /\ &0 < Re a /\ real s ==> real(hurwitz_zeta a s)"
   (← do pure (
    REWRITE_TAC [REAL_CNJ] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC [CNJ_HURWITZ_ZETA] THEN ASM_MESON_TAC []))

  let CNJ_RIEMANN_ZETA ← prove
   r"!s. cnj(riemann_zeta s) = riemann_zeta(cnj s)"
   (← do pure (
    SIMP_TAC [riemann_zeta, CNJ_HURWITZ_ZETA, RE_CX, REAL_LT_01, CNJ_CX]))

  let REAL_RIEMANN_ZETA ← prove
   r"!s. real s ==> real(riemann_zeta s)"
   (← do pure (
    SIMP_TAC [riemann_zeta, REAL_HURWITZ_ZETA, REAL_CX, RE_CX, REAL_LT_01]))

  -- @@RETURN BEGIN
  pure { HURWITZ_ZETA_TERMINATING, VSUM_BERNOULLI_EVEN, CPRODUCT_NEG_NUM_SHIFT,
         HURWITZ_ZETA_NEG_NUM, riemann_zeta, RIEMANN_ZETA_SUMS,
         HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE, HOLOMORPHIC_ON_RIEMANN_ZETA,
         COMPLEX_DIFFERENTIABLE_AT_RIEMANN_ZETA, CONTINUOUS_AT_RIEMANN_ZETA,
         CONTINUOUS_ON_RIEMANN_ZETA, RIEMANN_ZETA_POLE, RIEMANN_ZETA_0, RIEMANN_ZETA_1,
         RIEMANN_ZETA_NEG_NUM, RIEMANN_ZETA_NEG_NUM_ALT, RIEMANN_ZETA_NEG_EVEN,
         CNJ_HURWITZ_ZETA_EM, CNJ_HURWITZ_ZETA, REAL_HURWITZ_ZETA, CNJ_RIEMANN_ZETA,
         REAL_RIEMANN_ZETA }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Regrouping a series by residue classes; L-functions of periodic          -/
/- sequences.  (zeta.ml 1262-1670)                                          -/
/- ------------------------------------------------------------------------- -/

structure ZTC where
  -- @@FIELDS
  VSUM_RESIDUE_CLASSES : thm
  SERIES_RESIDUE_CLASSES : thm
  dirichlet_lfunction : thm
  DIRICHLET_LFUNCTION_HURWITZ : thm
  DIRICHLET_LFUNCTION_1 : thm
  PERIODIC_OFFSET_MULT : thm
  PERIODIC_NORM_BOUND : thm
  DIRICHLET_LFUNCTION_SUMS : thm
  HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE : thm
  HOLOMORPHIC_ON_DIRICHLET_LFUNCTION : thm
  COMPLEX_DIFFERENTIABLE_AT_DIRICHLET_LFUNCTION : thm
  CONTINUOUS_AT_DIRICHLET_LFUNCTION : thm
  CONTINUOUS_ON_DIRICHLET_LFUNCTION : thm
  HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM : thm
  DIRICHLET_LFUNCTION_FINITE_PART : thm
  DIRICHLET_LFUNCTION_POLE : thm
  DIRICHLET_LFUNCTION_TRIVIAL : thm
  DIRICHLET_LFUNCTION_NEG_NUM : thm
  CNJ_DIRICHLET_LFUNCTION : thm
  DIRICHLET_LFUNCTION_EQ : thm
  DIRICHLET_LFUNCTION_LMUL : thm
  DIRICHLET_LFUNCTION_RMUL : thm
  DIRICHLET_LFUNCTION_NEG : thm
  DIRICHLET_LFUNCTION_ADD : thm
  DIRICHLET_LFUNCTION_SUB : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZTC [HolBase] (D : ZetaDeps) (BZTA : ZTA) (BZTB : ZTB) :
    ExceptT String IO ZTC := do
  -- @@SCOPE BEGIN
  let { HOLOMORPHIC_ON_CPOW_PRIMITIVE, HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE,
        HURWITZ_ZETA_SUMS, .. } := BZTA
  let { CNJ_HURWITZ_ZETA, HURWITZ_ZETA_NEG_NUM, riemann_zeta, .. } := BZTB
  let { DIVISION, LT_ADD_RCANCEL, LT_MULT_RCANCEL, .. } := D.qsession
  let { VSUM_OFFSET, .. } := D.gm.qvectors
  let { LIM_TRANSFORM_AT, .. } := D.gm.ky.qtopology
  let { REAL_EXP_POS_LE, .. } := D.fs.ra.tsb
  let { LOG_1, .. } := D.fs.ra.tsd
  let { CX_LOG, .. } := D.fs.ra.tsm
  let { CPOW_1, CPOW_EQ_0, CPOW_MUL_REAL, CPOW_N, CPOW_NEG, CPOW_REAL_REAL, CPOW_SUB,
        HOLOMORPHIC_ON_CPOW_RIGHT, NORM_CPOW_REAL, .. } := D.fs.ra.tso
  let { SUMMABLE_ZETA, .. } := D.fs.ra.tsac
  let { CNJ_CPOW, .. } := D.fs.ra.tsag
  let { LIM_COMPLEX_MUL, .. } := D.fs.ra.ts.knb
  let { SERIES_COMPLEX_LMUL, SUMMABLE_COMPLEX_LMUL, .. } := D.fs.ra.ts.knc
  let { complex_differentiable, COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
        HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_OPEN, HOLOMORPHIC_ON_SUBSET,
        .. } := D.fs.ra.ts.kne
  let { HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_DIV, HOLOMORPHIC_ON_ID,
        HOLOMORPHIC_ON_INV, HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_VSUM,
        .. } := D.fs.ra.ts.knh
  let { SERIES_COMPARISON_COMPLEX, .. } := D.fs.ra.ts.knm
  let { VSUM_ADD_SPLIT, .. } := D.fs.ra.ts.qvectors
  let { ADD_ASSOC, .. } := D.fs.ra.ts.qsession
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { complex_div, complex_sub, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_RDISTRIB, COMPLEX_MUL_AC, COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID,
        COMPLEX_MUL_LNEG, COMPLEX_MUL_LZERO, COMPLEX_MUL_RNEG, COMPLEX_MUL_RZERO,
        COMPLEX_MUL_SYM, COMPLEX_SUB_0, COMPLEX_SUB_LDISTRIB, COMPLEX_SUB_REFL,
        COMPLEX_SUB_RZERO, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_POW_1, CX_ADD, CX_DIV, CX_INJ, CX_INV, CX_MUL, CX_NEG,
        IM_CX, RE_CX, .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_0, COMPLEX_INV_INV, COMPLEX_INV_MUL,
        .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_DIV_1, COMPLEX_NORM_DIV, COMPLEX_NORM_INV, COMPLEX_NORM_MUL,
        .. } := D.fs.ra.ts.cn.cxf
  let { CNJ_CX, CNJ_DIV, CNJ_EQ_CX, CNJ_MUL, CNJ_SUB, .. } := D.fs.ra.ts.cn.cxg
  let { CNJ_VSUM, REAL_CX, VSUM_COMPLEX_LMUL, VSUM_COMPLEX_RMUL, .. } := D.fs.ra.ts.cn.cxi
  let { summable, .. } := D.fs.ra.ts.cn.qtopology
  let { VSUM_SING_NUMSEG, .. } := D.fs.ra.ts.cn.qvectors
  let { FROM_0, FROM_INTER_NUMSEG, .. } := D.fs.ra.ts.cn.ms.qmisc
  let { LIM_AT_ID, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, new_definition, REAL_ARITH,
        REAL_ARITH_TAC, REAL_FIELD, REAL_RAT_REDUCE_CONV, .. } := D.fs.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, LE_0, .. } := D.fs.ra.ts.cn.cx.cpx
  let { LIM_VSUM, .. } := D.fs.ra.ts.cn.ms.ig.qtopology
  let { ADD1, COND_ID, EQ_IMP, ETA_AX, FINITE_NUMSEG, .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, GE, IMP_CONJ_ALT, IN_DELETE, INTER_UNIV,
        .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_NUMSEG, IN_UNIV, LE_1, MULT_CLAUSES, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_ADD, REAL_LE_DIV, REAL_LE_INV_EQ, REAL_LE_MUL, REAL_LE_RMUL, REAL_LT_01,
        REAL_LT_DIV, REAL_LT_REFL, .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_POS,
        SING_SUBSET, .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, SUBSET_UNIV, SUM_SING, SUM_SUBSET_SIMPLE,
        .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { DIST_NZ, .. } := D.fs.ra.ts.cn.cx.cvx.vec1
  let { NORM_POS_LE, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_ADD, VSUM_CLAUSES_NUMSEG, VSUM_EQ, VSUM_SUB, .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { TRIVIAL_LIMIT_SEQUENTIALLY, .. } := D.fs.ra.ts.cn.cx.cvx.met
  let { LIM_ADD, LIM_CONST, LIM_SUB, LIM_SUBSEQUENCE, LIM_UNIQUE,
        .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { OPEN_UNIV, .. } := D.fs.ra.ts.cn.cx.cvx.top5
  let { CONTINUOUS_AT, CONTINUOUS_ON_EQ_CONTINUOUS_AT,
        .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology1
  let { sums, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology2
  let { SUM_POS_LE_NUMSEG, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  let { OPEN_DELETE, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qtopology2
  -- @@SCOPE END

  -- Regrouping a series by residue classes.

  let VSUM_RESIDUE_CLASSES ← prove
   r"!f:num->real^N d n.
          vsum(1..(n + 1) * d) f =
          vsum(1..d) (\r. vsum(0..n) (\m. f(r + m * d)))"
   (← do pure (
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC [ADD_CLAUSES, MULT_CLAUSES, VSUM_SING_NUMSEG, ETA_AX],
      ALL_TAC] THEN
    REWRITE_TAC [← ARITH_RULE (← q r"(SUC n + 1) * d = (n + 1) * d + d")] THEN
    SIMP_TAC [VSUM_ADD_SPLIT, ← ARITH_RULE (← q r"1 <= n + 1")] THEN
    ASM_REWRITE_TAC [VSUM_CLAUSES_NUMSEG, LE_0] THEN
    SIMP_TAC [VSUM_ADD, FINITE_NUMSEG] THEN AP_TERM_TAC THEN
    REWRITE_TAC [← ARITH_RULE (← q r"(n + 1) * d + 1 = 1 + (n + 1) * d"),
                 ← ARITH_RULE (← q r"(n + 1) * d + d = d + (n + 1) * d")] THEN
    REWRITE_TAC [VSUM_OFFSET] THEN
    REWRITE_TAC [ADD1]))

  let SERIES_RESIDUE_CLASSES ← prove
   r"!f:num->real^N d l.
          ~(d = 0) /\ summable (from 1) f /\
          (!r. 1 <= r /\ r <= d ==> ((\m. f(r + m * d)) sums l r) (from 0))
          ==> (f sums vsum(1..d) l) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [summable]) THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"s:real^N")) THEN
    SUBGOAL_THEN (← q r"vsum(1..d) l:real^N = s") (fun th => ASM_REWRITE_TAC [th]) THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
    EXISTS_TAC (← q r"\n. vsum(1..(n + 1) * d) (f:num->real^N)") THEN
    REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [REWRITE_TAC [VSUM_RESIDUE_CLASSES] THEN MATCH_MP_TAC LIM_VSUM THEN
      REWRITE_TAC [FINITE_NUMSEG, IN_NUMSEG] THEN X_GEN_TAC (← q r"r:num") THEN
      DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN
      REWRITE_TAC [sums, FROM_0, INTER_UNIV],
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [sums]) THEN
      REWRITE_TAC [FROM_INTER_NUMSEG] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"\n. (n + 1) * d") o MATCH_MP
       (← REWRITE_RULE [IMP_CONJ_ALT] LIM_SUBSEQUENCE)) THEN
      REWRITE_TAC [o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC [LT_MULT_RCANCEL, LT_ADD_RCANCEL]]))

  -- L-functions of periodic sequences.

  let dirichlet_lfunction ← new_definition
   r"dirichlet_lfunction d (c:num->complex) s =
          vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) s) / Cx(&d) cpow s -
          (if s = Cx(&1) then vsum(1..d) c / Cx(&d) * Cx(log(&d))
           else Cx(&0))"

  let DIRICHLET_LFUNCTION_HURWITZ ← prove
   r"!d c s. ~(s = Cx(&1))
             ==> dirichlet_lfunction d c s =
                 vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) s) /
                 Cx(&d) cpow s"
   (← do pure (
    SIMP_TAC [dirichlet_lfunction, COMPLEX_SUB_RZERO]))

  let DIRICHLET_LFUNCTION_1 ← prove
   r"!d c. dirichlet_lfunction d c (Cx(&1)) =
           vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) (Cx(&1))) /
           Cx(&d) -
           vsum(1..d) c / Cx(&d) * Cx(log(&d))"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [dirichlet_lfunction, CPOW_N] THEN
    ASM_CASES_TAC (← q r"Cx(&d) = Cx(&0)") THEN ASM_REWRITE_TAC [COMPLEX_POW_1]))

  let PERIODIC_OFFSET_MULT ← prove
   r"!c:num->A d. (!n. c(n + d) = c n) ==> !m r. c(r + m * d) = c r"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES, ADD_ASSOC]))

  let PERIODIC_NORM_BOUND ← prove
   r"!c:num->real^N d.
          ~(d = 0) /\ (!n. c(n + d) = c n)
          ==> !n. 1 <= n ==> norm(c n) <= sum(1..d) (\r. norm(c r))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"(c:num->real^N) n = c(1 + (n - 1) MOD d)") SUBST1_TAC THENL
     [FIRST_ASSUM (MP_TAC o MATCH_MP PERIODIC_OFFSET_MULT) THEN
      DISCH_THEN (MP_TAC o SPECL [← q r"(n - 1) DIV d", ← q r"1 + (n - 1) MOD d"]) THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      MP_TAC (← SPECL [← q r"n - 1", ← q r"d:num"] DIVISION) THEN ASM_REWRITE_TAC [] THEN
      UNDISCH_TAC (← q r"1 <= n") THEN
      SPEC_TAC (← q r"(n - 1) DIV d * d", ← q r"q:num") THEN
      SPEC_TAC (← q r"(n - 1) MOD d", ← q r"r:num") THEN ARITH_TAC,
      ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"{1 + (n - 1) MOD d}", ← q r"1..d",
                      ← q r"\r. norm((c:num->real^N) r)"] SUM_SUBSET_SIMPLE) THEN
    REWRITE_TAC [SUM_SING, FINITE_NUMSEG, NORM_POS_LE] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [SING_SUBSET, IN_NUMSEG] THEN
    MP_TAC (← SPECL [← q r"n - 1", ← q r"d:num"] DIVISION) THEN ASM_REWRITE_TAC [] THEN
    SPEC_TAC (← q r"(n - 1) MOD d", ← q r"r:num") THEN ARITH_TAC))

  let DIRICHLET_LFUNCTION_SUMS ← prove
   r"!d c s. ~(d = 0) /\ (!n. c(n + d) = c n) /\ &1 < Re s
             ==> ((\n. c n / Cx(&n) cpow s) sums dirichlet_lfunction d c s)
                 (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(s = Cx(&1))") ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC (← q r"&1 < Re(Cx(&1))") THEN REWRITE_TAC [RE_CX, REAL_LT_REFL],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"dirichlet_lfunction d c s =
      vsum(1..d) (\r. c r / Cx(&d) cpow s * hurwitz_zeta (Cx(&r / &d)) s)")
    SUBST1_TAC THENL
     [ASM_SIMP_TAC [DIRICHLET_LFUNCTION_HURWITZ] THEN
      REWRITE_TAC [complex_div] THEN
      SIMP_TAC [← GSYM VSUM_COMPLEX_RMUL, FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC [COMPLEX_MUL_AC],
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_RESIDUE_CLASSES THEN ASM_REWRITE_TAC [] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SERIES_COMPARISON_COMPLEX THEN
      EXISTS_TAC (← q r"\n. Cx(sum(1..d) (\r. norm((c:num->complex) r))) *
                      inv(Cx(&n) cpow Cx(Re s))") THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC SUMMABLE_COMPLEX_LMUL THEN
        MATCH_MP_TAC SUMMABLE_ZETA THEN ASM_REWRITE_TAC [RE_CX],
        REWRITE_TAC [IN_FROM] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
        ASM_SIMP_TAC [CPOW_REAL_REAL, REAL_CX, RE_CX, REAL_OF_NUM_LT, LE_1] THEN
        REWRITE_TAC [← GSYM CX_INV, ← GSYM CX_MUL, REAL_CX, RE_CX] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        SIMP_TAC [REAL_LE_INV_EQ, REAL_EXP_POS_LE, SUM_POS_LE_NUMSEG,
                  NORM_POS_LE],
        EXISTS_TAC (← q r"1") THEN REWRITE_TAC [IN_FROM, GE] THEN
        X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
        REWRITE_TAC [COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, COMPLEX_NORM_INV] THEN
        ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, REAL_OF_NUM_LT, LE_1] THEN
        REWRITE_TAC [real_div, COMPLEX_NORM_CX] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC [REAL_LE_INV_EQ, REAL_EXP_POS_LE] THEN
        MATCH_MP_TAC (← REAL_ARITH (← q r"x <= y ==> x <= abs y")) THEN
        ASM_MESON_TAC [PERIODIC_NORM_BOUND]],
      X_GEN_TAC (← q r"r:num") THEN STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"Cx(&r / &d)", ← q r"s:complex"] HURWITZ_ZETA_SUMS) THEN
      ASM_SIMP_TAC [RE_CX, REAL_LT_DIV, REAL_OF_NUM_LT, LE_1] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"c(r:num) / Cx(&d) cpow s") o
        MATCH_MP SERIES_COMPLEX_LMUL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"m:num") THEN
      FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [← MATCH_MP PERIODIC_OFFSET_MULT th])) THEN
      SUBGOAL_THEN
       (← q r"Cx(&(r + m * d)) = Cx(&d) * (Cx(&r / &d) + Cx(&m))")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM CX_ADD, ← GSYM CX_MUL, CX_INJ] THEN
        REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC (← q r"~(d = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"(Cx(&d) * (Cx(&r / &d) + Cx(&m))) cpow s =
        Cx(&d) cpow s * (Cx(&r / &d) + Cx(&m)) cpow s")
      SUBST1_TAC THENL
       [MATCH_MP_TAC CPOW_MUL_REAL THEN
        REWRITE_TAC [← GSYM CX_ADD, REAL_CX, RE_CX, REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_ADD THEN
        SIMP_TAC [REAL_LE_DIV, REAL_POS],
        REWRITE_TAC [CPOW_NEG, complex_div, COMPLEX_INV_MUL,
                     COMPLEX_MUL_ASSOC]]]))

  let HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE ← prove
   r"!d c. ~(d = 0)
           ==> (\s. dirichlet_lfunction d c s -
                    vsum(1..d) c / Cx(&d) * inv(s - Cx(&1)))
               holomorphic_on (:complex)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"(\s. dirichlet_lfunction d c s -
           vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))) =
      (\s. vsum(1..d) (\r. c r * (hurwitz_zeta (Cx(&r / &d)) s -
                                 inv(s - Cx(&1)))) / Cx(&d) cpow s -
           vsum(1..d) c / Cx(&d) *
           (if s = Cx(&1) then clog(Cx(&d))
            else (Cx(&d) cpow (Cx(&1) - s) - Cx(&1)) / (Cx(&1) - s)))")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, dirichlet_lfunction] THEN
      X_GEN_TAC (← q r"s:complex") THEN REWRITE_TAC [COMPLEX_SUB_LDISTRIB] THEN
      SIMP_TAC [VSUM_SUB, FINITE_NUMSEG, VSUM_COMPLEX_RMUL, ETA_AX] THEN
      COND_CASES_TAC THENL
       [ASM_SIMP_TAC [← GSYM CX_LOG, REAL_OF_NUM_LT, LE_1] THEN
        REWRITE_TAC [COMPLEX_SUB_REFL, COMPLEX_INV_0, COMPLEX_MUL_RZERO,
                     COMPLEX_SUB_RZERO],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"Cx(&d) cpow (Cx(&1) - s) = Cx(&d) / Cx(&d) cpow s")
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC [CPOW_SUB, CPOW_N, CX_INJ, REAL_OF_NUM_EQ,
                         COMPLEX_POW_1],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"~(Cx(&d) cpow s = Cx(&0)) /\ ~(Cx(&d) = Cx(&0))")
      MP_TAC THENL
       [ASM_REWRITE_TAC [CPOW_EQ_0, CX_INJ, REAL_OF_NUM_EQ], ALL_TAC] THEN
      UNDISCH_TAC (← q r"~(s = Cx(&1))") THEN CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_VSUM THEN
        REWRITE_TAC [FINITE_NUMSEG, IN_NUMSEG] THEN X_GEN_TAC (← q r"r:num") THEN
        STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_HURWITZ_ZETA_MINUS_POLE THEN
        ASM_SIMP_TAC [RE_CX, REAL_LT_DIV, REAL_OF_NUM_LT, LE_1],
        MP_TAC (← ISPECL [← q r"Cx(&d)", ← q r"\s:complex. s", ← q r"(:complex)"]
          HOLOMORPHIC_ON_CPOW_RIGHT) THEN
        REWRITE_TAC [HOLOMORPHIC_ON_ID],
        ASM_REWRITE_TAC [CPOW_EQ_0, CX_INJ, REAL_OF_NUM_EQ]],
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_PRIMITIVE THEN
      ASM_REWRITE_TAC [CX_INJ, REAL_OF_NUM_EQ]]))

  let HOLOMORPHIC_ON_DIRICHLET_LFUNCTION ← prove
   r"!d c t. ~(d = 0) /\ ~(Cx(&1) IN t)
             ==> (dirichlet_lfunction d c) holomorphic_on t"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"dirichlet_lfunction d c =
      \s. (dirichlet_lfunction d c s -
           vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))) +
          vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, ← ExceptT.mk (COMPLEX_RING (← q r"(a - b) + b:complex = a"))],
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC (← q r"(:complex)") THEN
      ASM_SIMP_TAC [HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE, SUBSET_UNIV],
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
      SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_ID,
                HOLOMORPHIC_ON_CONST] THEN
      REWRITE_TAC [COMPLEX_SUB_0] THEN ASM_MESON_TAC []]))

  let COMPLEX_DIFFERENTIABLE_AT_DIRICHLET_LFUNCTION ← prove
   r"!d c s. ~(d = 0) /\ ~(s = Cx(&1))
             ==> (dirichlet_lfunction d c) complex_differentiable at s"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"d:num", ← q r"c:num->complex", ← q r"(:complex) DELETE Cx(&1)"]
      HOLOMORPHIC_ON_DIRICHLET_LFUNCTION) THEN
    ASM_REWRITE_TAC [IN_DELETE] THEN
    SIMP_TAC [HOLOMORPHIC_ON_OPEN, OPEN_DELETE, OPEN_UNIV,
              complex_differentiable] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [IN_DELETE, IN_UNIV]))

  let CONTINUOUS_AT_DIRICHLET_LFUNCTION ← prove
   r"!d c s. ~(d = 0) /\ ~(s = Cx(&1))
             ==> (dirichlet_lfunction d c) continuous at s"
   (← do pure (
    SIMP_TAC [COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
              COMPLEX_DIFFERENTIABLE_AT_DIRICHLET_LFUNCTION]))

  let CONTINUOUS_ON_DIRICHLET_LFUNCTION ← prove
   r"!d c t. ~(d = 0) /\ ~(Cx(&1) IN t)
             ==> (dirichlet_lfunction d c) continuous_on t"
   (← do pure (
    SIMP_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON,
              HOLOMORPHIC_ON_DIRICHLET_LFUNCTION]))

  let HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM ← prove
   r"!d c t. ~(d = 0) /\ vsum(1..d) c = Cx(&0)
             ==> (dirichlet_lfunction d c) holomorphic_on t"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC (← q r"(:complex)") THEN REWRITE_TAC [SUBSET_UNIV] THEN
    MP_TAC (← SPECL [← q r"d:num", ← q r"c:num->complex"]
      HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE) THEN
    ASM_REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO, COMPLEX_SUB_RZERO,
                     ETA_AX]))

  let DIRICHLET_LFUNCTION_FINITE_PART ← prove
   r"!d c. ~(d = 0)
           ==> ((\s. dirichlet_lfunction d c s -
                     vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))) -->
                dirichlet_lfunction d c (Cx(&1))) (at(Cx(&1)))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"d:num", ← q r"c:num->complex"]
      HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON) THEN
    SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT, OPEN_UNIV, IN_UNIV] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&1)")) THEN
    REWRITE_TAC [CONTINUOUS_AT, COMPLEX_SUB_REFL, COMPLEX_INV_0,
                 COMPLEX_MUL_RZERO, COMPLEX_SUB_RZERO]))

  let DIRICHLET_LFUNCTION_POLE ← prove
   r"!d c. ~(d = 0)
           ==> ((\s. (s - Cx(&1)) * dirichlet_lfunction d c s) -->
                vsum(1..d) c / Cx(&d)) (at(Cx(&1)))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC
     (← q r"\s. (s - Cx(&1)) *
          (dirichlet_lfunction d c s -
           vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))) +
          vsum(1..d) c / Cx(&d)") THEN
    EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [REAL_LT_01] THEN CONJ_TAC THENL
     [X_GEN_TAC (← q r"s:complex") THEN REWRITE_TAC [← GSYM DIST_NZ] THEN
      DISCH_THEN (MP_TAC o CONJUNCT1) THEN
      SPEC_TAC (← q r"vsum(1..d) c / Cx(&d)", ← q r"w:complex") THEN
      SPEC_TAC (← q r"dirichlet_lfunction d c s", ← q r"z:complex") THEN
      CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    FIRST_ASSUM (ASSUME_TAC o SPEC (← q r"c:num->complex") o
      MATCH_MP DIRICHLET_LFUNCTION_FINITE_PART) THEN
    GEN_REWRITE_TAC LAND_CONV
     [← SPEC (← q r"dirichlet_lfunction d c (Cx(&1))") (← ExceptT.mk (COMPLEX_RING
       (← q r"!x. y = (Cx(&1) - Cx(&1)) * x + y")))] THEN
    MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC [LIM_CONST] THEN
    MATCH_MP_TAC LIM_COMPLEX_MUL THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC [LIM_CONST, LIM_AT_ID]))

  let DIRICHLET_LFUNCTION_TRIVIAL ← prove
   r"dirichlet_lfunction 1 (\n. Cx(&1)) = riemann_zeta"
   (← do pure (
    REWRITE_TAC [FUN_EQ_THM, dirichlet_lfunction, riemann_zeta] THEN
    REWRITE_TAC [VSUM_SING_NUMSEG, CPOW_1, COMPLEX_DIV_1, LOG_1,
                 COMPLEX_MUL_RZERO, COND_ID, COMPLEX_SUB_RZERO] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [COMPLEX_MUL_LID]))

  let DIRICHLET_LFUNCTION_NEG_NUM ← prove
   r"!d c m. ~(d = 0)
             ==> dirichlet_lfunction d c (--Cx(&m)) =
                 --(Cx(&d) pow m / Cx(&(m + 1))) *
                 vsum(1..d) (\r. c r * Cx(bernoulli (m + 1) (&r / &d)))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(--Cx(&m) = Cx(&1))") ASSUME_TAC THENL
     [REWRITE_TAC [← GSYM CX_NEG, CX_INJ] THEN
      MP_TAC (← SPEC (← q r"m:num") REAL_POS) THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    ASM_SIMP_TAC [DIRICHLET_LFUNCTION_HURWITZ] THEN
    SUBGOAL_THEN
     (← q r"vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) (--Cx(&m))) =
      vsum(1..d) (\r. --inv(Cx(&(m + 1))) *
                      c r * Cx(bernoulli (m + 1) (&r / &d)))")
    SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN
      X_GEN_TAC (← q r"r:num") THEN STRIP_TAC THEN REWRITE_TAC [] THEN
      ASM_SIMP_TAC [HURWITZ_ZETA_NEG_NUM, REAL_LT_DIV, REAL_OF_NUM_LT, LE_1] THEN
      REWRITE_TAC [CX_DIV, complex_div, COMPLEX_MUL_LNEG, COMPLEX_MUL_RNEG,
                   COMPLEX_MUL_AC],
      ALL_TAC] THEN
    SIMP_TAC [VSUM_COMPLEX_LMUL, FINITE_NUMSEG] THEN
    ASM_REWRITE_TAC [CPOW_NEG, CPOW_N, CX_INJ, REAL_OF_NUM_EQ] THEN
    REWRITE_TAC [complex_div, COMPLEX_INV_INV, COMPLEX_MUL_LNEG,
                 COMPLEX_MUL_RNEG, COMPLEX_MUL_AC]))

  let CNJ_DIRICHLET_LFUNCTION ← prove
   r"!d c s. ~(d = 0)
             ==> cnj(dirichlet_lfunction d c s) =
                 dirichlet_lfunction d (\n. cnj(c n)) (cnj s)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    REWRITE_TAC [dirichlet_lfunction, CNJ_SUB, CNJ_DIV, CNJ_EQ_CX] THEN
    BINOP_TAC THENL
     [BINOP_TAC THENL
       [SIMP_TAC [CNJ_VSUM, FINITE_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ THEN
        REWRITE_TAC [IN_NUMSEG, CNJ_MUL] THEN X_GEN_TAC (← q r"r:num") THEN
        STRIP_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC [CNJ_HURWITZ_ZETA, RE_CX, REAL_LT_DIV, REAL_OF_NUM_LT,
                      LE_1, CNJ_CX],
        W (MP_TAC o PART_MATCH (lhand o rand) CNJ_CPOW o lhand o snd) THEN
        ASM_SIMP_TAC [RE_CX, IM_CX, REAL_OF_NUM_LT, LE_1, CNJ_CX]],
      COND_CASES_TAC THEN
      SIMP_TAC [CNJ_MUL, CNJ_DIV, CNJ_CX, CNJ_VSUM, FINITE_NUMSEG]]))

  let DIRICHLET_LFUNCTION_EQ ← prove
   r"!d c c' s. (!r. 1 <= r /\ r <= d ==> c r = c' r)
                ==> dirichlet_lfunction d c s = dirichlet_lfunction d c' s"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [dirichlet_lfunction] THEN
    SUBGOAL_THEN
     (← q r"vsum(1..d) c = vsum(1..d) c' /\
      vsum(1..d) (\r. c r * hurwitz_zeta (Cx(&r / &d)) s) =
      vsum(1..d) (\r. c' r * hurwitz_zeta (Cx(&r / &d)) s)")
     (fun th => REWRITE_TAC [th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC [IN_NUMSEG]))

  let DIRICHLET_LFUNCTION_LMUL ← prove
   r"!d a c s. dirichlet_lfunction d (\n. a * c n) s =
               a * dirichlet_lfunction d c s"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [dirichlet_lfunction] THEN
    SIMP_TAC [← GSYM COMPLEX_MUL_ASSOC, VSUM_COMPLEX_LMUL, FINITE_NUMSEG,
              ETA_AX] THEN
    COND_CASES_TAC THEN REWRITE_TAC [complex_div] THEN
    CONV_TAC COMPLEX_RING))

  let DIRICHLET_LFUNCTION_RMUL ← prove
   r"!d a c s. dirichlet_lfunction d (\n. c n * a) s =
               dirichlet_lfunction d c s * a"
   (← do pure (
    ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN
    REWRITE_TAC [DIRICHLET_LFUNCTION_LMUL]))

  let DIRICHLET_LFUNCTION_NEG ← prove
   r"!d c s. dirichlet_lfunction d (\n. --(c n)) s =
             --(dirichlet_lfunction d c s)"
   (← do pure (
    REPEAT GEN_TAC THEN
    MP_TAC (← SPECL [← q r"d:num", ← q r"--Cx(&1)", ← q r"c:num->complex", ← q r"s:complex"]
      DIRICHLET_LFUNCTION_LMUL) THEN
    REWRITE_TAC [COMPLEX_MUL_LNEG, COMPLEX_MUL_LID]))

  let DIRICHLET_LFUNCTION_ADD ← prove
   r"!d c c' s. dirichlet_lfunction d (\n. c n + c' n) s =
                dirichlet_lfunction d c s + dirichlet_lfunction d c' s"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [dirichlet_lfunction] THEN
    SIMP_TAC [COMPLEX_ADD_RDISTRIB, VSUM_ADD, FINITE_NUMSEG, ETA_AX] THEN
    COND_CASES_TAC THEN REWRITE_TAC [complex_div] THEN
    CONV_TAC COMPLEX_RING))

  let DIRICHLET_LFUNCTION_SUB ← prove
   r"!d c c' s. dirichlet_lfunction d (\n. c n - c' n) s =
                dirichlet_lfunction d c s - dirichlet_lfunction d c' s"
   (← do pure (
    REWRITE_TAC [complex_sub, DIRICHLET_LFUNCTION_ADD,
                 DIRICHLET_LFUNCTION_NEG]))

  -- @@RETURN BEGIN
  pure { VSUM_RESIDUE_CLASSES, SERIES_RESIDUE_CLASSES, dirichlet_lfunction,
         DIRICHLET_LFUNCTION_HURWITZ, DIRICHLET_LFUNCTION_1, PERIODIC_OFFSET_MULT,
         PERIODIC_NORM_BOUND, DIRICHLET_LFUNCTION_SUMS,
         HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_MINUS_POLE, HOLOMORPHIC_ON_DIRICHLET_LFUNCTION,
         COMPLEX_DIFFERENTIABLE_AT_DIRICHLET_LFUNCTION, CONTINUOUS_AT_DIRICHLET_LFUNCTION,
         CONTINUOUS_ON_DIRICHLET_LFUNCTION, HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM,
         DIRICHLET_LFUNCTION_FINITE_PART, DIRICHLET_LFUNCTION_POLE,
         DIRICHLET_LFUNCTION_TRIVIAL, DIRICHLET_LFUNCTION_NEG_NUM, CNJ_DIRICHLET_LFUNCTION,
         DIRICHLET_LFUNCTION_EQ, DIRICHLET_LFUNCTION_LMUL, DIRICHLET_LFUNCTION_RMUL,
         DIRICHLET_LFUNCTION_NEG, DIRICHLET_LFUNCTION_ADD, DIRICHLET_LFUNCTION_SUB }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Uniqueness of the continuation, the period, and Euler factors; the zeta  -/
/- function at the integers k >= 2; the functions for 0 < Re s as limits of -/
/- the partial sums minus the integral term.  (zeta.ml 1671-1984)           -/
/- ------------------------------------------------------------------------- -/

structure ZTD where
  -- @@FIELDS
  DIRICHLET_LFUNCTION_UNIQUE : thm
  VSUM_PERIODIC_MULT : thm
  DIRICHLET_LFUNCTION_PERIOD : thm
  DIRICHLET_LFUNCTION_ONE : thm
  VSUM_MULTIPLES : thm
  DIRICHLET_LFUNCTION_DELETE_MULTIPLES : thm
  DIRICHLET_LFUNCTION_EULER_FACTOR : thm
  RIEMANN_ZETA_NUM_SUMS : thm
  REAL_SUMS_RIEMANN_ZETA_NUM : thm
  RIEMANN_ZETA_NUM_GE_1 : thm
  RIEMANN_ZETA_NUM_NONZERO : thm
  HURWITZ_ZETA_LIM : thm
  RIEMANN_ZETA_LIM : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZTD [HolBase] (D : ZetaDeps) (BZTA : ZTA) (BZTB : ZTB) (BZTC : ZTC) :
    ExceptT String IO ZTD := do
  -- @@SCOPE BEGIN
  let { HURWITZ_ZETA_EM, hurwitz_zeta_em, LIM_CPOW_OFFSET, .. } := BZTA
  let { REAL_RIEMANN_ZETA, riemann_zeta, RIEMANN_ZETA_SUMS, .. } := BZTB
  let { dirichlet_lfunction, DIRICHLET_LFUNCTION_FINITE_PART, DIRICHLET_LFUNCTION_LMUL,
        DIRICHLET_LFUNCTION_SUMS, DIRICHLET_LFUNCTION_TRIVIAL,
        HOLOMORPHIC_ON_DIRICHLET_LFUNCTION, PERIODIC_OFFSET_MULT, VSUM_RESIDUE_CLASSES,
        .. } := BZTC
  let { EQ_MULT_LCANCEL, LE_MULT_LCANCEL, .. } := D.qsession
  let { ANALYTIC_CONTINUATION, .. } := D.gm.kybc
  let { VSUM_OFFSET, .. } := D.gm.qvectors
  let { REAL_INFSUM_UNIQUE, REAL_PARTIAL_SUMS_LE_INFSUM_GEN, REAL_SUMS_COMPLEX,
        REAL_SUMS_SUMMABLE, .. } := D.fs.rzc
  let { INTERIOR_LIMIT_POINT, LIM_TRANSFORM_AT, .. } := D.gm.ky.qtopology
  let { CONNECTED_OPEN_DELETE, .. } := D.gm.ky.qpaths
  let { CPOW_MUL_REAL, CPOW_N, CPOW_NEG, .. } := D.fs.ra.tso
  let { divides, .. } := D.gm.ky.mt.qsession
  let { OPEN_HALFSPACE_RE_GT, .. } := D.fs.ra.ts.kna
  let { LIM_COMPLEX_RMUL, .. } := D.fs.ra.ts.knb
  let { HOLOMORPHIC_ON_SUB, .. } := D.fs.ra.ts.knh
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { complex_div, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_SYM, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, COMPLEX_SUB_0,
        COMPLEX_SUB_RZERO, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_CMUL, COMPLEX_VEC_0, CX_ADD, CX_INJ, CX_INV, CX_MUL, CX_POW, RE_CX, RE_NEG,
        .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_MUL, .. } := D.fs.ra.ts.cn.cxe
  let { REAL, REAL_CX, .. } := D.fs.ra.ts.cn.cxi
  let { MULT_EQ_0, MULT_SYM, .. } := D.fs.ra.ts.cn.ms.qsession
  let { SERIES_UNIQUE, SUMS_EQ, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC,
        REAL_ARITH_TAC, REAL_FIELD, .. } := D.fs.ra.ts.cn.cx.cvx
  let { SUB_0, VSUM_CONST_NUMSEG, VSUM_EQ_NUMSEG, VSUM_SUB_NUMSEG,
        .. } := D.fs.ra.ts.cn.cx.cpx
  let { SEQ_OFFSET_REV, .. } := D.fs.ra.ts.cn.ms.ig.qtopology
  let { ARITH, ARITH_EQ, DIMINDEX_2, EQ_IMP, ETA_AX, EXTENSION, FINITE_NUMSEG, FINITE_SING,
        .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IMP_CONJ, IN_DELETE, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, IN_UNIV, LE_1, LE_REFL, MULT_CLAUSES,
        .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_1, REAL_LE_INV_EQ, REAL_LT_01, REAL_LT_IMP_LE,
        .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_RZERO, REAL_NEG_0, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_LT,
        REAL_OF_NUM_MUL, REAL_POS, REAL_POW_LE, REAL_POW_ONE, SING_SUBSET, SUBSET,
        .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_gt, SUM_SING, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { DIST_NZ, .. } := D.fs.ra.ts.cn.cx.cvx.vec1
  let { VECTOR_MUL_LZERO, VSUM_CLAUSES_NUMSEG, VSUM_IMAGE, VSUM_LMUL, VSUM_RESTRICT_SET,
        .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { INTERIOR_OPEN, LIM_ADD, LIM_CONST, LIM_UNIQUE, .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { OPEN_UNIV, .. } := D.fs.ra.ts.cn.cx.cvx.top5
  let { TRIVIAL_LIMIT_AT, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology2
  let { CONNECTED_UNIV, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qtopology1
  let { OPEN_DELETE, .. } := D.fs.ra.ts.cn.ms.ig.dv.dg.qtopology2
  -- @@SCOPE END

  -- Uniqueness of the continuation, the period, and Euler factors.

  let DIRICHLET_LFUNCTION_UNIQUE ← prove
   r"!d c f.
          ~(d = 0) /\ (!n. c(n + d) = c n) /\
          f holomorphic_on ((:complex) DELETE Cx(&1)) /\
          (!s. &1 < Re s ==> ((\n. c n / Cx(&n) cpow s) sums f s) (from 1))
          ==> !s. ~(s = Cx(&1)) ==> f s = dirichlet_lfunction d c s"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC [← GSYM COMPLEX_SUB_0] THEN
    SUBGOAL_THEN
     (← q r"!s. s IN (:complex) DELETE Cx(&1)
          ==> f s - dirichlet_lfunction d c s = Cx(&0)")
    MP_TAC THENL
     [ALL_TAC, REWRITE_TAC [IN_DELETE, IN_UNIV, COMPLEX_SUB_0]] THEN
    MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
    MAP_EVERY EXISTS_TAC [← q r"{s | Re s > &1}", ← q r"Cx(&2)"] THEN
    SIMP_TAC [OPEN_DELETE, OPEN_UNIV] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONNECTED_OPEN_DELETE THEN
      REWRITE_TAC [DIMINDEX_2, LE_REFL, OPEN_UNIV, CONNECTED_UNIV],
      MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_REWRITE_TAC [ETA_AX] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIRICHLET_LFUNCTION THEN
      ASM_REWRITE_TAC [IN_DELETE],
      REWRITE_TAC [SUBSET, IN_DELETE, IN_UNIV, IN_ELIM_THM] THEN
      GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
      POP_ASSUM MP_TAC THEN REWRITE_TAC [RE_CX] THEN REAL_ARITH_TAC,
      REWRITE_TAC [IN_DELETE, IN_UNIV, CX_INJ] THEN REAL_ARITH_TAC,
      MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
      SIMP_TAC [INTERIOR_OPEN, OPEN_HALFSPACE_RE_GT] THEN
      REWRITE_TAC [IN_ELIM_THM, RE_CX] THEN REAL_ARITH_TAC,
      REWRITE_TAC [IN_ELIM_THM, real_gt, COMPLEX_SUB_0] THEN
      X_GEN_TAC (← q r"s:complex") THEN DISCH_TAC THEN
      MATCH_MP_TAC SERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [← q r"\n. c n / Cx(&n) cpow s", ← q r"from 1"] THEN
      ASM_SIMP_TAC [DIRICHLET_LFUNCTION_SUMS]]))

  let VSUM_PERIODIC_MULT ← prove
   r"!c:num->real^N d m.
          (!n. c(n + d) = c n) ==> vsum(1..m * d) c = &m % vsum(1..d) c"
   (← do pure (
    REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"m = 0") THENL
     [ASM_REWRITE_TAC [MULT_CLAUSES, VSUM_CLAUSES_NUMSEG, ARITH,
                       VECTOR_MUL_LZERO],
      ALL_TAC] THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP (← ARITH_RULE
     (← q r"~(m = 0) ==> m = (m - 1) + 1"))) THEN
    REWRITE_TAC [VSUM_RESIDUE_CLASSES] THEN
    FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [← MATCH_MP PERIODIC_OFFSET_MULT th])) THEN
    REWRITE_TAC [VSUM_CONST_NUMSEG, SUB_0, VSUM_LMUL]))

  let DIRICHLET_LFUNCTION_PERIOD ← prove
   r"!d e c s.
          ~(d = 0) /\ ~(e = 0) /\
          (!n. c(n + d) = c n) /\ (!n. c(n + e) = c n)
          ==> dirichlet_lfunction d c s = dirichlet_lfunction e c s"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!z. ~(z = Cx(&1))
          ==> dirichlet_lfunction d c z = dirichlet_lfunction e c z")
    ASSUME_TAC THENL
     [MP_TAC (← ISPECL [← q r"e:num", ← q r"c:num->complex", ← q r"dirichlet_lfunction d c"]
        DIRICHLET_LFUNCTION_UNIQUE) THEN
      ASM_SIMP_TAC [DIRICHLET_LFUNCTION_SUMS] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_DIRICHLET_LFUNCTION THEN
      ASM_REWRITE_TAC [IN_DELETE],
      ALL_TAC] THEN
    ASM_CASES_TAC (← q r"s = Cx(&1)") THEN ASM_SIMP_TAC [] THEN
    SUBGOAL_THEN (← q r"vsum(1..d) c / Cx(&d) = vsum(1..e) c / Cx(&e)")
    ASSUME_TAC THENL
     [MP_TAC (← ISPECL [← q r"c:num->complex", ← q r"e:num", ← q r"d:num"]
        VSUM_PERIODIC_MULT) THEN
      MP_TAC (← ISPECL [← q r"c:num->complex", ← q r"d:num", ← q r"e:num"]
        VSUM_PERIODIC_MULT) THEN
      ASM_REWRITE_TAC [] THEN
      SUBST1_TAC (← SPECL [← q r"e:num", ← q r"d:num"] MULT_SYM) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [COMPLEX_CMUL] THEN
      SUBGOAL_THEN (← q r"~(Cx(&d) = Cx(&0)) /\ ~(Cx(&e) = Cx(&0))") MP_TAC THENL
       [ASM_REWRITE_TAC [CX_INJ, REAL_OF_NUM_EQ], CONV_TAC COMPLEX_FIELD],
      ALL_TAC] THEN
    MATCH_MP_TAC (← ISPEC (← q r"at(Cx(&1))") LIM_UNIQUE) THEN
    EXISTS_TAC
     (← q r"\s. dirichlet_lfunction e c s -
          vsum(1..e) c / Cx(&e) * inv(s - Cx(&1))") THEN
    ASM_SIMP_TAC [TRIVIAL_LIMIT_AT, DIRICHLET_LFUNCTION_FINITE_PART] THEN
    MATCH_MP_TAC LIM_TRANSFORM_AT THEN
    EXISTS_TAC
     (← q r"\s. dirichlet_lfunction d c s -
          vsum(1..d) c / Cx(&d) * inv(s - Cx(&1))") THEN
    EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [REAL_LT_01] THEN CONJ_TAC THENL
     [X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [← GSYM DIST_NZ] THEN
      STRIP_TAC THEN ASM_SIMP_TAC [],
      MATCH_MP_TAC DIRICHLET_LFUNCTION_FINITE_PART THEN ASM_REWRITE_TAC []]))

  let DIRICHLET_LFUNCTION_ONE ← prove
   r"!d. ~(d = 0) ==> dirichlet_lfunction d (\n. Cx(&1)) = riemann_zeta"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN
    X_GEN_TAC (← q r"s:complex") THEN
    REWRITE_TAC [← GSYM DIRICHLET_LFUNCTION_TRIVIAL] THEN
    MATCH_MP_TAC DIRICHLET_LFUNCTION_PERIOD THEN ASM_REWRITE_TAC [ARITH_EQ]))

  let VSUM_MULTIPLES ← prove
   r"!f:num->real^N p d.
          ~(p = 0)
          ==> vsum(1..p * d) (\n. if p divides n then f n else vec 0) =
              vsum(1..d) (\r. f(p * r))"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [← GSYM VSUM_RESTRICT_SET] THEN
    SUBGOAL_THEN
     (← q r"{n | n IN 1..p * d /\ p divides n} = IMAGE (\r. p * r) (1..d)")
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM, IN_NUMSEG, divides] THEN
      X_GEN_TAC (← q r"n:num") THEN EQ_TAC THENL
       [DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC
         (X_CHOOSE_THEN (← q r"r:num") SUBST_ALL_TAC)) THEN
        EXISTS_TAC (← q r"r:num") THEN REWRITE_TAC [] THEN CONJ_TAC THENL
         [ASM_CASES_TAC (← q r"r = 0") THENL
           [UNDISCH_TAC (← q r"1 <= p * r") THEN ASM_REWRITE_TAC [MULT_CLAUSES] THEN
            ARITH_TAC,
            ASM_ARITH_TAC],
          UNDISCH_TAC (← q r"(p:num) * r <= p * d") THEN
          ASM_REWRITE_TAC [LE_MULT_LCANCEL]],
        DISCH_THEN (X_CHOOSE_THEN (← q r"r:num") STRIP_ASSUME_TAC) THEN
        ASM_REWRITE_TAC [LE_MULT_LCANCEL] THEN CONJ_TAC THENL
         [ALL_TAC, MESON_TAC []] THEN
        REWRITE_TAC [← ARITH_RULE (← q r"1 <= n <=> ~(n = 0)"), MULT_EQ_0] THEN
        ASM_ARITH_TAC],
      MATCH_MP_TAC (← REWRITE_RULE [o_DEF] VSUM_IMAGE) THEN
      ASM_SIMP_TAC [FINITE_NUMSEG, EQ_MULT_LCANCEL]]))

  let DIRICHLET_LFUNCTION_DELETE_MULTIPLES ← (do
    let lemma ← prove
     r"!d p c s.
          ~(d = 0) /\ ~(p = 0)
          ==> vsum(1..p * d)
                (\r. (if p divides r then Cx(&0) else c r) *
                     hurwitz_zeta (Cx(&r / &(p * d))) s) /
              Cx(&(p * d)) cpow s =
              vsum(1..p * d)
                (\r. c r * hurwitz_zeta (Cx(&r / &(p * d))) s) /
              Cx(&(p * d)) cpow s -
              vsum(1..d) (\r. c(p * r) * hurwitz_zeta (Cx(&r / &d)) s) /
              Cx(&d) cpow s / Cx(&p) cpow s"
     (← do pure (
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       (← q r"Cx(&(p * d)) cpow s = Cx(&p) cpow s * Cx(&d) cpow s")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, CX_MUL] THEN
        MATCH_MP_TAC CPOW_MUL_REAL THEN
        REWRITE_TAC [REAL_CX, RE_CX, REAL_POS],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"\n. (c:num->complex) n * hurwitz_zeta (Cx(&n / &(p * d))) s",
        ← q r"p:num", ← q r"d:num"] VSUM_MULTIPLES) THEN
      ASM_REWRITE_TAC [COMPLEX_VEC_0] THEN
      SUBGOAL_THEN (← q r"!r. &(p * r) / &(p * d) = &r / &d")
       (fun th => REWRITE_TAC [th])
      THENL
       [GEN_TAC THEN REWRITE_TAC [← GSYM REAL_OF_NUM_MUL] THEN
        SUBGOAL_THEN (← q r"~(&p = &0) /\ ~(&d = &0)") MP_TAC THENL
         [ASM_REWRITE_TAC [REAL_OF_NUM_EQ], CONV_TAC REAL_FIELD],
        ALL_TAC] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC (← prove
       r"!a b c p d. a = b - c ==> a / (p * d) = b / (p * d) - c / d / p"
       (REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC [complex_div, COMPLEX_INV_MUL] THEN
        CONV_TAC COMPLEX_RING)) THEN
      REWRITE_TAC [← GSYM VSUM_SUB_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"r:num") THEN DISCH_TAC THEN
      REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
      CONV_TAC COMPLEX_RING))
    prove
     r"!d p c s.
          ~(d = 0) /\ ~(p = 0) /\
          (~(s = Cx(&1)) \/ vsum(1..d) (\n. c(p * n)) = Cx(&0))
          ==> dirichlet_lfunction (p * d)
                (\n. if p divides n then Cx(&0) else c n) s =
              dirichlet_lfunction (p * d) c s -
              dirichlet_lfunction d (\n. c(p * n)) s / Cx(&p) cpow s"
     (← do pure (
      REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      REWRITE_TAC [dirichlet_lfunction] THEN ASM_SIMP_TAC [lemma] THEN
      SUBGOAL_THEN
       (← q r"vsum(1..p * d) (\n. if p divides n then Cx(&0) else c n) =
        vsum(1..p * d) c - vsum(1..d) (\n. c(p * n))")
      SUBST1_TAC THENL
       [MP_TAC (← ISPECL [← q r"c:num->complex", ← q r"p:num", ← q r"d:num"] VSUM_MULTIPLES) THEN
        ASM_REWRITE_TAC [COMPLEX_VEC_0] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
        REWRITE_TAC [← GSYM VSUM_SUB_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
        X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN CONV_TAC COMPLEX_RING,
        ALL_TAC] THEN
      ASM_CASES_TAC (← q r"s = Cx(&1)") THEN ASM_REWRITE_TAC [COMPLEX_SUB_RZERO] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO, COMPLEX_SUB_RZERO] THEN
      CONV_TAC COMPLEX_RING)))

  let DIRICHLET_LFUNCTION_EULER_FACTOR ← prove
   r"!d p c s.
          ~(d = 0) /\ ~(p = 0) /\ (!n. c(n + d) = c n) /\
          (!n. c(p * n) = c p * c n) /\ ~(s = Cx(&1))
          ==> dirichlet_lfunction (p * d)
                (\n. if p divides n then Cx(&0) else c n) s =
              (Cx(&1) - c p / Cx(&p) cpow s) * dirichlet_lfunction d c s"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC [DIRICHLET_LFUNCTION_DELETE_MULTIPLES,
                  DIRICHLET_LFUNCTION_LMUL] THEN
    SUBGOAL_THEN
     (← q r"dirichlet_lfunction (p * d) c s = dirichlet_lfunction d c s")
    SUBST1_TAC THENL
     [MATCH_MP_TAC DIRICHLET_LFUNCTION_PERIOD THEN
      ASM_REWRITE_TAC [MULT_EQ_0] THEN
      ASM_MESON_TAC [PERIODIC_OFFSET_MULT],
      REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING]))

  -- The zeta function at the integers k >= 2: it is the sum of the inverse
  -- k-th powers, a real number that is at least 1.

  let RIEMANN_ZETA_NUM_SUMS ← prove
   r"!k. 2 <= k
         ==> ((\n. inv(Cx(&n) pow k)) sums riemann_zeta(Cx(&k))) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"Cx(&k)") RIEMANN_ZETA_SUMS) THEN
    REWRITE_TAC [RE_CX, REAL_OF_NUM_LT] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
    REWRITE_TAC [IN_FROM] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    ASM_SIMP_TAC [CPOW_N, CX_INJ, REAL_OF_NUM_EQ, LE_1] THEN
    REWRITE_TAC [complex_div, COMPLEX_MUL_LID]))

  let REAL_SUMS_RIEMANN_ZETA_NUM ← prove
   r"!k. 2 <= k
         ==> ((\n. inv(&n pow k)) real_sums Re(riemann_zeta(Cx(&k))))
             (from 1)"
   (← do pure (
    GEN_TAC THEN DISCH_THEN (MP_TAC o MATCH_MP RIEMANN_ZETA_NUM_SUMS) THEN
    MP_TAC (← SPEC (← q r"Cx(&k)") REAL_RIEMANN_ZETA) THEN
    REWRITE_TAC [REAL_CX] THEN GEN_REWRITE_TAC LAND_CONV [REAL] THEN
    DISCH_THEN (fun th => tactic_of do pure (
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [← SYM th])) THEN
    REWRITE_TAC [REAL_SUMS_COMPLEX, o_DEF, CX_INV, CX_POW]))

  let RIEMANN_ZETA_NUM_GE_1 ← prove
   r"!k. 2 <= k ==> &1 <= Re(riemann_zeta(Cx(&k)))"
   (← do pure (
    GEN_TAC THEN
    DISCH_THEN (ASSUME_TAC o MATCH_MP REAL_SUMS_RIEMANN_ZETA_NUM) THEN
    MP_TAC (← ISPECL [← q r"\n. inv(&n pow k)", ← q r"from 1", ← q r"{1}"]
      REAL_PARTIAL_SUMS_LE_INFSUM_GEN) THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP REAL_INFSUM_UNIQUE) THEN
    REWRITE_TAC [FINITE_SING, SING_SUBSET, IN_FROM, LE_REFL, SUM_SING,
                 REAL_POW_ONE, REAL_INV_1] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC [REAL_LE_INV_EQ, REAL_POW_LE, REAL_POS] THEN
    ASM_MESON_TAC [REAL_SUMS_SUMMABLE]))

  let RIEMANN_ZETA_NUM_NONZERO ← prove
   r"!k. 2 <= k ==> ~(riemann_zeta(Cx(&k)) = Cx(&0))"
   (← do pure (
    GEN_TAC THEN DISCH_THEN (MP_TAC o MATCH_MP RIEMANN_ZETA_NUM_GE_1) THEN
    MATCH_MP_TAC (← TAUT (← q r"(q ==> ~p) ==> p ==> ~q")) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [RE_CX] THEN REAL_ARITH_TAC))

  -- The functions for 0 < Re s as limits of the partial sums minus the
  -- integral term (the approximants of order 0).

  let HURWITZ_ZETA_LIM ← prove
   r"!a s. &0 < Re a /\ &0 < Re s /\ ~(s = Cx(&1))
           ==> ((\n. vsum(0..n) (\i. (a + Cx(&i)) cpow (--s)) -
                     (a + Cx(&n)) cpow (Cx(&1) - s) / (Cx(&1) - s))
                --> hurwitz_zeta a s) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"0", ← q r"a:complex", ← q r"s:complex"] HURWITZ_ZETA_EM) THEN
    ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_NEG_0] THEN DISCH_TAC THEN
    MP_TAC (← SPECL [← q r"a:complex", ← q r"--s"] LIM_CPOW_OFFSET) THEN
    ASM_SIMP_TAC [REAL_LT_IMP_LE, RE_NEG] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, DISCH_TAC] THEN
    SUBGOAL_THEN
     (← q r"((\n. hurwitz_zeta_em 0 a s n +
            (a + Cx(&n)) cpow (--s) / Cx(&2) + inv(s - Cx(&1)))
       --> (hurwitz_zeta a s - inv(s - Cx(&1))) +
           Cx(&0) / Cx(&2) + inv(s - Cx(&1))) sequentially")
    MP_TAC THENL
     [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN
      MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC [LIM_CONST] THEN
      REWRITE_TAC [complex_div] THEN MATCH_MP_TAC LIM_COMPLEX_RMUL THEN
      ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
      ASM_REWRITE_TAC [hurwitz_zeta_em, VSUM_CLAUSES_NUMSEG, ARITH,
                       COMPLEX_VEC_0] THEN
      UNDISCH_TAC (← q r"~(s = Cx(&1))") THEN CONV_TAC COMPLEX_FIELD,
      CONV_TAC COMPLEX_RING]))

  let RIEMANN_ZETA_LIM ← prove
   r"!s. &0 < Re s /\ ~(s = Cx(&1))
         ==> ((\n. vsum(1..n) (\m. Cx(&1) / Cx(&m) cpow s) -
                   Cx(&n) cpow (Cx(&1) - s) / (Cx(&1) - s))
              --> riemann_zeta s) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SEQ_OFFSET_REV THEN EXISTS_TAC (← q r"1") THEN
    MP_TAC (← SPECL [← q r"Cx(&1)", ← q r"s:complex"] HURWITZ_ZETA_LIM) THEN
    ASM_REWRITE_TAC [RE_CX, REAL_LT_01, riemann_zeta] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o LAND_CONV o LAND_CONV)
     [← ARITH_RULE (← q r"1 = 0 + 1")] THEN
    REWRITE_TAC [VSUM_OFFSET, ← GSYM REAL_OF_NUM_ADD, CX_ADD] THEN
    REWRITE_TAC [CPOW_NEG, complex_div, COMPLEX_MUL_LID] THEN
    REWRITE_TAC [COMPLEX_ADD_SYM]))

  -- @@RETURN BEGIN
  pure { DIRICHLET_LFUNCTION_UNIQUE, VSUM_PERIODIC_MULT, DIRICHLET_LFUNCTION_PERIOD,
         DIRICHLET_LFUNCTION_ONE, VSUM_MULTIPLES, DIRICHLET_LFUNCTION_DELETE_MULTIPLES,
         DIRICHLET_LFUNCTION_EULER_FACTOR, RIEMANN_ZETA_NUM_SUMS,
         REAL_SUMS_RIEMANN_ZETA_NUM, RIEMANN_ZETA_NUM_GE_1, RIEMANN_ZETA_NUM_NONZERO,
         HURWITZ_ZETA_LIM, RIEMANN_ZETA_LIM }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Dirichlet series: absolute convergence from a bound on the coefficients; -/
/- the product of two Dirichlet series; the divisor power sums; the series  -/
/- of the Moebius function.  (zeta.ml 1985-2299)                            -/
/- ------------------------------------------------------------------------- -/

structure ZTE where
  -- @@FIELDS
  REAL_SUMMABLE_DIRICHLET_SERIES_BOUND : thm
  DIRICHLET_SERIES_MUL : thm
  DIRICHLET_SERIES_DIVISOR_SUM : thm
  DIRICHLET_SERIES_MOBIUS : thm
  RIEMANN_ZETA_NONZERO_RE_GT_1 : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZTE [HolBase] (D : ZetaDeps) (BZTB : ZTB) :
    ExceptT String IO ZTE := do
  -- @@SCOPE BEGIN
  let { RIEMANN_ZETA_SUMS, .. } := BZTB
  let { FAMILY_SUM_FINITE, FAMILY_SUM_UNIQUE, FAMILY_SUMS_EQ, FAMILY_SUMS_FAMILY_SUM,
        FAMILY_SUMS_SUMMABLE, .. } := D.fsa
  let { FAMILY_SUMS_COMPLEX_MUL, FAMILY_SUMS_PARTITION, .. } := D.fse
  let { FAMILY_SUM_INFSUM, FAMILY_SUMMABLE_SERIES, FAMILY_SUMS_SERIES, .. } := D.fsf
  let { EQ_MULT_LCANCEL, LE_MULT_LCANCEL, LE_MULT_RCANCEL, .. } := D.qsession
  let { DIVISORSUM_MOBIUS, REAL_ABS_MOBIUS, REAL_OF_NUM_DIVISOR_SUM,
        .. } := D.qmultiplicative
  let { REAL_SUMMABLE, .. } := D.fs.rzc
  let { REAL_SUMMABLE_EQ, REAL_SUMMABLE_LMUL, .. } := D.fs.rzd
  let { REAL_SUMMABLE_COMPARISON, REAL_SUMMABLE_ZETA, .. } := D.fs.rze
  let { SERIES_LIFT_ABSCONV_IMP_CONV, .. } := D.fs.qtopology
  let { CPOW_0, CPOW_1, CPOW_MUL_REAL, CPOW_N, CPOW_SUB, .. } := D.fs.ra.tso
  let { NORM_CPOW, RPOW_POS_LE, RPOW_POW, RPOW_SUB, .. } := D.fs.ra.tsab
  let { DIV_MULT, .. } := D.fs.ra.qsession
  let { divides, .. } := D.gm.ky.mt.qsession
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { complex_div, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_MUL_AC, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, COMPLEX_MUL_RID,
        COMPLEX_MUL_RZERO, COMPLEX_MUL_SYM, .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_VEC_0, CX_INJ, CX_MUL, CX_POW, RE_CX, RE_SUB,
        .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_0, COMPLEX_INV_INV, COMPLEX_INV_MUL,
        .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_DIV_1, COMPLEX_NORM_DIV, COMPLEX_NORM_POW, .. } := D.fs.ra.ts.cn.cxf
  let { REAL_CX, VSUM_COMPLEX_RMUL, VSUM_CX, .. } := D.fs.ra.ts.cn.cxi
  let { INFSUM_UNIQUE, SERIES_VSUM, SUMS_INFSUM, .. } := D.fs.ra.ts.cn.qtopology
  let { MULT_EQ_0, .. } := D.fs.ra.ts.cn.ms.qsession
  let { SERIES_UNIQUE, SUMS_EQ, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        REAL_ARITH, REAL_ARITH_TAC, .. } := D.fs.ra.ts.cn.cx.cvx
  let { FINITE_CROSS, IN_CROSS, .. } := D.fs.ra.ts.cn.ms.ig.qsession
  let { AND_FORALL_THM, DE_MORGAN_THM, ETA_AX, EXISTS_PAIR_THM, EXTENSION, FINITE_IMAGE,
        FINITE_NUMSEG, FINITE_SING, FINITE_SUBSET, .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FORALL_PAIR_THM, GE, IMP_CONJ, IMP_CONJ_ALT, .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, IN_SING, LE_1, LE_REFL, LEFT_IMP_EXISTS_THM,
        MONO_AND, PAIR_EQ, REAL_ABS_NUM, REAL_ADD_LID, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_DIV, REAL_LE_INV_EQ, REAL_LE_REFL, REAL_LE_RMUL, REAL_LT_IMP_LE,
        .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_MUL_LID, REAL_OF_NUM_EQ, REAL_OF_NUM_LT, REAL_OF_NUM_MUL,
        REAL_POS, SING_SUBSET, SUBSET, .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, o_THM, real_div, real_pow, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { REAL_ABS_NORM, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_EQ, VSUM_IMAGE, VSUM_SING, .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  -- @@SCOPE END

  -- A Dirichlet series whose coefficients are O(n^j) converges absolutely for
  -- Re s > j + 1.

  let REAL_SUMMABLE_DIRICHLET_SERIES_BOUND ← prove
   r"!(a:num->complex) C j s.
          (!n. 1 <= n ==> norm(a n) <= C * &n rpow j) /\ j + &1 < Re s
          ==> real_summable (from 1) (\n. norm(a n / Cx(&n) cpow s))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC (← q r"\n. abs C * inv(&n rpow (Re s - j))") THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_ZETA THEN
      ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    EXISTS_TAC (← q r"1") THEN REWRITE_TAC [GE, IN_FROM] THEN X_GEN_TAC (← q r"n:num") THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 < &n") ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_OF_NUM_LT, LE_1], ALL_TAC] THEN
    REWRITE_TAC [REAL_ABS_NORM, COMPLEX_NORM_DIV] THEN
    ASM_SIMP_TAC [NORM_CPOW, REAL_CX, RE_CX, COMPLEX_NORM_CX, REAL_ABS_NUM,
                  RPOW_SUB, REAL_INV_DIV] THEN
    REWRITE_TAC [real_div, REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC [REAL_LE_INV_EQ, RPOW_POS_LE, REAL_LT_IMP_LE] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num")) THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"c * x <= d * x ==> y <= c * x ==> y <= d * x")) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC [RPOW_POS_LE, REAL_LT_IMP_LE] THEN REAL_ARITH_TAC))

  -- The product of two absolutely convergent Dirichlet series is the series
  -- of the Dirichlet convolution of the coefficients (the unordered sum over
  -- the pairs (d,e) is grouped by the product d e); the series of the divisor
  -- power sums is zeta(s) zeta(s - j).

  let DIRICHLET_SERIES_MUL ← (do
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
     r"!(a:num->complex) b s.
          real_summable (from 1) (\n. norm(a n / Cx(&n) cpow s)) /\
          real_summable (from 1) (\n. norm(b n / Cx(&n) cpow s))
          ==> real_summable (from 1)
                (\n. norm(vsum {d | d divides n} (\d. a d * b(n DIV d)) /
                          Cx(&n) cpow s)) /\
              ((\n. vsum {d | d divides n} (\d. a d * b(n DIV d)) /
                    Cx(&n) cpow s) sums
               infsum (from 1) (\n. a n / Cx(&n) cpow s) *
               infsum (from 1) (\n. b n / Cx(&n) cpow s)) (from 1)"
     (← do pure (
      REPEAT GEN_TAC THEN REWRITE_TAC [REAL_SUMMABLE, o_DEF] THEN
      REWRITE_TAC [← GSYM FAMILY_SUMMABLE_SERIES] THEN STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"from 1", ← q r"from 1",
        ← q r"\n. (a:num->complex) n / Cx(&n) cpow s",
        ← q r"\n. (b:num->complex) n / Cx(&n) cpow s",
        ← q r"infsum (from 1) (\n. (a:num->complex) n / Cx(&n) cpow s)",
        ← q r"infsum (from 1) (\n. (b:num->complex) n / Cx(&n) cpow s)"]
       FAMILY_SUMS_COMPLEX_MUL) THEN
      ASM_SIMP_TAC [← GSYM FAMILY_SUM_INFSUM, FAMILY_SUMS_FAMILY_SUM] THEN
      DISCH_THEN (MP_TAC o SPEC
       (← q r"\x:num#num. ((a:num->complex)(FST x) / Cx(&(FST x)) cpow s) *
                    ((b:num->complex)(SND x) / Cx(&(SND x)) cpow s)") o
       MATCH_MP (← REWRITE_RULE [IMP_CONJ_ALT] FAMILY_SUMS_EQ)) THEN
      REWRITE_TAC [FORALL_PAIR_THM] THEN DISCH_TAC THEN
      MP_TAC (← ISPECL
       [← q r"\x:num#num. FST x * SND x", ← q r"from 1 CROSS from 1", ← q r"from 1",
        ← q r"\x:num#num. ((a:num->complex)(FST x) / Cx(&(FST x)) cpow s) *
                     ((b:num->complex)(SND x) / Cx(&(SND x)) cpow s)"]
       FAMILY_SUMS_PARTITION) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_MESON_TAC [FAMILY_SUMS_SUMMABLE], ALL_TAC] THEN
        REWRITE_TAC [FORALL_PAIR_THM, IN_CROSS, IN_FROM] THEN
        REWRITE_TAC [← ARITH_RULE (← q r"1 <= n <=> ~(n = 0)"), MULT_EQ_0] THEN
        CONV_TAC TAUT,
        ALL_TAC] THEN
      FIRST_ASSUM (SUBST1_TAC o MATCH_MP FAMILY_SUM_UNIQUE) THEN
      DISCH_THEN (MP_TAC o SPEC
       (← q r"\n. vsum {d | d divides n} (\d. (a:num->complex) d * b(n DIV d)) /
            Cx(&n) cpow s") o
       MATCH_MP (← REWRITE_RULE [IMP_CONJ_ALT] FAMILY_SUMS_EQ)) THEN
      ANTS_TAC THENL
       [X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"n:num") lemma) THEN
        ASM_SIMP_TAC [LE_1, FAMILY_SUM_FINITE] THEN STRIP_TAC THEN
        FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        REWRITE_TAC [complex_div] THEN
        ASM_SIMP_TAC [← GSYM VSUM_COMPLEX_RMUL, FINITE_IMAGE] THEN
        W (MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o rand o snd) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC VSUM_EQ THEN
        REWRITE_TAC [FORALL_PAIR_THM, IN_ELIM_THM, o_THM, IN_CROSS, IN_FROM] THEN
        MAP_EVERY X_GEN_TAC [← q r"d:num", ← q r"e:num"] THEN STRIP_TAC THEN
        FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        ASM_SIMP_TAC [DIV_MULT, LE_1] THEN
        REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, CX_MUL] THEN
        SIMP_TAC [CPOW_MUL_REAL, REAL_CX, RE_CX, REAL_POS] THEN
        REWRITE_TAC [COMPLEX_INV_MUL, COMPLEX_MUL_AC],
        ALL_TAC] THEN
      DISCH_TAC THEN CONJ_TAC THENL
       [ASM_SMT_TAC [FAMILY_SUMS_SUMMABLE],
        ASM_SIMP_TAC [FAMILY_SUMS_SERIES]])))

  let DIRICHLET_SERIES_DIVISOR_SUM ← prove
   r"!j s. &j + &1 < Re s
           ==> real_summable (from 1)
                 (\n. norm(Cx(&(divisor_sum j n)) / Cx(&n) cpow s)) /\
               ((\n. Cx(&(divisor_sum j n)) / Cx(&n) cpow s) sums
                riemann_zeta s * riemann_zeta(s - Cx(&j))) (from 1)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC (← ISPECL [← q r"\n. Cx(&n) pow j", ← q r"\n:num. Cx(&1)", ← q r"s:complex"]
      DIRICHLET_SERIES_MUL) THEN
    REWRITE_TAC [COMPLEX_MUL_RID] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THENL
       [MAP_EVERY EXISTS_TAC [← q r"&1", ← q r"&j:real"],
        MAP_EVERY EXISTS_TAC [← q r"&1", ← q r"&0"]] THEN
      REWRITE_TAC [COMPLEX_NORM_POW, COMPLEX_NORM_CX, REAL_ABS_NUM, RPOW_POW,
                   REAL_MUL_LID, REAL_LE_REFL, real_pow] THEN
      MP_TAC (← SPEC (← q r"j:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"infsum (from 1) (\n. Cx(&n) pow j / Cx(&n) cpow s) =
      riemann_zeta(s - Cx(&j)) /\
      infsum (from 1) (\n. Cx(&1) / Cx(&n) cpow s) = riemann_zeta s")
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THENL
       [MP_TAC (← SPEC (← q r"s - Cx(&j)") RIEMANN_ZETA_SUMS) THEN
        REWRITE_TAC [RE_SUB, RE_CX] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
        ASM_SIMP_TAC [CPOW_SUB, CPOW_N, CX_INJ, REAL_OF_NUM_EQ, LE_1] THEN
        REWRITE_TAC [complex_div, COMPLEX_INV_MUL, COMPLEX_INV_INV,
                     COMPLEX_MUL_LID] THEN
        REWRITE_TAC [COMPLEX_MUL_AC],
        MATCH_MP_TAC RIEMANN_ZETA_SUMS THEN
        MP_TAC (← SPEC (← q r"j:num") REAL_POS) THEN ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!n. n IN from 1
          ==> vsum {d | d divides n} (\d. Cx(&d) pow j) / Cx(&n) cpow s =
              Cx(&(divisor_sum j n)) / Cx(&n) cpow s")
    ASSUME_TAC THENL
     [REWRITE_TAC [IN_FROM] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC [REAL_OF_NUM_DIVISOR_SUM, LE_1, ← GSYM VSUM_CX, CX_POW],
      ALL_TAC] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RATOR_CONV o RAND_CONV)
     [COMPLEX_MUL_SYM] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] REAL_SUMMABLE_EQ) THEN
      ASM_SIMP_TAC [],
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN ASM_SIMP_TAC []]))

  -- The series of the Moebius function is 1 / zeta(s) for Re s > 1 (its
  -- product with the series of zeta is the series of the sums of mobius over
  -- the divisors of n, which are 0 except for n = 1); so zeta has no zero
  -- there.

  let (DIRICHLET_SERIES_MOBIUS, RIEMANN_ZETA_NONZERO_RE_GT_1) ←
    CONJ_PAIR (← prove
     r"(!s. &1 < Re s
          ==> real_summable (from 1)
                (\n. norm(Cx(mobius n) / Cx(&n) cpow s)) /\
              ((\n. Cx(mobius n) / Cx(&n) cpow s) sums inv(riemann_zeta s))
              (from 1)) /\
     (!s. &1 < Re s ==> ~(riemann_zeta s = Cx(&0)))"
     (← do pure (
      REWRITE_TAC [AND_FORALL_THM, ← TAUT
       (← q r"(p ==> q) /\ (p ==> r) <=> p ==> q /\ r")] THEN
      GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       (← q r"real_summable (from 1) (\n. norm(Cx(mobius n) / Cx(&n) cpow s)) /\
        real_summable (from 1) (\n. norm(Cx(&1) / Cx(&n) cpow s))")
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_DIRICHLET_SERIES_BOUND THEN
        MAP_EVERY EXISTS_TAC [← q r"&1", ← q r"&0"] THEN
        ASM_REWRITE_TAC [RPOW_POW, real_pow, REAL_MUL_LID, REAL_ADD_LID,
                         COMPLEX_NORM_CX, REAL_ABS_NUM, REAL_ABS_MOBIUS,
                         REAL_LE_REFL],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"infsum (from 1) (\n. Cx(mobius n) / Cx(&n) cpow s) * riemann_zeta s =
        Cx(&1)")
      ASSUME_TAC THENL
       [MP_TAC (← ISPECL [← q r"\n. Cx(mobius n)", ← q r"\n:num. Cx(&1)", ← q r"s:complex"]
          DIRICHLET_SERIES_MUL) THEN
        ASM_REWRITE_TAC [COMPLEX_MUL_RID] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN
        SUBGOAL_THEN
         (← q r"infsum (from 1) (\n. Cx(&1) / Cx(&n) cpow s) = riemann_zeta s")
        SUBST1_TAC THENL
         [MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC [RIEMANN_ZETA_SUMS],
          ALL_TAC] THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] SERIES_UNIQUE) THEN
        MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC (← q r"{1}") THEN
        REWRITE_TAC [FINITE_SING, SING_SUBSET, IN_FROM, LE_REFL, IN_SING,
                     VSUM_SING, VSUM_CX, COMPLEX_VEC_0] THEN
        CONJ_TAC THENL
         [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"n = 0") THENL
           [ASM_REWRITE_TAC [CPOW_0, complex_div, COMPLEX_INV_0,
                             COMPLEX_MUL_RZERO],
            ASM_SIMP_TAC [← REWRITE_RULE [ETA_AX] DIVISORSUM_MOBIUS, LE_1,
                          complex_div, COMPLEX_MUL_LZERO]],
          SIMP_TAC [← REWRITE_RULE [ETA_AX] DIVISORSUM_MOBIUS, LE_REFL, CPOW_1,
                    COMPLEX_DIV_1]],
        ALL_TAC] THEN
      ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         (← q r"inv(riemann_zeta s) =
          infsum (from 1) (\n. Cx(mobius n) / Cx(&n) cpow s)")
        SUBST1_TAC THENL
         [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD, ALL_TAC] THEN
        REWRITE_TAC [SUMS_INFSUM] THEN
        UNDISCH_TAC
         (← q r"real_summable (from 1) (\n. norm(Cx(mobius n) / Cx(&n) cpow s))") THEN
        REWRITE_TAC [REAL_SUMMABLE, o_DEF, SERIES_LIFT_ABSCONV_IMP_CONV],
        POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING])))

  -- @@RETURN BEGIN
  pure { REAL_SUMMABLE_DIRICHLET_SERIES_BOUND, DIRICHLET_SERIES_MUL,
         DIRICHLET_SERIES_DIVISOR_SUM, DIRICHLET_SERIES_MOBIUS, RIEMANN_ZETA_NONZERO_RE_GT_1 }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Euler products; the generating function of a Hecke-type recursion;      -/
/- absolute convergence; dilation; Euler products for sequences with a      -/
/- recursion of Hecke type.  (zeta.ml 2300-2796)                            -/
/- ------------------------------------------------------------------------- -/

structure ZTF where
  -- @@FIELDS
  SUMMABLE_PRIME_POWERS : thm
  EULER_PRODUCT_FINITE : thm
  EULER_PRODUCT_MULTIPLICATIVE : thm
  SERIES_HECKE_RECURRENCE : thm
  REAL_SUMMABLE_DIRICHLET_SERIES_MONO : thm
  SUMMABLE_DIRICHLET_SERIES_ABSCONV : thm
  DIRICHLET_SERIES_ABSCONV_IMP_BOUND : thm
  DIRICHLET_SERIES_DILATION : thm
  SERIES_HECKE_RECURRENCE_PRIME_POWERS : thm
  SUMS_HECKE_RECURRENCE_PRIME_POWERS : thm
  EULER_PRODUCT_HECKE_RECURRENCE : thm
  EULER_PRODUCT_HECKE_RECURRENCE_COPRIME : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZTF [HolBase] (D : ZetaDeps) :
    ExceptT String IO ZTF := do
  -- @@SCOPE BEGIN
  let { FAMILY_SUM_EQ, FAMILY_SUM_UNIQUE, family_sums, FAMILY_SUMS_FAMILY_SUM,
        FAMILY_SUMS_SING, .. } := D.fsa
  let { FAMILY_SUMS_COMPLEX_LMUL, FAMILY_SUMS_DIST_LE, .. } := D.fsb
  let { FAMILY_SUMMABLE_SUBSET, .. } := D.fsc
  let { FAMILY_SUM_REINDEX, FAMILY_SUMMABLE_REINDEX, .. } := D.fsd
  let { FAMILY_SUMS_PARTITION, .. } := D.fse
  let { FAMILY_SUM_INFSUM, FAMILY_SUMMABLE_SERIES, FAMILY_SUMS_SERIES, .. } := D.fsf
  let { DIVIDES_LE, DIVIDES_ONE, EQ_EXP, EQ_MULT_LCANCEL, .. } := D.qsession
  let { COPRIME_1, COPRIME_LEXP, COPRIME_LMUL, DIVIDES_LMUL, DIVIDES_PRIME_PRIME,
        INDEX_DECOMPOSITION_PRIME, INDEX_UNIQUE, PRIME_0, PRIME_1, PRIME_COPRIME_EQ,
        PRIME_DIVEXP, PRIME_DIVPROD, PRIME_FACTOR, PRIME_IMP_NZ, .. } := D.qprime
  let { SERIES_DILATION, .. } := D.qtopology
  let { REAL_SUMMABLE, REAL_SUMMABLE_IMP_BOUNDED, .. } := D.fs.rzc
  let { REAL_SUMMABLE_COMPARISON, .. } := D.fs.rze
  let { SERIES_LIFT_ABSCONV_IMP_CONV, .. } := D.fs.qtopology
  let { REAL_EXP_MONO_LE, REAL_EXP_POS_LT, .. } := D.fs.ra.tsb
  let { LOG_POS, .. } := D.fs.ra.tsd
  let { CPOW_1, CPOW_ADD, CPOW_MUL_REAL, CPOW_NUM_EXP, NORM_CPOW_REAL, .. } := D.fs.ra.tso
  let { rpow, .. } := D.fs.ra.tsab
  let { real_bounded, .. } := D.fs.ra.qmetric
  let { DIV_MULT, num_FINITE, .. } := D.fs.ra.qsession
  let { divides, .. } := D.gm.ky.mt.qsession
  let { LIM_COMPLEX_LMUL, LIM_NULL_COMPLEX_LMUL, .. } := D.fs.ra.ts.knb
  let { SERIES_COMPLEX_LMUL, SERIES_COMPLEX_RMUL, .. } := D.fs.ra.ts.knc
  let { SERIES_TERMS_TOZERO, .. } := D.fs.ra.ts.qtopology
  let { IN_FROM, .. } := D.fs.ra.ts.qmisc
  let { complex_div, .. } := D.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_LDISTRIB, COMPLEX_ADD_RID, COMPLEX_MUL_2, COMPLEX_MUL_AC,
        COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO, COMPLEX_MUL_SYM, COMPLEX_SUB_RZERO,
        .. } := D.fs.ra.ts.cn.cxb
  let { COMPLEX_POW_2, COMPLEX_POW_ADD, COMPLEX_VEC_0, CX_MUL, RE_CX,
        .. } := D.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_1, COMPLEX_INV_MUL, COMPLEX_POW_INV,
        .. } := D.fs.ra.ts.cn.cxe
  let { COMPLEX_DIV_1, COMPLEX_NORM_0, COMPLEX_NORM_DIV, .. } := D.fs.ra.ts.cn.cxf
  let { REAL_CX, .. } := D.fs.ra.ts.cn.cxi
  let { CPRODUCT_CLAUSES, CPRODUCT_EQ, CPRODUCT_SUPERSET, .. } := D.fs.ra.ts.cn.cxk
  let { INFSUM_UNIQUE, SERIES_RESTRICT, SUMS_INFSUM, .. } := D.fs.ra.ts.cn.qtopology
  let { FROM_0, FROM_INTER_NUMSEG, .. } := D.fs.ra.ts.cn.ms.qmisc
  let { ADD_EQ_0, EXP_EQ_0, MULT_EQ_0, .. } := D.fs.ra.ts.cn.ms.qsession
  let { SERIES_UNIQUE, SUMS_EQ, .. } := D.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, MESON_TAC, NUM_REDUCE_CONV,
        REAL_ARITH, SET_TAC, .. } := D.fs.ra.ts.cn.cx.cvx
  let { LE_0, .. } := D.fs.ra.ts.cn.cx.cpx
  let { EXP_1, FINITE_NUMSEG_LE, .. } := D.fs.ra.ts.cn.ms.ig.qsession
  let { ADD1, ARITH, ARITH_EQ, COND_ID, EQ_IMP, EQ_TRANS, EXP, EXTENSION,
        FINITE_INDUCT_STRONG, FINITE_SUBSET, .. } := D.fs.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, FORALL_IN_INSERT, FUN_EQ_THM, GE, IMP_CONJ, IMP_IMP,
        .. } := D.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_SING, IN_UNIV, LE_1, MONO_EXISTS,
        MULT_CLAUSES, NOT_IN_EMPTY, .. } := D.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_INV2, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LT_IMP_LE, .. } := D.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_POS, RIGHT_FORALL_IMP_THM,
        SUBSET, SUBSET_TRANS, .. } := D.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, .. } := D.fs.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.fs.ra.ts.cn.cx.cvx.misc
  let { NORM_POS_LE, REAL_ABS_NORM, .. } := D.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_CLAUSES_NUMSEG, .. } := D.fs.ra.ts.cn.cx.cvx.vec4
  let { TRIVIAL_LIMIT_SEQUENTIALLY, .. } := D.fs.ra.ts.cn.cx.cvx.met
  let { LIM_ADD, LIM_CONST, LIM_SEQUENTIALLY, LIM_SUB, LIM_UNIQUE,
        .. } := D.fs.ra.ts.cn.cx.cvx.top4
  let { SEQ_OFFSET, .. } := D.fs.ra.ts.cn.cx.cvx.top5
  let { sums, .. } := D.fs.ra.ts.cn.ms.ig.dv.qtopology2
  -- @@SCOPE END

  -- Euler products. For a multiplicative function u with absolutely
  -- convergent sum, the product over a finite set P of primes of the sums of
  -- u(p^r) over r is the unordered sum of u over the numbers all of whose
  -- prime factors are in P (in the proof these numbers are grouped by the
  -- exponent of one prime), and the products over the primes p <= n tend to
  -- the sum of u.

  let SUMMABLE_PRIME_POWERS ← prove
   r"!u:num->real^N p.
          real_summable (from 1) (\n. norm(u n)) /\ prime p
          ==> summable (from 0) (\r. u(p EXP r))"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [REAL_SUMMABLE, o_DEF] THEN
    REWRITE_TAC [← GSYM FAMILY_SUMMABLE_SERIES] THEN STRIP_TAC THEN
    MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
    REWRITE_TAC [← GSYM FAMILY_SUMMABLE_SERIES] THEN
    MP_TAC (← ISPECL [← q r"\r. p EXP r", ← q r"from 0", ← q r"u:num->real^N"]
      FAMILY_SUMMABLE_REINDEX) THEN
    REWRITE_TAC [o_DEF] THEN ANTS_TAC THENL
     [REWRITE_TAC [EQ_EXP] THEN ASM_MESON_TAC [PRIME_0, PRIME_1],
      DISCH_THEN (SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC (← q r"from 1") THEN
    ASM_REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_FROM] THEN
    ASM_SIMP_TAC [LE_1, EXP_EQ_0, PRIME_IMP_NZ]))

  let EULER_PRODUCT_FINITE ← (do
    let lemma ← prove
     r"!P q r. prime q /\ ~(q IN P)
               ==> {n | (~(n = 0) /\
                         !p. prime p /\ p divides n ==> p IN q INSERT P) /\
                        index q n = r} =
                   IMAGE (\m. q EXP r * m)
                         {m | ~(m = 0) /\
                              !p. prime p /\ p divides m ==> p IN P}"
     (← do pure (
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"~(q = 0)") ASSUME_TAC THENL
       [ASM_MESON_TAC [PRIME_0], ALL_TAC] THEN
      REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_IMAGE, IN_INSERT] THEN
      X_GEN_TAC (← q r"n:num") THEN EQ_TAC THENL
       [STRIP_TAC THEN
        MP_TAC (← SPECL [← q r"n:num", ← q r"q:num"] INDEX_DECOMPOSITION_PRIME) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"m:num")
         (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)) THEN
        EXISTS_TAC (← q r"m:num") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
         [DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC (← q r"~(n = 0)") THEN ASM_REWRITE_TAC [MULT_CLAUSES],
          X_GEN_TAC (← q r"p:num") THEN STRIP_TAC THEN
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"p:num") o check (HolCore.Basics.is_forall o concl)) THEN
          ASM_SIMP_TAC [DIVIDES_LMUL] THEN
          DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC ACCEPT_TAC) THEN
          ASM_MESON_TAC [PRIME_COPRIME_EQ]],
        DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN (← q r"~(q divides m:num)") ASSUME_TAC THENL
         [ASM_MESON_TAC [], ALL_TAC] THEN
        ASM_REWRITE_TAC [MULT_EQ_0, EXP_EQ_0] THEN CONJ_TAC THENL
         [X_GEN_TAC (← q r"p:num") THEN STRIP_TAC THEN
          MP_TAC (← SPECL [← q r"p:num", ← q r"q EXP r", ← q r"m:num"] PRIME_DIVPROD) THEN
          ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_SIMP_TAC [] THEN
          DISJ1_TAC THEN ASM_MESON_TAC [PRIME_DIVEXP, DIVIDES_PRIME_PRIME],
          MATCH_MP_TAC INDEX_UNIQUE THEN EXISTS_TAC (← q r"m:num") THEN
          ASM_REWRITE_TAC []]]))
    prove
     r"!u:num->complex P.
          (!m n. coprime(m,n) ==> u(m * n) = u m * u n) /\ u 1 = Cx(&1) /\
          real_summable (from 1) (\n. norm(u n)) /\
          FINITE P /\ (!p. p IN P ==> prime p)
          ==> (u family_sums
               cproduct P (\p. infsum (from 0) (\r. u(p EXP r))))
              {n | ~(n = 0) /\ !p. prime p /\ p divides n ==> p IN P}"
     (← do pure (
      GEN_TAC THEN
      REWRITE_TAC [← TAUT (← q r"a /\ b /\ c /\ d /\ e ==> f <=>
                        a /\ b /\ c ==> d ==> e ==> f"),
                   RIGHT_FORALL_IMP_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN (← q r"family_summable (from 1) (u:num->complex)") ASSUME_TAC THENL
       [REWRITE_TAC [FAMILY_SUMMABLE_SERIES] THEN POP_ASSUM MP_TAC THEN
        REWRITE_TAC [REAL_SUMMABLE, o_DEF],
        ALL_TAC] THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [REWRITE_TAC [NOT_IN_EMPTY, CPRODUCT_CLAUSES] THEN
        SUBGOAL_THEN
         (← q r"{n | ~(n = 0) /\ !p. ~(prime p /\ p divides n)} = {1}")
        SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_SING] THEN
          X_GEN_TAC (← q r"n:num") THEN EQ_TAC THENL
           [MESON_TAC [PRIME_FACTOR],
            DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [ARITH_EQ, DIVIDES_ONE] THEN
            MESON_TAC [PRIME_1]],
          FIRST_X_ASSUM (SUBST1_TAC o SYM o check (is_eq o concl)) THEN
          REWRITE_TAC [FAMILY_SUMS_SING]],
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [← q r"q:num", ← q r"P:num->bool"] THEN
      REWRITE_TAC [FORALL_IN_INSERT] THEN
      DISCH_THEN (CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
      DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC [] THEN
      ASM_SIMP_TAC [CPRODUCT_CLAUSES] THEN
      ABBREV_TAC
       (← q r"B = {n | ~(n = 0) /\ !p. prime p /\ p divides n ==> p IN P}") THEN
      ABBREV_TAC
       (← q r"B' = {n | ~(n = 0) /\
                  !p. prime p /\ p divides n ==> p IN q INSERT P}") THEN
      ABBREV_TAC
       (← q r"G = cproduct P (\p. infsum (from 0) (\r. (u:num->complex)(p EXP r)))") THEN
      DISCH_TAC THEN
      SUBGOAL_THEN (← q r"family_summable B' (u:num->complex)") ASSUME_TAC THENL
       [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC (← q r"from 1") THEN
        ASM_REWRITE_TAC [] THEN EXPAND_TAC "B'" THEN
        SIMP_TAC [SUBSET, IN_ELIM_THM, IN_FROM, LE_1],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!r. family_sum {n | n IN B' /\ index q n = r} u =
            (u:num->complex)(q EXP r) * G")
      ASSUME_TAC THENL
       [X_GEN_TAC (← q r"r:num") THEN
        MP_TAC (← SPECL [← q r"P:num->bool", ← q r"q:num", ← q r"r:num"] lemma) THEN
        ASM_REWRITE_TAC [] THEN EXPAND_TAC "B'" THEN REWRITE_TAC [IN_ELIM_THM] THEN
        DISCH_THEN SUBST1_TAC THEN
        W (MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_REINDEX o lhand o snd) THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC [EQ_MULT_LCANCEL, EXP_EQ_0, PRIME_IMP_NZ],
          DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC [o_DEF] THEN
        TRANS_TAC EQ_TRANS
         (← q r"family_sum B (\m. (u:num->complex)(q EXP r) * u m)") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC FAMILY_SUM_EQ THEN EXPAND_TAC "B" THEN
          REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"m:num") THEN STRIP_TAC THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [COPRIME_LEXP] THEN
          DISJ1_TAC THEN ASM_SIMP_TAC [PRIME_COPRIME_EQ] THEN ASM_SMT_TAC [],
          MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
          MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN ASM_REWRITE_TAC []],
        ALL_TAC] THEN
      MP_TAC (← ISPECL [← q r"index q", ← q r"B':num->bool", ← q r"(:num)", ← q r"u:num->complex"]
        FAMILY_SUMS_PARTITION) THEN
      ASM_REWRITE_TAC [IN_UNIV] THEN
      DISCH_THEN (MP_TAC o MATCH_MP FAMILY_SUMS_SERIES) THEN
      REWRITE_TAC [← GSYM FROM_0] THEN DISCH_TAC THEN
      SUBGOAL_THEN
       (← q r"((\r. (u:num->complex)(q EXP r)) sums
         infsum (from 0) (\r. u(q EXP r))) (from 0)")
      ASSUME_TAC THENL
       [REWRITE_TAC [SUMS_INFSUM] THEN MATCH_MP_TAC SUMMABLE_PRIME_POWERS THEN
        ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      FIRST_ASSUM (MP_TAC o SPEC (← q r"G:complex") o MATCH_MP SERIES_COMPLEX_RMUL) THEN
      UNDISCH_TAC
       (← q r"((\r. (u:num->complex)(q EXP r) * G) sums family_sum B' u) (from 0)") THEN
      REWRITE_TAC [IMP_IMP] THEN DISCH_THEN (MP_TAC o MATCH_MP SERIES_UNIQUE) THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])))

  let EULER_PRODUCT_MULTIPLICATIVE ← prove
   r"!u:num->complex.
          (!m n. coprime(m,n) ==> u(m * n) = u m * u n) /\ u 1 = Cx(&1) /\
          real_summable (from 1) (\n. norm(u n))
          ==> ((\n. cproduct {p | prime p /\ p <= n}
                             (\p. infsum (from 0) (\r. u(p EXP r))))
               --> infsum (from 1) u) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"family_summable (from 1) (u:num->complex)") ASSUME_TAC THENL
     [REWRITE_TAC [FAMILY_SUMMABLE_SERIES] THEN POP_ASSUM MP_TAC THEN
      REWRITE_TAC [REAL_SUMMABLE, o_DEF],
      ALL_TAC] THEN
    FIRST_ASSUM (SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_INFSUM) THEN
    FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [← GSYM FAMILY_SUMS_FAMILY_SUM]) THEN
    ABBREV_TAC (← q r"l = family_sum (from 1) (u:num->complex)") THEN
    REWRITE_TAC [family_sums] THEN DISCH_TAC THEN
    REWRITE_TAC [LIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:num->bool") STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM (X_CHOOSE_TAC (← q r"N:num") o GEN_REWRITE_RULE I [num_FINITE]) THEN
    EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"&0 < e /\ x <= e / &2 ==> x < e")) THEN
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC (← HolLight.INST_TYPE [(← qty "num", ← qty "A")] FAMILY_SUMS_DIST_LE) THEN
    MAP_EVERY EXISTS_TAC
     [← q r"{m | ~(m = 0) /\
            !p. prime p /\ p divides m ==> p IN {p | prime p /\ p <= n}}",
      ← q r"u:num->complex", ← q r"t:num->bool"] THEN
    ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EULER_PRODUCT_FINITE THEN
      ASM_REWRITE_TAC [IN_ELIM_THM] THEN SIMP_TAC [] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{p:num | p <= n}") THEN
      REWRITE_TAC [FINITE_NUMSEG_LE] THEN SET_TAC [],
      REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"m:num") THEN
      DISCH_TAC THEN
      SUBGOAL_THEN (← q r"1 <= m /\ m <= N") STRIP_ASSUME_TAC THENL
       [ASM_SMT_TAC [SUBSET, IN_FROM], ALL_TAC] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
      X_GEN_TAC (← q r"p:num") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      FIRST_ASSUM (MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC,
      X_GEN_TAC (← q r"v:num->bool") THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC [] THEN
      FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
        SUBSET_TRANS)) THEN
      SIMP_TAC [SUBSET, IN_ELIM_THM, IN_FROM, LE_1]]))

  -- The generating function of a sequence with b(0) = 1, b(1) = c and
  -- b(r + 1) = c b(r) - d b(r - 1): its sum is 1 / (1 - c x + d x^2).

  let SERIES_HECKE_RECURRENCE ← prove
   r"!b c d x g.
          b 0 = Cx(&1) /\ b 1 = c /\
          (!r. 1 <= r ==> b(r + 1) = c * b r - d * b(r - 1)) /\
          ((\r. b r * x pow r) sums g) (from 0)
          ==> (Cx(&1) - c * x + d * x pow 2) * g = Cx(&1)"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "S")))) THEN
    SUBGOAL_THEN
     (← q r"!n. (Cx(&1) - c * x + d * x pow 2) * vsum(0..n) (\r. b r * x pow r) =
          Cx(&1) - b(n + 1) * x pow (n + 1) + d * b n * x pow (n + 2)")
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC [VSUM_CLAUSES_NUMSEG, LE_0] THENL
       [ASM_REWRITE_TAC [ARITH] THEN CONV_TAC COMPLEX_RING, ALL_TAC] THEN
      ASM_REWRITE_TAC [COMPLEX_ADD_LDISTRIB] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"SUC n") o check (HolCore.Basics.is_forall o concl)) THEN
      REWRITE_TAC [← ARITH_RULE (← q r"1 <= SUC n"), ADD1, ← ARITH_RULE (← q r"(n + 1) - 1 = n"),
                   ← ARITH_RULE (← q r"(n + 1) + 1 = n + 2"),
                   ← ARITH_RULE (← q r"(n + 1) + 2 = n + 3")] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [← ARITH_RULE (← q r"n + 2 = (n + 1) + 1 /\ n + 3 = (n + 1) + 2"),
                   COMPLEX_POW_ADD] THEN
      CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
    EXISTS_TAC
     (← q r"\n. (Cx(&1) - c * x + d * x pow 2) * vsum(0..n) (\r. b r * x pow r)") THEN
    REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_COMPLEX_LMUL THEN
      USE_THEN "S" (MP_TAC o REWRITE_RULE [sums, FROM_INTER_NUMSEG]) THEN
      REWRITE_TAC [],
      ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN
    SUBGOAL_THEN (← q r"((\n. (b:num->complex) n * x pow n) --> Cx(&0)) sequentially")
    ASSUME_TAC THENL
     [REWRITE_TAC [← GSYM COMPLEX_VEC_0] THEN MATCH_MP_TAC SERIES_TERMS_TOZERO THEN
      MAP_EVERY EXISTS_TAC [← q r"g:complex", ← q r"0"] THEN USE_THEN "S" ACCEPT_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"((\n. Cx(&1) - b(n + 1) * x pow (n + 1) + d * b n * x pow (n + 2)) -->
       Cx(&1) - Cx(&0) + Cx(&0)) sequentially")
    MP_TAC THENL
     [MATCH_MP_TAC LIM_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC [LIM_CONST] THEN
        MP_TAC (← ISPECL [← q r"\n. (b:num->complex) n * x pow n", ← q r"Cx(&0)", ← q r"1"]
          SEQ_OFFSET) THEN
        ASM_REWRITE_TAC [],
        SUBGOAL_THEN
         (← q r"(\n. d * (b:num->complex) n * x pow (n + 2)) =
          (\n. (d * x pow 2) * (b n * x pow n))")
        SUBST1_TAC THENL
         [REWRITE_TAC [FUN_EQ_THM, COMPLEX_POW_ADD] THEN CONV_TAC COMPLEX_RING,
          MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN ASM_REWRITE_TAC []]],
      REWRITE_TAC [COMPLEX_SUB_RZERO, COMPLEX_ADD_RID]]))

  -- Absolute convergence: if the Dirichlet series of a converges absolutely
  -- at s, it does so at every w with Re s <= Re w, and the terms a(m) are
  -- O(m^(Re s)).

  let REAL_SUMMABLE_DIRICHLET_SERIES_MONO ← prove
   r"!a:num->complex s w.
          real_summable (from 1) (\m. norm(a m / Cx(&m) cpow s)) /\
          Re s <= Re w
          ==> real_summable (from 1) (\m. norm(a m / Cx(&m) cpow w))"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC (← q r"\m. norm((a:num->complex) m / Cx(&m) cpow s)") THEN
    ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"1") THEN
    REWRITE_TAC [GE, IN_FROM] THEN X_GEN_TAC (← q r"m:num") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 < &m /\ &1 <= &m") STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE, LE_1], ALL_TAC] THEN
    REWRITE_TAC [REAL_ABS_NORM, COMPLEX_NORM_DIV] THEN
    ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX] THEN
    REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC [NORM_POS_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    REWRITE_TAC [REAL_EXP_POS_LT, REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [LOG_POS]))

  let SUMMABLE_DIRICHLET_SERIES_ABSCONV ← prove
   r"!a:num->complex s w.
          real_summable (from 1) (\m. norm(a m / Cx(&m) cpow s)) /\
          Re s <= Re w
          ==> summable (from 1) (\m. a m / Cx(&m) cpow w)"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (MP_TAC o MATCH_MP REAL_SUMMABLE_DIRICHLET_SERIES_MONO) THEN
    REWRITE_TAC [REAL_SUMMABLE, o_DEF] THEN
    REWRITE_TAC [SERIES_LIFT_ABSCONV_IMP_CONV]))

  let DIRICHLET_SERIES_ABSCONV_IMP_BOUND ← prove
   r"!a:num->complex c.
          real_summable (from 1) (\m. norm(a m / Cx(&m) cpow Cx c))
          ==> ?B. !m. 1 <= m ==> norm(a m) <= B * &m rpow c"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (MP_TAC o MATCH_MP REAL_SUMMABLE_IMP_BOUNDED) THEN
    REWRITE_TAC [real_bounded, FORALL_IN_IMAGE, IN_FROM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"B:real") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"m:num")) THEN ASM_REWRITE_TAC [] THEN
    SUBGOAL_THEN (← q r"&0 < &m") ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_OF_NUM_LT, LE_1], ALL_TAC] THEN
    REWRITE_TAC [REAL_ABS_NORM, COMPLEX_NORM_DIV] THEN
    ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, rpow, REAL_LE_LDIV_EQ,
                  REAL_EXP_POS_LT]))

  -- If a(m) is replaced by a(m / d) for the multiples m of d and by 0 for the
  -- other m, the sum of the Dirichlet series is divided by d^s.

  let DIRICHLET_SERIES_DILATION ← prove
   r"!a:num->complex l d s.
          ~(d = 0) /\ ((\m. a m / Cx(&m) cpow s) sums l) (from 1)
          ==> ((\m. (if d divides m then a(m DIV d) else Cx(&0)) /
                    Cx(&m) cpow s) sums
               l / Cx(&d) cpow s) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"l / Cx(&d) cpow s = inv(Cx(&d) cpow s) * l") SUBST1_TAC THENL
     [REWRITE_TAC [complex_div] THEN MATCH_ACCEPT_TAC COMPLEX_MUL_SYM,
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [← GSYM SERIES_RESTRICT] THEN REWRITE_TAC [← GSYM FROM_0] THEN
    MP_TAC (← ISPECL
     [← q r"\j. if j IN from 1
           then inv(Cx(&d) cpow s) * (a:num->complex) j / Cx(&j) cpow s
           else vec 0",
      ← q r"inv(Cx(&d) cpow s) * l:complex", ← q r"d:num"] SERIES_DILATION) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← EQ_IMP_RULE th).2)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC [FROM_0, SERIES_RESTRICT] THEN
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC (← q r"m:num") THEN DISCH_THEN (K ALL_TAC) THEN REWRITE_TAC [IN_FROM] THEN
    ASM_CASES_TAC (← q r"(d:num) divides m") THEN ASM_REWRITE_TAC [] THENL
     [ALL_TAC,
      REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO, COMPLEX_VEC_0, COND_ID]] THEN
    FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"q:num") SUBST1_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_SIMP_TAC [DIV_MULT] THEN ASM_CASES_TAC (← q r"q = 0") THENL
     [ASM_REWRITE_TAC [MULT_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV,
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"1 <= q /\ 1 <= d * q") (fun th => REWRITE_TAC [th]) THENL
     [ASM_SIMP_TAC [LE_1, MULT_EQ_0], ALL_TAC] THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, CX_MUL] THEN
    SIMP_TAC [CPOW_MUL_REAL, REAL_CX, RE_CX, REAL_POS] THEN
    REWRITE_TAC [complex_div, COMPLEX_INV_MUL, COMPLEX_MUL_AC]))

  -- Euler products for sequences with a recursion of Hecke type (as in
  -- SERIES_HECKE_RECURRENCE).

  let SERIES_HECKE_RECURRENCE_PRIME_POWERS ← prove
   r"!w c s p g.
          c 1 = Cx(&1) /\
          (!r. c(p EXP (r + 2)) = c p * c(p EXP (r + 1)) - w p * c(p EXP r)) /\
          ((\r. c(p EXP r) / Cx(&(p EXP r)) cpow s) sums g) (from 0)
          ==> (Cx(&1) - c p / Cx(&p) cpow s +
               w p / Cx(&p) cpow (Cx(&2) * s)) * g = Cx(&1)"
   (← do pure (
    REPEAT GEN_TAC THEN
    REWRITE_TAC [CPOW_NUM_EXP, complex_div, ← GSYM COMPLEX_POW_INV,
                 COMPLEX_MUL_2, CPOW_ADD, COMPLEX_INV_MUL] THEN
    REWRITE_TAC [← GSYM COMPLEX_POW_2] THEN STRIP_TAC THEN
    MATCH_MP_TAC SERIES_HECKE_RECURRENCE THEN
    EXISTS_TAC (← q r"\r. (c:num->complex)(p EXP r)") THEN
    ASM_REWRITE_TAC [EXP, EXP_1] THEN
    X_GEN_TAC (← q r"r:num") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"r - 1")) THEN
    ASM_SIMP_TAC [← ARITH_RULE
     (← q r"1 <= r ==> (r - 1) + 2 = r + 1 /\ (r - 1) + 1 = r")]))

  let SUMS_HECKE_RECURRENCE_PRIME_POWERS ← prove
   r"!w c s p.
          prime p /\ c 1 = Cx(&1) /\
          (!r. c(p EXP (r + 2)) = c p * c(p EXP (r + 1)) - w p * c(p EXP r)) /\
          real_summable (from 1) (\n. norm(c n / Cx(&n) cpow s))
          ==> ((\r. c(p EXP r) / Cx(&(p EXP r)) cpow s) sums
               inv(Cx(&1) - c p / Cx(&p) cpow s +
                   w p / Cx(&p) cpow (Cx(&2) * s))) (from 0) /\
              ~(Cx(&1) - c p / Cx(&p) cpow s +
                w p / Cx(&p) cpow (Cx(&2) * s) = Cx(&0))"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\n. (c:num->complex) n / Cx(&n) cpow s", ← q r"p:num"]
      SUMMABLE_PRIME_POWERS) THEN
    ASM_REWRITE_TAC [] THEN REWRITE_TAC [← GSYM SUMS_INFSUM] THEN
    SPEC_TAC (← q r"infsum (from 0) (\r. c(p EXP r) / Cx(&(p EXP r)) cpow s)",
              ← q r"g:complex") THEN
    GEN_TAC THEN DISCH_TAC THEN
    MP_TAC (← SPECL
     [← q r"w:num->complex", ← q r"c:num->complex", ← q r"s:complex", ← q r"p:num", ← q r"g:complex"]
     SERIES_HECKE_RECURRENCE_PRIME_POWERS) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP (← ExceptT.mk (COMPLEX_FIELD
     (← q r"y * g = Cx(&1) ==> inv y = g /\ ~(y = Cx(&0))")))) THEN
    ASM_REWRITE_TAC []))

  let EULER_PRODUCT_HECKE_RECURRENCE ← prove
   r"!w c s.
          c 1 = Cx(&1) /\
          (!a b. coprime(a,b) ==> c(a * b) = c a * c b) /\
          (!p r. prime p
                 ==> c(p EXP (r + 2)) =
                     c p * c(p EXP (r + 1)) - w p * c(p EXP r)) /\
          real_summable (from 1) (\n. norm(c n / Cx(&n) cpow s))
          ==> ((\n. cproduct {p | prime p /\ p <= n}
                      (\p. inv(Cx(&1) - c p / Cx(&p) cpow s +
                               w p / Cx(&p) cpow (Cx(&2) * s))))
               --> infsum (from 1) (\n. c n / Cx(&n) cpow s)) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPEC (← q r"\n. (c:num->complex) n / Cx(&n) cpow s")
      EULER_PRODUCT_MULTIPLICATIVE) THEN
    ASM_REWRITE_TAC [CPOW_1, COMPLEX_DIV_1] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC [] THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, CX_MUL] THEN
      SIMP_TAC [CPOW_MUL_REAL, REAL_CX, RE_CX, REAL_POS] THEN
      REWRITE_TAC [complex_div, COMPLEX_INV_MUL, COMPLEX_MUL_AC],
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ABS_TAC THEN MATCH_MP_TAC CPRODUCT_EQ THEN X_GEN_TAC (← q r"p:num") THEN
    REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN
    MP_TAC (← SPECL [← q r"w:num->complex", ← q r"c:num->complex", ← q r"s:complex", ← q r"p:num"]
      SUMS_HECKE_RECURRENCE_PRIME_POWERS) THEN
    ASM_SIMP_TAC []))

  let EULER_PRODUCT_HECKE_RECURRENCE_COPRIME ← prove
   r"!w q c s.
          c 1 = Cx(&1) /\
          (!a b. coprime(a,b) /\ coprime(a,q) ==> c(a * b) = c a * c b) /\
          (!p r. prime p /\ coprime(p,q)
                 ==> c(p EXP (r + 2)) =
                     c p * c(p EXP (r + 1)) - w p * c(p EXP r)) /\
          real_summable (from 1) (\n. norm(c n / Cx(&n) cpow s))
          ==> ((\n. cproduct {p | prime p /\ p <= n /\ coprime(p,q)}
                      (\p. inv(Cx(&1) - c p / Cx(&p) cpow s +
                               w p / Cx(&p) cpow (Cx(&2) * s))))
               --> infsum (from 1)
                     (\n. if coprime(n,q) then c n / Cx(&n) cpow s
                          else Cx(&0))) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL
     [← q r"\p. if coprime(p,q) then (w:num->complex) p else Cx(&0)",
      ← q r"\n. if coprime(n,q) then (c:num->complex) n else Cx(&0)",
      ← q r"s:complex"] EULER_PRODUCT_HECKE_RECURRENCE) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC [COPRIME_1] THEN REPEAT CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [← q r"a:num", ← q r"b:num"] THEN DISCH_TAC THEN
        REWRITE_TAC [COPRIME_LMUL] THEN
        ASM_CASES_TAC (← q r"coprime(a:num,q)") THEN
        ASM_REWRITE_TAC [COMPLEX_MUL_LZERO] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC [COMPLEX_MUL_RZERO],
        MAP_EVERY X_GEN_TAC [← q r"p:num", ← q r"r:num"] THEN DISCH_TAC THEN
        REWRITE_TAC [COPRIME_LEXP, ADD_EQ_0, ARITH_EQ] THEN
        COND_CASES_TAC THEN
        ASM_SIMP_TAC [COMPLEX_MUL_LZERO, COMPLEX_SUB_RZERO],
        MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
        EXISTS_TAC (← q r"\n. norm((c:num->complex) n / Cx(&n) cpow s)") THEN
        ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"1") THEN X_GEN_TAC (← q r"n:num") THEN
        DISCH_TAC THEN REWRITE_TAC [REAL_ABS_NORM] THEN
        COND_CASES_TAC THEN REWRITE_TAC [REAL_LE_REFL] THEN
        REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO, COMPLEX_NORM_0,
                     NORM_POS_LE]],
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [ABS_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC
       (← q r"cproduct {p | prime p /\ p <= n /\ coprime(p,q)}
          (\p. inv(Cx(&1) -
                   (if coprime(p,q) then (c:num->complex) p else Cx(&0)) /
                   Cx(&p) cpow s +
                   (if coprime(p,q) then (w:num->complex) p else Cx(&0)) /
                   Cx(&p) cpow (Cx(&2) * s)))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CPRODUCT_SUPERSET THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN CONJ_TAC THENL
         [SIMP_TAC [], ALL_TAC] THEN
        X_GEN_TAC (← q r"p:num") THEN
        ASM_CASES_TAC (← q r"coprime(p:num,q)") THEN ASM_REWRITE_TAC [] THENL
         [CONV_TAC TAUT,
          REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO, COMPLEX_SUB_RZERO,
                       COMPLEX_ADD_RID, COMPLEX_INV_1]],
        MATCH_MP_TAC CPRODUCT_EQ THEN SIMP_TAC [IN_ELIM_THM]],
      AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
      COND_CASES_TAC THEN REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO]]))

  -- @@RETURN BEGIN
  pure { SUMMABLE_PRIME_POWERS, EULER_PRODUCT_FINITE, EULER_PRODUCT_MULTIPLICATIVE,
         SERIES_HECKE_RECURRENCE, REAL_SUMMABLE_DIRICHLET_SERIES_MONO,
         SUMMABLE_DIRICHLET_SERIES_ABSCONV, DIRICHLET_SERIES_ABSCONV_IMP_BOUND,
         DIRICHLET_SERIES_DILATION, SERIES_HECKE_RECURRENCE_PRIME_POWERS,
         SUMS_HECKE_RECURRENCE_PRIME_POWERS, EULER_PRODUCT_HECKE_RECURRENCE,
         EULER_PRODUCT_HECKE_RECURRENCE_COPRIME }
  -- @@RETURN END

end HolMultiLib.Zeta

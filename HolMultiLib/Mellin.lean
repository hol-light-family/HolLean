/- ========================================================================= -/
/- Mellin transforms of exponential series and Hecke's lemma; Mellin         -/
/- inversion: integrals along vertical lines, the Phragmen-Lindelof          -/
/- principle for a strip, the decay of the gamma function in vertical        -/
/- strips, the Cahen-Mellin integral and the converse of Hecke's lemma.      -/
/- (mellin.ml)                                                               -/
/- ========================================================================= -/
/- File: HolMultiLib/Mellin.lean

  Original (c) Copyright, John Harrison (see mellin.ml).
  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Multivariate/mellin.ml`, in the style of
  HolMultiLib/Gamma.lean: pure, the proofs translated by hand, one `let`
  per OCaml `let`, in file order.  The load-time effects are at their file
  positions.  What mellin.ml uses from earlier files is passed in `MellinDeps`.
  SessionMultiLib/Mellin.lean supplies it.
-/

import HolMultiLib.Gamma

open HolCore HolCore.Lib
open HolCore.Kernel hiding ASSUME INST
open HolCore.Equal (ioconv lhs rhs lhand)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal)
open HolLight HolLight.Syntax

namespace HolMultiLib.Mellin

/- The theorems mellin.ml uses that the deps chain does not carry, grouped
   by the file that proves them. -/

structure QMeasureThms where
  (ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET : thm)
  deriving Inhabited

structure QTopologyThms where
  (CONTINUOUS_WITHIN_OPEN_IN SERIES_DIFFS SERIES_LIFT_ABSCONV_IMP_CONV : thm)
  deriving Inhabited

structure QIntegrationThms where
  (HAS_INTEGRAL_NORM_BOUND_INTEGRAL_COMPONENT HAS_INTEGRAL_SPIKE_SET LIM_INTEGRAL_UNIV_1 : thm)
  deriving Inhabited

structure QCanalThms where
  (OPEN_VERTICAL_STRIP : thm)
  deriving Inhabited

structure QRealAnalysisThms where
  (HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE : thm)
  deriving Inhabited


structure MellinDeps where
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
  kych : HolMultiLib.Cauchy.KYCH
  -- theorems
  qmeasure : QMeasureThms
  qtopology : QTopologyThms
  qintegration : QIntegrationThms
  qcanal : QCanalThms
  qrealanalysis : QRealAnalysisThms

/- ------------------------------------------------------------------------- -/
/- prioritize_complex(); Mellin transforms of exponential series: powers      -/
/- t^w of a real variable, the Mellin transform of an exponential, termwise  -/
/- integration of series, exponential series, Mellin tails.                  -/
/- (mellin.ml 1-772)                                                         -/
/- ------------------------------------------------------------------------- -/

structure MNA where
  -- @@FIELDS
  CONTINUOUS_ON_CX_DROP_CPOW : thm
  CONTINUOUS_ON_CX_DROP_CPOW_ZERO : thm
  HAS_INTEGRAL_CPOW_UNIT_INTERVAL : thm
  HAS_INTEGRAL_MELLIN_EXP : thm
  HAS_INTEGRAL_NORM_MELLIN_EXP : thm
  ABSOLUTELY_INTEGRABLE_MELLIN_EXP : thm
  ABSOLUTELY_INTEGRABLE_SERIES : thm
  REAL_SUMMABLE_EXP_SERIES : thm
  SUMMABLE_EXP_SERIES : thm
  CONTINUOUS_ON_EXP_SERIES : thm
  NORM_EXP_SERIES_BOUND : thm
  MELLIN_EXP_SERIES : thm
  HAS_INTEGRAL_MELLIN_EXP_SERIES : thm
  ABSOLUTELY_INTEGRABLE_MELLIN_EXP_SERIES : thm
  MELLIN_TAIL_MAJORANT : thm
  ABSOLUTELY_INTEGRABLE_MELLIN_TAIL : thm
  BOUNDED_MELLIN_TAIL : thm
  HOLOMORPHIC_ON_MELLIN_TAIL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMNA [HolBase] (D : MellinDeps) :
    ExceptT String IO MNA := do
  -- @@SCOPE BEGIN
  let { CX_GAMMA, .. } := D.gmf
  let { EULER_HAS_INTEGRAL_CGAMMA, .. } := D.gmh
  let { ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET, .. } := D.qmeasure
  let { SERIES_LIFT_ABSCONV_IMP_CONV, .. } := D.qtopology
  let { HOLOMORPHIC_ON_INTEGRAL_LOCAL, .. } := D.gm.kybc
  let { SERIES_0, .. } := D.gm.ky.qtopology
  let { REAL_PARTIAL_SUMS_LE_INFSUM, REAL_SERIES_LMUL, REAL_SUMMABLE, real_summable,
        REAL_SUMS, REAL_SUMS_INFSUM, .. } := D.gm.ky.mt.rzc
  let { REAL_SUMMABLE_EQ, REAL_SUMMABLE_LMUL, .. } := D.gm.ky.mt.rzd
  let { REAL_SUMMABLE_COMPARISON, .. } := D.gm.ky.mt.rze
  let { MEASURABLE_ON_COMPLEX_MUL, .. } := D.gm.ky.mt.rzbs
  let { CEXP_NEG, CEXP_NZ, CONTINUOUS_ON_CEXP, .. } := D.gm.ky.mt.ra.tsa
  let { CX_EXP, REAL_ABS_EXP, REAL_EXP_ADD, REAL_EXP_LE_X, REAL_EXP_MONO_LE,
        REAL_EXP_MONO_LT, REAL_EXP_NEG, REAL_EXP_POS_LE, .. } := D.gm.ky.mt.ra.tsb
  let { EXP_LOG, LOG_DIV, LOG_MONO_LT_IMP, LOG_POS, .. } := D.gm.ky.mt.ra.tsd
  let { NORM_CEXP, .. } := D.gm.ky.mt.ra.tsf
  let { CX_LOG, .. } := D.gm.ky.mt.ra.tsm
  let { cpow, CPOW_0, CPOW_1, CPOW_ADD, CPOW_EQ_0, CPOW_MUL_REAL, CPOW_N, CPOW_REAL_REAL,
        HOLOMORPHIC_ON_CPOW_RIGHT, NORM_CPOW_REAL, .. } := D.gm.ky.mt.ra.tso
  let { CX_RPOW, LOG_RPOW, rpow, RPOW_MUL, RPOW_POS_LT, .. } := D.gm.ky.mt.ra.tsab
  let { SERIES_BOUND, .. } := D.gm.ky.mt.ra.qtopology
  let { CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET, LEBESGUE_MEASURABLE_CLOSED,
        MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE,
        .. } := D.gm.ky.mt.ra.qmeasure
  let { ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND, FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR,
        .. } := D.gm.ky.mt.ra.qintegration
  let { OPEN_HALFSPACE_RE_LT, .. } := D.gm.ky.mt.ra.ts.kna
  let { LIM_NULL_COMPLEX_NORM, .. } := D.gm.ky.mt.ra.ts.knb
  let { CONTINUOUS_ON_COMPLEX_MUL, CONTINUOUS_ON_COMPLEX_RMUL, SERIES_COMPLEX_LMUL,
        .. } := D.gm.ky.mt.ra.ts.knc
  let { CONTINUOUS_CX_DROP, CONTINUOUS_ON_CX_LIFT, .. } := D.gm.ky.mt.ra.ts.knd
  let { COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT, .. } := D.gm.ky.mt.ra.ts.kne
  let { HOLOMORPHIC_ON_COMPOSE_GEN, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID,
        HOLOMORPHIC_ON_MUL, .. } := D.gm.ky.mt.ra.ts.knh
  let { HAS_VECTOR_DERIVATIVE_REAL_COMPLEX, .. } := D.gm.ky.mt.ra.ts.knj
  let { COMPLEX_DIFF_TAC, COMPLEX_DIFFERENTIABLE_TAC, .. } := D.gm.ky.mt.ra.ts.knk
  let { HAS_INTEGRAL_COMPLEX_LMUL, .. } := D.gm.ky.mt.ra.ts.kno
  let { CONTINUOUS_AT_COMPOSE, SUMMABLE_EQ, .. } := D.gm.ky.mt.ra.ts.qtopology
  let { complex_div, prioritize_complex, .. } := D.gm.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_MUL_AC, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, COMPLEX_SUB_RZERO,
        .. } := D.gm.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_CMUL, COMPLEX_POW_1, COMPLEX_VEC_0, CX_DIV, CX_INJ, CX_INV, CX_MUL, CX_NEG,
        CX_SUB, DIST_CX, RE_ADD, RE_CX, RE_MUL_CX, RE_NEG, RE_SUB,
        .. } := D.gm.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.gm.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.gm.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_NORM_0, COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, .. } := D.gm.ky.mt.ra.ts.cn.cxf
  let { REAL_CX, .. } := D.gm.ky.mt.ra.ts.cn.cxi
  let { INFSUM_UNIQUE, SERIES_COMPARISON_UNIFORM, summable, SUMS_INFSUM,
        .. } := D.gm.ky.mt.ra.ts.cn.qtopology
  let { ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, ABSOLUTELY_INTEGRABLE_NORM,
        ABSOLUTELY_INTEGRABLE_SPIKE_SET, BEPPO_LEVI_MONOTONE_CONVERGENCE_INCREASING,
        DOMINATED_CONVERGENCE_AE, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration1
  let { HAS_INTEGRAL_AFFINITY, HAS_INTEGRAL_CMUL, HAS_INTEGRAL_EQ,
        HAS_INTEGRAL_INTEGRABLE_INTEGRAL, HAS_INTEGRAL_LINEAR, INTEGRABLE_CMUL,
        INTEGRABLE_SPIKE_SET, INTEGRABLE_VSUM, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration2
  let { absolutely_integrable_on, integrable_on, INTEGRAL_DROP_POS,
        INTEGRAL_NORM_BOUND_INTEGRAL, INTEGRAL_UNIQUE, INTEGRAL_VSUM, NEGLIGIBLE_SUBSET,
        .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration3
  let { SERIES_UNIQUE, SUMS_EQ, .. } := D.gm.ky.mt.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx
  let { REAL_POW_1, VSUM_NORM, .. } := D.gm.ky.mt.ra.ts.cn.cx.cpx
  let { CONTINUOUS_UNIFORM_LIMIT, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.qtopology
  let { NORM_REAL, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.qvec
  let { DIMINDEX_1, EQ_IMP, ETA_AX, FORALL_IN_GSPEC,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, IMP_CONJ, IMP_CONJ_ALT, IN_DIFF,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_INTER, IN_NUMSEG, IN_UNIV, LE_TRANS, LEFT_IMP_EXISTS_THM,
        MONO_EXISTS, REAL_ABS_MUL, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_MUL, REAL_LE_LMUL, REAL_LE_MUL2, REAL_LE_MUL_EQ, REAL_LE_NEG2,
        REAL_LE_RDIV_EQ, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_01,
        REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_IMP_NZ, REAL_LT_INV_EQ, REAL_LT_MUL,
        REAL_LT_RDIV_EQ, REAL_LT_REFL, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_AC, REAL_MUL_LINV, REAL_MUL_SYM, REAL_POS, REAL_SUB_RZERO, SUBSET,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, real_ge, real_gt, SUM_POS_LE, SUM_SUBSET_SIMPLE,
        SURJECTIVE_IMAGE_EQ, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core6
  let { DIST_0, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec1
  let { DROP_CMUL, DROP_EQ, DROP_VEC, FORALL_LIFT, LIFT_ADD, LIFT_CMUL, LIFT_DROP, LIFT_EQ,
        LIFT_NUM, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec2
  let { NORM_LIFT, NORM_POS_LE, NORM_POS_LT, REAL_ABS_NORM,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { dist, drop, linear, VECTOR_ADD_RID, VECTOR_MUL_ASSOC, VECTOR_MUL_LID,
        VECTOR_MUL_RZERO, VSUM_EQ, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.met
  let { BOUNDED_POS, CLOSED_HALFSPACE_COMPONENT_GE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top1
  let { CONTINUOUS_AT_ID, CONTINUOUS_AT_IMP_CONTINUOUS_ON,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top2
  let { CONTINUOUS_ON_COMPOSE, CONTINUOUS_ON_CONST, CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN,
        CONTINUOUS_ON_ID, CONTINUOUS_ON_NEG, CONTINUOUS_ON_SUBSET, CONTINUOUS_WITHIN,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top3
  let { IN_INTERVAL_1, LIM_SEQUENTIALLY, LIM_WITHIN, OPEN_HALFSPACE_COMPONENT_GT,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top4
  let { bounded, OPEN_UNIV, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top5
  let { ALWAYS_EVENTUALLY, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qmetric
  let { FINITE_INTER_NUMSEG, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qmisc
  let { CONTINUOUS_AT_WITHIN, CONTINUOUS_ON_EQ_CONTINUOUS_AT,
        .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qtopology1
  let { LIM_DROP_LBOUND, LIM_NORM_UBOUND, LIM_TRANSFORM_EVENTUALLY, LIM_TRANSFORM_WITHIN,
        sums, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qtopology2
  let { CONTINUOUS_ON_CMUL, CONTINUOUS_ON_VSUM,
        .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.qtopology1
  let { LIFT_NEG, LIFT_SUM, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.qvec
  let { VECTOR_NEG_0, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.pt.qvec
  -- @@SCOPE END

  prioritize_complex

  -- Powers t^w of a real variable t >= 0 with a complex exponent.

  let CONTINUOUS_ON_CX_DROP_CPOW ← prove
   r"!w. (\t. Cx(drop t) cpow w) continuous_on {t | &0 < drop t}"
   (← do pure (
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"t:real^1") THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"(\t. Cx(drop t) cpow w) = (\z. z cpow w) o (\t. Cx(drop t))")
    SUBST1_TAC THENL [REWRITE_TAC [o_DEF], ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_CX_DROP THEN REWRITE_TAC [CONTINUOUS_AT_ID],
      MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      COMPLEX_DIFFERENTIABLE_TAC THEN ASM_REWRITE_TAC [RE_CX]]))

  let CONTINUOUS_ON_CX_DROP_CPOW_ZERO ← prove
   r"!z. &0 < Re z
       ==> (\t. Cx(drop t) cpow z) continuous_on {t | &0 <= drop t}"
   (← do pure (
    REPEAT STRIP_TAC THEN
    REWRITE_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN, IN_ELIM_THM] THEN
    X_GEN_TAC (← q r"t:real^1") THEN DISCH_TAC THEN
    ASM_CASES_TAC (← q r"t:real^1 = vec 0") THENL
     [ASM_SIMP_TAC [CONTINUOUS_WITHIN, cpow, CX_INJ, ← GSYM LIFT_EQ, LIFT_NUM,
                    LIFT_DROP] THEN
      ONCE_REWRITE_TAC [LIM_NULL_COMPLEX_NORM] THEN
      REWRITE_TAC [NORM_CEXP] THEN
      MATCH_MP_TAC LIM_TRANSFORM_WITHIN THEN
      EXISTS_TAC (← q r"\t. Cx(exp(Re z * log(drop t)))") THEN
      EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [REAL_LT_01] THEN CONJ_TAC THENL
       [X_GEN_TAC (← q r"u:real^1") THEN
        REWRITE_TAC [IN_ELIM_THM, DIST_0, NORM_POS_LT, ← GSYM DROP_EQ,
                     LIFT_DROP, DROP_VEC] THEN
        STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < drop u")
         (fun th => tactic_of do pure (SIMP_TAC [← GSYM CX_LOG, RE_MUL_CX, th])) THEN
        ASM_REAL_ARITH_TAC,
        REWRITE_TAC [LIM_WITHIN, IN_ELIM_THM, DIST_CX, REAL_SUB_RZERO] THEN
        X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        EXISTS_TAC (← q r"e rpow inv(Re z)") THEN
        ASM_SIMP_TAC [RPOW_POS_LT, DIST_0, REAL_ABS_EXP] THEN
        X_GEN_TAC (← q r"u:real^1") THEN STRIP_TAC THEN
        SUBGOAL_THEN (← q r"e = exp(log e)") SUBST1_TAC THENL
         [ASM_MESON_TAC [EXP_LOG], REWRITE_TAC [REAL_EXP_MONO_LT]] THEN
        ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN
        ASM_SIMP_TAC [← GSYM REAL_LT_RDIV_EQ] THEN
        REWRITE_TAC [← REAL_ARITH (← q r"x / y:real = inv y * x")] THEN
        ASM_SIMP_TAC [← GSYM LOG_RPOW] THEN MATCH_MP_TAC LOG_MONO_LT_IMP THEN
        SUBGOAL_THEN (← q r"norm u = drop u") (fun th => ASM_MESON_TAC [th]) THEN
        REWRITE_TAC [NORM_REAL, ← GSYM drop] THEN ASM_REAL_ARITH_TAC],
      MATCH_MP_TAC CONTINUOUS_AT_WITHIN THEN
      MP_TAC (← SPEC (← q r"z:complex") CONTINUOUS_ON_CX_DROP_CPOW) THEN
      SUBGOAL_THEN (← q r"open {t:real^1 | &0 < drop t}") ASSUME_TAC THENL
       [REWRITE_TAC [drop, ← GSYM real_gt, OPEN_HALFSPACE_COMPONENT_GT],
        ALL_TAC] THEN
      ASM_SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT, IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC (← q r"~(t:real^1 = vec 0)") THEN
      REWRITE_TAC [← GSYM DROP_EQ, DROP_VEC] THEN ASM_REAL_ARITH_TAC]))

  let HAS_INTEGRAL_CPOW_UNIT_INTERVAL ← prove
   r"!z. &0 < Re z
       ==> ((\t. Cx(drop t) cpow (z - Cx(&1))) has_integral inv z)
           (interval[vec 0,vec 1])"
   (← do pure (
    X_GEN_TAC (← q r"z:complex") THEN
    ASM_CASES_TAC (← q r"z = Cx(&0)") THEN ASM_REWRITE_TAC [RE_CX, REAL_LT_REFL] THEN
    DISCH_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\t. Cx(drop t) cpow z / z",
      ← q r"\t. Cx(drop t) cpow (z - Cx(&1))",
      ← q r"vec 0:real^1", ← q r"vec 1:real^1"]
     FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
    REWRITE_TAC [DROP_VEC, CPOW_1, CPOW_0, complex_div] THEN
    REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_MUL_LID, COMPLEX_SUB_RZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [REAL_POS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_RMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC (← q r"{t:real^1 | &0 <= drop t}") THEN
      ASM_SIMP_TAC [CONTINUOUS_ON_CX_DROP_CPOW_ZERO] THEN
      SIMP_TAC [SUBSET, IN_INTERVAL_1, IN_ELIM_THM, DROP_VEC],
      REWRITE_TAC [IN_INTERVAL_1, DROP_VEC] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC [CX_SUB] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
      COMPLEX_DIFF_TAC THEN ASM_REWRITE_TAC [RE_CX] THEN
      UNDISCH_TAC (← q r"~(z = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD]))

  -- The Mellin transform of an exponential: Euler's integral with a scale.

  let HAS_INTEGRAL_MELLIN_EXP ← prove
   r"!c z. &0 < c /\ &0 < Re z
         ==> ((\t. Cx(drop t) cpow (z - Cx(&1)) * cexp(--Cx(c * drop t)))
              has_integral cgamma z / Cx c cpow z) {t | &0 <= drop t}"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"z:complex") EULER_HAS_INTEGRAL_CGAMMA) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o SPECL [← q r"c:real", ← q r"vec 0:real^1"] o
      MATCH_MP (← REWRITE_RULE [IMP_CONJ] HAS_INTEGRAL_AFFINITY)) THEN
    ASM_SIMP_TAC [REAL_LT_IMP_NZ, DIMINDEX_1, REAL_POW_1, VECTOR_ADD_RID,
                  VECTOR_MUL_RZERO, VECTOR_NEG_0, DROP_CMUL] THEN
    SUBGOAL_THEN (← q r"IMAGE (\x. inv c % x) {t | &0 <= drop t} = {t | &0 <= drop t}")
    SUBST1_TAC THENL
     [MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
      ASM_SIMP_TAC [IN_ELIM_THM, DROP_CMUL, REAL_LE_MUL_EQ, REAL_LT_INV_EQ] THEN
      X_GEN_TAC (← q r"y:real^1") THEN DISCH_TAC THEN EXISTS_TAC (← q r"c % y:real^1") THEN
      ASM_SIMP_TAC [VECTOR_MUL_ASSOC, REAL_MUL_LINV, REAL_LT_IMP_NZ,
                    VECTOR_MUL_LID],
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"inv(Cx c cpow (z - Cx(&1)))") o
      MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
    SUBGOAL_THEN (← q r"~(Cx c = Cx(&0)) /\ ~(Cx c cpow (z - Cx(&1)) = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC [CPOW_EQ_0, CX_INJ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"inv(Cx c cpow (z - Cx(&1))) * inv(abs c) % cgamma z =
      cgamma z / Cx c cpow z")
    SUBST1_TAC THENL
     [SUBGOAL_THEN (← q r"Cx c cpow z = Cx c cpow (z - Cx(&1)) * Cx c") SUBST1_TAC THENL
       [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
         [← ExceptT.mk (COMPLEX_RING (← q r"z = (z - Cx(&1)) + Cx(&1)"))] THEN
        ASM_REWRITE_TAC [CPOW_ADD, CPOW_N, COMPLEX_POW_1],
        ALL_TAC] THEN
      ASM_SIMP_TAC [COMPLEX_CMUL, ← REAL_ARITH (← q r"&0 < c ==> abs c = c"), CX_INV] THEN
      UNDISCH_TAC (← q r"~(Cx c cpow (z - Cx(&1)) = Cx(&0))") THEN
      UNDISCH_TAC (← q r"~(Cx c = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] HAS_INTEGRAL_EQ) THEN
    X_GEN_TAC (← q r"t:real^1") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN
    ASM_SIMP_TAC [CX_MUL, CPOW_MUL_REAL, REAL_CX, RE_CX, REAL_LT_IMP_LE] THEN
    REWRITE_TAC [CEXP_NEG] THEN
    MP_TAC (← SPEC (← q r"Cx c * Cx(drop t)") CEXP_NZ) THEN
    UNDISCH_TAC (← q r"~(Cx c cpow (z - Cx(&1)) = Cx(&0))") THEN
    CONV_TAC COMPLEX_FIELD))

  let HAS_INTEGRAL_NORM_MELLIN_EXP ← (do
    let lemma ← prove
     r"!t z. &0 <= t ==> Cx t cpow Cx(Re z) = Cx(norm(Cx t cpow z))"
     (← do pure (
      REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"t = &0") THEN
      ASM_REWRITE_TAC [CPOW_0, COMPLEX_NORM_0] THEN
      SUBGOAL_THEN (← q r"&0 < t") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      ASM_SIMP_TAC [NORM_CPOW_REAL, CPOW_REAL_REAL, REAL_CX, RE_CX]))
    prove
     r"!c z. &0 < c /\ &0 < Re z
           ==> ((\t. lift(norm(Cx(drop t) cpow (z - Cx(&1)) *
                               cexp(--Cx(c * drop t)))))
                has_integral lift(gamma(Re z) / c rpow Re z))
               {t | &0 <= drop t}"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"c:real", ← q r"Cx(Re z)"] HAS_INTEGRAL_MELLIN_EXP) THEN
      ASM_REWRITE_TAC [RE_CX] THEN
      DISCH_THEN (MP_TAC o ISPEC (← q r"lift o Re") o MATCH_MP
       (← REWRITE_RULE [IMP_CONJ] HAS_INTEGRAL_LINEAR)) THEN
      REWRITE_TAC [o_DEF] THEN ANTS_TAC THENL
       [REWRITE_TAC [linear, RE_ADD, LIFT_ADD, COMPLEX_CMUL, RE_MUL_CX] THEN
        REWRITE_TAC [LIFT_CMUL],
        ALL_TAC] THEN
      ASM_SIMP_TAC [← GSYM CX_GAMMA, ← GSYM CX_RPOW, ← GSYM CX_DIV, RE_CX] THEN
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] HAS_INTEGRAL_EQ) THEN
      X_GEN_TAC (← q r"t:real^1") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN
      AP_TERM_TAC THEN
      REWRITE_TAC [COMPLEX_NORM_MUL, NORM_CEXP, RE_NEG, RE_CX] THEN
      SUBGOAL_THEN (← q r"Cx(Re z) - Cx(&1) = Cx(Re(z - Cx(&1)))") SUBST1_TAC THENL
       [REWRITE_TAC [RE_SUB, RE_CX, CX_SUB], ALL_TAC] THEN
      ASM_SIMP_TAC [lemma] THEN
      REWRITE_TAC [← GSYM CX_NEG, ← GSYM CX_EXP, ← GSYM CX_MUL, RE_CX])))

  let ABSOLUTELY_INTEGRABLE_MELLIN_EXP ← prove
   r"!c z. &0 < c /\ &0 < Re z
         ==> (\t. Cx(drop t) cpow (z - Cx(&1)) * cexp(--Cx(c * drop t)))
             absolutely_integrable_on {t | &0 <= drop t}"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC [absolutely_integrable_on, integrable_on] THEN
    ASM_MESON_TAC [HAS_INTEGRAL_MELLIN_EXP, HAS_INTEGRAL_NORM_MELLIN_EXP]))

  -- Termwise integration of a series with summable integrals of norms.

  let ABSOLUTELY_INTEGRABLE_SERIES ← prove
   r"!f:num->real^M->real^N g s k.
        (!n. n IN k ==> f n absolutely_integrable_on s) /\
        real_summable k (\n. drop(integral s (\x. lift(norm(f n x))))) /\
        (!x. x IN s ==> ((\n. f n x) sums g x) k)
        ==> g absolutely_integrable_on s /\
            ((\n. integral s (f n)) sums integral s g) k"
   (← do pure (
    REPEAT GEN_TAC THEN
    ABBREV_TAC
     (← q r"b = \n. drop(integral s
                  (\x. lift(norm((f:num->real^M->real^N) n x))))") THEN
    DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ai")
     (CONJUNCTS_THEN2 (LABEL_TAC "sb") (LABEL_TAC "gx"))) THEN
    SUBGOAL_THEN
     (← q r"!n. n IN k
        ==> (\x. lift(norm((f:num->real^M->real^N) n x))) integrable_on s")
    (LABEL_TAC "ni") THENL
     [REPEAT STRIP_TAC THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_SIMP_TAC [ETA_AX],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"!n. n IN k ==> &0 <= (b:num->real) n") (LABEL_TAC "bpos") THENL
     [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN EXPAND_TAC "b" THEN
      MATCH_MP_TAC INTEGRAL_DROP_POS THEN
      ASM_SIMP_TAC [LIFT_DROP, NORM_POS_LE],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!m. (\x. lift(sum (k INTER (0..m))
                      (\n. norm((f:num->real^M->real^N) n x))))
        integrable_on s /\
        integral s (\x. lift(sum (k INTER (0..m))
                                 (\n. norm((f:num->real^M->real^N) n x)))) =
        lift(sum (k INTER (0..m)) b)")
    (LABEL_TAC "pm") THENL
     [GEN_TAC THEN REWRITE_TAC [LIFT_SUM, o_DEF] THEN
      MP_TAC (← ISPECL [← q r"\n x. lift(norm((f:num->real^M->real^N) n x))",
                        ← q r"s:real^M->bool", ← q r"k INTER (0..m)"] INTEGRAL_VSUM) THEN
      MP_TAC (← ISPECL [← q r"\n x. lift(norm((f:num->real^M->real^N) n x))",
                        ← q r"s:real^M->bool", ← q r"k INTER (0..m)"] INTEGRABLE_VSUM) THEN
      ASM_SIMP_TAC [FINITE_INTER_NUMSEG, IN_INTER] THEN
      DISCH_TAC THEN DISCH_THEN (K ALL_TAC) THEN
      MATCH_MP_TAC VSUM_EQ THEN EXPAND_TAC "b" THEN
      REWRITE_TAC [LIFT_DROP],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\m x. lift(sum (k INTER (0..m))
                    (\n. norm((f:num->real^M->real^N) n x)))",
      ← q r"s:real^M->bool"] BEPPO_LEVI_MONOTONE_CONVERGENCE_INCREASING) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC [LIFT_DROP] THEN
        MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
        REWRITE_TAC [FINITE_INTER_NUMSEG, NORM_POS_LE] THEN
        SIMP_TAC [SUBSET, IN_INTER, IN_NUMSEG,
                  ← ARITH_RULE (← q r"x <= m ==> x <= SUC m")],
        REWRITE_TAC [BOUNDED_POS, FORALL_IN_GSPEC, IN_UNIV, NORM_LIFT] THEN
        EXISTS_TAC (← q r"abs(real_infsum k (b:num->real)) + &1") THEN CONJ_TAC THENL
         [REAL_ARITH_TAC, ALL_TAC] THEN
        GEN_TAC THEN MATCH_MP_TAC (← REAL_ARITH
         (← q r"&0 <= x /\ x <= y ==> abs x <= abs y + &1")) THEN
        ASM_SIMP_TAC [SUM_POS_LE, FINITE_INTER_NUMSEG, IN_INTER] THEN
        MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM THEN ASM_SIMP_TAC []],
      ALL_TAC] THEN
    REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [← q r"h:real^M->real^1", ← q r"t:real^M->bool"] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!m x. x IN s DIFF t
          ==> norm(vsum (k INTER (0..m)) (\n. (f:num->real^M->real^N) n x))
              <= drop(h x)")
    (LABEL_TAC "dom") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       (← q r"sum (k INTER (0..m)) (\n. norm((f:num->real^M->real^N) n x))") THEN
      SIMP_TAC [VSUM_NORM, FINITE_INTER_NUMSEG] THEN
      MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_DROP_LBOUND) THEN
      EXISTS_TAC
       (← q r"\j. lift(sum (k INTER (0..j))
                   (\n. norm((f:num->real^M->real^N) n x)))") THEN
      ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, EVENTUALLY_SEQUENTIALLY] THEN
      EXISTS_TAC (← q r"m:num") THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN
      REWRITE_TAC [LIFT_DROP] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC [FINITE_INTER_NUMSEG, NORM_POS_LE] THEN
      REWRITE_TAC [SUBSET, IN_INTER, IN_NUMSEG] THEN ASM_SMT_TAC [LE_TRANS],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\m x. vsum (k INTER (0..m)) (\n. (f:num->real^M->real^N) n x)",
      ← q r"g:real^M->real^N", ← q r"h:real^M->real^1", ← q r"s:real^M->bool",
      ← q r"t:real^M->bool"] DOMINATED_CONVERGENCE_AE) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC (← q r"m:num") THEN MATCH_MP_TAC INTEGRABLE_VSUM THEN
        ASM_SIMP_TAC [FINITE_INTER_NUMSEG, IN_INTER,
                      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE],
        X_GEN_TAC (← q r"x:real^M") THEN REWRITE_TAC [IN_DIFF] THEN STRIP_TAC THEN
        REMOVE_THEN "gx" (MP_TAC o SPEC (← q r"x:real^M")) THEN
        ASM_REWRITE_TAC [sums]],
      STRIP_TAC] THEN
    SUBGOAL_THEN
     (← q r"negligible(s DIFF (s DIFF t) UNION (s DIFF t) DIFF s:real^M->bool) /\
      negligible((s DIFF t) DIFF s UNION s DIFF (s DIFF t):real^M->bool)")
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
      EXISTS_TAC (← q r"t:real^M->bool") THEN ASM_REWRITE_TAC [] THEN SET_TAC [],
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_SPIKE_SET) THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND THEN
      EXISTS_TAC (← q r"h:real^M->real^1") THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC (← q r"x:real^M") THEN DISCH_TAC THEN
        MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_NORM_UBOUND) THEN EXISTS_TAC
         (← q r"\m. vsum (k INTER (0..m)) (\n. (f:num->real^M->real^N) n x)") THEN
        REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
         [REMOVE_THEN "gx" (MP_TAC o SPEC (← q r"x:real^M")) THEN
          ANTS_TAC THENL [ASM SET_TAC [], REWRITE_TAC [sums]],
          MATCH_MP_TAC ALWAYS_EVENTUALLY THEN ASM_SIMP_TAC []],
        UNDISCH_TAC (← q r"(g:real^M->real^N) integrable_on s") THEN
        MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN ASM_REWRITE_TAC [],
        UNDISCH_TAC (← q r"(h:real^M->real^1) integrable_on s") THEN
        MATCH_MP_TAC INTEGRABLE_SPIKE_SET THEN ASM_REWRITE_TAC []],
      REWRITE_TAC [sums] THEN
      FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ_ALT]
        LIM_TRANSFORM_EVENTUALLY)) THEN
      MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"m:num") THEN
      REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRAL_VSUM THEN
      ASM_SIMP_TAC [FINITE_INTER_NUMSEG, IN_INTER,
                    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]]))

  -- Exponential series sum_{n in s} c n * exp(-l n * t): convergence,
  -- continuity and decay.

  let REAL_SUMMABLE_EXP_SERIES ← (do
    let lemma ← prove
     r"!x u. &0 < x /\ &0 < u
           ==> exp(--u) <= (x rpow x * exp(--x)) / u rpow x"
     (← do pure (
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [rpow] THEN
      REWRITE_TAC [real_div, ← GSYM REAL_EXP_NEG, ← GSYM REAL_EXP_ADD,
                   REAL_EXP_MONO_LE] THEN
      MP_TAC (← SPEC (← q r"log(u / x)") REAL_EXP_LE_X) THEN
      ASM_SIMP_TAC [EXP_LOG, REAL_LT_DIV, LOG_DIV] THEN
      ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC))
    prove
     r"!c:num->real^N l s x t.
        (!n. n IN s ==> &0 < l n) /\ &0 < x /\ &0 < t /\
        real_summable s (\n. norm(c n) / l n rpow x)
        ==> real_summable s (\n. norm(c n) * exp(--(l n * t)))"
     (← do pure (
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC (← q r"\n. ((x rpow x * exp(--x)) / t rpow x) *
                  (norm((c:num->real^N) n) / l n rpow x)") THEN
      ASM_SIMP_TAC [REAL_SUMMABLE_LMUL] THEN EXISTS_TAC (← q r"0") THEN
      X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
      REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_NORM, REAL_ABS_EXP] THEN
      SUBGOAL_THEN (← q r"&0 < l(n:num) /\ &0 < l n * t") STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC [REAL_LT_MUL], ALL_TAC] THEN
      MP_TAC (← SPECL [← q r"x:real", ← q r"(l:num->real) n * t"] lemma) THEN
      ASM_REWRITE_TAC [RPOW_MUL] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"norm((c:num->real^N) n)") o
        MATCH_MP (← REWRITE_RULE [IMP_CONJ_ALT] REAL_LE_LMUL)) THEN
      REWRITE_TAC [NORM_POS_LE] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC [real_div, REAL_INV_MUL] THEN REAL_ARITH_TAC)))

  let SUMMABLE_EXP_SERIES ← prove
   r"!c:num->complex l s t.
        real_summable s (\n. norm(c n) * exp(--(l n * t)))
        ==> summable s (\n. c n * cexp(--Cx(l n * t)))"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [REAL_SUMMABLE, o_DEF] THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
    ASM_REWRITE_TAC [COMPLEX_NORM_MUL, NORM_CEXP, RE_NEG, RE_CX]))

  let CONTINUOUS_ON_EXP_SERIES ← prove
   r"!c:num->complex l s.
        (!n. n IN s ==> &0 <= l n) /\
        (!d. &0 < d ==> real_summable s (\n. norm(c n) * exp(--(l n * d))))
        ==> (\t. infsum s (\n. c n * cexp(--Cx(l n * drop t))))
            continuous_on {t | &0 < drop t}"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"!a. open {t:real^1 | a < drop t}") ASSUME_TAC THENL
     [REWRITE_TAC [drop, ← GSYM real_gt, OPEN_HALFSPACE_COMPONENT_GT],
      ALL_TAC] THEN
    ASM_SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT] THEN
    X_GEN_TAC (← q r"t0:real^1") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN
    ABBREV_TAC (← q r"d = drop t0 / &2") THEN
    SUBGOAL_THEN (← q r"&0 < d /\ d < drop t0") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"(\t. infsum s (\n. (c:num->complex) n * cexp(--Cx(l n * drop t))))
      continuous_on {t | d < drop t}")
    MP_TAC THENL
     [ALL_TAC, ASM_SIMP_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_AT, IN_ELIM_THM]] THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") CONTINUOUS_UNIFORM_LIMIT) THEN
    EXISTS_TAC
     (← q r"\m t. vsum (s INTER (0..m))
               (\n. (c:num->complex) n * cexp(--Cx(l n * drop t)))") THEN
    REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"m:num") THEN
      REWRITE_TAC [] THEN MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN
      REWRITE_TAC [FINITE_INTER_NUMSEG] THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
      REWRITE_TAC [CONTINUOUS_ON_CONST] THEN
      GEN_REWRITE_TAC LAND_CONV [← GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC [CONTINUOUS_ON_CEXP, ← GSYM CX_NEG, CONTINUOUS_ON_CX_LIFT] THEN
      REWRITE_TAC [LIFT_NEG, LIFT_CMUL, LIFT_DROP] THEN
      SIMP_TAC [CONTINUOUS_ON_NEG, CONTINUOUS_ON_CMUL, CONTINUOUS_ON_ID],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\(t:real^1) n. (c:num->complex) n * cexp(--Cx(l n * drop t))",
      ← q r"\n. norm((c:num->complex) n) * exp(--(l n * d))",
      ← q r"\t:real^1. d < drop t", ← q r"s:num->bool"] SERIES_COMPARISON_UNIFORM) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC [← GSYM summable, ← GSYM REAL_SUMMABLE] THEN ASM_SIMP_TAC [],
        EXISTS_TAC (← q r"0") THEN MAP_EVERY X_GEN_TAC [← q r"n:num", ← q r"t:real^1"] THEN
        STRIP_TAC THEN
        REWRITE_TAC [COMPLEX_NORM_MUL, NORM_CEXP, RE_NEG, RE_CX] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC [NORM_POS_LE, REAL_EXP_MONO_LE, REAL_LE_NEG2] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC [REAL_LT_IMP_LE]],
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:real^1->complex") (LABEL_TAC "u")) THEN
    SUBGOAL_THEN
     (← q r"!t. d < drop t
        ==> infsum s (\n. (c:num->complex) n * cexp(--Cx(l n * drop t))) =
            g t")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
      REWRITE_TAC [sums, LIM_SEQUENTIALLY] THEN ASM_MESON_TAC [],
      ALL_TAC] THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    REMOVE_THEN "u" (MP_TAC o SPEC (← q r"e:real")) THEN
    ASM_REWRITE_TAC [EVENTUALLY_SEQUENTIALLY, IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN X_GEN_TAC (← q r"t:real^1") THEN
    DISCH_TAC THEN ASM_SIMP_TAC [← GSYM dist]))

  let NORM_EXP_SERIES_BOUND ← prove
   r"!c:num->complex l s m t.
        (!n. n IN s ==> m <= l n) /\
        real_summable s (\n. norm(c n) * exp(--(l n))) /\
        &1 <= t
        ==> norm(infsum s (\n. c n * cexp(--Cx(l n * t))))
            <= (exp m * real_infsum s (\n. norm(c n) * exp(--(l n)))) *
               exp(--(m * t))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!n. n IN s
        ==> norm((c:num->complex) n) * exp(--(l n * t))
            <= exp(--(m * (t - &1))) * norm(c n) * exp(--(l n))")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ONCE_REWRITE_TAC [← REAL_ARITH (← q r"a * b * c:real = b * a * c")] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC [NORM_POS_LE, ← GSYM REAL_EXP_ADD, REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC (← REAL_ARITH
       (← q r"m * (t - &1) <= l * (t - &1)
        ==> --(l * t) <= --(m * (t - &1)) + --l")) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [] THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"((\n. exp(--(m * (t - &1))) * norm((c:num->complex) n) * exp(--(l n)))
       real_sums
       exp(--(m * (t - &1))) *
       real_infsum s (\n. norm(c n) * exp(--(l n)))) s")
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC [REAL_SUMS_INFSUM],
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_BOUND THEN MAP_EVERY EXISTS_TAC
     [← q r"\n. (c:num->complex) n * cexp(--Cx(l n * t))",
      ← q r"\n. exp(--(m * (t - &1))) * norm((c:num->complex) n) * exp(--(l n))",
      ← q r"s:num->bool"] THEN
    REWRITE_TAC [SUMS_INFSUM] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SUMMABLE_EXP_SERIES THEN
      MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN EXISTS_TAC
       (← q r"\n. exp(--(m * (t - &1))) * norm((c:num->complex) n) * exp(--(l n))") THEN
      CONJ_TAC THENL [ASM_MESON_TAC [real_summable], ALL_TAC] THEN
      EXISTS_TAC (← q r"0") THEN
      ASM_SIMP_TAC [REAL_ABS_MUL, REAL_ABS_NORM, REAL_ABS_EXP],
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE RATOR_CONV [REAL_SUMS]) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [← REAL_ARITH (← q r"--(m * (t - &1)) = m + --(m * t)"),
                   REAL_EXP_ADD] THEN
      REAL_ARITH_TAC,
      ASM_SIMP_TAC [COMPLEX_NORM_MUL, NORM_CEXP, RE_NEG, RE_CX]]))

  -- The Mellin transform of an exponential series, termwise.

  let MELLIN_EXP_SERIES ← prove
   r"!c:num->complex l s z.
        (!n. n IN s ==> &0 < l n) /\ &0 < Re z /\
        real_summable s (\n. norm(c n) / l n rpow Re z)
        ==> (\t. Cx(drop t) cpow (z - Cx(&1)) *
                 infsum s (\n. c n * cexp(--Cx(l n * drop t))))
            absolutely_integrable_on {t | &0 <= drop t} /\
            ((\t. Cx(drop t) cpow (z - Cx(&1)) *
                  infsum s (\n. c n * cexp(--Cx(l n * drop t))))
             has_integral
             cgamma z * infsum s (\n. c n / Cx(l n) cpow z))
            {t | &0 <= drop t}"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\n t. Cx(drop t) cpow (z - Cx(&1)) *
           (c:num->complex) n * cexp(--Cx(l n * drop t))",
      ← q r"\t. Cx(drop t) cpow (z - Cx(&1)) *
         infsum s (\n. (c:num->complex) n * cexp(--Cx(l n * drop t)))",
      ← q r"{t:real^1 | &0 <= drop t}", ← q r"s:num->bool"]
     ABSOLUTELY_INTEGRABLE_SERIES) THEN
    REWRITE_TAC [] THEN
    SUBGOAL_THEN
     (← q r"!n. n IN s
        ==> ((\t. Cx(drop t) cpow (z - Cx(&1)) *
                  (c:num->complex) n * cexp(--Cx(l n * drop t)))
             has_integral c n * cgamma z / Cx(l n) cpow z)
            {t | &0 <= drop t} /\
            ((\t. lift(norm(Cx(drop t) cpow (z - Cx(&1)) *
                            (c:num->complex) n * cexp(--Cx(l n * drop t)))))
             has_integral lift(norm(c n) * gamma(Re z) / l n rpow Re z))
            {t | &0 <= drop t}")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"a * c * b:complex = c * a * b"))] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
        MATCH_MP_TAC HAS_INTEGRAL_MELLIN_EXP THEN ASM_SIMP_TAC [],
        ONCE_REWRITE_TAC [COMPLEX_NORM_MUL] THEN REWRITE_TAC [LIFT_CMUL] THEN
        MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
        MATCH_MP_TAC HAS_INTEGRAL_NORM_MELLIN_EXP THEN ASM_SIMP_TAC []],
      ALL_TAC] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [REWRITE_TAC [absolutely_integrable_on, integrable_on] THEN
        ASM_SMT_TAC [],
        MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
        EXISTS_TAC
         (← q r"\n. gamma(Re z) * norm((c:num->complex) n) / l n rpow Re z") THEN
        ASM_SIMP_TAC [REAL_SUMMABLE_LMUL] THEN X_GEN_TAC (← q r"n:num") THEN
        DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num")) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (MP_TAC o MATCH_MP INTEGRAL_UNIQUE o CONJUNCT2) THEN
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [LIFT_DROP] THEN
        REWRITE_TAC [real_div, REAL_MUL_AC],
        X_GEN_TAC (← q r"t:real^1") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN
        ASM_CASES_TAC (← q r"drop t = &0") THENL
         [ASM_REWRITE_TAC [CPOW_0, COMPLEX_MUL_LZERO] THEN
          REWRITE_TAC [← GSYM COMPLEX_VEC_0, SERIES_0],
          MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC [SUMS_INFSUM] THEN
          MATCH_MP_TAC SUMMABLE_EXP_SERIES THEN
          MATCH_MP_TAC REAL_SUMMABLE_EXP_SERIES THEN
          EXISTS_TAC (← q r"Re z") THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC]],
      ALL_TAC] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC [] THEN
    ASM_SIMP_TAC [HAS_INTEGRAL_INTEGRABLE_INTEGRAL,
                  ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] SERIES_UNIQUE) THEN
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC (← q r"\n. cgamma z * (c:num->complex) n / Cx(l n) cpow z") THEN
    CONJ_TAC THENL
     [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num")) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (MP_TAC o MATCH_MP INTEGRAL_UNIQUE o CONJUNCT1) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [complex_div, COMPLEX_MUL_AC],
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC [SUMS_INFSUM] THEN
      MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE]) THEN
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMMABLE_EQ) THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [o_DEF] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC [COMPLEX_NORM_DIV, NORM_CPOW_REAL, REAL_CX, RE_CX, rpow]]))

  let HAS_INTEGRAL_MELLIN_EXP_SERIES ← prove
   r"!c:num->complex l s z.
        (!n. n IN s ==> &0 < l n) /\ &0 < Re z /\
        real_summable s (\n. norm(c n) / l n rpow Re z)
        ==> ((\t. Cx(drop t) cpow (z - Cx(&1)) *
                  infsum s (\n. c n * cexp(--Cx(l n * drop t))))
             has_integral
             cgamma z * infsum s (\n. c n / Cx(l n) cpow z))
            {t | &0 <= drop t}"
   (SIMP_TAC [MELLIN_EXP_SERIES])

  let ABSOLUTELY_INTEGRABLE_MELLIN_EXP_SERIES ← prove
   r"!c:num->complex l s z.
        (!n. n IN s ==> &0 < l n) /\ &0 < Re z /\
        real_summable s (\n. norm(c n) / l n rpow Re z)
        ==> (\t. Cx(drop t) cpow (z - Cx(&1)) *
                 infsum s (\n. c n * cexp(--Cx(l n * drop t))))
            absolutely_integrable_on {t | &0 <= drop t}"
   (SIMP_TAC [MELLIN_EXP_SERIES])

  -- Mellin tails: integrals over [1,oo) of t^w f(t) for f measurable and
  -- exponentially decaying. They are entire functions of w.

  let MELLIN_TAIL_MAJORANT ← prove
   r"!C c b.
        &0 < c
        ==> ?h:real^1->real^1.
                h integrable_on {t | &1 <= drop t} /\
                !f:real->complex w t.
                    norm(f t) <= C * exp(--(c * t)) /\ Re w <= b /\ &1 <= t
                    ==> norm(Cx t cpow w * f t) <= drop(h(lift t))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    EXISTS_TAC
     (← q r"\t. abs C % lift(norm(Cx(drop t) cpow (Cx(abs b + &1) - Cx(&1)) *
                          cexp(--Cx(c * drop t))))") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CMUL THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
      EXISTS_TAC (← q r"{t:real^1 | &0 <= drop t}") THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_EXP THEN
        ASM_REWRITE_TAC [RE_CX] THEN REAL_ARITH_TAC,
        REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
        MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
        REWRITE_TAC [drop, ← GSYM real_ge, CLOSED_HALFSPACE_COMPONENT_GE]],
      REPEAT STRIP_TAC THEN
      REWRITE_TAC [DROP_CMUL, LIFT_DROP, COMPLEX_NORM_MUL, NORM_CEXP, RE_NEG,
                   RE_CX] THEN
      SUBGOAL_THEN (← q r"&0 < t") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, ← GSYM CX_SUB] THEN
      ONCE_REWRITE_TAC [← REAL_ARITH (← q r"a * b * c:real = b * a * c")] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      REWRITE_TAC [REAL_EXP_POS_LE, NORM_POS_LE, REAL_EXP_MONO_LE] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [LOG_POS] THEN
        ASM_REAL_ARITH_TAC,
        FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
          REAL_LE_TRANS)) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
        REAL_ARITH_TAC]]))

  let ABSOLUTELY_INTEGRABLE_MELLIN_TAIL ← (do
    let lemma ← prove
     r"!w. (\t. Cx(drop t) cpow w) measurable_on {t | &1 <= drop t}"
     (← do pure (
      GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC (← q r"{t:real^1 | &0 < drop t}") THEN
        REWRITE_TAC [CONTINUOUS_ON_CX_DROP_CPOW, SUBSET, IN_ELIM_THM] THEN
        REAL_ARITH_TAC,
        REWRITE_TAC [drop, ← GSYM real_ge, CLOSED_HALFSPACE_COMPONENT_GE]]))
    prove
     r"!f:real->complex C c w.
        (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\ &0 < c /\
        (!t. &1 <= t ==> norm(f t) <= C * exp(--(c * t)))
        ==> (\t. Cx(drop t) cpow w * f(drop t))
            absolutely_integrable_on {t | &1 <= drop t}"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"C:real", ← q r"c:real", ← q r"Re w"] MELLIN_TAIL_MAJORANT) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"h:real^1->real^1") STRIP_ASSUME_TAC) THEN
      MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
      EXISTS_TAC (← q r"h:real^1->real^1") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC [lemma],
        REWRITE_TAC [FORALL_LIFT, IN_ELIM_THM, LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC [REAL_LE_REFL]])))

  let BOUNDED_MELLIN_TAIL ← prove
   r"!f:real->complex C c b.
        (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\ &0 < c /\
        (!t. &1 <= t ==> norm(f t) <= C * exp(--(c * t)))
        ==> bounded
             (IMAGE (\w. integral {t | &1 <= drop t}
                                  (\t. Cx(drop t) cpow w * f(drop t)))
                    {w | Re w <= b})"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"C:real", ← q r"c:real", ← q r"b:real"] MELLIN_TAIL_MAJORANT) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"h:real^1->real^1") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC [bounded, FORALL_IN_IMAGE, IN_ELIM_THM] THEN
    EXISTS_TAC (← q r"drop(integral {t | &1 <= drop t} (h:real^1->real^1))") THEN
    X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN
    MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN ASM_REWRITE_TAC [] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_TAIL THEN
      MAP_EVERY EXISTS_TAC [← q r"C:real", ← q r"c:real"] THEN ASM_REWRITE_TAC [],
      REWRITE_TAC [FORALL_LIFT, IN_ELIM_THM, LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC []]))

  let HOLOMORPHIC_ON_MELLIN_TAIL ← (do
    let lemma ← prove
     r"!f:real->complex C c.
          (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\ &0 < c /\
          (!t. &1 <= t ==> norm(f t) <= C * exp(--(c * t)))
          ==> (\w. integral {t | &1 <= drop t}
                            (\t. Cx(drop t) cpow w * f(drop t)))
              holomorphic_on (:complex)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"\w t. Cx(drop t) cpow w * (f:real->complex)(drop t)",
        ← q r"(:complex)", ← q r"{t:real^1 | &1 <= drop t}"]
       HOLOMORPHIC_ON_INTEGRAL_LOCAL) THEN
      REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC [OPEN_UNIV, IN_UNIV] THEN REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
        REWRITE_TAC [HOLOMORPHIC_ON_ID],
        GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_TAIL THEN
        MAP_EVERY EXISTS_TAC [← q r"C:real", ← q r"c:real"] THEN ASM_REWRITE_TAC [],
        X_GEN_TAC (← q r"z:complex") THEN
        MP_TAC (← SPECL [← q r"C:real", ← q r"c:real", ← q r"Re z + &1"]
          MELLIN_TAIL_MAJORANT) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"h:real^1->real^1") STRIP_ASSUME_TAC) THEN
        MAP_EVERY EXISTS_TAC
         [← q r"{w | Re w < Re z + &1}", ← q r"h:real^1->real^1"] THEN
        ASM_REWRITE_TAC [OPEN_HALFSPACE_RE_LT, IN_ELIM_THM] THEN
        CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN
        REWRITE_TAC [FORALL_LIFT, LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC [REAL_LT_IMP_LE]]))
    prove
     r"!f:real->complex C c p s.
        (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\ &0 < c /\
        (!t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        p holomorphic_on s
        ==> (\u. integral {t | &1 <= drop t}
                          (\t. Cx(drop t) cpow (p u) * f(drop t)))
            holomorphic_on s"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"p:complex->complex",
        ← q r"\w. integral {t | &1 <= drop t}
                  (\t. Cx(drop t) cpow w * (f:real->complex)(drop t))",
        ← q r"s:complex->bool", ← q r"(:complex)"] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      ASM_REWRITE_TAC [o_DEF, IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC lemma THEN
      MAP_EVERY EXISTS_TAC [← q r"C:real", ← q r"c:real"] THEN ASM_REWRITE_TAC [])))

  -- @@RETURN BEGIN
  pure { CONTINUOUS_ON_CX_DROP_CPOW, CONTINUOUS_ON_CX_DROP_CPOW_ZERO,
         HAS_INTEGRAL_CPOW_UNIT_INTERVAL, HAS_INTEGRAL_MELLIN_EXP,
         HAS_INTEGRAL_NORM_MELLIN_EXP, ABSOLUTELY_INTEGRABLE_MELLIN_EXP,
         ABSOLUTELY_INTEGRABLE_SERIES, REAL_SUMMABLE_EXP_SERIES, SUMMABLE_EXP_SERIES,
         CONTINUOUS_ON_EXP_SERIES, NORM_EXP_SERIES_BOUND, MELLIN_EXP_SERIES,
         HAS_INTEGRAL_MELLIN_EXP_SERIES, ABSOLUTELY_INTEGRABLE_MELLIN_EXP_SERIES,
         MELLIN_TAIL_MAJORANT, ABSOLUTELY_INTEGRABLE_MELLIN_TAIL, BOUNDED_MELLIN_TAIL,
         HOLOMORPHIC_ON_MELLIN_TAIL }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The inversion t |-> 1/t between (0,1] and [1,oo); Hecke's lemma, general, -/
/- explicit, existential and self-dual forms.  (mellin.ml 766-1216)          -/
/- ------------------------------------------------------------------------- -/

structure MNB where
  -- @@FIELDS
  HAS_ABSOLUTE_INTEGRAL_INVERSION : thm
  HAS_INTEGRAL_MELLIN_INVERSION : thm
  HECKE_MELLIN_GEN : thm
  HECKE_MELLIN_EXPLICIT : thm
  HECKE_MELLIN : thm
  HECKE_MELLIN_SYMMETRIC_EXPLICIT : thm
  HECKE_MELLIN_SYMMETRIC : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMNB [HolBase] (D : MellinDeps) (BMNA : MNA) :
    ExceptT String IO MNB := do
  -- @@SCOPE BEGIN
  let { ABSOLUTELY_INTEGRABLE_MELLIN_TAIL, BOUNDED_MELLIN_TAIL,
        HAS_INTEGRAL_CPOW_UNIT_INTERVAL, HOLOMORPHIC_ON_MELLIN_TAIL, .. } := BMNA
  let { HAS_INTEGRAL_SPIKE_SET, .. } := D.qintegration
  let { HAS_REAL_VECTOR_DERIVATIVE_AT, .. } := D.gm.ky.mt.rzl
  let { HAS_REAL_DERIVATIVE_INV_BASIC, .. } := D.gm.ky.mt.rzo
  let { CPOW_ADD, CPOW_EQ_0, CPOW_N, CPOW_NEG, CPOW_SUB, .. } := D.gm.ky.mt.ra.tso
  let { CPOW_CX_INV, .. } := D.gm.ky.mt.ra.tsag
  let { CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET,
        HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1, LEBESGUE_MEASURABLE_CLOSED,
        LEBESGUE_MEASURABLE_OPEN, .. } := D.gm.ky.mt.ra.qmeasure
  let { HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_MUL,
        HOLOMORPHIC_ON_SUB, .. } := D.gm.ky.mt.ra.ts.knh
  let { HAS_INTEGRAL_COMPLEX_0, HAS_INTEGRAL_COMPLEX_LMUL, .. } := D.gm.ky.mt.ra.ts.kno
  let { REAL_EQ_INV2, REAL_INV_1_LE, .. } := D.gm.ky.mt.ra.ts.qsession
  let { LEBESGUE_MEASURABLE_INTER, .. } := D.gm.ky.mt.ra.ts.qmeasure
  let { complex_div, .. } := D.gm.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_ADD_SYM, COMPLEX_MUL_AC, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO,
        COMPLEX_NEG_SUB, .. } := D.gm.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_CMUL, CX_INJ, CX_INV, CX_POW, RE_CX, RE_SUB, .. } := D.gm.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.gm.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.gm.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_INV_NEG, COMPLEX_NORM_MUL, .. } := D.gm.ky.mt.ra.ts.cn.cxf
  let { INTEGRABLE_INTEGRAL, .. } := D.gm.ky.mt.ra.ts.cn.qintegration
  let { ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration1
  let { HAS_INTEGRAL_ADD, HAS_INTEGRAL_EQ, HAS_INTEGRAL_INTEGRABLE_INTEGRAL,
        HAS_INTEGRAL_SUB, HAS_INTEGRAL_UNION, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration2
  let { NEGLIGIBLE_SING, NEGLIGIBLE_SUBSET, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration3
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON, NORM_ARITH, REAL_ARITH_TAC, SET_RULE,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx
  let { HAS_VECTOR_DERIVATIVE_AT_WITHIN, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.qderivatives
  let { ARITH_EQ, EQ_IMP, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, FUN_EQ_THM, IMP_CONJ, IN_DIFF,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_INTER, IN_SING, IN_UNION, MONO_AND, MONO_FORALL, REAL_ABS_INV,
        REAL_ABS_NEG, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_LE_1, REAL_LE_LMUL, REAL_LT_IMP_LE, REAL_LT_INV_EQ,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_EQ, REAL_POW2_ABS, REAL_SUB_LT, SUBSET,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_ge, real_gt, SURJECTIVE_IMAGE_EQ,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core6
  let { DROP_EQ, DROP_VEC, LIFT_DROP, LIFT_EQ, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec2
  let { NORM_POS_LE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { drop, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { CLOSED_HALFSPACE_COMPONENT_GE, CLOSED_HALFSPACE_COMPONENT_LE,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top1
  let { CONTINUOUS_ON_SUBSET, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top3
  let { IN_INTERVAL_1, OPEN_HALFSPACE_COMPONENT_GT, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top4
  let { bounded, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top5
  let { REAL_INV_INV, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qsession
  let { REAL_ABS_POW, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  -- The inversion t |-> 1/t between (0,1] and [1,oo).

  let HAS_ABSOLUTE_INTEGRAL_INVERSION ← prove
   r"!f:real^1->real^N b.
        (\t. inv(drop t pow 2) % f(lift(inv(drop t))))
        absolutely_integrable_on {t | &0 < drop t /\ drop t <= &1} /\
        integral {t | &0 < drop t /\ drop t <= &1}
                 (\t. inv(drop t pow 2) % f(lift(inv(drop t)))) = b <=>
        f absolutely_integrable_on {t | &1 <= drop t} /\
        integral {t | &1 <= drop t} f = b"
   (← do pure (
    REPEAT GEN_TAC THEN
    MP_TAC (← ISPECL [← q r"f:real^1->real^N", ← q r"\x:real^1. lift(inv(drop x))",
                      ← q r"\x:real. --inv(x pow 2)",
                      ← q r"{t:real^1 | &0 < drop t /\ drop t <= &1}", ← q r"b:real^N"]
      HAS_ABSOLUTE_INTEGRAL_CHANGE_OF_VARIABLES_1) THEN
    REWRITE_TAC [REAL_ABS_NEG, REAL_ABS_INV, REAL_ABS_POW, REAL_POW2_ABS] THEN
    SUBGOAL_THEN
     (← q r"IMAGE (\x. lift(inv(drop x))) {t | &0 < drop t /\ drop t <= &1} =
      {t | &1 <= drop t}")
    SUBST1_TAC THENL
     [MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
      REWRITE_TAC [IN_ELIM_THM, LIFT_DROP] THEN CONJ_TAC THENL
       [X_GEN_TAC (← q r"y:real^1") THEN DISCH_TAC THEN
        EXISTS_TAC (← q r"lift(inv(drop y))") THEN
        REWRITE_TAC [LIFT_DROP, REAL_INV_INV],
        X_GEN_TAC (← q r"x:real^1") THEN EQ_TAC THEN STRIP_TAC THENL
         [SUBGOAL_THEN (← q r"&0 < inv(drop x)") ASSUME_TAC THENL
           [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
          CONJ_TAC THENL [ASM_MESON_TAC [REAL_LT_INV_EQ], ALL_TAC] THEN
          GEN_REWRITE_TAC LAND_CONV [← GSYM REAL_INV_INV] THEN
          MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC [],
          MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC []]],
      DISCH_THEN MATCH_MP_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC [← SET_RULE
       (← q r"{x:A | P x /\ Q x} = {x | P x} INTER {x | Q x}")] THEN
      MATCH_MP_TAC LEBESGUE_MEASURABLE_INTER THEN CONJ_TAC THENL
       [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
        REWRITE_TAC [drop, ← GSYM real_gt, OPEN_HALFSPACE_COMPONENT_GT],
        MATCH_MP_TAC LEBESGUE_MEASURABLE_CLOSED THEN
        REWRITE_TAC [drop, CLOSED_HALFSPACE_COMPONENT_LE]],
      SIMP_TAC [LIFT_EQ, REAL_EQ_INV2, DROP_EQ],
      X_GEN_TAC (← q r"x:real^1") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MP_TAC (← SPEC (← q r"drop x") HAS_REAL_DERIVATIVE_INV_BASIC) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [HAS_REAL_VECTOR_DERIVATIVE_AT, LIFT_DROP] THEN
      REWRITE_TAC [o_DEF]]))

  let HAS_INTEGRAL_MELLIN_INVERSION ← prove
   r"!h:real->complex w.
        (\t. Cx(drop t) cpow w * h(drop t))
        absolutely_integrable_on {t | &1 <= drop t}
        ==> ((\t. Cx(drop t) cpow (--w - Cx(&2)) * h(inv(drop t)))
             has_integral
             integral {t | &1 <= drop t} (\t. Cx(drop t) cpow w * h(drop t)))
            {t | &0 < drop t /\ drop t <= &1}"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\t. Cx(drop t) cpow w * (h:real->complex)(drop t)",
      ← q r"integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow w * (h:real->complex)(drop t))"]
     HAS_ABSOLUTE_INTEGRAL_INVERSION) THEN
    ASM_REWRITE_TAC [LIFT_DROP] THEN
    DISCH_THEN (MP_TAC o MATCH_MP (← MESON
     [HAS_INTEGRAL_INTEGRABLE_INTEGRAL, ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]
     (← q r"(f:real^M->real^N) absolutely_integrable_on s /\ integral s f = b
      ==> (f has_integral b) s"))) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] HAS_INTEGRAL_EQ) THEN
    X_GEN_TAC (← q r"t:real^1") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(Cx(drop t) = Cx(&0))") ASSUME_TAC THENL
     [REWRITE_TAC [CX_INJ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    ASM_SIMP_TAC [COMPLEX_CMUL, CPOW_CX_INV, REAL_LT_IMP_LE, CPOW_SUB,
                  CPOW_NEG, CPOW_N, CX_INV, CX_POW] THEN
    REWRITE_TAC [complex_div, COMPLEX_MUL_AC]))

  -- Hecke's lemma. The general form asks only for measurability on [1,oo),
  -- and gives the Mellin transforms wherever the terms with A and B allow.

  let HECKE_MELLIN_GEN ← (do
    let lemma1 ← prove
     r"!a z. (a = Cx(&0) \/ &0 < Re z)
           ==> ((\t. a * Cx(drop t) cpow (z - Cx(&1))) has_integral a / z)
               {t | &0 < drop t /\ drop t <= &1}"
     (← do pure (
      REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"a = Cx(&0)") THEN
      ASM_REWRITE_TAC [COMPLEX_MUL_LZERO, complex_div,
                       HAS_INTEGRAL_COMPLEX_0] THEN
      DISCH_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
      MATCH_MP_TAC HAS_INTEGRAL_SPIKE_SET THEN
      EXISTS_TAC (← q r"interval[vec 0:real^1,vec 1]") THEN
      ASM_SIMP_TAC [HAS_INTEGRAL_CPOW_UNIT_INTERVAL] THEN
      MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC (← q r"{vec 0:real^1}") THEN
      REWRITE_TAC [NEGLIGIBLE_SING, SUBSET, IN_UNION, IN_DIFF, IN_ELIM_THM,
                   IN_SING, IN_INTERVAL_1, ← GSYM DROP_EQ, DROP_VEC] THEN
      REAL_ARITH_TAC))
    let lemma2 ← prove
     r"!e a b tf tg x y.
          ~(e = Cx(&0))
          ==> (tg + inv e * tf) - b * x - inv e * a * y =
              inv e * ((tf + e * tg) - a * y) - b * x"
     (CONV_TAC COMPLEX_FIELD)
    let lemma3 ← prove
     r"!f g A B eps k u.
          (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\
          (\t. g(drop t)) measurable_on {t | &1 <= drop t} /\
          (?C c. &0 < c /\
                 !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
          (?C c. &0 < c /\
                 !t. &1 <= t ==> norm(g t) <= C * exp(--(c * t))) /\
          (!t. &0 < t
               ==> f t + A = eps * Cx t cpow (--Cx k) * (g(inv t) + B)) /\
          (A = Cx(&0) \/ &0 < Re u) /\ (B = Cx(&0) \/ k < Re u)
          ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) has_integral
               (integral {t | &1 <= drop t}
                         (\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) +
                eps * integral {t | &1 <= drop t}
                               (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                                    g(drop t))) -
               A / u - eps * B / (Cx k - u))
              {t | &0 <= drop t}"
     (← do pure (
      REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN (← q r"C1:real") (X_CHOOSE_THEN (← q r"c1:real") STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN (← q r"C2:real") (X_CHOOSE_THEN (← q r"c2:real") STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 (LABEL_TAC "rel")
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))) THEN
      SUBGOAL_THEN
       (← q r"!w. (\t. Cx(drop t) cpow w * (f:real->complex)(drop t))
          absolutely_integrable_on {t | &1 <= drop t}")
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_TAIL THEN
        MAP_EVERY EXISTS_TAC [← q r"C1:real", ← q r"c1:real"] THEN ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!w. (\t. Cx(drop t) cpow w * (g:real->complex)(drop t))
          absolutely_integrable_on {t | &1 <= drop t}")
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_MELLIN_TAIL THEN
        MAP_EVERY EXISTS_TAC [← q r"C2:real", ← q r"c2:real"] THEN ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      MATCH_MP_TAC HAS_INTEGRAL_SPIKE_SET THEN EXISTS_TAC
       (← q r"{t:real^1 | &0 < drop t /\ drop t <= &1} UNION {t | &1 <= drop t}") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC (← q r"{vec 0:real^1}") THEN
        REWRITE_TAC [NEGLIGIBLE_SING, SUBSET, IN_UNION, IN_DIFF, IN_ELIM_THM,
                     IN_SING, ← GSYM DROP_EQ, DROP_VEC] THEN
        REAL_ARITH_TAC,
        ALL_TAC] THEN
      ABBREV_TAC
       (← q r"tf = integral {t | &1 <= drop t}
                    (\t. Cx(drop t) cpow (u - Cx(&1)) *
                         (f:real->complex)(drop t))") THEN
      ABBREV_TAC
       (← q r"tg = integral {t | &1 <= drop t}
                    (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                         (g:real->complex)(drop t))") THEN
      SUBGOAL_THEN
       (← q r"(tf + eps * tg) - A / u - eps * B / (Cx k - u) =
        ((eps * tg + eps * B / (u - Cx k)) - A / u) + tf")
      SUBST1_TAC THENL
       [SUBGOAL_THEN (← q r"inv(u - Cx k) = --inv(Cx k - u)")
         (fun th => REWRITE_TAC [complex_div, th])
        THENL
         [REWRITE_TAC [← GSYM COMPLEX_INV_NEG, COMPLEX_NEG_SUB],
          CONV_TAC COMPLEX_RING],
        ALL_TAC] THEN
      MATCH_MP_TAC HAS_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL
       [ALL_TAC,
        EXPAND_TAC "tf" THEN MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN
        ASM_SIMP_TAC [ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE],
        MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC (← q r"{vec 1:real^1}") THEN
        REWRITE_TAC [NEGLIGIBLE_SING, SUBSET, IN_INTER, IN_ELIM_THM,
                     IN_SING, ← GSYM DROP_EQ, DROP_VEC] THEN
        REAL_ARITH_TAC] THEN
      MATCH_MP_TAC HAS_INTEGRAL_EQ THEN EXISTS_TAC
       (← q r"\t. (eps * Cx(drop t) cpow (u - Cx k - Cx(&1)) *
                 (g:real->complex)(inv(drop t)) +
           eps * B * Cx(drop t) cpow (u - Cx k - Cx(&1))) -
          A * Cx(drop t) cpow (u - Cx(&1))") THEN
      CONJ_TAC THENL
       [X_GEN_TAC (← q r"t:real^1") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
        REMOVE_THEN "rel" (MP_TAC o SPEC (← q r"drop t")) THEN ASM_REWRITE_TAC [] THEN
        DISCH_THEN (SUBST1_TAC o MATCH_MP (← ExceptT.mk (COMPLEX_RING
         (← q r"f + A:complex = e ==> f = e - A")))) THEN
        SUBGOAL_THEN
         (← q r"Cx(drop t) cpow (u - Cx k - Cx(&1)) =
          Cx(drop t) cpow (u - Cx(&1)) * Cx(drop t) cpow (--Cx k)")
        SUBST1_TAC THENL
         [REWRITE_TAC [← GSYM CPOW_ADD] THEN AP_TERM_TAC THEN
          CONV_TAC COMPLEX_RING,
          CONV_TAC COMPLEX_RING],
        ALL_TAC] THEN
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THEN
        MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THENL
         [MP_TAC (← ISPECL [← q r"g:real->complex", ← q r"Cx k - u - Cx(&1)"]
            HAS_INTEGRAL_MELLIN_INVERSION) THEN
          ASM_REWRITE_TAC [← ExceptT.mk (COMPLEX_RING
           (← q r"--(Cx k - u - Cx(&1)) - Cx(&2) = u - Cx k - Cx(&1)"))],
          MATCH_MP_TAC lemma1 THEN
          ASM_REWRITE_TAC [RE_SUB, RE_CX, REAL_SUB_LT]],
        MATCH_MP_TAC lemma1 THEN ASM_REWRITE_TAC []]))
    prove
     r"!f g A B eps k X.
        ~(eps = Cx(&0)) /\
        (\t. f(drop t)) measurable_on {t | &1 <= drop t} /\
        (\t. g(drop t)) measurable_on {t | &1 <= drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(g t) <= C * exp(--(c * t))) /\
        (!t. &0 < t
             ==> f t + A = eps * Cx t cpow (--Cx k) * (g(inv t) + B)) /\
        (!u. X u =
             integral {t | &1 <= drop t}
                      (\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) +
             eps * integral {t | &1 <= drop t}
                            (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                                 g(drop t)))
        ==> X holomorphic_on (:complex) /\
            (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
            (!u. (A = Cx(&0) \/ &0 < Re u) /\ (B = Cx(&0) \/ k < Re u)
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                      has_integral X u - A / u - eps * B / (Cx k - u))
                     {t | &0 <= drop t}) /\
            (!u. (B = Cx(&0) \/ &0 < Re u) /\ (A = Cx(&0) \/ k < Re u)
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * g(drop t))
                      has_integral
                      inv eps * (X(Cx k - u) - A / (Cx k - u)) - B / u)
                     {t | &0 <= drop t})"
     (← do pure (
      REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN (← q r"C1:real") (X_CHOOSE_THEN (← q r"c1:real") STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2
         (X_CHOOSE_THEN (← q r"C2:real") (X_CHOOSE_THEN (← q r"c2:real") STRIP_ASSUME_TAC))
       (CONJUNCTS_THEN2 (LABEL_TAC "rel") (LABEL_TAC "X"))))))) THEN
      REPEAT CONJ_TAC THENL
       [SUBGOAL_THEN
         (← q r"X = \u. integral {t | &1 <= drop t}
                (\t. Cx(drop t) cpow (u - Cx(&1)) *
                     (f:real->complex)(drop t)) +
              eps * integral {t | &1 <= drop t}
                (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                     (g:real->complex)(drop t))")
        SUBST1_TAC THENL [ASM_REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
         [ALL_TAC,
          MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
          REWRITE_TAC [HOLOMORPHIC_ON_CONST]] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MELLIN_TAIL THENL
         [MAP_EVERY EXISTS_TAC [← q r"C1:real", ← q r"c1:real"],
          MAP_EVERY EXISTS_TAC [← q r"C2:real", ← q r"c2:real"]] THEN
        ASM_SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_CONST],
        MAP_EVERY X_GEN_TAC [← q r"a:real", ← q r"b:real"] THEN
        MP_TAC (← ISPECL [← q r"f:real->complex", ← q r"C1:real", ← q r"c1:real", ← q r"b - &1"]
          BOUNDED_MELLIN_TAIL) THEN
        MP_TAC (← ISPECL [← q r"g:real->complex", ← q r"C2:real", ← q r"c2:real", ← q r"k - a - &1"]
          BOUNDED_MELLIN_TAIL) THEN
        ASM_REWRITE_TAC [bounded, FORALL_IN_IMAGE, IN_ELIM_THM] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"M2:real") (LABEL_TAC "g")) THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"M1:real") (LABEL_TAC "f")) THEN
        EXISTS_TAC (← q r"M1 + norm(eps:complex) * M2") THEN
        X_GEN_TAC (← q r"u:complex") THEN STRIP_TAC THEN
        MATCH_MP_TAC (← NORM_ARITH
         (← q r"norm(x:complex) <= a /\ norm y <= b ==> norm(x + y) <= a + b")) THEN
        REWRITE_TAC [COMPLEX_NORM_MUL] THEN CONJ_TAC THENL
         [REMOVE_THEN "f" MATCH_MP_TAC,
          MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE] THEN
          REMOVE_THEN "g" MATCH_MP_TAC] THEN
        REWRITE_TAC [RE_SUB, RE_CX] THEN ASM_REAL_ARITH_TAC,
        X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
         [MAP_EVERY EXISTS_TAC [← q r"C1:real", ← q r"c1:real"],
          MAP_EVERY EXISTS_TAC [← q r"C2:real", ← q r"c2:real"]] THEN
        ASM_REWRITE_TAC [],
        X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
        MP_TAC (← ISPECL
         [← q r"g:real->complex", ← q r"f:real->complex", ← q r"B:complex", ← q r"A:complex",
          ← q r"inv eps:complex", ← q r"k:real", ← q r"u:complex"] lemma3) THEN
        ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [MAP_EVERY EXISTS_TAC [← q r"C2:real", ← q r"c2:real"] THEN ASM_REWRITE_TAC [],
            MAP_EVERY EXISTS_TAC [← q r"C1:real", ← q r"c1:real"] THEN ASM_REWRITE_TAC [],
            X_GEN_TAC (← q r"t:real") THEN DISCH_TAC THEN
            SUBGOAL_THEN
             (← q r"f(inv t) + A = eps * inv(Cx t cpow (--Cx k)) * (g t + B)")
            MP_TAC THENL
             [REMOVE_THEN "rel" (MP_TAC o SPEC (← q r"inv(t:real)")) THEN
              ASM_SIMP_TAC [REAL_LT_INV_EQ, REAL_INV_INV, CPOW_CX_INV,
                            REAL_LT_IMP_LE],
              ALL_TAC] THEN
            SUBGOAL_THEN (← q r"~(Cx t cpow (--Cx k) = Cx(&0))") MP_TAC THENL
             [REWRITE_TAC [CPOW_EQ_0, CX_INJ] THEN ASM_REAL_ARITH_TAC,
              ALL_TAC] THEN
            UNDISCH_TAC (← q r"~(eps = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD],
          ALL_TAC] THEN
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC [← ExceptT.mk (COMPLEX_RING
         (← q r"Cx k - (Cx k - u) - Cx(&1) = u - Cx(&1)"))] THEN
        REWRITE_TAC [complex_div] THEN MATCH_MP_TAC lemma2 THEN
        ASM_REWRITE_TAC []])))

  -- Hecke's lemma for continuous functions, with X given explicitly, with X
  -- existentially quantified, and in the self-dual case.

  let HECKE_MELLIN_EXPLICIT ← (do
    let lemma ← prove
     r"!f:real->complex.
          (\t. f(drop t)) continuous_on {t | &0 < drop t}
          ==> (\t. f(drop t)) measurable_on {t | &1 <= drop t}"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_CLOSED_SUBSET THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
          CONTINUOUS_ON_SUBSET)) THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
        REWRITE_TAC [drop, ← GSYM real_ge, CLOSED_HALFSPACE_COMPONENT_GE]]))
    prove
     r"!f g A B eps k X.
        &0 < k /\ ~(eps = Cx(&0)) /\
        (\t. f(drop t)) continuous_on {t | &0 < drop t} /\
        (\t. g(drop t)) continuous_on {t | &0 < drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(g t) <= C * exp(--(c * t))) /\
        (!t. &0 < t
             ==> f t + A = eps * Cx t cpow (--Cx k) * (g(inv t) + B)) /\
        (!u. X u =
             integral {t | &1 <= drop t}
                      (\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) +
             eps * integral {t | &1 <= drop t}
                            (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                                 g(drop t)))
        ==> X holomorphic_on (:complex) /\
            (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
            (!u. k < Re u
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                      has_integral X u - A / u - eps * B / (Cx k - u))
                     {t | &0 <= drop t}) /\
            (!u. k < Re u
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * g(drop t))
                      has_integral
                      inv eps * (X(Cx k - u) - A / (Cx k - u)) - B / u)
                     {t | &0 <= drop t})"
     (← do pure (
      REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP lemma)
       (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP lemma) ASSUME_TAC)))) THEN
      MP_TAC (← ISPECL
       [← q r"f:real->complex", ← q r"g:real->complex", ← q r"A:complex", ← q r"B:complex",
        ← q r"eps:complex", ← q r"k:real", ← q r"X:complex->complex"] HECKE_MELLIN_GEN) THEN
      ASM_REWRITE_TAC [] THEN
      REPEAT (MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
       [REWRITE_TAC [], ALL_TAC]) THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"u:complex") THEN
      DISCH_THEN (fun th => DISCH_TAC THEN MATCH_MP_TAC th) THEN
      CONJ_TAC THEN DISJ2_TAC THEN ASM_REAL_ARITH_TAC)))

  let HECKE_MELLIN ← prove
   r"!f g A B eps k.
        &0 < k /\ ~(eps = Cx(&0)) /\
        (\t. f(drop t)) continuous_on {t | &0 < drop t} /\
        (\t. g(drop t)) continuous_on {t | &0 < drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(g t) <= C * exp(--(c * t))) /\
        (!t. &0 < t
             ==> f t + A = eps * Cx t cpow (--Cx k) * (g(inv t) + B))
        ==> ?X. X holomorphic_on (:complex) /\
                (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
                (!u. k < Re u
                     ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                          has_integral X u - A / u - eps * B / (Cx k - u))
                         {t | &0 <= drop t}) /\
                (!u. k < Re u
                     ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * g(drop t))
                          has_integral
                          inv eps * (X(Cx k - u) - A / (Cx k - u)) - B / u)
                         {t | &0 <= drop t})"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC
     (← q r"X = \u. integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (u - Cx(&1)) * (f:real->complex)(drop t)) +
            eps * integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                   (g:real->complex)(drop t))") THEN
    EXISTS_TAC (← q r"X:complex->complex") THEN
    MATCH_MP_TAC HECKE_MELLIN_EXPLICIT THEN ASM_REWRITE_TAC [] THEN
    EXPAND_TAC "X" THEN REWRITE_TAC []))

  let HECKE_MELLIN_SYMMETRIC_EXPLICIT ← prove
   r"!f A k X.
        &0 < k /\
        (\t. f(drop t)) continuous_on {t | &0 < drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (!t. &0 < t ==> f t + A = Cx t cpow (--Cx k) * (f(inv t) + A)) /\
        (!u. X u =
             integral {t | &1 <= drop t}
                      (\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t)) +
             integral {t | &1 <= drop t}
                      (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) * f(drop t)))
        ==> X holomorphic_on (:complex) /\
            (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
            (!u. X(Cx k - u) = X u) /\
            (!u. k < Re u
                 ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                      has_integral X u - A / u - A / (Cx k - u))
                     {t | &0 <= drop t})"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"f:real->complex", ← q r"f:real->complex", ← q r"A:complex", ← q r"A:complex",
      ← q r"Cx(&1)", ← q r"k:real", ← q r"X:complex->complex"] HECKE_MELLIN_EXPLICIT) THEN
    REWRITE_TAC [COMPLEX_MUL_LID, CX_INJ, REAL_OF_NUM_EQ, ARITH_EQ] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [] THEN
      MAP_EVERY EXISTS_TAC [← q r"C:real", ← q r"c:real"] THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN
    REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx k - (Cx k - u) - Cx(&1) = u - Cx(&1)"))] THEN
    MATCH_ACCEPT_TAC COMPLEX_ADD_SYM))

  let HECKE_MELLIN_SYMMETRIC ← prove
   r"!f A k.
        &0 < k /\
        (\t. f(drop t)) continuous_on {t | &0 < drop t} /\
        (?C c. &0 < c /\ !t. &1 <= t ==> norm(f t) <= C * exp(--(c * t))) /\
        (!t. &0 < t ==> f t + A = Cx t cpow (--Cx k) * (f(inv t) + A))
        ==> ?X. X holomorphic_on (:complex) /\
                (!a b. bounded (IMAGE X {u | a <= Re u /\ Re u <= b})) /\
                (!u. X(Cx k - u) = X u) /\
                (!u. k < Re u
                     ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) * f(drop t))
                          has_integral X u - A / u - A / (Cx k - u))
                         {t | &0 <= drop t})"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    ABBREV_TAC
     (← q r"X = \u. integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (u - Cx(&1)) * (f:real->complex)(drop t)) +
            integral {t | &1 <= drop t}
              (\t. Cx(drop t) cpow (Cx k - u - Cx(&1)) *
                   (f:real->complex)(drop t))") THEN
    EXISTS_TAC (← q r"X:complex->complex") THEN
    MATCH_MP_TAC HECKE_MELLIN_SYMMETRIC_EXPLICIT THEN ASM_REWRITE_TAC [] THEN
    EXPAND_TAC "X" THEN REWRITE_TAC []))

  -- @@RETURN BEGIN
  pure { HAS_ABSOLUTE_INTEGRAL_INVERSION, HAS_INTEGRAL_MELLIN_INVERSION, HECKE_MELLIN_GEN,
         HECKE_MELLIN_EXPLICIT, HECKE_MELLIN, HECKE_MELLIN_SYMMETRIC_EXPLICIT,
         HECKE_MELLIN_SYMMETRIC }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The gamma function in vertical strips; moving a vertical line of          -/
/- integration across poles.  (mellin.ml 1217-1930)                          -/
/- ------------------------------------------------------------------------- -/

structure MNC where
  -- @@FIELDS
  NORM_CGAMMA_LE_GAMMA : thm
  NORM_CGAMMA_VERTICAL_STRIP : thm
  NORM_CGAMMA_IM_POW_2 : thm
  CGAMMA_DECAY_VERTICAL_STRIP_POS : thm
  CGAMMA_DECAY_VERTICAL_STRIP : thm
  CGAMMA_DECAY_VERTICAL_LINE : thm
  VERTICAL_LINE_INTEGRAL_SHIFT_GEN : thm
  VERTICAL_LINE_INTEGRAL_SHIFT : thm
  VERTICAL_LINE_INTEGRAL_SHIFT_POLE : thm
  VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE : thm
  VERTICAL_LINE_INTEGRAL_SHIFT_POLES : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMNC [HolBase] (D : MellinDeps) (BMNA : MNA) :
    ExceptT String IO MNC := do
  -- @@SCOPE BEGIN
  let { HAS_INTEGRAL_MELLIN_EXP, HAS_INTEGRAL_NORM_MELLIN_EXP, .. } := BMNA
  let { CGAMMA_RECURRENCE, CONTINUOUS_ON_CGAMMA, .. } := D.gmc
  let { GAMMA_CONVEX_BOUND, NORM_CGAMMA_SHIFT_LE, .. } := D.gmk
  let { HAS_PATH_INTEGRAL_VERTICAL_LINEPATH, IN_INTERVAL_CX_II, IN_SEGMENT_RE_IM,
        RECTANGLE_PATH, WINDING_NUMBER_RECTANGLE, .. } := D.kych
  let { CONTINUOUS_WITHIN_OPEN_IN, .. } := D.qtopology
  let { HAS_INTEGRAL_NORM_BOUND_INTEGRAL_COMPONENT, LIM_INTEGRAL_UNIV_1,
        .. } := D.qintegration
  let { OPEN_VERTICAL_STRIP, .. } := D.qcanal
  let { HAS_PATH_INTEGRAL_INTEGRABLE, HAS_PATH_INTEGRAL_INTEGRAL, PATH_INTEGRAL_UNIQUE,
        .. } := D.gm.kyc
  let { PATH_INTEGRABLE_JOIN, PATH_INTEGRAL_JOIN, VALID_PATH_JOIN, .. } := D.gm.kyd
  let { VALID_PATH_LINEPATH, .. } := D.gm.kye
  let { HAS_PATH_INTEGRAL_ADD, HAS_PATH_INTEGRAL_BOUND_LINEPATH, HAS_PATH_INTEGRAL_EQ,
        HAS_PATH_INTEGRAL_REVERSE_LINEPATH, HAS_PATH_INTEGRAL_VSUM, .. } := D.gm.kyg
  let { CAUCHY_THEOREM_CONVEX, .. } := D.gm.kyl
  let { CAUCHY_INTEGRAL_FORMULA_CONVEX, NO_ISOLATED_SINGULARITY, .. } := D.gm.kyak
  let { LIM_TRANSFORM_AT, .. } := D.gm.ky.qtopology
  let { CEXP_0, .. } := D.gm.ky.mt.ra.tsa
  let { CLOG_1, .. } := D.gm.ky.mt.ra.tsn
  let { cpow, .. } := D.gm.ky.mt.ra.tso
  let { RPOW_ONE, .. } := D.gm.ky.mt.ra.tsab
  let { CONTINUOUS_ON_COMPLEX_MUL, .. } := D.gm.ky.mt.ra.ts.knc
  let { HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT, .. } := D.gm.ky.mt.ra.ts.kne
  let { COMPLEX_DIFFERENTIABLE_CONST, HOLOMORPHIC_TRANSFORM, .. } := D.gm.ky.mt.ra.ts.kng
  let { HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_SUB,
        .. } := D.gm.ky.mt.ra.ts.knh
  let { REAL_POW_1_LE, .. } := D.gm.ky.mt.ra.ts.qsession
  let { IM, RE, .. } := D.gm.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_ADD_ASSOC, COMPLEX_ADD_LID, COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID,
        COMPLEX_MUL_RZERO, .. } := D.gm.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_NORM_II, COMPLEX_TRAD, CX_ADD, CX_INJ, CX_MUL, CX_SUB,
        IM_ADD, IM_CX, RE_ADD, RE_CX, .. } := D.gm.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.gm.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.gm.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_DIV_1, COMPLEX_NORM_MUL, .. } := D.gm.ky.mt.ra.ts.cn.cxf
  let { COMPLEX_NORM_GE_RE_IM, .. } := D.gm.ky.mt.ra.ts.cn.cxg
  let { VSUM_COMPLEX_LMUL, .. } := D.gm.ky.mt.ra.ts.cn.cxi
  let { HAS_INTEGRAL_INTEGRAL, INTEGRABLE_ON_SUBINTERVAL,
        .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration2
  let { ASM_REAL_ARITH_TAC, NORM_ARITH, REAL_ARITH, REAL_ARITH_TAC, SET_RULE, SET_TAC,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx
  let { ARITH_EQ, DIFF_EMPTY, DIMINDEX_1, ETA_AX, FINITE_EMPTY, FINITE_IMAGE, FINITE_SING,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, IMP_CONJ, IN_DELETE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, LE_REFL, MONO_EXISTS, REAL_ABS_POS, REAL_ADD_RID, REAL_ARCH_SIMPLE,
        REAL_DIV_1, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_LMUL, REAL_LE_MUL2, REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LE_TRANS, REAL_LT_01, REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_LDIV_EQ,
        REAL_LT_LMUL, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LID, REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_POW2_ABS, REAL_POW_2, SUBSET,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core5
  let { SUBSET_UNIV, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core6
  let { DIST_NZ, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec1
  let { LIFT_DROP, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec2
  let { NORM_POS_LE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { dist, drop, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { TRIVIAL_LIMIT_SEQUENTIALLY, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.met
  let { COMPACT_CONTINUOUS_IMAGE, COMPACT_IMP_BOUNDED, COMPACT_INTERVAL,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top2
  let { CONTINUOUS_ON_CONST, CONTINUOUS_ON_EQ, CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN,
        CONTINUOUS_ON_ID, CONTINUOUS_ON_SUB, CONTINUOUS_ON_SUBSET, FINITE_IMP_BOUNDED,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top3
  let { INTERIOR_CLOSED_INTERVAL, LIM_SEQUENTIALLY, LIM_SUB, LIM_UNIQUE,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top4
  let { bounded, OPEN_IN_REFL, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top5
  let { CONTINUOUS_AT, CONTINUOUS_AT_WITHIN, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qtopology1
  let { CONVEX_INTERVAL, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.qconvex
  let { PATHFINISH_JOIN, PATHFINISH_LINEPATH, PATHSTART_JOIN, PATHSTART_LINEPATH,
        .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.qpaths2
  let { OPEN_IN_DELETE, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.pt.qtop
  -- @@SCOPE END

  -- The gamma function in vertical strips: |Gamma(z)| <= Gamma(Re z) for Re z
  -- > 0 (from Euler's integral), and decay like 1 / (1 + Im(z)^2), also on
  -- the vertical lines that avoid the poles.

  let NORM_CGAMMA_LE_GAMMA ← prove
   r"!z. &0 < Re z ==> norm(cgamma z) <= gamma(Re z)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\t. Cx(drop t) cpow (z - Cx(&1)) * cexp(--Cx(&1 * drop t))",
      ← q r"\t. lift(norm(Cx(drop t) cpow (z - Cx(&1)) *
                   cexp(--Cx(&1 * drop t))))",
      ← q r"{t:real^1 | &0 <= drop t}", ← q r"cgamma z / Cx(&1) cpow z",
      ← q r"lift(gamma(Re z) / &1 rpow Re z)", ← q r"1"]
     HAS_INTEGRAL_NORM_BOUND_INTEGRAL_COMPONENT) THEN
    ASM_SIMP_TAC [HAS_INTEGRAL_MELLIN_EXP, HAS_INTEGRAL_NORM_MELLIN_EXP,
                  REAL_LT_01, DIMINDEX_1, LE_REFL, ← GSYM drop, LIFT_DROP,
                  REAL_LE_REFL, RPOW_ONE, REAL_DIV_1] THEN
    REWRITE_TAC [cpow, CX_INJ, REAL_OF_NUM_EQ, ARITH_EQ, CLOG_1,
                 COMPLEX_MUL_RZERO, CEXP_0, COMPLEX_DIV_1]))

  let NORM_CGAMMA_VERTICAL_STRIP ← prove
   r"!a b z. &0 < a /\ a <= Re z /\ Re z <= b
           ==> norm(cgamma z) <= gamma a + gamma b"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"gamma(Re z)") THEN CONJ_TAC THENL
     [MATCH_MP_TAC NORM_CGAMMA_LE_GAMMA THEN ASM_REAL_ARITH_TAC,
      MATCH_MP_TAC GAMMA_CONVEX_BOUND THEN ASM_REWRITE_TAC []]))

  let NORM_CGAMMA_IM_POW_2 ← prove
   r"!z. &0 < Re z
       ==> norm(cgamma z) * (&1 + Im z pow 2)
           <= gamma(Re z) + gamma(Re z + &2)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"z:complex") NORM_CGAMMA_LE_GAMMA) THEN
    MP_TAC (← SPEC (← q r"z + Cx(&2)") NORM_CGAMMA_LE_GAMMA) THEN
    ASM_REWRITE_TAC [RE_ADD, RE_CX] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN (← q r"cgamma(z + Cx(&2)) = z * (z + Cx(&1)) * cgamma z")
    SUBST1_TAC THENL
     [SUBGOAL_THEN (← q r"~(z = Cx(&0)) /\ ~(z + Cx(&1) = Cx(&0))") STRIP_ASSUME_TAC
      THENL
       [CONJ_TAC THEN DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
        REWRITE_TAC [RE_ADD, RE_CX] THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"z + Cx(&2) = (z + Cx(&1)) + Cx(&1)") SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM COMPLEX_ADD_ASSOC, ← GSYM CX_ADD,
                     ← REAL_ARITH (← q r"&1 + &1 = &2")],
        ALL_TAC] THEN
      ASM_REWRITE_TAC [CGAMMA_RECURRENCE] THEN CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    REWRITE_TAC [COMPLEX_NORM_MUL] THEN
    SUBGOAL_THEN (← q r"Im z pow 2 <= norm z * norm(z + Cx(&1))") ASSUME_TAC THENL
     [ONCE_REWRITE_TAC [← GSYM REAL_POW2_ABS] THEN REWRITE_TAC [REAL_POW_2] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN
      REWRITE_TAC [COMPLEX_NORM_GE_RE_IM] THEN
      MP_TAC (← SPEC (← q r"z + Cx(&1)") COMPLEX_NORM_GE_RE_IM) THEN
      SIMP_TAC [IM_ADD, IM_CX, REAL_ADD_RID],
      ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"norm(cgamma z)", ← q r"Im z pow 2",
                     ← q r"norm(z:complex) * norm(z + Cx(&1))"] REAL_LE_LMUL) THEN
    ASM_REWRITE_TAC [NORM_POS_LE] THEN REAL_ARITH_TAC))

  let CGAMMA_DECAY_VERTICAL_STRIP_POS ← prove
   r"!a b. &0 < a
         ==> ?C. !z. a <= Re z /\ Re z <= b
                     ==> norm(cgamma z) * (&1 + Im z pow 2) <= C"
   (← do pure (
    REPEAT STRIP_TAC THEN
    EXISTS_TAC (← q r"(gamma a + gamma b) + (gamma(a + &2) + gamma(b + &2))") THEN
    X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"z:complex") NORM_CGAMMA_IM_POW_2) THEN
    MP_TAC (← SPECL [← q r"a:real", ← q r"b:real", ← q r"Re z"] GAMMA_CONVEX_BOUND) THEN
    MP_TAC (← SPECL [← q r"a + &2", ← q r"b + &2", ← q r"Re z + &2"] GAMMA_CONVEX_BOUND) THEN
    ASM_REAL_ARITH_TAC))

  let CGAMMA_DECAY_VERTICAL_STRIP ← prove
   r"!a b. ?C. !z. a <= Re z /\ Re z <= b /\ &1 <= abs(Im z)
                 ==> norm(cgamma z) * (&1 + Im z pow 2) <= C"
   (← do pure (
    REPEAT GEN_TAC THEN
    X_CHOOSE_TAC (← q r"N:num") (← SPEC (← q r"&1 - a") REAL_ARCH_SIMPLE) THEN
    MP_TAC (← SPECL [← q r"a + &N", ← q r"b + &N"] CGAMMA_DECAY_VERTICAL_STRIP_POS) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"C:real") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z + Cx(&N)")) THEN
    REWRITE_TAC [RE_ADD, IM_ADD, RE_CX, IM_CX, REAL_ADD_RID] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"x <= y ==> y <= c ==> x <= c")) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [NORM_CGAMMA_SHIFT_LE] THEN
    MP_TAC (← SPEC (← q r"Im z") REAL_LE_POW_2) THEN REAL_ARITH_TAC))

  let CGAMMA_DECAY_VERTICAL_LINE ← prove
   r"!x. (!n. ~(x + &n = &0))
       ==> ?C. !z. Re z = x ==> norm(cgamma z) * (&1 + Im z pow 2) <= C"
   (← do
    let cC ← q r"C:real"
    let cB ← q r"B:real"
    pure (
    REPEAT STRIP_TAC THEN
    X_CHOOSE_TAC (← q r"C:real")
     (← SPECL [← q r"x:real", ← q r"x:real"] CGAMMA_DECAY_VERTICAL_STRIP) THEN
    MP_TAC (← ISPECL
     [← q r"cgamma", ← q r"interval[Cx x + ii * Cx(--(&1)),Cx x + ii * Cx(&1)]"]
     COMPACT_CONTINUOUS_IMAGE) THEN
    REWRITE_TAC [COMPACT_INTERVAL] THEN ANTS_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_CGAMMA THEN
      REWRITE_TAC [SUBSET, IN_INTERVAL_CX_II, IN_ELIM_THM] THEN
      X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN REWRITE_TAC [RE_ADD, RE_CX] THEN
      SUBGOAL_THEN (← q r"Re z = x") SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC []],
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC [bounded, FORALL_IN_IMAGE, IN_INTERVAL_CX_II] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"B:real")) THEN
    EXISTS_TAC (← q r"abs C + &2 * abs B") THEN X_GEN_TAC (← q r"z:complex") THEN
    DISCH_TAC THEN
    DISJ_CASES_TAC (← REAL_ARITH (← q r"&1 <= abs(Im z) \/ abs(Im z) <= &1")) THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex") o
        check (fun th => HolCore.Lib.can (HolCore.Basics.find_term (fun t => t == cC)) (concl th))) THEN
      ASM_REWRITE_TAC [REAL_LE_REFL] THEN REAL_ARITH_TAC,
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex") o
        check (fun th => HolCore.Lib.can (HolCore.Basics.find_term (fun t => t == cB)) (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, DISCH_TAC] THEN
      MATCH_MP_TAC (← REAL_ARITH
       (← q r"x * y <= abs B * &2 ==> x * y <= abs C + &2 * abs B")) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [NORM_POS_LE] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC,
        MP_TAC (← SPEC (← q r"Im z") REAL_LE_POW_2) THEN REAL_ARITH_TAC,
        MATCH_MP_TAC (← REAL_ARITH (← q r"x <= &1 ==> &1 + x <= &2")) THEN
        ONCE_REWRITE_TAC [← GSYM REAL_POW2_ABS] THEN
        MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC [REAL_ABS_POS]]]))

  -- The general principle of moving a vertical line: if the integrals of f
  -- around the rectangles with corners a -+ i y and b +- i y are 2 pi i r for
  -- all large y, the integrals of f along the lines Re s = b and Re s = a
  -- differ by 2 pi r. Then the cases of Cauchy's theorem and of simple poles.

  let VERTICAL_LINE_INTEGRAL_SHIFT_GEN ← (do
    let lemma1 ← prove
     r"!f p q r s c.
        (f has_path_integral c)
        (linepath(p,q) ++ linepath(q,r) ++ linepath(r,s) ++ linepath(s,p))
        ==> f path_integrable_on linepath(p,q) /\
            f path_integrable_on linepath(q,r) /\
            f path_integrable_on linepath(r,s) /\
            f path_integrable_on linepath(s,p) /\
            path_integral (linepath(p,q)) f + path_integral (linepath(q,r)) f +
            path_integral (linepath(r,s)) f + path_integral (linepath(s,p)) f =
            c"
     (← do pure (
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_ASSUM (MP_TAC o MATCH_MP HAS_PATH_INTEGRAL_INTEGRABLE) THEN
      FIRST_X_ASSUM (SUBST1_TAC o SYM o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
      SIMP_TAC [PATH_INTEGRABLE_JOIN, VALID_PATH_JOIN, VALID_PATH_LINEPATH,
                PATHSTART_JOIN, PATHFINISH_JOIN, PATHSTART_LINEPATH,
                PATHFINISH_LINEPATH] THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC [PATH_INTEGRAL_JOIN, PATH_INTEGRABLE_JOIN, VALID_PATH_JOIN,
                    VALID_PATH_LINEPATH, PATHSTART_JOIN, PATHFINISH_JOIN,
                    PATHSTART_LINEPATH, PATHFINISH_LINEPATH]))
    let lemma2 ← prove
     r"(!f a b y e.
        a <= b /\ &0 < e /\
        (!s. a <= Re s /\ Re s <= b /\ Im s = y ==> norm(f s) < e) /\
        f path_integrable_on linepath(Cx a + ii * Cx y,Cx b + ii * Cx y)
        ==> norm(path_integral
                  (linepath(Cx a + ii * Cx y,Cx b + ii * Cx y)) f)
            <= e * (b - a)) /\
     (!f a b y e.
        a <= b /\ &0 < e /\
        (!s. a <= Re s /\ Re s <= b /\ Im s = y ==> norm(f s) < e) /\
        f path_integrable_on linepath(Cx b + ii * Cx y,Cx a + ii * Cx y)
        ==> norm(path_integral
                  (linepath(Cx b + ii * Cx y,Cx a + ii * Cx y)) f)
            <= e * (b - a))"
     (← do pure (
      CONJ_TAC THEN
      REPEAT STRIP_TAC THENL
       [SUBGOAL_THEN
         (← q r"b - a = norm((Cx b + ii * Cx y) - (Cx a + ii * Cx y))")
        SUBST1_TAC,
        SUBGOAL_THEN
         (← q r"b - a = norm((Cx a + ii * Cx y) - (Cx b + ii * Cx y))")
        SUBST1_TAC] THEN
      TRY (REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"(x + z) - (w + z):complex = x - w")),
                        ← GSYM CX_SUB, COMPLEX_NORM_CX] THEN
          ASM_REAL_ARITH_TAC) THEN
      MATCH_MP_TAC HAS_PATH_INTEGRAL_BOUND_LINEPATH THEN
      EXISTS_TAC (← q r"f:complex->complex") THEN
      ASM_SIMP_TAC [HAS_PATH_INTEGRAL_INTEGRAL, REAL_LT_IMP_LE] THEN
      X_GEN_TAC (← q r"z:complex") THEN
      DISCH_THEN (MP_TAC o MATCH_MP IN_SEGMENT_RE_IM) THEN
      REWRITE_TAC [← GSYM COMPLEX_TRAD, RE, IM] THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC))
    prove
     r"!f a b r.
        a <= b /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e) /\
        (?h. !y. h <= y
                 ==> (f has_path_integral Cx(&2 * pi) * ii * r)
                     (linepath(Cx a + ii * Cx(--y),Cx b + ii * Cx(--y)) ++
                      linepath(Cx b + ii * Cx(--y),Cx b + ii * Cx y) ++
                      linepath(Cx b + ii * Cx y,Cx a + ii * Cx y) ++
                      linepath(Cx a + ii * Cx y,Cx a + ii * Cx(--y))))
        ==> integral (:real^1) (\t. f(Cx b + ii * Cx(drop t))) -
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            Cx(&2 * pi) * r"
     (← do pure (
      REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "ia")
       (CONJUNCTS_THEN2 (LABEL_TAC "ib") (CONJUNCTS_THEN2 (LABEL_TAC "dec")
         (X_CHOOSE_THEN (← q r"h0:real") (LABEL_TAC "rect")))))) THEN
      MATCH_MP_TAC (← ISPEC (← q r"sequentially") LIM_UNIQUE) THEN
      EXISTS_TAC
       (← q r"\n. integral (interval[lift(--(&n)),lift(&n)])
                 (\t. (f:complex->complex)(Cx b + ii * Cx(drop t))) -
        integral (interval[lift(--(&n)),lift(&n)])
                 (\t. f(Cx a + ii * Cx(drop t)))") THEN
      REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC LIM_SUB THEN ASM_SIMP_TAC [LIM_INTEGRAL_UNIV_1], ALL_TAC] THEN
      REWRITE_TAC [LIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
      REMOVE_THEN "dec" (MP_TAC o SPEC (← q r"e / (&2 * (b - a) + &2)")) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"h:real")) THEN
      MP_TAC (← SPEC (← q r"max (&1) (max h h0)") REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"&0 < &n /\ h <= &n /\ h0 <= &n") STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC (← q r"N:num <= n") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_LE] THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!x. (\t. f(Cx x + ii * Cx(drop t))) integrable_on (:real^1)
        ==> (f has_path_integral
             ii * integral (interval[lift(--(&n)),lift(&n)])
                           (\t. f(Cx x + ii * Cx(drop t))))
            (linepath(Cx x + ii * Cx(--(&n)),Cx x + ii * Cx(&n)))")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_PATH_INTEGRAL_VERTICAL_LINEPATH THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        REWRITE_TAC [← GSYM HAS_INTEGRAL_INTEGRAL] THEN
        MATCH_MP_TAC INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real^1)") THEN
        ASM_REWRITE_TAC [SUBSET_UNIV],
        ALL_TAC] THEN
      FIRST_ASSUM (MP_TAC o SPEC (← q r"a:real")) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"b:real")) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (ASSUME_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE) THEN
      DISCH_THEN (ASSUME_TAC o MATCH_MP PATH_INTEGRAL_UNIQUE o
        MATCH_MP HAS_PATH_INTEGRAL_REVERSE_LINEPATH) THEN
      REMOVE_THEN "rect" (MP_TAC o SPEC (← q r"&n")) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (MP_TAC o MATCH_MP lemma1) THEN ASM_REWRITE_TAC [] THEN
      STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"f:complex->complex", ← q r"a:real", ← q r"b:real", ← q r"--(&n)",
                       ← q r"e / (&2 * (b - a) + &2)"] (← CONJUNCT1 lemma2)) THEN
      MP_TAC (← SPECL [← q r"f:complex->complex", ← q r"a:real", ← q r"b:real", ← q r"&n",
                       ← q r"e / (&2 * (b - a) + &2)"] (← CONJUNCT2 lemma2)) THEN
      ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC (← TAUT
       (← q r"(p /\ q /\ r) /\ (s /\ t ==> u)
        ==> ((p /\ q ==> s) ==> (p /\ r ==> t) ==> u)")) THEN
      CONJ_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC,
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC,
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"&2 * e / (&2 * (b - a) + &2) * (b - a) < e")
      MP_TAC THENL
       [REWRITE_TAC [← REAL_ARITH (← q r"&2 * e / d * x = (e * &2 * x) / d")] THEN
        ASM_SIMP_TAC [REAL_LT_LDIV_EQ, ← REAL_ARITH
         (← q r"a <= b ==> &0 < &2 * (b - a) + &2")] THEN
        MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC [dist] THEN
      SPEC_TAC (← q r"integral (interval[lift(--(&n)),lift(&n)])
              (\t. (f:complex->complex)(Cx b + ii * Cx(drop t)))",
               ← q r"vb:complex") THEN
      SPEC_TAC (← q r"integral (interval[lift(--(&n)),lift(&n)])
              (\t. (f:complex->complex)(Cx a + ii * Cx(drop t)))",
               ← q r"va:complex") THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN (fun th => REPEAT DISCH_TAC THEN MP_TAC th) THEN
      DISCH_THEN (MP_TAC o MATCH_MP (← ExceptT.mk (COMPLEX_FIELD
       (← q r"p + ii * vb + q + --(ii * va) = Cx(&2 * pi) * ii * r
        ==> (vb - va) - Cx(&2 * pi) * r = ii * (p + q)")))) THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_II, REAL_MUL_LID] THEN
      MATCH_MP_TAC (← NORM_ARITH
       (← q r"!d. norm(q:complex) <= d /\ norm(p:complex) <= d /\ &2 * d < e
        ==> norm(p + q) < e")) THEN
      EXISTS_TAC (← q r"e / (&2 * (b - a) + &2) * (b - a)") THEN ASM_REWRITE_TAC [])))

  let VERTICAL_LINE_INTEGRAL_SHIFT ← prove
   r"!f a b.
        a <= b /\
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e)
        ==> integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            integral (:real^1) (\t. f(Cx b + ii * Cx(drop t)))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (← ExceptT.mk (COMPLEX_RING (← q r"y - x = Cx(&2 * pi) * Cx(&0) ==> x = y"))) THEN
    MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT_GEN THEN ASM_REWRITE_TAC [] THEN
    EXISTS_TAC (← q r"&0") THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN
    REWRITE_TAC [COMPLEX_MUL_RZERO] THEN
    MP_TAC (← SPECL [← q r"a:real", ← q r"b:real", ← q r"--y:real", ← q r"y:real"] RECTANGLE_PATH) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, STRIP_TAC] THEN
    MATCH_MP_TAC CAUCHY_THEOREM_CONVEX THEN
    MAP_EVERY EXISTS_TAC
     [← q r"interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]", ← q r"{}:complex->bool"] THEN
    ASM_REWRITE_TAC [CONVEX_INTERVAL, FINITE_EMPTY, DIFF_EMPTY,
                     INTERIOR_CLOSED_INTERVAL] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
        CONTINUOUS_ON_SUBSET)) THEN
      SIMP_TAC [SUBSET, IN_INTERVAL_CX_II, IN_ELIM_THM],
      X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [IN_INTERVAL_CX_II] THEN
      STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC (← q r"{s | a < Re s /\ Re s < b}") THEN
      ASM_REWRITE_TAC [OPEN_VERTICAL_STRIP, IN_ELIM_THM],
      ASM SET_TAC []]))

  let VERTICAL_LINE_INTEGRAL_SHIFT_POLE ← prove
   r"!f g a b s0.
        a < Re s0 /\ Re s0 < b /\
        g continuous_on {s | a <= Re s /\ Re s <= b} /\
        g holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b /\ ~(s = s0) ==> f s = g s / (s - s0)) /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e)
        ==> integral (:real^1) (\t. f(Cx b + ii * Cx(drop t))) -
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            Cx(&2 * pi) * g s0"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT_GEN THEN ASM_REWRITE_TAC [] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    EXISTS_TAC (← q r"abs(Im s0) + &1") THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN
    MP_TAC (← SPECL [← q r"a:real", ← q r"b:real", ← q r"--y:real", ← q r"y:real"] RECTANGLE_PATH) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, STRIP_TAC] THEN
    SUBGOAL_THEN (← q r"s0 IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)")
    ASSUME_TAC THENL
     [REWRITE_TAC [IN_INTERVAL_CX_II] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"g:complex->complex",
      ← q r"interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]",
      ← q r"{}:complex->bool",
      ← q r"linepath(Cx a + ii * Cx(--y),Cx b + ii * Cx(--y)) ++
     linepath(Cx b + ii * Cx(--y),Cx b + ii * Cx y) ++
     linepath(Cx b + ii * Cx y,Cx a + ii * Cx y) ++
     linepath(Cx a + ii * Cx y,Cx a + ii * Cx(--y))",
      ← q r"s0:complex"] CAUCHY_INTEGRAL_FORMULA_CONVEX) THEN
    ASM_REWRITE_TAC [CONVEX_INTERVAL, FINITE_EMPTY, DIFF_EMPTY,
                     INTERIOR_CLOSED_INTERVAL] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
          CONTINUOUS_ON_SUBSET)) THEN
        SIMP_TAC [SUBSET, IN_INTERVAL_CX_II, IN_ELIM_THM],
        X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [IN_INTERVAL_CX_II] THEN
        STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC (← q r"{s | a < Re s /\ Re s < b}") THEN
        ASM_REWRITE_TAC [OPEN_VERTICAL_STRIP, IN_ELIM_THM],
        ASM SET_TAC []],
      ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"a:real", ← q r"b:real", ← q r"--y:real", ← q r"y:real", ← q r"s0:complex"]
      WINDING_NUMBER_RECTANGLE) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [COMPLEX_MUL_LID, CX_MUL, ← GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] HAS_PATH_INTEGRAL_EQ) THEN
    X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN
     (← q r"w IN interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y] /\
      ~(w IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y))")
    MP_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
    REWRITE_TAC [IN_INTERVAL_CX_II] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC (← q r"s0 IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)") THEN
    ASM_REWRITE_TAC [IN_INTERVAL_CX_II]))

  let VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE ← prove
   r"!f a b s0 r.
        a < Re s0 /\ Re s0 < b /\
        f continuous_on ({s | a <= Re s /\ Re s <= b} DELETE s0) /\
        f holomorphic_on ({s | a < Re s /\ Re s < b} DELETE s0) /\
        ((\s. (s - s0) * f s) --> r) (at s0) /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e)
        ==> integral (:real^1) (\t. f(Cx b + ii * Cx(drop t))) -
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            Cx(&2 * pi) * r"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ABBREV_TAC
     (← q r"g = \s. if s = s0 then r else (s - s0) * (f:complex->complex) s") THEN
    SUBGOAL_THEN (← q r"(g:complex->complex) s0 = r") (SUBST1_TAC o SYM) THENL
     [EXPAND_TAC "g" THEN REWRITE_TAC [], ALL_TAC] THEN
    MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT_POLE THEN ASM_REWRITE_TAC [] THEN
    SUBGOAL_THEN
     (← q r"!s. ~(s = s0) ==> (g:complex->complex) s = (s - s0) * f s")
    ASSUME_TAC THENL
     [EXPAND_TAC "g" THEN SIMP_TAC [], ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"(g:complex->complex) continuous_on {s | a <= Re s /\ Re s <= b}")
    ASSUME_TAC THENL
     [REWRITE_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
      X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
      ASM_CASES_TAC (← q r"z:complex = s0") THENL
       [MATCH_MP_TAC CONTINUOUS_AT_WITHIN THEN
        ASM_REWRITE_TAC [CONTINUOUS_AT] THEN
        SUBGOAL_THEN (← q r"(g:complex->complex) s0 = r") SUBST1_TAC THENL
         [EXPAND_TAC "g" THEN REWRITE_TAC [], ALL_TAC] THEN
        MATCH_MP_TAC LIM_TRANSFORM_AT THEN
        MAP_EVERY EXISTS_TAC
         [← q r"\s. (s - s0) * (f:complex->complex) s", ← q r"&1"] THEN
        ASM_REWRITE_TAC [REAL_LT_01] THEN X_GEN_TAC (← q r"w:complex") THEN
        REWRITE_TAC [← GSYM DIST_NZ] THEN STRIP_TAC THEN
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"g:complex->complex", ← q r"z:complex",
        ← q r"{s | a <= Re s /\ Re s <= b}",
        ← q r"{s | a <= Re s /\ Re s <= b} DELETE s0"]
       CONTINUOUS_WITHIN_OPEN_IN) THEN
      ASM_SIMP_TAC [IN_DELETE, OPEN_IN_DELETE, OPEN_IN_REFL] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       (← q r"(g:complex->complex) continuous_on
        ({s | a <= Re s /\ Re s <= b} DELETE s0)")
      MP_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
        EXISTS_TAC (← q r"\s. (s - s0) * (f:complex->complex) s") THEN
        ASM_SIMP_TAC [IN_DELETE] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
        ASM_SIMP_TAC [CONTINUOUS_ON_SUB, CONTINUOUS_ON_ID, CONTINUOUS_ON_CONST,
                      ETA_AX],
        REWRITE_TAC [CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [IN_DELETE]],
      ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NO_ISOLATED_SINGULARITY THEN EXISTS_TAC (← q r"{s0:complex}") THEN
      REWRITE_TAC [OPEN_VERTICAL_STRIP, FINITE_SING] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
          CONTINUOUS_ON_SUBSET)) THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
        REWRITE_TAC [← SET_RULE (← q r"s DIFF {a:complex} = s DELETE a")] THEN
        MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
        EXISTS_TAC (← q r"\s. (s - s0) * (f:complex->complex) s") THEN
        ASM_SIMP_TAC [IN_DELETE] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        ASM_SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_ID,
                      HOLOMORPHIC_ON_CONST, ETA_AX]],
      X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THEN ASM_SIMP_TAC [] THEN
      UNDISCH_TAC (← q r"~(s:complex = s0)") THEN CONV_TAC COMPLEX_FIELD]))

  let VERTICAL_LINE_INTEGRAL_SHIFT_POLES ← prove
   r"!f g (p:A->complex) r k a b.
        a <= b /\ FINITE k /\
        (!i. i IN k ==> a < Re(p i) /\ Re(p i) < b) /\
        g continuous_on {s | a <= Re s /\ Re s <= b} /\
        g holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b /\ (!i. i IN k ==> ~(s = p i))
             ==> f s = g s + vsum k (\i. r i / (s - p i))) /\
        (\t. f(Cx a + ii * Cx(drop t))) integrable_on (:real^1) /\
        (\t. f(Cx b + ii * Cx(drop t))) integrable_on (:real^1) /\
        (!e. &0 < e
             ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                         ==> norm(f s) < e)
        ==> integral (:real^1) (\t. f(Cx b + ii * Cx(drop t))) -
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            Cx(&2 * pi) * vsum k r"
   (← do
    let cM ← q r"M:real"
    let cI ← q r"interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)"
    pure (
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT_GEN THEN ASM_REWRITE_TAC [] THEN
    SUBGOAL_THEN (← q r"?M. !i:A. i IN k ==> abs(Im(p i:complex)) < M")
    STRIP_ASSUME_TAC THENL
     [MP_TAC (← ISPEC (← q r"IMAGE (p:A->complex) k") FINITE_IMP_BOUNDED) THEN
      ASM_SIMP_TAC [FINITE_IMAGE, bounded, FORALL_IN_IMAGE] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"M:real")) THEN EXISTS_TAC (← q r"M + &1") THEN
      X_GEN_TAC (← q r"i:A") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"i:A")) THEN ASM_REWRITE_TAC [] THEN
      MP_TAC (← SPEC (← q r"(p:A->complex) i") COMPLEX_NORM_GE_RE_IM) THEN
      REAL_ARITH_TAC,
      ALL_TAC] THEN
    EXISTS_TAC (← q r"abs M") THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN
    MP_TAC (← SPECL [← q r"a:real", ← q r"b:real", ← q r"--y:real", ← q r"y:real"] RECTANGLE_PATH) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, STRIP_TAC] THEN
    SUBGOAL_THEN
     (← q r"!i:A. i IN k
          ==> p i IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y)")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"i:A") THEN DISCH_TAC THEN
      ASM_SIMP_TAC [IN_INTERVAL_CX_II] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"i:A") o check (fun th =>
        HolCore.Lib.can (HolCore.Basics.find_term (fun t => t == cM)) (concl th))) THEN
      ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_EQ THEN
    EXISTS_TAC
     (← q r"\s. (g:complex->complex) s + vsum k (\i:A. r i / (s - p i))") THEN
    CONJ_TAC THENL
     [X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      SUBGOAL_THEN
       (← q r"w IN interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y] /\
        ~(w IN interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y))")
      STRIP_ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [UNDISCH_TAC
         (← q r"w IN interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]") THEN
        SIMP_TAC [IN_INTERVAL_CX_II],
        UNDISCH_TAC
         (← q r"w IN interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]") THEN
        SIMP_TAC [IN_INTERVAL_CX_II],
        X_GEN_TAC (← q r"i:A") THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC
         (← q r"~((p:A->complex) i IN
            interval(Cx a + ii * Cx(--y),Cx b + ii * Cx y))") THEN
        REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC []],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"Cx(&2 * pi) * ii * vsum k (r:A->complex) =
      Cx(&0) + vsum k (\i. Cx(&2 * pi) * ii * r i)")
    SUBST1_TAC THENL
     [ASM_SIMP_TAC [COMPLEX_ADD_LID, VSUM_COMPLEX_LMUL], ALL_TAC] THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC CAUCHY_THEOREM_CONVEX THEN
      MAP_EVERY EXISTS_TAC
       [← q r"interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]",
        ← q r"{}:complex->bool"] THEN
      ASM_REWRITE_TAC [CONVEX_INTERVAL, FINITE_EMPTY, DIFF_EMPTY,
                       INTERIOR_CLOSED_INTERVAL] THEN
      REPEAT CONJ_TAC THENL
       [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
          CONTINUOUS_ON_SUBSET)) THEN
        SIMP_TAC [SUBSET, IN_INTERVAL_CX_II, IN_ELIM_THM],
        X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [IN_INTERVAL_CX_II] THEN
        STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC (← q r"{s | a < Re s /\ Re s < b}") THEN
        ASM_REWRITE_TAC [OPEN_VERTICAL_STRIP, IN_ELIM_THM],
        ASM SET_TAC []],
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_PATH_INTEGRAL_VSUM THEN ASM_REWRITE_TAC [] THEN
    X_GEN_TAC (← q r"i:A") THEN DISCH_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\s:complex. (r:A->complex) i",
      ← q r"interval[Cx a + ii * Cx(--y),Cx b + ii * Cx y]",
      ← q r"{}:complex->bool",
      ← q r"linepath(Cx a + ii * Cx(--y),Cx b + ii * Cx(--y)) ++
     linepath(Cx b + ii * Cx(--y),Cx b + ii * Cx y) ++
     linepath(Cx b + ii * Cx y,Cx a + ii * Cx y) ++
     linepath(Cx a + ii * Cx y,Cx a + ii * Cx(--y))",
      ← q r"(p:A->complex) i"] CAUCHY_INTEGRAL_FORMULA_CONVEX) THEN
    ASM_SIMP_TAC [CONVEX_INTERVAL, FINITE_EMPTY, DIFF_EMPTY,
                  INTERIOR_CLOSED_INTERVAL, CONTINUOUS_ON_CONST,
                  COMPLEX_DIFFERENTIABLE_CONST] THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"i:A") o check (fun th =>
        HolCore.Lib.can (HolCore.Basics.find_term (fun t => t == cI)) (concl th))) THEN
      ASM_REWRITE_TAC [] THEN ASM SET_TAC [],
      ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"a:real", ← q r"b:real", ← q r"--y:real", ← q r"y:real",
                     ← q r"(p:A->complex) i"]
      WINDING_NUMBER_RECTANGLE) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"i:A") o check (fun th =>
        HolCore.Lib.can (HolCore.Basics.find_term (fun t => t == cI)) (concl th))) THEN
      ASM_REWRITE_TAC [IN_INTERVAL_CX_II],
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [COMPLEX_MUL_LID, CX_MUL, ← GSYM COMPLEX_MUL_ASSOC]))

  -- @@RETURN BEGIN
  pure { NORM_CGAMMA_LE_GAMMA, NORM_CGAMMA_VERTICAL_STRIP, NORM_CGAMMA_IM_POW_2,
         CGAMMA_DECAY_VERTICAL_STRIP_POS, CGAMMA_DECAY_VERTICAL_STRIP,
         CGAMMA_DECAY_VERTICAL_LINE, VERTICAL_LINE_INTEGRAL_SHIFT_GEN,
         VERTICAL_LINE_INTEGRAL_SHIFT, VERTICAL_LINE_INTEGRAL_SHIFT_POLE,
         VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE, VERTICAL_LINE_INTEGRAL_SHIFT_POLES }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The Phragmen-Lindelof principle for a vertical strip; decay in strips;    -/
/- absolute integrability along vertical lines.  (mellin.ml 1922-2411)       -/
/- ------------------------------------------------------------------------- -/

structure MND where
  -- @@FIELDS
  PHRAGMEN_LINDELOF_VERTICAL_STRIP : thm
  PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW : thm
  VERTICAL_STRIP_DECAY : thm
  ABSOLUTELY_INTEGRABLE_QUADRATIC_DECAY : thm
  ABSOLUTELY_INTEGRABLE_VERTICAL_LINE : thm
  VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER : thm
  ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE : thm
  ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMND [HolBase] (D : MellinDeps) (BMNC : MNC) :
    ExceptT String IO MND := do
  -- @@SCOPE BEGIN
  let { CGAMMA_DECAY_VERTICAL_LINE, VERTICAL_LINE_INTEGRAL_SHIFT, .. } := BMNC
  let { CONTINUOUS_ON_CGAMMA, .. } := D.gmc
  let { IN_INTERVAL_CX_II, .. } := D.kych
  let { HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE, .. } := D.qrealanalysis
  let { MAXIMUM_MODULUS_FRONTIER, .. } := D.gm.kybe
  let { has_real_integral, .. } := D.gm.ky.mt.rzak
  let { HOLOMORPHIC_ON_CEXP, .. } := D.gm.ky.mt.ra.tsa
  let { REAL_EXP_0, REAL_EXP_ADD, REAL_EXP_LE_X, REAL_EXP_MONO_LE, REAL_EXP_MONO_LT,
        REAL_EXP_N, REAL_EXP_NEG, REAL_EXP_POS_LE, REAL_EXP_POS_LT, REAL_EXP_SUB,
        .. } := D.gm.ky.mt.ra.tsb
  let { EXP_LOG, LOG_POS_LT, .. } := D.gm.ky.mt.ra.tsd
  let { NORM_CEXP, .. } := D.gm.ky.mt.ra.tsf
  let { MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE,
        .. } := D.gm.ky.mt.ra.qmeasure
  let { CONTINUOUS_ON_COMPLEX_LMUL, CONTINUOUS_ON_COMPLEX_MUL, CONTINUOUS_ON_COMPLEX_POW,
        .. } := D.gm.ky.mt.ra.ts.knc
  let { CONTINUOUS_ON_CX_DROP, .. } := D.gm.ky.mt.ra.ts.knd
  let { HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_SUBSET,
        .. } := D.gm.ky.mt.ra.ts.kne
  let { HOLOMORPHIC_ON_COMPOSE_GEN, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID,
        HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_POW, HOLOMORPHIC_ON_SUB,
        .. } := D.gm.ky.mt.ra.ts.knh
  let { complex_mul, IM, RE, .. } := D.gm.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_MUL_RID, .. } := D.gm.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_TRAD, IM_CX, IM_SUB, RE_ADD, RE_CX, RE_MUL_CX, RE_SUB,
        .. } := D.gm.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_NORM_MUL, COMPLEX_NORM_POW, .. } := D.gm.ky.mt.ra.ts.cn.cxf
  let { COMPLEX_NORM_GE_RE_IM, COMPLEX_NORM_LE_RE_IM, .. } := D.gm.ky.mt.ra.ts.cn.cxg
  let { CONTINUOUS_IMP_MEASURABLE_ON, .. } := D.gm.ky.mt.ra.ts.cn.qmeasure
  let { ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration1
  let { HAS_INTEGRAL_CMUL, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration2
  let { integrable_on, INTEGRAL_NORM_BOUND_INTEGRAL, INTEGRAL_UNIQUE,
        .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration3
  let { FRONTIER_CLOSED_INTERVAL, .. } := D.gm.ky.mt.ra.ts.cn.ms.qtopology2
  let { IMAGE_LIFT_UNIV, .. } := D.gm.ky.mt.ra.ts.cn.ms.qvec
  let { ASM_REAL_ARITH_TAC, MESON, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx
  let { REAL_LT_RMUL_EQ, REAL_POW_1, .. } := D.gm.ky.mt.ra.ts.cn.cx.cpx
  let { ETA_AX, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, IMP_CONJ, IN_DIFF, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_UNIV, REAL_ABS_NUM, REAL_ABS_POS, REAL_ADD_RDISTRIB,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_EQ_IMP_LE, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2,
        REAL_LE_POW_2, REAL_LE_RDIV_EQ, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_SQUARE_ABS,
        REAL_LE_TRANS, REAL_LET_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_LMUL,
        REAL_LT_RDIV_EQ, REAL_LTE_TRANS, REAL_MAX_LE,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_NOT_LT,
        REAL_POS, REAL_POW2_ABS, REAL_POW_2, REAL_POW_LE, REAL_POW_LE2, REAL_POW_MUL,
        REAL_SUB_LDISTRIB, REAL_SUB_RZERO, SUBSET, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core6
  let { DROP_CMUL, LIFT_DROP, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec2
  let { NORM_POS_LE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { CLOSURE_INTERVAL, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top2
  let { CONTINUOUS_ON_ADD, CONTINUOUS_ON_COMPOSE, CONTINUOUS_ON_CONST, CONTINUOUS_ON_ID,
        CONTINUOUS_ON_SUB, CONTINUOUS_ON_SUBSET, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top3
  let { INTERIOR_CLOSED_INTERVAL, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top4
  let { BOUNDED_INTERVAL, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.pt.qtop
  -- @@SCOPE END

  -- The Phragmen-Lindelof principle for a vertical strip: a function of
  -- finite order in the strip that is bounded by B on the two boundary lines
  -- is bounded by B in the strip. The maximum modulus theorem is applied to
  -- f(s) exp(e s^2) on rectangles, and then e tends to 0. Polynomial decay
  -- on the two lines propagates to the strip, and decay like
  -- 1 / (1 + |Im s|) there gives uniform decay.

  let PHRAGMEN_LINDELOF_VERTICAL_STRIP ← (do
    let lemma1 ← prove
     r"!x y k. &0 <= y /\ &0 <= k /\ (!e. &0 < e ==> x <= y * exp(e * k))
             ==> x <= y"
     (← do pure (
      REPEAT STRIP_TAC THEN REWRITE_TAC [← GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
      ASM_CASES_TAC (← q r"k = &0") THENL
       [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&1")) THEN
        ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_EXP_0, REAL_MUL_RID] THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      ASM_CASES_TAC (← q r"y = &0") THENL
       [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&1")) THEN
        ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&0 < y /\ &0 < k") STRIP_ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&0 < x / y /\ &0 < log(x / y)") STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC,
          MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC [REAL_LT_RDIV_EQ] THEN
          ASM_REAL_ARITH_TAC],
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"log(x / y) / (&2 * k)")) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN (← q r"log(x / y) / (&2 * k) * k = log(x / y) / &2") SUBST1_TAC
      THENL [UNDISCH_TAC (← q r"&0 < k") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"y * e < x ==> x <= y * e ==> F")) THEN
      MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"y * exp(log(x / y))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC [REAL_EXP_MONO_LT] THEN
        ASM_REAL_ARITH_TAC,
        ASM_SIMP_TAC [EXP_LOG] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        UNDISCH_TAC (← q r"&0 < y") THEN CONV_TAC REAL_FIELD]))
    let lemma2 ← prove
     r"!c d e eps. &0 < e /\ &0 < eps
                 ==> ?h. &1 <= h /\
                         !t. h <= t ==> c * exp(d * t - e * t pow 2) <= eps"
     (← do pure (
      REPEAT STRIP_TAC THEN
      EXISTS_TAC (← q r"max (&1) (max ((abs d + &1) / e) (abs c / eps + &1))") THEN
      CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN
      X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [REAL_MAX_LE] THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"abs d + &1 <= e * t") ASSUME_TAC THENL
       [UNDISCH_TAC (← q r"(abs d + &1) / e <= t") THEN
        ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"d * t - e * t pow 2 <= --t") ASSUME_TAC THENL
       [MP_TAC (← SPECL [← q r"abs d + &1", ← q r"e * t:real", ← q r"t:real"] REAL_LE_RMUL) THEN
        MP_TAC (← SPECL [← q r"d:real", ← q r"abs d", ← q r"t:real"] REAL_LE_RMUL) THEN
        ASM_REWRITE_TAC [← REAL_ARITH (← q r"d <= abs d")] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        REWRITE_TAC [REAL_POW_2] THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"abs c < eps * (&1 + t)") ASSUME_TAC THENL
       [UNDISCH_TAC (← q r"abs c / eps + &1 <= t") THEN
        ASM_SIMP_TAC [← REAL_ARITH (← q r"x / e + &1 <= t <=> x / e <= t - &1"),
                      REAL_LE_LDIV_EQ] THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs c * exp(--t)") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"abs c * exp(d * t - e * t pow 2)") THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN
          REWRITE_TAC [REAL_EXP_POS_LE] THEN REAL_ARITH_TAC,
          MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_REWRITE_TAC [REAL_ABS_POS, REAL_EXP_MONO_LE]],
        ALL_TAC] THEN
      REWRITE_TAC [REAL_EXP_NEG, ← GSYM real_div] THEN
      ASM_SIMP_TAC [REAL_LE_LDIV_EQ, REAL_EXP_POS_LT] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"eps * (&1 + t)") THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC [REAL_EXP_LE_X, REAL_LT_IMP_LE]))
    let lemma3 ← prove
     r"!e w. Re(Cx e * w * w) = e * (Re w pow 2 - Im w pow 2)"
     (← do pure (
      REWRITE_TAC [RE_MUL_CX, complex_mul, RE, REAL_POW_2] THEN
      REAL_ARITH_TAC))
    prove
     r"!f a b B C D.
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b
             ==> norm(f s) <= C * exp(D * abs(Im s))) /\
        (!s. Re s = a \/ Re s = b ==> norm(f s) <= B)
        ==> !s. a <= Re s /\ Re s <= b ==> norm(f s) <= B"
     (← do
      let cC ← q r"C:real"
      pure (
      REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"&0 <= B") ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"norm((f:complex->complex)(Cx a))") THEN
        REWRITE_TAC [NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        REWRITE_TAC [RE_CX],
        ALL_TAC] THEN
      MATCH_MP_TAC (← MESON [← REAL_ARITH (← q r"~(x <= B) ==> &0 < (x - B) / &2"),
                             ← REAL_ARITH (← q r"x <= B + (x - B) / &2 ==> x <= B")]
        (← q r"(!d. &0 < d ==> x <= B + d) ==> x <= B")) THEN
      X_GEN_TAC (← q r"d:real") THEN DISCH_TAC THEN
      SUBGOAL_THEN
       (← q r"!w. a <= Re w /\ Re w <= b ==> Re w pow 2 <= (abs a + abs b) pow 2")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC [← GSYM REAL_LE_SQUARE_ABS] THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      ABBREV_TAC (← q r"M = (abs a + abs b) pow 2") THEN
      MATCH_MP_TAC lemma1 THEN
      EXISTS_TAC (← q r"M - (Re s pow 2 - Im s pow 2)") THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC (← REAL_ARITH (← q r"x <= M /\ &0 <= y ==> &0 <= M - (x - y)")) THEN
        ASM_SIMP_TAC [REAL_LE_POW_2],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
      MP_TAC (← SPECL [← q r"C:real", ← q r"D:real", ← q r"e:real", ← q r"B + d:real"] lemma2) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"h0:real") STRIP_ASSUME_TAC) THEN
      ABBREV_TAC (← q r"h = max h0 (abs(Im s) + &1)") THEN
      SUBGOAL_THEN (← q r"h0 <= h /\ abs(Im s) + &1 <= h") STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "h" THEN REAL_ARITH_TAC, ALL_TAC] THEN
      MP_TAC (← ISPECL [← q r"\w. (f:complex->complex) w * cexp(Cx e * w * w)",
                        ← q r"interval[Cx a + ii * Cx(--h),Cx b + ii * Cx h]",
                        ← q r"(B + d) * exp(e * M)"] MAXIMUM_MODULUS_FRONTIER) THEN
      REWRITE_TAC [BOUNDED_INTERVAL, INTERIOR_CLOSED_INTERVAL, CLOSURE_INTERVAL,
                   FRONTIER_CLOSED_INTERVAL, IN_DIFF, IN_INTERVAL_CX_II] THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
           [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
              HOLOMORPHIC_ON_SUBSET)) THEN
            SIMP_TAC [SUBSET, IN_INTERVAL_CX_II, IN_ELIM_THM],
            MATCH_MP_TAC (← REWRITE_RULE [o_DEF] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
            EXISTS_TAC (← q r"(:complex)") THEN
            REWRITE_TAC [HOLOMORPHIC_ON_CEXP, IN_UNIV] THEN
            SIMP_TAC [HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_CONST,
                      HOLOMORPHIC_ON_ID]],
          MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
           [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
              CONTINUOUS_ON_SUBSET)) THEN
            SIMP_TAC [SUBSET, IN_INTERVAL_CX_II, IN_ELIM_THM],
            MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
            MATCH_MP_TAC (← REWRITE_RULE [o_DEF] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
            EXISTS_TAC (← q r"(:complex)") THEN
            REWRITE_TAC [HOLOMORPHIC_ON_CEXP, IN_UNIV] THEN
            SIMP_TAC [HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_CONST,
                      HOLOMORPHIC_ON_ID]],
          X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
          REWRITE_TAC [COMPLEX_NORM_MUL, NORM_CEXP, lemma3] THEN
          SUBGOAL_THEN (← q r"exp(e * Re z pow 2) <= exp(e * M)") ASSUME_TAC THENL
           [REWRITE_TAC [REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
            ASM_SIMP_TAC [REAL_LT_IMP_LE],
            ALL_TAC] THEN
          SUBGOAL_THEN
           (← q r"exp(e * (Re z pow 2 - Im z pow 2)) <= exp(e * Re z pow 2)")
          ASSUME_TAC THENL
           [REWRITE_TAC [REAL_EXP_MONO_LE] THEN
            MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN
            MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= y ==> x - y <= x")) THEN
            REWRITE_TAC [REAL_LE_POW_2],
            ALL_TAC] THEN
          ASM_CASES_TAC (← q r"Re z = a \/ Re z = b") THENL
           [MATCH_MP_TAC REAL_LE_MUL2 THEN
            REWRITE_TAC [NORM_POS_LE, REAL_EXP_POS_LE] THEN CONJ_TAC THENL
             [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"B:real") THEN
              ASM_SIMP_TAC [] THEN ASM_REAL_ARITH_TAC,
              ASM_REAL_ARITH_TAC],
            ALL_TAC] THEN
          SUBGOAL_THEN (← q r"abs(Im z) = h") ASSUME_TAC THENL
           [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC (← q r"(C * exp(D * h)) * exp(e * (Re z pow 2 - Im z pow 2))") THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
            FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex") o
              check (fun th => HolCore.Lib.can (HolCore.Basics.find_term (fun t => t == cC)) (concl th))) THEN
            ASM_REWRITE_TAC [],
            ALL_TAC] THEN
          SUBGOAL_THEN (← q r"Im z pow 2 = h pow 2") SUBST1_TAC THENL
           [FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN REWRITE_TAC [REAL_POW2_ABS],
            ALL_TAC] THEN
          SUBGOAL_THEN
           (← q r"(C * exp(D * h)) * exp(e * (Re z pow 2 - h pow 2)) =
            (C * exp(D * h - e * h pow 2)) * exp(e * Re z pow 2)")
          SUBST1_TAC THENL
           [REWRITE_TAC [← GSYM REAL_MUL_ASSOC, ← GSYM REAL_EXP_ADD] THEN
            AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC,
            ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC (← q r"(B + d) * exp(e * Re z pow 2)") THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
            FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
            MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN
            ASM_REAL_ARITH_TAC]],
        ALL_TAC] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"s:complex")) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [COMPLEX_NORM_MUL, NORM_CEXP, lemma3] THEN
      SPEC_TAC (← q r"Re s pow 2 - Im s pow 2", ← q r"q:real") THEN GEN_TAC THEN DISCH_TAC THEN
      REWRITE_TAC [REAL_SUB_LDISTRIB, REAL_EXP_SUB] THEN
      REWRITE_TAC [real_div, REAL_MUL_ASSOC] THEN REWRITE_TAC [← GSYM real_div] THEN
      ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_EXP_POS_LT])))

  let PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW ← prove
   r"!f a b B C D n.
        a <= b /\
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b
             ==> norm(f s) <= C * exp(D * abs(Im s))) /\
        (!s. Re s = a \/ Re s = b
             ==> norm(f s) * (&1 + abs(Im s)) pow n <= B)
        ==> !s. a <= Re s /\ Re s <= b
                ==> norm(f s) * (&1 + abs(Im s)) pow n
                    <= (&2 * (b - a + &1)) pow n * B"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!s. a <= Re s /\ Re s <= b
        ==> norm(s - Cx(b + &1)) <= (b - a + &1) * (&1 + abs(Im s)) /\
            &1 + abs(Im s) <= &2 * norm(s - Cx(b + &1))")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"abs(Re(s - Cx(b + &1))) + abs(Im(s - Cx(b + &1)))") THEN
        REWRITE_TAC [COMPLEX_NORM_LE_RE_IM, RE_SUB, IM_SUB, RE_CX, IM_CX] THEN
        MP_TAC (← SPECL [← q r"b - a:real", ← q r"abs(Im s)"] REAL_LE_MUL) THEN
        ASM_REAL_ARITH_TAC,
        MP_TAC (← SPEC (← q r"s - Cx(b + &1)") COMPLEX_NORM_GE_RE_IM) THEN
        REWRITE_TAC [RE_SUB, IM_SUB, RE_CX, IM_CX, REAL_SUB_RZERO] THEN
        ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"\s. (f:complex->complex) s * (s - Cx(b + &1)) pow n",
                      ← q r"a:real", ← q r"b:real", ← q r"(b - a + &1) pow n * B",
                      ← q r"C * (b - a + &1) pow n", ← q r"D + &n"]
      PHRAGMEN_LINDELOF_VERTICAL_STRIP) THEN
    ASM_REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_POW] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC [ETA_AX] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
        SIMP_TAC [CONTINUOUS_ON_SUB, CONTINUOUS_ON_ID, CONTINUOUS_ON_CONST],
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC [ETA_AX] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
        SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_CONST],
        X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THEN
        SUBGOAL_THEN
         (← q r"(C * (b - a + &1) pow n) * exp((D + &n) * abs(Im s)) =
          (C * exp(D * abs(Im s))) *
          ((b - a + &1) * exp(abs(Im s))) pow n")
        SUBST1_TAC THENL
         [REWRITE_TAC [REAL_POW_MUL, ← GSYM REAL_EXP_N, REAL_ADD_RDISTRIB,
                       REAL_EXP_ADD] THEN
          REAL_ARITH_TAC,
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN
        ASM_SIMP_TAC [NORM_POS_LE, REAL_POW_LE] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC [NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"(b - a + &1) * (&1 + abs(Im s))") THEN ASM_SIMP_TAC [] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_LE_X] THEN
        ASM_REAL_ARITH_TAC,
        X_GEN_TAC (← q r"s:complex") THEN DISCH_TAC THEN
        SUBGOAL_THEN (← q r"a <= Re s /\ Re s <= b") ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"norm((f:complex->complex) s) *
                    ((b - a + &1) * (&1 + abs(Im s))) pow n") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE] THEN
          MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC [NORM_POS_LE],
          REWRITE_TAC [REAL_POW_MUL, ← REAL_ARITH
           (← q r"x * k * y:real = k * x * y")] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC [] THEN
          MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]],
      ALL_TAC] THEN
    DISCH_TAC THEN X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"norm((f:complex->complex) s) *
                (&2 * norm(s - Cx(b + &1))) pow n") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC [] THEN REAL_ARITH_TAC,
      REWRITE_TAC [REAL_POW_MUL, ← GSYM REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC LAND_CONV [← REAL_ARITH (← q r"x * t * y:real = t * x * y")] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC [REAL_POW_LE, REAL_POS]]))

  let VERTICAL_STRIP_DECAY ← prove
   r"!f a b B C D.
        a <= b /\
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b
             ==> norm(f s) <= C * exp(D * abs(Im s))) /\
        (!s. Re s = a \/ Re s = b
             ==> norm(f s) * (&1 + abs(Im s)) <= B)
        ==> !e. &0 < e
                ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                            ==> norm(f s) < e"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"f:complex->complex", ← q r"a:real", ← q r"b:real", ← q r"B:real", ← q r"C:real",
      ← q r"D:real", ← q r"1"] PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW) THEN
    ASM_REWRITE_TAC [REAL_POW_1] THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    EXISTS_TAC (← q r"abs((&2 * (b - a + &1)) * B) / e") THEN
    X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"s:complex")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     (← q r"norm((f:complex->complex) s) * (&1 + abs(Im s)) <
      e * (&1 + abs(Im s))")
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC (← q r"(&2 * (b - a + &1)) * B") THEN ASM_REWRITE_TAC [] THEN
      UNDISCH_TAC (← q r"abs((&2 * (b - a + &1)) * B) / e <= abs(Im s)") THEN
      ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC,
      SIMP_TAC [REAL_LT_RMUL_EQ, ← REAL_ARITH (← q r"&0 < &1 + abs x")]]))

  -- Functions on the line with |f(t)| <= C / (1 + t^2), integrals along
  -- vertical lines of functions that decay in this way, and moving the line
  -- for a function of finite order in the strip.

  let ABSOLUTELY_INTEGRABLE_QUADRATIC_DECAY ← (do
    let lemma ← prove
     r"!C. ((\t. C % lift(inv(&1 + drop t pow 2))) has_integral C % lift pi)
         (:real^1)"
     (← do pure (
      GEN_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
      MP_TAC HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE THEN
      REWRITE_TAC [has_real_integral, o_DEF, IMAGE_LIFT_UNIV]))
    prove
     r"!f:real^1->real^N C.
        f measurable_on (:real^1) /\
        (!t. norm(f t) <= C / (&1 + drop t pow 2))
        ==> f absolutely_integrable_on (:real^1) /\
            norm(integral (:real^1) f) <= C * pi"
     (← do pure (
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC (← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")) THEN CONJ_TAC THENL
       [MATCH_MP_TAC
          MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
        EXISTS_TAC (← q r"\t. C % lift(inv(&1 + drop t pow 2))") THEN
        ASM_REWRITE_TAC [DROP_CMUL, LIFT_DROP, ← GSYM real_div] THEN
        MESON_TAC [lemma, integrable_on],
        DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"drop(integral (:real^1) (\t. C % lift(inv(&1 + drop t pow 2))))") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
          ASM_SIMP_TAC [ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
          ASM_REWRITE_TAC [DROP_CMUL, LIFT_DROP, ← GSYM real_div] THEN
          MESON_TAC [lemma, integrable_on],
          REWRITE_TAC [← MATCH_MP INTEGRAL_UNIQUE (← SPEC (← q r"C:real") lemma)] THEN
          REWRITE_TAC [DROP_CMUL, LIFT_DROP, REAL_LE_REFL]]])))

  let ABSOLUTELY_INTEGRABLE_VERTICAL_LINE ← prove
   r"!f:complex->real^N x C.
        f continuous_on {s | Re s = x} /\
        (!s. Re s = x ==> norm(f s) * (&1 + Im s pow 2) <= C)
        ==> (\t. f(Cx x + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1) /\
            norm(integral (:real^1) (\t. f(Cx x + ii * Cx(drop t))))
            <= C * pi"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_QUADRATIC_DECAY THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
      SUBGOAL_THEN
       (← q r"(\t. f(Cx x + ii * Cx(drop t))) =
        (f:complex->real^N) o (\t. Cx x + ii * Cx(drop t))")
      SUBST1_TAC THENL [REWRITE_TAC [o_DEF], ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC [CONTINUOUS_ON_CONST] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
        MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC [CONTINUOUS_ON_ID],
        FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
          CONTINUOUS_ON_SUBSET)) THEN
        REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN
        REWRITE_TAC [← GSYM COMPLEX_TRAD, RE]],
      X_GEN_TAC (← q r"t:real^1") THEN
      SIMP_TAC [REAL_LE_RDIV_EQ, REAL_LE_POW_2,
                ← REAL_ARITH (← q r"&0 <= x ==> &0 < &1 + x")] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"Cx x + ii * Cx(drop t)")) THEN
      REWRITE_TAC [← GSYM COMPLEX_TRAD, RE, IM]]))

  let VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER ← prove
   r"!f a b B C D.
        a <= b /\
        f continuous_on {s | a <= Re s /\ Re s <= b} /\
        f holomorphic_on {s | a < Re s /\ Re s < b} /\
        (!s. a <= Re s /\ Re s <= b
             ==> norm(f s) <= C * exp(D * abs(Im s))) /\
        (!s. Re s = a \/ Re s = b
             ==> norm(f s) * (&1 + Im s pow 2) <= B)
        ==> (\t. f(Cx a + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1) /\
            (\t. f(Cx b + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1) /\
            integral (:real^1) (\t. f(Cx a + ii * Cx(drop t))) =
            integral (:real^1) (\t. f(Cx b + ii * Cx(drop t)))"
   (← do
    let cB ← q r"B:real"
    pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!c. c = a \/ c = b
        ==> (\t. (f:complex->complex)(Cx c + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1)")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"c:real") THEN DISCH_TAC THEN
      MP_TAC (← ISPECL [← q r"f:complex->complex", ← q r"c:real", ← q r"B:real"]
        ABSOLUTELY_INTEGRABLE_VERTICAL_LINE) THEN
      ANTS_TAC THENL [ALL_TAC, SIMP_TAC []] THEN CONJ_TAC THENL
       [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
          CONTINUOUS_ON_SUBSET)) THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC,
        ASM_SMT_TAC []],
      ALL_TAC] THEN
    ASM_SIMP_TAC [] THEN
    MATCH_MP_TAC VERTICAL_LINE_INTEGRAL_SHIFT THEN
    ASM_SIMP_TAC [ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    MATCH_MP_TAC VERTICAL_STRIP_DECAY THEN
    MAP_EVERY EXISTS_TAC [← q r"&2 * B", ← q r"C:real", ← q r"D:real"] THEN
    ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"s:complex") THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"norm((f:complex->complex) s) * &2 * (&1 + Im s pow 2)") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE] THEN
      MP_TAC (← SPEC (← q r"abs(Im s) - &1") REAL_LE_POW_2) THEN
      MP_TAC (← SPEC (← q r"Im s") REAL_POW2_ABS) THEN
      MP_TAC (← SPEC (← q r"Im s") REAL_LE_POW_2) THEN REAL_ARITH_TAC,
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"s:complex") o
        check (fun th => HolCore.Lib.can (HolCore.Basics.find_term (fun t => t == cB)) (concl th))) THEN
      ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC]))

  -- Absolute integrability of the gamma function along the vertical lines
  -- that avoid the poles.

  let ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE ← prove
   r"!g x B.
        (!n. ~(x + &n = &0)) /\
        g continuous_on {s | Re s = x} /\
        (!s. Re s = x ==> norm(g s) <= B)
        ==> (\t. cgamma(Cx x + ii * Cx(drop t)) *
                 g(Cx x + ii * Cx(drop t)))
            absolutely_integrable_on (:real^1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM (X_CHOOSE_TAC (← q r"C:real") o MATCH_MP CGAMMA_DECAY_VERTICAL_LINE) THEN
    MP_TAC (← ISPECL [← q r"\s. cgamma s * (g:complex->complex) s", ← q r"x:real",
                      ← q r"C * B:real"] ABSOLUTELY_INTEGRABLE_VERTICAL_LINE) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL [ALL_TAC, SIMP_TAC []] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC [ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CGAMMA THEN
      REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN
      X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
      ASM_REWRITE_TAC [RE_ADD, RE_CX],
      X_GEN_TAC (← q r"s:complex") THEN DISCH_TAC THEN
      REWRITE_TAC [COMPLEX_NORM_MUL] THEN
      ONCE_REWRITE_TAC [← REAL_ARITH (← q r"(a * b) * c:real = (a * c) * b")] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC [NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [NORM_POS_LE] THEN
      MP_TAC (← SPEC (← q r"Im s") REAL_LE_POW_2) THEN REAL_ARITH_TAC]))

  let ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE ← prove
   r"!x. (!n. ~(x + &n = &0))
       ==> (\t. cgamma(Cx x + ii * Cx(drop t)))
           absolutely_integrable_on (:real^1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\s:complex. Cx(&1)", ← q r"x:real", ← q r"&1"]
      ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE) THEN
    ASM_REWRITE_TAC [CONTINUOUS_ON_CONST, COMPLEX_NORM_CX, REAL_ABS_NUM,
                     REAL_LE_REFL, COMPLEX_MUL_RID]))

  -- @@RETURN BEGIN
  pure { PHRAGMEN_LINDELOF_VERTICAL_STRIP, PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW,
         VERTICAL_STRIP_DECAY, ABSOLUTELY_INTEGRABLE_QUADRATIC_DECAY,
         ABSOLUTELY_INTEGRABLE_VERTICAL_LINE, VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER,
         ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE,
         ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Exponential decay of the gamma function in vertical strips; the           -/
/- Cahen-Mellin integral.  (mellin.ml 2401-3059)                             -/
/- ------------------------------------------------------------------------- -/

structure MNE where
  -- @@FIELDS
  NORM_CGAMMA_EXP_DECAY : thm
  CGAMMA_EXP_DECAY_VERTICAL_STRIP : thm
  ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN : thm
  ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN : thm
  HAS_INTEGRAL_CAHEN_MELLIN : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMNE [HolBase] (D : MellinDeps) (BMNC : MNC) (BMND : MND) :
    ExceptT String IO MNE := do
  -- @@SCOPE BEGIN
  let { CGAMMA_DECAY_VERTICAL_STRIP, NORM_CGAMMA_IM_POW_2, NORM_CGAMMA_VERTICAL_STRIP,
        VERTICAL_LINE_INTEGRAL_SHIFT, VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE, .. } := BMNC
  let { ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE,
        ABSOLUTELY_INTEGRABLE_VERTICAL_LINE, PHRAGMEN_LINDELOF_VERTICAL_STRIP, .. } := BMND
  let { CGAMMA_RECURRENCE, CGAMMA_SIMPLE_POLES, CONTINUOUS_ON_CGAMMA,
        HOLOMORPHIC_ON_CGAMMA, .. } := D.gmc
  let { GAMMA_POS_LT, .. } := D.gmf
  let { NORM_CGAMMA_HALF_LINE_BOUND, NORM_CGAMMA_SHIFT_LE, .. } := D.gmk
  let { SERIES_DIFFS, .. } := D.qtopology
  let { CEXP_CONVERGES, HOLOMORPHIC_ON_CEXP, .. } := D.gm.ky.mt.ra.tsa
  let { CX_EXP, REAL_EXP_0, REAL_EXP_ADD, REAL_EXP_MONO_LE, REAL_EXP_N, REAL_EXP_POS_LE,
        REAL_EXP_POS_LT, .. } := D.gm.ky.mt.ra.tsb
  let { EXP_LOG, .. } := D.gm.ky.mt.ra.tsd
  let { PI_POS, PI_POS_LE, .. } := D.gm.ky.mt.ra.tse
  let { NORM_CEXP, .. } := D.gm.ky.mt.ra.tsf
  let { CPOW_N, NORM_CPOW_REAL, .. } := D.gm.ky.mt.ra.tso
  let { CONTINUOUS_ON_CPOW_NEG, HOLOMORPHIC_ON_CPOW_NEG, .. } := D.gm.ky.mt.ra.tsag
  let { LIM_COMPLEX_MUL, LIM_NULL_COMPLEX_LMUL, .. } := D.gm.ky.mt.ra.ts.knb
  let { CONTINUOUS_ON_COMPLEX_MUL, SERIES_COMPLEX_LMUL, .. } := D.gm.ky.mt.ra.ts.knc
  let { COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT, HOLOMORPHIC_ON_IMP_CONTINUOUS_ON,
        HOLOMORPHIC_ON_SUBSET, .. } := D.gm.ky.mt.ra.ts.kne
  let { HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_COMPOSE_GEN, HOLOMORPHIC_ON_CONST,
        HOLOMORPHIC_ON_DIV, HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_MUL,
        .. } := D.gm.ky.mt.ra.ts.knh
  let { COMPLEX_DIFFERENTIABLE_TAC, .. } := D.gm.ky.mt.ra.ts.knk
  let { SERIES_TERMS_TOZERO, .. } := D.gm.ky.mt.ra.ts.qtopology
  let { complex_div, COMPLEX_SQNORM, complex_sub, .. } := D.gm.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_ADD_RID, COMPLEX_EQ_NEG2, COMPLEX_MUL_AC, COMPLEX_MUL_ASSOC,
        COMPLEX_MUL_LID, COMPLEX_MUL_LNEG, COMPLEX_NEG_NEG, COMPLEX_SUB_RNEG,
        .. } := D.gm.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_POW_MUL, COMPLEX_VEC_0, CX_ADD, CX_INJ, CX_MUL, CX_NEG,
        IM_ADD, IM_CX, IM_MUL_CX, IM_SUB, RE_ADD, RE_CX, RE_MUL_II, RE_NEG, RE_SUB,
        .. } := D.gm.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.gm.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, COMPLEX_NORM_POW,
        .. } := D.gm.ky.mt.ra.ts.cn.cxf
  let { COMPLEX_NORM_GE_RE_IM, COMPLEX_NORM_LE_RE_IM, .. } := D.gm.ky.mt.ra.ts.cn.cxg
  let { REAL_CX, .. } := D.gm.ky.mt.ra.ts.cn.cxi
  let { FACT, FACT_LT, .. } := D.gm.ky.mt.ra.ts.cn.qsession
  let { ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration1
  let { HAS_INTEGRAL_INTEGRABLE_INTEGRAL, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration2
  let { REAL_POW_LE2_REV, .. } := D.gm.ky.mt.ra.ts.cn.ms.qsession
  let { SERIES_UNIQUE, .. } := D.gm.ky.mt.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, REAL_ARITH, REAL_ARITH_TAC,
        REAL_FIELD, REAL_RAT_REDUCE_CONV, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, REAL_POW_1, REAL_POW_MONO, .. } := D.gm.ky.mt.ra.ts.cn.cx.cpx
  let { ARITH, ARITH_EQ, EQ_IMP, ETA_AX, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IMP_CONJ, IN_DELETE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_UNIV, REAL_ABS_MUL, REAL_ABS_NUM, REAL_ABS_POS, REAL_ABS_REFL,
        REAL_ADD_LID, REAL_ADD_RID, REAL_ARCH_SIMPLE,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_ADD, REAL_LE_DIV, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2,
        REAL_LE_POW_2, REAL_LE_RDIV_EQ, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS,
        REAL_LET_TRANS, REAL_LT_IMP_LE, REAL_LT_IMP_NZ, REAL_LT_LMUL,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_RID, REAL_MUL_SYM, REAL_OF_NUM_ADD,
        REAL_OF_NUM_EQ, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_OF_NUM_SUC, REAL_POS,
        REAL_POW2_ABS, REAL_POW_2, REAL_POW_LE, REAL_POW_LE2, REAL_POW_MUL, REAL_SUB_RZERO,
        SUBSET, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, real_pow, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core6
  let { NORM_NEG, NORM_POS_LE, NORM_TRIANGLE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { LIM_NULL_COMPARISON, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top4
  let { ALWAYS_EVENTUALLY, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qmetric
  let { CONTINUOUS_AT, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qtopology1
  let { LIM_NULL_NORM, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qtopology2
  let { EVEN_ADD, EVEN_MULT, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.qsession
  let { REAL_LT_RCANCEL_IMP, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.pt.qses
  -- @@SCOPE END

  -- Exponential decay of the gamma function in vertical strips, without
  -- Stirling's formula: the reflection formula gives
  -- |Gamma(1/2 + i t)|^2 = 2 pi / (exp(pi t) + exp(-pi t))
  -- (NORM_CGAMMA_HALF_LINE and NORM_CGAMMA_HALF_LINE_BOUND of
  -- Multivariate/gamma.ml), the recurrence carries this to the line
  -- Re z = 3/2, and the Phragmen-Lindelof principle is applied to
  -- Gamma(z) exp(-+ i pi z / 2) / (z + 1) on the strip between the two lines.
  -- The recurrence then gives all other strips.

  let NORM_CGAMMA_EXP_DECAY ← (do
    let lemma ← prove
     r"!c. abs c = pi / &2
         ==> !z. &1 / &2 <= Re z /\ Re z <= &3 / &2
                 ==> norm(cgamma z) <=
                     &3 * norm(z + Cx(&1)) * exp(c * Im z)"
     (← do pure (
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC (← ISPECL
       [← q r"\z. cgamma z * cexp(ii * Cx c * z) / (z + Cx(&1))",
        ← q r"&1 / &2", ← q r"&3 / &2", ← q r"&3", ← q r"gamma(&1 / &2) + gamma(&3 / &2)",
        ← q r"pi / &2"] PHRAGMEN_LINDELOF_VERTICAL_STRIP) THEN
      REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_DIV, NORM_CEXP, RE_MUL_II,
                   IM_MUL_CX] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      SUBGOAL_THEN
       (← q r"(\z. cgamma z * cexp(ii * Cx c * z) / (z + Cx(&1))) holomorphic_on
        {z | &0 < Re z}")
      ASSUME_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_CGAMMA THEN
          REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:complex") THEN
          DISCH_TAC THEN X_GEN_TAC (← q r"n:num") THEN
          DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN REWRITE_TAC [RE_ADD, RE_CX] THEN
          MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
          MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN REPEAT CONJ_TAC THENL
           [MATCH_MP_TAC (← REWRITE_RULE [o_DEF] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
            EXISTS_TAC (← q r"(:complex)") THEN
            REWRITE_TAC [HOLOMORPHIC_ON_CEXP, IN_UNIV] THEN
            SIMP_TAC [HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_CONST,
                      HOLOMORPHIC_ON_ID],
            SIMP_TAC [HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_ID,
                      HOLOMORPHIC_ON_CONST],
            REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:complex") THEN
            DISCH_TAC THEN DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
            REWRITE_TAC [RE_ADD, RE_CX] THEN ASM_REAL_ARITH_TAC]],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"!s. &1 / &2 <= Re s ==> &1 <= norm(s + Cx(&1))")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC (← SPEC (← q r"s + Cx(&1)") COMPLEX_NORM_GE_RE_IM) THEN
        REWRITE_TAC [RE_ADD, RE_CX] THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!s. &1 / &2 <= Re s
          ==> exp(--(c * Im s)) / norm(s + Cx(&1)) <=
              exp(pi / &2 * abs(Im s))")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"s:complex")) THEN ASM_REWRITE_TAC [] THEN
        DISCH_TAC THEN
        ASM_SIMP_TAC [REAL_LE_LDIV_EQ, ← REAL_ARITH (← q r"&1 <= x ==> &0 < x")] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"exp(pi / &2 * abs(Im s)) * &1") THEN CONJ_TAC THENL
         [REWRITE_TAC [REAL_MUL_RID, REAL_EXP_MONO_LE] THEN
          MATCH_MP_TAC (← REAL_ARITH
           (← q r"abs(c * t) = p * abs t ==> --(c * t) <= p * abs t")) THEN
          ASM_REWRITE_TAC [REAL_ABS_MUL],
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [REAL_EXP_POS_LE]],
        ALL_TAC] THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
          FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
            HOLOMORPHIC_ON_SUBSET)) THEN
          REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
          FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ]
            HOLOMORPHIC_ON_SUBSET)) THEN
          REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REAL_ARITH_TAC,
          X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THEN
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC [NORM_POS_LE] THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC NORM_CGAMMA_VERTICAL_STRIP THEN
            ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC,
            MATCH_MP_TAC REAL_LE_DIV THEN
            REWRITE_TAC [NORM_POS_LE, REAL_EXP_POS_LE]],
          ALL_TAC] THEN
        X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC
           (← q r"(&3 * exp(--(pi / &2) * abs(Im s))) *
            exp(pi / &2 * abs(Im s))") THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [NORM_POS_LE] THEN
            REPEAT CONJ_TAC THENL
             [MATCH_MP_TAC NORM_CGAMMA_HALF_LINE_BOUND THEN
              ASM_REWRITE_TAC [],
              MATCH_MP_TAC REAL_LE_DIV THEN
              REWRITE_TAC [NORM_POS_LE, REAL_EXP_POS_LE],
              FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC],
            REWRITE_TAC [← GSYM REAL_MUL_ASSOC, ← GSYM REAL_EXP_ADD] THEN
            REWRITE_TAC [← REAL_ARITH (← q r"--(p / &2) * t + p / &2 * t = &0"),
                         REAL_EXP_0] THEN
            REAL_ARITH_TAC],
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"cgamma s = (s - Cx(&1)) * cgamma(s - Cx(&1))")
        SUBST1_TAC THENL
         [MP_TAC (← SPEC (← q r"s - Cx(&1)") CGAMMA_RECURRENCE) THEN
          REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"s - Cx(&1) + Cx(&1) = s"))] THEN
          COND_CASES_TAC THEN REWRITE_TAC [] THEN
          FIRST_X_ASSUM (MP_TAC o AP_TERM (← q r"Re")) THEN
          REWRITE_TAC [RE_SUB, RE_CX] THEN ASM_REAL_ARITH_TAC,
          ALL_TAC] THEN
        REWRITE_TAC [COMPLEX_NORM_MUL] THEN
        SUBGOAL_THEN
         (← q r"norm(cgamma(s - Cx(&1))) <= &3 * exp(--(pi / &2) * abs(Im s))")
        ASSUME_TAC THENL
         [MP_TAC (← SPEC (← q r"s - Cx(&1)") NORM_CGAMMA_HALF_LINE_BOUND) THEN
          REWRITE_TAC [RE_SUB, IM_SUB, RE_CX, IM_CX, REAL_SUB_RZERO] THEN
          DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC,
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"norm(s - Cx(&1)) <= norm(s + Cx(&1))") ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC (← q r"2") THEN
          REWRITE_TAC [ARITH_EQ, NORM_POS_LE, COMPLEX_SQNORM, RE_SUB, RE_ADD,
                       IM_SUB, IM_ADD, RE_CX, IM_CX] THEN
          ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
          REAL_ARITH_TAC,
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"&1 <= norm(s + Cx(&1))") ASSUME_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"(norm(s + Cx(&1)) * norm(cgamma(s - Cx(&1)))) *
          exp(--(c * Im s)) / norm(s + Cx(&1))") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC [NORM_POS_LE],
            MATCH_MP_TAC REAL_LE_DIV THEN
            REWRITE_TAC [NORM_POS_LE, REAL_EXP_POS_LE]],
          ALL_TAC] THEN
        SUBGOAL_THEN
         (← q r"(norm(s + Cx(&1)) * norm(cgamma(s - Cx(&1)))) *
          exp(--(c * Im s)) / norm(s + Cx(&1)) =
          norm(cgamma(s - Cx(&1))) * exp(--(c * Im s))")
        SUBST1_TAC THENL
         [UNDISCH_TAC (← q r"&1 <= norm(s + Cx(&1))") THEN CONV_TAC REAL_FIELD,
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"(&3 * exp(--(pi / &2) * abs(Im s))) * exp(pi / &2 * abs(Im s))") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL2 THEN
          ASM_REWRITE_TAC [NORM_POS_LE, REAL_EXP_POS_LE, REAL_EXP_MONO_LE] THEN
          MATCH_MP_TAC (← REAL_ARITH
           (← q r"abs(c * t) = p * abs t ==> --(c * t) <= p * abs t")) THEN
          ASM_REWRITE_TAC [REAL_ABS_MUL],
          REWRITE_TAC [← GSYM REAL_MUL_ASSOC, ← GSYM REAL_EXP_ADD] THEN
          REWRITE_TAC [← REAL_ARITH (← q r"--(p / &2) * t + p / &2 * t = &0"),
                       REAL_EXP_0] THEN
          REAL_ARITH_TAC],
        ALL_TAC] THEN
      DISCH_TAC THEN X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex")) THEN ASM_REWRITE_TAC [] THEN
      SUBGOAL_THEN (← q r"&1 <= norm(z + Cx(&1))") MP_TAC THENL
       [ASM_SIMP_TAC [], ALL_TAC] THEN
      SUBGOAL_THEN (← q r"exp(c * Im z) * exp(--(c * Im z)) = &1") MP_TAC THENL
       [REWRITE_TAC [← GSYM REAL_EXP_ADD, ← REAL_ARITH (← q r"x + --x = &0"),
                     REAL_EXP_0],
        ALL_TAC] THEN
      MP_TAC (← SPEC (← q r"c * Im z") REAL_EXP_POS_LT) THEN
      SPEC_TAC (← q r"exp(--(c * Im z))", ← q r"E2:real") THEN
      SPEC_TAC (← q r"exp(c * Im z)", ← q r"E3:real") THEN
      SPEC_TAC (← q r"norm(z + Cx(&1))", ← q r"N:real") THEN
      SPEC_TAC (← q r"norm(cgamma z)", ← q r"G:real") THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN (← q r"G:real = (G * E2 / N) * (N * E3)") SUBST1_TAC THENL
       [MATCH_MP_TAC (← REAL_FIELD
         (← q r"&1 <= N /\ E3 * E2 = &1 ==> G = (G * E2 / N) * N * E3")) THEN
        ASM_REWRITE_TAC [],
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]))
    prove
     r"!n z. &1 / &2 <= Re z /\ Re z <= &3 / &2 + &n
         ==> norm(cgamma z) <=
             &3 * (norm z + &n + &2) pow (n + 1) *
             exp(--(pi / &2) * abs(Im z))"
     (← do pure (
      INDUCT_TAC THENL
       [X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [REAL_ADD_RID] THEN STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"&3 * norm(z + Cx(&1)) * exp(--(pi / &2) * abs(Im z))") THEN
        CONJ_TAC THENL
         [DISJ_CASES_TAC (← REAL_ARITH (← q r"&0 <= Im z \/ Im z <= &0")) THENL
           [MP_TAC (← SPEC (← q r"--(pi / &2)") lemma),
            MP_TAC (← SPEC (← q r"pi / &2") lemma)] THEN
          (ANTS_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC, ALL_TAC] THEN
           DISCH_THEN (MP_TAC o SPEC (← q r"z:complex")) THEN ASM_REWRITE_TAC [] THEN
           MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
           AP_TERM_TAC THEN AP_TERM_TAC THEN
           ASM_SIMP_TAC [← REAL_ARITH (← q r"&0 <= x ==> abs x = x"),
                         ← REAL_ARITH (← q r"x <= &0 ==> abs x = --x")] THEN
           REAL_ARITH_TAC),
          REWRITE_TAC [ADD_CLAUSES, REAL_POW_1, REAL_ADD_LID] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_POS] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
          MP_TAC (← ISPECL [← q r"z:complex", ← q r"Cx(&1)"] NORM_TRIANGLE) THEN
          REWRITE_TAC [COMPLEX_NORM_CX] THEN REAL_ARITH_TAC],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_SUC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN (← q r"&0 <= norm(z:complex) /\ &0 <= &n") STRIP_ASSUME_TAC THENL
       [REWRITE_TAC [NORM_POS_LE, REAL_POS], ALL_TAC] THEN
      ASM_CASES_TAC (← q r"Re z <= &3 / &2 + &n") THENL
       [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex")) THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC (← REAL_ARITH (← q r"a <= b ==> x <= a ==> x <= b")) THEN
        REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC [REAL_EXP_POS_LE] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_POS] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"(norm(z:complex) + (&n + &1) + &2) pow (n + 1)") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC,
          MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
           [ASM_REAL_ARITH_TAC, ARITH_TAC]],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"cgamma z = (z - Cx(&1)) * cgamma(z - Cx(&1))")
      SUBST1_TAC THENL
       [MP_TAC (← SPEC (← q r"z - Cx(&1)") CGAMMA_RECURRENCE) THEN
        REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"z - Cx(&1) + Cx(&1) = z"))] THEN
        COND_CASES_TAC THEN REWRITE_TAC [] THEN
        FIRST_X_ASSUM (MP_TAC o AP_TERM (← q r"Re")) THEN
        REWRITE_TAC [RE_SUB, RE_CX] THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z - Cx(&1)")) THEN
      REWRITE_TAC [RE_SUB, IM_SUB, RE_CX, IM_CX, REAL_SUB_RZERO] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [COMPLEX_NORM_MUL] THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"norm(z - Cx(&1)) <= norm(z:complex) + &1") ASSUME_TAC THENL
       [MP_TAC (← ISPECL [← q r"z:complex", ← q r"--Cx(&1)"] NORM_TRIANGLE) THEN
        REWRITE_TAC [NORM_NEG, COMPLEX_NORM_CX, ← GSYM complex_sub] THEN
        REAL_ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       (← q r"norm(z - Cx(&1)) *
        &3 * (norm(z - Cx(&1)) + &n + &2) pow (n + 1) *
        exp(--(pi / &2) * abs(Im z))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [NORM_POS_LE],
        ALL_TAC] THEN
      REWRITE_TAC [← REAL_ARITH (← q r"a * &3 * p * e:real = (&3 * a * p) * e")] THEN
      REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC [REAL_EXP_POS_LE, ← GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_POS] THEN
      REWRITE_TAC [← ARITH_RULE (← q r"SUC n + 1 = SUC(n + 1)"), real_pow] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [NORM_POS_LE] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC,
        MATCH_MP_TAC REAL_POW_LE THEN
        MP_TAC (← ISPEC (← q r"z - Cx(&1)") NORM_POS_LE) THEN ASM_REAL_ARITH_TAC,
        MATCH_MP_TAC REAL_POW_LE2 THEN
        MP_TAC (← ISPEC (← q r"z - Cx(&1)") NORM_POS_LE) THEN ASM_REAL_ARITH_TAC])))

  let CGAMMA_EXP_DECAY_VERTICAL_STRIP ← prove
   r"!a b. ?C n. !z. a <= Re z /\ Re z <= b /\ &1 <= abs(Im z)
                   ==> norm(cgamma z) <=
                       C * (&1 + abs(Im z)) pow n *
                       exp(--(pi / &2) * abs(Im z))"
   (← do pure (
    REPEAT GEN_TAC THEN
    X_CHOOSE_TAC (← q r"N:num") (← SPEC (← q r"&1 / &2 - a") REAL_ARCH_SIMPLE) THEN
    X_CHOOSE_TAC (← q r"M:num") (← SPEC (← q r"b + &N - &3 / &2") REAL_ARCH_SIMPLE) THEN
    EXISTS_TAC (← q r"&3 * (abs a + abs b + &N + &M + &2) pow (M + 1)") THEN
    EXISTS_TAC (← q r"M + 1") THEN X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"norm(cgamma(z + Cx(&N)))") THEN
    ASM_SIMP_TAC [NORM_CGAMMA_SHIFT_LE] THEN
    MP_TAC (← SPECL [← q r"M:num", ← q r"z + Cx(&N)"] NORM_CGAMMA_EXP_DECAY) THEN
    REWRITE_TAC [RE_ADD, IM_ADD, RE_CX, IM_CX, REAL_ADD_RID] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"a <= b ==> x <= a ==> x <= b")) THEN
    REWRITE_TAC [← GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC [REAL_POS] THEN
    REWRITE_TAC [REAL_MUL_ASSOC, ← GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC (← SPEC (← q r"z + Cx(&N)") COMPLEX_NORM_LE_RE_IM) THEN
    MP_TAC (← ISPEC (← q r"z + Cx(&N)") NORM_POS_LE) THEN
    REWRITE_TAC [RE_ADD, IM_ADD, RE_CX, IM_CX, REAL_ADD_RID] THEN
    MP_TAC (← SPECL [← q r"abs a + abs b + &N + &M + &1", ← q r"abs(Im z)"]
      REAL_LE_MUL) THEN
    MP_TAC (← SPEC (← q r"N:num") REAL_POS) THEN MP_TAC (← SPEC (← q r"M:num") REAL_POS) THEN
    ASM_REAL_ARITH_TAC))

  -- The Cahen-Mellin integral: for x > 0 and c > 0 the integral of
  -- Gamma(s) x^(-s) along Re s = c is 2 pi exp(-x). The line Re s = 1/2 is
  -- moved to the left across one pole at a time; the residue at -n is
  -- (-x)^n / n!, and the integral along Re s = 1/2 - n tends to 0.

  let ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN ← prove
   r"!x c. &0 < x /\ (!n. ~(c + &n = &0))
         ==> (\t. cgamma(Cx c + ii * Cx(drop t)) *
                  Cx x cpow (--(Cx c + ii * Cx(drop t))))
             absolutely_integrable_on (:real^1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\s. Cx x cpow (--s)", ← q r"c:real", ← q r"exp(--c * log x)"]
      ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC [CONTINUOUS_ON_CPOW_NEG],
      ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, RE_NEG, REAL_LE_REFL]]))

  let ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN ← prove
   r"!x c. &0 < x /\ &0 < c
         ==> (\t. cgamma(Cx c + ii * Cx(drop t)) *
                  Cx x cpow (--(Cx c + ii * Cx(drop t))))
             absolutely_integrable_on (:real^1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN THEN
    ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"n:num") THEN
    MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC))

  let HAS_INTEGRAL_CAHEN_MELLIN ← (do
    let decay ← prove
     r"!x a b. &0 < x
             ==> !e. &0 < e
                     ==> ?h. !s. a <= Re s /\ Re s <= b /\ h <= abs(Im s)
                                 ==> norm(cgamma s * Cx x cpow (--s)) < e"
     (← do pure (
      REPEAT STRIP_TAC THEN
      X_CHOOSE_TAC (← q r"C:real")
       (← SPECL [← q r"a:real", ← q r"b:real"] CGAMMA_DECAY_VERTICAL_STRIP) THEN
      ABBREV_TAC (← q r"Q = abs C * exp((abs a + abs b) * abs(log x))") THEN
      EXISTS_TAC (← q r"&1 + Q / e") THEN X_GEN_TAC (← q r"s:complex") THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"&0 <= Q") ASSUME_TAC THENL
       [EXPAND_TAC "Q" THEN MATCH_MP_TAC REAL_LE_MUL THEN
        REWRITE_TAC [REAL_ABS_POS, REAL_EXP_POS_LE],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&0 <= Q / e") ASSUME_TAC THENL
       [ASM_SIMP_TAC [REAL_LE_DIV, REAL_LT_IMP_LE], ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"norm(cgamma s * Cx x cpow (--s)) * (&1 + Im s pow 2) <= Q")
      ASSUME_TAC THENL
       [REWRITE_TAC [COMPLEX_NORM_MUL] THEN
        ONCE_REWRITE_TAC [← REAL_ARITH (← q r"(p * q) * r:real = (p * r) * q")] THEN
        EXPAND_TAC "Q" THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        REWRITE_TAC [NORM_POS_LE] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [NORM_POS_LE] THEN
          MP_TAC (← SPEC (← q r"Im s") REAL_LE_POW_2) THEN REAL_ARITH_TAC,
          MATCH_MP_TAC (← REAL_ARITH (← q r"x <= C ==> x <= abs C")) THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC,
          ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, RE_NEG,
                        REAL_EXP_MONO_LE] THEN
          MATCH_MP_TAC (← REAL_ARITH (← q r"abs(r * l) <= c ==> --r * l <= c")) THEN
          REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
          REWRITE_TAC [REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"Q < e * (&1 + Im s pow 2)") ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"e * abs(Im s)") THEN
        CONJ_TAC THENL
         [ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN
          ASM_SIMP_TAC [← GSYM REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC,
          MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC [] THEN
          MATCH_MP_TAC (← REAL_ARITH (← q r"x <= y ==> x < &1 + y")) THEN
          ONCE_REWRITE_TAC [← GSYM REAL_POW2_ABS] THEN REWRITE_TAC [REAL_POW_2] THEN
          GEN_REWRITE_TAC LAND_CONV [← GSYM REAL_MUL_RID] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC],
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_RCANCEL_IMP THEN
      EXISTS_TAC (← q r"&1 + Im s pow 2") THEN
      MP_TAC (← SPEC (← q r"Im s") REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC))
    let nopole ← prove
     r"!m n. ~(&1 / &2 - &m + &n = &0)"
     (← do pure (
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"2 * n + 1 = 2 * m") MP_TAC THENL
       [REWRITE_TAC [← GSYM REAL_OF_NUM_EQ, ← GSYM REAL_OF_NUM_ADD,
                     ← GSYM REAL_OF_NUM_MUL] THEN
        ASM_REAL_ARITH_TAC,
        DISCH_THEN (MP_TAC o AP_TERM (← q r"EVEN")) THEN
        REWRITE_TAC [EVEN_ADD, EVEN_MULT, ARITH]]))
    let shift ← prove
     r"!n z. Re z + &n = &1 / &2
           ==> norm(cgamma z) * &(FACT n) <=
               &2 pow n * norm(cgamma(z + Cx(&n)))"
     (← do pure (
      INDUCT_TAC THENL
       [REWRITE_TAC [FACT, real_pow, COMPLEX_ADD_RID, REAL_MUL_RID,
                     REAL_MUL_LID, REAL_LE_REFL],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_SUC] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z + Cx(&1)")) THEN
      REWRITE_TAC [RE_ADD, RE_CX] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN (← q r"~(z = Cx(&0))") ASSUME_TAC THENL
       [DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN REWRITE_TAC [RE_CX] THEN
        MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      ASM_REWRITE_TAC [CGAMMA_RECURRENCE, COMPLEX_NORM_MUL] THEN
      SUBGOAL_THEN (← q r"(z + Cx(&1)) + Cx(&n) = z + Cx(&n + &1)") SUBST1_TAC THENL
       [REWRITE_TAC [CX_ADD] THEN CONV_TAC COMPLEX_RING, ALL_TAC] THEN
      REWRITE_TAC [FACT, ← GSYM REAL_OF_NUM_MUL, real_pow,
                   ← GSYM REAL_OF_NUM_SUC] THEN
      DISCH_TAC THEN
      SUBGOAL_THEN (← q r"&n + &1 <= &2 * norm(z:complex)") ASSUME_TAC THENL
       [MP_TAC (← SPEC (← q r"z:complex") COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"(&n + &1) * (norm(cgamma z) * &(FACT n)) <=
        (&2 * norm(z:complex)) * (norm(cgamma z) * &(FACT n))")
      MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [NORM_POS_LE, REAL_POS],
        ASM_REAL_ARITH_TAC]))
    let bound ← prove
     r"!x m s. &0 < x /\ Re s = &1 / &2 - &m
             ==> norm(cgamma s * Cx x cpow (--s)) * (&1 + Im s pow 2)
                 <= ((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
                     exp(--(&1 / &2) * log x)) *
                    (&2 * x) pow m / &(FACT m)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"m:num", ← q r"s:complex"] shift) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, DISCH_TAC] THEN
      MP_TAC (← SPEC (← q r"s + Cx(&m)") NORM_CGAMMA_IM_POW_2) THEN
      ASM_REWRITE_TAC [RE_ADD, IM_ADD, RE_CX, IM_CX, REAL_ADD_RID] THEN
      REWRITE_TAC [← REAL_ARITH (← q r"&1 / &2 - m + m = &1 / &2")] THEN
      ANTS_TAC THENL [REAL_ARITH_TAC, DISCH_TAC] THEN
      ASM_SIMP_TAC [COMPLEX_NORM_MUL, NORM_CPOW_REAL, REAL_CX, RE_CX, RE_NEG] THEN
      SUBGOAL_THEN
       (← q r"exp(--(&1 / &2 - &m) * log x) = exp(--(&1 / &2) * log x) * x pow m")
      SUBST1_TAC THENL
       [SUBGOAL_THEN (← q r"x pow m = exp(&m * log x)") SUBST1_TAC THENL
         [ASM_SIMP_TAC [REAL_EXP_N, EXP_LOG], ALL_TAC] THEN
        REWRITE_TAC [← GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC,
        ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [← REAL_ARITH (← q r"c * p / f:real = (c * p) / f")] THEN
      SIMP_TAC [REAL_LE_RDIV_EQ, REAL_OF_NUM_LT, FACT_LT] THEN
      REWRITE_TAC [REAL_POW_MUL] THEN
      SUBGOAL_THEN (← q r"&0 <= exp(--(&1 / &2) * log x) * x pow m") ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&0 <= &1 + Im s pow 2") ASSUME_TAC THENL
       [MP_TAC (← SPEC (← q r"Im s") REAL_LE_POW_2) THEN REAL_ARITH_TAC, ALL_TAC] THEN
      MP_TAC (← ISPECL [← q r"norm(cgamma s) * &(FACT m)",
                        ← q r"&2 pow m * norm(cgamma(s + Cx(&m)))",
                        ← q r"(&1 + Im s pow 2) * exp(--(&1 / &2) * log x) * x pow m"]
        REAL_LE_RMUL) THEN
      MP_TAC (← ISPECL [← q r"norm(cgamma(s + Cx(&m))) * (&1 + Im s pow 2)",
                        ← q r"gamma(&1 / &2) + gamma(&1 / &2 + &2)",
                        ← q r"&2 pow m * exp(--(&1 / &2) * log x) * x pow m"]
        REAL_LE_RMUL) THEN
      ASM_SIMP_TAC [REAL_LE_MUL, REAL_POW_LE, REAL_POS, REAL_EXP_POS_LE] THEN
      REAL_ARITH_TAC))
    let step ← prove
     r"!x n. &0 < x
           ==> integral (:real^1)
                (\t. cgamma(Cx(&1 / &2 - &n) + ii * Cx(drop t)) *
                     Cx x cpow (--(Cx(&1 / &2 - &n) + ii * Cx(drop t)))) -
               integral (:real^1)
                (\t. cgamma(Cx(&1 / &2 - &(n + 1)) + ii * Cx(drop t)) *
                     Cx x cpow
                     (--(Cx(&1 / &2 - &(n + 1)) + ii * Cx(drop t)))) =
               Cx(&2 * pi) * (--Cx x) pow n / Cx(&(FACT n))"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"\s. cgamma s * Cx x cpow (--s)",
        ← q r"&1 / &2 - &(n + 1)", ← q r"&1 / &2 - &n", ← q r"--Cx(&n)",
        ← q r"(--Cx x) pow n / Cx(&(FACT n))"]
       VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE) THEN
      REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC [RE_NEG, RE_CX, ← GSYM REAL_OF_NUM_ADD] THEN
      SUBGOAL_THEN
       (← q r"!z. &1 / &2 - (&n + &1) <= Re z /\ Re z <= &1 / &2 - &n /\
          ~(z = --Cx(&n))
          ==> !m. ~(z + Cx(&m) = Cx(&0))")
      ASSUME_TAC THENL
       [X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN X_GEN_TAC (← q r"m:num") THEN
        DISCH_TAC THEN
        SUBGOAL_THEN (← q r"z = --Cx(&m)") SUBST_ALL_TAC THENL
         [POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_RING, ALL_TAC] THEN
        RULE_ASSUM_TAC (REWRITE_RULE [RE_NEG, RE_CX]) THEN
        UNDISCH_TAC (← q r"~(--Cx(&m) = --Cx(&n))") THEN
        REWRITE_TAC [COMPLEX_EQ_NEG2, CX_INJ, REAL_OF_NUM_EQ] THEN
        SUBGOAL_THEN (← q r"&m < &n + &1 /\ &n < &m + &1") MP_TAC THENL
         [ASM_REAL_ARITH_TAC,
          REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LT] THEN ARITH_TAC],
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC,
        REAL_ARITH_TAC,
        MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_CGAMMA THEN
          REWRITE_TAC [SUBSET, IN_DELETE, IN_ELIM_THM] THEN
          GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC [],
          REWRITE_TAC [CONTINUOUS_ON_CPOW_NEG]],
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_CGAMMA THEN
          REWRITE_TAC [SUBSET, IN_DELETE, IN_ELIM_THM] THEN
          GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC,
          REWRITE_TAC [HOLOMORPHIC_ON_CPOW_NEG]],
        REWRITE_TAC [COMPLEX_SUB_RNEG, COMPLEX_MUL_ASSOC] THEN
        SUBGOAL_THEN
         (← q r"(--Cx x) pow n / Cx(&(FACT n)) =
          (--Cx(&1) pow n / Cx(&(FACT n))) * Cx x cpow (--(--Cx(&n)))")
        SUBST1_TAC THENL
         [ASM_SIMP_TAC [COMPLEX_NEG_NEG, CPOW_N, CX_INJ, REAL_LT_IMP_NZ] THEN
          MP_TAC (← SPECL [← q r"--Cx(&1)", ← q r"Cx x", ← q r"n:num"] COMPLEX_POW_MUL) THEN
          REWRITE_TAC [COMPLEX_MUL_LNEG, COMPLEX_MUL_LID] THEN
          DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC [complex_div, COMPLEX_MUL_AC],
          ALL_TAC] THEN
        MATCH_MP_TAC LIM_COMPLEX_MUL THEN
        REWRITE_TAC [CGAMMA_SIMPLE_POLES] THEN
        MP_TAC (← ISPECL [← q r"\s. Cx x cpow (--s)", ← q r"--Cx(&n)"] CONTINUOUS_AT) THEN
        REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
        MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
        COMPLEX_DIFFERENTIABLE_TAC THEN ASM_SIMP_TAC [CX_INJ, REAL_LT_IMP_NZ],
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MP_TAC (← SPECL [← q r"x:real", ← q r"&1 / &2 - &(n + 1)"]
          ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN) THEN
        ASM_REWRITE_TAC [nopole, ← GSYM REAL_OF_NUM_ADD],
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
        MP_TAC (← SPECL [← q r"x:real", ← q r"&1 / &2 - &n"]
          ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN) THEN
        ASM_REWRITE_TAC [nopole],
        ASM_SIMP_TAC [decay]]))
    let half ← prove
     r"!x. &0 < x
         ==> integral (:real^1)
              (\t. cgamma(Cx(&1 / &2) + ii * Cx(drop t)) *
                   Cx x cpow (--(Cx(&1 / &2) + ii * Cx(drop t)))) =
             Cx(&2 * pi) * cexp(--Cx x)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      ABBREV_TAC
       (← q r"J = \m. integral (:real^1)
               (\t. cgamma(Cx(&1 / &2 - &m) + ii * Cx(drop t)) *
                    Cx x cpow (--(Cx(&1 / &2 - &m) + ii * Cx(drop t))))") THEN
      SUBGOAL_THEN
       (← q r"integral (:real^1)
         (\t. cgamma(Cx(&1 / &2) + ii * Cx(drop t)) *
              Cx x cpow (--(Cx(&1 / &2) + ii * Cx(drop t)))) =
        (J:num->complex) 0")
      SUBST1_TAC THENL
       [EXPAND_TAC "J" THEN REWRITE_TAC [REAL_SUB_RZERO], ALL_TAC] THEN
      MATCH_MP_TAC SERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [← q r"\n. (J:num->complex) n - J(n + 1)", ← q r"from 0"] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SERIES_DIFFS THEN
        REWRITE_TAC [← GSYM COMPLEX_VEC_0] THEN
        MATCH_MP_TAC LIM_NULL_COMPARISON THEN
        EXISTS_TAC
         (← q r"\m. norm(Cx(((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
                     exp(--(&1 / &2) * log x)) * pi) *
                 Cx(&2 * x) pow m / Cx(&(FACT m)))") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"m:num") THEN
          EXPAND_TAC "J" THEN REWRITE_TAC [] THEN
          MP_TAC (← ISPECL
           [← q r"\s. cgamma s * Cx x cpow (--s)", ← q r"&1 / &2 - &m",
            ← q r"((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
            exp(--(&1 / &2) * log x)) *
           (&2 * x) pow m / &(FACT m)"]
           ABSOLUTELY_INTEGRABLE_VERTICAL_LINE) THEN
          REWRITE_TAC [] THEN ANTS_TAC THENL
           [ASM_SIMP_TAC [bound] THEN
            MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
             [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_CGAMMA THEN
              REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN
              X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN X_GEN_TAC (← q r"k:num") THEN
              DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
              ASM_REWRITE_TAC [RE_ADD, RE_CX, nopole],
              REWRITE_TAC [CONTINUOUS_ON_CPOW_NEG]],
            DISCH_THEN (MP_TAC o CONJUNCT2)] THEN
          MATCH_MP_TAC (← REAL_ARITH (← q r"y = z ==> x <= y ==> x <= z")) THEN
          REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_DIV, COMPLEX_NORM_POW,
                       COMPLEX_NORM_CX, REAL_ABS_NUM] THEN
          SUBGOAL_THEN
           (← q r"abs(((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
                 exp(--(&1 / &2) * log x)) * pi) =
            ((gamma(&1 / &2) + gamma(&1 / &2 + &2)) *
             exp(--(&1 / &2) * log x)) * pi /\
            abs(&2 * x) = &2 * x")
          (CONJUNCTS_THEN SUBST1_TAC) THENL
           [REWRITE_TAC [REAL_ABS_REFL] THEN CONJ_TAC THENL
             [REPEAT (MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
              SIMP_TAC [PI_POS_LE, REAL_EXP_POS_LE] THEN
              MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
              MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC GAMMA_POS_LT THEN
              REAL_ARITH_TAC,
              ASM_REAL_ARITH_TAC],
            REWRITE_TAC [real_div] THEN REAL_ARITH_TAC],
          REWRITE_TAC [← GSYM LIM_NULL_NORM, COMPLEX_VEC_0] THEN
          MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
          MP_TAC (← SPEC (← q r"Cx(&2 * x)") CEXP_CONVERGES) THEN
          DISCH_THEN (MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
          REWRITE_TAC [COMPLEX_VEC_0]],
        SUBGOAL_THEN
         (← q r"(\n. (J:num->complex) n - J(n + 1)) =
          (\n. Cx(&2 * pi) * (--Cx x) pow n / Cx(&(FACT n)))")
        SUBST1_TAC THENL
         [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
          EXPAND_TAC "J" THEN REWRITE_TAC [] THEN ASM_SIMP_TAC [step],
          MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
          REWRITE_TAC [CEXP_CONVERGES]]]))
    prove
     r"!x c. &0 < x /\ &0 < c
         ==> ((\t. cgamma(Cx c + ii * Cx(drop t)) *
                   Cx x cpow (--(Cx c + ii * Cx(drop t))))
              has_integral Cx(&2 * pi * exp(--x))) (:real^1)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      REWRITE_TAC [HAS_INTEGRAL_INTEGRABLE_INTEGRAL] THEN
      ASM_SIMP_TAC [ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN,
                    ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
      REWRITE_TAC [CX_MUL, CX_EXP, CX_NEG] THEN
      MP_TAC (← SPEC (← q r"x:real") half) THEN
      ASM_REWRITE_TAC [CX_MUL, ← GSYM COMPLEX_MUL_ASSOC] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       (← q r"!a b. &0 < a /\ a <= b
          ==> integral (:real^1)
               (\t. cgamma(Cx a + ii * Cx(drop t)) *
                    Cx x cpow (--(Cx a + ii * Cx(drop t)))) =
              integral (:real^1)
               (\t. cgamma(Cx b + ii * Cx(drop t)) *
                    Cx x cpow (--(Cx b + ii * Cx(drop t))))")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC (← ISPECL [← q r"\s. cgamma s * Cx x cpow (--s)", ← q r"a:real", ← q r"b:real"]
          VERTICAL_LINE_INTEGRAL_SHIFT) THEN
        REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC [decay, ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN,
                      ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE,
                      ← REAL_ARITH (← q r"&0 < a /\ a <= b ==> &0 < b")] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
           [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_CGAMMA,
            REWRITE_TAC [CONTINUOUS_ON_CPOW_NEG]],
          MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
           [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_CGAMMA,
            REWRITE_TAC [HOLOMORPHIC_ON_CPOW_NEG]]] THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:complex") THEN
        STRIP_TAC THEN X_GEN_TAC (← q r"k:num") THEN
        DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN REWRITE_TAC [RE_ADD, RE_CX] THEN
        MP_TAC (← SPEC (← q r"k:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      DISJ_CASES_TAC (← REAL_ARITH (← q r"c <= &1 / &2 \/ &1 / &2 <= c")) THENL
       [ALL_TAC, CONV_TAC SYM_CONV] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV)))

  -- @@RETURN BEGIN
  pure { NORM_CGAMMA_EXP_DECAY, CGAMMA_EXP_DECAY_VERTICAL_STRIP,
         ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN, ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN,
         HAS_INTEGRAL_CAHEN_MELLIN }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Mellin inversion for exponential series; the converse of Hecke's lemma.   -/
/- (mellin.ml 3052-3438)                                                     -/
/- ------------------------------------------------------------------------- -/

structure MNF where
  -- @@FIELDS
  MELLIN_INVERSION_EXP_SERIES : thm
  MELLIN_EXP_SERIES_DECAY : thm
  HECKE_MELLIN_CONVERSE_LINE_INTEGRALS : thm
  HECKE_MELLIN_CONVERSE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMNF [HolBase] (D : MellinDeps) (BMNA : MNA) (BMNC : MNC) (BMND : MND) (BMNE : MNE) :
    ExceptT String IO MNF := do
  -- @@SCOPE BEGIN
  let { ABSOLUTELY_INTEGRABLE_SERIES, REAL_SUMMABLE_EXP_SERIES, SUMMABLE_EXP_SERIES,
        .. } := BMNA
  let { CGAMMA_DECAY_VERTICAL_STRIP_POS, .. } := BMNC
  let { ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE,
        VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER, .. } := BMND
  let { ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN, HAS_INTEGRAL_CAHEN_MELLIN, .. } := BMNE
  let { SERIES_LIFT_ABSCONV_IMP_CONV, .. } := D.qtopology
  let { REAL_SUMMABLE, REAL_SUMS, REAL_SUMS_INFSUM, .. } := D.gm.ky.mt.rzc
  let { REAL_SUMMABLE_EQ, REAL_SUMMABLE_LMUL, .. } := D.gm.ky.mt.rzd
  let { CX_EXP, REAL_EXP_ADD, REAL_EXP_MONO_LE, REAL_EXP_NEG, REAL_EXP_POS_LE,
        .. } := D.gm.ky.mt.ra.tsb
  let { LOG_MUL, .. } := D.gm.ky.mt.ra.tsd
  let { PI_POS, .. } := D.gm.ky.mt.ra.tse
  let { CPOW_ADD, CPOW_MUL_REAL, CPOW_NEG, NORM_CPOW_REAL, .. } := D.gm.ky.mt.ra.tso
  let { rpow, .. } := D.gm.ky.mt.ra.tsab
  let { CPOW_CX_INV, HOLOMORPHIC_ON_CPOW_NEG, .. } := D.gm.ky.mt.ra.tsag
  let { SERIES_BOUND, .. } := D.gm.ky.mt.ra.qtopology
  let { SERIES_COMPLEX_LMUL, .. } := D.gm.ky.mt.ra.ts.knc
  let { HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_SUBSET,
        .. } := D.gm.ky.mt.ra.ts.kne
  let { HOLOMORPHIC_ON_MUL, .. } := D.gm.ky.mt.ra.ts.knh
  let { ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL, HAS_INTEGRAL_COMPLEX_LMUL,
        INTEGRAL_COMPLEX_LMUL, .. } := D.gm.ky.mt.ra.ts.kno
  let { SUMMABLE_EQ, .. } := D.gm.ky.mt.ra.ts.qtopology
  let { complex_div, RE, .. } := D.gm.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_MUL_AC, COMPLEX_MUL_ASSOC, .. } := D.gm.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_TRAD, CX_INJ, CX_MUL, CX_NEG, CX_SUB, IM_CX, IM_SUB, RE_CX, RE_NEG, RE_SUB,
        .. } := D.gm.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.gm.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_INV, .. } := D.gm.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, .. } := D.gm.ky.mt.ra.ts.cn.cxf
  let { REAL_CX, .. } := D.gm.ky.mt.ra.ts.cn.cxi
  let { SUMS_INFSUM, .. } := D.gm.ky.mt.ra.ts.cn.qtopology
  let { ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE, ABSOLUTELY_INTEGRABLE_NORM,
        .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration1
  let { HAS_INTEGRAL_EQ, HAS_INTEGRAL_INTEGRABLE, HAS_INTEGRAL_INTEGRABLE_INTEGRAL,
        HAS_INTEGRAL_REFLECT_GEN, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration2
  let { INTEGRAL_CMUL, INTEGRAL_UNIQUE, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration3
  let { SERIES_UNIQUE, SUMS_EQ, .. } := D.gm.ky.mt.ra.ts.cn.ms.qtopology2
  let { ASM_REAL_ARITH_TAC, MESON, REAL_ARITH, REAL_ARITH_TAC,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx
  let { REAL_SUB_LZERO, .. } := D.gm.ky.mt.ra.ts.cn.cx.cpx
  let { ARITH, ETA_AX, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IMP_CONJ, IMP_CONJ_ALT, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_UNIV, REAL_ABS_MUL, REAL_ABS_POS, REAL_ADD_LDISTRIB,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LT_IMP_LE, REAL_LT_INV_EQ, REAL_LT_MUL,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_MUL_LNEG, REAL_POS, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, SUBSET_UNIV, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core6
  let { DROP_CMUL, LIFT_CMUL, LIFT_EQ, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec2
  let { NORM_POS_LE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { REFLECT_UNIV, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.qvec
  let { REAL_POW_NEG, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.qsession
  let { DROP_NEG, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.pt.qvec
  -- @@SCOPE END

  -- Mellin inversion for exponential series: the inverse of
  -- MELLIN_EXP_SERIES. The Cahen-Mellin integral is applied to each term, and
  -- the series is integrated termwise. The Mellin transform Gamma(z) sum c n
  -- / (l n)^z decays like 1 / (1 + Im(z)^2) on a line of absolute
  -- convergence.

  let MELLIN_INVERSION_EXP_SERIES ← prove
   r"!c:num->complex l s x y.
        (!n. n IN s ==> &0 < l n) /\ &0 < x /\ &0 < y /\
        real_summable s (\n. norm(c n) / l n rpow x)
        ==> summable s (\n. c n * cexp(--Cx(l n * y))) /\
            (\t. cgamma(Cx x + ii * Cx(drop t)) *
                 infsum s (\n. c n / Cx(l n) cpow (Cx x + ii * Cx(drop t))) *
                 Cx y cpow (--(Cx x + ii * Cx(drop t))))
            absolutely_integrable_on (:real^1) /\
            ((\t. cgamma(Cx x + ii * Cx(drop t)) *
                  infsum s (\n. c n / Cx(l n) cpow (Cx x + ii * Cx(drop t))) *
                  Cx y cpow (--(Cx x + ii * Cx(drop t))))
             has_integral
             Cx(&2 * pi) * infsum s (\n. c n * cexp(--Cx(l n * y))))
            (:real^1)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC (← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")) THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUMMABLE_EXP_SERIES THEN
      MATCH_MP_TAC REAL_SUMMABLE_EXP_SERIES THEN
      EXISTS_TAC (← q r"x:real") THEN ASM_REWRITE_TAC [],
      DISCH_TAC] THEN
    SUBGOAL_THEN (← q r"!n:num. n IN s ==> &0 < l n * y") ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_LT_MUL], ALL_TAC] THEN
    SUBGOAL_THEN (← q r"!n:num. ~(x + &n = &0)") ASSUME_TAC THENL
     [GEN_TAC THEN MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    ABBREV_TAC
     (← q r"G = drop(integral (:real^1)
              (\t. lift(norm(cgamma(Cx x + ii * Cx(drop t))))))") THEN
    MP_TAC (← ISPECL
     [← q r"\n t. (c:num->complex) n *
           cgamma(Cx x + ii * Cx(drop t)) *
           Cx(l n * y) cpow (--(Cx x + ii * Cx(drop t)))",
      ← q r"\t. cgamma(Cx x + ii * Cx(drop t)) *
         infsum s (\n. (c:num->complex) n /
                       Cx(l n) cpow (Cx x + ii * Cx(drop t))) *
         Cx y cpow (--(Cx x + ii * Cx(drop t)))",
      ← q r"(:real^1)", ← q r"s:num->bool"] ABSOLUTELY_INTEGRABLE_SERIES) THEN
    REWRITE_TAC [IN_UNIV] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
        MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN THEN ASM_SIMP_TAC [],
        MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
        EXISTS_TAC
         (← q r"\n. (exp(--x * log y) * G) *
              norm((c:num->complex) n) / l n rpow x") THEN
        ASM_SIMP_TAC [REAL_SUMMABLE_LMUL] THEN X_GEN_TAC (← q r"n:num") THEN
        DISCH_TAC THEN
        SUBGOAL_THEN
         (← q r"(\t. lift(norm((c:num->complex) n *
                         cgamma(Cx x + ii * Cx(drop t)) *
                         Cx(l n * y) cpow (--(Cx x + ii * Cx(drop t)))))) =
          (\t. (norm(c n) * exp(--x * log(l n * y))) %
               lift(norm(cgamma(Cx x + ii * Cx(drop t)))))")
        SUBST1_TAC THENL
         [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"t:real^1") THEN
          REWRITE_TAC [← GSYM LIFT_CMUL, LIFT_EQ, COMPLEX_NORM_MUL] THEN
          ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, RE_NEG] THEN
          REWRITE_TAC [← GSYM COMPLEX_TRAD, RE] THEN REAL_ARITH_TAC,
          ALL_TAC] THEN
        SUBGOAL_THEN
         (← q r"(\t. lift(norm(cgamma(Cx x + ii * Cx(drop t))))) integrable_on
          (:real^1)")
        ASSUME_TAC THENL
         [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
          MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN
          ASM_SIMP_TAC [ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE],
          ALL_TAC] THEN
        ASM_SIMP_TAC [INTEGRAL_CMUL, DROP_CMUL] THEN
        ASM_SIMP_TAC [LOG_MUL, rpow, real_div, ← GSYM REAL_EXP_NEG,
                      REAL_ADD_LDISTRIB, REAL_EXP_ADD] THEN
        REWRITE_TAC [REAL_MUL_LNEG] THEN REAL_ARITH_TAC,
        X_GEN_TAC (← q r"t:real^1") THEN
        ABBREV_TAC (← q r"z = Cx x + ii * Cx(drop t)") THEN
        SUBGOAL_THEN (← q r"Re z = x") ASSUME_TAC THENL
         [EXPAND_TAC "z" THEN REWRITE_TAC [← GSYM COMPLEX_TRAD, RE], ALL_TAC] THEN
        SUBGOAL_THEN
         (← q r"((\n. (cgamma z * Cx y cpow (--z)) *
                (c:num->complex) n / Cx(l n) cpow z) sums
           (cgamma z * Cx y cpow (--z)) *
           infsum s (\n. c n / Cx(l n) cpow z)) s")
        MP_TAC THENL
         [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC [SUMS_INFSUM] THEN
          MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
          FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE]) THEN
          MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMMABLE_EQ) THEN
          X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [o_DEF] THEN
          AP_TERM_TAC THEN
          ASM_SIMP_TAC [COMPLEX_NORM_DIV, NORM_CPOW_REAL, REAL_CX, RE_CX, rpow],
          ALL_TAC] THEN
        MATCH_MP_TAC (← MESON [SUMS_EQ]
         (← q r"(!n. n IN s ==> f n = g n) /\ a = b
          ==> ((f:num->complex) sums a) s ==> (g sums b) s")) THEN
        CONJ_TAC THENL [ALL_TAC, REWRITE_TAC [COMPLEX_MUL_AC]] THEN
        X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [CX_MUL] THEN
        ASM_SIMP_TAC [CPOW_MUL_REAL, REAL_CX, RE_CX, REAL_LT_IMP_LE] THEN
        REWRITE_TAC [CPOW_NEG, complex_div, COMPLEX_MUL_AC]],
      ALL_TAC] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC [] THEN
    ASM_SIMP_TAC [HAS_INTEGRAL_INTEGRABLE_INTEGRAL,
                  ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] SERIES_UNIQUE) THEN
    MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC
     (← q r"\n. Cx(&2 * pi) * (c:num->complex) n * cexp(--Cx(l n * y))") THEN
    CONJ_TAC THENL
     [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
      MP_TAC (← SPECL [← q r"(l:num->real) n * y", ← q r"x:real"]
        HAS_INTEGRAL_CAHEN_MELLIN) THEN
      ASM_SIMP_TAC [] THEN DISCH_TAC THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE) THEN
      ASM_SIMP_TAC [INTEGRAL_COMPLEX_LMUL] THEN
      FIRST_X_ASSUM (SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
      REWRITE_TAC [CX_MUL, CX_EXP, CX_NEG] THEN CONV_TAC COMPLEX_RING,
      MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_REWRITE_TAC [SUMS_INFSUM]]))

  let MELLIN_EXP_SERIES_DECAY ← prove
   r"!c:num->complex l s x.
        (!n. n IN s ==> &0 < l n) /\ &0 < x /\
        real_summable s (\n. norm(c n) / l n rpow x)
        ==> ?B. !z. Re z = x
                    ==> norm(cgamma z *
                             infsum s (\n. c n / Cx(l n) cpow z)) *
                        (&1 + Im z pow 2) <= B"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"x:real", ← q r"x:real"] CGAMMA_DECAY_VERTICAL_STRIP_POS) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"C:real")) THEN
    EXISTS_TAC
     (← q r"C * real_infsum s (\n. norm((c:num->complex) n) / l n rpow x)") THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    REWRITE_TAC [COMPLEX_NORM_MUL] THEN
    ONCE_REWRITE_TAC [← REAL_ARITH (← q r"(p * q) * r:real = (p * r) * q")] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [NORM_POS_LE] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [NORM_POS_LE] THEN
      MP_TAC (← SPEC (← q r"Im z") REAL_LE_POW_2) THEN REAL_ARITH_TAC,
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [REAL_LE_REFL],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!n. n IN s
        ==> norm((c:num->complex) n / Cx(l n) cpow z) =
            norm(c n) / l n rpow x")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC [COMPLEX_NORM_DIV, NORM_CPOW_REAL, REAL_CX, RE_CX, rpow],
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [← q r"\n. (c:num->complex) n / Cx(l n) cpow z",
      ← q r"\n. norm((c:num->complex) n) / l n rpow x", ← q r"s:num->bool"] THEN
    ASM_SIMP_TAC [← GSYM REAL_SUMS, REAL_SUMS_INFSUM, SUMS_INFSUM,
                  REAL_LE_REFL] THEN
    MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
    FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE]) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMMABLE_EQ) THEN
    ASM_SIMP_TAC [o_DEF]))

  -- The core of the converse theorems: the converse of Hecke's lemma
  -- (HECKE_MELLIN_GEN) for two exponential series. If the Mellin transform
  -- Gamma(z) sum a n / (l n)^z of the first series continues to an entire
  -- function L of finite order in vertical strips, and L(k - z) is e times
  -- the Mellin transform of the second series on a line of absolute
  -- convergence, then sum a n exp(-l n y) = e y^(-k) sum b n exp(-m n / y) (y
  -- > 0). The line Re z = x of Mellin inversion is moved to Re z = k - x; the
  -- first theorem has the integrals along the two lines. The last form allows
  -- constant terms A and B, that is, simple poles of the two Mellin
  -- transforms at 0 and k, which contribute their residues.

  let HECKE_MELLIN_CONVERSE_LINE_INTEGRALS ← prove
   r"!(a:num->complex) (b:num->complex) l m s t L e k x y.
        (!n. n IN s ==> &0 < l n) /\
        (!n. n IN t ==> &0 < m n) /\
        &0 < x /\ &0 < y /\
        real_summable s (\n. norm(a n) / l n rpow x) /\
        real_summable t (\n. norm(b n) / m n rpow x) /\
        (!z. Re z = x
             ==> L z = cgamma z * infsum s (\n. a n / Cx(l n) cpow z)) /\
        (!z. Re z = x
             ==> L(Cx k - z) =
                 e * cgamma z * infsum t (\n. b n / Cx(m n) cpow z))
        ==> ((\r. L(Cx x + ii * Cx(drop r)) *
                  Cx y cpow (--(Cx x + ii * Cx(drop r))))
             has_integral
             Cx(&2 * pi) * infsum s (\n. a n * cexp(--Cx(l n * y))))
            (:real^1) /\
            ((\r. L(Cx(k - x) + ii * Cx(drop r)) *
                  Cx y cpow (--(Cx(k - x) + ii * Cx(drop r))))
             has_integral
             (e * Cx y cpow (--Cx k)) *
             Cx(&2 * pi) * infsum t (\n. b n * cexp(--Cx(m n * inv y))))
            (:real^1) /\
            (?B. !z. Re z = x \/ Re z = k - x
                     ==> norm(L z * Cx y cpow (--z)) * (&1 + Im z pow 2)
                         <= B)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"l:num->real", ← q r"s:num->bool", ← q r"x:real"]
      MELLIN_EXP_SERIES_DECAY) THEN
    MP_TAC (← ISPECL [← q r"b:num->complex", ← q r"m:num->real", ← q r"t:num->bool", ← q r"x:real"]
      MELLIN_EXP_SERIES_DECAY) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"Bb:real") (LABEL_TAC "bb")) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"Ba:real") (LABEL_TAC "ba")) THEN
    MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"l:num->real", ← q r"s:num->bool", ← q r"x:real",
                      ← q r"y:real"] MELLIN_INVERSION_EXP_SERIES) THEN
    MP_TAC (← ISPECL [← q r"b:num->complex", ← q r"m:num->real", ← q r"t:num->bool", ← q r"x:real",
                      ← q r"inv y:real"] MELLIN_INVERSION_EXP_SERIES) THEN
    ASM_REWRITE_TAC [REAL_LT_INV_EQ] THEN
    DISCH_THEN (LABEL_TAC "ib" o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN (LABEL_TAC "ia" o CONJUNCT2 o CONJUNCT2) THEN
    SUBGOAL_THEN
     (← q r"!z. Re z = x
        ==> (L:complex->complex)(Cx k - z) * Cx y cpow (--(Cx k - z)) =
            (e * Cx y cpow (--Cx k)) *
            (cgamma z * infsum t (\n. b n / Cx(m n) cpow z)) *
            Cx(inv y) cpow (--z)")
    (LABEL_TAC "fb") THENL
     [X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN ASM_SIMP_TAC [] THEN
      REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"--(k - z):complex = --k + z")), CPOW_ADD] THEN
      ASM_SIMP_TAC [CPOW_CX_INV, REAL_LT_IMP_LE, CPOW_NEG, COMPLEX_INV_INV] THEN
      CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!u z. &0 < u /\ Re z = x ==> norm(Cx u cpow (--z)) = exp(--x * log u)")
    (LABEL_TAC "nm") THENL
     [SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, RE_NEG], ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REMOVE_THEN "ia" MP_TAC THEN
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] HAS_INTEGRAL_EQ) THEN
      X_GEN_TAC (← q r"r:real^1") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
      SUBGOAL_THEN
       (← q r"(L:complex->complex)(Cx x + ii * Cx(drop r)) =
        cgamma(Cx x + ii * Cx(drop r)) *
        infsum s (\n. a n / Cx(l n) cpow (Cx x + ii * Cx(drop r)))")
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [← GSYM COMPLEX_TRAD, RE],
        REWRITE_TAC [COMPLEX_MUL_ASSOC]],
      REMOVE_THEN "ib" (MP_TAC o MATCH_MP (← MESON
       [HAS_INTEGRAL_REFLECT_GEN, REFLECT_UNIV]
       (← q r"((g:real^1->complex) has_integral i) (:real^1)
        ==> ((\r. g(--r)) has_integral i) (:real^1)"))) THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"e * Cx y cpow (--Cx k)") o
        MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] HAS_INTEGRAL_EQ) THEN
      X_GEN_TAC (← q r"r:real^1") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
      SUBGOAL_THEN
       (← q r"Cx(k - x) + ii * Cx(drop r) = Cx k - (Cx x + ii * Cx(drop(--r)))")
      SUBST1_TAC THENL
       [REWRITE_TAC [DROP_NEG, CX_NEG, CX_SUB] THEN CONV_TAC COMPLEX_RING,
        ALL_TAC] THEN
      USE_THEN "fb" (MP_TAC o SPEC (← q r"Cx x + ii * Cx(drop(--r))")) THEN
      ANTS_TAC THENL
       [REWRITE_TAC [← GSYM COMPLEX_TRAD, RE], DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC [COMPLEX_MUL_ASSOC],
      EXISTS_TAC
       (← q r"abs(Ba * exp(--x * log y)) +
        abs(norm(e * Cx y cpow (--Cx k)) * Bb * exp(--x * log(inv y)))") THEN
      X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THENL
       [MATCH_MP_TAC (← REAL_ARITH (← q r"p <= a ==> p <= abs a + abs b")) THEN
        ASM_SIMP_TAC [] THEN
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [COMPLEX_NORM_MUL] THEN
        ONCE_REWRITE_TAC [← REAL_ARITH (← q r"(p * q) * r:real = (p * r) * q")] THEN
        USE_THEN "nm" (fun th => ASM_SIMP_TAC [th]) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [REAL_EXP_POS_LE],
        MATCH_MP_TAC (← REAL_ARITH (← q r"p <= b ==> p <= abs a + abs b")) THEN
        SUBGOAL_THEN
         (← q r"Re(Cx k - z) = x /\ Im(Cx k - z) pow 2 = Im z pow 2")
        STRIP_ASSUME_TAC THENL
         [REWRITE_TAC [RE_SUB, IM_SUB, RE_CX, IM_CX, REAL_SUB_LZERO,
                       REAL_POW_NEG, ARITH] THEN
          ASM_REAL_ARITH_TAC,
          ALL_TAC] THEN
        USE_THEN "fb" (MP_TAC o SPEC (← q r"Cx k - z")) THEN
        REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx k - (Cx k - z) = z"))] THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN SUBST1_TAC] THEN
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [COMPLEX_NORM_MUL] THEN
        GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
         [COMPLEX_NORM_MUL] THEN
        USE_THEN "nm" (fun th => ASM_SIMP_TAC [th, REAL_LT_INV_EQ]) THEN
        REWRITE_TAC [← GSYM REAL_MUL_ASSOC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE] THEN
        ONCE_REWRITE_TAC [← REAL_ARITH (← q r"p * q * r:real = (p * r) * q")] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN
        FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        REMOVE_THEN "bb" MATCH_MP_TAC THEN ASM_REWRITE_TAC []]]))

  let HECKE_MELLIN_CONVERSE ← prove
   r"!(a:num->complex) (b:num->complex) l m s t L e k x.
        (!n. n IN s ==> &0 < l n) /\
        (!n. n IN t ==> &0 < m n) /\
        &0 < x /\
        real_summable s (\n. norm(a n) / l n rpow x) /\
        real_summable t (\n. norm(b n) / m n rpow x) /\
        L holomorphic_on (:complex) /\
        (!u v. ?C D. !z. u <= Re z /\ Re z <= v
                         ==> norm(L z) <= C * exp(D * abs(Im z))) /\
        (!z. Re z = x
             ==> L z = cgamma z * infsum s (\n. a n / Cx(l n) cpow z)) /\
        (!z. Re z = x
             ==> L(Cx k - z) =
                 e * cgamma z * infsum t (\n. b n / Cx(m n) cpow z))
        ==> !y. &0 < y
                ==> infsum s (\n. a n * cexp(--Cx(l n * y))) =
                    e * Cx y cpow (--Cx k) *
                    infsum t (\n. b n * cexp(--Cx(m n * inv y)))"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN
    MP_TAC (← ISPECL
     [← q r"a:num->complex", ← q r"b:num->complex", ← q r"l:num->real", ← q r"m:num->real",
      ← q r"s:num->bool", ← q r"t:num->bool", ← q r"L:complex->complex", ← q r"e:complex",
      ← q r"k:real", ← q r"x:real", ← q r"y:real"] HECKE_MELLIN_CONVERSE_LINE_INTEGRALS) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP INTEGRAL_UNIQUE)
     (CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP INTEGRAL_UNIQUE)
       (X_CHOOSE_TAC (← q r"B:real")))) THEN
    SUBGOAL_THEN
     (← q r"!p q. p <= q /\ (p = x /\ q = k - x \/ p = k - x /\ q = x)
          ==> integral (:real^1)
                (\r. (L:complex->complex)(Cx p + ii * Cx(drop r)) *
                     Cx y cpow (--(Cx p + ii * Cx(drop r)))) =
              integral (:real^1)
                (\r. L(Cx q + ii * Cx(drop r)) *
                     Cx y cpow (--(Cx q + ii * Cx(drop r))))")
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
      UNDISCH_TAC
       (← q r"!u v. ?C D. !z. u <= Re z /\ Re z <= v
                      ==> norm((L:complex->complex) z) <=
                          C * exp(D * abs(Im z))") THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"C:real") (X_CHOOSE_TAC (← q r"D:real")) o
        SPECL [← q r"p:real", ← q r"q:real"]) THEN
      MP_TAC (← ISPECL
       [← q r"\z. (L:complex->complex) z * Cx y cpow (--z)",
        ← q r"p:real", ← q r"q:real", ← q r"B:real",
        ← q r"C * exp((abs p + abs q) * abs(log y))", ← q r"D:real"]
       VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL [ALL_TAC, SIMP_TAC []] THEN
      ASM_REWRITE_TAC [] THEN
      SUBGOAL_THEN
       (← q r"(\z. (L:complex->complex) z * Cx y cpow (--z)) holomorphic_on (:complex)")
      ASSUME_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        ASM_REWRITE_TAC [ETA_AX, HOLOMORPHIC_ON_CPOW_NEG],
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_SUBSET,
                     SUBSET_UNIV],
        ASM_SMT_TAC [HOLOMORPHIC_ON_SUBSET, SUBSET_UNIV],
        X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
        REWRITE_TAC [COMPLEX_NORM_MUL] THEN
        ONCE_REWRITE_TAC [← REAL_ARITH (← q r"(c * e1) * e2:real = (c * e2) * e1")] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC [NORM_POS_LE] THEN
        ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, RE_NEG,
                      REAL_EXP_MONO_LE] THEN
        MATCH_MP_TAC (← REAL_ARITH (← q r"abs(r * l) <= c ==> --r * l <= c")) THEN
        REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC [REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC,
        X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC []],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"integral (:real^1)
        (\r. (L:complex->complex)(Cx x + ii * Cx(drop r)) *
             Cx y cpow (--(Cx x + ii * Cx(drop r)))) =
      integral (:real^1)
        (\r. L(Cx(k - x) + ii * Cx(drop r)) *
             Cx y cpow (--(Cx(k - x) + ii * Cx(drop r))))")
    MP_TAC THENL
     [DISJ_CASES_TAC (← REAL_ARITH (← q r"x <= k - x \/ k - x <= x")) THENL
       [ALL_TAC, CONV_TAC SYM_CONV] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC (← ExceptT.mk (COMPLEX_FIELD
     (← q r"~(p = Cx(&0)) ==> p * u = (e * w) * p * v ==> u = e * w * v"))) THEN
    REWRITE_TAC [CX_INJ] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC))

  -- @@RETURN BEGIN
  pure { MELLIN_INVERSION_EXP_SERIES, MELLIN_EXP_SERIES_DECAY,
         HECKE_MELLIN_CONVERSE_LINE_INTEGRALS, HECKE_MELLIN_CONVERSE }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The converse of Hecke's lemma with constant terms; Dirichlet series;      -/
/- bounded vertical strips imply finite order.  (mellin.ml 3439-3878)        -/
/- ------------------------------------------------------------------------- -/

structure MNG where
  -- @@FIELDS
  HECKE_MELLIN_CONVERSE_GEN : thm
  DIRICHLET_SERIES_SCALE : thm
  MELLIN_INVERSION_DIRICHLET_SERIES : thm
  HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES : thm
  HECKE_MELLIN_CONVERSE_GEN_DIRICHLET_SERIES : thm
  BOUNDED_VERTICAL_STRIPS_IMP_FINITE_ORDER : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMNG [HolBase] (D : MellinDeps) (BMNC : MNC) (BMND : MND) (BMNF : MNF) :
    ExceptT String IO MNG := do
  -- @@SCOPE BEGIN
  let { VERTICAL_LINE_INTEGRAL_SHIFT_POLES, .. } := BMNC
  let { VERTICAL_STRIP_DECAY, .. } := BMND
  let { HECKE_MELLIN_CONVERSE, HECKE_MELLIN_CONVERSE_LINE_INTEGRALS,
        MELLIN_INVERSION_EXP_SERIES, .. } := BMNF
  let { SERIES_LIFT_ABSCONV_IMP_CONV, .. } := D.qtopology
  let { POLE_LEMMA_OPEN, .. } := D.gm.kyav
  let { REAL_SUMMABLE, .. } := D.gm.ky.mt.rzc
  let { REAL_SUMMABLE_EQ, REAL_SUMMABLE_LMUL, .. } := D.gm.ky.mt.rzd
  let { REAL_EXP_0, REAL_EXP_MONO_LE, REAL_EXP_POS_LT, .. } := D.gm.ky.mt.ra.tsb
  let { PI_POS, .. } := D.gm.ky.mt.ra.tse
  let { CPOW_MUL_REAL, CPOW_N, NORM_CPOW_REAL, .. } := D.gm.ky.mt.ra.tso
  let { rpow, RPOW_MUL, .. } := D.gm.ky.mt.ra.tsab
  let { HOLOMORPHIC_ON_CPOW_NEG, .. } := D.gm.ky.mt.ra.tsag
  let { SERIES_COMPLEX_LMUL, .. } := D.gm.ky.mt.ra.ts.knc
  let { HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_SUBSET,
        .. } := D.gm.ky.mt.ra.ts.kne
  let { HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_SUB,
        .. } := D.gm.ky.mt.ra.ts.knh
  let { SUMMABLE_EQ, .. } := D.gm.ky.mt.ra.ts.qtopology
  let { IN_FROM, .. } := D.gm.ky.mt.ra.ts.qmisc
  let { complex_div, complex_pow, RE, .. } := D.gm.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_MUL_AC, COMPLEX_MUL_ASSOC, COMPLEX_NEG_0, .. } := D.gm.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_TRAD, CX_INJ, CX_MUL, IM_CX, IM_SUB, RE_CX, RE_NEG, RE_SUB,
        .. } := D.gm.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.gm.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_MUL, .. } := D.gm.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, .. } := D.gm.ky.mt.ra.ts.cn.cxf
  let { COMPLEX_NORM_GE_RE_IM, .. } := D.gm.ky.mt.ra.ts.cn.cxg
  let { REAL_CX, .. } := D.gm.ky.mt.ra.ts.cn.cxi
  let { INFSUM_UNIQUE, SUMS_INFSUM, .. } := D.gm.ky.mt.ra.ts.cn.qtopology
  let { HAS_INTEGRAL_INTEGRABLE, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration2
  let { INTEGRAL_UNIQUE, .. } := D.gm.ky.mt.ra.ts.cn.ms.qintegration3
  let { SUMS_EQ, .. } := D.gm.ky.mt.ra.ts.cn.ms.qtopology2
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON, NORM_ARITH, REAL_ARITH, REAL_ARITH_TAC,
        .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx
  let { ARITH, ARITH_EQ, ETA_AX, FINITE_NUMSEG, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, IMP_CONJ, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_NUMSEG, LE_1, MONO_EXISTS, REAL_ABS_MUL, REAL_ABS_POS,
        REAL_ADD_LDISTRIB, REAL_ADD_RDISTRIB, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_MUL, REAL_LE_ADD, REAL_LE_ADD2, REAL_LE_DIV, REAL_LE_INV2,
        REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_POW_2,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LT_IMP_NZ,
        REAL_LT_MUL, REAL_MAX_LE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_SYM,
        REAL_OF_NUM_LT, REAL_POS, REAL_POW2_ABS, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, SUBSET_UNIV, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.misc
  let { NORM_POS_LE, NORM_TRIANGLE, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { bounded, OPEN_UNIV, .. } := D.gm.ky.mt.ra.ts.cn.cx.cvx.top5
  let { VSUM_2, .. } := D.gm.ky.mt.ra.ts.cn.ms.ig.dv.dg.qvec
  -- @@SCOPE END

  let HECKE_MELLIN_CONVERSE_GEN ← prove
   r"!(a:num->complex) (b:num->complex) l m s t X A B e k x.
        (!n. n IN s ==> &0 < l n) /\
        (!n. n IN t ==> &0 < m n) /\
        &0 < x /\ k < x /\
        real_summable s (\n. norm(a n) / l n rpow x) /\
        real_summable t (\n. norm(b n) / m n rpow x) /\
        X holomorphic_on (:complex) /\
        (!u v. ?C D. !z. u <= Re z /\ Re z <= v
                         ==> norm(X z) <= C * exp(D * abs(Im z))) /\
        (!z. Re z = x
             ==> X z - A / z - e * B / (Cx k - z) =
                 cgamma z * infsum s (\n. a n / Cx(l n) cpow z)) /\
        (!z. Re z = x
             ==> X(Cx k - z) - A / (Cx k - z) - e * B / z =
                 e * cgamma z * infsum t (\n. b n / Cx(m n) cpow z))
        ==> !y. &0 < y
                ==> infsum s (\n. a n * cexp(--Cx(l n * y))) + A =
                    e * Cx y cpow (--Cx k) *
                    (infsum t (\n. b n * cexp(--Cx(m n * inv y))) + B)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN
    ABBREV_TAC
     (← q r"P = \z. (X:complex->complex) z - A / z - e * B / (Cx k - z)") THEN
    MP_TAC (← ISPECL
     [← q r"a:num->complex", ← q r"b:num->complex", ← q r"l:num->real", ← q r"m:num->real",
      ← q r"s:num->bool", ← q r"t:num->bool", ← q r"P:complex->complex", ← q r"e:complex",
      ← q r"k:real", ← q r"x:real", ← q r"y:real"] HECKE_MELLIN_CONVERSE_LINE_INTEGRALS) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [EXPAND_TAC "P" THEN
      ASM_SIMP_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx k - (Cx k - z) = z"))],
      ALL_TAC] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ia")
     (CONJUNCTS_THEN2 (LABEL_TAC "ib") (X_CHOOSE_THEN (← q r"B0:real")
       (LABEL_TAC "bd")))) THEN
    ABBREV_TAC (← q r"Gm = exp((abs(k - x) + abs x) * abs(log y))") THEN
    SUBGOAL_THEN
     (← q r"!z. k - x <= Re z /\ Re z <= x ==> norm(Cx y cpow (--z)) <= Gm")
    (LABEL_TAC "gm") THENL
     [X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
      ASM_SIMP_TAC [NORM_CPOW_REAL, REAL_CX, RE_CX, RE_NEG] THEN
      EXPAND_TAC "Gm" THEN REWRITE_TAC [REAL_EXP_MONO_LE] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"abs(r * l) <= c ==> --r * l <= c")) THEN
      REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC [REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"&0 < Gm") ASSUME_TAC THENL
     [EXPAND_TAC "Gm" THEN REWRITE_TAC [REAL_EXP_POS_LT], ALL_TAC] THEN
    ABBREV_TAC (← q r"R = (norm(A:complex) + norm(e * B:complex)) * Gm") THEN
    SUBGOAL_THEN (← q r"&0 <= R") ASSUME_TAC THENL
     [EXPAND_TAC "R" THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC [REAL_LT_IMP_LE, REAL_LE_ADD, NORM_POS_LE],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!z q. k - x <= Re z /\ Re z <= x /\
          &0 < q /\ q <= norm z /\ q <= norm(Cx k - z)
          ==> norm((A / z + e * B / (Cx k - z)) * Cx y cpow (--z)) <= R / q")
    (LABEL_TAC "qb") THENL
     [REPEAT STRIP_TAC THEN EXPAND_TAC "R" THEN
      REWRITE_TAC [COMPLEX_NORM_MUL, real_div] THEN
      ONCE_REWRITE_TAC [← REAL_ARITH (← q r"(p * g) * i:real = (p * i) * g")] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC [NORM_POS_LE] THEN
      REWRITE_TAC [REAL_ADD_RDISTRIB] THEN
      MATCH_MP_TAC (← NORM_ARITH
       (← q r"norm(u:complex) <= p /\ norm(v:complex) <= r
        ==> norm(u + v) <= p + r")) THEN
      REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_DIV, real_div,
                   ← GSYM REAL_MUL_ASSOC] THEN
      CONJ_TAC THEN
      REPEAT (MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE]) THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!e0. &0 < e0
         ==> ?h. !z. k - x <= Re z /\ Re z <= x /\ h <= abs(Im z)
                     ==> norm((X:complex->complex) z * Cx y cpow (--z)) < e0")
    (LABEL_TAC "hd") THENL
     [UNDISCH_TAC
       (← q r"!u v. ?C D. !z. u <= Re z /\ Re z <= v
                      ==> norm((X:complex->complex) z) <=
                          C * exp(D * abs(Im z))") THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"C:real") (X_CHOOSE_TAC (← q r"D:real")) o
        SPECL [← q r"k - x:real", ← q r"x:real"]) THEN
      MP_TAC (← ISPECL
       [← q r"\z. (X:complex->complex) z * Cx y cpow (--z)",
        ← q r"k - x:real", ← q r"x:real",
        ← q r"&2 * B0 + R * (inv(min x (x - k)) + &1)",
        ← q r"C * Gm:real", ← q r"D:real"] VERTICAL_STRIP_DECAY) THEN
      REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      SUBGOAL_THEN
       (← q r"(\z. (X:complex->complex) z * Cx y cpow (--z)) holomorphic_on (:complex)")
      ASSUME_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        ASM_REWRITE_TAC [ETA_AX, HOLOMORPHIC_ON_CPOW_NEG],
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC,
        ASM_SMT_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_SUBSET,
                     SUBSET_UNIV],
        ASM_SMT_TAC [HOLOMORPHIC_ON_SUBSET, SUBSET_UNIV],
        X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
        REWRITE_TAC [COMPLEX_NORM_MUL] THEN
        ONCE_REWRITE_TAC [← REAL_ARITH (← q r"(c * g) * e:real = (c * e) * g")] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC [NORM_POS_LE],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"k - x <= Re z /\ Re z <= x") STRIP_ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      ABBREV_TAC (← q r"d = min x (x - k)") THEN
      SUBGOAL_THEN (← q r"&0 < d") ASSUME_TAC THENL
       [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      ABBREV_TAC (← q r"q = max d (abs(Im z))") THEN
      SUBGOAL_THEN
       (← q r"&0 < q /\ d <= q /\ abs(Im z) <= q /\ q <= norm z /\
        q <= norm(Cx k - z)")
      STRIP_ASSUME_TAC THENL
       [MP_TAC (← SPEC (← q r"z:complex") COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC (← SPEC (← q r"Cx k - z") COMPLEX_NORM_GE_RE_IM) THEN
        REWRITE_TAC [RE_SUB, IM_SUB, RE_CX, IM_CX] THEN
        EXPAND_TAC "q" THEN EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"(X:complex->complex) z * Cx y cpow (--z) =
        P z * Cx y cpow (--z) +
        (A / z + e * B / (Cx k - z)) * Cx y cpow (--z)")
      SUBST1_TAC THENL
       [EXPAND_TAC "P" THEN CONV_TAC COMPLEX_RING, ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       (← q r"(norm((P:complex->complex) z * Cx y cpow (--z)) +
         norm((A / z + e * B / (Cx k - z)) * Cx y cpow (--z))) *
        (&1 + abs(Im z))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [NORM_TRIANGLE] THEN
        REAL_ARITH_TAC,
        ALL_TAC] THEN
      REWRITE_TAC [REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"norm((P:complex->complex) z * Cx y cpow (--z)) *
          &2 * (&1 + Im z pow 2)") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE] THEN
          MP_TAC (← SPEC (← q r"abs(Im z) - &1") REAL_LE_POW_2) THEN
          MP_TAC (← SPEC (← q r"Im z") REAL_POW2_ABS) THEN
          MP_TAC (← SPEC (← q r"Im z") REAL_LE_POW_2) THEN REAL_ARITH_TAC,
          USE_THEN "bd" (MP_TAC o SPEC (← q r"z:complex")) THEN
          ANTS_TAC THENL [ASM_SMT_TAC [], REAL_ARITH_TAC]],
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"R / q * (&1 + abs(Im z))") THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
           [USE_THEN "qb" MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
            REAL_ARITH_TAC],
          REWRITE_TAC [real_div, ← GSYM REAL_MUL_ASSOC] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN
          REWRITE_TAC [REAL_ADD_LDISTRIB, REAL_MUL_RID] THEN
          MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC [],
            ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN
            ASM_SIMP_TAC [← GSYM real_div, REAL_LE_LDIV_EQ, REAL_MUL_LID]]]],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\z. (P:complex->complex) z * Cx y cpow (--z)",
      ← q r"\z. (X:complex->complex) z * Cx y cpow (--z) -
         A * (if z = Cx(&0)
              then complex_derivative (\z. Cx y cpow (--z)) (Cx(&0))
              else (Cx y cpow (--z) - Cx y cpow (--Cx(&0))) /
                   (z - Cx(&0))) +
         (e * B) * (if z = Cx k
                    then complex_derivative (\z. Cx y cpow (--z)) (Cx k)
                    else (Cx y cpow (--z) - Cx y cpow (--Cx k)) /
                         (z - Cx k))",
      ← q r"\i:num. if i = 1 then Cx(&0) else Cx k",
      ← q r"\i:num. if i = 1 then --A else e * B * Cx y cpow (--Cx k)",
      ← q r"1..2", ← q r"k - x:real", ← q r"x:real"] VERTICAL_LINE_INTEGRAL_SHIFT_POLES) THEN
    REWRITE_TAC [FINITE_NUMSEG, VSUM_2, ARITH_EQ] THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       (← q r"(\z. (X:complex->complex) z * Cx y cpow (--z) -
             A * (if z = Cx(&0)
                  then complex_derivative (\z. Cx y cpow (--z)) (Cx(&0))
                  else (Cx y cpow (--z) - Cx y cpow (--Cx(&0))) /
                       (z - Cx(&0))) +
             (e * B) * (if z = Cx k
                        then complex_derivative (\z. Cx y cpow (--z)) (Cx k)
                        else (Cx y cpow (--z) - Cx y cpow (--Cx k)) /
                             (z - Cx k)))
        holomorphic_on (:complex)")
      ASSUME_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
           [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
            ASM_REWRITE_TAC [ETA_AX, HOLOMORPHIC_ON_CPOW_NEG],
            ALL_TAC],
          ALL_TAC] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC [HOLOMORPHIC_ON_CONST] THENL
         [MP_TAC (← ISPECL [← q r"\z. Cx y cpow (--z)", ← q r"(:complex)", ← q r"Cx(&0)"]
            POLE_LEMMA_OPEN),
          MP_TAC (← ISPECL [← q r"\z. Cx y cpow (--z)", ← q r"(:complex)", ← q r"Cx k"]
            POLE_LEMMA_OPEN)] THEN
        REWRITE_TAC [OPEN_UNIV, HOLOMORPHIC_ON_CPOW_NEG],
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC,
        X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN COND_CASES_TAC THEN
        REWRITE_TAC [RE_CX] THEN ASM_REAL_ARITH_TAC,
        ASM_MESON_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_SUBSET,
                       SUBSET_UNIV],
        ASM_MESON_TAC [HOLOMORPHIC_ON_SUBSET, SUBSET_UNIV],
        X_GEN_TAC (← q r"w:complex") THEN STRIP_TAC THEN
        FIRST_X_ASSUM (fun th => tactic_of do pure (
          MP_TAC (← SPEC (← q r"1") th) THEN MP_TAC (← SPEC (← q r"2") th))) THEN
        REWRITE_TAC [IN_NUMSEG, ARITH] THEN REPEAT DISCH_TAC THEN
        ASM_REWRITE_TAC [] THEN EXPAND_TAC "P" THEN
        ASM_SIMP_TAC [COMPLEX_NEG_0, CPOW_N, CX_INJ, REAL_LT_IMP_NZ,
                      complex_pow] THEN
        MAP_EVERY UNDISCH_TAC [← q r"~(w = Cx(&0))", ← q r"~(w = Cx k)"] THEN
        CONV_TAC COMPLEX_FIELD,
        USE_THEN "ib" (ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE),
        USE_THEN "ia" (ACCEPT_TAC o MATCH_MP HAS_INTEGRAL_INTEGRABLE),
        ALL_TAC] THEN
      X_GEN_TAC (← q r"e0:real") THEN DISCH_TAC THEN
      USE_THEN "hd" (MP_TAC o SPEC (← q r"e0 / &2")) THEN
      REWRITE_TAC [REAL_HALF] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"h1:real")) THEN
      EXISTS_TAC (← q r"max h1 ((&2 * R) / e0 + &1)") THEN
      X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [REAL_MAX_LE] THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"&0 <= (&2 * R) / e0") ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&0 < abs(Im z)") ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"(P:complex->complex) z * Cx y cpow (--z) =
        X z * Cx y cpow (--z) -
        (A / z + e * B / (Cx k - z)) * Cx y cpow (--z)")
      SUBST1_TAC THENL
       [EXPAND_TAC "P" THEN CONV_TAC COMPLEX_RING, ALL_TAC] THEN
      MATCH_MP_TAC (← NORM_ARITH
       (← q r"norm(u:complex) < e / &2 /\ norm(v:complex) <= e / &2
        ==> norm(u - v) < e")) THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"R / abs(Im z)") THEN
      CONJ_TAC THENL
       [USE_THEN "qb" MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
        MP_TAC (← SPEC (← q r"z:complex") COMPLEX_NORM_GE_RE_IM) THEN
        MP_TAC (← SPEC (← q r"Cx k - z") COMPLEX_NORM_GE_RE_IM) THEN
        REWRITE_TAC [IM_SUB, IM_CX] THEN REAL_ARITH_TAC,
        ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN
        UNDISCH_TAC (← q r"(&2 * R) / e0 + &1 <= abs(Im z)") THEN
        ASM_SIMP_TAC [← REAL_ARITH (← q r"a + &1 <= b <=> a <= b - &1"),
                      REAL_LE_LDIV_EQ] THEN
        ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    REMOVE_THEN "ia" (SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REMOVE_THEN "ib" (SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    MATCH_MP_TAC (← ExceptT.mk (COMPLEX_FIELD
     (← q r"~(p = Cx(&0))
      ==> p * u - (e * w) * p * v = p * (--A + e * B * w)
          ==> u + A = e * w * (v + B)"))) THEN
    REWRITE_TAC [CX_INJ] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC))

  -- The same for Dirichlet series: the exponents are l n = l * n, and the
  -- Mellin transform of sum a n exp(-l n y) is
  -- Gamma(s) (sum a n / n^s) / l^s.

  let DIRICHLET_SERIES_SCALE ← prove
   r"!(a:num->complex) l c.
        &0 < l /\
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx c))
        ==> real_summable (from 1) (\n. norm(a n) / (l * &n) rpow c) /\
            (!z. Re z = c
                 ==> infsum (from 1) (\n. a n / Cx(l * &n) cpow z) =
                     infsum (from 1) (\n. a n / Cx(&n) cpow z) /
                     Cx l cpow z)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"!n. n IN from 1 ==> &0 < &n") ASSUME_TAC THENL
     [SIMP_TAC [IN_FROM, REAL_OF_NUM_LT, LE_1], ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_EQ THEN
      EXISTS_TAC
       (← q r"\n. inv(l rpow c) * norm((a:num->complex) n / Cx(&n) cpow Cx c)") THEN
      ASM_SIMP_TAC [REAL_SUMMABLE_LMUL] THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_TAC THEN REWRITE_TAC [RPOW_MUL] THEN
      ASM_SIMP_TAC [COMPLEX_NORM_DIV, NORM_CPOW_REAL, REAL_CX, RE_CX, rpow] THEN
      REWRITE_TAC [real_div, REAL_INV_MUL] THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN
    SUBGOAL_THEN
     (← q r"((\n. inv(Cx l cpow z) * (a:num->complex) n / Cx(&n) cpow z) sums
       inv(Cx l cpow z) * infsum (from 1) (\n. a n / Cx(&n) cpow z))
      (from 1)")
    MP_TAC THENL
     [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN REWRITE_TAC [SUMS_INFSUM] THEN
      MATCH_MP_TAC SERIES_LIFT_ABSCONV_IMP_CONV THEN
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [REAL_SUMMABLE]) THEN
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMMABLE_EQ) THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [o_DEF] THEN
      AP_TERM_TAC THEN
      ASM_SIMP_TAC [COMPLEX_NORM_DIV, NORM_CPOW_REAL, REAL_CX, RE_CX],
      ALL_TAC] THEN
    MATCH_MP_TAC (← MESON [SUMS_EQ]
     (← q r"(!n. n IN s ==> f n = g n) /\ a = b
      ==> ((f:num->complex) sums a) s ==> (g sums b) s")) THEN
    CONJ_TAC THENL
     [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [CX_MUL] THEN
      ASM_SIMP_TAC [CPOW_MUL_REAL, REAL_CX, RE_CX, REAL_LT_IMP_LE, REAL_POS] THEN
      REWRITE_TAC [complex_div, COMPLEX_INV_MUL, COMPLEX_MUL_AC],
      REWRITE_TAC [complex_div, COMPLEX_MUL_AC]]))

  let MELLIN_INVERSION_DIRICHLET_SERIES ← prove
   r"!(a:num->complex) l c y.
        &0 < l /\ &0 < c /\ &0 < y /\
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx c))
        ==> summable (from 1) (\n. a n * cexp(--Cx(l * &n * y))) /\
            (\t. cgamma(Cx c + ii * Cx(drop t)) *
                 infsum (from 1)
                  (\n. a n / Cx(&n) cpow (Cx c + ii * Cx(drop t))) /
                 Cx l cpow (Cx c + ii * Cx(drop t)) *
                 Cx y cpow (--(Cx c + ii * Cx(drop t))))
            absolutely_integrable_on (:real^1) /\
            ((\t. cgamma(Cx c + ii * Cx(drop t)) *
                  infsum (from 1)
                   (\n. a n / Cx(&n) cpow (Cx c + ii * Cx(drop t))) /
                  Cx l cpow (Cx c + ii * Cx(drop t)) *
                  Cx y cpow (--(Cx c + ii * Cx(drop t))))
             has_integral
             Cx(&2 * pi) * infsum (from 1) (\n. a n * cexp(--Cx(l * &n * y))))
            (:real^1)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"l:real", ← q r"c:real"]
      DIRICHLET_SERIES_SCALE) THEN
    ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!u. infsum (from 1)
         (\n. (a:num->complex) n / Cx(l * &n) cpow (Cx c + ii * Cx u)) =
        infsum (from 1) (\n. a n / Cx(&n) cpow (Cx c + ii * Cx u)) /
        Cx l cpow (Cx c + ii * Cx u)")
    ASSUME_TAC THENL
     [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC [← GSYM COMPLEX_TRAD, RE],
      ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"\n. l * &n", ← q r"from 1", ← q r"c:real",
                      ← q r"y:real"]
      MELLIN_INVERSION_EXP_SERIES) THEN
    ASM_REWRITE_TAC [← GSYM REAL_MUL_ASSOC] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC [IN_FROM, REAL_LT_MUL, REAL_OF_NUM_LT, LE_1]))

  let HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES ← prove
   r"!(a:num->complex) (b:num->complex) l La Lb e k c.
        &0 < l /\ &0 < c /\
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx c)) /\
        real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx c)) /\
        La holomorphic_on (:complex) /\
        (!u v. ?C D. !s. u <= Re s /\ Re s <= v
                         ==> norm(La s) <= C * exp(D * abs(Im s))) /\
        (!s. c <= Re s
             ==> La s = cgamma s *
                        infsum (from 1) (\n. a n / Cx(&n) cpow s) /
                        Cx l cpow s) /\
        (!s. c <= Re s
             ==> Lb s = cgamma s *
                        infsum (from 1) (\n. b n / Cx(&n) cpow s) /
                        Cx l cpow s) /\
        (!s. La(Cx k - s) = e * Lb s)
        ==> !y. &0 < y
                ==> infsum (from 1) (\n. a n * cexp(--Cx(l * &n * y))) =
                    e * Cx y cpow (--Cx k) *
                    infsum (from 1) (\n. b n * cexp(--Cx(l * &n / y)))"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN
    MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"l:real", ← q r"c:real"]
      DIRICHLET_SERIES_SCALE) THEN
    MP_TAC (← ISPECL [← q r"b:num->complex", ← q r"l:real", ← q r"c:real"]
      DIRICHLET_SERIES_SCALE) THEN
    ASM_REWRITE_TAC [] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"a:num->complex", ← q r"b:num->complex", ← q r"\n. l * &n", ← q r"\n. l * &n",
      ← q r"from 1", ← q r"from 1", ← q r"La:complex->complex", ← q r"e:complex", ← q r"k:real",
      ← q r"c:real"] HECKE_MELLIN_CONVERSE) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC [IN_FROM, REAL_LT_MUL, REAL_OF_NUM_LT, LE_1, REAL_LE_REFL] THEN
      REWRITE_TAC [COMPLEX_MUL_ASSOC],
      DISCH_THEN (MP_TAC o SPEC (← q r"y:real")) THEN
      ASM_REWRITE_TAC [real_div, ← GSYM REAL_MUL_ASSOC]]))

  let HECKE_MELLIN_CONVERSE_GEN_DIRICHLET_SERIES ← prove
   r"!(a:num->complex) (b:num->complex) l X A B e k c.
        &0 < l /\ &0 < c /\ k < c /\
        real_summable (from 1) (\n. norm(a n / Cx(&n) cpow Cx c)) /\
        real_summable (from 1) (\n. norm(b n / Cx(&n) cpow Cx c)) /\
        X holomorphic_on (:complex) /\
        (!u v. ?C D. !s. u <= Re s /\ Re s <= v
                         ==> norm(X s) <= C * exp(D * abs(Im s))) /\
        (!s. c <= Re s
             ==> X s - A / s - e * B / (Cx k - s) =
                 cgamma s *
                 infsum (from 1) (\n. a n / Cx(&n) cpow s) / Cx l cpow s) /\
        (!s. c <= Re s
             ==> X(Cx k - s) - A / (Cx k - s) - e * B / s =
                 e * cgamma s *
                 infsum (from 1) (\n. b n / Cx(&n) cpow s) / Cx l cpow s)
        ==> !y. &0 < y
                ==> infsum (from 1) (\n. a n * cexp(--Cx(l * &n * y))) + A =
                    e * Cx y cpow (--Cx k) *
                    (infsum (from 1) (\n. b n * cexp(--Cx(l * &n / y))) + B)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN
    MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"l:real", ← q r"c:real"]
      DIRICHLET_SERIES_SCALE) THEN
    MP_TAC (← ISPECL [← q r"b:num->complex", ← q r"l:real", ← q r"c:real"]
      DIRICHLET_SERIES_SCALE) THEN
    ASM_REWRITE_TAC [] THEN STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"a:num->complex", ← q r"b:num->complex", ← q r"\n. l * &n", ← q r"\n. l * &n",
      ← q r"from 1", ← q r"from 1", ← q r"X:complex->complex", ← q r"A:complex", ← q r"B:complex",
      ← q r"e:complex", ← q r"k:real", ← q r"c:real"] HECKE_MELLIN_CONVERSE_GEN) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC [IN_FROM, REAL_LT_MUL, REAL_OF_NUM_LT, LE_1, REAL_LE_REFL],
      DISCH_THEN (MP_TAC o SPEC (← q r"y:real")) THEN
      ASM_REWRITE_TAC [real_div, ← GSYM REAL_MUL_ASSOC]]))

  -- A function that is bounded in vertical strips is of finite order there
  -- (the hypothesis of the theorems above on moving the line).

  let BOUNDED_VERTICAL_STRIPS_IMP_FINITE_ORDER ← prove
   r"!f:complex->real^N.
        (!u v. bounded (IMAGE f {s | u <= Re s /\ Re s <= v}))
        ==> !u v. ?C D. !s. u <= Re s /\ Re s <= v
                            ==> norm(f s) <= C * exp(D * abs(Im s))"
   (← do pure (
    GEN_TAC THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC [← q r"u:real", ← q r"v:real"] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [← q r"u:real", ← q r"v:real"]) THEN
    REWRITE_TAC [bounded, FORALL_IN_IMAGE, IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"B:real") THEN DISCH_TAC THEN
    EXISTS_TAC (← q r"&0") THEN
    ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_EXP_0, REAL_MUL_RID]))

  -- @@RETURN BEGIN
  pure { HECKE_MELLIN_CONVERSE_GEN, DIRICHLET_SERIES_SCALE,
         MELLIN_INVERSION_DIRICHLET_SERIES, HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES,
         HECKE_MELLIN_CONVERSE_GEN_DIRICHLET_SERIES,
         BOUNDED_VERTICAL_STRIPS_IMP_FINITE_ORDER }
  -- @@RETURN END

end HolMultiLib.Mellin

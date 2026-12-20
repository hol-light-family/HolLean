/- ========================================================================= -/
/- Poisson summation on the line, the Fourier transform of the Gaussian,     -/
/- and the transformation formula of the Gaussian theta series with a real   -/
/- shift, in an even and an odd form (poisson_summation.ml).                 -/
/- ========================================================================= -/
/- File: HolMultiLib/PoissonSummation.lean

  Original (c) Copyright, John Harrison (see poisson_summation.ml).
  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Multivariate/poisson_summation.ml`, in the
  style of HolMultiLib/Zeta.lean: pure, the proofs translated by hand, one
  `let` per OCaml `let`, in file order.  The load-time effects are at their
  file positions.  What poisson_summation.ml uses from earlier files
  (Multivariate/gamma.ml and 100/fourier.ml, the latter as the library
  module HolMultiLib.Fourier) is passed in `PoissonSummationDeps`.
  SessionMultiLib/PoissonSummation.lean supplies it.
-/

import HolMultiLib.Gamma
import HolMultiLib.Fourier

open HolCore HolCore.Lib
open HolCore.Kernel hiding ASSUME INST
open HolCore.Equal (ioconv lhs rhs lhand)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal)
open HolLight HolLight.Syntax

namespace HolMultiLib.PoissonSummation

/- The theorems poisson_summation.ml uses that the deps chain does not
   carry, grouped by the file that proves them. -/

structure QSessionThms where
  (SQRT_DIV SQRT_INV : thm)
  deriving Inhabited

structure QMetricThms where
  (REAL_CLOSED_UNIV : thm)
  deriving Inhabited

structure QTopologyThms where
  (LIM_CESARO : thm)
  deriving Inhabited

structure QRealAnalysisThms where
  (HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE HAS_REAL_INTEGRAL_RE_IM
   REAL_CONTINUOUS_UNIFORM_LIMIT : thm)
  deriving Inhabited


structure PoissonSummationDeps where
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
  fo : HolMultiLib.Fourier.FourierDeps
  fra : HolMultiLib.Fourier.FRA
  frb : HolMultiLib.Fourier.FRB
  frc : HolMultiLib.Fourier.FRC
  frd : HolMultiLib.Fourier.FRD
  fre : HolMultiLib.Fourier.FRE
  frf : HolMultiLib.Fourier.FRF
  frg : HolMultiLib.Fourier.FRG
  frh : HolMultiLib.Fourier.FRH
  fri : HolMultiLib.Fourier.FRI
  frj : HolMultiLib.Fourier.FRJ
  prioritize_num : IO Unit  -- prioritize_num () (poisson_summation.ml 80)
  -- theorems
  qsession : QSessionThms
  qmetric : QMetricThms
  qtopology : QTopologyThms
  qrealanalysis : QRealAnalysisThms

/- ------------------------------------------------------------------------- -/
/- prioritize_num(); prioritize_real(); Cesaro means, and the function      -/
/- 1 / (1 + x^2); functions with |f(x)| <= C / (1 + x^2), and their         -/
/- periodization; the Fourier series at 0 of a continuous function of       -/
/- period 1.  (poisson_summation.ml 76-587)                                 -/
/- ------------------------------------------------------------------------- -/

structure POA where
  -- @@FIELDS
  REALLIM_CESARO : thm
  REAL_SUMMABLE_INV_ONE_PLUS_SQUARE : thm
  INV_ONE_PLUS_SQUARE_SHIFT : thm
  QUADRATIC_DECAY_SHIFT_BOUND : thm
  QUADRATIC_DECAY_TERM_BOUND : thm
  ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY : thm
  PERIODIZATION_CONTINUOUS : thm
  PERIODIZATION_INTEGRAL : thm
  FOURIER_FEJER_CESARO_UNIT_PERIOD : thm
  FOURIER_COSINE_SERIES_UNIT_PERIOD : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPOA [HolBase] (D : PoissonSummationDeps) :
    ExceptT String IO POA := do
  -- @@SCOPE BEGIN
  let { FOURIER_SUM_0_INTEGRALS, .. } := D.fre
  let { HAS_REAL_INTEGRAL_OFFSET, .. } := D.frf
  let { FOURIER_FEJER_CESARO_SUMMABLE_SIMPLE, .. } := D.frj
  let { LIM_CESARO, .. } := D.qtopology
  let { HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE, REAL_CONTINUOUS_UNIFORM_LIMIT,
        .. } := D.qrealanalysis
  let { REAL_SEQ_OFFSET, REALLIM_ADD, REALLIM_CONST, REALLIM_LMUL, REALLIM_NULL_LMUL,
        REALLIM_UNIQUE, TENDSTO_REAL, .. } := D.fo.ls.rza
  let { REALLIM_NULL_COMPARISON, REALLIM_SEQUENTIALLY, .. } := D.fo.ls.rzb
  let { REAL_INFSUM_UNIQUE, REAL_PARTIAL_SUMS_LE_INFSUM, REAL_SERIES_ADD, REAL_SERIES_FROM,
        REAL_SERIES_TERMS_TOZERO, real_summable, real_sums, REAL_SUMS_INFSUM,
        .. } := D.fo.ls.rzc
  let { REAL_SUMMABLE_LMUL, .. } := D.fo.ls.rzd
  let { REAL_SERIES_COMPARISON_UNIFORM, REAL_SUMMABLE_COMPARISON,
        REAL_SUMMABLE_ZETA_INTEGER, .. } := D.fo.ls.rze
  let { REAL_CONTINUOUS_ON_ADD, REAL_CONTINUOUS_ON_COMPOSE, REAL_CONTINUOUS_ON_CONST,
        REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT, REAL_CONTINUOUS_ON_ID,
        REAL_CONTINUOUS_ON_LMUL, REAL_CONTINUOUS_ON_MUL, REAL_CONTINUOUS_ON_RMUL,
        REAL_CONTINUOUS_ON_SUB, REAL_CONTINUOUS_ON_SUBSET, REAL_CONTINUOUS_ON_SUM,
        .. } := D.fo.ls.rzj
  let { IMAGE_STRETCH_REAL_INTERVAL, .. } := D.fo.ls.rzm
  let { REAL_CONTINUOUS_ON_COS, .. } := D.fo.ls.rzp
  let { HAS_REAL_INTEGRAL_ALT, REAL_INTEGRABLE_INTEGRAL, real_integrable_on,
        REAL_INTEGRAL_UNIQUE, .. } := D.fo.ls.rzak
  let { HAS_REAL_INTEGRAL_ADD, HAS_REAL_INTEGRAL_SUM, REAL_INTEGRABLE_CONST,
        REAL_INTEGRABLE_LMUL, .. } := D.fo.ls.rzal
  let { HAS_REAL_INTEGRAL_STRETCH, REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRAL_COMBINE,
        .. } := D.fo.ls.rzan
  let { REAL_INTEGRABLE_ON_SUBINTERVAL, .. } := D.fo.ls.rzap
  let { ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS, REAL_DOMINATED_CONVERGENCE,
        .. } := D.fo.ls.rzar
  let { REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE,
        .. } := D.fo.ls.rzbt
  let { PI_POS, .. } := D.fo.ls.ra.tse
  let { REAL_OPEN_REAL_INTERVAL, REAL_OPEN_UNIV, .. } := D.fo.ls.ra.qmetric
  let { IN_REAL_INTERVAL, REAL_INTERVAL_EQ_EMPTY, SUBSET_REAL_INTERVAL,
        .. } := D.fo.ls.ra.qmisc
  let { IN_FROM, .. } := D.fo.ls.ra.ts.qmisc
  let { prioritize_real, .. } := D.fo.ls.ra.ts.cn.ms.ig
  let { FROM_INTER_NUMSEG, .. } := D.fo.ls.ra.ts.cn.ms.qmisc
  let { SUM_EQ_NUMSEG, .. } := D.fo.ls.ra.ts.cn.ms.qsession
  let { ARITH_RULE, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_FIELD, REAL_RAT_REDUCE_CONV, .. } := D.fo.ls.ra.ts.cn.cx.cvx
  let { LE_0, real_sub, .. } := D.fo.ls.ra.ts.cn.cx.cpx
  let { ARITH, EQ_IMP, ETA_AX, FINITE_NUMSEG, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, GE, IMP_IMP, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core2
  let { IN_UNIV, LE_1, LE_REFL, MONO_EXISTS, REAL_ABS_INV, REAL_ADD_RID, REAL_ARCH_SIMPLE,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_EQ_0, REAL_LE_INV2, REAL_LE_INV_EQ, REAL_LE_LADD, REAL_LE_LDIV_EQ,
        REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_POW_2, REAL_LE_RDIV_EQ, REAL_LE_REFL,
        REAL_LE_RMUL, REAL_LE_SQUARE_ABS, REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LT_IMP_NZ,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_SYM, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_SUC,
        REAL_POS, REAL_POW_LE2, REAL_POW_LT, REAL_SUB_RZERO,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, SUBSET_UNIV, SUM_ABS_LE, SUM_CLAUSES_NUMSEG, SUM_LMUL,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.core6
  let { LIFT_CMUL, .. } := D.fo.ls.ra.ts.cn.cx.cvx.vec2
  let { EVENTUALLY_SEQUENTIALLY, TRIVIAL_LIMIT_SEQUENTIALLY,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.met
  let { ALWAYS_EVENTUALLY, .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.qmetric
  let { REAL_INV_INV, .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.qsession
  let { ADD_SUB, REAL_POW_NEG, .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.dg.qsession
  let { LIFT_SUM, .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.dg.qvec
  -- @@SCOPE END

  -- prioritize_num(); prioritize_real();; (poisson_summation.ml 80).  The
  -- prioritize_real() between the two `needs` (line 77) is a no-op on the
  -- parser state here: 100/fourier.ml is loaded with the real priority too.
  D.prioritize_num
  prioritize_real

  -- Cesaro means, and the function 1 / (1 + x^2).

  let REALLIM_CESARO ← prove
   r"!a l m k. (a ---> l) sequentially
             ==> ((\n. inv(&n + k) * sum(m..n) a) ---> l) sequentially"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [TENDSTO_REAL] THEN
    DISCH_THEN (MP_TAC o SPECL [← q r"m:num", ← q r"k:real"] o MATCH_MP LIM_CESARO) THEN
    SIMP_TAC [o_DEF, LIFT_CMUL, LIFT_SUM, FINITE_NUMSEG]))

  let REAL_SUMMABLE_INV_ONE_PLUS_SQUARE ← prove
   r"!k. real_summable (from k) (\n. inv(&1 + &n pow 2))"
   (← do pure (
    GEN_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC (← q r"\n. inv(&n pow 2)") THEN
    SIMP_TAC [REAL_SUMMABLE_ZETA_INTEGER, LE_REFL] THEN
    EXISTS_TAC (← q r"1") THEN X_GEN_TAC (← q r"n:num") THEN
    REWRITE_TAC [GE, IN_FROM] THEN STRIP_TAC THEN
    REWRITE_TAC [REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC [REAL_OF_NUM_LT, LE_1],
      REAL_ARITH_TAC]))

  -- Functions with |f(x)| <= C / (1 + x^2), and their periodization.

  let INV_ONE_PLUS_SQUARE_SHIFT ← prove
   r"!x y. inv(&1 + (x + y) pow 2) <=
         (&2 + &2 * x pow 2) * inv(&1 + y pow 2)"
   (← do pure (
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN (← q r"&0 < &1 + (x + y) pow 2 /\ &0 < &1 + y pow 2")
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> &0 < &1 + x")) THEN
      REWRITE_TAC [REAL_LE_POW_2],
      ALL_TAC] THEN
    REWRITE_TAC [← GSYM real_div] THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN
    ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [← GSYM real_div] THEN
    ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN
    MP_TAC (← SPEC (← q r"&2 * x + y:real") REAL_LE_POW_2) THEN
    MP_TAC (← SPEC (← q r"x * (x + y):real") REAL_LE_POW_2) THEN
    REAL_ARITH_TAC))

  let QUADRATIC_DECAY_SHIFT_BOUND ← prove
   r"!f C. (!x. abs(f x) <= C / (&1 + x pow 2))
         ==> &0 <= C /\
             !r x y. abs x <= r
                     ==> abs(f(x + y)) <=
                         (&2 * C * (&1 + r pow 2)) * inv(&1 + y pow 2)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC (← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&0")) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC,
      DISCH_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"x + y:real")) THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"a <= b ==> x <= a ==> x <= b")) THEN
    REWRITE_TAC [real_div, ← REAL_ARITH
     (← q r"(&2 * C * (&1 + r pow 2)) * i = C * (&2 + &2 * r pow 2) * i")] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN
    TRANS_TAC REAL_LE_TRANS (← q r"(&2 + &2 * x pow 2) * inv(&1 + y pow 2)") THEN
    REWRITE_TAC [INV_ONE_PLUS_SQUARE_SHIFT] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REWRITE_TAC [← REAL_ARITH (← q r"&2 + &2 * a <= &2 + &2 * b <=> a <= b")] THEN
      REWRITE_TAC [← GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC,
      REWRITE_TAC [REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> &0 <= &1 + x")) THEN
      REWRITE_TAC [REAL_LE_POW_2]]))

  let QUADRATIC_DECAY_TERM_BOUND ← prove
   r"!f C. (!x. abs(f x) <= C / (&1 + x pow 2))
         ==> !r x n. abs x <= r
                     ==> abs(f(x + &n) + f(x - (&n + &1))) <=
                         (&4 * C * (&1 + r pow 2)) * inv(&1 + &n pow 2)"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (STRIP_ASSUME_TAC o MATCH_MP QUADRATIC_DECAY_SHIFT_BOUND) THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (fun th => tactic_of do pure (
      MP_TAC (← SPECL [← q r"r:real", ← q r"x:real", ← q r"--(&n + &1)"] th) THEN
      MP_TAC (← SPECL [← q r"r:real", ← q r"x:real", ← q r"&n"] th))) THEN
    ASM_REWRITE_TAC [← GSYM real_sub] THEN
    SUBGOAL_THEN
     (← q r"(&2 * C * (&1 + r pow 2)) * inv(&1 + (--(&n + &1)) pow 2) <=
      (&2 * C * (&1 + r pow 2)) * inv(&1 + &n pow 2)")
    MP_TAC THENL [ALL_TAC, REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [REPEAT (MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC [REAL_POS] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> &0 <= &1 + x")) THEN
      REWRITE_TAC [REAL_LE_POW_2],
      MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
       [MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> &0 < &1 + x")) THEN
        REWRITE_TAC [REAL_LE_POW_2],
        REWRITE_TAC [REAL_POW_NEG, ARITH, REAL_LE_LADD] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC [REAL_POS] THEN
        REAL_ARITH_TAC]]))

  let ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY ← prove
   r"!f C. f real_measurable_on (:real) /\
         (!x. abs(f x) <= C / (&1 + x pow 2))
         ==> f absolutely_real_integrable_on (:real)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC
      REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC (← q r"\x. C * inv(&1 + x pow 2)") THEN
    ASM_REWRITE_TAC [← GSYM real_div] THEN
    REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
    REWRITE_TAC [real_integrable_on] THEN
    MESON_TAC [HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE]))

  let PERIODIZATION_CONTINUOUS ← prove
   r"!f C. f real_continuous_on (:real) /\
         (!x. abs(f x) <= C / (&1 + x pow 2))
         ==> ?g. g real_continuous_on (:real) /\
                 (!x. g(x + &1) = g x) /\
                 (!x. ((\n. f(x + &n) + f(x - (&n + &1))) real_sums g x)
                      (from 0))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    FIRST_ASSUM (LABEL_TAC "term" o MATCH_MP QUADRATIC_DECAY_TERM_BOUND) THEN
    FIRST_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "shift") o
      MATCH_MP QUADRATIC_DECAY_SHIFT_BOUND) THEN
    EXISTS_TAC (← q r"\x. real_infsum (from 0) (\n. f(x + &n) + f(x - (&n + &1)))") THEN
    REWRITE_TAC [] THEN
    MATCH_MP_TAC (← TAUT (← q r"c /\ (c ==> a /\ b) ==> a /\ b /\ c")) THEN CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC [REAL_SUMS_INFSUM] THEN
      MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC (← q r"\n. (&4 * C * (&1 + abs x pow 2)) * inv(&1 + &n pow 2)") THEN
      SIMP_TAC [REAL_SUMMABLE_LMUL, REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
      EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN REWRITE_TAC [] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC,
      DISCH_THEN (LABEL_TAC "sums")] THEN
    CONJ_TAC THENL
     [SIMP_TAC [REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT, REAL_OPEN_UNIV,
                IN_UNIV] THEN
      X_GEN_TAC (← q r"a:real") THEN
      SUBGOAL_THEN
       (← q r"(\x. real_infsum (from 0) (\n. f(x + &n) + f(x - (&n + &1))))
        real_continuous_on real_interval(a - &1,a + &1)")
      MP_TAC THENL
       [ALL_TAC,
        SIMP_TAC [REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT,
                  REAL_OPEN_REAL_INTERVAL] THEN
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN
        REAL_ARITH_TAC] THEN
      MATCH_MP_TAC (← ISPEC (← q r"sequentially") REAL_CONTINUOUS_UNIFORM_LIMIT) THEN
      EXISTS_TAC (← q r"\N x. sum(0..N) (\n. f(x + &n) + f(x - (&n + &1)))") THEN
      REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"N:num") THEN
        REWRITE_TAC [] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN
        REWRITE_TAC [FINITE_NUMSEG] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
        GEN_REWRITE_TAC LAND_CONV [← GSYM o_DEF] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        SIMP_TAC [REAL_CONTINUOUS_ON_ADD, REAL_CONTINUOUS_ON_SUB,
                  REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN
        ASM_REWRITE_TAC [SUBSET_UNIV],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"\x n. (f:real->real)(x + &n) + f(x - (&n + &1))",
        ← q r"\n. (&4 * C * (&1 + (abs a + &1) pow 2)) * inv(&1 + &n pow 2)",
        ← q r"\x. x IN real_interval(a - &1,a + &1)", ← q r"from 0"]
       REAL_SERIES_COMPARISON_UNIFORM) THEN
      REWRITE_TAC [FROM_INTER_NUMSEG] THEN ANTS_TAC THENL
       [REWRITE_TAC [← GSYM real_summable] THEN
        SIMP_TAC [REAL_SUMMABLE_LMUL, REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
        EXISTS_TAC (← q r"0") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"l:real->real") (LABEL_TAC "u")) THEN
      SUBGOAL_THEN
       (← q r"!x. x IN real_interval(a - &1,a + &1)
            ==> real_infsum (from 0) (\n. f(x + &n) + f(x - (&n + &1))) = l x")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
        REWRITE_TAC [real_sums, FROM_INTER_NUMSEG, REALLIM_SEQUENTIALLY] THEN
        X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        REMOVE_THEN "u" (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC [],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
      REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN
      REMOVE_THEN "u" (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC [],
      ALL_TAC] THEN
    X_GEN_TAC (← q r"x:real") THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN
    SUBGOAL_THEN
     (← q r"((\n. (f(x + (&n + &1)) - f(x + &n)) +
            (f(x - &n) - f(x - (&n + &1)))) real_sums &0) (from 0)")
    MP_TAC THENL
     [REWRITE_TAC [REAL_SERIES_FROM] THEN
      SUBGOAL_THEN
       (← q r"!N. sum(0..N) (\n. (f(x + (&n + &1)) - f(x + &n)) +
                           (f(x - &n) - f(x - (&n + &1)))) =
            f(x + (&N + &1)) - f(x - (&N + &1))")
       (fun th => REWRITE_TAC [th]) THENL
       [INDUCT_TAC THEN
        ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0, ← GSYM REAL_OF_NUM_SUC] THEN
        REWRITE_TAC [REAL_ADD_RID, REAL_SUB_RZERO] THEN REAL_ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN
      EXISTS_TAC (← q r"\N. (&2 * &2 * C * (&1 + abs x pow 2)) *
                      inv(&1 + &(N + 1) pow 2)") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"N:num") THEN
        REWRITE_TAC [← GSYM REAL_OF_NUM_ADD] THEN
        USE_THEN "shift" (fun th => tactic_of do pure (
          MP_TAC (← SPECL [← q r"abs x", ← q r"x:real", ← q r"&N + &1"] th) THEN
          MP_TAC (← SPECL [← q r"abs x", ← q r"x:real", ← q r"--(&N + &1)"] th))) THEN
        REWRITE_TAC [REAL_LE_REFL, ← GSYM real_sub, REAL_POW_NEG, ARITH] THEN
        REAL_ARITH_TAC,
        MATCH_MP_TAC REALLIM_NULL_LMUL THEN
        MP_TAC (← SPEC (← q r"0") REAL_SUMMABLE_INV_ONE_PLUS_SQUARE) THEN
        REWRITE_TAC [real_summable] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"l:real") (MP_TAC o SPEC (← q r"1") o
          MATCH_MP REAL_SEQ_OFFSET o MATCH_MP REAL_SERIES_TERMS_TOZERO)) THEN
        REWRITE_TAC []],
      ALL_TAC] THEN
    REMOVE_THEN "sums" (MP_TAC o SPEC (← q r"x:real")) THEN REWRITE_TAC [IMP_IMP] THEN
    DISCH_THEN (MP_TAC o MATCH_MP REAL_SERIES_ADD) THEN
    REWRITE_TAC [REAL_ADD_RID] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
    REWRITE_TAC [← REAL_ARITH (← q r"(x + &1) + n:real = x + (n + &1)"),
                 ← REAL_ARITH (← q r"(x + &1) - (n + &1):real = x - n")] THEN
    REAL_ARITH_TAC))

  let PERIODIZATION_INTEGRAL ← prove
   r"!f g C i.
        (!x. abs(f x) <= C / (&1 + x pow 2)) /\
        (!x. ((\n. f(x + &n) + f(x - (&n + &1))) real_sums g x) (from 0)) /\
        (f has_real_integral i) (:real)
        ==> (g has_real_integral i) (real_interval[--(&1 / &2),&1 / &2])"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "sums") (LABEL_TAC "int"))) THEN
    FIRST_ASSUM (LABEL_TAC "term" o MATCH_MP QUADRATIC_DECAY_TERM_BOUND) THEN
    FIRST_ASSUM (ASSUME_TAC o CONJUNCT1 o
      MATCH_MP QUADRATIC_DECAY_SHIFT_BOUND) THEN
    SUBGOAL_THEN (← q r"!a b. f real_integrable_on real_interval[a,b]")
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN
      EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV, real_integrable_on] THEN
      ASM_MESON_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!c. ((\x. f(x + c)) has_real_integral
           real_integral (real_interval[c - &1 / &2,c + &1 / &2]) f)
          (real_interval[--(&1 / &2),&1 / &2])")
    (LABEL_TAC "off") THENL
     [GEN_TAC THEN
      MP_TAC (← ISPECL
       [← q r"f:real->real",
        ← q r"real_integral (real_interval[c - &1 / &2,c + &1 / &2]) f",
        ← q r"c - &1 / &2", ← q r"c + &1 / &2", ← q r"c:real"] HAS_REAL_INTEGRAL_OFFSET) THEN
      ASM_SIMP_TAC [REAL_INTEGRABLE_INTEGRAL] THEN
      REWRITE_TAC [← REAL_ARITH (← q r"(c - &1 / &2) - c = --(&1 / &2) /\
                              (c + &1 / &2) - c = &1 / &2")],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!a b c. a <= b /\ b <= c
              ==> real_integral (real_interval[a,b]) f +
                  real_integral (real_interval[b,c]) f =
                  real_integral (real_interval[a,c]) f")
    (LABEL_TAC "comb") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN
      ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!N. sum(0..N)
            (\n. real_integral (real_interval[&n - &1 / &2,&n + &1 / &2]) f +
                 real_integral
                  (real_interval[--(&n + &1) - &1 / &2,
                                 --(&n + &1) + &1 / &2]) f) =
          real_integral (real_interval[--(&N + &3 / &2),&N + &1 / &2]) f")
    (LABEL_TAC "tel") THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_SUC] THEN
      REWRITE_TAC [← REAL_ARITH
       (← q r"(t + &1) - &1 / &2 = t + &1 / &2 /\
        --((t + &1) + &1) - &1 / &2 = --((t + &1) + &3 / &2) /\
        --((t + &1) + &1) + &1 / &2 = --(t + &3 / &2) /\
        --(&0 + &1) - &1 / &2 = --(&0 + &3 / &2) /\
        --(&0 + &1) + &1 / &2 = &0 - &1 / &2")]
      THENL
       [USE_THEN "comb" (MP_TAC o SPECL
         [← q r"--(&0 + &3 / &2)", ← q r"&0 - &1 / &2", ← q r"&0 + &1 / &2"]) THEN
        ANTS_TAC THENL [REAL_ARITH_TAC, REAL_ARITH_TAC],
        USE_THEN "comb" (MP_TAC o SPECL
         [← q r"--((&N + &1) + &3 / &2)", ← q r"--(&N + &3 / &2)", ← q r"&N + &1 / &2"]) THEN
        USE_THEN "comb" (MP_TAC o SPECL
         [← q r"--((&N + &1) + &3 / &2)", ← q r"&N + &1 / &2",
          ← q r"(&N + &1) + &1 / &2"]) THEN
        MP_TAC (← SPEC (← q r"N:num") REAL_POS) THEN
        SIMP_TAC [← REAL_ARITH
         (← q r"&0 <= t
          ==> --((t + &1) + &3 / &2) <= t + &1 / &2 /\
              t + &1 / &2 <= (t + &1) + &1 / &2 /\
              --((t + &1) + &3 / &2) <= --(t + &3 / &2) /\
              --(t + &3 / &2) <= t + &1 / &2")] THEN
        REAL_ARITH_TAC],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!N. ((\x. sum(0..N) (\n. f(x + &n) + f(x - (&n + &1))))
           has_real_integral
           real_integral (real_interval[--(&N + &3 / &2),&N + &1 / &2]) f)
          (real_interval[--(&1 / &2),&1 / &2])")
    (LABEL_TAC "part") THENL
     [GEN_TAC THEN USE_THEN "tel" (SUBST1_TAC o SYM o SPEC (← q r"N:num")) THEN
      MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN REWRITE_TAC [FINITE_NUMSEG] THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
      MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN ASM_REWRITE_TAC [] THEN
      USE_THEN "off" (MP_TAC o SPEC (← q r"--(&n + &1)")) THEN
      REWRITE_TAC [← GSYM real_sub],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\N x. sum(0..N) (\n. (f:real->real)(x + &n) + f(x - (&n + &1)))",
      ← q r"g:real->real",
      ← q r"\x:real. (&4 * C * (&1 + (&1 / &2) pow 2)) *
                real_infsum (from 0) (\n. inv(&1 + &n pow 2))",
      ← q r"real_interval[--(&1 / &2),&1 / &2]"] REAL_DOMINATED_CONVERGENCE) THEN
    REWRITE_TAC [REAL_INTEGRABLE_CONST] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [GEN_TAC THEN REWRITE_TAC [real_integrable_on] THEN ASM_MESON_TAC [],
        MAP_EVERY X_GEN_TAC [← q r"N:num", ← q r"x:real"] THEN
        REWRITE_TAC [IN_REAL_INTERVAL] THEN DISCH_TAC THEN
        TRANS_TAC REAL_LE_TRANS
         (← q r"sum(0..N) (\n. (&4 * C * (&1 + (&1 / &2) pow 2)) *
                         inv(&1 + &n pow 2))") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC [FINITE_NUMSEG] THEN
          REPEAT STRIP_TAC THEN REWRITE_TAC [] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC,
          REWRITE_TAC [SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
          CONJ_TAC THENL
           [REPEAT (MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
            ASM_REWRITE_TAC [REAL_POS] THEN CONV_TAC REAL_RAT_REDUCE_CONV,
            MP_TAC (← ISPECL [← q r"\n. inv(&1 + &n pow 2)", ← q r"from 0", ← q r"N:num"]
              REAL_PARTIAL_SUMS_LE_INFSUM) THEN
            REWRITE_TAC [FROM_INTER_NUMSEG,
                        REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
            DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
            REWRITE_TAC [REAL_LE_INV_EQ] THEN
            MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> &0 <= &1 + x")) THEN
            REWRITE_TAC [REAL_LE_POW_2]]],
        X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN
        USE_THEN "sums" (MP_TAC o SPEC (← q r"x:real")) THEN
        REWRITE_TAC [REAL_SERIES_FROM]],
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"real_integral (real_interval[--(&1 / &2),&1 / &2]) g = i")
     (fun th => ASM_MESON_TAC [th, REAL_INTEGRABLE_INTEGRAL]) THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN
    EXISTS_TAC
     (← q r"\N. real_integral (real_interval[--(&1 / &2),&1 / &2])
           (\x. sum(0..N) (\n. (f:real->real)(x + &n) + f(x - (&n + &1))))") THEN
    ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    SUBGOAL_THEN
     (← q r"!N. real_integral (real_interval[--(&1 / &2),&1 / &2])
           (\x. sum(0..N) (\n. (f:real->real)(x + &n) + f(x - (&n + &1)))) =
          real_integral (real_interval[--(&N + &3 / &2),&N + &1 / &2]) f")
     (fun th => REWRITE_TAC [th])
    THENL [ASM_MESON_TAC [REAL_INTEGRAL_UNIQUE], ALL_TAC] THEN
    USE_THEN "int" MP_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [HAS_REAL_INTEGRAL_ALT] THEN
    REWRITE_TAC [IN_UNIV, ETA_AX] THEN
    DISCH_THEN (ASSUME_TAC o CONJUNCT2) THEN
    REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN
    DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"B:real") STRIP_ASSUME_TAC) THEN
    MP_TAC (← SPEC (← q r"B:real") REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"M:num") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC [SUBSET_REAL_INTERVAL] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [← GSYM REAL_OF_NUM_LE]) THEN
    ASM_REAL_ARITH_TAC))

  -- The Fourier series at 0 of a continuous function of period 1.

  let FOURIER_FEJER_CESARO_UNIT_PERIOD ← prove
   r"!g. g real_continuous_on (:real) /\ (!x. g(x + &1) = g x)
       ==> ((\n. sum(0..n)
                  (\m. real_integral (real_interval[--(&1 / &2),&1 / &2]) g +
                       &2 * sum(1..m)
                             (\k. real_integral
                                    (real_interval[--(&1 / &2),&1 / &2])
                                    (\x. g x * cos(&2 * pi * &k * x)))) /
                 (&n + &1))
            ---> g(&0)) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 < &2 * pi") ASSUME_TAC THENL
     [MP_TAC PI_POS THEN REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!h. h real_continuous_on (:real)
          ==> real_integral (real_interval[--pi,pi]) (\u. h(u / (&2 * pi))) =
              (&2 * pi) * real_integral (real_interval[--(&1 / &2),&1 / &2]) h")
    (LABEL_TAC "str") THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      MP_TAC (← ISPECL
       [← q r"h:real->real",
        ← q r"real_integral (real_interval[--(&1 / &2),&1 / &2]) h",
        ← q r"--(&1 / &2)", ← q r"&1 / &2", ← q r"inv(&2 * pi)"] HAS_REAL_INTEGRAL_STRETCH) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [REAL_INV_EQ_0, REAL_LT_IMP_NZ] THEN
        MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
        MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
        ASM_MESON_TAC [REAL_CONTINUOUS_ON_SUBSET, SUBSET_UNIV],
        ALL_TAC] THEN
      ASM_SIMP_TAC [REAL_INV_INV, IMAGE_STRETCH_REAL_INTERVAL,
                    REAL_INTERVAL_EQ_EMPTY, REAL_LT_IMP_LE, REAL_ABS_INV,
                    ← REAL_ARITH (← q r"~(&1 / &2 < --(&1 / &2))"),
                    ← REAL_ARITH (← q r"&0 < x ==> abs x = x")] THEN
      REWRITE_TAC [← REAL_ARITH (← q r"inv a * x:real = x / a"),
                   ← REAL_ARITH (← q r"(&2 * pi) * --(&1 / &2) = --pi /\
                              (&2 * pi) * &1 / &2 = pi")],
      ALL_TAC] THEN
    MP_TAC (← SPEC_ALL (← ISPECL [← q r"\u. (g:real->real)(u / (&2 * pi))", ← q r"&0"]
      FOURIER_FEJER_CESARO_SUMMABLE_SIMPLE)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [← GSYM o_DEF] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        REWRITE_TAC [real_div] THEN
        SIMP_TAC [REAL_CONTINUOUS_ON_RMUL, REAL_CONTINUOUS_ON_ID] THEN
        ASM_MESON_TAC [REAL_CONTINUOUS_ON_SUBSET, SUBSET_UNIV],
        X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [] THEN
        SUBGOAL_THEN (← q r"(x + &2 * pi) / (&2 * pi) = x / (&2 * pi) + &1")
        SUBST1_TAC THENL
         [UNDISCH_TAC (← q r"&0 < &2 * pi") THEN CONV_TAC REAL_FIELD,
          ASM_REWRITE_TAC []]],
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"1") o MATCH_MP REAL_SEQ_OFFSET) THEN
    REWRITE_TAC [ADD_SUB, ← GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC [← REAL_ARITH (← q r"&0 / x = &0")] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
    X_GEN_TAC (← q r"m:num") THEN DISCH_THEN (K ALL_TAC) THEN REWRITE_TAC [] THEN
    W (MP_TAC o PART_MATCH (lhand o rand) FOURIER_SUM_0_INTEGRALS o
      lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_CONTINUOUS THEN
      GEN_REWRITE_TAC LAND_CONV [← GSYM o_DEF] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
      REWRITE_TAC [real_div] THEN
      SIMP_TAC [REAL_CONTINUOUS_ON_RMUL, REAL_CONTINUOUS_ON_ID] THEN
      ASM_MESON_TAC [REAL_CONTINUOUS_ON_SUBSET, SUBSET_UNIV],
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [← ARITH_RULE (← q r"(2 * m) DIV 2 = m")] THEN
    SUBGOAL_THEN
     (← q r"!k. real_integral (real_interval[--pi,pi])
            (\x. cos(&k * x) * g(x / (&2 * pi))) =
          (&2 * pi) *
          real_integral (real_interval[--(&1 / &2),&1 / &2])
            (\x. g x * cos(&2 * pi * &k * x))")
     (fun th => REWRITE_TAC [th]) THENL
     [GEN_TAC THEN
      USE_THEN "str" (MP_TAC o SPEC (← q r"\x. (g:real->real) x *
                                         cos(&2 * pi * &k * x)")) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC [] THEN
        GEN_REWRITE_TAC LAND_CONV [← GSYM o_DEF] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        SIMP_TAC [REAL_CONTINUOUS_ON_LMUL, REAL_CONTINUOUS_ON_ID] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN
        REWRITE_TAC [SUBSET_UNIV, REAL_CONTINUOUS_ON_COS],
        DISCH_THEN (SUBST1_TAC o SYM)] THEN
      AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"u:real") THEN
      SUBGOAL_THEN (← q r"&2 * pi * &k * u / (&2 * pi) = &k * u") SUBST1_TAC THENL
       [UNDISCH_TAC (← q r"&0 < &2 * pi") THEN CONV_TAC REAL_FIELD,
        REWRITE_TAC [REAL_MUL_SYM]],
      ALL_TAC] THEN
    USE_THEN "str" (MP_TAC o SPEC (← q r"g:real->real")) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [SUM_LMUL] THEN
    MP_TAC PI_POS THEN CONV_TAC REAL_FIELD))

  let FOURIER_COSINE_SERIES_UNIT_PERIOD ← prove
   r"!g l. g real_continuous_on (:real) /\ (!x. g(x + &1) = g x) /\
         ((\k. real_integral (real_interval[--(&1 / &2),&1 / &2])
                             (\x. g x * cos(&2 * pi * &k * x)))
          real_sums l) (from 1)
         ==> g(&0) =
             real_integral (real_interval[--(&1 / &2),&1 / &2]) g + &2 * l"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN
    EXISTS_TAC
     (← q r"\n. sum(0..n)
           (\m. real_integral (real_interval[--(&1 / &2),&1 / &2]) g +
                &2 * sum(1..m)
                      (\k. real_integral
                             (real_interval[--(&1 / &2),&1 / &2])
                             (\x. g x * cos(&2 * pi * &k * x)))) /
          (&n + &1)") THEN
    ASM_SIMP_TAC [FOURIER_FEJER_CESARO_UNIT_PERIOD,
                  TRIVIAL_LIMIT_SEQUENTIALLY] THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
     [← REAL_ARITH (← q r"x / y:real = inv y * x")] THEN
    MATCH_MP_TAC REALLIM_CESARO THEN
    MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC [REALLIM_CONST] THEN
    MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC [← GSYM REAL_SERIES_FROM]))

  -- @@RETURN BEGIN
  pure { REALLIM_CESARO, REAL_SUMMABLE_INV_ONE_PLUS_SQUARE, INV_ONE_PLUS_SQUARE_SHIFT,
         QUADRATIC_DECAY_SHIFT_BOUND, QUADRATIC_DECAY_TERM_BOUND,
         ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY, PERIODIZATION_CONTINUOUS,
         PERIODIZATION_INTEGRAL, FOURIER_FEJER_CESARO_UNIT_PERIOD,
         FOURIER_COSINE_SERIES_UNIT_PERIOD }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Poisson summation; the Gaussian integral along horizontal lines in the   -/
/- complex plane.  (poisson_summation.ml 588-934)                           -/
/- ------------------------------------------------------------------------- -/

structure POB where
  -- @@FIELDS
  POISSON_SUMMATION_EXPLICIT : thm
  POISSON_SUMMATION : thm
  HAS_REAL_INTEGRAL_GAUSSIAN : thm
  GAUSSIAN_HLINE_DECAY : thm
  GAUSSIAN_HLINE_LIMITS : thm
  GAUSSIAN_MOMENT_COMPLEX_SHIFT : thm
  GAUSSIAN_INTEGRAL_COMPLEX_SHIFT : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPOB [HolBase] (D : PoissonSummationDeps) (BPOA : POA) :
    ExceptT String IO POB := do
  -- @@SCOPE BEGIN
  let { ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY, FOURIER_COSINE_SERIES_UNIT_PERIOD,
        PERIODIZATION_CONTINUOUS, PERIODIZATION_INTEGRAL, QUADRATIC_DECAY_SHIFT_BOUND,
        .. } := BPOA
  let { GAUSSIAN_INTEGRAL, .. } := D.gmk
  let { SQRT_DIV, .. } := D.qsession
  let { REAL_CLOSED_UNIV, .. } := D.qmetric
  let { VALID_PATH_LINEPATH, .. } := D.gm.kye
  let { PATH_INTEGRAL_PRIMITIVE, .. } := D.gm.kyf
  let { HAS_PATH_INTEGRAL_BOUND_LINEPATH, .. } := D.gm.kyg
  let { HOLOMORPHIC_CONVEX_PRIMITIVE, .. } := D.gm.kyl
  let { CXDROP_LINEAR, .. } := D.fo.lsd
  let { REAL_SERIES_RMUL, REAL_SUMS_INFSUM, .. } := D.fo.ls.rzc
  let { REAL_CONTINUOUS_ON_ADD, REAL_CONTINUOUS_ON_COMPOSE, REAL_CONTINUOUS_ON_CONST,
        REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_LMUL, REAL_CONTINUOUS_ON_MUL,
        REAL_CONTINUOUS_ON_SUB, REAL_CONTINUOUS_ON_SUBSET, .. } := D.fo.ls.rzj
  let { REAL_CONTINUOUS_ON_COS, .. } := D.fo.ls.rzp
  let { has_real_integral, HAS_REAL_INTEGRAL_INTEGRAL, REAL_INTEGRAL_UNIQUE,
        .. } := D.fo.ls.rzak
  let { ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE, .. } := D.fo.ls.rzar
  let { REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET, .. } := D.fo.ls.rzbv
  let { CX_EXP, REAL_EXP_MONO_LT, .. } := D.fo.ls.ra.tsb
  let { COS_0, COS_ADD, COS_BOUND, COS_SUB, .. } := D.fo.ls.ra.tsc
  let { EXP_LOG, .. } := D.fo.ls.ra.tsd
  let { COS_INTEGER_2PI, NORM_CEXP, SIN_INTEGER_2PI, .. } := D.fo.ls.ra.tsf
  let { RE_POW_2, .. } := D.fo.ls.ra.tsr
  let { LIM_AT_NEGINFINITY, .. } := D.fo.ls.ra.qtopology
  let { HAS_INTEGRAL_DERIVATIVE_UNIV, .. } := D.fo.ls.ra.qintegration
  let { LIM_NULL_COMPLEX_LMUL, .. } := D.fo.ls.ra.ts.knb
  let { COMPLEX_DIFF_CHAIN_AT, COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
        .. } := D.fo.ls.ra.ts.kne
  let { HAS_VECTOR_DERIVATIVE_REAL_COMPLEX, .. } := D.fo.ls.ra.ts.knj
  let { COMPLEX_DIFF_TAC, COMPLEX_DIFFERENTIABLE_TAC, .. } := D.fo.ls.ra.ts.knk
  let { COMPLEX_ADD_RID, COMPLEX_ADD_SUB, COMPLEX_MUL_RID, COMPLEX_SUB_ADD2,
        COMPLEX_SUB_REFL, COMPLEX_SUB_RZERO, .. } := D.fo.ls.ra.ts.cn.cxb
  let { CX_INJ, CX_MUL, CX_NEG, CX_POW, IM_ADD, IM_CMUL, IM_CX, RE_ADD, RE_CMUL, RE_CX,
        RE_MUL_CX, RE_NEG, .. } := D.fo.ls.ra.ts.cn.cxc
  let { COMPLEX_FIELD, .. } := D.fo.ls.ra.ts.cn.cxe
  let { HAS_VECTOR_DERIVATIVE_SUB, .. } := D.fo.ls.ra.ts.cn.ms.qderivatives
  let { HAS_INTEGRAL_ADD, HAS_INTEGRAL_AFFINITY, HAS_INTEGRAL_LINEAR,
        HAS_INTEGRAL_TRANSLATION, .. } := D.fo.ls.ra.ts.cn.ms.qintegration2
  let { IMAGE_LIFT_UNIV, .. } := D.fo.ls.ra.ts.cn.ms.qvec
  let { ASM_REAL_ARITH_TAC, NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx
  let { REAL_ADD_SUB, REAL_POW_1, real_sub, SQRT_POS_LT, .. } := D.fo.ls.ra.ts.cn.cx.cpx
  let { INTEGER_CLOSED, .. } := D.fo.ls.ra.ts.cn.ms.ig.qfloor
  let { LIM_AT_POSINFINITY, .. } := D.fo.ls.ra.ts.cn.ms.ig.qtopology
  let { TRANSLATION_UNIV, .. } := D.fo.ls.ra.ts.cn.ms.ig.qvec
  let { DIFF_EMPTY, DIMINDEX_1, EQ_IMP, ETA_AX, EXTENSION, FINITE_EMPTY,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IMP_CONJ, IMP_IMP, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core2
  let { IN_IMAGE, IN_UNIV, REAL_ABS_MUL, REAL_ABS_POS, REAL_ADD_LID, REAL_ADD_RDISTRIB,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_DIV, REAL_LE_LMUL, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_SQUARE_ABS,
        REAL_LE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_IMP_NZ, REAL_LT_LDIV_EQ,
        REAL_LT_LMUL, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_AC, REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LNEG, REAL_MUL_LZERO,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_POW2_ABS, REAL_POW_2, REAL_POW_MUL, SQRT_POW_2,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.core5
  let { o_DEF, o_THM, real_div, SUBSET_UNIV, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core6
  let { DROP_ADD, DROP_CMUL, LIFT_CMUL, LIFT_DROP, .. } := D.fo.ls.ra.ts.cn.cx.cvx.vec2
  let { NORM_POS_LE, .. } := D.fo.ls.ra.ts.cn.cx.cvx.vec3
  let { dist, VECTOR_ADD_RID, VECTOR_MUL_ASSOC, VECTOR_MUL_LID, VECTOR_MUL_RZERO,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.vec4
  let { CONTINUOUS_AT_IMP_CONTINUOUS_ON, .. } := D.fo.ls.ra.ts.cn.cx.cvx.top2
  let { IN_SEGMENT, INTERIOR_UNIV, .. } := D.fo.ls.ra.ts.cn.cx.cvx.top4
  let { WITHIN_UNIV, .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.qtopology2
  let { PATHFINISH_LINEPATH, PATHSTART_LINEPATH,
        .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.dg.qpaths2
  let { VECTOR_NEG_0, .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.dg.pt.qvec
  let { CONVEX_UNIV, .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.dg.pt.qcvx3
  -- @@SCOPE END

  -- Poisson summation.

  let POISSON_SUMMATION_EXPLICIT ← (do
    let lemma1 ← prove
     r"!k n x. cos(&2 * pi * &k * (x + &n)) = cos(&2 * pi * &k * x) /\
               cos(&2 * pi * &k * (x - (&n + &1))) = cos(&2 * pi * &k * x)"
     (← do pure (
      REPEAT GEN_TAC THEN
      REWRITE_TAC [← REAL_ARITH
       (← q r"&2 * pi * k * (x + n) = &2 * pi * k * x + (&2 * pi) * (k * n) /\
        &2 * pi * k * (x - m) = &2 * pi * k * x - (&2 * pi) * (k * m)")] THEN
      REWRITE_TAC [COS_ADD, COS_SUB] THEN
      SIMP_TAC [COS_INTEGER_2PI, SIN_INTEGER_2PI, INTEGER_CLOSED] THEN
      REAL_ARITH_TAC))
    let lemma2 ← prove
     r"!f i a. ((\x. f(a + x)) has_real_integral i) (:real) <=>
               (f has_real_integral i) (:real)"
     (← do pure (
      REPEAT GEN_TAC THEN REWRITE_TAC [has_real_integral, IMAGE_LIFT_UNIV] THEN
      SUBGOAL_THEN (← q r"lift o (\x. f(a + x)) o drop =
                    (\x. (lift o f o drop)(lift a + x))")
      SUBST1_TAC THENL
       [REWRITE_TAC [FUN_EQ_THM, o_THM, DROP_ADD, LIFT_DROP],
        REWRITE_TAC [HAS_INTEGRAL_TRANSLATION, TRANSLATION_UNIV]]))
    let lemma3 ← prove
     r"!f C c.
            f real_continuous_on (:real) /\
            (!x. abs(f x) <= C / (&1 + x pow 2)) /\
            (!k. ((\x. f x * cos(&2 * pi * &k * x)) has_real_integral c k)
                 (:real)) /\
            real_summable (from 1) c
            ==> ((\n. f(&n) + f(--(&n + &1))) real_sums
                 (c 0 + &2 * real_infsum (from 1) c)) (from 0)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"f:real->real", ← q r"C:real"] PERIODIZATION_CONTINUOUS) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"g:real->real") (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sums")))) THEN
      SUBGOAL_THEN
       (← q r"!k. ((\x. g x * cos(&2 * pi * &k * x)) has_real_integral c k)
            (real_interval[--(&1 / &2),&1 / &2])")
      (LABEL_TAC "gint") THENL
       [GEN_TAC THEN MATCH_MP_TAC PERIODIZATION_INTEGRAL THEN
        MAP_EVERY EXISTS_TAC
         [← q r"\x. (f:real->real) x * cos(&2 * pi * &k * x)", ← q r"C:real"] THEN
        ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
         [X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [REAL_ABS_MUL] THEN
          TRANS_TAC REAL_LE_TRANS (← q r"abs((f:real->real) x) * &1") THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LE_LMUL THEN
            REWRITE_TAC [REAL_ABS_POS, COS_BOUND],
            ASM_REWRITE_TAC [REAL_MUL_RID]],
          X_GEN_TAC (← q r"x:real") THEN
          REWRITE_TAC [lemma1, ← GSYM REAL_ADD_RDISTRIB] THEN
          MATCH_MP_TAC REAL_SERIES_RMUL THEN
          USE_THEN "sums" (MATCH_ACCEPT_TAC o SPEC (← q r"x:real"))],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"g(&0) = c 0 + &2 * real_infsum (from 1) c")
      ASSUME_TAC THENL
       [MP_TAC (← SPECL [← q r"g:real->real", ← q r"real_infsum (from 1) c"]
          FOURIER_COSINE_SERIES_UNIT_PERIOD) THEN
        USE_THEN "gint" (fun th => tactic_of do pure (
          REWRITE_TAC [← MATCH_MP REAL_INTEGRAL_UNIQUE (← SPEC_ALL th)])) THEN
        ASM_REWRITE_TAC [ETA_AX, REAL_SUMS_INFSUM] THEN
        DISCH_THEN SUBST1_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
        USE_THEN "gint" (MP_TAC o SPEC (← q r"0")) THEN
        REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, COS_0, REAL_MUL_RID,
                    ETA_AX],
        ALL_TAC] THEN
      FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
      USE_THEN "sums" (MP_TAC o SPEC (← q r"&0")) THEN
      REWRITE_TAC [REAL_ADD_LID, ← REAL_ARITH (← q r"&0 - x = --x")]))
    prove
     r"!f C a c.
          f real_continuous_on (:real) /\
          (!x. abs(f x) <= C / (&1 + x pow 2)) /\
          (!k. ((\x. f x * cos(&2 * pi * &k * (x - a))) has_real_integral c k)
               (:real)) /\
          real_summable (from 1) c
          ==> ((\n. f(a + &n) + f(a - (&n + &1))) real_sums
               (c 0 + &2 * real_infsum (from 1) c)) (from 0)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"\x. (f:real->real)(a + x)", ← q r"&2 * C * (&1 + a pow 2)",
                     ← q r"c:num->real"] lemma3) THEN
      ASM_REWRITE_TAC [← GSYM real_sub] THEN
      DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [← GSYM o_DEF] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
        SIMP_TAC [REAL_CONTINUOUS_ON_ADD, REAL_CONTINUOUS_ON_ID,
                  REAL_CONTINUOUS_ON_CONST] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN
        ASM_REWRITE_TAC [SUBSET_UNIV],
        X_GEN_TAC (← q r"x:real") THEN
        FIRST_ASSUM (MP_TAC o SPECL [← q r"abs a", ← q r"a:real", ← q r"x:real"] o CONJUNCT2 o
          MATCH_MP QUADRATIC_DECAY_SHIFT_BOUND) THEN
        REWRITE_TAC [REAL_LE_REFL, REAL_POW2_ABS, real_div],
        X_GEN_TAC (← q r"k:num") THEN
        MP_TAC (← ISPECL
         [← q r"\x. (f:real->real) x * cos(&2 * pi * &k * (x - a))",
          ← q r"(c:num->real) k", ← q r"a:real"] lemma2) THEN
        ASM_REWRITE_TAC [REAL_ADD_SUB]])))

  let POISSON_SUMMATION ← prove
   r"!f C a.
        f real_continuous_on (:real) /\
        (!x. abs(f x) <= C / (&1 + x pow 2)) /\
        real_summable (from 1)
          (\k. real_integral (:real) (\x. f x * cos(&2 * pi * &k * (x - a))))
        ==> ((\n. f(a + &n) + f(a - (&n + &1))) real_sums
             real_integral (:real) f +
             &2 * real_infsum (from 1)
                    (\k. real_integral (:real)
                           (\x. f x * cos(&2 * pi * &k * (x - a)))))
            (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"f:real->real", ← q r"C:real", ← q r"a:real",
      ← q r"\k. real_integral (:real) (\x. f x * cos(&2 * pi * &k * (x - a)))"]
     POISSON_SUMMATION_EXPLICIT) THEN
    ASM_REWRITE_TAC [] THEN
    REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, COS_0, REAL_MUL_RID, ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"k:num") THEN
    REWRITE_TAC [← GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY THEN
    EXISTS_TAC (← q r"C:real") THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
      REWRITE_TAC [REAL_CLOSED_UNIV] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC [] THEN
      GEN_REWRITE_TAC LAND_CONV [← GSYM o_DEF] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [REPEAT (MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL) THEN
        SIMP_TAC [REAL_CONTINUOUS_ON_SUB, REAL_CONTINUOUS_ON_ID,
                  REAL_CONTINUOUS_ON_CONST],
        MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN
        REWRITE_TAC [SUBSET_UNIV, REAL_CONTINUOUS_ON_COS]],
      X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [REAL_ABS_MUL] THEN
      TRANS_TAC REAL_LE_TRANS (← q r"abs((f:real->real) x) * &1") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS, COS_BOUND],
        ASM_REWRITE_TAC [REAL_MUL_RID]]]))

  -- The Gaussian integral along horizontal lines in the complex plane.

  let HAS_REAL_INTEGRAL_GAUSSIAN ← prove
   r"!c. &0 < c
       ==> ((\x. exp(--(c * x pow 2))) has_real_integral sqrt(pi / c))
           (:real)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 < sqrt c") ASSUME_TAC THENL
     [ASM_SIMP_TAC [SQRT_POS_LT], ALL_TAC] THEN
    MP_TAC GAUSSIAN_INTEGRAL THEN
    REWRITE_TAC [has_real_integral, IMAGE_LIFT_UNIV] THEN
    DISCH_THEN (MP_TAC o SPECL [← q r"sqrt c", ← q r"vec 0:real^1"] o
      MATCH_MP (← REWRITE_RULE [IMP_CONJ] HAS_INTEGRAL_AFFINITY)) THEN
    ASM_SIMP_TAC [REAL_LT_IMP_NZ] THEN
    REWRITE_TAC [VECTOR_MUL_RZERO, VECTOR_NEG_0, VECTOR_ADD_RID, DIMINDEX_1,
                REAL_POW_1] THEN
    SUBGOAL_THEN (← q r"IMAGE (\x:real^1. inv(sqrt c) % x) (:real^1) = (:real^1)")
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"y:real^1") THEN
      EXISTS_TAC (← q r"sqrt c % y:real^1") THEN
      ASM_SIMP_TAC [VECTOR_MUL_ASSOC, REAL_MUL_LINV, REAL_LT_IMP_NZ,
                    VECTOR_MUL_LID],
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, o_THM, DROP_CMUL, REAL_POW_MUL] THEN
      ASM_SIMP_TAC [SQRT_POW_2, REAL_LT_IMP_LE],
      REWRITE_TAC [← GSYM LIFT_CMUL, SQRT_DIV, real_div] THEN
      ASM_SIMP_TAC [← REAL_ARITH (← q r"&0 < x ==> abs x = x")] THEN
      REWRITE_TAC [REAL_MUL_AC]]))

  let GAUSSIAN_HLINE_DECAY ← prove
   r"!c y e. &0 < c /\ &0 < e
           ==> ?B. !z. B <= abs(Re z) /\ abs(Im z) <= y
                       ==> norm(cexp(--(Cx c * z pow 2))) < e"
   (← do pure (
    REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"&1 + abs(y pow 2 - log e / c)") THEN
    X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
    REWRITE_TAC [NORM_CEXP, RE_NEG, RE_MUL_CX, RE_POW_2] THEN
    SUBGOAL_THEN (← q r"e = exp(log e)") SUBST1_TAC THENL
     [ASM_SIMP_TAC [EXP_LOG], ALL_TAC] THEN
    REWRITE_TAC [REAL_EXP_MONO_LT] THEN
    SUBGOAL_THEN (← q r"Im z pow 2 <= y pow 2 /\ abs(Re z) <= Re z pow 2")
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC [← GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC,
        ONCE_REWRITE_TAC [← GSYM REAL_POW2_ABS] THEN REWRITE_TAC [REAL_POW_2] THEN
        GEN_REWRITE_TAC LAND_CONV [← GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"--(log e) / c < Re z pow 2 - Im z pow 2") MP_TAC THENL
     [REWRITE_TAC [real_div, REAL_MUL_LNEG] THEN REWRITE_TAC [← GSYM real_div] THEN
      ASM_REAL_ARITH_TAC,
      ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC]))

  let GAUSSIAN_HLINE_LIMITS ← prove
   r"!c w. &0 < c
         ==> ((\x. cexp(--(Cx c * (Cx x + w) pow 2))) --> Cx(&0))
             at_posinfinity /\
             ((\x. cexp(--(Cx c * (Cx x + w) pow 2))) --> Cx(&0))
             at_neginfinity"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC [LIM_AT_POSINFINITY, LIM_AT_NEGINFINITY, dist,
                COMPLEX_SUB_RZERO] THEN
    CONJ_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    MP_TAC (← SPECL [← q r"c:real", ← q r"abs(Im w)", ← q r"e:real"] GAUSSIAN_HLINE_DECAY) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:real")) THENL
     [EXISTS_TAC (← q r"abs B + abs(Re w)"), EXISTS_TAC (← q r"--(abs B + abs(Re w))")] THEN
    X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC [RE_ADD, IM_ADD, RE_CX, IM_CX] THEN ASM_REAL_ARITH_TAC))

  let GAUSSIAN_MOMENT_COMPLEX_SHIFT ← prove
   r"!c w. &0 < c
         ==> ((\x. (Cx(drop x) + w) *
                   cexp(--(Cx c * (Cx(drop x) + w) pow 2)))
              has_integral Cx(&0)) (:real^1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\x:real^1. --inv(Cx(&2 * c)) * cexp(--(Cx c * (Cx(drop x) + w) pow 2))",
      ← q r"\x:real^1. (Cx(drop x) + w) * cexp(--(Cx c * (Cx(drop x) + w) pow 2))",
      ← q r"Cx(&0)", ← q r"Cx(&0)"] HAS_INTEGRAL_DERIVATIVE_UNIV) THEN
    REWRITE_TAC [COMPLEX_SUB_REFL, LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC [LIM_NULL_COMPLEX_LMUL, GAUSSIAN_HLINE_LIMITS] THEN
    X_GEN_TAC (← q r"x:real^1") THEN
    MP_TAC (← INST
     [(← q r"\z:complex. --inv(Cx(&2 * c)) * cexp(--(Cx c * (z + w) pow 2))",
       ← q r"f:complex->complex"),
      (← q r"(Cx(drop x) + w) * cexp(--(Cx c * (Cx(drop x) + w) pow 2))",
       ← q r"f':complex"),
      (← q r"x:real^1", ← q r"a:real^1")] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
    REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
    COMPLEX_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC [CX_MUL] THEN
    SUBGOAL_THEN (← q r"~(Cx c = Cx(&0))") MP_TAC THENL
     [REWRITE_TAC [CX_INJ] THEN ASM_REAL_ARITH_TAC,
      CONV_TAC COMPLEX_FIELD]))

  let GAUSSIAN_INTEGRAL_COMPLEX_SHIFT ← (do
    let lemma ← prove
     r"!x w z. z IN segment[Cx x,Cx x + w]
               ==> abs(Re z - x) <= abs(Re w) /\ abs(Im z) <= abs(Im w)"
     (← do pure (
      REPEAT GEN_TAC THEN REWRITE_TAC [IN_SEGMENT] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"u:real") STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC [RE_ADD, IM_ADD, RE_CMUL, IM_CMUL, RE_CX, IM_CX] THEN
      REWRITE_TAC [← REAL_ARITH (← q r"((&1 - u) * x + u * (x + r)) - x = u * r"),
                  REAL_MUL_RZERO, REAL_ADD_LID, REAL_ABS_MUL] THEN
      CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN
      ASM_REAL_ARITH_TAC))
    prove
     r"!c w. &0 < c
           ==> ((\x. cexp(--(Cx c * (Cx(drop x) + w) pow 2)))
                has_integral Cx(sqrt(pi / c))) (:real^1)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"\z. cexp(--(Cx c * z pow 2))", ← q r"(:complex)",
                     ← q r"{}:complex->bool"] HOLOMORPHIC_CONVEX_PRIMITIVE) THEN
      REWRITE_TAC [CONVEX_UNIV, FINITE_EMPTY, INTERIOR_UNIV, DIFF_EMPTY,
                  IN_UNIV, WITHIN_UNIV] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
          REPEAT STRIP_TAC THEN
          MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
          GEN_TAC] THEN
        COMPLEX_DIFFERENTIABLE_TAC,
        DISCH_THEN (X_CHOOSE_TAC (← q r"g:complex->complex"))] THEN
      SUBGOAL_THEN
       (← q r"!e. &0 < e
            ==> ?B. !x. B <= abs x
                        ==> norm((g:complex->complex)(Cx x + w) - g(Cx x)) < e")
      ASSUME_TAC THENL
       [X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        MP_TAC (← SPECL [← q r"c:real", ← q r"abs(Im w)", ← q r"e / (norm(w:complex) + &1)"]
          GAUSSIAN_HLINE_DECAY) THEN
        ASM_SIMP_TAC [REAL_LT_DIV, NORM_POS_LE,
                      ← REAL_ARITH (← q r"&0 <= x ==> &0 < x + &1")] THEN
        DISCH_THEN (X_CHOOSE_TAC (← q r"B:real")) THEN
        EXISTS_TAC (← q r"abs B + abs(Re w)") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN
        MP_TAC (← ISPECL [← q r"g:complex->complex", ← q r"\z. cexp(--(Cx c * z pow 2))",
                       ← q r"linepath(Cx x,Cx x + w)", ← q r"(:complex)"]
          PATH_INTEGRAL_PRIMITIVE) THEN
        ASM_REWRITE_TAC [WITHIN_UNIV, IN_UNIV, VALID_PATH_LINEPATH, SUBSET_UNIV,
                        PATHSTART_LINEPATH, PATHFINISH_LINEPATH] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"e / (norm(w:complex) + &1)") o
          MATCH_MP (← REWRITE_RULE [IMP_CONJ] HAS_PATH_INTEGRAL_BOUND_LINEPATH)) THEN
        ASM_SIMP_TAC [REAL_LE_DIV, REAL_LT_IMP_LE, NORM_POS_LE,
                      ← REAL_ARITH (← q r"&0 <= x ==> &0 <= x + &1")] THEN
        ANTS_TAC THENL
         [X_GEN_TAC (← q r"z:complex") THEN DISCH_THEN (MP_TAC o MATCH_MP lemma) THEN
          STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC,
          ALL_TAC] THEN
        REWRITE_TAC [COMPLEX_ADD_SUB] THEN
        MATCH_MP_TAC (← REAL_ARITH (← q r"b < e ==> a <= b ==> a < e")) THEN
        REWRITE_TAC [← REAL_ARITH (← q r"a / b * c:real = (a * c) / b")] THEN
        SIMP_TAC [REAL_LT_LDIV_EQ, NORM_POS_LE,
                  ← REAL_ARITH (← q r"&0 <= x ==> &0 < x + &1")] THEN
        MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC,
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"\x:real^1. (g:complex->complex)(Cx(drop x) + w) - g(Cx(drop x))",
        ← q r"\x:real^1. cexp(--(Cx c * (Cx(drop x) + w) pow 2)) -
                  cexp(--(Cx c * Cx(drop x) pow 2))",
        ← q r"Cx(&0)", ← q r"Cx(&0)"] HAS_INTEGRAL_DERIVATIVE_UNIV) THEN
      REWRITE_TAC [COMPLEX_SUB_REFL, LIFT_DROP] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [X_GEN_TAC (← q r"x:real^1") THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN
          CONJ_TAC THENL
           [MP_TAC (← INST
             [(← q r"\z:complex. (g:complex->complex)(z + w)", ← q r"f:complex->complex"),
              (← q r"cexp(--(Cx c * (Cx(drop x) + w) pow 2))", ← q r"f':complex"),
              (← q r"x:real^1", ← q r"a:real^1")] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
            REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
            MP_TAC (← ISPECL
             [← q r"\z:complex. z + w", ← q r"g:complex->complex", ← q r"Cx(&1)",
              ← q r"cexp(--(Cx c * (Cx(drop x) + w) pow 2))", ← q r"Cx(drop x)"]
             COMPLEX_DIFF_CHAIN_AT) THEN
            ASM_REWRITE_TAC [o_DEF, COMPLEX_MUL_RID] THEN
            DISCH_THEN MATCH_MP_TAC THEN COMPLEX_DIFF_TAC THEN
            REWRITE_TAC [COMPLEX_ADD_RID],
            MP_TAC (← INST
             [(← q r"g:complex->complex", ← q r"f:complex->complex"),
              (← q r"cexp(--(Cx c * Cx(drop x) pow 2))", ← q r"f':complex"),
              (← q r"x:real^1", ← q r"a:real^1")] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
            ASM_REWRITE_TAC []],
          REWRITE_TAC [LIM_AT_POSINFINITY, dist, COMPLEX_SUB_RZERO] THEN
          X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
          DISCH_THEN (X_CHOOSE_TAC (← q r"B:real")) THEN EXISTS_TAC (← q r"B:real") THEN
          X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC,
          REWRITE_TAC [LIM_AT_NEGINFINITY, dist, COMPLEX_SUB_RZERO] THEN
          X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
          DISCH_THEN (X_CHOOSE_TAC (← q r"B:real")) THEN EXISTS_TAC (← q r"--B:real") THEN
          X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC],
        ALL_TAC] THEN
      FIRST_ASSUM (MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_GAUSSIAN) THEN
      REWRITE_TAC [has_real_integral, IMAGE_LIFT_UNIV] THEN
      DISCH_THEN (MP_TAC o MATCH_MP HAS_INTEGRAL_LINEAR o C CONJ CXDROP_LINEAR) THEN
      REWRITE_TAC [o_DEF, LIFT_DROP, CX_EXP, CX_NEG, CX_MUL, CX_POW, IMP_IMP] THEN
      DISCH_THEN (MP_TAC o MATCH_MP HAS_INTEGRAL_ADD) THEN
      REWRITE_TAC [COMPLEX_SUB_ADD2, COMPLEX_ADD_RID])))

  -- @@RETURN BEGIN
  pure { POISSON_SUMMATION_EXPLICIT, POISSON_SUMMATION, HAS_REAL_INTEGRAL_GAUSSIAN,
         GAUSSIAN_HLINE_DECAY, GAUSSIAN_HLINE_LIMITS, GAUSSIAN_MOMENT_COMPLEX_SHIFT,
         GAUSSIAN_INTEGRAL_COMPLEX_SHIFT }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Fourier transforms of the Gaussian and of its first moment; theta        -/
/- inversion.  (poisson_summation.ml 935-1314)                              -/
/- ------------------------------------------------------------------------- -/

structure POC where
  -- @@FIELDS
  GAUSSIAN_REAL_INTEGRALS : thm
  GAUSSIAN_FOURIER_INTEGRALS : thm
  GAUSSIAN_FOURIER_TRANSFORM : thm
  GAUSSIAN_SHIFT_INTEGRALS : thm
  GAUSSIAN_DECAY : thm
  GAUSSIAN_MOMENT_DECAY : thm
  THETA_INVERSION_EVEN : thm
  THETA_INVERSION_ODD : thm
  THETA_INVERSION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPOC [HolBase] (D : PoissonSummationDeps) (BPOA : POA) (BPOB : POB) :
    ExceptT String IO POC := do
  -- @@SCOPE BEGIN
  let { REAL_SUMMABLE_INV_ONE_PLUS_SQUARE, .. } := BPOA
  let { GAUSSIAN_INTEGRAL_COMPLEX_SHIFT, GAUSSIAN_MOMENT_COMPLEX_SHIFT,
        POISSON_SUMMATION_EXPLICIT, .. } := BPOB
  let { SQRT_INV, .. } := D.qsession
  let { HAS_REAL_INTEGRAL_RE_IM, .. } := D.qrealanalysis
  let { REAL_SERIES_ADD, REAL_SERIES_UNIQUE, REAL_SUMS_INFSUM, REAL_SUMS_REINDEX,
        .. } := D.fo.ls.rzc
  let { REAL_INFSUM_LMUL, REAL_SUMMABLE_LMUL, REAL_SUMS_OFFSET_REV, .. } := D.fo.ls.rzd
  let { REAL_SUMMABLE_COMPARISON, .. } := D.fo.ls.rze
  let { REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE, .. } := D.fo.ls.rzl
  let { REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON, .. } := D.fo.ls.rzn
  let { REAL_DIFFERENTIABLE_TAC, .. } := D.fo.ls.rzq
  let { HAS_REAL_INTEGRAL_ADD, HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_SUB,
        .. } := D.fo.ls.rzal
  let { REAL_ABS_EXP, REAL_EXP_0, REAL_EXP_ADD, REAL_EXP_LE_X, REAL_EXP_NEG,
        REAL_EXP_POS_LE, .. } := D.fo.ls.ra.tsb
  let { COS_0, COS_BOUND, COS_NEG, COS_SUB, IM_CEXP, RE_CEXP, SIN_0, SIN_BOUND, SIN_NEG,
        .. } := D.fo.ls.ra.tsc
  let { PI_POS, .. } := D.fo.ls.ra.tse
  let { IM_POW_2, RE_POW_2, .. } := D.fo.ls.ra.tsr
  let { complex_mul, IM, RE, .. } := D.fo.ls.ra.ts.cn.cxa
  let { IM_ADD, IM_CX, IM_MUL_CX, IM_MUL_II, IM_NEG, RE_ADD, RE_CX, RE_MUL_CX, RE_MUL_II,
        RE_NEG, .. } := D.fo.ls.ra.ts.cn.cxc
  let { SUM_SING_NUMSEG, .. } := D.fo.ls.ra.ts.cn.ms.qsession
  let { IMAGE_LIFT_UNIV, .. } := D.fo.ls.ra.ts.cn.ms.qvec
  let { ASM_REAL_ARITH_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, REAL_RAT_REDUCE_CONV,
        REAL_RING, .. } := D.fo.ls.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, .. } := D.fo.ls.ra.ts.cn.cx.cpx
  let { ARITH, CONJ_SYM, EQ_IMP, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IMP_IMP, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core2
  let { REAL_ABS_MUL, REAL_ABS_POS, REAL_ADD_LID, REAL_ADD_LINV, REAL_ADD_RID,
        .. } := D.fo.ls.ra.ts.cn.cx.cvx.core3
  let { REAL_EQ_IMP_LE, REAL_INV_DIV, REAL_INV_MUL, REAL_LE_INV2, REAL_LE_INV_EQ,
        REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_POW_2,
        REAL_LE_RDIV_EQ, REAL_LE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_IMP_NZ,
        REAL_LT_INV_EQ, REAL_LT_MUL, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_AC, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LZERO,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_MUL_SYM, REAL_NEG_0, REAL_OF_NUM_ADD,
        REAL_POW2_ABS, REAL_SUB_RZERO, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core5
  let { real_div, .. } := D.fo.ls.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.fo.ls.ra.ts.cn.cx.cvx.misc
  let { LIFT_DROP, .. } := D.fo.ls.ra.ts.cn.cx.cvx.vec2
  let { REAL_INV_INV, .. } := D.fo.ls.ra.ts.cn.ms.ig.dv.qsession
  -- @@SCOPE END

  -- Fourier transforms of the Gaussian and of its first moment.

  let GAUSSIAN_REAL_INTEGRALS ← (do
    let lemma0 ← prove
     r"!f:real^1->complex l.
            (f has_integral l) (:real^1)
            ==> ((\x. Re(f(lift x))) has_real_integral Re l) (:real) /\
                ((\x. Im(f(lift x))) has_real_integral Im l) (:real)"
     (REWRITE_TAC [← GSYM IMAGE_LIFT_UNIV, HAS_REAL_INTEGRAL_RE_IM])
    let lemma1 ← prove
     r"!z w. Re(z * w) = Re z * Re w - Im z * Im w /\
             Im(z * w) = Re z * Im w + Im z * Re w"
     (REWRITE_TAC [complex_mul, RE, IM])
    let lemma2 ← prove
     r"!c x y. Re(cexp(--(Cx c * (Cx x + ii * Cx y) pow 2))) =
               exp(c * y pow 2) * exp(--(c * x pow 2)) * cos(&2 * c * y * x) /\
               Im(cexp(--(Cx c * (Cx x + ii * Cx y) pow 2))) =
               --(exp(c * y pow 2) * exp(--(c * x pow 2)) *
                  sin(&2 * c * y * x))"
     (← do pure (
      REPEAT GEN_TAC THEN
      REWRITE_TAC [RE_CEXP, IM_CEXP, RE_NEG, IM_NEG, RE_MUL_CX, IM_MUL_CX,
                  RE_POW_2, IM_POW_2, RE_ADD, IM_ADD, RE_CX, IM_CX, RE_MUL_II,
                  IM_MUL_II, REAL_NEG_0, REAL_ADD_LID, REAL_ADD_RID,
                  COS_NEG, SIN_NEG] THEN
      REWRITE_TAC [← REAL_ARITH (← q r"c * &2 * x * y:real = &2 * c * y * x"),
                  ← REAL_ARITH (← q r"--(c * (x pow 2 - y pow 2)):real =
                              c * y pow 2 + --(c * x pow 2)"),
                  REAL_EXP_ADD] THEN
      REAL_ARITH_TAC))
    let lemma3 ← prove
     r"!c y. &0 < c
             ==> ((\x. exp(--(c * x pow 2)) * cos(&2 * c * y * x))
                  has_real_integral sqrt(pi / c) * exp(--(c * y pow 2)))
                 (:real) /\
                 ((\x. exp(--(c * x pow 2)) * sin(&2 * c * y * x))
                  has_real_integral &0) (:real) /\
                 ((\x. x * exp(--(c * x pow 2)) * sin(&2 * c * y * x))
                  has_real_integral y * sqrt(pi / c) * exp(--(c * y pow 2)))
                 (:real) /\
                 ((\x. x * exp(--(c * x pow 2)) * cos(&2 * c * y * x))
                  has_real_integral &0) (:real)"
     (← do pure (
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC (← SPECL [← q r"c:real", ← q r"ii * Cx y"] GAUSSIAN_MOMENT_COMPLEX_SHIFT) THEN
      MP_TAC (← SPECL [← q r"c:real", ← q r"ii * Cx y"] GAUSSIAN_INTEGRAL_COMPLEX_SHIFT) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (MP_TAC o MATCH_MP lemma0) THEN
      REWRITE_TAC [LIFT_DROP, RE_CX, IM_CX, lemma2] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "c") (LABEL_TAC "s")) THEN
      DISCH_THEN (MP_TAC o MATCH_MP lemma0) THEN
      REWRITE_TAC [LIFT_DROP, RE_CX, IM_CX, lemma1, lemma2,
                  RE_ADD, IM_ADD, RE_MUL_II, IM_MUL_II, REAL_NEG_0,
                  REAL_ADD_LID, REAL_ADD_RID] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "mc") (LABEL_TAC "ms")) THEN
      SUBGOAL_THEN (← q r"exp(--(c * y pow 2)) * exp(c * y pow 2) = &1")
      ASSUME_TAC THENL
       [REWRITE_TAC [← GSYM REAL_EXP_ADD, REAL_ADD_LINV, REAL_EXP_0], ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "c" (MP_TAC o SPEC (← q r"exp(--(c * y pow 2))") o
          MATCH_MP HAS_REAL_INTEGRAL_LMUL),
        USE_THEN "s" (MP_TAC o SPEC (← q r"--exp(--(c * y pow 2))") o
          MATCH_MP HAS_REAL_INTEGRAL_LMUL),
        USE_THEN "c" (MP_TAC o SPEC (← q r"y:real") o
          MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
        USE_THEN "ms" MP_TAC THEN REWRITE_TAC [IMP_IMP] THEN
        ONCE_REWRITE_TAC [CONJ_SYM] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"exp(--(c * y pow 2))") o
          MATCH_MP HAS_REAL_INTEGRAL_LMUL o MATCH_MP HAS_REAL_INTEGRAL_SUB),
        USE_THEN "s" (MP_TAC o SPEC (← q r"y:real") o
          MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
        USE_THEN "mc" MP_TAC THEN REWRITE_TAC [IMP_IMP] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"exp(--(c * y pow 2))") o
          MATCH_MP HAS_REAL_INTEGRAL_LMUL o MATCH_MP HAS_REAL_INTEGRAL_ADD)] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
      REWRITE_TAC [FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING))
    prove
     r"!c b. &0 < c
           ==> ((\x. exp(--(c * x pow 2)) * cos(b * x))
                has_real_integral
                sqrt(pi / c) * exp(--(b pow 2 / (&4 * c)))) (:real) /\
               ((\x. exp(--(c * x pow 2)) * sin(b * x))
                has_real_integral &0) (:real) /\
               ((\x. x * exp(--(c * x pow 2)) * sin(b * x))
                has_real_integral
                b / (&2 * c) * sqrt(pi / c) * exp(--(b pow 2 / (&4 * c))))
               (:real) /\
               ((\x. x * exp(--(c * x pow 2)) * cos(b * x))
                has_real_integral &0) (:real)"
     (← do pure (
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC (← SPECL [← q r"c:real", ← q r"b / (&2 * c)"] lemma3) THEN ASM_REWRITE_TAC [] THEN
      SUBGOAL_THEN
       (← q r"(!x. &2 * c * b / (&2 * c) * x = b * x) /\
        c * (b / (&2 * c)) pow 2 = b pow 2 / (&4 * c)")
       (fun th => REWRITE_TAC [th]) THEN
      CONJ_TAC THENL [GEN_TAC, ALL_TAC] THEN
      UNDISCH_TAC (← q r"&0 < c") THEN CONV_TAC REAL_FIELD)))

  let GAUSSIAN_FOURIER_INTEGRALS ← prove
   r"!t k. &0 < t
         ==> ((\x. exp(--(pi * t * x pow 2)) * cos(&2 * pi * k * x))
              has_real_integral exp(--(pi * k pow 2 / t)) / sqrt t) (:real) /\
             ((\x. exp(--(pi * t * x pow 2)) * sin(&2 * pi * k * x))
              has_real_integral &0) (:real) /\
             ((\x. x * exp(--(pi * t * x pow 2)) * sin(&2 * pi * k * x))
              has_real_integral k / t * exp(--(pi * k pow 2 / t)) / sqrt t)
             (:real) /\
             ((\x. x * exp(--(pi * t * x pow 2)) * cos(&2 * pi * k * x))
              has_real_integral &0) (:real)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC (← SPECL [← q r"pi * t", ← q r"&2 * pi * k"] GAUSSIAN_REAL_INTEGRALS) THEN
    ASM_SIMP_TAC [REAL_LT_MUL, PI_POS] THEN
    REWRITE_TAC [← GSYM REAL_MUL_ASSOC] THEN
    SUBGOAL_THEN
     (← q r"(&2 * pi * k) pow 2 / (&4 * pi * t) = pi * k pow 2 / t /\
      (&2 * pi * k) / (&2 * pi * t) = k / t /\
      sqrt(pi / (pi * t)) = inv(sqrt t)")
     (fun th => REWRITE_TAC [th]) THENL
     [REWRITE_TAC [← GSYM SQRT_INV] THEN REPEAT CONJ_TAC THENL
       [ALL_TAC, ALL_TAC, AP_TERM_TAC] THEN
      MP_TAC PI_POS THEN UNDISCH_TAC (← q r"&0 < t") THEN CONV_TAC REAL_FIELD,
      REWRITE_TAC [← REAL_ARITH (← q r"inv s * e:real = e / s")]]))

  let GAUSSIAN_FOURIER_TRANSFORM ← prove
   r"!t k. &0 < t
         ==> ((\x. exp(--(pi * t * x pow 2)) * cos(&2 * pi * k * x))
              has_real_integral exp(--(pi * k pow 2 / t)) / sqrt t) (:real)"
   (SIMP_TAC [GAUSSIAN_FOURIER_INTEGRALS])

  let GAUSSIAN_SHIFT_INTEGRALS ← prove
   r"!t k a. &0 < t
           ==> ((\x. exp(--(pi * t * x pow 2)) * cos(&2 * pi * k * (x - a)))
                has_real_integral
                cos(&2 * pi * k * a) * exp(--(pi * k pow 2 / t)) / sqrt t)
               (:real) /\
               ((\x. x * exp(--(pi * t * x pow 2)) *
                     cos(&2 * pi * k * (x - a)))
                has_real_integral
                sin(&2 * pi * k * a) *
                k / t * exp(--(pi * k pow 2 / t)) / sqrt t) (:real)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC (← SPECL [← q r"t:real", ← q r"k:real"] GAUSSIAN_FOURIER_INTEGRALS) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "c") (CONJUNCTS_THEN2 (LABEL_TAC "s")
     (CONJUNCTS_THEN2 (LABEL_TAC "ms") (LABEL_TAC "mc")))) THEN
    REWRITE_TAC [COS_SUB, ← REAL_ARITH
     (← q r"&2 * pi * k * (x - a) = &2 * pi * k * x - &2 * pi * k * a")] THEN
    CONJ_TAC THENL
     [USE_THEN "s" (MP_TAC o SPEC (← q r"sin(&2 * pi * k * a)") o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
      USE_THEN "c" (MP_TAC o SPEC (← q r"cos(&2 * pi * k * a)") o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL),
      USE_THEN "ms" (MP_TAC o SPEC (← q r"sin(&2 * pi * k * a)") o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
      USE_THEN "mc" (MP_TAC o SPEC (← q r"cos(&2 * pi * k * a)") o
        MATCH_MP HAS_REAL_INTEGRAL_LMUL)] THEN
    REWRITE_TAC [IMP_IMP] THEN
    DISCH_THEN (MP_TAC o MATCH_MP HAS_REAL_INTEGRAL_ADD) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC))

  let GAUSSIAN_DECAY ← prove
   r"!c x. &0 < c
         ==> exp(--(c * x pow 2)) <= (&1 + inv c) / (&1 + x pow 2)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 <= c * x pow 2 /\ &0 < &1 + x pow 2 /\ &0 <= inv c")
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_LE_MUL, REAL_LE_POW_2, REAL_LT_IMP_LE,
                    REAL_LE_INV_EQ] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> &0 < &1 + x")) THEN
      REWRITE_TAC [REAL_LE_POW_2],
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS (← q r"inv(&1 + c * x pow 2)") THEN CONJ_TAC THENL
     [REWRITE_TAC [REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      REWRITE_TAC [REAL_EXP_LE_X] THEN ASM_REAL_ARITH_TAC,
      ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN
      ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN REWRITE_TAC [← GSYM real_div] THEN
      ASM_SIMP_TAC [REAL_LE_LDIV_EQ, ← REAL_ARITH (← q r"&0 <= x ==> &0 < &1 + x")] THEN
      SUBGOAL_THEN (← q r"inv(c:real) * c * x pow 2 = x pow 2") MP_TAC THENL
       [ASM_SIMP_TAC [REAL_MUL_ASSOC, REAL_MUL_LINV, REAL_LT_IMP_NZ,
                      REAL_MUL_LID],
        ASM_REAL_ARITH_TAC]]))

  let GAUSSIAN_MOMENT_DECAY ← prove
   r"!c x. &0 < c
         ==> abs(x * exp(--(c * x pow 2))) <=
             (&1 + &2 / c) pow 2 / (&1 + x pow 2)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"c / &2", ← q r"x:real"] GAUSSIAN_DECAY) THEN
    ASM_REWRITE_TAC [REAL_HALF, REAL_INV_DIV] THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"&0 < &1 + x pow 2 /\ abs x <= &1 + x pow 2")
    STRIP_ASSUME_TAC THENL
     [MP_TAC (← SPEC (← q r"abs x - &1") REAL_LE_POW_2) THEN
      MP_TAC (← SPEC (← q r"x:real") REAL_POW2_ABS) THEN
      MP_TAC (← SPEC (← q r"x:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"exp(--(c * x pow 2)) =
      exp(--(c / &2 * x pow 2)) * exp(--(c / &2 * x pow 2))")
    SUBST1_TAC THENL
     [REWRITE_TAC [← GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC,
      REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_EXP]] THEN
    TRANS_TAC REAL_LE_TRANS
     (← q r"(&1 + x pow 2) * (&1 + &2 / c) / (&1 + x pow 2) *
      (&1 + &2 / c) / (&1 + x pow 2)") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC [REAL_ABS_POS] THEN
      SIMP_TAC [REAL_LE_MUL, REAL_EXP_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC [REAL_EXP_POS_LE],
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      UNDISCH_TAC (← q r"&0 < &1 + x pow 2") THEN CONV_TAC REAL_FIELD]))

  -- Theta inversion.

  let THETA_INVERSION_EVEN ← prove
   r"!t a. &0 < t
         ==> real_summable (from 1)
               (\n. exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a)) /\
             ((\n. exp(--(pi * t * (&n + a) pow 2)) +
                   exp(--(pi * t * (&n + &1 - a) pow 2)))
              real_sums
              inv(sqrt t) *
              (&1 + &2 * real_infsum (from 1)
                 (\n. exp(--(pi * &n pow 2 / t)) *
                      cos(&2 * pi * &n * a)))) (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC (← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")) THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC (← q r"\n. (&1 + inv(pi / t)) * inv(&1 + &n pow 2)") THEN
      SIMP_TAC [REAL_SUMMABLE_LMUL, REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
      EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_THEN (K ALL_TAC) THEN
      REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_EXP] THEN
      TRANS_TAC REAL_LE_TRANS (← q r"exp(--(pi * &n pow 2 / t)) * &1") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE, COS_BOUND],
        REWRITE_TAC [REAL_MUL_RID, ← GSYM real_div] THEN
        MP_TAC (← SPECL [← q r"pi / t", ← q r"&n"] GAUSSIAN_DECAY) THEN
        ASM_SIMP_TAC [REAL_LT_DIV, PI_POS] THEN
        REWRITE_TAC [← REAL_ARITH (← q r"pi / t * x = pi * x / t")]],
      DISCH_TAC] THEN
    SUBGOAL_THEN
     (← q r"(\n. cos(&2 * pi * &n * a) * exp(--(pi * &n pow 2 / t)) / sqrt t) =
      (\n. inv(sqrt t) *
           exp(--(pi * &n pow 2 / t)) * cos(&2 * pi * &n * a))")
    ASSUME_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_MUL_AC], ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\x. exp(--(pi * t * x pow 2))", ← q r"&1 + inv(pi * t)", ← q r"a:real",
      ← q r"\n. cos(&2 * pi * &n * a) * exp(--(pi * &n pow 2 / t)) / sqrt t"]
     POISSON_SUMMATION_EXPLICIT) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC [GAUSSIAN_SHIFT_INTEGRALS, REAL_SUMMABLE_LMUL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN
        REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN
        GEN_TAC THEN DISCH_TAC THEN REAL_DIFFERENTIABLE_TAC,
        X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [REAL_ABS_EXP] THEN
        MP_TAC (← SPECL [← q r"pi * t", ← q r"x:real"] GAUSSIAN_DECAY) THEN
        ASM_SIMP_TAC [REAL_LT_MUL, PI_POS, ← GSYM REAL_MUL_ASSOC]],
      ALL_TAC] THEN
    ASM_SIMP_TAC [REAL_INFSUM_LMUL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN BINOP_TAC THEN
      REPEAT AP_TERM_TAC THEN REAL_ARITH_TAC,
      REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, COS_0, real_div,
                  REAL_NEG_0, REAL_EXP_0] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_NEG_0, REAL_EXP_0] THEN
      REAL_ARITH_TAC]))

  let THETA_INVERSION_ODD ← prove
   r"!t a. &0 < t
         ==> real_summable (from 1)
               (\n. &n * exp(--(pi * &n pow 2 / t)) * sin(&2 * pi * &n * a)) /\
             ((\n. (&n + a) * exp(--(pi * t * (&n + a) pow 2)) -
                   (&n + &1 - a) * exp(--(pi * t * (&n + &1 - a) pow 2)))
              real_sums
              &2 * inv(t * sqrt t) *
              real_infsum (from 1)
                 (\n. &n * exp(--(pi * &n pow 2 / t)) *
                      sin(&2 * pi * &n * a))) (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC (← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")) THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
      EXISTS_TAC (← q r"\n. (&1 + &2 / (pi / t)) pow 2 * inv(&1 + &n pow 2)") THEN
      SIMP_TAC [REAL_SUMMABLE_LMUL, REAL_SUMMABLE_INV_ONE_PLUS_SQUARE] THEN
      EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_THEN (K ALL_TAC) THEN
      REWRITE_TAC [REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC [REAL_ABS_MUL] THEN
      REWRITE_TAC [← GSYM REAL_MUL_ASSOC] THEN
      TRANS_TAC REAL_LE_TRANS (← q r"abs(&n * exp(--(pi * &n pow 2 / t))) * &1") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS, SIN_BOUND],
        REWRITE_TAC [REAL_MUL_RID, ← GSYM real_div] THEN
        MP_TAC (← SPECL [← q r"pi / t", ← q r"&n"] GAUSSIAN_MOMENT_DECAY) THEN
        ASM_SIMP_TAC [REAL_LT_DIV, PI_POS] THEN
        REWRITE_TAC [← REAL_ARITH (← q r"pi / t * x = pi * x / t")]],
      DISCH_TAC] THEN
    SUBGOAL_THEN
     (← q r"(\n. sin(&2 * pi * &n * a) *
           &n / t * exp(--(pi * &n pow 2 / t)) / sqrt t) =
      (\n. inv(t * sqrt t) *
           &n * exp(--(pi * &n pow 2 / t)) * sin(&2 * pi * &n * a))")
    ASSUME_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_INV_MUL, REAL_MUL_AC], ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\x. x * exp(--(pi * t * x pow 2))", ← q r"(&1 + &2 / (pi * t)) pow 2",
      ← q r"a:real",
      ← q r"\n. sin(&2 * pi * &n * a) *
           &n / t * exp(--(pi * &n pow 2 / t)) / sqrt t"]
     POISSON_SUMMATION_EXPLICIT) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC [GAUSSIAN_SHIFT_INTEGRALS, REAL_SUMMABLE_LMUL,
                    ← GSYM REAL_MUL_ASSOC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN
        REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN
        GEN_TAC THEN DISCH_TAC THEN REAL_DIFFERENTIABLE_TAC,
        X_GEN_TAC (← q r"x:real") THEN
        MP_TAC (← SPECL [← q r"pi * t", ← q r"x:real"] GAUSSIAN_MOMENT_DECAY) THEN
        ASM_SIMP_TAC [REAL_LT_MUL, PI_POS, ← GSYM REAL_MUL_ASSOC]],
      ALL_TAC] THEN
    ASM_SIMP_TAC [REAL_INFSUM_LMUL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
      SUBGOAL_THEN
       (← q r"(a + &n) pow 2 = (&n + a) pow 2 /\
        (a - (&n + &1)) pow 2 = (&n + &1 - a) pow 2")
       (fun th => REWRITE_TAC [th])
      THENL [REAL_ARITH_TAC, REAL_ARITH_TAC],
      REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, SIN_0, REAL_ADD_LID]]))

  let THETA_INVERSION ← prove
   r"!t. &0 < t
       ==> real_summable (from 1) (\n. exp(--(pi * t * &n pow 2))) /\
           real_summable (from 1) (\n. exp(--(pi * &n pow 2 / t))) /\
           &1 + &2 * real_infsum (from 1) (\n. exp(--(pi * t * &n pow 2))) =
           inv(sqrt t) *
           (&1 + &2 * real_infsum (from 1) (\n. exp(--(pi * &n pow 2 / t))))"
   (← do pure (
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (← q r"real_summable (from 1) (\n. exp(--(pi * t * &n pow 2)))")
    ASSUME_TAC THENL
     [MP_TAC (← SPECL [← q r"inv t:real", ← q r"&0"] THETA_INVERSION_EVEN) THEN
      ASM_REWRITE_TAC [REAL_LT_INV_EQ] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN
      REWRITE_TAC [REAL_MUL_RZERO, COS_0, REAL_MUL_RID, real_div,
                  REAL_INV_INV] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN
      GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC,
      ASM_REWRITE_TAC []] THEN
    SUBGOAL_THEN
     (← q r"((\n. exp(--(pi * t * &n pow 2)) + exp(--(pi * t * (&n + &1) pow 2)))
       real_sums
       (&1 + &2 * real_infsum (from 1) (\n. exp(--(pi * t * &n pow 2)))))
      (from 0)")
    (LABEL_TAC "s") THENL
     [FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [← GSYM REAL_SUMS_INFSUM]) THEN
      SPEC_TAC (← q r"real_infsum (from 1) (\n. exp(--(pi * t * &n pow 2)))",
               ← q r"l:real") THEN
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC (← ISPECL [← q r"\n. exp(--(pi * t * &n pow 2))", ← q r"l:real", ← q r"1", ← q r"0"]
        REAL_SUMS_OFFSET_REV) THEN
      MP_TAC (← ISPECL [← q r"1", ← q r"\n. exp(--(pi * t * &n pow 2))", ← q r"l:real", ← q r"0"]
        REAL_SUMS_REINDEX) THEN
      ASM_REWRITE_TAC [ADD_CLAUSES, ARITH] THEN
      REWRITE_TAC [IMP_IMP, SUM_SING_NUMSEG] THEN
      DISCH_THEN (MP_TAC o MATCH_MP REAL_SERIES_ADD o
        ONCE_REWRITE_RULE [CONJ_SYM]) THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_ADD] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [REAL_MUL_RZERO, REAL_NEG_0, REAL_EXP_0] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC,
      ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"t:real", ← q r"&0"] THETA_INVERSION_EVEN) THEN
    ASM_REWRITE_TAC [REAL_MUL_RZERO, COS_0, REAL_MUL_RID, REAL_ADD_RID,
                    REAL_SUB_RZERO] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC [] THEN
    USE_THEN "s" MP_TAC THEN REWRITE_TAC [IMP_IMP, REAL_SERIES_UNIQUE]))

  -- @@RETURN BEGIN
  pure { GAUSSIAN_REAL_INTEGRALS, GAUSSIAN_FOURIER_INTEGRALS, GAUSSIAN_FOURIER_TRANSFORM,
         GAUSSIAN_SHIFT_INTEGRALS, GAUSSIAN_DECAY, GAUSSIAN_MOMENT_DECAY,
         THETA_INVERSION_EVEN, THETA_INVERSION_ODD, THETA_INVERSION }
  -- @@RETURN END

end HolMultiLib.PoissonSummation

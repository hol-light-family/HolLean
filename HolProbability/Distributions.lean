/- ========================================================================= -/
/- Probability: Standard discrete distributions: Bernoulli, Binomial, Pois -/
/- ========================================================================= -/
/- File: HolProbability/Distributions.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Probability/distributions.ml` (18bf208), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/prob/ml2lean.py (disclosed; the user agreed to a converter for Probability/,
  2026-12-20) and checked against the .ml (quotations and tokens) and by
  tools/probdistributionsdiff; the rest is by hand.  Its `needs` closure is
  Library/binomial.ml, Library/frag.ml, Library/wo.ml, Library/card.ml, Library/prime.ml, Library/grouptheory.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Library/iter.ml, Multivariate/metric.ml, Multivariate/homology.ml, Library/matroids.ml, Multivariate/vectors.ml, Library/permutations.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Multivariate/lpspaces.ml, 100/fourier.ml, 100/inclusion_exclusion.ml, Probability/measure.ml, Probability/random_variables.ml, Probability/independence.ml, Probability/expectation.ml, Probability/martingales.ml, Probability/martingale_convergence.ml, Probability/characteristic_functions.ml, Probability/clt.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionProbability.Distributions fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left; where a proof applies rules that print or use
  counters (MESON, ARITH_RULE, ...) they are bound first, in OCaml's order.
-/

import HolProbability.Prelude
import HolLibrary.Binomial
import HolLibrary.Frag
import HolLibrary.Wo
import HolLibrary.Card
import HolLibrary.Prime
import HolLibrary.GroupTheory
import HolLibrary.Products
import HolLibrary.Floor
import HolMultiLib.Misc
import HolLibrary.Iter
import HolMultiLib.Metric
import HolMultiLib.Homology
import HolLibrary.Matroids
import HolMultiLib.Vectors
import HolLibrary.Permutations
import HolMultiLib.Determinants
import HolMultiLib.Topology
import HolMultiLib.Convex
import HolMultiLib.Paths
import HolMultiLib.Polytope
import HolMultiLib.Degree
import HolMultiLib.Derivatives
import HolMultiLib.Integration
import HolMultiLib.Measure
import HolMultiLib.ComplexAlgebra
import HolMultiLib.Complexes
import HolMultiLib.Canal
import HolMultiLib.Transcendentals
import HolMultiLib.RealAnalysis
import HolMultiLib.LpSpaces
import HolMultiLib.Fourier
import HolLibrary.InclusionExclusion
import HolProbability.Measure
import HolProbability.RandomVariables
import HolProbability.Independence
import HolProbability.Expectation
import HolProbability.Martingales
import HolProbability.MartingaleConvergence
import HolProbability.CharacteristicFunctions
import HolProbability.Clt

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolProbability.Prelude
open HolProbability.Measure
open HolProbability.RandomVariables
open HolProbability.Independence
open HolProbability.Expectation
open HolProbability.Martingales
open HolProbability.MartingaleConvergence
open HolProbability.CharacteristicFunctions
open HolProbability.Clt

namespace HolProbability.Distributions

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT
   ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE ADD ADD1 ADD_CLAUSES ARITH ARITH_EQ
   BERNSTEIN_LEMMA BINOM_BOTTOM_STEP BINOM_FACT BINOM_REFL CEXP_CONVERGES CEXP_N
   CHAR_FN_IM_SIMPLE CHAR_FN_RE_SIMPLE COMPLEX_DIV_1 COMPLEX_INV_CNJ
   COMPLEX_MUL_LID COMPLEX_NORM_CX COMPLEX_NORM_MUL COMPLEX_POW_MUL
   COMPLEX_SQNORM CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET COS_0 COS_ADD
   COS_BOUND CX_DIV CX_EXP CX_INV CX_MUL CX_POW DE_MORGAN_THM DIMINDEX_1
   DOMINATED_CONVERGENCE DROP_ADD DROP_CMUL EQ_IMP EQ_MULT_LCANCEL ETA_AX
   EVENTUALLY_MONO EVENTUALLY_SEQUENTIALLY EXP EXPECTATION_MONO EXPECTATION_POS
   EXPECTATION_SUB EXP_MONO_LE_IMP EXTENSION FACT FACT_NZ FINITE_IMAGE
   FINITE_NUMSEG FINITE_SUBSET FORALL_IN_GSPEC FROM_0 FROM_INTER_NUMSEG
   FUN_EQ_THM HAS_INTEGRAL_AFFINITY HAS_REAL_DERIVATIVE_ATREAL_WITHIN
   HAS_REAL_DERIVATIVE_SUM HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL
   HAS_REAL_INTEGRAL_ADD HAS_REAL_INTEGRAL_CONST HAS_REAL_INTEGRAL_EQ
   HAS_REAL_INTEGRAL_INTEGRABLE HAS_REAL_INTEGRAL_INTEGRAL
   HAS_REAL_INTEGRAL_LMUL HAS_REAL_INTEGRAL_POS HAS_REAL_INTEGRAL_RESTRICT_UNIV
   HAS_REAL_INTEGRAL_RMUL HAS_REAL_INTEGRAL_SUB HAS_REAL_INTEGRAL_SUBSET_LE
   HAS_REAL_INTEGRAL_UNION HAS_REAL_INTEGRAL_UNIQUE IMAGE_LIFT_UNIV IMP_CONJ
   IM_CEXP IM_CNJ IM_CX IM_MUL_CX IM_MUL_II IM_SUB INTEGRABLE_BOUNDED
   INTEGRABLE_CONST INTEGRABLE_MAX INTEGRABLE_NEG INTER_UNIV IN_DIFF IN_ELIM_THM
   IN_FROM IN_IMAGE IN_INTER IN_NUMSEG IN_REAL_INTERVAL IN_SING IN_UNION IN_UNIV
   LE LE_0 LE_ADD2 LE_MULT2 LE_REFL LE_TRANS LIFT_CMUL LIFT_DROP
   LIM_N_TIMES_POWN MULT_2 MULT_AC MULT_ASSOC MULT_CLAUSES MULT_EQ_0 MULT_EXP
   NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE NORM_CEXP_II NOT_IMP NOT_IN_EMPTY
   NOT_SUC PROB_COMPL PROB_COMPL_IN_EVENTS PROB_EMPTY PROB_EVENT_SUBSET
   PROB_LE_1 PROB_POSITIVE RANDOM_VARIABLE_CMUL RANDOM_VARIABLE_COMP_CONTINUOUS
   RANDOM_VARIABLE_CONST RANDOM_VARIABLE_COS RANDOM_VARIABLE_MIN
   RANDOM_VARIABLE_SIN REALLIM_1_OVER_N : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (REALLIM_ADD REALLIM_AT_NEGINFINITY REALLIM_AT_POSINFINITY REALLIM_COMPLEX
   REALLIM_CONST REALLIM_DIV REALLIM_EVENTUALLY REALLIM_LMUL REALLIM_MUL
   REALLIM_NULL_COMPARISON REALLIM_NULL_LMUL REALLIM_NULL_POW
   REALLIM_POSINFINITY_SEQUENTIALLY REALLIM_POW REALLIM_POWN REALLIM_POW_EXP_NEG
   REALLIM_RMUL REALLIM_SEQUENTIALLY REALLIM_SUB REALLIM_TRANSFORM
   REALLIM_TRANSFORM_EVENTUALLY REALLIM_UNIQUE REAL_ABS_0 REAL_ABS_EXP
   REAL_ABS_INV REAL_ABS_MUL REAL_ABS_NUM REAL_ABS_POS REAL_ABS_POW
   REAL_ABS_REFL REAL_ADD_ASSOC REAL_ADD_LDISTRIB REAL_ADD_LID REAL_ADD_LINV
   REAL_ADD_RDISTRIB REAL_ADD_RID REAL_ADD_SYM REAL_ARCH_SIMPLE
   REAL_BINOMIAL_THEOREM REAL_CLOSED_UNIV REAL_CONTINUOUS_ATREAL_COMPOSE
   REAL_CONTINUOUS_AT_ID REAL_CONTINUOUS_CONST REAL_CONTINUOUS_ON_COMPOSE
   REAL_CONTINUOUS_ON_CONST REAL_CONTINUOUS_ON_COS REAL_CONTINUOUS_ON_EXP
   REAL_CONTINUOUS_ON_ID REAL_CONTINUOUS_ON_LMUL REAL_CONTINUOUS_ON_MAX
   REAL_CONTINUOUS_ON_MIN REAL_CONTINUOUS_ON_NEG REAL_CONTINUOUS_ON_POW
   REAL_CONTINUOUS_ON_SIN REAL_CONTINUOUS_ON_SUB REAL_CONTINUOUS_RMUL
   REAL_CONTINUOUS_SUB REAL_DERIVATIVE_UNIQUE_ATREAL REAL_DIV_1 REAL_DIV_LMUL
   REAL_DIV_REFL REAL_DOMINATED_CONVERGENCE REAL_EQ_RCANCEL_IMP REAL_EXP_0
   REAL_EXP_ADD REAL_EXP_LE_X REAL_EXP_MONO_LE REAL_EXP_MONO_LT REAL_EXP_N
   REAL_EXP_NEG REAL_EXP_POS_LE REAL_EXP_POS_LT
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS REAL_INTEGRABLE_INTEGRAL
   REAL_INTEGRABLE_ON_SUBINTERVAL REAL_INTEGRABLE_ON_SUBINTERVAL_GEN
   REAL_INTEGRABLE_RESTRICT_UNIV REAL_INTEGRABLE_SUB REAL_INTEGRAL_POS
   REAL_INTEGRAL_REFLECT_GEN REAL_INTEGRAL_RESTRICT_UNIV REAL_INTEGRAL_SUB
   REAL_INTEGRAL_UNIQUE REAL_INV_1 REAL_INV_EQ_0 REAL_INV_INV REAL_INV_MUL
   REAL_LET_TRANS REAL_LE_ADD REAL_LE_ANTISYM REAL_LE_DIV REAL_LE_DIV2_EQ
   REAL_LE_INV REAL_LE_INV2 REAL_LE_LDIV_EQ REAL_LE_LMUL REAL_LE_MAX REAL_LE_MIN
   REAL_LE_MUL REAL_LE_MUL2 REAL_LE_POW_2 REAL_LE_RDIV_EQ REAL_LE_REFL
   REAL_LE_RMUL REAL_LE_TRANS REAL_LTE_TRANS REAL_LT_01 REAL_LT_IMP_LE
   REAL_LT_IMP_NZ REAL_LT_INV REAL_LT_INV2 REAL_LT_LDIV_EQ REAL_LT_MUL
   REAL_LT_REFL REAL_LT_TRANS REAL_MIN_LE REAL_MONOTONE_CONVERGENCE_INCREASING
   REAL_MUL_AC REAL_MUL_ASSOC REAL_MUL_LID REAL_MUL_LINV REAL_MUL_LNEG
   REAL_MUL_LZERO REAL_MUL_RID REAL_MUL_RINV REAL_MUL_RNEG REAL_MUL_RZERO
   REAL_MUL_SYM REAL_NEGLIGIBLE_SING : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms3 where
  (REAL_NEGLIGIBLE_SUBSET REAL_NEG_0 REAL_NEG_LE0 REAL_NEG_MUL2 REAL_NEG_NEG
   REAL_NOT_LT REAL_OF_NUM_ADD REAL_OF_NUM_EQ REAL_OF_NUM_LE REAL_OF_NUM_LT
   REAL_OF_NUM_MUL REAL_OF_NUM_POW REAL_OF_NUM_SUB REAL_OF_NUM_SUC REAL_POS
   REAL_POW_1 REAL_POW_2 REAL_POW_ADD REAL_POW_DIV REAL_POW_EQ REAL_POW_EQ_0
   REAL_POW_LE REAL_POW_LT REAL_POW_MUL REAL_POW_ONE REAL_POW_POW REAL_POW_SUB
   REAL_POW_ZERO REAL_SERIES_ADD REAL_SERIES_LMUL REAL_SERIES_UNIQUE
   REAL_SUB_ADD2 REAL_SUB_LZERO REAL_SUB_RDISTRIB REAL_SUB_REFL REAL_SUB_RZERO
   REAL_SUMS_COMPLEX REAL_SUMS_EQ REAL_SUMS_GP REAL_SUMS_IM REAL_SUMS_OFFSET_REV
   REAL_SUMS_RE REAL_SUMS_REINDEX RE_CEXP RE_CNJ RE_CX RE_MUL_CX RE_MUL_II
   RE_SUB SIMPLE_EXPECTATION_COMPOSE_SUM SIMPLE_EXPECTATION_INDICATOR
   SIMPLE_RV_INDICATOR SIMPLE_VARIANCE_ALT SIN_0 SIN_ADD SIN_BOUND SIN_CIRCLE
   SQRT_1 SQRT_MONO_LT_EQ SQRT_POS_LE SQRT_POW2 SQRT_POW_2 STD_NORMAL_CDF_BOUNDS
   STD_NORMAL_CDF_CONTINUOUS STD_NORMAL_CDF_INTERVAL STD_NORMAL_CDF_MONO
   STD_NORMAL_CHAR_FN_IM STD_NORMAL_CHAR_FN_RE STD_NORMAL_DENSITY_INTEGRABLE
   STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE STD_NORMAL_DENSITY_INTEGRAL
   STD_NORMAL_DENSITY_NONNEG STD_NORMAL_DENSITY_POS STD_NORMAL_DENSITY_SYM
   STD_NORMAL_MEAN_ZERO STD_NORMAL_SECOND_MOMENT SUB SUBSET SUBSET_TRANS
   SUBSET_UNIV SUB_0 SUB_REFL SUMS_GP SUM_ADD_NUMSEG SUM_BERNSTEIN
   SUM_CLAUSES_NUMSEG SUM_EQ SUM_EQ_NUMSEG SUM_GP SUM_IMAGE SUM_LMUL
   SUM_OFFSET_0 SUM_RMUL SUM_SING_NUMSEG SUM_SUB_NUMSEG SUM_SUPERSET
   TRIVIAL_LIMIT_SEQUENTIALLY VECTOR_ADD_LDISTRIB VECTOR_MUL_ASSOC
   VECTOR_MUL_RNEG bernstein binom char_fn_im char_fn_re complex_div complex_pow
   has_real_integral indicator_fn is_realinterval o_DEF o_THM random_variable
   real_abs real_bounded real_div real_ge real_integrable_on real_min real_pow
   real_sums simple_char_fn_im simple_char_fn_re simple_expectation simple_rv
   std_normal_cdf std_normal_density variance : thm)
  deriving Inhabited

/-- What distributions.ml uses from Session besides theorems. -/
structure DistributionsDeps where
  new_definition : String → ExceptT String IO thm
  define : String → ExceptT String IO thm
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  new_recursive_definition : thm → String → ExceptT String IO thm
  LIST_INDUCT_TAC : tactic
  ASM_ARITH_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  METIS_TAC : List thm → tactic
  ASM_METIS_TAC : List thm → tactic
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
  ITAUT : term → ExceptT String IO thm
  REAL_ARITH : term → ExceptT String IO thm
  REAL_FIELD : term → ExceptT String IO thm
  REAL_ARITH_TAC : tactic
  ASM_REAL_ARITH_TAC : tactic
  INDUCT_TAC : tactic
  INT_ARITH : term → ExceptT String IO thm
  INT_ARITH_TAC : tactic
  ASM_INT_ARITH_TAC : tactic
  INTEGER_RULE : term → ExceptT String IO thm  -- ints.ml's INTEGER_RULE
  INTEGER_TAC : tactic
  NUMBER_RULE : ioconv  -- ints.ml's NUMBER_RULE
  NUM_REDUCE_CONV : ioconv
  INT_REDUCE_CONV : ioconv
  INT_RED_CONV : ioconv
  INT_REM_DOWN_CONV : ioconv
  HAS_SIZE_CONV : ioconv  -- card.ml's HAS_SIZE_CONV
  let_CONV : ioconv
  num_CONV : ioconv
  mk_numeral : Rat → Except String term
  LET_TAC : tactic
  GROUP_RULE : term → ExceptT String IO thm  -- grouptheory.ml's GROUP_RULE
  basic_ss : List thm → IO (Except String HolCore.Simp.simpset)
  NUM_SUB_CONV : ioconv
  REAL_RAT_REDUCE_CONV : ioconv
  NUM_EQ_CONV : ioconv
  NUM_DIV_CONV : ioconv
  EXP_MOD_CONV : ioconv
  EXPAND_CASES_CONV : ioconv
  DIVIDES_CONV : ioconv  -- prime.ml's DIVIDES_CONV
  COPRIME_CONV : ioconv
  REAL_RING : term → ExceptT String IO thm
  VECTOR_ARITH_TAC : tactic
  REAL_DIFF_TAC : tactic
  core1 : CoreThms1
  core2 : CoreThms2
  core3 : CoreThms3

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)



/- ---------------------------------------------------------------------- -/
/- distributions.ml phrases from line 22 to 758                           -/
/- ---------------------------------------------------------------------- -/

structure Distributions01 where
  -- @@FIELDS
  bernoulli_rv : thm
  BERNOULLI_RV_PROB_ZERO : thm
  BERNOULLI_RV_EXPECTATION : thm
  BERNOULLI_RV_VARIANCE : thm
  INDICATOR_BERNOULLI : thm
  binomial_rv : thm
  BERNOULLI_IS_BINOMIAL_1 : thm
  SUM_BINOMIAL_FIRST_MOMENT : thm
  SUM_BINOMIAL_SECOND_MOMENT : thm
  BINOMIAL_RV_EXPECTATION : thm
  SUM_BINOMIAL_SECOND_RAW_MOMENT : thm
  BINOMIAL_RV_VARIANCE : thm
  REAL_EXP_CONVERGES : thm
  poisson_pmf : thm
  POISSON_PMF_SUMS : thm
  POISSON_PMF_POS : thm
  REALLIM_SHIFT_SUC : thm
  REALLIM_POW_EXP_NEG' : thm
  REALLIM_RATIO_TO_1 : thm
  REALLIM_BINOM_OVER_NPOWER : thm
  POISSON_LIMIT : thm
  geometric_pmf : thm
  GEOMETRIC_PMF_SUMS : thm
  GEOMETRIC_PMF_POS : thm
  SUM_GP_DERIVATIVE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupDistributions01 [HolBase] (D : DistributionsDeps) :
    ExceptT String IO Distributions01 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC,
        REAL_DIFF_TAC, REAL_FIELD, REAL_RAT_REDUCE_CONV, REAL_RING, new_definition, .. } := D
  let { ADD1, BERNSTEIN_LEMMA, BINOM_BOTTOM_STEP, BINOM_REFL, CEXP_CONVERGES, CX_DIV,
        CX_EXP, CX_POW, DE_MORGAN_THM, EQ_IMP, EVENTUALLY_SEQUENTIALLY, EXTENSION,
        FACT, FINITE_IMAGE, FINITE_NUMSEG, FINITE_SUBSET, FUN_EQ_THM,
        HAS_REAL_DERIVATIVE_SUM, HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL, IMP_CONJ,
        IN_DIFF, IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, LE_0, LE_REFL, NOT_IMP,
        NOT_IN_EMPTY, NOT_SUC, PROB_COMPL, PROB_COMPL_IN_EVENTS, PROB_EMPTY,
        PROB_EVENT_SUBSET, PROB_LE_1, PROB_POSITIVE, REALLIM_1_OVER_N, .. } := D.core1
  let { REALLIM_CONST, REALLIM_DIV, REALLIM_LMUL, REALLIM_MUL, REALLIM_POW,
        REALLIM_POW_EXP_NEG, REALLIM_RMUL, REALLIM_SEQUENTIALLY, REALLIM_SUB,
        REALLIM_TRANSFORM_EVENTUALLY, REAL_ADD_LINV, REAL_ARCH_SIMPLE,
        REAL_BINOMIAL_THEOREM, REAL_DERIVATIVE_UNIQUE_ATREAL, REAL_DIV_1,
        REAL_DIV_LMUL, REAL_DIV_REFL, REAL_EXP_0, REAL_EXP_ADD, REAL_EXP_POS_LE,
        REAL_INV_1, REAL_INV_MUL, REAL_LET_TRANS, REAL_LE_DIV, REAL_LE_MUL,
        REAL_LT_LDIV_EQ, REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, .. } := D.core2
  let { REAL_OF_NUM_EQ, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_OF_NUM_SUB,
        REAL_OF_NUM_SUC, REAL_POS, REAL_POW_1, REAL_POW_2, REAL_POW_DIV, REAL_POW_EQ,
        REAL_POW_EQ_0, REAL_POW_LE, REAL_POW_ONE, REAL_POW_SUB, REAL_SERIES_LMUL,
        REAL_SUB_ADD2, REAL_SUB_RZERO, REAL_SUMS_COMPLEX, REAL_SUMS_GP,
        SIMPLE_EXPECTATION_INDICATOR, SIMPLE_RV_INDICATOR, SIMPLE_VARIANCE_ALT, SUB,
        SUBSET, SUBSET_TRANS, SUB_0, SUB_REFL, SUM_ADD_NUMSEG, SUM_BERNSTEIN, SUM_EQ,
        SUM_EQ_NUMSEG, SUM_GP, SUM_IMAGE, SUM_LMUL, SUM_RMUL, SUM_SUB_NUMSEG,
        SUM_SUPERSET, bernstein, binom, indicator_fn, o_DEF, o_THM, random_variable,
        real_div, real_pow, simple_expectation, simple_rv, .. } := D.core3
  -- @@SCOPE END

  let bernoulli_rv ← new_definition
    r"bernoulli_rv (p:A prob_space) (X:A->real) (q:real) <=>
   simple_rv p X /\
   &0 <= q /\ q <= &1 /\
   (!x. x IN prob_carrier p ==> X x = &0 \/ X x = &1) /\
   prob p {x | x IN prob_carrier p /\ X x = &1} = q"

  let BERNOULLI_RV_PROB_ZERO ← prove
    r"!p:A prob_space X q.
      bernoulli_rv p X q
      ==> prob p {x | x IN prob_carrier p /\ X x = &0} = &1 - q"
    (REPEAT GEN_TAC THEN REWRITE_TAC [bernoulli_rv] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x = &0} =
      prob_carrier p DIFF {x | x IN prob_carrier p /\ X x = &1}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x = &1} IN prob_events p") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x = &1} =
       prob_carrier p DIFF {x | x IN prob_carrier p /\ X x <= &0}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN UNDISCH_TAC (← q r"simple_rv (p:A prob_space) (X:A->real)") THEN REWRITE_TAC [simple_rv, random_variable] THEN MESON_TAC []], ASM_SIMP_TAC [PROB_COMPL]])

  let BERNOULLI_RV_EXPECTATION ← prove
    r"!p:A prob_space X q.
      bernoulli_rv p X q ==> simple_expectation p X = q"
    (REPEAT GEN_TAC THEN REWRITE_TAC [bernoulli_rv] THEN STRIP_TAC THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\ X x = &1}") THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "A" THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x = &1} =
       prob_carrier p DIFF {x | x IN prob_carrier p /\ (X:A->real) x <= &0}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN UNDISCH_TAC (← q r"simple_rv (p:A prob_space) (X:A->real)") THEN REWRITE_TAC [simple_rv, random_variable] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!z:A. z IN prob_carrier p ==> X z = indicator_fn A z") ASSUME_TAC THENL [X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [UNDISCH_TAC (← q r"(z:A) IN A") THEN EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], UNDISCH_TAC (← q r"~((z:A) IN A)") THEN EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM, DE_MORGAN_THM, NOT_IMP] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p X =
     simple_expectation p (indicator_fn (A:A->bool))") SUBST1_TAC THENL [REWRITE_TAC [simple_expectation] THEN SUBGOAL_THEN (← q r"IMAGE (X:A->real) (prob_carrier p) =
      IMAGE (indicator_fn (A:A->bool)) (prob_carrier p)") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN EXISTS_TAC (← q r"x':A") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"v:real") THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []], ASM_SIMP_TAC [SIMPLE_EXPECTATION_INDICATOR]])

  let BERNOULLI_RV_VARIANCE ← prove
    r"!p:A prob_space X q.
      bernoulli_rv p X q ==> simple_variance p X = q * (&1 - q)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [bernoulli_rv] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) X = q") ASSUME_TAC THENL [MATCH_MP_TAC BERNOULLI_RV_EXPECTATION THEN ASM_REWRITE_TAC [bernoulli_rv], ALL_TAC] THEN ASM_SIMP_TAC [SIMPLE_VARIANCE_ALT] THEN SUBGOAL_THEN (← q r"(\x:A. (X:A->real) x pow 2) = (\x. X x * X x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_POW_2], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. X x * X x) =
      simple_expectation p X") SUBST1_TAC THENL [REWRITE_TAC [simple_expectation] THEN SUBGOAL_THEN (← q r"IMAGE (\x:A. (X:A->real) x * X x) (prob_carrier p) =
      IMAGE X (prob_carrier p)") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL [EXISTS_TAC (← q r"x':A") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x':A"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, EXISTS_TAC (← q r"x':A") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x':A"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"v:real") THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN EQ_TAC THEN STRIP_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(X:A->real) z * X z = v") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(X:A->real) z = v") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC]], ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RING])

  let INDICATOR_BERNOULLI ← prove
    r"!p:A prob_space a.
      a IN prob_events p
      ==> bernoulli_rv p (indicator_fn a) (prob p a)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [bernoulli_rv] THEN REPEAT CONJ_TAC THENL [ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_LE_1 THEN ASM_REWRITE_TAC [], REWRITE_TAC [indicator_fn] THEN REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN REAL_ARITH_TAC, AP_TERM_TAC THEN REWRITE_TAC [indicator_fn, EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THENL [ASM_CASES_TAC (← q r"(z:A) IN a") THEN ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RAT_REDUCE_CONV, MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool")] PROB_EVENT_SUBSET) THEN ASM_REWRITE_TAC [SUBSET] THEN ASM_MESON_TAC []]])

  let binomial_rv ← new_definition
    r"binomial_rv (p:A prob_space) (X:A->real) (n:num) (q:real) <=>
   simple_rv p X /\
   &0 <= q /\ q <= &1 /\
   (!x. x IN prob_carrier p ==> ?k. k <= n /\ X x = &k) /\
   !k. k <= n ==>
     prob p {x | x IN prob_carrier p /\ X x = &k} =
     &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)"

  let BERNOULLI_IS_BINOMIAL_1 ← prove
    r"!p:A prob_space X q.
      bernoulli_rv p X q ==> binomial_rv p X 1 q"
    (REPEAT GEN_TAC THEN REWRITE_TAC [bernoulli_rv, binomial_rv] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THENL [EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, EXISTS_TAC (← q r"1") THEN ASM_REWRITE_TAC [LE_REFL]], X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"k = 0 \/ k = 1") STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC, ASM_REWRITE_TAC [binom, BINOM_REFL, SUB_REFL, SUB] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [real_pow, REAL_POW_1, REAL_MUL_LID, REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x = &0} =
        prob_carrier p DIFF {x | x IN prob_carrier p /\ X x = &1}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x = &1} IN prob_events p") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x = &1} =
         prob_carrier p DIFF {x | x IN prob_carrier p /\ (X:A->real) x <= &0}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN UNDISCH_TAC (← q r"simple_rv (p:A prob_space) (X:A->real)") THEN REWRITE_TAC [simple_rv, random_variable] THEN MESON_TAC []], ASM_SIMP_TAC [PROB_COMPL]], ASM_REWRITE_TAC [binom, BINOM_REFL] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [real_pow, REAL_POW_1, REAL_MUL_LID, REAL_MUL_RID]]])

  let SUM_BINOMIAL_FIRST_MOMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"k = 0 \/ SUC(k - 1) = k")
    let r2 ← REAL_ARITH (← q r"(k * b * xk * y) * x:real = k * b * (x * xk) * y")
    prove
      r"!n q. sum(0..n)
        (\k. &k * &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)) = &n * q"
      (REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"!x:real y:real.
         sum(0..n) (\k. &k * &(binom(n,k)) * x pow (k - 1) * y pow (n - k)) =
         &n * (x + y) pow (n - 1)") (LABEL_TAC "deriv") THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN MAP_EVERY EXISTS_TAC [(← q r"\x:real. sum(0..n)
          (\k. &(binom(n,k)) * x pow k * (y:real) pow (n - k))"), (← q r"x:real")] THEN SUBGOAL_THEN (← q r"!x:real. sum(0..n)
          (\k. &(binom(n,k)) * x pow k * (y:real) pow (n - k)) =
          (x + y) pow n") (LABEL_TAC "bt") THENL [REWRITE_TAC [REAL_BINOMIAL_THEOREM], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUM THEN REWRITE_TAC [FINITE_NUMSEG], ASM_REWRITE_TAC []] THEN REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN REMOVE_THEN "deriv" (MP_TAC o (SPECL [(← q r"q:real"), (← q r"&1 - q")])) THEN REWRITE_TAC [REAL_SUB_ADD2, REAL_POW_ONE, REAL_MUL_RID] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC [(← GSYM SUM_RMUL)] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN REWRITE_TAC [r2] THEN REWRITE_TAC [(← GSYM (← CONJUNCT2 real_pow))] THEN DISJ_CASES_TAC r1 THEN ASM_REWRITE_TAC [REAL_MUL_LZERO])

  let SUM_BINOMIAL_SECOND_MOMENT ← prove
    r"!n q. sum(0..n)
      (\k. (&k - &n * q) pow 2 *
           &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)) =
      &n * q * (&1 - q)"
    (REPEAT GEN_TAC THEN MP_TAC (← SPECL [(← q r"n:num"), (← q r"q:real")] BERNSTEIN_LEMMA) THEN REWRITE_TAC [bernstein] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN CONV_TAC REAL_RING)

  let BINOMIAL_RV_EXPECTATION ← prove
    r"!p:A prob_space X n q.
      binomial_rv p X n q ==> simple_expectation p X = &n * q"
    (REPEAT GEN_TAC THEN REWRITE_TAC [binomial_rv] THEN STRIP_TAC THEN REWRITE_TAC [simple_expectation] THEN SUBGOAL_THEN (← q r"IMAGE (X:A->real) (prob_carrier p) SUBSET {&k | k <= n}") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (IMAGE (X:A->real) (prob_carrier p))") ASSUME_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\k:num. &k) (0..n)") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC [FINITE_NUMSEG], FIRST_X_ASSUM (MATCH_MP_TAC o (MATCH_MP (← REWRITE_RULE [IMP_CONJ] SUBSET_TRANS))) THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, LE_0] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"{v:real | v IN IMAGE (X:A->real) (prob_carrier p)} =
                  IMAGE X (prob_carrier p)") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (IMAGE (X:A->real) (prob_carrier p))
       (\v. v * prob p {x:A | x IN prob_carrier p /\ (X:A->real) x = v}) =
      sum (IMAGE (\k:num. &k) (0..n))
       (\v. v * prob (p:A prob_space)
                  {x:A | x IN prob_carrier p /\ (X:A->real) x = v})") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (MATCH_MP (← REWRITE_RULE [IMP_CONJ] SUBSET_TRANS))) THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, LE_0] THEN MESON_TAC [], X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_IMAGE, IN_NUMSEG, LE_0] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v} = {}") (fun th => REWRITE_TAC [th, PROB_EMPTY, REAL_MUL_RZERO]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN ASM_MESON_TAC []], ALL_TAC] THEN SIMP_TAC [FINITE_NUMSEG, SUM_IMAGE, IN_NUMSEG, LE_0, REAL_OF_NUM_EQ] THEN REWRITE_TAC [o_DEF] THEN BETA_TAC THEN SUBGOAL_THEN (← q r"!k. k IN 0..n ==>
       &k * prob (p:A prob_space)
              {x:A | x IN prob_carrier p /\ (X:A->real) x = &k} =
       &k * &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)") (fun th => SIMP_TAC [th, SUM_EQ]) THENL [X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_NUMSEG, LE_0] THEN DISCH_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUM_BINOMIAL_FIRST_MOMENT]])

  let SUM_BINOMIAL_SECOND_RAW_MOMENT ← prove
    r"!n q. sum(0..n)
      (\k. &k pow 2 * &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)) =
      &n * q * (&1 - q) + (&n * q) pow 2"
    (REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"!k. k IN 0..n ==>
       &k pow 2 * &(binom(n,k)) * q pow k * (&1 - q) pow (n - k) =
       (&k - &n * q) pow 2 * &(binom(n,k)) * q pow k *
         (&1 - q) pow (n - k) +
       &2 * (&n * q) * &k * &(binom(n,k)) * q pow k *
         (&1 - q) pow (n - k) -
       (&n * q) pow 2 * &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum(0..n) (\k. &k pow 2 * &(binom(n,k)) * q pow k *
                      (&1 - q) pow (n - k)) =
      sum(0..n) (\k.
        (&k - &n * q) pow 2 * &(binom(n,k)) * q pow k *
          (&1 - q) pow (n - k) +
        &2 * (&n * q) * &k * &(binom(n,k)) * q pow k *
          (&1 - q) pow (n - k) -
        (&n * q) pow 2 * &(binom(n,k)) * q pow k *
          (&1 - q) pow (n - k))") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ_NUMSEG THEN FIRST_X_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC (← REWRITE_RULE [IN_NUMSEG] th))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUM_SUB_NUMSEG, SUM_ADD_NUMSEG, SUM_LMUL] THEN REWRITE_TAC [SUM_BINOMIAL_SECOND_MOMENT, SUM_BINOMIAL_FIRST_MOMENT] THEN REWRITE_TAC [(← GSYM bernstein), SUM_BERNSTEIN] THEN REAL_ARITH_TAC)

  let BINOMIAL_RV_VARIANCE ← prove
    r"!p:A prob_space X n q.
      binomial_rv p X n q ==> simple_variance p X = &n * q * (&1 - q)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [binomial_rv] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) X = &n * q") ASSUME_TAC THENL [MATCH_MP_TAC BINOMIAL_RV_EXPECTATION THEN ASM_REWRITE_TAC [binomial_rv], ALL_TAC] THEN ASM_SIMP_TAC [SIMPLE_VARIANCE_ALT] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. (X:A->real) x pow 2) =
      &n * q * (&1 - q) + (&n * q) pow 2") (fun th => REWRITE_TAC [th] THEN REAL_ARITH_TAC) THEN REWRITE_TAC [simple_expectation] THEN SUBGOAL_THEN (← q r"{v:real | v IN IMAGE (\x:A. (X:A->real) x pow 2) (prob_carrier p)} =
      IMAGE (\x. X x pow 2) (prob_carrier p)") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (\x:A. (X:A->real) x pow 2) (prob_carrier p) SUBSET
      IMAGE (\k:num. (&k) pow 2) (0..n)") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_NUMSEG, LE_0] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (IMAGE (\x:A. (X:A->real) x pow 2) (prob_carrier p))
       (\v. v * prob p
              {x:A | x IN prob_carrier p /\ (X:A->real) x pow 2 = v}) =
      sum (IMAGE (\k:num. (&k) pow 2) (0..n))
       (\v. v * prob (p:A prob_space)
              {x:A | x IN prob_carrier p /\ (X:A->real) x pow 2 = v})") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_IMAGE, IN_NUMSEG, LE_0] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x pow 2 = v} = {}") (fun th => REWRITE_TAC [th, PROB_EMPTY, REAL_MUL_RZERO]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN X_GEN_TAC (← q r"z:A") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_neg z2))))) THEN REWRITE_TAC [] THEN EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\k:num. (&k) pow 2"), (← q r"\v:real. v * prob (p:A prob_space)
       {x:A | x IN prob_carrier p /\ (X:A->real) x pow 2 = v}"), (← q r"0..n")] SUM_IMAGE) THEN ANTS_TAC THENL [BETA_TAC THEN REWRITE_TAC [IN_NUMSEG, LE_0] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&x = &y") (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM REAL_OF_NUM_EQ), th])) THEN MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC (← q r"2") THEN ASM_REWRITE_TAC [REAL_POS] THEN ARITH_TAC, DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [o_DEF] THEN BETA_TAC] THEN SUBGOAL_THEN (← q r"!k. k IN 0..n ==>
       &k pow 2 * prob (p:A prob_space)
         {x:A | x IN prob_carrier p /\ (X:A->real) x pow 2 = (&k) pow 2} =
       &k pow 2 * &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)") (fun th => SIMP_TAC [th, SUM_EQ]) THENL [X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_NUMSEG, LE_0] THEN DISCH_TAC THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x pow 2 = (&k) pow 2} =
       {x | x IN prob_carrier p /\ X x = &k}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN EQ_TAC THENL [DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"z:A"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(X:A->real) z = &k") (fun th => REWRITE_TAC [th]) THEN MATCH_MP_TAC REAL_POW_EQ THEN EXISTS_TAC (← q r"2") THEN ASM_REWRITE_TAC [REAL_POS] THEN ARITH_TAC, DISCH_TAC THEN ASM_REWRITE_TAC []], FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []], REWRITE_TAC [SUM_BINOMIAL_SECOND_RAW_MOMENT]])

  let REAL_EXP_CONVERGES ← prove
    r"!x. ((\n. x pow n / &(FACT n)) real_sums exp(x)) (from 0)"
    (GEN_TAC THEN REWRITE_TAC [REAL_SUMS_COMPLEX] THEN SUBGOAL_THEN (← q r"Cx o (\n. x pow n / &(FACT n)) =
     (\n. Cx(x) pow n / Cx(&(FACT n)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM, CX_DIV, CX_POW], REWRITE_TAC [CX_EXP] THEN ACCEPT_TAC (← SPEC (← q r"Cx(x:real)") CEXP_CONVERGES)])

  let poisson_pmf ← new_definition
    r"poisson_pmf (lam:real) (k:num) = exp(--lam) * lam pow k / &(FACT k)"

  let POISSON_PMF_SUMS ← prove
    r"!lam. (poisson_pmf lam real_sums &1) (from 0)"
    (GEN_TAC THEN SUBGOAL_THEN (← q r"poisson_pmf lam =
     (\k. exp(--lam) * lam pow k / &(FACT k))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, poisson_pmf], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 = exp(--lam) * exp(lam)") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_EXP_ADD), REAL_ADD_LINV, REAL_EXP_0], MATCH_MP_TAC REAL_SERIES_LMUL THEN REWRITE_TAC [REAL_EXP_CONVERGES]])

  let POISSON_PMF_POS ← prove
    r"!lam k. &0 <= lam ==> &0 <= poisson_pmf lam k"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [poisson_pmf] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_EXP_POS_LE], MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC [REAL_POW_LE, REAL_POS]])

  let REALLIM_SHIFT_SUC ← prove
    r"!f l. ((\n. f(SUC n)) ---> l) sequentially ==> (f ---> l) sequentially"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N + 1") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?m. n = SUC m /\ N <= m") STRIP_ASSUME_TAC THENL [EXISTS_TAC (← q r"n - 1") THEN ASM_ARITH_TAC, ASM_SIMP_TAC []])

  let REALLIM_POW_EXP_NEG' ← prove
    r"!c. &0 < c ==> ((\n. (&1 - c / &n) pow n) ---> exp(--c)) sequentially"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_SHIFT_SUC THEN REWRITE_TAC [ADD1] THEN FIRST_X_ASSUM (MP_TAC o (MATCH_MP REALLIM_POW_EXP_NEG)) THEN REWRITE_TAC [ADD1])

  let REALLIM_RATIO_TO_1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"&0 < n ==> &1 - k / n = (n - k) / n")
    prove
      r"!k. ((\n. &(n - k) / &n) ---> &1) sequentially"
      (GEN_TAC THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n:num. &1 - &k / &n") THEN CONJ_TAC THENL [REWRITE_TAC [] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"k + 1") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"k <= n /\ 0 < n") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [(← GSYM REAL_OF_NUM_SUB)] THEN MATCH_MP_TAC r1 THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_REWRITE_TAC [], MP_TAC (← ISPECL [(← q r"sequentially:(num)net"), (← q r"(\n:num. &1):num->real"), (← q r"(\n:num. &k / &n):num->real"), (← q r"&1"), (← q r"&0")] REALLIM_SUB) THEN REWRITE_TAC [REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [REWRITE_TAC [REALLIM_CONST], REWRITE_TAC [real_div] THEN SUBGOAL_THEN (← q r"&0 = &k * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REALLIM_LMUL THEN REWRITE_TAC [REALLIM_1_OVER_N]]]])

  let REALLIM_BINOM_OVER_NPOWER ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(nk = &0) /\ ~(n = &0) /\ ~(sk = &0) ==>
       ((nk' * bnk) / sk) / (n * nk) =
       (bnk / nk) * (nk' / (n * sk))")
    let r2 ← REAL_FIELD (← q r"~(a = &0) ==> (a * b = c <=> b = c / a)")
    prove
      r"!k. ((\n. &(binom(n,k)) / &n pow k) ---> inv(&(FACT k))) sequentially"
      (INDUCT_TAC THENL [REWRITE_TAC [binom, FACT, real_pow, REAL_INV_1, REAL_DIV_1, REALLIM_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(FACT(SUC k))) = inv(&(FACT k)) * inv(&(SUC k))") SUBST1_TAC THENL [REWRITE_TAC [FACT, (← GSYM REAL_OF_NUM_MUL), REAL_INV_MUL] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. &(binom(n,SUC k)) / &n pow SUC k) --->
         inv(&(FACT k)) * inv(&(SUC k))) sequentially") MP_TAC THENL [ALL_TAC, REWRITE_TAC []] THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n. (&(binom(n,k)) / &n pow k) *
                      (&(n - k) / (&n * &(SUC k)))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"SUC k") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"k <= n /\ 0 < n") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&n = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ] THEN UNDISCH_TAC (← q r"0 < n") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&n pow k = &0)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_POW_EQ_0] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC k) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], ALL_TAC] THEN SUBGOAL_THEN (← q r"SUC k * binom(n,SUC k) = (n - k) * binom(n,k)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"n:num"), (← q r"k:num")] BINOM_BOTTOM_STEP) THEN REWRITE_TAC [ADD1], ALL_TAC] THEN SUBGOAL_THEN (← q r"&(binom(n,SUC k)) = &((n - k) * binom(n,k)) / &(SUC k)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"&(SUC k) * &(binom(n,SUC k)) = &((n - k) * binom(n,k))") MP_TAC THENL [REWRITE_TAC [REAL_OF_NUM_MUL, REAL_OF_NUM_EQ] THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC [r2]], ALL_TAC] THEN REWRITE_TAC [real_pow, (← GSYM REAL_OF_NUM_MUL)] THEN ASM_SIMP_TAC [r1], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(FACT k)) * inv(&(SUC k)) =
        inv(&(FACT k)) * (&1 * inv(&(SUC k)))") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC REALLIM_MUL THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\n. &(n - k) / (&n * &(SUC k))) =
        (\n. (&(n - k) / &n) * inv(&(SUC k)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_INV_MUL] THEN REAL_ARITH_TAC, MATCH_MP_TAC REALLIM_RMUL THEN REWRITE_TAC [REALLIM_RATIO_TO_1]])

  let POISSON_LIMIT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(nk = &0) ==> b / nk * (lk * rest) = b * lk / nk * rest")
    prove
      r"!k lam. &0 < lam ==>
        ((\n. &(binom(n,k)) * (lam / &n) pow k *
              (&1 - lam / &n) pow (n - k))
         ---> poisson_pmf lam k) sequentially"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [poisson_pmf] THEN SUBGOAL_THEN (← q r"exp(--lam) * lam pow k / &(FACT k) =
        inv(&(FACT k)) * (lam pow k * exp(--lam))") SUBST1_TAC THENL [REWRITE_TAC [real_div] THEN CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n. (&(binom(n,k)) / &n pow k) *
       (lam pow k * (&1 - lam / &n) pow (n - k))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN MP_TAC (← SPEC (← q r"lam:real") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:num")) THEN EXISTS_TAC (← q r"M + k + 1") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(&n pow k = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0, REAL_OF_NUM_EQ, DE_MORGAN_THM] THEN DISJ1_TAC THEN UNDISCH_TAC (← q r"M + k + 1 <= n") THEN ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_POW_DIV] THEN ASM_SIMP_TAC [r1], ALL_TAC] THEN MATCH_MP_TAC REALLIM_MUL THEN REWRITE_TAC [REALLIM_BINOM_OVER_NPOWER] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n. (&1 - lam / &n) pow n / (&1 - lam / &n) pow k") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN MP_TAC (← SPEC (← q r"lam:real") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"P:num")) THEN EXISTS_TAC (← q r"P + k + 1") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN MATCH_MP_TAC (← GSYM REAL_POW_SUB) THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"lam < &n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&P") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN UNDISCH_TAC (← q r"P + k + 1 <= n") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &n") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"lam / &n < &1") MP_TAC THENL [ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], UNDISCH_TAC (← q r"P + k + 1 <= n") THEN ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--lam) = exp(--lam) / &1") SUBST1_TAC THENL [REWRITE_TAC [REAL_DIV_1], ALL_TAC] THEN MATCH_MP_TAC REALLIM_DIV THEN CONJ_TAC THENL [ASM_SIMP_TAC [REALLIM_POW_EXP_NEG'], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"((\n:num. &1 - lam / &n) ---> &1) sequentially") MP_TAC THENL [MP_TAC (← ISPECL [(← q r"sequentially:(num)net"), (← q r"(\n:num. &1):num->real"), (← q r"(\n:num. lam / &n):num->real"), (← q r"&1"), (← q r"&0")] REALLIM_SUB) THEN REWRITE_TAC [REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [REWRITE_TAC [REALLIM_CONST], REWRITE_TAC [real_div] THEN SUBGOAL_THEN (← q r"&0 = lam * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REALLIM_LMUL THEN REWRITE_TAC [REALLIM_1_OVER_N]]], DISCH_TAC THEN SUBGOAL_THEN (← q r"&1 = &1 pow k") (fun th => ONCE_REWRITE_TAC [th]) THENL [REWRITE_TAC [REAL_POW_ONE], ALL_TAC] THEN MATCH_MP_TAC REALLIM_POW THEN ASM_REWRITE_TAC [REAL_POW_ONE]], REAL_ARITH_TAC])

  let geometric_pmf ← new_definition
    r"geometric_pmf (p:real) (k:num) = p * (&1 - p) pow k"

  let GEOMETRIC_PMF_SUMS ← prove
    r"!p. &0 < p /\ p <= &1
        ==> (geometric_pmf p real_sums &1) (from 0)"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\k. p * (&1 - p) pow k) real_sums
       (p * ((&1 - p) pow 0 / (&1 - (&1 - p))))) (from 0)") MP_TAC THENL [MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_GP THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_conj z2))))) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"p * (&1 - p) pow 0 / (&1 - (&1 - p)) = &1") SUBST1_TAC THENL [REWRITE_TAC [real_pow, REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"&1 - (&1 - p) = p") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(p = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_DIV_REFL, REAL_DIV_LMUL], ALL_TAC] THEN SUBGOAL_THEN (← q r"geometric_pmf p = (\k. p * (&1 - p) pow k)") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [FUN_EQ_THM, geometric_pmf])

  let GEOMETRIC_PMF_POS ← prove
    r"!p k. &0 <= p /\ p <= &1 ==> &0 <= geometric_pmf p k"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [geometric_pmf] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC])

  let SUM_GP_DERIVATIVE ← prove
    r"!n x:real. ~(x = &1) ==>
     sum(0..n) (\k. &k * x pow (k - 1)) =
     (&1 - &(SUC n) * x pow n + &n * x pow (SUC n)) / (&1 - x) pow 2"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN MAP_EVERY EXISTS_TAC [(← q r"\x:real. sum(0..n) (\k. x pow k)"), (← q r"x:real")] THEN SUBGOAL_THEN (← q r"!x:real. sum(0..n) (\k. x pow k) =
       if x = &1 then &(SUC n) else (&1 - x pow (SUC n)) / (&1 - x)") (LABEL_TAC "gp") THENL [GEN_TAC THEN REWRITE_TAC [SUM_GP] THEN SUBGOAL_THEN (← q r"~(n < 0)") (fun th => REWRITE_TAC [th]) THENL [ARITH_TAC, ALL_TAC] THEN COND_CASES_TAC THENL [ASM_REWRITE_TAC [REAL_POW_ONE, SUB_0] THEN ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [real_pow, REAL_MUL_LID, SUB_0], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUM THEN REWRITE_TAC [FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN EXISTS_TAC (← q r"\x. (&1 - x pow (SUC n)) / (&1 - x)") THEN EXISTS_TAC (← q r"abs(x - &1)") THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"~(x = &1)") THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x':real") THEN DISCH_TAC THEN REMOVE_THEN "gp" (MP_TAC o (SPEC (← q r"x':real"))) THEN SUBGOAL_THEN (← q r"~(x' = &1)") (fun th => REWRITE_TAC [th]) THENL [UNDISCH_TAC (← q r"abs(x' - x) < abs(x - &1)") THEN REAL_ARITH_TAC, ALL_TAC] THEN SIMP_TAC [], ALL_TAC] THEN REAL_DIFF_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"SUC n - 1 = n") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [real_pow, REAL_MUL_LID, REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"&(SUC n) = &n + &1") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC, ALL_TAC] THEN REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { bernoulli_rv, BERNOULLI_RV_PROB_ZERO, BERNOULLI_RV_EXPECTATION,
           BERNOULLI_RV_VARIANCE, INDICATOR_BERNOULLI, binomial_rv,
           BERNOULLI_IS_BINOMIAL_1, SUM_BINOMIAL_FIRST_MOMENT,
           SUM_BINOMIAL_SECOND_MOMENT, BINOMIAL_RV_EXPECTATION,
           SUM_BINOMIAL_SECOND_RAW_MOMENT, BINOMIAL_RV_VARIANCE, REAL_EXP_CONVERGES,
           poisson_pmf, POISSON_PMF_SUMS, POISSON_PMF_POS, REALLIM_SHIFT_SUC,
           REALLIM_POW_EXP_NEG', REALLIM_RATIO_TO_1, REALLIM_BINOM_OVER_NPOWER,
           POISSON_LIMIT, geometric_pmf, GEOMETRIC_PMF_SUMS, GEOMETRIC_PMF_POS,
           SUM_GP_DERIVATIVE }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- distributions.ml phrases from line 804 to 1548                         -/
/- ---------------------------------------------------------------------- -/

structure Distributions02 where
  -- @@FIELDS
  SUM_KX_POW : thm
  REALLIM_N_TIMES_POWN : thm
  REAL_SUMS_KX_POW : thm
  GEOMETRIC_MEAN_SERIES : thm
  REAL_POW_OFFSET2 : thm
  REALLIM_NSQUARED_TIMES_POWN : thm
  POLY_IDENTITY : thm
  SUM_GP_SECOND_DERIVATIVE : thm
  SUM_KK1X_POW : thm
  POW_PRED : thm
  NUMERATOR_LIMIT : thm
  REAL_SUMS_KK1X_POW : thm
  GEOMETRIC_SECOND_FACTORIAL_MOMENT : thm
  GEOMETRIC_SECOND_MOMENT : thm
  GEOMETRIC_VARIANCE_SERIES : thm
  REALLIM_POW_TIMES_POWN : thm
  BINOM_LE_POW : thm
  BINOM_SYMM_ADD : thm
  REALLIM_BINOM_POWN : thm
  BINOM_DIAG : thm
  BINOM_PASCAL_ADD : thm
  NB_SERIES_TELESCOPING : thm
  NB_SERIES : thm
  neg_binomial_pmf : thm
  NEG_BINOMIAL_PMF_POS : thm
  NEG_BINOMIAL_PMF_SUMS : thm
  GEOMETRIC_IS_NEG_BINOMIAL_1 : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupDistributions02 [HolBase] (D : DistributionsDeps) (BDistributions01 : Distributions01) :
    ExceptT String IO Distributions02 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC,
        REAL_DIFF_TAC, REAL_FIELD, REAL_RAT_REDUCE_CONV, REAL_RING, new_definition, .. } := D
  let { ADD_CLAUSES, ARITH, BINOM_FACT, COMPLEX_NORM_CX, CX_MUL, CX_POW, DE_MORGAN_THM,
        EQ_MULT_LCANCEL, ETA_AX, EVENTUALLY_MONO, EVENTUALLY_SEQUENTIALLY, EXP,
        EXP_MONO_LE_IMP, FACT, FACT_NZ, FINITE_NUMSEG, FROM_0, FROM_INTER_NUMSEG,
        FUN_EQ_THM, HAS_REAL_DERIVATIVE_SUM, HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL,
        IMP_CONJ, INTER_UNIV, LE, LE_0, LE_ADD2, LE_MULT2, LE_REFL, LE_TRANS,
        LIM_N_TIMES_POWN, MULT_2, MULT_AC, MULT_CLAUSES, MULT_EQ_0, MULT_EXP, .. } := D.core1
  let { REALLIM_ADD, REALLIM_COMPLEX, REALLIM_CONST, REALLIM_DIV, REALLIM_LMUL,
        REALLIM_NULL_COMPARISON, REALLIM_NULL_POW, REALLIM_POWN, REALLIM_SEQUENTIALLY,
        REALLIM_SUB, REALLIM_TRANSFORM_EVENTUALLY, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ABS_POW, REAL_ADD_LDISTRIB, REAL_ADD_LID, REAL_ADD_RDISTRIB,
        REAL_ADD_RID, REAL_DERIVATIVE_UNIQUE_ATREAL, REAL_EQ_RCANCEL_IMP, REAL_INV_MUL,
        REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_RMUL, REAL_LT_01, REAL_MUL_AC,
        REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LZERO, REAL_MUL_RID,
        REAL_MUL_RINV, REAL_MUL_RZERO, .. } := D.core2
  let { REAL_NEG_0, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_MUL, REAL_OF_NUM_POW,
        REAL_OF_NUM_SUB, REAL_OF_NUM_SUC, REAL_POW_1, REAL_POW_2, REAL_POW_ADD,
        REAL_POW_EQ_0, REAL_POW_LE, REAL_POW_MUL, REAL_POW_POW, REAL_POW_ZERO,
        REAL_SERIES_ADD, REAL_SERIES_LMUL, REAL_SUB_LZERO, REAL_SUB_RZERO,
        REAL_SUMS_GP, SQRT_1, SQRT_MONO_LT_EQ, SQRT_POS_LE, SQRT_POW2, SQRT_POW_2,
        SUM_CLAUSES_NUMSEG, SUM_LMUL, SUM_SING_NUMSEG, binom, o_DEF, real_div,
        real_pow, real_sums, .. } := D.core3
  let { GEOMETRIC_PMF_SUMS, SUM_GP_DERIVATIVE, geometric_pmf, .. } := BDistributions01
  -- @@SCOPE END

  let SUM_KX_POW ← prove
    r"!n z:real. ~(z = &1) ==>
     sum(0..n) (\k. &k * z pow k) =
     z * (&1 - &(SUC n) * z pow n + &n * z pow (SUC n)) /
     (&1 - z) pow 2"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"n:num"), (← q r"z:real")] SUM_GP_DERIVATIVE) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"sum(0..n) (\k. &k * z pow k) =
      z * sum(0..n) (\k. &k * z pow (k - 1))") SUBST1_TAC THENL [ALL_TAC, ASM_REWRITE_TAC []] THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [SUM_SING_NUMSEG] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN ASM_REWRITE_TAC [REAL_ADD_LDISTRIB] THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"SUC n' - 1 = n'") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [real_pow, REAL_MUL_AC])

  let REALLIM_N_TIMES_POWN ← prove
    r"!z:real. abs z < &1 ==> ((\n. &n * z pow n) ---> &0) sequentially"
    (GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REALLIM_COMPLEX, o_DEF, CX_MUL, CX_POW] THEN MP_TAC (← SPEC (← q r"Cx(z)") LIM_N_TIMES_POWN) THEN REWRITE_TAC [COMPLEX_NORM_CX] THEN ASM_REWRITE_TAC [])

  let REAL_SUMS_KX_POW ← prove
    r"!x. abs(x) < &1 ==>
     ((\k. &k * x pow k) real_sums (x / (&1 - x) pow 2)) (from 0)"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(x = &1)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~((&1 - x) pow 2 = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0, ARITH] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [real_sums, FROM_0, INTER_UNIV] THEN ASM_SIMP_TAC [SUM_KX_POW] THEN SUBGOAL_THEN (← q r"x / (&1 - x) pow 2 = x * &1 / (&1 - x) pow 2") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_DIV THEN ASM_REWRITE_TAC [REALLIM_CONST] THEN SUBGOAL_THEN (← q r"((\n. &(SUC n) * x pow n) ---> &0) sequentially") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC), REAL_ADD_RDISTRIB, REAL_MUL_LID] THEN SUBGOAL_THEN (← q r"&0 = &0 + &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC REALLIM_N_TIMES_POWN THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REALLIM_POWN THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n:num. (&1 - &(SUC n) * x pow n) + &n * x pow (SUC n)") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"sequentially:(num)net"), (← q r"\n:num. &1 - &(SUC n) * x pow n"), (← q r"\n:num. &n * x pow (SUC n)"), (← q r"&1"), (← q r"&0")] REALLIM_ADD) THEN REWRITE_TAC [REAL_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"sequentially:(num)net"), (← q r"\n:num. &1"), (← q r"\n:num. &(SUC n) * x pow n"), (← q r"&1"), (← q r"&0")] REALLIM_SUB) THEN REWRITE_TAC [REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [REALLIM_CONST] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [real_pow] THEN SUBGOAL_THEN (← q r"(\n. &n * x * x pow n) = (\n. x * (&n * x pow n))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = x * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_N_TIMES_POWN THEN ASM_REWRITE_TAC [])

  let GEOMETRIC_MEAN_SERIES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r4 ← REAL_FIELD (← q r"~(p = &0) ==> p * (&1 - p) / (p * p) = (&1 - p) / p")
    prove
      r"!p. &0 < p /\ p <= &1
          ==> ((\k. &k * geometric_pmf p k) real_sums (&1 - p) / p) (from 0)"
      (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\k. &k * geometric_pmf p k) = (\k. p * (&k * (&1 - p) pow k))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, geometric_pmf] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(&1 - p) / p = p * ((&1 - p) / (&1 - (&1 - p)) pow 2)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"&1 - (&1 - p) = p") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(p = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_POW_2] THEN ASM_SIMP_TAC [r4], MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_KX_POW THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_conj z2))))) THEN ASM_REAL_ARITH_TAC])

  let REAL_POW_OFFSET2 ← prove
    r"!x:real k. 2 <= k ==> x pow k = x pow 2 * x pow (k - 2)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_POW_ADD)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC)

  let REALLIM_NSQUARED_TIMES_POWN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> abs x = x")
    prove
      r"!z:real. abs z < &1
              ==> ((\n. &n pow 2 * z pow n) ---> &0) sequentially"
      (GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\n. (&n * sqrt(abs z) pow n) pow 2") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_POW, REAL_ABS_NUM] THEN REWRITE_TAC [REAL_POW_MUL, REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_POW_MUL)] THEN SUBGOAL_THEN (← q r"sqrt(abs z) * sqrt(abs z) = abs z") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_POW_2), SQRT_POW2] THEN REAL_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REALLIM_NULL_POW THEN CONJ_TAC THENL [MATCH_MP_TAC REALLIM_N_TIMES_POWN THEN SUBGOAL_THEN (← q r"&0 <= sqrt(abs z)") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [r1] THEN SUBGOAL_THEN (← q r"&1 = sqrt(&1)") SUBST1_TAC THENL [REWRITE_TAC [SQRT_1], ALL_TAC] THEN REWRITE_TAC [SQRT_MONO_LT_EQ] THEN ASM_REAL_ARITH_TAC, ARITH_TAC])

  let POLY_IDENTITY ← prove
    r"!A B C N y:real.
     B = A * y /\ C = B * y
     ==> (--((N + &1) * N * A) + N * (N + &1) * B) * (&1 - y) * (&1 - y) -
         (&1 - (N + &1) * B + N * C) * &2 * (&1 - y) * -- &1 =
         (&2 - N * (N + &1) * A +
          &2 * (N - &1) * (N + &1) * B - N * (N - &1) * C) *
         (&1 - y)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONV_TAC REAL_RING)

  let SUM_GP_SECOND_DERIVATIVE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(c pow 4 = &0) /\ ~(c pow 3 = &0) ==>
     (a / c pow 4 = b / c pow 3 <=> a = b * c)")
    prove
      r"!n x:real. ~(x = &1) ==>
     sum(0..n) (\k. &k * (&k - &1) * x pow (k - 2)) =
     (&2 - &n * &(SUC n) * x pow (n - 1) +
      &2 * (&n - &1) * &(SUC n) * x pow n -
      &n * (&n - &1) * x pow (SUC n)) / (&1 - x) pow 3"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN MAP_EVERY EXISTS_TAC [(← q r"\x:real. sum(0..n) (\k. &k * x pow (k - 1))"), (← q r"x:real")] THEN SUBGOAL_THEN (← q r"!x:real. ~(x = &1) ==>
       sum(0..n) (\k. &k * x pow (k - 1)) =
       (&1 - &(SUC n) * x pow n + &n * x pow (SUC n)) / (&1 - x) pow 2") (LABEL_TAC "deriv1") THENL [MATCH_ACCEPT_TAC SUM_GP_DERIVATIVE, ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUM THEN REWRITE_TAC [FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN REWRITE_TAC [REAL_MUL_RID] THEN ASM_CASES_TAC (← q r"k = 0") THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"1 <= k") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&(k - 1) = &k - &1") SUBST1_TAC THENL [ASM_SIMP_TAC [REAL_OF_NUM_SUB], ALL_TAC] THEN SUBGOAL_THEN (← q r"k - 1 - 1 = k - 2") SUBST1_TAC THENL [ASM_ARITH_TAC, REFL_TAC], ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN EXISTS_TAC (← q r"\x. (&1 - &(SUC n) * x pow n + &n * x pow (SUC n)) /
           (&1 - x) pow 2") THEN EXISTS_TAC (← q r"abs(x - &1)") THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"~(x = &1)") THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x':real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(x' = &1)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"abs(x' - x) < abs(x - &1)") THEN REAL_ARITH_TAC, ALL_TAC] THEN REMOVE_THEN "deriv1" (MP_TAC o (SPEC (← q r"x':real"))) THEN ASM_REWRITE_TAC [] THEN SIMP_TAC [], ALL_TAC] THEN REAL_DIFF_TAC THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_MUL_RID, REAL_SUB_LZERO] THEN SUBGOAL_THEN (← q r"SUC n - 1 = n") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"2 - 1 = 1") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_POW_1] THEN SUBGOAL_THEN (← q r"~(&1 - x = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~((&1 - x) pow 4 = &0) /\ ~((&1 - x) pow 3 = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC [r1] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC), REAL_POW_2] THEN ASM_CASES_TAC (← q r"n = 0") THENL [ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [real_pow, REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_ADD_LID, REAL_SUB_RZERO, REAL_SUB_LZERO, REAL_NEG_0, REAL_ADD_RID, REAL_MUL_LID, REAL_MUL_RID] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"1 <= n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC POLY_IDENTITY THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"n = SUC(n - 1)") (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL [ASM_ARITH_TAC, REWRITE_TAC [real_pow, REAL_MUL_AC]], REWRITE_TAC [real_pow, REAL_MUL_AC]])

  let SUM_KK1X_POW ← prove
    r"!n z:real. ~(z = &1) ==>
   sum(0..n) (\k. &k * (&k - &1) * z pow k) =
   z pow 2 * (&2 - &n * &(SUC n) * z pow (n - 1) +
              &2 * (&n - &1) * &(SUC n) * z pow n -
              &n * (&n - &1) * z pow (SUC n)) / (&1 - z) pow 3"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\k. &k * (&k - &1) * z pow k) =
     (\k. z pow 2 * (&k * (&k - &1) * z pow (k - 2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"i:num") THEN ASM_CASES_TAC (← q r"i < 2") THENL [SUBGOAL_THEN (← q r"i = 0 \/ i = 1") DISJ_CASES_TAC THENL [ASM_ARITH_TAC, ALL_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"2 <= i") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_POW_OFFSET2] THEN REWRITE_TAC [REAL_MUL_AC], ALL_TAC] THEN REWRITE_TAC [SUM_LMUL] THEN ASM_SIMP_TAC [SUM_GP_SECOND_DERIVATIVE] THEN REWRITE_TAC [real_div, REAL_MUL_AC])

  let POW_PRED ← prove
    r"!x:real n. ~(x = &0) /\ 1 <= n ==> x pow (n - 1) = x pow n * inv x"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC REAL_EQ_RCANCEL_IMP THEN EXISTS_TAC (← q r"x:real") THEN ASM_REWRITE_TAC [] THEN CONV_TAC (RAND_CONV (REWR_CONV (← GSYM REAL_MUL_ASSOC))) THEN ASM_SIMP_TAC [REAL_MUL_LINV, REAL_MUL_RID] THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [(← GSYM REAL_POW_1)] THEN REWRITE_TAC [(← GSYM REAL_POW_ADD)] THEN SUBGOAL_THEN (← q r"n - 1 + 1 = n") (fun th => REWRITE_TAC [th]) THEN ASM_ARITH_TAC)

  let NUMERATOR_LIMIT ← prove
    r"!x:real. abs x < &1
   ==> ((\n. &2 - &n * &(SUC n) * x pow (n - 1) +
             &2 * (&n - &1) * &(SUC n) * x pow n -
             &n * (&n - &1) * x pow (SUC n)) ---> &2) sequentially"
    (GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n:num. &2") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"2") THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"1 <= n - 1 /\ ~(n - 1 = 0) /\ ~(SUC n = 0) /\ ~(n = 0)") STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_POW_ZERO] THEN REAL_ARITH_TAC, REWRITE_TAC [REALLIM_CONST]], ALL_TAC] THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n:num. &2 + (-- inv(x) + &2 - x) * (&n pow 2 * x pow n) +
                           (-- inv(x) + x) * (&n * x pow n) +
                           (-- &2) * x pow n") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"1") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC [POW_PRED] THEN REWRITE_TAC [real_pow, (← GSYM REAL_OF_NUM_SUC)] THEN REWRITE_TAC [REAL_POW_2] THEN SUBGOAL_THEN (← q r"inv(x) * x = &1") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_MUL_LINV], ALL_TAC] THEN CONV_TAC REAL_RING, ALL_TAC] THEN SUBGOAL_THEN (← q r"&2 = &2 + &0") (fun th => GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL [REWRITE_TAC [REALLIM_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = &0 + &0") (fun th => GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"&0 = (-- inv x + &2 - x) * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_NSQUARED_TIMES_POWN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = &0 + &0") (fun th => GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"&0 = (-- inv x + x) * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_N_TIMES_POWN THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"&0 = (-- &2) * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_POWN THEN ASM_REWRITE_TAC []])

  let REAL_SUMS_KK1X_POW ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"~(abs(&1) < &1)")
    prove
      r"!x:real. abs x < &1
     ==> ((\k. &k * (&k - &1) * x pow k) real_sums
          (&2 * x pow 2 / (&1 - x) pow 3)) (from 0)"
      (GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [real_sums, FROM_INTER_NUMSEG] THEN ASM_CASES_TAC (← q r"x = &1") THENL [ASM_MESON_TAC [r1], ALL_TAC] THEN ASM_SIMP_TAC [SUM_KK1X_POW] THEN SUBGOAL_THEN (← q r"~((&1 - x) pow 3 = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\n. x pow 2 * (&2 - &n * &(SUC n) * x pow (n - 1) +
        &2 * (&n - &1) * &(SUC n) * x pow n -
        &n * (&n - &1) * x pow (SUC n)) / (&1 - x) pow 3) =
       (\n. x pow 2 / (&1 - x) pow 3 *
        (&2 - &n * &(SUC n) * x pow (n - 1) +
         &2 * (&n - &1) * &(SUC n) * x pow n -
         &n * (&n - &1) * x pow (SUC n)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN ASM_SIMP_TAC [real_div, REAL_INV_MUL, REAL_MUL_AC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&2 * x pow 2 / (&1 - x) pow 3 =
                  x pow 2 / (&1 - x) pow 3 * &2") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC NUMERATOR_LIMIT THEN ASM_REWRITE_TAC [])

  let GEOMETRIC_SECOND_FACTORIAL_MOMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r4 ← REAL_FIELD (← q r"~(p = &0) ==>
      p * &2 * (&1 - p) pow 2 / p pow 3 =
      &2 * (&1 - p) pow 2 / p pow 2")
    prove
      r"!p. &0 < p /\ p <= &1
     ==> ((\k. &k * (&k - &1) * geometric_pmf p k) real_sums
          (&2 * (&1 - p) pow 2 / p pow 2)) (from 0)"
      (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(p = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\k. &k * (&k - &1) * geometric_pmf p k) =
       (\k. p * (&k * (&k - &1) * (&1 - p) pow k))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, geometric_pmf] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&2 * (&1 - p) pow 2 / p pow 2 =
       p * (&2 * (&1 - p) pow 2 / (&1 - (&1 - p)) pow 3)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"&1 - (&1 - p) = p") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [r4], ALL_TAC] THEN MATCH_MP_TAC REAL_SERIES_LMUL THEN MATCH_MP_TAC REAL_SUMS_KK1X_POW THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_conj z2))))) THEN ASM_REAL_ARITH_TAC)

  let GEOMETRIC_SECOND_MOMENT ← prove
    r"!p. &0 < p /\ p <= &1
   ==> ((\k. &k pow 2 * geometric_pmf p k) real_sums
        (&2 * (&1 - p) pow 2 / p pow 2 + (&1 - p) / p)) (from 0)"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\k. &k pow 2 * geometric_pmf p k) =
     (\k. &k * (&k - &1) * geometric_pmf p k +
          &k * geometric_pmf p k)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_SIMP_TAC [GEOMETRIC_SECOND_FACTORIAL_MOMENT, GEOMETRIC_MEAN_SERIES])

  let GEOMETRIC_VARIANCE_SERIES ← prove
    r"!p. &0 < p /\ p <= &1
   ==> ((\k. (&k - (&1 - p) / p) pow 2 * geometric_pmf p k) real_sums
        (&1 - p) / p pow 2) (from 0)"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(p = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k pow 2 * geometric_pmf p k) real_sums
     (&2 * (&1 - p) pow 2 / p pow 2 + (&1 - p) / p)) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [GEOMETRIC_SECOND_MOMENT], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k * geometric_pmf p k) real_sums (&1 - p) / p) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [GEOMETRIC_MEAN_SERIES], ALL_TAC] THEN SUBGOAL_THEN (← q r"(geometric_pmf p real_sums &1) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [GEOMETRIC_PMF_SUMS], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. (-- &2 * (&1 - p) / p) * &k * geometric_pmf p k) real_sums
     (-- &2 * (&1 - p) / p) * (&1 - p) / p) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. ((&1 - p) / p) pow 2 * geometric_pmf p k) real_sums
     ((&1 - p) / p) pow 2 * &1) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k pow 2 * geometric_pmf p k +
           (-- &2 * (&1 - p) / p) * &k * geometric_pmf p k) real_sums
     (&2 * (&1 - p) pow 2 / p pow 2 + (&1 - p) / p) +
     (-- &2 * (&1 - p) / p) * (&1 - p) / p) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. (&k pow 2 * geometric_pmf p k +
            (-- &2 * (&1 - p) / p) * &k * geometric_pmf p k) +
           ((&1 - p) / p) pow 2 * geometric_pmf p k) real_sums
     ((&2 * (&1 - p) pow 2 / p pow 2 + (&1 - p) / p) +
      (-- &2 * (&1 - p) / p) * (&1 - p) / p) +
     ((&1 - p) / p) pow 2 * &1) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\k. (&k - (&1 - p) / p) pow 2 * geometric_pmf p k) =
     (\k. (&k pow 2 * geometric_pmf p k +
           (-- &2 * (&1 - p) / p) * &k * geometric_pmf p k) +
          ((&1 - p) / p) pow 2 * geometric_pmf p k)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(&1 - p) / p pow 2 =
     ((&2 * (&1 - p) pow 2 / p pow 2 + (&1 - p) / p) +
      (-- &2 * (&1 - p) / p) * (&1 - p) / p) +
     ((&1 - p) / p) pow 2 * &1") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"~(p = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN ASM_REWRITE_TAC [])

  let REALLIM_POW_TIMES_POWN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> abs x = x")
    let r2 ← REAL_ARITH (← q r"abs x < &1 ==> x <= &1")
    let r3 ← REAL_ARITH (← q r"&0 <= x ==> abs x = x")
    prove
      r"!r z. abs z < &1
           ==> ((\n. &n pow r * z pow n) ---> &0) sequentially"
      (INDUCT_TAC THENL [REWRITE_TAC [real_pow, REAL_MUL_LID] THEN REWRITE_TAC [REALLIM_POWN], ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_COMPARISON) THEN EXISTS_TAC (← q r"\n. &n * sqrt(abs z) pow n") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"abs(sqrt(abs z)) < &1") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"&0 <= sqrt(abs z)") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [r3] THEN SUBGOAL_THEN (← q r"&1 = sqrt(&1)") SUBST1_TAC THENL [REWRITE_TAC [SQRT_1], ALL_TAC] THEN REWRITE_TAC [SQRT_MONO_LT_EQ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"sqrt(abs z)"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"eventually (\n. &n pow r * sqrt(abs z) pow n <= &1) sequentially") MP_TAC THENL [FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"&1"))) THEN REWRITE_TAC [REAL_LT_01] THEN REWRITE_TAC [REAL_SUB_RZERO, EVENTUALLY_SEQUENTIALLY] THEN MESON_TAC [r2], ALL_TAC] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO) THEN REWRITE_TAC [] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_POW, REAL_ABS_NUM] THEN SUBGOAL_THEN (← q r"abs z pow n = sqrt(abs z) pow n * sqrt(abs z) pow n") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_POW_ADD), (← GSYM MULT_2), (← GSYM REAL_POW_POW)] THEN AP_THM_TAC THEN AP_TERM_TAC THEN MP_TAC (← SPEC (← q r"abs(z:real)") SQRT_POW_2) THEN REWRITE_TAC [REAL_ABS_POS] THEN MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [real_pow, REAL_MUL_ASSOC] THEN SUBGOAL_THEN (← q r"((&n * &n pow r) * sqrt(abs z) pow n) * sqrt(abs z) pow n =
        &n * (&n pow r * sqrt(abs z) pow n) * sqrt(abs z) pow n") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt(abs z) pow n = &1 * sqrt(abs z) pow n") (fun th => GEN_REWRITE_TAC RAND_CONV [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REALLIM_N_TIMES_POWN THEN SUBGOAL_THEN (← q r"&0 <= sqrt(abs z)") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [r1] THEN SUBGOAL_THEN (← q r"&1 = sqrt(&1)") SUBST1_TAC THENL [REWRITE_TAC [SQRT_1], ALL_TAC] THEN REWRITE_TAC [SQRT_MONO_LT_EQ] THEN ASM_REAL_ARITH_TAC)

  let BINOM_LE_POW ← prove
    r"!n k. binom(n,k) <= n EXP k"
    (INDUCT_TAC THENL [INDUCT_TAC THEN REWRITE_TAC [binom, EXP, LE_REFL, LE_0], ALL_TAC] THEN INDUCT_TAC THENL [REWRITE_TAC [binom, EXP, LE_REFL], ALL_TAC] THEN REWRITE_TAC [binom, EXP] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"n EXP (SUC k) + n EXP k") THEN CONJ_TAC THENL [MATCH_MP_TAC LE_ADD2 THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"SUC k"))) THEN REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [EXP] THEN SUBGOAL_THEN (← q r"n * n EXP k + n EXP k = SUC n * n EXP k") SUBST1_TAC THENL [REWRITE_TAC [MULT_CLAUSES], ALL_TAC] THEN MATCH_MP_TAC LE_MULT2 THEN REWRITE_TAC [LE_REFL, LE] THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN ARITH_TAC)

  let BINOM_SYMM_ADD ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"n + m = m + n:num")
    prove
      r"!m n. binom(m + n, m) = binom(m + n, n)"
      (REPEAT GEN_TAC THEN MP_TAC (← SPECL [(← q r"n:num"), (← q r"m:num")] BINOM_FACT) THEN MP_TAC (← SPECL [(← q r"m:num"), (← q r"n:num")] BINOM_FACT) THEN REWRITE_TAC [r1] THEN DISCH_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"FACT m * FACT n * binom(m + n, n) =
       FACT m * FACT n * binom(m + n, m)") MP_TAC THENL [ASM_MESON_TAC [MULT_AC], ALL_TAC] THEN REWRITE_TAC [EQ_MULT_LCANCEL, MULT_EQ_0, FACT_NZ] THEN MESON_TAC [])

  let REALLIM_BINOM_POWN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs(abs z) = abs z")
    prove
      r"!r z. abs z < &1
           ==> ((\N. &(binom(N + r, r)) * z pow N) ---> &0) sequentially"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_COMPARISON) THEN EXISTS_TAC (← q r"\N. &((N + r) EXP r) * abs(z) pow N") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_POW] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_NUM, REAL_OF_NUM_LE, BINOM_LE_POW], MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_COMPARISON) THEN EXISTS_TAC (← q r"\N. &2 pow r * (&N pow r * abs(z) pow N)") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"r:num") THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN REWRITE_TAC [REAL_ABS_NUM, REAL_ABS_POW] THEN REWRITE_TAC [r1] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_POW, REAL_OF_NUM_MUL, REAL_OF_NUM_LE] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"(2 * N) EXP r") THEN CONJ_TAC THENL [MATCH_MP_TAC EXP_MONO_LE_IMP THEN ASM_ARITH_TAC, REWRITE_TAC [MULT_EXP] THEN ARITH_TAC], MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = &2 pow r * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_POW_TIMES_POWN THEN ASM_REAL_ARITH_TAC)

  let BINOM_DIAG ← prove
    r"!n. binom(n,n) = 1"
    (GEN_TAC THEN MP_TAC (← SPECL [(← q r"0"), (← q r"n:num")] BINOM_FACT) THEN REWRITE_TAC [ADD_CLAUSES, FACT, MULT_CLAUSES] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"FACT n * binom(n,n) = FACT n * 1") MP_TAC THENL [ASM_REWRITE_TAC [MULT_CLAUSES], ALL_TAC] THEN REWRITE_TAC [EQ_MULT_LCANCEL, FACT_NZ])

  let BINOM_PASCAL_ADD ← prove
    r"!N n. binom(SUC N + SUC n, SUC N) =
         binom(N + SUC n, SUC N) + binom(N + SUC n, N)"
    (REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"SUC N + SUC n = SUC(N + SUC n)") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [binom])

  let NB_SERIES_TELESCOPING ← prove
    r"!n x N.
    (&1 - x) * sum(0..N) (\k. &(binom(k + SUC n, k)) * x pow k) =
    sum(0..N) (\k. &(binom(k + n, k)) * x pow k) -
    &(binom(N + SUC n, N)) * x pow (SUC N)"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_REFL] THEN REWRITE_TAC [ADD_CLAUSES, binom, real_pow, REAL_MUL_RID, REAL_MUL_LID] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN REWRITE_TAC [REAL_ADD_LDISTRIB] THEN FIRST_X_ASSUM (fun th => REWRITE_TAC [th]) THEN SUBGOAL_THEN (← q r"&(binom(SUC N + SUC n, SUC N)) =
                 &(binom(N + SUC n, SUC N)) + &(binom(N + SUC n, N))") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD), BINOM_PASCAL_ADD], ALL_TAC] THEN SUBGOAL_THEN (← q r"N + SUC n = SUC N + n") (fun th => REWRITE_TAC [th]) THENL [ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [real_pow] THEN CONV_TAC REAL_RING)

  let NB_SERIES ← prove
    r"!n x. abs x < &1 ==>
    ((\k. &(binom(k + n, k)) * x pow k) real_sums
     inv((&1 - x) pow (SUC n))) (from 0)"
    (INDUCT_TAC THENL [GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\k. &(binom(k + 0, k)) * x pow k) = (\k. x pow k)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, ADD_CLAUSES, BINOM_DIAG, REAL_MUL_LID], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv((&1 - x) pow SUC 0) = x pow 0 / (&1 - x)") SUBST1_TAC THENL [REWRITE_TAC [real_pow, REAL_MUL_LID, REAL_POW_1, real_div, REAL_MUL_LID, REAL_MUL_RID], ALL_TAC] THEN MATCH_MP_TAC REAL_SUMS_GP THEN ASM_REWRITE_TAC [], ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(&1 - x = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:real"))) THEN ASM_REWRITE_TAC [real_sums, FROM_0, INTER_UNIV] THEN DISCH_TAC THEN REWRITE_TAC [real_sums, FROM_0, INTER_UNIV] THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\N. inv(&1 - x) *
    (sum(0..N) (\k. &(binom(k + n, k)) * x pow k) -
     &(binom(N + SUC n, N)) * x pow (SUC N))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"n:num"), (← q r"x:real"), (← q r"n':num")] NB_SERIES_TELESCOPING) THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THEN ASM_SIMP_TAC [REAL_MUL_ASSOC, REAL_MUL_LINV, REAL_MUL_LID], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv((&1 - x) pow SUC(SUC n)) =
     inv(&1 - x) * (inv((&1 - x) pow SUC n) - &0)") SUBST1_TAC THENL [REWRITE_TAC [REAL_SUB_RZERO, real_pow, REAL_INV_MUL], ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\N. &(binom(N + SUC n, N)) * x pow SUC N) =
                 (\N. x * (&(binom(N + SUC n, SUC n)) * x pow N))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, BINOM_SYMM_ADD, real_pow] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = x * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_BINOM_POWN THEN ASM_REWRITE_TAC [])

  let neg_binomial_pmf ← new_definition
    r"neg_binomial_pmf r p k =
     &(binom(k + r - 1, k)) * p pow r * (&1 - p) pow k"

  let NEG_BINOMIAL_PMF_POS ← prove
    r"!r p k. &0 < p /\ p <= &1 ==> &0 <= neg_binomial_pmf r p k"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [neg_binomial_pmf] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC])

  let NEG_BINOMIAL_PMF_SUMS ← prove
    r"!r p. 1 <= r /\ &0 < p /\ p <= &1
         ==> ((\k. neg_binomial_pmf r p k) real_sums &1) (from 0)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [neg_binomial_pmf] THEN SUBGOAL_THEN (← q r"(\k. &(binom(k + r - 1, k)) * p pow r * (&1 - p) pow k) =
                (\k. p pow r * &(binom(k + r - 1, k)) * (&1 - p) pow k)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(p pow r = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0, DE_MORGAN_THM] THEN DISJ1_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(&1 - p) < &1") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"SUC(r - 1) = r") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"r - 1"), (← q r"&1 - p")] NB_SERIES) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&1 - (&1 - p) = p") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (MATCH_MP REAL_SERIES_LMUL)) THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(p:real) pow r"))) THEN REWRITE_TAC [] THEN ASM_SIMP_TAC [REAL_MUL_RINV])

  let GEOMETRIC_IS_NEG_BINOMIAL_1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"k + 1 - 1 = k")
    prove
      r"!p k. geometric_pmf p k = neg_binomial_pmf 1 p k"
      (REPEAT GEN_TAC THEN REWRITE_TAC [geometric_pmf, neg_binomial_pmf] THEN REWRITE_TAC [r1, BINOM_DIAG, real_pow] THEN REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { SUM_KX_POW, REALLIM_N_TIMES_POWN, REAL_SUMS_KX_POW, GEOMETRIC_MEAN_SERIES,
           REAL_POW_OFFSET2, REALLIM_NSQUARED_TIMES_POWN, POLY_IDENTITY,
           SUM_GP_SECOND_DERIVATIVE, SUM_KK1X_POW, POW_PRED, NUMERATOR_LIMIT,
           REAL_SUMS_KK1X_POW, GEOMETRIC_SECOND_FACTORIAL_MOMENT,
           GEOMETRIC_SECOND_MOMENT, GEOMETRIC_VARIANCE_SERIES, REALLIM_POW_TIMES_POWN,
           BINOM_LE_POW, BINOM_SYMM_ADD, REALLIM_BINOM_POWN, BINOM_DIAG,
           BINOM_PASCAL_ADD, NB_SERIES_TELESCOPING, NB_SERIES, neg_binomial_pmf,
           NEG_BINOMIAL_PMF_POS, NEG_BINOMIAL_PMF_SUMS, GEOMETRIC_IS_NEG_BINOMIAL_1 }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- distributions.ml phrases from line 1557 to 2262                        -/
/- ---------------------------------------------------------------------- -/

structure Distributions03 where
  -- @@FIELDS
  BINOM_KBINOM_IDENTITY : thm
  NEG_BINOMIAL_MEAN_SERIES : thm
  BINOM_KBINOM_IDENTITY2 : thm
  NEG_BINOMIAL_SECOND_FACTORIAL_MOMENT : thm
  NEG_BINOMIAL_VARIANCE_SERIES : thm
  STD_NORMAL_CDF_COMPLEMENT : thm
  STD_NORMAL_CDF_ZERO : thm
  STD_NORMAL_INTEGRAL_INTERVAL_TENDS_1 : thm
  STD_NORMAL_CDF_SEQ_TENDS_1 : thm
  STD_NORMAL_CDF_LIMIT_POS : thm
  STD_NORMAL_CDF_LIMIT_NEG : thm
  normal_density : thm
  normal_cdf : thm
  NORMAL_DENSITY_STANDARDIZE : thm
  NORMAL_DENSITY_STANDARD : thm
  NORMAL_CDF_STANDARD : thm
  NORMAL_DENSITY_POS : thm
  NORMAL_DENSITY_NONNEG : thm
  NORMAL_DENSITY_SYM : thm
  NORMAL_CDF_BOUNDS : thm
  NORMAL_CDF_MONO : thm
  NORMAL_CDF_CONTINUOUS : thm
  NORMAL_CDF_COMPLEMENT : thm
  NORMAL_CDF_MEAN : thm
  NORMAL_CDF_LIMIT_POS : thm
  NORMAL_CDF_LIMIT_NEG : thm
  HAS_REAL_INTEGRAL_AFFINITY_UNIV : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupDistributions03 [HolBase] (D : DistributionsDeps) (BDistributions02 : Distributions02) :
    ExceptT String IO Distributions03 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, VECTOR_ARITH_TAC,
        new_definition, num_CONV, .. } := D
  let { ADD1, ARITH, BINOM_FACT, DE_MORGAN_THM, DIMINDEX_1, DROP_ADD, DROP_CMUL,
        EQ_MULT_LCANCEL, ETA_AX, EXTENSION, FACT, FACT_NZ, FORALL_IN_GSPEC, FUN_EQ_THM,
        HAS_INTEGRAL_AFFINITY, HAS_REAL_INTEGRAL_SUBSET_LE, HAS_REAL_INTEGRAL_UNION,
        HAS_REAL_INTEGRAL_UNIQUE, IMAGE_LIFT_UNIV, IMP_CONJ, IN_ELIM_THM, IN_IMAGE,
        IN_INTER, IN_REAL_INTERVAL, IN_SING, IN_UNION, IN_UNIV, LE_0, LE_REFL,
        LIFT_CMUL, LIFT_DROP, MULT_AC, MULT_ASSOC, .. } := D.core1
  let { REALLIM_ADD, REALLIM_AT_NEGINFINITY, REALLIM_AT_POSINFINITY, REALLIM_CONST,
        REALLIM_RMUL, REALLIM_SEQUENTIALLY, REALLIM_TRANSFORM, REAL_ABS_0,
        REAL_ADD_RID, REAL_ADD_SYM, REAL_ARCH_SIMPLE, REAL_CONTINUOUS_ATREAL_COMPOSE,
        REAL_CONTINUOUS_AT_ID, REAL_CONTINUOUS_CONST, REAL_CONTINUOUS_RMUL,
        REAL_CONTINUOUS_SUB, REAL_INTEGRABLE_INTEGRAL, REAL_INTEGRABLE_ON_SUBINTERVAL,
        REAL_INTEGRABLE_ON_SUBINTERVAL_GEN, REAL_INTEGRABLE_RESTRICT_UNIV,
        REAL_INTEGRAL_POS, REAL_INTEGRAL_REFLECT_GEN, REAL_INTEGRAL_RESTRICT_UNIV,
        REAL_INV_MUL, REAL_LE_DIV2_EQ, REAL_LE_LDIV_EQ, REAL_LE_RDIV_EQ, REAL_LE_REFL,
        REAL_LT_IMP_LE, REAL_LT_INV, REAL_LT_MUL, REAL_MONOTONE_CONVERGENCE_INCREASING,
        REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LNEG, REAL_MUL_LZERO,
        REAL_MUL_RID, REAL_MUL_RINV, REAL_NEGLIGIBLE_SING, .. } := D.core2
  let { REAL_NEGLIGIBLE_SUBSET, REAL_NEG_0, REAL_NEG_LE0, REAL_NEG_NEG,
        REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_OF_NUM_MUL,
        REAL_OF_NUM_SUC, REAL_POS, REAL_POW_1, REAL_POW_2, REAL_POW_ADD, REAL_POW_DIV,
        REAL_POW_EQ_0, REAL_POW_ONE, REAL_SERIES_ADD, REAL_SERIES_LMUL, REAL_SUB_REFL,
        REAL_SUB_RZERO, REAL_SUMS_OFFSET_REV, REAL_SUMS_REINDEX, STD_NORMAL_CDF_BOUNDS,
        STD_NORMAL_CDF_CONTINUOUS, STD_NORMAL_CDF_INTERVAL, STD_NORMAL_CDF_MONO,
        STD_NORMAL_DENSITY_INTEGRABLE, STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE,
        STD_NORMAL_DENSITY_INTEGRAL, STD_NORMAL_DENSITY_NONNEG, STD_NORMAL_DENSITY_POS,
        STD_NORMAL_DENSITY_SYM, SUBSET, SUBSET_UNIV, SUM_CLAUSES_NUMSEG,
        SUM_SING_NUMSEG, VECTOR_ADD_LDISTRIB, VECTOR_MUL_ASSOC, VECTOR_MUL_RNEG,
        has_real_integral, is_realinterval, o_THM, real_bounded, real_div, real_ge,
        real_pow, std_normal_cdf, std_normal_density, .. } := D.core3
  let { NB_SERIES, NEG_BINOMIAL_PMF_SUMS, neg_binomial_pmf, .. } := BDistributions02
  -- @@SCOPE END

  let BINOM_KBINOM_IDENTITY ← prove
    r"!k r. 1 <= k /\ 1 <= r
         ==> k * binom(k + r - 1, k) = r * binom(k + r - 1, k - 1)"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"r - 1"), (← q r"k:num")] BINOM_FACT) THEN MP_TAC (← SPECL [(← q r"r:num"), (← q r"k - 1")] BINOM_FACT) THEN SUBGOAL_THEN (← q r"r - 1 + k = k + r - 1") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"r + (k - 1) = k + r - 1") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN REPEAT DISCH_TAC THEN SUBGOAL_THEN (← q r"FACT k = k * FACT(k - 1)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"k = SUC(k - 1)") (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL [ASM_ARITH_TAC, REWRITE_TAC [FACT]] THEN SUBGOAL_THEN (← q r"SUC(k - 1) = k") (fun th => REWRITE_TAC [th]) THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"FACT r = r * FACT(r - 1)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"r = SUC(r - 1)") (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL [ASM_ARITH_TAC, REWRITE_TAC [FACT]] THEN SUBGOAL_THEN (← q r"SUC(r - 1) = r") (fun th => REWRITE_TAC [th]) THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"FACT(r - 1) * FACT(k - 1) * (k * binom(k + r - 1, k)) =
     FACT(k + r - 1) /\
     FACT(r - 1) * FACT(k - 1) * (r * binom(k + r - 1, k - 1)) =
     FACT(k + r - 1)") MP_TAC THENL [CONJ_TAC THEN ASM_MESON_TAC [MULT_AC], ALL_TAC] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"FACT(r - 1) * (FACT(k - 1) * (k * binom(k + r - 1, k))) =
     FACT(r - 1) * (FACT(k - 1) * (r * binom(k + r - 1, k - 1)))") MP_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [EQ_MULT_LCANCEL, FACT_NZ])

  let NEG_BINOMIAL_MEAN_SERIES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"x + 1 = SUC x")
    let r2 ← ARITH_RULE (← q r"1 = 0 + 1")
    prove
      r"!r p. 1 <= r /\ &0 < p /\ p <= &1
           ==> ((\k. &k * neg_binomial_pmf r p k) real_sums &r * (&1 - p) / p)
               (from 0)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [neg_binomial_pmf] THEN MP_TAC (← SPECL [(← q r"\k. &k * &(binom (k + r - 1,k)) * p pow r * (&1 - p) pow k"), (← q r"&r * (&1 - p) / p"), (← q r"1"), (← q r"0")] REAL_SUMS_OFFSET_REV) THEN REWRITE_TAC [ARITH, SUM_SING_NUMSEG] THEN SUBGOAL_THEN (← q r"&0 * &(binom (0 + r - 1,0)) * p pow r * (&1 - p) pow 0 = &0") (fun th => REWRITE_TAC [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ADD_RID] THEN DISCH_TAC THEN FIRST_ASSUM (fun th => MATCH_MP_TAC th) THEN POP_ASSUM (fun (_ : thm) => ALL_TAC) THEN GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [r2] THEN REWRITE_TAC [(← GSYM (← SPEC (← q r"1") REAL_SUMS_REINDEX))] THEN SUBGOAL_THEN (← q r"!x:num. (x + 1) + r - 1 = x + r") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. &(x + 1) * &(binom (x + r,x + 1)) * p pow r * (&1 - p) pow (x + 1)) =
       (\x. &r * (&1 - p) * p pow r * (&(binom(x + r, x)) * (&1 - p) pow x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:num") THEN SUBGOAL_THEN (← q r"(x + 1) * binom(x + r, x + 1) = r * binom(x + r, x)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"x + 1"), (← q r"r:num")] BINOM_KBINOM_IDENTITY) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(x + 1) + r - 1 = x + r") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(x + 1) - 1 = x") (fun th => REWRITE_TAC [th]) THEN ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (ASSUME_TAC o (REWRITE_RULE [(← GSYM REAL_OF_NUM_MUL), (← GSYM REAL_OF_NUM_EQ)])) THEN ONCE_REWRITE_TAC [r1] THEN REWRITE_TAC [(← CONJUNCT2 real_pow), REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC [ADD1] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(&1 - p) < &1") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"r:num"), (← q r"&1 - p")] NB_SERIES) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&1 - (&1 - p) = p") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (MATCH_MP REAL_SERIES_LMUL)) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"&r * (&1 - p) * p pow r"))) THEN REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:num. &r * (&1 - p) * p pow r * &(binom (x + r,x)) * (&1 - p) pow x) =
       (\n. (&r * (&1 - p) * p pow r) * &(binom (n + r,n)) * (&1 - p) pow n)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&r * (&1 - p) / p = (&r * (&1 - p) * p pow r) * inv(p pow SUC r)") SUBST1_TAC THENL [REWRITE_TAC [real_div, real_pow, REAL_INV_MUL] THEN SUBGOAL_THEN (← q r"~(p = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(p pow r = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0, DE_MORGAN_THM] THEN DISJ1_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"p pow r * inv(p pow r) = &1") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_MUL_RINV], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN SUBGOAL_THEN (← q r"(((&r * (&1 - p)) * p pow r) * inv p) * inv (p pow r) =
                   ((&r * (&1 - p)) * inv p) * (p pow r * inv (p pow r))") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [REAL_MUL_RID], ASM_REWRITE_TAC []])

  let BINOM_KBINOM_IDENTITY2 ← prove
    r"!k r. 2 <= k /\ 1 <= r
         ==> k * (k - 1) * binom(k + r - 1, k) =
             r * (r + 1) * binom(k + r - 1, k - 2)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"k * binom(k + r - 1, k) = r * binom(k + r - 1, k - 1)") ASSUME_TAC THENL [MATCH_MP_TAC BINOM_KBINOM_IDENTITY THEN ASM_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"k - 1"), (← q r"r + 1")] BINOM_KBINOM_IDENTITY) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"k - 1 + (r + 1) - 1 = k + r - 1 /\ k - 1 - 1 = k - 2") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN REWRITE_TAC [MULT_ASSOC] THEN SUBGOAL_THEN (← q r"(k * (k - 1)) * binom(k + r - 1, k) =
                (k - 1) * (k * binom(k + r - 1, k))") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(k - 1) * r * binom(k + r - 1, k - 1) =
                r * ((k - 1) * binom(k + r - 1, k - 1))") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN ARITH_TAC)

  let NEG_BINOMIAL_SECOND_FACTORIAL_MOMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"2 = 0 + 2")
    prove
      r"!r p. 1 <= r /\ &0 < p /\ p <= &1
           ==> ((\k. &k * (&k - &1) * neg_binomial_pmf r p k) real_sums
                &r * (&r + &1) * ((&1 - p) / p) pow 2) (from 0)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [neg_binomial_pmf] THEN ABBREV_TAC (← q r"f = \k. &k * (&k - &1) * &(binom (k + r - 1,k)) *
               p pow r * (&1 - p) pow k") THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"&r * (&r + &1) * ((&1 - p) / p) pow 2"), (← q r"2"), (← q r"0")] REAL_SUMS_OFFSET_REV) THEN REWRITE_TAC [ARITH] THEN SUBGOAL_THEN (← q r"sum (0..1) f = &0") (fun th => REWRITE_TAC [th]) THENL [EXPAND_TAC "f" THEN REWRITE_TAC [(← ExceptT.mk (num_CONV (← q r"1"))), SUM_CLAUSES_NUMSEG, LE_0] THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ADD_RID] THEN DISCH_TAC THEN FIRST_ASSUM (fun th => MATCH_MP_TAC th) THEN POP_ASSUM (fun (_ : thm) => ALL_TAC) THEN EXPAND_TAC "f" THEN GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [r1] THEN REWRITE_TAC [(← GSYM (← SPEC (← q r"2") REAL_SUMS_REINDEX))] THEN SUBGOAL_THEN (← q r"!x:num. (x + 2) + r - 1 = x + r + 1") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:num. &(x + 2) - &1 = &(x + 1)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD)] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. &(x + 2) * &(x + 1) * &(binom (x + r + 1,x + 2)) *
            p pow r * (&1 - p) pow (x + 2)) =
       (\x. &r * (&r + &1) * (&1 - p) pow 2 * p pow r *
            (&(binom(x + (r + 1), x)) * (&1 - p) pow x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:num") THEN SUBGOAL_THEN (← q r"(x + 2) * (x + 1) * binom(x + r + 1, x + 2) =
                   r * (r + 1) * binom(x + r + 1, x)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"x + 2"), (← q r"r:num")] BINOM_KBINOM_IDENTITY2) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(x + 2) + r - 1 = x + r + 1") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(x + 2) - 1 = x + 1 /\ (x + 2) - 2 = x") (fun th => REWRITE_TAC [th]) THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(&1 - p) pow (x + 2) = (&1 - p) pow 2 * (&1 - p) pow x") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_POW_ADD)] THEN AP_TERM_TAC THEN ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (ASSUME_TAC o (REWRITE_RULE [(← GSYM REAL_OF_NUM_MUL), (← GSYM REAL_OF_NUM_EQ)])) THEN SUBGOAL_THEN (← q r"x + r + 1 = x + (r + 1)") (fun th => REWRITE_TAC [th]) THENL [ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&(r + 1) = &r + &1") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD)] THEN REAL_ARITH_TAC, ALL_TAC] THEN RULE_ASSUM_TAC (REWRITE_RULE [REAL_MUL_ASSOC]) THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(&1 - p) < &1") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"r + 1"), (← q r"&1 - p")] NB_SERIES) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&1 - (&1 - p) = p") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (MATCH_MP REAL_SERIES_LMUL)) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"&r * (&r + &1) * (&1 - p) pow 2 * p pow r"))) THEN REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:num. &r * (&r + &1) * (&1 - p) pow 2 * p pow r *
                &(binom (x + (r + 1),x)) * (&1 - p) pow x) =
       (\n. (&r * (&r + &1) * (&1 - p) pow 2 * p pow r) *
            &(binom (n + (r + 1),n)) * (&1 - p) pow n)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&r * (&r + &1) * ((&1 - p) / p) pow 2 =
       (&r * (&r + &1) * (&1 - p) pow 2 * p pow r) * inv (p pow SUC (r + 1))") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_DIV, real_div, REAL_MUL_ASSOC] THEN SUBGOAL_THEN (← q r"~(p = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(p pow r = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0, DE_MORGAN_THM] THEN DISJ1_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"SUC(r + 1) = 2 + r") (fun th => REWRITE_TAC [th]) THENL [ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_POW_ADD, REAL_INV_MUL] THEN SUBGOAL_THEN (← q r"p pow r * inv(p pow r) = &1") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_MUL_RINV], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN SUBGOAL_THEN (← q r"((((&r * (&r + &1)) * (&1 - p) pow 2) * p pow r) * inv (p pow 2)) *
        inv (p pow r) =
        (((&r * (&r + &1)) * (&1 - p) pow 2) * inv (p pow 2)) *
        (p pow r * inv(p pow r))") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [REAL_MUL_RID], ASM_REWRITE_TAC []])

  let NEG_BINOMIAL_VARIANCE_SERIES ← prove
    r"!r p. 1 <= r /\ &0 < p /\ p <= &1
         ==> ((\k. (&k - &r * (&1 - p) / p) pow 2 * neg_binomial_pmf r p k)
              real_sums &r * (&1 - p) / p pow 2) (from 0)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(p = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k * (&k - &1) * neg_binomial_pmf r p k) real_sums
     &r * (&r + &1) * ((&1 - p) / p) pow 2) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [NEG_BINOMIAL_SECOND_FACTORIAL_MOMENT], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k * neg_binomial_pmf r p k) real_sums &r * (&1 - p) / p)
     (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [NEG_BINOMIAL_MEAN_SERIES], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. neg_binomial_pmf r p k) real_sums &1) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [NEG_BINOMIAL_PMF_SUMS], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. (-- &2 * &r * (&1 - p) / p) * &k * neg_binomial_pmf r p k)
      real_sums (-- &2 * &r * (&1 - p) / p) * &r * (&1 - p) / p)
     (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. (&r * (&1 - p) / p) pow 2 * neg_binomial_pmf r p k) real_sums
     (&r * (&1 - p) / p) pow 2 * &1) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k * (&k - &1) * neg_binomial_pmf r p k +
           &k * neg_binomial_pmf r p k) real_sums
     &r * (&r + &1) * ((&1 - p) / p) pow 2 + &r * (&1 - p) / p)
     (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. (&k * (&k - &1) * neg_binomial_pmf r p k +
            &k * neg_binomial_pmf r p k) +
           (-- &2 * &r * (&1 - p) / p) * &k * neg_binomial_pmf r p k)
      real_sums
     (&r * (&r + &1) * ((&1 - p) / p) pow 2 + &r * (&1 - p) / p) +
     (-- &2 * &r * (&1 - p) / p) * &r * (&1 - p) / p) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. ((&k * (&k - &1) * neg_binomial_pmf r p k +
             &k * neg_binomial_pmf r p k) +
            (-- &2 * &r * (&1 - p) / p) * &k * neg_binomial_pmf r p k) +
           (&r * (&1 - p) / p) pow 2 * neg_binomial_pmf r p k) real_sums
     ((&r * (&r + &1) * ((&1 - p) / p) pow 2 + &r * (&1 - p) / p) +
      (-- &2 * &r * (&1 - p) / p) * &r * (&1 - p) / p) +
     (&r * (&1 - p) / p) pow 2 * &1) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\k. (&k - &r * (&1 - p) / p) pow 2 * neg_binomial_pmf r p k) =
     (\k. ((&k * (&k - &1) * neg_binomial_pmf r p k +
             &k * neg_binomial_pmf r p k) +
            (-- &2 * &r * (&1 - p) / p) * &k * neg_binomial_pmf r p k) +
           (&r * (&1 - p) / p) pow 2 * neg_binomial_pmf r p k)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&r * (&1 - p) / p pow 2 =
     ((&r * (&r + &1) * ((&1 - p) / p) pow 2 + &r * (&1 - p) / p) +
      (-- &2 * &r * (&1 - p) / p) * &r * (&1 - p) / p) +
     (&r * (&1 - p) / p) pow 2 * &1") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"~(p = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN ASM_REWRITE_TAC [])

  let STD_NORMAL_CDF_COMPLEMENT ← prove
    r"!x. std_normal_cdf(--x) + std_normal_cdf x = &1"
    (GEN_TAC THEN REWRITE_TAC [std_normal_cdf] THEN SUBGOAL_THEN (← q r"real_integral {t | t <= --x} std_normal_density =
     real_integral {t:real | x <= t} std_normal_density") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\t. std_normal_density(--t)) = std_normal_density") ASSUME_TAC THENL [REWRITE_TAC [FUN_EQ_THM, STD_NORMAL_DENSITY_SYM], ALL_TAC] THEN FIRST_X_ASSUM (fun th => tactic_of do pure (GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [(← GSYM th)])) THEN REWRITE_TAC [REAL_INTEGRAL_REFLECT_GEN] THEN SUBGOAL_THEN (← q r"IMAGE ((--):real->real) {t | t <= --x} = {t:real | x <= t}") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:real") THEN EQ_TAC THEN STRIP_TAC THENL [ASM_REAL_ARITH_TAC, EXISTS_TAC (← q r"--y:real") THEN ASM_REAL_ARITH_TAC], MATCH_MP_TAC (← ISPEC (← q r"std_normal_density") HAS_REAL_INTEGRAL_UNIQUE) THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRAL] THEN SUBGOAL_THEN (← q r"(:real) = {t:real | t <= x} UNION {t | x <= t}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_UNIV, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE], MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE, SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC (← q r"{x:real}") THEN REWRITE_TAC [REAL_NEGLIGIBLE_SING, SUBSET, IN_INTER, IN_ELIM_THM, IN_SING] THEN REAL_ARITH_TAC]])

  let STD_NORMAL_CDF_ZERO ← prove
    r"std_normal_cdf(&0) = &1 / &2"
    (MP_TAC (← SPEC (← q r"&0") STD_NORMAL_CDF_COMPLEMENT) THEN REWRITE_TAC [REAL_NEG_0] THEN REAL_ARITH_TAC)

  let STD_NORMAL_INTEGRAL_INTERVAL_TENDS_1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &1 ==> abs x <= &1")
    prove
      r"((\n. real_integral (real_interval[-- &n, &n]) std_normal_density)
     ---> &1) sequentially"
      (SUBGOAL_THEN (← q r"real_integral (:real) std_normal_density = &1") ASSUME_TAC THENL [MATCH_MP_TAC (← ISPEC (← q r"std_normal_density") HAS_REAL_INTEGRAL_UNIQUE) THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRAL] THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\n. real_integral (real_interval[-- &n, &n]) std_normal_density) =
       (\n. real_integral (:real)
         (\x. if x IN real_interval[-- &n, &n]
              then std_normal_density x else &0))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_INTEGRAL_RESTRICT_UNIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 = real_integral (:real) std_normal_density") SUBST1_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\k:num. \x:real. if x IN real_interval[-- &k, &k]
                         then std_normal_density x else &0"), (← q r"std_normal_density"), (← q r"(:real)")] REAL_MONOTONE_CONVERGENCE_INCREASING) THEN ANTS_TAC THENL [REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN REWRITE_TAC [REAL_INTEGRABLE_RESTRICT_UNIV] THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE, SUBSET_UNIV], REPEAT GEN_TAC THEN REWRITE_TAC [IN_UNIV] THEN COND_CASES_TAC THENL [SUBGOAL_THEN (← q r"x IN real_interval[-- &(SUC k), &(SUC k)]") (fun th => REWRITE_TAC [th]) THENL [FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC [IN_REAL_INTERVAL, (← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC, REAL_ARITH_TAC], COND_CASES_TAC THEN REWRITE_TAC [STD_NORMAL_DENSITY_NONNEG, REAL_LE_REFL]], X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [IN_UNIV] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"abs(x:real)") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"x IN real_interval[-- &n, &n]") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [IN_REAL_INTERVAL] THEN UNDISCH_TAC (← q r"abs(x:real) <= &N") THEN UNDISCH_TAC (← q r"N <= n:num") THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_LE)] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_0] THEN ASM_REWRITE_TAC []], REWRITE_TAC [real_bounded, FORALL_IN_GSPEC, IN_UNIV] THEN EXISTS_TAC (← q r"&1") THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_POS THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE, SUBSET_UNIV], REWRITE_TAC [IN_REAL_INTERVAL, STD_NORMAL_DENSITY_NONNEG]], MP_TAC (← ISPECL [(← q r"std_normal_density"), (← q r"real_interval[-- &k, &k]"), (← q r"(:real)"), (← q r"real_integral (real_interval[-- &k, &k])
                         std_normal_density"), (← q r"&1")] HAS_REAL_INTEGRAL_SUBSET_LE) THEN REWRITE_TAC [SUBSET_UNIV, STD_NORMAL_DENSITY_INTEGRAL, IN_UNIV, STD_NORMAL_DENSITY_NONNEG] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE, SUBSET_UNIV]]], DISCH_THEN (MP_TAC o CONJUNCT2) THEN REWRITE_TAC [REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] REALLIM_TRANSFORM) THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_0] THEN ASM_REWRITE_TAC []])

  let STD_NORMAL_CDF_SEQ_TENDS_1 ← prove
    r"((\n. std_normal_cdf(&n)) ---> &1) sequentially"
    (SUBGOAL_THEN (← q r"!n:num. real_integral (real_interval[-- &n, &n]) std_normal_density =
             &2 * std_normal_cdf(&n) - &1") ASSUME_TAC THENL [X_GEN_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"-- &n <= &n:real") ASSUME_TAC THENL [REWRITE_TAC [REAL_NEG_LE0, REAL_POS], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"-- &n:real"), (← q r"&n:real")] STD_NORMAL_CDF_INTERVAL) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"&n:real") STD_NORMAL_CDF_COMPLEMENT) THEN REWRITE_TAC [REAL_NEG_NEG] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\n. std_normal_cdf(&n)) =
     (\n. (real_integral (real_interval[-- &n, &n]) std_normal_density + &1)
          * inv(&2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 = (&1 + &1) * inv(&2)") (fun th => GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [th]) THENL [CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC REALLIM_RMUL THEN MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC [STD_NORMAL_INTEGRAL_INTERVAL_TENDS_1, REALLIM_CONST])

  let STD_NORMAL_CDF_LIMIT_POS ← prove
    r"(std_normal_cdf ---> &1) at_posinfinity"
    (REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC STD_NORMAL_CDF_SEQ_TENDS_1 THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"&N") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x:real") STD_NORMAL_CDF_BOUNDS) THEN MP_TAC (← SPECL [(← q r"&N:real"), (← q r"x:real")] STD_NORMAL_CDF_MONO) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC [LE_REFL] THEN REAL_ARITH_TAC)

  let STD_NORMAL_CDF_LIMIT_NEG ← prove
    r"(std_normal_cdf ---> &0) at_neginfinity"
    (REWRITE_TAC [REALLIM_AT_NEGINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC STD_NORMAL_CDF_LIMIT_POS THEN REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN EXISTS_TAC (← q r"--b:real") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"--x:real") STD_NORMAL_CDF_COMPLEMENT) THEN REWRITE_TAC [REAL_NEG_NEG] THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x:real") STD_NORMAL_CDF_BOUNDS) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"--x:real"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let normal_density ← new_definition
    r"normal_density (mu:real) (sigma:real) (x:real) =
   inv(sigma * sqrt(&2 * pi)) *
   exp(--((x - mu) pow 2 / (&2 * sigma pow 2)))"

  let normal_cdf ← new_definition
    r"normal_cdf (mu:real) (sigma:real) (x:real) =
   std_normal_cdf((x - mu) / sigma)"

  let NORMAL_DENSITY_STANDARDIZE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(s = &0) ==> inv(s) * inv(sqrt(&2 * pi)) = inv(s * sqrt(&2 * pi))")
    let r2 ← REAL_FIELD (← q r"~(s = &0) ==>
      (x - mu) pow 2 / s pow 2 / &2 =
      (x - mu) pow 2 / (&2 * s pow 2)")
    prove
      r"!mu sigma x. &0 < sigma ==>
      normal_density mu sigma x =
      inv(sigma) * std_normal_density((x - mu) / sigma)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [normal_density, std_normal_density] THEN SUBGOAL_THEN (← q r"~(sigma = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(sigma pow 2 = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_EQ_0] THEN ASM_REWRITE_TAC [ARITH], ALL_TAC] THEN SUBGOAL_THEN (← q r"((x - mu) / sigma) pow 2 / &2 = (x - mu) pow 2 / (&2 * sigma pow 2)") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_DIV] THEN ASM_SIMP_TAC [r2], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC [r1])

  let NORMAL_DENSITY_STANDARD ← prove
    r"!x. normal_density (&0) (&1) x = std_normal_density x"
    (GEN_TAC THEN REWRITE_TAC [normal_density, std_normal_density] THEN REWRITE_TAC [REAL_SUB_RZERO, REAL_MUL_LID, REAL_POW_ONE, REAL_MUL_RID])

  let NORMAL_CDF_STANDARD ← prove
    r"!x. normal_cdf (&0) (&1) x = std_normal_cdf x"
    (GEN_TAC THEN REWRITE_TAC [normal_cdf] THEN AP_TERM_TAC THEN REAL_ARITH_TAC)

  let NORMAL_DENSITY_POS ← prove
    r"!mu sigma x. &0 < sigma ==> &0 < normal_density mu sigma x"
    (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [NORMAL_DENSITY_STANDARDIZE] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC [STD_NORMAL_DENSITY_POS] THEN MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC)

  let NORMAL_DENSITY_NONNEG ← prove
    r"!mu sigma x. &0 < sigma ==> &0 <= normal_density mu sigma x"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC [NORMAL_DENSITY_POS])

  let NORMAL_DENSITY_SYM ← prove
    r"!mu sigma x. normal_density mu sigma (mu + x) =
                normal_density mu sigma (mu - x)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [normal_density] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC)

  let NORMAL_CDF_BOUNDS ← prove
    r"!mu sigma x. &0 < sigma ==>
    &0 <= normal_cdf mu sigma x /\ normal_cdf mu sigma x <= &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [normal_cdf] THEN MP_TAC (← ISPEC (← q r"(x - mu:real) / sigma") STD_NORMAL_CDF_BOUNDS) THEN REAL_ARITH_TAC)

  let NORMAL_CDF_MONO ← prove
    r"!mu sigma x y. &0 < sigma /\ x <= y ==>
    normal_cdf mu sigma x <= normal_cdf mu sigma y"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [normal_cdf] THEN MATCH_MP_TAC STD_NORMAL_CDF_MONO THEN ASM_SIMP_TAC [REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC)

  let NORMAL_CDF_CONTINUOUS ← prove
    r"!mu sigma x. &0 < sigma ==>
    normal_cdf mu sigma real_continuous atreal x"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"normal_cdf mu sigma =
    std_normal_cdf o (\t. (t - mu) / sigma)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM, normal_cdf], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN CONJ_TAC THENL [REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_RMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_CONST, REAL_CONTINUOUS_AT_ID], REWRITE_TAC [STD_NORMAL_CDF_CONTINUOUS]])

  let NORMAL_CDF_COMPLEMENT ← prove
    r"!mu sigma x. &0 < sigma ==>
    normal_cdf mu sigma (mu - x) + normal_cdf mu sigma (mu + x) = &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [normal_cdf, real_div] THEN SUBGOAL_THEN (← q r"(mu - x - mu:real) * inv sigma = --(x * inv sigma)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"mu - x - mu:real = --x") SUBST1_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_LNEG]], ALL_TAC] THEN SUBGOAL_THEN (← q r"((mu + x) - mu:real) * inv sigma = x * inv sigma") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(mu + x) - mu:real = x") SUBST1_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC []], REWRITE_TAC [(← GSYM real_div), STD_NORMAL_CDF_COMPLEMENT]])

  let NORMAL_CDF_MEAN ← prove
    r"!mu sigma. &0 < sigma ==>
    normal_cdf mu sigma mu = &1 / &2"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [normal_cdf] THEN SUBGOAL_THEN (← q r"(mu - mu:real) / sigma = &0") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_SUB_REFL, REAL_MUL_LZERO], REWRITE_TAC [STD_NORMAL_CDF_ZERO]])

  let NORMAL_CDF_LIMIT_POS ← prove
    r"!mu sigma. &0 < sigma ==>
    (normal_cdf mu sigma ---> &1) at_posinfinity"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"normal_cdf mu sigma = (\x. std_normal_cdf((x - mu) / sigma))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, normal_cdf], ALL_TAC] THEN REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC STD_NORMAL_CDF_LIMIT_POS THEN REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN EXISTS_TAC (← q r"mu + sigma * b:real") THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(y - mu:real) / sigma"))) THEN ANTS_TAC THENL [REWRITE_TAC [real_ge] THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN UNDISCH_TAC (← q r"y >= mu + sigma * b") THEN REWRITE_TAC [real_ge] THEN REAL_ARITH_TAC, REWRITE_TAC []])

  let NORMAL_CDF_LIMIT_NEG ← prove
    r"!mu sigma. &0 < sigma ==>
    (normal_cdf mu sigma ---> &0) at_neginfinity"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"normal_cdf mu sigma = (\x. std_normal_cdf((x - mu) / sigma))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, normal_cdf], ALL_TAC] THEN REWRITE_TAC [REALLIM_AT_NEGINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC STD_NORMAL_CDF_LIMIT_NEG THEN REWRITE_TAC [REALLIM_AT_NEGINFINITY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN EXISTS_TAC (← q r"mu + sigma * b:real") THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(y - mu:real) / sigma"))) THEN ANTS_TAC THENL [ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN UNDISCH_TAC (← q r"y <= mu + sigma * b") THEN REAL_ARITH_TAC, REWRITE_TAC []])

  let HAS_REAL_INTEGRAL_AFFINITY_UNIV ← prove
    r"!f i m c. (f has_real_integral i) (:real) /\ ~(m = &0) ==>
    ((\x. f(m * x + c)) has_real_integral (inv(abs m) * i)) (:real)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [has_real_integral, IMAGE_LIFT_UNIV] THEN REWRITE_TAC [LIFT_CMUL, DIMINDEX_1, REAL_POW_1] THEN SUBGOAL_THEN (← q r"lift o (\x. f(m * x + c)) o drop =
     (\x:real^1. (lift o f o drop) (m % x + lift c))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM, DROP_ADD, DROP_CMUL, LIFT_DROP], ALL_TAC] THEN SUBGOAL_THEN (← q r"(:real^1) = IMAGE (\x. inv m % x + --(inv m % lift c)) (:real^1)") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNIV, IN_IMAGE] THEN X_GEN_TAC (← q r"y:real^1") THEN EXISTS_TAC (← q r"m % y + lift c:real^1") THEN REWRITE_TAC [VECTOR_ADD_LDISTRIB, VECTOR_MUL_ASSOC, VECTOR_MUL_RNEG] THEN ASM_SIMP_TAC [REAL_MUL_LINV] THEN VECTOR_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"lift o (f:real->real) o drop"), (← q r"lift i:real^1"), (← q r"(:real^1)"), (← q r"m:real"), (← q r"lift c:real^1")] HAS_INTEGRAL_AFFINITY) THEN ASM_REWRITE_TAC [DIMINDEX_1, REAL_POW_1] THEN DISCH_THEN MATCH_MP_TAC THEN UNDISCH_TAC (← q r"(f has_real_integral i) (:real)") THEN REWRITE_TAC [has_real_integral, IMAGE_LIFT_UNIV])

  -- @@RETURN BEGIN
  return { BINOM_KBINOM_IDENTITY, NEG_BINOMIAL_MEAN_SERIES, BINOM_KBINOM_IDENTITY2,
           NEG_BINOMIAL_SECOND_FACTORIAL_MOMENT, NEG_BINOMIAL_VARIANCE_SERIES,
           STD_NORMAL_CDF_COMPLEMENT, STD_NORMAL_CDF_ZERO,
           STD_NORMAL_INTEGRAL_INTERVAL_TENDS_1, STD_NORMAL_CDF_SEQ_TENDS_1,
           STD_NORMAL_CDF_LIMIT_POS, STD_NORMAL_CDF_LIMIT_NEG, normal_density,
           normal_cdf, NORMAL_DENSITY_STANDARDIZE, NORMAL_DENSITY_STANDARD,
           NORMAL_CDF_STANDARD, NORMAL_DENSITY_POS, NORMAL_DENSITY_NONNEG,
           NORMAL_DENSITY_SYM, NORMAL_CDF_BOUNDS, NORMAL_CDF_MONO, NORMAL_CDF_CONTINUOUS,
           NORMAL_CDF_COMPLEMENT, NORMAL_CDF_MEAN, NORMAL_CDF_LIMIT_POS,
           NORMAL_CDF_LIMIT_NEG, HAS_REAL_INTEGRAL_AFFINITY_UNIV }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- distributions.ml phrases from line 2292 to 3010                        -/
/- ---------------------------------------------------------------------- -/

structure Distributions04 where
  -- @@FIELDS
  NORMAL_DENSITY_INTEGRAL : thm
  NORMAL_DENSITY_INTEGRABLE : thm
  NORMAL_MEAN_HELPER : thm
  NORMAL_MEAN : thm
  NORMAL_MEAN_INTEGRAL : thm
  NORMAL_VARIANCE : thm
  NORMAL_VARIANCE_INTEGRAL : thm
  exponential_density : thm
  EXPONENTIAL_DENSITY_NONNEG : thm
  EXPONENTIAL_DENSITY_POS : thm
  EXPONENTIAL_DENSITY_ZERO : thm
  EXPONENTIAL_HAS_REAL_DERIVATIVE : thm
  EXPONENTIAL_HAS_REAL_DERIVATIVE_WITHIN : thm
  EXPONENTIAL_INTEGRAL_INTERVAL : thm
  EXPONENTIAL_REAL_CONTINUOUS : thm
  EXPONENTIAL_INTEGRABLE_INTERVAL : thm
  EXPONENTIAL_LIMIT_POSINFINITY : thm
  EXPONENTIAL_INTEGRAL_SEQ_TENDS_1 : thm
  EXPONENTIAL_DENSITY_INTEGRAL : thm
  exponential_cdf : thm
  EXPONENTIAL_CDF_ZERO : thm
  EXPONENTIAL_CDF_NONNEG : thm
  EXPONENTIAL_CDF_LE_1 : thm
  EXPONENTIAL_MEMORYLESS : thm
  REAL_EXP_QUADRATIC_BOUND : thm
  EXPONENTIAL_LINEAR_DECAY_SEQ : thm
  EXPONENTIAL_MEAN_ANTIDERIV : thm
  EXPONENTIAL_MEAN_INTEGRAL_INTERVAL : thm
  EXPONENTIAL_MEAN_SEQ_TENDS : thm
  EXPONENTIAL_MEAN : thm
  EXPONENTIAL_MEAN_INTEGRAL : thm
  EXPONENTIAL_QUADRATIC_DECAY_SEQ : thm
  EXPONENTIAL_PRODUCT_DECAY_SEQ : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupDistributions04 [HolBase] (D : DistributionsDeps) (BDistributions02 : Distributions02) (BDistributions03 : Distributions03) :
    ExceptT String IO Distributions04 := do
  -- @@SCOPE BEGIN
  let { ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_DIFF_TAC,
        REAL_FIELD, new_definition, .. } := D
  let { FORALL_IN_GSPEC, FUN_EQ_THM, HAS_REAL_DERIVATIVE_ATREAL_WITHIN,
        HAS_REAL_INTEGRAL_ADD, HAS_REAL_INTEGRAL_INTEGRABLE,
        HAS_REAL_INTEGRAL_INTEGRAL, HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_POS,
        HAS_REAL_INTEGRAL_RESTRICT_UNIV, IN_ELIM_THM, IN_REAL_INTERVAL, IN_UNIV, .. } := D.core1
  let { REALLIM_ADD, REALLIM_AT_POSINFINITY, REALLIM_CONST, REALLIM_NULL_LMUL,
        REALLIM_POSINFINITY_SEQUENTIALLY, REALLIM_SEQUENTIALLY, REALLIM_SUB,
        REALLIM_UNIQUE, REAL_ABS_INV, REAL_ABS_NUM, REAL_ABS_REFL, REAL_ADD_ASSOC,
        REAL_ADD_LID, REAL_ADD_RDISTRIB, REAL_ADD_RID, REAL_ARCH_SIMPLE,
        REAL_CONTINUOUS_ON_COMPOSE, REAL_CONTINUOUS_ON_EXP, REAL_CONTINUOUS_ON_ID,
        REAL_CONTINUOUS_ON_LMUL, REAL_DIV_LMUL, REAL_EXP_0, REAL_EXP_ADD,
        REAL_EXP_LE_X, REAL_EXP_MONO_LE, REAL_EXP_MONO_LT, REAL_EXP_N, REAL_EXP_NEG,
        REAL_EXP_POS_LE, REAL_EXP_POS_LT, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,
        REAL_INTEGRAL_UNIQUE, REAL_INV_EQ_0, REAL_INV_INV, REAL_LET_TRANS, REAL_LE_ADD,
        REAL_LE_INV, REAL_LE_INV2, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2,
        REAL_LE_REFL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_IMP_LE, REAL_LT_IMP_NZ,
        REAL_LT_INV, REAL_LT_INV2, REAL_LT_MUL, REAL_LT_TRANS,
        REAL_MONOTONE_CONVERGENCE_INCREASING, REAL_MUL_AC, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LNEG, REAL_MUL_LZERO, REAL_MUL_RID,
        REAL_MUL_RNEG, REAL_MUL_RZERO, .. } := D.core2
  let { REAL_NEG_0, REAL_NEG_NEG, REAL_OF_NUM_LE, REAL_OF_NUM_SUC, REAL_POS,
        REAL_POW_1, REAL_POW_2, REAL_POW_DIV, REAL_SUB_REFL, REAL_SUB_RZERO,
        STD_NORMAL_DENSITY_INTEGRAL, STD_NORMAL_MEAN_ZERO, STD_NORMAL_SECOND_MOMENT,
        TRIVIAL_LIMIT_SEQUENTIALLY, o_THM, real_abs, real_bounded, real_div, real_ge,
        real_integrable_on, .. } := D.core3
  let { REALLIM_POW_TIMES_POWN, .. } := BDistributions02
  let { HAS_REAL_INTEGRAL_AFFINITY_UNIV, NORMAL_DENSITY_STANDARDIZE, .. } := BDistributions03
  -- @@SCOPE END

  let NORMAL_DENSITY_INTEGRAL ← prove
    r"!mu sigma. &0 < sigma ==>
    (normal_density mu sigma has_real_integral &1) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(sigma = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"normal_density mu sigma =
     (\x. inv sigma * std_normal_density ((x - mu) / sigma))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN ASM_SIMP_TAC [NORMAL_DENSITY_STANDARDIZE], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. inv sigma * std_normal_density ((x - mu) / sigma)) =
     (\x. inv sigma * std_normal_density (inv sigma * x + --(mu / sigma)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real") THEN AP_TERM_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 = inv(sigma) * sigma") SUBST1_TAC THENL [ASM_SIMP_TAC [REAL_MUL_LINV], ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MP_TAC (← ISPECL [(← q r"std_normal_density"), (← q r"&1"), (← q r"inv(sigma):real"), (← q r"--(mu / sigma):real")] HAS_REAL_INTEGRAL_AFFINITY_UNIV) THEN ASM_SIMP_TAC [REAL_INV_EQ_0, STD_NORMAL_DENSITY_INTEGRAL] THEN REWRITE_TAC [REAL_MUL_RID, REAL_ABS_INV] THEN ASM_SIMP_TAC [REAL_ABS_REFL, REAL_LT_IMP_LE, REAL_INV_INV] THEN SUBGOAL_THEN (← q r"abs sigma = sigma") (fun th => REWRITE_TAC [th]) THEN ASM_REAL_ARITH_TAC)

  let NORMAL_DENSITY_INTEGRABLE ← prove
    r"!mu sigma. &0 < sigma ==>
    normal_density mu sigma real_integrable_on (:real)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"&1") THEN ASM_SIMP_TAC [NORMAL_DENSITY_INTEGRAL])

  let NORMAL_MEAN_HELPER ← prove
    r"!mu sigma. &0 < sigma ==>
    ((\t. (mu + sigma * t) * std_normal_density t) has_real_integral mu)
    (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"((\t. mu * std_normal_density t) has_real_integral mu * &1) (:real) /\
     ((\t. sigma * (t * std_normal_density t)) has_real_integral sigma * &0)
     (:real)") (fun th => tactic_of do pure (MP_TAC (← MATCH_MP HAS_REAL_INTEGRAL_ADD th))) THENL [CONJ_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRAL, STD_NORMAL_MEAN_ZERO], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO, REAL_ADD_RID] THEN SUBGOAL_THEN (← q r"(\x:real. mu * std_normal_density x + sigma * x * std_normal_density x) =
     (\t. (mu + sigma * t) * std_normal_density t)") (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC)

  let NORMAL_MEAN ← prove
    r"!mu sigma. &0 < sigma ==>
    ((\x. x * normal_density mu sigma x) has_real_integral mu) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(sigma = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(inv sigma = &0)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_INV_EQ_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. x * normal_density mu sigma x) =
     (\x. inv(sigma) * (x * std_normal_density((x - mu) / sigma)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real") THEN ASM_SIMP_TAC [NORMAL_DENSITY_STANDARDIZE] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. x * std_normal_density((x - mu) / sigma)) has_real_integral
      sigma * mu) (:real)") (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"inv(sigma):real") (← MATCH_MP HAS_REAL_INTEGRAL_LMUL th)))) THENL [MP_TAC (← SPECL [(← q r"mu:real"), (← q r"sigma:real")] NORMAL_MEAN_HELPER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\t:real. (mu + sigma * t) * std_normal_density t"), (← q r"mu:real"), (← q r"inv(sigma):real"), (← q r"--(mu / sigma):real")] HAS_REAL_INTEGRAL_AFFINITY_UNIV) THEN ASM_SIMP_TAC [REAL_INV_EQ_0] THEN SUBGOAL_THEN (← q r"!x:real. mu + sigma * (inv sigma * x + --(mu / sigma)) = x") (fun th => REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:real. inv sigma * x + --(mu / sigma) = (x - mu) / sigma") (fun th => REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv (abs (inv sigma)) * mu = sigma * mu") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [REAL_ABS_INV] THEN SUBGOAL_THEN (← q r"abs sigma = sigma") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ASM_SIMP_TAC [REAL_INV_INV, REAL_MUL_LID]], SUBGOAL_THEN (← q r"inv sigma * (sigma * mu) = mu:real") (fun th => REWRITE_TAC [th]) THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD])

  let NORMAL_MEAN_INTEGRAL ← prove
    r"!mu sigma. &0 < sigma ==>
    real_integral (:real) (\x. x * normal_density mu sigma x) = mu"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_SIMP_TAC [NORMAL_MEAN])

  let NORMAL_VARIANCE ← prove
    r"!mu sigma. &0 < sigma ==>
    ((\x. (x - mu) pow 2 * normal_density mu sigma x) has_real_integral
     sigma pow 2) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(sigma = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(inv sigma = &0)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_INV_EQ_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. (x - mu) pow 2 * normal_density mu sigma x) =
     (\x. sigma pow 2 * (((x - mu) / sigma) pow 2 *
          (inv sigma * std_normal_density((x - mu) / sigma))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real") THEN ASM_SIMP_TAC [NORMAL_DENSITY_STANDARDIZE, REAL_POW_DIV] THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN SUBGOAL_THEN (← q r"(\x. ((x - mu) / sigma) pow 2 *
          inv sigma * std_normal_density ((x - mu) / sigma)) =
     (\x. inv sigma * (((x - mu) / sigma) pow 2 *
          std_normal_density ((x - mu) / sigma)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 = inv sigma * sigma") SUBST1_TAC THENL [ASM_SIMP_TAC [REAL_MUL_LINV], ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MP_TAC (← ISPECL [(← q r"\t:real. t pow 2 * std_normal_density t"), (← q r"&1"), (← q r"inv(sigma):real"), (← q r"--(mu / sigma):real")] HAS_REAL_INTEGRAL_AFFINITY_UNIV) THEN ASM_SIMP_TAC [REAL_INV_EQ_0, STD_NORMAL_SECOND_MOMENT] THEN SUBGOAL_THEN (← q r"!x:real. inv sigma * x + --(mu / sigma) = (x - mu) / sigma") (fun th => REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv (abs (inv sigma)) * &1 = sigma") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [REAL_MUL_RID, REAL_ABS_INV] THEN SUBGOAL_THEN (← q r"abs sigma = sigma") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ASM_SIMP_TAC [REAL_INV_INV]])

  let NORMAL_VARIANCE_INTEGRAL ← prove
    r"!mu sigma. &0 < sigma ==>
    real_integral (:real) (\x. (x - mu) pow 2 * normal_density mu sigma x) =
    sigma pow 2"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_SIMP_TAC [NORMAL_VARIANCE])

  let exponential_density ← new_definition
    r"exponential_density (l:real) (x:real) =
   if &0 <= x then l * exp(--l * x) else &0"

  let EXPONENTIAL_DENSITY_NONNEG ← prove
    r"!l x. &0 < l ==> &0 <= exponential_density l x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [exponential_density] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC)

  let EXPONENTIAL_DENSITY_POS ← prove
    r"!l x. &0 < l /\ &0 < x ==> &0 < exponential_density l x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [exponential_density] THEN SUBGOAL_THEN (← q r"&0 <= x") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [REAL_EXP_POS_LT])

  let EXPONENTIAL_DENSITY_ZERO ← prove
    r"!l. exponential_density l (&0) = l"
    (GEN_TAC THEN REWRITE_TAC [exponential_density, REAL_LE_REFL] THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_NEG_0, REAL_EXP_0, REAL_MUL_RID])

  let EXPONENTIAL_HAS_REAL_DERIVATIVE ← prove
    r"!l x. ((\x. --exp(--l * x)) has_real_derivative l * exp(--l * x))
         (atreal x)"
    (REPEAT GEN_TAC THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC)

  let EXPONENTIAL_HAS_REAL_DERIVATIVE_WITHIN ← prove
    r"!l x s. ((\x. --exp(--l * x)) has_real_derivative l * exp(--l * x))
            (atreal x within s)"
    (REPEAT GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REWRITE_TAC [EXPONENTIAL_HAS_REAL_DERIVATIVE])

  let EXPONENTIAL_INTEGRAL_INTERVAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"--exp(--l * a) - --(&1) = &1 - exp(--l * a)")
    prove
      r"!l a. &0 <= a ==>
     ((\x. l * exp(--l * x)) has_real_integral (&1 - exp(--l * a)))
     (real_interval[&0,a])"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\x:real. --exp(--l * x)"), (← q r"\x:real. l * exp(--l * x)"), (← q r"&0"), (← q r"a:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [EXPONENTIAL_HAS_REAL_DERIVATIVE_WITHIN], REWRITE_TAC [REAL_MUL_RZERO, REAL_NEG_0, REAL_EXP_0] THEN REWRITE_TAC [r1]])

  let EXPONENTIAL_REAL_CONTINUOUS ← prove
    r"!l. (\x. l * exp(--l * x)) real_continuous_on (:real)"
    (GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN SUBGOAL_THEN (← q r"(\x:real. exp(--l * x)) = (exp o (\x. --l * x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC [REAL_CONTINUOUS_ON_EXP] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID])

  let EXPONENTIAL_INTEGRABLE_INTERVAL ← prove
    r"!l a. &0 <= a ==>
   (\x. l * exp(--l * x)) real_integrable_on real_interval[&0,a]"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"&1 - exp(--l * a)") THEN ASM_SIMP_TAC [EXPONENTIAL_INTEGRAL_INTERVAL])

  let EXPONENTIAL_LIMIT_POSINFINITY ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"--l * a = --(l * a:real)")
    prove
      r"!l. &0 < l ==> ((\a. exp(--l * a)) ---> &0) at_posinfinity"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"(&1 / e + &1) / l:real") THEN X_GEN_TAC (← q r"a:real") THEN DISCH_TAC THEN REWRITE_TAC [REAL_SUB_RZERO, real_abs, REAL_EXP_POS_LE] THEN SUBGOAL_THEN (← q r"inv e < l * a") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"inv e < l * ((&1 / e + &1) / l)") MP_TAC THENL [ASM_SIMP_TAC [REAL_DIV_LMUL, REAL_LT_IMP_NZ] THEN REWRITE_TAC [real_div, REAL_MUL_LID] THEN REAL_ARITH_TAC, DISCH_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"l * ((&1 / e + &1) / l):real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [(← GSYM real_ge)] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < l * a") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"inv e:real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"l * a < exp(l * a)") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"l * a:real") REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(l * a):real") THEN CONJ_TAC THENL [ONCE_REWRITE_TAC [r1] THEN REWRITE_TAC [REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, SUBGOAL_THEN (← q r"e = inv(inv e:real)") SUBST1_TAC THENL [ASM_SIMP_TAC [REAL_INV_INV], MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC []]])

  let EXPONENTIAL_INTEGRAL_SEQ_TENDS_1 ← prove
    r"!l. &0 < l ==>
   ((\k. &1 - exp(--l * &k)) ---> &1) sequentially"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"((\k:num. exp(--l * &k)) ---> &0) sequentially") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"l:real") EXPONENTIAL_LIMIT_POSINFINITY) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (MATCH_MP REALLIM_POSINFINITY_SEQUENTIALLY)) THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 = &1 - &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC [REAL_SUB_RZERO, REALLIM_CONST])

  let EXPONENTIAL_DENSITY_INTEGRAL ← prove
    r"!l. &0 < l ==>
   ((\x. l * exp(--l * x)) has_real_integral &1)
   {x | &0 <= x}"
    (REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV)] THEN CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC [IN_ELIM_THM] THEN ABBREV_TAC (← q r"g = \x:real. if &0 <= x then l * exp(--l * x) else &0") THEN ABBREV_TAC (← q r"f = \k x:real. if &0 <= x /\ x <= &k then l * exp(--l * x) else &0") THEN SUBGOAL_THEN (← q r"g real_integrable_on (:real) /\
     ((\k. real_integral (:real) (f k)) ---> real_integral (:real) g)
     sequentially") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC REAL_MONOTONE_CONVERGENCE_INCREASING THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * exp(--l * x) else &0) =
       (\x. if x IN real_interval[&0,&k] then l * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"&1 - exp(--l * &k)") THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_INTEGRAL_INTERVAL THEN REWRITE_TAC [REAL_POS]], X_GEN_TAC (← q r"k:num") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_LE_REFL]) THEN TRY (MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC) THEN ASM_REAL_ARITH_TAC, X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN EXPAND_TAC "g" THEN ASM_CASES_TAC (← q r"&0 <= x") THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x:real") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"x <= &n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE], ASM_REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC], ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], REWRITE_TAC [real_bounded, FORALL_IN_GSPEC, IN_UNIV] THEN EXISTS_TAC (← q r"&1") THEN X_GEN_TAC (← q r"k:num") THEN SUBGOAL_THEN (← q r"real_integral (:real) ((f:num->real->real) k) = &1 - exp(--l * &k)") SUBST1_TAC THENL [EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * exp(--l * x) else &0) =
        (\x. if x IN real_interval[&0,&k] then l * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_INTEGRAL_INTERVAL THEN REWRITE_TAC [REAL_POS]], SUBGOAL_THEN (← q r"exp(--l * &k) <= &1") MP_TAC THENL [REWRITE_TAC [(← GSYM REAL_EXP_0), REAL_EXP_MONO_LE] THEN SUBGOAL_THEN (← q r"&0 <= l * &k") MP_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_POS] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], MP_TAC (← SPEC (← q r"--l * &k") REAL_EXP_POS_LE) THEN REAL_ARITH_TAC]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) g = &1") (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← SYM th)] THEN REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_INTEGRAL)] THEN ASM_REWRITE_TAC [])) THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN EXISTS_TAC (← q r"\k:num. real_integral (:real) ((f:num->real->real) k)") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN SUBGOAL_THEN (← q r"(\k. real_integral (:real) ((f:num->real->real) k)) =
     (\k. &1 - exp(--l * &k))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * exp(--l * x) else &0) =
      (\x. if x IN real_interval[&0,&k] then l * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_INTEGRAL_INTERVAL THEN REWRITE_TAC [REAL_POS]], ASM_SIMP_TAC [EXPONENTIAL_INTEGRAL_SEQ_TENDS_1]])

  let exponential_cdf ← new_definition
    r"exponential_cdf (l:real) (x:real) =
   if &0 <= x then &1 - exp(--l * x) else &0"

  let EXPONENTIAL_CDF_ZERO ← prove
    r"!l. exponential_cdf l (&0) = &0"
    (GEN_TAC THEN REWRITE_TAC [exponential_cdf, REAL_LE_REFL, REAL_MUL_RZERO, REAL_NEG_0, REAL_EXP_0] THEN REAL_ARITH_TAC)

  let EXPONENTIAL_CDF_NONNEG ← prove
    r"!l x. &0 < l /\ &0 <= x ==> &0 <= exponential_cdf l x"
    (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [exponential_cdf] THEN SUBGOAL_THEN (← q r"exp(--l * x) <= &1") MP_TAC THENL [REWRITE_TAC [(← GSYM REAL_EXP_0), REAL_EXP_MONO_LE] THEN SUBGOAL_THEN (← q r"&0 <= l * x") MP_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], REAL_ARITH_TAC])

  let EXPONENTIAL_CDF_LE_1 ← prove
    r"!l x. &0 < l /\ &0 <= x ==> exponential_cdf l x <= &1"
    (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [exponential_cdf] THEN MP_TAC (← SPEC (← q r"--l * x:real") REAL_EXP_POS_LE) THEN REAL_ARITH_TAC)

  let EXPONENTIAL_MEMORYLESS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 - (&1 - x) = x")
    prove
      r"!l s t. &0 < l /\ &0 <= s /\ &0 <= t ==>
     &1 - exponential_cdf l (s + t) =
     (&1 - exponential_cdf l s) * (&1 - exponential_cdf l t)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 <= s + t") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [exponential_cdf] THEN REWRITE_TAC [r1] THEN REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN AP_TERM_TAC THEN REAL_ARITH_TAC)

  let REAL_EXP_QUADRATIC_BOUND ← prove
    r"!x. &0 <= x ==> x pow 2 / &4 <= exp x"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"x = x / &2 + x / &2") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(x / &2) pow 2") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POW_DIV] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"x / &2") REAL_EXP_LE_X) THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"x / &2") REAL_EXP_LE_X) THEN REAL_ARITH_TAC]])

  let EXPONENTIAL_LINEAR_DECAY_SEQ ← prove
    r"!l. &0 < l ==> ((\k:num. &k * exp(--l * &k)) ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\k. &k * exp(--l * &k)) = (\k. &k pow 1 * exp(--l) pow k)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_POW_1] THEN GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [(← GSYM REAL_EXP_N)] THEN AP_TERM_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC REALLIM_POW_TIMES_POWN THEN SUBGOAL_THEN (← q r"abs(exp(--l)) = exp(--l)") SUBST1_TAC THENL [REWRITE_TAC [real_abs, REAL_EXP_POS_LE], REWRITE_TAC [(← GSYM REAL_EXP_0), REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC]])

  let EXPONENTIAL_MEAN_ANTIDERIV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"-- &1 * e = --e")
    prove
      r"!l x. ~(l = &0) ==>
    ((\x. --(x + inv l) * exp(--l * x)) has_real_derivative
     l * x * exp(--l * x)) (atreal x)"
      (REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_ADD_RID, r1, REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG] THEN ONCE_REWRITE_TAC [REAL_ADD_RDISTRIB] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN ASM_SIMP_TAC [REAL_MUL_LINV, REAL_MUL_LID] THEN REAL_ARITH_TAC)

  let EXPONENTIAL_MEAN_INTEGRAL_INTERVAL ← prove
    r"!l a. &0 < l /\ &0 <= a ==>
  ((\x. l * x * exp(--l * x)) has_real_integral
   (inv l - (a + inv l) * exp(--l * a)))
  (real_interval[&0,a])"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\x:real. --(x + inv l) * exp(--l * x)"), (← q r"\x:real. l * x * exp(--l * x)"), (← q r"&0"), (← q r"a:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN MP_TAC (← SPECL [(← q r"l:real"), (← q r"x:real")] EXPONENTIAL_MEAN_ANTIDERIV) THEN ASM_SIMP_TAC [REAL_LT_IMP_NZ], REWRITE_TAC [REAL_MUL_LZERO, REAL_NEG_0, REAL_EXP_0, REAL_ADD_LID, REAL_MUL_RID, REAL_MUL_RZERO, REAL_NEG_NEG] THEN SUBGOAL_THEN (← q r"--(a + inv l) * exp(--l * a) - --inv l =
      inv l - (a + inv l) * exp(--l * a:real)") (fun th => REWRITE_TAC [th]) THEN ABBREV_TAC (← q r"e = exp(--l * a:real)") THEN REAL_ARITH_TAC])

  let EXPONENTIAL_MEAN_SEQ_TENDS ← prove
    r"!l. &0 < l ==>
  ((\k:num. inv l - (&k + inv l) * exp(--l * &k)) ---> inv l) sequentially"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"((\k:num. exp(--l * &k)) ---> &0) sequentially") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"l:real") EXPONENTIAL_LIMIT_POSINFINITY) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (MATCH_MP REALLIM_POSINFINITY_SEQUENTIALLY)) THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv l = inv l - &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL [REWRITE_TAC [REAL_SUB_RZERO, REALLIM_CONST], ALL_TAC] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN SUBGOAL_THEN (← q r"(\k. (&k + inv l) * exp(--l * &k)) =
     (\k. &k * exp(--l * &k) + inv l * exp(--l * &k))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_ADD_RDISTRIB], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = &0 + &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL [ASM_SIMP_TAC [EXPONENTIAL_LINEAR_DECAY_SEQ], ALL_TAC] THEN MATCH_MP_TAC REALLIM_NULL_LMUL THEN ASM_REWRITE_TAC [])

  let EXPONENTIAL_MEAN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x * (if &0 <= x then l * e else &0) =
    (if &0 <= x then x * l * e else &0)")
    prove
      r"!l. &0 < l ==>
     ((\x. x * exponential_density l x) has_real_integral inv l)
     {x | &0 <= x}"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [exponential_density] THEN REWRITE_TAC [r1] THEN ONCE_REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV)] THEN CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC [IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"(\x:real. if &0 <= x then if &0 <= x then x * l * exp(--l * x) else &0
                 else &0) =
       (\x. if &0 <= x then x * l * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"g = \x:real. if &0 <= x then l * x * exp(--l * x) else &0") THEN ABBREV_TAC (← q r"f = \k x:real. if &0 <= x /\ x <= &k then l * x * exp(--l * x)
                      else &0") THEN SUBGOAL_THEN (← q r"(\x:real. if &0 <= x then x * l * exp(--l * x) else &0) = g") SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_AC], ALL_TAC] THEN SUBGOAL_THEN (← q r"g real_integrable_on (:real) /\
       ((\k. real_integral (:real) (f k)) ---> real_integral (:real) g)
       sequentially") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC REAL_MONOTONE_CONVERGENCE_INCREASING THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * x * exp(--l * x) else &0) =
         (\x. if x IN real_interval[&0,&k] then l * x * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"inv l - (&k + inv l) * exp(--l * &k)") THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_MEAN_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], X_GEN_TAC (← q r"k:num") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_LE_REFL]) THEN TRY (MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_POS_LE]]]) THEN ASM_REAL_ARITH_TAC, X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN EXPAND_TAC "g" THEN ASM_CASES_TAC (← q r"&0 <= x") THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x:real") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"x <= &n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE], ASM_REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC], ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], REWRITE_TAC [real_bounded, FORALL_IN_GSPEC, IN_UNIV] THEN EXISTS_TAC (← q r"inv(l:real)") THEN X_GEN_TAC (← q r"k:num") THEN SUBGOAL_THEN (← q r"real_integral (:real) ((f:num->real->real) k) =
         inv l - (&k + inv l) * exp(--l * &k)") SUBST1_TAC THENL [EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * x * exp(--l * x) else &0) =
          (\x. if x IN real_interval[&0,&k] then l * x * exp(--l * x)
               else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_MEAN_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], SUBGOAL_THEN (← q r"&0 <= inv l - (&k + inv l) * exp(--l * &k)") MP_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_POS THEN EXISTS_TAC (← q r"\x:real. l * x * exp(--l * x)") THEN EXISTS_TAC (← q r"real_interval[&0,&k]") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPONENTIAL_MEAN_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS], REWRITE_TAC [IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_POS_LE]]]], SUBGOAL_THEN (← q r"&0 <= (&k + inv l) * exp(--l * &k)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC [REAL_POS] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) g = inv l") (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← SYM th)] THEN REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_INTEGRAL)] THEN ASM_REWRITE_TAC [])) THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN EXISTS_TAC (← q r"\k:num. real_integral (:real) ((f:num->real->real) k)") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN SUBGOAL_THEN (← q r"(\k. real_integral (:real) ((f:num->real->real) k)) =
       (\k. inv l - (&k + inv l) * exp(--l * &k))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * x * exp(--l * x) else &0) =
        (\x. if x IN real_interval[&0,&k] then l * x * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_MEAN_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], ASM_SIMP_TAC [EXPONENTIAL_MEAN_SEQ_TENDS]])

  let EXPONENTIAL_MEAN_INTEGRAL ← prove
    r"!l. &0 < l ==>
   real_integral {x | &0 <= x} (\x. x * exponential_density l x) = inv l"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_SIMP_TAC [EXPONENTIAL_MEAN])

  let EXPONENTIAL_QUADRATIC_DECAY_SEQ ← prove
    r"!l. &0 < l
       ==> ((\k:num. &k pow 2 * exp(--l * &k)) ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\k. &k pow 2 * exp(--l * &k)) =
                (\k. &k pow 2 * exp(--l) pow k)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [(← GSYM REAL_EXP_N)] THEN AP_TERM_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC REALLIM_POW_TIMES_POWN THEN SUBGOAL_THEN (← q r"abs(exp(--l)) = exp(--l)") SUBST1_TAC THENL [REWRITE_TAC [real_abs, REAL_EXP_POS_LE], REWRITE_TAC [(← GSYM REAL_EXP_0), REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC]])

  let EXPONENTIAL_PRODUCT_DECAY_SEQ ← prove
    r"!l. &0 < l ==>
  ((\k:num. (&k pow 2 + &2 * &k * inv l + &2 * inv l pow 2) *
            exp(--l * &k)) ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < inv l") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k:num. exp(--l * &k)) ---> &0) sequentially") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"l:real") EXPONENTIAL_LIMIT_POSINFINITY) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (MATCH_MP REALLIM_POSINFINITY_SEQUENTIALLY)) THEN REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_ADD_RDISTRIB] THEN SUBGOAL_THEN (← q r"((\k:num. &k pow 2 * exp(--l * &k)) ---> &0) sequentially") ASSUME_TAC THENL [ASM_SIMP_TAC [EXPONENTIAL_QUADRATIC_DECAY_SEQ], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k:num. (&2 * &k * inv l) * exp(--l * &k)) ---> &0) sequentially") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\k:num. (&2 * &k * inv l) * exp(--l * &k)) =
      (\k. (&2 * inv l) * (&k * exp(--l * &k)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, (← GSYM REAL_MUL_ASSOC)] THEN GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_MUL_AC], MATCH_MP_TAC REALLIM_NULL_LMUL THEN ASM_SIMP_TAC [EXPONENTIAL_LINEAR_DECAY_SEQ]], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k:num. (&2 * inv l pow 2) * exp(--l * &k)) ---> &0) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC REALLIM_NULL_LMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_ADD_ASSOC] THEN SUBGOAL_THEN (← q r"&0 = &0 + &0") (fun th => ONCE_REWRITE_TAC [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"&0 = &0 + &0") (fun th => ONCE_REWRITE_TAC [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { NORMAL_DENSITY_INTEGRAL, NORMAL_DENSITY_INTEGRABLE, NORMAL_MEAN_HELPER,
           NORMAL_MEAN, NORMAL_MEAN_INTEGRAL, NORMAL_VARIANCE, NORMAL_VARIANCE_INTEGRAL,
           exponential_density, EXPONENTIAL_DENSITY_NONNEG, EXPONENTIAL_DENSITY_POS,
           EXPONENTIAL_DENSITY_ZERO, EXPONENTIAL_HAS_REAL_DERIVATIVE,
           EXPONENTIAL_HAS_REAL_DERIVATIVE_WITHIN, EXPONENTIAL_INTEGRAL_INTERVAL,
           EXPONENTIAL_REAL_CONTINUOUS, EXPONENTIAL_INTEGRABLE_INTERVAL,
           EXPONENTIAL_LIMIT_POSINFINITY, EXPONENTIAL_INTEGRAL_SEQ_TENDS_1,
           EXPONENTIAL_DENSITY_INTEGRAL, exponential_cdf, EXPONENTIAL_CDF_ZERO,
           EXPONENTIAL_CDF_NONNEG, EXPONENTIAL_CDF_LE_1, EXPONENTIAL_MEMORYLESS,
           REAL_EXP_QUADRATIC_BOUND, EXPONENTIAL_LINEAR_DECAY_SEQ,
           EXPONENTIAL_MEAN_ANTIDERIV, EXPONENTIAL_MEAN_INTEGRAL_INTERVAL,
           EXPONENTIAL_MEAN_SEQ_TENDS, EXPONENTIAL_MEAN, EXPONENTIAL_MEAN_INTEGRAL,
           EXPONENTIAL_QUADRATIC_DECAY_SEQ, EXPONENTIAL_PRODUCT_DECAY_SEQ }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- distributions.ml phrases from line 3055 to 3804                        -/
/- ---------------------------------------------------------------------- -/

structure Distributions05 where
  -- @@FIELDS
  EXPONENTIAL_SECOND_MOMENT_ANTIDERIV : thm
  EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL : thm
  EXPONENTIAL_SECOND_MOMENT_SEQ_TENDS : thm
  EXPONENTIAL_SECOND_MOMENT : thm
  EXPONENTIAL_SECOND_MOMENT_INTEGRAL : thm
  EXPONENTIAL_VARIANCE_INTEGRAL : thm
  uniform_density : thm
  uniform_cdf : thm
  UNIFORM_DENSITY_NONNEG : thm
  UNIFORM_DENSITY_POS : thm
  UNIFORM_DENSITY_ZERO : thm
  UNIFORM_DENSITY_VALUE : thm
  UNIFORM_DENSITY_INTEGRAL : thm
  UNIFORM_DENSITY_INTEGRABLE : thm
  UNIFORM_CDF_LEFT : thm
  UNIFORM_CDF_RIGHT : thm
  UNIFORM_CDF_BOUNDS : thm
  UNIFORM_CDF_MONO : thm
  IDENTITY_HAS_REAL_INTEGRAL : thm
  UNIFORM_MEAN : thm
  UNIFORM_MEAN_INTEGRAL : thm
  SQUARE_HAS_REAL_INTEGRAL : thm
  UNIFORM_SECOND_MOMENT : thm
  UNIFORM_SECOND_MOMENT_INTEGRAL : thm
  UNIFORM_VARIANCE_INTEGRAL : thm
  NORMAL_SHIFTED_COS_INTEGRAL : thm
  NORMAL_SHIFTED_SIN_INTEGRAL : thm
  NORMAL_CHAR_FN_RE : thm
  NORMAL_CHAR_FN_IM : thm
  COS_HAS_REAL_INTEGRAL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupDistributions05 [HolBase] (D : DistributionsDeps) (BDistributions03 : Distributions03) (BDistributions04 : Distributions04) :
    ExceptT String IO Distributions05 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_REAL_ARITH_TAC, MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH,
        REAL_ARITH_TAC, REAL_DIFF_TAC, REAL_FIELD, new_definition, .. } := D
  let { ARITH_EQ, COS_ADD, ETA_AX, FORALL_IN_GSPEC, FUN_EQ_THM,
        HAS_REAL_DERIVATIVE_ATREAL_WITHIN, HAS_REAL_INTEGRAL_ADD,
        HAS_REAL_INTEGRAL_CONST, HAS_REAL_INTEGRAL_EQ, HAS_REAL_INTEGRAL_INTEGRABLE,
        HAS_REAL_INTEGRAL_INTEGRAL, HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_POS,
        HAS_REAL_INTEGRAL_RESTRICT_UNIV, HAS_REAL_INTEGRAL_RMUL, HAS_REAL_INTEGRAL_SUB,
        IN_ELIM_THM, IN_REAL_INTERVAL, IN_UNIV, .. } := D.core1
  let { REALLIM_CONST, REALLIM_SEQUENTIALLY, REALLIM_SUB, REALLIM_UNIQUE, REAL_ABS_INV,
        REAL_ABS_NUM, REAL_ADD_LID, REAL_ADD_RDISTRIB, REAL_ADD_RID, REAL_ARCH_SIMPLE,
        REAL_EXP_0, REAL_EXP_POS_LE, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,
        REAL_INTEGRAL_UNIQUE, REAL_INV_EQ_0, REAL_INV_INV, REAL_LE_ADD, REAL_LE_DIV,
        REAL_LE_INV, REAL_LE_MUL, REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LE_TRANS, REAL_LT_IMP_NZ, REAL_LT_INV, REAL_LT_REFL,
        REAL_MONOTONE_CONVERGENCE_INCREASING, REAL_MUL_AC, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RINV,
        REAL_MUL_RZERO, .. } := D.core2
  let { REAL_NEG_0, REAL_NEG_MUL2, REAL_OF_NUM_LE, REAL_OF_NUM_SUC, REAL_POS,
        REAL_POW_1, REAL_POW_2, REAL_POW_MUL, REAL_POW_ZERO, REAL_SUB_REFL,
        REAL_SUB_RZERO, SIN_ADD, STD_NORMAL_CHAR_FN_IM, STD_NORMAL_CHAR_FN_RE,
        TRIVIAL_LIMIT_SEQUENTIALLY, real_bounded, real_div, real_integrable_on, .. } := D.core3
  let { HAS_REAL_INTEGRAL_AFFINITY_UNIV, NORMAL_DENSITY_STANDARDIZE, .. } := BDistributions03
  let { EXPONENTIAL_DENSITY_INTEGRAL, EXPONENTIAL_MEAN, EXPONENTIAL_PRODUCT_DECAY_SEQ,
        exponential_density, .. } := BDistributions04
  -- @@SCOPE END

  let EXPONENTIAL_SECOND_MOMENT_ANTIDERIV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"2 - 1 = 1")
    prove
      r"!l x. ~(l = &0) ==>
    ((\x. --(x pow 2 + &2 * x * inv l + &2 * inv l pow 2) * exp(--l * x))
     has_real_derivative
     l * x pow 2 * exp(--l * x)) (atreal x)"
      (REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_ADD_RID, REAL_MUL_LID, r1, REAL_POW_1] THEN ONCE_REWRITE_TAC [REAL_MUL_ASSOC] THEN SUBGOAL_THEN (← q r"!a b c:real. a * c + b * c = (a + b) * c") (fun th => ONCE_REWRITE_TAC [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_NEG_MUL2] THEN REWRITE_TAC [REAL_ADD_RDISTRIB] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)] THEN ASM_SIMP_TAC [REAL_MUL_LINV, REAL_MUL_RID] THEN REWRITE_TAC [REAL_POW_2] THEN ONCE_REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)] THEN ASM_SIMP_TAC [REAL_MUL_LINV, REAL_MUL_RID] THEN REAL_ARITH_TAC)

  let EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL ← prove
    r"!l a. &0 < l /\ &0 <= a ==>
  ((\x. l * x pow 2 * exp(--l * x)) has_real_integral
   (&2 * inv l pow 2 -
    (a pow 2 + &2 * a * inv l + &2 * inv l pow 2) * exp(--l * a)))
  (real_interval[&0,a])"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\x:real. --(x pow 2 + &2 * x * inv l + &2 * inv l pow 2) *
               exp(--l * x)"), (← q r"\x:real. l * x pow 2 * exp(--l * x)"), (← q r"&0"), (← q r"a:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN MP_TAC (← SPECL [(← q r"l:real"), (← q r"x:real")] EXPONENTIAL_SECOND_MOMENT_ANTIDERIV) THEN ASM_SIMP_TAC [REAL_LT_IMP_NZ], REWRITE_TAC [REAL_POW_ZERO, ARITH_EQ, REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_ADD_LID, REAL_NEG_0, REAL_EXP_0, REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"--(a pow 2 + &2 * a * inv l + &2 * inv l pow 2) * exp(--l * a) -
      --(&2 * inv l pow 2) =
      &2 * inv l pow 2 -
      (a pow 2 + &2 * a * inv l + &2 * inv l pow 2) * exp(--l * a:real)") (fun th => REWRITE_TAC [th]) THEN ABBREV_TAC (← q r"e = exp(--l * a:real)") THEN REAL_ARITH_TAC])

  let EXPONENTIAL_SECOND_MOMENT_SEQ_TENDS ← prove
    r"!l. &0 < l ==>
  ((\k:num. &2 * inv l pow 2 -
    (&k pow 2 + &2 * &k * inv l + &2 * inv l pow 2) * exp(--l * &k))
   ---> &2 * inv l pow 2) sequentially"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&2 * inv l pow 2 = &2 * inv l pow 2 - &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL [REWRITE_TAC [REAL_SUB_RZERO, REALLIM_CONST], ALL_TAC] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN ASM_SIMP_TAC [EXPONENTIAL_PRODUCT_DECAY_SEQ])

  let EXPONENTIAL_SECOND_MOMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x2 * (if &0 <= x then l * e else &0) =
    (if &0 <= x then x2 * l * e else &0)")
    prove
      r"!l. &0 < l ==>
     ((\x. x pow 2 * exponential_density l x) has_real_integral
      &2 * inv l pow 2)
     {x | &0 <= x}"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [exponential_density] THEN REWRITE_TAC [r1] THEN ONCE_REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV)] THEN CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC [IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"(\x:real. if &0 <= x
                 then if &0 <= x then x pow 2 * l * exp(--l * x) else &0
                 else &0) =
       (\x. if &0 <= x then x pow 2 * l * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"g = \x:real. if &0 <= x then l * x pow 2 * exp(--l * x) else &0") THEN ABBREV_TAC (← q r"f = \k x:real. if &0 <= x /\ x <= &k then l * x pow 2 * exp(--l * x)
                      else &0") THEN SUBGOAL_THEN (← q r"(\x:real. if &0 <= x then x pow 2 * l * exp(--l * x) else &0) = g") SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_AC], ALL_TAC] THEN SUBGOAL_THEN (← q r"g real_integrable_on (:real) /\
       ((\k. real_integral (:real) (f k)) ---> real_integral (:real) g)
       sequentially") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC REAL_MONOTONE_CONVERGENCE_INCREASING THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k
              then l * x pow 2 * exp(--l * x) else &0) =
         (\x. if x IN real_interval[&0,&k]
              then l * x pow 2 * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"&2 * inv l pow 2 -
         (&k pow 2 + &2 * &k * inv(l:real) + &2 * inv l pow 2) *
         exp(--l * &k)") THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], X_GEN_TAC (← q r"k:num") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_LE_REFL]) THEN TRY (MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_POW_2], REWRITE_TAC [REAL_EXP_POS_LE]]]) THEN ASM_REAL_ARITH_TAC, X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN EXPAND_TAC "g" THEN ASM_CASES_TAC (← q r"&0 <= x") THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x:real") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"x <= &n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE], ASM_REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC], ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], REWRITE_TAC [real_bounded, FORALL_IN_GSPEC, IN_UNIV] THEN EXISTS_TAC (← q r"&2 * inv(l:real) pow 2") THEN X_GEN_TAC (← q r"k:num") THEN SUBGOAL_THEN (← q r"real_integral (:real) ((f:num->real->real) k) =
         &2 * inv l pow 2 -
         (&k pow 2 + &2 * &k * inv l + &2 * inv l pow 2) * exp(--l * &k)") SUBST1_TAC THENL [EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k
               then l * x pow 2 * exp(--l * x) else &0) =
          (\x. if x IN real_interval[&0,&k]
               then l * x pow 2 * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], SUBGOAL_THEN (← q r"&0 <= &2 * inv l pow 2 -
          (&k pow 2 + &2 * &k * inv l + &2 * inv l pow 2) * exp(--l * &k)") MP_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_POS THEN EXISTS_TAC (← q r"\x:real. l * x pow 2 * exp(--l * x)") THEN EXISTS_TAC (← q r"real_interval[&0,&k]") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS], REWRITE_TAC [IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_POW_2], REWRITE_TAC [REAL_EXP_POS_LE]]]], SUBGOAL_THEN (← q r"&0 <= (&k pow 2 + &2 * &k * inv l + &2 * inv l pow 2) *
                 exp(--l * &k)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_POW_2], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POS], MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC]], MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_POW_2]]], REAL_ARITH_TAC]]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) g = &2 * inv l pow 2") (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← SYM th)] THEN REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_INTEGRAL)] THEN ASM_REWRITE_TAC [])) THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN EXISTS_TAC (← q r"\k:num. real_integral (:real) ((f:num->real->real) k)") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN SUBGOAL_THEN (← q r"(\k. real_integral (:real) ((f:num->real->real) k)) =
       (\k. &2 * inv l pow 2 -
        (&k pow 2 + &2 * &k * inv l + &2 * inv l pow 2) * exp(--l * &k))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k
             then l * x pow 2 * exp(--l * x) else &0) =
        (\x. if x IN real_interval[&0,&k]
             then l * x pow 2 * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], ASM_SIMP_TAC [EXPONENTIAL_SECOND_MOMENT_SEQ_TENDS]])

  let EXPONENTIAL_SECOND_MOMENT_INTEGRAL ← prove
    r"!l. &0 < l ==>
   real_integral {x | &0 <= x}
     (\x. x pow 2 * exponential_density l x) = &2 * inv l pow 2"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_SIMP_TAC [EXPONENTIAL_SECOND_MOMENT])

  let EXPONENTIAL_VARIANCE_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(x - c) * (x - c) = x * x - &2 * c * x + c * c")
    prove
      r"!l. &0 < l ==>
     real_integral {x | &0 <= x}
       (\x. (x - inv l) pow 2 * exponential_density l x) = inv l pow 2"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x. (x - inv l) pow 2 * exponential_density l x) =
       (\x. x pow 2 * exponential_density l x -
            &2 * inv l * (x * exponential_density l x) +
            inv l pow 2 * exponential_density l x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_POW_2, r1] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. x pow 2 * exponential_density l x) has_real_integral
       &2 * inv l pow 2) {x | &0 <= x}") ASSUME_TAC THENL [ASM_SIMP_TAC [EXPONENTIAL_SECOND_MOMENT], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. x * exponential_density l x) has_real_integral inv l)
       {x | &0 <= x}") ASSUME_TAC THENL [ASM_SIMP_TAC [EXPONENTIAL_MEAN], ALL_TAC] THEN SUBGOAL_THEN (← q r"(exponential_density l has_real_integral &1) {x | &0 <= x}") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC (← q r"\x:real. l * exp(--l * x)") THEN CONJ_TAC THENL [REWRITE_TAC [IN_ELIM_THM, exponential_density] THEN MESON_TAC [], ASM_SIMP_TAC [EXPONENTIAL_DENSITY_INTEGRAL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. x pow 2 * exponential_density l x -
             &2 * inv l * (x * exponential_density l x) +
             inv l pow 2 * exponential_density l x) has_real_integral
       (&2 * inv l pow 2 - &2 * inv l * inv l + inv l pow 2 * &1))
      {x | &0 <= x}") (fun th => tactic_of do pure (MP_TAC (← MATCH_MP REAL_INTEGRAL_UNIQUE th) THEN SUBGOAL_THEN (← q r"&2 * inv l pow 2 - &2 * inv l * inv l + inv l pow 2 * &1 =
           inv(l:real) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2, REAL_MUL_RID] THEN REAL_ARITH_TAC, SIMP_TAC []])) THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC []], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []])

  let uniform_density ← new_definition
    r"uniform_density (a:real) (b:real) (x:real) =
   if a <= x /\ x <= b then inv(b - a) else &0"

  let uniform_cdf ← new_definition
    r"uniform_cdf (a:real) (b:real) (x:real) =
   if x < a then &0
   else if b <= x then &1
   else (x - a) / (b - a)"

  let UNIFORM_DENSITY_NONNEG ← prove
    r"!a b x. a < b ==> &0 <= uniform_density a b x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [uniform_density] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC)

  let UNIFORM_DENSITY_POS ← prove
    r"!a b x. a < b /\ a <= x /\ x <= b ==> &0 < uniform_density a b x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [uniform_density] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC)

  let UNIFORM_DENSITY_ZERO ← prove
    r"!a b x. x < a \/ b < x ==> uniform_density a b x = &0"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [uniform_density] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC)

  let UNIFORM_DENSITY_VALUE ← prove
    r"!a b x. a <= x /\ x <= b ==> uniform_density a b x = inv(b - a)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [uniform_density] THEN ASM_REWRITE_TAC [])

  let UNIFORM_DENSITY_INTEGRAL ← prove
    r"!a b. a < b ==>
   (uniform_density a b has_real_integral &1) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"uniform_density a b =
     (\x:real. if x IN real_interval[a,b] then inv(b - a) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL, uniform_density], ALL_TAC] THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN SUBGOAL_THEN (← q r"&1 = inv(b - a) * (b - a:real)") SUBST1_TAC THENL [ASM_SIMP_TAC [REAL_MUL_LINV], ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_CONST THEN ASM_REAL_ARITH_TAC)

  let UNIFORM_DENSITY_INTEGRABLE ← prove
    r"!a b. a < b ==> uniform_density a b real_integrable_on (:real)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"&1") THEN ASM_SIMP_TAC [UNIFORM_DENSITY_INTEGRAL])

  let UNIFORM_CDF_LEFT ← prove
    r"!a b. a < b ==> uniform_cdf a b a = &0"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [uniform_cdf] THEN REWRITE_TAC [REAL_LT_REFL] THEN SUBGOAL_THEN (← q r"~(b <= a)") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_SUB_REFL, real_div, REAL_MUL_LZERO])

  let UNIFORM_CDF_RIGHT ← prove
    r"!a b. a < b ==> uniform_cdf a b b = &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [uniform_cdf] THEN SUBGOAL_THEN (← q r"~(b < a)") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_LE_REFL])

  let UNIFORM_CDF_BOUNDS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a < b ==> ~(b - a = &0)")
    prove
      r"!a b x. a < b ==> &0 <= uniform_cdf a b x /\ uniform_cdf a b x <= &1"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [uniform_cdf] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_POS, REAL_LE_REFL] THEN TRY REAL_ARITH_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [real_div] THEN SUBGOAL_THEN (← q r"&0 < inv(b - a)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(x - a) * inv(b - a) <= (b - a) * inv(b - a)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC], ASM_SIMP_TAC [REAL_MUL_RINV, r1]]])

  let UNIFORM_CDF_MONO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a < b ==> ~(b - a = &0)")
    prove
      r"!a b x y. a < b /\ x <= y ==> uniform_cdf a b x <= uniform_cdf a b y"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [uniform_cdf] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_POS, REAL_LE_REFL] THEN TRY REAL_ARITH_TAC THEN TRY ASM_REAL_ARITH_TAC THEN TRY (MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC) THEN REWRITE_TAC [real_div] THEN TRY (MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC]) THEN SUBGOAL_THEN (← q r"&0 < inv(b - a)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(x - a) * inv(b - a) <= (b - a) * inv(b - a)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC], ASM_SIMP_TAC [REAL_MUL_RINV, r1]])

  let IDENTITY_HAS_REAL_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"b / &2 - a / &2 = (b - a) / &2")
    prove
      r"!a b. a <= b ==>
     ((\x. x) has_real_integral (b pow 2 - a pow 2) / &2)
     (real_interval[a,b])"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\x:real. x pow 2 / &2"), (← q r"\x:real. x"), (← q r"a:real"), (← q r"b:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC, REWRITE_TAC [r1]])

  let UNIFORM_MEAN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(b - a = &0) ==>
      (a + b) / &2 = inv(b - a) * ((b pow 2 - a pow 2) / &2)")
    prove
      r"!a b. a < b ==>
     ((\x. x * uniform_density a b x) has_real_integral (a + b) / &2)
     (:real)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:real. x * uniform_density a b x) =
       (\x. if x IN real_interval[a,b] then inv(b - a) * x else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL, uniform_density] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN SUBGOAL_THEN (← q r"(a + b) / &2 = inv(b - a) * ((b pow 2 - a pow 2) / &2)") SUBST1_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC IDENTITY_HAS_REAL_INTEGRAL THEN ASM_REAL_ARITH_TAC])

  let UNIFORM_MEAN_INTEGRAL ← prove
    r"!a b. a < b ==>
   real_integral (:real) (\x. x * uniform_density a b x) = (a + b) / &2"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_SIMP_TAC [UNIFORM_MEAN])

  let SQUARE_HAS_REAL_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"b / &3 - a / &3 = (b - a) / &3")
    prove
      r"!a b. a <= b ==>
     ((\x. x pow 2) has_real_integral (b pow 3 - a pow 3) / &3)
     (real_interval[a,b])"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\x:real. x pow 3 / &3"), (← q r"\x:real. x pow 2"), (← q r"a:real"), (← q r"b:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC, REWRITE_TAC [r1]])

  let UNIFORM_SECOND_MOMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(b - a = &0) ==>
      (a pow 2 + a * b + b pow 2) / &3 =
      inv(b - a) * ((b pow 3 - a pow 3) / &3)")
    prove
      r"!a b. a < b ==>
     ((\x. x pow 2 * uniform_density a b x) has_real_integral
      (a pow 2 + a * b + b pow 2) / &3) (:real)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:real. x pow 2 * uniform_density a b x) =
       (\x. if x IN real_interval[a,b] then inv(b - a) * x pow 2 else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL, uniform_density] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN SUBGOAL_THEN (← q r"(a pow 2 + a * b + b pow 2) / &3 =
       inv(b - a) * ((b pow 3 - a pow 3) / &3)") SUBST1_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC SQUARE_HAS_REAL_INTEGRAL THEN ASM_REAL_ARITH_TAC])

  let UNIFORM_SECOND_MOMENT_INTEGRAL ← prove
    r"!a b. a < b ==>
   real_integral (:real) (\x. x pow 2 * uniform_density a b x) =
   (a pow 2 + a * b + b pow 2) / &3"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_SIMP_TAC [UNIFORM_SECOND_MOMENT])

  let UNIFORM_VARIANCE_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(x - c) * (x - c) = x * x - &2 * c * x + c * c")
    prove
      r"!a b. a < b ==>
     real_integral (:real)
       (\x. (x - (a + b) / &2) pow 2 * uniform_density a b x) =
     (b - a) pow 2 / &12"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"mu = (a + b) / &2") THEN SUBGOAL_THEN (← q r"(\x. (x - mu) pow 2 * uniform_density a b x) =
       (\x. x pow 2 * uniform_density a b x -
            &2 * mu * (x * uniform_density a b x) +
            mu pow 2 * uniform_density a b x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_POW_2, r1] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. x pow 2 * uniform_density a b x) has_real_integral
       (a pow 2 + a * b + b pow 2) / &3) (:real)") ASSUME_TAC THENL [ASM_SIMP_TAC [UNIFORM_SECOND_MOMENT], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. x * uniform_density a b x) has_real_integral (a + b) / &2)
       (:real)") ASSUME_TAC THENL [ASM_SIMP_TAC [UNIFORM_MEAN], ALL_TAC] THEN SUBGOAL_THEN (← q r"(uniform_density a b has_real_integral &1) (:real)") ASSUME_TAC THENL [ASM_SIMP_TAC [UNIFORM_DENSITY_INTEGRAL], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. x pow 2 * uniform_density a b x -
             &2 * mu * (x * uniform_density a b x) +
             mu pow 2 * uniform_density a b x) has_real_integral
       ((a pow 2 + a * b + b pow 2) / &3 -
        &2 * mu * ((a + b) / &2) +
        mu pow 2 * &1))
      (:real)") (fun th => tactic_of do pure (MP_TAC (← MATCH_MP REAL_INTEGRAL_UNIQUE th) THEN EXPAND_TAC "mu" THEN SUBGOAL_THEN (← q r"(a pow 2 + a * b + b pow 2) / &3 -
           &2 * ((a + b) / &2) * ((a + b) / &2) +
           ((a + b) / &2) pow 2 * &1 =
           (b - a) pow 2 / &12") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2, REAL_MUL_RID] THEN REAL_ARITH_TAC, SIMP_TAC []])) THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC []], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []])

  let NORMAL_SHIFTED_COS_INTEGRAL ← prove
    r"!mu sigma t. &0 < sigma ==>
    ((\x. normal_density mu sigma x * cos(t * (x - mu)))
     has_real_integral exp(--(sigma pow 2 * t pow 2 / &2))) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(sigma = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(inv sigma = &0)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_INV_EQ_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. normal_density mu sigma x * cos(t * (x - mu))) =
     (\x. inv(sigma) * (std_normal_density((x - mu) / sigma) *
          cos(t * (x - mu))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real") THEN ASM_SIMP_TAC [NORMAL_DENSITY_STANDARDIZE] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--(sigma pow 2 * t pow 2 / &2)) =
     inv(sigma) * (sigma * exp(--(sigma pow 2 * t pow 2 / &2)))") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MP_TAC (← SPEC (← q r"t * sigma:real") STD_NORMAL_CHAR_FN_RE) THEN SUBGOAL_THEN (← q r"(t * sigma) pow 2 / &2 = sigma pow 2 * t pow 2 / &2") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [REAL_POW_MUL] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\u:real. std_normal_density u * cos((t * sigma) * u)"), (← q r"exp(--(sigma pow 2 * t pow 2 / &2)):real"), (← q r"inv(sigma):real"), (← q r"--(mu / sigma):real")] HAS_REAL_INTEGRAL_AFFINITY_UNIV) THEN ASM_SIMP_TAC [REAL_INV_EQ_0] THEN SUBGOAL_THEN (← q r"!x:real. inv sigma * x + --(mu / sigma) = (x - mu) / sigma") (fun th => REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:real. (t * sigma) * ((x - mu) / sigma) = t * (x - mu)") (fun th => REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(abs(inv sigma)) * exp(--(sigma pow 2 * t pow 2 / &2)) =
     sigma * exp(--(sigma pow 2 * t pow 2 / &2))") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [REAL_ABS_INV] THEN SUBGOAL_THEN (← q r"abs sigma = sigma") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ASM_SIMP_TAC [REAL_INV_INV, REAL_MUL_LID]])

  let NORMAL_SHIFTED_SIN_INTEGRAL ← prove
    r"!mu sigma t. &0 < sigma ==>
    ((\x. normal_density mu sigma x * sin(t * (x - mu)))
     has_real_integral &0) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(sigma = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(inv sigma = &0)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_INV_EQ_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. normal_density mu sigma x * sin(t * (x - mu))) =
     (\x. inv(sigma) * (std_normal_density((x - mu) / sigma) *
          sin(t * (x - mu))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real") THEN ASM_SIMP_TAC [NORMAL_DENSITY_STANDARDIZE] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = inv(sigma) * &0:real") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MP_TAC (← SPEC (← q r"t * sigma:real") STD_NORMAL_CHAR_FN_IM) THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\u:real. std_normal_density u * sin((t * sigma) * u)"), (← q r"&0:real"), (← q r"inv(sigma):real"), (← q r"--(mu / sigma):real")] HAS_REAL_INTEGRAL_AFFINITY_UNIV) THEN ASM_SIMP_TAC [REAL_INV_EQ_0] THEN REWRITE_TAC [REAL_MUL_RZERO] THEN SUBGOAL_THEN (← q r"!x:real. inv sigma * x + --(mu / sigma) = (x - mu) / sigma") (fun th => REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:real. (t * sigma) * ((x - mu) / sigma) = t * (x - mu)") (fun th => REWRITE_TAC [th]) THEN X_GEN_TAC (← q r"x:real") THEN UNDISCH_TAC (← q r"~(sigma = &0)") THEN CONV_TAC REAL_FIELD)

  let NORMAL_CHAR_FN_RE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"d * s * sm:real = (d * s) * sm")
    let r2 ← REAL_ARITH (← q r"d * c * cm:real = (d * c) * cm")
    let r3 ← REAL_ARITH (← q r"d * (c1 * cm - s1 * sm):real = d * c1 * cm - d * s1 * sm")
    prove
      r"!mu sigma t. &0 < sigma ==>
      ((\x. normal_density mu sigma x * cos(t * x)) has_real_integral
       exp(--(sigma pow 2 * t pow 2 / &2)) * cos(mu * t)) (:real)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:real. cos(t * x) =
         cos(t * (x - mu)) * cos(t * mu) - sin(t * (x - mu)) * sin(t * mu)") (fun th => ONCE_REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN MP_TAC (← SPECL [(← q r"t * (x - mu):real"), (← q r"t * mu:real")] COS_ADD) THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [r3] THEN SUBGOAL_THEN (← q r"exp(--(sigma pow 2 * t pow 2 / &2)) * cos(mu * t) =
       exp(--(sigma pow 2 * t pow 2 / &2)) * cos(t * mu) -
       &0 * sin(t * mu)") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_LZERO, REAL_SUB_RZERO, REAL_MUL_AC], ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THENL [ONCE_REWRITE_TAC [r2] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_RMUL THEN ASM_SIMP_TAC [NORMAL_SHIFTED_COS_INTEGRAL], ONCE_REWRITE_TAC [r1] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_RMUL THEN ASM_SIMP_TAC [NORMAL_SHIFTED_SIN_INTEGRAL]])

  let NORMAL_CHAR_FN_IM ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"d * c * sm:real = (d * c) * sm")
    let r2 ← REAL_ARITH (← q r"d * s * cm:real = (d * s) * cm")
    let r3 ← REAL_ARITH (← q r"d * (s1 * cm + c1 * sm):real = d * s1 * cm + d * c1 * sm")
    prove
      r"!mu sigma t. &0 < sigma ==>
      ((\x. normal_density mu sigma x * sin(t * x)) has_real_integral
       exp(--(sigma pow 2 * t pow 2 / &2)) * sin(mu * t)) (:real)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:real. sin(t * x) =
         sin(t * (x - mu)) * cos(t * mu) + cos(t * (x - mu)) * sin(t * mu)") (fun th => ONCE_REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN MP_TAC (← SPECL [(← q r"t * (x - mu):real"), (← q r"t * mu:real")] SIN_ADD) THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [r3] THEN SUBGOAL_THEN (← q r"exp(--(sigma pow 2 * t pow 2 / &2)) * sin(mu * t) =
       &0 * cos(t * mu) +
       exp(--(sigma pow 2 * t pow 2 / &2)) * sin(t * mu)") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_LZERO, REAL_ADD_LID, REAL_MUL_AC], ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL [ONCE_REWRITE_TAC [r2] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_RMUL THEN ASM_SIMP_TAC [NORMAL_SHIFTED_SIN_INTEGRAL], ONCE_REWRITE_TAC [r1] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_RMUL THEN ASM_SIMP_TAC [NORMAL_SHIFTED_COS_INTEGRAL]])

  let COS_HAS_REAL_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"b / t - a / t = (b - a) / t:real")
    prove
      r"!a b t. a <= b /\ ~(t = &0) ==>
      ((\x. cos(t * x)) has_real_integral
       (sin(t * b) - sin(t * a)) / t) (real_interval[a,b])"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\x:real. sin(t * x) / t"), (← q r"\x:real. cos(t * x)"), (← q r"a:real"), (← q r"b:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN UNDISCH_TAC (← q r"~(t = &0)") THEN CONV_TAC REAL_FIELD, REWRITE_TAC [r1]])

  -- @@RETURN BEGIN
  return { EXPONENTIAL_SECOND_MOMENT_ANTIDERIV,
           EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL,
           EXPONENTIAL_SECOND_MOMENT_SEQ_TENDS, EXPONENTIAL_SECOND_MOMENT,
           EXPONENTIAL_SECOND_MOMENT_INTEGRAL, EXPONENTIAL_VARIANCE_INTEGRAL,
           uniform_density, uniform_cdf, UNIFORM_DENSITY_NONNEG, UNIFORM_DENSITY_POS,
           UNIFORM_DENSITY_ZERO, UNIFORM_DENSITY_VALUE, UNIFORM_DENSITY_INTEGRAL,
           UNIFORM_DENSITY_INTEGRABLE, UNIFORM_CDF_LEFT, UNIFORM_CDF_RIGHT,
           UNIFORM_CDF_BOUNDS, UNIFORM_CDF_MONO, IDENTITY_HAS_REAL_INTEGRAL,
           UNIFORM_MEAN, UNIFORM_MEAN_INTEGRAL, SQUARE_HAS_REAL_INTEGRAL,
           UNIFORM_SECOND_MOMENT, UNIFORM_SECOND_MOMENT_INTEGRAL,
           UNIFORM_VARIANCE_INTEGRAL, NORMAL_SHIFTED_COS_INTEGRAL,
           NORMAL_SHIFTED_SIN_INTEGRAL, NORMAL_CHAR_FN_RE, NORMAL_CHAR_FN_IM,
           COS_HAS_REAL_INTEGRAL }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- distributions.ml phrases from line 3819 to 4476                        -/
/- ---------------------------------------------------------------------- -/

structure Distributions06 where
  -- @@FIELDS
  SIN_HAS_REAL_INTEGRAL : thm
  UNIFORM_CHAR_FN_RE : thm
  UNIFORM_CHAR_FN_IM : thm
  EXP_COS_ANTIDERIV : thm
  EXP_SIN_ANTIDERIV : thm
  EXP_COS_INTEGRAL_INTERVAL : thm
  EXP_SIN_INTEGRAL_INTERVAL : thm
  EXPONENTIAL_DENSITY_INTEGRABLE_NONNEG : thm
  EXPONENTIAL_CHAR_FN_RE : thm
  EXPONENTIAL_CHAR_FN_IM : thm
  BERNOULLI_CHAR_FN_RE : thm
  BERNOULLI_CHAR_FN_IM : thm
  BINOMIAL_CHAR_FN_RE : thm
  BINOMIAL_CHAR_FN_IM : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupDistributions06 [HolBase] (D : DistributionsDeps) (BDistributions01 : Distributions01) (BDistributions04 : Distributions04) (BDistributions05 : Distributions05) :
    ExceptT String IO Distributions06 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, NUM_REDUCE_CONV,
        REAL_ARITH, REAL_ARITH_TAC, REAL_DIFF_TAC, REAL_FIELD, .. } := D
  let { COS_0, COS_BOUND, EVENTUALLY_SEQUENTIALLY, EXTENSION, FINITE_NUMSEG,
        FUN_EQ_THM, HAS_REAL_DERIVATIVE_ATREAL_WITHIN, HAS_REAL_INTEGRAL_INTEGRABLE,
        HAS_REAL_INTEGRAL_INTEGRAL, HAS_REAL_INTEGRAL_LMUL,
        HAS_REAL_INTEGRAL_RESTRICT_UNIV, IMP_CONJ, IN_ELIM_THM, IN_IMAGE, IN_NUMSEG,
        IN_REAL_INTERVAL, LE_0, LE_REFL, NOT_IN_EMPTY, PROB_EMPTY, .. } := D.core1
  let { REALLIM_CONST, REALLIM_DIV, REALLIM_LMUL, REALLIM_NULL_COMPARISON,
        REALLIM_NULL_LMUL, REALLIM_POSINFINITY_SEQUENTIALLY, REALLIM_SEQUENTIALLY,
        REALLIM_SUB, REALLIM_UNIQUE, REAL_ABS_EXP, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ABS_REFL, REAL_ADD_LID, REAL_ADD_RID, REAL_ARCH_SIMPLE,
        REAL_DOMINATED_CONVERGENCE, REAL_EXP_0, REAL_EXP_POS_LE,
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, REAL_INTEGRAL_UNIQUE, REAL_LE_LMUL,
        REAL_LE_MUL, REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_TRANS, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_MUL_SYM, .. } := D.core2
  let { REAL_NEG_0, REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_POS, REAL_POW_2, REAL_POW_LT,
        REAL_SUB_REFL, REAL_SUB_RZERO, SIMPLE_EXPECTATION_COMPOSE_SUM, SIN_0,
        SIN_BOUND, SUBSET, SUBSET_TRANS, SUM_CLAUSES_NUMSEG, SUM_EQ, SUM_IMAGE,
        SUM_SUPERSET, TRIVIAL_LIMIT_SEQUENTIALLY, o_DEF, real_div, real_integrable_on,
        simple_char_fn_im, simple_char_fn_re, .. } := D.core3
  let { BERNOULLI_RV_PROB_ZERO, bernoulli_rv, binomial_rv, .. } := BDistributions01
  let { EXPONENTIAL_DENSITY_INTEGRAL, EXPONENTIAL_LIMIT_POSINFINITY,
        exponential_density, .. } := BDistributions04
  let { COS_HAS_REAL_INTEGRAL, uniform_density, .. } := BDistributions05
  -- @@SCOPE END

  let SIN_HAS_REAL_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"--(c2:real) / t - --(c1) / t = (c1 - c2) / t")
    prove
      r"!a b t. a <= b /\ ~(t = &0) ==>
      ((\x. sin(t * x)) has_real_integral
       (cos(t * a) - cos(t * b)) / t) (real_interval[a,b])"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\x:real. --(cos(t * x)) / t"), (← q r"\x:real. sin(t * x)"), (← q r"a:real"), (← q r"b:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN UNDISCH_TAC (← q r"~(t = &0)") THEN CONV_TAC REAL_FIELD, REWRITE_TAC [r1]])

  let UNIFORM_CHAR_FN_RE ← prove
    r"!a b t. a < b /\ ~(t = &0) ==>
    ((\x. uniform_density a b x * cos(t * x)) has_real_integral
     (sin(t * b) - sin(t * a)) / (t * (b - a))) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:real. uniform_density a b x * cos(t * x)) =
     (\x. if x IN real_interval[a,b] then inv(b - a) * cos(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL, uniform_density] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN SUBGOAL_THEN (← q r"(sin(t * b) - sin(t * a)) / (t * (b - a)) =
     inv(b - a) * ((sin(t * b) - sin(t * a)) / t)") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(b - a = &0)") THEN UNDISCH_TAC (← q r"~(t = &0)") THEN CONV_TAC REAL_FIELD, MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC COS_HAS_REAL_INTEGRAL THEN ASM_REAL_ARITH_TAC])

  let UNIFORM_CHAR_FN_IM ← prove
    r"!a b t. a < b /\ ~(t = &0) ==>
    ((\x. uniform_density a b x * sin(t * x)) has_real_integral
     (cos(t * a) - cos(t * b)) / (t * (b - a))) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:real. uniform_density a b x * sin(t * x)) =
     (\x. if x IN real_interval[a,b] then inv(b - a) * sin(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL, uniform_density] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN SUBGOAL_THEN (← q r"(cos(t * a) - cos(t * b)) / (t * (b - a)) =
     inv(b - a) * ((cos(t * a) - cos(t * b)) / t)") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(b - a = &0)") THEN UNDISCH_TAC (← q r"~(t = &0)") THEN CONV_TAC REAL_FIELD, MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC SIN_HAS_REAL_INTEGRAL THEN ASM_REAL_ARITH_TAC])

  let EXP_COS_ANTIDERIV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < a /\ &0 <= b ==> ~(a + b = &0)")
    prove
      r"!l t x. &0 < l ==>
      ((\x. exp(--l * x) * (--l * cos(t * x) + t * sin(t * x)) /
            (l pow 2 + t pow 2))
       has_real_derivative (exp(--l * x) * cos(t * x))) (atreal x)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(l pow 2 + t pow 2 = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_POW_2]], ALL_TAC] THEN REAL_DIFF_TAC THEN UNDISCH_TAC (← q r"~(l pow 2 + t pow 2 = &0)") THEN UNDISCH_TAC (← q r"&0 < l") THEN CONV_TAC REAL_FIELD)

  let EXP_SIN_ANTIDERIV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < a /\ &0 <= b ==> ~(a + b = &0)")
    prove
      r"!l t x. &0 < l ==>
      ((\x. exp(--l * x) * (--l * sin(t * x) - t * cos(t * x)) /
            (l pow 2 + t pow 2))
       has_real_derivative (exp(--l * x) * sin(t * x))) (atreal x)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(l pow 2 + t pow 2 = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_POW_2]], ALL_TAC] THEN REAL_DIFF_TAC THEN UNDISCH_TAC (← q r"~(l pow 2 + t pow 2 = &0)") THEN UNDISCH_TAC (← q r"&0 < l") THEN CONV_TAC REAL_FIELD)

  let EXP_COS_INTEGRAL_INTERVAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < a /\ &0 <= b ==> ~(a + b = &0)")
    prove
      r"!l t k. &0 < l /\ &0 <= k ==>
      ((\x. exp(--l * x) * cos(t * x)) has_real_integral
       (l - exp(--l * k) * (l * cos(t * k) - t * sin(t * k))) /
       (l pow 2 + t pow 2))
      (real_interval[&0,k])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(l pow 2 + t pow 2 = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_POW_2]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\x:real. exp(--l * x) * (--l * cos(t * x) + t * sin(t * x)) /
                (l pow 2 + t pow 2)"), (← q r"\x:real. exp(--l * x) * cos(t * x)"), (← q r"&0"), (← q r"k:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN MATCH_MP_TAC EXP_COS_ANTIDERIV THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"exp(--l * k) * (--l * cos(t * k) + t * sin(t * k)) /
        (l pow 2 + t pow 2) -
        exp(--l * &0) * (--l * cos(t * &0) + t * sin(t * &0)) /
        (l pow 2 + t pow 2) =
        (l - exp(--l * k) * (l * cos(t * k) - t * sin(t * k))) /
        (l pow 2 + t pow 2)") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [COS_0, SIN_0, REAL_EXP_0, REAL_MUL_RZERO, REAL_NEG_0, REAL_MUL_LID, REAL_ADD_RID, REAL_MUL_RID] THEN UNDISCH_TAC (← q r"~(l pow 2 + t pow 2 = &0)") THEN CONV_TAC REAL_FIELD])

  let EXP_SIN_INTEGRAL_INTERVAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < a /\ &0 <= b ==> ~(a + b = &0)")
    prove
      r"!l t k. &0 < l /\ &0 <= k ==>
      ((\x. exp(--l * x) * sin(t * x)) has_real_integral
       (t - exp(--l * k) * (l * sin(t * k) + t * cos(t * k))) /
       (l pow 2 + t pow 2))
      (real_interval[&0,k])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(l pow 2 + t pow 2 = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_POW_2]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\x:real. exp(--l * x) * (--l * sin(t * x) - t * cos(t * x)) /
                (l pow 2 + t pow 2)"), (← q r"\x:real. exp(--l * x) * sin(t * x)"), (← q r"&0"), (← q r"k:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN MATCH_MP_TAC EXP_SIN_ANTIDERIV THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"exp(--l * k) * (--l * sin(t * k) - t * cos(t * k)) /
        (l pow 2 + t pow 2) -
        exp(--l * &0) * (--l * sin(t * &0) - t * cos(t * &0)) /
        (l pow 2 + t pow 2) =
        (t - exp(--l * k) * (l * sin(t * k) + t * cos(t * k))) /
        (l pow 2 + t pow 2)") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [COS_0, SIN_0, REAL_EXP_0, REAL_MUL_RZERO, REAL_NEG_0, REAL_MUL_LID, REAL_SUB_RZERO, REAL_MUL_RID] THEN UNDISCH_TAC (← q r"~(l pow 2 + t pow 2 = &0)") THEN CONV_TAC REAL_FIELD])

  let EXPONENTIAL_DENSITY_INTEGRABLE_NONNEG ← prove
    r"!l. &0 < l ==>
    (\x. if &0 <= x then l * exp(--l * x) else &0)
    real_integrable_on (:real)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"&1") THEN SUBGOAL_THEN (← q r"(\x:real. if &0 <= x then l * exp(--l * x) else &0) =
     (\x. if x IN {x | &0 <= x} then l * exp(--l * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_ELIM_THM], ALL_TAC] THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN ASM_SIMP_TAC [EXPONENTIAL_DENSITY_INTEGRAL])

  let EXPONENTIAL_CHAR_FN_RE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs(a * c) <= abs a /\ abs(b * s) <= abs b
      ==> abs(a * c - b * s) <= abs a + abs b")
    let r2 ← REAL_ARITH (← q r"l * e * c:real = l * (e * c)")
    let r3 ← REAL_ARITH (← q r"l * e * c:real = l * (e * c)")
    let r4 ← REAL_ARITH (← q r"(if &0 <= x then l * e else &0) * c =
     (if &0 <= x then l * e * c else &0)")
    let r5 ← REAL_ARITH (← q r"&0 < a /\ &0 <= b ==> ~(a + b = &0)")
    prove
      r"!l t. &0 < l ==>
      ((\x. exponential_density l x * cos(t * x)) has_real_integral
       l pow 2 / (l pow 2 + t pow 2)) {x | &0 <= x}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(l pow 2 + t pow 2 = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r5 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_POW_2]], ALL_TAC] THEN REWRITE_TAC [exponential_density] THEN REWRITE_TAC [r4] THEN ONCE_REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV)] THEN REWRITE_TAC [IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"(\x:real. if &0 <= x then if &0 <= x then l * exp(--l * x) * cos(t * x)
                 else &0 else &0) =
       (\x. if &0 <= x then l * exp(--l * x) * cos(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"g = \x:real. if &0 <= x then l * exp(--l * x) * cos(t * x) else &0") THEN ABBREV_TAC (← q r"f = \k x:real. if &0 <= x /\ x <= &k then l * exp(--l * x) * cos(t * x)
                      else &0") THEN ABBREV_TAC (← q r"h = \x:real. if &0 <= x then l * exp(--l * x) else &0") THEN SUBGOAL_THEN (← q r"g real_integrable_on (:real) /\
       ((\k. real_integral (:real) (f k)) ---> real_integral (:real) g)
       sequentially") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC REAL_DOMINATED_CONVERGENCE THEN EXISTS_TAC (← q r"h:real->real") THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * exp(--l * x) * cos(t * x)
              else &0) =
         (\x. if x IN real_interval[&0,&k]
              then l * exp(--l * x) * cos(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"l * (l - exp(--l * &k) *
         (l * cos(t * &k) - t * sin(t * &k))) /
         (l pow 2 + t pow 2)") THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN ONCE_REWRITE_TAC [r3] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC EXP_COS_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], EXPAND_TAC "h" THEN ASM_SIMP_TAC [EXPONENTIAL_DENSITY_INTEGRABLE_NONNEG], X_GEN_TAC (← q r"k:num") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN EXPAND_TAC "h" THEN ASM_CASES_TAC (← q r"&0 <= x") THENL [ASM_REWRITE_TAC [] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs l = l") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(exp(--l * x)) = exp(--l * x)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [REAL_ABS_REFL, REAL_EXP_POS_LE], ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_POS_LE]], REWRITE_TAC [COS_BOUND]], REWRITE_TAC [REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_POS_LE]]], ASM_REWRITE_TAC [REAL_ABS_NUM, REAL_LE_REFL]], X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN EXPAND_TAC "g" THEN ASM_CASES_TAC (← q r"&0 <= x") THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x:real") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"x <= &n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE], ASM_REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC], ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) g = l pow 2 / (l pow 2 + t pow 2)") (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← SYM th)] THEN REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_INTEGRAL)] THEN ASM_REWRITE_TAC [])) THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN EXISTS_TAC (← q r"\k:num. real_integral (:real) ((f:num->real->real) k)") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN SUBGOAL_THEN (← q r"(\k. real_integral (:real) ((f:num->real->real) k)) =
       (\k. l * (l - exp(--l * &k) *
         (l * cos(t * &k) - t * sin(t * &k))) /
         (l pow 2 + t pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * exp(--l * x) * cos(t * x)
             else &0) =
        (\x. if x IN real_interval[&0,&k]
             then l * exp(--l * x) * cos(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN ONCE_REWRITE_TAC [r2] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC EXP_COS_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], ALL_TAC] THEN GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [real_div] THEN GEN_REWRITE_TAC (RATOR_CONV o (RAND_CONV o (RATOR_CONV o RAND_CONV))) [REAL_POW_2] THEN GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [(← GSYM REAL_MUL_ASSOC)] THEN MATCH_MP_TAC REALLIM_LMUL THEN GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [(← GSYM real_div)] THEN SUBGOAL_THEN (← q r"l / (l pow 2 + t pow 2) =
       (l - &0) / (l pow 2 + t pow 2)") SUBST1_TAC THENL [REWRITE_TAC [REAL_SUB_RZERO], ALL_TAC] THEN MATCH_MP_TAC REALLIM_DIV THEN ASM_REWRITE_TAC [REALLIM_CONST] THEN MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC [REALLIM_CONST] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\k:num. (abs l + abs t) * exp(--l * &k)") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_EXP] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN REWRITE_TAC [COS_BOUND, SIN_BOUND], MATCH_MP_TAC REALLIM_NULL_LMUL THEN MP_TAC (← SPEC (← q r"l:real") EXPONENTIAL_LIMIT_POSINFINITY) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (MATCH_MP REALLIM_POSINFINITY_SEQUENTIALLY)) THEN REWRITE_TAC []])

  let EXPONENTIAL_CHAR_FN_IM ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs(a * s) <= abs a /\ abs(b * c) <= abs b
      ==> abs(a * s + b * c) <= abs a + abs b")
    let r2 ← REAL_ARITH (← q r"l * e * s:real = l * (e * s)")
    let r3 ← REAL_ARITH (← q r"l * e * s:real = l * (e * s)")
    let r4 ← REAL_ARITH (← q r"(if &0 <= x then l * e else &0) * s =
     (if &0 <= x then l * e * s else &0)")
    let r5 ← REAL_ARITH (← q r"&0 < a /\ &0 <= b ==> ~(a + b = &0)")
    prove
      r"!l t. &0 < l ==>
      ((\x. exponential_density l x * sin(t * x)) has_real_integral
       l * t / (l pow 2 + t pow 2)) {x | &0 <= x}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(l pow 2 + t pow 2 = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r5 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_POW_2]], ALL_TAC] THEN REWRITE_TAC [exponential_density] THEN REWRITE_TAC [r4] THEN ONCE_REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV)] THEN REWRITE_TAC [IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"(\x:real. if &0 <= x then if &0 <= x then l * exp(--l * x) * sin(t * x)
                 else &0 else &0) =
       (\x. if &0 <= x then l * exp(--l * x) * sin(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"g = \x:real. if &0 <= x then l * exp(--l * x) * sin(t * x) else &0") THEN ABBREV_TAC (← q r"f = \k x:real. if &0 <= x /\ x <= &k then l * exp(--l * x) * sin(t * x)
                      else &0") THEN ABBREV_TAC (← q r"h = \x:real. if &0 <= x then l * exp(--l * x) else &0") THEN SUBGOAL_THEN (← q r"g real_integrable_on (:real) /\
       ((\k. real_integral (:real) (f k)) ---> real_integral (:real) g)
       sequentially") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC REAL_DOMINATED_CONVERGENCE THEN EXISTS_TAC (← q r"h:real->real") THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * exp(--l * x) * sin(t * x)
              else &0) =
         (\x. if x IN real_interval[&0,&k]
              then l * exp(--l * x) * sin(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"l * (t - exp(--l * &k) *
         (l * sin(t * &k) + t * cos(t * &k))) /
         (l pow 2 + t pow 2)") THEN REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN ONCE_REWRITE_TAC [r3] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC EXP_SIN_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], EXPAND_TAC "h" THEN ASM_SIMP_TAC [EXPONENTIAL_DENSITY_INTEGRABLE_NONNEG], X_GEN_TAC (← q r"k:num") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN EXPAND_TAC "h" THEN ASM_CASES_TAC (← q r"&0 <= x") THENL [ASM_REWRITE_TAC [] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs l = l") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(exp(--l * x)) = exp(--l * x)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [REAL_ABS_REFL, REAL_EXP_POS_LE], ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_POS_LE]], REWRITE_TAC [SIN_BOUND]], REWRITE_TAC [REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_POS_LE]]], ASM_REWRITE_TAC [REAL_ABS_NUM, REAL_LE_REFL]], X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN EXPAND_TAC "f" THEN EXPAND_TAC "g" THEN ASM_CASES_TAC (← q r"&0 <= x") THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x:real") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"x <= &n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE], ASM_REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC], ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) g = l * t / (l pow 2 + t pow 2)") (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← SYM th)] THEN REWRITE_TAC [(← GSYM HAS_REAL_INTEGRAL_INTEGRAL)] THEN ASM_REWRITE_TAC [])) THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN EXISTS_TAC (← q r"\k:num. real_integral (:real) ((f:num->real->real) k)") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN SUBGOAL_THEN (← q r"(\k. real_integral (:real) ((f:num->real->real) k)) =
       (\k. l * (t - exp(--l * &k) *
         (l * sin(t * &k) + t * cos(t * &k))) /
         (l pow 2 + t pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"k:num") THEN EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\x. if &0 <= x /\ x <= &k then l * exp(--l * x) * sin(t * x)
             else &0) =
        (\x. if x IN real_interval[&0,&k]
             then l * exp(--l * x) * sin(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_REAL_INTERVAL] THEN MESON_TAC [], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN ONCE_REWRITE_TAC [r2] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC EXP_SIN_INTEGRAL_INTERVAL THEN ASM_REWRITE_TAC [REAL_POS]], ALL_TAC] THEN MATCH_MP_TAC REALLIM_LMUL THEN SUBGOAL_THEN (← q r"t / (l pow 2 + t pow 2) =
       (t - &0) / (l pow 2 + t pow 2)") SUBST1_TAC THENL [REWRITE_TAC [REAL_SUB_RZERO], ALL_TAC] THEN MATCH_MP_TAC REALLIM_DIV THEN ASM_REWRITE_TAC [REALLIM_CONST] THEN MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC [REALLIM_CONST] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\k:num. (abs l + abs t) * exp(--l * &k)") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_EXP] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN REWRITE_TAC [SIN_BOUND, COS_BOUND], MATCH_MP_TAC REALLIM_NULL_LMUL THEN MP_TAC (← SPEC (← q r"l:real") EXPONENTIAL_LIMIT_POSINFINITY) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (MATCH_MP REALLIM_POSINFINITY_SEQUENTIALLY)) THEN REWRITE_TAC []])

  let BERNOULLI_CHAR_FN_RE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"1 = SUC 0")
    let r2 ← ARITH_RULE (← q r"0 <= 1")
    prove
      r"!p:A prob_space X q t. bernoulli_rv p X q ==>
       simple_char_fn_re p X t = (&1 - q) + q * cos t"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [bernoulli_rv])) THEN REWRITE_TAC [simple_char_fn_re] THEN FIRST_ASSUM (fun th => tactic_of do pure (MP_TAC (← MATCH_MP SIMPLE_EXPECTATION_COMPOSE_SUM th))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"\u:real. cos(t * u)"))) THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"IMAGE (X:A->real) (prob_carrier p) SUBSET IMAGE (\k:num. &k) (0..1)") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_NUMSEG, LE_0] THEN ASM_MESON_TAC [r2, LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (IMAGE (X:A->real) (prob_carrier p))
         (\u. cos(t * u) * prob p {x | x IN prob_carrier p /\ X x = u}) =
       sum (IMAGE (\k:num. &k) (0..1))
         (\u. cos(t * u) * prob (p:A prob_space)
                {x:A | x IN prob_carrier p /\ (X:A->real) x = u})") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_IMAGE, IN_NUMSEG, LE_0] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v} = {}") (fun th => REWRITE_TAC [th, PROB_EMPTY, REAL_MUL_RZERO]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN ASM_MESON_TAC []], ALL_TAC] THEN SIMP_TAC [FINITE_NUMSEG, SUM_IMAGE, IN_NUMSEG, LE_0, REAL_OF_NUM_EQ] THEN REWRITE_TAC [o_DEF] THEN BETA_TAC THEN REWRITE_TAC [r1, SUM_CLAUSES_NUMSEG, LE_0] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_MUL_RZERO, COS_0, REAL_MUL_LID, REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x:A | x IN prob_carrier p /\ (X:A->real) x = &0} =
       &1 - q") SUBST1_TAC THENL [MATCH_MP_TAC BERNOULLI_RV_PROB_ZERO THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let BERNOULLI_CHAR_FN_IM ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"1 = SUC 0")
    let r2 ← ARITH_RULE (← q r"0 <= 1")
    prove
      r"!p:A prob_space X q t. bernoulli_rv p X q ==>
       simple_char_fn_im p X t = q * sin t"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [bernoulli_rv])) THEN REWRITE_TAC [simple_char_fn_im] THEN FIRST_ASSUM (fun th => tactic_of do pure (MP_TAC (← MATCH_MP SIMPLE_EXPECTATION_COMPOSE_SUM th))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"\u:real. sin(t * u)"))) THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"IMAGE (X:A->real) (prob_carrier p) SUBSET IMAGE (\k:num. &k) (0..1)") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_NUMSEG, LE_0] THEN ASM_MESON_TAC [r2, LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (IMAGE (X:A->real) (prob_carrier p))
         (\u. sin(t * u) * prob p {x | x IN prob_carrier p /\ X x = u}) =
       sum (IMAGE (\k:num. &k) (0..1))
         (\u. sin(t * u) * prob (p:A prob_space)
                {x:A | x IN prob_carrier p /\ (X:A->real) x = u})") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_IMAGE, IN_NUMSEG, LE_0] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v} = {}") (fun th => REWRITE_TAC [th, PROB_EMPTY, REAL_MUL_RZERO]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN ASM_MESON_TAC []], ALL_TAC] THEN SIMP_TAC [FINITE_NUMSEG, SUM_IMAGE, IN_NUMSEG, LE_0, REAL_OF_NUM_EQ] THEN REWRITE_TAC [o_DEF] THEN BETA_TAC THEN REWRITE_TAC [r1, SUM_CLAUSES_NUMSEG, LE_0] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_MUL_RZERO, SIN_0, REAL_MUL_LZERO, REAL_ADD_LID, REAL_MUL_RID] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let BINOMIAL_CHAR_FN_RE ← prove
    r"!p:A prob_space X n q t. binomial_rv p X n q ==>
     simple_char_fn_re p X t =
     sum (0..n) (\k. &(binom(n,k)) * q pow k * (&1 - q) pow (n - k) *
                     cos(t * &k))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [binomial_rv] THEN STRIP_TAC THEN REWRITE_TAC [simple_char_fn_re] THEN FIRST_ASSUM (fun th => tactic_of do pure (MP_TAC (← MATCH_MP SIMPLE_EXPECTATION_COMPOSE_SUM th))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"\u:real. cos(t * u)"))) THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"IMAGE (X:A->real) (prob_carrier p) SUBSET {&k | k <= n}") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (IMAGE (X:A->real) (prob_carrier p))
       (\u. cos(t * u) * prob p {x | x IN prob_carrier p /\ X x = u}) =
     sum (IMAGE (\k:num. &k) (0..n))
       (\u. cos(t * u) * prob (p:A prob_space)
              {x:A | x IN prob_carrier p /\ (X:A->real) x = u})") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (MATCH_MP (← REWRITE_RULE [IMP_CONJ] SUBSET_TRANS))) THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, LE_0] THEN MESON_TAC [], X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_IMAGE, IN_NUMSEG, LE_0] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v} = {}") (fun th => REWRITE_TAC [th, PROB_EMPTY, REAL_MUL_RZERO]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN ASM_MESON_TAC []], ALL_TAC] THEN SIMP_TAC [FINITE_NUMSEG, SUM_IMAGE, IN_NUMSEG, LE_0, REAL_OF_NUM_EQ] THEN REWRITE_TAC [o_DEF] THEN BETA_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_NUMSEG, LE_0] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x:A | x IN prob_carrier p /\ (X:A->real) x = &k} =
     &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)") SUBST1_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC])

  let BINOMIAL_CHAR_FN_IM ← prove
    r"!p:A prob_space X n q t. binomial_rv p X n q ==>
     simple_char_fn_im p X t =
     sum (0..n) (\k. &(binom(n,k)) * q pow k * (&1 - q) pow (n - k) *
                     sin(t * &k))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [binomial_rv] THEN STRIP_TAC THEN REWRITE_TAC [simple_char_fn_im] THEN FIRST_ASSUM (fun th => tactic_of do pure (MP_TAC (← MATCH_MP SIMPLE_EXPECTATION_COMPOSE_SUM th))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"\u:real. sin(t * u)"))) THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"IMAGE (X:A->real) (prob_carrier p) SUBSET {&k | k <= n}") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (IMAGE (X:A->real) (prob_carrier p))
       (\u. sin(t * u) * prob p {x | x IN prob_carrier p /\ X x = u}) =
     sum (IMAGE (\k:num. &k) (0..n))
       (\u. sin(t * u) * prob (p:A prob_space)
              {x:A | x IN prob_carrier p /\ (X:A->real) x = u})") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (MATCH_MP (← REWRITE_RULE [IMP_CONJ] SUBSET_TRANS))) THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, LE_0] THEN MESON_TAC [], X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_IMAGE, IN_NUMSEG, LE_0] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v} = {}") (fun th => REWRITE_TAC [th, PROB_EMPTY, REAL_MUL_RZERO]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN ASM_MESON_TAC []], ALL_TAC] THEN SIMP_TAC [FINITE_NUMSEG, SUM_IMAGE, IN_NUMSEG, LE_0, REAL_OF_NUM_EQ] THEN REWRITE_TAC [o_DEF] THEN BETA_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_NUMSEG, LE_0] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x:A | x IN prob_carrier p /\ (X:A->real) x = &k} =
     &(binom(n,k)) * q pow k * (&1 - q) pow (n - k)") SUBST1_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { SIN_HAS_REAL_INTEGRAL, UNIFORM_CHAR_FN_RE, UNIFORM_CHAR_FN_IM,
           EXP_COS_ANTIDERIV, EXP_SIN_ANTIDERIV, EXP_COS_INTEGRAL_INTERVAL,
           EXP_SIN_INTEGRAL_INTERVAL, EXPONENTIAL_DENSITY_INTEGRABLE_NONNEG,
           EXPONENTIAL_CHAR_FN_RE, EXPONENTIAL_CHAR_FN_IM, BERNOULLI_CHAR_FN_RE,
           BERNOULLI_CHAR_FN_IM, BINOMIAL_CHAR_FN_RE, BINOMIAL_CHAR_FN_IM }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- distributions.ml phrases from line 4525 to 5268                        -/
/- ---------------------------------------------------------------------- -/

structure Distributions07 where
  -- @@FIELDS
  POISSON_CHAR_FN_RE : thm
  POISSON_CHAR_FN_IM : thm
  GEOMETRIC_CHAR_FN_RE : thm
  GEOMETRIC_CHAR_FN_IM : thm
  has_density : thm
  HAS_DENSITY_RV : thm
  HAS_DENSITY_NONNEG : thm
  HAS_DENSITY_INTEGRAL_ONE : thm
  HAS_DENSITY_INTERVAL_PROB : thm
  HAS_DENSITY_INTEGRABLE : thm
  LOTUS_BOUNDED_CONTINUOUS : thm
  LOTUS_NONNEG_CONTINUOUS : thm
  LOTUS_CONTINUOUS : thm
  LOTUS_COS : thm
  LOTUS_SIN : thm
  normal_distributed : thm
  uniform_distributed : thm
  exponential_distributed : thm
  CHAR_FN_RE_NORMAL_DIST : thm
  CHAR_FN_IM_NORMAL_DIST : thm
  CHAR_FN_RE_UNIFORM_DIST : thm
  CHAR_FN_IM_UNIFORM_DIST : thm
  CHAR_FN_RE_EXPONENTIAL_DIST : thm
  CHAR_FN_IM_EXPONENTIAL_DIST : thm
  EXPECTATION_NORMAL_DIST : thm
  VARIANCE_NORMAL_DIST : thm
  EXPECTATION_UNIFORM_DIST : thm
  VARIANCE_UNIFORM_DIST : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupDistributions07 [HolBase] (D : DistributionsDeps) (BDistributions01 : Distributions01) (BDistributions04 : Distributions04) (BDistributions05 : Distributions05) (BDistributions06 : Distributions06) :
    ExceptT String IO Distributions07 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_RING, new_definition, .. } := D
  let { ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT,
        ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE, CEXP_CONVERGES, CEXP_N,
        COMPLEX_DIV_1, COMPLEX_INV_CNJ, COMPLEX_MUL_LID, COMPLEX_NORM_CX,
        COMPLEX_NORM_MUL, COMPLEX_POW_MUL, COMPLEX_SQNORM,
        CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET, COS_BOUND, CX_INV, CX_POW,
        DOMINATED_CONVERGENCE, ETA_AX, EVENTUALLY_SEQUENTIALLY, EXPECTATION_MONO,
        EXPECTATION_POS, EXPECTATION_SUB, FORALL_IN_GSPEC, FUN_EQ_THM,
        HAS_REAL_INTEGRAL_RESTRICT_UNIV, IM_CEXP, IM_CNJ, IM_CX, IM_MUL_CX, IM_MUL_II,
        IM_SUB, INTEGRABLE_BOUNDED, INTEGRABLE_CONST, INTEGRABLE_MAX, INTEGRABLE_NEG,
        IN_ELIM_THM, IN_FROM, IN_IMAGE, IN_UNIV,
        NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE, NORM_CEXP_II, RANDOM_VARIABLE_CMUL,
        RANDOM_VARIABLE_COMP_CONTINUOUS, RANDOM_VARIABLE_CONST, RANDOM_VARIABLE_COS,
        RANDOM_VARIABLE_MIN, RANDOM_VARIABLE_SIN, .. } := D.core1
  let { REALLIM_EVENTUALLY, REALLIM_SEQUENTIALLY, REALLIM_UNIQUE, REAL_ARCH_SIMPLE,
        REAL_CLOSED_UNIV, REAL_CONTINUOUS_ON_COMPOSE, REAL_CONTINUOUS_ON_CONST,
        REAL_CONTINUOUS_ON_COS, REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_LMUL,
        REAL_CONTINUOUS_ON_MAX, REAL_CONTINUOUS_ON_MIN, REAL_CONTINUOUS_ON_NEG,
        REAL_CONTINUOUS_ON_POW, REAL_CONTINUOUS_ON_SIN, REAL_CONTINUOUS_ON_SUB,
        REAL_EXP_0, REAL_EXP_ADD, REAL_INTEGRABLE_SUB, REAL_INTEGRAL_SUB,
        REAL_INTEGRAL_UNIQUE, REAL_LE_ANTISYM, REAL_LE_MAX, REAL_LE_MIN, REAL_LE_MUL,
        REAL_LE_RMUL, REAL_LE_TRANS, REAL_MIN_LE, REAL_MONOTONE_CONVERGENCE_INCREASING,
        REAL_MUL_AC, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_RID, REAL_MUL_RZERO, .. } := D.core2
  let { REAL_NEG_0, REAL_NOT_LT, REAL_OF_NUM_LE, REAL_POS, REAL_SERIES_LMUL,
        REAL_SUB_RDISTRIB, REAL_SUMS_EQ, REAL_SUMS_IM, REAL_SUMS_RE, RE_CEXP, RE_CNJ,
        RE_CX, RE_MUL_CX, RE_MUL_II, RE_SUB, SIN_BOUND, SIN_CIRCLE, SUMS_GP,
        TRIVIAL_LIMIT_SEQUENTIALLY, char_fn_im, char_fn_re, complex_div, complex_pow,
        o_DEF, o_THM, real_bounded, real_div, real_integrable_on, real_min, variance, .. } := D.core3
  let { geometric_pmf, poisson_pmf, .. } := BDistributions01
  let { NORMAL_MEAN_INTEGRAL, NORMAL_VARIANCE_INTEGRAL, exponential_density, .. } := BDistributions04
  let { NORMAL_CHAR_FN_IM, NORMAL_CHAR_FN_RE, UNIFORM_MEAN_INTEGRAL,
        UNIFORM_VARIANCE_INTEGRAL, .. } := BDistributions05
  let { EXPONENTIAL_CHAR_FN_IM, EXPONENTIAL_CHAR_FN_RE, UNIFORM_CHAR_FN_IM,
        UNIFORM_CHAR_FN_RE, .. } := BDistributions06
  -- @@SCOPE END

  let POISSON_CHAR_FN_RE ← prove
    r"!lam t. &0 <= lam ==>
    ((\k. cos(t * &k) * poisson_pmf lam k) real_sums
     exp(lam * (cos t - &1)) * cos(lam * sin t)) (from 0)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"Cx(lam) * cexp(ii * Cx(t))") CEXP_CONVERGES) THEN DISCH_THEN (MP_TAC o (MATCH_MP REAL_SUMS_RE)) THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"exp(--lam)")) o (MATCH_MP REAL_SERIES_LMUL))) THEN SUBGOAL_THEN (← q r"exp(--lam) * Re(cexp(Cx(lam) * cexp(ii * Cx(t)))) =
     exp(lam * (cos t - &1)) * cos(lam * sin t)") ASSUME_TAC THENL [REWRITE_TAC [RE_CEXP, RE_MUL_CX, IM_MUL_CX, RE_CEXP, IM_CEXP, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_MUL_RZERO, REAL_EXP_0, REAL_MUL_RID, REAL_MUL_LID] THEN ONCE_REWRITE_TAC [REAL_MUL_ASSOC] THEN REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC (← q r"\n:num. exp(--lam) *
    (Re o (\n. (Cx lam * cexp (ii * Cx t)) pow n /
               Cx (&(FACT n)))) n") THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN REWRITE_TAC [o_THM] THEN BETA_TAC THEN REWRITE_TAC [COMPLEX_POW_MUL, (← GSYM CX_POW), (← GSYM CEXP_N), complex_div, (← GSYM CX_INV), RE_MUL_CX] THEN REWRITE_TAC [RE_CEXP, IM_MUL_CX, RE_MUL_CX, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_MUL_RZERO, REAL_EXP_0, REAL_MUL_RID, REAL_MUL_LID] THEN REWRITE_TAC [poisson_pmf, real_div, REAL_MUL_AC])

  let POISSON_CHAR_FN_IM ← prove
    r"!lam t. &0 <= lam ==>
    ((\k. sin(t * &k) * poisson_pmf lam k) real_sums
     exp(lam * (cos t - &1)) * sin(lam * sin t)) (from 0)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"Cx(lam) * cexp(ii * Cx(t))") CEXP_CONVERGES) THEN DISCH_THEN (MP_TAC o (MATCH_MP REAL_SUMS_IM)) THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"exp(--lam)")) o (MATCH_MP REAL_SERIES_LMUL))) THEN SUBGOAL_THEN (← q r"exp(--lam) * Im(cexp(Cx(lam) * cexp(ii * Cx(t)))) =
     exp(lam * (cos t - &1)) * sin(lam * sin t)") ASSUME_TAC THENL [REWRITE_TAC [IM_CEXP, RE_MUL_CX, IM_MUL_CX, RE_CEXP, IM_CEXP, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_MUL_RZERO, REAL_EXP_0, REAL_MUL_RID, REAL_MUL_LID] THEN ONCE_REWRITE_TAC [REAL_MUL_ASSOC] THEN REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC (← q r"\n:num. exp(--lam) *
    (Im o (\n. (Cx lam * cexp (ii * Cx t)) pow n /
               Cx (&(FACT n)))) n") THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN REWRITE_TAC [o_THM] THEN BETA_TAC THEN REWRITE_TAC [COMPLEX_POW_MUL, (← GSYM CX_POW), (← GSYM CEXP_N), complex_div, (← GSYM CX_INV), IM_MUL_CX] THEN REWRITE_TAC [IM_CEXP, RE_MUL_CX, IM_MUL_CX, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_MUL_RZERO, REAL_EXP_0, REAL_MUL_RID, REAL_MUL_LID] THEN REWRITE_TAC [poisson_pmf, real_div, REAL_MUL_AC])

  let GEOMETRIC_CHAR_FN_RE ← prove
    r"!p t. &0 < p /\ p <= &1 ==>
    ((\k. cos(t * &k) * geometric_pmf p k) real_sums
     p * (&1 - (&1 - p) * cos t) /
     (&1 - &2 * (&1 - p) * cos t + (&1 - p) pow 2)) (from 0)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"norm(Cx(&1 - p) * cexp(ii * Cx t)) < &1") ASSUME_TAC THENL [REWRITE_TAC [COMPLEX_NORM_MUL, NORM_CEXP_II, REAL_MUL_RID, COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_ASSUM (MP_TAC o ((SPEC (← q r"0")) o (MATCH_MP SUMS_GP))) THEN REWRITE_TAC [complex_pow, COMPLEX_DIV_1] THEN DISCH_THEN (MP_TAC o (MATCH_MP REAL_SUMS_RE)) THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"p:real")) o (MATCH_MP REAL_SERIES_LMUL))) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"p * Re(Cx(&1) / (Cx(&1) - Cx(&1 - p) * cexp(ii * Cx t))) =
     p * (&1 - (&1 - p) * cos t) /
     (&1 - &2 * (&1 - p) * cos t + (&1 - p) pow 2)") ASSUME_TAC THENL [ONCE_REWRITE_TAC [complex_div] THEN REWRITE_TAC [COMPLEX_MUL_LID] THEN ONCE_REWRITE_TAC [COMPLEX_INV_CNJ] THEN ONCE_REWRITE_TAC [complex_div] THEN REWRITE_TAC [(← GSYM CX_POW), (← GSYM CX_INV), RE_MUL_CX, RE_CNJ] THEN REWRITE_TAC [RE_SUB, RE_CX, RE_MUL_CX, RE_CEXP, IM_MUL_II, RE_MUL_II, IM_CX, RE_CX, REAL_NEG_0, REAL_EXP_0, REAL_MUL_LID] THEN REWRITE_TAC [COMPLEX_SQNORM, RE_SUB, IM_SUB, RE_CX, IM_CX, RE_MUL_CX, IM_MUL_CX, RE_CEXP, IM_CEXP, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_EXP_0, REAL_MUL_LID] THEN SUBGOAL_THEN (← q r"(&1 - (&1 - p) * cos t) pow 2 + (&0 - (&1 - p) * sin t) pow 2 =
      &1 - &2 * (&1 - p) * cos t + (&1 - p) pow 2") SUBST1_TAC THENL [MP_TAC (← SPEC (← q r"t:real") SIN_CIRCLE) THEN CONV_TAC REAL_RING, REWRITE_TAC [real_div, REAL_MUL_AC]], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC (← q r"\n:num. p *
    (Re o (\k. (Cx(&1 - p) * cexp(ii * Cx t)) pow k)) n") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN REWRITE_TAC [o_THM] THEN BETA_TAC THEN REWRITE_TAC [COMPLEX_POW_MUL, (← GSYM CX_POW), (← GSYM CEXP_N), RE_MUL_CX, RE_CEXP, IM_MUL_CX, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_MUL_RZERO, REAL_EXP_0, REAL_MUL_RID, REAL_MUL_LID] THEN REWRITE_TAC [geometric_pmf, REAL_MUL_AC], ASM_MESON_TAC []])

  let GEOMETRIC_CHAR_FN_IM ← prove
    r"!p t. &0 < p /\ p <= &1 ==>
    ((\k. sin(t * &k) * geometric_pmf p k) real_sums
     p * (&1 - p) * sin t /
     (&1 - &2 * (&1 - p) * cos t + (&1 - p) pow 2)) (from 0)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"norm(Cx(&1 - p) * cexp(ii * Cx t)) < &1") ASSUME_TAC THENL [REWRITE_TAC [COMPLEX_NORM_MUL, NORM_CEXP_II, REAL_MUL_RID, COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_ASSUM (MP_TAC o ((SPEC (← q r"0")) o (MATCH_MP SUMS_GP))) THEN REWRITE_TAC [complex_pow, COMPLEX_DIV_1] THEN DISCH_THEN (MP_TAC o (MATCH_MP REAL_SUMS_IM)) THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"p:real")) o (MATCH_MP REAL_SERIES_LMUL))) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"p * Im(Cx(&1) / (Cx(&1) - Cx(&1 - p) * cexp(ii * Cx t))) =
     p * (&1 - p) * sin t /
     (&1 - &2 * (&1 - p) * cos t + (&1 - p) pow 2)") ASSUME_TAC THENL [ONCE_REWRITE_TAC [complex_div] THEN REWRITE_TAC [COMPLEX_MUL_LID] THEN ONCE_REWRITE_TAC [COMPLEX_INV_CNJ] THEN ONCE_REWRITE_TAC [complex_div] THEN REWRITE_TAC [(← GSYM CX_POW), (← GSYM CX_INV), IM_MUL_CX, IM_CNJ] THEN REWRITE_TAC [IM_SUB, IM_CX, IM_MUL_CX, IM_CEXP, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_EXP_0, REAL_MUL_LID] THEN REWRITE_TAC [COMPLEX_SQNORM, RE_SUB, IM_SUB, RE_CX, IM_CX, RE_MUL_CX, IM_MUL_CX, RE_CEXP, IM_CEXP, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_EXP_0, REAL_MUL_LID] THEN SUBGOAL_THEN (← q r"(&1 - (&1 - p) * cos t) pow 2 + (&0 - (&1 - p) * sin t) pow 2 =
      &1 - &2 * (&1 - p) * cos t + (&1 - p) pow 2") SUBST1_TAC THENL [MP_TAC (← SPEC (← q r"t:real") SIN_CIRCLE) THEN CONV_TAC REAL_RING, REWRITE_TAC [real_div, REAL_MUL_AC] THEN REAL_ARITH_TAC], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC (← q r"\n:num. p *
    (Im o (\k. (Cx(&1 - p) * cexp(ii * Cx t)) pow k)) n") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN REWRITE_TAC [o_THM] THEN BETA_TAC THEN REWRITE_TAC [COMPLEX_POW_MUL, (← GSYM CX_POW), (← GSYM CEXP_N), IM_MUL_CX, IM_CEXP, RE_MUL_CX, IM_MUL_CX, RE_MUL_II, IM_MUL_II, RE_CX, IM_CX, REAL_NEG_0, REAL_MUL_RZERO, REAL_EXP_0, REAL_MUL_RID, REAL_MUL_LID] THEN REWRITE_TAC [geometric_pmf, REAL_MUL_AC], ASM_MESON_TAC []])

  let has_density ← new_definition
    r"has_density (p:A prob_space) (X:A->real) (f:real->real) <=>
   random_variable p X /\
   (!u. &0 <= f u) /\
   (f has_real_integral &1) (:real) /\
   (!a b. a <= b ==>
     prob p {x | x IN prob_carrier p /\ a < X x /\ X x <= b} =
     real_integral (real_interval[a,b]) f) /\
   (!g M. (!u. abs(g u) <= M) /\ g real_continuous_on (:real) /\
          random_variable p (\x. g(X x))
     ==> integrable p (\x. g(X x)) /\
         expectation p (\x. g(X x)) =
         real_integral (:real) (\u. g u * f u))"

  let HAS_DENSITY_RV ← prove
    r"!p:A prob_space X f. has_density p X f ==> random_variable p X"
    (REWRITE_TAC [has_density] THEN MESON_TAC [])

  let HAS_DENSITY_NONNEG ← prove
    r"!p:A prob_space X f. has_density p X f ==> !u. &0 <= f u"
    (REWRITE_TAC [has_density] THEN MESON_TAC [])

  let HAS_DENSITY_INTEGRAL_ONE ← prove
    r"!p:A prob_space X f. has_density p X f
   ==> (f has_real_integral &1) (:real)"
    (REWRITE_TAC [has_density] THEN MESON_TAC [])

  let HAS_DENSITY_INTERVAL_PROB ← prove
    r"!p:A prob_space X f a b.
   has_density p X f /\ a <= b
   ==> prob p {x | x IN prob_carrier p /\ a < X x /\ X x <= b} =
       real_integral (real_interval[a,b]) f"
    (REWRITE_TAC [has_density] THEN MESON_TAC [])

  let HAS_DENSITY_INTEGRABLE ← prove
    r"!p:A prob_space X f. has_density p X f
   ==> f real_integrable_on (:real)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"&1") THEN ASM_MESON_TAC [HAS_DENSITY_INTEGRAL_ONE])

  let LOTUS_BOUNDED_CONTINUOUS ← prove
    r"!p:A prob_space X f g M.
   has_density p X f /\
   (!u. abs(g u) <= M) /\
   g real_continuous_on (:real) /\
   random_variable p (\x. g(X x))
   ==> integrable p (\x. g(X x)) /\
       expectation p (\x. g(X x)) =
       real_integral (:real) (\u. g u * f u)"
    (REWRITE_TAC [has_density] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"g:real->real"), (← q r"M:real")])) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [])

  let LOTUS_NONNEG_CONTINUOUS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= y ==> abs x <= y")
    let r2 ← REAL_ARITH (← q r"&0 <= x /\ x <= n ==> abs x <= n")
    let r3 ← REAL_ARITH (← q r"&0 <= x /\ x <= n ==> abs x <= n")
    let r4 ← REAL_ARITH (← q r"&0 <= x /\ x <= n ==> abs x <= n")
    let r5 ← REAL_ARITH (← q r"&0 <= x /\ x <= y ==> abs x <= y")
    let r6 ← REAL_ARITH (← q r"a <= b ==> min x a <= min x b")
    let r7 ← REAL_ARITH (← q r"&0 <= x /\ x <= n ==> abs x <= n")
    let r8 ← REAL_ARITH (← q r"&0 <= x /\ x <= n ==> abs x <= n")
    prove
      r"!p:A prob_space X f g.
     has_density p X f /\
     g real_continuous_on (:real) /\
     (!u. &0 <= g u) /\
     integrable p (\x. g(X x))
     ==> (\u. g u * f u) real_integrable_on (:real) /\
         expectation p (\x. g(X x)) =
         real_integral (:real) (\u. g u * f u)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"random_variable p (X:A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [HAS_DENSITY_RV], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u. &0 <= (f:real->real) u") ASSUME_TAC THENL [ASM_MESON_TAC [HAS_DENSITY_NONNEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:real->real) real_integrable_on (:real)") ASSUME_TAC THENL [ASM_MESON_TAC [HAS_DENSITY_INTEGRABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. expectation p (\x:A. min ((g:real->real)((X:A->real) x)) (&n)) =
           real_integral (:real) (\u. min (g u) (&n) * f u)") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"f:real->real"), (← q r"\u:real. min ((g:real->real) u) (&n)"), (← q r"&n")] LOTUS_BOUNDED_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC r8 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_MIN] THEN ASM_REWRITE_TAC [REAL_POS], REWRITE_TAC [REAL_MIN_LE] THEN DISJ2_TAC THEN REAL_ARITH_TAC], MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN ASM_REWRITE_TAC [REAL_CONTINUOUS_ON_CONST], MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN ASM_REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN MATCH_MP_TAC RANDOM_VARIABLE_COMP_CONTINUOUS THEN ASM_REWRITE_TAC []], STRIP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\n:num. (\u:real. min ((g:real->real) u) (&n) * (f:real->real) u)"), (← q r"\u:real. (g:real->real) u * (f:real->real) u"), (← q r"(:real)")] REAL_MONOTONE_CONVERGENCE_INCREASING) THEN BETA_TAC THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN REWRITE_TAC [REAL_CLOSED_UNIV] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN ASM_REWRITE_TAC [REAL_CONTINUOUS_ON_CONST], REWRITE_TAC [real_bounded, IN_IMAGE, IN_UNIV] THEN EXISTS_TAC (← q r"&k") THEN GEN_TAC THEN DISCH_THEN (CHOOSE_THEN SUBST1_TAC) THEN MATCH_MP_TAC r7 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_MIN] THEN ASM_REWRITE_TAC [REAL_POS], REWRITE_TAC [REAL_MIN_LE] THEN DISJ2_TAC THEN REAL_ARITH_TAC], MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN ASM_SIMP_TAC [IN_UNIV, REAL_LE_MUL, REAL_POS]], REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [IN_UNIV] THEN MATCH_MP_TAC r6 THEN REWRITE_TAC [REAL_OF_NUM_LE] THEN ARITH_TAC, X_GEN_TAC (← q r"u:real") THEN REWRITE_TAC [IN_UNIV] THEN MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN MP_TAC (← SPEC (← q r"(g:real->real) u") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [real_min] THEN COND_CASES_TAC THENL [REFL_TAC, ASM_MESON_TAC [REAL_LE_ANTISYM, REAL_NOT_LT, REAL_LE_TRANS, REAL_OF_NUM_LE]], REWRITE_TAC [real_bounded, FORALL_IN_GSPEC, IN_UNIV] THEN EXISTS_TAC (← q r"expectation p (\x:A. (g:real->real)((X:A->real) x))") THEN GEN_TAC THEN ONCE_REWRITE_TAC [(← GSYM (← ASSUME (← q r"!n. expectation p (\x:A. min ((g:real->real)((X:A->real) x)) (&n)) =
             real_integral (:real) (\u. min (g u) (&n) * f u)")))] THEN MATCH_MP_TAC r5 THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN BETA_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&k") THEN BETA_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN ASM_REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN MATCH_MP_TAC RANDOM_VARIABLE_COMP_CONTINUOUS THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC r4 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_MIN] THEN ASM_REWRITE_TAC [REAL_POS], REWRITE_TAC [REAL_MIN_LE] THEN DISJ2_TAC THEN REAL_ARITH_TAC]], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_LE_MIN] THEN ASM_REWRITE_TAC [REAL_POS]], MATCH_MP_TAC EXPECTATION_MONO THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&k") THEN BETA_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN ASM_REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN MATCH_MP_TAC RANDOM_VARIABLE_COMP_CONTINUOUS THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC r3 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_MIN] THEN ASM_REWRITE_TAC [REAL_POS], REWRITE_TAC [REAL_MIN_LE] THEN DISJ2_TAC THEN REAL_ARITH_TAC]], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_MIN_LE] THEN DISJ1_TAC THEN REAL_ARITH_TAC]]], ALL_TAC] THEN ONCE_REWRITE_TAC [(← GSYM (← ASSUME (← q r"!n. expectation p (\x:A. min ((g:real->real)((X:A->real) x)) (&n)) =
           real_integral (:real) (\u. min (g u) (&n) * f u)")))] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN EXISTS_TAC (← q r"\n. expectation p (\x:A. min ((g:real->real)((X:A->real) x)) (&n))") THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. (\x:A. min ((g:real->real)((X:A->real) x)) (&n))"), (← q r"\x:A. (g:real->real)((X:A->real) x)"), (← q r"\x:A. (g:real->real)((X:A->real) x)")] DOMINATED_CONVERGENCE) THEN BETA_TAC THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&n") THEN BETA_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN ASM_REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN MATCH_MP_TAC RANDOM_VARIABLE_COMP_CONTINUOUS THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_MIN] THEN ASM_REWRITE_TAC [REAL_POS], REWRITE_TAC [REAL_MIN_LE] THEN DISJ2_TAC THEN REAL_ARITH_TAC]], ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_MIN] THEN ASM_REWRITE_TAC [REAL_POS], REWRITE_TAC [REAL_MIN_LE] THEN DISJ1_TAC THEN REAL_ARITH_TAC], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"(g:real->real)((X:A->real) x)") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(g:real->real)((X:A->real) x) <= &m") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE], SUBGOAL_THEN (← q r"min ((g:real->real)((X:A->real) x)) (&m) = g(X x)") SUBST1_TAC THENL [REWRITE_TAC [real_min] THEN ASM_REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]]], STRIP_TAC THEN ASM_REWRITE_TAC []], ASM_REWRITE_TAC []])

  let LOTUS_CONTINUOUS ← prove
    r"!p:A prob_space X f g.
   has_density p X f /\
   g real_continuous_on (:real) /\
   integrable p (\x. g(X x))
   ==> (\u. g u * f u) real_integrable_on (:real) /\
       expectation p (\x. g(X x)) =
       real_integral (:real) (\u. g u * f u)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\x:A. max ((g:real->real)((X:A->real) x)) (&0))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MAX THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. max (--((g:real->real)((X:A->real) x))) (&0))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MAX THEN ASM_REWRITE_TAC [INTEGRABLE_CONST] THEN MATCH_MP_TAC INTEGRABLE_NEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"f:real->real"), (← q r"\u:real. max ((g:real->real) u) (&0)")] LOTUS_NONNEG_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN ASM_REWRITE_TAC [REAL_CONTINUOUS_ON_CONST], GEN_TAC THEN REWRITE_TAC [REAL_LE_MAX] THEN DISJ2_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"f:real->real"), (← q r"\u:real. max (--((g:real->real) u)) (&0)")] LOTUS_NONNEG_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN ASM_REWRITE_TAC [], GEN_TAC THEN REWRITE_TAC [REAL_LE_MAX] THEN DISJ2_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN STRIP_TAC THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\u:real. (g:real->real) u * (f:real->real) u) =
     (\u. max (g u) (&0) * f u - max (--(g u)) (&0) * f u)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_SUB_RDISTRIB)] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_REWRITE_TAC []], SUBGOAL_THEN (← q r"expectation p (\x:A. (g:real->real)((X:A->real) x)) =
      expectation p (\x. max (g(X x)) (&0)) -
      expectation p (\x. max (--(g(X x))) (&0))") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. max ((g:real->real)((X:A->real) x)) (&0)"), (← q r"\x:A. max (--((g:real->real)((X:A->real) x))) (&0)")] EXPECTATION_SUB) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o GSYM) THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"real_integral (:real) (\u:real. max ((g:real->real) u) (&0) * (f:real->real) u) -
       real_integral (:real) (\u. max (--g u) (&0) * f u) =
       real_integral (:real) (\u. max (g u) (&0) * f u - max (--g u) (&0) * f u)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_SUB THEN ASM_REWRITE_TAC [], AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_SUB_RDISTRIB)] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC]]])

  let LOTUS_COS ← prove
    r"!p:A prob_space X f t.
   has_density p X f
   ==> integrable p (\x. cos(t * X x)) /\
       expectation p (\x. cos(t * X x)) =
       real_integral (:real) (\u. cos(t * u) * f u)"
    (REPEAT STRIP_TAC THENL [FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [has_density])) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"\u:real. cos(t * u)"), (← q r"&1")])) THEN REWRITE_TAC [COS_BOUND] THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_COS]], MATCH_MP_TAC RANDOM_VARIABLE_COS THEN MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN ASM_REWRITE_TAC []], SIMP_TAC []], FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [has_density])) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"\u:real. cos(t * u)"), (← q r"&1")])) THEN REWRITE_TAC [COS_BOUND] THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_COS]], MATCH_MP_TAC RANDOM_VARIABLE_COS THEN MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN ASM_REWRITE_TAC []], SIMP_TAC []]])

  let LOTUS_SIN ← prove
    r"!p:A prob_space X f t.
   has_density p X f
   ==> integrable p (\x. sin(t * X x)) /\
       expectation p (\x. sin(t * X x)) =
       real_integral (:real) (\u. sin(t * u) * f u)"
    (REPEAT STRIP_TAC THENL [FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [has_density])) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"\u:real. sin(t * u)"), (← q r"&1")])) THEN REWRITE_TAC [SIN_BOUND] THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_SIN]], MATCH_MP_TAC RANDOM_VARIABLE_SIN THEN MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN ASM_REWRITE_TAC []], SIMP_TAC []], FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [has_density])) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"\u:real. sin(t * u)"), (← q r"&1")])) THEN REWRITE_TAC [SIN_BOUND] THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_SIN]], MATCH_MP_TAC RANDOM_VARIABLE_SIN THEN MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN ASM_REWRITE_TAC []], SIMP_TAC []]])

  let normal_distributed ← new_definition
    r"normal_distributed (p:A prob_space) (X:A->real) mu sigma <=>
   has_density p X (normal_density mu sigma) /\ &0 < sigma"

  let uniform_distributed ← new_definition
    r"uniform_distributed (p:A prob_space) (X:A->real) a b <=>
   has_density p X (uniform_density a b) /\ a < b"

  let exponential_distributed ← new_definition
    r"exponential_distributed (p:A prob_space) (X:A->real) l <=>
   has_density p X (exponential_density l) /\ &0 < l"

  let CHAR_FN_RE_NORMAL_DIST ← prove
    r"!p:A prob_space X mu sigma t.
   normal_distributed p X mu sigma
   ==> char_fn_re p X t =
       exp(--(sigma pow 2 * t pow 2 / &2)) * cos(mu * t)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [normal_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_re] THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP LOTUS_COS th)])) THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\u:real. cos(t * u) * normal_density mu sigma u) =
                (\u. normal_density mu sigma u * cos(t * u))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ASM_SIMP_TAC [NORMAL_CHAR_FN_RE]])

  let CHAR_FN_IM_NORMAL_DIST ← prove
    r"!p:A prob_space X mu sigma t.
   normal_distributed p X mu sigma
   ==> char_fn_im p X t =
       exp(--(sigma pow 2 * t pow 2 / &2)) * sin(mu * t)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [normal_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_im] THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP LOTUS_SIN th)])) THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\u:real. sin(t * u) * normal_density mu sigma u) =
                (\u. normal_density mu sigma u * sin(t * u))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ASM_SIMP_TAC [NORMAL_CHAR_FN_IM]])

  let CHAR_FN_RE_UNIFORM_DIST ← prove
    r"!p:A prob_space X a b t.
   uniform_distributed p X a b /\ ~(t = &0)
   ==> char_fn_re p X t = (sin(t * b) - sin(t * a)) / (t * (b - a))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [uniform_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_re] THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP LOTUS_COS th)])) THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\u:real. cos(t * u) * uniform_density a b u) =
                (\u. uniform_density a b u * cos(t * u))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ASM_SIMP_TAC [UNIFORM_CHAR_FN_RE]])

  let CHAR_FN_IM_UNIFORM_DIST ← prove
    r"!p:A prob_space X a b t.
   uniform_distributed p X a b /\ ~(t = &0)
   ==> char_fn_im p X t = (cos(t * a) - cos(t * b)) / (t * (b - a))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [uniform_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_im] THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP LOTUS_SIN th)])) THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\u:real. sin(t * u) * uniform_density a b u) =
                (\u. uniform_density a b u * sin(t * u))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ASM_SIMP_TAC [UNIFORM_CHAR_FN_IM]])

  let CHAR_FN_RE_EXPONENTIAL_DIST ← prove
    r"!p:A prob_space X l t.
   exponential_distributed p X l
   ==> char_fn_re p X t = l pow 2 / (l pow 2 + t pow 2)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [exponential_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_re] THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP LOTUS_COS th)])) THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\u:real. cos(t * u) * exponential_density l u) =
    (\x. if x IN {x | &0 <= x}
         then exponential_density l x * cos(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [exponential_density] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN ASM_SIMP_TAC [EXPONENTIAL_CHAR_FN_RE]])

  let CHAR_FN_IM_EXPONENTIAL_DIST ← prove
    r"!p:A prob_space X l t.
   exponential_distributed p X l
   ==> char_fn_im p X t = l * t / (l pow 2 + t pow 2)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [exponential_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_im] THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP LOTUS_SIN th)])) THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"(\u:real. sin(t * u) * exponential_density l u) =
    (\x. if x IN {x | &0 <= x}
         then exponential_density l x * sin(t * x) else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [exponential_density] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN ASM_SIMP_TAC [EXPONENTIAL_CHAR_FN_IM]])

  let EXPECTATION_NORMAL_DIST ← prove
    r"!p:A prob_space X mu sigma.
   normal_distributed p X mu sigma /\ integrable p X
   ==> expectation p X = mu"
    (REPEAT GEN_TAC THEN REWRITE_TAC [normal_distributed] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"normal_density mu sigma"), (← q r"\u:real. u")] LOTUS_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [REAL_CONTINUOUS_ON_ID, ETA_AX], REWRITE_TAC [ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"mu:real"), (← q r"sigma:real")] NORMAL_MEAN_INTEGRAL) THEN ASM_REWRITE_TAC []])

  let VARIANCE_NORMAL_DIST ← prove
    r"!p:A prob_space X mu sigma.
   normal_distributed p X mu sigma /\
   integrable p X /\ integrable p (\x. (X x - mu) pow 2)
   ==> variance p X = sigma pow 2"
    (REPEAT GEN_TAC THEN REWRITE_TAC [normal_distributed] THEN STRIP_TAC THEN REWRITE_TAC [variance] THEN SUBGOAL_THEN (← q r"expectation p (X:A->real) = mu") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"mu:real"), (← q r"sigma:real")] EXPECTATION_NORMAL_DIST) THEN ASM_REWRITE_TAC [normal_distributed], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"normal_density mu sigma"), (← q r"\u:real. (u - mu) pow 2")] LOTUS_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST], REWRITE_TAC [ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"mu:real"), (← q r"sigma:real")] NORMAL_VARIANCE_INTEGRAL) THEN ASM_REWRITE_TAC []]])

  let EXPECTATION_UNIFORM_DIST ← prove
    r"!p:A prob_space X a b.
   uniform_distributed p X a b /\ integrable p X
   ==> expectation p X = (a + b) / &2"
    (REPEAT GEN_TAC THEN REWRITE_TAC [uniform_distributed] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"uniform_density a b"), (← q r"\u:real. u")] LOTUS_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [REAL_CONTINUOUS_ON_ID, ETA_AX], REWRITE_TAC [ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"a:real"), (← q r"b:real")] UNIFORM_MEAN_INTEGRAL) THEN ASM_REWRITE_TAC []])

  let VARIANCE_UNIFORM_DIST ← prove
    r"!p:A prob_space X a b.
   uniform_distributed p X a b /\
   integrable p X /\ integrable p (\x. (X x - (a + b) / &2) pow 2)
   ==> variance p X = (b - a) pow 2 / &12"
    (REPEAT GEN_TAC THEN REWRITE_TAC [uniform_distributed] THEN STRIP_TAC THEN REWRITE_TAC [variance] THEN SUBGOAL_THEN (← q r"expectation p (X:A->real) = (a + b) / &2") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"a:real"), (← q r"b:real")] EXPECTATION_UNIFORM_DIST) THEN ASM_REWRITE_TAC [uniform_distributed], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"uniform_density a b"), (← q r"\u:real. (u - (a + b) / &2) pow 2")] LOTUS_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST], REWRITE_TAC [ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"a:real"), (← q r"b:real")] UNIFORM_VARIANCE_INTEGRAL) THEN ASM_REWRITE_TAC []]])

  -- @@RETURN BEGIN
  return { POISSON_CHAR_FN_RE, POISSON_CHAR_FN_IM, GEOMETRIC_CHAR_FN_RE,
           GEOMETRIC_CHAR_FN_IM, has_density, HAS_DENSITY_RV, HAS_DENSITY_NONNEG,
           HAS_DENSITY_INTEGRAL_ONE, HAS_DENSITY_INTERVAL_PROB, HAS_DENSITY_INTEGRABLE,
           LOTUS_BOUNDED_CONTINUOUS, LOTUS_NONNEG_CONTINUOUS, LOTUS_CONTINUOUS,
           LOTUS_COS, LOTUS_SIN, normal_distributed, uniform_distributed,
           exponential_distributed, CHAR_FN_RE_NORMAL_DIST, CHAR_FN_IM_NORMAL_DIST,
           CHAR_FN_RE_UNIFORM_DIST, CHAR_FN_IM_UNIFORM_DIST, CHAR_FN_RE_EXPONENTIAL_DIST,
           CHAR_FN_IM_EXPONENTIAL_DIST, EXPECTATION_NORMAL_DIST, VARIANCE_NORMAL_DIST,
           EXPECTATION_UNIFORM_DIST, VARIANCE_UNIFORM_DIST }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- distributions.ml phrases from line 5291 to 5792                        -/
/- ---------------------------------------------------------------------- -/

structure Distributions08 where
  -- @@FIELDS
  EXPECTATION_EXPONENTIAL_DIST : thm
  VARIANCE_EXPONENTIAL_DIST : thm
  POISSON_PMF_RECURSION : thm
  POISSON_MEAN_SERIES : thm
  POISSON_SECOND_FACTORIAL_MOMENT : thm
  POISSON_SECOND_MOMENT : thm
  POISSON_VARIANCE_SERIES : thm
  has_pmf : thm
  HAS_PMF_RV : thm
  HAS_PMF_NONNEG : thm
  HAS_PMF_SUMS_ONE : thm
  HAS_PMF_PROB : thm
  LOTUS_PMF_COS : thm
  LOTUS_PMF_SIN : thm
  LOTUS_PMF_INTEGRABLE : thm
  poisson_distributed : thm
  geometric_distributed : thm
  CHAR_FN_RE_POISSON_DIST : thm
  CHAR_FN_IM_POISSON_DIST : thm
  CHAR_FN_RE_GEOMETRIC_DIST : thm
  CHAR_FN_IM_GEOMETRIC_DIST : thm
  EXPECTATION_POISSON_DIST : thm
  VARIANCE_POISSON_DIST : thm
  EXPECTATION_GEOMETRIC_DIST : thm
  VARIANCE_GEOMETRIC_DIST : thm
  CHAR_FN_RE_BINOMIAL_RV : thm
  CHAR_FN_IM_BINOMIAL_RV : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupDistributions08 [HolBase] (D : DistributionsDeps) (BDistributions01 : Distributions01) (BDistributions02 : Distributions02) (BDistributions04 : Distributions04) (BDistributions05 : Distributions05) (BDistributions06 : Distributions06) (BDistributions07 : Distributions07) :
    ExceptT String IO Distributions08 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH_TAC, REAL_FIELD, new_definition,
        num_CONV, .. } := D
  let { ADD, CHAR_FN_IM_SIMPLE, CHAR_FN_RE_SIMPLE, COS_BOUND, ETA_AX, FACT, FACT_NZ,
        FROM_INTER_NUMSEG, FUN_EQ_THM, IMP_CONJ, IN_ELIM_THM, IN_FROM, IN_NUMSEG, LE_0,
        NOT_SUC, RANDOM_VARIABLE_CMUL, RANDOM_VARIABLE_COS, RANDOM_VARIABLE_SIN, .. } := D.core1
  let { REALLIM_SEQUENTIALLY, REAL_ADD_LID, REAL_ADD_RID, REAL_CONTINUOUS_ON_CONST,
        REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_POW, REAL_CONTINUOUS_ON_SUB,
        REAL_INTEGRAL_RESTRICT_UNIV, REAL_MUL_ASSOC, REAL_MUL_LZERO, REAL_MUL_RID,
        REAL_MUL_RZERO, REAL_MUL_SYM, .. } := D.core2
  let { REAL_OF_NUM_EQ, REAL_OF_NUM_MUL, REAL_OF_NUM_SUC, REAL_POW_2, REAL_SERIES_ADD,
        REAL_SERIES_LMUL, REAL_SERIES_UNIQUE, REAL_SUMS_EQ, REAL_SUMS_OFFSET_REV,
        REAL_SUMS_REINDEX, SIN_BOUND, SUM_CLAUSES_NUMSEG, SUM_EQ, SUM_OFFSET_0,
        SUM_SING_NUMSEG, char_fn_im, char_fn_re, real_pow, real_sums, variance, .. } := D.core3
  let { POISSON_PMF_SUMS, binomial_rv, poisson_pmf, .. } := BDistributions01
  let { GEOMETRIC_MEAN_SERIES, GEOMETRIC_VARIANCE_SERIES, .. } := BDistributions02
  let { EXPONENTIAL_MEAN_INTEGRAL, exponential_density, .. } := BDistributions04
  let { EXPONENTIAL_VARIANCE_INTEGRAL, .. } := BDistributions05
  let { BINOMIAL_CHAR_FN_IM, BINOMIAL_CHAR_FN_RE, .. } := BDistributions06
  let { GEOMETRIC_CHAR_FN_IM, GEOMETRIC_CHAR_FN_RE, LOTUS_CONTINUOUS,
        POISSON_CHAR_FN_IM, POISSON_CHAR_FN_RE, exponential_distributed, .. } := BDistributions07
  -- @@SCOPE END

  let EXPECTATION_EXPONENTIAL_DIST ← prove
    r"!p:A prob_space X l.
   exponential_distributed p X l /\ integrable p X
   ==> expectation p X = inv l"
    (REPEAT GEN_TAC THEN REWRITE_TAC [exponential_distributed] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"exponential_density l"), (← q r"\u:real. u")] LOTUS_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [REAL_CONTINUOUS_ON_ID, ETA_AX], REWRITE_TAC [ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\u:real. u * exponential_density l u) =
      (\u. if u IN {x | &0 <= x} then u * exponential_density l u else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [exponential_density] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_INTEGRAL_RESTRICT_UNIV] THEN MP_TAC (← SPEC (← q r"l:real") EXPONENTIAL_MEAN_INTEGRAL) THEN ASM_REWRITE_TAC []]])

  let VARIANCE_EXPONENTIAL_DIST ← prove
    r"!p:A prob_space X l.
   exponential_distributed p X l /\
   integrable p X /\ integrable p (\x. (X x - inv l) pow 2)
   ==> variance p X = inv l pow 2"
    (REPEAT GEN_TAC THEN REWRITE_TAC [exponential_distributed] THEN STRIP_TAC THEN REWRITE_TAC [variance] THEN SUBGOAL_THEN (← q r"expectation p (X:A->real) = inv l") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"l:real")] EXPECTATION_EXPONENTIAL_DIST) THEN ASM_REWRITE_TAC [exponential_distributed], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"exponential_density l"), (← q r"\u:real. (u - inv l) pow 2")] LOTUS_CONTINUOUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST], REWRITE_TAC [ETA_AX] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\u:real. (u - inv l) pow 2 * exponential_density l u) =
       (\u. if u IN {x | &0 <= x} then (u - inv l) pow 2 * exponential_density l u else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [exponential_density] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_INTEGRAL_RESTRICT_UNIV] THEN MP_TAC (← SPEC (← q r"l:real") EXPONENTIAL_VARIANCE_INTEGRAL) THEN ASM_REWRITE_TAC []]]])

  let POISSON_PMF_RECURSION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(fk = &0) /\ ~(sk = &0)
     ==> sk * (e * (l * lp) / (sk * fk)) = l * (e * lp / fk)")
    prove
      r"!lam k. &(SUC k) * poisson_pmf lam (SUC k) = lam * poisson_pmf lam k"
      (REPEAT GEN_TAC THEN REWRITE_TAC [poisson_pmf] THEN SUBGOAL_THEN (← q r"~(&(FACT k) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, FACT_NZ], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC k) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], ALL_TAC] THEN REWRITE_TAC [FACT, (← GSYM REAL_OF_NUM_MUL), real_pow] THEN ASM_SIMP_TAC [r1])

  let POISSON_MEAN_SERIES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"SUC k - 1 = k")
    let r2 ← ARITH_RULE (← q r"1 - 1 = 0")
    prove
      r"!lam. &0 <= lam ==>
     ((\k. &k * poisson_pmf lam k) real_sums lam) (from 0)"
      (GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC (← REWRITE_RULE [REAL_MUL_LZERO, REAL_ADD_RID, SUM_SING_NUMSEG, r2] (← SPECL [(← q r"\k:num. &k * poisson_pmf lam k"), (← q r"lam:real"), (← q r"1"), (← q r"0")] REAL_SUMS_OFFSET_REV)) THEN CONJ_TAC THENL [ALL_TAC, ARITH_TAC] THEN MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC (← q r"\k:num. lam * poisson_pmf lam (k - 1)") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"k = SUC(k - 1)") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [r1, (← GSYM POISSON_PMF_RECURSION)] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. poisson_pmf lam (k - 1)) real_sums &1) (from 1)") MP_TAC THENL [REWRITE_TAC [real_sums, FROM_INTER_NUMSEG, REALLIM_SEQUENTIALLY] THEN MP_TAC (← SPEC (← q r"lam:real") POISSON_PMF_SUMS) THEN REWRITE_TAC [real_sums, FROM_INTER_NUMSEG, REALLIM_SEQUENTIALLY] THEN DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:num")) THEN EXISTS_TAC (← q r"M + 1") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"1 <= n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum(1..n) (\k. poisson_pmf lam (k - 1)) =
                   sum(0..n-1) (poisson_pmf lam)") SUBST1_TAC THENL [ASM_SIMP_TAC [SUM_OFFSET_0] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN REWRITE_TAC [IN_NUMSEG, LE_0] THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n - 1"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, REWRITE_TAC []], ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"\k:num. poisson_pmf lam (k - 1)"), (← q r"&1"), (← q r"lam:real"), (← q r"from 1")] REAL_SERIES_LMUL) THEN ASM_REWRITE_TAC [REAL_MUL_RID])

  let POISSON_SECOND_FACTORIAL_MOMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"2 - 1 = 1")
    let r2 ← ARITH_RULE (← q r"0 < 2")
    prove
      r"!lam. &0 <= lam ==>
     ((\k. &k * (&k - &1) * poisson_pmf lam k) real_sums lam pow 2) (from 0)"
      (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!f:num->real l. (f real_sums l) (from 2) /\ f 0 = &0 /\ f 1 = &0
       ==> (f real_sums l) (from 0)") MATCH_MP_TAC THENL [REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"l:real"), (← q r"2:num"), (← q r"0:num")] REAL_SUMS_OFFSET_REV) THEN ASM_REWRITE_TAC [r2, r1] THEN REWRITE_TAC [(← ExceptT.mk (num_CONV (← q r"1"))), SUM_CLAUSES_NUMSEG, LE_0] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"f (SUC 0) = &0") (fun th => REWRITE_TAC [th]) THENL [SUBGOAL_THEN (← q r"SUC 0 = 1") (fun th => ASM_REWRITE_TAC [th]) THEN ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ADD_LID, REAL_ADD_RID], ALL_TAC] THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"(from 2) = from (0 + 2)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [ADD], ALL_TAC] THEN REWRITE_TAC [(← GSYM (← SPEC (← q r"2") REAL_SUMS_REINDEX))] THEN MATCH_MP_TAC REAL_SUMS_EQ THEN EXISTS_TAC (← q r"\k:num. lam pow 2 * poisson_pmf lam k") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"k + 2 = SUC(SUC k)") (fun th => REWRITE_TAC [th]) THENL [ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&(SUC(SUC k)) - &1 = &(SUC k)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC, ALL_TAC] THEN CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"&(SUC(SUC k)) * &(SUC k) * poisson_pmf lam (SUC(SUC k)) =
        &(SUC k) * (&(SUC(SUC k)) * poisson_pmf lam (SUC(SUC k)))") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC REAL_MUL_SYM, ALL_TAC] THEN REWRITE_TAC [POISSON_PMF_RECURSION] THEN SUBGOAL_THEN (← q r"&(SUC k) * (lam * poisson_pmf lam (SUC k)) =
        lam * (&(SUC k) * poisson_pmf lam (SUC k))") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC REAL_MUL_SYM, ALL_TAC] THEN REWRITE_TAC [POISSON_PMF_RECURSION] THEN REWRITE_TAC [REAL_POW_2, (← GSYM REAL_MUL_ASSOC)], ALL_TAC] THEN MP_TAC (← REWRITE_RULE [REAL_MUL_RID] (← SPEC (← q r"(lam:real) pow 2") (← MATCH_MP REAL_SERIES_LMUL (← SPEC (← q r"lam:real") POISSON_PMF_SUMS)))) THEN REWRITE_TAC [ETA_AX], BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC, BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC])

  let POISSON_SECOND_MOMENT ← prove
    r"!lam. &0 <= lam ==>
   ((\k. &k pow 2 * poisson_pmf lam k) real_sums (lam pow 2 + lam)) (from 0)"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\k. &k * (&k - &1) * poisson_pmf lam k) real_sums lam pow 2) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [POISSON_SECOND_FACTORIAL_MOMENT], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k * poisson_pmf lam k) real_sums lam) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [POISSON_MEAN_SERIES], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k * (&k - &1) * poisson_pmf lam k + &k * poisson_pmf lam k)
      real_sums (lam pow 2 + lam)) (from 0)") MP_TAC THENL [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] REAL_SUMS_EQ) THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC)

  let POISSON_VARIANCE_SERIES ← prove
    r"!lam. &0 <= lam ==>
   ((\k. (&k - lam) pow 2 * poisson_pmf lam k) real_sums lam) (from 0)"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\k. &k pow 2 * poisson_pmf lam k) real_sums (lam pow 2 + lam)) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [POISSON_SECOND_MOMENT], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k * poisson_pmf lam k) real_sums lam) (from 0)") ASSUME_TAC THENL [ASM_SIMP_TAC [POISSON_MEAN_SERIES], ALL_TAC] THEN SUBGOAL_THEN (← q r"(poisson_pmf lam real_sums &1) (from 0)") ASSUME_TAC THENL [REWRITE_TAC [POISSON_PMF_SUMS], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. (-- &2 * lam) * &k * poisson_pmf lam k) real_sums
     (-- &2 * lam) * lam) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. lam pow 2 * poisson_pmf lam k) real_sums
     lam pow 2 * &1) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. &k pow 2 * poisson_pmf lam k +
           (-- &2 * lam) * &k * poisson_pmf lam k) real_sums
     (lam pow 2 + lam) + (-- &2 * lam) * lam) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\k. (&k pow 2 * poisson_pmf lam k +
            (-- &2 * lam) * &k * poisson_pmf lam k) +
           lam pow 2 * poisson_pmf lam k) real_sums
     ((lam pow 2 + lam) + (-- &2 * lam) * lam) +
     lam pow 2 * &1) (from 0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SERIES_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((lam pow 2 + lam) + (-- &2 * lam) * lam) + lam pow 2 * &1 = lam") (fun th => RULE_ASSUM_TAC (REWRITE_RULE [th])) THENL [REWRITE_TAC [REAL_MUL_RID, REAL_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\k. (&k - lam) pow 2 * poisson_pmf lam k) =
     (\k. (&k pow 2 * poisson_pmf lam k +
           (-- &2 * lam) * &k * poisson_pmf lam k) +
          lam pow 2 * poisson_pmf lam k)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC []])

  let has_pmf ← new_definition
    r"has_pmf (p:A prob_space) (X:A->real) (pmf:num->real) <=>
   random_variable p X /\
   (!k. &0 <= pmf k) /\
   (pmf real_sums &1) (from 0) /\
   (!k. prob p {x | x IN prob_carrier p /\ X x = &k} = pmf k) /\
   (!g M. (!u. abs(g u) <= M) /\ random_variable p (\x. g(X x))
     ==> integrable p (\x. g(X x)) /\
         ((\k. g(&k) * pmf k) real_sums
          expectation p (\x. g(X x))) (from 0)) /\
   (!g. integrable p (\x. g(X x))
     ==> ((\k. g(&k) * pmf k) real_sums
          expectation p (\x. g(X x))) (from 0))"

  let HAS_PMF_RV ← prove
    r"!p:A prob_space X pmf. has_pmf p X pmf ==> random_variable p X"
    (REWRITE_TAC [has_pmf] THEN MESON_TAC [])

  let HAS_PMF_NONNEG ← prove
    r"!p:A prob_space X pmf. has_pmf p X pmf ==> !k. &0 <= pmf k"
    (REWRITE_TAC [has_pmf] THEN MESON_TAC [])

  let HAS_PMF_SUMS_ONE ← prove
    r"!p:A prob_space X pmf. has_pmf p X pmf
   ==> (pmf real_sums &1) (from 0)"
    (REWRITE_TAC [has_pmf] THEN MESON_TAC [])

  let HAS_PMF_PROB ← prove
    r"!p:A prob_space X pmf k.
   has_pmf p X pmf
   ==> prob p {x | x IN prob_carrier p /\ X x = &k} = pmf k"
    (REWRITE_TAC [has_pmf] THEN MESON_TAC [])

  let LOTUS_PMF_COS ← prove
    r"!p:A prob_space X (pmf:num->real) t.
   has_pmf p X pmf
   ==> integrable p (\x. cos(t * X x)) /\
       ((\k. cos(t * &k) * pmf k) real_sums
        expectation p (\x. cos(t * X x))) (from 0)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [has_pmf])) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"\u:real. cos(t * u)"), (← q r"&1")])) THEN REWRITE_TAC [COS_BOUND] THEN ANTS_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_COS THEN MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN ASM_REWRITE_TAC [], SIMP_TAC []])

  let LOTUS_PMF_SIN ← prove
    r"!p:A prob_space X (pmf:num->real) t.
   has_pmf p X pmf
   ==> integrable p (\x. sin(t * X x)) /\
       ((\k. sin(t * &k) * pmf k) real_sums
        expectation p (\x. sin(t * X x))) (from 0)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [has_pmf])) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"\u:real. sin(t * u)"), (← q r"&1")])) THEN REWRITE_TAC [SIN_BOUND] THEN ANTS_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SIN THEN MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN ASM_REWRITE_TAC [], SIMP_TAC []])

  let LOTUS_PMF_INTEGRABLE ← prove
    r"!p:A prob_space X (pmf:num->real) g.
   has_pmf p X pmf /\ integrable p (\x. g(X x))
   ==> ((\k. g(&k) * pmf k) real_sums
        expectation p (\x. g(X x))) (from 0)"
    (REWRITE_TAC [has_pmf] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

  let poisson_distributed ← new_definition
    r"poisson_distributed (p:A prob_space) (X:A->real) lam <=>
   has_pmf p X (poisson_pmf lam) /\ &0 <= lam /\
   integrable p X /\
   integrable p (\x. (X x - lam) pow 2)"

  let geometric_distributed ← new_definition
    r"geometric_distributed (p:A prob_space) (X:A->real) q <=>
   has_pmf p X (geometric_pmf q) /\ &0 < q /\ q <= &1 /\
   integrable p X /\
   integrable p (\x. (X x - (&1 - q) / q) pow 2)"

  let CHAR_FN_RE_POISSON_DIST ← prove
    r"!p:A prob_space X lam t.
   poisson_distributed p X lam
   ==> char_fn_re p X t =
       exp(lam * (cos t - &1)) * cos(lam * sin t)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [poisson_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_re] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o ((SPEC (← q r"t:real")) o (MATCH_MP LOTUS_PMF_COS))) THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN EXISTS_TAC (← q r"\k:num. cos(t * &k) * poisson_pmf lam k") THEN EXISTS_TAC (← q r"from 0") THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, MATCH_MP_TAC POISSON_CHAR_FN_RE THEN ASM_REWRITE_TAC []])

  let CHAR_FN_IM_POISSON_DIST ← prove
    r"!p:A prob_space X lam t.
   poisson_distributed p X lam
   ==> char_fn_im p X t =
       exp(lam * (cos t - &1)) * sin(lam * sin t)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [poisson_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_im] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o ((SPEC (← q r"t:real")) o (MATCH_MP LOTUS_PMF_SIN))) THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN EXISTS_TAC (← q r"\k:num. sin(t * &k) * poisson_pmf lam k") THEN EXISTS_TAC (← q r"from 0") THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, MATCH_MP_TAC POISSON_CHAR_FN_IM THEN ASM_REWRITE_TAC []])

  let CHAR_FN_RE_GEOMETRIC_DIST ← prove
    r"!p:A prob_space X q t.
   geometric_distributed p X q
   ==> char_fn_re p X t =
       q * (&1 - (&1 - q) * cos t) /
       (&1 - &2 * (&1 - q) * cos t + (&1 - q) pow 2)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [geometric_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_re] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o ((SPEC (← q r"t:real")) o (MATCH_MP LOTUS_PMF_COS))) THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN EXISTS_TAC (← q r"\k:num. cos(t * &k) * geometric_pmf q k") THEN EXISTS_TAC (← q r"from 0") THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, MATCH_MP_TAC GEOMETRIC_CHAR_FN_RE THEN ASM_REWRITE_TAC []])

  let CHAR_FN_IM_GEOMETRIC_DIST ← prove
    r"!p:A prob_space X q t.
   geometric_distributed p X q
   ==> char_fn_im p X t =
       q * (&1 - q) * sin t /
       (&1 - &2 * (&1 - q) * cos t + (&1 - q) pow 2)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [geometric_distributed] THEN STRIP_TAC THEN REWRITE_TAC [char_fn_im] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o ((SPEC (← q r"t:real")) o (MATCH_MP LOTUS_PMF_SIN))) THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN EXISTS_TAC (← q r"\k:num. sin(t * &k) * geometric_pmf q k") THEN EXISTS_TAC (← q r"from 0") THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, MATCH_MP_TAC GEOMETRIC_CHAR_FN_IM THEN ASM_REWRITE_TAC []])

  let EXPECTATION_POISSON_DIST ← prove
    r"!p:A prob_space X lam.
   poisson_distributed p X lam
   ==> expectation p X = lam"
    (REPEAT GEN_TAC THEN REWRITE_TAC [poisson_distributed] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN EXISTS_TAC (← q r"\k:num. &k * poisson_pmf lam k") THEN EXISTS_TAC (← q r"from 0") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"poisson_pmf lam"), (← q r"\u:real. u")] LOTUS_PMF_INTEGRABLE) THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [POISSON_MEAN_SERIES])

  let VARIANCE_POISSON_DIST ← prove
    r"!p:A prob_space X lam.
   poisson_distributed p X lam
   ==> variance p X = lam"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation p (X:A->real) = lam") ASSUME_TAC THENL [ASM_MESON_TAC [EXPECTATION_POISSON_DIST], ALL_TAC] THEN REWRITE_TAC [variance] THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"poisson_distributed p (X:A->real) lam") THEN REWRITE_TAC [poisson_distributed] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN EXISTS_TAC (← q r"\k:num. (&k - lam) pow 2 * poisson_pmf lam k") THEN EXISTS_TAC (← q r"from 0") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"poisson_pmf lam"), (← q r"\u:real. (u - lam) pow 2")] LOTUS_PMF_INTEGRABLE) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [POISSON_VARIANCE_SERIES])

  let EXPECTATION_GEOMETRIC_DIST ← prove
    r"!p:A prob_space X q.
   geometric_distributed p X q
   ==> expectation p X = (&1 - q) / q"
    (REPEAT GEN_TAC THEN REWRITE_TAC [geometric_distributed] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN EXISTS_TAC (← q r"\k:num. &k * geometric_pmf q k") THEN EXISTS_TAC (← q r"from 0") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"geometric_pmf q"), (← q r"\u:real. u")] LOTUS_PMF_INTEGRABLE) THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [GEOMETRIC_MEAN_SERIES])

  let VARIANCE_GEOMETRIC_DIST ← prove
    r"!p:A prob_space X q.
   geometric_distributed p X q
   ==> variance p X = (&1 - q) / q pow 2"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation p (X:A->real) = (&1 - q) / q") ASSUME_TAC THENL [ASM_MESON_TAC [EXPECTATION_GEOMETRIC_DIST], ALL_TAC] THEN REWRITE_TAC [variance] THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"geometric_distributed p (X:A->real) q") THEN REWRITE_TAC [geometric_distributed] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_SERIES_UNIQUE THEN EXISTS_TAC (← q r"\k:num. (&k - (&1 - q) / q) pow 2 * geometric_pmf q k") THEN EXISTS_TAC (← q r"from 0") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"geometric_pmf q"), (← q r"\u:real. (u - (&1 - q) / q) pow 2")] LOTUS_PMF_INTEGRABLE) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [GEOMETRIC_VARIANCE_SERIES])

  let CHAR_FN_RE_BINOMIAL_RV ← prove
    r"!p:A prob_space X n q t. binomial_rv p X n q ==>
   char_fn_re p X t =
   sum (0..n) (\k. &(binom(n,k)) * q pow k * (&1 - q) pow (n - k) *
                   cos(t * &k))"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"simple_rv p (X:A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [binomial_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"char_fn_re p (X:A->real) t = simple_char_fn_re p X t") SUBST1_TAC THENL [ASM_SIMP_TAC [CHAR_FN_RE_SIMPLE], ALL_TAC] THEN ASM_SIMP_TAC [BINOMIAL_CHAR_FN_RE])

  let CHAR_FN_IM_BINOMIAL_RV ← prove
    r"!p:A prob_space X n q t. binomial_rv p X n q ==>
   char_fn_im p X t =
   sum (0..n) (\k. &(binom(n,k)) * q pow k * (&1 - q) pow (n - k) *
                   sin(t * &k))"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"simple_rv p (X:A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [binomial_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"char_fn_im p (X:A->real) t = simple_char_fn_im p X t") SUBST1_TAC THENL [ASM_SIMP_TAC [CHAR_FN_IM_SIMPLE], ALL_TAC] THEN ASM_SIMP_TAC [BINOMIAL_CHAR_FN_IM])

  -- @@RETURN BEGIN
  return { EXPECTATION_EXPONENTIAL_DIST, VARIANCE_EXPONENTIAL_DIST,
           POISSON_PMF_RECURSION, POISSON_MEAN_SERIES, POISSON_SECOND_FACTORIAL_MOMENT,
           POISSON_SECOND_MOMENT, POISSON_VARIANCE_SERIES, has_pmf, HAS_PMF_RV,
           HAS_PMF_NONNEG, HAS_PMF_SUMS_ONE, HAS_PMF_PROB, LOTUS_PMF_COS, LOTUS_PMF_SIN,
           LOTUS_PMF_INTEGRABLE, poisson_distributed, geometric_distributed,
           CHAR_FN_RE_POISSON_DIST, CHAR_FN_IM_POISSON_DIST, CHAR_FN_RE_GEOMETRIC_DIST,
           CHAR_FN_IM_GEOMETRIC_DIST, EXPECTATION_POISSON_DIST, VARIANCE_POISSON_DIST,
           EXPECTATION_GEOMETRIC_DIST, VARIANCE_GEOMETRIC_DIST, CHAR_FN_RE_BINOMIAL_RV,
           CHAR_FN_IM_BINOMIAL_RV }
  -- @@RETURN END

end HolProbability.Distributions

/- ========================================================================= -/
/- Probability: Characteristic functions and CLT infrastructure.           -/
/- ========================================================================= -/
/- File: HolProbability/CharacteristicFunctions.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Probability/characteristic_functions.ml` (18bf208), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/prob/ml2lean.py (disclosed; the user agreed to a converter for Probability/,
  2026-12-20) and checked against the .ml (quotations and tokens) and by
  tools/probcharacteristicfunctionsdiff; the rest is by hand.  Its `needs` closure is
  Library/binomial.ml, Library/frag.ml, Library/wo.ml, Library/card.ml, Library/prime.ml, Library/grouptheory.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Library/iter.ml, Multivariate/metric.ml, Multivariate/homology.ml, Library/matroids.ml, Multivariate/vectors.ml, Library/permutations.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Multivariate/lpspaces.ml, 100/fourier.ml, 100/inclusion_exclusion.ml, Probability/measure.ml, Probability/random_variables.ml, Probability/independence.ml, Probability/expectation.ml, Probability/martingales.ml, Probability/martingale_convergence.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionProbability.CharacteristicFunctions fills them).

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

namespace HolProbability.CharacteristicFunctions

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT
   ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE ADAPTIVE_SELECTOR_DEP ADD_0
   ADD_CLAUSES ADD_SUB ADD_SYM ALWAYS_EVENTUALLY ARITH ARITH_EQ ATN_0 ATN_1
   ATN_ABS_LE_X ATN_INV BETA_THM CHOICE_DEF COMPLEX_DIV_1 COMPLEX_MUL_LID
   COMPLEX_MUL_RID COMPLEX_NORM_CX COMPLEX_POW_1 COND_EXP_CONDITIONING
   COND_EXP_INTEGRABLE COND_EXP_MEASURABLE_WRT CONTINUOUS_IMP_REAL_MEASURABLE_ON
   CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET CONTINUOUS_ON_ADD
   CONTINUOUS_ON_CMUL CONTINUOUS_ON_COMPOSE CONTINUOUS_ON_CONST
   CONTINUOUS_ON_LIFT_DOT2 CONTINUOUS_ON_LIFT_POW CONTINUOUS_ON_MUL
   CONTINUOUS_ON_NEG CONTINUOUS_ON_SUBSET CONVERGENT_BOUNDED_MONOTONE
   CONVERGENT_REAL_BOUNDED_MONOTONE COS_0 COS_ABS COS_ADD COS_BOUND COS_BOUNDS
   COS_DOUBLE_SIN COS_NEG COS_PERIODIC COS_SUB COUNTABLE_EMPTY COUNTABLE_IMAGE
   COVARIANCE_INDEP_SIMPLE CX_ADD CX_COS CX_DIV CX_MUL CX_NEG CX_POW CX_SIN
   CX_SUB DIFF_EMPTY DIMINDEX_1 DISJOINT DIST_FN_IN_EVENTS DIST_FN_LE_1
   DIST_FN_MONO DIST_FN_NONNEG DOOB_MARTINGALE DOT_1 DROP_CMUL DROP_EQ DROP_VEC
   EMPTY_SUBSET EQ_SYM_EQ EQ_TRANS ETA_AX EVENTUALLY_AT_POSINFINITY
   EVENTUALLY_SEQUENTIALLY EXISTS_IN_IMAGE EXPECTATION_ADD EXPECTATION_CMUL
   EXPECTATION_CONST EXPECTATION_EXT EXPECTATION_INDICATOR EXPECTATION_MONO
   EXPECTATION_SIMPLE_AGREE EXP_LOG EXTENSION FACT FILTRATION_MONO FINITE_EMPTY
   FINITE_IMAGE FINITE_IMP_COUNTABLE FINITE_INDUCT_STRONG FINITE_INSERT
   FINITE_NUMSEG FINITE_NUMSEG_LE FINITE_NUMSEG_LT FINITE_POWERSET
   FINITE_PRODUCT_DEPENDENT FINITE_SING FINITE_SUBSET FINITE_UNION
   FIRST_BOREL_CANTELLI FIRST_CROSSING_EVENTS_MEASURABLE FORALL_1
   FORALL_IN_GSPEC FORALL_IN_IMAGE FST FSTCART_PASTECART FUN_EQ_THM GE
   HAS_INTEGRAL_AFFINITY HAS_INTEGRAL_EQ HAS_INTEGRAL_REFL
   HAS_REAL_DERIVATIVE_ATN HAS_REAL_DERIVATIVE_ATREAL
   HAS_REAL_DERIVATIVE_ATREAL_WITHIN HAS_REAL_DERIVATIVE_COS
   HAS_REAL_DERIVATIVE_INV_BASIC HAS_REAL_DERIVATIVE_LMUL_ATREAL
   HAS_REAL_DERIVATIVE_LOG HAS_REAL_DERIVATIVE_MUL_ATREAL
   HAS_REAL_DERIVATIVE_MUL_WITHIN HAS_REAL_DERIVATIVE_NEG
   HAS_REAL_DERIVATIVE_POW_ATREAL HAS_REAL_DERIVATIVE_POW_WITHIN
   HAS_REAL_DERIVATIVE_SIN HAS_REAL_DERIVATIVE_ZERO_UNIQUE HAS_REAL_INTEGRAL_ADD
   HAS_REAL_INTEGRAL_AFFINITY HAS_REAL_INTEGRAL_ALT HAS_REAL_INTEGRAL_BOUND
   HAS_REAL_INTEGRAL_EQ HAS_REAL_INTEGRAL_INTEGRABLE
   HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL HAS_REAL_INTEGRAL_LE
   HAS_REAL_INTEGRAL_LMUL HAS_REAL_INTEGRAL_NEG HAS_REAL_INTEGRAL_REFLECT_GEN
   HAS_REAL_INTEGRAL_RESTRICT_UNIV HAS_REAL_INTEGRAL_SPIKE HAS_REAL_INTEGRAL_SUB
   HAS_REAL_INTEGRAL_SUBSET_LE HAS_REAL_INTEGRAL_SUBSTITUTION : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (HAS_REAL_INTEGRAL_SUM HAS_REAL_INTEGRAL_UNION HAS_REAL_INTEGRAL_UNIQUE IMAGE
   IMAGE_AFFINITY_REAL_INTERVAL IMAGE_CLAUSES IMAGE_I IMAGE_ID
   IMAGE_LIFT_REAL_INTERVAL IMAGE_LIFT_UNIV IMAGE_UNION IMAGE_o IMP_CONJ IM_CX
   IN INDEP_RV_POINT_MASS INDICATOR_FN_INTER INF_APPROACH INTEGRABLE_ADD
   INTEGRABLE_CMUL INTEGRABLE_CONST INTEGRABLE_IMP_RANDOM_VARIABLE
   INTEGRABLE_INDICATOR INTEGRABLE_INTEGRAL INTEGRABLE_MUL_INDICATOR_FN
   INTEGRABLE_SIMPLE INTEGRABLE_SUBINTERVALS_IMP_REAL_MEASURABLE INTEGRABLE_SUM
   INTEGRAL_0 INTEGRAL_CMUL INTEGRAL_EQ INTEGRAL_SWAP_CONTINUOUS INTEGRAL_UNIQUE
   INTERS_1 INTERS_2 INTERS_UNION INTER_UNIONS IN_DIFF IN_ELIM_THM IN_IMAGE
   IN_INSERT IN_INTER IN_INTERS IN_INTERVAL IN_INTERVAL_1 IN_NUMSEG
   IN_REAL_INTERVAL IN_SING IN_UNION IN_UNIONS IN_UNIV IS_REALINTERVAL_CLAUSES
   IS_REALINTERVAL_UNIV I_THM KOLMOGOROV_MAXIMAL_INEQ LE LE_0 LE_REFL LIFT_ADD
   LIFT_CMUL LIFT_COMPONENT LIFT_DROP LIFT_EQ LIFT_NEG LIFT_NUM
   LIMINF_EVENTS_ALT LIMINF_EVENTS_IN_EVENTS LIMSUP_EVENTS_IN_EVENTS
   LINEAR_CONTINUOUS_ON LINEAR_FSTCART LINEAR_SNDCART LOG_1 LOG_INV
   LOG_LE_STRONG LT LTE_TRANS LT_0 LT_IMP_LE LT_REFL LT_SUC_LE LT_TRANS
   MARKOV_INEQUALITY_SIMPLE MARTINGALE_NEG MEASURABLE_WRT_ADD
   MEASURABLE_WRT_CONST MEASURABLE_WRT_CONSTANT_ON_ATOM MEASURABLE_WRT_LEVEL_SET
   MEASURABLE_WRT_MONO MEASURABLE_WRT_NEG MEASURABLE_WRT_SUB MEMBER_NOT_EMPTY
   MIN MONOTONE_SUBSEQUENCE MONO_EXISTS MONO_FORALL MONO_IMP MULT_SYM
   NOT_FORALL_THM NOT_IMP NOT_INSERT_EMPTY NOT_IN_EMPTY NOT_LT NOT_SUC
   NUMSEG_EMPTY OFF_LIMSUP_CONVERGES PI_POS PROB_CARRIER_IN_EVENTS PROB_COMPL
   PROB_COMPL_IN_EVENTS PROB_DIFF_IN_EVENTS PROB_EMPTY PROB_EMPTY_IN_EVENTS
   PROB_FINITE_ADDITIVE_IMAGE PROB_FINITE_UNION_IN_EVENTS
   PROB_INDEXED_INTER_IN_EVENTS PROB_INTER_IN_EVENTS PROB_LE_1 PROB_MONO
   PROB_POSITIVE PROB_SPACE PROB_SPACE_SIGMA_ALGEBRA PROB_SUBADDITIVE
   PROB_UNION_IN_EVENTS PRODUCT_CLAUSES PRODUCT_EQ PRODUCT_POS_LT PRODUCT_SING
   PRODUCT_UNION RANDOM_VARIABLE_ABS RANDOM_VARIABLE_ADD RANDOM_VARIABLE_CONST
   RANDOM_VARIABLE_LEVEL_SET RANDOM_VARIABLE_OPEN_INTERVAL RANDOM_VARIABLE_SUB
   RATIONAL_BETWEEN RATIONAL_ENUMERATION REALLIM_1_OVER_N_OFFSET REALLIM_ADD
   REALLIM_ATREAL REALLIM_AT_POSINFINITY REALLIM_CONST REALLIM_LBOUND : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms3 where
  (REALLIM_LE REALLIM_LMUL REALLIM_NULL_COMPARISON REALLIM_NULL_LMUL
   REALLIM_REAL_CONTINUOUS_FUNCTION REALLIM_SEQUENTIALLY REALLIM_SIN_OVER_X
   REALLIM_SUM REALLIM_TRANSFORM REALLIM_TRANSFORM_EVENTUALLY REALLIM_UBOUND
   REALLIM_UNIQUE REALLIM_WITHINREAL REAL_ABS_0 REAL_ABS_ABS REAL_ABS_BOUNDS
   REAL_ABS_DIV REAL_ABS_EXP REAL_ABS_INV REAL_ABS_LE REAL_ABS_MUL REAL_ABS_NEG
   REAL_ABS_NUM REAL_ABS_NZ REAL_ABS_POS REAL_ABS_POW REAL_ABS_REFL
   REAL_ABS_SIN_BOUND_LE REAL_ABS_SUB REAL_ABS_TRIANGLE REAL_ADD_ASSOC
   REAL_ADD_LDISTRIB REAL_ADD_LID REAL_ADD_RDISTRIB REAL_ADD_RID REAL_ADD_SUB
   REAL_ARCH REAL_ARCH_INV REAL_ARCH_INV_SUC REAL_ARCH_LT
   REAL_CLOSED_REAL_INTERVAL REAL_CLOSED_UNIV REAL_CONTINUOUS_ADD
   REAL_CONTINUOUS_ATREAL_COMPOSE REAL_CONTINUOUS_ATREAL_WITHINREAL
   REAL_CONTINUOUS_AT_EXP REAL_CONTINUOUS_AT_ID REAL_CONTINUOUS_AT_SIN
   REAL_CONTINUOUS_AT_SQRT REAL_CONTINUOUS_CONST REAL_CONTINUOUS_DIV_ATREAL
   REAL_CONTINUOUS_DIV_WITHINREAL
   REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET REAL_CONTINUOUS_LMUL
   REAL_CONTINUOUS_MAX REAL_CONTINUOUS_MIN REAL_CONTINUOUS_MUL
   REAL_CONTINUOUS_NEG REAL_CONTINUOUS_ON REAL_CONTINUOUS_ON_ABS
   REAL_CONTINUOUS_ON_ADD REAL_CONTINUOUS_ON_COMPOSE REAL_CONTINUOUS_ON_CONST
   REAL_CONTINUOUS_ON_COS REAL_CONTINUOUS_ON_DIV REAL_CONTINUOUS_ON_EQ
   REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN
   REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT REAL_CONTINUOUS_ON_EXP
   REAL_CONTINUOUS_ON_ID REAL_CONTINUOUS_ON_INV REAL_CONTINUOUS_ON_LMUL
   REAL_CONTINUOUS_ON_MAX REAL_CONTINUOUS_ON_MIN REAL_CONTINUOUS_ON_MUL
   REAL_CONTINUOUS_ON_NEG REAL_CONTINUOUS_ON_POW REAL_CONTINUOUS_ON_RMUL
   REAL_CONTINUOUS_ON_SIN REAL_CONTINUOUS_ON_SUB REAL_CONTINUOUS_ON_SUBSET
   REAL_CONTINUOUS_ON_SUM REAL_CONTINUOUS_POW REAL_CONTINUOUS_SUB
   REAL_CONTINUOUS_TRANSFORM_WITHINREAL REAL_CONTINUOUS_WITHINREAL
   REAL_CONTINUOUS_WITHIN_ID REAL_CONTINUOUS_WITHIN_SIN REAL_CONVEX_ON_EXP
   REAL_CONVEX_ON_IMP_JENSEN REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL
   REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE
   REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON REAL_DIV_1 REAL_DIV_EQ_0
   REAL_DIV_LMUL REAL_DIV_REFL REAL_DIV_RMUL REAL_ENTIRE REAL_EQ_IMP_LE
   REAL_EVENPOW_ABS REAL_EXP_0 REAL_EXP_ADD REAL_EXP_LE_X REAL_EXP_MONO_LE
   REAL_EXP_N REAL_EXP_NEG REAL_EXP_NZ REAL_EXP_POS_LE REAL_EXP_POS_LT
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS
   REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR REAL_HALF REAL_INF_BOUNDS
   REAL_INF_LE REAL_INTEGRABLE_ADD REAL_INTEGRABLE_CONST
   REAL_INTEGRABLE_CONTINUOUS REAL_INTEGRABLE_EQ REAL_INTEGRABLE_INTEGRAL
   REAL_INTEGRABLE_LMUL REAL_INTEGRABLE_ON_EMPTY REAL_INTEGRABLE_ON_SUBINTERVAL
   REAL_INTEGRABLE_ON_SUBINTERVAL_GEN REAL_INTEGRABLE_SPIKE REAL_INTEGRABLE_SUB
   REAL_INTEGRAL REAL_INTEGRAL_0 REAL_INTEGRAL_ABS_BOUND_INTEGRAL
   REAL_INTEGRAL_ADD REAL_INTEGRAL_COMBINE REAL_INTEGRAL_CONST
   REAL_INTEGRAL_HAS_REAL_DERIVATIVE REAL_INTEGRAL_LE REAL_INTEGRAL_LMUL
   REAL_INTEGRAL_NULL REAL_INTEGRAL_POS REAL_INTEGRAL_REFLECT_GEN
   REAL_INTEGRAL_RESTRICT_UNIV REAL_INTEGRAL_SPIKE REAL_INTEGRAL_SUB
   REAL_INTEGRAL_SUBSET_LE : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms4 where
  (REAL_INTEGRAL_UBOUND REAL_INTEGRAL_UNIQUE REAL_INTEGRATION_BY_PARTS_SIMPLE
   REAL_INTERVAL_EQ_EMPTY REAL_INTERVAL_INTERVAL REAL_INV_0 REAL_INV_INV
   REAL_INV_LE_1 REAL_INV_MUL REAL_LET_TRANS REAL_LE_01 REAL_LE_ADD2 REAL_LE_DIV
   REAL_LE_DIV2_EQ REAL_LE_INF REAL_LE_INF_SUBSET REAL_LE_INV REAL_LE_INV2
   REAL_LE_INV_EQ REAL_LE_LDIV_EQ REAL_LE_LMUL REAL_LE_LMUL_EQ REAL_LE_MUL
   REAL_LE_MUL2 REAL_LE_NEG2 REAL_LE_POW_2 REAL_LE_RDIV_EQ REAL_LE_REFL
   REAL_LE_RMUL REAL_LE_RMUL_EQ REAL_LE_SQUARE_ABS REAL_LE_TRANS REAL_LTE_ADD
   REAL_LTE_TRANS REAL_LT_01 REAL_LT_DIV REAL_LT_IMP_LE REAL_LT_IMP_NZ
   REAL_LT_INV REAL_LT_INV2 REAL_LT_INV_EQ REAL_LT_LDIV_EQ REAL_LT_LE
   REAL_LT_LMUL REAL_LT_LMUL_EQ REAL_LT_MIN REAL_LT_MUL REAL_LT_MUL2
   REAL_LT_POW_2 REAL_LT_RCANCEL_IMP REAL_LT_RDIV_EQ REAL_LT_RMUL
   REAL_LT_RMUL_EQ REAL_LT_SQUARE_ABS REAL_LT_TRANS REAL_MAX_LE
   REAL_MEASURABLE_BOUNDED_AE_BY_INTEGRABLE_IMP_INTEGRABLE
   REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE REAL_MEASURABLE_ON_DIV
   REAL_MIN_LE REAL_MIN_MIN REAL_MUL_AC REAL_MUL_ASSOC REAL_MUL_LID
   REAL_MUL_LINV REAL_MUL_LNEG REAL_MUL_LZERO REAL_MUL_RID REAL_MUL_RINV
   REAL_MUL_RNEG REAL_MUL_RZERO REAL_MUL_SYM REAL_NEGLIGIBLE_EMPTY
   REAL_NEGLIGIBLE_SING REAL_NEGLIGIBLE_SUBSET REAL_NEG_0 REAL_NEG_ADD
   REAL_NEG_LE0 REAL_NEG_NEG REAL_NOT_LE REAL_NOT_LT REAL_OF_NUM_EQ
   REAL_OF_NUM_LE REAL_OF_NUM_LT REAL_OF_NUM_SUB REAL_OF_NUM_SUC REAL_OPEN_UNIV
   REAL_POS REAL_POW2_ABS REAL_POW_1 REAL_POW_1_LE REAL_POW_2 REAL_POW_DIV
   REAL_POW_INV REAL_POW_LE2 REAL_POW_LT REAL_POW_LT2 REAL_POW_MONO_INV
   REAL_POW_MUL REAL_POW_NEG REAL_POW_ONE REAL_POW_POW REAL_POW_ZERO
   REAL_SEQ_OFFSET REAL_SUB_0 REAL_SUB_ADD REAL_SUB_LDISTRIB REAL_SUB_LE
   REAL_SUB_LT REAL_SUB_LZERO REAL_SUB_RDISTRIB REAL_SUB_REFL REAL_SUB_RZERO
   REAL_SUB_SUB2 REAL_SUMMABLE_COMPARISON REAL_SUMMABLE_GP REAL_TAYLOR
   RV_LEVEL_GE_IN_EVENTS RV_PREIMAGE_GE SELECT_AX SELECT_UNIQUE SET_IN_SIMP
   SIGMA_ALGEBRA_INTER SIGMA_ALGEBRA_UNION_COUNTABLE SIGMA_ATOM_CONTAINS
   SIGMA_ATOM_IN_G SIGMA_ATOM_SUBSET SIMPLE_COND_EXP_PROPERTY
   SIMPLE_COND_EXP_SIMPLE_RV SIMPLE_COND_EXP_SIMPLE_RV_WRT
   SIMPLE_COVARIANCE_INDEP SIMPLE_EXPECTATION_ABS_LE SIMPLE_EXPECTATION_ADD
   SIMPLE_EXPECTATION_CMUL SIMPLE_EXPECTATION_CONST SIMPLE_EXPECTATION_EXT
   SIMPLE_EXPECTATION_INDICATOR SIMPLE_EXPECTATION_MONO SIMPLE_EXPECTATION_POS
   SIMPLE_EXPECTATION_POW2_DIV SIMPLE_EXPECTATION_PRODUCT_INDEP
   SIMPLE_EXPECTATION_SUB : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms5 where
  (SIMPLE_EXPECTATION_SUM_FINITE SIMPLE_EXPECTATION_SUM_NUMSEG
   SIMPLE_EXPECTATION_SUM_ZERO SIMPLE_IMAGE SIMPLE_IMP_MARTINGALE
   SIMPLE_MARTINGALE_EXPECTATION_CONST SIMPLE_RV_ABS SIMPLE_RV_ADD
   SIMPLE_RV_BOUNDED SIMPLE_RV_CMUL SIMPLE_RV_CONST SIMPLE_RV_INDICATOR
   SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS SIMPLE_RV_MUL SIMPLE_RV_NEG
   SIMPLE_RV_SQUARE SIMPLE_RV_SUB SIMPLE_RV_SUM SIMPLE_RV_SUM_FINITE
   SIMPLE_RV_SUM_NUMSEG SIMPLE_RV_WRT_IMP_SIMPLE_RV SIMPLE_VARIANCE_ALT
   SIMPLE_VARIANCE_NONNEG SIMPLE_VARIANCE_SUM_IID SIN_0 SIN_ADD SIN_BOUND
   SIN_BOUNDS SIN_CIRCLE SIN_DOUBLE SIN_NEG SIN_PERIODIC SIN_SUB SND
   SNDCART_PASTECART SQRT_0 SQRT_INV SQRT_MUL SQRT_POS_LE SQRT_POS_LT SQRT_POW2
   SQRT_POW_2 SUBSEQUENCE_STEPWISE SUBSET SUBSET_ANTISYM SUBSET_NUMSEG
   SUBSET_REAL_INTERVAL SUBSET_REFL SUBSET_TRANS SUBSET_UNIV
   SUB_SIGMA_ALGEBRA_IN_EVENTS SUC_SUB1 SUM_ABS_LE SUM_ABS_NUMSEG SUM_ADD
   SUM_CLAUSES SUM_CLAUSES_LEFT SUM_CLAUSES_NUMSEG SUM_CLAUSES_RIGHT
   SUM_CONST_NUMSEG SUM_DELTA SUM_EQ SUM_EQ_0 SUM_EQ_0_NUMSEG SUM_EQ_NUMSEG
   SUM_LE SUM_LE_NUMSEG SUM_LMUL SUM_LT_ALL SUM_POS_LT_ALL SUM_RMUL
   SUM_SING_NUMSEG SUM_SUB SUM_SUB_NUMSEG SUM_TRIV_NUMSEG
   SUPERMARTINGALE_NEG_SUBMARTINGALE TAYLOR_CCOS TAYLOR_CSIN
   TRANSITIVE_STEPWISE_LE TRANSITIVE_STEPWISE_LT TRIVIAL_LIMIT_SEQUENTIALLY
   UNIONS_GSPEC UNIONS_IMAGE UNION_EMPTY VARIANCE_SIMPLE VECTOR_ADD_RID
   VECTOR_MUL_ASSOC VECTOR_MUL_LID VECTOR_MUL_RZERO VECTOR_NEG_0
   VSUM_CLAUSES_LEFT VSUM_CLAUSES_NUMSEG WEIERSTRASS_TRIG_POLYNOMIAL
   WITHINREAL_UNIV absolutely_real_integrable_on adapted cdf char_fn_im
   char_fn_re complex_pow cond_exp converges_as converges_in_prob
   distribution_fn drop filtration has_real_integral indep_rv indicator_fn
   integrable_on is_realinterval martingale measurable_wrt num_CASES
   num_RECURSION num_WOP o_DEF o_THM pairwise predictable random_variable
   real_bounded real_continuous_atreal real_convex_on real_differentiable
   real_div real_ge real_integrable_on real_max real_min real_pow sigma_algebra
   sigma_atom simple_adapted simple_expectation simple_martingale simple_rv
   simple_rv_wrt simple_submartingale sub_sigma_algebra submartingale : thm)
  deriving Inhabited

/-- What characteristic_functions.ml uses from Session besides theorems. -/
structure CharacteristicFunctionsDeps where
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
  COND_ELIM_CONV : ioconv  -- sets.ml's COND_ELIM_CONV
  REAL_DIFF_CONV : ioconv  -- realanalysis.ml's REAL_DIFF_CONV
  REAL_RING : term → ExceptT String IO thm
  SELECT_CONV : ioconv
  REAL_DIFFERENTIABLE_TAC : tactic
  REAL_DIFF_TAC : tactic
  core1 : CoreThms1
  core2 : CoreThms2
  core3 : CoreThms3
  core4 : CoreThms4
  core5 : CoreThms5

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 20 to 604                -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions01 where
  -- @@FIELDS
  simple_cdf : thm
  simple_char_fn_re : thm
  simple_char_fn_im : thm
  SIMPLE_CHAR_FN_ZERO : thm
  SIMPLE_CDF_BOUNDS : thm
  SIMPLE_RV_REAL_COMPOSE : thm
  SIMPLE_EXPECTATION_UPPER_BOUND : thm
  SIMPLE_EXPECTATION_LOWER_BOUND : thm
  SIMPLE_CHAR_FN_RE_BOUND : thm
  SIMPLE_CHAR_FN_IM_BOUND : thm
  SIN_POW2_LE : thm
  ONE_MINUS_COS_LE : thm
  SIMPLE_RV_COMPOSE_SUM_INDICATOR : thm
  SIMPLE_EXPECTATION_COMPOSE_SUM : thm
  SIMPLE_PROB_SUM_ONE : thm
  SIMPLE_JENSEN : thm
  SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP : thm
  SIMPLE_CHAR_FN_ADD_INDEP_RE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions01 [HolBase] (D : CharacteristicFunctionsDeps) :
    ExceptT String IO CharacteristicFunctions01 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC,
        REAL_FIELD, REAL_RING, new_definition, .. } := D
  let { COS_0, COS_ADD, COS_BOUNDS, COS_DOUBLE_SIN, EQ_TRANS, ETA_AX, EXTENSION,
        FINITE_IMAGE, FINITE_SUBSET, .. } := D.core1
  let { INDEP_RV_POINT_MASS, INDICATOR_FN_INTER, IN_ELIM_THM, IN_IMAGE, IN_INTER,
        IN_UNIONS, IN_UNIV, IS_REALINTERVAL_UNIV, PROB_FINITE_UNION_IN_EVENTS,
        PROB_LE_1, PROB_POSITIVE, RANDOM_VARIABLE_LEVEL_SET, .. } := D.core2
  let { REAL_ABS_SIN_BOUND_LE, REAL_ADD_LDISTRIB, REAL_CONVEX_ON_IMP_JENSEN, .. } := D.core3
  let { REAL_LE_LMUL, REAL_LE_SQUARE_ABS, REAL_LE_TRANS, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_LZERO, REAL_POW_2, REAL_POW_DIV, SET_IN_SIMP, SIMPLE_EXPECTATION_CMUL,
        SIMPLE_EXPECTATION_CONST, SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_INDICATOR,
        SIMPLE_EXPECTATION_MONO, SIMPLE_EXPECTATION_SUB, .. } := D.core4
  let { SIMPLE_EXPECTATION_SUM_FINITE, SIMPLE_IMAGE, SIMPLE_RV_CMUL, SIMPLE_RV_CONST,
        SIMPLE_RV_INDICATOR, SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS, SIMPLE_RV_MUL,
        SIMPLE_RV_SUM_FINITE, SIN_0, SIN_BOUNDS, SUBSET, SUM_DELTA, SUM_EQ, SUM_LMUL,
        SUM_RMUL, indicator_fn, random_variable, simple_expectation, simple_rv, .. } := D.core5
  -- @@SCOPE END

  let simple_cdf ← new_definition
    r"simple_cdf (p:A prob_space) (X:A->real) (x:real) =
   prob p {a | a IN prob_carrier p /\ X a <= x}"

  let simple_char_fn_re ← new_definition
    r"simple_char_fn_re (p:A prob_space) (X:A->real) (t:real) =
   simple_expectation p (\x. cos(t * X x))"

  let simple_char_fn_im ← new_definition
    r"simple_char_fn_im (p:A prob_space) (X:A->real) (t:real) =
   simple_expectation p (\x. sin(t * X x))"

  let SIMPLE_CHAR_FN_ZERO ← prove
    r"!p:A prob_space (X:A->real).
     simple_char_fn_re p X (&0) = &1 /\ simple_char_fn_im p X (&0) = &0"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_char_fn_re, simple_char_fn_im] THEN REWRITE_TAC [REAL_MUL_LZERO, SIN_0, COS_0] THEN REWRITE_TAC [SIMPLE_EXPECTATION_CONST])

  let SIMPLE_CDF_BOUNDS ← prove
    r"!p:A prob_space (X:A->real) x.
     simple_rv p X
     ==> &0 <= simple_cdf p X x /\ simple_cdf p X x <= &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_cdf] THENL [MATCH_MP_TAC PROB_POSITIVE THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [simple_rv])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN REWRITE_TAC [random_variable] THEN SIMP_TAC [], MATCH_MP_TAC PROB_LE_1 THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [simple_rv])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN REWRITE_TAC [random_variable] THEN SIMP_TAC []])

  let SIMPLE_RV_REAL_COMPOSE ← prove
    r"!p:A prob_space X (f:real->real).
     simple_rv p X ==> simple_rv p (\x. f(X x))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_rv] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [simple_rv])) THEN CONJ_TAC THENL [REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"a:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (f:real->real)((X:A->real) x) <= a} =
      UNIONS (IMAGE (\v. {x | x IN prob_carrier p /\ X x = v})
                    {v | (?y:A. y IN prob_carrier p /\ (X:A->real) y = v) /\
                         (f:real->real) v <= a})") SUBST1_TAC THENL [GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [IN_UNIONS, IN_IMAGE, IN_ELIM_THM] THEN EQ_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = X z}") THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"(X:A->real) z") THEN TRY BETA_TAC THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], DISCH_THEN (X_CHOOSE_THEN (← q r"s:A->bool") (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"v:real") STRIP_ASSUME_TAC) THEN UNDISCH_TAC (← q r"(z:A) IN s") THEN ASM_REWRITE_TAC [] THEN TRY BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"v:real") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN TRY BETA_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_LEVEL_SET THEN ASM_REWRITE_TAC [], MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{(X:A->real) x | x IN prob_carrier p}") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC []], MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (f:real->real)
                     {(X:A->real) x | x IN prob_carrier p}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"z:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(X:A->real) z") THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC []]])

  let SIMPLE_EXPECTATION_UPPER_BOUND ← prove
    r"!p:A prob_space Y c.
     simple_rv p Y /\
     (!x. x IN prob_carrier p ==> Y x <= c)
     ==> simple_expectation p Y <= c"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"c = simple_expectation (p:A prob_space) (\x:A. c:real)") SUBST1_TAC THENL [REWRITE_TAC [SIMPLE_EXPECTATION_CONST], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST])

  let SIMPLE_EXPECTATION_LOWER_BOUND ← prove
    r"!p:A prob_space Y c.
     simple_rv p Y /\
     (!x. x IN prob_carrier p ==> c <= Y x)
     ==> c <= simple_expectation p Y"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"c = simple_expectation (p:A prob_space) (\x:A. c:real)") SUBST1_TAC THENL [REWRITE_TAC [SIMPLE_EXPECTATION_CONST], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST])

  let SIMPLE_CHAR_FN_RE_BOUND ← prove
    r"!p:A prob_space (X:A->real) t.
     simple_rv p X ==> abs(simple_char_fn_re p X t) <= &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_re] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. cos(t * X x)) <= &1") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. cos(t * (X:A->real) x)"), (← q r"&1")] SIMPLE_EXPECTATION_UPPER_BOUND) THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, BETA_TAC THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (X:A->real) y") COS_BOUNDS) THEN REAL_ARITH_TAC], DISCH_THEN ACCEPT_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"-- &1 <= simple_expectation (p:A prob_space) (\x:A. cos(t * X x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. cos(t * (X:A->real) x)"), (← q r"-- &1")] SIMPLE_EXPECTATION_LOWER_BOUND) THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, BETA_TAC THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (X:A->real) y") COS_BOUNDS) THEN REAL_ARITH_TAC], DISCH_THEN ACCEPT_TAC], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let SIMPLE_CHAR_FN_IM_BOUND ← prove
    r"!p:A prob_space (X:A->real) t.
     simple_rv p X ==> abs(simple_char_fn_im p X t) <= &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_im] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. sin(t * X x)) <= &1") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sin(t * (X:A->real) x)"), (← q r"&1")] SIMPLE_EXPECTATION_UPPER_BOUND) THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, BETA_TAC THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (X:A->real) y") SIN_BOUNDS) THEN REAL_ARITH_TAC], DISCH_THEN ACCEPT_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"-- &1 <= simple_expectation (p:A prob_space) (\x:A. sin(t * X x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sin(t * (X:A->real) x)"), (← q r"-- &1")] SIMPLE_EXPECTATION_LOWER_BOUND) THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, BETA_TAC THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (X:A->real) y") SIN_BOUNDS) THEN REAL_ARITH_TAC], DISCH_THEN ACCEPT_TAC], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let SIN_POW2_LE ← prove
    r"!x:real. sin(x) pow 2 <= x pow 2"
    (GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_SQUARE_ABS)] THEN REWRITE_TAC [REAL_ABS_SIN_BOUND_LE])

  let ONE_MINUS_COS_LE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 - (&1 - &2 * s) = &2 * s")
    let r2 ← REAL_ARITH (← q r"&2 * x / &2 = x")
    prove
      r"!x:real. &1 - cos(x) <= x pow 2 / &2"
      (GEN_TAC THEN SUBGOAL_THEN (← q r"cos(x) = &1 - &2 * sin(x / &2) pow 2") SUBST1_TAC THENL [MP_TAC (← SPEC (← q r"x / &2") COS_DOUBLE_SIN) THEN REWRITE_TAC [r2], ALL_TAC] THEN REWRITE_TAC [r1] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&2 * (x / &2) pow 2") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [SIN_POW2_LE] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_POW_DIV, REAL_POW_2] THEN CONV_TAC REAL_FIELD])

  let SIMPLE_RV_COMPOSE_SUM_INDICATOR ← prove
    r"!p:A prob_space (X:A->real) (f:real->real) x.
     simple_rv p X /\ x IN prob_carrier p
     ==> f(X x) =
         sum (IMAGE X (prob_carrier p))
             (\u. f(u) * indicator_fn {z | z IN prob_carrier p /\ X z = u} x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"FINITE (IMAGE (X:A->real) (prob_carrier p))") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"(X:A->real) x IN IMAGE X (prob_carrier p)") ASSUME_TAC THENL [REWRITE_TAC [IN_IMAGE] THEN EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"!u:real. f(u) * indicator_fn
        {z:A | z IN prob_carrier p /\ (X:A->real) z = u} x =
      if X x = u then f(u) else &0") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (← q r"sum (IMAGE (X:A->real) (prob_carrier p))
                  (\u. if u = X x then f(X x) else &0)") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN ASM_CASES_TAC (← q r"(X:A->real) x = u") THENL [ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"~(u:real = (X:A->real) x)") ASSUME_TAC THENL [ASM_MESON_TAC [], ASM_REWRITE_TAC []]], REWRITE_TAC [SUM_DELTA] THEN ASM_REWRITE_TAC []])

  let SIMPLE_EXPECTATION_COMPOSE_SUM ← prove
    r"!p:A prob_space (X:A->real) (f:real->real).
     simple_rv p X
     ==> simple_expectation p (\x. f(X x)) =
         sum (IMAGE X (prob_carrier p))
             (\u. f(u) * prob p {x | x IN prob_carrier p /\ X x = u})"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"S = IMAGE (X:A->real) (prob_carrier p)") THEN SUBGOAL_THEN (← q r"FINITE (S:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "S" THEN REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. (f:real->real)((X:A->real) x)) =
     simple_expectation p (\x. sum (S:real->bool)
       (\u. f(u) * indicator_fn {z | z IN prob_carrier p /\ X z = u} x))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC SIMPLE_RV_COMPOSE_SUM_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\(u:real) (x:A). (f:real->real)(u) *
        indicator_fn {z:A | z IN prob_carrier (p:A prob_space) /\
          (X:A->real) z = u} x"), (← q r"S:real->bool")] SIMPLE_EXPECTATION_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC RANDOM_VARIABLE_LEVEL_SET THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"{z:A | z IN prob_carrier p /\ (X:A->real) z = u} IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_LEVEL_SET THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"indicator_fn {z:A | z IN prob_carrier p /\ (X:A->real) z = u}"), (← q r"(f:real->real) u")] SIMPLE_EXPECTATION_CMUL) THEN ANTS_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC [])

  let SIMPLE_PROB_SUM_ONE ← prove
    r"!p:A prob_space (X:A->real).
     simple_rv p X
     ==> sum (IMAGE X (prob_carrier p))
             (\v. prob p {x | x IN prob_carrier p /\ X x = v}) = &1"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\u:real. &1")] SIMPLE_EXPECTATION_COMPOSE_SUM) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_LID] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC [SIMPLE_EXPECTATION_CONST])

  let SIMPLE_JENSEN ← prove
    r"!p:A prob_space (X:A->real) (f:real->real).
     simple_rv p X /\ f real_convex_on (:real)
     ==> f(simple_expectation p X) <=
         simple_expectation p (\a. f(X a))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"V = IMAGE (X:A->real) (prob_carrier p)") THEN ABBREV_TAC (← q r"P = \v:real. prob (p:A prob_space) {x:A | x IN prob_carrier p /\ (X:A->real) x = v}") THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (X:A->real) =
     sum V (\v:real. v * (P:real->real) v)") SUBST1_TAC THENL [EXPAND_TAC "V" THEN EXPAND_TAC "P" THEN REWRITE_TAC [simple_expectation, SET_IN_SIMP], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\a:A. (f:real->real)((X:A->real) a)) =
     sum V (\v:real. f v * (P:real->real) v)") SUBST1_TAC THENL [EXPAND_TAC "V" THEN EXPAND_TAC "P" THEN MATCH_MP_TAC SIMPLE_EXPECTATION_COMPOSE_SUM THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (V:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "V" THEN REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum V (P:real->real) = &1") ASSUME_TAC THENL [EXPAND_TAC "V" THEN EXPAND_TAC "P" THEN MATCH_MP_TAC SIMPLE_PROB_SUM_ONE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!v:real. v IN V ==> &0 <= (P:real->real) v") ASSUME_TAC THENL [EXPAND_TAC "P" THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC RANDOM_VARIABLE_LEVEL_SET THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (V:real->bool) (\v:real. v * (P:real->real) v) =
                sum V (\v. P v * v)") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (V:real->bool) (\v:real. (f:real->real) v * (P:real->real) v) =
                sum V (\v. P v * f v)") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"(:real)"), (← q r"V:real->bool"), (← q r"P:real->real"), (← q r"\v:real. v")] REAL_CONVEX_ON_IMP_JENSEN) THEN BETA_TAC THEN ASM_REWRITE_TAC [IN_UNIV, IS_REALINTERVAL_UNIV, ETA_AX])

  let SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP ← prove
    r"!p:A prob_space (X:A->real) (Y:A->real) (f:real->real) (g:real->real).
     simple_rv p X /\ simple_rv p Y /\ indep_rv p X Y
     ==> simple_expectation p (\x. f(X x) * g(Y x)) =
         simple_expectation p (\x. f(X x)) *
         simple_expectation p (\x. g(Y x))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"RX = IMAGE (X:A->real) (prob_carrier p)") THEN ABBREV_TAC (← q r"RY = IMAGE (Y:A->real) (prob_carrier p)") THEN SUBGOAL_THEN (← q r"FINITE (RX:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "RX" THEN REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (RY:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "RY" THEN REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. (f:real->real)((X:A->real) x) * (g:real->real)((Y:A->real) x)) =
     simple_expectation p (\x. sum (RX:real->bool) (\u. sum (RY:real->bool)
       (\v. f(u) * g(v) * indicator_fn
         {z | z IN prob_carrier p /\ X z = u /\ Y z = v} x)))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"(f:real->real)((X:A->real) x) =
      sum (RX:real->bool) (\u. f(u) * indicator_fn
        {z | z IN prob_carrier p /\ X z = u} x)") SUBST1_TAC THENL [EXPAND_TAC "RX" THEN MATCH_MP_TAC SIMPLE_RV_COMPOSE_SUM_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(g:real->real)((Y:A->real) x) =
      sum (RY:real->bool) (\v. g(v) * indicator_fn
        {z | z IN prob_carrier p /\ Y z = v} x)") SUBST1_TAC THENL [EXPAND_TAC "RY" THEN MATCH_MP_TAC SIMPLE_RV_COMPOSE_SUM_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ONCE_REWRITE_TAC [(← GSYM SUM_RMUL)] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN ONCE_REWRITE_TAC [(← GSYM SUM_LMUL)] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"{z:A | z IN prob_carrier p /\ (X:A->real) z = u /\ (Y:A->real) z = v} =
      {z | z IN prob_carrier p /\ X z = u} INTER
      {z | z IN prob_carrier p /\ Y z = v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [INDICATOR_FN_INTER] THEN ABBREV_TAC (← q r"a = indicator_fn {z:A | z IN prob_carrier p /\ (X:A->real) z = u} (x:A)") THEN ABBREV_TAC (← q r"b = indicator_fn {z:A | z IN prob_carrier p /\ (Y:A->real) z = v} (x:A)") THEN CONV_TAC REAL_RING, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\(u:real) (x:A). sum (RY:real->bool) (\(v:real). (f:real->real)(u) * (g:real->real)(v) *
        indicator_fn {z:A | z IN prob_carrier (p:A prob_space) /\
          (X:A->real) z = u /\ (Y:A->real) z = v} x)"), (← q r"RX:real->bool")] SIMPLE_EXPECTATION_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\(v:real) (x:A). (f:real->real)(u) * (g:real->real)(v) *
         indicator_fn {z:A | z IN prob_carrier (p:A prob_space) /\
           (X:A->real) z = u /\ (Y:A->real) z = v} x"), (← q r"RY:real->bool")] SIMPLE_RV_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], DISCH_THEN ACCEPT_TAC], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"sum (RX:real->bool) (\u. simple_expectation (p:A prob_space) (\x. sum (RY:real->bool)
       (\v. (f:real->real) u * (g:real->real) v *
         indicator_fn {z | z IN prob_carrier p /\ (X:A->real) z = u /\
           (Y:A->real) z = v} x))) =
     sum RX (\u. sum RY (\v. f(u) * g(v) *
       prob p {z | z IN prob_carrier p /\ X z = u /\ Y z = v}))") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\(v:real) (x:A). (f:real->real)(u) * (g:real->real)(v) *
         indicator_fn {z:A | z IN prob_carrier (p:A prob_space) /\
           (X:A->real) z = u /\ (Y:A->real) z = v} x"), (← q r"RY:real->bool")] SIMPLE_EXPECTATION_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"{z:A | z IN prob_carrier p /\ (X:A->real) z = u /\
       (Y:A->real) z = v} IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"indicator_fn {z:A | z IN prob_carrier (p:A prob_space) /\
        (X:A->real) z = u /\ (Y:A->real) z = v}"), (← q r"(f:real->real) u * (g:real->real) v")] SIMPLE_EXPECTATION_CMUL) THEN ANTS_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (RX:real->bool) (\u. sum (RY:real->bool) (\v.
       (f:real->real)(u) * (g:real->real)(v) *
       prob (p:A prob_space)
         {z | z IN prob_carrier p /\ (X:A->real) z = u /\ (Y:A->real) z = v})) =
     sum RX (\u. sum RY (\v.
       f(u) * g(v) *
       (prob p {z | z IN prob_carrier p /\ X z = u} *
        prob p {z | z IN prob_carrier p /\ Y z = v})))") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC INDEP_RV_POINT_MASS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u:real. sum (RY:real->bool) (\v:real.
       (f:real->real)(u) * (g:real->real)(v) *
       (prob (p:A prob_space) {z | z IN prob_carrier p /\ (X:A->real) z = u} *
        prob p {z | z IN prob_carrier p /\ (Y:A->real) z = v})) =
     (f(u) * prob p {z | z IN prob_carrier p /\ X z = u}) *
     sum RY (\v. g(v) * prob p {z | z IN prob_carrier p /\ Y z = v})") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(\v:real. (f:real->real)(u) * (g:real->real)(v) *
        (prob (p:A prob_space) {z | z IN prob_carrier p /\ (X:A->real) z = u} *
         prob p {z | z IN prob_carrier p /\ (Y:A->real) z = v})) =
      (\v. (f(u) * prob p {z | z IN prob_carrier p /\ X z = u}) *
           (g(v) * prob p {z | z IN prob_carrier p /\ Y z = v}))") SUBST1_TAC THENL [ABS_TAC THEN ABBREV_TAC (← q r"a = (f:real->real) u") THEN ABBREV_TAC (← q r"b = (g:real->real) v") THEN ABBREV_TAC (← q r"c = prob (p:A prob_space)
      {z | z IN prob_carrier p /\ (X:A->real) z = u}") THEN ABBREV_TAC (← q r"d = prob (p:A prob_space)
      {z | z IN prob_carrier p /\ (Y:A->real) z = v}") THEN CONV_TAC REAL_RING, REWRITE_TAC [SUM_LMUL]], REWRITE_TAC [SUM_RMUL]] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. (f:real->real)((X:A->real) x)) =
     sum (RX:real->bool) (\u. f(u) * prob p {x | x IN prob_carrier p /\ X x = u})") (fun th => REWRITE_TAC [th]) THENL [EXPAND_TAC "RX" THEN MATCH_MP_TAC SIMPLE_EXPECTATION_COMPOSE_SUM THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. (g:real->real)((Y:A->real) x)) =
     sum (RY:real->bool) (\u. g(u) * prob p {x | x IN prob_carrier p /\ Y x = u})") (fun th => REWRITE_TAC [th]) THEN EXPAND_TAC "RY" THEN MATCH_MP_TAC SIMPLE_EXPECTATION_COMPOSE_SUM THEN ASM_REWRITE_TAC [])

  let SIMPLE_CHAR_FN_ADD_INDEP_RE ← prove
    r"!p:A prob_space (X:A->real) (Y:A->real) t.
     simple_rv p X /\ simple_rv p Y /\ indep_rv p X Y
     ==> simple_char_fn_re p (\x. X x + Y x) t =
         simple_char_fn_re p X t * simple_char_fn_re p Y t -
         simple_char_fn_im p X t * simple_char_fn_im p Y t"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_re, simple_char_fn_im] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. cos(t * (X:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. cos(t * (Y:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. sin(t * (X:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. sin(t * (Y:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
       (\x:A. cos(t * (X:A->real) x) * cos(t * (Y:A->real) x))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
       (\x:A. sin(t * (X:A->real) x) * sin(t * (Y:A->real) x))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. cos(t * ((X:A->real) x + (Y:A->real) x)) =
           cos(t * X x) * cos(t * Y x) - sin(t * X x) * sin(t * Y x)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [REAL_ADD_LDISTRIB, COS_ADD], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. cos(t * (X:A->real) x) * cos(t * (Y:A->real) x) -
              sin(t * X x) * sin(t * Y x)) =
     simple_expectation p (\x. cos(t * X x) * cos(t * Y x)) -
     simple_expectation p (\x. sin(t * X x) * sin(t * Y x))") (fun th => REWRITE_TAC [th]) THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. cos(t * (X:A->real) x) * cos(t * (Y:A->real) x)"), (← q r"\x:A. sin(t * (X:A->real) x) * sin(t * (Y:A->real) x)")] SIMPLE_EXPECTATION_SUB) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. cos(t * (X:A->real) x) * cos(t * (Y:A->real) x)) =
     simple_expectation p (\x. cos(t * X x)) *
     simple_expectation p (\x. cos(t * Y x))") (fun th => REWRITE_TAC [th]) THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"Y:A->real"), (← q r"\u:real. cos(t * u)"), (← q r"\v:real. cos(t * v)")] SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. sin(t * (X:A->real) x) * sin(t * (Y:A->real) x)) =
     simple_expectation p (\x. sin(t * X x)) *
     simple_expectation p (\x. sin(t * Y x))") (fun th => REWRITE_TAC [th]) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"Y:A->real"), (← q r"\u:real. sin(t * u)"), (← q r"\v:real. sin(t * v)")] SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

  -- @@RETURN BEGIN
  return { simple_cdf, simple_char_fn_re, simple_char_fn_im, SIMPLE_CHAR_FN_ZERO,
           SIMPLE_CDF_BOUNDS, SIMPLE_RV_REAL_COMPOSE, SIMPLE_EXPECTATION_UPPER_BOUND,
           SIMPLE_EXPECTATION_LOWER_BOUND, SIMPLE_CHAR_FN_RE_BOUND,
           SIMPLE_CHAR_FN_IM_BOUND, SIN_POW2_LE, ONE_MINUS_COS_LE,
           SIMPLE_RV_COMPOSE_SUM_INDICATOR, SIMPLE_EXPECTATION_COMPOSE_SUM,
           SIMPLE_PROB_SUM_ONE, SIMPLE_JENSEN, SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP,
           SIMPLE_CHAR_FN_ADD_INDEP_RE }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 694 to 1278              -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions02 where
  -- @@FIELDS
  SIMPLE_CHAR_FN_ADD_INDEP_IM : thm
  SIMPLE_EXPECTATION_SQ_LE : thm
  SIMPLE_CHAR_FN_MODULUS_LE : thm
  COMPLEX_PRODUCT_MODULUS_SQ : thm
  SIMPLE_CHAR_FN_SUM_IID_MODULUS : thm
  COS_APPROX_BOUND : thm
  SIMPLE_CHAR_FN_RE_APPROX : thm
  LOG_LOWER_BOUND : thm
  POW_LE_EXP_NEG : thm
  EXP_NEG_LE_POW : thm
  ONE_MINUS_EXP_NEG_LE : thm
  EXP_DIFF_LE : thm
  POW_EXP_NEG_DIFF : thm
  REALLIM_POW_EXP_NEG : thm
  POW_DIFF_BOUND_UNIT : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions02 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) :
    ExceptT String IO CharacteristicFunctions02 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, REAL_RING, num_CONV, .. } := D
  let { ARITH, COMPLEX_DIV_1, COMPLEX_MUL_LID, COMPLEX_MUL_RID, COMPLEX_NORM_CX,
        COMPLEX_POW_1, CX_ADD, CX_COS, CX_DIV, CX_MUL, CX_NEG, CX_POW, CX_SUB, EXP_LOG,
        FUN_EQ_THM, .. } := D.core1
  let { IM_CX, LE_0, LE_REFL, LOG_INV, LOG_LE_STRONG, LT_0, NOT_SUC, .. } := D.core2
  let { REALLIM_SEQUENTIALLY, REAL_ABS_0, REAL_ABS_MUL, REAL_ABS_POS, REAL_ABS_POW,
        REAL_ADD_LDISTRIB, REAL_ARCH, REAL_EVENPOW_ABS, REAL_EXP_0, REAL_EXP_ADD,
        REAL_EXP_LE_X, REAL_EXP_MONO_LE, REAL_EXP_N, REAL_EXP_POS_LE, .. } := D.core3
  let { REAL_LET_TRANS, REAL_LE_ADD2, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_INV_EQ,
        REAL_LT_LDIV_EQ, REAL_LT_LMUL_EQ, REAL_LT_RMUL, REAL_LT_TRANS, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_RID, REAL_NEG_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_LE,
        REAL_OF_NUM_LT, REAL_OF_NUM_SUC, REAL_POS, REAL_POW_1_LE, REAL_POW_LE2,
        REAL_POW_MUL, REAL_SUB_LE, REAL_SUB_LT, SIMPLE_EXPECTATION_ABS_LE,
        SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CMUL, SIMPLE_EXPECTATION_CONST,
        SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_MONO, SIMPLE_EXPECTATION_SUB, .. } := D.core4
  let { SIMPLE_RV_ABS, SIMPLE_RV_CMUL, SIMPLE_RV_CONST, SIMPLE_RV_MUL, SIMPLE_RV_SUB,
        SIMPLE_RV_SUM_NUMSEG, SIMPLE_VARIANCE_ALT, SIMPLE_VARIANCE_NONNEG, SIN_ADD,
        SIN_CIRCLE, SUM_CLAUSES_NUMSEG, SUM_SING_NUMSEG, TAYLOR_CCOS,
        VSUM_CLAUSES_NUMSEG, complex_pow, real_div, real_pow, .. } := D.core5
  let { SIMPLE_CHAR_FN_ADD_INDEP_RE, SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP,
        SIMPLE_RV_REAL_COMPOSE, simple_char_fn_im, simple_char_fn_re, .. } := BCharacteristicFunctions01
  -- @@SCOPE END

  let SIMPLE_CHAR_FN_ADD_INDEP_IM ← prove
    r"!p:A prob_space (X:A->real) (Y:A->real) t.
     simple_rv p X /\ simple_rv p Y /\ indep_rv p X Y
     ==> simple_char_fn_im p (\x. X x + Y x) t =
         simple_char_fn_re p X t * simple_char_fn_im p Y t +
         simple_char_fn_im p X t * simple_char_fn_re p Y t"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_re, simple_char_fn_im] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. cos(t * (X:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. cos(t * (Y:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. sin(t * (X:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. sin(t * (Y:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
       (\x:A. sin(t * (X:A->real) x) * cos(t * (Y:A->real) x))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
       (\x:A. cos(t * (X:A->real) x) * sin(t * (Y:A->real) x))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. sin(t * ((X:A->real) x + (Y:A->real) x)) =
           sin(t * X x) * cos(t * Y x) + cos(t * X x) * sin(t * Y x)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [REAL_ADD_LDISTRIB, SIN_ADD], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. sin(t * (X:A->real) x) * cos(t * (Y:A->real) x) +
              cos(t * X x) * sin(t * Y x)) =
     simple_expectation p (\x. sin(t * X x) * cos(t * Y x)) +
     simple_expectation p (\x. cos(t * X x) * sin(t * Y x))") (fun th => REWRITE_TAC [th]) THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sin(t * (X:A->real) x) * cos(t * (Y:A->real) x)"), (← q r"\x:A. cos(t * (X:A->real) x) * sin(t * (Y:A->real) x)")] SIMPLE_EXPECTATION_ADD) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. sin(t * (X:A->real) x) * cos(t * (Y:A->real) x)) =
     simple_expectation p (\x. sin(t * X x)) *
     simple_expectation p (\x. cos(t * Y x))") (fun th => REWRITE_TAC [th]) THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"Y:A->real"), (← q r"\u:real. sin(t * u)"), (← q r"\v:real. cos(t * v)")] SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. cos(t * (X:A->real) x) * sin(t * (Y:A->real) x)) =
     simple_expectation p (\x. cos(t * X x)) *
     simple_expectation p (\x. sin(t * Y x))") (fun th => REWRITE_TAC [th]) THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"Y:A->real"), (← q r"\u:real. cos(t * u)"), (← q r"\v:real. sin(t * v)")] SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC])

  let SIMPLE_EXPECTATION_SQ_LE ← prove
    r"!p:A prob_space (X:A->real).
     simple_rv p X
     ==> simple_expectation p X pow 2 <=
         simple_expectation p (\x. X x pow 2)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real")] SIMPLE_VARIANCE_ALT) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real")] SIMPLE_VARIANCE_NONNEG) THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC)

  let SIMPLE_CHAR_FN_MODULUS_LE ← prove
    r"!p:A prob_space (X:A->real) t.
     simple_rv p X
     ==> simple_char_fn_re p X t pow 2 + simple_char_fn_im p X t pow 2 <= &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_re, simple_char_fn_im] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. cos(t * (X:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. sin(t * (X:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space) (\x:A. cos(t * (X:A->real) x) pow 2) +
     simple_expectation p (\x. sin(t * X x) pow 2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. cos(t * (X:A->real) x)")] SIMPLE_EXPECTATION_SQ_LE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sin(t * (X:A->real) x)")] SIMPLE_EXPECTATION_SQ_LE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. cos(t * (X:A->real) x) pow 2) +
     simple_expectation p (\x. sin(t * X x) pow 2) =
     simple_expectation p (\x:A. &1)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. cos(t * (X:A->real) x) pow 2)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. cos(t * y) pow 2")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. sin(t * (X:A->real) x) pow 2)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. sin(t * y) pow 2")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. cos(t * (X:A->real) x) pow 2"), (← q r"\x:A. sin(t * (X:A->real) x) pow 2")] SIMPLE_EXPECTATION_ADD) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN (SUBST1_TAC o GSYM) THEN MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPEC (← q r"t * (X:A->real) y") SIN_CIRCLE) THEN REAL_ARITH_TAC, REWRITE_TAC [SIMPLE_EXPECTATION_CONST] THEN REAL_ARITH_TAC])

  let COMPLEX_PRODUCT_MODULUS_SQ ← prove
    r"!r1:real s1:real r2:real s2:real.
     (r1 * r2 - s1 * s2) pow 2 + (r1 * s2 + s1 * r2) pow 2 =
     (r1 pow 2 + s1 pow 2) * (r2 pow 2 + s2 pow 2)"
    (REPEAT GEN_TAC THEN CONV_TAC REAL_RING)

  let SIMPLE_CHAR_FN_SUM_IID_MODULUS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"k < n ==> k < SUC n")
    let r2 ← ARITH_RULE (← q r"i <= n ==> i <= SUC n")
    let r3 ← ARITH_RULE (← q r"i <= n ==> i <= SUC n")
    let r4 ← ARITH_RULE (← q r"n < SUC n")
    let r5 ← ARITH_RULE (← q r"i <= n ==> i <= SUC n")
    prove
      r"!p:A prob_space (X:num->A->real) n t.
       (!i. i <= n ==> simple_rv p (X i)) /\
       (!i. i <= n ==>
          simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
          simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
       (!k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
       ==> simple_char_fn_re p (\x. sum(0..n) (\i. X i x)) t pow 2 +
           simple_char_fn_im p (\x. sum(0..n) (\i. X i x)) t pow 2 =
           (simple_char_fn_re p (X 0) t pow 2 +
            simple_char_fn_im p (X 0) t pow 2) pow (SUC n)"
      (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(0..0) (\i. (X:num->A->real) i x)) = X 0") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM, SUM_SING_NUMSEG] THEN GEN_TAC THEN BETA_TAC THEN REFL_TAC, REWRITE_TAC [real_pow, REAL_MUL_RID]], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:A. sum(0..SUC n) (\i. (X:num->A->real) i x) =
              sum(0..n) (\i. X i x) + X (SUC n) x") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
       (\x:A. sum(0..n) (\i. (X:num->A->real) i x))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG THEN ASM_MESON_TAC [r5], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) ((X:num->A->real) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"indep_rv (p:A prob_space)
       (\x:A. sum(0..n) (\i. (X:num->A->real) i x)) (X (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [r4], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sum(0..n) (\i. (X:num->A->real) i x)"), (← q r"(X:num->A->real) (SUC n)"), (← q r"t:real")] SIMPLE_CHAR_FN_ADD_INDEP_RE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sum(0..n) (\i. (X:num->A->real) i x)"), (← q r"(X:num->A->real) (SUC n)"), (← q r"t:real")] SIMPLE_CHAR_FN_ADD_INDEP_IM) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [COMPLEX_PRODUCT_MODULUS_SQ] THEN SUBGOAL_THEN (← q r"simple_char_fn_re (p:A prob_space) ((X:num->A->real) (SUC n)) t =
        simple_char_fn_re p (X 0) t /\
        simple_char_fn_im p (X (SUC n)) t = simple_char_fn_im p (X 0) t") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [LE_REFL], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"simple_char_fn_re (p:A prob_space)
          (\x:A. sum(0..n) (\i. (X:num->A->real) i x)) t pow 2 +
        simple_char_fn_im p (\x. sum(0..n) (\i. X i x)) t pow 2 =
        (simple_char_fn_re p (X 0) t pow 2 +
         simple_char_fn_im p (X 0) t pow 2) pow (SUC n)") SUBST1_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [ASM_MESON_TAC [r3], ASM_MESON_TAC [r2], ASM_MESON_TAC [r1]], ALL_TAC] THEN REWRITE_TAC [real_pow] THEN CONV_TAC REAL_RING])

  let COS_APPROX_BOUND ← prove
    r"!x:real. abs(cos(x) - (&1 - x pow 2 / &2)) <= x pow 4 / &6"
    (GEN_TAC THEN MP_TAC (← ISPECL [(← q r"1"), (← q r"Cx x")] TAYLOR_CCOS) THEN REWRITE_TAC [(← ExceptT.mk (num_CONV (← q r"1"))), VSUM_CLAUSES_NUMSEG, LE_0] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [(← GSYM CX_COS), complex_pow, COMPLEX_POW_1, COMPLEX_MUL_RID, COMPLEX_MUL_LID, COMPLEX_DIV_1] THEN REWRITE_TAC [(← GSYM CX_MUL), (← GSYM CX_NEG), (← GSYM CX_POW), (← GSYM CX_ADD), (← GSYM CX_SUB), (← GSYM CX_DIV), COMPLEX_NORM_CX] THEN REWRITE_TAC [IM_CX, REAL_ABS_0, REAL_EXP_0, REAL_MUL_LID] THEN SIMP_TAC [REAL_EVENPOW_ABS, ARITH] THEN REAL_ARITH_TAC)

  let SIMPLE_CHAR_FN_RE_APPROX ← prove
    r"!p:A prob_space (X:A->real) t.
    simple_rv p X
    ==> abs(simple_char_fn_re p X t -
            (&1 - t pow 2 * simple_expectation p (\x. X x pow 2) / &2))
        <= t pow 4 * simple_expectation p (\x. X x pow 4) / &6"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_re] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. cos(t * (X:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. (X:A->real) x pow 2)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. y pow 2")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. (X:A->real) x pow 4)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. y pow 4")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x:A. &1 - t pow 2 * (X:A->real) x pow 2 / &2)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. &1 - t pow 2 * y pow 2 / &2")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. &1 - t pow 2 * (X:A->real) x pow 2 / &2) =
     &1 - t pow 2 * simple_expectation p (\x. X x pow 2) / &2") (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x:A. &1 - t pow 2 * (X:A->real) x pow 2 / &2) =
      simple_expectation p (\x. &1 - (t pow 2 / &2) * X x pow 2)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. &1"), (← q r"\x:A. (t pow 2 / &2) * (X:A->real) x pow 2")] SIMPLE_EXPECTATION_SUB) THEN BETA_TAC THEN ANTS_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST] THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [SIMPLE_EXPECTATION_CONST] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:A->real) x pow 2"), (← q r"t pow 2 / &2")] SIMPLE_EXPECTATION_CMUL) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. cos(t * (X:A->real) x)) -
     simple_expectation p (\x. &1 - t pow 2 * X x pow 2 / &2) =
     simple_expectation p
       (\x. cos(t * X x) - (&1 - t pow 2 * X x pow 2 / &2))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x. abs(cos(t * (X:A->real) x) -
             (&1 - t pow 2 * X x pow 2 / &2)))") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_ABS_LE THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x:A. t pow 4 * (X:A->real) x pow 4 / &6)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. t pow 4 * y pow 4 / &6")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (X:A->real) a") COS_APPROX_BOUND) THEN REWRITE_TAC [real_div, REAL_POW_MUL, (← GSYM REAL_MUL_ASSOC)] THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. t pow 4 * (X:A->real) x pow 4 / &6) =
     t pow 4 * simple_expectation p (\x. X x pow 4) / &6") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. t pow 4 * (X:A->real) x pow 4 / &6) =
     simple_expectation p (\x. (t pow 4 / &6) * X x pow 4)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:A->real) x pow 4"), (← q r"t pow 4 / &6")] SIMPLE_EXPECTATION_CMUL) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC)

  let LOG_LOWER_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 + (y - &1) = y")
    prove
      r"!x. &0 < x ==> &1 - inv(x) <= log(x)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"log(inv(x:real)) <= inv(x) - &1") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"inv(x:real) - &1") LOG_LE_STRONG) THEN REWRITE_TAC [r1] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [REAL_LT_INV_EQ], ALL_TAC] THEN SUBGOAL_THEN (← q r"log(inv(x:real)) = --log(x)") SUBST_ALL_TAC THENL [MATCH_MP_TAC LOG_INV THEN ASM_REWRITE_TAC [], ASM_REAL_ARITH_TAC])

  let POW_LE_EXP_NEG ← prove
    r"!c n. &0 <= c /\ c < &(SUC n)
         ==> (&1 - c / &(SUC n)) pow (SUC n) <= exp(--c)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(c / &(SUC n))) pow (SUC n)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_SUB_LE] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ, REAL_OF_NUM_LT, LT_0] THEN ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"--(c / &(SUC n))") REAL_EXP_LE_X) THEN REAL_ARITH_TAC], REWRITE_TAC [(← GSYM REAL_EXP_N)] THEN SUBGOAL_THEN (← q r"&(SUC n) * --(c / &(SUC n)) = --c") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") MP_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], CONV_TAC REAL_FIELD]])

  let EXP_NEG_LE_POW ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a = b ==> b <= l ==> a <= l")
    prove
      r"!c n. &0 <= c /\ c < &(SUC n)
           ==> exp(--(c * &(SUC n) / (&(SUC n) - c)))
               <= (&1 - c / &(SUC n)) pow (SUC n)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < &(SUC n)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &1 - c / &(SUC n)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_SUB_LT, REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &(SUC n) - c") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(&1 - c / &(SUC n)) pow (SUC n) =
       exp(&(SUC n) * log(&1 - c / &(SUC n)))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ONCE_REWRITE_TAC [REAL_EXP_N] THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC EXP_LOG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_EXP_MONO_LE] THEN SUBGOAL_THEN (← q r"--(c / (&(SUC n) - c)) <= log(&1 - c / &(SUC n))") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"&1 - c / &(SUC n)") LOG_LOWER_BOUND) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0) /\ ~(&(SUC n) - c = &0)") MP_TAC THENL [ASM_SIMP_TAC [REAL_OF_NUM_EQ, NOT_SUC] THEN ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(SUC n) * --(c / (&(SUC n) - c))") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"~(&(SUC n) = &0) /\ ~(&(SUC n) - c = &0)") MP_TAC THENL [ASM_SIMP_TAC [REAL_OF_NUM_EQ, NOT_SUC] THEN ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POS], ASM_REWRITE_TAC []]])

  let ONE_MINUS_EXP_NEG_LE ← prove
    r"!y. &1 - exp(--y) <= y"
    (GEN_TAC THEN MP_TAC (← SPEC (← q r"--(y:real)") REAL_EXP_LE_X) THEN REAL_ARITH_TAC)

  let EXP_DIFF_LE ← prove
    r"!a y. exp(--a) - exp(--(a + y)) <= exp(--a) * y"
    (REPEAT GEN_TAC THEN REWRITE_TAC [REAL_NEG_ADD, REAL_EXP_ADD] THEN SUBGOAL_THEN (← q r"exp(--a) - exp(--a) * exp(--y) =
                exp(--a) * (&1 - exp(--y))") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE, ONE_MINUS_EXP_NEG_LE])

  let POW_EXP_NEG_DIFF ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a <= b ==> c - b <= c - a")
    prove
      r"!c n. &0 < c /\ c < &(SUC n)
           ==> exp(--c) - (&1 - c / &(SUC n)) pow (SUC n)
               <= exp(--c) * c pow 2 / (&(SUC n) - c)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < &(SUC n) - c") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--c) - exp(--(c * &(SUC n) / (&(SUC n) - c)))") THEN CONJ_TAC THENL [MATCH_MP_TAC r1 THEN MATCH_MP_TAC EXP_NEG_LE_POW THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"c * &(SUC n) / (&(SUC n) - c) = c + c pow 2 / (&(SUC n) - c)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"~(&(SUC n) - c = &0)") MP_TAC THENL [ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], ALL_TAC] THEN MATCH_ACCEPT_TAC (← SPECL [(← q r"c:real"), (← q r"c pow 2 / (&(SUC n) - c)")] EXP_DIFF_LE))

  let REALLIM_POW_EXP_NEG ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < &2")
    let r2 ← REAL_ARITH (← q r"&0 < &1")
    let r3 ← REAL_ARITH (← q r"&0 < &1")
    prove
      r"!c. &0 < c ==>
     ((\n. (&1 - c / &(SUC n)) pow (SUC n)) ---> exp(--c)) sequentially"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"&2 * c") (← MATCH_MP REAL_ARCH r3)) THEN REWRITE_TAC [REAL_MUL_RID] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"K:num")) THEN MP_TAC (← SPEC (← q r"&2 * exp(--c) * c pow 2 / e") (← MATCH_MP REAL_ARCH r2)) THEN REWRITE_TAC [REAL_MUL_RID] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:num")) THEN EXISTS_TAC (← q r"M + K:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"c < &(SUC n)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&K") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_OF_NUM_LE] THEN ASM_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&2 * c < &(SUC n)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&K") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [REAL_OF_NUM_LE] THEN ASM_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &(SUC n) - c") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(&1 - c / &(SUC n)) pow (SUC n) <= exp(--c)") ASSUME_TAC THENL [MATCH_MP_TAC POW_LE_EXP_NEG THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs((&1 - c / &(SUC n)) pow (SUC n) - exp(--c)) =
                  exp(--c) - (&1 - c / &(SUC n)) pow (SUC n)") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"exp(--c) * c pow 2 / (&(SUC n) - c)") THEN CONJ_TAC THENL [MATCH_MP_TAC POW_EXP_NEG_DIFF THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--c) * c pow 2 / (&(SUC n) - c) =
                  (exp(--c) * c pow 2) / (&(SUC n) - c)") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_MUL_ASSOC], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN ONCE_REWRITE_TAC [(← GSYM (← MATCH_MP REAL_LT_LMUL_EQ r1))] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"e * &(SUC n)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"&2 * exp(--c) * c pow 2 / e < &(SUC n)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"&M") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(&2 * exp(--c) * c pow 2 / e) * e < &(SUC n) * e") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(&2 * exp(--c) * c pow 2 / e) * e =
                   &2 * (exp(--c) * c pow 2)") SUBST_ALL_TAC THENL [SUBGOAL_THEN (← q r"~(e = &0)") MP_TAC THENL [ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], ALL_TAC] THEN SUBGOAL_THEN (← q r"&(SUC n) * e = e * &(SUC n)") SUBST_ALL_TAC THENL [CONV_TAC REAL_RING, ALL_TAC] THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"&2 * (e * (&(SUC n) - c)) = e * (&2 * (&(SUC n) - c))") SUBST1_TAC THENL [CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]])

  let POW_DIFF_BOUND_UNIT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a - b = c + d ==> abs(a - b) <= abs c + abs d")
    prove
      r"!n x y. abs(x) <= &1 /\ abs(y) <= &1
             ==> abs(x pow n - y pow n) <= &n * abs(x - y)"
      (INDUCT_TAC THENL [REWRITE_TAC [real_pow] THEN REAL_ARITH_TAC, ALL_TAC] THEN REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [real_pow] THEN SUBGOAL_THEN (← q r"abs(x pow n - y pow n) <= &n * abs(x - y)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(y pow n) <= &1") ASSUME_TAC THENL [REWRITE_TAC [REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC [REAL_ABS_POS], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(x * (x pow n - y pow n)) +
                abs((x - y) * y pow n)") THEN CONJ_TAC THENL [MATCH_MP_TAC r1 THEN CONV_TAC REAL_RING, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(x) * abs(x pow n - y pow n) <= &n * abs(x - y)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(x) * (&n * abs(x - y))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [REAL_ABS_POS], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * (&n * abs(x - y))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_POS, REAL_ABS_POS], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(x - y) * abs(y pow n) <= abs(x - y)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(x - y) * &1") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [REAL_ABS_POS], REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&n * abs(x - y) + abs(x - y)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC [], REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { SIMPLE_CHAR_FN_ADD_INDEP_IM, SIMPLE_EXPECTATION_SQ_LE,
           SIMPLE_CHAR_FN_MODULUS_LE, COMPLEX_PRODUCT_MODULUS_SQ,
           SIMPLE_CHAR_FN_SUM_IID_MODULUS, COS_APPROX_BOUND, SIMPLE_CHAR_FN_RE_APPROX,
           LOG_LOWER_BOUND, POW_LE_EXP_NEG, EXP_NEG_LE_POW, ONE_MINUS_EXP_NEG_LE,
           EXP_DIFF_LE, POW_EXP_NEG_DIFF, REALLIM_POW_EXP_NEG, POW_DIFF_BOUND_UNIT }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 1328 to 2045             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions03 where
  -- @@FIELDS
  REALLIM_POW_EXP_NEG_PERTURB : thm
  SIMPLE_CHAR_FN_RE_POW_CONV_EXP : thm
  REAL_MUL_SUB_REARRANGE : thm
  SIMPLE_CHAR_FN_SUM_IID_TRIANGLE : thm
  SIMPLE_CHAR_FN_SUM_IID_RE_BOUND : thm
  SIN_APPROX_BOUND : thm
  SIMPLE_CHAR_FN_IM_MEAN_ZERO_BOUND : thm
  REALLIM_INV_SQRT_SUC : thm
  SIMPLE_CLT_IM_ERROR_VANISHES : thm
  SIMPLE_CLT_CHAR_FN_CONVERGENCE : thm
  REAL_MUL_SUB_DECOMP : thm
  REAL_POW_DIFF_BOUND : thm
  REALLIM_NULL_SQABS : thm
  REAL_SQ_DIFF_FACTOR : thm
  REAL_DIFF_SQ_BOUND : thm
  REAL_SQ_LE_ABS : thm
  REAL_POW_POW_SWAP : thm
  S_SQ_DECOMP_BOUND : thm
  SIMPLE_CHAR_FN_SUM_IID_IM_SQ_BOUND : thm
  SIMPLE_CLT_CHAR_FN_IM_CONVERGENCE : thm
  CLT_CHAR_FN_CONVERGENCE_FULL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions03 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions02 : CharacteristicFunctions02) :
    ExceptT String IO CharacteristicFunctions03 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD,
        REAL_RING, .. } := D
  let { ALWAYS_EVENTUALLY, ARITH, COMPLEX_DIV_1, COMPLEX_MUL_LID, COMPLEX_MUL_RID,
        COMPLEX_NORM_CX, COMPLEX_POW_1, CX_ADD, CX_DIV, CX_MUL, CX_NEG, CX_POW, CX_SIN,
        CX_SUB, EVENTUALLY_SEQUENTIALLY, FUN_EQ_THM, .. } := D.core1
  let { IMP_CONJ, IM_CX, LE_0, MULT_SYM, REALLIM_1_OVER_N_OFFSET, REALLIM_CONST, .. } := D.core2
  let { REALLIM_NULL_COMPARISON, REALLIM_NULL_LMUL, REALLIM_REAL_CONTINUOUS_FUNCTION,
        REALLIM_SEQUENTIALLY, REALLIM_TRANSFORM, REALLIM_TRANSFORM_EVENTUALLY,
        REAL_ABS_0, REAL_ABS_ABS, REAL_ABS_BOUNDS, REAL_ABS_DIV, REAL_ABS_MUL,
        REAL_ABS_NEG, REAL_ABS_NUM, REAL_ABS_POS, REAL_ABS_POW, REAL_ABS_REFL,
        REAL_ABS_SUB, REAL_ADD_RDISTRIB, REAL_ARCH_LT, REAL_CONTINUOUS_AT_SQRT,
        REAL_DIV_LMUL, REAL_EVENPOW_ABS, REAL_EXP_0, .. } := D.core3
  let { REAL_INV_0, REAL_LET_TRANS, REAL_LE_ADD2, REAL_LE_DIV, REAL_LE_LDIV_EQ,
        REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_POW_2, REAL_LE_REFL,
        REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_MUL,
        REAL_LT_POW_2, REAL_LT_SQUARE_ABS, REAL_LT_TRANS, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_NEG_0, REAL_OF_NUM_EQ,
        REAL_OF_NUM_LT, REAL_OF_NUM_SUC, REAL_POS, REAL_POW_1, REAL_POW_1_LE,
        REAL_POW_2, REAL_POW_DIV, REAL_POW_LT, REAL_POW_MONO_INV, REAL_POW_MUL,
        REAL_POW_ONE, REAL_POW_POW, REAL_SUB_REFL, REAL_SUB_RZERO,
        SIMPLE_EXPECTATION_ABS_LE, SIMPLE_EXPECTATION_CMUL, SIMPLE_EXPECTATION_MONO,
        SIMPLE_EXPECTATION_SUB, .. } := D.core4
  let { SIMPLE_RV_ABS, SIMPLE_RV_CMUL, SIMPLE_RV_SUB, SIMPLE_RV_SUM_NUMSEG, SQRT_0,
        SQRT_INV, SQRT_POS_LE, SQRT_POS_LT, SQRT_POW_2, SUM_CLAUSES_NUMSEG,
        SUM_SING_NUMSEG, TAYLOR_CSIN, VSUM_CLAUSES_LEFT, VSUM_CLAUSES_NUMSEG,
        complex_pow, real_div, real_pow, .. } := D.core5
  let { SIMPLE_CHAR_FN_ADD_INDEP_RE, SIMPLE_CHAR_FN_IM_BOUND, SIMPLE_CHAR_FN_RE_BOUND,
        SIMPLE_CHAR_FN_ZERO, SIMPLE_RV_REAL_COMPOSE, simple_char_fn_im, .. } := BCharacteristicFunctions01
  let { POW_DIFF_BOUND_UNIT, REALLIM_POW_EXP_NEG, SIMPLE_CHAR_FN_MODULUS_LE,
        SIMPLE_CHAR_FN_RE_APPROX, SIMPLE_CHAR_FN_SUM_IID_MODULUS, .. } := BCharacteristicFunctions02
  -- @@SCOPE END

  let REALLIM_POW_EXP_NEG_PERTURB ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> &1 - x <= &1")
    let r2 ← REAL_ARITH (← q r"x <= &2 ==> -- &1 <= &1 - x")
    let r3 ← REAL_ARITH (← q r"&0 <= x ==> &1 - x <= &1")
    let r4 ← REAL_ARITH (← q r"x <= &2 ==> -- &1 <= &1 - x")
    prove
      r"!c h. &0 < c /\ ((h:num->real) ---> &0) sequentially
           ==> ((\n. (&1 - (c + h n) / &(SUC n)) pow (SUC n)) ---> exp(--c))
               sequentially"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\n. (&1 - c / &(SUC n)) pow (SUC n)) ---> exp(--c)) sequentially") MP_TAC THENL [MATCH_MP_TAC REALLIM_POW_EXP_NEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &2"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N1:num") (ASSUME_TAC o BETA_RULE)) THEN SUBGOAL_THEN (← q r"?N2:num. !n. N2 <= n ==> abs((h:num->real) n - &0) < e / &2") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"((h:num->real) ---> &0) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &2"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"?N3:num. !n. N3 <= n ==> abs((h:num->real) n - &0) < c") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"((h:num->real) ---> &0) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"c:real"))) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?N4:num. &2 * c < &N4") STRIP_ASSUME_TAC THENL [REWRITE_TAC [(← GSYM REAL_ARCH_LT)], ALL_TAC] THEN UNDISCH_TAC (← q r"((h:num->real) ---> &0) sequentially") THEN DISCH_THEN (fun (_ : thm) => ALL_TAC) THEN EXISTS_TAC (← q r"N1 + N2 + N3 + N4:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs((h:num->real) n) < e / &2") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"abs((h:num->real) n - &0) < e / &2") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs((h:num->real) n) < c") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"abs((h:num->real) n - &0) < c") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&2 * c < &(SUC n)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"&N4") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &(SUC n)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs((&1 - (c + (h:num->real) n) / &(SUC n)) pow (SUC n) -
           (&1 - c / &(SUC n)) pow (SUC n)) < e / &2") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"abs((h:num->real) n)") THEN CONJ_TAC THENL [ALL_TAC, ASM_REWRITE_TAC []] THEN SUBGOAL_THEN (← q r"abs(&1 - (c + (h:num->real) n) / &(SUC n)) <= &1") ASSUME_TAC THENL [REWRITE_TAC [REAL_ABS_BOUNDS] THEN CONJ_TAC THENL [MATCH_MP_TAC r4 THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC r3 THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_POS] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(&1 - c / &(SUC n)) <= &1") ASSUME_TAC THENL [REWRITE_TAC [REAL_ABS_BOUNDS] THEN CONJ_TAC THENL [MATCH_MP_TAC r2 THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC [REAL_LT_IMP_LE, REAL_POS]], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(SUC n) * abs((&1 - (c + (h:num->real) n) / &(SUC n)) -
                 (&1 - c / &(SUC n)))") THEN CONJ_TAC THENL [MATCH_MP_TAC POW_DIFF_BOUND_UNIT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(&1 - (c + (h:num->real) n) / &(SUC n)) -
                   (&1 - c / &(SUC n)) = --(h n / &(SUC n))") SUBST1_TAC THENL [REWRITE_TAC [real_div, (← GSYM REAL_ADD_RDISTRIB)] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_NEG, REAL_ABS_DIV, REAL_ABS_NUM] THEN SUBGOAL_THEN (← q r"&(SUC n) * abs((h:num->real) n) / &(SUC n) = abs(h n)") SUBST1_TAC THENL [ASM_MESON_TAC [REAL_DIV_LMUL], REWRITE_TAC [REAL_LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs((&1 - c / &(SUC n)) pow (SUC n) - exp(--c)) < e / &2") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let SIMPLE_CHAR_FN_RE_POW_CONV_EXP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x:real = y ==> x <= y")
    let r2 ← ARITH_RULE (← q r"4 = 2 * 2")
    prove
      r"!p:A prob_space (X:A->real) t.
      simple_rv p X /\
      simple_expectation p X = &0 /\
      &0 < simple_expectation p (\x. X x pow 2)
      ==> ((\n. simple_char_fn_re p X (t / sqrt(&(SUC n))) pow (SUC n))
           ---> exp(--(t pow 2 * simple_expectation p (\x. X x pow 2) / &2)))
          sequentially"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"sigma_sq = simple_expectation (p:A prob_space)
      (\x. (X:A->real) x pow 2)") THEN ABBREV_TAC (← q r"m4 = simple_expectation (p:A prob_space)
      (\x. (X:A->real) x pow 4)") THEN ASM_CASES_TAC (← q r"t = &0") THENL [ASM_REWRITE_TAC [real_div, REAL_MUL_LZERO, REAL_INV_0, SIMPLE_CHAR_FN_ZERO, REAL_POW_ONE, REAL_POW_2, REAL_MUL_RZERO, REAL_NEG_0, REAL_EXP_0, REALLIM_CONST], ALL_TAC] THEN ABBREV_TAC (← q r"c = t pow 2 * sigma_sq / &2") THEN SUBGOAL_THEN (← q r"&0 < c") ASSUME_TAC THENL [EXPAND_TAC "c" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REWRITE_TAC [REAL_LT_POW_2], MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], ALL_TAC] THEN ABBREV_TAC (← q r"h = \n:num. &(SUC n) *
      (&1 - simple_char_fn_re (p:A prob_space) (X:A->real) (t / sqrt(&(SUC n)))) - c") THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n. (&1 - (c + (h:num->real) n) / &(SUC n)) pow (SUC n)") THEN CONJ_TAC THENL [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"n:num") THEN BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "h" THEN BETA_TAC THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ] THEN ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"~(&(SUC n) = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC REALLIM_POW_EXP_NEG_PERTURB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\n:num. t pow 4 * m4 / &6 * inv(&n + &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC (← q r"n:num") THEN BETA_TAC THEN EXPAND_TAC "h" THEN BETA_TAC THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &(SUC n)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(t / sqrt(&(SUC n))) pow 2 * sigma_sq / &2 = c / &(SUC n)") ASSUME_TAC THENL [EXPAND_TAC "c" THEN REWRITE_TAC [REAL_POW_DIV] THEN SIMP_TAC [SQRT_POW_2, REAL_POS] THEN UNDISCH_TAC (← q r"~(&(SUC n) = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"t / sqrt(&(SUC n))")] SIMPLE_CHAR_FN_RE_APPROX) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&(SUC n) * (&1 - simple_char_fn_re (p:A prob_space) (X:A->real)
         (t / sqrt(&(SUC n)))) - c =
        --(&(SUC n) * (simple_char_fn_re p X (t / sqrt(&(SUC n))) -
          (&1 - (t / sqrt(&(SUC n))) pow 2 * sigma_sq / &2)))") SUBST1_TAC THENL [UNDISCH_TAC (← q r"(t / sqrt (&(SUC n))) pow 2 * sigma_sq / &2 = c / &(SUC n)") THEN UNDISCH_TAC (← q r"~(&(SUC n) = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_NEG, REAL_ABS_MUL, REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(SUC n) * ((t / sqrt(&(SUC n))) pow 4 *
       simple_expectation (p:A prob_space) (\x. (X:A->real) x pow 4) / &6)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POS], EXPAND_TAC "m4" THEN ASM_REWRITE_TAC []], ALL_TAC] THEN EXPAND_TAC "m4" THEN REWRITE_TAC [REAL_POW_DIV] THEN ONCE_REWRITE_TAC [r2] THEN REWRITE_TAC [(← GSYM REAL_POW_POW)] THEN SIMP_TAC [SQRT_POW_2, REAL_POS] THEN MATCH_MP_TAC r1 THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN UNDISCH_TAC (← q r"~(&(SUC n) = &0)") THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN CONV_TAC REAL_FIELD, MATCH_MP_TAC REALLIM_NULL_LMUL THEN MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC [REALLIM_1_OVER_N_OFFSET]])

  let REAL_MUL_SUB_REARRANGE ← prove
    r"!R S r s P:real. R * r - S * s - r * P = r * (R - P) - S * s"
    (CONV_TAC REAL_RING)

  let SIMPLE_CHAR_FN_SUM_IID_TRIANGLE ← prove
    r"!R S r s:real n.
     abs r <= &1 /\ abs S <= &1 /\
     abs(R - r pow (SUC n)) <= &(SUC n) * abs s
     ==> abs(R * r - S * s - r * r pow (SUC n))
         <= &(SUC(SUC n)) * abs s"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_MUL_SUB_REARRANGE] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(r * (R - r pow (SUC n))) + abs(S * s)") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * (&(SUC n) * abs s) + &1 * abs s") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC [REAL_ABS_POS, REAL_LE_REFL], REWRITE_TAC [REAL_MUL_LID] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC])

  let SIMPLE_CHAR_FN_SUM_IID_RE_BOUND ← prove
    r"!p:A prob_space (X:num->A->real) n t.
     (!i. i <= n ==> simple_rv p (X i)) /\
     (!i. i <= n ==>
        simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
        simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
     (!k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
     ==> abs(simple_char_fn_re p (\x. sum(0..n) (\i. X i x)) t -
             simple_char_fn_re p (X 0) t pow (SUC n))
         <= &(SUC n) * abs(simple_char_fn_im p (X 0) t)"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(0..0) (\i. (X:num->A->real) i x)) = X 0") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM, SUM_SING_NUMSEG] THEN GEN_TAC THEN BETA_TAC THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [real_pow, REAL_MUL_RID, REAL_SUB_REFL, REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_POS, REAL_ABS_POS], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(0..SUC n) (\i. (X:num->A->real) i x)) =
                 (\x. sum(0..n) (\i. X i x) + X (SUC n) x)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:A") THEN BETA_TAC THEN SIMP_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN BETA_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
     (\x:A. sum(0..n) (\i. (X:num->A->real) i x))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG THEN GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) ((X:num->A->real) (SUC n))") ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"indep_rv (p:A prob_space)
     (\x:A. sum(0..n) (\i. (X:num->A->real) i x)) (X (SUC n))") ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sum(0..n) (\i. (X:num->A->real) i x)"), (← q r"(X:num->A->real) (SUC n)"), (← q r"t:real")] SIMPLE_CHAR_FN_ADD_INDEP_RE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"simple_char_fn_re (p:A prob_space) ((X:num->A->real) (SUC n)) t =
      simple_char_fn_re p (X 0) t /\
      simple_char_fn_im p (X (SUC n)) t = simple_char_fn_im p (X 0) t") STRIP_ASSUME_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN ONCE_REWRITE_TAC [real_pow] THEN MATCH_MP_TAC SIMPLE_CHAR_FN_SUM_IID_TRIANGLE THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_CHAR_FN_RE_BOUND THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_CHAR_FN_IM_BOUND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC])

  let SIN_APPROX_BOUND ← prove
    r"!x:real. abs(sin(x) - x) <= abs(x) pow 3 / &2"
    (GEN_TAC THEN MP_TAC (← ISPECL [(← q r"0"), (← q r"Cx x")] TAYLOR_CSIN) THEN REWRITE_TAC [VSUM_CLAUSES_NUMSEG, LE_0, VSUM_CLAUSES_LEFT] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [(← GSYM CX_SIN), complex_pow, COMPLEX_POW_1, COMPLEX_MUL_RID, COMPLEX_MUL_LID, COMPLEX_DIV_1] THEN REWRITE_TAC [(← GSYM CX_MUL), (← GSYM CX_NEG), (← GSYM CX_POW), (← GSYM CX_ADD), (← GSYM CX_SUB), (← GSYM CX_DIV), COMPLEX_NORM_CX] THEN REWRITE_TAC [IM_CX, REAL_ABS_0, REAL_EXP_0, REAL_MUL_LID] THEN SIMP_TAC [REAL_EVENPOW_ABS, ARITH] THEN REAL_ARITH_TAC)

  let SIMPLE_CHAR_FN_IM_MEAN_ZERO_BOUND ← prove
    r"!p:A prob_space (X:A->real) t.
     simple_rv p X /\ simple_expectation p X = &0
     ==> abs(simple_char_fn_im p X t)
         <= abs(t) pow 3 * simple_expectation p (\x. abs(X x) pow 3) / &2"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_im] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. sin(t * (X:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. sin(t * (X:A->real) x)) =
     simple_expectation p (\x. sin(t * X x) - t * X x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. sin(t * (X:A->real) x) - t * X x) =
      simple_expectation p (\x. sin(t * X x)) -
      simple_expectation p (\x. t * X x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_SIMP_TAC [SIMPLE_RV_CMUL], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"t:real")] SIMPLE_EXPECTATION_CMUL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_SUB_RZERO], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x:A. abs(sin(t * (X:A->real) x) - t * X x))") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_ABS_LE THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN ASM_SIMP_TAC [SIMPLE_RV_CMUL], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x:A. abs(t * (X:A->real) x) pow 3 / &2)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN ASM_SIMP_TAC [SIMPLE_RV_CMUL], ALL_TAC] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. abs(t * y) pow 3 / &2")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (X:A->real) a") SIN_APPROX_BOUND) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. abs(t * (X:A->real) x) pow 3 / &2) =
     (\x. (abs(t) pow 3 / &2) * abs(X x) pow 3)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_ABS_MUL, REAL_POW_MUL] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. abs((X:A->real) x) pow 3"), (← q r"abs(t) pow 3 / &2")] SIMPLE_EXPECTATION_CMUL) THEN BETA_TAC THEN ANTS_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. abs(y) pow 3")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC)

  let REALLIM_INV_SQRT_SUC ← prove
    r"((\n. inv(sqrt(&(SUC n)))) ---> &0) sequentially"
    (SUBGOAL_THEN (← q r"((\n. sqrt(inv(&(SUC n)))) ---> sqrt(&0)) sequentially") MP_TAC THENL [MATCH_MP_TAC REALLIM_REAL_CONTINUOUS_FUNCTION THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_AT_SQRT], ALL_TAC] THEN MP_TAC (← SPEC (← q r"&1") REALLIM_1_OVER_N_OFFSET) THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] REALLIM_TRANSFORM_EVENTUALLY) THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC, REWRITE_TAC [SQRT_0, SQRT_INV]])

  let SIMPLE_CLT_IM_ERROR_VANISHES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"&0 < s /\ &0 < n ==> n * (t / (n * s) * m / &2) = t * m / &2 * inv s")
    let r2 ← REAL_ARITH (← q r"x = y ==> x <= y")
    let r3 ← ARITH_RULE (← q r"3 = SUC(SUC(SUC 0))")
    prove
      r"!p:A prob_space (X:A->real) t.
      simple_rv p X /\ simple_expectation p X = &0
      ==> ((\n. &(SUC n) * abs(simple_char_fn_im p X (t / sqrt(&(SUC n)))))
           ---> &0) sequentially"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"m3 = simple_expectation (p:A prob_space)
      (\x. abs((X:A->real) x) pow 3)") THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\n. abs(t) pow 3 * m3 / &2 * inv(sqrt(&(SUC n)))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"t / sqrt(&(SUC n))")] SIMPLE_CHAR_FN_IM_MEAN_ZERO_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_ABS] THEN SUBGOAL_THEN (← q r"abs(&(SUC n)) = &(SUC n)") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_NUM], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(SUC n) * (abs(t / sqrt(&(SUC n))) pow 3 * m3 / &2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_POS] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_ABS_DIV, REAL_POW_DIV] THEN SUBGOAL_THEN (← q r"abs(sqrt(&(SUC n))) = sqrt(&(SUC n))") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC SQRT_POS_LE THEN REWRITE_TAC [REAL_POS], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < sqrt(&(SUC n))") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt(&(SUC n)) * sqrt(&(SUC n)) = &(SUC n)") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"&(SUC n)") SQRT_POW_2) THEN REWRITE_TAC [REAL_POS, REAL_POW_2] THEN DISCH_THEN (fun th => REWRITE_TAC [th]), ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt(&(SUC n)) pow 3 = &(SUC n) * sqrt(&(SUC n))") SUBST1_TAC THENL [REWRITE_TAC [r3, real_pow, REAL_POW_1, REAL_MUL_RID] THEN ASM_REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, REWRITE_TAC [real_div, (← GSYM REAL_MUL_ASSOC)] THEN MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_LMUL) THEN MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_LMUL) THEN MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_LMUL) THEN REWRITE_TAC [REALLIM_INV_SQRT_SUC]])

  let SIMPLE_CLT_CHAR_FN_CONVERGENCE ← prove
    r"!p:A prob_space (X:num->A->real) t.
    (!n. simple_rv p (X n)) /\
    simple_expectation p (X 0) = &0 /\
    &0 < simple_expectation p (\x. X 0 x pow 2) /\
    (!i t. simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
           simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
    (!n k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
    ==> ((\n. simple_char_fn_re p (\x. sum(0..n) (\i. X i x))
                            (t / sqrt(&(SUC n))))
         ---> exp(--(t pow 2 * simple_expectation p (\x. X 0 x pow 2) / &2)))
        sequentially"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_TRANSFORM) THEN EXISTS_TAC (← q r"\n. simple_char_fn_re (p:A prob_space) (X 0) (t / sqrt(&(SUC n))) pow (SUC n)") THEN CONJ_TAC THENL [MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_COMPARISON) THEN EXISTS_TAC (← q r"\n. &(SUC n) * abs(simple_char_fn_im (p:A prob_space) (X 0)
                           (t / sqrt(&(SUC n))))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN ONCE_REWRITE_TAC [REAL_ABS_SUB] THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"n:num"), (← q r"t / sqrt(&(SUC n))")] SIMPLE_CHAR_FN_SUM_IID_RE_BOUND) THEN ASM_MESON_TAC [], MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) 0"), (← q r"t:real")] SIMPLE_CLT_IM_ERROR_VANISHES) THEN ASM_REWRITE_TAC []], MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) 0"), (← q r"t:real")] SIMPLE_CHAR_FN_RE_POW_CONV_EXP) THEN ASM_REWRITE_TAC []])

  let REAL_MUL_SUB_DECOMP ← prove
    r"!a b P Q:real. (a + b) * P - a * Q = b * P + a * (P - Q)"
    (CONV_TAC REAL_RING)

  let REAL_POW_DIFF_BOUND ← prove
    r"!n a b. &0 <= a /\ &0 <= b /\ a + b <= &1
           ==> (a + b) pow n - a pow n <= &n * b"
    (INDUCT_TAC THENL [REWRITE_TAC [real_pow, REAL_SUB_REFL] THEN REAL_ARITH_TAC, REPEAT STRIP_TAC THEN REWRITE_TAC [real_pow, (← GSYM REAL_OF_NUM_SUC)] THEN ONCE_REWRITE_TAC [REAL_MUL_SUB_DECOMP] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"b * &1 + &1 * (&n * b)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"a * (&n * b)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_POS]]]], REAL_ARITH_TAC]])

  let REALLIM_NULL_SQABS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < e ==> abs e = e")
    prove
      r"!(f:num->real). ((\n. f(n) pow 2) ---> &0) sequentially
                  ==> (f ---> &0) sequentially"
      (GEN_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY, REAL_SUB_RZERO] THEN DISCH_TAC THEN X_GEN_TAC (← q r"eps:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?N:num. !n. N <= n ==> abs((f:num->real) n pow 2) < eps pow 2") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") ASSUME_TAC) THEN EXISTS_TAC (← q r"N:num") THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(f:num->real) n pow 2 < eps pow 2") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"(f:num->real) n") REAL_LE_POW_2) THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [REAL_LT_SQUARE_ABS, r1])

  let REAL_SQ_DIFF_FACTOR ← prove
    r"!x y:real. x pow 2 - y pow 2 = (x - y) * (x + y)"
    (CONV_TAC REAL_RING)

  let REAL_DIFF_SQ_BOUND ← prove
    r"!x y d. abs(x - y) <= d /\ abs(x) <= &1 /\ abs(y) <= &1
            ==> abs(x pow 2 - y pow 2) <= &2 * d"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [REAL_SQ_DIFF_FACTOR, REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"d * &2") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC])

  let REAL_SQ_LE_ABS ← prove
    r"!x. abs x <= &1 ==> x pow 2 <= abs x"
    (GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs x pow 2") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_POW] THEN REAL_ARITH_TAC, GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_POW_1)] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC [REAL_ABS_POS] THEN ARITH_TAC])

  let REAL_POW_POW_SWAP ← prove
    r"!x:real m p. (x pow m) pow p = (x pow p) pow m"
    (REWRITE_TAC [REAL_POW_POW, MULT_SYM])

  let S_SQ_DECOMP_BOUND ← prove
    r"!R S' r s n.
    R pow 2 + S' pow 2 = (r pow 2 + s pow 2) pow SUC n /\
    (r pow 2 + s pow 2) pow SUC n - (r pow 2) pow SUC n
      <= &(SUC n) * abs s /\
    abs((r pow SUC n) pow 2 - R pow 2) <= &2 * &(SUC n) * abs s
    ==> S' pow 2 <= &3 * &(SUC n) * abs s"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"((r pow 2 + s pow 2) pow SUC n - (r pow 2) pow SUC n) +
              abs((r pow SUC n) pow 2 - R pow 2)") THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"r:real"), (← q r"SUC n"), (← q r"2")] REAL_POW_POW_SWAP) THEN ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC])

  let SIMPLE_CHAR_FN_SUM_IID_IM_SQ_BOUND ← prove
    r"!p:A prob_space (X:num->A->real) n t.
     (!i. i <= n ==> simple_rv p (X i)) /\
     (!i. i <= n ==>
        simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
        simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
     (!k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
     ==> simple_char_fn_im p (\x. sum(0..n) (\i. X i x)) t pow 2
         <= &3 * (&(SUC n) * abs(simple_char_fn_im p (X 0) t))"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"r = simple_char_fn_re (p:A prob_space) ((X:num->A->real) 0) t") THEN ABBREV_TAC (← q r"s = simple_char_fn_im (p:A prob_space) ((X:num->A->real) 0) t") THEN ABBREV_TAC (← q r"R = simple_char_fn_re (p:A prob_space)
    (\x:A. sum(0..n) (\i. (X:num->A->real) i x)) t") THEN ABBREV_TAC (← q r"S' = simple_char_fn_im (p:A prob_space)
    (\x:A. sum(0..n) (\i. (X:num->A->real) i x)) t") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"n:num"), (← q r"t:real")] SIMPLE_CHAR_FN_SUM_IID_MODULUS) THEN ANTS_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"n:num"), (← q r"t:real")] SIMPLE_CHAR_FN_SUM_IID_RE_BOUND) THEN ANTS_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) 0"), (← q r"t:real")] SIMPLE_CHAR_FN_MODULUS_LE) THEN ANTS_TAC THENL [ASM_MESON_TAC [LE_0], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) 0"), (← q r"t:real")] SIMPLE_CHAR_FN_IM_BOUND) THEN ANTS_TAC THENL [ASM_MESON_TAC [LE_0], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) 0"), (← q r"t:real")] SIMPLE_CHAR_FN_RE_BOUND) THEN ANTS_TAC THENL [ASM_MESON_TAC [LE_0], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs(r pow (SUC n)) <= &1") ASSUME_TAC THENL [REWRITE_TAC [REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC [REAL_ABS_POS], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(\x:A. sum(0..n) (\i. (X:num->A->real) i x))"), (← q r"t:real")] SIMPLE_CHAR_FN_RE_BOUND) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG THEN ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(r pow 2 + s pow 2) pow (SUC n) - (r pow 2) pow (SUC n)
                <= &(SUC n) * s pow 2") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_DIFF_BOUND THEN ASM_REWRITE_TAC [REAL_LE_POW_2], ALL_TAC] THEN SUBGOAL_THEN (← q r"s pow 2 <= abs s") ASSUME_TAC THENL [MATCH_MP_TAC REAL_SQ_LE_ABS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(r pow 2 + s pow 2) pow (SUC n) - (r pow 2) pow (SUC n)
                <= &(SUC n) * abs s") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(SUC n) * s pow 2") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [REAL_POS], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs((r pow (SUC n)) pow 2 - R pow 2)
                <= &2 * (&(SUC n) * abs s)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_DIFF_SQ_BOUND THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC S_SQ_DECOMP_BOUND THEN MAP_EVERY EXISTS_TAC [(← q r"R:real"), (← q r"r:real")] THEN ASM_REWRITE_TAC [])

  let SIMPLE_CLT_CHAR_FN_IM_CONVERGENCE ← prove
    r"!p:A prob_space (X:num->A->real) t.
    (!n. simple_rv p (X n)) /\
    simple_expectation p (X 0) = &0 /\
    &0 < simple_expectation p (\x. X 0 x pow 2) /\
    (!i t. simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
           simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
    (!n k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
    ==> ((\n. simple_char_fn_im p (\x. sum(0..n) (\i. X i x))
                            (t / sqrt(&(SUC n))))
         ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NULL_SQABS THEN BETA_TAC THEN MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_COMPARISON) THEN EXISTS_TAC (← q r"\n. &3 *
    (&(SUC n) * abs(simple_char_fn_im (p:A prob_space) ((X:num->A->real) 0)
      (t / sqrt(&(SUC n)))))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"!y:real. abs(y pow 2) = y pow 2") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN MP_TAC (← SPEC (← q r"y:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"n:num"), (← q r"t / sqrt(&(SUC n))")] SIMPLE_CHAR_FN_SUM_IID_IM_SQ_BOUND) THEN ASM_MESON_TAC [], MATCH_MP_TAC (← INST_TYPE [((← qty r"num"), (← qty r"A"))] REALLIM_NULL_LMUL) THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) 0"), (← q r"t:real")] SIMPLE_CLT_IM_ERROR_VANISHES) THEN ASM_MESON_TAC []])

  let CLT_CHAR_FN_CONVERGENCE_FULL ← prove
    r"!p:A prob_space (X:num->A->real) t.
    (!n. simple_rv p (X n)) /\
    simple_expectation p (X 0) = &0 /\
    &0 < simple_expectation p (\x. X 0 x pow 2) /\
    (!i t. simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
           simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
    (!n k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
    ==> ((\n. simple_char_fn_re p (\x. sum(0..n) (\i. X i x))
                            (t / sqrt(&(SUC n))))
         ---> exp(--(t pow 2 * simple_expectation p (\x. X 0 x pow 2) / &2)))
        sequentially /\
        ((\n. simple_char_fn_im p (\x. sum(0..n) (\i. X i x))
                            (t / sqrt(&(SUC n))))
         ---> &0) sequentially"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_CLT_CHAR_FN_CONVERGENCE, MATCH_MP_TAC SIMPLE_CLT_CHAR_FN_IM_CONVERGENCE] THEN ASM_MESON_TAC [])

  -- @@RETURN BEGIN
  return { REALLIM_POW_EXP_NEG_PERTURB, SIMPLE_CHAR_FN_RE_POW_CONV_EXP,
           REAL_MUL_SUB_REARRANGE, SIMPLE_CHAR_FN_SUM_IID_TRIANGLE,
           SIMPLE_CHAR_FN_SUM_IID_RE_BOUND, SIN_APPROX_BOUND,
           SIMPLE_CHAR_FN_IM_MEAN_ZERO_BOUND, REALLIM_INV_SQRT_SUC,
           SIMPLE_CLT_IM_ERROR_VANISHES, SIMPLE_CLT_CHAR_FN_CONVERGENCE,
           REAL_MUL_SUB_DECOMP, REAL_POW_DIFF_BOUND, REALLIM_NULL_SQABS,
           REAL_SQ_DIFF_FACTOR, REAL_DIFF_SQ_BOUND, REAL_SQ_LE_ABS, REAL_POW_POW_SWAP,
           S_SQ_DECOMP_BOUND, SIMPLE_CHAR_FN_SUM_IID_IM_SQ_BOUND,
           SIMPLE_CLT_CHAR_FN_IM_CONVERGENCE, CLT_CHAR_FN_CONVERGENCE_FULL }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 2067 to 2789             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions04 where
  -- @@FIELDS
  CLT_STANDARDIZED : thm
  SIMPLE_VARIANCE_MEAN_ZERO : thm
  CLT_VARIANCE_FORM : thm
  simple_mgf : thm
  SIMPLE_RV_EXP : thm
  SIMPLE_MGF_NONNEG : thm
  CHERNOFF_BOUND : thm
  CONVEX_BOUND_EXP : thm
  FOUR_AB_LE_APB_SQ : thm
  AM_GM_FRAC_BOUND : thm
  HOEFFDING_DENOM_POS : thm
  HOEFFDING_SECOND_DERIV_BOUND : thm
  HOEFFDING_L_HAS_DERIV : thm
  HOEFFDING_LPRIME_HAS_DERIV : thm
  HOEFFDING_L_AT_ZERO : thm
  HOEFFDING_LPRIME_AT_ZERO : thm
  HOEFFDING_SECOND_DERIV_ABS_BOUND : thm
  HOEFFDING_L_TAYLOR_BOUND : thm
  HOEFFDING_EXP_L_EQ : thm
  HOEFFDING_ANALYTIC_LEMMA : thm
  SIMPLE_MGF_CONVEX_BOUND : thm
  HOEFFDING_LEMMA : thm
  HOEFFDING_SINGLE : thm
  SIMPLE_MGF_ADD_INDEP : thm
  HOEFFDING_MGF_SUM_BOUND : thm
  HOEFFDING_SUM : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions04 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions03 : CharacteristicFunctions03) :
    ExceptT String IO CharacteristicFunctions04 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_DIFF_TAC, REAL_FIELD,
        REAL_RING, new_definition, .. } := D
  let { ETA_AX, EXP_LOG, EXTENSION, FACT, FUN_EQ_THM, .. } := D.core1
  let { IN_ELIM_THM, IN_UNIV, IS_REALINTERVAL_UNIV, LE_0, LE_REFL, LOG_1,
        MARKOV_INEQUALITY_SIMPLE, .. } := D.core2
  let { REAL_ABS_ABS, REAL_ABS_LE, REAL_ABS_POW, REAL_ABS_REFL, REAL_ADD_LDISTRIB,
        REAL_ADD_LID, REAL_ADD_RDISTRIB, REAL_ADD_RID, REAL_CONVEX_ON_EXP, REAL_DIV_1,
        REAL_EQ_IMP_LE, REAL_EXP_0, REAL_EXP_ADD, REAL_EXP_MONO_LE, REAL_EXP_NEG,
        REAL_EXP_POS_LT, .. } := D.core3
  let { REAL_INV_MUL, REAL_LE_DIV, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_LMUL_EQ,
        REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_POW_2, REAL_LE_RDIV_EQ, REAL_LE_REFL,
        REAL_LE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_MUL, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_MUL_SYM,
        REAL_NEG_0, REAL_POW_1, REAL_POW_2, REAL_POW_DIV, REAL_POW_LT, REAL_POW_MUL,
        REAL_SUB_LDISTRIB, REAL_SUB_RDISTRIB, REAL_SUB_RZERO, REAL_TAYLOR,
        SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CMUL, SIMPLE_EXPECTATION_CONST,
        SIMPLE_EXPECTATION_MONO, SIMPLE_EXPECTATION_POS, .. } := D.core4
  let { SIMPLE_RV_ADD, SIMPLE_RV_CMUL, SIMPLE_RV_CONST, SIMPLE_RV_SUM_NUMSEG,
        SIMPLE_VARIANCE_ALT, SQRT_POS_LT, SQRT_POW_2, SUM_CLAUSES_LEFT,
        SUM_CLAUSES_NUMSEG, SUM_SING_NUMSEG, SUM_TRIV_NUMSEG, WITHINREAL_UNIV,
        real_convex_on, real_div, real_ge, real_pow, .. } := D.core5
  let { SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP, SIMPLE_RV_REAL_COMPOSE, .. } := BCharacteristicFunctions01
  let { CLT_CHAR_FN_CONVERGENCE_FULL, .. } := BCharacteristicFunctions03
  -- @@SCOPE END

  let CLT_STANDARDIZED ← prove
    r"!p:A prob_space (X:num->A->real) t.
    (!n. simple_rv p (X n)) /\
    simple_expectation p (X 0) = &0 /\
    &0 < simple_expectation p (\x. X 0 x pow 2) /\
    (!i t. simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
           simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
    (!n k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
    ==> ((\n. simple_char_fn_re p (\x. sum(0..n) (\i. X i x))
              (t / (sqrt(simple_expectation p (\x. X 0 x pow 2)) *
                    sqrt(&(SUC n)))))
         ---> exp(--(t pow 2 / &2)))
        sequentially /\
        ((\n. simple_char_fn_im p (\x. sum(0..n) (\i. X i x))
              (t / (sqrt(simple_expectation p (\x. X 0 x pow 2)) *
                    sqrt(&(SUC n)))))
         ---> &0) sequentially"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"sigma_sq = simple_expectation (p:A prob_space)
       (\x. (X:num->A->real) 0 x pow 2)") THEN SUBGOAL_THEN (← q r"&0 < sigma_sq") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < sqrt sigma_sq") ASSUME_TAC THENL [ASM_MESON_TAC [SQRT_POS_LT], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(sqrt sigma_sq = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. t / (sqrt sigma_sq * sqrt(&(SUC m))) =
                    (t / sqrt sigma_sq) / sqrt(&(SUC m))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [real_div, REAL_INV_MUL] THEN REWRITE_TAC [REAL_MUL_ASSOC], ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--(t pow 2 / &2)) =
     exp(--((t / sqrt sigma_sq) pow 2 * sigma_sq / &2))") SUBST1_TAC THENL [AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_POW_DIV] THEN SUBGOAL_THEN (← q r"sqrt sigma_sq pow 2 = sigma_sq") SUBST1_TAC THENL [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"&0 < sigma_sq") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN EXPAND_TAC "sigma_sq" THEN MATCH_MP_TAC CLT_CHAR_FN_CONVERGENCE_FULL THEN ASM_MESON_TAC [])

  let SIMPLE_VARIANCE_MEAN_ZERO ← prove
    r"!p:A prob_space (X:A->real).
     simple_rv p X /\ simple_expectation p X = &0
     ==> simple_variance p X = simple_expectation p (\x. X x pow 2)"
    (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [SIMPLE_VARIANCE_ALT] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let CLT_VARIANCE_FORM ← prove
    r"!p:A prob_space (X:num->A->real) t.
    (!n. simple_rv p (X n)) /\
    simple_expectation p (X 0) = &0 /\
    &0 < simple_variance p (X 0) /\
    (!i t. simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
           simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
    (!n k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
    ==> ((\n. simple_char_fn_re p (\x. sum(0..n) (\i. X i x))
              (t / (sqrt(simple_variance p (X 0)) * sqrt(&(SUC n)))))
         ---> exp(--(t pow 2 / &2)))
        sequentially /\
        ((\n. simple_char_fn_im p (\x. sum(0..n) (\i. X i x))
              (t / (sqrt(simple_variance p (X 0)) * sqrt(&(SUC n)))))
         ---> &0) sequentially"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_variance (p:A prob_space) ((X:num->A->real) 0) =
                simple_expectation p (\x. X 0 x pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_VARIANCE_MEAN_ZERO THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < simple_expectation (p:A prob_space)
    (\x. (X:num->A->real) 0 x pow 2)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC CLT_STANDARDIZED THEN ASM_MESON_TAC [])

  let simple_mgf ← new_definition
    r"simple_mgf (p:A prob_space) (X:A->real) (s:real) =
   simple_expectation p (\x. exp(s * X x))"

  let SIMPLE_RV_EXP ← prove
    r"!p:A prob_space (X:A->real) s.
     simple_rv p X ==> simple_rv p (\x. exp(s * X x))"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. exp(s * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC)

  let SIMPLE_MGF_NONNEG ← prove
    r"!p:A prob_space (X:A->real) s.
     simple_rv p X ==> &0 <= simple_mgf p X s"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_mgf] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_POS THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_EXP THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT]])

  let CHERNOFF_BOUND ← prove
    r"!p:A prob_space (X:A->real) s t.
     simple_rv p X /\ &0 < s
     ==> prob p {x | x IN prob_carrier p /\ X x >= t} <=
         exp(--(s * t)) * simple_mgf p X s"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_mgf] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x >= t} =
                {x | x IN prob_carrier p /\ exp(s * X x) >= exp(s * t)}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_ge, REAL_EXP_MONO_LE] THEN ASM_SIMP_TAC [REAL_LE_LMUL_EQ], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. exp(s * (X:A->real) x)"), (← q r"exp(s * t)")] MARKOV_INEQUALITY_SIMPLE) THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. exp(s * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], REWRITE_TAC [REAL_EXP_POS_LT]]], ALL_TAC] THEN BETA_TAC THEN REWRITE_TAC [real_div] THEN SUBGOAL_THEN (← q r"inv(exp(s * t)) = exp(--(s * t))") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_EXP_NEG)], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_SYM])

  let CONVEX_BOUND_EXP ← prove
    r"!s a b x:real. a < b /\ a <= x /\ x <= b
     ==> exp(s * x) <= (b - x) / (b - a) * exp(s * a) +
                        (x - a) / (b - a) * exp(s * b)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"s * x:real = (b - x) / (b - a) * (s * a) + (x - a) / (b - a) * (s * b)") (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL [UNDISCH_TAC (← q r"~(b - a = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MP_TAC (← ISPEC (← q r"(:real)") REAL_CONVEX_ON_EXP) THEN REWRITE_TAC [real_convex_on, IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC, UNDISCH_TAC (← q r"~(b - a = &0)") THEN CONV_TAC REAL_FIELD])

  let FOUR_AB_LE_APB_SQ ← prove
    r"!A B:real. &4 * A * B <= (A + B) pow 2"
    (REPEAT GEN_TAC THEN MP_TAC (← SPEC (← q r"A - B:real") REAL_LE_POW_2) THEN REWRITE_TAC [REAL_POW_2] THEN REWRITE_TAC [REAL_SUB_LDISTRIB, REAL_SUB_RDISTRIB] THEN REWRITE_TAC [REAL_ADD_LDISTRIB, REAL_ADD_RDISTRIB] THEN REAL_ARITH_TAC)

  let AM_GM_FRAC_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < &4")
    prove
      r"!A B:real. &0 <= A /\ &0 <= B /\ &0 < A + B
     ==> (A * B) / (A + B) pow 2 <= &1 / &4"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < (A + B:real) pow 2") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"((A + B:real) pow 2) / &4") THEN CONJ_TAC THENL [SIMP_TAC [REAL_LE_RDIV_EQ, r1] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN REWRITE_TAC [FOUR_AB_LE_APB_SQ], REWRITE_TAC [real_div, REAL_MUL_LID] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN REWRITE_TAC [REAL_LE_REFL]])

  let HOEFFDING_DENOM_POS ← prove
    r"!p t:real. &0 <= p /\ p <= &1 ==> &0 < &1 - p + p * exp t"
    (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"p = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_ADD_RID, REAL_SUB_RZERO] THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"&0 < p * exp t") MP_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_POS_LT]], ASM_REAL_ARITH_TAC]])

  let HOEFFDING_SECOND_DERIV_BOUND ← prove
    r"!p t:real. &0 <= p /\ p <= &1
   ==> (p * (&1 - p) * exp t) / (&1 - p + p * exp t) pow 2 <= &1 / &4"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(p * (&1 - p) * exp t) / (&1 - p + p * exp t:real) pow 2 =
     ((&1 - p) * (p * exp t)) / (&1 - p + p * exp t) pow 2") SUBST1_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_ACCEPT_TAC REAL_MUL_SYM, ALL_TAC] THEN MATCH_MP_TAC AM_GM_FRAC_BOUND THEN REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT]], MATCH_MP_TAC HOEFFDING_DENOM_POS THEN ASM_REWRITE_TAC []])

  let HOEFFDING_L_HAS_DERIV ← prove
    r"!p t:real. &0 <= p /\ p <= &1 ==>
    ((\t. --p * t + log(&1 - p + p * exp t))
     has_real_derivative
     (--p + (p * exp t) / (&1 - p + p * exp t)))
    (atreal t)"
    (REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC HOEFFDING_DENOM_POS THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RID, REAL_MUL_LID, REAL_ADD_LID, (← GSYM real_div)]])

  let HOEFFDING_LPRIME_HAS_DERIV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < x ==> ~(x = &0)")
    prove
      r"!p t:real. &0 <= p /\ p <= &1 ==>
      ((\t. --p + (p * exp t) / (&1 - p + p * exp t))
       has_real_derivative
       ((p * (&1 - p) * exp t) / (&1 - p + p * exp t) pow 2))
      (atreal t)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(&1 - p + p * exp t = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN MATCH_MP_TAC HOEFFDING_DENOM_POS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REAL_DIFF_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_LID, REAL_ADD_LID] THEN UNDISCH_TAC (← q r"~(&1 - p + p * exp t = &0)") THEN CONV_TAC REAL_FIELD)

  let HOEFFDING_L_AT_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 - p + p = &1")
    prove
      r"!p:real. --p * &0 + log(&1 - p + p * exp(&0)) = &0"
      (GEN_TAC THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_NEG_0, REAL_ADD_LID] THEN REWRITE_TAC [REAL_EXP_0, REAL_MUL_RID] THEN REWRITE_TAC [r1, LOG_1])

  let HOEFFDING_LPRIME_AT_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 - p + p = &1")
    prove
      r"!p:real. --p + (p * exp(&0)) / (&1 - p + p * exp(&0)) = &0"
      (GEN_TAC THEN REWRITE_TAC [REAL_EXP_0, REAL_MUL_RID] THEN REWRITE_TAC [r1] THEN REWRITE_TAC [REAL_DIV_1] THEN REAL_ARITH_TAC)

  let HOEFFDING_SECOND_DERIV_ABS_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= y ==> abs x <= y")
    prove
      r"!p t:real. &0 <= p /\ p <= &1
     ==> abs((p * (&1 - p) * exp t) / (&1 - p + p * exp t) pow 2) <= &1 / &4"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT]]], REWRITE_TAC [REAL_LE_POW_2]], MATCH_MP_TAC HOEFFDING_SECOND_DERIV_BOUND THEN ASM_REWRITE_TAC []])

  let HOEFFDING_L_TAYLOR_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"1 < 2")
    let r2 ← ARITH_RULE (← q r"2 * 1 = 2")
    let r3 ← ARITH_RULE (← q r"1 * 1 = 1")
    let r4 ← ARITH_RULE (← q r"SUC 1 = 2")
    let r5 ← ARITH_RULE (← q r"SUC 0 = 1")
    let r6 ← ARITH_RULE (← q r"~(2 = 1)")
    let r7 ← ARITH_RULE (← q r"~(2 = 0)")
    let r8 ← ARITH_RULE (← q r"1 = 1 <=> T")
    let r9 ← ARITH_RULE (← q r"~(1 = 0)")
    let r10 ← ARITH_RULE (← q r"0 = 0 <=> T")
    let r11 ← ARITH_RULE (← q r"~(3 <= 2)")
    let r12 ← ARITH_RULE (← q r"1 + 1 = 2")
    let r13 ← ARITH_RULE (← q r"1 <= 1")
    let r14 ← ARITH_RULE (← q r"0 + 1 = 1")
    let r15 ← ARITH_RULE (← q r"1 + 1 = 2")
    let r16 ← ARITH_RULE (← q r"~(2 = 1)")
    let r17 ← ARITH_RULE (← q r"~(2 = 0)")
    let r18 ← ARITH_RULE (← q r"1 + 1 = 2")
    let r19 ← ARITH_RULE (← q r"~(2 = 1)")
    let r20 ← ARITH_RULE (← q r"~(2 = 0)")
    let r21 ← ARITH_RULE (← q r"1 + 1 = 2")
    let r22 ← ARITH_RULE (← q r"0 + 1 = 1")
    let r23 ← ARITH_RULE (← q r"1 = 1 <=> T")
    let r24 ← ARITH_RULE (← q r"1 = 0 <=> F")
    let r25 ← ARITH_RULE (← q r"0 = 0 <=> T")
    prove
      r"!p t:real. &0 <= p /\ p <= &1
     ==> --p * t + log(&1 - p + p * exp t) <= t pow 2 / &8"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\(i:num) (t:real).
         if i = 0 then --p * t + log(&1 - p + p * exp t)
         else if i = 1 then --p + (p * exp t) / (&1 - p + p * exp t)
         else (p * (&1 - p) * exp t) / (&1 - p + p * exp t) pow 2"), (← q r"1"), (← q r"(:real)"), (← q r"&1 / &4")] REAL_TAYLOR) THEN REWRITE_TAC [IS_REALINTERVAL_UNIV, IN_UNIV] THEN ANTS_TAC THENL [CONJ_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"i = 0 \/ i = 1") DISJ_CASES_TAC THENL [ASM_ARITH_TAC, ALL_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [r25, r24, r23, r22, r21, r20, r19] THENL [REWRITE_TAC [WITHINREAL_UNIV] THEN MATCH_MP_TAC HOEFFDING_L_HAS_DERIV THEN ASM_REWRITE_TAC [], REWRITE_TAC [WITHINREAL_UNIV] THEN MATCH_MP_TAC HOEFFDING_LPRIME_HAS_DERIV THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"u:real") THEN REWRITE_TAC [r18, r17, r16] THEN MATCH_MP_TAC HOEFFDING_SECOND_DERIV_ABS_BOUND THEN ASM_REWRITE_TAC []], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"&0"), (← q r"t:real")])) THEN REWRITE_TAC [r15] THEN SIMP_TAC [SUM_CLAUSES_LEFT, LE_0, r14] THEN SIMP_TAC [SUM_CLAUSES_LEFT, r13, r12] THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r11] THEN REWRITE_TAC [r10, r9, r8, r7, r6] THEN REWRITE_TAC [HOEFFDING_L_AT_ZERO, HOEFFDING_LPRIME_AT_ZERO] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN REWRITE_TAC [FACT, r5, r4] THEN REWRITE_TAC [r3, r2] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [real_pow, REAL_MUL_LID, REAL_MUL_RID, REAL_POW_1] THEN REWRITE_TAC [REAL_ABS_POW, REAL_ABS_ABS] THEN REWRITE_TAC [REAL_ADD_LID, REAL_MUL_LZERO, REAL_ADD_RID, REAL_SUB_RZERO] THEN SIMP_TAC [SUM_TRIV_NUMSEG, r1] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(--p * t + log (&1 - p + p * exp t))") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_LE], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 / &4 * abs(t) pow 2 / &2") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"abs(t:real) pow 2 = t pow 2") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_ABS_POW), REAL_ABS_REFL, REAL_LE_POW_2], ALL_TAC] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_FIELD)

  let HOEFFDING_EXP_L_EQ ← prove
    r"!p u:real. &0 <= p /\ p <= &1
   ==> (&1 - p) * exp(--p * u) + p * exp((&1 - p) * u) =
       exp(--p * u + log(&1 - p + p * exp u))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < &1 - p + p * exp u") ASSUME_TAC THENL [MATCH_MP_TAC HOEFFDING_DENOM_POS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"exp((&1 - p) * u) = exp(--p * u) * exp(u:real)") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_EXP_ADD] THEN ASM_SIMP_TAC [EXP_LOG] THEN SPEC_TAC ((← q r"exp(u:real)"), (← q r"f:real")) THEN SPEC_TAC ((← q r"exp(--p * u)"), (← q r"e:real")) THEN REPEAT GEN_TAC THEN CONV_TAC REAL_RING)

  let HOEFFDING_ANALYTIC_LEMMA ← prove
    r"!a b s:real. a <= &0 /\ &0 <= b /\ a < b
     ==> b / (b - a) * exp(s * a) + (--a) / (b - a) * exp(s * b) <=
         exp(s pow 2 * (b - a) pow 2 / &8)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < b - a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"b / (b - a) = &1 - (--a) / (b - a):real") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(b - a = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN ABBREV_TAC (← q r"p = (--a) / (b - a):real") THEN SUBGOAL_THEN (← q r"&0 <= p") ASSUME_TAC THENL [EXPAND_TAC "p" THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"p <= &1") ASSUME_TAC THENL [EXPAND_TAC "p" THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"s * a = --p * (s * (b - a)):real") SUBST1_TAC THENL [EXPAND_TAC "p" THEN UNDISCH_TAC (← q r"~(b - a = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"s * b = (&1 - p) * (s * (b - a)):real") SUBST1_TAC THENL [EXPAND_TAC "p" THEN UNDISCH_TAC (← q r"~(b - a = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:real"), (← q r"s * (b - a):real")] HOEFFDING_EXP_L_EQ) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(s * (b - a)) pow 2 / &8") THEN CONJ_TAC THENL [MATCH_MP_TAC HOEFFDING_L_TAYLOR_BOUND THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_IMP_LE THEN REWRITE_TAC [REAL_POW_MUL, real_div, REAL_MUL_ASSOC]])

  let SIMPLE_MGF_CONVEX_BOUND ← prove
    r"!p:A prob_space (X:A->real) a b s.
     simple_rv p X /\
     simple_expectation p X = &0 /\
     (!x. x IN prob_carrier p ==> a <= X x /\ X x <= b) /\
     a < b
     ==> simple_mgf p X s <=
         b / (b - a) * exp(s * a) + (--a) / (b - a) * exp(s * b)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [simple_mgf] THEN ABBREV_TAC (← q r"c = (b * exp(s * a) - a * exp(s * b)) / (b - a)") THEN ABBREV_TAC (← q r"d = (exp(s * b) - exp(s * a)) / (b - a)") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space) (\x:A. c + d * (X:A->real) x)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_EXP THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ADD THEN REWRITE_TAC [SIMPLE_RV_CONST] THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(b - (X:A->real) y) / (b - a) * exp(s * a) +
               (X y - a) / (b - a) * exp(s * b)") THEN CONJ_TAC THENL [MATCH_MP_TAC CONVEX_BOUND_EXP THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_MESON_TAC []], MATCH_MP_TAC REAL_EQ_IMP_LE THEN EXPAND_TAC "c" THEN EXPAND_TAC "d" THEN UNDISCH_TAC (← q r"~(b - a = &0)") THEN CONV_TAC REAL_FIELD], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (c:real)"), (← q r"\x:A. d * (X:A->real) x")] SIMPLE_EXPECTATION_ADD) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST], MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [SIMPLE_EXPECTATION_CONST] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"d:real")] SIMPLE_EXPECTATION_CMUL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_ADD_RID] THEN EXPAND_TAC "c" THEN UNDISCH_TAC (← q r"~(b - a = &0)") THEN CONV_TAC REAL_FIELD)

  let HOEFFDING_LEMMA ← prove
    r"!p:A prob_space (X:A->real) a b s.
     simple_rv p X /\
     simple_expectation p X = &0 /\
     (!x. x IN prob_carrier p ==> a <= X x /\ X x <= b) /\
     a < b
     ==> simple_mgf p X s <= exp(s pow 2 * (b - a) pow 2 / &8)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"b / (b - a) * exp(s * a) + (--a) / (b - a) * exp(s * b)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_MGF_CONVEX_BOUND THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], MATCH_MP_TAC HOEFFDING_ANALYTIC_LEMMA THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. a:real) <=
                  simple_expectation p (X:A->real)") MP_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST] THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN ASM_MESON_TAC [], ASM_REWRITE_TAC [SIMPLE_EXPECTATION_CONST]], SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (X:A->real) <=
                  simple_expectation p (\x:A. b:real)") MP_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST] THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN ASM_MESON_TAC [], ASM_REWRITE_TAC [SIMPLE_EXPECTATION_CONST]]]])

  let HOEFFDING_SINGLE ← prove
    r"!p:A prob_space (X:A->real) a b t.
     simple_rv p X /\
     simple_expectation p X = &0 /\
     (!x. x IN prob_carrier p ==> a <= X x /\ X x <= b) /\
     a < b /\ &0 < t
     ==> prob p {x | x IN prob_carrier p /\ X x >= t} <=
         exp(--(&2 * t pow 2 / (b - a) pow 2))"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"s = &4 * t / (b - a) pow 2") THEN SUBGOAL_THEN (← q r"&0 < (b - a) pow 2") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~((b - a) pow 2 = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < s") ASSUME_TAC THENL [EXPAND_TAC "s" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x | x IN prob_carrier p /\ (X:A->real) x >= t} <=
     exp(--(s * t)) * simple_mgf p X s") (LABEL_TAC "H1") THENL [MATCH_MP_TAC CHERNOFF_BOUND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_mgf (p:A prob_space) (X:A->real) s <=
     exp(s pow 2 * (b - a) pow 2 / &8)") (LABEL_TAC "H2") THENL [MATCH_MP_TAC HOEFFDING_LEMMA THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--(s * t)) * simple_mgf (p:A prob_space) (X:A->real) s <=
     exp(--(s * t)) * exp(s pow 2 * (b - a) pow 2 / &8)") (LABEL_TAC "H3") THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x | x IN prob_carrier p /\ (X:A->real) x >= t} <=
     exp(--(s * t)) * exp(s pow 2 * (b - a) pow 2 / &8)") (LABEL_TAC "H4") THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(s * t)) * simple_mgf (p:A prob_space) (X:A->real) s") THEN CONJ_TAC THENL [USE_THEN "H1" ACCEPT_TAC, USE_THEN "H3" ACCEPT_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--(s * t)) * exp(s pow 2 * (b - a) pow 2 / &8) =
     exp(--(s * t) + s pow 2 * (b - a) pow 2 / &8)") (LABEL_TAC "H5") THENL [REWRITE_TAC [REAL_EXP_ADD], ALL_TAC] THEN SUBGOAL_THEN (← q r"--(s * t) + s pow 2 * (b - a) pow 2 / &8 =
     --(&2 * t pow 2 / (b - a) pow 2)") (LABEL_TAC "H6") THENL [EXPAND_TAC "s" THEN UNDISCH_TAC (← q r"&0 < (b - a) pow 2") THEN UNDISCH_TAC (← q r"&0 < t") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(s * t)) * exp(s pow 2 * (b - a) pow 2 / &8)") THEN CONJ_TAC THENL [USE_THEN "H4" ACCEPT_TAC, USE_THEN "H5" (fun th => REWRITE_TAC [th]) THEN USE_THEN "H6" (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [REAL_LE_REFL]])

  let SIMPLE_MGF_ADD_INDEP ← prove
    r"!p:A prob_space (X:A->real) (Y:A->real) s.
     simple_rv p X /\ simple_rv p Y /\ indep_rv p X Y
     ==> simple_mgf p (\x. X x + Y x) s = simple_mgf p X s * simple_mgf p Y s"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [simple_mgf] THEN SUBGOAL_THEN (← q r"(\x:A. exp(s * ((X:A->real) x + (Y:A->real) x))) =
     (\x. exp(s * X x) * exp(s * Y x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_ADD_LDISTRIB, REAL_EXP_ADD], ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"Y:A->real"), (← q r"\u:real. exp(s * u)"), (← q r"\v:real. exp(s * v)")] SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP)) THEN ASM_REWRITE_TAC [])

  let HOEFFDING_MGF_SUM_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"i <= n ==> i <= SUC n")
    let r2 ← ARITH_RULE (← q r"n < SUC n")
    let r3 ← ARITH_RULE (← q r"i <= n ==> i <= SUC n")
    prove
      r"!p:A prob_space (X:num->A->real) (a:num->real) (b:num->real) s n.
       (!i. i <= n ==> simple_rv p (X i)) /\
       (!i. i <= n ==> simple_expectation p (X i) = &0) /\
       (!i. i <= n ==> !x. x IN prob_carrier p ==> a i <= X i x /\ X i x <= b i) /\
       (!i. i <= n ==> a i < b i) /\
       (!k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
       ==> simple_mgf p (\x. sum(0..n) (\i. X i x)) s <=
           exp(s pow 2 * sum(0..n) (\i. (b i - a i) pow 2) / &8)"
      (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [STRIP_TAC THEN REWRITE_TAC [SUM_SING_NUMSEG] THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC HOEFFDING_LEMMA THEN ASM_MESON_TAC [LE_REFL], ALL_TAC] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_mgf (p:A prob_space) (\x. sum(0..n) (\i. (X:num->A->real) i x)) s <=
       exp(s pow 2 * sum(0..n) (\i. ((b:num->real) i - (a:num->real) i) pow 2) / &8)") (LABEL_TAC "IH") THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_mgf (p:A prob_space) ((X:num->A->real) (SUC n)) s <=
       exp(s pow 2 * ((b:num->real) (SUC n) - (a:num->real) (SUC n)) pow 2 / &8)") (LABEL_TAC "HL") THENL [MATCH_MP_TAC HOEFFDING_LEMMA THEN ASM_MESON_TAC [LE_REFL], ALL_TAC] THEN SIMP_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN SUBGOAL_THEN (← q r"simple_mgf (p:A prob_space) (\x:A. sum (0..n) (\i. (X:num->A->real) i x) + X (SUC n) x) s =
       simple_mgf p (\x. sum(0..n) (\i. X i x)) s * simple_mgf p (X (SUC n)) s") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_MGF_ADD_INDEP THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG THEN ASM_MESON_TAC [r3], ALL_TAC] THEN CONJ_TAC THENL [ASM_SIMP_TAC [LE_REFL], ALL_TAC] THEN ASM_SIMP_TAC [r2], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(s pow 2 * sum(0..n) (\i. ((b:num->real) i - (a:num->real) i) pow 2) / &8) *
                exp(s pow 2 * ((b:num->real) (SUC n) - (a:num->real) (SUC n)) pow 2 / &8)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_MGF_NONNEG THEN MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG THEN ASM_MESON_TAC [r1], USE_THEN "IH" ACCEPT_TAC, MATCH_MP_TAC SIMPLE_MGF_NONNEG THEN ASM_SIMP_TAC [LE_REFL], USE_THEN "HL" ACCEPT_TAC], ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN SIMP_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN REWRITE_TAC [real_div, REAL_MUL_ASSOC, REAL_ADD_RDISTRIB] THEN REAL_ARITH_TAC)

  let HOEFFDING_SUM ← prove
    r"!p:A prob_space (X:num->A->real) (a:num->real) (b:num->real) t n.
     (!i. i <= n ==> simple_rv p (X i)) /\
     (!i. i <= n ==> simple_expectation p (X i) = &0) /\
     (!i. i <= n ==> !x. x IN prob_carrier p ==> a i <= X i x /\ X i x <= b i) /\
     (!i. i <= n ==> a i < b i) /\
     (!k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k))) /\
     &0 < t /\ &0 < sum(0..n) (\i. (b i - a i) pow 2)
     ==> prob p {x | x IN prob_carrier p /\ sum(0..n) (\i. X i x) >= t} <=
         exp(--(&2 * t pow 2 / sum(0..n) (\i. (b i - a i) pow 2)))"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"V = sum(0..n) (\i. ((b:num->real) i - (a:num->real) i) pow 2)") THEN ABBREV_TAC (← q r"s = &4 * t / V") THEN SUBGOAL_THEN (← q r"~(V = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < s") ASSUME_TAC THENL [EXPAND_TAC "s" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x | x IN prob_carrier p /\ sum(0..n) (\i. (X:num->A->real) i x) >= t} <=
     exp(--(s * t)) * simple_mgf p (\x. sum(0..n) (\i. X i x)) s") (LABEL_TAC "CH") THENL [MATCH_MP_TAC CHERNOFF_BOUND THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_mgf (p:A prob_space) (\x. sum(0..n) (\i. (X:num->A->real) i x)) s <=
     exp(s pow 2 * V / &8)") (LABEL_TAC "HB") THENL [EXPAND_TAC "V" THEN MATCH_MP_TAC HOEFFDING_MGF_SUM_BOUND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x | x IN prob_carrier p /\ sum(0..n) (\i. (X:num->A->real) i x) >= t} <=
     exp(--(s * t)) * exp(s pow 2 * V / &8)") (LABEL_TAC "COMB") THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(s * t)) * simple_mgf (p:A prob_space) (\x. sum(0..n) (\i. (X:num->A->real) i x)) s") THEN CONJ_TAC THENL [USE_THEN "CH" ACCEPT_TAC, MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], USE_THEN "HB" ACCEPT_TAC]], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(s * t)) * exp(s pow 2 * V / &8)") THEN CONJ_TAC THENL [USE_THEN "COMB" ACCEPT_TAC, REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN UNDISCH_TAC (← q r"&0 < V") THEN UNDISCH_TAC (← q r"&0 < t") THEN EXPAND_TAC "s" THEN EXPAND_TAC "V" THEN CONV_TAC REAL_FIELD])

  -- @@RETURN BEGIN
  return { CLT_STANDARDIZED, SIMPLE_VARIANCE_MEAN_ZERO, CLT_VARIANCE_FORM, simple_mgf,
           SIMPLE_RV_EXP, SIMPLE_MGF_NONNEG, CHERNOFF_BOUND, CONVEX_BOUND_EXP,
           FOUR_AB_LE_APB_SQ, AM_GM_FRAC_BOUND, HOEFFDING_DENOM_POS,
           HOEFFDING_SECOND_DERIV_BOUND, HOEFFDING_L_HAS_DERIV,
           HOEFFDING_LPRIME_HAS_DERIV, HOEFFDING_L_AT_ZERO, HOEFFDING_LPRIME_AT_ZERO,
           HOEFFDING_SECOND_DERIV_ABS_BOUND, HOEFFDING_L_TAYLOR_BOUND,
           HOEFFDING_EXP_L_EQ, HOEFFDING_ANALYTIC_LEMMA, SIMPLE_MGF_CONVEX_BOUND,
           HOEFFDING_LEMMA, HOEFFDING_SINGLE, SIMPLE_MGF_ADD_INDEP,
           HOEFFDING_MGF_SUM_BOUND, HOEFFDING_SUM }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 2851 to 3408             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions05 where
  -- @@FIELDS
  INDEP_RV_ADD_CONST : thm
  HOEFFDING_SUM_GENERAL : thm
  SIMPLE_MARTINGALE_DIFF_INDICATOR_ZERO : thm
  MEASURABLE_WRT_COMPOSE : thm
  SIMPLE_MARTINGALE_DIFF_CONVEX_INDICATOR : thm
  SIMPLE_MARTINGALE_DIFF_EXP_INDICATOR_BOUND : thm
  SIMPLE_MARTINGALE_DIFF_EXP_ADAPTED_BOUND : thm
  AZUMA_MGF_BOUND : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions05 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions04 : CharacteristicFunctions04) :
    ExceptT String IO CharacteristicFunctions05 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_FIELD, SET_TAC, .. } := D
  let { COUNTABLE_IMAGE, ETA_AX, EXISTS_IN_IMAGE, EXTENSION, FINITE_IMP_COUNTABLE,
        FINITE_SUBSET, FORALL_IN_IMAGE, FUN_EQ_THM, .. } := D.core1
  let { IN_ELIM_THM, IN_IMAGE, IN_UNIONS, LE_0, LE_REFL, MEASURABLE_WRT_LEVEL_SET,
        MEASURABLE_WRT_MONO, MEASURABLE_WRT_SUB, PROB_POSITIVE, RANDOM_VARIABLE_ADD,
        RANDOM_VARIABLE_CONST, .. } := D.core2
  let { REAL_EQ_IMP_LE, REAL_EXP_ADD, REAL_EXP_POS_LT, .. } := D.core3
  let { REAL_LE_LMUL, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_IMP_LE,
        REAL_MUL_AC, REAL_MUL_ASSOC, SIGMA_ALGEBRA_UNION_COUNTABLE,
        SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CMUL, SIMPLE_EXPECTATION_CONST,
        SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_INDICATOR, SIMPLE_EXPECTATION_MONO,
        SIMPLE_EXPECTATION_SUB, .. } := D.core4
  let { SIMPLE_EXPECTATION_SUM_FINITE, SIMPLE_IMAGE,
        SIMPLE_MARTINGALE_EXPECTATION_CONST, SIMPLE_RV_ADD, SIMPLE_RV_CMUL,
        SIMPLE_RV_CONST, SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL, SIMPLE_RV_SUB, SUBSET,
        SUM_CLAUSES_NUMSEG, SUM_EQ, SUM_LE, SUM_LMUL, SUM_RMUL, SUM_SING_NUMSEG,
        SUM_SUB_NUMSEG, adapted, filtration, indep_rv, indicator_fn, measurable_wrt,
        simple_adapted, simple_martingale, simple_rv, sub_sigma_algebra, .. } := D.core5
  let { SIMPLE_RV_COMPOSE_SUM_INDICATOR, .. } := BCharacteristicFunctions01
  let { CONVEX_BOUND_EXP, HOEFFDING_ANALYTIC_LEMMA, HOEFFDING_LEMMA, HOEFFDING_SUM,
        SIMPLE_RV_EXP, simple_mgf, .. } := BCharacteristicFunctions04
  -- @@SCOPE END

  let INDEP_RV_ADD_CONST ← prove
    r"!p:A prob_space (X:A->real) (Y:A->real) c d.
     indep_rv p X Y
     ==> indep_rv p (\x. X x + c) (\x. Y x + d)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [indep_rv] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space) (\x:A. (X:A->real) x + c)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"(\x:A. c:real)")] RANDOM_VARIABLE_ADD) THEN BETA_TAC THEN ASM_REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space) (\x:A. (Y:A->real) x + d)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"(\x:A. d:real)")] RANDOM_VARIABLE_ADD) THEN BETA_TAC THEN ASM_REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x + c <= a /\ Y x + d <= b} =
     {x | x IN prob_carrier p /\ X x <= a - c /\ Y x <= b - d}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x + c <= a} =
     {x | x IN prob_carrier p /\ X x <= a - c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ Y x + d <= b} =
     {x | x IN prob_carrier p /\ Y x <= b - d}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [])

  let HOEFFDING_SUM_GENERAL ← prove
    r"!p:A prob_space (X:num->A->real) (a:num->real) (b:num->real) t n.
     (!i. i <= n ==> simple_rv p (X i)) /\
     (!i. i <= n ==> !x. x IN prob_carrier p ==> a i <= X i x /\ X i x <= b i) /\
     (!i. i <= n ==> a i < b i) /\
     (!k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k))) /\
     &0 < t /\ &0 < sum(0..n) (\i. (b i - a i) pow 2)
     ==> prob p {x | x IN prob_carrier p /\
           sum(0..n) (\i. X i x) - sum(0..n) (\i. simple_expectation p (X i)) >= t} <=
         exp(--(&2 * t pow 2 / sum(0..n) (\i. (b i - a i) pow 2)))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:A. sum(0..n) (\i. (X:num->A->real) i x) -
           sum(0..n) (\i. simple_expectation p (X i)) =
           sum(0..n) (\i. X i x - simple_expectation p (X i))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [(← GSYM SUM_SUB_NUMSEG)], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\i:num. \x:A. (X:num->A->real) i x - simple_expectation p (X i)"), (← q r"\i:num. (a:num->real) i - simple_expectation p ((X:num->A->real) i)"), (← q r"\i:num. (b:num->real) i - simple_expectation p ((X:num->A->real) i)"), (← q r"t:real"), (← q r"n:num")] HOEFFDING_SUM) THEN BETA_TAC THEN SUBGOAL_THEN (← q r"!i:num. ((b:num->real) i - simple_expectation p ((X:num->A->real) i)) -
             ((a:num->real) i - simple_expectation p (X i)) = b i - a i") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_CONST], GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) ((X:num->A->real) i)") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) i"), (← q r"(\x:A. simple_expectation p ((X:num->A->real) i))")] SIMPLE_EXPECTATION_SUB) THEN BETA_TAC THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [SIMPLE_EXPECTATION_CONST] THEN REAL_ARITH_TAC, GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(a:num->real) i <= (X:num->A->real) i x /\ X i x <= (b:num->real) i") MP_TAC THENL [ASM_MESON_TAC [], REAL_ARITH_TAC], GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(a:num->real) i < (b:num->real) i") MP_TAC THENL [ASM_MESON_TAC [], REAL_ARITH_TAC], GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(0..k) (\i. (X:num->A->real) i x -
         simple_expectation p (X i))) =
      (\x. sum(0..k) (\i. X i x) +
           --sum(0..k) (\i. simple_expectation p (X i)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [SUM_SUB_NUMSEG] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. (X:num->A->real) (SUC k) x -
         simple_expectation p (X (SUC k))) =
      (\x. X (SUC k) x + --simple_expectation p (X (SUC k)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC INDEP_RV_ADD_CONST THEN REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [], ASM_REWRITE_TAC [], ASM_REWRITE_TAC []])

  let SIMPLE_MARTINGALE_DIFF_INDICATOR_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a = b ==> a - b = &0")
    prove
      r"!p:A prob_space FF (X:num->A->real) n (B:A->bool).
       simple_martingale p FF X /\ B IN FF n
       ==> simple_expectation p
             (\x. (X (SUC n) x - X n x) * indicator_fn B x) = &0"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(B:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale, filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (B:A->bool) x) =
       (\x. X (SUC n) x * indicator_fn B x - X n x * indicator_fn B x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x) /\
       simple_rv p (\x. X n x * indicator_fn B x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_MESON_TAC [simple_martingale], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_MESON_TAC [simple_martingale], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_SUB] THEN MATCH_MP_TAC r1 THEN ASM_MESON_TAC [simple_martingale])

  let MEASURABLE_WRT_COMPOSE ← prove
    r"!p:A prob_space G (Y:A->real) (f:real->real).
     sub_sigma_algebra p G /\ simple_rv p Y /\ measurable_wrt p G Y
     ==> measurable_wrt p G (\x. f(Y x))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN ABBREV_TAC (← q r"R = IMAGE (Y:A->real) (prob_carrier p)") THEN SUBGOAL_THEN (← q r"FINITE (R:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "R" THEN REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f((Y:A->real) x) <= v} =
     UNIONS (IMAGE (\u. {x | x IN prob_carrier p /\ Y x = u})
                   {u:real | u IN R /\ (f:real->real) u <= v})") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNIONS, EXISTS_IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"(Y:A->real) x") THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "R" THEN REWRITE_TAC [IN_IMAGE] THEN EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC [], DISCH_THEN (X_CHOOSE_THEN (← q r"u:real") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE THEN CONJ_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"u:real") THEN STRIP_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") MEASURABLE_WRT_LEVEL_SET) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"R:real->bool") THEN ASM_REWRITE_TAC [] THEN SET_TAC []])

  let SIMPLE_MARTINGALE_DIFF_CONVEX_INDICATOR ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real)
     (n:num) (s:real) (a:real) (b:real) (A:A->bool).
     simple_martingale p FF X /\
     A IN FF n /\
     (!x. x IN prob_carrier p ==>
        a <= X (SUC n) x - X n x /\ X (SUC n) x - X n x <= b) /\
     a < b
     ==> simple_expectation p
           (\x. exp(s * (X (SUC n) x - X n x)) * indicator_fn A x) <=
         (b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)) *
         prob p A"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale, filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. (X:num->A->real) (SUC n) x - X n x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(b - a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
      (\x:A. ((b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)) +
               (exp(s * b) - exp(s * a)) / (b - a) *
               ((X:num->A->real) (SUC n) x - X n x)) *
              indicator_fn (A:A->bool) x)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_EXP THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ADD THEN CONJ_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST], MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(b - ((X:num->A->real) (SUC n) x - X n x)) / (b - a) *
                exp(s * a) +
                ((X (SUC n) x - X n x) - a) / (b - a) * exp(s * b)") THEN CONJ_TAC THENL [MATCH_MP_TAC CONVEX_BOUND_EXP THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC (← q r"~(b - a = &0)") THEN CONV_TAC REAL_FIELD], REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
      (\x:A. ((b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)) +
               (exp(s * b) - exp(s * a)) / (b - a) *
               ((X:num->A->real) (SUC n) x - X n x)) *
              indicator_fn (A:A->bool) x) =
     (b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)) * prob p A +
     (exp(s * b) - exp(s * a)) / (b - a) *
       simple_expectation p (\x. (X (SUC n) x - X n x) * indicator_fn A x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. ((b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)) +
              (exp(s * b) - exp(s * a)) / (b - a) *
              ((X:num->A->real) (SUC n) x - X n x)) *
             indicator_fn (A:A->bool) x) =
      (\x. (b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)) *
           indicator_fn A x +
           (exp(s * b) - exp(s * a)) / (b - a) *
           ((X (SUC n) x - X n x) * indicator_fn A x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)) *
            indicator_fn (A:A->bool) x"), (← q r"\x:A. (exp(s * b) - exp(s * a)) / (b - a) *
            (((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x)")] SIMPLE_EXPECTATION_ADD) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"indicator_fn (A:A->bool)"), (← q r"b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)")] SIMPLE_EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_INDICATOR] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x"), (← q r"(exp(s * b) - exp(s * a)) / (b - a)")] SIMPLE_EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"n:num"), (← q r"A:A->bool")] SIMPLE_MARTINGALE_DIFF_INDICATOR_ZERO) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC)

  let SIMPLE_MARTINGALE_DIFF_EXP_INDICATOR_BOUND ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real)
     (n:num) (s:real) (a:real) (b:real) (A:A->bool).
     simple_martingale p FF X /\
     A IN FF n /\
     (!x. x IN prob_carrier p ==>
        a <= X (SUC n) x - X n x /\ X (SUC n) x - X n x <= b) /\
     a < b
     ==> simple_expectation p
           (\x. exp(s * (X (SUC n) x - X n x)) * indicator_fn A x) <=
         exp(s pow 2 * (b - a) pow 2 / &8) * prob p A"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"a <= &0 /\ &0 <= b") STRIP_ASSUME_TAC THENL [SUBGOAL_THEN (← q r"simple_rv p (\x:A. (X:num->A->real) (SUC n) x - X n x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x:A. (X:num->A->real) (SUC n) x - X n x) = &0") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC n)"), (← q r"(X:num->A->real) n")] SIMPLE_EXPECTATION_SUB) THEN ANTS_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real")] SIMPLE_MARTINGALE_EXPECTATION_CONST) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (SUBST1_TAC (← SPEC (← q r"SUC n") th) THEN SUBST1_TAC (← SPEC (← q r"n:num") th))) THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"a <= simple_expectation p
      (\x:A. (X:num->A->real) (SUC n) x - X n x)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space) (\x:A. a)") THEN CONJ_TAC THENL [REWRITE_TAC [SIMPLE_EXPECTATION_CONST, REAL_LE_REFL], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN ASM_MESON_TAC [], ASM_REAL_ARITH_TAC], SUBGOAL_THEN (← q r"simple_expectation p
      (\x:A. (X:num->A->real) (SUC n) x - X n x) <= b") MP_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space) (\x:A. b)") THEN CONJ_TAC THENL [ALL_TAC, REWRITE_TAC [SIMPLE_EXPECTATION_CONST, REAL_LE_REFL]] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN ASM_MESON_TAC [], ASM_REAL_ARITH_TAC]], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(b / (b - a) * exp(s * a) + --a / (b - a) * exp(s * b)) *
              prob p (A:A->bool)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_MARTINGALE_DIFF_CONVEX_INDICATOR THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [MATCH_MP_TAC HOEFFDING_ANALYTIC_LEMMA THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC PROB_POSITIVE THEN ASM_MESON_TAC [simple_martingale, filtration, sub_sigma_algebra, SUBSET]])

  let SIMPLE_MARTINGALE_DIFF_EXP_ADAPTED_BOUND ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real)
     (n:num) (s:real) (a:real) (b:real) (Z:A->real).
     simple_martingale p FF X /\
     simple_rv p Z /\ measurable_wrt p (FF n) Z /\
     (!x. x IN prob_carrier p ==> &0 <= Z x) /\
     (!x. x IN prob_carrier p ==>
        a <= X (SUC n) x - X n x /\ X (SUC n) x - X n x <= b) /\
     a < b
     ==> simple_expectation p
           (\x. Z x * exp(s * (X (SUC n) x - X n x))) <=
         exp(s pow 2 * (b - a) pow 2 / &8) * simple_expectation p Z"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"S = IMAGE (Z:A->real) (prob_carrier p)") THEN SUBGOAL_THEN (← q r"FINITE (S:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "S" THEN REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale, filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u:real. {x:A | x IN prob_carrier p /\ (Z:A->real) x = u} IN (FF:num->(A->bool)->bool) (n:num)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") MEASURABLE_WRT_LEVEL_SET) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u:real. u IN S ==> &0 <= u") ASSUME_TAC THENL [EXPAND_TAC "S" THEN REWRITE_TAC [IN_IMAGE] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. exp(s * ((X:num->A->real) (SUC n) x - X n x)))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_EXP THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
       (Z:A->real) x * exp(s * ((X:num->A->real) (SUC n) x - X n x)) =
       sum S (\u. u * (exp(s * (X (SUC n) x - X n x)) *
         indicator_fn {z | z IN prob_carrier p /\ Z z = u} x))") ASSUME_TAC THENL [X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"Z:A->real"), (← q r"\v:real. v"), (← q r"w:A")] SIMPLE_RV_COMPOSE_SUM_INDICATOR)) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THEN REWRITE_TAC [(← GSYM SUM_RMUL)] THEN ONCE_ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_MUL_AC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x:A. (Z:A->real) x *
       exp(s * ((X:num->A->real) (SUC n) x - X n x))) =
     sum S (\u:real. u * simple_expectation p
       (\x. exp(s * (X (SUC n) x - X n x)) *
         indicator_fn {z | z IN prob_carrier p /\ Z z = u} x))") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation p (\x:A. (Z:A->real) x *
       exp(s * ((X:num->A->real) (SUC n) x - X n x))) =
     simple_expectation p (\x. sum S (\u. u *
       (exp(s * (X (SUC n) x - X n x)) *
         indicator_fn {z | z IN prob_carrier p /\ Z z = u} x)))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\u:real. \x:A. u *
        (exp(s * ((X:num->A->real) (SUC n) x - X n x)) *
          indicator_fn {z | z IN prob_carrier p /\ (Z:A->real) z = u} x)"), (← q r"S:real->bool")] SIMPLE_EXPECTATION_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_MESON_TAC [sub_sigma_algebra, SUBSET]], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. exp(s * ((X:num->A->real) (SUC n) x - X n x)) *
       indicator_fn {z | z IN prob_carrier p /\ (Z:A->real) z = u} x"), (← q r"u:real")] SIMPLE_EXPECTATION_CMUL)) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_MESON_TAC [sub_sigma_algebra, SUBSET]], DISCH_THEN ACCEPT_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (Z:A->real) =
     sum S (\u:real. u * prob p {z:A | z IN prob_carrier p /\ Z z = u})") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation p (Z:A->real) =
     simple_expectation p (\x. sum S (\u. u *
       indicator_fn {z | z IN prob_carrier p /\ Z z = u} x))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"Z:A->real"), (← q r"\v:real. v"), (← q r"w:A")] SIMPLE_RV_COMPOSE_SUM_INDICATOR)) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\u:real. \x:A. u *
        indicator_fn {z | z IN prob_carrier p /\ (Z:A->real) z = u} x"), (← q r"S:real->bool")] SIMPLE_EXPECTATION_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"indicator_fn {z:A | z IN prob_carrier p /\ (Z:A->real) z = u}"), (← q r"u:real")] SIMPLE_EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN REWRITE_TAC [(← GSYM SUM_LMUL)] THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN GEN_REWRITE_TAC RAND_CONV [(← CONJUNCT2 (← CONJUNCT2 REAL_MUL_AC))] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_MARTINGALE_DIFF_EXP_INDICATOR_BOUND THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [])

  let AZUMA_MGF_BOUND ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real)
     (a:num->real) (b:num->real) (s:real) (n:num).
     simple_martingale p FF X /\
     (!i. i <= n ==>
        !x. x IN prob_carrier p ==>
          a i <= X (SUC i) x - X i x /\ X (SUC i) x - X i x <= b i) /\
     (!i. i <= n ==> a i < b i)
     ==> simple_expectation p (\x. exp(s * (X (SUC n) x - X 0 x))) <=
         exp(s pow 2 * sum(0..n) (\i. (b i - a i) pow 2) / &8)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [SUM_SING_NUMSEG] THEN BETA_TAC THEN REWRITE_TAC [simple_mgf] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:num->A->real) (SUC 0) x - X 0 x"), (← q r"(a:num->real) 0"), (← q r"(b:num->real) 0"), (← q r"s:real")] HOEFFDING_LEMMA) THEN REWRITE_TAC [simple_mgf] THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC 0)"), (← q r"(X:num->A->real) 0")] SIMPLE_EXPECTATION_SUB) THEN ANTS_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real")] SIMPLE_MARTINGALE_EXPECTATION_CONST) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (SUBST1_TAC (← SPEC (← q r"SUC 0") th) THEN SUBST1_TAC (← SPEC (← q r"0") th))) THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [ASM_MESON_TAC [LE_REFL], ASM_MESON_TAC [LE_REFL]], ALL_TAC] THEN REWRITE_TAC [], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_expectation p (\x:A. exp(s * ((X:num->A->real) (SUC n) x - X 0 x))) <=
      exp(s pow 2 * sum(0..n) (\i. ((b:num->real) i - (a:num->real) i) pow 2) / &8)") (LABEL_TAC "IH") THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
       exp(s * ((X:num->A->real) (SUC(SUC n)) x - X 0 x)) =
       exp(s * (X (SUC n) x - X 0 x)) * exp(s * (X (SUC(SUC n)) x - X (SUC n) x))") ASSUME_TAC THENL [X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"Z = \x:A. exp(s * ((X:num->A->real) (SUC n) x - X 0 x))") THEN SUBGOAL_THEN (← q r"!k:num. simple_rv p ((X:num->A->real) k)") ASSUME_TAC THENL [MP_TAC (← ASSUME (← q r"simple_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)")) THEN REWRITE_TAC [simple_martingale] THEN DISCH_THEN (fun th => tactic_of do pure (ACCEPT_TAC (← CONJUNCT1 (← CONJUNCT2 (← CONJUNCT2 th))))), ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) (SUC n))") ASSUME_TAC THENL [MP_TAC (← ASSUME (← q r"simple_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)")) THEN REWRITE_TAC [simple_martingale, filtration] THEN DISCH_THEN (fun th => tactic_of do pure (ACCEPT_TAC (← SPEC (← q r"SUC n") (← CONJUNCT1 (← CONJUNCT1 th))))), ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) (SUC n)) ((X:num->A->real) (SUC n))") ASSUME_TAC THENL [MP_TAC (← ASSUME (← q r"simple_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)")) THEN REWRITE_TAC [simple_martingale, simple_adapted, adapted] THEN DISCH_THEN (fun th => tactic_of do pure (ACCEPT_TAC (← SPEC (← q r"SUC n") (← CONJUNCT1 (← CONJUNCT1 (← CONJUNCT2 th)))))), ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) (SUC n)) ((X:num->A->real) 0)") ASSUME_TAC THENL [MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") MEASURABLE_WRT_MONO) THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) 0") THEN CONJ_TAC THENL [MP_TAC (← ASSUME (← q r"simple_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)")) THEN REWRITE_TAC [simple_martingale, simple_adapted, adapted] THEN DISCH_THEN (fun th => tactic_of do pure (ACCEPT_TAC (← SPEC (← q r"0") (← CONJUNCT1 (← CONJUNCT1 (← CONJUNCT2 th)))))), MP_TAC (← ASSUME (← q r"simple_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)")) THEN REWRITE_TAC [simple_martingale, filtration] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"0"), (← q r"SUC n")])) THEN REWRITE_TAC [LE_0]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (Z:A->real)") ASSUME_TAC THENL [EXPAND_TAC "Z" THEN MATCH_MP_TAC SIMPLE_RV_EXP THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) (SUC n)) (Z:A->real)") ASSUME_TAC THENL [EXPAND_TAC "Z" THEN SUBGOAL_THEN (← q r"(\x:A. exp(s * ((X:num->A->real) (SUC n) x - X 0 x))) =
       (\x. (\v. exp(s * v)) ((\x. X (SUC n) x - X 0 x) x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") MEASURABLE_WRT_COMPOSE) THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==> &0 <= Z x") ASSUME_TAC THENL [EXPAND_TAC "Z" THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x:A. (Z:A->real) x * exp(s * ((X:num->A->real) (SUC(SUC n)) x - X (SUC n) x))) <=
      exp(s pow 2 * ((b:num->real) (SUC n) - (a:num->real) (SUC n)) pow 2 / &8) *
      simple_expectation p Z") (LABEL_TAC "STEP") THENL [MATCH_MP_TAC SIMPLE_MARTINGALE_DIFF_EXP_ADAPTED_BOUND THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [LE_REFL], ASM_MESON_TAC [LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x:A. exp(s * ((X:num->A->real) (SUC(SUC n)) x - X 0 x))) =
      simple_expectation p (\x. (Z:A->real) x * exp(s * (X (SUC(SUC n)) x - X (SUC n) x)))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN EXPAND_TAC "Z" THEN BETA_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(s pow 2 * ((b:num->real) (SUC n) - (a:num->real) (SUC n)) pow 2 / &8) *
               simple_expectation p (Z:A->real)") THEN CONJ_TAC THENL [USE_THEN "STEP" ACCEPT_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(s pow 2 * ((b:num->real) (SUC n) - (a:num->real) (SUC n)) pow 2 / &8) *
               exp(s pow 2 * sum (0..n) (\i. ((b:num->real) i - (a:num->real) i) pow 2) / &8)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], USE_THEN "IH" ACCEPT_TAC], ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN BETA_TAC THEN REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { INDEP_RV_ADD_CONST, HOEFFDING_SUM_GENERAL,
           SIMPLE_MARTINGALE_DIFF_INDICATOR_ZERO, MEASURABLE_WRT_COMPOSE,
           SIMPLE_MARTINGALE_DIFF_CONVEX_INDICATOR,
           SIMPLE_MARTINGALE_DIFF_EXP_INDICATOR_BOUND,
           SIMPLE_MARTINGALE_DIFF_EXP_ADAPTED_BOUND, AZUMA_MGF_BOUND }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 3561 to 4245             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions06 where
  -- @@FIELDS
  SIMPLE_AZUMA_HOEFFDING : thm
  MEASURABLE_WRT_FINITE_SIMPLE_RV : thm
  MARTINGALE_IMP_MARTINGALE : thm
  AZUMA_HOEFFDING : thm
  SIMPLE_EXPECTATION_INDICATOR_MEASURABLE : thm
  SIMPLE_SUBMARTINGALE_COND_EXP_GE : thm
  SIMPLE_RV_SUM_NUMSEG_1 : thm
  MEASURABLE_WRT_SUM_FILTRATION_1 : thm
  COND_EXP_INDICATOR_DIFF_ZERO : thm
  SIMPLE_DOOB_DECOMPOSITION : thm
  doob_compensator : thm
  SUBMARTINGALE_IMP_SUBMARTINGALE : thm
  DOOB_COMPENSATOR_SIMPLE_RV : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions06 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions04 : CharacteristicFunctions04) (BCharacteristicFunctions05 : CharacteristicFunctions05) :
    ExceptT String IO CharacteristicFunctions06 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, define, .. } := D
  let { CHOICE_DEF, ETA_AX, EXPECTATION_SIMPLE_AGREE, FILTRATION_MONO, FINITE_IMAGE,
        FINITE_SUBSET, FUN_EQ_THM, .. } := D.core1
  let { IN, INTEGRABLE_IMP_RANDOM_VARIABLE, IN_ELIM_THM, IN_IMAGE, MEASURABLE_WRT_ADD,
        MEASURABLE_WRT_CONST, MEASURABLE_WRT_CONSTANT_ON_ATOM, MEASURABLE_WRT_MONO,
        MEASURABLE_WRT_SUB, MEMBER_NOT_EMPTY, PROB_POSITIVE, .. } := D.core2
  let { REAL_EQ_IMP_LE, REAL_EXP_ADD, REAL_EXP_POS_LT, .. } := D.core3
  let { REAL_LE_LMUL, REAL_LE_RMUL_EQ, REAL_LE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE,
        REAL_LT_LE, REAL_LT_MUL, REAL_MUL_RID, REAL_MUL_RZERO, SIGMA_ATOM_CONTAINS,
        SIGMA_ATOM_IN_G, SIMPLE_COND_EXP_PROPERTY, SIMPLE_COND_EXP_SIMPLE_RV,
        SIMPLE_COND_EXP_SIMPLE_RV_WRT, SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CMUL,
        SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_INDICATOR, SIMPLE_EXPECTATION_SUB, .. } := D.core4
  let { SIMPLE_RV_ADD, SIMPLE_RV_CONST, SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL,
        SIMPLE_RV_SUB, SUBSET, SUB_SIGMA_ALGEBRA_IN_EVENTS, SUM_CLAUSES_NUMSEG,
        adapted, filtration, indicator_fn, martingale, random_variable, real_ge,
        simple_adapted, simple_martingale, simple_rv, simple_rv_wrt,
        simple_submartingale, sub_sigma_algebra, submartingale, .. } := D.core5
  let { CHERNOFF_BOUND, simple_mgf, .. } := BCharacteristicFunctions04
  let { AZUMA_MGF_BOUND, .. } := BCharacteristicFunctions05
  -- @@SCOPE END

  let SIMPLE_AZUMA_HOEFFDING ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real)
     (a:num->real) (b:num->real) (t:real) (n:num).
     simple_martingale p FF X /\
     (!i. i <= n ==>
        !x. x IN prob_carrier p ==>
          a i <= X (SUC i) x - X i x /\ X (SUC i) x - X i x <= b i) /\
     (!i. i <= n ==> a i < b i) /\
     &0 < t /\ &0 < sum(0..n) (\i. (b i - a i) pow 2)
     ==> prob p {x | x IN prob_carrier p /\ X (SUC n) x - X 0 x >= t} <=
         exp(--(&2 * t pow 2 / sum(0..n) (\i. (b i - a i) pow 2)))"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"V = sum(0..n) (\i. ((b:num->real) i - (a:num->real) i) pow 2)") THEN ABBREV_TAC (← q r"s0 = &4 * t / V") THEN SUBGOAL_THEN (← q r"~(V = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < s0") ASSUME_TAC THENL [EXPAND_TAC "s0" THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x | x IN prob_carrier p /\ (X:num->A->real) (SUC n) x - X 0 x >= t} <=
     exp(--(s0 * t)) * simple_expectation p (\x. exp(s0 * (X (SUC n) x - X 0 x)))") (LABEL_TAC "CH") THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:num->A->real) (SUC n) x - X 0 x"), (← q r"s0:real"), (← q r"t:real")] CHERNOFF_BOUND) THEN REWRITE_TAC [simple_mgf] THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_martingale], REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x:A. exp(s0 * ((X:num->A->real) (SUC n) x - X 0 x))) <=
     exp(s0 pow 2 * V / &8)") (LABEL_TAC "MB") THENL [EXPAND_TAC "V" THEN MATCH_MP_TAC AZUMA_MGF_BOUND THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x | x IN prob_carrier p /\ (X:num->A->real) (SUC n) x - X 0 x >= t} <=
     exp(--(s0 * t)) * exp(s0 pow 2 * V / &8)") (LABEL_TAC "COMB") THENL [TRANS_TAC REAL_LE_TRANS (← q r"exp(--(s0 * t)) * simple_expectation p (\x:A. exp(s0 * ((X:num->A->real) (SUC n) x - X 0 x)))") THEN CONJ_TAC THENL [USE_THEN "CH" ACCEPT_TAC, MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], USE_THEN "MB" ACCEPT_TAC]], ALL_TAC] THEN TRANS_TAC REAL_LE_TRANS (← q r"exp(--(s0 * t)) * exp(s0 pow 2 * V / &8)") THEN CONJ_TAC THENL [USE_THEN "COMB" ACCEPT_TAC, REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN UNDISCH_TAC (← q r"&0 < V") THEN UNDISCH_TAC (← q r"&0 < t") THEN EXPAND_TAC "s0" THEN EXPAND_TAC "V" THEN CONV_TAC REAL_FIELD])

  let MEASURABLE_WRT_FINITE_SIMPLE_RV ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ measurable_wrt p G X /\ FINITE G /\
     random_variable p X
     ==> simple_rv p X"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [simple_rv] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\s. (X:A->real)(CHOICE s)) (G:(A->bool)->bool)") THEN CONJ_TAC THENL [ASM_SIMP_TAC [FINITE_IMAGE], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:real") THEN STRIP_TAC THEN EXISTS_TAC (← q r"sigma_atom G (x:A)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(x:A) IN sigma_atom G x") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC [sub_sigma_algebra, random_variable, IN], ALL_TAC] THEN SUBGOAL_THEN (← q r"(X:A->real) (CHOICE (sigma_atom G (x:A))) = X x") SUBST1_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONSTANT_ON_ATOM THEN EXISTS_TAC (← q r"p:A prob_space") THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC CHOICE_DEF THEN ASM_MESON_TAC [MEMBER_NOT_EMPTY], ASM_REWRITE_TAC []], MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [sub_sigma_algebra, random_variable, IN]])

  let MARTINGALE_IMP_MARTINGALE ← prove
    r"!p:A prob_space FF X.
     martingale p FF X /\ (!n. simple_rv p (X n))
     ==> simple_martingale p FF X"
    (REPEAT GEN_TAC THEN REWRITE_TAC [martingale, simple_martingale, simple_adapted] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv] THEN SIMP_TAC [], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"a IN prob_events (p:A prob_space)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") THEN REWRITE_TAC [filtration] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"!n:num. sub_sigma_algebra (p:A prob_space)
        ((FF:num->(A->bool)->bool) n)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [sub_sigma_algebra] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET
        prob_events (p:A prob_space)") THEN REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. X (n:num) x * indicator_fn (a:A->bool) x) /\
                 simple_rv p (\x. X (SUC n) x * indicator_fn a x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"indicator_fn (a:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC n)"), (← q r"indicator_fn (a:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]], ASM_SIMP_TAC [(← GSYM EXPECTATION_SIMPLE_AGREE)] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]])

  let AZUMA_HOEFFDING ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real)
     (a:num->real) (b:num->real) (t:real) (n:num).
     martingale p FF X /\
     (!n. FINITE (FF n)) /\
     (!i. i <= n ==>
        !x. x IN prob_carrier p ==>
          a i <= X (SUC i) x - X i x /\ X (SUC i) x - X i x <= b i) /\
     (!i. i <= n ==> a i < b i) /\
     &0 < t /\ &0 < sum(0..n) (\i. (b i - a i) pow 2)
     ==> prob p {x | x IN prob_carrier p /\ X (SUC n) x - X 0 x >= t} <=
         exp(--(&2 * t pow 2 / sum(0..n) (\i. (b i - a i) pow 2)))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m:num. integrable (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_FINITE_SIMPLE_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) m") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [ASM_MESON_TAC [adapted], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_martingale (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [MATCH_MP_TAC MARTINGALE_IMP_MARTINGALE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_AZUMA_HOEFFDING THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [])

  let SIMPLE_EXPECTATION_INDICATOR_MEASURABLE ← prove
    r"!p:A prob_space G (Y:A->real) x.
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p Y /\
     measurable_wrt p G Y /\
     x IN prob_carrier p /\ ~(prob p (sigma_atom G x) = &0)
     ==> simple_expectation p (\z. Y z * indicator_fn (sigma_atom G x) z) =
         Y x * prob p (sigma_atom G x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_atom G (x:A) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SIGMA_ATOM_IN_G, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN UNIONS G") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\z. (Y:A->real) z * indicator_fn (sigma_atom G x) z) =
     simple_expectation p (\z. Y x * indicator_fn (sigma_atom G x) z)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN ASM_MESON_TAC [MEASURABLE_WRT_CONSTANT_ON_ATOM], REWRITE_TAC [REAL_MUL_RZERO]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"indicator_fn (sigma_atom G (x:A))"), (← q r"(Y:A->real) x")] SIMPLE_EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_INDICATOR])

  let SIMPLE_SUBMARTINGALE_COND_EXP_GE ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) n x.
     simple_submartingale p FF X /\ FINITE (FF n) /\
     x IN prob_carrier p /\ ~(prob p (sigma_atom (FF n) x) = &0)
     ==> X n x <= simple_cond_exp p (FF n) (X (SUC n)) x"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (fun th => tactic_of do pure (STRIP_ASSUME_TAC (← GEN_REWRITE_RULE id [simple_submartingale] th))) THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN UNIONS ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom ((FF:num->(A->bool)->bool) n) (x:A) IN FF n") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom ((FF:num->(A->bool)->bool) n) (x:A) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) n) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_adapted, adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (simple_cond_exp p ((FF:num->(A->bool)->bool) n)
                    ((X:num->A->real) (SUC n)))") ASSUME_TAC THENL [ASM_MESON_TAC [SIMPLE_COND_EXP_SIMPLE_RV], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) n)
      (simple_cond_exp p (FF n) ((X:num->A->real) (SUC n)))") ASSUME_TAC THENL [ASM_MESON_TAC [SIMPLE_COND_EXP_SIMPLE_RV_WRT, simple_rv_wrt], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
       (\z. (X:num->A->real) n z *
            indicator_fn (sigma_atom (FF n) x) z) =
     X n x * prob p (sigma_atom ((FF:num->(A->bool)->bool) n) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR_MEASURABLE THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
       (\z. simple_cond_exp p (FF n) ((X:num->A->real) (SUC n)) z *
            indicator_fn (sigma_atom (FF n) x) z) =
     simple_expectation p
       (\z. X (SUC n) z * indicator_fn (sigma_atom (FF n) x) z)") (ASSUME_TAC o SYM) THENL [MATCH_MP_TAC SIMPLE_COND_EXP_PROPERTY THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
       (\z. simple_cond_exp p (FF n) ((X:num->A->real) (SUC n)) z *
            indicator_fn (sigma_atom (FF n) x) z) =
     simple_cond_exp p (FF n) (X (SUC n)) x *
     prob p (sigma_atom ((FF:num->(A->bool)->bool) n) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR_MEASURABLE THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
       (\z. (X:num->A->real) n z *
            indicator_fn (sigma_atom (FF n) x) z) <=
     simple_expectation p
       (\z. X (SUC n) z * indicator_fn (sigma_atom (FF n) x) z)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"sigma_atom ((FF:num->(A->bool)->bool) n) (x:A)")])) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < prob p (sigma_atom ((FF:num->(A->bool)->bool) n) (x:A))") ASSUME_TAC THENL [ASM_MESON_TAC [PROB_POSITIVE, REAL_LT_LE], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"(X:num->A->real) n x"), (← q r"simple_cond_exp p ((FF:num->(A->bool)->bool) n)
        ((X:num->A->real) (SUC n)) x"), (← q r"prob p (sigma_atom ((FF:num->(A->bool)->bool) n) (x:A))")] REAL_LE_RMUL_EQ) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THEN ASM_REAL_ARITH_TAC)

  let SIMPLE_RV_SUM_NUMSEG_1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"1 <= SUC n")
    let r2 ← ARITH_RULE (← q r"~(1 = 0)")
    prove
      r"!p:A prob_space (f:num->A->real) n.
       (!k. 1 <= k /\ k <= n ==> simple_rv p (f k))
       ==> simple_rv p (\x. sum(1..n) (\k. f k x))"
      (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(1..0) (\k. (f:num->A->real) k x)) = (\x. &0)") (fun th => REWRITE_TAC [th, SIMPLE_RV_CONST]) THEN REWRITE_TAC [FUN_EQ_THM, SUM_CLAUSES_NUMSEG] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC [r2], DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(1..SUC n) (\k. (f:num->A->real) k x)) =
        (\x. sum(1..n) (\k. f k x) + f (SUC n) x)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r1], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_RV_ADD THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]])

  let MEASURABLE_WRT_SUM_FILTRATION_1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"n <= SUC n")
    let r2 ← ARITH_RULE (← q r"SUC n - 1 = n")
    let r3 ← ARITH_RULE (← q r"1 <= SUC n /\ SUC n <= SUC n")
    let r4 ← ARITH_RULE (← q r"k <= n ==> k <= SUC n")
    let r5 ← ARITH_RULE (← q r"1 <= SUC n /\ SUC n <= SUC n")
    let r6 ← ARITH_RULE (← q r"k <= n ==> k <= SUC n")
    let r7 ← ARITH_RULE (← q r"1 <= SUC n")
    let r8 ← ARITH_RULE (← q r"~(1 = 0)")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (f:num->A->real) n.
       filtration p FF /\
       (!k. 1 <= k /\ k <= n ==> simple_rv p (f k)) /\
       (!k. 1 <= k /\ k <= n ==> measurable_wrt p (FF (k-1)) (f k))
       ==> measurable_wrt p (FF n) (\x. sum(1..n) (\k. f k x))"
      (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(1..0) (\k. (f:num->A->real) k x)) = (\x. &0)") (fun th => REWRITE_TAC [th] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_MESON_TAC [filtration]) THEN REWRITE_TAC [FUN_EQ_THM, SUM_CLAUSES_NUMSEG] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC [r8], STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(1..SUC n) (\k. (f:num->A->real) k x)) =
        (\x. sum(1..n) (\k. f k x) + f (SUC n) x)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r7], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p ((FF:num->(A->bool)->bool) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. sum(1..n) (\k. (f:num->A->real) k x))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG_1 THEN ASM_MESON_TAC [r6], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p ((f:num->A->real) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [r5], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) n)
       (\x:A. sum(1..n) (\k. (f:num->A->real) k x))") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [r4], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) n)
       ((f:num->A->real) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [r3, r2], ALL_TAC] THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") ASSUME_TAC THENL [ASM_MESON_TAC [FILTRATION_MONO, r1], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []])

  let COND_EXP_INDICATOR_DIFF_ZERO ← prove
    r"!p:A prob_space G (X:A->real) a.
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p X /\ a IN G
     ==> simple_expectation p
           (\x. (X x - simple_cond_exp p G X x) * indicator_fn a x) = &0"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_rv p (simple_cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_COND_EXP_SIMPLE_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (indicator_fn (a:A->bool))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
       (\x:A. ((X:A->real) x - simple_cond_exp p G X x) * indicator_fn a x) =
     simple_expectation p
       (\x. X x * indicator_fn a x - simple_cond_exp p G X x * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
       (\x:A. (X:A->real) x * indicator_fn a x -
              simple_cond_exp p G X x * indicator_fn a x) =
     simple_expectation p (\x. X x * indicator_fn a x) -
     simple_expectation p (\x. simple_cond_exp p G X x * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN CONJ_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
       (\x:A. simple_cond_exp p G (X:A->real) x * indicator_fn a x) =
     simple_expectation p (\x. X x * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_COND_EXP_PROPERTY THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REAL_ARITH_TAC)

  let SIMPLE_DOOB_DECOMPOSITION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x <= y ==> a <= a + (y - x)")
    let r2 ← ARITH_RULE (← q r"SUC n - 1 = n")
    let r3 ← ARITH_RULE (← q r"1 <= SUC n")
    let r4 ← ARITH_RULE (← q r"~(1 = 0)")
    let r5 ← ARITH_RULE (← q r"SUC n - 1 = n")
    let r6 ← ARITH_RULE (← q r"1 <= SUC n")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real).
       simple_submartingale p FF X /\ (!n. FINITE (FF n))
       ==> ?M A. simple_martingale p FF M /\
                 simple_adapted p FF A /\
                 (!x. x IN prob_carrier p ==> A 0 x = &0) /\
                 (!n x. x IN prob_carrier p /\
                        ~(prob p (sigma_atom (FF n) x) = &0)
                        ==> A (SUC n) x >= A n x) /\
                 (!n x. x IN prob_carrier p ==>
                    X n x = M n x + A n x)"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (fun th => tactic_of do pure (STRIP_ASSUME_TAC (← GEN_REWRITE_RULE id [simple_submartingale] th))) THEN EXISTS_TAC (← q r"\n (x:A). (X:num->A->real) n x -
      sum(1..n) (\k. simple_cond_exp p ((FF:num->(A->bool)->bool) (k-1))
                       ((X:num->A->real) k) x - X (k-1) x)") THEN EXISTS_TAC (← q r"\n (x:A). sum(1..n)
      (\k. simple_cond_exp p ((FF:num->(A->bool)->bool) (k-1))
             ((X:num->A->real) k) x - X (k-1) x)") THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"!k. 1 <= k ==>
         simple_rv p (\x:A. simple_cond_exp p ((FF:num->(A->bool)->bool) (k-1))
           ((X:num->A->real) k) x - X (k-1) x) /\
         measurable_wrt p (FF (k-1))
           (\x. simple_cond_exp p (FF (k-1)) (X k) x - X (k-1) x)") (LABEL_TAC "Dk") THENL [GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p ((FF:num->(A->bool)->bool) (k-1))") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p
       (simple_cond_exp p ((FF:num->(A->bool)->bool) (k-1))
         ((X:num->A->real) k))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_COND_EXP_SIMPLE_RV THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) (k-1))
       (simple_cond_exp p (FF (k-1)) ((X:num->A->real) k))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) (k-1)"), (← q r"(X:num->A->real) k")] SIMPLE_COND_EXP_SIMPLE_RV_WRT) THEN ANTS_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SIMP_TAC [simple_rv_wrt], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [simple_adapted, adapted]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv p
      (\x:A. sum(1..n)
        (\k. simple_cond_exp p ((FF:num->(A->bool)->bool) (k-1))
          ((X:num->A->real) k) x - X (k-1) x))") (LABEL_TAC "An_rv") THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG_1 THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REPEAT STRIP_TAC THEN USE_THEN "Dk" (MP_TAC o (SPEC (← q r"k:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv p
      (\x:A. (X:num->A->real) n x -
        sum(1..n)(\k. simple_cond_exp p ((FF:num->(A->bool)->bool) (k-1))
          (X k) x - X (k-1) x))") (LABEL_TAC "M_rv") THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], USE_THEN "An_rv" (ACCEPT_TAC o (SPEC (← q r"n:num")))], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [simple_martingale] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [simple_adapted, adapted] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [ASM_MESON_TAC [simple_adapted, adapted], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_SUM_FILTRATION_1 THEN ASM_REWRITE_TAC [] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_MESON_TAC [], GEN_TAC THEN USE_THEN "M_rv" (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN MESON_TAC []], ALL_TAC] THEN CONJ_TAC THENL [GEN_TAC THEN USE_THEN "M_rv" (ACCEPT_TAC o (SPEC (← q r"n:num"))), ALL_TAC] THEN GEN_TAC THEN X_GEN_TAC (← q r"a:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (indicator_fn (a:A->bool))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (simple_cond_exp p ((FF:num->(A->bool)->bool) n)
       ((X:num->A->real) (SUC n)))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_COND_EXP_SIMPLE_RV THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
          (\x:A. ((X:num->A->real) (SUC n) x -
            sum(1..SUC n)(\k. simple_cond_exp p
              ((FF:num->(A->bool)->bool) (k-1)) (X k) x - X (k-1) x)) *
            indicator_fn a x) =
        simple_expectation p
          (\x. (X n x - sum(1..n)(\k. simple_cond_exp p (FF (k-1))
              (X k) x - X (k-1) x)) * indicator_fn a x +
            (X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x) *
              indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r6] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REWRITE_TAC [r5] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
          (\x:A. ((X:num->A->real) n x -
            sum(1..n)(\k. simple_cond_exp p
              ((FF:num->(A->bool)->bool) (k-1)) (X k) x - X (k-1) x)) *
            indicator_fn a x +
            (X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x) *
              indicator_fn a x) =
        simple_expectation p
          (\x. (X n x - sum(1..n)(\k. simple_cond_exp p (FF (k-1))
              (X k) x - X (k-1) x)) * indicator_fn a x) +
        simple_expectation p
          (\x. (X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x) *
              indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [USE_THEN "M_rv" (ACCEPT_TAC o (SPEC (← q r"n:num"))), ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p
          (\x:A. ((X:num->A->real) (SUC n) x -
            simple_cond_exp p ((FF:num->(A->bool)->bool) n)
              (X (SUC n)) x) * indicator_fn a x) = &0") SUBST1_TAC THENL [MATCH_MP_TAC COND_EXP_INDICATOR_DIFF_ZERO THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [simple_adapted, adapted] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_SUM_FILTRATION_1 THEN ASM_REWRITE_TAC [] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_MESON_TAC [], GEN_TAC THEN USE_THEN "An_rv" (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN MESON_TAC []], ALL_TAC] THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN COND_CASES_TAC THENL [ASM_MESON_TAC [r4], REFL_TAC], ALL_TAC] THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r3] THEN REWRITE_TAC [real_ge, r2] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC SIMPLE_SUBMARTINGALE_COND_EXP_GE THEN ASM_MESON_TAC [], ALL_TAC] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC)

  let doob_compensator ← define
    r"(doob_compensator (p:A prob_space) (FF:num->(A->bool)->bool)
     (X:num->A->real) 0 (x:A) = &0) /\
   (doob_compensator p FF X (SUC n) x =
     doob_compensator p FF X n x +
     simple_cond_exp p (FF n) (X (SUC n)) x - X n x)"

  let SUBMARTINGALE_IMP_SUBMARTINGALE ← prove
    r"!p:A prob_space FF X.
     submartingale p FF X /\ (!n. simple_rv p (X n))
     ==> simple_submartingale p FF X"
    (REPEAT GEN_TAC THEN REWRITE_TAC [submartingale, simple_submartingale, simple_adapted] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv] THEN SIMP_TAC [], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"a IN prob_events (p:A prob_space)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") THEN REWRITE_TAC [filtration] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"!n:num. sub_sigma_algebra (p:A prob_space)
        ((FF:num->(A->bool)->bool) n)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [sub_sigma_algebra] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET
        prob_events (p:A prob_space)") THEN REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. X (n:num) x * indicator_fn (a:A->bool) x) /\
                 simple_rv p (\x. X (SUC n) x * indicator_fn a x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"indicator_fn (a:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC n)"), (← q r"indicator_fn (a:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR]], ASM_SIMP_TAC [(← GSYM EXPECTATION_SIMPLE_AGREE)] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]])

  let DOOB_COMPENSATOR_SIMPLE_RV ← prove
    r"!p:A prob_space FF X n.
     simple_submartingale p FF X /\ (!n. FINITE (FF n))
     ==> simple_rv p (doob_compensator p FF X n)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL [SUBGOAL_THEN (← q r"doob_compensator (p:A prob_space) FF X 0 = (\x:A. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, doob_compensator], ALL_TAC] THEN REWRITE_TAC [SIMPLE_RV_CONST], SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (doob_compensator p FF X n)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"doob_compensator (p:A prob_space) FF X (SUC n) =
       (\x:A. doob_compensator p FF X n x +
              simple_cond_exp p (FF n) (X (SUC n)) x - X n x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, doob_compensator], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (simple_cond_exp p (FF (n:num)) (X (SUC n)))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_COND_EXP_SIMPLE_RV THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [simple_submartingale])) THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN SIMP_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. doob_compensator p FF X n x +
         simple_cond_exp p (FF n) (X (SUC n)) x - X n x) =
       (\x. (doob_compensator p FF X n x +
             simple_cond_exp p (FF n) (X (SUC n)) x) - X n x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [simple_submartingale])) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. doob_compensator p FF X n x + simple_cond_exp p (FF n) (X (SUC n)) x"), (← q r"(X:num->A->real) n")] SIMPLE_RV_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"doob_compensator (p:A prob_space) FF X n"), (← q r"simple_cond_exp (p:A prob_space) (FF (n:num)) ((X:num->A->real) (SUC n))")] SIMPLE_RV_ADD) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { SIMPLE_AZUMA_HOEFFDING, MEASURABLE_WRT_FINITE_SIMPLE_RV,
           MARTINGALE_IMP_MARTINGALE, AZUMA_HOEFFDING,
           SIMPLE_EXPECTATION_INDICATOR_MEASURABLE, SIMPLE_SUBMARTINGALE_COND_EXP_GE,
           SIMPLE_RV_SUM_NUMSEG_1, MEASURABLE_WRT_SUM_FILTRATION_1,
           COND_EXP_INDICATOR_DIFF_ZERO, SIMPLE_DOOB_DECOMPOSITION, doob_compensator,
           SUBMARTINGALE_IMP_SUBMARTINGALE, DOOB_COMPENSATOR_SIMPLE_RV }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 4286 to 4909             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions07 where
  -- @@FIELDS
  DOOB_COMPENSATOR_MEASURABLE : thm
  DOOB_COMPENSATOR_PREDICTABLE : thm
  DOOB_COMPENSATOR_INCREASING : thm
  DOOB_COMPENSATOR_MARTINGALE : thm
  DOOB_DECOMPOSITION : thm
  SE_MEASURABLE_INDICATOR_ATOM : thm
  PREDICTABLE_MARTINGALE_ZERO : thm
  SIMPLE_RV_WRT_SUB : thm
  SIMPLE_MARTINGALE_SUB : thm
  PREDICTABLE_SUB : thm
  SIMPLE_DOOB_DECOMPOSITION_UNIQUE : thm
  SIMPLE_RV_WRT_NEG : thm
  PREDICTABLE_NEG : thm
  AZUMA_HOEFFDING_TWO_SIDED : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions07 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions06 : CharacteristicFunctions06) :
    ExceptT String IO CharacteristicFunctions07 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, .. } := D
  let { EQ_SYM_EQ, ETA_AX, EXTENSION, FILTRATION_MONO, FINITE_IMAGE, FINITE_SUBSET,
        FUN_EQ_THM, .. } := D.core1
  let { INTEGRABLE_IMP_RANDOM_VARIABLE, IN_ELIM_THM, IN_IMAGE, IN_UNION, LE, LE_REFL,
        MARTINGALE_NEG, MEASURABLE_WRT_ADD, MEASURABLE_WRT_CONST,
        MEASURABLE_WRT_CONSTANT_ON_ATOM, MEASURABLE_WRT_NEG, MEASURABLE_WRT_SUB,
        PROB_MONO, PROB_POSITIVE, PROB_SUBADDITIVE, PROB_UNION_IN_EVENTS,
        RANDOM_VARIABLE_ABS, RANDOM_VARIABLE_SUB, .. } := D.core2
  let { REAL_ENTIRE, .. } := D.core3
  let { REAL_LE_ADD2, REAL_LE_TRANS, REAL_MUL_LZERO, REAL_MUL_RID,
        RV_LEVEL_GE_IN_EVENTS, SIGMA_ATOM_CONTAINS, SIGMA_ATOM_IN_G, SIGMA_ATOM_SUBSET,
        SIMPLE_COND_EXP_SIMPLE_RV, SIMPLE_COND_EXP_SIMPLE_RV_WRT,
        SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CMUL, SIMPLE_EXPECTATION_EXT,
        SIMPLE_EXPECTATION_INDICATOR, SIMPLE_EXPECTATION_SUB, .. } := D.core4
  let { SIMPLE_IMP_MARTINGALE, SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL, SIMPLE_RV_SUB,
        SIMPLE_RV_WRT_IMP_SIMPLE_RV, SUBSET, adapted, filtration, indicator_fn,
        martingale, measurable_wrt, num_CASES, predictable, simple_adapted,
        simple_martingale, simple_rv, simple_rv_wrt, simple_submartingale,
        sub_sigma_algebra, .. } := D.core5
  let { AZUMA_HOEFFDING, COND_EXP_INDICATOR_DIFF_ZERO, DOOB_COMPENSATOR_SIMPLE_RV,
        SIMPLE_SUBMARTINGALE_COND_EXP_GE, SUBMARTINGALE_IMP_SUBMARTINGALE,
        doob_compensator, .. } := BCharacteristicFunctions06
  -- @@SCOPE END

  let DOOB_COMPENSATOR_MEASURABLE ← prove
    r"!p:A prob_space FF X n.
     simple_submartingale p FF X /\ (!n. FINITE (FF n))
     ==> measurable_wrt p (FF n) (doob_compensator p FF X n)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL [SUBGOAL_THEN (← q r"doob_compensator (p:A prob_space) FF X 0 = (\x:A. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, doob_compensator], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN UNDISCH_TAC (← q r"simple_submartingale (p:A prob_space) FF X") THEN REWRITE_TAC [simple_submartingale, filtration] THEN SIMP_TAC [sub_sigma_algebra], GEN_REWRITE_TAC RAND_CONV [(← GSYM ETA_AX)] THEN REWRITE_TAC [doob_compensator] THEN SUBGOAL_THEN (← q r"(\x:A. doob_compensator p FF X n x +
       simple_cond_exp p (FF n) (X (SUC n)) x - X n x) =
     (\x. (doob_compensator p FF X n x +
           simple_cond_exp p (FF n) (X (SUC n)) x) - X n x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"simple_submartingale (p:A prob_space) FF X") THEN REWRITE_TAC [simple_submartingale] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") ASSUME_TAC THENL [ASM_MESON_TAC [FILTRATION_MONO, LE, LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (doob_compensator p FF X n)") ASSUME_TAC THENL [ASM_SIMP_TAC [DOOB_COMPENSATOR_SIMPLE_RV, simple_submartingale, filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (simple_cond_exp p (FF n) (X (SUC n)))") ASSUME_TAC THENL [ASM_SIMP_TAC [SIMPLE_COND_EXP_SIMPLE_RV], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF n) (doob_compensator p FF X n)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [simple_submartingale, filtration] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF (SUC n)) (doob_compensator p FF X n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"measurable_wrt p (FF n) (doob_compensator (p:A prob_space) FF X n)") THEN UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") THEN REWRITE_TAC [measurable_wrt, SUBSET] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF (SUC n)) (simple_cond_exp p (FF n) (X (SUC n)))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"(X:num->A->real) (SUC n)")] SIMPLE_COND_EXP_SIMPLE_RV_WRT) THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") THEN REWRITE_TAC [simple_rv_wrt, measurable_wrt, SUBSET] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF n) ((X:num->A->real) n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_adapted (p:A prob_space) FF X") THEN REWRITE_TAC [simple_adapted, adapted] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) (SUC n)) ((X:num->A->real) n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((X:num->A->real) n)") THEN UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") THEN REWRITE_TAC [measurable_wrt, SUBSET] THEN MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) (SUC n)"), (← q r"\x:A. doob_compensator p FF X n x + simple_cond_exp p (FF n) (X (SUC n)) x"), (← q r"(X:num->A->real) n")] MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) (SUC n)"), (← q r"doob_compensator (p:A prob_space) FF X n"), (← q r"simple_cond_exp (p:A prob_space) (FF (n:num)) ((X:num->A->real) (SUC n))")] MEASURABLE_WRT_ADD) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let DOOB_COMPENSATOR_PREDICTABLE ← prove
    r"!p:A prob_space FF X.
     simple_submartingale p FF X /\ (!n. FINITE (FF n))
     ==> predictable p FF (doob_compensator p FF X)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [predictable] THEN CONJ_TAC THENL [REWRITE_TAC [simple_rv_wrt] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"doob_compensator (p:A prob_space) FF X 0 = (\x:A. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, doob_compensator], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN UNDISCH_TAC (← q r"simple_submartingale (p:A prob_space) FF X") THEN REWRITE_TAC [simple_submartingale, filtration] THEN SIMP_TAC [sub_sigma_algebra], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"0")] DOOB_COMPENSATOR_SIMPLE_RV) THEN ASM_REWRITE_TAC [simple_rv] THEN SIMP_TAC []], GEN_TAC THEN REWRITE_TAC [simple_rv_wrt] THEN CONJ_TAC THENL [GEN_REWRITE_TAC RAND_CONV [(← GSYM ETA_AX)] THEN REWRITE_TAC [doob_compensator] THEN SUBGOAL_THEN (← q r"(\x:A. doob_compensator p FF X n x +
        simple_cond_exp p (FF n) (X (SUC n)) x - X n x) =
      (\x. (doob_compensator p FF X n x +
            simple_cond_exp p (FF n) (X (SUC n)) x) - X n x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"simple_submartingale (p:A prob_space) FF X") THEN REWRITE_TAC [simple_submartingale] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (doob_compensator p FF X n)") ASSUME_TAC THENL [ASM_SIMP_TAC [DOOB_COMPENSATOR_SIMPLE_RV, simple_submartingale, filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (simple_cond_exp p (FF n) (X (SUC n)))") ASSUME_TAC THENL [ASM_SIMP_TAC [SIMPLE_COND_EXP_SIMPLE_RV], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF n) (doob_compensator p FF X n)") ASSUME_TAC THENL [ASM_SIMP_TAC [DOOB_COMPENSATOR_MEASURABLE, simple_submartingale, filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF n) (simple_cond_exp p (FF n) (X (SUC n)))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"(X:num->A->real) (SUC n)")] SIMPLE_COND_EXP_SIMPLE_RV_WRT) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [simple_rv_wrt] THEN SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF n) ((X:num->A->real) n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_adapted (p:A prob_space) FF X") THEN REWRITE_TAC [simple_adapted, adapted] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"\x:A. doob_compensator p FF X n x + simple_cond_exp p (FF n) (X (SUC n)) x"), (← q r"(X:num->A->real) n")] MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"doob_compensator (p:A prob_space) FF X n"), (← q r"simple_cond_exp (p:A prob_space) (FF (n:num)) ((X:num->A->real) (SUC n))")] MEASURABLE_WRT_ADD) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"SUC n")] DOOB_COMPENSATOR_SIMPLE_RV) THEN ASM_REWRITE_TAC [simple_rv] THEN SIMP_TAC []]])

  let DOOB_COMPENSATOR_INCREASING ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x <= y ==> a <= a + y - x")
    prove
      r"!p:A prob_space FF X n x.
       simple_submartingale p FF X /\ (!n. FINITE (FF n)) /\
       x IN prob_carrier p /\ ~(prob p (sigma_atom (FF n) x) = &0)
       ==> doob_compensator p FF X n x <= doob_compensator p FF X (SUC n) x"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [doob_compensator] THEN MATCH_MP_TAC r1 THEN ASM_SIMP_TAC [SIMPLE_SUBMARTINGALE_COND_EXP_GE])

  let DOOB_COMPENSATOR_MARTINGALE ← prove
    r"!p:A prob_space FF X.
     simple_submartingale p FF X /\ (!n. FINITE (FF n))
     ==> simple_martingale p FF (\n x. X n x - doob_compensator p FF X n x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [simple_martingale] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_adapted (p:A prob_space) FF X") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) (doob_compensator p FF X n)") ASSUME_TAC THENL [ASM_SIMP_TAC [DOOB_COMPENSATOR_SIMPLE_RV], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) (\x:A. (X:num->A->real) n x - doob_compensator p FF X n x)") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"doob_compensator (p:A prob_space) FF X n")] SIMPLE_RV_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [simple_adapted] THEN CONJ_TAC THENL [REWRITE_TAC [adapted] THEN GEN_TAC THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"(X:num->A->real) n"), (← q r"doob_compensator (p:A prob_space) FF X n")] MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [DOOB_COMPENSATOR_MEASURABLE] THEN UNDISCH_TAC (← q r"simple_adapted (p:A prob_space) FF X") THEN REWRITE_TAC [simple_adapted, adapted] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN SIMP_TAC [], GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv] THEN SIMP_TAC []], ALL_TAC] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
    (X (SUC n) x - doob_compensator p FF X (SUC n) x) * indicator_fn a x =
    (X n x - doob_compensator p FF X n x) * indicator_fn a x +
    (X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x) * indicator_fn a x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [doob_compensator] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"a IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (indicator_fn (a:A->bool))") ASSUME_TAC THENL [ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. (X n x - doob_compensator p FF X n x) * indicator_fn a x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. X n x - doob_compensator p FF X n x"), (← q r"indicator_fn (a:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. (X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x) * indicator_fn a x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x"), (← q r"indicator_fn (a:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC n)"), (← q r"simple_cond_exp (p:A prob_space) (FF (n:num)) (X (SUC n))")] SIMPLE_RV_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_COND_EXP_SIMPLE_RV THEN ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
    (\x. (X (SUC n) x - doob_compensator p FF X (SUC n) x) * indicator_fn a x) =
    simple_expectation p
    (\x. (X n x - doob_compensator p FF X n x) * indicator_fn a x +
         (X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x) * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X n x - doob_compensator p FF X n x) * indicator_fn a x"), (← q r"\x:A. (X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x) * indicator_fn a x")] SIMPLE_EXPECTATION_ADD) THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
    (\x. (X (SUC n) x - simple_cond_exp p (FF n) (X (SUC n)) x) *
         indicator_fn a x) = &0") SUBST1_TAC THENL [MATCH_MP_TAC COND_EXP_INDICATOR_DIFF_ZERO THEN ASM_MESON_TAC [filtration], REAL_ARITH_TAC])

  let DOOB_DECOMPOSITION ← prove
    r"!p:A prob_space FF X.
     submartingale p FF X /\ (!n. FINITE (FF n)) /\ (!n. simple_rv p (X n))
     ==> ?M A. martingale p FF M /\
               predictable p FF A /\
               (!x. x IN prob_carrier p ==> A 0 x = &0) /\
               (!n x. x IN prob_carrier p /\
                      ~(prob p (sigma_atom (FF n) x) = &0)
                      ==> A n x <= A (SUC n) x) /\
               (!n x. x IN prob_carrier p ==> X n x = M n x + A n x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC (← q r"\n (x:A). X n x - doob_compensator (p:A prob_space) FF X n x") THEN EXISTS_TAC (← q r"doob_compensator (p:A prob_space) FF X") THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"simple_submartingale (p:A prob_space) FF X") ASSUME_TAC THENL [ASM_SIMP_TAC [SUBMARTINGALE_IMP_SUBMARTINGALE], ALL_TAC] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_IMP_MARTINGALE THEN ASM_SIMP_TAC [DOOB_COMPENSATOR_MARTINGALE], ASM_SIMP_TAC [DOOB_COMPENSATOR_PREDICTABLE], REWRITE_TAC [doob_compensator], REPEAT STRIP_TAC THEN ASM_SIMP_TAC [DOOB_COMPENSATOR_INCREASING], REPEAT STRIP_TAC THEN REAL_ARITH_TAC])

  let SE_MEASURABLE_INDICATOR_ATOM ← prove
    r"!p:A prob_space G f x.
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p f /\
     measurable_wrt p G f /\ x IN prob_carrier p
     ==> simple_expectation p (\y. f y * indicator_fn (sigma_atom G x) y) =
         f x * prob p (sigma_atom G x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"x:A IN UNIONS (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y:A. y IN sigma_atom G x ==> (f:A->real) y = f x") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"f:A->real"), (← q r"x:A"), (← q r"y:A")] MEASURABLE_WRT_CONSTANT_ON_ATOM) THEN ASM_REWRITE_TAC [] THEN SIMP_TAC [EQ_SYM_EQ], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y:A. y IN prob_carrier (p:A prob_space) ==>
    (f:A->real) y * indicator_fn (sigma_atom G x) y =
    f x * indicator_fn (sigma_atom G x) y") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC, REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\y. f y * indicator_fn (sigma_atom G x) y) =
    simple_expectation p (\y. f x * indicator_fn (sigma_atom G x) y)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom (G:(A->bool)->bool) x IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [SIGMA_ATOM_IN_G, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (indicator_fn (sigma_atom G (x:A)))") ASSUME_TAC THENL [ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"indicator_fn (sigma_atom (G:(A->bool)->bool) (x:A))"), (← q r"(f:A->real) x")] SIMPLE_EXPECTATION_CMUL) THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_INDICATOR])

  let PREDICTABLE_MARTINGALE_ZERO ← prove
    r"!p:A prob_space FF M.
     simple_martingale p FF M /\ predictable p FF M /\ (!n. FINITE (FF n)) /\
     (!x. x IN prob_carrier p ==> M 0 x = &0)
     ==> !n x. x IN prob_carrier p /\
               ~(prob p (sigma_atom (FF n) x) = &0)
               ==> M n x = &0"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL [ASM_MESON_TAC [], X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) k)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") ASSUME_TAC THENL [ASM_MESON_TAC [FILTRATION_MONO, LE, LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"x:A IN UNIONS ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom ((FF:num->(A->bool)->bool) (SUC n)) x SUBSET sigma_atom (FF n) (x:A)") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") THEN REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [sub_sigma_algebra], MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC [sub_sigma_algebra, SUBSET]], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom ((FF:num->(A->bool)->bool) (SUC n)) (x:A) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"!k. sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN REWRITE_TAC [sub_sigma_algebra, SUBSET] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom ((FF:num->(A->bool)->bool) n) (x:A) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"!k. sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [sub_sigma_algebra, SUBSET] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(prob (p:A prob_space) (sigma_atom ((FF:num->(A->bool)->bool) n) (x:A)) = &0)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~(prob (p:A prob_space) (sigma_atom ((FF:num->(A->bool)->bool) (SUC n)) (x:A)) = &0)") THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (sigma_atom ((FF:num->(A->bool)->bool) (SUC n)) (x:A)) <=
                  prob p (sigma_atom (FF n) x)") MP_TAC THENL [MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= prob (p:A prob_space) (sigma_atom ((FF:num->(A->bool)->bool) (SUC n)) (x:A))") MP_TAC THENL [ASM_SIMP_TAC [PROB_POSITIVE], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(M:num->A->real) n x = &0") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom ((FF:num->(A->bool)->bool) n) (x:A) IN FF n") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. simple_rv (p:A prob_space) ((M:num->A->real) k)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((M:num->A->real) (SUC n))") ASSUME_TAC THENL [UNDISCH_TAC (← q r"predictable (p:A prob_space) FF M") THEN REWRITE_TAC [predictable] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv_wrt] THEN SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((M:num->A->real) n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_martingale (p:A prob_space) FF M") THEN REWRITE_TAC [simple_martingale, simple_adapted, adapted] THEN MESON_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"simple_martingale (p:A prob_space) FF (M:num->A->real)") THEN REWRITE_TAC [simple_martingale] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"sigma_atom ((FF:num->(A->bool)->bool) n) (x:A)")])) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
     (\x'. (M:num->A->real) (SUC n) x' * indicator_fn (sigma_atom ((FF:num->(A->bool)->bool) n) x) x') =
     M (SUC n) x * prob p (sigma_atom (FF n) x)") ASSUME_TAC THENL [MATCH_MP_TAC SE_MEASURABLE_INDICATOR_ATOM THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
     (\x'. (M:num->A->real) n x' * indicator_fn (sigma_atom ((FF:num->(A->bool)->bool) n) x) x') =
     M n x * prob p (sigma_atom (FF n) x)") ASSUME_TAC THENL [MATCH_MP_TAC SE_MEASURABLE_INDICATOR_ATOM THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"(M:num->A->real) (SUC n) x * prob (p:A prob_space) (sigma_atom (FF n) x) =
     M n x * prob p (sigma_atom (FF n) x)") MP_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN ASM_MESON_TAC [REAL_ENTIRE]])

  let SIMPLE_RV_WRT_SUB ← prove
    r"!p:A prob_space G H1 H2.
     sub_sigma_algebra p G /\ simple_rv_wrt p G H1 /\ simple_rv_wrt p G H2
     ==> simple_rv_wrt p G (\x. H1 x - H2 x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) H1 /\ simple_rv p H2") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [SIMPLE_RV_WRT_IMP_SIMPLE_RV], ALL_TAC] THEN REWRITE_TAC [simple_rv_wrt] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"H1:A->real"), (← q r"H2:A->real")] MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [simple_rv_wrt], SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. H1 x - H2 x)") MP_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"H1:A->real"), (← q r"H2:A->real")] SIMPLE_RV_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [simple_rv] THEN SIMP_TAC []]])

  let SIMPLE_MARTINGALE_SUB ← prove
    r"!p:A prob_space FF M1 M2.
     simple_martingale p FF M1 /\ simple_martingale p FF M2
     ==> simple_martingale p FF (\n x. M1 n x - M2 n x)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_martingale] THEN STRIP_TAC THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) (\x:A. (M1:num->A->real) n x - (M2:num->A->real) n x)") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(M1:num->A->real) n"), (← q r"(M2:num->A->real) n")] SIMPLE_RV_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [simple_adapted] THEN CONJ_TAC THENL [REWRITE_TAC [adapted] THEN GEN_TAC THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"(M1:num->A->real) n"), (← q r"(M2:num->A->real) n")] MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"simple_adapted (p:A prob_space) FF M1") THEN UNDISCH_TAC (← q r"simple_adapted (p:A prob_space) FF M2") THEN REWRITE_TAC [simple_adapted, adapted] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [], GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv] THEN SIMP_TAC []], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"a IN prob_events (p:A prob_space)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") THEN REWRITE_TAC [filtration] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"!n:num. sub_sigma_algebra (p:A prob_space)
        ((FF:num->(A->bool)->bool) n)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [sub_sigma_algebra, SUBSET] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (indicator_fn (a:A->bool))") ASSUME_TAC THENL [ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. simple_rv (p:A prob_space) (\x:A. (M1:num->A->real) k x * indicator_fn (a:A->bool) x) /\
                 simple_rv p (\x. (M2:num->A->real) k x * indicator_fn a x)") ASSUME_TAC THENL [GEN_TAC THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(M1:num->A->real) k"), (← q r"indicator_fn (a:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(M2:num->A->real) k"), (← q r"indicator_fn (a:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
     (\x:A. ((M1:num->A->real) (SUC n) x - (M2:num->A->real) (SUC n) x) * indicator_fn (a:A->bool) x) =
     simple_expectation p (\x. M1 (SUC n) x * indicator_fn a x) -
     simple_expectation p (\x. M2 (SUC n) x * indicator_fn a x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. ((M1:num->A->real) (SUC n) x - (M2:num->A->real) (SUC n) x) * indicator_fn (a:A->bool) x) =
       simple_expectation p (\x. M1 (SUC n) x * indicator_fn a x - M2 (SUC n) x * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (M1:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x"), (← q r"\x:A. (M2:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x")] SIMPLE_EXPECTATION_SUB) THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
     (\x:A. ((M1:num->A->real) n x - (M2:num->A->real) n x) * indicator_fn (a:A->bool) x) =
     simple_expectation p (\x. M1 n x * indicator_fn a x) -
     simple_expectation p (\x. M2 n x * indicator_fn a x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. ((M1:num->A->real) n x - (M2:num->A->real) n x) * indicator_fn (a:A->bool) x) =
       simple_expectation p (\x. M1 n x * indicator_fn a x - M2 n x * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (M1:num->A->real) n x * indicator_fn (a:A->bool) x"), (← q r"\x:A. (M2:num->A->real) n x * indicator_fn (a:A->bool) x")] SIMPLE_EXPECTATION_SUB) THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN SIMP_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [] THEN REAL_ARITH_TAC])

  let PREDICTABLE_SUB ← prove
    r"!p:A prob_space FF H1 H2.
     predictable p FF H1 /\ predictable p FF H2 /\ filtration p FF
     ==> predictable p FF (\n x. H1 n x - H2 n x)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [predictable] THEN STRIP_TAC THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) 0"), (← q r"(H1:num->A->real) 0"), (← q r"(H2:num->A->real) 0")] SIMPLE_RV_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [filtration], GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"(H1:num->A->real) (SUC n)"), (← q r"(H2:num->A->real) (SUC n)")] SIMPLE_RV_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [filtration]])

  let SIMPLE_DOOB_DECOMPOSITION_UNIQUE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a - b = &0 ==> a = b")
    let r2 ← REAL_ARITH (← q r"a = &0 /\ b = &0 ==> a - b = &0")
    prove
      r"!p:A prob_space FF M1 A1 M2 A2.
       (!n. FINITE (FF n)) /\
       simple_martingale p FF M1 /\ predictable p FF A1 /\
       (!x. x IN prob_carrier p ==> A1 0 x = &0) /\
       simple_martingale p FF M2 /\ predictable p FF A2 /\
       (!x. x IN prob_carrier p ==> A2 0 x = &0) /\
       (!n x. x IN prob_carrier p ==> M1 n x + A1 n x = M2 n x + A2 n x)
       ==> !n x. x IN prob_carrier p /\
                 ~(prob p (sigma_atom (FF n) x) = &0)
                 ==> M1 n x = M2 n x /\ A1 n x = A2 n x"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"predictable (p:A prob_space) FF (\n x. (A2:num->A->real) n x - A1 n x)") ASSUME_TAC THENL [MATCH_MP_TAC PREDICTABLE_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n (x:A). x IN prob_carrier (p:A prob_space) ==>
      (A2:num->A->real) n x - A1 n x = (M1:num->A->real) n x - M2 n x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"x:A")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_martingale (p:A prob_space) FF (\n x. (M1:num->A->real) n x - M2 n x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_MARTINGALE_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_martingale (p:A prob_space) FF (\n x. (A2:num->A->real) n x - A1 n x)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_martingale (p:A prob_space) FF (\n x. (M1:num->A->real) n x - M2 n x)") THEN REWRITE_TAC [simple_martingale, simple_adapted, adapted] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"!k:num. simple_rv (p:A prob_space) (\x:A. (A2:num->A->real) k x - (A1:num->A->real) k x)") ASSUME_TAC THENL [GEN_TAC THEN UNDISCH_TAC (← q r"predictable (p:A prob_space) FF (\n x. (A2:num->A->real) n x - A1 n x)") THEN REWRITE_TAC [predictable] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN DISJ_CASES_THEN2 SUBST_ALL_TAC (CHOOSE_THEN SUBST_ALL_TAC) (← SPEC (← q r"k:num") num_CASES) THENL [MATCH_MP_TAC SIMPLE_RV_WRT_IMP_SIMPLE_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) 0") THEN ASM_MESON_TAC [filtration], MATCH_MP_TAC SIMPLE_RV_WRT_IMP_SIMPLE_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN SIMP_TAC []], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [CONJ_TAC THENL [X_GEN_TAC (← q r"k:num") THEN UNDISCH_TAC (← q r"predictable (p:A prob_space) FF (\n x. (A2:num->A->real) n x - A1 n x)") THEN REWRITE_TAC [predictable] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN DISJ_CASES_THEN2 SUBST_ALL_TAC (CHOOSE_THEN SUBST_ALL_TAC) (← SPEC (← q r"k:num") num_CASES) THENL [UNDISCH_TAC (← q r"simple_rv_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) 0)
          (\x. (A2:num->A->real) 0 x - A1 0 x)") THEN REWRITE_TAC [simple_rv_wrt] THEN SIMP_TAC [], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv_wrt] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) n)
          (\x. (A2:num->A->real) (SUC n) x - A1 (SUC n) x)") THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") MP_TAC THENL [ASM_MESON_TAC [FILTRATION_MONO, LE, LE_REFL], ALL_TAC] THEN REWRITE_TAC [measurable_wrt, SUBSET] THEN MESON_TAC []], X_GEN_TAC (← q r"k:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN REWRITE_TAC [simple_rv] THEN SIMP_TAC []], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. ((A2:num->A->real) (SUC n) x - A1 (SUC n) x) * indicator_fn (a:A->bool) x) =
        simple_expectation p
        (\x. ((M1:num->A->real) (SUC n) x - M2 (SUC n) x) * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. ((A2:num->A->real) n x - A1 n x) * indicator_fn (a:A->bool) x) =
        simple_expectation p
        (\x. ((M1:num->A->real) n x - M2 n x) * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC [], ASM_SIMP_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier (p:A prob_space) ==>
      (\n x. (A2:num->A->real) n x - A1 n x) 0 x = &0") ASSUME_TAC THENL [CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_MESON_TAC [r2], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"\n (x:A). (A2:num->A->real) n x - A1 n x")] PREDICTABLE_MARTINGALE_ZERO) THEN ASM_REWRITE_TAC [] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(A2:num->A->real) n x - A1 n x = &0") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(M1:num->A->real) n x - M2 n x = &0") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN ASM_MESON_TAC [r1])

  let SIMPLE_RV_WRT_NEG ← prove
    r"!p:A prob_space G X.
     sub_sigma_algebra p G /\ simple_rv_wrt p G X
     ==> simple_rv_wrt p G (\x. --(X x))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_rv_wrt] THEN STRIP_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_NEG THEN ASM_REWRITE_TAC [], MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\y:real. --y) {(X:A->real) x | x IN prob_carrier (p:A prob_space)}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:real") THEN STRIP_TAC THEN EXISTS_TAC (← q r"(X:A->real) x") THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC []]])

  let PREDICTABLE_NEG ← prove
    r"!p:A prob_space FF H.
     filtration p FF /\ predictable p FF H
     ==> predictable p FF (\n x. --((H:num->A->real) n x))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [predictable, filtration] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. --((H:num->A->real) 0 x)) = (\x. --(H 0 x))") SUBST1_TAC THENL [REFL_TAC, ALL_TAC] THEN MATCH_MP_TAC SIMPLE_RV_WRT_NEG THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_REWRITE_TAC [ETA_AX]], GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_WRT_NEG THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_REWRITE_TAC [ETA_AX]]])

  let AZUMA_HOEFFDING_TWO_SIDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"!a b:real. (--a - --b) pow 2 = (b - a) pow 2")
    let r2 ← REAL_ARITH (← q r"!a b:real. --a - --b = b - a")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real)
       (a:num->real) (b:num->real) (t:real) (n:num).
       martingale p FF X /\
       (!n. FINITE (FF n)) /\
       (!i. i <= n ==>
          !x. x IN prob_carrier p ==>
            a i <= X (SUC i) x - X i x /\ X (SUC i) x - X i x <= b i) /\
       (!i. i <= n ==> a i < b i) /\
       &0 < t /\ &0 < sum(0..n) (\i. (b i - a i) pow 2)
       ==> prob p {x | x IN prob_carrier p /\
                       abs(X (SUC n) x - X 0 x) >= t} <=
           &2 * exp(--(&2 * t pow 2 / sum(0..n) (\i. (b i - a i) pow 2)))"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"V = sum(0..n) (\i. ((b:num->real) i - (a:num->real) i) pow 2)") THEN ABBREV_TAC (← q r"E = exp(--(&2 * t pow 2 / V))") THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x:A | x IN prob_carrier p /\
         (X:num->A->real) (SUC n) x - X 0 x >= t} <= E") (LABEL_TAC "UP") THENL [EXPAND_TAC "E" THEN EXPAND_TAC "V" THEN MATCH_MP_TAC AZUMA_HOEFFDING THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x:A | x IN prob_carrier p /\
         (X:num->A->real) 0 x - X (SUC n) x >= t} <= E") (LABEL_TAC "LOW") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:num->A->real) 0 x - X (SUC n) x >= t} =
        {x | x IN prob_carrier p /\
         (\n x. --(X:num->A->real) n x) (SUC n) x - (\n x. --X n x) 0 x >= t}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN BETA_TAC THEN REWRITE_TAC [r2], ALL_TAC] THEN EXPAND_TAC "E" THEN EXPAND_TAC "V" THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"\n x:A. --((X:num->A->real) n x)"), (← q r"\i. --((b:num->real) i)"), (← q r"\i. --((a:num->real) i)"), (← q r"t:real"), (← q r"n:num")] AZUMA_HOEFFDING) THEN CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN REWRITE_TAC [r1] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC MARTINGALE_NEG THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN UNDISCH_TAC (← q r"!i. i <= n ==> !x:A. x IN prob_carrier (p:A prob_space) ==>
        (a:num->real) i <= (X:num->A->real) (SUC i) x - X i x /\
        X (SUC i) x - X i x <= (b:num->real) i") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"i:num"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:num"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space) (\x:A. (X:num->A->real) (SUC n) x - X 0 x)") ASSUME_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [martingale], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) {x:A | x IN prob_carrier p /\ (X:num->A->real) (SUC n) x - X 0 x >= t} +
                prob p {x:A | x IN prob_carrier p /\ X 0 x - X (SUC n) x >= t}") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space)
       ({x:A | x IN prob_carrier p /\ (X:num->A->real) (SUC n) x - X 0 x >= t} UNION
        {x:A | x IN prob_carrier p /\ X 0 x - X (SUC n) x >= t})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RV_LEVEL_GE_IN_EVENTS THEN MATCH_MP_TAC RANDOM_VARIABLE_ABS THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN CONJ_TAC THEN MATCH_MP_TAC RV_LEVEL_GE_IN_EVENTS THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [martingale]], REWRITE_TAC [SUBSET, IN_UNION, IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC], MATCH_MP_TAC PROB_SUBADDITIVE THEN CONJ_TAC THEN MATCH_MP_TAC RV_LEVEL_GE_IN_EVENTS THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [martingale]]], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"E + E:real") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [USE_THEN "UP" ACCEPT_TAC, USE_THEN "LOW" ACCEPT_TAC], REAL_ARITH_TAC]])

  -- @@RETURN BEGIN
  return { DOOB_COMPENSATOR_MEASURABLE, DOOB_COMPENSATOR_PREDICTABLE,
           DOOB_COMPENSATOR_INCREASING, DOOB_COMPENSATOR_MARTINGALE, DOOB_DECOMPOSITION,
           SE_MEASURABLE_INDICATOR_ATOM, PREDICTABLE_MARTINGALE_ZERO, SIMPLE_RV_WRT_SUB,
           SIMPLE_MARTINGALE_SUB, PREDICTABLE_SUB, SIMPLE_DOOB_DECOMPOSITION_UNIQUE,
           SIMPLE_RV_WRT_NEG, PREDICTABLE_NEG, AZUMA_HOEFFDING_TWO_SIDED }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 5018 to 5713             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions08 where
  -- @@FIELDS
  DOOB_CONCENTRATION : thm
  DOOB_CONCENTRATION_TWO_SIDED : thm
  rv_sigma : thm
  SIGMA_ALGEBRA_RV_SIGMA : thm
  RV_SIGMA_TRIVIAL : thm
  RV_SIGMA_MONO : thm
  MEASURABLE_WRT_RV_SIGMA : thm
  UNIONS_RV_SIGMA : thm
  rv_sigma_atom : thm
  RV_SIGMA_ATOM_EQ : thm
  RV_SIGMA_ATOM_IN_SIGMA : thm
  RV_SIGMA_UNION_OF_ATOMS : thm
  RV_SIGMA_ATOM_IN_EVENTS : thm
  FINITE_RV_SIGMA_ATOMS : thm
  RV_SIGMA_IN_EVENTS : thm
  SUB_SIGMA_ALGEBRA_RV_SIGMA : thm
  FINITE_RV_SIGMA : thm
  FILTRATION_RV_SIGMA : thm
  COND_EXP_RV_SIGMA_TRIVIAL : thm
  COND_EXP_SELF : thm
  mutually_indep_rv : thm
  bounded_differences : thm
  POSITIVE_PROB_RV_SIGMA_ATOM : thm
  COND_EXP_RV_SIGMA_N : thm
  SIGMA_ATOM_RV_SIGMA_0 : thm
  BOUND_FROM_PRODUCT : thm
  COND_EXP_ITERATED : thm
  MUTUALLY_INDEP_RV_MONO : thm
  INTEGRABLE_SUM_FINITE : thm
  EXPECTATION_SUM_FINITE : thm
  WITNESS_EXISTS_RV : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions08 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions06 : CharacteristicFunctions06) (BCharacteristicFunctions07 : CharacteristicFunctions07) :
    ExceptT String IO CharacteristicFunctions08 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC,
        REAL_ARITH_TAC, SET_TAC, new_definition, .. } := D
  let { COND_EXP_CONDITIONING, DOOB_MARTINGALE, EMPTY_SUBSET, EQ_TRANS,
        EXPECTATION_ADD, EXPECTATION_CMUL, EXPECTATION_CONST, EXPECTATION_EXT,
        EXPECTATION_INDICATOR, EXTENSION, FINITE_IMAGE, FINITE_INDUCT_STRONG,
        FINITE_NUMSEG, FINITE_NUMSEG_LT, FINITE_POWERSET, FINITE_PRODUCT_DEPENDENT,
        FINITE_SING, FINITE_SUBSET, FORALL_IN_IMAGE, FUN_EQ_THM, .. } := D.core1
  let { INTEGRABLE_ADD, INTEGRABLE_CONST, INTEGRABLE_INDICATOR, IN_DIFF, IN_ELIM_THM,
        IN_IMAGE, IN_INSERT, IN_INTER, IN_INTERS, IN_NUMSEG, IN_SING, IN_UNIONS, LE_0,
        LE_REFL, LT, LT_IMP_LE, LT_REFL, LT_SUC_LE, LT_TRANS,
        MEASURABLE_WRT_CONSTANT_ON_ATOM, MEMBER_NOT_EMPTY, NOT_IN_EMPTY, NUMSEG_EMPTY,
        PROB_CARRIER_IN_EVENTS, PROB_EMPTY, PROB_EMPTY_IN_EVENTS,
        PROB_FINITE_UNION_IN_EVENTS, PROB_INTER_IN_EVENTS, PROB_SPACE, PRODUCT_POS_LT,
        RANDOM_VARIABLE_LEVEL_SET, .. } := D.core2
  let { REAL_DIV_1, REAL_DIV_REFL, .. } := D.core3
  let { REAL_LE_LDIV_EQ, REAL_LE_RDIV_EQ, REAL_MUL_ASSOC, REAL_MUL_RID,
        SIGMA_ATOM_IN_G, .. } := D.core4
  let { SUBSET, SUBSET_NUMSEG, SUBSET_REFL, SUBSET_TRANS, SUB_SIGMA_ALGEBRA_IN_EVENTS,
        SUM_CLAUSES, UNIONS_GSPEC, cond_exp, filtration, indicator_fn, measurable_wrt,
        real_div, sigma_algebra, sigma_atom, simple_rv, sub_sigma_algebra, .. } := D.core5
  let { AZUMA_HOEFFDING, .. } := BCharacteristicFunctions06
  let { AZUMA_HOEFFDING_TWO_SIDED, .. } := BCharacteristicFunctions07
  -- @@SCOPE END

  let DOOB_CONCENTRATION ← prove
    r"!p:A prob_space FF (X:A->real) (a:num->real) (b:num->real) (t:real) (n:num).
     filtration p FF /\ (!n. FINITE (FF n)) /\ integrable p X /\
     (!i. i <= n ==>
        !x. x IN prob_carrier p ==>
          a i <= cond_exp p (FF (SUC i)) X x -
                 cond_exp p (FF i) X x /\
          cond_exp p (FF (SUC i)) X x -
                 cond_exp p (FF i) X x <= b i) /\
     (!i. i <= n ==> a i < b i) /\
     &0 < t /\ &0 < sum(0..n) (\i. (b i - a i) pow 2)
     ==> prob p {x | x IN prob_carrier p /\
                     cond_exp p (FF (SUC n)) X x -
                     cond_exp p (FF 0) X x >= t} <=
         exp(--(&2 * t pow 2 / sum(0..n) (\i. (b i - a i) pow 2)))"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"(\n. cond_exp p ((FF:num->(A->bool)->bool) n) (X:A->real))"), (← q r"a:num->real"), (← q r"b:num->real"), (← q r"t:real"), (← q r"n:num")] AZUMA_HOEFFDING) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC DOOB_MARTINGALE THEN ASM_REWRITE_TAC [])

  let DOOB_CONCENTRATION_TWO_SIDED ← prove
    r"!p:A prob_space FF (X:A->real) (a:num->real) (b:num->real) (t:real) (n:num).
     filtration p FF /\ (!n. FINITE (FF n)) /\ integrable p X /\
     (!i. i <= n ==>
        !x. x IN prob_carrier p ==>
          a i <= cond_exp p (FF (SUC i)) X x -
                 cond_exp p (FF i) X x /\
          cond_exp p (FF (SUC i)) X x -
                 cond_exp p (FF i) X x <= b i) /\
     (!i. i <= n ==> a i < b i) /\
     &0 < t /\ &0 < sum(0..n) (\i. (b i - a i) pow 2)
     ==> prob p {x | x IN prob_carrier p /\
                     abs(cond_exp p (FF (SUC n)) X x -
                         cond_exp p (FF 0) X x) >= t} <=
         &2 * exp(--(&2 * t pow 2 / sum(0..n) (\i. (b i - a i) pow 2)))"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"(\n. cond_exp p ((FF:num->(A->bool)->bool) n) (X:A->real))"), (← q r"a:num->real"), (← q r"b:num->real"), (← q r"t:real"), (← q r"n:num")] AZUMA_HOEFFDING_TWO_SIDED) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC DOOB_MARTINGALE THEN ASM_REWRITE_TAC [])

  let rv_sigma ← new_definition
    r"rv_sigma (p:A prob_space) (X:num->A->real) (n:num) =
   {a | a SUBSET prob_carrier p /\
    !x y. x IN prob_carrier p /\ y IN prob_carrier p /\
           (!k. k < n ==> (X:num->A->real) k x = X k y)
           ==> (x IN a <=> y IN a)}"

  let SIGMA_ALGEBRA_RV_SIGMA ← prove
    r"!p:A prob_space X n. sigma_algebra (rv_sigma p X n)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [sigma_algebra, rv_sigma, IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"UNIONS {a | a SUBSET prob_carrier (p:A prob_space) /\
    (!x y. x IN prob_carrier p /\ y IN prob_carrier p /\
           (!k. k < n ==> (X:num->A->real) k x = X k y)
           ==> (x IN a <=> y IN a))} = prob_carrier p") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, UNIONS_GSPEC, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM SET_TAC [], DISCH_TAC THEN EXISTS_TAC (← q r"prob_carrier (p:A prob_space)") THEN ASM_REWRITE_TAC [SUBSET_REFL] THEN MESON_TAC []], ALL_TAC] THEN ASM_REWRITE_TAC [SUBSET_REFL] THEN REPEAT CONJ_TAC THENL [MESON_TAC [], X_GEN_TAC (← q r"a:A->bool") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM SET_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [IN_DIFF] THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"x:A"), (← q r"y:A")])) THEN ASM_REWRITE_TAC [] THEN MESON_TAC []], X_GEN_TAC (← q r"s:(A->bool)->bool") THEN STRIP_TAC THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_UNIONS] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"t:A->bool"))) THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM SET_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [IN_UNIONS] THEN EQ_TAC THEN STRIP_TAC THEN EXISTS_TAC (← q r"t:A->bool") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"t:A->bool"))) THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"x:A"), (← q r"y:A")])) THEN ASM_REWRITE_TAC []]])

  let RV_SIGMA_TRIVIAL ← prove
    r"!p:A prob_space X.
     rv_sigma p X 0 = {{}:A->bool, prob_carrier p}"
    (REPEAT GEN_TAC THEN REWRITE_TAC [rv_sigma, LT] THEN REWRITE_TAC [EXTENSION] THEN X_GEN_TAC (← q r"a:A->bool") THEN REWRITE_TAC [IN_ELIM_THM, IN_INSERT, NOT_IN_EMPTY] THEN EQ_TAC THENL [STRIP_TAC THEN ASM_CASES_TAC (← q r"a:A->bool = {}") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"a = prob_carrier (p:A prob_space)") (fun th => REWRITE_TAC [th]) THEN ASM_REWRITE_TAC [EXTENSION] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [ASM_MESON_TAC [SUBSET], DISCH_TAC THEN UNDISCH_TAC (← q r"~(a:A->bool = {})") THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"w:A")) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"w:A"), (← q r"z:A")])) THEN ANTS_TAC THENL [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN ASM_REWRITE_TAC []], STRIP_TAC THEN ASM_REWRITE_TAC [EMPTY_SUBSET, SUBSET_REFL] THEN REWRITE_TAC [NOT_IN_EMPTY] THEN MESON_TAC []])

  let RV_SIGMA_MONO ← prove
    r"!p:A prob_space X m n. m <= n ==> rv_sigma p X m SUBSET rv_sigma p X n"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [rv_sigma, SUBSET] THEN X_GEN_TAC (← q r"a:A->bool") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC)

  let MEASURABLE_WRT_RV_SIGMA ← prove
    r"!p:A prob_space X k n.
     k < n ==> measurable_wrt p (rv_sigma p X n) (X k)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt, rv_sigma, IN_ELIM_THM] THEN X_GEN_TAC (← q r"v:real") THEN CONJ_TAC THENL [SET_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC])

  let UNIONS_RV_SIGMA ← prove
    r"!p:A prob_space X n. UNIONS (rv_sigma p X n) = prob_carrier p"
    (REPEAT GEN_TAC THEN REWRITE_TAC [EXTENSION, IN_UNIONS, rv_sigma, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_MESON_TAC [SUBSET], DISCH_TAC THEN EXISTS_TAC (← q r"prob_carrier (p:A prob_space)") THEN ASM_REWRITE_TAC [SUBSET_REFL] THEN MESON_TAC []])

  let rv_sigma_atom ← new_definition
    r"rv_sigma_atom (p:A prob_space) (X:num->A->real) (n:num) (x:A) =
   {y | y IN prob_carrier p /\ !k. k < n ==> X k y = X k x}"

  let RV_SIGMA_ATOM_EQ ← prove
    r"!p:A prob_space X n x.
     sigma_algebra (rv_sigma p X n) /\ x IN prob_carrier p
     ==> sigma_atom (rv_sigma p X n) x = rv_sigma_atom p X n x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [EXTENSION] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [sigma_atom, IN_INTERS, IN_ELIM_THM] THEN REWRITE_TAC [rv_sigma_atom, IN_ELIM_THM] THEN EQ_TAC THENL [DISCH_TAC THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"prob_carrier (p:A prob_space)"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [rv_sigma, IN_ELIM_THM, SUBSET_REFL] THEN MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [], X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) k y = X k x}"))) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [rv_sigma, IN_ELIM_THM] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []], REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC []], SIMP_TAC [IN_ELIM_THM]]], STRIP_TAC THEN X_GEN_TAC (← q r"t:A->bool") THEN STRIP_TAC THEN UNDISCH_TAC (← q r"t IN rv_sigma (p:A prob_space) (X:num->A->real) n") THEN REWRITE_TAC [rv_sigma, IN_ELIM_THM] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"z:A"), (← q r"x:A")])) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []])

  let RV_SIGMA_ATOM_IN_SIGMA ← prove
    r"!p:A prob_space X n x.
     (!k. k < n ==> simple_rv p (X k)) /\ x IN prob_carrier p
     ==> rv_sigma_atom p X n x IN rv_sigma p X n"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [rv_sigma, rv_sigma_atom, IN_ELIM_THM] THEN CONJ_TAC THENL [SET_TAC [], ALL_TAC] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [])

  let RV_SIGMA_UNION_OF_ATOMS ← prove
    r"!p:A prob_space X n a.
     a IN rv_sigma p X n
     ==> a = UNIONS {rv_sigma_atom p X n x | x | x IN a}"
    (REPEAT STRIP_TAC THEN POP_ASSUM (MP_TAC o (REWRITE_RULE [rv_sigma, IN_ELIM_THM])) THEN STRIP_TAC THEN REWRITE_TAC [EXTENSION, IN_UNIONS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [DISCH_TAC THEN EXISTS_TAC (← q r"rv_sigma_atom (p:A prob_space) X n z") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], REWRITE_TAC [rv_sigma_atom, IN_ELIM_THM] THEN ASM_MESON_TAC [SUBSET]], STRIP_TAC THEN SUBGOAL_THEN (← q r"(z:A) IN rv_sigma_atom (p:A prob_space) (X:num->A->real) n x") MP_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [rv_sigma_atom, IN_ELIM_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"z:A"), (← q r"x:A")])) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []])

  let RV_SIGMA_ATOM_IN_EVENTS ← prove
    r"!p:A prob_space X n x.
     (!k. k < n ==> simple_rv p (X k)) /\ x IN prob_carrier p
     ==> rv_sigma_atom p X n x IN prob_events p"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL [REWRITE_TAC [rv_sigma_atom, LT, IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p} = prob_carrier p") (fun th => REWRITE_TAC [th, PROB_CARRIER_IN_EVENTS]) THEN SET_TAC [], REWRITE_TAC [rv_sigma_atom, IN_ELIM_THM, LT] THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\
             !k. k = n \/ k < n ==> (X:num->A->real) k y = X k x} =
      rv_sigma_atom p X n x INTER
      {y | y IN prob_carrier p /\ X n y = X n x}") SUBST1_TAC THENL [REWRITE_TAC [rv_sigma_atom, EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC [LT_TRANS, LT_SUC_LE, LT_IMP_LE], SUBGOAL_THEN (← q r"random_variable (p:A prob_space) ((X:num->A->real) n)") (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP RANDOM_VARIABLE_LEVEL_SET th)])) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [LT, simple_rv] THEN MESON_TAC []]])

  let FINITE_RV_SIGMA_ATOMS ← prove
    r"!p:A prob_space X n.
     (!k. k < n ==> simple_rv p (X k))
     ==> FINITE {rv_sigma_atom p X n x | x | x IN prob_carrier p}"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{prob_carrier (p:A prob_space)}") THEN REWRITE_TAC [FINITE_SING, SUBSET, IN_ELIM_THM, IN_SING] THEN X_GEN_TAC (← q r"s:A->bool") THEN STRIP_TAC THEN ASM_REWRITE_TAC [rv_sigma_atom, LT] THEN SET_TAC [], DISCH_TAC THEN SUBGOAL_THEN (← q r"FINITE {rv_sigma_atom (p:A prob_space) X n x | x |
              x IN prob_carrier p}") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE {(X:num->A->real) n x | x | x IN prob_carrier p}") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [LT, simple_rv] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{(a:(A->bool)) INTER
       {y:A | y IN prob_carrier p /\ (X:num->A->real) n y = v} |
       a,v |
       a IN {rv_sigma_atom p X n z | z | z IN prob_carrier p} /\
       v IN {X n z | z | z IN prob_carrier p}}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"rv_sigma_atom (p:A prob_space) X n w") THEN EXISTS_TAC (← q r"(X:num->A->real) n w") THEN REPEAT CONJ_TAC THENL [EXISTS_TAC (← q r"w:A") THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"w:A") THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [rv_sigma_atom, EXTENSION, IN_INTER, IN_ELIM_THM, LT] THEN MESON_TAC []]]])

  let RV_SIGMA_IN_EVENTS ← prove
    r"!p:A prob_space X n a.
     (!k. k < n ==> simple_rv p (X k)) /\ a IN rv_sigma p X n
     ==> a IN prob_events p"
    (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"a:A->bool = {}") THENL [ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"n:num"), (← q r"a:A->bool")] RV_SIGMA_UNION_OF_ATOMS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) SUBSET prob_carrier p") ASSUME_TAC THENL [UNDISCH_TAC (← q r"a IN rv_sigma (p:A prob_space) (X:num->A->real) n") THEN REWRITE_TAC [rv_sigma, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"z:A") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RV_SIGMA_ATOM_IN_EVENTS THEN ASM_MESON_TAC [SUBSET], MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{rv_sigma_atom (p:A prob_space) X n x | x |
                x IN prob_carrier p}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_RV_SIGMA_ATOMS THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_MESON_TAC [SUBSET]]])

  let SUB_SIGMA_ALGEBRA_RV_SIGMA ← prove
    r"!p:A prob_space X n.
     (!k. k < n ==> simple_rv p (X k))
     ==> sub_sigma_algebra p (rv_sigma p X n)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [sub_sigma_algebra] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [SIGMA_ALGEBRA_RV_SIGMA], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RV_SIGMA_IN_EVENTS THEN EXISTS_TAC (← q r"X:num->A->real") THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [], REWRITE_TAC [UNIONS_RV_SIGMA]])

  let FINITE_RV_SIGMA ← prove
    r"!p:A prob_space X n.
     (!k. k < n ==> simple_rv p (X k))
     ==> FINITE (rv_sigma p X n)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"FINITE {rv_sigma_atom (p:A prob_space) X n x | x | x IN prob_carrier p}") ASSUME_TAC THENL [MATCH_MP_TAC FINITE_RV_SIGMA_ATOMS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE UNIONS
      {s:(A->bool)->bool |
       s SUBSET {rv_sigma_atom (p:A prob_space) X n x | x |
                 x IN prob_carrier p}}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_POWERSET THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"a:A->bool") THEN DISCH_TAC THEN EXISTS_TAC (← q r"{rv_sigma_atom (p:A prob_space) X n x | x |
                x IN (a:A->bool)}") THEN CONJ_TAC THENL [MATCH_MP_TAC RV_SIGMA_UNION_OF_ATOMS THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"(a:A->bool) SUBSET prob_carrier p") MP_TAC THENL [UNDISCH_TAC (← q r"a IN rv_sigma (p:A prob_space) (X:num->A->real) n") THEN REWRITE_TAC [rv_sigma, IN_ELIM_THM] THEN MESON_TAC [], REWRITE_TAC [SUBSET] THEN MESON_TAC []]]])

  let FILTRATION_RV_SIGMA ← prove
    r"!p:A prob_space X n.
     (!k. k <= n ==> simple_rv p (X k))
     ==> filtration p (\k. rv_sigma p X (MIN k (SUC n)))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [filtration] THEN BETA_TAC THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REPEAT STRIP_TAC THEN MATCH_MP_TAC RV_SIGMA_MONO THEN ASM_ARITH_TAC])

  let COND_EXP_RV_SIGMA_TRIVIAL ← prove
    r"!p:A prob_space X f x.
     integrable p f /\ x IN prob_carrier p
     ==> cond_exp p (rv_sigma p X 0) f x = expectation p f"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_exp] THEN SUBGOAL_THEN (← q r"sigma_atom (rv_sigma (p:A prob_space) X 0) x =
                prob_carrier p") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"0"), (← q r"x:A")] RV_SIGMA_ATOM_EQ) THEN REWRITE_TAC [SIGMA_ALGEBRA_RV_SIGMA] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [rv_sigma_atom, LT] THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(prob (p:A prob_space) (prob_carrier p) = &0)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [PROB_SPACE] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [PROB_SPACE] THEN REWRITE_TAC [REAL_DIV_1] THEN MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let COND_EXP_SELF ← prove
    r"!p:A prob_space G (f:A->real) x.
     sub_sigma_algebra p G /\ FINITE G /\ integrable p f /\
     measurable_wrt p G f /\ x IN prob_carrier p /\
     ~(prob p (sigma_atom G x) = &0)
     ==> cond_exp p G f x = f x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_exp] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"sigma_atom G (x:A) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y:A. y IN sigma_atom G x ==> (f:A->real) y = f x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_CONSTANT_ON_ATOM THEN EXISTS_TAC (← q r"p:A prob_space") THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\y:A. (f:A->real) y * indicator_fn (sigma_atom G x) y) =
     f x * prob p (sigma_atom G x)") SUBST1_TAC THENL [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
     (\y:A. (f:A->real) x * indicator_fn (sigma_atom G x) y)") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC], MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (← q r"(f:A->real) x *
      expectation (p:A prob_space)
        (indicator_fn (sigma_atom G (x:A)))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_CMUL THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], AP_TERM_TAC THEN MATCH_MP_TAC EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN REWRITE_TAC [real_div, (← GSYM REAL_MUL_ASSOC)] THEN REWRITE_TAC [(← GSYM real_div)] THEN ASM_SIMP_TAC [REAL_DIV_REFL, REAL_MUL_RID])

  let mutually_indep_rv ← new_definition
    r"mutually_indep_rv (p:A prob_space) (X:num->A->real) (n:num) <=>
   (!k. k <= n ==> random_variable p (X k)) /\
   (!S f. FINITE S /\ S SUBSET (0..n) /\ ~(S = {})
    ==> prob p (INTERS (IMAGE (\k. {x | x IN prob_carrier p /\
                                         (X:num->A->real) k x = f k}) S)) =
        product S (\k. prob p {x | x IN prob_carrier p /\
                                    X k x = f k}))"

  let bounded_differences ← new_definition
    r"bounded_differences (p:A prob_space) (X:num->A->real)
     (f:A->real) (c:num->real) (n:num) <=>
   (!i. i < n ==> &0 <= c i) /\
   (!i x y. i < n /\ x IN prob_carrier p /\ y IN prob_carrier p /\
            (!j. j < n /\ ~(j = i) ==> (X:num->A->real) j x = X j y)
            ==> abs(f x - f y) <= c i)"

  let POSITIVE_PROB_RV_SIGMA_ATOM ← prove
    r"!p:A prob_space (X:num->A->real) m n x.
     mutually_indep_rv p X (n - 1) /\
     (!k z:A. k < n /\ z IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k z}) /\
     x IN prob_carrier p /\ 1 <= m /\ m <= n /\ 1 <= n
     ==> ~(prob p (sigma_atom (rv_sigma p X m) x) = &0)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_atom (rv_sigma (p:A prob_space) X m) x =
                rv_sigma_atom p X m x") SUBST_ALL_TAC THENL [MATCH_MP_TAC RV_SIGMA_ATOM_EQ THEN ASM_REWRITE_TAC [SIGMA_ALGEBRA_RV_SIGMA], ALL_TAC] THEN SUBGOAL_THEN (← q r"rv_sigma_atom (p:A prob_space) X m x =
   INTERS (IMAGE (\k. {y | y IN prob_carrier p /\
                           (X:num->A->real) k y = X k x}) {k | k < m})") SUBST_ALL_TAC THENL [REWRITE_TAC [rv_sigma_atom, EXTENSION, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [STRIP_TAC THEN X_GEN_TAC (← q r"s:A->bool") THEN REWRITE_TAC [IN_IMAGE, IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], DISCH_TAC THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\
       (X:num->A->real) 0 y = X 0 x}"))) THEN REWRITE_TAC [IN_IMAGE, IN_ELIM_THM] THEN ANTS_TAC THENL [EXISTS_TAC (← q r"0") THEN ASM_ARITH_TAC, SIMP_TAC [IN_ELIM_THM]], X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\
       (X:num->A->real) k y = X k x}"))) THEN REWRITE_TAC [IN_IMAGE, IN_ELIM_THM] THEN ANTS_TAC THENL [EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [], SIMP_TAC [IN_ELIM_THM]]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (INTERS (IMAGE (\k. {y | y IN prob_carrier p /\
    (X:num->A->real) k y = X k x}) {k | k < m})) =
   product {k | k < m} (\k. prob p {y | y IN prob_carrier p /\ X k y = X k x})") SUBST_ALL_TAC THENL [UNDISCH_TAC (← q r"mutually_indep_rv (p:A prob_space) X (n - 1)") THEN REWRITE_TAC [mutually_indep_rv] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [FINITE_NUMSEG_LT] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_NUMSEG] THEN ASM_ARITH_TAC, REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"0") THEN ASM_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < product {k | k < m}
  (\k. prob (p:A prob_space) {y | y IN prob_carrier p /\
       (X:num->A->real) k y = X k x})") MP_TAC THENL [MATCH_MP_TAC PRODUCT_POS_LT THEN REWRITE_TAC [FINITE_NUMSEG_LT, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC])

  let COND_EXP_RV_SIGMA_N ← prove
    r"!p:A prob_space (X:num->A->real) (f:A->real) n x.
     mutually_indep_rv p X (n - 1) /\
     (!k z:A. k < n /\ z IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k z}) /\
     measurable_wrt p (rv_sigma p X n) f /\
     integrable p f /\
     (!k. k < n ==> simple_rv p (X k)) /\
     1 <= n /\ x IN prob_carrier p
     ==> cond_exp p (rv_sigma p X n) f x = f x"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC COND_EXP_SELF THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN ASM_REWRITE_TAC [], MATCH_MP_TAC FINITE_RV_SIGMA THEN ASM_REWRITE_TAC [], MATCH_MP_TAC POSITIVE_PROB_RV_SIGMA_ATOM THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [LE_REFL]])

  let SIGMA_ATOM_RV_SIGMA_0 ← prove
    r"!p:A prob_space X x. x IN prob_carrier p ==>
     sigma_atom (rv_sigma p X 0) x = prob_carrier p"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [RV_SIGMA_TRIVIAL] THEN REWRITE_TAC [sigma_atom, EXTENSION, IN_INTERS, IN_ELIM_THM, IN_INSERT, NOT_IN_EMPTY] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [DISCH_THEN (MP_TAC o (SPEC (← q r"prob_carrier (p:A prob_space)"))) THEN ANTS_TAC THENL [CONJ_TAC THENL [DISJ2_TAC THEN REWRITE_TAC [], ASM_REWRITE_TAC []], REWRITE_TAC []], DISCH_TAC THEN X_GEN_TAC (← q r"t:A->bool") THEN STRIP_TAC THENL [UNDISCH_TAC (← q r"(x:A) IN t") THEN ASM_MESON_TAC [], ASM_MESON_TAC []]])

  let BOUND_FROM_PRODUCT ← prove
    r"!gx ci e p. (gx - ci) * p <= e /\ e <= (gx + ci) * p /\ &0 < p
     ==> --ci <= gx - e / p /\ gx - e / p <= ci"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"gx - ci <= e / p /\ e / p <= gx + ci") MP_TAC THENL [CONJ_TAC THENL [ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC, ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC], REAL_ARITH_TAC])

  let COND_EXP_ITERATED ← prove
    r"!p:A prob_space G H (f:A->real).
     sub_sigma_algebra p G /\ FINITE G /\
     sub_sigma_algebra p H /\ FINITE H /\
     G SUBSET H /\ integrable p f
     ==> !x. x IN prob_carrier p ==>
       cond_exp p G (cond_exp p H f) x = cond_exp p G f x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_exp] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"(\y:A. (if prob p (sigma_atom H y) = &0 then &0
       else expectation p (\y'. (f:A->real) y' * indicator_fn (sigma_atom H y) y') /
            prob p (sigma_atom H y)) *
      indicator_fn (sigma_atom G x) y) =
    (\y. cond_exp p H f y * indicator_fn (sigma_atom G x) y)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, cond_exp], ALL_TAC] THEN MATCH_MP_TAC COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"sigma_atom G (x:A) IN (G:(A->bool)->bool)") MP_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [sub_sigma_algebra], ASM_MESON_TAC [SUBSET]])

  let MUTUALLY_INDEP_RV_MONO ← prove
    r"!p:A prob_space X m n. m <= n /\ mutually_indep_rv p X n
     ==> mutually_indep_rv p X m"
    (REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN REWRITE_TAC [mutually_indep_rv] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"0..m") THEN ASM_REWRITE_TAC [SUBSET_NUMSEG] THEN ASM_ARITH_TAC])

  let INTEGRABLE_SUM_FINITE ← prove
    r"!p:A prob_space (s:B->bool) (f:B->A->real).
     FINITE s /\ (!x. x IN s ==> integrable p (f x))
     ==> integrable p (\w. sum s (\x. f x w))"
    (GEN_TAC THEN SUBGOAL_THEN (← q r"!s:B->bool. FINITE s ==> !f:B->A->real.
    (!x. x IN s ==> integrable p (f x))
    ==> integrable p (\w. sum s (\x. f x w))") (fun th => MESON_TAC [th]) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN SIMP_TAC [SUM_CLAUSES, NOT_IN_EMPTY, INTEGRABLE_CONST] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\w:A. (f:B->A->real) x w) = f x") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [IN_INSERT], FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [IN_INSERT]])

  let EXPECTATION_SUM_FINITE ← prove
    r"!p:A prob_space (s:B->bool) (f:B->A->real).
     FINITE s /\ (!x. x IN s ==> integrable p (f x))
     ==> expectation p (\w. sum s (\x. f x w)) =
         sum s (\x. expectation p (f x))"
    (GEN_TAC THEN SUBGOAL_THEN (← q r"!s:B->bool. FINITE s ==> !f:B->A->real.
    (!x. x IN s ==> integrable p (f x))
    ==> expectation p (\w. sum s (\x. f x w)) =
        sum s (\x. expectation p (f x))") (fun th => MESON_TAC [th]) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL [SIMP_TAC [SUM_CLAUSES, NOT_IN_EMPTY, EXPECTATION_CONST], ALL_TAC] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [SUM_CLAUSES] THEN SUBGOAL_THEN (← q r"expectation p (\w:A. (f:B->A->real) x w + sum s (\x. f x w)) =
     expectation p (\w. f x w) + expectation p (\w. sum s (\x. f x w))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\w:A. (f:B->A->real) x w) = f x") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:B"))) THEN REWRITE_TAC [IN_INSERT], MATCH_MP_TAC INTEGRABLE_SUM_FINITE THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [IN_INSERT]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\w:A. (f:B->A->real) x w) = expectation p (f x)") SUBST1_TAC THENL [AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [IN_INSERT])

  let WITNESS_EXISTS_RV ← prove
    r"!p:A prob_space (X:num->A->real) m (z:A) (v:real).
     mutually_indep_rv p X m /\
     (!k. k < SUC m ==> simple_rv p (X k)) /\
     (!k w:A. k < SUC m /\ w IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k w}) /\
     1 <= m /\
     z IN prob_carrier p /\
     v IN IMAGE (\w. X m w) (prob_carrier p)
     ==> ?w. w IN prob_carrier p /\ (!k. k < m ==> X k w = X k z) /\ X m w = v"
    (REPEAT STRIP_TAC THEN UNDISCH_TAC (← q r"v IN IMAGE (\w:A. (X:num->A->real) m w) (prob_carrier p)") THEN REWRITE_TAC [IN_IMAGE] THEN STRIP_TAC THEN ABBREV_TAC (← q r"ff = \k:num. if k < m then (X:num->A->real) k z else X m x") THEN ABBREV_TAC (← q r"S0 = INTERS (IMAGE (\k:num. {w:A | w IN prob_carrier p /\
    (X:num->A->real) k w = ff k}) (0..m))") THEN SUBGOAL_THEN (← q r"&0 < prob p (S0:A->bool)") ASSUME_TAC THENL [EXPAND_TAC "S0" THEN SUBGOAL_THEN (← q r"prob p (INTERS (IMAGE (\k:num. {w:A | w IN prob_carrier p /\
      (X:num->A->real) k w = ff k}) (0..m))) =
     product (0..m) (\k. prob p {w | w IN prob_carrier p /\ X k w = ff k})") SUBST1_TAC THENL [UNDISCH_TAC (← q r"mutually_indep_rv p (X:num->A->real) m") THEN REWRITE_TAC [mutually_indep_rv] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [FINITE_NUMSEG, SUBSET_REFL, NUMSEG_EMPTY] THEN ASM_ARITH_TAC, MATCH_MP_TAC PRODUCT_POS_LT THEN REWRITE_TAC [FINITE_NUMSEG, IN_NUMSEG] THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN EXPAND_TAC "ff" THEN COND_CASES_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"k:num"), (← q r"z:A")])) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [ASM_ARITH_TAC, SIMP_TAC []], SUBGOAL_THEN (← q r"k = m:num") SUBST_ALL_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m:num"), (← q r"x:A")])) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [ASM_ARITH_TAC, SIMP_TAC []]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"?w:A. w IN S0") MP_TAC THENL [REWRITE_TAC [MEMBER_NOT_EMPTY] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← AP_TERM (← q r"prob (p:A prob_space)") th))) THEN REWRITE_TAC [PROB_EMPTY] THEN UNDISCH_TAC (← q r"&0 < prob p (S0:A->bool)") THEN REAL_ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!k:num. k <= m ==> (w:A) IN prob_carrier p /\
    (X:num->A->real) k w = ff k") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(w:A) IN S0") THEN EXPAND_TAC "S0" THEN REWRITE_TAC [IN_INTERS, FORALL_IN_IMAGE, IN_NUMSEG, IN_ELIM_THM] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN ASM_REWRITE_TAC [LE_0], ALL_TAC] THEN EXISTS_TAC (← q r"w:A") THEN REPEAT CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, SIMP_TAC []], X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"(X:num->A->real) k w = ff (k:num)") THEN EXPAND_TAC "ff" THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"(X:num->A->real) m w = ff (m:num)") THEN EXPAND_TAC "ff" THEN REWRITE_TAC [LT_REFL]])

  -- @@RETURN BEGIN
  return { DOOB_CONCENTRATION, DOOB_CONCENTRATION_TWO_SIDED, rv_sigma,
           SIGMA_ALGEBRA_RV_SIGMA, RV_SIGMA_TRIVIAL, RV_SIGMA_MONO,
           MEASURABLE_WRT_RV_SIGMA, UNIONS_RV_SIGMA, rv_sigma_atom, RV_SIGMA_ATOM_EQ,
           RV_SIGMA_ATOM_IN_SIGMA, RV_SIGMA_UNION_OF_ATOMS, RV_SIGMA_ATOM_IN_EVENTS,
           FINITE_RV_SIGMA_ATOMS, RV_SIGMA_IN_EVENTS, SUB_SIGMA_ALGEBRA_RV_SIGMA,
           FINITE_RV_SIGMA, FILTRATION_RV_SIGMA, COND_EXP_RV_SIGMA_TRIVIAL,
           COND_EXP_SELF, mutually_indep_rv, bounded_differences,
           POSITIVE_PROB_RV_SIGMA_ATOM, COND_EXP_RV_SIGMA_N, SIGMA_ATOM_RV_SIGMA_0,
           BOUND_FROM_PRODUCT, COND_EXP_ITERATED, MUTUALLY_INDEP_RV_MONO,
           INTEGRABLE_SUM_FINITE, EXPECTATION_SUM_FINITE, WITNESS_EXISTS_RV }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 5781 to 6322             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions09 where
  -- @@FIELDS
  FIBER_BOUNDED_DIFF : thm
  COND_EXP_SUM_REPR : thm
  COND_EXP_PRESERVES_BD : thm
  COND_EXP_BOUNDED_VARIATION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions09 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions08 : CharacteristicFunctions08) :
    ExceptT String IO CharacteristicFunctions09 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, MESON_TAC,
        REAL_ARITH_TAC, REAL_FIELD, SELECT_CONV, SET_TAC, .. } := D
  let { ADD_0, ADD_CLAUSES, COND_EXP_INTEGRABLE, COND_EXP_MEASURABLE_WRT, EQ_SYM_EQ,
        EXPECTATION_CMUL, EXPECTATION_EXT, EXPECTATION_INDICATOR, EXTENSION,
        FINITE_NUMSEG, FORALL_IN_IMAGE, FUN_EQ_THM, .. } := D.core1
  let { INTEGRABLE_CMUL, INTEGRABLE_INDICATOR, IN_ELIM_THM, IN_IMAGE, IN_INSERT,
        IN_INTER, IN_INTERS, IN_NUMSEG, LE_REFL, LT, LT_REFL,
        MEASURABLE_WRT_CONSTANT_ON_ATOM, NUMSEG_EMPTY, PROB_SPACE_SIGMA_ALGEBRA,
        PRODUCT_CLAUSES, PRODUCT_EQ, .. } := D.core2
  let { REAL_ABS_MUL, REAL_ABS_REFL, .. } := D.core3
  let { REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_MUL_RID,
        REAL_MUL_RZERO, REAL_MUL_SYM, REAL_SUB_RDISTRIB, SIGMA_ALGEBRA_INTER,
        SIGMA_ATOM_IN_G, .. } := D.core4
  let { SIMPLE_IMAGE, SUBSET, SUBSET_REFL, SUC_SUB1, SUM_ABS_LE, SUM_DELTA, SUM_EQ,
        SUM_EQ_0, SUM_LE, SUM_LMUL, SUM_SUB, cond_exp, indicator_fn, simple_rv,
        sub_sigma_algebra, .. } := D.core5
  let { SIMPLE_PROB_SUM_ONE, .. } := BCharacteristicFunctions01
  let { COND_EXP_ITERATED, COND_EXP_SELF, EXPECTATION_SUM_FINITE, FINITE_RV_SIGMA,
        MUTUALLY_INDEP_RV_MONO, POSITIVE_PROB_RV_SIGMA_ATOM, RV_SIGMA_ATOM_EQ,
        RV_SIGMA_MONO, SUB_SIGMA_ALGEBRA_RV_SIGMA, WITNESS_EXISTS_RV,
        bounded_differences, mutually_indep_rv, rv_sigma, rv_sigma_atom, .. } := BCharacteristicFunctions08
  -- @@SCOPE END

  let FIBER_BOUNDED_DIFF ← prove
    r"!p:A prob_space (X:num->A->real) (f:A->real) (c:num->real) m i x y v.
     bounded_differences p X f c (SUC m) /\
     mutually_indep_rv p X m /\
     (!k. k < SUC m ==> simple_rv p (X k)) /\
     (!k z:A. k < SUC m /\ z IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k z}) /\
     i < m /\ 1 <= m /\
     x IN prob_carrier p /\ y IN prob_carrier p /\
     (!j. j < m /\ ~(j = i) ==> X j x = X j y) /\
     v IN IMAGE (\w. X m w) (prob_carrier p)
     ==> abs(f(@w. w IN prob_carrier p /\ (!k. k < m ==> X k w = X k x) /\ X m w = v) -
             f(@w. w IN prob_carrier p /\ (!k. k < m ==> X k w = X k y) /\ X m w = v)) <= c i"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"wx = @w:A. w IN prob_carrier p /\ (!k. k < m ==>
    (X:num->A->real) k w = X k x) /\ X m w = v") THEN ABBREV_TAC (← q r"wy = @w:A. w IN prob_carrier p /\ (!k. k < m ==>
    (X:num->A->real) k w = X k y) /\ X m w = v") THEN SUBGOAL_THEN (← q r"(wx:A) IN prob_carrier p /\ (!k. k < m ==>
    (X:num->A->real) k wx = X k x) /\ X m wx = v") STRIP_ASSUME_TAC THENL [EXPAND_TAC "wx" THEN CONV_TAC SELECT_CONV THEN MATCH_MP_TAC WITNESS_EXISTS_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(wy:A) IN prob_carrier p /\ (!k. k < m ==>
    (X:num->A->real) k wy = X k y) /\ X m wy = v") STRIP_ASSUME_TAC THENL [EXPAND_TAC "wy" THEN CONV_TAC SELECT_CONV THEN MATCH_MP_TAC WITNESS_EXISTS_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"bounded_differences p (X:num->A->real) (f:A->real) c (SUC m)") THEN REWRITE_TAC [bounded_differences] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"i:num"), (← q r"wx:A"), (← q r"wy:A")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"j:num") THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"j < m:num") THENL [SUBGOAL_THEN (← q r"(X:num->A->real) j wx = X j x") ASSUME_TAC THENL [FIRST_X_ASSUM (fun th => MATCH_MP_TAC th) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(X:num->A->real) j wy = X j y") ASSUME_TAC THENL [FIRST_X_ASSUM (fun th => MATCH_MP_TAC th) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"j = m:num") SUBST_ALL_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC []], SIMP_TAC []])

  let COND_EXP_SUM_REPR ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"1 <= SUC m")
    prove
      r"!p:A prob_space (X:num->A->real) (f:A->real) m (z:A).
       mutually_indep_rv p X m /\
       measurable_wrt p (rv_sigma p X (SUC m)) f /\
       integrable p f /\
       (!k. k < SUC m ==> simple_rv p (X k)) /\
       (!k w:A. k < SUC m /\ w IN prob_carrier p ==>
         &0 < prob p {y | y IN prob_carrier p /\ X k y = X k w}) /\
       1 <= m /\
       z IN prob_carrier p
       ==> expectation p (\w. f w * indicator_fn (sigma_atom (rv_sigma p X m) z) w) /
           prob p (sigma_atom (rv_sigma p X m) z) =
           sum (IMAGE (\w. X m w) (prob_carrier p))
             (\v. f(@w. w IN prob_carrier p /\ (!k. k < m ==> X k w = X k z) /\
                    X m w = v) *
                  prob p {w | w IN prob_carrier p /\ X m w = v})"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"A = sigma_atom (rv_sigma p (X:num->A->real) m) z") THEN ABBREV_TAC (← q r"V = IMAGE (\w:A. (X:num->A->real) m w) (prob_carrier p)") THEN ABBREV_TAC (← q r"fz = \v:real. (f:A->real)(@w. w IN prob_carrier p /\
      (!k. k < m ==> (X:num->A->real) k w = X k z) /\ X m w = v)") THEN ABBREV_TAC (← q r"pv = \v:real. prob p {w:A | w IN prob_carrier p /\
      (X:num->A->real) m w = v}") THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) m) /\
      (!k:num. k < m ==> simple_rv p (X k))") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [UNDISCH_TAC (← q r"!k:num. k < SUC m ==> simple_rv p ((X:num->A->real) k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"m:num"))) THEN REWRITE_TAC [LT] THEN SIMP_TAC [], GEN_TAC THEN DISCH_TAC THEN UNDISCH_TAC (← q r"!k:num. k < SUC m ==> simple_rv p ((X:num->A->real) k)") THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (V:real->bool)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_rv p ((X:num->A->real) m)") THEN DISCH_THEN (fun th => tactic_of do pure (ASSUME_TAC th THEN MP_TAC (← REWRITE_RULE [simple_rv] th))) THEN EXPAND_TAC "V" THEN SIMP_TAC [SIMPLE_IMAGE], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(prob p (A:A->bool) = &0)") ASSUME_TAC THENL [EXPAND_TAC "A" THEN MATCH_MP_TAC POSITIVE_PROB_RV_SIGMA_ATOM THEN EXISTS_TAC (← q r"SUC m") THEN ASM_REWRITE_TAC [SUC_SUB1, r1] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p (rv_sigma p (X:num->A->real) m)") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"A IN rv_sigma p (X:num->A->real) m") MP_TAC THENL [EXPAND_TAC "A" THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN REPEAT CONJ_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], MATCH_MP_TAC FINITE_RV_SIGMA THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [sub_sigma_algebra]], UNDISCH_TAC (← q r"sub_sigma_algebra p (rv_sigma p (X:num->A->real) m)") THEN REWRITE_TAC [sub_sigma_algebra, SUBSET] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"A = {w:A | w IN prob_carrier p /\
      (!k. k < m ==> (X:num->A->real) k w = X k z)}") ASSUME_TAC THENL [EXPAND_TAC "A" THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real)"), (← q r"m:num"), (← q r"z:A")] RV_SIGMA_ATOM_EQ) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"sub_sigma_algebra p (rv_sigma p (X:num->A->real) m)") THEN REWRITE_TAC [sub_sigma_algebra] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [rv_sigma_atom]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!v:real. {w:A | w IN prob_carrier p /\
      (X:num->A->real) m w = v} IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"{w:A | w IN prob_carrier p /\ (X:num->A->real) m w = v} IN
        rv_sigma p X (SUC m)") MP_TAC THENL [REWRITE_TAC [rv_sigma, IN_ELIM_THM] THEN CONJ_TAC THENL [SET_TAC [], REPEAT STRIP_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m:num"))) THEN ASM_SIMP_TAC [LT]], SUBGOAL_THEN (← q r"sub_sigma_algebra p (rv_sigma p (X:num->A->real) (SUC m))") MP_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN ASM_REWRITE_TAC [], REWRITE_TAC [sub_sigma_algebra, SUBSET] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!v:real. v IN V ==>
      prob p (A INTER {w:A | w IN prob_carrier p /\ (X:num->A->real) m w = v}) =
      prob p A * pv v") ASSUME_TAC THENL [X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN ABBREV_TAC (← q r"ff:num->real = \k. if k < m then (X:num->A->real) k z else v") THEN SUBGOAL_THEN (← q r"A INTER {w:A | w IN prob_carrier p /\
        (X:num->A->real) m w = v} =
        INTERS(IMAGE (\k. {w | w IN prob_carrier p /\ X k w = ff k}) (0..m))") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_INTERS, IN_ELIM_THM, FORALL_IN_IMAGE, IN_NUMSEG] THEN X_GEN_TAC (← q r"w:A") THEN EQ_TAC THENL [DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (REWRITE_RULE [IN_ELIM_THM]))) THEN STRIP_TAC THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN UNDISCH_TAC (← q r"(w:A) IN A") THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "ff" THEN ASM_CASES_TAC (← q r"k:num < m") THENL [ASM_SIMP_TAC [], SUBGOAL_THEN (← q r"k:num = m") SUBST1_TAC THENL [UNDISCH_TAC (← q r"k <= m:num") THEN UNDISCH_TAC (← q r"~(k < m:num)") THEN ARITH_TAC, ASM_REWRITE_TAC [LT_REFL]]], DISCH_TAC THEN SUBGOAL_THEN (← q r"(w:A) IN prob_carrier p") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"j:num"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"j < m:num") THEN ARITH_TAC, REWRITE_TAC [IN_ELIM_THM]] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"(\k:num. if k < m then (X:num->A->real) k z else v) = ff") THEN DISCH_THEN (SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC [], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m:num"))) THEN ANTS_TAC THENL [ARITH_TAC, REWRITE_TAC [IN_ELIM_THM]] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"(\k:num. if k < m then (X:num->A->real) k z else v) = ff") THEN DISCH_THEN (SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC [LT_REFL]]], ALL_TAC] THEN UNDISCH_TAC (← q r"mutually_indep_rv p (X:num->A->real) m") THEN REWRITE_TAC [mutually_indep_rv] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"prob p (INTERS (IMAGE (\k. {w:A | w IN prob_carrier p /\
          (X:num->A->real) k w = ff k}) (0..m))) =
         product (0..m) (\k. prob p {w | w IN prob_carrier p /\ X k w = ff k})") SUBST1_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [FINITE_NUMSEG, SUBSET_REFL] THEN REWRITE_TAC [NUMSEG_EMPTY] THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"0..m = m INSERT (0..m-1)") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INSERT, IN_NUMSEG] THEN GEN_TAC THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(m IN 0..m-1)") ASSUME_TAC THENL [REWRITE_TAC [IN_NUMSEG] THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [PRODUCT_CLAUSES, FINITE_NUMSEG] THEN SUBGOAL_THEN (← q r"(ff:num->real) m = v") SUBST1_TAC THENL [EXPAND_TAC "ff" THEN REWRITE_TAC [LT_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"product (0..m-1) (\k. prob p {w:A | w IN prob_carrier p /\
          (X:num->A->real) k w = (ff:num->real) k}) =
         product (0..m-1) (\k. prob p {w | w IN prob_carrier p /\
          X k w = X k z})") SUBST1_TAC THENL [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"w:A") THEN EXPAND_TAC "ff" THEN SUBGOAL_THEN (← q r"k:num < m") (fun th => SIMP_TAC [th]) THEN UNDISCH_TAC (← q r"k <= m - 1") THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"product (0..m-1) (\k. prob p {w:A | w IN prob_carrier p /\
          (X:num->A->real) k w = X k z}) =
         prob p {w | w IN prob_carrier p /\ (!k. k < m ==> X k w = X k z)}") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"{w:A | w IN prob_carrier p /\ (!k. k < m ==> (X:num->A->real) k w = X k z)} =
           INTERS(IMAGE (\k. {w | w IN prob_carrier p /\ X k w = X k z}) (0..m-1))") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTERS, IN_ELIM_THM, FORALL_IN_IMAGE, IN_NUMSEG] THEN X_GEN_TAC (← q r"w:A") THEN EQ_TAC THENL [STRIP_TAC THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC (← q r"k:num <= m - 1") THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, DISCH_TAC THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, REWRITE_TAC [IN_ELIM_THM] THEN SIMP_TAC []], X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"k:num < m") THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, REWRITE_TAC [IN_ELIM_THM] THEN SIMP_TAC []]]], ALL_TAC] THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [FINITE_NUMSEG] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_NUMSEG] THEN GEN_TAC THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, REWRITE_TAC [NUMSEG_EMPTY] THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p {w:A | w IN prob_carrier p /\
        (!k. k < m ==> (X:num->A->real) k w = X k z)} = prob p A") SUBST1_TAC THENL [AP_TERM_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "pv" THEN REWRITE_TAC [REAL_MUL_SYM], ALL_TAC] THEN SUBGOAL_THEN (← q r"!w:A. w IN prob_carrier p ==>
        (f:A->real) w * indicator_fn A w =
        sum V (\v:real. fz v * indicator_fn
          (A INTER {w':A | w' IN prob_carrier p /\
            (X:num->A->real) m w' = v}) w)") ASSUME_TAC THENL [X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN ASM_CASES_TAC (← q r"(w:A) IN A") THENL [UNDISCH_TAC (← q r"A = {w:A | w IN prob_carrier p /\
          (!k. k < m ==> (X:num->A->real) k w = X k z)}") THEN ASM_REWRITE_TAC [REAL_MUL_RID] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(w:A) IN prob_carrier p /\
          (!k. k < m ==> (X:num->A->real) k w = X k z)") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"(w:A) IN A") THEN ASM_REWRITE_TAC [IN_ELIM_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"(X:num->A->real) m w IN V") ASSUME_TAC THENL [EXPAND_TAC "V" THEN REWRITE_TAC [IN_IMAGE] THEN EXISTS_TAC (← q r"w:A") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\v:real. fz v *
          (if w IN A INTER {w':A | w' IN prob_carrier p /\
            (X:num->A->real) m w' = v} then &1 else &0)) =
          (\v. if v = X m w then (fz:real->real) v else &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"v = (X:num->A->real) m w") THENL [ASM_REWRITE_TAC [REAL_MUL_RID], ASM_REWRITE_TAC [REAL_MUL_RZERO]], ALL_TAC] THEN ASM_SIMP_TAC [SUM_DELTA] THEN ABBREV_TAC (← q r"wt:A = @w'. w' IN prob_carrier p /\
          (!k. k < m ==> (X:num->A->real) k w' = X k z) /\ X m w' = X m w") THEN SUBGOAL_THEN (← q r"(wt:A) IN prob_carrier p /\
          (!k. k < m ==> (X:num->A->real) k wt = X k z) /\ X m wt = X m w") STRIP_ASSUME_TAC THENL [EXPAND_TAC "wt" THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC (← q r"w:A") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:A->real) w = fz ((X:num->A->real) m w)") SUBST1_TAC THENL [EXPAND_TAC "fz" THEN REWRITE_TAC [] THEN ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN SUBGOAL_THEN (← q r"(wt:A) IN sigma_atom (rv_sigma p (X:num->A->real)
            (SUC m)) w") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"sigma_atom (rv_sigma p (X:num->A->real) (SUC m)) w =
              rv_sigma_atom p X (SUC m) w") SUBST1_TAC THENL [MATCH_MP_TAC RV_SIGMA_ATOM_EQ THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"sub_sigma_algebra p (rv_sigma p (X:num->A->real)
                  (SUC m))") MP_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN ASM_REWRITE_TAC [], REWRITE_TAC [sub_sigma_algebra] THEN SIMP_TAC []], ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [rv_sigma_atom, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"k:num < m") THENL [ASM_SIMP_TAC [], SUBGOAL_THEN (← q r"k:num = m") SUBST1_TAC THENL [UNDISCH_TAC (← q r"k < SUC m") THEN UNDISCH_TAC (← q r"~(k < m:num)") THEN ARITH_TAC, ASM_REWRITE_TAC []]], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_CONSTANT_ON_ATOM THEN MAP_EVERY EXISTS_TAC [(← q r"p:A prob_space"), (← q r"rv_sigma p (X:num->A->real) (SUC m)")] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN ASM_REWRITE_TAC [], REWRITE_TAC []], UNDISCH_TAC (← q r"A = {w:A | w IN prob_carrier p /\
          (!k. k < m ==> (X:num->A->real) k w = X k z)}") THEN ASM_REWRITE_TAC [REAL_MUL_RZERO] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"~((w:A) IN A INTER {w' | w' IN prob_carrier p /\
          (X:num->A->real) m w' = v})") (fun th => REWRITE_TAC [th, REAL_MUL_RZERO]) THEN REWRITE_TAC [IN_INTER] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\w:A. (f:A->real) w * indicator_fn A w) =
       expectation p (\w. sum V (\v:real. fz v * indicator_fn
         (A INTER {w':A | w' IN prob_carrier p /\
           (X:num->A->real) m w' = v}) w))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN GEN_TAC THEN BETA_TAC THEN UNDISCH_TAC (← q r"!w:A. w IN prob_carrier p ==>
        (f:A->real) w * indicator_fn A w =
        sum V (\v:real. fz v * indicator_fn
          (A INTER {w':A | w' IN prob_carrier p /\
            (X:num->A->real) m w' = v}) w)") THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\w:A. sum V (\v:real. fz v * indicator_fn
         (A INTER {w':A | w' IN prob_carrier p /\
           (X:num->A->real) m w' = v}) w)) =
       sum V (\v. fz v * prob p
         (A INTER {w:A | w IN prob_carrier p /\ X m w = v}))") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"V:real->bool"), (← q r"\v:real. \w:A. (fz:real->real) v * indicator_fn
          (A INTER {w':A | w' IN prob_carrier p /\
            (X:num->A->real) m w' = v}) w")] EXPECTATION_SUM_FINITE) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"A = {w:A | w IN prob_carrier p /\
          (!k. k < m ==> (X:num->A->real) k w = X k z)}") THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN SUBGOAL_THEN (← q r"(\w:A. indicator_fn
          (A INTER {w':A | w' IN prob_carrier p /\
            (X:num->A->real) m w' = x}) w) =
          indicator_fn (A INTER {w' | w' IN prob_carrier p /\ X m w' = x})") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(fz:real->real) u"), (← q r"indicator_fn (A INTER {w':A | w' IN prob_carrier p /\
          (X:num->A->real) m w' = u})")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA], ALL_TAC] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN AP_TERM_TAC THEN MATCH_MP_TAC EXPECTATION_INDICATOR THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum V (\v:real. (fz:real->real) v * prob p
        (A INTER {w:A | w IN prob_carrier p /\ (X:num->A->real) m w = v})) =
       prob p A * sum V (\v. fz v * pv v)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"sum V (\v:real. (fz:real->real) v * prob p
          (A INTER {w:A | w IN prob_carrier p /\
            (X:num->A->real) m w = v})) =
         sum V (\v. fz v * (prob p A * pv v))") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN UNDISCH_TAC (← q r"!v:real. v IN V ==>
          prob p (A INTER {w:A | w IN prob_carrier p /\
            (X:num->A->real) m w = v}) = prob p A * pv v") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"u:real"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum V (\v:real. (fz:real->real) v * (prob p (A:A->bool) * pv v)) =
         sum V (\v. prob p A * (fz v * pv v))") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN REPEAT STRIP_TAC THEN BETA_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [SUM_LMUL], ALL_TAC] THEN SUBGOAL_THEN (← q r"(prob p (A:A->bool) * sum V (\v:real. (fz:real->real) v * pv v)) /
      prob p A = sum V (\v. fz v * pv v)") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(prob p (A:A->bool) = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN EXPAND_TAC "fz" THEN EXPAND_TAC "pv" THEN REWRITE_TAC [])

  let COND_EXP_PRESERVES_BD ← prove
    r"!p:A prob_space (X:num->A->real) (f:A->real) (c:num->real) (m:num).
     mutually_indep_rv p X m /\
     bounded_differences p X f c (SUC m) /\
     measurable_wrt p (rv_sigma p X (SUC m)) f /\
     integrable p f /\
     (!k. k < SUC m ==> simple_rv p (X k)) /\
     (!k z:A. k < SUC m /\ z IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k z}) /\
     1 <= m
     ==> bounded_differences p X (cond_exp p (rv_sigma p X m) f) c m"
    (REWRITE_TAC [bounded_differences] THEN REPEAT STRIP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ABBREV_TAC (← q r"V = IMAGE (\w:A. (X:num->A->real) m w) (prob_carrier p)") THEN ABBREV_TAC (← q r"pv = \v:real. prob p
     {w:A | w IN prob_carrier p /\ (X:num->A->real) m w = v}") THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) m)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (V:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "V" THEN UNDISCH_TAC (← q r"simple_rv p ((X:num->A->real) m)") THEN REWRITE_TAC [simple_rv] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{(X:num->A->real) m x' | x' IN prob_carrier p} =
      IMAGE (\w. X m w) (prob_carrier p)") SUBST_ALL_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(prob p (sigma_atom (rv_sigma p (X:num->A->real) m) x) = &0)") ASSUME_TAC THENL [MATCH_MP_TAC POSITIVE_PROB_RV_SIGMA_ATOM THEN EXISTS_TAC (← q r"SUC m") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC m - 1 = m") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(prob p (sigma_atom (rv_sigma p (X:num->A->real) m) y) = &0)") ASSUME_TAC THENL [MATCH_MP_TAC POSITIVE_PROB_RV_SIGMA_ATOM THEN EXISTS_TAC (← q r"SUC m") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC m - 1 = m") SUBST1_TAC THENL [ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [cond_exp] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"expectation p (\w:A. (f:A->real) w *
        indicator_fn (sigma_atom (rv_sigma p (X:num->A->real) m) x) w) /
      prob p (sigma_atom (rv_sigma p X m) x) =
      sum V (\v. f(@w. w IN prob_carrier p /\ (!k. k < m ==> X k w = X k x) /\
               X m w = v) * pv v)") SUBST1_TAC THENL [EXPAND_TAC "V" THEN EXPAND_TAC "pv" THEN MATCH_MP_TAC COND_EXP_SUM_REPR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\w:A. (f:A->real) w *
        indicator_fn (sigma_atom (rv_sigma p (X:num->A->real) m) y) w) /
      prob p (sigma_atom (rv_sigma p X m) y) =
      sum V (\v. f(@w. w IN prob_carrier p /\ (!k. k < m ==> X k w = X k y) /\
               X m w = v) * pv v)") SUBST1_TAC THENL [EXPAND_TAC "V" THEN EXPAND_TAC "pv" THEN MATCH_MP_TAC COND_EXP_SUM_REPR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"fx = \v:real. (f:A->real)(@w:A. w IN prob_carrier p /\
     (!k. k < m ==> (X:num->A->real) k w = X k x) /\ X m w = v)") THEN ABBREV_TAC (← q r"fy = \v:real. (f:A->real)(@w:A. w IN prob_carrier p /\
     (!k. k < m ==> (X:num->A->real) k w = X k y) /\ X m w = v)") THEN SUBGOAL_THEN (← q r"!v:real. (f:A->real)(@w:A. w IN prob_carrier p /\
     (!k. k < m ==> (X:num->A->real) k w = X k x) /\ X m w = v) = fx v") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN UNDISCH_TAC (← q r"(\v. (f:A->real) (@w. w IN prob_carrier p /\
      (!k. k < m ==> (X:num->A->real) k w = X k x) /\ X m w = v)) =
      (fx:real->real)") THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])), ALL_TAC] THEN SUBGOAL_THEN (← q r"!v:real. (f:A->real)(@w:A. w IN prob_carrier p /\
     (!k. k < m ==> (X:num->A->real) k w = X k y) /\ X m w = v) = fy v") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN UNDISCH_TAC (← q r"(\v. (f:A->real) (@w. w IN prob_carrier p /\
      (!k. k < m ==> (X:num->A->real) k w = X k y) /\ X m w = v)) =
      (fy:real->real)") THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])), ALL_TAC] THEN SUBGOAL_THEN (← q r"sum V (\v:real. fx v * pv v) - sum V (\v. fy v * pv v) =
                 sum V (\v. (fx v - fy v) * pv v)") SUBST1_TAC THENL [REWRITE_TAC [REAL_SUB_RDISTRIB] THEN MATCH_MP_TAC (← GSYM SUM_SUB) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!v:real. v IN V ==> &0 <= pv v") ASSUME_TAC THENL [X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"v:real IN V") THEN EXPAND_TAC "V" THEN REWRITE_TAC [IN_IMAGE] THEN STRIP_TAC THEN EXPAND_TAC "pv" THEN REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m:num"), (← q r"x':A")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum V (\v:real. abs((fx v - fy v) * pv v))") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_ABS_LE THEN ASM_REWRITE_TAC [REAL_LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"!v:real. v IN V ==>
     abs((fx v - fy v) * pv v) <= (c:num->real) i * pv v") ASSUME_TAC THENL [X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(pv (v:real)) = pv v") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [EXPAND_TAC "fx" THEN EXPAND_TAC "fy" THEN MATCH_MP_TAC FIBER_BOUNDED_DIFF THEN ASM_REWRITE_TAC [bounded_differences], ASM_MESON_TAC []], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum (V:real->bool) (\v:real. (c:num->real) i * pv v)") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUM_LMUL] THEN SUBGOAL_THEN (← q r"sum (V:real->bool) (pv:real->real) = &1") SUBST1_TAC THENL [EXPAND_TAC "V" THEN EXPAND_TAC "pv" THEN SUBGOAL_THEN (← q r"(\w:A. (X:num->A->real) m w) = X m") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_PROB_SUM_ONE THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC]])

  let COND_EXP_BOUNDED_VARIATION ← prove
    r"!d. !p:A prob_space (X:num->A->real) (f:A->real) (c:num->real) (i:num)
     (x:A) (y:A).
     mutually_indep_rv p X (SUC i + d - 1) /\
     bounded_differences p X f c (SUC i + d) /\
     measurable_wrt p (rv_sigma p X (SUC i + d)) f /\
     integrable p f /\
     (!k. k < SUC i + d ==> simple_rv p (X k)) /\
     (!k z:A. k < SUC i + d /\ z IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k z}) /\
     x IN prob_carrier p /\
     y IN prob_carrier p /\
     (!k. k < i ==> X k y = X k x)
     ==> abs(cond_exp p (rv_sigma p X (SUC i)) f y -
             cond_exp p (rv_sigma p X (SUC i)) f x) <= c i"
    (INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES, ADD_0] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f y =
                 (f:A->real) y") SUBST1_TAC THENL [MATCH_MP_TAC COND_EXP_SELF THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN ASM_REWRITE_TAC [], MATCH_MP_TAC FINITE_RV_SIGMA THEN ASM_REWRITE_TAC [], MATCH_MP_TAC POSITIVE_PROB_RV_SIGMA_ATOM THEN EXISTS_TAC (← q r"SUC i") THEN ASM_REWRITE_TAC [LE_REFL] THEN CONJ_TAC THENL [MATCH_MP_TAC MUTUALLY_INDEP_RV_MONO THEN EXISTS_TAC (← q r"SUC (i + 0 - 1)") THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f x =
                 (f:A->real) x") SUBST1_TAC THENL [MATCH_MP_TAC COND_EXP_SELF THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN ASM_REWRITE_TAC [], MATCH_MP_TAC FINITE_RV_SIGMA THEN ASM_REWRITE_TAC [], MATCH_MP_TAC POSITIVE_PROB_RV_SIGMA_ATOM THEN EXISTS_TAC (← q r"SUC i") THEN ASM_REWRITE_TAC [LE_REFL] THEN CONJ_TAC THENL [MATCH_MP_TAC MUTUALLY_INDEP_RV_MONO THEN EXISTS_TAC (← q r"SUC (i + 0 - 1)") THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ARITH_TAC]], ALL_TAC] THEN UNDISCH_TAC (← q r"bounded_differences p X (f:A->real) c (SUC i)") THEN REWRITE_TAC [bounded_differences] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"i:num"), (← q r"y:A"), (← q r"x:A")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [LT] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"j < i:num") (fun th => ASM_MESON_TAC [th]) THEN ASM_ARITH_TAC, DISCH_TAC THEN ASM_REWRITE_TAC []], REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"m = SUC i + d") THEN SUBGOAL_THEN (← q r"SUC i + SUC d = SUC m") ASSUME_TAC THENL [EXPAND_TAC "m" THEN ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"g = cond_exp p (rv_sigma p (X:num->A->real) m) f") THEN SUBGOAL_THEN (← q r"!z:A. z IN prob_carrier p ==>
       cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f z =
       cond_exp p (rv_sigma p X (SUC i)) g z") (fun th => ASM_SIMP_TAC [th]) THENL [EXPAND_TAC "g" THEN MATCH_MP_TAC (← GSYM COND_EXP_ITERATED) THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC FINITE_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC FINITE_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC RV_SIGMA_MONO THEN EXPAND_TAC "m" THEN ARITH_TAC], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"g:A->real"), (← q r"c:num->real"), (← q r"i:num"), (← q r"x:A"), (← q r"y:A")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC MUTUALLY_INDEP_RV_MONO THEN EXISTS_TAC (← q r"SUC i + SUC d - 1") THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "m" THEN ARITH_TAC, EXPAND_TAC "g" THEN MATCH_MP_TAC COND_EXP_PRESERVES_BD THEN UNDISCH_TAC (← q r"SUC i + SUC d = SUC m") THEN DISCH_THEN (fun th => tactic_of do pure (ASSUME_TAC (← SYM th))) THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MUTUALLY_INDEP_RV_MONO THEN EXISTS_TAC (← q r"SUC i + SUC d - 1:num") THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "m" THEN ARITH_TAC, EXPAND_TAC "m" THEN ARITH_TAC], EXPAND_TAC "g" THEN MATCH_MP_TAC COND_EXP_MEASURABLE_WRT THEN CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC FINITE_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], EXPAND_TAC "g" THEN MATCH_MP_TAC COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC FINITE_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC], DISCH_TAC THEN ASM_REWRITE_TAC []]])

  -- @@RETURN BEGIN
  return { FIBER_BOUNDED_DIFF, COND_EXP_SUM_REPR, COND_EXP_PRESERVES_BD,
           COND_EXP_BOUNDED_VARIATION }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 6442 to 7148             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions10 where
  -- @@FIELDS
  BOUNDED_DIFFERENCES_DOOB_INCREMENT : thm
  MCDIARMID_INEQUALITY : thm
  MCDIARMID_INEQUALITY_TWO_SIDED : thm
  DOOB_DECOMPOSITION_SUPER : thm
  HAS_REAL_INTEGRAL_STRETCH_UNIV : thm
  FTC_SQUARE_DERIV : thm
  FTC_SQUARE : thm
  ARCTAN_INTEGRAL : thm
  EXP_QUAD_ANTIDERIV : thm
  EXP_NEG_X2_INTEGRABLE : thm
  EXP_NEG_X2_CONTINUOUS : thm
  REALLIM_EXP_NEG : thm
  REALLIM_EXP_NEG_SQ : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions10 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions07 : CharacteristicFunctions07) (BCharacteristicFunctions08 : CharacteristicFunctions08) (BCharacteristicFunctions09 : CharacteristicFunctions09) :
    ExceptT String IO CharacteristicFunctions10 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, NUM_REDUCE_CONV,
        REAL_ARITH, REAL_ARITH_TAC, REAL_DIFFERENTIABLE_TAC, REAL_DIFF_TAC, REAL_FIELD,
        REAL_RAT_REDUCE_CONV, .. } := D
  let { ATN_0, ATN_1, COND_EXP_INTEGRABLE, DIMINDEX_1, DROP_CMUL, ETA_AX,
        EXPECTATION_CMUL, EXPECTATION_INDICATOR, EXPECTATION_MONO, EXTENSION,
        FINITE_NUMSEG, FUN_EQ_THM, HAS_INTEGRAL_AFFINITY, HAS_REAL_DERIVATIVE_ATN,
        HAS_REAL_DERIVATIVE_ATREAL_WITHIN, HAS_REAL_DERIVATIVE_LMUL_ATREAL,
        HAS_REAL_DERIVATIVE_POW_WITHIN, .. } := D.core1
  let { IMAGE_LIFT_UNIV, INTEGRABLE_CMUL, INTEGRABLE_INDICATOR,
        INTEGRABLE_MUL_INDICATOR_FN, IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, IN_UNIV, LE_0,
        LE_REFL, LIFT_CMUL, LT, MARTINGALE_NEG, MEMBER_NOT_EMPTY, MIN,
        PROB_CARRIER_IN_EVENTS, PROB_POSITIVE, PROB_SPACE, REALLIM_AT_POSINFINITY, .. } := D.core2
  let { REAL_ABS_BOUNDS, REAL_ABS_REFL, REAL_ABS_SUB,
        REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE,
        REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON, REAL_EXP_LE_X, REAL_EXP_NEG,
        REAL_EXP_POS_LT, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,
        REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRAL_HAS_REAL_DERIVATIVE,
        REAL_INTEGRAL_NULL, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_LET_TRANS, REAL_LE_INV, REAL_LE_INV2, REAL_LE_LMUL,
        REAL_LE_REFL, REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LT_IMP_NZ, REAL_LT_INV,
        REAL_LT_MUL, REAL_LT_RMUL_EQ, REAL_MUL_LINV, REAL_MUL_RID, REAL_MUL_RINV,
        REAL_MUL_RZERO, REAL_POW_1, REAL_POW_2, REAL_SUB_RZERO, SIGMA_ATOM_IN_G, .. } := D.core4
  let { SIMPLE_RV_NEG, SUBSET, SUM_POS_LT_ALL, SUPERMARTINGALE_NEG_SUBMARTINGALE,
        VECTOR_ADD_RID, VECTOR_MUL_ASSOC, VECTOR_MUL_LID, VECTOR_MUL_RZERO,
        VECTOR_NEG_0, cond_exp, has_real_integral, indicator_fn, martingale, o_DEF,
        real_ge, sub_sigma_algebra, .. } := D.core5
  let { DOOB_DECOMPOSITION, PREDICTABLE_NEG, .. } := BCharacteristicFunctions07
  let { BOUND_FROM_PRODUCT, COND_EXP_ITERATED, COND_EXP_RV_SIGMA_N,
        COND_EXP_RV_SIGMA_TRIVIAL, DOOB_CONCENTRATION, DOOB_CONCENTRATION_TWO_SIDED,
        FILTRATION_RV_SIGMA, FINITE_RV_SIGMA, POSITIVE_PROB_RV_SIGMA_ATOM,
        RV_SIGMA_ATOM_EQ, RV_SIGMA_MONO, SIGMA_ATOM_RV_SIGMA_0,
        SUB_SIGMA_ALGEBRA_RV_SIGMA, bounded_differences, rv_sigma_atom, .. } := BCharacteristicFunctions08
  let { COND_EXP_BOUNDED_VARIATION, .. } := BCharacteristicFunctions09
  -- @@SCOPE END

  let BOUNDED_DIFFERENCES_DOOB_INCREMENT ← prove
    r"!p:A prob_space (X:num->A->real) (f:A->real) (c:num->real) (n:num).
     mutually_indep_rv p X (n - 1) /\
     bounded_differences p X f c n /\
     measurable_wrt p (rv_sigma p X n) f /\
     integrable p f /\
     (!k. k < n ==> simple_rv p (X k)) /\
     (!k z:A. k < n /\ z IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k z}) /\
     1 <= n
     ==> !i. i < n ==>
           !x. x IN prob_carrier p ==>
             --(c i) <= cond_exp p (rv_sigma p X (SUC i)) f x -
                        cond_exp p (rv_sigma p X i) f x /\
             cond_exp p (rv_sigma p X (SUC i)) f x -
                        cond_exp p (rv_sigma p X i) f x <= c i"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs(cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f x -
    cond_exp p (rv_sigma p X i) f x) <= (c:num->real) i") (fun th => tactic_of do pure (ACCEPT_TAC (← REWRITE_RULE [REAL_ABS_BOUNDS] th))) THEN SUBGOAL_THEN (← q r"!k. k <= n ==>
    sub_sigma_algebra p (rv_sigma (p:A prob_space) (X:num->A->real) k) /\
    FINITE (rv_sigma p X k)") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_RV_SIGMA, MATCH_MP_TAC FINITE_RV_SIGMA] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"rv_sigma (p:A prob_space) (X:num->A->real) i SUBSET
    rv_sigma p X (SUC i)") ASSUME_TAC THENL [MATCH_MP_TAC RV_SIGMA_MONO THEN ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"g = cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f") THEN ABBREV_TAC (← q r"A = sigma_atom (rv_sigma p (X:num->A->real) i) x") THEN SUBGOAL_THEN (← q r"~(prob p (A:A->bool) = &0)") ASSUME_TAC THENL [ASM_CASES_TAC (← q r"i = 0") THENL [SUBGOAL_THEN (← q r"(A:A->bool) = prob_carrier p") SUBST1_TAC THENL [UNDISCH_TAC (← q r"sigma_atom (rv_sigma p (X:num->A->real) i) x = A") THEN UNDISCH_TAC (← q r"i = 0") THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC SIGMA_ATOM_RV_SIGMA_0 THEN ASM_REWRITE_TAC [], REWRITE_TAC [PROB_SPACE] THEN CONV_TAC REAL_RAT_REDUCE_CONV], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"i:num"), (← q r"n:num"), (← q r"x:A")] POSITIVE_PROB_RV_SIGMA_ATOM) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN UNDISCH_TAC (← q r"~(i = 0)") THEN ARITH_TAC, SIMP_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"cond_exp p (rv_sigma p (X:num->A->real) i) f x =
     cond_exp p (rv_sigma p X i) g x") SUBST1_TAC THENL [UNDISCH_TAC (← q r"cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f = g") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"rv_sigma p (X:num->A->real) i"), (← q r"rv_sigma p (X:num->A->real) (SUC i)"), (← q r"f:A->real")] COND_EXP_ITERATED) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"!k:num. k <= n ==> sub_sigma_algebra p (rv_sigma p (X:num->A->real) k) /\ FINITE (rv_sigma p X k)") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN ARITH_TAC, SIMP_TAC []], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN ARITH_TAC, SIMP_TAC []], FIRST_ASSUM (MP_TAC o (SPEC (← q r"SUC i"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN ARITH_TAC, SIMP_TAC []], FIRST_ASSUM (MP_TAC o (SPEC (← q r"SUC i"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN ARITH_TAC, SIMP_TAC []]], DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ONCE_REWRITE_TAC [cond_exp] THEN ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"e = expectation p (\y:A. (g:A->real) y * indicator_fn (A:A->bool) y)") THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_CASES_TAC (← q r"i = 0") THENL [SUBGOAL_THEN (← q r"(A:A->bool) = prob_carrier p") SUBST1_TAC THENL [UNDISCH_TAC (← q r"sigma_atom (rv_sigma p (X:num->A->real) i) x = A") THEN UNDISCH_TAC (← q r"i = 0") THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC SIGMA_ATOM_RV_SIGMA_0 THEN ASM_REWRITE_TAC [], REWRITE_TAC [PROB_CARRIER_IN_EVENTS]], SUBGOAL_THEN (← q r"A IN rv_sigma p (X:num->A->real) i") MP_TAC THENL [UNDISCH_TAC (← q r"sigma_atom (rv_sigma p (X:num->A->real) i) x = A") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN UNDISCH_TAC (← q r"!k:num. k <= n ==> sub_sigma_algebra p (rv_sigma p (X:num->A->real) k) /\ FINITE (rv_sigma p X k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN ASM_MESON_TAC [sub_sigma_algebra], UNDISCH_TAC (← q r"!k:num. k <= n ==> sub_sigma_algebra p (rv_sigma p (X:num->A->real) k) /\ FINITE (rv_sigma p X k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"sub_sigma_algebra p (rv_sigma p (X:num->A->real) i)") THEN REWRITE_TAC [sub_sigma_algebra, SUBSET] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < prob p (A:A->bool)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"A:A->bool")] PROB_POSITIVE) THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"~(prob p (A:A->bool) = &0)") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (g:A->real)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f = g") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"!k:num. k <= n ==> sub_sigma_algebra p (rv_sigma p (X:num->A->real) k) /\ FINITE (rv_sigma p X k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC i"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN ARITH_TAC, SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y:A. y IN A ==>
    abs((g:A->real) y - g x) <= (c:num->real) i") ASSUME_TAC THENL [X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(y:A) IN prob_carrier p /\
     (!k. k < i ==> (X:num->A->real) k y = X k x)") STRIP_ASSUME_TAC THENL [ASM_CASES_TAC (← q r"i = 0") THENL [UNDISCH_TAC (← q r"(y:A) IN A") THEN SUBGOAL_THEN (← q r"(A:A->bool) = prob_carrier p") SUBST1_TAC THENL [UNDISCH_TAC (← q r"sigma_atom (rv_sigma p (X:num->A->real) i) x = A") THEN UNDISCH_TAC (← q r"i = 0") THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC SIGMA_ATOM_RV_SIGMA_0 THEN ASM_REWRITE_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN ASM_REWRITE_TAC [LT]], UNDISCH_TAC (← q r"(y:A) IN A") THEN UNDISCH_TAC (← q r"sigma_atom (rv_sigma p (X:num->A->real) i) x = A") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"i:num"), (← q r"x:A")] RV_SIGMA_ATOM_EQ) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"!k:num. k <= n ==> sub_sigma_algebra p (rv_sigma p (X:num->A->real) k) /\ FINITE (rv_sigma p X k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"i < n:num") THEN ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN ASM_MESON_TAC [sub_sigma_algebra], DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [rv_sigma_atom, IN_ELIM_THM]]], ALL_TAC] THEN ASM_CASES_TAC (← q r"SUC i = n:num") THENL [SUBGOAL_THEN (← q r"!w:A. w IN prob_carrier p ==> (g:A->real) w = (f:A->real) w") ASSUME_TAC THENL [X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f = g") THEN UNDISCH_TAC (← q r"SUC i = n:num") THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"f:A->real"), (← q r"n:num"), (← q r"w:A")] COND_EXP_RV_SIGMA_N) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [] THEN ONCE_REWRITE_TAC [REAL_ABS_SUB] THEN UNDISCH_TAC (← q r"bounded_differences p (X:num->A->real) (f:A->real) c n") THEN REWRITE_TAC [bounded_differences] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"i:num"), (← q r"x:A"), (← q r"y:A")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN GEN_TAC THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN UNDISCH_TAC (← q r"!k:num. k < i ==> (X:num->A->real) k y = X k x") THEN DISCH_THEN MATCH_MP_TAC THEN UNDISCH_TAC (← q r"SUC i = n:num") THEN UNDISCH_TAC (← q r"j < n:num") THEN UNDISCH_TAC (← q r"~(j = i:num)") THEN ARITH_TAC, REWRITE_TAC [(← GSYM REAL_ABS_SUB)]], UNDISCH_TAC (← q r"cond_exp p (rv_sigma p (X:num->A->real) (SUC i)) f = g") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN SUBGOAL_THEN (← q r"?d. SUC i + d = n:num /\ 1 <= d") STRIP_ASSUME_TAC THENL [EXISTS_TAC (← q r"n - SUC i") THEN UNDISCH_TAC (← q r"i < n:num") THEN UNDISCH_TAC (← q r"~(SUC i = n:num)") THEN ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"d:num"), (← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"f:A->real"), (← q r"c:num->real"), (← q r"i:num"), (← q r"x:A"), (← q r"y:A")] COND_EXP_BOUNDED_VARIATION) THEN SUBGOAL_THEN (← q r"SUC i + d - 1 = n - 1:num") (fun th => REWRITE_TAC [th]) THENL [UNDISCH_TAC (← q r"SUC i + d = n:num") THEN UNDISCH_TAC (← q r"1 <= d:num") THEN ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN UNDISCH_TAC (← q r"!k:num. k < i ==> (X:num->A->real) k y = X k x") THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [REAL_ABS_BOUNDS] THEN MATCH_MP_TAC BOUND_FROM_PRODUCT THEN UNDISCH_TAC (← q r"expectation p (\y:A. (g:A->real) y * indicator_fn (A:A->bool) y) = e") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"((g:A->real) x - (c:num->real) i) * prob p (A:A->bool) =
      expectation p (\y:A. ((g:A->real) x - (c:num->real) i) *
        indicator_fn (A:A->bool) y)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"expectation p (\y:A. ((g:A->real) x - (c:num->real) i) *
        indicator_fn (A:A->bool) y) =
       ((g:A->real) x - (c:num->real) i) *
       expectation p (indicator_fn (A:A->bool))") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC EXPECTATION_CMUL THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], AP_TERM_TAC THEN MATCH_MP_TAC EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"!y:A. y IN A ==> abs((g:A->real) y - g x) <= (c:num->real) i") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"w:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL]]], SUBGOAL_THEN (← q r"((g:A->real) x + (c:num->real) i) * prob p (A:A->bool) =
      expectation p (\y:A. ((g:A->real) x + (c:num->real) i) *
        indicator_fn (A:A->bool) y)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"expectation p (\y:A. ((g:A->real) x + (c:num->real) i) *
        indicator_fn (A:A->bool) y) =
       ((g:A->real) x + (c:num->real) i) *
       expectation p (indicator_fn (A:A->bool))") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC EXPECTATION_CMUL THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], AP_TERM_TAC THEN MATCH_MP_TAC EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"!y:A. y IN A ==> abs((g:A->real) y - g x) <= (c:num->real) i") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"w:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL]]], ASM_REWRITE_TAC []])

  let MCDIARMID_INEQUALITY ← prove
    r"!p:A prob_space (X:num->A->real) (f:A->real) (c:num->real) (n:num) (t:real).
     mutually_indep_rv p X (n - 1) /\
     bounded_differences p X f c n /\
     measurable_wrt p (rv_sigma p X n) f /\
     integrable p f /\
     (!k. k < n ==> simple_rv p (X k)) /\
     (!k z:A. k < n /\ z IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k z}) /\
     1 <= n /\
     (!i. i < n ==> &0 < c i) /\
     &0 < t
     ==> prob p {x | x IN prob_carrier p /\
                     f x - expectation p f >= t} <=
         exp(--(&2 * t pow 2 /
                sum(0..n-1) (\i. (&2 * c i) pow 2)))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
   cond_exp p (rv_sigma p (X:num->A->real) n) f x = f x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC COND_EXP_RV_SIGMA_N THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
   cond_exp p (rv_sigma p (X:num->A->real) 0) f x = expectation p f") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC COND_EXP_RV_SIGMA_TRIVIAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x - expectation p f >= t} =
   {x | x IN prob_carrier p /\
        cond_exp p (rv_sigma p (X:num->A->real) n) f x -
        cond_exp p (rv_sigma p X 0) f x >= t}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN ASM_CASES_TAC (← q r"(y:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"rv_sigma (p:A prob_space) (X:num->A->real) n =
                rv_sigma p X (MIN n n) /\
                rv_sigma p X 0 = rv_sigma p X (MIN 0 n)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [MIN, LE_REFL, LE_0], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(\k:num. rv_sigma p (X:num->A->real) (MIN k n))"), (← q r"f:A->real"), (← q r"(\i:num. --((c:num->real) i))"), (← q r"c:num->real"), (← q r"t:real"), (← q r"n - 1")] DOOB_CONCENTRATION) THEN BETA_TAC THEN SUBGOAL_THEN (← q r"SUC (n - 1) = n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!i:num. (c:num->real) i - --c i = &2 * c i") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [MIN, LE_REFL, LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\k. rv_sigma (p:A prob_space) (X:num->A->real)
        (if k <= n then k else n)) =
      (\k. rv_sigma p X (MIN k (SUC (n - 1))))") SUBST1_TAC THENL [ASM_REWRITE_TAC [FUN_EQ_THM, MIN], ALL_TAC] THEN MATCH_MP_TAC FILTRATION_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [GEN_TAC THEN COND_CASES_TAC THENL [MATCH_MP_TAC FINITE_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC FINITE_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(if SUC i <= n then SUC i else n) = SUC i") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(if (i:num) <= n then i else n) = i") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"f:A->real"), (← q r"c:num->real"), (← q r"n:num")] BOUNDED_DIFFERENCES_DOOB_INCREMENT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:A"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < (c:num->real) i") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REAL_ARITH_TAC], MATCH_MP_TAC SUM_POS_LT_ALL THEN REWRITE_TAC [FINITE_NUMSEG] THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_NUMSEG] THEN EXISTS_TAC (← q r"0") THEN ASM_ARITH_TAC, REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN (CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]])

  let MCDIARMID_INEQUALITY_TWO_SIDED ← prove
    r"!p:A prob_space (X:num->A->real) (f:A->real) (c:num->real) (n:num) (t:real).
     mutually_indep_rv p X (n - 1) /\
     bounded_differences p X f c n /\
     measurable_wrt p (rv_sigma p X n) f /\
     integrable p f /\
     (!k. k < n ==> simple_rv p (X k)) /\
     (!k z:A. k < n /\ z IN prob_carrier p ==>
       &0 < prob p {y | y IN prob_carrier p /\ X k y = X k z}) /\
     1 <= n /\
     (!i. i < n ==> &0 < c i) /\
     &0 < t
     ==> prob p {x | x IN prob_carrier p /\
                     abs(f x - expectation p f) >= t} <=
         &2 * exp(--(&2 * t pow 2 /
                     sum(0..n-1) (\i. (&2 * c i) pow 2)))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
   cond_exp p (rv_sigma p (X:num->A->real) n) f x = f x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC COND_EXP_RV_SIGMA_N THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
   cond_exp p (rv_sigma p (X:num->A->real) 0) f x = expectation p f") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC COND_EXP_RV_SIGMA_TRIVIAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ abs(f x - expectation p f) >= t} =
     {x | x IN prob_carrier p /\
          abs(cond_exp p (rv_sigma p (X:num->A->real) n) f x -
              cond_exp p (rv_sigma p X 0) f x) >= t}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN ASM_CASES_TAC (← q r"(y:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"rv_sigma (p:A prob_space) (X:num->A->real) n =
                rv_sigma p X (MIN n n) /\
                rv_sigma p X 0 = rv_sigma p X (MIN 0 n)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [MIN, LE_REFL, LE_0], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(\k:num. rv_sigma p (X:num->A->real) (MIN k n))"), (← q r"f:A->real"), (← q r"(\i:num. --((c:num->real) i))"), (← q r"c:num->real"), (← q r"t:real"), (← q r"n - 1")] DOOB_CONCENTRATION_TWO_SIDED) THEN BETA_TAC THEN SUBGOAL_THEN (← q r"SUC (n - 1) = n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!i:num. (c:num->real) i - --c i = &2 * c i") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [MIN, LE_REFL, LE_0] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\k. rv_sigma (p:A prob_space) (X:num->A->real)
        (if k <= n then k else n)) =
      (\k. rv_sigma p X (MIN k (SUC (n - 1))))") SUBST1_TAC THENL [ASM_REWRITE_TAC [FUN_EQ_THM, MIN], ALL_TAC] THEN MATCH_MP_TAC FILTRATION_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [GEN_TAC THEN COND_CASES_TAC THENL [MATCH_MP_TAC FINITE_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC FINITE_RV_SIGMA THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(if SUC i <= n then SUC i else n) = SUC i") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(if (i:num) <= n then i else n) = i") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"f:A->real"), (← q r"c:num->real"), (← q r"n:num")] BOUNDED_DIFFERENCES_DOOB_INCREMENT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:A"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < (c:num->real) i") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REAL_ARITH_TAC], MATCH_MP_TAC SUM_POS_LT_ALL THEN REWRITE_TAC [FINITE_NUMSEG] THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_NUMSEG] THEN EXISTS_TAC (← q r"0") THEN ASM_ARITH_TAC, REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN (CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]])

  let DOOB_DECOMPOSITION_SUPER ← prove
    r"!p:A prob_space FF X.
     supermartingale p FF X /\
     (!n. FINITE (FF n)) /\
     (!n. simple_rv p (X n))
     ==> ?M A. martingale p FF M /\
               predictable p FF A /\
               (!x. x IN prob_carrier p ==> A 0 x = &0) /\
               (!n x. x IN prob_carrier p /\
                      ~(prob p (sigma_atom (FF n) x) = &0)
                      ==> A (SUC n) x <= A n x) /\
               (!n x. x IN prob_carrier p ==> X n x = M n x + A n x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"submartingale (p:A prob_space) FF (\n x. --((X:num->A->real) n x)) /\
    (!n. FINITE ((FF:num->(A->bool)->bool) n)) /\
    (!n. simple_rv (p:A prob_space) ((\n x. --((X:num->A->real) n x)) n))") (MP_TAC o (MATCH_MP DOOB_DECOMPOSITION)) THENL [CONV_TAC (DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SUPERMARTINGALE_NEG_SUBMARTINGALE THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_NEG THEN ASM_REWRITE_TAC [ETA_AX]], ALL_TAC] THEN REWRITE_TAC [] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M':num->A->real") (X_CHOOSE_THEN (← q r"A':num->A->real") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"\n (x:A). --((M':num->A->real) n x)") THEN EXISTS_TAC (← q r"\n (x:A). --((A':num->A->real) n x)") THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC MARTINGALE_NEG THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [martingale], ALL_TAC] THEN MATCH_MP_TAC PREDICTABLE_NEG THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(A':num->A->real) n x <= A' (SUC n) x") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC], REPEAT STRIP_TAC THEN UNDISCH_TAC (← q r"!n x:A. x IN prob_carrier (p:A prob_space) ==> --((X:num->A->real) n x) = (M':num->A->real) n x + (A':num->A->real) n x") THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n:num"), (← q r"x:A")])) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC])

  let HAS_REAL_INTEGRAL_STRETCH_UNIV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < m ==> abs m = m")
    prove
      r"!(f:real->real) i m.
        (f has_real_integral i) (:real) /\ &0 < m
        ==> ((\x. f(m * x)) has_real_integral inv(m) * i) (:real)"
      (REPEAT GEN_TAC THEN REWRITE_TAC [has_real_integral, o_DEF, IMAGE_LIFT_UNIV] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\v:real^1. lift((f:real->real)(drop v))"), (← q r"lift(i:real)"), (← q r"(:real^1)"), (← q r"m:real"), (← q r"vec 0:real^1")] HAS_INTEGRAL_AFFINITY) THEN ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ASM_REAL_ARITH_TAC], ALL_TAC] THEN REWRITE_TAC [VECTOR_ADD_RID, VECTOR_MUL_RZERO, VECTOR_NEG_0, DIMINDEX_1, REAL_POW_1, DROP_CMUL, LIFT_CMUL] THEN ASM_SIMP_TAC [r1] THEN SUBGOAL_THEN (← q r"IMAGE (\v:real^1. inv m % v) (:real^1) = (:real^1)") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN EXISTS_TAC (← q r"m % (x:real^1)") THEN REWRITE_TAC [VECTOR_MUL_ASSOC] THEN ASM_SIMP_TAC [REAL_MUL_LINV, REAL_LT_IMP_NZ, VECTOR_MUL_LID], ASM_REWRITE_TAC []])

  let FTC_SQUARE_DERIV ← prove
    r"!f a b.
     f real_continuous_on real_interval[a,b]
     ==> !x. x IN real_interval[a,b]
         ==> ((\u. real_integral (real_interval[a,u]) f pow 2)
              has_real_derivative
              (&2 * real_integral (real_interval[a,x]) f * f x))
             (atreal x within real_interval[a,b])"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"a:real"), (← q r"b:real")] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← ISPEC (← q r"2") (← MATCH_MP HAS_REAL_DERIVATIVE_POW_WITHIN th)))) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_POW_1])

  let FTC_SQUARE ← prove
    r"!f a b. f real_continuous_on real_interval[a,b] /\ a <= b
   ==> real_integral (real_interval[a,b]) f pow 2 =
       real_integral (real_interval[a,b])
         (\x. &2 * real_integral (real_interval[a,x]) f * f x)"
    (REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"real_integral (real_interval[a,b]) (f:real->real) pow 2 =
    real_integral (real_interval[a,b]) f pow 2 -
    real_integral (real_interval[a,a]) f pow 2") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"real_integral (real_interval[a,a]) (f:real->real) = &0") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_NULL THEN REWRITE_TAC [REAL_LE_REFL], REWRITE_TAC [] THEN REAL_ARITH_TAC], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\u:real. real_integral (real_interval[a,u]) (f:real->real) pow 2"), (← q r"\x:real. &2 * real_integral (real_interval[a,x]) (f:real->real) * f x"), (← q r"a:real"), (← q r"b:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"a:real"), (← q r"b:real")] FTC_SQUARE_DERIV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:real"))) THEN ASM_REWRITE_TAC [], SIMP_TAC []])

  let ARCTAN_INTEGRAL ← prove
    r"((\t. inv(&1 + t pow 2)) has_real_integral (pi / &4))
   (real_interval [&0, &1])"
    (SUBGOAL_THEN (← q r"pi / &4 = atn(&1) - atn(&0)") SUBST1_TAC THENL [REWRITE_TAC [ATN_1, ATN_0] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REWRITE_TAC [HAS_REAL_DERIVATIVE_ATN])

  let EXP_QUAD_ANTIDERIV ← prove
    r"!c a b. &0 < c /\ a <= b
   ==> ((\x. x * exp(--(c * x pow 2)))
        has_real_integral
        (inv(&2 * c) * (exp(--(c * a pow 2)) - exp(--(c * b pow 2)))))
       (real_interval[a,b])"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"inv(&2 * c) * (exp(--(c * a pow 2)) - exp(--(c * b pow 2))) =
     (--inv(&2 * c) * exp(--(c * b pow 2))) -
     (--inv(&2 * c) * exp(--(c * a pow 2)))") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN SUBGOAL_THEN (← q r"~(&2 * c = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"x * exp(--(c * x pow 2)) =
     --inv(&2 * c) * (--(c * &2 * x) * exp(--(c * x pow 2)))") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(&2 * c = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_POW_1, REAL_MUL_RID] THEN REAL_ARITH_TAC)

  let EXP_NEG_X2_INTEGRABLE ← prove
    r"!a b. (\x. exp(--(x pow 2))) real_integrable_on real_interval[a,b]"
    (REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC)

  let EXP_NEG_X2_CONTINUOUS ← prove
    r"(\x. exp(--(x pow 2))) real_continuous_on real_interval[a,b]"
    (MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC)

  let REALLIM_EXP_NEG ← prove
    r"((\x. exp(--x)) ---> &0) at_posinfinity"
    (REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"inv(e) + &1") THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN REWRITE_TAC [REAL_SUB_RZERO, REAL_EXP_NEG] THEN SUBGOAL_THEN (← q r"abs(inv(exp x)) = inv(exp x)") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(e)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(e) + &1") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(inv(e) + &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&1 + x)") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"&1 + x"), (← q r"exp x")] REAL_LE_INV2) THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"x:real") REAL_EXP_LE_X) THEN REAL_ARITH_TAC], SIMP_TAC []], MP_TAC (← ISPECL [(← q r"inv(e) + &1"), (← q r"&1 + x")] REAL_LE_INV2) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, SIMP_TAC []]], SUBGOAL_THEN (← q r"inv(inv e + &1) * (inv e + &1) = &1") ASSUME_TAC THENL [MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"e * inv e = &1") ASSUME_TAC THENL [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(inv e + &1) * (inv e + &1) < e * (inv e + &1)") MP_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ASM_SIMP_TAC [REAL_LT_RMUL_EQ]]])

  let REALLIM_EXP_NEG_SQ ← prove
    r"((\x. exp(--(x pow 2))) ---> &0) at_posinfinity"
    (REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"e:real") (← REWRITE_RULE [REALLIM_AT_POSINFINITY] REALLIM_EXP_NEG)) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:real") ASSUME_TAC) THEN EXISTS_TAC (← q r"max (&1) N") THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"y pow 2 >= N") ASSUME_TAC THENL [REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"y:real") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_POW_2] THEN MP_TAC (← ISPECL [(← q r"y:real"), (← q r"&1"), (← q r"y:real")] REAL_LE_LMUL) THEN REWRITE_TAC [REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC], ASM_MESON_TAC []])

  -- @@RETURN BEGIN
  return { BOUNDED_DIFFERENCES_DOOB_INCREMENT, MCDIARMID_INEQUALITY,
           MCDIARMID_INEQUALITY_TWO_SIDED, DOOB_DECOMPOSITION_SUPER,
           HAS_REAL_INTEGRAL_STRETCH_UNIV, FTC_SQUARE_DERIV, FTC_SQUARE, ARCTAN_INTEGRAL,
           EXP_QUAD_ANTIDERIV, EXP_NEG_X2_INTEGRABLE, EXP_NEG_X2_CONTINUOUS,
           REALLIM_EXP_NEG, REALLIM_EXP_NEG_SQ }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 7170 to 7823             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions11 where
  -- @@FIELDS
  INTEGRAND_BOUND : thm
  H_LIMIT_ZERO : thm
  GAUSS_SUBSTITUTION : thm
  INNER_X_INTEGRAL : thm
  LIFT_ZERO : thm
  REAL_INTEGRAL_REFL : thm
  EXP_NEG_ADD : thm
  IMAGE_LIFT_REAL_INTERVAL : thm
  LIFT_DROP_FSTCART : thm
  LIFT_DROP_SNDCART : thm
  LIFT_EXP_DROP_CONTINUOUS : thm
  EXP_NEG_SQ_REAL_CONTINUOUS : thm
  INNER_INTEGRAND_INTEGRABLE : thm
  OUTER_INTEGRAND_INTEGRABLE : thm
  GAUSS_INTEGRAL_DERIV : thm
  GAUSS_SQ_FTC : thm
  GAUSS_INNER_REWRITE : thm
  INNER_VEC_CONV : thm
  OUTER_VEC_CONV : thm
  GAUSS_2D_CONTINUOUS : thm
  INTEGRAND_SUM_EQ_INV : thm
  H_INTEGRAND_INTEGRABLE : thm
  J_OUTER_INTEGRAND_INTEGRABLE : thm
  J_EQUALS_OUTER : thm
  H_PLUS_J : thm
  IB_NONNEG : thm
  IB_SQ_EQ : thm
  HB_NONNEG : thm
  SQRT_PI_HALF_SQ : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions11 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions10 : CharacteristicFunctions10) :
    ExceptT String IO CharacteristicFunctions11 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH,
        REAL_ARITH_TAC, REAL_DIFFERENTIABLE_TAC, REAL_DIFF_TAC, REAL_FIELD, REAL_RING, .. } := D
  let { ARITH, CONTINUOUS_ON_ADD, CONTINUOUS_ON_CMUL, CONTINUOUS_ON_COMPOSE,
        CONTINUOUS_ON_CONST, CONTINUOUS_ON_LIFT_POW, CONTINUOUS_ON_MUL,
        CONTINUOUS_ON_NEG, CONTINUOUS_ON_SUBSET, COUNTABLE_EMPTY, DIFF_EMPTY, DROP_EQ,
        DROP_VEC, EVENTUALLY_AT_POSINFINITY, FORALL_IN_IMAGE, FSTCART_PASTECART,
        FUN_EQ_THM, HAS_INTEGRAL_EQ, HAS_INTEGRAL_REFL, HAS_REAL_DERIVATIVE_MUL_WITHIN,
        HAS_REAL_INTEGRAL_EQ, HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_SUBSTITUTION, .. } := D.core1
  let { IMAGE_I, IMAGE_LIFT_REAL_INTERVAL, IMAGE_LIFT_UNIV, IMAGE_o,
        INTEGRABLE_INTEGRAL, INTEGRAL_SWAP_CONTINUOUS, INTEGRAL_UNIQUE, IN_INTERVAL_1,
        IN_REAL_INTERVAL, I_THM, LIFT_ADD, LIFT_CMUL, LIFT_DROP, LIFT_EQ, LIFT_NEG,
        LINEAR_CONTINUOUS_ON, LINEAR_FSTCART, LINEAR_SNDCART, PI_POS, .. } := D.core2
  let { REALLIM_NULL_COMPARISON, REAL_ABS_REFL, REAL_CONTINUOUS_ON,
        REAL_CONTINUOUS_ON_EXP, REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE,
        REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON, REAL_EXP_0, REAL_EXP_ADD,
        REAL_EXP_MONO_LE, REAL_EXP_POS_LT, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,
        REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRAL, REAL_INTEGRAL_0, REAL_INTEGRAL_ADD,
        REAL_INTEGRAL_HAS_REAL_DERIVATIVE, REAL_INTEGRAL_POS, .. } := D.core3
  let { REAL_INTEGRAL_UBOUND, REAL_INTEGRAL_UNIQUE, REAL_INTERVAL_INTERVAL,
        REAL_INV_LE_1, REAL_LE_INV, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_NEG2,
        REAL_LE_POW_2, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LT_IMP_NZ,
        REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_NEG_0, REAL_POW_2,
        REAL_POW_DIV, REAL_POW_MUL, REAL_POW_ZERO, REAL_SUB_RZERO, .. } := D.core4
  let { SNDCART_PASTECART, SQRT_POW_2, SUBSET, SUBSET_UNIV, has_real_integral,
        integrable_on, o_THM, real_integrable_on, .. } := D.core5
  let { ARCTAN_INTEGRAL, EXP_NEG_X2_INTEGRABLE, EXP_QUAD_ANTIDERIV, REALLIM_EXP_NEG_SQ, .. } := BCharacteristicFunctions10
  -- @@SCOPE END

  let INTEGRAND_BOUND ← prove
    r"!B t. &0 <= t /\ t <= &1
    ==> exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2) <=
        exp(--(B pow 2))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(B pow 2)) * inv(&1 + t pow 2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_EXP_MONO_LE, REAL_LE_NEG2] THEN MP_TAC (← SPEC (← q r"&1 + (t:real) pow 2") (← SPEC (← q r"&1") (← SPEC (← q r"(B:real) pow 2") REAL_LE_LMUL))) THEN REWRITE_TAC [REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_POW_2], MP_TAC (← SPEC (← q r"t:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC], MATCH_MP_TAC REAL_LE_INV THEN MP_TAC (← SPEC (← q r"t:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC], MP_TAC (← SPEC (← q r"&1") (← SPEC (← q r"inv(&1 + (t:real) pow 2)") (← SPEC (← q r"exp(--((B:real) pow 2))") REAL_LE_LMUL))) THEN REWRITE_TAC [REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], MATCH_MP_TAC REAL_INV_LE_1 THEN MP_TAC (← SPEC (← q r"t:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC]])

  let H_LIMIT_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a * (&1 - &0) = a")
    prove
      r"((\B. real_integral (real_interval[&0,&1])
            (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2)))
      ---> &0) at_posinfinity"
      (MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\B:real. exp(--(B pow 2))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC (← q r"&0") THEN X_GEN_TAC (← q r"B:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))
        real_integrable_on real_interval[&0,&1]") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MP_TAC (← SPEC (← q r"x:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= real_integral (real_interval[&0,&1])
       (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], MATCH_MP_TAC REAL_LE_INV THEN MP_TAC (← SPEC (← q r"t:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(real_integral (real_interval[&0,&1])
         (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))) =
        real_integral (real_interval[&0,&1])
         (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[&0,&1])
         (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2)) <=
        exp(--(B pow 2)) * (&1 - &0)") MP_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UBOUND THEN REPEAT CONJ_TAC THENL [REAL_ARITH_TAC, ASM_REWRITE_TAC [], X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN MATCH_MP_TAC INTEGRAND_BOUND THEN ASM_REWRITE_TAC []], REWRITE_TAC [r1]], ACCEPT_TAC REALLIM_EXP_NEG_SQ])

  let GAUSS_SUBSTITUTION ← prove
    r"!x. &0 < x ==>
   ((\u. x * exp(--(x pow 2 * u pow 2)))
    has_real_integral
    real_integral (real_interval[&0,x]) (\t. exp(--(t pow 2))))
   (real_interval[&0,&1])"
    (X_GEN_TAC (← q r"c:real") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\t:real. exp(--(t pow 2))"), (← q r"\u:real. c * u"), (← q r"\u:real. c:real"), (← q r"&0"), (← q r"&1"), (← q r"&0"), (← q r"c:real"), (← q r"{}:real->bool")] HAS_REAL_INTEGRAL_SUBSTITUTION) THEN REWRITE_TAC [COUNTABLE_EMPTY, DIFF_EMPTY] THEN BETA_TAC THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_RID] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_REAL_INTERVAL] THEN GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC, GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC], REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC, REAL_ARITH_TAC, ASM_REAL_ARITH_TAC], SUBGOAL_THEN (← q r"(\u. exp(--((c * u) pow 2)) * c) = (\u. c * exp(--(c pow 2 * u pow 2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"u:real") THEN REWRITE_TAC [REAL_POW_MUL] THEN REAL_ARITH_TAC, SIMP_TAC []]])

  let INNER_X_INTEGRAL ← prove
    r"!u B. &0 <= u /\ &0 < B ==>
   ((\x. &2 * x * exp(--((&1 + u pow 2) * x pow 2)))
    has_real_integral
    inv(&1 + u pow 2) * (&1 - exp(--((&1 + u pow 2) * B pow 2))))
   (real_interval[&0,B])"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < &1 + u pow 2") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"u:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"&1 + u pow 2"), (← q r"&0"), (← q r"B:real")] EXP_QUAD_ANTIDERIV) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"&2") (← MATCH_MP HAS_REAL_INTEGRAL_LMUL th)))) THEN SUBGOAL_THEN (← q r"(\x. &2 * (x * exp(--((&1 + u pow 2) * x pow 2)))) =
     (\x. &2 * x * exp(--((&1 + u pow 2) * x pow 2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&2 * (inv(&2 * (&1 + u pow 2)) *
     (exp(--((&1 + u pow 2) * &0 pow 2)) -
      exp(--((&1 + u pow 2) * B pow 2)))) =
     inv(&1 + u pow 2) * (&1 - exp(--((&1 + u pow 2) * B pow 2)))") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2, REAL_MUL_RZERO, REAL_MUL_LZERO, REAL_NEG_0, REAL_EXP_0] THEN UNDISCH_TAC (← q r"&0 < &1 + u pow 2") THEN CONV_TAC REAL_FIELD, SIMP_TAC []])

  let LIFT_ZERO ← prove
    r"lift(&0) :real^1 = vec 0"
    (REWRITE_TAC [(← GSYM DROP_EQ), DROP_VEC] THEN MESON_TAC [LIFT_DROP, LIFT_EQ])

  let REAL_INTEGRAL_REFL ← prove
    r"!(f:real->real) a. real_integral (real_interval[a,a]) f = &0"
    (REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN REWRITE_TAC [has_real_integral, IMAGE_LIFT_REAL_INTERVAL, LIFT_ZERO] THEN REWRITE_TAC [HAS_INTEGRAL_REFL])

  let EXP_NEG_ADD ← prove
    r"!a b. exp(--a) * exp(--b) = exp(--(a + b))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN AP_TERM_TAC THEN REAL_ARITH_TAC)

  let IMAGE_LIFT_REAL_INTERVAL ← prove
    r"!a b. IMAGE lift (real_interval[a,b]) = interval[lift a, lift b]"
    (REPEAT GEN_TAC THEN REWRITE_TAC [REAL_INTERVAL_INTERVAL, (← GSYM IMAGE_o)] THEN SUBGOAL_THEN (← q r"lift o (drop:real^1->real) = I") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM, I_THM, LIFT_DROP], ALL_TAC] THEN REWRITE_TAC [IMAGE_I])

  let LIFT_DROP_FSTCART ← prove
    r"(\z:real^(1,1)finite_sum. lift(drop(fstcart z))) = fstcart"
    (REWRITE_TAC [FUN_EQ_THM, LIFT_DROP])

  let LIFT_DROP_SNDCART ← prove
    r"(\z:real^(1,1)finite_sum. lift(drop(sndcart z))) = sndcart"
    (REWRITE_TAC [FUN_EQ_THM, LIFT_DROP])

  let LIFT_EXP_DROP_CONTINUOUS ← prove
    r"!s:real^1->bool. (lift o exp o drop) continuous_on s"
    (GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real^1)") THEN REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [(← GSYM IMAGE_LIFT_UNIV)] THEN REWRITE_TAC [(← GSYM REAL_CONTINUOUS_ON), REAL_CONTINUOUS_ON_EXP])

  let EXP_NEG_SQ_REAL_CONTINUOUS ← prove
    r"!B. (\t. exp(--(t pow 2))) real_continuous_on real_interval[&0,B]"
    (GEN_TAC THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC)

  let INNER_INTEGRAND_INTEGRABLE ← prove
    r"!x:real. (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2)))
            real_integrable_on real_interval[&0,&1]"
    (GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC THEN MP_TAC (← SPEC (← q r"x':real") REAL_LE_POW_2) THEN REAL_ARITH_TAC)

  let OUTER_INTEGRAND_INTEGRABLE ← prove
    r"!B:real u. (\x. &2 * x * exp(--((&1 + u pow 2) * x pow 2)))
              real_integrable_on real_interval[&0,B]"
    (REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC THEN MP_TAC (← SPEC (← q r"x:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC)

  let GAUSS_INTEGRAL_DERIV ← prove
    r"!B x. x IN real_interval[&0,B] ==>
   ((\u. real_integral(real_interval[&0,u]) (\t. exp(--(t pow 2))))
    has_real_derivative exp(--(x pow 2)))
   (atreal x within real_interval[&0,B])"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\t:real. exp(--(t pow 2))"), (← q r"&0"), (← q r"B:real")] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN REWRITE_TAC [EXP_NEG_SQ_REAL_CONTINUOUS] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:real"))) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN REWRITE_TAC [])

  let GAUSS_SQ_FTC ← prove
    r"!B. &0 <= B ==>
   ((\x. &2 * real_integral(real_interval[&0,x])
                  (\t. exp(--(t pow 2))) * exp(--(x pow 2)))
    has_real_integral
    (real_integral(real_interval[&0,B]) (\t. exp(--(t pow 2))) pow 2))
   (real_interval[&0,B])"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\x:real. real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2))) pow 2"), (← q r"\x:real. &2 * real_integral(real_interval[&0,x])
                    (\t. exp(--(t pow 2))) * exp(--(x pow 2))"), (← q r"&0"), (← q r"B:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN BETA_TAC THEN REWRITE_TAC [REAL_INTEGRAL_REFL, REAL_POW_ZERO, ARITH, REAL_SUB_RZERO] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x. real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2))) pow 2) =
     (\x. real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2))) *
          real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_POW_2], ALL_TAC] THEN SUBGOAL_THEN (← q r"&2 * real_integral (real_interval[&0,x]) (\t. exp(--(t pow 2))) *
     exp(--(x pow 2)) =
     real_integral (real_interval[&0,x]) (\t. exp(--(t pow 2))) *
     exp(--(x pow 2)) +
     exp(--(x pow 2)) *
     real_integral (real_interval[&0,x]) (\t. exp(--(t pow 2)))") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\x:real. real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2)))"), (← q r"exp(--(x pow 2))"), (← q r"\x:real. real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2)))"), (← q r"exp(--(x pow 2))"), (← q r"x:real"), (← q r"real_interval[&0,B]")] HAS_REAL_DERIVATIVE_MUL_WITHIN) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC GAUSS_INTEGRAL_DERIV THEN ASM_REWRITE_TAC [])

  let GAUSS_INNER_REWRITE ← prove
    r"!x. &0 < x ==>
   ((\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2)))
    has_real_integral
    (&2 * real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2))) *
     exp(--(x pow 2))))
   (real_interval[&0,&1])"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"x:real") GAUSS_SUBSTITUTION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"&2 * exp(--(x pow 2))") (← MATCH_MP HAS_REAL_INTEGRAL_LMUL th)))) THEN BETA_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\u:real. (&2 * exp(--(x pow 2))) * (x * exp(--(x pow 2 * u pow 2)))"), (← q r"\u:real. &2 * x * exp(--((&1 + u pow 2) * x pow 2))"), (← q r"(&2 * exp(--(x pow 2))) *
      real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2)))"), (← q r"real_interval[&0,&1]")] HAS_REAL_INTEGRAL_EQ) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(&2 * exp(--(x pow 2))) * (x * exp(--(x pow 2 * u pow 2))) =
       &2 * x * (exp(--(x pow 2)) * exp(--(x pow 2 * u pow 2)))") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [EXP_NEG_ADD] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(&2 * exp(--(x pow 2))) *
     real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2))) =
     &2 * real_integral(real_interval[&0,x]) (\t. exp(--(t pow 2))) *
     exp(--(x pow 2))") SUBST1_TAC THENL [REAL_ARITH_TAC, SIMP_TAC []])

  let INNER_VEC_CONV ← prove
    r"!x:real.
   integral (interval[lift(&0),lift(&1)])
     (\u:real^1. lift(&2 * x * exp(--((&1 + drop u pow 2) * x pow 2)))) =
   lift(real_integral (real_interval[&0,&1])
     (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2))))"
    (GEN_TAC THEN CONV_TAC SYM_CONV THEN MP_TAC (← MATCH_MP REAL_INTEGRAL (← SPEC (← q r"x:real") INNER_INTEGRAND_INTEGRABLE)) THEN DISCH_THEN (fun th => REWRITE_TAC [th, LIFT_DROP, IMAGE_LIFT_REAL_INTERVAL]) THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM, o_THM, LIFT_DROP])

  let OUTER_VEC_CONV ← prove
    r"!B u:real.
   integral (interval[lift(&0),lift B])
     (\x:real^1. lift(&2 * drop x * exp(--((&1 + u pow 2) * drop x pow 2)))) =
   lift(real_integral (real_interval[&0,B])
     (\x. &2 * x * exp(--((&1 + u pow 2) * x pow 2))))"
    (REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MP_TAC (← MATCH_MP REAL_INTEGRAL (← SPECL [(← q r"B:real"), (← q r"u:real")] OUTER_INTEGRAND_INTEGRABLE)) THEN DISCH_THEN (fun th => REWRITE_TAC [th, LIFT_DROP, IMAGE_LIFT_REAL_INTERVAL]) THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM, o_THM, LIFT_DROP])

  let GAUSS_2D_CONTINUOUS ← prove
    r"!B. (\z. lift(&2 * drop(fstcart z) *
             exp(--((&1 + drop(sndcart z) pow 2) * drop(fstcart z) pow 2))))
       continuous_on
       (interval[pastecart (lift(&0)) (lift(&0)):real^(1,1)finite_sum,
                 pastecart (lift B) (lift(&1))])"
    (GEN_TAC THEN SUBGOAL_THEN (← q r"(\z. lift(&2 * drop(fstcart z) *
             exp(--((&1 + drop(sndcart z) pow 2) * drop(fstcart z) pow 2)))) =
     (\z:real^(1,1)finite_sum. (&2 * drop(fstcart z)) %
             lift(exp(--((&1 + drop(sndcart z) pow 2) * drop(fstcart z) pow 2))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, (← GSYM LIFT_CMUL)] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(lift o (\z:real^(1,1)finite_sum. &2 * drop(fstcart z))) =
      (\z. &2 % (fstcart z:real^1))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM, LIFT_CMUL, LIFT_DROP], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC [LINEAR_FSTCART], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\z:real^(1,1)finite_sum.
       lift(exp(--((&1 + drop(sndcart z) pow 2) * drop(fstcart z) pow 2)))) =
     ((lift o exp o drop) :real^1->real^1) o
     (\z. lift(--((&1 + drop(sndcart z) pow 2) * drop(fstcart z) pow 2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM, LIFT_DROP], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\z:real^(1,1)finite_sum.
        lift(--((&1 + drop(sndcart z) pow 2) * drop(fstcart z) pow 2))) =
      (\z. --(lift((&1 + drop(sndcart z) pow 2) * drop(fstcart z) pow 2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, LIFT_NEG], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_NEG THEN SUBGOAL_THEN (← q r"(\z:real^(1,1)finite_sum.
        lift((&1 + drop(sndcart z) pow 2) * drop(fstcart z) pow 2)) =
      (\z. (&1 + drop(sndcart z) pow 2) % lift(drop(fstcart z) pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, LIFT_CMUL], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(lift o (\z:real^(1,1)finite_sum. &1 + drop(sndcart z) pow 2)) =
       (\z. lift(&1) + lift(drop(sndcart z) pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM, LIFT_ADD], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC [CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN REWRITE_TAC [LIFT_DROP_SNDCART] THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC [LINEAR_SNDCART], MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN REWRITE_TAC [LIFT_DROP_FSTCART] THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC [LINEAR_FSTCART]], REWRITE_TAC [LIFT_EXP_DROP_CONTINUOUS]])

  let INTEGRAND_SUM_EQ_INV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x * a + a * (&1 - x) = a ==> x * a + a * (&1 - x) = a")
    prove
      r"!B t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2) +
           inv(&1 + t pow 2) * (&1 - exp(--((&1 + t pow 2) * B pow 2))) =
           inv(&1 + t pow 2)"
      (REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"B pow 2 * (&1 + t pow 2) = (&1 + t pow 2) * B pow 2") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r1 THEN CONV_TAC REAL_RING)

  let H_INTEGRAND_INTEGRABLE ← prove
    r"!B. (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))
       real_integrable_on real_interval[&0,&1]"
    (GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC THEN MP_TAC (← SPEC (← q r"x:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC)

  let J_OUTER_INTEGRAND_INTEGRABLE ← prove
    r"!B. (\u. inv(&1 + u pow 2) * (&1 - exp(--((&1 + u pow 2) * B pow 2))))
       real_integrable_on real_interval[&0,&1]"
    (GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC THEN MP_TAC (← SPEC (← q r"x:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC)

  let J_EQUALS_OUTER ← prove
    r"!B. &0 < B ==>
   real_integral (real_interval[&0,B])
     (\x. exp(--(x pow 2))) pow 2 =
   real_integral (real_interval[&0,&1])
     (\u. inv(&1 + u pow 2) * (&1 - exp(--((&1 + u pow 2) * B pow 2))))"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 <= B") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"B:real") GAUSS_SQ_FTC) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!x:real. x IN real_interval[&0,B] ==>
     &2 * real_integral (real_interval[&0,x]) (\t. exp(--(t pow 2))) *
       exp(--(x pow 2)) =
     real_integral (real_interval[&0,&1])
       (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2)))") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"&0 < x") THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC GAUSS_INNER_REWRITE THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"x = &0") SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_INTEGRAL_REFL, REAL_INTEGRAL_0]], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. real_integral (real_interval[&0,&1])
       (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2))))
     has_real_integral
     (real_integral (real_interval[&0,B]) (\x. exp(--(x pow 2))) pow 2))
     (real_interval[&0,B])") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"\x:real. &2 * real_integral (real_interval[&0,x])
                 (\t. exp(--(t pow 2))) * exp(--(x pow 2))"), (← q r"\x:real. real_integral (real_interval[&0,&1])
                 (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2)))"), (← q r"real_integral (real_interval[&0,B]) (\x. exp(--(x pow 2))) pow 2"), (← q r"real_interval[&0,B]")] HAS_REAL_INTEGRAL_EQ) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. real_integral (real_interval[&0,&1])
       (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2))))
     real_integrable_on real_interval[&0,B]") ASSUME_TAC THENL [REWRITE_TAC [real_integrable_on] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[&0,B]) (\x. exp(--(x pow 2))) pow 2 =
     real_integral (real_interval[&0,B])
       (\x. real_integral (real_interval[&0,&1])
         (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2))))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← MATCH_MP REAL_INTEGRAL (← ASSUME (← q r"(\x. real_integral (real_interval[&0,&1])
       (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2))))
     real_integrable_on real_interval[&0,B]"))) THEN REWRITE_TAC [IMAGE_LIFT_REAL_INTERVAL] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(lift o (\x. real_integral (real_interval[&0,&1])
       (\u. &2 * x * exp(--((&1 + u pow 2) * x pow 2)))) o drop) =
     (\x:real^1. integral (interval[lift(&0),lift(&1)])
       (\u:real^1. lift(&2 * drop x * exp(--((&1 + drop u pow 2) *
                                             drop x pow 2)))))") ASSUME_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM] THEN X_GEN_TAC (← q r"x:real^1") THEN REWRITE_TAC [(← GSYM INNER_VEC_CONV), LIFT_DROP], ALL_TAC] THEN SUBGOAL_THEN (← q r"integral (interval[lift(&0),lift B])
      (\x:real^1. integral (interval[lift(&0),lift(&1)])
        (\u:real^1. lift(&2 * drop x *
          exp(--((&1 + drop u pow 2) * drop x pow 2))))) =
     integral (interval[lift(&0),lift(&1)])
      (\u:real^1. integral (interval[lift(&0),lift B])
        (\x:real^1. lift(&2 * drop x *
          exp(--((&1 + drop u pow 2) * drop x pow 2)))))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"\x u:real^1. lift(&2 * drop x *
        exp(--((&1 + drop u pow 2) * drop x pow 2)))"), (← q r"lift(&0):real^1"), (← q r"lift(B:real):real^1"), (← q r"lift(&0):real^1"), (← q r"lift(&1):real^1")] INTEGRAL_SWAP_CONTINUOUS) THEN REWRITE_TAC [FSTCART_PASTECART, SNDCART_PASTECART] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [GAUSS_2D_CONTINUOUS], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [OUTER_VEC_CONV] THEN SUBGOAL_THEN (← q r"!u:real^1. u IN interval[lift(&0), lift(&1)] ==>
     real_integral (real_interval[&0,B])
       (\x. &2 * x * exp(--((&1 + drop u pow 2) * x pow 2))) =
     inv(&1 + drop u pow 2) * (&1 - exp(--((&1 + drop u pow 2) * B pow 2)))") ASSUME_TAC THENL [X_GEN_TAC (← q r"u:real^1") THEN REWRITE_TAC [IN_INTERVAL_1, LIFT_DROP] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC INNER_X_INTEGRAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← SPEC (← q r"B:real") J_OUTER_INTEGRAND_INTEGRABLE) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\u. inv(&1 + u pow 2) * (&1 - exp(--((&1 + u pow 2) * B pow 2))))
     real_integrable_on real_interval[&0,&1]") ASSUME_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(lift o (\u. inv(&1 + u pow 2) *
       (&1 - exp(--((&1 + u pow 2) * B pow 2)))) o drop)
     integrable_on interval[lift(&0),lift(&1)]") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"B:real") J_OUTER_INTEGRAND_INTEGRABLE) THEN REWRITE_TAC [real_integrable_on, has_real_integral, IMAGE_LIFT_REAL_INTERVAL, integrable_on] THEN MESON_TAC [], ALL_TAC] THEN MP_TAC (← MATCH_MP INTEGRABLE_INTEGRAL (← ASSUME (← q r"(lift o (\u. inv(&1 + u pow 2) *
       (&1 - exp(--((&1 + u pow 2) * B pow 2)))) o drop)
     integrable_on interval[lift(&0),lift(&1)]"))) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!u:real^1. u IN interval[lift(&0),lift(&1)] ==>
     (lift o (\u. inv(&1 + u pow 2) *
       (&1 - exp(--((&1 + u pow 2) * B pow 2)))) o drop) u =
     lift(real_integral (real_interval[&0,B])
       (\x. &2 * x * exp(--((&1 + drop u pow 2) * x pow 2))))") ASSUME_TAC THENL [X_GEN_TAC (← q r"u:real^1") THEN REWRITE_TAC [IN_INTERVAL_1, LIFT_DROP] THEN STRIP_TAC THEN REWRITE_TAC [o_THM, LIFT_DROP] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC INNER_X_INTEGRAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"(lift o (\u. inv(&1 + u pow 2) *
       (&1 - exp(--((&1 + u pow 2) * B pow 2)))) o drop)"), (← q r"(\u:real^1. lift(real_integral (real_interval[&0,B])
       (\x. &2 * x * exp(--((&1 + drop u pow 2) * x pow 2)))))"), (← q r"integral (interval[lift(&0),lift(&1)])
       (lift o (\u. inv(&1 + u pow 2) *
         (&1 - exp(--((&1 + u pow 2) * B pow 2)))) o drop)"), (← q r"interval[lift(&0),lift(&1)]")] HAS_INTEGRAL_EQ) THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP INTEGRAL_UNIQUE th)])) THEN MP_TAC (← MATCH_MP REAL_INTEGRAL (← ASSUME (← q r"(\u. inv(&1 + u pow 2) * (&1 - exp(--((&1 + u pow 2) * B pow 2))))
     real_integrable_on real_interval[&0,&1]"))) THEN REWRITE_TAC [IMAGE_LIFT_REAL_INTERVAL] THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])))

  let H_PLUS_J ← prove
    r"!B. &0 < B
   ==> real_integral (real_interval[&0,&1])
         (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2)) +
       real_integral (real_interval[&0,B])
         (\x. exp(--(x pow 2))) pow 2 = pi / &4"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (SUBST1_TAC o (MATCH_MP J_EQUALS_OUTER)) THEN MP_TAC (← ISPECL [(← q r"\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2)"), (← q r"\u. inv(&1 + u pow 2) * (&1 - exp(--((&1 + u pow 2) * B pow 2)))"), (← q r"real_interval[&0,&1]")] REAL_INTEGRAL_ADD) THEN REWRITE_TAC [H_INTEGRAND_INTEGRABLE, J_OUTER_INTEGRAND_INTEGRABLE] THEN DISCH_THEN (SUBST1_TAC o GSYM) THEN SUBGOAL_THEN (← q r"(\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2) +
          inv(&1 + t pow 2) * (&1 - exp(--((&1 + t pow 2) * B pow 2)))) =
     (\t. inv(&1 + t pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, INTEGRAND_SUM_EQ_INV], ALL_TAC] THEN MP_TAC ARCTAN_INTEGRAL THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP REAL_INTEGRAL_UNIQUE th)])))

  let IB_NONNEG ← prove
    r"!B. &0 <= B ==>
   &0 <= real_integral (real_interval[&0,B]) (\x. exp(--(x pow 2)))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_POS THEN REWRITE_TAC [EXP_NEG_X2_INTEGRABLE] THEN X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT])

  let IB_SQ_EQ ← prove
    r"!B. &0 < B ==>
   real_integral (real_interval[&0,B])
     (\x. exp(--(x pow 2))) pow 2 =
   pi / &4 -
   real_integral (real_interval[&0,&1])
     (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"B:real") H_PLUS_J) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let HB_NONNEG ← prove
    r"!B. &0 <=
   real_integral (real_interval[&0,&1])
     (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))"
    (GEN_TAC THEN SUBGOAL_THEN (← q r"(\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))
     real_integrable_on real_interval[&0,&1]") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MP_TAC (← SPEC (← q r"x:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], MATCH_MP_TAC REAL_LE_INV THEN MP_TAC (← SPEC (← q r"t:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC])

  let SQRT_PI_HALF_SQ ← prove
    r"(sqrt(pi) / &2) pow 2 = pi / &4"
    (SUBGOAL_THEN (← q r"sqrt(pi) pow 2 = pi") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POW_2 THEN MP_TAC PI_POS THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_POW_DIV] THEN ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { INTEGRAND_BOUND, H_LIMIT_ZERO, GAUSS_SUBSTITUTION, INNER_X_INTEGRAL,
           LIFT_ZERO, REAL_INTEGRAL_REFL, EXP_NEG_ADD, IMAGE_LIFT_REAL_INTERVAL,
           LIFT_DROP_FSTCART, LIFT_DROP_SNDCART, LIFT_EXP_DROP_CONTINUOUS,
           EXP_NEG_SQ_REAL_CONTINUOUS, INNER_INTEGRAND_INTEGRABLE,
           OUTER_INTEGRAND_INTEGRABLE, GAUSS_INTEGRAL_DERIV, GAUSS_SQ_FTC,
           GAUSS_INNER_REWRITE, INNER_VEC_CONV, OUTER_VEC_CONV, GAUSS_2D_CONTINUOUS,
           INTEGRAND_SUM_EQ_INV, H_INTEGRAND_INTEGRABLE, J_OUTER_INTEGRAND_INTEGRABLE,
           J_EQUALS_OUTER, H_PLUS_J, IB_NONNEG, IB_SQ_EQ, HB_NONNEG, SQRT_PI_HALF_SQ }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 7833 to 8434             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions12 where
  -- @@FIELDS
  HALF_GAUSSIAN_CONVERGES : thm
  GAUSSIAN_INTEGRAL : thm
  GAUSSIAN_INTEGRAL_SCALED : thm
  GAUSSIAN_COS_INTEGRABLE : thm
  REAL_EXP_DECAY_BOUND : thm
  GAUSSIAN_T2_POINTWISE_BOUND : thm
  GAUSSIAN_T2_INTEGRABLE : thm
  ABS_LE_1_PLUS_POW2 : thm
  GAUSSIAN_T_SIN_INTEGRABLE : thm
  COS_TAYLOR2_BOUND : thm
  SIN_TAYLOR2_BOUND : thm
  GAUSSIAN_ANTIDERIV_BOUND : thm
  GAUSSIAN_FT_ANTIDERIV_DERIV : thm
  REAL_EXP_NEG_LT_INV : thm
  GAUSSIAN_EXP_DECAY : thm
  GAUSSIAN_FT_IBP : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions12 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions10 : CharacteristicFunctions10) (BCharacteristicFunctions11 : CharacteristicFunctions11) :
    ExceptT String IO CharacteristicFunctions12 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, COND_ELIM_CONV,
        NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_DIFFERENTIABLE_TAC,
        REAL_DIFF_TAC, REAL_FIELD, .. } := D
  let { ARITH, CONTINUOUS_IMP_REAL_MEASURABLE_ON, COS_BOUND, ETA_AX, EXTENSION, FACT,
        HAS_REAL_DERIVATIVE_COS, HAS_REAL_DERIVATIVE_NEG, HAS_REAL_DERIVATIVE_SIN,
        HAS_REAL_INTEGRAL_ALT, HAS_REAL_INTEGRAL_EQ, HAS_REAL_INTEGRAL_LMUL,
        HAS_REAL_INTEGRAL_SUB, .. } := D.core1
  let { HAS_REAL_INTEGRAL_UNIQUE, IN_IMAGE, IN_REAL_INTERVAL, IN_UNIV,
        IS_REALINTERVAL_UNIV, LE_0, PI_POS, REALLIM_AT_POSINFINITY, .. } := D.core2
  let { REAL_ABS_MUL, REAL_ABS_NEG, REAL_ABS_POS, REAL_ABS_POW, REAL_ABS_REFL,
        REAL_ADD_RDISTRIB, REAL_ADD_RID, REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE,
        REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON, REAL_DIV_1, REAL_EXP_0,
        REAL_EXP_ADD, REAL_EXP_LE_X, REAL_EXP_MONO_LE, REAL_EXP_NEG, REAL_EXP_POS_LE,
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR, REAL_HALF, REAL_INTEGRABLE_ADD,
        REAL_INTEGRABLE_INTEGRAL, REAL_INTEGRABLE_LMUL, REAL_INTEGRABLE_ON_SUBINTERVAL,
        REAL_INTEGRABLE_SUB, REAL_INTEGRAL_COMBINE, REAL_INTEGRAL_REFLECT_GEN, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_INV_INV, REAL_LET_TRANS, REAL_LE_DIV,
        REAL_LE_DIV2_EQ, REAL_LE_INV, REAL_LE_INV2, REAL_LE_LMUL, REAL_LE_LMUL_EQ,
        REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_NEG2, REAL_LE_POW_2, REAL_LE_REFL,
        REAL_LE_RMUL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE,
        REAL_LT_INV, REAL_LT_INV2, REAL_LT_LMUL, REAL_LT_MUL, REAL_LT_RCANCEL_IMP,
        REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_RID, REAL_POW2_ABS, REAL_POW_1,
        REAL_POW_2, REAL_POW_LE2, REAL_POW_LT, REAL_POW_MUL, REAL_POW_NEG, REAL_SUB_0,
        REAL_SUB_RZERO, REAL_TAYLOR, .. } := D.core4
  let { SIN_BOUND, SQRT_INV, SQRT_MUL, SQRT_POS_LT, SQRT_POW_2, SUBSET_REAL_INTERVAL,
        SUBSET_UNIV, SUM_CLAUSES_LEFT, SUM_SING_NUMSEG, WITHINREAL_UNIV,
        real_integrable_on, real_pow, .. } := D.core5
  let { EXP_NEG_X2_INTEGRABLE, HAS_REAL_INTEGRAL_STRETCH_UNIV, .. } := BCharacteristicFunctions10
  let { HB_NONNEG, H_LIMIT_ZERO, IB_NONNEG, IB_SQ_EQ, SQRT_PI_HALF_SQ, .. } := BCharacteristicFunctions11
  -- @@SCOPE END

  let HALF_GAUSSIAN_CONVERGES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"~(&0 < x) ==> x <= &0")
    prove
      r"((\B. real_integral (real_interval[&0,B])
            (\x. exp(--(x pow 2)))) ---> sqrt(pi) / &2) at_posinfinity"
      (REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < sqrt(pi) / &2") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN MP_TAC (← SPEC (← q r"e * sqrt(pi) / &2") (← REWRITE_RULE [REALLIM_AT_POSINFINITY] H_LIMIT_ZERO)) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:real") ASSUME_TAC) THEN EXISTS_TAC (← q r"max (&1) N") THEN X_GEN_TAC (← q r"B:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < B") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"B >= N") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"I_B = real_integral (real_interval[&0,B]) (\x. exp(--(x pow 2)))") THEN ABBREV_TAC (← q r"H_B = real_integral (real_interval[&0,&1])
        (\t. exp(--(B pow 2 * (&1 + t pow 2))) * inv(&1 + t pow 2))") THEN SUBGOAL_THEN (← q r"&0 <= I_B") ASSUME_TAC THENL [EXPAND_TAC "I_B" THEN MATCH_MP_TAC IB_NONNEG THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"I_B pow 2 = pi / &4 - H_B") ASSUME_TAC THENL [EXPAND_TAC "I_B" THEN EXPAND_TAC "H_B" THEN MATCH_MP_TAC IB_SQ_EQ THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= H_B") ASSUME_TAC THENL [EXPAND_TAC "H_B" THEN REWRITE_TAC [HB_NONNEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(H_B - &0) < e * sqrt(pi) / &2") ASSUME_TAC THENL [EXPAND_TAC "H_B" THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"B:real"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"H_B < e * sqrt(pi) / &2") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(sqrt(pi) / &2) pow 2 = pi / &4") ASSUME_TAC THENL [REWRITE_TAC [SQRT_PI_HALF_SQ], ALL_TAC] THEN SUBGOAL_THEN (← q r"(I_B - sqrt(pi) / &2) * (I_B + sqrt(pi) / &2) = --H_B") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(I_B - sqrt(pi) / &2) * (I_B + sqrt(pi) / &2) =
        I_B pow 2 - (sqrt(pi) / &2) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt(pi) / &2 <= I_B + sqrt(pi) / &2") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < I_B + sqrt(pi) / &2") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"I_B - sqrt(pi) / &2 <= &0") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < (I_B - sqrt(pi) / &2) * (I_B + sqrt(pi) / &2)") MP_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(I_B - sqrt(pi) / &2) = sqrt(pi) / &2 - I_B") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(I_B - sqrt(pi) / &2) * (I_B + sqrt(pi) / &2) = H_B") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(sqrt(pi) / &2 - I_B) * (I_B + sqrt(pi) / &2) =
        (sqrt(pi) / &2) pow 2 - I_B pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(I_B - sqrt(pi) / &2) * (sqrt(pi) / &2) <=
       abs(I_B - sqrt(pi) / &2) * (I_B + sqrt(pi) / &2)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(I_B - sqrt(pi) / &2) * (sqrt(pi) / &2) < e * sqrt(pi) / &2") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LT_RCANCEL_IMP THEN EXISTS_TAC (← q r"sqrt(pi) / &2") THEN ASM_REWRITE_TAC [])

  let GAUSSIAN_INTEGRAL ← prove
    r"((\x. exp(--(x pow 2))) has_real_integral sqrt pi) (:real)"
    (REWRITE_TAC [HAS_REAL_INTEGRAL_ALT, IN_UNIV] THEN CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV) THEN REWRITE_TAC [] THEN CONJ_TAC THENL [REPEAT GEN_TAC THEN REWRITE_TAC [ETA_AX, EXP_NEG_X2_INTEGRABLE], ALL_TAC] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"e / &2") (← REWRITE_RULE [REALLIM_AT_POSINFINITY] HALF_GAUSSIAN_CONVERGES)) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:real") ASSUME_TAC) THEN EXISTS_TAC (← q r"max (&1) N") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"a <= --(max (&1) N) /\ max (&1) N <= b") ASSUME_TAC THENL [FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC [SUBSET_REAL_INTERVAL] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < b") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"a < &0") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"a <= b:real") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [IN_UNIV] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[a,b]) (\x. exp(--(x pow 2))) =
     real_integral (real_interval[a,&0]) (\x. exp(--(x pow 2))) +
     real_integral (real_interval[&0,b]) (\x. exp(--(x pow 2)))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_REWRITE_TAC [EXP_NEG_X2_INTEGRABLE] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[a,&0]) (\x. exp(--(x pow 2))) =
     real_integral (real_interval[&0,--a]) (\x. exp(--(x pow 2)))") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"\x:real. exp(--(x pow 2))"), (← q r"real_interval[&0,--a]")] REAL_INTEGRAL_REFLECT_GEN) THEN SIMP_TAC [] THEN SUBGOAL_THEN (← q r"(!x:real. exp(--((--x) pow 2)) = exp(--(x pow 2)))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_POW_NEG, ARITH] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (--) (real_interval[&0,--a]) = real_interval[a,&0]") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_REAL_INTERVAL] THEN X_GEN_TAC (← q r"y:real") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, STRIP_TAC THEN EXISTS_TAC (← q r"--y:real") THEN ASM_REAL_ARITH_TAC], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"--a >= N") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"b >= N") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(real_integral (real_interval[&0,--a])
           (\x. exp(--(x pow 2))) - sqrt(pi) / &2) < e / &2") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"--a:real"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(real_integral (real_interval[&0,b])
           (\x. exp(--(x pow 2))) - sqrt(pi) / &2) < e / &2") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"b:real"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt pi = sqrt(pi) / &2 + sqrt(pi) / &2") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let GAUSSIAN_INTEGRAL_SCALED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < &2")
    prove
      r"!a. &0 < a
     ==> ((\t. exp(--(a * t pow 2 / &2))) has_real_integral
          sqrt(&2 * pi / a)) (:real)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < sqrt(a / &2)") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt(&2 * pi / a) = inv(sqrt(a / &2)) * sqrt pi") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ONCE_REWRITE_TAC [(← GSYM SQRT_INV)] THEN REWRITE_TAC [(← GSYM SQRT_MUL)] THEN AP_TERM_TAC THEN UNDISCH_TAC (← q r"&0 < a") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC (← q r"\x:real. exp(--((sqrt(a / &2) * x) pow 2))") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_UNIV] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_POW_MUL] THEN ASM_SIMP_TAC [SQRT_POW_2, REAL_LE_DIV, REAL_LT_IMP_LE, r1] THEN REAL_ARITH_TAC, MATCH_MP_TAC HAS_REAL_INTEGRAL_STRETCH_UNIV THEN ASM_REWRITE_TAC [GAUSSIAN_INTEGRAL]])

  let GAUSSIAN_COS_INTEGRABLE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs x <= x <=> &0 <= x")
    prove
      r"!a b. &0 < a
     ==> (\t. exp(--(a * t pow 2 / &2)) * cos(b * t))
         real_integrable_on (:real)"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN EXISTS_TAC (← q r"\t:real. exp(--(a * t pow 2 / &2))") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"sqrt(&2 * pi / a)") THEN ASM_SIMP_TAC [GAUSSIAN_INTEGRAL_SCALED], GEN_TAC THEN REWRITE_TAC [IN_UNIV, REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(a * x pow 2 / &2)) * &1") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS, COS_BOUND] THEN REWRITE_TAC [r1, REAL_EXP_POS_LE], REWRITE_TAC [REAL_MUL_RID, REAL_LE_REFL]]])

  let REAL_EXP_DECAY_BOUND ← prove
    r"!y. &0 <= y ==> y * exp(--y) <= &1"
    (GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp y * exp(--y)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN MP_TAC (← SPEC (← q r"y:real") REAL_EXP_LE_X) THEN REAL_ARITH_TAC, REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN SUBGOAL_THEN (← q r"y + --y = &0") SUBST1_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_0, REAL_LE_REFL]]])

  let GAUSSIAN_T2_POINTWISE_BOUND ← prove
    r"!a x. &0 < a
   ==> x pow 2 * exp(--(a * x pow 2 / &2)) <=
       (&4 / a) * exp(--((a / &2) * x pow 2 / &2))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a / &2) * x pow 2 / &2 = a * x pow 2 / &4") (fun th => REWRITE_TAC [th]) THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--(a * x pow 2 / &2)) =
                exp(--(a * x pow 2 / &4)) * exp(--(a * x pow 2 / &4))") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ONCE_REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC, REWRITE_TAC [REAL_EXP_POS_LE]] THEN SUBGOAL_THEN (← q r"x pow 2 * exp(--(a * x pow 2 / &4)) =
                (&4 / a) *
                ((a * x pow 2 / &4) * exp(--(a * x pow 2 / &4)))") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"~(a = &0)") MP_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_EXP_DECAY_BOUND THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_LE_POW_2] THEN REAL_ARITH_TAC]])

  let GAUSSIAN_T2_INTEGRABLE ← prove
    r"!a. &0 < a
   ==> (\t. t pow 2 * exp(--(a * t pow 2 / &2)))
       real_integrable_on (:real)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN EXISTS_TAC (← q r"\t:real. (&4 / a) * exp(--((a / &2) * t pow 2 / &2))") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"sqrt(&2 * pi / (a / &2))") THEN MATCH_MP_TAC GAUSSIAN_INTEGRAL_SCALED THEN ASM_REAL_ARITH_TAC, GEN_TAC THEN REWRITE_TAC [IN_UNIV] THEN SUBGOAL_THEN (← q r"abs(x pow 2 * exp(--(a * x pow 2 / &2))) =
                  x pow 2 * exp(--(a * x pow 2 / &2))") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_LE_POW_2, REAL_EXP_POS_LE], ALL_TAC] THEN ASM_SIMP_TAC [GAUSSIAN_T2_POINTWISE_BOUND]])

  let ABS_LE_1_PLUS_POW2 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"!u. u <= &1 \/ &1 <= u")
    prove
      r"!x:real. abs x <= &1 + x pow 2"
      (GEN_TAC THEN DISJ_CASES_TAC (← SPEC (← q r"abs(x:real)") r1) THENL [MP_TAC (← SPEC (← q r"x:real") REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs x * abs x") THEN CONJ_TAC THENL [GEN_REWRITE_TAC LAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [(← GSYM REAL_POW_2), REAL_POW2_ABS] THEN MP_TAC (← SPEC (← q r"x:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC]])

  let GAUSSIAN_T_SIN_INTEGRABLE ← prove
    r"!a b. &0 < a
   ==> (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t))
       real_integrable_on (:real)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN EXISTS_TAC (← q r"\t:real. exp(--(a * t pow 2 / &2)) +
                       t pow 2 * exp(--(a * t pow 2 / &2))") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"sqrt(&2 * pi / a)") THEN ASM_SIMP_TAC [GAUSSIAN_INTEGRAL_SCALED], ASM_SIMP_TAC [GAUSSIAN_T2_INTEGRABLE]], GEN_TAC THEN REWRITE_TAC [IN_UNIV] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs x * exp(--(a * x pow 2 / &2))") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(exp(--(a * x pow 2 / &2))) = exp(--(a * x pow 2 / &2))") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL, REAL_EXP_POS_LE], ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE, SIN_BOUND], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(&1 + x pow 2) * exp(--(a * x pow 2 / &2))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REWRITE_TAC [ABS_LE_1_PLUS_POW2], REWRITE_TAC [REAL_EXP_POS_LE]], REWRITE_TAC [REAL_ADD_RDISTRIB, REAL_MUL_LID, REAL_LE_REFL]]]])

  let COS_TAYLOR2_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(x + h) - x = h:real")
    let r2 ← ARITH_RULE (← q r"~(2 = 1)")
    let r3 ← ARITH_RULE (← q r"~(2 = 0)")
    let r4 ← ARITH_RULE (← q r"1 + 1 = 2")
    let r5 ← ARITH_RULE (← q r"~(2 = 1)")
    let r6 ← ARITH_RULE (← q r"~(2 = 0)")
    let r7 ← ARITH_RULE (← q r"1 = 1 <=> T")
    let r8 ← ARITH_RULE (← q r"1 = 0 <=> F")
    let r9 ← ARITH_RULE (← q r"0 = 0 <=> T")
    let r10 ← ARITH_RULE (← q r"1 + 1 = 2")
    let r11 ← ARITH_RULE (← q r"0 + 1 = 1")
    prove
      r"!x h. abs(cos(x + h) - cos x + h * sin x) <= h pow 2"
      (REPEAT GEN_TAC THEN MP_TAC (← ISPECL [(← q r"\(i:num) (t:real).
         if i = 0 then cos t
         else if i = 1 then --(sin t)
         else --(cos t)"), (← q r"1"), (← q r"(:real)"), (← q r"&1")] REAL_TAYLOR) THEN REWRITE_TAC [IS_REALINTERVAL_UNIV, IN_UNIV] THEN ANTS_TAC THENL [CONJ_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"i = 0 \/ i = 1") DISJ_CASES_TAC THENL [ASM_ARITH_TAC, ALL_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [r11, r10, r9, r8, r7, r6, r5] THEN REWRITE_TAC [WITHINREAL_UNIV] THENL [REWRITE_TAC [ETA_AX, HAS_REAL_DERIVATIVE_COS], MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN REWRITE_TAC [ETA_AX, HAS_REAL_DERIVATIVE_SIN]], X_GEN_TAC (← q r"u:real") THEN REWRITE_TAC [r4, r3, r2] THEN REWRITE_TAC [REAL_ABS_NEG, COS_BOUND]], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"x:real"), (← q r"x + h:real")])) THEN REWRITE_TAC [r1] THEN SIMP_TAC [SUM_CLAUSES_LEFT, LE_0] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [SUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [FACT] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [(← CONJUNCT1 real_pow), REAL_POW_1, REAL_MUL_LID, REAL_MUL_RID, REAL_DIV_1, REAL_ADD_RID] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"cos(x + h) - cos x + h * sin x =
                  cos(x + h) - (cos x + --(sin x) * h)") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs h pow 2 / &2") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"abs h pow 2 = h pow 2") SUBST1_TAC THENL [ONCE_REWRITE_TAC [(← GSYM REAL_ABS_POW)] THEN REWRITE_TAC [REAL_ABS_REFL, REAL_LE_POW_2], ALL_TAC] THEN MP_TAC (← SPEC (← q r"h:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC])

  let SIN_TAYLOR2_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(x + h) - x = h:real")
    prove
      r"!x h. abs(sin(x + h) - sin x - h * cos x) <= h pow 2"
      (REPEAT GEN_TAC THEN MP_TAC (← ISPECL [(← q r"\(i:num) (t:real).
         if i = 0 then sin t
         else if i = 1 then cos t
         else --(sin t)"), (← q r"1"), (← q r"(:real)"), (← q r"&1")] REAL_TAYLOR) THEN REWRITE_TAC [IS_REALINTERVAL_UNIV, IN_UNIV] THEN ANTS_TAC THENL [CONJ_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"i = 0 \/ i = 1") DISJ_CASES_TAC THENL [ASM_ARITH_TAC, ALL_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [WITHINREAL_UNIV, ETA_AX] THENL [REWRITE_TAC [HAS_REAL_DERIVATIVE_SIN], REWRITE_TAC [HAS_REAL_DERIVATIVE_COS]], GEN_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_ABS_NEG, SIN_BOUND]], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"x:real"), (← q r"x + h:real")])) THEN REWRITE_TAC [r1] THEN SIMP_TAC [SUM_CLAUSES_LEFT, LE_0] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [SUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [FACT] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [(← CONJUNCT1 real_pow), REAL_POW_1, REAL_MUL_LID, REAL_MUL_RID, REAL_DIV_1, REAL_ADD_RID] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"sin(x + h) - sin x - h * cos x =
                  sin(x + h) - (sin x + cos x * h)") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs h pow 2 / &2") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"abs h pow 2 = h pow 2") SUBST1_TAC THENL [ONCE_REWRITE_TAC [(← GSYM REAL_ABS_POW)] THEN REWRITE_TAC [REAL_ABS_REFL, REAL_LE_POW_2], ALL_TAC] THEN MP_TAC (← SPEC (← q r"h:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC])

  let GAUSSIAN_ANTIDERIV_BOUND ← prove
    r"!a b t. &0 < a
   ==> abs(--inv(a) * exp(--(a * t pow 2 / &2)) * sin(b * t))
       <= inv(a) * exp(--(a * t pow 2 / &2))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_NEG] THEN SUBGOAL_THEN (← q r"abs(inv a) = inv a") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(exp(--(a * t pow 2 / &2))) = exp(--(a * t pow 2 / &2))") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL, REAL_EXP_POS_LE], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE, SIN_BOUND]])

  let GAUSSIAN_FT_ANTIDERIV_DERIV ← prove
    r"!a b t. &0 < a ==>
   ((\t. --inv(a) * exp(--(a * t pow 2 / &2)) * sin(b * t))
    has_real_derivative
    (t * exp(--(a * t pow 2 / &2)) * sin(b * t) -
     b / a * exp(--(a * t pow 2 / &2)) * cos(b * t)))
   (atreal t)"
    (REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN UNDISCH_TAC (← q r"&0 < a") THEN CONV_TAC REAL_FIELD)

  let REAL_EXP_NEG_LT_INV ← prove
    r"!x. &0 < x ==> exp(--x) < inv x"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"x < exp(x)") MP_TAC THENL [MP_TAC (← SPEC (← q r"x:real") REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN REWRITE_TAC [REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC []])

  let GAUSSIAN_EXP_DECAY ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> y <= x + y")
    let r2 ← REAL_ARITH (← q r"&0 < &2")
    let r3 ← REAL_ARITH (← q r"&0 <= x ==> &1 <= &1 + x")
    prove
      r"!a e. &0 < a /\ &0 < e
     ==> ?B. &0 < B /\
             !t. B <= abs(t) ==> inv(a) * exp(--(a * t pow 2 / &2)) < e"
      (REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"(&1 + &2 / ((a:real) pow 2 * (e:real))):real") THEN ABBREV_TAC (← q r"B = (&1 + &2 / ((a:real) pow 2 * (e:real))):real") THEN SUBGOAL_THEN (← q r"&0 < (a:real) pow 2 * (e:real)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC [REAL_POW_LT], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 <= B") ASSUME_TAC THENL [EXPAND_TAC "B" THEN MATCH_MP_TAC r3 THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < B") ASSUME_TAC THENL [UNDISCH_TAC (← q r"&1 <= B") THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < B") THEN REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"t:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"B pow 2 <= t pow 2") ASSUME_TAC THENL [ONCE_REWRITE_TAC [(← GSYM REAL_POW2_ABS)] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_POS], UNDISCH_TAC (← q r"&0 < B") THEN UNDISCH_TAC (← q r"B <= abs(t)") THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"B <= B pow 2") ASSUME_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN GEN_REWRITE_TAC LAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < B") THEN REAL_ARITH_TAC, UNDISCH_TAC (← q r"&1 <= B") THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < (a:real) * (B:real) / &2") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < a") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < B") THEN REAL_ARITH_TAC, REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < (a:real) * (e:real)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN UNDISCH_TAC (← q r"&0 < a") THEN UNDISCH_TAC (← q r"&0 < e") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(B:real) <= t pow 2") ASSUME_TAC THENL [ASM_MESON_TAC [REAL_LE_TRANS], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv((a:real)) * exp(--(a * t pow 2 / &2)) <=
       inv(a) * exp(--(a * (B:real) / &2))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN ASM_SIMP_TAC [REAL_LT_IMP_LE], REWRITE_TAC [REAL_EXP_MONO_LE, REAL_LE_NEG2] THEN ASM_SIMP_TAC [REAL_LE_DIV2_EQ, r2, REAL_LE_LMUL_EQ]], ALL_TAC] THEN SUBGOAL_THEN (← q r"~((a:real) = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~((e:real) = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv((a:real) * e) <= a * B / &2") ASSUME_TAC THENL [EXPAND_TAC "B" THEN SUBGOAL_THEN (← q r"(a:real) * (&1 + &2 / (a pow 2 * e)) / &2 = a / &2 + inv(a * e)") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~((a:real) = &0)") THEN UNDISCH_TAC (← q r"~((e:real) = &0)") THEN CONV_TAC REAL_FIELD, MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--((a:real) * B / &2)) < a * e") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"inv((a:real) * B / &2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_EXP_NEG_LT_INV THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(inv((a:real) * e))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], REWRITE_TAC [REAL_INV_INV, REAL_LE_REFL]]], ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"(inv((a:real)) * exp(--((a:real) * (B:real) / &2))):real") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(e:real) = inv(a) * (a * e)") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_ASSOC] THEN ASM_SIMP_TAC [REAL_MUL_LINV, REAL_MUL_LID], MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []]]])

  let GAUSSIAN_FT_IBP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs d < e / &2 /\ abs c < e / &2 ==> abs(d - c) < e")
    prove
      r"!a b. &0 < a
     ==> real_integral (:real) (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t)) =
         (b / a) * real_integral (:real) (\t. exp(--(a * t pow 2 / &2)) * cos(b * t))"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"f = \t:real. t * exp(--(a * t pow 2 / &2)) * sin(b * t)") THEN ABBREV_TAC (← q r"g = \t:real. exp(--(a * t pow 2 / &2)) * cos(b * t)") THEN ABBREV_TAC (← q r"Fa = \t:real. --inv(a) * exp(--(a * t pow 2 / &2)) * sin(b * t)") THEN SUBGOAL_THEN (← q r"(f:real->real) real_integrable_on (:real)") ASSUME_TAC THENL [EXPAND_TAC "f" THEN ASM_SIMP_TAC [GAUSSIAN_T_SIN_INTEGRABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"(g:real->real) real_integrable_on (:real)") ASSUME_TAC THENL [EXPAND_TAC "g" THEN ASM_SIMP_TAC [GAUSSIAN_COS_INTEGRABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t. ((Fa:real->real) has_real_derivative
            ((f:real->real) t - b / a * (g:real->real) t)) (atreal t)") ASSUME_TAC THENL [X_GEN_TAC (← q r"t:real") THEN EXPAND_TAC "f" THEN EXPAND_TAC "g" THEN EXPAND_TAC "Fa" THEN ASM_SIMP_TAC [GAUSSIAN_FT_ANTIDERIV_DERIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t. abs((Fa:real->real) t) <= inv(a) * exp(--(a * t pow 2 / &2))") ASSUME_TAC THENL [X_GEN_TAC (← q r"t:real") THEN EXPAND_TAC "Fa" THEN ASM_SIMP_TAC [GAUSSIAN_ANTIDERIV_BOUND], ALL_TAC] THEN SUBGOAL_THEN (← q r"!c d. (\t. (f:real->real) t - b / a * (g:real->real) t)
             real_integrable_on real_interval[c,d]") ASSUME_TAC THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV], MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!c d. c <= d ==>
       ((\t. (f:real->real) t - b / a * (g:real->real) t)
        has_real_integral ((Fa:real->real) d - Fa c)) (real_interval[c,d])") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "Fa" THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!c d. c <= d ==>
       real_integral (real_interval[c,d])
         (\t. (f:real->real) t - b / a * (g:real->real) t) =
       (Fa:real->real) d - Fa c") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\t. (f:real->real) t - b / a * (g:real->real) t)
        has_real_integral (&0)) (:real)") ASSUME_TAC THENL [REWRITE_TAC [HAS_REAL_INTEGRAL_ALT, IN_UNIV, REAL_SUB_RZERO] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"a:real"), (← q r"e / &2")] GAUSSIAN_EXP_DECAY) THEN ASM_REWRITE_TAC [REAL_HALF] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"B:real") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"B:real") THEN ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"c:real"), (← q r"d:real")] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"c <= --B /\ B <= d") STRIP_ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET_REAL_INTERVAL])) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"c <= d:real") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THENL [EXISTS_TAC (← q r"inv(a) * exp(--(a * d pow 2 / &2))"), EXISTS_TAC (← q r"inv(a) * exp(--(a * c pow 2 / &2))")] THEN (CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN ONCE_REWRITE_TAC [(← GSYM REAL_SUB_0)] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN EXISTS_TAC (← q r"\t. (f:real->real) t - b / a * (g:real->real) t") THEN EXISTS_TAC (← q r"(:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC []], ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { HALF_GAUSSIAN_CONVERGES, GAUSSIAN_INTEGRAL, GAUSSIAN_INTEGRAL_SCALED,
           GAUSSIAN_COS_INTEGRABLE, REAL_EXP_DECAY_BOUND, GAUSSIAN_T2_POINTWISE_BOUND,
           GAUSSIAN_T2_INTEGRABLE, ABS_LE_1_PLUS_POW2, GAUSSIAN_T_SIN_INTEGRABLE,
           COS_TAYLOR2_BOUND, SIN_TAYLOR2_BOUND, GAUSSIAN_ANTIDERIV_BOUND,
           GAUSSIAN_FT_ANTIDERIV_DERIV, REAL_EXP_NEG_LT_INV, GAUSSIAN_EXP_DECAY,
           GAUSSIAN_FT_IBP }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 8542 to 9291             -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions13 where
  -- @@FIELDS
  GAUSSIAN_COS_INTEGRAL_HAS_DERIV : thm
  REAL_EQ_RDIV_CANCEL : thm
  HAS_REAL_DERIVATIVE_ZERO_CONSTANT : thm
  GAUSSIAN_FT : thm
  GAUSSIAN_FT_SIN : thm
  GAUSSIAN_FT_HALFLINE : thm
  std_normal_density : thm
  std_normal_cdf : thm
  STD_NORMAL_DENSITY_POS : thm
  STD_NORMAL_DENSITY_NONNEG : thm
  STD_NORMAL_DENSITY_INTEGRAL : thm
  STD_NORMAL_DENSITY_INTEGRABLE : thm
  STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE : thm
  STD_NORMAL_CDF_MONO : thm
  STD_NORMAL_CDF_BOUNDS : thm
  STD_NORMAL_DENSITY_BOUND : thm
  STD_NORMAL_CDF_INTERVAL : thm
  STD_NORMAL_CDF_CONTINUOUS : thm
  STD_NORMAL_DENSITY_SYM : thm
  STD_NORMAL_DENSITY_INTEGRABLE_UPPER_HALFLINE : thm
  STD_NORMAL_CDF_ZERO : thm
  SQRT_2PI_INV : thm
  SQRT_2PI_CANCEL : thm
  STD_NORMAL_CHAR_FN_RE : thm
  STD_NORMAL_CHAR_FN_IM : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions13 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions12 : CharacteristicFunctions12) :
    ExceptT String IO CharacteristicFunctions13 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC,
        REAL_DIFFERENTIABLE_TAC, REAL_DIFF_TAC, REAL_FIELD, REAL_RAT_REDUCE_CONV,
        REAL_RING, new_definition, .. } := D
  let { ARITH, CONTINUOUS_IMP_REAL_MEASURABLE_ON, COS_0, COS_NEG, EXTENSION,
        FUN_EQ_THM, HAS_REAL_DERIVATIVE_ATREAL, HAS_REAL_DERIVATIVE_MUL_ATREAL,
        HAS_REAL_DERIVATIVE_ZERO_UNIQUE, HAS_REAL_INTEGRAL_BOUND,
        HAS_REAL_INTEGRAL_INTEGRABLE, HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL,
        HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_NEG, HAS_REAL_INTEGRAL_REFLECT_GEN,
        HAS_REAL_INTEGRAL_SUBSET_LE, .. } := D.core1
  let { HAS_REAL_INTEGRAL_UNION, HAS_REAL_INTEGRAL_UNIQUE, IN_ELIM_THM, IN_IMAGE,
        IN_INTER, IN_REAL_INTERVAL, IN_SING, IN_UNION, IN_UNIV,
        IS_REALINTERVAL_CLAUSES, IS_REALINTERVAL_UNIV, PI_POS, REALLIM_ATREAL, .. } := D.core2
  let { REAL_ABS_DIV, REAL_ABS_EXP, REAL_ABS_MUL, REAL_ABS_POS, REAL_ADD_RDISTRIB,
        REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE,
        REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON, REAL_DIV_1, REAL_DIV_RMUL,
        REAL_EXP_0, REAL_EXP_MONO_LE, REAL_EXP_NEG, REAL_EXP_NZ, REAL_EXP_POS_LE,
        REAL_EXP_POS_LT, REAL_INTEGRABLE_ADD, REAL_INTEGRABLE_INTEGRAL,
        REAL_INTEGRABLE_LMUL, REAL_INTEGRABLE_ON_SUBINTERVAL,
        REAL_INTEGRABLE_ON_SUBINTERVAL_GEN, REAL_INTEGRABLE_SUB,
        REAL_INTEGRAL_ABS_BOUND_INTEGRAL, REAL_INTEGRAL_ADD, REAL_INTEGRAL_LMUL,
        REAL_INTEGRAL_POS, REAL_INTEGRAL_SUB, REAL_INTEGRAL_SUBSET_LE, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_LET_TRANS, REAL_LE_DIV, REAL_LE_INV,
        REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_POW_2,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_01,
        REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_INV, REAL_LT_LMUL, REAL_LT_MUL,
        REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LNEG, REAL_MUL_LZERO, REAL_MUL_RID,
        REAL_MUL_RINV, REAL_MUL_RNEG, REAL_MUL_RZERO, REAL_NEGLIGIBLE_SING,
        REAL_NEGLIGIBLE_SUBSET, REAL_NEG_LE0, REAL_NEG_NEG, REAL_POS, REAL_POW_2,
        REAL_POW_MUL, REAL_POW_NEG, REAL_POW_ZERO, .. } := D.core4
  let { SIN_BOUND, SIN_NEG, SQRT_POS_LE, SQRT_POS_LT, SUBSET, SUBSET_UNIV,
        WITHINREAL_UNIV, is_realinterval, real_continuous_atreal, real_div,
        real_integrable_on, .. } := D.core5
  let { COS_TAYLOR2_BOUND, GAUSSIAN_COS_INTEGRABLE, GAUSSIAN_FT_IBP,
        GAUSSIAN_INTEGRAL_SCALED, GAUSSIAN_T2_INTEGRABLE, GAUSSIAN_T_SIN_INTEGRABLE, .. } := BCharacteristicFunctions12
  -- @@SCOPE END

  let GAUSSIAN_COS_INTEGRAL_HAS_DERIV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> &0 <= x + &1")
    let r2 ← REAL_ARITH (← q r"C < C + &1")
    let r3 ← REAL_ARITH (← q r"b + y - b:real = y")
    prove
      r"!a b. &0 < a ==>
     ((\b. real_integral (:real) (\t. exp(--(a * t pow 2 / &2)) * cos(b * t)))
      has_real_derivative
      (--(real_integral (:real)
        (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t)))))
     (atreal b)"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"C = real_integral (:real)
        (\t. t pow 2 * exp(--(a * t pow 2 / &2)))") THEN SUBGOAL_THEN (← q r"&0 <= C") ASSUME_TAC THENL [EXPAND_TAC "C" THEN MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_SIMP_TAC [GAUSSIAN_T2_INTEGRABLE, IN_UNIV] THEN GEN_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_LE_POW_2, REAL_EXP_POS_LE], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y. abs(real_integral (:real)
               (\t. exp(--(a * t pow 2 / &2)) * cos(y * t)) -
              real_integral (:real)
               (\t. exp(--(a * t pow 2 / &2)) * cos(b * t)) +
              (y - b) * real_integral (:real)
               (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t)))
          <= (y - b) pow 2 * C") ASSUME_TAC THENL [X_GEN_TAC (← q r"y:real") THEN SUBGOAL_THEN (← q r"(\t. exp(--(a * t pow 2 / &2)) * cos(y * t))
        real_integrable_on (:real) /\
        (\t. exp(--(a * t pow 2 / &2)) * cos(b * t))
        real_integrable_on (:real) /\
        (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t))
        real_integrable_on (:real)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [GAUSSIAN_COS_INTEGRABLE, GAUSSIAN_T_SIN_INTEGRABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real)
          (\t. exp(--(a * t pow 2 / &2)) * cos(y * t)) -
        real_integral (:real)
          (\t. exp(--(a * t pow 2 / &2)) * cos(b * t)) +
        (y - b) * real_integral (:real)
          (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t)) =
        real_integral (:real)
          (\t. exp(--(a * t pow 2 / &2)) *
               (cos(y * t) - cos(b * t) + (y - b) * t * sin(b * t)))") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM REAL_INTEGRAL_SUB)] THEN SUBGOAL_THEN (← q r"(y - b) * real_integral (:real)
          (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t)) =
         real_integral (:real)
          (\t. (y - b) * (t * exp(--(a * t pow 2 / &2)) * sin(b * t)))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [(← GSYM REAL_INTEGRAL_ADD), REAL_INTEGRABLE_SUB, REAL_INTEGRABLE_LMUL] THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_integral (:real)
       (\t. (y - b) pow 2 *
            (t pow 2 * exp(--(a * t pow 2 / &2))))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\t. exp(--(a * t pow 2 / &2)) *
               (cos(y * t) - cos(b * t) + (y - b) * t * sin(b * t))) =
          (\t. (exp(--(a * t pow 2 / &2)) * cos(y * t) -
                exp(--(a * t pow 2 / &2)) * cos(b * t)) +
               (y - b) * (t * exp(--(a * t pow 2 / &2)) * sin(b * t)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN ASM_SIMP_TAC [GAUSSIAN_T2_INTEGRABLE], ALL_TAC] THEN X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_UNIV] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_EXP] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(a * t pow 2 / &2)) *
         ((y - b:real) pow 2 * t pow 2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN MP_TAC (← SPECL [(← q r"b * t:real"), (← q r"(y - b) * t:real")] COS_TAYLOR2_BOUND) THEN REWRITE_TAC [(← GSYM REAL_ADD_RDISTRIB)] THEN REWRITE_TAC [r3] THEN REWRITE_TAC [REAL_POW_MUL] THEN REAL_ARITH_TAC, REAL_ARITH_TAC], EXPAND_TAC "C" THEN ASM_SIMP_TAC [REAL_INTEGRAL_LMUL, GAUSSIAN_T2_INTEGRABLE] THEN REAL_ARITH_TAC], ALL_TAC] THEN REWRITE_TAC [HAS_REAL_DERIVATIVE_ATREAL, REALLIM_ATREAL] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"e / (C + &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"y:real") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(y - b = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(real_integral (:real)
         (\t. exp(--(a * t pow 2 / &2)) * cos(y * t)) -
        real_integral (:real)
         (\t. exp(--(a * t pow 2 / &2)) * cos(b * t))) /
       (y - b) -
       (--(real_integral (:real)
         (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t))))
       = (real_integral (:real)
           (\t. exp(--(a * t pow 2 / &2)) * cos(y * t)) -
          real_integral (:real)
           (\t. exp(--(a * t pow 2 / &2)) * cos(b * t)) +
          (y - b) * real_integral (:real)
           (\t. t * exp(--(a * t pow 2 / &2)) * sin(b * t))) /
         (y - b)") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(y - b = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"abs(y - b) * C") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_DIV] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(y - b:real) pow 2 * C") THEN CONJ_TAC THENL [FIRST_X_ASSUM (MATCH_ACCEPT_TAC o (SPEC (← q r"y:real"))), REWRITE_TAC [REAL_POW_2] THEN ASM_REAL_ARITH_TAC], MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"abs(y - b) * (C + &1)") THEN CONJ_TAC THENL [ASM_SIMP_TAC [REAL_LT_LMUL, r2], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(C + &1 = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(y - b) * (C + &1) <= e / (C + &1) * (C + &1)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [REAL_LT_IMP_LE, r1], ASM_SIMP_TAC [REAL_DIV_RMUL, REAL_LE_REFL]]])

  let REAL_EQ_RDIV_CANCEL ← prove
    r"!(x:real) c e. ~(e = &0) /\ x * e = c ==> x = c * inv e"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC [(← GSYM REAL_MUL_ASSOC), REAL_MUL_RINV, REAL_MUL_RID])

  let HAS_REAL_DERIVATIVE_ZERO_CONSTANT ← prove
    r"!f c (a:real).
    f a = c /\
    (!x. (f has_real_derivative (&0)) (atreal x))
    ==> !x. f x = c"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← SPECL [(← q r"f:real->real"), (← q r"(:real)"), (← q r"c:real"), (← q r"a:real")] HAS_REAL_DERIVATIVE_ZERO_UNIQUE) THEN REWRITE_TAC [IS_REALINTERVAL_UNIV, IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"y:real") THEN REWRITE_TAC [WITHINREAL_UNIV] THEN ASM_REWRITE_TAC [])

  let GAUSSIAN_FT ← prove
    r"!a b. &0 < a
   ==> ((\t. exp(--(a * t pow 2 / &2)) * cos(b * t)) has_real_integral
        sqrt(&2 * pi / a) * exp(--(b pow 2 / (&2 * a)))) (:real)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\t. exp(--(a * t pow 2 / &2)) * cos(b * t)) real_integrable_on (:real)") ASSUME_TAC THENL [ASM_SIMP_TAC [GAUSSIAN_COS_INTEGRABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) (\t. exp(--(a * t pow 2 / &2)) * cos(b * t)) =
     sqrt(&2 * pi / a) * exp(--(b pow 2 / (&2 * a)))") (fun th => ASM_MESON_TAC [th, REAL_INTEGRABLE_INTEGRAL, HAS_REAL_INTEGRAL_UNIQUE, HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL]) THEN ABBREV_TAC (← q r"Ib = \u:real. real_integral (:real)
    (\t. exp(--(a * t pow 2 / &2)) * cos(u * t))") THEN SUBGOAL_THEN (← q r"real_integral (:real)
    (\t. exp(--(a * t pow 2 / &2)) * cos(b * t)) = (Ib:real->real) b") SUBST1_TAC THENL [EXPAND_TAC "Ib" THEN REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"Fb = \u:real. (Ib:real->real) u * exp(u pow 2 / (&2 * a))") THEN SUBGOAL_THEN (← q r"(Ib:real->real) (&0) = sqrt(&2 * pi / a)") ASSUME_TAC THENL [EXPAND_TAC "Ib" THEN REWRITE_TAC [REAL_MUL_LZERO, COS_0, REAL_MUL_RID] THEN ASM_MESON_TAC [REAL_INTEGRAL_UNIQUE, GAUSSIAN_INTEGRAL_SCALED], ALL_TAC] THEN SUBGOAL_THEN (← q r"(Fb:real->real) (&0) = sqrt(&2 * pi / a)") ASSUME_TAC THENL [EXPAND_TAC "Fb" THEN REWRITE_TAC [REAL_POW_ZERO, ARITH, REAL_MUL_LZERO, real_div, REAL_MUL_LZERO, REAL_EXP_0, REAL_MUL_RID] THEN REWRITE_TAC [(← GSYM real_div)] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:real. ((Fb:real->real) has_real_derivative (&0)) (atreal x)") ASSUME_TAC THENL [X_GEN_TAC (← q r"u:real") THEN EXPAND_TAC "Fb" THEN SUBGOAL_THEN (← q r"real_integral (:real)
       (\t. t * exp(--(a * t pow 2 / &2)) * sin(u * t)) =
      u / a * (Ib:real->real) u") ASSUME_TAC THENL [ASM_SIMP_TAC [GAUSSIAN_FT_IBP] THEN EXPAND_TAC "Ib" THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((Ib:real->real) has_real_derivative
      (--real_integral (:real)
         (\t. t * exp(--(a * t pow 2 / &2)) * sin(u * t))))
      (atreal u)") ASSUME_TAC THENL [EXPAND_TAC "Ib" THEN ASM_SIMP_TAC [GAUSSIAN_COS_INTEGRAL_HAS_DERIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"((Ib:real->real) has_real_derivative
       (--(u / a * (Ib:real->real) u))) (atreal u)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\u:real. exp(u pow 2 / (&2 * a))) has_real_derivative
       (u / a * exp(u pow 2 / (&2 * a)))) (atreal u)") ASSUME_TAC THENL [REAL_DIFF_TAC THEN UNDISCH_TAC (← q r"&0 < a") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = (Ib:real->real) u * (u / a * exp(u pow 2 / (&2 * a))) +
           (--(u / a * (Ib:real->real) u)) * exp(u pow 2 / (&2 * a))") SUBST1_TAC THENL [CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:real. (Fb:real->real) x = Fb (&0)") ASSUME_TAC THENL [ASM_MESON_TAC [HAS_REAL_DERIVATIVE_ZERO_CONSTANT], ALL_TAC] THEN REWRITE_TAC [REAL_EXP_NEG] THEN MATCH_MP_TAC REAL_EQ_RDIV_CANCEL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_EXP_NZ], ALL_TAC] THEN SUBGOAL_THEN (← q r"(Ib:real->real) b * exp(b pow 2 / (&2 * a)) = (Fb:real->real) b") SUBST1_TAC THENL [EXPAND_TAC "Fb" THEN REWRITE_TAC [], ALL_TAC] THEN ASM_MESON_TAC [])

  let GAUSSIAN_FT_SIN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x = --x ==> x = &0")
    let r2 ← REAL_ARITH (← q r"abs x <= x <=> &0 <= x")
    prove
      r"!a b. &0 < a
     ==> ((\t. exp(--(a * t pow 2 / &2)) * sin(b * t)) has_real_integral
          &0) (:real)"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"f = \t:real. exp(--(a * t pow 2 / &2)) * sin(b * t)") THEN SUBGOAL_THEN (← q r"f real_integrable_on (:real)") ASSUME_TAC THENL [EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN EXISTS_TAC (← q r"\t:real. exp(--(a * t pow 2 / &2))") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"sqrt(&2 * pi / a)") THEN ASM_SIMP_TAC [GAUSSIAN_INTEGRAL_SCALED], GEN_TAC THEN REWRITE_TAC [IN_UNIV, REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"exp(--(a * x pow 2 / &2)) * &1") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS, SIN_BOUND] THEN REWRITE_TAC [r2, REAL_EXP_POS_LE], REWRITE_TAC [REAL_MUL_RID, REAL_LE_REFL]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"(f has_real_integral real_integral (:real) f) (:real)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t:real. (f:real->real)(--t) = --(f t)") ASSUME_TAC THENL [EXPAND_TAC "f" THEN GEN_TAC THEN REWRITE_TAC [REAL_POW_NEG, ARITH, SIN_NEG, REAL_MUL_RNEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\t:real. --((f:real->real) t)) has_real_integral
                   real_integral (:real) f) (:real)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"real_integral (:real) (f:real->real)"), (← q r"(:real)")] HAS_REAL_INTEGRAL_REFLECT_GEN) THEN SUBGOAL_THEN (← q r"IMAGE ((--):real->real) (:real) = (:real)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN EXISTS_TAC (← q r"--x:real") THEN REWRITE_TAC [REAL_NEG_NEG], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\t:real. --((f:real->real) t)) has_real_integral
                   --(real_integral (:real) f)) (:real)") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_NEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) f = &0") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN ASM_MESON_TAC [HAS_REAL_INTEGRAL_UNIQUE], ALL_TAC] THEN ASM_MESON_TAC [REAL_INTEGRABLE_INTEGRAL])

  let GAUSSIAN_FT_HALFLINE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x + x = y * z ==> x = y / &2 * z")
    prove
      r"!b. ((\t. exp(--(t pow 2 / &2)) * cos(b * t)) has_real_integral
          sqrt(&2 * pi) / &2 * exp(--(b pow 2 / &2))) {t | &0 <= t}"
      (GEN_TAC THEN ABBREV_TAC (← q r"f = \t:real. exp(--(t pow 2 / &2)) * cos(b * t)") THEN SUBGOAL_THEN (← q r"(f has_real_integral
      sqrt(&2 * pi) * exp(--(b pow 2 / &2))) (:real)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"&1"), (← q r"b:real")] GAUSSIAN_FT) THEN REWRITE_TAC [REAL_LT_01, REAL_MUL_LID, REAL_MUL_RID, REAL_DIV_1] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t:real. (f:real->real)(--t) = f t") ASSUME_TAC THENL [EXPAND_TAC "f" THEN GEN_TAC THEN REWRITE_TAC [REAL_POW_NEG, ARITH, REAL_MUL_LNEG, REAL_NEG_NEG, REAL_MUL_RNEG, COS_NEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on (:real)") ASSUME_TAC THENL [REWRITE_TAC [real_integrable_on] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on {t | &0 <= t}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on {t:real | t <= &0}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f has_real_integral real_integral {t | &0 <= t} f)
                  {t:real | t <= &0}") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"real_integral {t:real | &0 <= t} (f:real->real)"), (← q r"{t:real | &0 <= t}")] HAS_REAL_INTEGRAL_REFLECT_GEN) THEN SUBGOAL_THEN (← q r"IMAGE ((--):real->real) {t | &0 <= t} = {t:real | t <= &0}") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN EXISTS_TAC (← q r"--x:real") THEN ASM_REWRITE_TAC [REAL_NEG_NEG] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. (f:real->real)(--x)) = f") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE th)))))) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], MESON_TAC []])), ALL_TAC] THEN SUBGOAL_THEN (← q r"(f has_real_integral (real_integral {t | &0 <= t} f +
                             real_integral {t | &0 <= t} f))
       ({t:real | &0 <= t} UNION {t | t <= &0})") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"{t:real | &0 <= t} INTER {t | t <= &0} = {&0}") (fun th => REWRITE_TAC [th, REAL_NEGLIGIBLE_SING]) THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM, IN_SING] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"{t:real | &0 <= t} UNION {t | t <= &0} = (:real)") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, IN_UNIV] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t} f + real_integral {t | &0 <= t} f =
       sqrt(&2 * pi) * exp(--(b pow 2 / &2))") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN EXISTS_TAC (← q r"f:real->real") THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t} f =
      sqrt(&2 * pi) / &2 * exp(--(b pow 2 / &2))") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← GSYM th)])) THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [])

  let std_normal_density ← new_definition
    r"std_normal_density (x:real) =
   inv(sqrt(&2 * pi)) * exp(--(x pow 2 / &2))"

  let std_normal_cdf ← new_definition
    r"std_normal_cdf (x:real) =
   real_integral {t | t <= x} std_normal_density"

  let STD_NORMAL_DENSITY_POS ← prove
    r"!x. &0 < std_normal_density x"
    (GEN_TAC THEN REWRITE_TAC [std_normal_density] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_EXP_POS_LT]])

  let STD_NORMAL_DENSITY_NONNEG ← prove
    r"!x. &0 <= std_normal_density x"
    (GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [STD_NORMAL_DENSITY_POS])

  let STD_NORMAL_DENSITY_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < x ==> ~(x = &0)")
    prove
      r"(std_normal_density has_real_integral &1) (:real)"
      (SUBGOAL_THEN (← q r"std_normal_density =
      (\x. inv(sqrt(&2 * pi)) * exp(--(x pow 2 / &2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, std_normal_density], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(sqrt(&2 * pi)) * sqrt(&2 * pi) = &1") ASSUME_TAC THENL [MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"&1") GAUSSIAN_INTEGRAL_SCALED) THEN REWRITE_TAC [REAL_LT_01, REAL_MUL_LID, REAL_DIV_1] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"inv(sqrt(&2 * pi))") (← MATCH_MP HAS_REAL_INTEGRAL_LMUL th)))) THEN REWRITE_TAC [] THEN ASM_REWRITE_TAC [])

  let STD_NORMAL_DENSITY_INTEGRABLE ← prove
    r"std_normal_density real_integrable_on (:real)"
    (MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRAL])

  let STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE ← prove
    r"!x. std_normal_density real_integrable_on {t | t <= x}"
    (GEN_TAC THEN MP_TAC (← ISPECL [(← q r"std_normal_density"), (← q r"(:real)"), (← q r"{t:real | t <= x}")] REAL_INTEGRABLE_ON_SUBINTERVAL_GEN) THEN REWRITE_TAC [SUBSET_UNIV, IS_REALINTERVAL_CLAUSES, STD_NORMAL_DENSITY_INTEGRABLE])

  let STD_NORMAL_CDF_MONO ← prove
    r"!x y. x <= y ==> std_normal_cdf x <= std_normal_cdf y"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [std_normal_cdf] THEN MATCH_MP_TAC REAL_INTEGRAL_SUBSET_LE THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE, IN_ELIM_THM, STD_NORMAL_DENSITY_NONNEG] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC)

  let STD_NORMAL_CDF_BOUNDS ← prove
    r"!x. &0 <= std_normal_cdf x /\ std_normal_cdf x <= &1"
    (GEN_TAC THEN REWRITE_TAC [std_normal_cdf] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_POS THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE, IN_ELIM_THM, STD_NORMAL_DENSITY_NONNEG], MP_TAC (← ISPECL [(← q r"std_normal_density"), (← q r"{t:real | t <= x}"), (← q r"(:real)"), (← q r"real_integral {t:real | t <= x} std_normal_density"), (← q r"&1")] HAS_REAL_INTEGRAL_SUBSET_LE) THEN REWRITE_TAC [SUBSET_UNIV, STD_NORMAL_DENSITY_INTEGRAL, IN_UNIV, STD_NORMAL_DENSITY_NONNEG] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE]])

  let STD_NORMAL_DENSITY_BOUND ← prove
    r"!x. std_normal_density x <= inv(sqrt(&2 * pi))"
    (GEN_TAC THEN REWRITE_TAC [std_normal_density] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC SQRT_POS_LE THEN MP_TAC PI_POS THEN REAL_ARITH_TAC, GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_EXP_0)] THEN REWRITE_TAC [REAL_EXP_MONO_LE] THEN REWRITE_TAC [REAL_NEG_LE0] THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_POS] THEN REWRITE_TAC [REAL_LE_POW_2]])

  let STD_NORMAL_CDF_INTERVAL ← prove
    r"!x y. x <= y ==>
    std_normal_cdf y =
    std_normal_cdf x + real_integral (real_interval[x,y]) std_normal_density"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [std_normal_cdf] THEN SUBGOAL_THEN (← q r"(std_normal_density has_real_integral
    real_integral {t:real | t <= y} std_normal_density) {t | t <= y}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE], ALL_TAC] THEN SUBGOAL_THEN (← q r"(std_normal_density has_real_integral
    (real_integral {t:real | t <= x} std_normal_density +
     real_integral (real_interval[x,y]) std_normal_density)) {t | t <= y}") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"{t:real | t <= y} = {t | t <= x} UNION real_interval[x,y]") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, IN_REAL_INTERVAL] THEN GEN_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE, SUBSET_UNIV], ALL_TAC] THEN MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC (← q r"{x:real}") THEN REWRITE_TAC [REAL_NEGLIGIBLE_SING, SUBSET, IN_INTER, IN_SING, IN_ELIM_THM, IN_REAL_INTERVAL] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [HAS_REAL_INTEGRAL_UNIQUE])

  let STD_NORMAL_CDF_CONTINUOUS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < x ==> ~(x = &0)")
    let r2 ← REAL_ARITH (← q r"x <= y \/ y <= x:real")
    prove
      r"!x. std_normal_cdf real_continuous atreal x"
      (GEN_TAC THEN REWRITE_TAC [real_continuous_atreal] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < sqrt(&2 * pi)") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [PI_POS], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(sqrt(&2 * pi))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"e * sqrt(&2 * pi)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(sqrt(&2 * pi)) * abs(y - x)") THEN CONJ_TAC THENL [DISJ_CASES_TAC r2 THENL [SUBGOAL_THEN (← q r"abs(std_normal_cdf y - std_normal_cdf x) =
        abs(real_integral (real_interval[x,y]) std_normal_density)") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"x:real"), (← q r"y:real")] STD_NORMAL_CDF_INTERVAL) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(sqrt(&2 * pi)) * abs(y - x) =
                     inv(sqrt(&2 * pi)) * (y - x)") SUBST1_TAC THENL [AP_TERM_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC (← ISPEC (← q r"std_normal_density") HAS_REAL_INTEGRAL_BOUND) THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE, SUBSET_UNIV], GEN_TAC THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x':real") STD_NORMAL_DENSITY_NONNEG) THEN MP_TAC (← SPEC (← q r"x':real") STD_NORMAL_DENSITY_BOUND) THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"abs(std_normal_cdf y - std_normal_cdf x) =
        abs(real_integral (real_interval[y,x]) std_normal_density)") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"y:real"), (← q r"x:real")] STD_NORMAL_CDF_INTERVAL) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(sqrt(&2 * pi)) * abs(y - x) =
                     inv(sqrt(&2 * pi)) * (x - y)") SUBST1_TAC THENL [AP_TERM_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC (← ISPEC (← q r"std_normal_density") HAS_REAL_INTEGRAL_BOUND) THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE, SUBSET_UNIV], GEN_TAC THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x':real") STD_NORMAL_DENSITY_NONNEG) THEN MP_TAC (← SPEC (← q r"x':real") STD_NORMAL_DENSITY_BOUND) THEN REAL_ARITH_TAC]], SUBGOAL_THEN (← q r"inv(sqrt(&2 * pi)) * (e * sqrt(&2 * pi)) = e") (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← GSYM th)])) THENL [SUBGOAL_THEN (← q r"~(sqrt(&2 * pi) = &0)") MP_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC []])

  let STD_NORMAL_DENSITY_SYM ← prove
    r"!x. std_normal_density(--x) = std_normal_density x"
    (GEN_TAC THEN REWRITE_TAC [std_normal_density] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_POW_NEG, ARITH] THEN REAL_ARITH_TAC)

  let STD_NORMAL_DENSITY_INTEGRABLE_UPPER_HALFLINE ← prove
    r"std_normal_density real_integrable_on {t | &0 <= t}"
    (MP_TAC (← ISPECL [(← q r"std_normal_density"), (← q r"(:real)"), (← q r"{t:real | &0 <= t}")] REAL_INTEGRABLE_ON_SUBINTERVAL_GEN) THEN REWRITE_TAC [SUBSET_UNIV, STD_NORMAL_DENSITY_INTEGRABLE] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC)

  let STD_NORMAL_CDF_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a = b ==> a + b = &1 ==> a = &1 / &2")
    prove
      r"std_normal_cdf(&0) = &1 / &2"
      (REWRITE_TAC [std_normal_cdf] THEN SUBGOAL_THEN (← q r"real_integral {t:real | t <= &0} std_normal_density =
       real_integral {t:real | &0 <= t} std_normal_density") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(std_normal_density has_real_integral
       real_integral {t:real | &0 <= t} std_normal_density)
       {t:real | t <= &0}") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"std_normal_density"), (← q r"real_integral {t:real | &0 <= t} std_normal_density"), (← q r"{t:real | &0 <= t}")] HAS_REAL_INTEGRAL_REFLECT_GEN) THEN SUBGOAL_THEN (← q r"IMAGE ((--):real->real) {t | &0 <= t} = {t:real | t <= &0}") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN EXISTS_TAC (← q r"--x:real") THEN ASM_REWRITE_TAC [REAL_NEG_NEG] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. std_normal_density(--x)) = std_normal_density") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM, STD_NORMAL_DENSITY_SYM], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE th)))))) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_UPPER_HALFLINE], MESON_TAC []])), ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN EXISTS_TAC (← q r"std_normal_density") THEN EXISTS_TAC (← q r"{t:real | t <= &0}") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV, STD_NORMAL_DENSITY_INTEGRABLE] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t:real | t <= &0} std_normal_density +
       real_integral {t:real | &0 <= t} std_normal_density = &1") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(std_normal_density has_real_integral
       (real_integral {t:real | t <= &0} std_normal_density +
        real_integral {t:real | &0 <= t} std_normal_density))
       ({t:real | t <= &0} UNION {t | &0 <= t})") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV, STD_NORMAL_DENSITY_INTEGRABLE] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_UPPER_HALFLINE], SUBGOAL_THEN (← q r"{t:real | t <= &0} INTER {t | &0 <= t} = {&0}") (fun th => REWRITE_TAC [th, REAL_NEGLIGIBLE_SING]) THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM, IN_SING] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"{t:real | t <= &0} UNION {t | &0 <= t} = (:real)") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, IN_UNIV] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN EXISTS_TAC (← q r"std_normal_density") THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [STD_NORMAL_DENSITY_INTEGRAL], ALL_TAC] THEN ASM_MESON_TAC [r1])

  let SQRT_2PI_INV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < x ==> ~(x = &0)")
    prove
      r"inv(sqrt(&2 * pi)) * sqrt(&2 * pi) = &1"
      (MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC)

  let SQRT_2PI_CANCEL ← prove
    r"!x:real. inv(sqrt(&2 * pi)) * sqrt(&2 * pi) * x = x"
    (GEN_TAC THEN REWRITE_TAC [REAL_MUL_ASSOC, SQRT_2PI_INV, REAL_MUL_LID])

  let STD_NORMAL_CHAR_FN_RE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&2 * &1:real = &2")
    let r2 ← REAL_ARITH (← q r"(a * b) * c:real = a * (b * c)")
    prove
      r"!t. ((\x. std_normal_density x * cos(t * x)) has_real_integral
          exp(--(t pow 2 / &2))) (:real)"
      (GEN_TAC THEN REWRITE_TAC [std_normal_density] THEN REWRITE_TAC [r2] THEN MP_TAC (← REWRITE_RULE [REAL_MUL_LID, REAL_DIV_1, r1] (← MP (← SPECL [(← q r"&1"), (← q r"t:real")] GAUSSIAN_FT) REAL_LT_01)) THEN DISCH_THEN (fun th => tactic_of do pure (ACCEPT_TAC (← REWRITE_RULE [SQRT_2PI_CANCEL] (← BETA_RULE (← SPEC (← q r"inv(sqrt(&2 * pi))") (← MATCH_MP HAS_REAL_INTEGRAL_LMUL th)))))))

  let STD_NORMAL_CHAR_FN_IM ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(a * b) * c:real = a * (b * c)")
    prove
      r"!t. ((\x. std_normal_density x * sin(t * x)) has_real_integral
          &0) (:real)"
      (GEN_TAC THEN REWRITE_TAC [std_normal_density] THEN REWRITE_TAC [r1] THEN MP_TAC (← REWRITE_RULE [REAL_MUL_LID, REAL_DIV_1] (← MP (← SPECL [(← q r"&1"), (← q r"t:real")] GAUSSIAN_FT_SIN) REAL_LT_01)) THEN DISCH_THEN (fun th => tactic_of do pure (ACCEPT_TAC (← REWRITE_RULE [REAL_MUL_RZERO] (← BETA_RULE (← SPEC (← q r"inv(sqrt(&2 * pi))") (← MATCH_MP HAS_REAL_INTEGRAL_LMUL th)))))))

  -- @@RETURN BEGIN
  return { GAUSSIAN_COS_INTEGRAL_HAS_DERIV, REAL_EQ_RDIV_CANCEL,
           HAS_REAL_DERIVATIVE_ZERO_CONSTANT, GAUSSIAN_FT, GAUSSIAN_FT_SIN,
           GAUSSIAN_FT_HALFLINE, std_normal_density, std_normal_cdf,
           STD_NORMAL_DENSITY_POS, STD_NORMAL_DENSITY_NONNEG,
           STD_NORMAL_DENSITY_INTEGRAL, STD_NORMAL_DENSITY_INTEGRABLE,
           STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE, STD_NORMAL_CDF_MONO,
           STD_NORMAL_CDF_BOUNDS, STD_NORMAL_DENSITY_BOUND, STD_NORMAL_CDF_INTERVAL,
           STD_NORMAL_CDF_CONTINUOUS, STD_NORMAL_DENSITY_SYM,
           STD_NORMAL_DENSITY_INTEGRABLE_UPPER_HALFLINE, STD_NORMAL_CDF_ZERO,
           SQRT_2PI_INV, SQRT_2PI_CANCEL, STD_NORMAL_CHAR_FN_RE, STD_NORMAL_CHAR_FN_IM }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 9307 to 10073            -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions14 where
  -- @@FIELDS
  ABS_LE_EXP_QUARTER : thm
  ABS_X_GAUSSIAN_BOUND : thm
  GAUSSIAN_QUARTER_INTEGRABLE : thm
  X_GAUSSIAN_INTEGRABLE : thm
  IMAGE_NEG_UNIV_REAL : thm
  STD_NORMAL_MEAN_ZERO : thm
  STD_NORMAL_MEAN_ZERO_INTEGRAL : thm
  DERIV_NEG_X_GAUSSIAN : thm
  X2_MINUS_1_GAUSSIAN_HAS_INTEGRAL_0 : thm
  X2_GAUSSIAN_HAS_INTEGRAL : thm
  STD_NORMAL_SECOND_MOMENT : thm
  STD_NORMAL_SECOND_MOMENT_INTEGRAL : thm
  ABS_GE_IFF_POW2_GE : thm
  MARKOV_SECOND_MOMENT : thm
  SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS : thm
  CONVERGENCE_SET_IN_EVENTS : thm
  CONVERGES_AS_FROM_RATE : thm
  CONVERGES_IN_PROB_AE_SUBSEQUENCE : thm
  INTERS_TAIL_UNIONS_SUBSET_COMPL : thm
  BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ : thm
  INFINITE_EXTRACT_SUBSEQ : thm
  REALLIM_SUBSEQ_SAME_LIMIT : thm
  CONTINUOUS_LIMIT_SANDWICH : thm
  STRICTLY_INCREASING_GE : thm
  REALLIM_SUBSEQUENCE : thm
  CONVERGES_IN_PROB_SUBSEQUENCE : thm
  CONVERGES_IN_PROB_SUBSEQUENCE_PRINCIPLE : thm
  SIMPLE_CDF_AS_EXPECTATION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions14 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions12 : CharacteristicFunctions12) (BCharacteristicFunctions13 : CharacteristicFunctions13) :
    ExceptT String IO CharacteristicFunctions14 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_DIFFERENTIABLE_TAC, REAL_DIFF_TAC,
        REAL_FIELD, REAL_RAT_REDUCE_CONV, .. } := D
  let { ADAPTIVE_SELECTOR_DEP, ARITH_EQ, CONVERGENT_BOUNDED_MONOTONE, ETA_AX,
        EXTENSION, FIRST_BOREL_CANTELLI, FORALL_IN_GSPEC, FUN_EQ_THM, GE,
        HAS_REAL_INTEGRAL_ADD, HAS_REAL_INTEGRAL_ALT, HAS_REAL_INTEGRAL_INTEGRABLE,
        HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_NEG, HAS_REAL_INTEGRAL_REFLECT_GEN, .. } := D.core1
  let { HAS_REAL_INTEGRAL_UNIQUE, INTEGRABLE_SUBINTERVALS_IMP_REAL_MEASURABLE, IN_DIFF,
        IN_ELIM_THM, IN_IMAGE, IN_INTERS, IN_UNIONS, IN_UNIV, LE_REFL,
        LIMINF_EVENTS_ALT, LIMINF_EVENTS_IN_EVENTS, LIMSUP_EVENTS_IN_EVENTS, LT,
        LT_IMP_LE, MARKOV_INEQUALITY_SIMPLE, MONOTONE_SUBSEQUENCE, NOT_LT,
        OFF_LIMSUP_CONVERGES, PI_POS, PROB_CARRIER_IN_EVENTS, PROB_COMPL,
        PROB_DIFF_IN_EVENTS, PROB_INDEXED_INTER_IN_EVENTS, PROB_LE_1, PROB_MONO,
        PROB_POSITIVE, RANDOM_VARIABLE_ABS, RANDOM_VARIABLE_OPEN_INTERVAL,
        RANDOM_VARIABLE_SUB, .. } := D.core2
  let { REALLIM_SEQUENTIALLY, REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NEG, REAL_ABS_NUM,
        REAL_ABS_REFL, REAL_ARCH_INV_SUC, REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE,
        REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON, REAL_DIV_1, REAL_DIV_LMUL,
        REAL_EQ_IMP_LE, REAL_EXP_ADD, REAL_EXP_LE_X, REAL_EXP_POS_LE, REAL_EXP_POS_LT,
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR, REAL_INTEGRABLE_CONTINUOUS,
        REAL_INTEGRABLE_INTEGRAL, REAL_INTEGRABLE_LMUL, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_LET_TRANS, REAL_LE_DIV, REAL_LE_DIV2_EQ,
        REAL_LE_POW_2, REAL_LE_RMUL, REAL_LE_SQUARE_ABS, REAL_LE_TRANS, REAL_LT_IMP_LE,
        REAL_LT_IMP_NZ, REAL_LT_INV, REAL_LT_INV_EQ, REAL_LT_LDIV_EQ, REAL_LT_LMUL,
        REAL_LT_TRANS, REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE,
        REAL_MUL_LID, REAL_MUL_LINV, REAL_NEG_NEG, REAL_NOT_LT, REAL_POW2_ABS,
        REAL_POW_2, REAL_POW_INV, REAL_POW_LT, REAL_POW_LT2, REAL_SUB_RZERO,
        REAL_SUMMABLE_COMPARISON, REAL_SUMMABLE_GP, RV_PREIMAGE_GE, SELECT_AX,
        SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_INDICATOR, .. } := D.core4
  let { SIMPLE_RV_SQUARE, SQRT_POS_LE, SQRT_POS_LT, SQRT_POW_2, SUBSEQUENCE_STEPWISE,
        SUBSET, SUBSET_REAL_INTERVAL, TRANSITIVE_STEPWISE_LT, converges_as,
        converges_in_prob, indicator_fn, num_RECURSION, random_variable,
        real_continuous_atreal, real_ge, simple_rv, .. } := D.core5
  let { simple_cdf, .. } := BCharacteristicFunctions01
  let { GAUSSIAN_EXP_DECAY, GAUSSIAN_INTEGRAL_SCALED, .. } := BCharacteristicFunctions12
  let { STD_NORMAL_DENSITY_SYM, std_normal_density, .. } := BCharacteristicFunctions13
  -- @@SCOPE END

  let ABS_LE_EXP_QUARTER ← prove
    r"!x:real. abs(x) <= exp(x pow 2 / &4)"
    (GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 + x pow 2 / &4") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"&0 <= (x / &2 - &1) pow 2 /\ &0 <= (x / &2 + &1) pow 2") MP_TAC THENL [REWRITE_TAC [REAL_LE_POW_2], REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC], REWRITE_TAC [REAL_EXP_LE_X]])

  let ABS_X_GAUSSIAN_BOUND ← prove
    r"!x:real. abs(x * exp(--(x pow 2 / &2))) <= exp(--(x pow 2 / &4))"
    (GEN_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(exp(--(x pow 2 / &2))) = exp(--(x pow 2 / &2))") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT], ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--(x pow 2 / &4)) =
                exp(x pow 2 / &4) * exp(--(x pow 2 / &2))") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_EXP_ADD)] THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REWRITE_TAC [ABS_LE_EXP_QUARTER], MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC [REAL_EXP_POS_LT]])

  let GAUSSIAN_QUARTER_INTEGRABLE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 / &2 * t pow 2 / &2 = t pow 2 / &4")
    prove
      r"(\t. exp(--(t pow 2 / &4))) real_integrable_on (:real)"
      (MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"sqrt(&2 * pi / (&1 / &2))") THEN MP_TAC (← SPEC (← q r"&1 / &2") GAUSSIAN_INTEGRAL_SCALED) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [r1])

  let X_GAUSSIAN_INTEGRABLE ← prove
    r"(\x. x * exp(--(x pow 2 / &2))) real_integrable_on (:real)"
    (MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN EXISTS_TAC (← q r"\t. exp(--(t pow 2 / &4))") THEN REWRITE_TAC [GAUSSIAN_QUARTER_INTEGRABLE, IN_UNIV, ABS_X_GAUSSIAN_BOUND] THEN MATCH_MP_TAC INTEGRABLE_SUBINTERVALS_IMP_REAL_MEASURABLE THEN REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC)

  let IMAGE_NEG_UNIV_REAL ← prove
    r"IMAGE (--) (:real) = (:real)"
    (REWRITE_TAC [EXTENSION, IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN EXISTS_TAC (← q r"--x:real") THEN REWRITE_TAC [REAL_NEG_NEG])

  let STD_NORMAL_MEAN_ZERO ← prove
    r"((\x. x * std_normal_density x) has_real_integral &0) (:real)"
    (SUBGOAL_THEN (← q r"(\x. x * std_normal_density x) real_integrable_on (:real)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\x. x * std_normal_density x) =
    (\x. inv(sqrt(&2 * pi)) * (x * exp(--(x pow 2 / &2))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, std_normal_density] THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN REWRITE_TAC [X_GAUSSIAN_INTEGRABLE]], ALL_TAC] THEN FIRST_ASSUM (MP_TAC o (MATCH_MP REAL_INTEGRABLE_INTEGRAL)) THEN ABBREV_TAC (← q r"k = real_integral (:real) (\x. x * std_normal_density x)") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\x. --(x * std_normal_density x)) has_real_integral k) (:real)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\x. --(x * std_normal_density x)) =
     (\x. (--x) * std_normal_density(--x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, STD_NORMAL_DENSITY_SYM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\x:real. x * std_normal_density x"), (← q r"k:real"), (← q r"(:real)")] HAS_REAL_INTEGRAL_REFLECT_GEN) THEN REWRITE_TAC [IMAGE_NEG_UNIV_REAL] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. --(x * std_normal_density x)) has_real_integral (--k)) (:real)") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_NEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"k:real = &0") SUBST_ALL_TAC THENL [SUBGOAL_THEN (← q r"k:real = --k") MP_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN EXISTS_TAC (← q r"\x:real. --(x * std_normal_density x)") THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC], ASM_REWRITE_TAC []])

  let STD_NORMAL_MEAN_ZERO_INTEGRAL ← prove
    r"real_integral (:real) (\x. x * std_normal_density x) = &0"
    (MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN REWRITE_TAC [STD_NORMAL_MEAN_ZERO])

  let DERIV_NEG_X_GAUSSIAN ← prove
    r"!x. ((\x. --x * exp(--(x pow 2 / &2))) has_real_derivative
        ((x pow 2 - &1) * exp(--(x pow 2 / &2)))) (atreal x)"
    (GEN_TAC THEN REAL_DIFF_TAC THEN CONV_TAC REAL_FIELD)

  let X2_MINUS_1_GAUSSIAN_HAS_INTEGRAL_0 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"--a * x:real = --(a * x)")
    let r2 ← REAL_ARITH (← q r"--b * x:real = --(b * x)")
    let r3 ← REAL_ARITH (← q r"abs fb < e / &2 /\ abs fa < e / &2
     ==> abs(fb - fa) < e")
    let r4 ← REAL_ARITH (← q r"&1 / &2 * t pow 2 / &2 = t pow 2 / &4")
    prove
      r"((\x. (x pow 2 - &1) * exp(--(x pow 2 / &2))) has_real_integral &0)
     (:real)"
      (REWRITE_TAC [HAS_REAL_INTEGRAL_ALT, IN_UNIV] THEN CONJ_TAC THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"&1 / &2"), (← q r"e:real")] GAUSSIAN_EXP_DECAY) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [r4] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"B:real") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"B:real") THEN ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"a <= --B /\ B <= b") STRIP_ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET_REAL_INTERVAL])) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"a <= b:real") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[a,b])
         (\x. (x pow 2 - &1) * exp(--(x pow 2 / &2))) =
       (--b * exp(--(b pow 2 / &2))) - (--a * exp(--(a pow 2 / &2)))") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR THEN ASM_REWRITE_TAC [DERIV_NEG_X_GAUSSIAN] THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON THEN REWRITE_TAC [REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE] THEN REPEAT STRIP_TAC THEN REAL_DIFFERENTIABLE_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN MATCH_MP_TAC r3 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"exp(--(b pow 2 / &4))") THEN CONJ_TAC THENL [ONCE_REWRITE_TAC [r2] THEN REWRITE_TAC [REAL_ABS_NEG, ABS_X_GAUSSIAN_BOUND], SUBGOAL_THEN (← q r"&2 * exp(--(b pow 2 / &4)) < e") MP_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (SPEC (← q r"b:real"))) THEN ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"b pow 2 / &4") REAL_EXP_POS_LE) THEN REAL_ARITH_TAC]], MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"exp(--(a pow 2 / &4))") THEN CONJ_TAC THENL [ONCE_REWRITE_TAC [r1] THEN REWRITE_TAC [REAL_ABS_NEG, ABS_X_GAUSSIAN_BOUND], SUBGOAL_THEN (← q r"&2 * exp(--(a pow 2 / &4)) < e") MP_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (SPEC (← q r"a:real"))) THEN ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"a pow 2 / &4") REAL_EXP_POS_LE) THEN REAL_ARITH_TAC]]])

  let X2_GAUSSIAN_HAS_INTEGRAL ← prove
    r"((\x. x pow 2 * exp(--(x pow 2 / &2))) has_real_integral sqrt(&2 * pi))
   (:real)"
    (SUBGOAL_THEN (← q r"(\x. x pow 2 * exp(--(x pow 2 / &2))) =
     (\x. (x pow 2 - &1) * exp(--(x pow 2 / &2)) +
          exp(--(x pow 2 / &2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt(&2 * pi) = &0 + sqrt(&2 * pi)") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL [REWRITE_TAC [X2_MINUS_1_GAUSSIAN_HAS_INTEGRAL_0], MP_TAC (← SPEC (← q r"&1") GAUSSIAN_INTEGRAL_SCALED) THEN ANTS_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_MUL_LID, REAL_DIV_1]])

  let STD_NORMAL_SECOND_MOMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < x ==> ~(x = &0)")
    prove
      r"((\x. x pow 2 * std_normal_density x) has_real_integral &1) (:real)"
      (SUBGOAL_THEN (← q r"(\x. x pow 2 * std_normal_density x) =
       (\x. inv(sqrt(&2 * pi)) * (x pow 2 * exp(--(x pow 2 / &2))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, std_normal_density] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 = inv(sqrt(&2 * pi)) * sqrt(&2 * pi)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC PI_POS THEN REAL_ARITH_TAC, MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN REWRITE_TAC [X2_GAUSSIAN_HAS_INTEGRAL]])

  let STD_NORMAL_SECOND_MOMENT_INTEGRAL ← prove
    r"real_integral (:real) (\x. x pow 2 * std_normal_density x) = &1"
    (MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN REWRITE_TAC [STD_NORMAL_SECOND_MOMENT])

  let ABS_GE_IFF_POW2_GE ← prove
    r"!x M. &0 <= M ==> (abs(x) >= M <=> x pow 2 >= M pow 2)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [real_ge] THEN SUBGOAL_THEN (← q r"M = abs(M:real)") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_SQUARE_ABS, REAL_POW2_ABS]])

  let MARKOV_SECOND_MOMENT ← prove
    r"!p:A prob_space (X:A->real) M.
     simple_rv p X /\ &0 < M
     ==> prob p {a | a IN prob_carrier p /\ abs(X a) >= M} <=
         simple_expectation p (\x. X x pow 2) / M pow 2"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{a:A | a IN prob_carrier p /\ abs((X:A->real) a) >= M} =
     {a | a IN prob_carrier p /\ (\a. X a pow 2) a >= M pow 2}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"a:A") THEN BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC ABS_GE_IFF_POW2_GE THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\a:A. (X:A->real) a pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SQUARE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC MARKOV_INEQUALITY_SIMPLE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_LE_POW_2], ASM_SIMP_TAC [REAL_POW_LT]])

  let SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS ← prove
    r"!p:A prob_space (X:num->A->real) C.
     (!n. simple_rv p (X n)) /\
     &0 < C /\
     (!n. simple_expectation p (\x. (X:num->A->real) n x pow 2) <= C)
     ==>
     !e. &0 < e ==>
       ?M. &0 < M /\
       !n:num.
         prob (p:A prob_space) {a | a IN prob_carrier p /\
                                     abs((X:num->A->real) n a) >= M} < e"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN ABBREV_TAC (← q r"M = sqrt(C / e) + &1") THEN EXISTS_TAC (← q r"M:real") THEN SUBGOAL_THEN (← q r"&0 <= sqrt(C / e)") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC [REAL_LT_IMP_LE], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < M") ASSUME_TAC THENL [EXPAND_TAC "M" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"C / e < (M:real) pow 2") ASSUME_TAC THENL [EXPAND_TAC "M" THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"sqrt(C / e) pow 2") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC [REAL_LT_IMP_LE], MATCH_MP_TAC REAL_POW_LT2 THEN ASM_REWRITE_TAC [ARITH_EQ] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < (M:real) pow 2") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(C:real) / (M:real) pow 2 < e") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"(e:real) * (C / e)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_DIV_LMUL THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {a | a IN prob_carrier p /\
       abs((X:num->A->real) n a) >= M} <=
     simple_expectation p (\x. X n x pow 2) / (M:real) pow 2") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"M:real")] MARKOV_SECOND_MOMENT) THEN REWRITE_TAC [ETA_AX] THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. (X:num->A->real) n x pow 2) /
     (M:real) pow 2 <= (C:real) / (M:real) pow 2") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LE_DIV2_EQ] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"(C:real) / (M:real) pow 2") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space) (\x. (X:num->A->real) n x pow 2) / (M:real) pow 2") THEN ASM_REWRITE_TAC [])

  let CONVERGENCE_SET_IN_EVENTS ← prove
    r"!p:A prob_space (X:num->A->real) (L:A->real).
     (!n. random_variable p (X n)) /\ random_variable p L
     ==> {x | x IN prob_carrier p /\
              ((\n. X n x) ---> L x) sequentially} IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!n:num k:num.
    {x:A | x IN prob_carrier p /\
      abs ((X:num->A->real) n x - (L:A->real) x) < inv(&k + &1)}
    IN prob_events (p:A prob_space)") ASSUME_TAC THENL [REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
       abs ((X:num->A->real) n x - (L:A->real) x) < inv(&k + &1)} =
      {x | x IN prob_carrier p /\
       --(inv(&k + &1)) < X n x - L x /\ X n x - L x < inv(&k + &1)}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC RANDOM_VARIABLE_OPEN_INTERVAL THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX]], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
       ((\n. (X:num->A->real) n x) ---> (L:A->real) x) sequentially} =
     INTERS {liminf_events
       (\n. {x:A | x IN prob_carrier p /\
         abs (X n x - L x) < inv(&k + &1)}) | k IN (:num)}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION] THEN X_GEN_TAC (← q r"w:A") THEN EQ_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_INTERS, FORALL_IN_GSPEC, IN_UNIV] THEN STRIP_TAC THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [LIMINF_EVENTS_ALT, IN_ELIM_THM] THEN UNDISCH_TAC (← q r"((\n. (X:num->A->real) n (w:A)) ---> (L:A->real) w) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"inv(&k + &1)"))) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"nn:num") THEN REWRITE_TAC [GE] THEN DISCH_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"nn:num"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], REWRITE_TAC [IN_INTERS, FORALL_IN_GSPEC, IN_UNIV, IN_ELIM_THM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(w:A) IN prob_carrier (p:A prob_space)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN REWRITE_TAC [LIMINF_EVENTS_ALT, IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"mm:num") (MP_TAC o (SPEC (← q r"mm:num")))) THEN REWRITE_TAC [GE, LE_REFL, IN_ELIM_THM] THEN SIMP_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"e:real") REAL_ARCH_INV_SUC) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"k:num")) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN REWRITE_TAC [LIMINF_EVENTS_ALT, IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"mm:num")) THEN EXISTS_TAC (← q r"mm:num") THEN X_GEN_TAC (← q r"nn:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"nn:num"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [GE], ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"inv(&k + &1)") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC LIMINF_EVENTS_IN_EVENTS THEN GEN_TAC THEN ASM_REWRITE_TAC [])

  let CONVERGES_AS_FROM_RATE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 <= q /\ q <= &1 ==> q = &1")
    let r2 ← REAL_ARITH (← q r"&0 <= q /\ q < b ==> abs q <= b")
    prove
      r"!p:A prob_space X L (r:num->num).
       (!n. random_variable p (X n)) /\ random_variable p L /\
       (!k. r k < r(SUC k)) /\
       (!k. prob p {x:A | x IN prob_carrier p /\
                          abs(X (r(SUC k)) x - L x) >= inv(&2 pow k)} < inv(&2 pow k))
       ==> converges_as p (\k x. X (r k) x) L"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"B = \k. {x:A | x IN prob_carrier p /\ abs((X:num->A->real) (r(SUC k)) x - L x) >= inv(&2 pow k)}") THEN SUBGOAL_THEN (← q r"!k. (B:num->A->bool) k IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "B" THEN MATCH_MP_TAC RV_PREIMAGE_GE THEN MATCH_MP_TAC RANDOM_VARIABLE_ABS THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (limsup_events (B:num->A->bool)) = &0") ASSUME_TAC THENL [MATCH_MP_TAC FIRST_BOREL_CANTELLI THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN EXISTS_TAC (← q r"\k:num. inv(&2 pow k)") THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM REAL_POW_INV)] THEN MATCH_MP_TAC REAL_SUMMABLE_GP THEN REWRITE_TAC [REAL_ABS_INV, REAL_ABS_NUM] THEN CONV_TAC REAL_RAT_REDUCE_CONV, EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], EXPAND_TAC "B" THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN REWRITE_TAC [converges_as] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. \x:A. (X:num->A->real) (r k) x"), (← q r"L:A->real")] CONVERGENCE_SET_IN_EVENTS) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC [ETA_AX], ASM_REWRITE_TAC []], ALL_TAC] THEN BETA_TAC THEN DISCH_TAC THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [ALL_TAC, MATCH_MP_TAC PROB_LE_1 THEN ASM_REWRITE_TAC []] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob p (prob_carrier p DIFF limsup_events (B:num->A->bool))") THEN CONJ_TAC THENL [ASM_SIMP_TAC [PROB_COMPL, LIMSUP_EVENTS_IN_EVENTS] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_SIMP_TAC [PROB_CARRIER_IN_EVENTS, LIMSUP_EVENTS_IN_EVENTS], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"X:num->A->real"), (← q r"L:A->real"), (← q r"r:num->num"), (← q r"x:A"), (← q r"B:num->A->bool"), (← q r"p:A prob_space")] OFF_LIMSUP_CONVERGES) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN EXPAND_TAC "B" THEN REWRITE_TAC []])

  let CONVERGES_IN_PROB_AE_SUBSEQUENCE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= q ==> abs(q - &0) < e ==> q < e")
    let r2 ← ARITH_RULE (← q r"NN <= NN + m + 1")
    prove
      r"!p:A prob_space X L.
       (!n. random_variable p (X n)) /\ random_variable p L /\
       converges_in_prob p X L
       ==> ?r:num->num. (!k. r k < r(SUC k)) /\
                         converges_as p (\k x. X (r k) x) L"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPEC (← q r"\k n. prob p {x:A | x IN prob_carrier p /\ abs((X:num->A->real) n x - L x) >= inv(&2 pow k)} < inv(&2 pow k)") ADAPTIVE_SELECTOR_DEP) THEN ANTS_TAC THENL [REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"k:num"), (← q r"m:num")] THEN FIRST_ASSUM (MP_TAC o ((SPEC (← q r"inv(&2 pow k)")) o (REWRITE_RULE [converges_in_prob]))) THEN ANTS_TAC THENL [REWRITE_TAC [REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"inv(&2 pow k)"))) THEN ANTS_TAC THENL [REWRITE_TAC [REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"NN:num")) THEN EXISTS_TAC (← q r"NN + m + 1") THEN CONJ_TAC THENL [ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"NN + m + 1"))) THEN REWRITE_TAC [r2] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC RV_PREIMAGE_GE THEN MATCH_MP_TAC RANDOM_VARIABLE_ABS THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:num->num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"r:num->num") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC CONVERGES_AS_FROM_RATE THEN ASM_REWRITE_TAC [])

  let INTERS_TAIL_UNIONS_SUBSET_COMPL ← prove
    r"!p:A prob_space (X:num->A->real) (L:A->real) (e:real).
     &0 < e /\
     (!n. {x:A | x IN prob_carrier p /\
       abs (X n x - L x) >= e} IN prob_events p)
     ==>
     INTERS {UNIONS {{x:A | x IN prob_carrier p /\
       abs (X n' x - L x) >= e} | n' >= n} | n IN (:num)}
     SUBSET
     prob_carrier p DIFF
       {x:A | x IN prob_carrier p /\
         ((\n. X n x) ---> L x) sequentially}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [SUBSET, IN_INTERS, IN_DIFF, IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN CONJ_TAC THENL [FIRST_ASSUM (MP_TAC o (SPEC (← q r"UNIONS {{x:A | x IN prob_carrier (p:A prob_space) /\
      abs ((X:num->A->real) n' x - (L:A->real) x) >= e} | n' >= 0}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"0") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_UNIONS, IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"k:num") STRIP_ASSUME_TAC) MP_TAC)) THEN FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN SIMP_TAC [], REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (SPEC (← q r"e:real")))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN FIRST_ASSUM (MP_TAC o (SPEC (← q r"UNIONS {{x:A | x IN prob_carrier (p:A prob_space) /\
       abs ((X:num->A->real) n' x - (L:A->real) x) >= e} | n' >= N}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"N:num") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_UNIONS, IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC) MP_TAC)) THEN FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m:num"))) THEN UNDISCH_TAC (← q r"m >= N:num") THEN REWRITE_TAC [GE] THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC])

  let BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ ← prove
    r"!f:num->real b.
     (!n. abs(f n) <= b)
     ==> ?l r. (!m n. m < n ==> r m < r n) /\
               ((\k. f(r k)) ---> l) sequentially"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"f:num->real") MONOTONE_SUBSEQUENCE) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:num->num") (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC)) THENL [MP_TAC (← SPECL [(← q r"\k:num. (f:num->real)(r k)"), (← q r"b:real")] CONVERGENT_BOUNDED_MONOTONE) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN ASM_REWRITE_TAC [], DISJ1_TAC THEN ASM_MESON_TAC [LE_REFL, NOT_LT, LT_IMP_LE]], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"l:real")) THEN EXISTS_TAC (← q r"l:real") THEN EXISTS_TAC (← q r"r:num->num") THEN ASM_REWRITE_TAC [REALLIM_SEQUENTIALLY], MP_TAC (← SPECL [(← q r"\k:num. (f:num->real)(r k)"), (← q r"b:real")] CONVERGENT_BOUNDED_MONOTONE) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN ASM_REWRITE_TAC [], DISJ2_TAC THEN ASM_MESON_TAC [LE_REFL, NOT_LT, LT_IMP_LE]], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"l:real")) THEN EXISTS_TAC (← q r"l:real") THEN EXISTS_TAC (← q r"r:num->num") THEN ASM_REWRITE_TAC [REALLIM_SEQUENTIALLY]])

  let INFINITE_EXTRACT_SUBSEQ ← prove
    r"!P:num->bool. (!N:num. ?n. N <= n /\ P n)
     ==> ?r:num->num. (!m n. m < n ==> r m < r n) /\ (!k. P (r k))"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!m:num. ?n. m < n /\ (P:num->bool) n") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m + 1"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!m:num. m < (@n. m < n /\ (P:num->bool) n) /\ P(@n. m < n /\ P n)") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m:num"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"w:num") STRIP_ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"\n:num. m < n /\ (P:num->bool) n"), (← q r"w:num")] SELECT_AX) THEN BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"@n:num. 0 < n /\ P n"), (← q r"\(prev:num) (k:num). @n:num. prev < n /\ P n")] num_RECURSION) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:num->num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"r:num->num") THEN SUBGOAL_THEN (← q r"!k:num. (r:num->num) k < r(SUC k)") ASSUME_TAC THENL [INDUCT_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC TRANSITIVE_STEPWISE_LT THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, INDUCT_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []])

  let REALLIM_SUBSEQ_SAME_LIMIT ← prove
    r"!f:num->real L b.
     (!n. abs(f n) <= b) /\
     (!r:num->num. (!m n. m < n ==> r m < r n)
          ==> ?s:num->num. (!m n. m < n ==> s m < s n) /\
                  ((\k. f(r(s k))) ---> L) sequentially)
     ==> (f ---> L) sequentially"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"?N:num. !n. N <= n ==> abs((f:num->real) n - L) < e") THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!N:num. ?n. N <= n /\ ~(abs((f:num->real) n - L) < e)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?r1:num->num. (!m n:num. m < n ==> r1 m < r1 n) /\
                   (!k:num. ~(abs((f:num->real)(r1 k) - L) < e))") STRIP_ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"\n:num. ~(abs((f:num->real) n - L) < e)") INFINITE_EXTRACT_SUBSEQ) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"r1:num->num"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"s1:num->num") STRIP_ASSUME_TAC) THEN UNDISCH_TAC (← q r"((\k:num. (f:num->real)((r1:num->num)((s1:num->num) k))) ---> (L:real)) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:num")) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"M:num"))) THEN REWRITE_TAC [LE_REFL] THEN BETA_TAC THEN ASM_MESON_TAC [])

  let CONTINUOUS_LIMIT_SANDWICH ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a <= l /\ l <= a ==> l = a")
    prove
      r"!f x l. f real_continuous (atreal x) /\
             (!h. &0 < h ==> f(x - h) <= l /\ l <= f(x + h))
             ==> l = f x"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(f:real->real) real_continuous (atreal x)") THEN REWRITE_TAC [real_continuous_atreal] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(f:real->real) x - l"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"d:real") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x - d / &2"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"d / &2"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(f:real->real) real_continuous (atreal x)") THEN REWRITE_TAC [real_continuous_atreal] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"l - (f:real->real) x"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"d:real") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x + d / &2"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"d / &2"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC])

  let STRICTLY_INCREASING_GE ← prove
    r"!(r:num->num). (!m n. m < n ==> r m < r n) ==> !k. k <= r k"
    (GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL [ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"k:num"), (← q r"SUC k")])) THEN REWRITE_TAC [LT] THEN ASM_ARITH_TAC])

  let REALLIM_SUBSEQUENCE ← prove
    r"!(f:num->real) l (r:num->num).
     (f ---> l) sequentially /\ (!m n. m < n ==> r m < r n)
     ==> ((\k. f(r k)) ---> l) sequentially"
    (REPEAT GEN_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN STRIP_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MP_TAC (← SPEC (← q r"r:num->num") STRICTLY_INCREASING_GE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"k:num"))) THEN ASM_ARITH_TAC)

  let CONVERGES_IN_PROB_SUBSEQUENCE ← prove
    r"!p:A prob_space X L (r:num->num).
     converges_in_prob p X L /\ (!m n. m < n ==> r m < r n)
     ==> converges_in_prob p (\k x. X (r k) x) L"
    (REPEAT GEN_TAC THEN REWRITE_TAC [converges_in_prob] THEN STRIP_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\n. prob p {x:A | x IN prob_carrier p /\ abs((X:num->A->real) n x - L x) >= e}"), (← q r"&0"), (← q r"r:num->num")] REALLIM_SUBSEQUENCE) THEN ASM_REWRITE_TAC [])

  let CONVERGES_IN_PROB_SUBSEQUENCE_PRINCIPLE ← prove
    r"!p:A prob_space X L (r:num->num).
     (!n. random_variable p (X n)) /\ random_variable p L /\
     converges_in_prob p X L /\ (!m n. m < n ==> r m < r n)
     ==> ?s:num->num. (!m n. m < n ==> s m < s n) /\
                      converges_as p (\k x. X (r(s k)) x) L"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. \x:A. (X:num->A->real) (r k) x"), (← q r"L:A->real")] CONVERGES_IN_PROB_AE_SUBSEQUENCE) THEN ANTS_TAC THENL [REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], MATCH_MP_TAC CONVERGES_IN_PROB_SUBSEQUENCE THEN ASM_REWRITE_TAC []], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"s:num->num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"s:num->num") THEN CONJ_TAC THENL [REWRITE_TAC [SUBSEQUENCE_STEPWISE] THEN ASM_REWRITE_TAC [], RULE_ASSUM_TAC BETA_RULE THEN ASM_REWRITE_TAC []])

  let SIMPLE_CDF_AS_EXPECTATION ← prove
    r"!p:A prob_space (X:A->real) x.
     simple_rv p X
     ==> simple_cdf p X x =
         simple_expectation p (\a. if X a <= x then &1 else &0)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_cdf] THEN CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\a:A. if (X:A->real) a <= x then &1 else &0) =
     simple_expectation p (indicator_fn {a | a IN prob_carrier p /\ X a <= x})") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN FIRST_ASSUM (MP_TAC o (CONJUNCT1 o (GEN_REWRITE_RULE id [simple_rv]))) THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:real"))) THEN REWRITE_TAC [])

  -- @@RETURN BEGIN
  return { ABS_LE_EXP_QUARTER, ABS_X_GAUSSIAN_BOUND, GAUSSIAN_QUARTER_INTEGRABLE,
           X_GAUSSIAN_INTEGRABLE, IMAGE_NEG_UNIV_REAL, STD_NORMAL_MEAN_ZERO,
           STD_NORMAL_MEAN_ZERO_INTEGRAL, DERIV_NEG_X_GAUSSIAN,
           X2_MINUS_1_GAUSSIAN_HAS_INTEGRAL_0, X2_GAUSSIAN_HAS_INTEGRAL,
           STD_NORMAL_SECOND_MOMENT, STD_NORMAL_SECOND_MOMENT_INTEGRAL,
           ABS_GE_IFF_POW2_GE, MARKOV_SECOND_MOMENT,
           SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS, CONVERGENCE_SET_IN_EVENTS,
           CONVERGES_AS_FROM_RATE, CONVERGES_IN_PROB_AE_SUBSEQUENCE,
           INTERS_TAIL_UNIONS_SUBSET_COMPL, BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ,
           INFINITE_EXTRACT_SUBSEQ, REALLIM_SUBSEQ_SAME_LIMIT, CONTINUOUS_LIMIT_SANDWICH,
           STRICTLY_INCREASING_GE, REALLIM_SUBSEQUENCE, CONVERGES_IN_PROB_SUBSEQUENCE,
           CONVERGES_IN_PROB_SUBSEQUENCE_PRINCIPLE, SIMPLE_CDF_AS_EXPECTATION }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 10094 to 10789           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions15 where
  -- @@FIELDS
  SIMPLE_EXPECTATION_LE_CDF : thm
  SIMPLE_CDF_LE_EXPECTATION : thm
  STD_NORMAL_DENSITY_CONTINUOUS : thm
  BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE : thm
  STD_NORMAL_DENSITY_EVEN : thm
  IMAGE_NEG_UNIV : thm
  SIN_DENSITY_INTEGRABLE : thm
  SIN_PERIODIC_N : thm
  COS_PERIODIC_N : thm
  PERIODIC_REAL_BOUND : thm
  SCALED_APPROX_BOUND : thm
  BOUNDED_CONTINUOUS_TRIG_APPROX : thm
  SIMPLE_EXPECTATION_TRIG_TERM : thm
  SIMPLE_TRIG_POLY_WEAK_CONVERGENCE : thm
  HAS_INTEGRAL_TRIG_TERM : thm
  GAUSSIAN_INTEGRAL_TRIG_POLY : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions15 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions13 : CharacteristicFunctions13) (BCharacteristicFunctions14 : CharacteristicFunctions14) :
    ExceptT String IO CharacteristicFunctions15 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, .. } := D
  let { ARITH, COS_PERIODIC, ETA_AX, EVENTUALLY_SEQUENTIALLY, EXTENSION, FINITE_NUMSEG,
        FUN_EQ_THM, HAS_REAL_INTEGRAL_ADD, HAS_REAL_INTEGRAL_LMUL, .. } := D.core1
  let { HAS_REAL_INTEGRAL_SUM, IN_IMAGE, IN_NUMSEG, IN_REAL_INTERVAL, IN_UNIV, PI_POS,
        REALLIM_ADD, .. } := D.core2
  let { REALLIM_LMUL, REALLIM_SUM, REALLIM_TRANSFORM_EVENTUALLY, REAL_ABS_DIV,
        REAL_ABS_MUL, REAL_ABS_POS, REAL_ABS_REFL, REAL_ABS_TRIANGLE, REAL_ADD_ASSOC,
        REAL_ADD_RID, REAL_ARCH, REAL_CLOSED_UNIV, REAL_CONTINUOUS_ATREAL_COMPOSE,
        REAL_CONTINUOUS_AT_EXP, REAL_CONTINUOUS_AT_ID, REAL_CONTINUOUS_AT_SIN,
        REAL_CONTINUOUS_CONST, REAL_CONTINUOUS_DIV_ATREAL,
        REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET, REAL_CONTINUOUS_LMUL,
        REAL_CONTINUOUS_MUL, REAL_CONTINUOUS_NEG, REAL_CONTINUOUS_ON_ABS,
        REAL_CONTINUOUS_ON_COMPOSE, REAL_CONTINUOUS_ON_CONST,
        REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT, REAL_CONTINUOUS_ON_ID,
        REAL_CONTINUOUS_ON_LMUL, REAL_CONTINUOUS_ON_MAX, REAL_CONTINUOUS_ON_MIN,
        REAL_CONTINUOUS_ON_MUL, REAL_CONTINUOUS_ON_SUB, REAL_CONTINUOUS_ON_SUBSET,
        REAL_CONTINUOUS_POW, REAL_DIV_EQ_0, REAL_DIV_RMUL, REAL_INTEGRABLE_LMUL, .. } := D.core3
  let { REAL_LET_TRANS, REAL_LE_DIV2_EQ, REAL_LE_LMUL, REAL_LE_LMUL_EQ, REAL_LE_MUL2,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE,
        REAL_LT_IMP_NZ, REAL_LT_LDIV_EQ, REAL_LT_MUL,
        REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE, REAL_MUL_AC,
        REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO,
        REAL_NEG_NEG, REAL_NOT_LT, REAL_OF_NUM_LT, REAL_OF_NUM_SUB, REAL_OF_NUM_SUC,
        REAL_OPEN_UNIV, REAL_POW_NEG, REAL_SUB_ADD, REAL_SUB_LDISTRIB, REAL_SUB_LT,
        REAL_SUB_REFL, REAL_SUB_RZERO, SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CMUL,
        SIMPLE_EXPECTATION_MONO, .. } := D.core4
  let { SIMPLE_EXPECTATION_SUM_NUMSEG, SIMPLE_RV_ADD, SIMPLE_RV_CMUL, SIN_BOUND,
        SIN_PERIODIC, SUBSET_UNIV, SUM_EQ, SUM_EQ_NUMSEG, SUM_LMUL, SUM_RMUL,
        WEIERSTRASS_TRIG_POLYNOMIAL, num_WOP, o_DEF, real_div, .. } := D.core5
  let { SIMPLE_RV_REAL_COMPOSE, simple_char_fn_im, simple_char_fn_re, .. } := BCharacteristicFunctions01
  let { STD_NORMAL_CHAR_FN_IM, STD_NORMAL_CHAR_FN_RE, STD_NORMAL_DENSITY_INTEGRABLE,
        STD_NORMAL_DENSITY_NONNEG, std_normal_density, .. } := BCharacteristicFunctions13
  let { SIMPLE_CDF_AS_EXPECTATION, .. } := BCharacteristicFunctions14
  -- @@SCOPE END

  let SIMPLE_EXPECTATION_LE_CDF ← prove
    r"!p:A prob_space (X:A->real) (g:real->real) x.
     simple_rv p X /\
     (!y. y <= x ==> g y <= &1) /\
     (!y. y > x ==> g y <= &0)
     ==> simple_expectation p (\a. g(X a)) <= simple_cdf p X x"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"x:real") (← MATCH_MP SIMPLE_CDF_AS_EXPECTATION th)))) THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\a:A. (g:real->real) ((X:A->real) a)"), (← q r"\a:A. if (X:A->real) a <= x then &1 else &0")] SIMPLE_EXPECTATION_MONO) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. if y <= x then &1 else &0")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"(X:A->real) a <= x") THENL [ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&0") THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]], SIMP_TAC []])

  let SIMPLE_CDF_LE_EXPECTATION ← prove
    r"!p:A prob_space (X:A->real) (g:real->real) x.
     simple_rv p X /\
     (!y. y <= x ==> &1 <= g y) /\
     (!y. y > x ==> &0 <= g y)
     ==> simple_cdf p X x <= simple_expectation p (\a. g(X a))"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"x:real") (← MATCH_MP SIMPLE_CDF_AS_EXPECTATION th)))) THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\a:A. if (X:A->real) a <= x then &1 else &0"), (← q r"\a:A. (g:real->real) ((X:A->real) a)")] SIMPLE_EXPECTATION_MONO) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. if y <= x then &1 else &0")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"(X:A->real) a <= x") THENL [ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC], SIMP_TAC []])

  let STD_NORMAL_DENSITY_CONTINUOUS ← prove
    r"!x. std_normal_density real_continuous atreal x"
    (GEN_TAC THEN SUBGOAL_THEN (← q r"std_normal_density =
    (\x. inv(sqrt(&2 * pi)) * exp(--(x pow 2 / &2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, std_normal_density], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN MP_TAC (← ISPECL [(← q r"\x:real. --(x pow 2 / &2)"), (← q r"exp"), (← q r"x:real")] (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ATREAL_COMPOSE)) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_NEG THEN MATCH_MP_TAC REAL_CONTINUOUS_DIV_ATREAL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_POW THEN REWRITE_TAC [REAL_CONTINUOUS_AT_ID], CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], REAL_ARITH_TAC]], REWRITE_TAC [REAL_CONTINUOUS_AT_EXP]])

  let BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE ← prove
    r"!g:real->real.
    (!y. g real_continuous atreal y) /\
    (?B. !y. abs(g y) <= B)
    ==> (\y. g y * std_normal_density y) real_integrable_on (:real)"
    (GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"B:real") ASSUME_TAC) THEN MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN EXISTS_TAC (← q r"\y:real. B * std_normal_density y") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN CONJ_TAC THENL [REWRITE_TAC [(← MATCH_MP REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT REAL_OPEN_UNIV), IN_UNIV] THEN GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN ASM_REWRITE_TAC [STD_NORMAL_DENSITY_CONTINUOUS], REWRITE_TAC [REAL_CLOSED_UNIV]], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE], ALL_TAC] THEN GEN_TAC THEN REWRITE_TAC [IN_UNIV] THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(std_normal_density x) = std_normal_density x") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL, STD_NORMAL_DENSITY_NONNEG], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [STD_NORMAL_DENSITY_NONNEG] THEN ASM_REWRITE_TAC [])

  let STD_NORMAL_DENSITY_EVEN ← prove
    r"!y. std_normal_density(--y) = std_normal_density y"
    (GEN_TAC THEN REWRITE_TAC [std_normal_density] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_POW_NEG, ARITH])

  let IMAGE_NEG_UNIV ← prove
    r"IMAGE (--) (:real) = (:real)"
    (REWRITE_TAC [EXTENSION, IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN EXISTS_TAC (← q r"--x:real") THEN REWRITE_TAC [REAL_NEG_NEG])

  let SIN_DENSITY_INTEGRABLE ← prove
    r"!t. (\y. sin(t * y) * std_normal_density y) real_integrable_on (:real)"
    (GEN_TAC THEN MATCH_MP_TAC BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE THEN CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"\y:real. t * y"), (← q r"sin"), (← q r"y:real")] (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ATREAL_COMPOSE)) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_AT_ID], REWRITE_TAC [REAL_CONTINUOUS_AT_SIN]], EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [SIN_BOUND]])

  let SIN_PERIODIC_N ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&2 * (k + &1) * p = &2 * k * p + &2 * p")
    prove
      r"!k:num. !x. sin(x + &2 * &k * pi) = sin(x)"
      (INDUCT_TAC THENL [REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_LZERO, REAL_ADD_RID], GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC), r1] THEN REWRITE_TAC [REAL_ADD_ASSOC, SIN_PERIODIC] THEN ASM_REWRITE_TAC []])

  let COS_PERIODIC_N ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&2 * (k + &1) * p = &2 * k * p + &2 * p")
    prove
      r"!k:num. !x. cos(x + &2 * &k * pi) = cos(x)"
      (INDUCT_TAC THENL [REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_LZERO, REAL_ADD_RID], GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC), r1] THEN REWRITE_TAC [REAL_ADD_ASSOC, COS_PERIODIC] THEN ASM_REWRITE_TAC []])

  let PERIODIC_REAL_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"1 <= m ==> m - 1 < m")
    let r2 ← REAL_ARITH (← q r"&2 * (k + &1) * p = &2 * k * p + &2 * p")
    let r3 ← REAL_ARITH (← q r"&2 * (k + &1) * p = &2 * k * p + &2 * p")
    prove
      r"!(fn:real->real) (B:real). (!x. fn(x + &2 * pi) = fn x) /\
           (!x. x IN real_interval[--pi,pi] ==> abs(fn x) <= B)
           ==> !x. abs(fn x) <= B"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < &2 * pi") ASSUME_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"--(x:real)") (← MATCH_MP (← SPEC (← q r"&2 * pi") REAL_ARCH) (← ASSUME (← q r"&0 < &2 * pi")))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN ABBREV_TAC (← q r"y = x + &2 * &N * pi") THEN SUBGOAL_THEN (← q r"&0 < (y:real)") ASSUME_TAC THENL [EXPAND_TAC "y" THEN UNDISCH_TAC (← q r"--(x:real) < &N * (&2 * pi)") THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"(y:real) - pi") (← MATCH_MP (← SPEC (← q r"&2 * pi") REAL_ARCH) (← ASSUME (← q r"&0 < &2 * pi")))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"K:num")) THEN MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE (← BETA_RULE (← SPEC (← q r"\m:num. (y:real) - &2 * &m * pi < pi") num_WOP)))))))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"K:num") THEN UNDISCH_TAC (← q r"(y:real) - pi < &K * (&2 * pi)") THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m0:num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(fn:real->real) x = fn y") SUBST1_TAC THENL [EXPAND_TAC "y" THEN SUBGOAL_THEN (← q r"!n:num. !z:real. (fn:real->real)(z) = fn(z + &2 * &n * pi)") MP_TAC THENL [INDUCT_TAC THENL [REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_LZERO, REAL_ADD_RID], GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC), r3] THEN REWRITE_TAC [REAL_ADD_ASSOC] THEN ONCE_REWRITE_TAC [(← ASSUME (← q r"!x:real. (fn:real->real)(x + &2 * pi) = fn x"))] THEN ASM_MESON_TAC []], DISCH_THEN (MP_TAC o (SPECL [(← q r"N:num"), (← q r"x:real")])) THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(fn:real->real) y = fn(y - &2 * &m0 * pi)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"!n:num. !z:real. (fn:real->real)(z) = fn(z + &2 * &n * pi)") MP_TAC THENL [INDUCT_TAC THENL [REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_LZERO, REAL_ADD_RID], GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC), r2] THEN REWRITE_TAC [REAL_ADD_ASSOC] THEN ONCE_REWRITE_TAC [(← ASSUME (← q r"!x:real. (fn:real->real)(x + &2 * pi) = fn x"))] THEN ASM_MESON_TAC []], DISCH_THEN (MP_TAC o (SPECL [(← q r"m0:num"), (← q r"(y:real) - &2 * &m0 * pi")])) THEN REWRITE_TAC [REAL_SUB_ADD] THEN MESON_TAC []], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN ASM_CASES_TAC (← q r"m0 = 0") THENL [SUBGOAL_THEN (← q r"(y:real) < pi") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(y:real) - &2 * &m0 * pi < pi") THEN ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_LZERO, REAL_SUB_RZERO], ALL_TAC] THEN ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_LZERO, REAL_SUB_RZERO] THEN MP_TAC (← ASSUME (← q r"&0 < (y:real)")) THEN MP_TAC (← ASSUME (← q r"(y:real) < pi")) THEN MP_TAC PI_POS THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"--pi <= (y:real) - &2 * &m0 * pi") MP_TAC THENL [SUBGOAL_THEN (← q r"1 <= m0") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m0 - 1"))) THEN ASM_SIMP_TAC [r1] THEN REWRITE_TAC [REAL_NOT_LT] THEN ASM_SIMP_TAC [(← GSYM REAL_OF_NUM_SUB)] THEN REAL_ARITH_TAC, UNDISCH_TAC (← q r"(y:real) - &2 * &m0 * pi < pi") THEN REAL_ARITH_TAC]])

  let SCALED_APPROX_BOUND ← prove
    r"!h s c e2.
    abs(h - s) < e2 /\ (&1 - c) * abs(s) <= e2 /\ &0 <= &1 - c
    ==> abs(h - c * s) < e2 + e2"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(h:real) - c * s = (h - s) + (&1 - c) * s") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"abs((h:real) - s) + abs((&1 - c) * s)") THEN REWRITE_TAC [REAL_ABS_TRIANGLE] THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(&1 - c) = &1 - c") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let BOUNDED_CONTINUOUS_TRIG_APPROX ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(&1 - c) * x = x - c * x")
    let r2 ← REAL_ARITH (← q r"x < e / &2 + e / &2 ==> x < (e:real)")
    let r3 ← REAL_ARITH (← q r"&0 < M ==> &0 < M + &1")
    let r4 ← REAL_ARITH (← q r"p * M / L < p <=> &0 < p * (&1 - M / L)")
    let r5 ← REAL_ARITH (← q r"k * (x + &2 * p) = k * x + &2 * k * p")
    let r6 ← REAL_FIELD (← q r"~(p = &0) /\ ~(q = &0) ==> q * (p * (&1 - y / q)) / p = q - y")
    let r7 ← REAL_FIELD (← q r"&0 < p /\ &0 < L ==> L * (p * y / L) / p = y")
    prove
      r"!g:real->real B M e.
      (!y. g real_continuous atreal y) /\ (!y. abs(g y) <= B) /\
      &0 < B /\ &0 < M /\ &0 < e
      ==> ?n:num a b f.
        (!y. abs(y) <= M
             ==> abs(g y - sum(0..n) (\k. a k * cos(f k * y) +
                                           b k * sin(f k * y))) < e) /\
        (!y. abs(sum(0..n) (\k. a k * cos(f k * y) +
                                 b k * sin(f k * y))) <= B)"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"L = M + &1") THEN SUBGOAL_THEN (← q r"&0 < L /\ ~(L = &0)") STRIP_ASSUME_TAC THENL [EXPAND_TAC "L" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC PI_POS THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(pi = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"h = \t. (g:real->real)(L * t / pi) *
              max (&0) (min (&1) (L * (pi - abs t) / pi))") THEN SUBGOAL_THEN (← q r"(h:real->real) real_continuous_on real_interval[--pi, pi]") ASSUME_TAC THENL [EXPAND_TAC "h" THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\t:real. L * t / pi) = (\t. (L / pi) * t)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID]], MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV] THEN SIMP_TAC [REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT, REAL_OPEN_UNIV, IN_UNIV] THEN ASM_REWRITE_TAC []], MATCH_MP_TAC REAL_CONTINUOUS_ON_MAX THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN SUBGOAL_THEN (← q r"(\t:real. L * (pi - abs t) / pi) =
                    (\t. (L / pi) * (pi - abs t))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN GEN_REWRITE_TAC LAND_CONV [(← GSYM ETA_AX)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_ABS THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"(h:real->real)(--pi) = h(pi)") ASSUME_TAC THENL [EXPAND_TAC "h" THEN SUBGOAL_THEN (← q r"abs(pi) = pi /\ abs(--pi) = pi") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_SUB_REFL, REAL_MUL_RZERO] THEN SUBGOAL_THEN (← q r"&0 / pi = &0") (fun th => REWRITE_TAC [th]) THENL [ASM_SIMP_TAC [REAL_DIV_EQ_0, REAL_LT_IMP_NZ], ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!t. t IN real_interval[--pi,pi] ==> abs(h t) <= B") ASSUME_TAC THENL [X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN DISCH_TAC THEN EXPAND_TAC "h" THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"B * &1") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN CONJ_TAC THENL [ASM_MESON_TAC [], REAL_ARITH_TAC], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y. abs y <= M ==> h(pi * y / L) = (g:real->real) y") ASSUME_TAC THENL [X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN EXPAND_TAC "h" THEN SUBGOAL_THEN (← q r"L * (pi * y / L) / pi = y") SUBST1_TAC THENL [MATCH_MP_TAC r7 THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(pi * y / L) = pi * abs y / L") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_DIV, REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs pi = pi") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs L = L") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REFL_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"L * (pi - pi * abs y / L) / pi = L - abs y") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"pi - pi * abs y / L = pi * (&1 - abs y / L)") SUBST1_TAC THENL [REWRITE_TAC [REAL_SUB_LDISTRIB, REAL_MUL_RID], ALL_TAC] THEN MATCH_MP_TAC r6 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 <= L - abs y") ASSUME_TAC THENL [EXPAND_TAC "L" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"min (&1) (L - abs y) = &1") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"h:real->real"), (← q r"e / &2")] WEIERSTRASS_TRIG_POLYNOMIAL) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") (X_CHOOSE_THEN (← q r"aw:num->real") (X_CHOOSE_THEN (← q r"bw:num->real") ASSUME_TAC))) THEN SUBGOAL_THEN (← q r"!x. x IN real_interval[--pi,pi]
          ==> abs(sum(0..N) (\k. aw k * sin(&k * x) +
                                  bw k * cos(&k * x))) < B + e / &2") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs((h:real->real) x) <= B") MP_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(h x - sum(0..N) (\k. aw k * sin(&k * x) +
                                  bw k * cos(&k * x))) < e / &2") MP_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x. sum(0..N) (\k. aw k * sin(&k * (x + &2 * pi)) +
                           bw k * cos(&k * (x + &2 * pi))) =
          sum(0..N) (\k. aw k * sin(&k * x) + bw k * cos(&k * x))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [r5] THEN REWRITE_TAC [SIN_PERIODIC_N, COS_PERIODIC_N], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x. abs(sum(0..N) (\k. aw k * sin(&k * x) +
                               bw k * cos(&k * x))) <= B + e / &2") ASSUME_TAC THENL [MATCH_MP_TAC PERIODIC_REAL_BOUND THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_MESON_TAC []], ALL_TAC] THEN ABBREV_TAC (← q r"c = B / (B + e / &2)") THEN SUBGOAL_THEN (← q r"&0 < B + e / &2") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(B + e / &2 = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < c") ASSUME_TAC THENL [EXPAND_TAC "c" THEN ASM_SIMP_TAC [REAL_LT_DIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"c < &1") ASSUME_TAC THENL [EXPAND_TAC "c" THEN ASM_SIMP_TAC [REAL_LT_LDIV_EQ, REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"c * (B + e / &2) = B") ASSUME_TAC THENL [EXPAND_TAC "c" THEN ASM_SIMP_TAC [REAL_DIV_RMUL], ALL_TAC] THEN MAP_EVERY EXISTS_TAC [(← q r"N:num"), (← q r"\k:num. (c:real) * (bw:num->real) k"), (← q r"\k:num. (c:real) * (aw:num->real) k"), (← q r"\k:num. &k * pi / (L:real)")] THEN SUBGOAL_THEN (← q r"!y. sum(0..N) (\k. (c * bw k) * cos ((&k * pi / L) * y) +
                          (c * aw k) * sin ((&k * pi / L) * y)) =
          c * sum(0..N) (\k. aw k * sin(&k * (pi * y / L)) +
                              bw k * cos(&k * (pi * y / L)))") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [(← GSYM SUM_LMUL)] THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [real_div, (← GSYM REAL_MUL_ASSOC)] THEN REWRITE_TAC [REAL_MUL_AC] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"pi * y / L IN real_interval[--pi,pi]") ASSUME_TAC THENL [REWRITE_TAC [IN_REAL_INTERVAL] THEN SUBGOAL_THEN (← q r"abs(pi * y / L) <= pi * M / L") MP_TAC THENL [REWRITE_TAC [REAL_ABS_DIV, REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs pi = pi") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs L = L") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_DIV2_EQ, REAL_LE_LMUL_EQ], SUBGOAL_THEN (← q r"pi * M / L < pi") MP_TAC THENL [REWRITE_TAC [r4] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "L" THEN ASM_SIMP_TAC [REAL_SUB_LT, REAL_LT_LDIV_EQ, r3, REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"(g:real->real) y = h(pi * y / L)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC SCALED_APPROX_BOUND THEN REPEAT CONJ_TAC THENL [ASM_MESON_TAC [], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(&1 - c) * (B + e / &2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_MESON_TAC []], SUBGOAL_THEN (← q r"(&1 - c) * (B + e / &2) = e / &2") SUBST1_TAC THENL [REWRITE_TAC [r1] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_REFL]]], ASM_REAL_ARITH_TAC], X_GEN_TAC (← q r"y:real") THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs c = c") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"c * (B + e / &2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_MESON_TAC []], ASM_REWRITE_TAC [REAL_LE_REFL]]])

  let SIMPLE_EXPECTATION_TRIG_TERM ← prove
    r"!p:A prob_space (Y:A->real) a b t.
     simple_rv p Y
     ==> simple_expectation p (\x. a * cos(t * Y x) + b * sin(t * Y x)) =
         a * simple_char_fn_re p Y t + b * simple_char_fn_im p Y t"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_re, simple_char_fn_im] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. cos(t * (Y:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. sin(t * (Y:A->real) x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. a * cos(t * (Y:A->real) x)"), (← q r"\x:A. b * sin(t * (Y:A->real) x)")] SIMPLE_EXPECTATION_ADD) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. cos(t * (Y:A->real) x)"), (← q r"a:real")] SIMPLE_RV_CMUL) THEN BETA_TAC THEN ASM_SIMP_TAC [], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sin(t * (Y:A->real) x)"), (← q r"b:real")] SIMPLE_RV_CMUL) THEN BETA_TAC THEN ASM_SIMP_TAC []], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. cos(t * (Y:A->real) x)"), (← q r"a:real")] SIMPLE_EXPECTATION_CMUL) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sin(t * (Y:A->real) x)"), (← q r"b:real")] SIMPLE_EXPECTATION_CMUL) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC)

  let SIMPLE_TRIG_POLY_WEAK_CONVERGENCE ← prove
    r"!p:A prob_space (X:num->A->real) m (a:num->real) (b:num->real) (freq:num->real).
     (!n. simple_rv p (X n)) /\
     (!t. ((\n. simple_char_fn_re p (X n) t) ---> exp(--(t pow 2 / &2)))
          sequentially) /\
     (!t. ((\n. simple_char_fn_im p (X n) t) ---> &0) sequentially)
     ==> ((\n. simple_expectation p
                (\x. sum(0..m) (\k. a k * cos(freq k * X n x) +
                                     b k * sin(freq k * X n x)))) --->
          sum(0..m) (\k. a k * exp(--(freq k pow 2 / &2))))
         sequentially"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!n:num. simple_expectation (p:A prob_space)
       (\x:A. sum(0..m) (\k. (a:num->real) k * cos((freq:num->real) k * (X:num->A->real) n x) +
                               (b:num->real) k * sin(freq k * X n x))) =
     sum(0..m) (\k. a k * simple_char_fn_re p (X n) (freq k) +
                     b k * simple_char_fn_im p (X n) (freq k))") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. \x:A. (a:num->real) k * cos((freq:num->real) k * (X:num->A->real) n x) +
                                    (b:num->real) k * sin(freq k * X n x)"), (← q r"m:num")] SIMPLE_EXPECTATION_SUM_NUMSEG) THEN BETA_TAC THEN ANTS_TAC THENL [X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"\y:real. cos((freq:num->real) i * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"\y:real. sin((freq:num->real) i * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. cos((freq:num->real) i * (X:num->A->real) n x)"), (← q r"(a:num->real) i")] SIMPLE_RV_CMUL) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sin((freq:num->real) i * (X:num->A->real) n x)"), (← q r"(b:num->real) i")] SIMPLE_RV_CMUL) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (a:num->real) i * cos((freq:num->real) i * (X:num->A->real) n x)"), (← q r"\x:A. (b:num->real) i * sin((freq:num->real) i * (X:num->A->real) n x)")] SIMPLE_RV_ADD) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN BETA_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"(a:num->real) k"), (← q r"(b:num->real) k"), (← q r"(freq:num->real) k")] SIMPLE_EXPECTATION_TRIG_TERM) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN EXISTS_TAC (← q r"\n:num. sum(0..m) (\k. (a:num->real) k * simple_char_fn_re (p:A prob_space) ((X:num->A->real) n) ((freq:num->real) k) +
                                       (b:num->real) k * simple_char_fn_im p (X n) (freq k))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REALLIM_SUM THEN REWRITE_TAC [FINITE_NUMSEG] THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_NUMSEG] THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"(a:num->real) k * exp (--((freq:num->real) k pow 2 / &2)) =
    a k * exp (--(freq k pow 2 / &2)) + (b:num->real) k * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC []])

  let HAS_INTEGRAL_TRIG_TERM ← prove
    r"!a b t.
    ((\y. (a * cos(t * y) + b * sin(t * y)) *
          std_normal_density y) has_real_integral
     (a * exp(--(t pow 2 / &2))))
    (:real)"
    (REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"(\y:real. ((a:real) * cos((t:real) * y) + (b:real) * sin(t * y)) *
          std_normal_density y) =
     (\y. a * (std_normal_density y * cos(t * y)) +
          b * (std_normal_density y * sin(t * y)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:real) * exp(--((t:real) pow 2 / &2)) =
     a * exp(--(t pow 2 / &2)) + (b:real) * &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\y:real. (a:real) * (std_normal_density y * cos((t:real) * y)))
      has_real_integral (a * exp(--(t pow 2 / &2)))) (:real)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"\y:real. std_normal_density y * cos((t:real) * y)"), (← q r"exp(--((t:real) pow 2 / &2))"), (← q r"(:real)"), (← q r"a:real")] HAS_REAL_INTEGRAL_LMUL) THEN REWRITE_TAC [STD_NORMAL_CHAR_FN_RE] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\y:real. (b:real) * (std_normal_density y * sin((t:real) * y)))
      has_real_integral (b * &0)) (:real)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"\y:real. std_normal_density y * sin((t:real) * y)"), (← q r"&0"), (← q r"(:real)"), (← q r"b:real")] HAS_REAL_INTEGRAL_LMUL) THEN REWRITE_TAC [STD_NORMAL_CHAR_FN_IM] THEN BETA_TAC THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\y:real. (a:real) * (std_normal_density y * cos((t:real) * y))"), (← q r"\y:real. (b:real) * (std_normal_density y * sin((t:real) * y))"), (← q r"(a:real) * exp(--((t:real) pow 2 / &2))"), (← q r"(b:real) * &0"), (← q r"(:real)")] HAS_REAL_INTEGRAL_ADD) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN ACCEPT_TAC)

  let GAUSSIAN_INTEGRAL_TRIG_POLY ← prove
    r"!m:num (a:num->real) (b:num->real) (freq:num->real).
    ((\y. sum(0..m) (\k. a k * cos(freq k * y) +
                          b k * sin(freq k * y)) *
          std_normal_density y) has_real_integral
     sum(0..m) (\k. a k * exp(--(freq k pow 2 / &2))))
    (:real)"
    (REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"(\y:real. sum(0..m) (\k. (a:num->real) k * cos((freq:num->real) k * y) +
                          (b:num->real) k * sin(freq k * y)) *
          std_normal_density y) =
     (\y. sum(0..m) (\k. (a k * cos(freq k * y) +
                           b k * sin(freq k * y)) *
                          std_normal_density y))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [(← GSYM SUM_RMUL)], ALL_TAC] THEN MP_TAC (← INST [((← q r"\k:num. (a:num->real) k * exp(--((freq:num->real) k pow 2 / &2))"), (← q r"i:num->real"))] (← ISPECL [(← q r"\k:num. \y:real. ((a:num->real) k * cos((freq:num->real) k * y) +
                           (b:num->real) k * sin(freq k * y)) *
                          std_normal_density y"), (← q r"(:real)"), (← q r"0..m")] HAS_REAL_INTEGRAL_SUM)) THEN BETA_TAC THEN REWRITE_TAC [FINITE_NUMSEG] THEN ANTS_TAC THENL [REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [HAS_INTEGRAL_TRIG_TERM], DISCH_THEN ACCEPT_TAC])

  -- @@RETURN BEGIN
  return { SIMPLE_EXPECTATION_LE_CDF, SIMPLE_CDF_LE_EXPECTATION,
           STD_NORMAL_DENSITY_CONTINUOUS, BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE,
           STD_NORMAL_DENSITY_EVEN, IMAGE_NEG_UNIV, SIN_DENSITY_INTEGRABLE,
           SIN_PERIODIC_N, COS_PERIODIC_N, PERIODIC_REAL_BOUND, SCALED_APPROX_BOUND,
           BOUNDED_CONTINUOUS_TRIG_APPROX, SIMPLE_EXPECTATION_TRIG_TERM,
           SIMPLE_TRIG_POLY_WEAK_CONVERGENCE, HAS_INTEGRAL_TRIG_TERM,
           GAUSSIAN_INTEGRAL_TRIG_POLY }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 10827 to 11379           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions16 where
  -- @@FIELDS
  SIMPLE_STEP_C_BOUND : thm
  STEP_D_BOUND : thm
  SIMPLE_WEAK_CONVERGENCE_FROM_CHAR_FN : thm
  INTEGRAL_BOUNDED_LE_CDF : thm
  CDF_LE_INTEGRAL_BOUNDED : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions16 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions13 : CharacteristicFunctions13) (BCharacteristicFunctions14 : CharacteristicFunctions14) (BCharacteristicFunctions15 : CharacteristicFunctions15) :
    ExceptT String IO CharacteristicFunctions16 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, .. } := D
  let { ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT,
        ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE, ARITH, ETA_AX, FUN_EQ_THM,
        HAS_REAL_INTEGRAL_ADD, HAS_REAL_INTEGRAL_INTEGRABLE, HAS_REAL_INTEGRAL_LE,
        HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_RESTRICT_UNIV, .. } := D.core1
  let { IN_ELIM_THM, IN_IMAGE, IN_UNIV, .. } := D.core2
  let { REALLIM_SEQUENTIALLY, REAL_ABS_MUL, REAL_ABS_SUB, REAL_CLOSED_UNIV,
        REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET,
        REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT, REAL_INTEGRABLE_ADD,
        REAL_INTEGRABLE_INTEGRAL, REAL_INTEGRABLE_LMUL, REAL_INTEGRABLE_SUB,
        REAL_INTEGRAL_ABS_BOUND_INTEGRAL, REAL_INTEGRAL_RESTRICT_UNIV,
        REAL_INTEGRAL_SUB, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_LET_TRANS, REAL_LE_DIV, REAL_LE_DIV2_EQ,
        REAL_LE_INV, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_POW_2, REAL_LE_RDIV_EQ,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_SQUARE_ABS, REAL_LE_TRANS, REAL_LT_DIV,
        REAL_LT_IMP_LE, REAL_LT_INV2, REAL_LT_LMUL_EQ, REAL_LT_MUL, REAL_LT_MUL2,
        REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RID, REAL_OF_NUM_LT, REAL_OPEN_UNIV,
        REAL_POW_2, REAL_POW_LT, SIMPLE_EXPECTATION_ABS_LE, SIMPLE_EXPECTATION_ADD,
        SIMPLE_EXPECTATION_CMUL, SIMPLE_EXPECTATION_CONST, SIMPLE_EXPECTATION_MONO,
        SIMPLE_EXPECTATION_SUB, .. } := D.core4
  let { SIMPLE_RV_ABS, SIMPLE_RV_ADD, SIMPLE_RV_CMUL, SIMPLE_RV_CONST, SIMPLE_RV_SUB,
        SQRT_POS_LE, SQRT_POW2, absolutely_real_integrable_on, real_bounded, real_div, .. } := D.core5
  let { SIMPLE_RV_REAL_COMPOSE, .. } := BCharacteristicFunctions01
  let { STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE, STD_NORMAL_DENSITY_INTEGRAL,
        STD_NORMAL_DENSITY_NONNEG, std_normal_cdf, .. } := BCharacteristicFunctions13
  let { STD_NORMAL_SECOND_MOMENT, .. } := BCharacteristicFunctions14
  let { BOUNDED_CONTINUOUS_TRIG_APPROX, BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE,
        GAUSSIAN_INTEGRAL_TRIG_POLY, SIMPLE_TRIG_POLY_WEAK_CONVERGENCE, .. } := BCharacteristicFunctions15
  -- @@SCOPE END

  let SIMPLE_STEP_C_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x <= y ==> a + x <= a + y")
    let r2 ← REAL_ARITH (← q r"abs x <= B /\ abs y <= B ==> abs(x - y) <= &2 * B")
    let r3 ← REAL_ARITH (← q r"x < ep /\ &0 <= r ==> x <= ep + r")
    prove
      r"!p:A prob_space (X:num->A->real) (g:real->real) (T':real->real) BB CC e M.
       (!n. simple_rv p (X n)) /\
       &0 < CC /\
       (!n. simple_expectation p (\x. X n x pow 2) <= CC) /\
       (!y. abs(g y) <= BB) /\
       (!y. abs(T' y) <= BB) /\
       &0 < BB /\ &0 < e /\ &0 < M /\
       (!y. abs y <= M ==> abs(g y - T' y) < e / &6)
       ==> !n:num. abs(simple_expectation p (\a. g(X n a)) -
                simple_expectation p (\a. T'(X n a))) <=
           e / &6 + &2 * BB * CC / M pow 2"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\a:A. (g:real->real)((X:num->A->real) n a))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"g:real->real")] SIMPLE_RV_REAL_COMPOSE) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\a:A. (T':real->real)((X:num->A->real) n a))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"T':real->real")] SIMPLE_RV_REAL_COMPOSE) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\a:A. (X:num->A->real) n a pow 2)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"\y:real. y pow 2")] SIMPLE_RV_REAL_COMPOSE) THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\a:A. (g:real->real)((X:num->A->real) n a)) -
       simple_expectation p (\a. (T':real->real)(X n a)) =
       simple_expectation p (\a. g(X n a) - T'(X n a))") (fun th => REWRITE_TAC [th]) THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
      (\a:A. abs((g:real->real)((X:num->A->real) n a) - (T':real->real)(X n a)))") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_ABS_LE THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
      (\a:A. e / &6 + &2 * BB * (X:num->A->real) n a pow 2 / M pow 2)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ADD THEN CONJ_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN SUBGOAL_THEN (← q r"(\a:A. BB * (X:num->A->real) n a pow 2 / M pow 2) =
                    (\a. (\y:real. BB * y pow 2 / M pow 2) (X n a))") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"\y:real. BB * y pow 2 / M pow 2")] SIMPLE_RV_REAL_COMPOSE) THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN BETA_TAC THEN ASM_CASES_TAC (← q r"abs((X:num->A->real) n (a:A)) <= M") THENL [MATCH_MP_TAC r3 THEN CONJ_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC [REAL_POW_LT]]], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&2 * BB * (X:num->A->real) n (a:A) pow 2 / M pow 2") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&2 * BB") THEN CONJ_TAC THENL [MATCH_MP_TAC r2 THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, GEN_REWRITE_TAC LAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_POW_LT] THEN REWRITE_TAC [REAL_MUL_LID, (← GSYM REAL_LE_SQUARE_ABS)] THEN UNDISCH_TAC (← q r"~(abs((X:num->A->real) n (a:A)) <= M)") THEN UNDISCH_TAC (← q r"&0 < M") THEN REAL_ARITH_TAC]]], UNDISCH_TAC (← q r"&0 < e") THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\a:A. e / &6 + &2 * BB * (X:num->A->real) n a pow 2 / M pow 2) =
       e / &6 + &2 * BB * simple_expectation p (\a. X n a pow 2) / M pow 2") SUBST1_TAC THENL [REWRITE_TAC [real_div] THEN SUBGOAL_THEN (← q r"(\a:A. e * inv(&6) + &2 * BB * (X:num->A->real) n a pow 2 * inv(M pow 2)) =
                   (\a. e * inv(&6) + &2 * BB * (inv(M pow 2) * X n a pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
       (\a:A. inv(M pow 2) * (X:num->A->real) n a pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
       (\a:A. BB * inv(M pow 2) * (X:num->A->real) n a pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
       (\a:A. &2 * BB * inv(M pow 2) * (X:num->A->real) n a pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\a:A. e * inv(&6)"), (← q r"\a:A. &2 * BB * inv(M pow 2) * (X:num->A->real) n a pow 2")] SIMPLE_EXPECTATION_ADD) THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST] THEN BETA_TAC THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [SIMPLE_EXPECTATION_CONST] THEN AP_TERM_TAC THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_CMUL] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_DIV2_EQ, REAL_POW_LT])

  let STEP_D_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs x <= B /\ abs y <= B ==> abs(x - y) <= &2 * B")
    let r2 ← REAL_ARITH (← q r"x < ep /\ &0 <= r ==> x <= ep + r")
    let r3 ← REAL_ARITH (← q r"&0 <= x ==> abs x = x")
    let r4 ← REAL_ARITH (← q r"&0 <= x ==> abs x = x")
    prove
      r"!g:real->real (T':real->real) BB e M L.
       (!y. g real_continuous atreal y) /\
       (!y. abs(g y) <= BB) /\
       (!y. abs(T' y) <= BB) /\
       &0 < BB /\ &0 < e /\ &0 < M /\
       (!y. abs y <= M ==> abs(g y - T' y) < e / &6) /\
       ((\y. T' y * std_normal_density y) has_real_integral L) (:real)
       ==> abs(L - real_integral (:real) (\y. g y * std_normal_density y)) <=
           e / &6 + &2 * BB / M pow 2"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(\y. (g:real->real) y * std_normal_density y) real_integrable_on (:real)") ASSUME_TAC THENL [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN REWRITE_TAC [REAL_CLOSED_UNIV] THEN ASM_SIMP_TAC [REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT, REAL_OPEN_UNIV, IN_UNIV], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [real_bounded, IN_IMAGE, IN_UNIV] THEN EXISTS_TAC (← q r"BB:real") THEN ASM_MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [absolutely_real_integrable_on] THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRAL], SUBGOAL_THEN (← q r"(\x:real. abs(std_normal_density x)) = std_normal_density") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC r4 THEN REWRITE_TAC [STD_NORMAL_DENSITY_NONNEG], MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRAL]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"L = real_integral (:real)
      (\y. (T':real->real) y * std_normal_density y)") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM REAL_INTEGRAL_UNIQUE) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\y. (T':real->real) y * std_normal_density y)
      real_integrable_on (:real)") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"L:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) (\y. (T':real->real) y * std_normal_density y) -
       real_integral (:real) (\y. (g:real->real) y * std_normal_density y) =
       real_integral (:real) (\y. T' y * std_normal_density y -
                                  g y * std_normal_density y)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\y:real. (T':real->real) y * std_normal_density y -
                 (g:real->real) y * std_normal_density y) =
       (\y. (T' y - g y) * std_normal_density y)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_integral (:real)
      (\y. (e / &6 + &2 * BB * y pow 2 / M pow 2) *
           std_normal_density y)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\y:real. ((T':real->real) y - (g:real->real) y) *
                   std_normal_density y) =
         (\y. T' y * std_normal_density y - g y * std_normal_density y)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\y:real. (e / &6 + &2 * BB * y pow 2 / M pow 2) *
                   std_normal_density y) =
         (\y. e / &6 * std_normal_density y +
              &2 * BB / M pow 2 * (y pow 2 * std_normal_density y))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRAL], MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [STD_NORMAL_SECOND_MOMENT]]], ALL_TAC] THEN REWRITE_TAC [IN_UNIV] THEN X_GEN_TAC (← q r"y:real") THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(std_normal_density y) = std_normal_density y") SUBST1_TAC THENL [MATCH_MP_TAC r3 THEN REWRITE_TAC [STD_NORMAL_DENSITY_NONNEG], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_CASES_TAC (← q r"abs(y:real) <= M") THENL [MATCH_MP_TAC r2 THEN CONJ_TAC THENL [ONCE_REWRITE_TAC [REAL_ABS_SUB] THEN ASM_SIMP_TAC [], MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC [REAL_POW_LT]]]], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&2 * BB * y pow 2 / M pow 2") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&2 * BB") THEN CONJ_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, GEN_REWRITE_TAC LAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_POW_LT] THEN REWRITE_TAC [REAL_MUL_LID, (← GSYM REAL_LE_SQUARE_ABS)] THEN UNDISCH_TAC (← q r"~(abs(y:real) <= M)") THEN UNDISCH_TAC (← q r"&0 < M") THEN REAL_ARITH_TAC]]], UNDISCH_TAC (← q r"&0 < e") THEN REAL_ARITH_TAC]], REWRITE_TAC [STD_NORMAL_DENSITY_NONNEG]], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\y:real. (e / &6 + &2 * BB * y pow 2 / M pow 2) *
                 std_normal_density y)
        has_real_integral (e / &6 + &2 * BB / M pow 2)) (:real)") (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP REAL_INTEGRAL_UNIQUE th), REAL_LE_REFL])) THEN SUBGOAL_THEN (← q r"(\y:real. (e / &6 + &2 * BB * y pow 2 / M pow 2) *
                std_normal_density y) =
       (\y. e / &6 * std_normal_density y +
            &2 * BB / M pow 2 * (y pow 2 * std_normal_density y))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"e / &6 + &2 * BB / M pow 2 =
                  e / &6 * &1 + &2 * BB / M pow 2 * &1") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRAL], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN REWRITE_TAC [STD_NORMAL_SECOND_MOMENT]])

  let SIMPLE_WEAK_CONVERGENCE_FROM_CHAR_FN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x < e / &6 ==> e / &6 + x < e / &3")
    let r2 ← REAL_ARITH (← q r"x < e / &6 ==> e / &6 + x < e / &3")
    let r6 ← REAL_ARITH (← q r"&0 < CC ==> &0 < CC + &1")
    let r7 ← REAL_ARITH (← q r"&0 <= x ==> &0 < x + &1")
    prove
      r"!p:A prob_space (X:num->A->real) (g:real->real).
       (!n. simple_rv p (X n)) /\
       (?C. &0 < C /\ !n. simple_expectation p (\x. X n x pow 2) <= C) /\
       (!t. ((\n. simple_char_fn_re p (X n) t) ---> exp(--(t pow 2 / &2)))
            sequentially) /\
       (!t. ((\n. simple_char_fn_im p (X n) t) ---> &0) sequentially) /\
       (!y. g real_continuous atreal y) /\
       (?B. &0 < B /\ !y. abs(g y) <= B)
       ==> ((\n. simple_expectation p (\a:A. g(X n a))) --->
            real_integral (:real) (\y. g y * std_normal_density y))
           sequentially"
      (REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"CC:real") STRIP_ASSUME_TAC) MP_TAC) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"BB:real") STRIP_ASSUME_TAC)) THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN ABBREV_TAC (← q r"M = sqrt(&12 * BB * (CC + &1) / e) + &1") THEN SUBGOAL_THEN (← q r"&0 < M") ASSUME_TAC THENL [EXPAND_TAC "M" THEN MATCH_MP_TAC r7 THEN MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < CC") THEN REAL_ARITH_TAC, UNDISCH_TAC (← q r"&0 < e") THEN REAL_ARITH_TAC]]], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"g:real->real"), (← q r"BB:real"), (← q r"M:real"), (← q r"e / &6")] BOUNDED_CONTINUOUS_TRIG_APPROX) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") (X_CHOOSE_THEN (← q r"aa:num->real") (X_CHOOSE_THEN (← q r"bb:num->real") (X_CHOOSE_THEN (← q r"ff:num->real") STRIP_ASSUME_TAC)))) THEN SUBGOAL_THEN (← q r"&2 * BB * (CC + &1) / M pow 2 < e / &6") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"~(e = &0) /\ ~(BB = &0) /\ ~(CC + &1 = &0)") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"&0 < e") THEN UNDISCH_TAC (← q r"&0 < BB") THEN UNDISCH_TAC (← q r"&0 < CC") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &12 * BB * (CC + &1) / e") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"&0 < CC") THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"&12 * BB * (CC + &1) / e < M pow 2") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"&0 <= &12 * BB * (CC + &1) / e") ASSUME_TAC THENL [UNDISCH_TAC (← q r"&0 < &12 * BB * (CC + &1) / e") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt(&12 * BB * (CC + &1) / e) pow 2 =
                     &12 * BB * (CC + &1) / e") (SUBST1_TAC o GSYM) THENL [ASM_SIMP_TAC [SQRT_POW2], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= sqrt(&12 * BB * (CC + &1) / e)") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LE THEN UNDISCH_TAC (← q r"&0 < &12 * BB * (CC + &1) / e") THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"sqrt (&12 * BB * (CC + &1) / e) + &1 = M") THEN UNDISCH_TAC (← q r"&0 <= sqrt(&12 * BB * (CC + &1) / e)") THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [real_div] THEN SUBGOAL_THEN (← q r"e * inv(&6) = &2 * BB * (CC + &1) * inv(&12 * BB * (CC + &1) * inv e)") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(e = &0)") THEN UNDISCH_TAC (← q r"~(BB = &0)") THEN UNDISCH_TAC (← q r"~(CC + &1 = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LT_LMUL_EQ, REAL_LT_MUL, r6, REAL_OF_NUM_LT, ARITH] THEN MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC [(← GSYM real_div)], ALL_TAC] THEN ABBREV_TAC (← q r"L = sum(0..nn)
      (\k. (aa:num->real) k * exp(--((ff:num->real) k pow 2 / &2)))") THEN SUBGOAL_THEN (← q r"((\n. simple_expectation (p:A prob_space)
         (\x:A. sum(0..nn)
           (\k. (aa:num->real) k * cos((ff:num->real) k * (X:num->A->real) n x) +
                (bb:num->real) k * sin(ff k * X n x)))) --->
        L) sequentially") ASSUME_TAC THENL [EXPAND_TAC "L" THEN MATCH_MP_TAC SIMPLE_TRIG_POLY_WEAK_CONVERGENCE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"L = real_integral (:real)
        (\y. sum(0..nn)
          (\k. (aa:num->real) k * cos((ff:num->real) k * y) +
               (bb:num->real) k * sin(ff k * y)) *
          std_normal_density y)") ASSUME_TAC THENL [EXPAND_TAC "L" THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN REWRITE_TAC [GAUSSIAN_INTEGRAL_TRIG_POLY], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. abs(simple_expectation (p:A prob_space)
         (\a:A. (g:real->real)((X:num->A->real) n a)) -
        simple_expectation p
         (\a:A. sum(0..nn)
           (\k. (aa:num->real) k * cos((ff:num->real) k * X n a) +
                (bb:num->real) k * sin(ff k * X n a)))) <=
        e / &6 + &2 * BB * CC / M pow 2") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"g:real->real"), (← q r"\y:real. sum(0..nn)
          (\k. (aa:num->real) k * cos((ff:num->real) k * y) +
               (bb:num->real) k * sin(ff k * y))"), (← q r"BB:real"), (← q r"CC:real"), (← q r"e:real"), (← q r"M:real")] SIMPLE_STEP_C_BOUND) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(L - real_integral (:real)
        (\y. (g:real->real) y * std_normal_density y)) <=
        e / &6 + &2 * BB / M pow 2") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"g:real->real"), (← q r"\y:real. sum(0..nn)
          (\k. (aa:num->real) k * cos((ff:num->real) k * y) +
               (bb:num->real) k * sin(ff k * y))"), (← q r"BB:real"), (← q r"e:real"), (← q r"M:real"), (← q r"L:real")] STEP_D_BOUND) THEN BETA_TAC THEN ANTS_TAC THENL [EXPAND_TAC "L" THEN ASM_REWRITE_TAC [GAUSSIAN_INTEGRAL_TRIG_POLY], DISCH_THEN ACCEPT_TAC], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o ((GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY]) o (checkM (fun th => (do let z4 ← (do let z5 ← (pure th); pure (concl z5)); let z3 ← (q r"nn:num"); pure (free_in z3 z4)))))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs(simple_expectation (p:A prob_space)
      (\a:A. (g:real->real)((X:num->A->real) n a)) -
      simple_expectation p
      (\a:A. sum(0..nn)
        (\k. (aa:num->real) k * cos((ff:num->real) k * X n a) +
             (bb:num->real) k * sin(ff k * X n a)))) < e / &3") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"e / &6 + &2 * BB * CC / M pow 2") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&2 * BB * (CC + &1) / M pow 2") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, ASM_SIMP_TAC [REAL_LE_DIV2_EQ, REAL_POW_LT] THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(simple_expectation (p:A prob_space)
      (\a:A. sum(0..nn)
        (\k. (aa:num->real) k * cos((ff:num->real) k * (X:num->A->real) n a) +
             (bb:num->real) k * sin(ff k * X n a))) -
      L) < e / &3") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(L - real_integral (:real)
      (\y. (g:real->real) y * std_normal_density y)) < e / &3") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"e / &6 + &2 * BB / M pow 2") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&2 * BB * (CC + &1) / M pow 2") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < BB") THEN REAL_ARITH_TAC, GEN_REWRITE_TAC LAND_CONV [(← GSYM REAL_MUL_LID)] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"&0 < CC") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC [REAL_POW_LT]]]], ALL_TAC] THEN ABBREV_TAC (← q r"eg = simple_expectation (p:A prob_space)
      (\a:A. (g:real->real)((X:num->A->real) n a))") THEN ABBREV_TAC (← q r"et = simple_expectation (p:A prob_space)
      (\a:A. sum(0..nn)
        (\k. (aa:num->real) k * cos((ff:num->real) k * (X:num->A->real) n a) +
             (bb:num->real) k * sin(ff k * X n a)))") THEN ABBREV_TAC (← q r"ig = real_integral (:real)
      (\y. (g:real->real) y * std_normal_density y)") THEN ASM_REAL_ARITH_TAC)

  let INTEGRAL_BOUNDED_LE_CDF ← prove
    r"!(g:real->real) b.
     (!y. &0 <= g y /\ g y <= &1) /\ (!y. y > b ==> g y = &0) /\
     (!y. g real_continuous atreal y)
     ==> real_integral (:real) (\y. g y * std_normal_density y) <= std_normal_cdf b"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\y:real. g y * std_normal_density y) real_integrable_on (:real)") ASSUME_TAC THENL [MATCH_MP_TAC BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"&1") THEN GEN_TAC THEN UNDISCH_TAC (← q r"!y:real. &0 <= g y /\ g y <= &1") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:real"))) THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [std_normal_cdf] THEN MP_TAC (← ISPECL [(← q r"\y:real. g y * std_normal_density y"), (← q r"\y:real. if y IN {t | t <= b} then std_normal_density y else &0"), (← q r"(:real)"), (← q r"real_integral (:real) (\y:real. g y * std_normal_density y)"), (← q r"real_integral (:real) (\y:real. if y IN {t | t <= b} then std_normal_density y else &0)")] HAS_REAL_INTEGRAL_LE) THEN BETA_TAC THEN REWRITE_TAC [REAL_INTEGRAL_RESTRICT_UNIV] THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE], ALL_TAC] THEN GEN_TAC THEN REWRITE_TAC [IN_UNIV, IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"x <= b") THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * std_normal_density x") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [STD_NORMAL_DENSITY_NONNEG] THEN UNDISCH_TAC (← q r"!y:real. &0 <= g y /\ g y <= &1") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:real"))) THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_LID, REAL_LE_REFL]], ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(g:real->real) x = &0") SUBST1_TAC THENL [UNDISCH_TAC (← q r"!y:real. y > b ==> g y = &0") THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_LZERO, REAL_LE_REFL]]], SIMP_TAC []])

  let CDF_LE_INTEGRAL_BOUNDED ← prove
    r"!(g:real->real) a.
     (!y. &0 <= g y /\ g y <= &1) /\ (!y. y <= a ==> g y = &1) /\
     (!y. g real_continuous atreal y)
     ==> std_normal_cdf a <= real_integral (:real) (\y. g y * std_normal_density y)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\y:real. g y * std_normal_density y) real_integrable_on (:real)") ASSUME_TAC THENL [MATCH_MP_TAC BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"&1") THEN GEN_TAC THEN UNDISCH_TAC (← q r"!y:real. &0 <= g y /\ g y <= &1") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:real"))) THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [std_normal_cdf] THEN MP_TAC (← ISPECL [(← q r"\y:real. if y IN {t | t <= a} then std_normal_density y else &0"), (← q r"\y:real. g y * std_normal_density y"), (← q r"(:real)"), (← q r"real_integral (:real) (\y:real. if y IN {t | t <= a} then std_normal_density y else &0)"), (← q r"real_integral (:real) (\y:real. g y * std_normal_density y)")] HAS_REAL_INTEGRAL_LE) THEN BETA_TAC THEN REWRITE_TAC [REAL_INTEGRAL_RESTRICT_UNIV] THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN GEN_TAC THEN REWRITE_TAC [IN_UNIV, IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"x <= a") THENL [ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"!y:real. y <= a ==> g y = &1") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [REAL_MUL_LID, REAL_LE_REFL], ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [STD_NORMAL_DENSITY_NONNEG] THEN UNDISCH_TAC (← q r"!y:real. &0 <= g y /\ g y <= &1") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:real"))) THEN REAL_ARITH_TAC], SIMP_TAC []])

  -- @@RETURN BEGIN
  return { SIMPLE_STEP_C_BOUND, STEP_D_BOUND, SIMPLE_WEAK_CONVERGENCE_FROM_CHAR_FN,
           INTEGRAL_BOUNDED_LE_CDF, CDF_LE_INTEGRAL_BOUNDED }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 11432 to 12088           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions17 where
  -- @@FIELDS
  SIMPLE_CHAR_FN_DETERMINES_NORMAL_CDF_LIMIT : thm
  SIMPLE_LEVY_CONTINUITY_CLT : thm
  SIMPLE_CHAR_FN_RE_DIV : thm
  SIMPLE_CHAR_FN_IM_DIV : thm
  SIMPLE_RV_DIV : thm
  SIMPLE_RV_SUM_DIV : thm
  CLT_CONVERGENCE_IN_DISTRIBUTION : thm
  CDF_SIMPLE_AGREE : thm
  CHAR_FN_RE_SIMPLE : thm
  CHAR_FN_IM_SIMPLE : thm
  GENERAL_CLT : thm
  SIMPLE_RV_CDF_DECOMPOSE : thm
  SIMPLE_RV_CDF_AS_SUM : thm
  SIMPLE_RV_JOINT_CDF_AS_DOUBLE_SUM : thm
  MUTUALLY_INDEP_RV_IMP_INDEP_RV : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions17 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions04 : CharacteristicFunctions04) (BCharacteristicFunctions08 : CharacteristicFunctions08) (BCharacteristicFunctions13 : CharacteristicFunctions13) (BCharacteristicFunctions14 : CharacteristicFunctions14) (BCharacteristicFunctions15 : CharacteristicFunctions15) (BCharacteristicFunctions16 : CharacteristicFunctions16) :
    ExceptT String IO CharacteristicFunctions17 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_RING, SET_TAC, .. } := D
  let { DISJOINT, EVENTUALLY_SEQUENTIALLY, EXPECTATION_SIMPLE_AGREE, EXTENSION,
        FINITE_EMPTY, FINITE_IMAGE, FINITE_INSERT, FINITE_SUBSET, FUN_EQ_THM, .. } := D.core1
  let { IMAGE_CLAUSES, INTERS_2, IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_INTER, IN_NUMSEG,
        LT_0, NOT_INSERT_EMPTY, NOT_IN_EMPTY, PROB_FINITE_ADDITIVE_IMAGE,
        PROB_INTER_IN_EVENTS, PRODUCT_CLAUSES, RANDOM_VARIABLE_LEVEL_SET, .. } := D.core2
  let { REALLIM_LE, REAL_CONTINUOUS_ADD, REAL_CONTINUOUS_AT_ID, REAL_CONTINUOUS_CONST,
        REAL_CONTINUOUS_DIV_ATREAL, REAL_CONTINUOUS_MAX, REAL_CONTINUOUS_MIN,
        REAL_CONTINUOUS_SUB, .. } := D.core3
  let { REAL_LE_LDIV_EQ, REAL_LE_MUL, REAL_LE_RDIV_EQ, REAL_LE_TRANS, REAL_LT_01,
        REAL_LT_LDIV_EQ, REAL_LT_MUL, REAL_LT_RDIV_EQ, REAL_MUL_RID, REAL_MUL_SYM,
        REAL_OF_NUM_LT, REAL_POS, REAL_POW_MUL, SIMPLE_COVARIANCE_INDEP,
        SIMPLE_EXPECTATION_POW2_DIV, .. } := D.core4
  let { SIMPLE_EXPECTATION_SUM_ZERO, SIMPLE_IMAGE, SIMPLE_RV_CMUL,
        SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS, SIMPLE_RV_SUM_NUMSEG,
        SIMPLE_VARIANCE_SUM_IID, SQRT_POS_LT, SQRT_POW_2, SUBSET, SUM_EQ, SUM_LMUL,
        SUM_RMUL, TRIVIAL_LIMIT_SEQUENTIALLY, UNIONS_IMAGE, VARIANCE_SIMPLE, cdf,
        char_fn_im, char_fn_re, indep_rv, random_variable, real_div, simple_rv, .. } := D.core5
  let { SIMPLE_CDF_BOUNDS, SIMPLE_RV_REAL_COMPOSE, simple_cdf, simple_char_fn_im,
        simple_char_fn_re, .. } := BCharacteristicFunctions01
  let { CLT_VARIANCE_FORM, SIMPLE_VARIANCE_MEAN_ZERO, .. } := BCharacteristicFunctions04
  let { mutually_indep_rv, .. } := BCharacteristicFunctions08
  let { STD_NORMAL_CDF_CONTINUOUS, .. } := BCharacteristicFunctions13
  let { BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ, CONTINUOUS_LIMIT_SANDWICH,
        REALLIM_SUBSEQUENCE, REALLIM_SUBSEQ_SAME_LIMIT,
        SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS, .. } := BCharacteristicFunctions14
  let { SIMPLE_CDF_LE_EXPECTATION, SIMPLE_EXPECTATION_LE_CDF, .. } := BCharacteristicFunctions15
  let { CDF_LE_INTEGRAL_BOUNDED, INTEGRAL_BOUNDED_LE_CDF,
        SIMPLE_WEAK_CONVERGENCE_FROM_CHAR_FN, .. } := BCharacteristicFunctions16
  -- @@SCOPE END

  let SIMPLE_CHAR_FN_DETERMINES_NORMAL_CDF_LIMIT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 <= &1 - z <=> z <= &0")
    prove
      r"!p:A prob_space (X:num->A->real) x l.
       (!n. simple_rv p (X n)) /\
       (?C. &0 < C /\ !n. simple_expectation p (\x. X n x pow 2) <= C) /\
       (!t. ((\n. simple_char_fn_re p (X n) t) ---> exp(--(t pow 2 / &2)))
            sequentially) /\
       (!t. ((\n. simple_char_fn_im p (X n) t) ---> &0) sequentially) /\
       ((\n. simple_cdf p (X n) x) ---> l) sequentially
       ==> l = std_normal_cdf x"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_LIMIT_SANDWICH THEN REWRITE_TAC [STD_NORMAL_CDF_CONTINUOUS] THEN X_GEN_TAC (← q r"h:real") THEN DISCH_TAC THEN CONJ_TAC THENL [ABBREV_TAC (← q r"g_low = \y:real. max (&0) (min (&1) (&1 - (y - (x - h)) / h))") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_integral (:real)
          (\y:real. g_low y * std_normal_density y)") THEN CONJ_TAC THENL [MATCH_MP_TAC CDF_LE_INTEGRAL_BOUNDED THEN EXPAND_TAC "g_low" THEN CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&1 <= &1 - (y - (x - h)) / h") MP_TAC THENL [ASM_SIMP_TAC [r1, REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_MAX THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_MIN THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_DIV_ATREAL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_AT_ID, REAL_CONTINUOUS_CONST], CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], ASM_REAL_ARITH_TAC]]]]]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n:num. simple_expectation (p:A prob_space)
                   (\a:A. (g_low:real->real) ((X:num->A->real) n a))"), (← q r"\n:num. simple_cdf (p:A prob_space) ((X:num->A->real) n) x"), (← q r"real_integral (:real)
           (\y:real. (g_low:real->real) y * std_normal_density y)"), (← q r"l:real")] REALLIM_LE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_WEAK_CONVERGENCE_FROM_CHAR_FN THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [EXPAND_TAC "g_low" THEN GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_MAX THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_MIN THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_DIV_ATREAL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_AT_ID, REAL_CONTINUOUS_CONST], CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], ASM_REAL_ARITH_TAC]]]]], EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [REAL_LT_01] THEN GEN_TAC THEN EXPAND_TAC "g_low" THEN REAL_ARITH_TAC], ALL_TAC] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_LE_CDF THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "g_low" THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&1 - (y - (x - h)) / h < &0") MP_TAC THENL [SUBGOAL_THEN (← q r"&1 < (y - (x - h)) / h") (fun th => MP_TAC th THEN REAL_ARITH_TAC) THEN ASM_SIMP_TAC [REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]], SIMP_TAC []], ABBREV_TAC (← q r"g_up = \y:real. max (&0) (min (&1) ((x + h - y) / h))") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_integral (:real)
          (\y:real. g_up y * std_normal_density y)") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n:num. simple_cdf (p:A prob_space) ((X:num->A->real) n) x"), (← q r"\n:num. simple_expectation (p:A prob_space)
                    (\a:A. (g_up:real->real) ((X:num->A->real) n a))"), (← q r"l:real"), (← q r"real_integral (:real)
            (\y:real. (g_up:real->real) y * std_normal_density y)")] REALLIM_LE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_WEAK_CONVERGENCE_FROM_CHAR_FN THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [EXPAND_TAC "g_up" THEN GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_MAX THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_MIN THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_DIV_ATREAL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_CONST, REAL_CONTINUOUS_AT_ID]], CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], ASM_REAL_ARITH_TAC]]]], EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [REAL_LT_01] THEN GEN_TAC THEN EXPAND_TAC "g_up" THEN REAL_ARITH_TAC], ALL_TAC] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_CDF_LE_EXPECTATION THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "g_up" THEN CONJ_TAC THENL [X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&1 <= (x + h - y) / h") MP_TAC THENL [ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC], SIMP_TAC []], MATCH_MP_TAC INTEGRAL_BOUNDED_LE_CDF THEN EXPAND_TAC "g_up" THEN CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(x + h - y) / h < &0") MP_TAC THENL [ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_MAX THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_MIN THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_DIV_ATREAL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_CONST, REAL_CONTINUOUS_AT_ID]], CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_CONST], ASM_REAL_ARITH_TAC]]]]]]])

  let SIMPLE_LEVY_CONTINUITY_CLT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= a /\ a <= &1 ==> abs a <= &1")
    let r2 ← REAL_ARITH (← q r"&0 <= a /\ a <= &1 ==> abs a <= &1")
    prove
      r"!p:A prob_space (X:num->A->real).
      (!n. simple_rv p (X n)) /\
      (?C. &0 < C /\
           !n. simple_expectation p (\x. (X:num->A->real) n x pow 2) <= C) /\
      (!t. ((\n. simple_char_fn_re p (X n) t) ---> exp(--(t pow 2 / &2)))
           sequentially) /\
      (!t. ((\n. simple_char_fn_im p (X n) t) ---> &0) sequentially)
      ==> !x. ((\n. simple_cdf p (X n) x) ---> std_normal_cdf x) sequentially"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"x:real") THEN SUBGOAL_THEN (← q r"!e. &0 < e ==>
       ?M. &0 < M /\
       ?N:num. !n. N <= n ==>
         prob (p:A prob_space) {a | a IN prob_carrier p /\
                                     abs((X:num->A->real) n a) >= M} < e") ASSUME_TAC THENL [X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"C:real")] SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN EXISTS_TAC (← q r"M:real") THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC (← ISPECL [(← q r"\n:num. simple_cdf (p:A prob_space) ((X:num->A->real) n) x"), (← q r"std_normal_cdf x"), (← q r"&1")] REALLIM_SUBSEQ_SAME_LIMIT) THEN BETA_TAC THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC SIMPLE_CDF_BOUNDS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"r:num->num") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\k:num. simple_cdf (p:A prob_space) ((X:num->A->real) ((r:num->num) k)) x"), (← q r"&1")] BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ) THEN BETA_TAC THEN ANTS_TAC THENL [GEN_TAC THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC SIMPLE_CDF_BOUNDS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"l:real") (X_CHOOSE_THEN (← q r"s:num->num") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"s:num->num") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"l:real = std_normal_cdf x") SUBST_ALL_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. (X:num->A->real) ((r:num->num) ((s:num->num) k))"), (← q r"x:real"), (← q r"l:real")] SIMPLE_CHAR_FN_DETERMINES_NORMAL_CDF_LIMIT) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"t:real") THEN MP_TAC (← ISPECL [(← q r"\n:num. simple_char_fn_re (p:A prob_space) ((X:num->A->real) n) t"), (← q r"exp(--(t pow 2 / &2))"), (← q r"\k:num. (r:num->num) ((s:num->num) k)")] REALLIM_SUBSEQUENCE) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (fun th => MATCH_MP_TAC th) THEN FIRST_X_ASSUM (fun th => MATCH_MP_TAC th) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"t:real") THEN MP_TAC (← ISPECL [(← q r"\n:num. simple_char_fn_im (p:A prob_space) ((X:num->A->real) n) t"), (← q r"&0"), (← q r"\k:num. (r:num->num) ((s:num->num) k)")] REALLIM_SUBSEQUENCE) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (fun th => MATCH_MP_TAC th) THEN FIRST_X_ASSUM (fun th => MATCH_MP_TAC th) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC []], ASM_REWRITE_TAC []])

  let SIMPLE_CHAR_FN_RE_DIV ← prove
    r"!p:A prob_space (X:A->real) c t.
     simple_char_fn_re p (\x. X x / c) t = simple_char_fn_re p X (t / c)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_char_fn_re, real_div] THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING)

  let SIMPLE_CHAR_FN_IM_DIV ← prove
    r"!p:A prob_space (X:A->real) c t.
     simple_char_fn_im p (\x. X x / c) t = simple_char_fn_im p X (t / c)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_char_fn_im, real_div] THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING)

  let SIMPLE_RV_DIV ← prove
    r"!p:A prob_space X c.
     simple_rv p X ==> simple_rv p (\x. X x / c)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. (X:A->real) x / c) = (\x. inv(c) * X x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div] THEN GEN_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC []])

  let SIMPLE_RV_SUM_DIV ← prove
    r"!p:A prob_space (X:num->A->real) n c.
     (!k. simple_rv p (X k))
     ==> simple_rv p (\a. sum(0..n) (\i. X i a) / c)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_RV_DIV THEN MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG THEN ASM_REWRITE_TAC [])

  let CLT_CONVERGENCE_IN_DISTRIBUTION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> x <= &2 * x")
    let r2 ← REAL_ARITH (← q r"&0 < x ==> ~(x = &0)")
    prove
      r"!p:A prob_space (X:num->A->real).
      (!n. simple_rv p (X n)) /\
      (!i. simple_expectation p (X i) = &0) /\
      &0 < simple_variance p (X 0) /\
      (!i. simple_variance p (X i) = simple_variance p (X 0)) /\
      (!i j. ~(i = j) ==> indep_rv p (X i) (X j)) /\
      (!i t. simple_char_fn_re p (X i) t = simple_char_fn_re p (X 0) t /\
             simple_char_fn_im p (X i) t = simple_char_fn_im p (X 0) t) /\
      (!n k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
      ==> !x. ((\n. simple_cdf p
                  (\a. sum(0..n) (\i. X i a) /
                       (sqrt(simple_variance p (X 0)) * sqrt(&(SUC n)))) x)
               ---> std_normal_cdf x) sequentially"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. \a:A. sum(0..n) (\i. (X:num->A->real) i a) /
                      (sqrt(simple_variance p (X 0)) * sqrt(&(SUC n)))")] SIMPLE_LEVY_CONTINUITY_CLT) THEN BETA_TAC THEN ANTS_TAC THENL [FIRST_X_ASSUM (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN ABBREV_TAC (← q r"sigma2 = simple_variance (p:A prob_space) ((X:num->A->real) 0)") THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_SUM_DIV THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"&2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"&0 < sigma2") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < sqrt sigma2") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < sqrt(&(SUC n))") ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(sqrt sigma2 * sqrt(&(SUC n)) = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r2 THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\a:A. sum(0..n) (\i. (X:num->A->real) i a))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUM_NUMSEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\a:A. sum(0..n) (\i. (X:num->A->real) i a)"), (← q r"sqrt sigma2 * sqrt(&(SUC n))")] SIMPLE_EXPECTATION_POW2_DIV) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\a:A. sum(0..n) (\i. (X:num->A->real) i a)) = &0") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"n:num")] SIMPLE_EXPECTATION_SUM_ZERO) THEN ANTS_TAC THENL [ASM_MESON_TAC [], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x:A. (sum(0..n) (\i. (X:num->A->real) i x)) pow 2) =
         simple_variance p (\a. sum(0..n) (\i. X i a))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SIMPLE_VARIANCE_MEAN_ZERO THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_variance (p:A prob_space)
           (\a:A. sum(0..n) (\i. (X:num->A->real) i a)) = &(SUC n) * sigma2") SUBST1_TAC THENL [EXPAND_TAC "sigma2" THEN MATCH_MP_TAC SIMPLE_VARIANCE_SUM_IID THEN REPEAT CONJ_TAC THENL [ASM_MESON_TAC [], REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_COVARIANCE_INDEP THEN ASM_MESON_TAC [], ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(sqrt sigma2 * sqrt (&(SUC n))) pow 2 = sigma2 * &(SUC n)") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_MUL] THEN SUBGOAL_THEN (← q r"sqrt sigma2 pow 2 = sigma2") SUBST1_TAC THENL [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sqrt (&(SUC n)) pow 2 = &(SUC n)") SUBST1_TAC THENL [MATCH_MP_TAC SQRT_POW_2 THEN REWRITE_TAC [REAL_POS], ALL_TAC] THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < sigma2 * &(SUC n)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN SUBGOAL_THEN (← q r"&(SUC n) * sigma2 = sigma2 * &(SUC n)") SUBST1_TAC THENL [MESON_TAC [REAL_MUL_SYM], ALL_TAC] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_POS]], X_GEN_TAC (← q r"t:real") THEN EXPAND_TAC "sigma2" THEN REWRITE_TAC [SIMPLE_CHAR_FN_RE_DIV] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"t:real")] CLT_VARIANCE_FORM) THEN ANTS_TAC THENL [ASM_MESON_TAC [], MESON_TAC []], X_GEN_TAC (← q r"t:real") THEN EXPAND_TAC "sigma2" THEN REWRITE_TAC [SIMPLE_CHAR_FN_IM_DIV] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"t:real")] CLT_VARIANCE_FORM) THEN ANTS_TAC THENL [ASM_MESON_TAC [], MESON_TAC []]], SIMP_TAC []])

  let CDF_SIMPLE_AGREE ← prove
    r"!p:A prob_space X x. cdf p X x = simple_cdf p X x"
    (REWRITE_TAC [cdf, simple_cdf])

  let CHAR_FN_RE_SIMPLE ← prove
    r"!p:A prob_space X t. simple_rv p X ==> char_fn_re p X t = simple_char_fn_re p X t"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [char_fn_re, simple_char_fn_re] THEN MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC [])

  let CHAR_FN_IM_SIMPLE ← prove
    r"!p:A prob_space X t. simple_rv p X ==> char_fn_im p X t = simple_char_fn_im p X t"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [char_fn_im, simple_char_fn_im] THEN MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN MATCH_MP_TAC SIMPLE_RV_CMUL THEN ASM_REWRITE_TAC [])

  let GENERAL_CLT ← prove
    r"!p:A prob_space (X:num->A->real).
    (!n. simple_rv p (X n)) /\
    (!i. expectation p (X i) = &0) /\
    &0 < variance p (X 0) /\
    (!i. variance p (X i) = variance p (X 0)) /\
    (!i j. ~(i = j) ==> indep_rv p (X i) (X j)) /\
    (!i t. char_fn_re p (X i) t = char_fn_re p (X 0) t /\
           char_fn_im p (X i) t = char_fn_im p (X 0) t) /\
    (!n k. k < n ==> indep_rv p (\x. sum(0..k) (\i. X i x)) (X (SUC k)))
    ==> !x. ((\n. cdf p
                (\a. sum(0..n) (\i. X i a) /
                     (sqrt(variance p (X 0)) * sqrt(&(SUC n)))) x)
             ---> std_normal_cdf x) sequentially"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [CDF_SIMPLE_AGREE] THEN SUBGOAL_THEN (← q r"variance (p:A prob_space) ((X:num->A->real) 0) =
                simple_variance p (X 0)") SUBST1_TAC THENL [MATCH_MP_TAC VARIANCE_SIMPLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC CLT_CONVERGENCE_IN_DISTRIBUTION THEN SUBGOAL_THEN (← q r"!i:num. simple_expectation (p:A prob_space)
    ((X:num->A->real) i) = expectation p (X i)") ASSUME_TAC THENL [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i:num. simple_variance (p:A prob_space)
    ((X:num->A->real) i) = variance p (X i)") ASSUME_TAC THENL [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC VARIANCE_SIMPLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i:num t:real.
    simple_char_fn_re (p:A prob_space) ((X:num->A->real) i) t =
      char_fn_re p (X i) t /\
    simple_char_fn_im p (X i) t = char_fn_im p (X i) t") ASSUME_TAC THENL [REPEAT GEN_TAC THEN CONJ_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CHAR_FN_RE_SIMPLE THEN ASM_REWRITE_TAC [], CONV_TAC SYM_CONV THEN MATCH_MP_TAC CHAR_FN_IM_SIMPLE THEN ASM_REWRITE_TAC []], ALL_TAC] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], GEN_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC [], GEN_TAC THEN ASM_MESON_TAC [], ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN ASM_MESON_TAC [], ASM_REWRITE_TAC []])

  let SIMPLE_RV_CDF_DECOMPOSE ← prove
    r"!p:A prob_space X a.
     simple_rv p X
     ==> {x | x IN prob_carrier p /\ X x <= a} =
         UNIONS (IMAGE (\v. {x | x IN prob_carrier p /\ X x = v})
                       {v | v IN IMAGE X (prob_carrier p) /\ v <= a})"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [UNIONS_IMAGE, EXTENSION] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [IN_ELIM_THM] THEN EQ_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"(X:A->real) z") THEN ASM_REWRITE_TAC [IN_IMAGE] THEN EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC])

  let SIMPLE_RV_CDF_AS_SUM ← prove
    r"!p:A prob_space X a.
     simple_rv p X
     ==> prob p {x | x IN prob_carrier p /\ X x <= a} =
         sum {v | v IN IMAGE X (prob_carrier p) /\ v <= a}
             (\v. prob p {x | x IN prob_carrier p /\ X x = v})"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP SIMPLE_RV_CDF_DECOMPOSE th)])) THEN MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE ((X:A->real)) (prob_carrier p)") THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"simple_rv p (X:A->real)") THEN REWRITE_TAC [simple_rv, (← GSYM SIMPLE_IMAGE)] THEN SIMP_TAC [FINITE_IMAGE], SET_TAC []], GEN_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_LEVEL_SET THEN UNDISCH_TAC (← q r"simple_rv p (X:A->real)") THEN REWRITE_TAC [simple_rv] THEN MESON_TAC [], REPEAT GEN_TAC THEN REWRITE_TAC [IN_ELIM_THM, DISJOINT] THEN STRIP_TAC THEN REWRITE_TAC [EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_ELIM_THM] THEN ASM_MESON_TAC []])

  let SIMPLE_RV_JOINT_CDF_AS_DOUBLE_SUM ← prove
    r"!p:A prob_space X Y a b.
     simple_rv p X /\ simple_rv p Y
     ==> prob p {x | x IN prob_carrier p /\ X x <= a /\ Y x <= b} =
         sum {v | v IN IMAGE X (prob_carrier p) /\ v <= a}
           (\v. sum {w | w IN IMAGE Y (prob_carrier p) /\ w <= b}
             (\w. prob p {x | x IN prob_carrier p /\ X x = v /\ Y x = w}))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x <= a /\ (Y:A->real) x <= b} =
     UNIONS (IMAGE (\v. {x | x IN prob_carrier p /\ X x = v /\ Y x <= b})
       {v | v IN IMAGE X (prob_carrier p) /\ v <= a})") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_IMAGE, EXTENSION] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [IN_ELIM_THM] THEN EQ_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"(X:A->real) z") THEN ASM_REWRITE_TAC [IN_IMAGE] THEN EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (UNIONS (IMAGE (\v. {x:A | x IN prob_carrier p /\
       (X:A->real) x = v /\ (Y:A->real) x <= b})
       {v | v IN IMAGE X (prob_carrier p) /\ v <= a})) =
     sum {v | v IN IMAGE X (prob_carrier p) /\ v <= a}
       (\v. prob p {x | x IN prob_carrier p /\ X x = v /\ Y x <= b})") SUBST1_TAC THENL [MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE ((X:A->real)) (prob_carrier p)") THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"simple_rv p (X:A->real)") THEN REWRITE_TAC [simple_rv, (← GSYM SIMPLE_IMAGE)] THEN SIMP_TAC [FINITE_IMAGE], SET_TAC []], X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v /\
        (Y:A->real) x <= b} =
       {x | x IN prob_carrier p /\ X x = v} INTER
       {x | x IN prob_carrier p /\ Y x <= b}") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_LEVEL_SET THEN UNDISCH_TAC (← q r"simple_rv p (X:A->real)") THEN REWRITE_TAC [simple_rv] THEN MESON_TAC [], UNDISCH_TAC (← q r"simple_rv p (Y:A->real)") THEN REWRITE_TAC [simple_rv, random_variable] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"b:real"))) THEN REWRITE_TAC []], REPEAT GEN_TAC THEN REWRITE_TAC [IN_ELIM_THM, DISJOINT] THEN STRIP_TAC THEN REWRITE_TAC [EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_ELIM_THM] THEN ASM_MESON_TAC []], ALL_TAC] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v /\ (Y:A->real) x <= b} =
     UNIONS (IMAGE (\w. {x | x IN prob_carrier p /\ X x = v /\ Y x = w})
       {w | w IN IMAGE Y (prob_carrier p) /\ w <= b})") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_IMAGE, EXTENSION] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [IN_ELIM_THM] THEN EQ_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"(Y:A->real) z") THEN ASM_REWRITE_TAC [IN_IMAGE] THEN EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE ((Y:A->real)) (prob_carrier p)") THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"simple_rv p (Y:A->real)") THEN REWRITE_TAC [simple_rv, (← GSYM SIMPLE_IMAGE)] THEN SIMP_TAC [FINITE_IMAGE], SET_TAC []], X_GEN_TAC (← q r"w:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN MATCH_MP_TAC SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN REWRITE_TAC [IN_ELIM_THM, DISJOINT] THEN STRIP_TAC THEN REWRITE_TAC [EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_ELIM_THM] THEN ASM_MESON_TAC []])

  let MUTUALLY_INDEP_RV_IMP_INDEP_RV ← prove
    r"!p:A prob_space X n i j.
     mutually_indep_rv p X n /\
     simple_rv p (X i) /\ simple_rv p (X j) /\
     i <= n /\ j <= n /\ ~(i = j)
     ==> indep_rv p (X i) (X j)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [indep_rv] THEN SUBGOAL_THEN (← q r"random_variable p ((X:num->A->real) i)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_rv p ((X:num->A->real) i)") THEN REWRITE_TAC [simple_rv] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable p ((X:num->A->real) j)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_rv p ((X:num->A->real) j)") THEN REWRITE_TAC [simple_rv] THEN MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) i)") (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP SIMPLE_RV_CDF_AS_SUM th)])) THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) j)") (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP SIMPLE_RV_CDF_AS_SUM th)])) THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) i) /\
                simple_rv p ((X:num->A->real) j)") (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP SIMPLE_RV_JOINT_CDF_AS_DOUBLE_SUM th)])) THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!v w. prob p {x:A | x IN prob_carrier p /\
      (X:num->A->real) i x = v /\ X j x = w} =
      prob p {x | x IN prob_carrier p /\ X i x = v} *
      prob p {x | x IN prob_carrier p /\ X j x = w}") ASSUME_TAC THENL [REPEAT GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"{i:num,j}"), (← q r"\m:num. if m = i then v else w:real")])) THEN REWRITE_TAC [FINITE_INSERT, FINITE_EMPTY, NOT_INSERT_EMPTY] THEN ANTS_TAC THENL [REWRITE_TAC [SUBSET, IN_INSERT, NOT_IN_EMPTY, IN_NUMSEG] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [INTERS_2, IMAGE_CLAUSES] THEN SIMP_TAC [PRODUCT_CLAUSES, FINITE_INSERT, FINITE_EMPTY] THEN ASM_REWRITE_TAC [NOT_IN_EMPTY, IN_INSERT, PRODUCT_CLAUSES, REAL_MUL_RID] THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN GEN_TAC THEN ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUM_LMUL] THEN REWRITE_TAC [SUM_RMUL])

  -- @@RETURN BEGIN
  return { SIMPLE_CHAR_FN_DETERMINES_NORMAL_CDF_LIMIT, SIMPLE_LEVY_CONTINUITY_CLT,
           SIMPLE_CHAR_FN_RE_DIV, SIMPLE_CHAR_FN_IM_DIV, SIMPLE_RV_DIV,
           SIMPLE_RV_SUM_DIV, CLT_CONVERGENCE_IN_DISTRIBUTION, CDF_SIMPLE_AGREE,
           CHAR_FN_RE_SIMPLE, CHAR_FN_IM_SIMPLE, GENERAL_CLT, SIMPLE_RV_CDF_DECOMPOSE,
           SIMPLE_RV_CDF_AS_SUM, SIMPLE_RV_JOINT_CDF_AS_DOUBLE_SUM,
           MUTUALLY_INDEP_RV_IMP_INDEP_RV }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 12140 to 12679           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions18 where
  -- @@FIELDS
  RV_SIGMA_ATOM_INDEP_POINT_MASS : thm
  RV_SIGMA_ATOM_INDEP_CDF : thm
  MUTUALLY_INDEP_RV_SUM_INDEP_RV : thm
  GENERAL_CLT_MUTUAL : thm
  RV_SIGMA_ATOM_INDEP_POINT_MASS_GEN : thm
  INDEP_RV_SIGMA_EVENT_POINT_MASS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions18 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions08 : CharacteristicFunctions08) (BCharacteristicFunctions17 : CharacteristicFunctions17) :
    ExceptT String IO CharacteristicFunctions18 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, MESON_TAC, SET_TAC, .. } := D
  let { DISJOINT, EXTENSION, FINITE_IMAGE, FINITE_NUMSEG_LE, FINITE_NUMSEG_LT,
        FINITE_SING, FINITE_SUBSET, FINITE_UNION, .. } := D.core1
  let { IMAGE_CLAUSES, IMAGE_ID, IMAGE_UNION, INTEGRABLE_IMP_RANDOM_VARIABLE,
        INTEGRABLE_SIMPLE, INTEGRABLE_SUM, INTERS_1, INTERS_UNION, INTER_UNIONS,
        IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_INTER, IN_INTERS, IN_NUMSEG, IN_UNION,
        LT_REFL, MEMBER_NOT_EMPTY, NOT_IN_EMPTY, PROB_FINITE_ADDITIVE_IMAGE,
        PROB_INTER_IN_EVENTS, PRODUCT_CLAUSES, PRODUCT_EQ, PRODUCT_SING, PRODUCT_UNION,
        RANDOM_VARIABLE_LEVEL_SET, .. } := D.core2
  let { REAL_MUL_SYM, .. } := D.core4
  let { SIMPLE_IMAGE, SUBSET, SUBSET_ANTISYM, SUM_EQ, SUM_EQ_NUMSEG, SUM_LMUL,
        SUM_RMUL, UNION_EMPTY, indep_rv, pairwise, random_variable, simple_rv, .. } := D.core5
  let { FINITE_RV_SIGMA_ATOMS, RV_SIGMA_ATOM_IN_EVENTS, RV_SIGMA_UNION_OF_ATOMS,
        mutually_indep_rv, rv_sigma, rv_sigma_atom, .. } := BCharacteristicFunctions08
  let { GENERAL_CLT, MUTUALLY_INDEP_RV_IMP_INDEP_RV, SIMPLE_RV_CDF_AS_SUM,
        SIMPLE_RV_CDF_DECOMPOSE, .. } := BCharacteristicFunctions17
  -- @@SCOPE END

  let RV_SIGMA_ATOM_INDEP_POINT_MASS ← prove
    r"!p:A prob_space X n k x w.
     mutually_indep_rv p X n /\
     (!m. m <= n ==> simple_rv p (X m)) /\
     SUC k <= n /\ x IN prob_carrier p
     ==> prob p (rv_sigma_atom p X (SUC k) x INTER
                 {y | y IN prob_carrier p /\ X (SUC k) y = w}) =
         prob p (rv_sigma_atom p X (SUC k) x) *
         prob p {y | y IN prob_carrier p /\ X (SUC k) y = w}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"rv_sigma_atom p (X:num->A->real) (SUC k) x =
    INTERS (IMAGE (\m. {y:A | y IN prob_carrier p /\ X m y = X m x})
                  {m | m < SUC k})") ASSUME_TAC THENL [REWRITE_TAC [rv_sigma_atom, EXTENSION, IN_INTERS, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [STRIP_TAC THEN X_GEN_TAC (← q r"s:A->bool") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], DISCH_TAC THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) 0 y = X 0 x}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"0") THEN REWRITE_TAC [IN_ELIM_THM] THEN ARITH_TAC, SIMP_TAC [IN_ELIM_THM]], X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) m y = X m x}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"m:num") THEN ASM_REWRITE_TAC [IN_ELIM_THM], SIMP_TAC [IN_ELIM_THM]]]], ALL_TAC] THEN ABBREV_TAC (← q r"g = \m:num. if m < SUC k then (X:num->A->real) m x else w") THEN SUBGOAL_THEN (← q r"!m:num. m < SUC k ==> (g:num->real) m = (X:num->A->real) m x") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "g" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(g:num->real) (SUC k) = w") ASSUME_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC [LT_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"{m:num | m <= SUC k} = {m | m < SUC k} UNION {SUC k}") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_INSERT, NOT_IN_EMPTY, IN_ELIM_THM] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (\m. {y:A | y IN prob_carrier p /\ (X:num->A->real) m y = g m})
           {m | m <= SUC k} =
     IMAGE (\m. {y | y IN prob_carrier p /\ X m y = g m}) {m | m < SUC k} UNION
     IMAGE (\m. {y | y IN prob_carrier p /\ X m y = g m}) {SUC k:num}") ASSUME_TAC THENL [ASM_REWRITE_TAC [IMAGE_UNION], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (\m. {y:A | y IN prob_carrier p /\ (X:num->A->real) m y = g m})
           {SUC k:num} =
     {{y | y IN prob_carrier p /\ X (SUC k) y = g (SUC k)}}") ASSUME_TAC THENL [REWRITE_TAC [IMAGE_CLAUSES, UNION_EMPTY], ALL_TAC] THEN SUBGOAL_THEN (← q r"INTERS (IMAGE (\m. {y:A | y IN prob_carrier p /\
       (X:num->A->real) m y = g m}) {m | m <= SUC k}) =
     INTERS (IMAGE (\m. {y | y IN prob_carrier p /\ X m y = g m})
                   {m | m < SUC k}) INTER
     INTERS (IMAGE (\m. {y | y IN prob_carrier p /\ X m y = g m})
                   {SUC k:num})") ASSUME_TAC THENL [ASM_REWRITE_TAC [INTERS_UNION], ALL_TAC] THEN SUBGOAL_THEN (← q r"INTERS (IMAGE (\m. {y:A | y IN prob_carrier p /\
       (X:num->A->real) m y = g m}) {SUC k:num}) =
     {y | y IN prob_carrier p /\ X (SUC k) y = w}") ASSUME_TAC THENL [ASM_REWRITE_TAC [INTERS_1], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m:num. m < SUC k ==>
       {y:A | y IN prob_carrier p /\ (X:num->A->real) m y = g m} =
       {y | y IN prob_carrier p /\ X m y = X m x}") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (\m. {y:A | y IN prob_carrier p /\ (X:num->A->real) m y = g m})
           {m | m < SUC k} =
     IMAGE (\m. {y | y IN prob_carrier p /\ X m y = X m x})
           {m | m < SUC k}") ASSUME_TAC THENL [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"m:num") THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"rv_sigma_atom p (X:num->A->real) (SUC k) x INTER
     {y:A | y IN prob_carrier p /\ X (SUC k) y = w} =
     INTERS (IMAGE (\m. {y | y IN prob_carrier p /\ X m y = g m})
                   {m | m <= SUC k})") SUBST1_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"{m:num | m <= SUC k} SUBSET 0..n") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_NUMSEG] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (INTERS (IMAGE (\m. {y:A | y IN prob_carrier p /\
       (X:num->A->real) m y = g m}) {m | m <= SUC k})) =
     product {m | m <= SUC k}
       (\m. prob p {y | y IN prob_carrier p /\ X m y = g m})") SUBST1_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"{m:num | m <= SUC k}"), (← q r"g:num->real")])) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [FINITE_NUMSEG_LE], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"0") THEN ARITH_TAC, REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"{m:num | m <= SUC k} = (SUC k) INSERT {m | m < SUC k}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INSERT, IN_ELIM_THM] THEN ARITH_TAC, ALL_TAC] THEN SIMP_TAC [PRODUCT_CLAUSES, FINITE_NUMSEG_LT] THEN SUBGOAL_THEN (← q r"~(SUC k IN {m:num | m < SUC k})") ASSUME_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_SYM] THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"INTERS (IMAGE (\m. {y:A | y IN prob_carrier p /\
       (X:num->A->real) m y = X m x}) {m | m < SUC k}) =
     INTERS (IMAGE (\m. {y | y IN prob_carrier p /\ X m y = g m})
                   {m | m < SUC k})") SUBST1_TAC THENL [AP_TERM_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"{m:num | m < SUC k}"), (← q r"g:num->real")])) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [FINITE_NUMSEG_LT], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_NUMSEG] THEN ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"0") THEN ARITH_TAC, REWRITE_TAC []])

  let RV_SIGMA_ATOM_INDEP_CDF ← prove
    r"!p:A prob_space X n k x b.
     mutually_indep_rv p X n /\
     (!m. m <= n ==> simple_rv p (X m)) /\
     SUC k <= n /\ x IN prob_carrier p
     ==> prob p (rv_sigma_atom p X (SUC k) x INTER
                 {y | y IN prob_carrier p /\ X (SUC k) y <= b}) =
         prob p (rv_sigma_atom p X (SUC k) x) *
         prob p {y | y IN prob_carrier p /\ X (SUC k) y <= b}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) (SUC k))") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) (SUC k) y <= b} =
     UNIONS (IMAGE (\v. {y:A | y IN prob_carrier p /\
       (X:num->A->real) (SUC k) y = v})
       {v | v IN IMAGE (X (SUC k)) (prob_carrier p) /\ v <= b})") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_CDF_DECOMPOSE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"R = {v:real | v IN IMAGE ((X:num->A->real) (SUC k))
    (prob_carrier p) /\ v <= b}") THEN SUBGOAL_THEN (← q r"rv_sigma_atom p (X:num->A->real) (SUC k) x INTER
     {y:A | y IN prob_carrier p /\ X (SUC k) y <= b} =
     UNIONS (IMAGE (\v. rv_sigma_atom p X (SUC k) x INTER
       {y | y IN prob_carrier p /\ X (SUC k) y = v}) R)") SUBST1_TAC THENL [ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (R:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "R" THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE ((X:num->A->real) (SUC k)) (prob_carrier p)") THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [simple_rv])) THEN SIMP_TAC [(← GSYM SIMPLE_IMAGE), FINITE_IMAGE], SET_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (UNIONS (IMAGE (\v. rv_sigma_atom p (X:num->A->real) (SUC k) x INTER
       {y:A | y IN prob_carrier p /\ X (SUC k) y = v}) R)) =
     sum R (\v. prob p (rv_sigma_atom p X (SUC k) x INTER
       {y | y IN prob_carrier p /\ X (SUC k) y = v}))") SUBST1_TAC THENL [MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [MATCH_MP_TAC RV_SIGMA_ATOM_IN_EVENTS THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ASM_REWRITE_TAC []], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC k)"), (← q r"v:real")] RANDOM_VARIABLE_LEVEL_SET) THEN ANTS_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC, REWRITE_TAC []]], REPEAT STRIP_TAC THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!v:real. prob p (rv_sigma_atom p (X:num->A->real) (SUC k) x INTER
       {y:A | y IN prob_carrier p /\ X (SUC k) y = v}) =
     prob p (rv_sigma_atom p X (SUC k) x) *
     prob p {y | y IN prob_carrier p /\ X (SUC k) y = v}") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN MATCH_MP_TAC RV_SIGMA_ATOM_INDEP_POINT_MASS THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUM_LMUL] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN EXPAND_TAC "R" THEN MATCH_MP_TAC SIMPLE_RV_CDF_AS_SUM THEN ASM_REWRITE_TAC [])

  let MUTUALLY_INDEP_RV_SUM_INDEP_RV ← prove
    r"!p:A prob_space X n k.
     mutually_indep_rv p X n /\
     (!m. m <= n ==> simple_rv p (X m)) /\
     k < n
     ==> indep_rv p (\x. sum (0..k) (\i. X i x)) (X (SUC k))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [indep_rv] THEN SUBGOAL_THEN (← q r"SUC k <= n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable p (\x:A. sum (0..k)
    (\i. (X:num->A->real) i x))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable p ((X:num->A->real) (SUC k))") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ sum (0..k)
      (\i. (X:num->A->real) i x) <= a} IN rv_sigma p X (SUC k)") ASSUME_TAC THENL [REWRITE_TAC [rv_sigma, IN_ELIM_THM] THEN CONJ_TAC THENL [SET_TAC [], REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"i:num") THEN STRIP_TAC THEN REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, SIMP_TAC []]], ALL_TAC] THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\ sum (0..k)
    (\i. (X:num->A->real) i x) <= a}") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ sum (0..k) (\i. (X:num->A->real) i x) <= a
      /\ X (SUC k) x <= b} =
     A INTER {x | x IN prob_carrier p /\ X (SUC k) x <= b}") SUBST1_TAC THENL [EXPAND_TAC "A" THEN SET_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"B = {x:A | x IN prob_carrier p /\
    (X:num->A->real) (SUC k) x <= b}") THEN SUBGOAL_THEN (← q r"(A:A->bool) = UNIONS {rv_sigma_atom p (X:num->A->real) (SUC k) x |
      x | x IN A}") ASSUME_TAC THENL [MATCH_MP_TAC RV_SIGMA_UNION_OF_ATOMS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"atoms = {rv_sigma_atom p (X:num->A->real) (SUC k) z |
    z | z IN (A:A->bool)}") THEN SUBGOAL_THEN (← q r"FINITE (atoms:(A->bool)->bool)") ASSUME_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{rv_sigma_atom p (X:num->A->real) (SUC k) x |
     x | x IN prob_carrier p}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_RV_SIGMA_ATOMS THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, EXPAND_TAC "atoms" THEN EXPAND_TAC "A" THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"pairwise DISJOINT (atoms:(A->bool)->bool)") ASSUME_TAC THENL [EXPAND_TAC "atoms" THEN REWRITE_TAC [pairwise, IN_ELIM_THM, DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, rv_sigma_atom, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!z:A. z IN A ==>
    rv_sigma_atom p (X:num->A->real) (SUC k) z IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN MATCH_MP_TAC RV_SIGMA_ATOM_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "A" THEN UNDISCH_TAC (← q r"random_variable p (\x:A. sum (0..k)
     (\i. (X:num->A->real) i x))") THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"a:real"))) THEN REWRITE_TAC [], ALL_TAC] THEN CONV_TAC (LAND_CONV (RAND_CONV (LAND_CONV (ONCE_REWRITE_CONV [(← ASSUME (← q r"(A:A->bool) = UNIONS atoms"))])))) THEN REWRITE_TAC [INTER_UNIONS] THEN SUBGOAL_THEN (← q r"{s INTER (B:A->bool) | s | s IN atoms} =
     IMAGE (\s:A->bool. s INTER B) atoms") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (UNIONS (IMAGE (\s:A->bool. s INTER B) atoms)) =
     sum atoms (\s. prob p (s INTER B))") SUBST1_TAC THENL [MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"s:A->bool") THEN DISCH_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"(s:A->bool) IN atoms") THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], EXPAND_TAC "B" THEN UNDISCH_TAC (← q r"random_variable p ((X:num->A->real) (SUC k))") THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"b:real"))) THEN REWRITE_TAC []], X_GEN_TAC (← q r"s1:A->bool") THEN X_GEN_TAC (← q r"s2:A->bool") THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [pairwise])) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"s1:A->bool"), (← q r"s2:A->bool")])) THEN ASM_REWRITE_TAC [] THEN SET_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!s:A->bool. s IN atoms ==>
    prob p (s INTER B) = prob p s * prob p B") ASSUME_TAC THENL [X_GEN_TAC (← q r"s:A->bool") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(s:A->bool) IN atoms") THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"z:A") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "B" THEN MATCH_MP_TAC RV_SIGMA_ATOM_INDEP_CDF THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(z:A) IN A") THEN EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum atoms (\s:A->bool. prob p (s INTER B)) =
    sum atoms (\s. prob p s * prob p B)") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUM_RMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN ONCE_ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"UNIONS (atoms:(A->bool)->bool) = UNIONS (IMAGE (\s:A->bool. s) atoms)") SUBST1_TAC THENL [REWRITE_TAC [IMAGE_ID], ALL_TAC] THEN MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"s:A->bool") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(s:A->bool) IN atoms") THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC (← q r"pairwise DISJOINT (atoms:(A->bool)->bool)") THEN REWRITE_TAC [pairwise] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let GENERAL_CLT_MUTUAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"i <= MAX i j /\ j <= MAX i j")
    prove
      r"!p:A prob_space (X:num->A->real).
      (!n. simple_rv p (X n)) /\
      (!i. expectation p (X i) = &0) /\
      &0 < variance p (X 0) /\
      (!i. variance p (X i) = variance p (X 0)) /\
      (!n. mutually_indep_rv p X n) /\
      (!i t. char_fn_re p (X i) t = char_fn_re p (X 0) t /\
             char_fn_im p (X i) t = char_fn_im p (X 0) t)
      ==> !x. ((\n. cdf p
                  (\a. sum(0..n) (\i. X i a) /
                       (sqrt(variance p (X 0)) * sqrt(&(SUC n)))) x)
               ---> std_normal_cdf x) sequentially"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GENERAL_CLT THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) THENL [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MUTUALLY_INDEP_RV_IMP_INDEP_RV THEN EXISTS_TAC (← q r"MAX i j") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [r1], REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC MUTUALLY_INDEP_RV_SUM_INDEP_RV THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC []])

  let RV_SIGMA_ATOM_INDEP_POINT_MASS_GEN ← prove
    r"!p:A prob_space X n m j x w.
     mutually_indep_rv p X n /\
     (!k. k <= n ==> simple_rv p (X k)) /\
     1 <= m /\ m <= j /\ j <= n /\ x IN prob_carrier p
     ==> prob p (rv_sigma_atom p X m x INTER
                 {y | y IN prob_carrier p /\ X j y = w}) =
         prob p (rv_sigma_atom p X m x) *
         prob p {y | y IN prob_carrier p /\ X j y = w}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"g = \k:num. if k < m then (X:num->A->real) k x else w") THEN SUBGOAL_THEN (← q r"!k:num. k < m ==> (g:num->real) k = (X:num->A->real) k x") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "g" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"~((j:num) < m)") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(g:num->real) j = w") ASSUME_TAC THENL [EXPAND_TAC "g" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (\k. {y:A | y IN prob_carrier p /\
    (X:num->A->real) k y = g k}) {k | k < m} =
    IMAGE (\k. {y | y IN prob_carrier p /\ X k y = X k x})
    {k | k < m}") ASSUME_TAC THENL [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"k:num") THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"rv_sigma_atom p (X:num->A->real) m x INTER
     {y:A | y IN prob_carrier p /\ X j y = w} =
     INTERS (IMAGE (\k. {y | y IN prob_carrier p /\ X k y = g k})
                   ({k:num | k < m} UNION {j}))") SUBST1_TAC THENL [REWRITE_TAC [IMAGE_UNION, INTERS_UNION] THEN REWRITE_TAC [IMAGE_CLAUSES, UNION_EMPTY, INTERS_1] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [rv_sigma_atom] THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_INTERS, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [STRIP_TAC THEN CONJ_TAC THENL [X_GEN_TAC (← q r"s:A->bool") THEN STRIP_TAC THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ASM_REWRITE_TAC [IN_ELIM_THM]], STRIP_TAC THEN CONJ_TAC THENL [CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) 0 y = X 0 x}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"0") THEN REWRITE_TAC [IN_ELIM_THM] THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, SIMP_TAC [IN_ELIM_THM]], X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) k y = X k x}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [IN_ELIM_THM], SIMP_TAC [IN_ELIM_THM]]], ASM_MESON_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (INTERS (IMAGE (\k. {y:A | y IN prob_carrier p /\
       (X:num->A->real) k y = g k}) ({k:num | k < m} UNION {j}))) =
     product ({k | k < m} UNION {j})
       (\k. prob p {y | y IN prob_carrier p /\ X k y = g k})") SUBST1_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"{k:num | k < m} UNION {j}"), (← q r"g:num->real")])) THEN REWRITE_TAC [FINITE_UNION, FINITE_NUMSEG_LT, FINITE_SING] THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_UNION, IN_ELIM_THM, IN_INSERT, NOT_IN_EMPTY, IN_NUMSEG] THEN ASM_ARITH_TAC, REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN EXISTS_TAC (← q r"0") THEN REWRITE_TAC [IN_UNION, IN_ELIM_THM] THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC], REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\k:num. prob p {y:A | y IN prob_carrier p /\ (X:num->A->real) k y = g k}"), (← q r"{k:num | k < m}"), (← q r"{j:num}")] PRODUCT_UNION) THEN REWRITE_TAC [FINITE_NUMSEG_LT, FINITE_SING] THEN ANTS_TAC THENL [REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_ELIM_THM, IN_INSERT, NOT_IN_EMPTY] THEN ASM_ARITH_TAC, DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [PRODUCT_SING]] THEN ASM_REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"product {k:num | k < m}
       (\k. prob p {y:A | y IN prob_carrier p /\ (X:num->A->real) k y = g k}) =
     product {k | k < m}
       (\k. prob p {y | y IN prob_carrier p /\ X k y = X k x})") SUBST1_TAC THENL [MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"rv_sigma_atom p (X:num->A->real) m x =
    INTERS (IMAGE (\k. {y:A | y IN prob_carrier p /\ X k y = X k x})
                  {k | k < m})") SUBST1_TAC THENL [REWRITE_TAC [rv_sigma_atom, EXTENSION, IN_INTERS, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [STRIP_TAC THEN X_GEN_TAC (← q r"s:A->bool") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], DISCH_TAC THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) 0 y = X 0 x}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"0") THEN REWRITE_TAC [IN_ELIM_THM] THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, SIMP_TAC [IN_ELIM_THM]], X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) k y = X k x}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [IN_ELIM_THM], SIMP_TAC [IN_ELIM_THM]]]], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"{k:num | k < m}"), (← q r"\k:num. (X:num->A->real) k x")])) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [FINITE_NUMSEG_LT], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_NUMSEG] THEN ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"0") THEN UNDISCH_TAC (← q r"1 <= m") THEN ARITH_TAC, REWRITE_TAC []])

  let INDEP_RV_SIGMA_EVENT_POINT_MASS ← prove
    r"!p:A prob_space X n m j w.
     mutually_indep_rv p X n /\
     (!k. k <= n ==> simple_rv p (X k)) /\
     1 <= m /\ m <= j /\ j <= n /\
     A IN rv_sigma p X m
     ==> prob p (A INTER {y | y IN prob_carrier p /\ X j y = w}) =
         prob p A * prob p {y | y IN prob_carrier p /\ X j y = w}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) SUBSET prob_carrier p") ASSUME_TAC THENL [UNDISCH_TAC (← q r"A IN rv_sigma (p:A prob_space) (X:num->A->real) m") THEN REWRITE_TAC [rv_sigma, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"atoms = {rv_sigma_atom p (X:num->A->real) m z |
    z | z IN (A:A->bool)}") THEN SUBGOAL_THEN (← q r"(A:A->bool) = UNIONS atoms") ASSUME_TAC THENL [EXPAND_TAC "atoms" THEN MATCH_MP_TAC RV_SIGMA_UNION_OF_ATOMS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (atoms:(A->bool)->bool)") ASSUME_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{rv_sigma_atom p (X:num->A->real) m z |
     z | z IN prob_carrier p}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_RV_SIGMA_ATOMS THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, EXPAND_TAC "atoms" THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_MESON_TAC [SUBSET]], ALL_TAC] THEN SUBGOAL_THEN (← q r"pairwise DISJOINT (atoms:(A->bool)->bool)") ASSUME_TAC THENL [EXPAND_TAC "atoms" THEN REWRITE_TAC [pairwise, IN_ELIM_THM, DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, rv_sigma_atom, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!z:A. z IN A ==>
    rv_sigma_atom p (X:num->A->real) m z IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RV_SIGMA_ATOM_IN_EVENTS THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ASM_MESON_TAC [SUBSET]], ALL_TAC] THEN ABBREV_TAC (← q r"B = {y:A | y IN prob_carrier p /\
    (X:num->A->real) j y = w}") THEN CONV_TAC (LAND_CONV (RAND_CONV (LAND_CONV (ONCE_REWRITE_CONV [(← ASSUME (← q r"(A:A->bool) = UNIONS atoms"))])))) THEN REWRITE_TAC [INTER_UNIONS] THEN SUBGOAL_THEN (← q r"{s INTER (B:A->bool) | s | s IN atoms} =
     IMAGE (\s:A->bool. s INTER B) atoms") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"B:A->bool IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "B" THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) j"), (← q r"w:real")] RANDOM_VARIABLE_LEVEL_SET) THEN ANTS_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"j:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [], REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (UNIONS (IMAGE (\s:A->bool. s INTER B) atoms)) =
     sum atoms (\s. prob p (s INTER B))") SUBST1_TAC THENL [MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"s:A->bool") THEN DISCH_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(s:A->bool) IN atoms") THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"s1:A->bool") THEN X_GEN_TAC (← q r"s2:A->bool") THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [pairwise])) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"s1:A->bool"), (← q r"s2:A->bool")])) THEN ASM_REWRITE_TAC [] THEN SET_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!s:A->bool. s IN atoms ==>
    prob p (s INTER B) = prob p s * prob p B") ASSUME_TAC THENL [X_GEN_TAC (← q r"s:A->bool") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(s:A->bool) IN atoms") THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"z:A") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "B" THEN MATCH_MP_TAC RV_SIGMA_ATOM_INDEP_POINT_MASS_GEN THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum atoms (\s:A->bool. prob p (s INTER B)) =
    sum atoms (\s. prob p s * prob p B)") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUM_RMUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN ONCE_ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"UNIONS (atoms:(A->bool)->bool) = UNIONS (IMAGE (\s:A->bool. s) atoms)") SUBST1_TAC THENL [REWRITE_TAC [IMAGE_ID], ALL_TAC] THEN MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"s:A->bool") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(s:A->bool) IN atoms") THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN STRIP_TAC THEN UNDISCH_TAC (← q r"pairwise DISJOINT (atoms:(A->bool)->bool)") THEN REWRITE_TAC [pairwise] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { RV_SIGMA_ATOM_INDEP_POINT_MASS, RV_SIGMA_ATOM_INDEP_CDF,
           MUTUALLY_INDEP_RV_SUM_INDEP_RV, GENERAL_CLT_MUTUAL,
           RV_SIGMA_ATOM_INDEP_POINT_MASS_GEN, INDEP_RV_SIGMA_EVENT_POINT_MASS }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 12799 to 13512           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions19 where
  -- @@FIELDS
  INDEP_RV_SIGMA_EVENT_CDF : thm
  INDEP_RV_RV_SIGMA_SIMPLE : thm
  KOLMOGOROV_CROSS_TERM_VANISH : thm
  KOLMOGOROV_MAXIMAL_INEQ_INDEP : thm
  STRICTLY_INCREASING_COMPOSE : thm
  DIAGONAL_BOUNDED_CONVERGENCE : thm
  dist_fn_seq : thm
  HELLY_RATIONAL_CONVERGENCE : thm
  helly_limit : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions19 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions08 : CharacteristicFunctions08) (BCharacteristicFunctions14 : CharacteristicFunctions14) (BCharacteristicFunctions17 : CharacteristicFunctions17) (BCharacteristicFunctions18 : CharacteristicFunctions18) :
    ExceptT String IO CharacteristicFunctions19 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, REAL_ARITH,
        REAL_ARITH_TAC, SET_TAC, new_definition, .. } := D
  let { BETA_THM, COVARIANCE_INDEP_SIMPLE, DISJOINT, ETA_AX, EVENTUALLY_SEQUENTIALLY,
        EXPECTATION_SIMPLE_AGREE, EXTENSION, FINITE_IMAGE, FINITE_NUMSEG,
        FINITE_SUBSET, FIRST_CROSSING_EVENTS_MEASURABLE, FUN_EQ_THM, .. } := D.core1
  let { IMP_CONJ, IN, INTEGRABLE_SIMPLE, IN_ELIM_THM, IN_IMAGE, IN_INTER, IN_NUMSEG,
        IN_UNIV, KOLMOGOROV_MAXIMAL_INEQ, LE_REFL, LTE_TRANS, LT_IMP_LE, NOT_IN_EMPTY,
        PROB_FINITE_ADDITIVE_IMAGE, PROB_INTER_IN_EVENTS, RANDOM_VARIABLE_LEVEL_SET,
        RATIONAL_ENUMERATION, REALLIM_LBOUND, .. } := D.core2
  let { REALLIM_LE, REALLIM_SEQUENTIALLY, REALLIM_UBOUND, REALLIM_UNIQUE, .. } := D.core3
  let { SELECT_AX, SELECT_UNIQUE, SIMPLE_EXPECTATION_PRODUCT_INDEP, .. } := D.core4
  let { SIMPLE_EXPECTATION_SUM_FINITE, SIMPLE_IMAGE, SIMPLE_RV_INDICATOR,
        SIMPLE_RV_MUL, SIMPLE_RV_SQUARE, SIMPLE_RV_SUM, SIMPLE_RV_SUM_FINITE,
        SUBSET_NUMSEG, SUBSET_TRANS, SUM_EQ_0_NUMSEG, SUM_EQ_NUMSEG, SUM_LMUL,
        TRIVIAL_LIMIT_SEQUENTIALLY, indep_rv, indicator_fn, num_RECURSION, o_THM,
        simple_rv, .. } := D.core5
  let { RV_SIGMA_IN_EVENTS, mutually_indep_rv, rv_sigma, .. } := BCharacteristicFunctions08
  let { BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ, REALLIM_SUBSEQUENCE,
        STRICTLY_INCREASING_GE, .. } := BCharacteristicFunctions14
  let { MUTUALLY_INDEP_RV_IMP_INDEP_RV, SIMPLE_RV_CDF_AS_SUM, SIMPLE_RV_CDF_DECOMPOSE, .. } := BCharacteristicFunctions17
  let { INDEP_RV_SIGMA_EVENT_POINT_MASS, .. } := BCharacteristicFunctions18
  -- @@SCOPE END

  let INDEP_RV_SIGMA_EVENT_CDF ← prove
    r"!p:A prob_space X n m j b.
    mutually_indep_rv p X n /\
    (!k. k <= n ==> simple_rv p (X k)) /\
    1 <= m /\ m <= j /\ j <= n /\
    A IN rv_sigma p X m
    ==> prob p (A INTER {y | y IN prob_carrier p /\ X j y <= b}) =
        prob p A * prob p {y | y IN prob_carrier p /\ X j y <= b}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_rv p ((X:num->A->real) j)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ (X:num->A->real) j y <= b} =
     UNIONS (IMAGE (\v. {y | y IN prob_carrier p /\ X j y = v})
       {v | v IN IMAGE (X j) (prob_carrier p) /\ v <= b})") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_CDF_DECOMPOSE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"R = {v:real | v IN IMAGE ((X:num->A->real) j)
    (prob_carrier p) /\ v <= b}") THEN SUBGOAL_THEN (← q r"FINITE (R:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "R" THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE ((X:num->A->real) j) (prob_carrier p)") THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [simple_rv])) THEN SIMP_TAC [(← GSYM SIMPLE_IMAGE), FINITE_IMAGE], SET_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"A INTER {y:A | y IN prob_carrier p /\ (X:num->A->real) j y <= b} =
     UNIONS (IMAGE (\v. A INTER {y | y IN prob_carrier p /\ X j y = v}) R)") SUBST1_TAC THENL [ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC RV_SIGMA_IN_EVENTS THEN EXISTS_TAC (← q r"(X:num->A->real)") THEN EXISTS_TAC (← q r"m:num") THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable p ((X:num->A->real) j)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (UNIONS (IMAGE (\v. (A:A->bool) INTER
       {y:A | y IN prob_carrier p /\ (X:num->A->real) j y = v}) R)) =
     sum R (\v. prob p (A INTER {y | y IN prob_carrier p /\ X j y = v}))") SUBST1_TAC THENL [MATCH_MP_TAC PROB_FINITE_ADDITIVE_IMAGE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"v:real") THEN DISCH_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) j"), (← q r"v:real")] RANDOM_VARIABLE_LEVEL_SET) THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!v:real. prob p ((A:A->bool) INTER
       {y:A | y IN prob_carrier p /\ (X:num->A->real) j y = v}) =
     prob p A * prob p {y | y IN prob_carrier p /\ X j y = v}") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN MATCH_MP_TAC INDEP_RV_SIGMA_EVENT_POINT_MASS THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"m:num") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUM_LMUL] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN EXPAND_TAC "R" THEN MATCH_MP_TAC SIMPLE_RV_CDF_AS_SUM THEN ASM_REWRITE_TAC [])

  let INDEP_RV_RV_SIGMA_SIMPLE ← prove
    r"!p:A prob_space X n m j f.
    mutually_indep_rv p X n /\
    (!k. k <= n ==> simple_rv p (X k)) /\
    simple_rv p f /\
    (!x y. x IN prob_carrier p /\ y IN prob_carrier p /\
      (!k. k < m ==> X k x = X k y) ==> f x = f y) /\
    1 <= m /\ m <= j /\ j <= n
    ==> indep_rv p f (X j)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [indep_rv] THEN SUBGOAL_THEN (← q r"random_variable p (f:A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable p ((X:num->A->real) j)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (f:A->real) x <= a} IN
    rv_sigma p X m") ASSUME_TAC THENL [REWRITE_TAC [rv_sigma, IN_ELIM_THM] THEN CONJ_TAC THENL [SET_TAC [], REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(f:A->real) x = f y") (fun th => REWRITE_TAC [th]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (f:A->real) x <= a /\
       (X:num->A->real) j x <= b} =
     {x | x IN prob_carrier p /\ f x <= a} INTER
     {x | x IN prob_carrier p /\ X j x <= b}") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC INDEP_RV_SIGMA_EVENT_CDF THEN MAP_EVERY EXISTS_TAC [(← q r"n:num"), (← q r"m:num")] THEN ASM_REWRITE_TAC [])

  let KOLMOGOROV_CROSS_TERM_VANISH ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"1 <= SUC k")
    prove
      r"!p:A prob_space X n k t.
      mutually_indep_rv p X n /\
      (!i. i <= n ==> simple_rv p (X i)) /\
      (!i. i <= n ==> expectation p (X i) = &0) /\
      k < n /\ &0 < t
      ==> expectation p (\x. sum(0..k) (\i. X i x) *
            sum(SUC k..n) (\i. X i x) *
            indicator_fn {y:A | y IN prob_carrier p /\
              (!j. j < k ==> abs(sum(0..j) (\i. X i y)) < t) /\
              abs(sum(0..k) (\i. X i y)) >= t} x) = &0"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"S = {y:A | y IN prob_carrier p /\
      (!j. j < k ==> abs(sum(0..j) (\i. (X:num->A->real) i y)) < t) /\
      abs(sum(0..k) (\i. X i y)) >= t}") THEN SUBGOAL_THEN (← q r"SUC k <= n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(S:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "S" THEN MATCH_MP_TAC FIRST_CROSSING_EVENTS_MEASURABLE THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_ARITH_TAC], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sum(0..k) (\i. (X:num->A->real) i x)"), (← q r"indicator_fn (S:A->bool)")] SIMPLE_RV_MUL) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUM THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ABBREV_TAC (← q r"Y = \x:A. sum(0..k) (\i. (X:num->A->real) i x) *
      indicator_fn S x") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(0..k) (\i. (X:num->A->real) i x) *
         sum(SUC k..n) (\i. X i x) * indicator_fn S x) =
       (\x. Y x * sum(SUC k..n) (\i. X i x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:A") THEN EXPAND_TAC "Y" THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. (Y:A->real) x * sum(SUC k..n) (\i. (X:num->A->real) i x)) =
       (\x. sum(SUC k..n) (\i. Y x * X i x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [(← GSYM SUM_LMUL)], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x y':A. x IN prob_carrier p /\ y' IN prob_carrier p /\
        (!i. i < SUC k ==> (X:num->A->real) i x = X i y')
        ==> (Y:A->real) x = Y y'") ASSUME_TAC THENL [EXPAND_TAC "Y" THEN REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!jj. jj <= k ==> sum(0..jj) (\i. (X:num->A->real) i x) =
       sum(0..jj) (\i. X i y')") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"i:num") THEN STRIP_TAC THEN REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN S <=> y' IN S") ASSUME_TAC THENL [EXPAND_TAC "S" THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(!j'. j' < k ==>
        abs(sum(0..j') (\i. (X:num->A->real) i x)) < t) <=>
        (!j'. j' < k ==>
        abs(sum(0..j') (\i. X i y')) < t)") SUBST1_TAC THENL [EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC (← q r"j':num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"j':num"))) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"sum(0..j') (\i. (X:num->A->real) i x) =
         sum(0..j') (\i. X i y')") (fun th => REWRITE_TAC [th]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ASM_SIMP_TAC [LE_REFL]], ALL_TAC] THEN ASM_SIMP_TAC [LE_REFL] THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. i IN (SUC k..n) ==>
      simple_rv p (\x:A. (Y:A->real) x * (X:num->A->real) i x)") ASSUME_TAC THENL [X_GEN_TAC (← q r"i:num") THEN REWRITE_TAC [IN_NUMSEG] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"(X:num->A->real) i")] SIMPLE_RV_MUL) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. sum(SUC k..n)
      (\i. (Y:A->real) x * (X:num->A->real) i x))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUM_FINITE THEN ASM_REWRITE_TAC [FINITE_NUMSEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. sum(SUC k..n)
        (\i. (Y:A->real) x * (X:num->A->real) i x)) =
       simple_expectation p (\x. sum(SUC k..n) (\i. Y x * X i x))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x:A. sum(SUC k..n)
        (\i. (Y:A->real) x * (X:num->A->real) i x)) =
       sum(SUC k..n) (\i. simple_expectation p (\x. Y x * X i x))") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\i:num. \x:A. (Y:A->real) x * (X:num->A->real) i x"), (← q r"SUC k..n")] SIMPLE_EXPECTATION_SUM_FINITE) THEN REWRITE_TAC [FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC (← q r"j:num") THEN STRIP_TAC THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"indep_rv p (Y:A->real) ((X:num->A->real) j)") ASSUME_TAC THENL [MATCH_MP_TAC INDEP_RV_RV_SIGMA_SIMPLE THEN MAP_EVERY EXISTS_TAC [(← q r"n:num"), (← q r"SUC k")] THEN ASM_REWRITE_TAC [r1], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x:A. (Y:A->real) x *
      (X:num->A->real) j x) =
      simple_expectation p Y * simple_expectation p (X j)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_PRODUCT_INDEP THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p ((X:num->A->real) j) = &0") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation p ((X:num->A->real) j) =
      expectation p (X j)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], REAL_ARITH_TAC])

  let KOLMOGOROV_MAXIMAL_INEQ_INDEP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"i <= MAX i j /\ j <= MAX i j")
    prove
      r"!p:A prob_space X n t.
      mutually_indep_rv p X n /\
      (!i. i <= n ==> simple_rv p (X i)) /\
      (!i. i <= n ==> expectation p (X i) = &0) /\
      &0 < t
      ==> prob p {x | x IN prob_carrier p /\
            ?k. k <= n /\ abs(sum(0..k) (\i. X i x)) >= t}
          <= sum(0..n) (\i. variance p (X i)) / t pow 2"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC KOLMOGOROV_MAXIMAL_INEQ THEN REPEAT CONJ_TAC THEN TRY (FIRST_ASSUM MATCH_ACCEPT_TAC) THENL [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN MATCH_MP_TAC SIMPLE_RV_SQUARE THEN REWRITE_TAC [ETA_AX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC COVARIANCE_INDEP_SIMPLE THEN ASM_SIMP_TAC [] THEN MATCH_MP_TAC MUTUALLY_INDEP_RV_IMP_INDEP_RV THEN EXISTS_TAC (← q r"MAX i j") THEN ASM_SIMP_TAC [] THEN REWRITE_TAC [r1] THEN SUBGOAL_THEN (← q r"mutually_indep_rv (p:A prob_space) X (MAX i j)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [mutually_indep_rv])) THEN REWRITE_TAC [mutually_indep_rv] THEN STRIP_TAC THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MATCH_MP_TAC o (MATCH_MP (← REWRITE_RULE [IMP_CONJ] SUBSET_TRANS))) THEN REWRITE_TAC [SUBSET_NUMSEG] THEN ASM_ARITH_TAC], ASM_REWRITE_TAC []], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC KOLMOGOROV_CROSS_TERM_VANISH THEN ASM_REWRITE_TAC []])

  let STRICTLY_INCREASING_COMPOSE ← prove
    r"!(r:num->num) (s:num->num).
     (!m n. m < n ==> r m < r n) /\ (!m n. m < n ==> s m < s n)
     ==> !m n. m < n ==> r(s m) < r(s n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

  let DIAGONAL_BOUNDED_CONVERGENCE ← prove
    r"!f:num->num->real B.
     (!i n. abs(f i n) <= B)
     ==> ?r:num->num. (!m n. m < n ==> r m < r n) /\
         (!i. ?l. ((\k. f i (r k)) ---> l) sequentially)"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"(f:num->num->real) 0"), (← q r"B:real")] BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"l0:real") (X_CHOOSE_THEN (← q r"r0:num->num") STRIP_ASSUME_TAC)) THEN SUBGOAL_THEN (← q r"!g:num->num i:num. (!m n. m < n ==> g m < g n) /\
       (!j n. abs((f:num->num->real) j (g n)) <= B)
     ==> ?h:num->num. (!m n. m < n ==> h m < h n) /\
           (?l. ((\k. f i (g(h k))) ---> l) sequentially) /\
           (!j n. abs(f j (g(h n))) <= B)") (LABEL_TAC "REFINE") THENL [REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"\n:num. (f:num->num->real) i ((g:num->num) n)"), (← q r"B:real")] BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"l:real") (X_CHOOSE_THEN (← q r"s:num->num") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"s:num->num") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"l:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"SEL = \(prev:num->num) (j:num).
       @s:num->num. (!m n. m < n ==> s m < s n) /\
         (?l. ((\k. (f:num->num->real) (SUC j) (prev(s k))) ---> l) sequentially) /\
         (!i n. abs(f i (prev(s n))) <= B)") THEN MP_TAC (← ISPECL [(← q r"r0:num->num"), (← q r"\(prev:num->num) (j:num). prev o (SEL:(num->num)->num->(num->num)) prev j")] num_RECURSION) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"R:num->(num->num)") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"!j:num. (!m n. m < n ==> (R:num->(num->num)) j m < R j n) /\
             (!i n. abs((f:num->num->real) i (R j n)) <= B) /\
             (!m n. m < n ==>
                (SEL:(num->num)->num->(num->num)) (R j) j m <
                SEL (R j) j n) /\
             (?l. ((\k. (f:num->num->real) (SUC j) (R j (SEL (R j) j k))) ---> l)
                  sequentially) /\
             (!i n. abs((f:num->num->real) i (R j (SEL (R j) j n))) <= B)") (LABEL_TAC "R_PROPS") THENL [INDUCT_TAC THENL [ASM_REWRITE_TAC [] THEN USE_THEN "REFINE" (MP_TAC o (SPECL [(← q r"r0:num->num"), (← q r"SUC 0")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"h0:num->num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(!m n. m < n ==>
         (SEL:(num->num)->num->(num->num)) r0 0 m < SEL r0 0 n) /\
       (?l. ((\k. (f:num->num->real) (SUC 0) ((r0:num->num)(SEL r0 0 k))) ---> l)
            sequentially) /\
       (!i n. abs(f i (r0(SEL r0 0 n))) <= B)") STRIP_ASSUME_TAC THENL [EXPAND_TAC "SEL" THEN BETA_TAC THEN MP_TAC (← ISPEC (← q r"\s:num->num. (!m n. m < n ==> s m < s n) /\
         (?l. ((\k. (f:num->num->real) (SUC 0) ((r0:num->num)(s k))) ---> l)
              sequentially) /\
         (!i n. abs(f i (r0(s n))) <= B)") SELECT_AX) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"h0:num->num"))) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], EXISTS_TAC (← q r"l:real") THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ASM_MESON_TAC []], ALL_TAC] THEN FIRST_X_ASSUM (CONJUNCTS_THEN2 (LABEL_TAC "Rj_incr") (CONJUNCTS_THEN2 (LABEL_TAC "Rj_bnd") (CONJUNCTS_THEN2 (LABEL_TAC "Sj_incr") (CONJUNCTS_THEN2 (LABEL_TAC "Sj_conv") (LABEL_TAC "Sj_bnd"))))) THEN SUBGOAL_THEN (← q r"!k. (R:num->(num->num)) (SUC j) k =
     R j ((SEL:(num->num)->num->(num->num)) (R j) j k)") ASSUME_TAC THENL [GEN_TAC THEN ASM_REWRITE_TAC [o_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m n. m < n ==> (R:num->(num->num)) (SUC j) m < R (SUC j) n") (LABEL_TAC "RSj_incr") THENL [REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN USE_THEN "Rj_incr" MATCH_MP_TAC THEN USE_THEN "Sj_incr" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i n. abs((f:num->num->real) i ((R:num->(num->num)) (SUC j) n)) <= B") (LABEL_TAC "RSj_bnd") THENL [REPEAT GEN_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN REMOVE_THEN "REFINE" (MP_TAC o (SPECL [(← q r"(R:num->(num->num)) (SUC j)"), (← q r"SUC(SUC j)")])) THEN ANTS_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"hj:num->num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(!m n. m < n ==>
       (SEL:(num->num)->num->(num->num)) ((R:num->(num->num)) (SUC j)) (SUC j) m <
       SEL (R (SUC j)) (SUC j) n) /\
      (?l. ((\k. (f:num->num->real) (SUC(SUC j))
        ((R:num->(num->num)) (SUC j) (SEL (R (SUC j)) (SUC j) k))) ---> l)
        sequentially) /\
      (!i n. abs(f i (R (SUC j) (SEL (R (SUC j)) (SUC j) n))) <= B)") STRIP_ASSUME_TAC THENL [EXPAND_TAC "SEL" THEN BETA_TAC THEN MP_TAC (← ISPEC (← q r"\s:num->num. (!m n. m < n ==> s m < s n) /\
        (?l. ((\k. (f:num->num->real) (SUC(SUC j))
          ((R:num->(num->num)) (SUC j) (s k))) ---> l) sequentially) /\
        (!i n. abs(f i (R (SUC j) (s n))) <= B)") SELECT_AX) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"hj:num->num"))) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], EXISTS_TAC (← q r"l:real") THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!j k:num. (R:num->(num->num)) (SUC j) k =
    R j ((SEL:(num->num)->num->(num->num)) (R j) j k)") (LABEL_TAC "R_STEP") THENL [REPEAT GEN_TAC THEN ASM_REWRITE_TAC [o_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"!j:num. !m n. m < n ==>
    (SEL:(num->num)->num->(num->num)) ((R:num->(num->num)) j) j m <
    SEL (R j) j n") (LABEL_TAC "SEL_INCR") THENL [GEN_TAC THEN USE_THEN "R_PROPS" (fun th => tactic_of do pure (ACCEPT_TAC (← CONJUNCT1 (← CONJUNCT2 (← CONJUNCT2 (← SPEC (← q r"j:num") th)))))), ALL_TAC] THEN SUBGOAL_THEN (← q r"!j k:num. k <= (SEL:(num->num)->num->(num->num))
    ((R:num->(num->num)) j) j k") (LABEL_TAC "SEL_GE") THENL [GEN_TAC THEN MATCH_MP_TAC STRICTLY_INCREASING_GE THEN USE_THEN "SEL_INCR" (ACCEPT_TAC o (SPEC (← q r"j:num"))), ALL_TAC] THEN FIRST_X_ASSUM ((fun (_ : thm) => ALL_TAC) o (checkM (fun th => (do if ← (do let z11 ← (do let z12 ← (pure th); pure (concl z12)); pure (is_eq z11)) then (do let (_, r) ← (do let z13 ← (do let z14 ← (pure th); pure (concl z14)); liftExcept (dest_eq z13)); (do let z16 ← (q r"SEL:(num->num)->num->(num->num)"); let z15 ← (pure r); pure (z15 == z16))) else pure false)))) THEN FIRST_X_ASSUM ((fun (_ : thm) => ALL_TAC) o (checkM (fun th => (do let c ← (do let z7 ← (pure th); pure (concl z7)); (do if ← (do let z8 ← (pure c); pure (is_forall z8)) then (do let (_, body) ← (do let z9 ← (pure c); liftExcept (dest_forall z9)); (do let z10 ← (pure body); pure (is_eq z10))) else pure false))))) THEN SUBGOAL_THEN (← q r"!j:num. ?l. ((\k. (f:num->num->real) j ((R:num->(num->num)) j k)) ---> l)
                 sequentially") (LABEL_TAC "FJ_CONV") THENL [INDUCT_TAC THENL [ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"l0:real") THEN FIRST_ASSUM ACCEPT_TAC, USE_THEN "R_STEP" (fun th => REWRITE_TAC [th]) THEN USE_THEN "R_PROPS" (fun th => tactic_of do pure (ACCEPT_TAC (← CONJUNCT1 (← CONJUNCT2 (← CONJUNCT2 (← CONJUNCT2 (← SPEC (← q r"j:num") th)))))))], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i j:num. i <= j ==> ?l. ((\k. (f:num->num->real) i ((R:num->(num->num)) j k))
                                ---> l) sequentially") (LABEL_TAC "FI_CONV_RJ") THENL [GEN_TAC THEN INDUCT_TAC THENL [DISCH_TAC THEN SUBGOAL_THEN (← q r"i = 0") SUBST_ALL_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN USE_THEN "FJ_CONV" (ACCEPT_TAC o (SPEC (← q r"0"))), DISCH_TAC THEN ASM_CASES_TAC (← q r"i = SUC j") THENL [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "FJ_CONV" (ACCEPT_TAC o (SPEC (← q r"SUC j"))), ALL_TAC] THEN SUBGOAL_THEN (← q r"i:num <= j") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z4 => (do let z5 ← (do let z6 ← (pure z4); pure (concl z6)); pure (is_imp z5))))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"l:real") ASSUME_TAC) THEN EXISTS_TAC (← q r"l:real") THEN USE_THEN "R_STEP" (fun th => REWRITE_TAC [th]) THEN MP_TAC (← ISPECL [(← q r"\n:num. (f:num->num->real) i ((R:num->(num->num)) j n)"), (← q r"l:real"), (← q r"(SEL:(num->num)->num->(num->num)) ((R:num->(num->num)) j) j")] REALLIM_SUBSEQUENCE) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, USE_THEN "SEL_INCR" (ACCEPT_TAC o (SPEC (← q r"j:num")))]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i j:num. i <= j ==>
       ?t:num->num. (!m n. m < n ==> t m < t n) /\
                    (!k. (R:num->(num->num)) j k = R i (t k))") (LABEL_TAC "R_COMPOSE") THENL [GEN_TAC THEN INDUCT_TAC THENL [DISCH_TAC THEN SUBGOAL_THEN (← q r"i = 0") SUBST_ALL_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN EXISTS_TAC (← q r"\k:num. k") THEN REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"i = SUC j") THENL [ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"\k:num. k") THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"i:num <= j") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_imp z2))))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"t0:num->num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"\k:num. (t0:num->num)
     ((SEL:(num->num)->num->(num->num)) ((R:num->(num->num)) j) j k)") THEN BETA_TAC THEN CONJ_TAC THENL [REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "SEL_INCR" (MP_TAC o (SPEC (← q r"j:num"))) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], GEN_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN EXISTS_TAC (← q r"\k:num. (R:num->(num->num)) k k") THEN BETA_TAC THEN CONJ_TAC THENL [REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(R:num->(num->num)) m m < R (SUC m) n") ASSUME_TAC THENL [USE_THEN "R_STEP" (fun th => REWRITE_TAC [th]) THEN USE_THEN "R_PROPS" (MP_TAC o (SPEC (← q r"m:num"))) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC (← q r"n:num") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], USE_THEN "SEL_GE" (ACCEPT_TAC o (SPECL [(← q r"m:num"), (← q r"n:num")]))], ALL_TAC] THEN ASM_CASES_TAC (← q r"n:num = SUC m") THENL [ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC (← q r"(R:num->(num->num)) (SUC m) n") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC m <= n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN USE_THEN "R_COMPOSE" (MP_TAC o (SPECL [(← q r"SUC m"), (← q r"n:num")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"t:num->num") STRIP_ASSUME_TAC) THEN ONCE_REWRITE_TAC [(← ASSUME (← q r"!k. (R:num->(num->num)) n k = R (SUC m) ((t:num->num) k)"))] THEN USE_THEN "R_STEP" (fun th => REWRITE_TAC [th]) THEN SUBGOAL_THEN (← q r"n:num <= (t:num->num) n") ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"t:num->num") STRICTLY_INCREASING_GE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"n:num"))), ALL_TAC] THEN ASM_CASES_TAC (← q r"(t:num->num) n = n") THENL [ASM_REWRITE_TAC [LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"n < (t:num->num) n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC LT_IMP_LE THEN USE_THEN "R_PROPS" (MP_TAC o (SPEC (← q r"m:num"))) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "SEL_INCR" (MP_TAC o (SPEC (← q r"m:num"))) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"i:num") THEN USE_THEN "FJ_CONV" (MP_TAC o (SPEC (← q r"i:num"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"L:real") (LABEL_TAC "fi_conv")) THEN EXISTS_TAC (← q r"L:real") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN USE_THEN "fi_conv" (MP_TAC o (REWRITE_RULE [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"MAX i N") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"i:num <= n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN USE_THEN "R_COMPOSE" (MP_TAC o (SPECL [(← q r"i:num"), (← q r"n:num")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"t:num->num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(R:num->(num->num)) n n = R i ((t:num->num) n)") SUBST1_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MP_TAC (← ISPEC (← q r"t:num->num") STRICTLY_INCREASING_GE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_ARITH_TAC])

  let dist_fn_seq ← new_definition
    r"dist_fn_seq (f:num->real->real) <=>
     (!n x y. x <= y ==> f n x <= f n y) /\
     (!n x. &0 <= f n x /\ f n x <= &1)"

  let HELLY_RATIONAL_CONVERGENCE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &1 ==> abs x <= &1")
    prove
      r"!f:num->real->real. dist_fn_seq f
       ==> ?r G. (!m n. m < n ==> r m < r n) /\
           (!q. rational q ==> ((\k. f (r k) q) ---> G q) sequentially) /\
           (!q. rational q ==> &0 <= G q /\ G q <= &1) /\
           (!q1 q2. rational q1 /\ rational q2 /\ q1 <= q2
                    ==> G q1 <= G q2)"
      (GEN_TAC THEN REWRITE_TAC [dist_fn_seq] THEN STRIP_TAC THEN MP_TAC RATIONAL_ENUMERATION THEN DISCH_THEN (X_CHOOSE_TAC (← q r"g:num->real")) THEN MP_TAC (← SPECL [(← q r"\i n. (f:num->real->real) n ((g:num->real) i)"), (← q r"&1")] DIAGONAL_BOUNDED_CONVERGENCE) THEN ANTS_TAC THENL [REPEAT GEN_TAC THEN BETA_TAC THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:num->num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"r:num->num") THEN EXISTS_TAC (← q r"\q. if rational q
                    then @l. ((\k. (f:num->real->real) ((r:num->num) k) q) ---> l) sequentially
                    else &0") THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"!q:real. rational q
           ==> ((\k. (f:num->real->real) ((r:num->num) k) q) --->
                (@l. ((\k. f (r k) q) ---> l) sequentially)) sequentially") ASSUME_TAC THENL [X_GEN_TAC (← q r"q:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"q IN IMAGE (g:num->real) (:num)") MP_TAC THENL [ASM_MESON_TAC [IN], ALL_TAC] THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"i:num") SUBST1_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:num"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"l:real")) THEN SUBGOAL_THEN (← q r"(@l. ((\k. (f:num->real->real) ((r:num->num) k)
                 ((g:num->real) i)) ---> l) sequentially) = l") SUBST1_TAC THENL [MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC (← q r"l':real") THEN EQ_TAC THENL [REWRITE_TAC [BETA_THM] THEN DISCH_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN EXISTS_TAC (← q r"\k. (f:num->real->real) ((r:num->num) k) ((g:num->real) i)") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY], REWRITE_TAC [BETA_THM] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC []], FIRST_ASSUM ACCEPT_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!q:real. IMAGE (g:num->real) (:num) q <=> rational q") (fun th => REWRITE_TAC [th]) THENL [ASM_MESON_TAC [IN], ALL_TAC] THEN SIMP_TAC [] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], X_GEN_TAC (← q r"q:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"q:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_LBOUND) THEN EXISTS_TAC (← q r"\k. (f:num->real->real) ((r:num->num) k) q") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [], MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UBOUND) THEN EXISTS_TAC (← q r"\k. (f:num->real->real) ((r:num->num) k) q") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC []], REPEAT STRIP_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_LE) THEN EXISTS_TAC (← q r"\k. (f:num->real->real) ((r:num->num) k) q1") THEN EXISTS_TAC (← q r"\k. (f:num->real->real) ((r:num->num) k) q2") THEN ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC []])

  let helly_limit ← new_definition
    r"helly_limit (G:real->real) x = inf {G q | rational q /\ x < q}"

  -- @@RETURN BEGIN
  return { INDEP_RV_SIGMA_EVENT_CDF, INDEP_RV_RV_SIGMA_SIMPLE,
           KOLMOGOROV_CROSS_TERM_VANISH, KOLMOGOROV_MAXIMAL_INEQ_INDEP,
           STRICTLY_INCREASING_COMPOSE, DIAGONAL_BOUNDED_CONVERGENCE, dist_fn_seq,
           HELLY_RATIONAL_CONVERGENCE, helly_limit }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 13516 to 14006           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions20 where
  -- @@FIELDS
  HELLY_LIMIT_SET_PROPS : thm
  HELLY_LIMIT_BOUNDS : thm
  HELLY_LIMIT_MONO : thm
  HELLY_LIMIT_APPROACH : thm
  HELLY_LIMIT_LE_RATIONAL : thm
  HELLY_SELECTION_THEOREM : thm
  tight_sequence : thm
  TIGHT_HELLY_LIMIT_PROPER : thm
  CDF_BOUNDS_FROM_TIGHTNESS : thm
  ABS_GE_IN_EVENTS : thm
  PROHOROV_FORWARD_SIMPLE : thm
  SUM_TELESCOPE_ALT : thm
  MONOTONE_SMALL_OSC_SUBINTERVAL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions20 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions14 : CharacteristicFunctions14) (BCharacteristicFunctions19 : CharacteristicFunctions19) :
    ExceptT String IO CharacteristicFunctions20 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD,
        SET_TAC, new_definition, .. } := D
  let { ADD_SUB, ARITH, DIST_FN_IN_EVENTS, DIST_FN_LE_1, DIST_FN_MONO, DIST_FN_NONNEG,
        ETA_AX, EVENTUALLY_SEQUENTIALLY, FINITE_NUMSEG, .. } := D.core1
  let { INF_APPROACH, IN_DIFF, IN_ELIM_THM, IN_NUMSEG, LE_REFL, MEMBER_NOT_EMPTY,
        NOT_FORALL_THM, NOT_IMP, NOT_LT, NUMSEG_EMPTY, PROB_COMPL,
        PROB_COMPL_IN_EVENTS, PROB_MONO, PROB_UNION_IN_EVENTS, RATIONAL_BETWEEN,
        REALLIM_LBOUND, .. } := D.core2
  let { REALLIM_SEQUENTIALLY, REALLIM_UBOUND, REAL_ADD_RID, REAL_INF_BOUNDS,
        REAL_INF_LE, .. } := D.core3
  let { REAL_LET_TRANS, REAL_LE_DIV, REAL_LE_INF, REAL_LE_INF_SUBSET, REAL_LE_MUL,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_DIV,
        REAL_LT_IMP_LE, REAL_LT_INV2, REAL_LT_MUL, REAL_MUL_LZERO, REAL_MUL_RINV,
        REAL_NOT_LT, REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_SUB,
        REAL_POS, RV_PREIMAGE_GE, .. } := D.core4
  let { SUBSET, SUC_SUB1, SUM_CLAUSES_RIGHT, SUM_CONST_NUMSEG, SUM_LT_ALL,
        SUM_SING_NUMSEG, TRIVIAL_LIMIT_SEQUENTIALLY, distribution_fn,
        real_continuous_atreal, simple_rv, .. } := D.core5
  let { SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS, .. } := BCharacteristicFunctions14
  let { HELLY_RATIONAL_CONVERGENCE, dist_fn_seq, helly_limit, .. } := BCharacteristicFunctions19
  -- @@SCOPE END

  let HELLY_LIMIT_SET_PROPS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x < x + &1")
    prove
      r"!G x. (!q. rational q ==> &0 <= G q)
           ==> ~({G q | rational q /\ x < q} = {}) /\
               (?b. !y. y IN {G q | rational q /\ x < q} ==> b <= y)"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"x + &1")] RATIONAL_BETWEEN) THEN REWRITE_TAC [r1] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q:real") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(G:real->real) q") THEN REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"q:real") THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, EXISTS_TAC (← q r"&0") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC []])

  let HELLY_LIMIT_BOUNDS ← prove
    r"!G x. (!q. rational q ==> &0 <= G q /\ G q <= &1)
         ==> &0 <= helly_limit G x /\ helly_limit G x <= &1"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [helly_limit] THEN SUBGOAL_THEN (← q r"!q:real. rational q ==> &0 <= (G:real->real) q") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"G:real->real"), (← q r"x:real")] HELLY_LIMIT_SET_PROPS) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_INF_BOUNDS THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [])

  let HELLY_LIMIT_MONO ← prove
    r"!G x y. (!q. rational q ==> &0 <= G q) /\
           (!q1 q2. rational q1 /\ rational q2 /\ q1 <= q2
                    ==> G q1 <= G q2) /\
           x <= y
           ==> helly_limit G x <= helly_limit G y"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [helly_limit] THEN MATCH_MP_TAC REAL_LE_INF_SUBSET THEN MP_TAC (← SPECL [(← q r"G:real->real"), (← q r"y:real")] HELLY_LIMIT_SET_PROPS) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"q:real") THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, EXISTS_TAC (← q r"&0") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC []])

  let HELLY_LIMIT_APPROACH ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x < x + e <=> &0 < e")
    prove
      r"!G x e. (!q. rational q ==> &0 <= G q) /\ &0 < e
             ==> ?r. rational r /\ x < r /\ G r < helly_limit G x + e"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [helly_limit] THEN MP_TAC (← SPECL [(← q r"G:real->real"), (← q r"x:real")] HELLY_LIMIT_SET_PROPS) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← SPECL [(← q r"{(G:real->real) q | rational q /\ x < q}"), (← q r"inf {(G:real->real) q | rational q /\ x < q} + e")] INF_APPROACH) THEN ASM_REWRITE_TAC [r1] THEN REWRITE_TAC [IN_ELIM_THM] THEN ANTS_TAC THENL [EXISTS_TAC (← q r"&0") THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"y:real") MP_TAC) THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"q:real") STRIP_ASSUME_TAC) ASSUME_TAC) THEN EXISTS_TAC (← q r"q:real") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"y = (G:real->real) q") SUBST_ALL_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [])

  let HELLY_LIMIT_LE_RATIONAL ← prove
    r"!G x q. (!r. rational r ==> &0 <= G r) /\
           rational q /\ x < q
           ==> helly_limit G x <= G q"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [helly_limit] THEN MP_TAC (← SPECL [(← q r"G:real->real"), (← q r"x:real")] HELLY_LIMIT_SET_PROPS) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"{(G:real->real) r | rational r /\ x < r}"), (← q r"&0"), (← q r"(G:real->real) q"), (← q r"(G:real->real) q")] REAL_INF_LE) THEN REWRITE_TAC [REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"q:real") THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN ASM_SIMP_TAC []])

  let HELLY_SELECTION_THEOREM ← prove
    r"!f:num->real->real. dist_fn_seq f
     ==> ?r H. (!m n. m < n ==> r m < r n) /\
         (!x. &0 <= H x /\ H x <= &1) /\
         (!x y. x <= y ==> H x <= H y) /\
         (!x. H real_continuous (atreal x)
              ==> ((\k. f (r k) x) ---> H x) sequentially)"
    (GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP HELLY_RATIONAL_CONVERGENCE)) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:num->num") (X_CHOOSE_THEN (← q r"G:real->real") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"r:num->num") THEN EXISTS_TAC (← q r"helly_limit (G:real->real)") THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], GEN_TAC THEN MATCH_MP_TAC HELLY_LIMIT_BOUNDS THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN MATCH_MP_TAC HELLY_LIMIT_MONO THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [real_continuous_atreal] THEN DISCH_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"d:real") STRIP_ASSUME_TAC) THEN MP_TAC (← SPECL [(← q r"G:real->real"), (← q r"x:real"), (← q r"e / &3")] HELLY_LIMIT_APPROACH) THEN ANTS_TAC THENL [ASM_MESON_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q2:real") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"x - d / &2 < x") (fun th => tactic_of do pure (MP_TAC (← MATCH_MP RATIONAL_BETWEEN th))) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q1:real") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"helly_limit (G:real->real) (x - d / &2) <= G q1") ASSUME_TAC THENL [MATCH_MP_TAC HELLY_LIMIT_LE_RATIONAL THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"helly_limit (G:real->real) x - e / &3 < helly_limit G (x - d / &2)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x - d / &2"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_THEN (← q r"!q:real. rational q
       ==> ((\k. (f:num->real->real) ((r:num->num) k) q) ---> G q)
           sequentially") (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"q1:real") th) THEN MP_TAC (← SPEC (← q r"q2:real") th))) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N2:num")) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN EXISTS_TAC (← q r"MAX N1 N2") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"!n:num x y. x <= y ==> (f:num->real->real) n x <= f n y") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [dist_fn_seq])) THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:num->real->real) ((r:num->num) n) q1 <= f (r n) x") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:num->real->real) ((r:num->num) n) x <= f (r n) q2") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs ((f:num->real->real) ((r:num->num) n) q1 - G q1) < e / &3") ASSUME_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (checkM (fun z4 => (do let z5 ← (do let z6 ← (pure z4); pure (concl z6)); pure (is_forall z5))))) THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs ((f:num->real->real) ((r:num->num) n) q2 - G q2) < e / &3") ASSUME_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_forall z2))))) THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let tight_sequence ← new_definition
    r"tight_sequence (f:num->real->real) <=>
     dist_fn_seq f /\
     !e. &0 < e ==>
       ?M. &0 < M /\ !n. f n (--M) < e /\ &1 - e < f n M"

  let TIGHT_HELLY_LIMIT_PROPER ← prove
    r"!f:num->real->real. tight_sequence f
     ==> ?r H. (!m n. m < n ==> r m < r n) /\
         (!x. &0 <= H x /\ H x <= &1) /\
         (!x y. x <= y ==> H x <= H y) /\
         (!x. H real_continuous (atreal x)
              ==> ((\k. f (r k) x) ---> H x) sequentially) /\
         (!e. &0 < e ==> ?M. &0 < M /\ H(--M) < e /\ &1 - e < H M)"
    (GEN_TAC THEN REWRITE_TAC [tight_sequence] THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP HELLY_RATIONAL_CONVERGENCE)) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:num->num") (X_CHOOSE_THEN (← q r"G:real->real") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"r:num->num") THEN EXISTS_TAC (← q r"helly_limit (G:real->real)") THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], GEN_TAC THEN MATCH_MP_TAC HELLY_LIMIT_BOUNDS THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN MATCH_MP_TAC HELLY_LIMIT_MONO THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [real_continuous_atreal] THEN DISCH_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"d:real") STRIP_ASSUME_TAC) THEN MP_TAC (← SPECL [(← q r"G:real->real"), (← q r"x:real"), (← q r"e / &3")] HELLY_LIMIT_APPROACH) THEN ANTS_TAC THENL [ASM_MESON_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q2:real") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"x - d / &2 < x") (fun th => tactic_of do pure (MP_TAC (← MATCH_MP RATIONAL_BETWEEN th))) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q1:real") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"helly_limit (G:real->real) (x - d / &2) <= G q1") ASSUME_TAC THENL [MATCH_MP_TAC HELLY_LIMIT_LE_RATIONAL THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"helly_limit (G:real->real) x - e / &3 < helly_limit G (x - d / &2)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x - d / &2"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_THEN (← q r"!q:real. rational q
        ==> ((\k. (f:num->real->real) ((r:num->num) k) q) ---> G q)
            sequentially") (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"q1:real") th) THEN MP_TAC (← SPEC (← q r"q2:real") th))) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N2:num")) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN EXISTS_TAC (← q r"MAX N1 N2") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"!n:num x y. x <= y ==> (f:num->real->real) n x <= f n y") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [dist_fn_seq])) THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:num->real->real) ((r:num->num) n) q1 <= f (r n) x") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:num->real->real) ((r:num->num) n) x <= f (r n) q2") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs ((f:num->real->real) ((r:num->num) n) q1 - G q1) < e / &3") ASSUME_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (checkM (fun z4 => (do let z5 ← (do let z6 ← (pure z4); pure (concl z6)); pure (is_forall z5))))) THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs ((f:num->real->real) ((r:num->num) n) q2 - G q2) < e / &3") ASSUME_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_forall z2))))) THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC, X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN UNDISCH_THEN (← q r"!e. &0 < e
     ==> (?M. &0 < M /\
          (!n:num. (f:num->real->real) n (--M) < e /\ &1 - e < f n M))") (MP_TAC o (SPEC (← q r"e / &2"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M:real") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"M + &1") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"--(M + &1) < --M") (fun th => tactic_of do pure (MP_TAC (← MATCH_MP RATIONAL_BETWEEN th))) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q0:real") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(G:real->real) q0 <= e / &2") ASSUME_TAC THENL [MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UBOUND) THEN EXISTS_TAC (← q r"\k. (f:num->real->real) ((r:num->num) k) q0") THEN ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(f:num->real->real) ((r:num->num) n) (--M)") THEN CONJ_TAC THENL [FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [dist_fn_seq])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"(r:num->num) n"), (← q r"q0:real"), (← q r"--M:real")])) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, SIMP_TAC []], MATCH_MP_TAC REAL_LT_IMP_LE THEN MP_TAC (← SPEC (← q r"(r:num->num) n") (← ASSUME (← q r"!n. (f:num->real->real) n (--M) < e / &2 /\
             &1 - e / &2 < f n M"))) THEN SIMP_TAC []], ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"(G:real->real) q0") THEN CONJ_TAC THENL [MATCH_MP_TAC HELLY_LIMIT_LE_RATIONAL THEN ASM_MESON_TAC [], ASM_REAL_ARITH_TAC], SUBGOAL_THEN (← q r"!q. rational q /\ M < q ==> &1 - e / &2 <= (G:real->real) q") ASSUME_TAC THENL [X_GEN_TAC (← q r"q:real") THEN STRIP_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_LBOUND) THEN EXISTS_TAC (← q r"\k. (f:num->real->real) ((r:num->num) k) q") THEN ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(f:num->real->real) ((r:num->num) n) M") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN MP_TAC (← SPEC (← q r"(r:num->num) n") (← ASSUME (← q r"!n. (f:num->real->real) n (--M) < e / &2 /\
             &1 - e / &2 < f n M"))) THEN SIMP_TAC [], FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [dist_fn_seq])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"(r:num->num) n"), (← q r"M:real"), (← q r"q:real")])) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, SIMP_TAC []]], ALL_TAC] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&1 - e / &2") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [helly_limit] THEN MP_TAC (← SPEC (← q r"&1 - e / &2") (← INST [((← q r"{(G:real->real) q | rational q /\ M + &1 < q}"), (← q r"s:real->bool"))] REAL_LE_INF)) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MP_TAC (← SPECL [(← q r"M + &1"), (← q r"M + &2")] RATIONAL_BETWEEN) THEN ANTS_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN EXISTS_TAC (← q r"(G:real->real) q") THEN EXISTS_TAC (← q r"q:real") THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"b:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q:real") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], SIMP_TAC []]]])

  let CDF_BOUNDS_FROM_TIGHTNESS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r3 ← REAL_ARITH (← q r"&1 - x < e ==> &1 - e < x")
    prove
      r"!p:A prob_space (X:A->real) M e.
       random_variable p X /\
       {a | a IN prob_carrier p /\ abs(X a) >= M} IN prob_events p /\
       prob p {a | a IN prob_carrier p /\ abs(X a) >= M} < e
       ==> distribution_fn p X (--M) < e /\ &1 - e < distribution_fn p X M"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [REWRITE_TAC [distribution_fn] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space)
       {a | a IN prob_carrier p /\ abs((X:A->real) a) >= M}") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC DIST_FN_IN_EVENTS THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], REWRITE_TAC [distribution_fn] THEN MATCH_MP_TAC r3 THEN SUBGOAL_THEN (← q r"&1 - prob (p:A prob_space)
       {x | x IN prob_carrier p /\ (X:A->real) x <= M} =
       prob p (prob_carrier p DIFF {x | x IN prob_carrier p /\ X x <= M})") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC PROB_COMPL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC DIST_FN_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space)
       {a | a IN prob_carrier p /\ abs((X:A->real) a) >= M}") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC DIST_FN_IN_EVENTS THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_DIFF, IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (checkM (fun th => (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); pure (is_neg z1))))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC]]])

  let ABS_GE_IN_EVENTS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"!x M:real. abs x >= M <=> x >= M \/ x <= --M")
    prove
      r"!p:A prob_space (X:A->real) M.
       random_variable p X
       ==> {a | a IN prob_carrier p /\ abs(X a) >= M} IN prob_events p"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{a:A | a IN prob_carrier p /\ abs((X:A->real) a) >= M} =
       {a | a IN prob_carrier p /\ X a >= M} UNION
       {a | a IN prob_carrier p /\ X a <= --M}") SUBST1_TAC THENL [SET_TAC [r1], MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN CONJ_TAC THENL [MATCH_MP_TAC RV_PREIMAGE_GE THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC DIST_FN_IN_EVENTS THEN ASM_REWRITE_TAC []]])

  let PROHOROV_FORWARD_SIMPLE ← prove
    r"!p:A prob_space (X:num->A->real) C.
     (!n. simple_rv p (X n)) /\
     &0 < C /\
     (!n. simple_expectation p (\x. (X n x) pow 2) <= C)
     ==> ?r H. (!m n. m < n ==> r m < r n) /\
         (!x. &0 <= H x /\ H x <= &1) /\
         (!x y. x <= y ==> H x <= H y) /\
         (!x. H real_continuous (atreal x)
              ==> ((\k. distribution_fn p (X (r k)) x) ---> H x)
                  sequentially) /\
         (!e. &0 < e ==> ?M. &0 < M /\ H(--M) < e /\ &1 - e < H M)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!n:num. random_variable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) ((X:num->A->real) n)") MP_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [simple_rv] THEN SIMP_TAC []], ALL_TAC] THEN MATCH_MP_TAC TIGHT_HELLY_LIMIT_PROPER THEN REWRITE_TAC [tight_sequence] THEN CONJ_TAC THENL [REWRITE_TAC [dist_fn_seq] THEN BETA_TAC THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC DIST_FN_MONO THEN ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC DIST_FN_NONNEG THEN ASM_REWRITE_TAC [], MATCH_MP_TAC DIST_FN_LE_1 THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:num->A->real"), (← q r"C:real")] SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M:real") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"M:real") THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC CDF_BOUNDS_FROM_TIGHTNESS THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ABS_GE_IN_EVENTS THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []])

  let SUM_TELESCOPE_ALT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"SUC 0 = 1")
    let r2 ← ARITH_RULE (← q r"~(1 <= 0)")
    prove
      r"!(f:num->real) n. 1 <= n
        ==> sum(1..n) (\k. f k - f(k - 1)) = f n - f 0"
      (GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC [r2] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"n = 0") THENL [ASM_REWRITE_TAC [r1, SUM_SING_NUMSEG] THEN BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC, MP_TAC (← ISPECL [(← q r"\k:num. (f:num->real) k - f(k - 1)"), (← q r"1"), (← q r"SUC n")] SUM_CLAUSES_RIGHT) THEN ANTS_TAC THENL [ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [SUC_SUB1] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"1 <= n") (fun th => tactic_of do pure (FIRST_X_ASSUM (MP_TAC o (← do let c := th; pure (fun th => MATCH_MP th c))))) THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN BETA_TAC THEN REWRITE_TAC [SUC_SUB1] THEN REAL_ARITH_TAC])

  let MONOTONE_SMALL_OSC_SUBINTERVAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ &0 < y ==> a < a + x + y")
    let r2 ← ARITH_RULE (← q r"1 <= N ==> ~(N = 0)")
    let r3 ← REAL_ARITH (← q r"a + (b - a):real = b")
    prove
      r"!f p0 q0 n.
       (!x y:real. x <= y ==> f x <= f y) /\
       (!x. &0 <= f x /\ f x <= &1) /\
       p0 < q0
       ==> ?p q. p0 < p /\ q < q0 /\ p < q /\
                 (f:real->real) q - f p < inv(&(SUC n))"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"N = n + 2") THEN SUBGOAL_THEN (← q r"~(&N = &0)") ASSUME_TAC THENL [EXPAND_TAC "N" THEN REWRITE_TAC [REAL_OF_NUM_EQ] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &N") ASSUME_TAC THENL [EXPAND_TAC "N" THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"1 <= N") ASSUME_TAC THENL [EXPAND_TAC "N" THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum(1..N) (\k. (f:real->real)(p0 + &k * (q0 - p0) / &N) -
                       f(p0 + &(k-1) * (q0 - p0) / &N)) = f q0 - f p0") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"sum(1..N) (\k. (f:real->real)(p0 + &k * (q0 - p0) / &N) -
                        f(p0 + &(k - 1) * (q0 - p0) / &N)) =
        f(p0 + &N * (q0 - p0) / &N) - f(p0 + &0 * (q0 - p0) / &N)") SUBST1_TAC THENL [MP_TAC (← BETA_RULE (← SPECL [(← q r"\j:num. (f:real->real)(p0 + &j * (q0 - p0) / &N)"), (← q r"N:num")] SUM_TELESCOPE_ALT)) THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"&N * (q0 - p0) / &N = q0 - p0") ASSUME_TAC THENL [UNDISCH_TAC (← q r"~(&N = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_ADD_RID, r3]], ALL_TAC] THEN SUBGOAL_THEN (← q r"?k. k IN 1..N /\
      (f:real->real)(p0 + &k * (q0 - p0) / &N) -
      f(p0 + &(k - 1) * (q0 - p0) / &N) <= inv(&N)") MP_TAC THENL [ASM_CASES_TAC (← q r"!k. k IN 1..N ==> inv(&N) <
        (f:real->real)(p0 + &k * (q0 - p0) / &N) -
        f(p0 + &(k - 1) * (q0 - p0) / &N)") THENL [SUBGOAL_THEN (← q r"&1 < sum(1..N)
        (\k. (f:real->real)(p0 + &k * (q0 - p0) / &N) -
             f(p0 + &(k - 1) * (q0 - p0) / &N))") MP_TAC THENL [SUBGOAL_THEN (← q r"&1 = sum(1..N) (\k:num. inv(&N))") SUBST1_TAC THENL [REWRITE_TAC [SUM_CONST_NUMSEG, ADD_SUB] THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC [REAL_MUL_RINV, REAL_OF_NUM_EQ, r2], MATCH_MP_TAC SUM_LT_ALL THEN REWRITE_TAC [FINITE_NUMSEG, NUMSEG_EMPTY, NOT_LT, LE_REFL] THEN CONJ_TAC THENL [EXPAND_TAC "N" THEN ARITH_TAC, X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]], ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"p0:real") th) THEN MP_TAC (← SPEC (← q r"q0:real") th))) THEN REAL_ARITH_TAC], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_FORALL_THM])) THEN REWRITE_TAC [NOT_IMP, REAL_NOT_LT] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC []], REWRITE_TAC [IN_NUMSEG] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") STRIP_ASSUME_TAC)] THEN EXISTS_TAC (← q r"p0 + &(k - 1) * (q0 - p0) / &N + (q0 - p0) / (&N * &4)") THEN EXISTS_TAC (← q r"p0 + &k * (q0 - p0) / &N - (q0 - p0) / (&N * &4)") THEN SUBGOAL_THEN (← q r"&0 < (q0 - p0) / &N") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < (q0 - p0) / (&N * &4)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POS], MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []], ASM_REWRITE_TAC []], SUBGOAL_THEN (← q r"&k * (q0 - p0) / &N - (q0 - p0) / (&N * &4) <
                   &k * (q0 - p0) / &N") MP_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&k * (q0 - p0) / &N <= &N * (q0 - p0) / &N") MP_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LE] THEN ASM_ARITH_TAC, MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&N * (q0 - p0) / &N = q0 - p0") ASSUME_TAC THENL [UNDISCH_TAC (← q r"~(&N = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN ASM_REAL_ARITH_TAC, MP_TAC (← SPECL [(← q r"1"), (← q r"k:num")] REAL_OF_NUM_SUB) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN SUBGOAL_THEN (← q r"(q0 - p0) / (&N * &4) = (q0 - p0) / &N / &4") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(&N = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN UNDISCH_TAC (← q r"&0 < (q0 - p0) / &N") THEN SPEC_TAC ((← q r"(q0 - p0) / &N"), (← q r"d:real")) THEN GEN_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"(f:real->real)(p0 + &k * (q0 - p0) / &N) -
                 f(p0 + &(k - 1) * (q0 - p0) / &N)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(f:real->real)(p0 + &(k - 1) * (q0 - p0) / &N) <=
         f(p0 + &(k - 1) * (q0 - p0) / &N + (q0 - p0) / (&N * &4))") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:real->real)(p0 + &k * (q0 - p0) / &N - (q0 - p0) / (&N * &4)) <=
         f(p0 + &k * (q0 - p0) / &N)") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(&N)") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN EXPAND_TAC "N" THEN ARITH_TAC]]])

  -- @@RETURN BEGIN
  return { HELLY_LIMIT_SET_PROPS, HELLY_LIMIT_BOUNDS, HELLY_LIMIT_MONO,
           HELLY_LIMIT_APPROACH, HELLY_LIMIT_LE_RATIONAL, HELLY_SELECTION_THEOREM,
           tight_sequence, TIGHT_HELLY_LIMIT_PROPER, CDF_BOUNDS_FROM_TIGHTNESS,
           ABS_GE_IN_EVENTS, PROHOROV_FORWARD_SIMPLE, SUM_TELESCOPE_ALT,
           MONOTONE_SMALL_OSC_SUBINTERVAL }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 14131 to 14736           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions21 where
  -- @@FIELDS
  MONOTONE_CONTINUITY_DENSE : thm
  converges_in_distribution : thm
  SINC_CONTINUOUS : thm
  SINC_BOUND : thm
  SINC_INTEGRABLE : thm
  INTEGRAL_INV_1_T : thm
  SINC_ABS_INTEGRAL_BOUND_LOG : thm
  TRIG_POLY_EXPECTATION_DIFF : thm
  TRIG_POLY_EXPECTATION_DIFF_BOUND : thm
  CLAMP_LIPSCHITZ : thm
  TRAPEZOIDAL_CONTINUOUS : thm
  SIMPLE_CDF_UPPER_TRAPEZOIDAL : thm
  GAUSSIAN_TRAPEZOIDAL_BOUND : thm
  STD_NORMAL_CDF_LIPSCHITZ : thm
  QUANTITATIVE_CDF_UPPER : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions21 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions13 : CharacteristicFunctions13) (BCharacteristicFunctions15 : CharacteristicFunctions15) (BCharacteristicFunctions16 : CharacteristicFunctions16) (BCharacteristicFunctions20 : CharacteristicFunctions20) :
    ExceptT String IO CharacteristicFunctions21 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_RAT_REDUCE_CONV, new_definition, .. } := D
  let { ADD_SYM, CONVERGENT_REAL_BOUNDED_MONOTONE, EQ_SYM_EQ, EVENTUALLY_SEQUENTIALLY,
        FORALL_IN_IMAGE, FST, FUN_EQ_THM, HAS_REAL_DERIVATIVE_ATREAL_WITHIN,
        HAS_REAL_DERIVATIVE_LOG, HAS_REAL_INTEGRAL_BOUND, HAS_REAL_INTEGRAL_INTEGRABLE, .. } := D.core1
  let { IMP_CONJ, IN_REAL_INTERVAL, IN_UNIV, LE_0, LOG_1, LT_0, LT_REFL, MONO_EXISTS,
        MONO_FORALL, MONO_IMP, PI_POS, REALLIM_ATREAL, REALLIM_LBOUND, .. } := D.core2
  let { REALLIM_SIN_OVER_X, REALLIM_UBOUND, REALLIM_WITHINREAL, REAL_ABS_DIV,
        REAL_ABS_LE, REAL_ABS_MUL, REAL_ABS_NZ, REAL_ABS_POS, REAL_ABS_REFL,
        REAL_ABS_SIN_BOUND_LE, REAL_ABS_TRIANGLE, REAL_ADD_SUB, REAL_ARCH_INV,
        REAL_CONTINUOUS_DIV_WITHINREAL, REAL_CONTINUOUS_ON_ABS,
        REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN, REAL_CONTINUOUS_ON_ID,
        REAL_CONTINUOUS_ON_INV, REAL_CONTINUOUS_ON_SUBSET,
        REAL_CONTINUOUS_TRANSFORM_WITHINREAL, REAL_CONTINUOUS_WITHINREAL,
        REAL_CONTINUOUS_WITHIN_ID, REAL_CONTINUOUS_WITHIN_SIN,
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, REAL_INTEGRABLE_CONST,
        REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRABLE_INTEGRAL,
        REAL_INTEGRABLE_ON_SUBINTERVAL, REAL_INTEGRAL_COMBINE, REAL_INTEGRAL_CONST,
        REAL_INTEGRAL_LE, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_LET_TRANS, REAL_LE_01, REAL_LE_ADD2, REAL_LE_INV,
        REAL_LE_LDIV_EQ, REAL_LE_MUL, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS,
        REAL_LTE_TRANS, REAL_LT_IMP_LE, REAL_LT_INV, REAL_LT_INV2, REAL_LT_LDIV_EQ,
        REAL_LT_LE, REAL_LT_MIN, REAL_LT_MUL, REAL_LT_RDIV_EQ, REAL_LT_TRANS,
        REAL_MUL_LID, REAL_MUL_SYM, REAL_NOT_LE, REAL_OF_NUM_LT, REAL_SEQ_OFFSET,
        REAL_SUB_RDISTRIB, REAL_SUB_RZERO, .. } := D.core4
  let { SIMPLE_EXPECTATION_SUM_NUMSEG, SIMPLE_RV_ADD, SIMPLE_RV_CMUL, SIN_BOUND, SND,
        SQRT_POS_LT, SUBSET_UNIV, SUC_SUB1, SUM_ABS_NUMSEG, SUM_EQ_NUMSEG,
        SUM_LE_NUMSEG, SUM_SUB_NUMSEG, TRANSITIVE_STEPWISE_LE,
        TRIVIAL_LIMIT_SEQUENTIALLY, num_RECURSION, real_bounded,
        real_continuous_atreal, real_div, real_max, real_min, .. } := D.core5
  let { SIMPLE_RV_REAL_COMPOSE, .. } := BCharacteristicFunctions01
  let { STD_NORMAL_CDF_INTERVAL, STD_NORMAL_DENSITY_BOUND,
        STD_NORMAL_DENSITY_INTEGRABLE, STD_NORMAL_DENSITY_NONNEG, .. } := BCharacteristicFunctions13
  let { GAUSSIAN_INTEGRAL_TRIG_POLY, SIMPLE_CDF_LE_EXPECTATION,
        SIMPLE_EXPECTATION_TRIG_TERM, .. } := BCharacteristicFunctions15
  let { CDF_LE_INTEGRAL_BOUNDED, INTEGRAL_BOUNDED_LE_CDF, SIMPLE_STEP_C_BOUND,
        STEP_D_BOUND, .. } := BCharacteristicFunctions16
  let { MONOTONE_SMALL_OSC_SUBINTERVAL, .. } := BCharacteristicFunctions20
  -- @@SCOPE END

  let MONOTONE_CONTINUITY_DENSE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a' < x /\ x < b' ==> abs(x) <= abs(a') + abs(b') + &1")
    prove
      r"!f a b. (!x y:real. x <= y ==> f x <= f y) /\
             (!x. &0 <= f x /\ f x <= &1) /\
             a < b
             ==> ?c. a < c /\ c < b /\ f real_continuous atreal c"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"a' = (&2 * a + b) / &3") THEN ABBREV_TAC (← q r"b' = (a + &2 * b) / &3") THEN SUBGOAL_THEN (← q r"a < a' /\ a' < b' /\ b' < b") STRIP_ASSUME_TAC THENL [EXPAND_TAC "a'" THEN EXPAND_TAC "b'" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"@w:real#real. a' < FST w /\ SND w < b' /\ FST w < SND w /\
                     (f:real->real)(SND w) - f(FST w) < inv(&(SUC 0))"), (← q r"\w:real#real m:num.
         @v:real#real. FST w < FST v /\ SND v < SND w /\
                       FST v < SND v /\
                       (f:real->real)(SND v) - f(FST v) < inv(&(SUC(SUC m)))")] num_RECURSION) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"G:num->real#real")) THEN ABBREV_TAC (← q r"P = \n:num. FST((G:num->real#real) n)") THEN ABBREV_TAC (← q r"Q = \n:num. SND((G:num->real#real) n)") THEN SUBGOAL_THEN (← q r"(!n. a' < (P:num->real) n /\ (Q:num->real) n < b' /\
            P n < Q n /\ (f:real->real)(Q n) - f(P n) < inv(&(SUC n))) /\
       (!n. (P:num->real) n < P(SUC n) /\ (Q:num->real)(SUC n) < Q n)") STRIP_ASSUME_TAC THENL [SUBGOAL_THEN (← q r"!n. a' < (P:num->real) n /\ (Q:num->real) n < b' /\
            P n < Q n /\ (f:real->real)(Q n) - f(P n) < inv(&(SUC n)) /\
            (0 < n ==> P(n - 1) < P n /\ Q n < Q(n - 1))") (fun th => tactic_of do pure (CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← SPEC (← q r"n:num") th) THEN SIMP_TAC [], GEN_TAC THEN MP_TAC (← SPEC (← q r"SUC n") th) THEN REWRITE_TAC [LT_0, SUC_SUB1] THEN SIMP_TAC []])) THENL [INDUCT_TAC THENL [SUBGOAL_THEN (← q r"a' < FST((G:num->real#real) 0) /\ SND(G 0) < b' /\
          FST(G 0) < SND(G 0) /\
          (f:real->real)(SND(G 0)) - f(FST(G 0)) < inv(&(SUC 0))") MP_TAC THENL [SUBGOAL_THEN (← q r"?w:real#real. a' < FST w /\ SND w < b' /\ FST w < SND w /\
                         (f:real->real)(SND w) - f(FST w) < inv(&(SUC 0))") (fun th => tactic_of do pure (MP_TAC (← SELECT_RULE th))) THENL [MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"a':real"), (← q r"b':real"), (← q r"0")] MONOTONE_SMALL_OSC_SUBINTERVAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:real") (X_CHOOSE_THEN (← q r"q:real") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"(p:real,q:real)") THEN ASM_REWRITE_TAC [FST, SND], FIRST_X_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM (← CONJUNCT1 th))]))], EXPAND_TAC "P" THEN EXPAND_TAC "Q" THEN REWRITE_TAC [LT_REFL] THEN SIMP_TAC []], SUBGOAL_THEN (← q r"FST((G:num->real#real) n) < FST(G(SUC n)) /\
          SND(G(SUC n)) < SND(G n) /\
          FST(G(SUC n)) < SND(G(SUC n)) /\
          (f:real->real)(SND(G(SUC n))) - f(FST(G(SUC n))) <
            inv(&(SUC(SUC n)))") MP_TAC THENL [SUBGOAL_THEN (← q r"?v:real#real. FST((G:num->real#real) n) < FST v /\
                         SND v < SND(G n) /\ FST v < SND v /\
                         (f:real->real)(SND v) - f(FST v) <
                           inv(&(SUC(SUC n)))") (fun th => tactic_of do pure (MP_TAC (← SELECT_RULE th))) THENL [MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"FST((G:num->real#real) n)"), (← q r"SND((G:num->real#real) n)"), (← q r"SUC n")] MONOTONE_SMALL_OSC_SUBINTERVAL) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [EXPAND_TAC "P" THEN EXPAND_TAC "Q" THEN REWRITE_TAC [] THEN ASM_MESON_TAC [], DISCH_THEN (X_CHOOSE_THEN (← q r"p:real") (X_CHOOSE_THEN (← q r"q:real") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"(p:real,q:real)") THEN ASM_REWRITE_TAC [FST, SND]], FIRST_X_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM (← BETA_RULE (← SPEC (← q r"n:num") (← CONJUNCT2 th))))]))], EXPAND_TAC "P" THEN EXPAND_TAC "Q" THEN REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [LT_0, SUC_SUB1] THEN ASM_MESON_TAC [REAL_LT_TRANS]]]], ALL_TAC] THEN MP_TAC (← SPEC (← q r"P:num->real") CONVERGENT_REAL_BOUNDED_MONOTONE) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [real_bounded, FORALL_IN_IMAGE, IN_UNIV] THEN EXISTS_TAC (← q r"abs(a') + abs(b') + &1") THEN GEN_TAC THEN MATCH_MP_TAC r1 THEN MP_TAC (← SPEC (← q r"x:num") (← ASSUME (← q r"!n. a' < (P:num->real) n /\ (Q:num->real) n < b' /\
                      P n < Q n /\ (f:real->real)(Q n) - f(P n) < inv(&(SUC n))"))) THEN REAL_ARITH_TAC, DISJ1_TAC THEN GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"c:real")) THEN EXISTS_TAC (← q r"c:real") THEN SUBGOAL_THEN (← q r"!m n. m <= n ==> (P:num->real) m <= P n") ASSUME_TAC THENL [MATCH_MP_TAC (← BETA_RULE (← ISPEC (← q r"\m n. (P:num->real) m <= P n") TRANSITIVE_STEPWISE_LE)) THEN REWRITE_TAC [REAL_LE_REFL] THEN CONJ_TAC THENL [MESON_TAC [REAL_LE_TRANS], GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. (P:num->real) n <= c") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_LBOUND) THEN EXISTS_TAC (← q r"\k:num. (P:num->real)(n + k)") THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\k. (P:num->real)(n + k)) = (\k. P(k + n))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, ADD_SYM], ALL_TAC] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] REAL_SEQ_OFFSET) THEN ASM_REWRITE_TAC [], REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REWRITE_TAC [LE_0] THEN GEN_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m n. m <= n ==> (Q:num->real) n <= Q m") ASSUME_TAC THENL [MATCH_MP_TAC (← BETA_RULE (← ISPEC (← q r"\m n. (Q:num->real) n <= Q m") TRANSITIVE_STEPWISE_LE)) THEN REWRITE_TAC [REAL_LE_REFL] THEN CONJ_TAC THENL [MESON_TAC [REAL_LE_TRANS], GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. c <= (Q:num->real) n") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UBOUND) THEN EXISTS_TAC (← q r"P:num->real") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"n:num") THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(Q:num->real) k") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC [], FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. (P:num->real) n < c") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [REAL_LT_LE] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(P:num->real)(SUC n) <= c") MP_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [REAL_NOT_LE]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. c < (Q:num->real) n") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [REAL_LT_LE] THEN ASM_REWRITE_TAC [EQ_SYM_EQ] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"c <= (Q:num->real)(SUC n)") MP_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [REAL_NOT_LE]], ALL_TAC] THEN SUBGOAL_THEN (← q r"a < c /\ c < b") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"a':real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"(P:num->real) 0") THEN ASM_SIMP_TAC [REAL_LT_IMP_LE], MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"b':real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"(Q:num->real) 0") THEN ASM_SIMP_TAC [REAL_LT_IMP_LE]], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_continuous_atreal] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"e:real") REAL_ARCH_INV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"min (c - (P:num->real) N) ((Q:num->real) N - c)") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LT_MIN] THEN MP_TAC (← SPEC (← q r"N:num") (← ASSUME (← q r"!n. (P:num->real) n < c"))) THEN MP_TAC (← SPEC (← q r"N:num") (← ASSUME (← q r"!n. c < (Q:num->real) n"))) THEN REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"x':real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(P:num->real) N <= x' /\ x' <= (Q:num->real) N") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"N:num") (← ASSUME (← q r"!n. (P:num->real) n < c"))) THEN MP_TAC (← SPEC (← q r"N:num") (← ASSUME (← q r"!n. c < (Q:num->real) n"))) THEN UNDISCH_TAC (← q r"abs(x' - c) < min (c - (P:num->real) N) (Q N - c)") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:real->real)((P:num->real) N) <= f x' /\ f x' <= f((Q:num->real) N) /\
       f((P:num->real) N) <= f c /\ f c <= f((Q:num->real) N)") STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [REAL_LT_IMP_LE], ALL_TAC] THEN SUBGOAL_THEN (← q r"(f:real->real)((Q:num->real) N) - f((P:num->real) N) < e") MP_TAC THENL [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"inv(&N)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC N))") THEN CONJ_TAC THENL [ASM_MESON_TAC [], MATCH_MP_TAC REAL_LT_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC], ASM_MESON_TAC []], ALL_TAC] THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC)

  let converges_in_distribution ← new_definition
    r"converges_in_distribution (p:A prob_space) (X:num->A->real) (H:real->real) <=>
  (!x. H real_continuous atreal x
       ==> ((\n. cdf p (X n) x) ---> H x) sequentially)"

  let SINC_CONTINUOUS ← prove
    r"!s. (\t. if t = &0 then &1 else sin t / t) real_continuous_on s"
    (GEN_TAC THEN REWRITE_TAC [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN X_GEN_TAC (← q r"a:real") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"a = &0") THENL [ASM_REWRITE_TAC [REAL_CONTINUOUS_WITHINREAL, REALLIM_WITHINREAL] THEN MP_TAC REALLIM_SIN_OVER_X THEN REWRITE_TAC [REALLIM_ATREAL] THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"e:real") THEN MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC [] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"d:real") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:real") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(x = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ASM_SIMP_TAC []], MATCH_MP_TAC (← ISPEC (← q r"(\t. sin t / t)") REAL_CONTINUOUS_TRANSFORM_WITHINREAL) THEN EXISTS_TAC (← q r"abs(a:real)") THEN ASM_REWRITE_TAC [REAL_ABS_POS, (← GSYM REAL_ABS_NZ)] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:real") THEN STRIP_TAC THEN COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC, REFL_TAC], MATCH_MP_TAC REAL_CONTINUOUS_DIV_WITHINREAL THEN REWRITE_TAC [REAL_CONTINUOUS_WITHIN_SIN, REAL_CONTINUOUS_WITHIN_ID] THEN ASM_REWRITE_TAC []]])

  let SINC_BOUND ← prove
    r"!t. abs(if t = &0 then &1 else sin t / t) <= &1"
    (GEN_TAC THEN COND_CASES_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_DIV] THEN SUBGOAL_THEN (← q r"&0 < abs t") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN REWRITE_TAC [REAL_MUL_LID, REAL_ABS_SIN_BOUND_LE])

  let SINC_INTEGRABLE ← prove
    r"!u. &0 <= u ==>
      (\t. if t = &0 then &1 else sin t / t)
        real_integrable_on real_interval[&0, u]"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV, SINC_CONTINUOUS])

  let INTEGRAL_INV_1_T ← prove
    r"!u. &1 <= u ==>
    ((\t. inv t) has_real_integral (log u)) (real_interval[&1, u])"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"log u = log u - log(&1)") SUBST1_TAC THENL [REWRITE_TAC [LOG_1, REAL_SUB_RZERO], ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN ASM_REAL_ARITH_TAC)

  let SINC_ABS_INTEGRAL_BOUND_LOG ← prove
    r"!u. &1 <= u ==>
    real_integral (real_interval[&0, u])
      (\t. abs(if t = &0 then &1 else sin t / t)) <= &1 + log u"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"sinc = \t. abs(if t = &0 then &1 else sin t / t)") THEN SUBGOAL_THEN (← q r"sinc real_continuous_on (:real)") ASSUME_TAC THENL [EXPAND_TAC "sinc" THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_ABS THEN REWRITE_TAC [SINC_CONTINUOUS], ALL_TAC] THEN SUBGOAL_THEN (← q r"sinc real_integrable_on real_interval[&0,u]") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_MESON_TAC [REAL_CONTINUOUS_ON_SUBSET, SUBSET_UNIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[&0,u]) sinc =
    real_integral (real_interval[&0,&1]) sinc +
    real_integral (real_interval[&1,u]) sinc") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM REAL_INTEGRAL_COMBINE) THEN ASM_REWRITE_TAC [REAL_LE_01], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_integral (real_interval[&0,&1]) (\t:real. &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_LE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_MESON_TAC [REAL_CONTINUOUS_ON_SUBSET, SUBSET_UNIV], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [REAL_INTEGRABLE_CONST], ALL_TAC] THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "sinc" THEN REWRITE_TAC [SINC_BOUND], SIMP_TAC [REAL_INTEGRAL_CONST, REAL_LE_01] THEN REAL_ARITH_TAC], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_integral (real_interval[&1,u]) (\t. inv t)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_LE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_MESON_TAC [REAL_CONTINUOUS_ON_SUBSET, SUBSET_UNIV], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID] THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN X_GEN_TAC (← q r"t:real") THEN STRIP_TAC THEN EXPAND_TAC "sinc" THEN SUBGOAL_THEN (← q r"~(t = &0)") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_DIV, real_div] THEN SUBGOAL_THEN (← q r"abs t = t") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_LID)] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [MP_TAC (← SPEC (← q r"t:real") SIN_BOUND) THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], SUBGOAL_THEN (← q r"real_integral (real_interval[&1,u]) (\t. inv t) = log u") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC INTEGRAL_INV_1_T THEN ASM_REWRITE_TAC []]])

  let TRIG_POLY_EXPECTATION_DIFF ← prove
    r"!p:A prob_space Y (a:num->real) (b:num->real) (freq:num->real) m.
    simple_rv p Y
    ==> simple_expectation p
          (\x. sum(0..m) (\k. a k * cos(freq k * Y x) +
                                b k * sin(freq k * Y x))) -
        real_integral (:real)
          (\y. sum(0..m) (\k. a k * cos(freq k * y) +
                                b k * sin(freq k * y)) *
               std_normal_density y) =
        sum(0..m)
          (\k. a k * (simple_char_fn_re p Y (freq k) -
                       exp(--(freq k pow 2 / &2))) +
               b k * simple_char_fn_im p Y (freq k))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. sum(0..m) (\k. (a:num->real) k * cos((freq:num->real) k *
                (Y:A->real) x) +
                               (b:num->real) k * sin(freq k * Y x))) =
     sum(0..m) (\k. a k * simple_char_fn_re p Y (freq k) +
                     b k * simple_char_fn_im p Y (freq k))") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\i:num. \x:A. (a:num->real) i * cos((freq:num->real) i *
                      (Y:A->real) x) +
                      (b:num->real) i * sin(freq i * Y x)"), (← q r"m:num")] SIMPLE_EXPECTATION_SUM_NUMSEG) THEN BETA_TAC THEN ANTS_TAC THENL [X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_ADD THEN CONJ_TAC THEN MATCH_MP_TAC SIMPLE_RV_CMUL THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. cos((freq:num->real) i * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC, MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. sin((freq:num->real) i * y)")] SIMPLE_RV_REAL_COMPOSE) THEN ASM_REWRITE_TAC [] THEN BETA_TAC], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"i:num") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real")] SIMPLE_EXPECTATION_TRIG_TERM) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real)
       (\y:real. sum(0..m) (\k. (a:num->real) k *
                  cos((freq:num->real) k * y) +
                  (b:num->real) k * sin(freq k * y)) *
                 std_normal_density y) =
     sum(0..m) (\k. a k * exp(--((freq k) pow 2 / &2)))") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN REWRITE_TAC [GAUSSIAN_INTEGRAL_TRIG_POLY], ALL_TAC] THEN REWRITE_TAC [(← GSYM SUM_SUB_NUMSEG)] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN REAL_ARITH_TAC)

  let TRIG_POLY_EXPECTATION_DIFF_BOUND ← prove
    r"!p:A prob_space Y (a:num->real) (b:num->real) (freq:num->real) m.
    simple_rv p Y
    ==> abs(simple_expectation p
          (\x. sum(0..m) (\k. a k * cos(freq k * Y x) +
                                b k * sin(freq k * Y x))) -
        real_integral (:real)
          (\y. sum(0..m) (\k. a k * cos(freq k * y) +
                                b k * sin(freq k * y)) *
               std_normal_density y))
        <= sum(0..m)
             (\k. abs(a k) *
                  abs(simple_char_fn_re p Y (freq k) -
                      exp(--(freq k pow 2 / &2))) +
                  abs(b k) * abs(simple_char_fn_im p Y (freq k)))"
    (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [TRIG_POLY_EXPECTATION_DIFF] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..m)
    (\k. abs((a:num->real) k *
             (simple_char_fn_re (p:A prob_space) (Y:A->real)
                ((freq:num->real) k) -
              exp(--((freq k) pow 2 / &2))) +
             (b:num->real) k * simple_char_fn_im p Y (freq k)))") THEN CONJ_TAC THENL [REWRITE_TAC [SUM_ABS_NUMSEG], MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs((a:num->real) i *
     (simple_char_fn_re (p:A prob_space) (Y:A->real)
        ((freq:num->real) i) -
      exp(--((freq i) pow 2 / &2)))) +
     abs((b:num->real) i * simple_char_fn_im p Y (freq i))") THEN REWRITE_TAC [REAL_ABS_TRIANGLE, REAL_ABS_MUL, REAL_LE_REFL]])

  let CLAMP_LIPSCHITZ ← prove
    r"!a b:real.
    abs(max (&0) (min (&1) a) - max (&0) (min (&1) b)) <= abs(a - b)"
    (REWRITE_TAC [real_max, real_min] THEN REAL_ARITH_TAC)

  let TRAPEZOIDAL_CONTINUOUS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(&1 - a) - (&1 - b) = b - a")
    prove
      r"!x h y:real. &0 < h ==>
      (\y. max (&0) (min (&1) (&1 - (y - x) / h)))
      real_continuous atreal y"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [real_continuous_atreal] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"e * h:real") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"abs((&1 - (z - x) / h) - (&1 - (y - x) / h))") THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"&1 - (z - x) / h"), (← q r"&1 - (y - x) / h")] CLAMP_LIPSCHITZ) THEN SIMP_TAC [], ALL_TAC] THEN REWRITE_TAC [r1] THEN REWRITE_TAC [real_div, (← GSYM REAL_SUB_RDISTRIB), REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(inv h) = inv h") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"abs(z - y:real) * inv h") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], ASM_SIMP_TAC [(← GSYM real_div), REAL_LT_LDIV_EQ] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REAL_ARITH_TAC])

  let SIMPLE_CDF_UPPER_TRAPEZOIDAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a * b <= &0 <=> &0 <= (--a) * b")
    prove
      r"!p:A prob_space Y x h.
      simple_rv p Y /\ &0 < h
      ==> simple_cdf p Y x <=
          simple_expectation p
            (\a. max (&0) (min (&1) (&1 - (Y a - x) / h)))"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_CDF_LE_EXPECTATION THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THENL [SUBGOAL_THEN (← q r"(y - x) / h <= &0") ASSUME_TAC THENL [REWRITE_TAC [real_div] THEN ONCE_REWRITE_TAC [r1] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 <= &1 - (y - x) / h") MP_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [real_max, real_min] THEN REAL_ARITH_TAC], REAL_ARITH_TAC])

  let GAUSSIAN_TRAPEZOIDAL_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a * b <= &0 <=> &0 <= (--a) * b")
    prove
      r"!x h. &0 < h
      ==> std_normal_cdf x <=
          real_integral (:real)
            (\y. max (&0) (min (&1) (&1 - (y - x) / h)) *
                 std_normal_density y) /\
          real_integral (:real)
            (\y. max (&0) (min (&1) (&1 - (y - x) / h)) *
                 std_normal_density y) <=
          std_normal_cdf (x + h)"
      (REPEAT STRIP_TAC THENL [MATCH_MP_TAC CDF_LE_INTEGRAL_BOUNDED THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(y - x) / h <= &0") ASSUME_TAC THENL [REWRITE_TAC [real_div] THEN ONCE_REWRITE_TAC [r1] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 <= &1 - (y - x) / h") MP_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [real_max, real_min] THEN REAL_ARITH_TAC], GEN_TAC THEN MATCH_MP_TAC TRAPEZOIDAL_CONTINUOUS THEN ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRAL_BOUNDED_LE_CDF THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&1 < (y - x) / h") MP_TAC THENL [ASM_SIMP_TAC [REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [real_max, real_min] THEN REAL_ARITH_TAC], GEN_TAC THEN MATCH_MP_TAC TRAPEZOIDAL_CONTINUOUS THEN ASM_REWRITE_TAC []]])

  let STD_NORMAL_CDF_LIPSCHITZ ← prove
    r"!x y. x <= y
    ==> std_normal_cdf y - std_normal_cdf x <=
        inv(sqrt(&2 * pi)) * (y - x)"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"y:real")] STD_NORMAL_CDF_INTERVAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"(std_normal_cdf x +
      real_integral (real_interval [x,y]) std_normal_density) -
     std_normal_cdf x =
     real_integral (real_interval [x,y]) std_normal_density") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(sqrt(&2 * pi))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [PI_POS], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(real_integral (real_interval [x,y]) std_normal_density)") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_LE], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"std_normal_density"), (← q r"x:real"), (← q r"y:real"), (← q r"real_integral (real_interval [x,y]) std_normal_density"), (← q r"inv(sqrt(&2 * pi))")] HAS_REAL_INTEGRAL_BOUND) THEN ANTS_TAC THENL [ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [STD_NORMAL_DENSITY_INTEGRABLE, SUBSET_UNIV], GEN_TAC THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"x':real") STD_NORMAL_DENSITY_NONNEG) THEN MP_TAC (← SPEC (← q r"x':real") STD_NORMAL_DENSITY_BOUND) THEN REAL_ARITH_TAC], ASM_REAL_ARITH_TAC])

  let QUANTITATIVE_CDF_UPPER ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a <= b ==> a - c <= b - c")
    prove
      r"!p:A prob_space Y x h M CC BB e
      (nn:num) (a:num->real) (b:num->real) (freq:num->real).
      simple_rv p Y /\ &0 < h /\ &0 < M /\ &0 < CC /\ &0 < BB /\ &0 < e /\
      simple_expectation p (\z. Y z pow 2) <= CC /\
      (!y:real. abs(sum(0..nn) (\k. a k * cos(freq k * y) +
                                      b k * sin(freq k * y))) <= BB) /\
      (!y:real. abs(max (&0) (min (&1) (&1 - (y - x) / h))) <= BB) /\
      (!y:real. abs y <= M ==>
        abs(max (&0) (min (&1) (&1 - (y - x) / h)) -
            sum(0..nn) (\k. a k * cos(freq k * y) +
                             b k * sin(freq k * y))) < e / &6)
      ==> simple_cdf p Y x - std_normal_cdf x <=
          sum(0..nn)
            (\k. abs(a k) *
                 abs(simple_char_fn_re p Y (freq k) -
                     exp(--(freq k pow 2 / &2))) +
                 abs(b k) * abs(simple_char_fn_im p Y (freq k))) +
          (e / &6 + &2 * BB * CC / M pow 2) +
          (e / &6 + &2 * BB / M pow 2) +
          inv(sqrt(&2 * pi)) * h"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"g_up = \y:real. max (&0) (min (&1) (&1 - (y - x) / h))") THEN ABBREV_TAC (← q r"T' = \y:real. sum(0..nn) (\k. (a:num->real) k *
      cos((freq:num->real) k * y) + (b:num->real) k * sin(freq k * y))") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
      (\a:A. (g_up:real->real) ((Y:A->real) a)) - std_normal_cdf x") THEN CONJ_TAC THENL [MATCH_MP_TAC r1 THEN EXPAND_TAC "g_up" THEN MATCH_MP_TAC SIMPLE_CDF_UPPER_TRAPEZOIDAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(simple_expectation (p:A prob_space) (\a:A. (g_up:real->real)
         ((Y:A->real) a)) -
           simple_expectation p (\a. (T':real->real) (Y a))) +
       abs(simple_expectation p (\a. T' (Y a)) -
           real_integral (:real) (\y. T' y * std_normal_density y)) +
       abs(real_integral (:real) (\y. T' y * std_normal_density y) -
           real_integral (:real) (\y. g_up y * std_normal_density y)) +
       (real_integral (:real) (\y. g_up y * std_normal_density y) -
        std_normal_cdf x)") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(simple_expectation (p:A prob_space) (\a:A. (g_up:real->real)
        ((Y:A->real) a)) -
        simple_expectation p (\a. (T':real->real) (Y a))) <=
       e / &6 + &2 * BB * CC / M pow 2") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. (Y:A->real)"), (← q r"g_up:real->real"), (← q r"T':real->real"), (← q r"BB:real"), (← q r"CC:real"), (← q r"e:real"), (← q r"M:real")] SIMPLE_STEP_C_BOUND) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [EXPAND_TAC "g_up" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [EXPAND_TAC "T'" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN EXPAND_TAC "g_up" THEN EXPAND_TAC "T'" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], DISCH_THEN (MP_TAC o (SPEC (← q r"0"))) THEN SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(simple_expectation (p:A prob_space) (\a:A. (T':real->real)
        ((Y:A->real) a)) -
        real_integral (:real) (\y. T' y * std_normal_density y)) <=
       sum(0..nn)
         (\k. abs((a:num->real) k) *
              abs(simple_char_fn_re p Y ((freq:num->real) k) -
                  exp(--((freq k) pow 2 / &2))) +
              abs((b:num->real) k) * abs(simple_char_fn_im p Y (freq k)))") ASSUME_TAC THENL [EXPAND_TAC "T'" THEN MATCH_MP_TAC TRIG_POLY_EXPECTATION_DIFF_BOUND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(real_integral (:real) (\y. (T':real->real) y * std_normal_density y) -
        real_integral (:real) (\y. (g_up:real->real) y * std_normal_density y)) <=
       e / &6 + &2 * BB / M pow 2") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"g_up:real->real"), (← q r"T':real->real"), (← q r"BB:real"), (← q r"e:real"), (← q r"M:real"), (← q r"real_integral (:real) (\y:real. (T':real->real) y *
         std_normal_density y)")] STEP_D_BOUND) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN EXPAND_TAC "g_up" THEN MATCH_MP_TAC TRAPEZOIDAL_CONTINUOUS THEN ASM_REWRITE_TAC [], EXPAND_TAC "g_up" THEN ASM_REWRITE_TAC [], EXPAND_TAC "T'" THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN EXPAND_TAC "g_up" THEN EXPAND_TAC "T'" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], EXPAND_TAC "T'" THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"sum(0..nn) (\k. (a:num->real) k *
         exp(--((freq:num->real) k pow 2 / &2)))") THEN REWRITE_TAC [GAUSSIAN_INTEGRAL_TRIG_POLY]], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (:real) (\y. (g_up:real->real) y * std_normal_density y) -
       std_normal_cdf x <= inv(sqrt(&2 * pi)) * h") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\y. (g_up:real->real) y * std_normal_density y) =
        (\y. max (&0) (min (&1) (&1 - (y - x) / h)) * std_normal_density y)") SUBST1_TAC THENL [EXPAND_TAC "g_up" THEN REFL_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"h:real")] GAUSSIAN_TRAPEZOIDAL_BOUND) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"std_normal_cdf(x + h) - std_normal_cdf x") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"x + h:real")] STD_NORMAL_CDF_LIPSCHITZ) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ADD_SUB], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { MONOTONE_CONTINUITY_DENSE, converges_in_distribution, SINC_CONTINUOUS,
           SINC_BOUND, SINC_INTEGRABLE, INTEGRAL_INV_1_T, SINC_ABS_INTEGRAL_BOUND_LOG,
           TRIG_POLY_EXPECTATION_DIFF, TRIG_POLY_EXPECTATION_DIFF_BOUND, CLAMP_LIPSCHITZ,
           TRAPEZOIDAL_CONTINUOUS, SIMPLE_CDF_UPPER_TRAPEZOIDAL,
           GAUSSIAN_TRAPEZOIDAL_BOUND, STD_NORMAL_CDF_LIPSCHITZ, QUANTITATIVE_CDF_UPPER }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 14866 to 15600           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions22 where
  -- @@FIELDS
  TRAPEZOIDAL_LOWER_CONTINUOUS : thm
  SIMPLE_CDF_LOWER_TRAPEZOIDAL : thm
  GAUSSIAN_TRAPEZOIDAL_LOWER_BOUND : thm
  QUANTITATIVE_CDF_LOWER : thm
  LAPLACE_SIN : thm
  EXP_INTEGRAL_REP : thm
  INTEGRAL_INV_ONE_PLUS_SQ : thm
  SIN_EXP_2D_CONTINUOUS : thm
  SIN_EXP_FUBINI : thm
  LIFT_INTEGRAL_BRIDGE : thm
  INNER_INTEGRAL_U : thm
  INNER_INTEGRAL_T : thm
  SINC_EXP_EQ : thm
  LHS_INTEGRABLE : thm
  RHS_INTEGRABLE : thm
  SINC_INTEGRAL_IDENTITY : thm
  SINC_INTEGRAL_SPLIT : thm
  SINC_INV_INTEGRABLE : thm
  SINC_EXP_DECAY_INTEGRABLE : thm
  SINC_DECOMPOSITION : thm
  EXP_DECAY_INTEGRAL : thm
  SINC_EXP_DECAY_BOUND : thm
  ATN_PI2_BOUND : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions22 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions11 : CharacteristicFunctions11) (BCharacteristicFunctions15 : CharacteristicFunctions15) (BCharacteristicFunctions16 : CharacteristicFunctions16) (BCharacteristicFunctions21 : CharacteristicFunctions21) :
    ExceptT String IO CharacteristicFunctions22 := do
  -- @@SCOPE BEGIN
  let { ASM_REAL_ARITH_TAC, NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_DIFF_TAC,
        REAL_FIELD, REAL_RAT_REDUCE_CONV, .. } := D
  let { ARITH, ATN_0, ATN_ABS_LE_X, ATN_INV, BETA_THM, CONTINUOUS_ON_COMPOSE,
        CONTINUOUS_ON_LIFT_DOT2, CONTINUOUS_ON_NEG, CONTINUOUS_ON_SUBSET, COS_0,
        DIMINDEX_1, DOT_1, FORALL_1, FUN_EQ_THM, HAS_REAL_DERIVATIVE_ATN,
        HAS_REAL_DERIVATIVE_ATREAL_WITHIN, HAS_REAL_DERIVATIVE_LMUL_ATREAL,
        HAS_REAL_INTEGRAL_EQ, HAS_REAL_INTEGRAL_INTEGRABLE, HAS_REAL_INTEGRAL_LMUL, .. } := D.core1
  let { IMAGE_LIFT_UNIV, INTEGRAL_0, INTEGRAL_CMUL, INTEGRAL_EQ,
        INTEGRAL_SWAP_CONTINUOUS, INTEGRAL_UNIQUE, IN_DIFF, IN_INTERVAL,
        IN_REAL_INTERVAL, IN_SING, LIFT_CMUL, LIFT_COMPONENT, LIFT_DROP, LIFT_EQ,
        LIFT_NEG, LIFT_NUM, LINEAR_CONTINUOUS_ON, LINEAR_FSTCART, LINEAR_SNDCART, .. } := D.core2
  let { REAL_ABS_EXP, REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NEG, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ABS_REFL, REAL_ABS_SUB, REAL_ADD_RID,
        REAL_CONTINUOUS_ATREAL_WITHINREAL, REAL_CONTINUOUS_ON, REAL_CONTINUOUS_ON_ADD,
        REAL_CONTINUOUS_ON_COMPOSE, REAL_CONTINUOUS_ON_CONST, REAL_CONTINUOUS_ON_DIV,
        REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN, REAL_CONTINUOUS_ON_EXP,
        REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_LMUL, REAL_CONTINUOUS_ON_MUL,
        REAL_CONTINUOUS_ON_NEG, REAL_CONTINUOUS_ON_POW, REAL_CONTINUOUS_ON_SIN,
        REAL_CONTINUOUS_ON_SUB, REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL, REAL_DIV_1,
        REAL_EXP_0, REAL_EXP_POS_LE, REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS,
        REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRABLE_EQ, REAL_INTEGRABLE_INTEGRAL,
        REAL_INTEGRABLE_SPIKE, REAL_INTEGRABLE_SUB, REAL_INTEGRAL,
        REAL_INTEGRAL_ABS_BOUND_INTEGRAL, REAL_INTEGRAL_ADD, REAL_INTEGRAL_SUB, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_LET_TRANS, REAL_LE_INV, REAL_LE_LDIV_EQ,
        REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_POW_2, REAL_LE_RDIV_EQ,
        REAL_LE_REFL, REAL_LE_TRANS, REAL_LTE_ADD, REAL_LT_01, REAL_LT_IMP_LE,
        REAL_LT_LDIV_EQ, REAL_LT_MUL, REAL_MAX_LE, REAL_MIN_LE, REAL_MIN_MIN,
        REAL_MUL_AC, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LNEG,
        REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_NEGLIGIBLE_SING, REAL_NEG_0,
        REAL_POS, REAL_POW_1, REAL_SUB_RDISTRIB, REAL_SUB_REFL, REAL_SUB_RZERO,
        REAL_SUB_SUB2, .. } := D.core4
  let { SIN_0, SUBSET_UNIV, drop, has_real_integral, integrable_on, o_DEF,
        real_continuous_atreal, real_differentiable, real_div, real_integrable_on,
        real_max, real_min, .. } := D.core5
  let { IMAGE_LIFT_REAL_INTERVAL, .. } := BCharacteristicFunctions11
  let { GAUSSIAN_INTEGRAL_TRIG_POLY, SIMPLE_EXPECTATION_LE_CDF, .. } := BCharacteristicFunctions15
  let { CDF_LE_INTEGRAL_BOUNDED, INTEGRAL_BOUNDED_LE_CDF, SIMPLE_STEP_C_BOUND,
        STEP_D_BOUND, .. } := BCharacteristicFunctions16
  let { CLAMP_LIPSCHITZ, SINC_BOUND, SINC_CONTINUOUS, SINC_INTEGRABLE,
        STD_NORMAL_CDF_LIPSCHITZ, TRIG_POLY_EXPECTATION_DIFF_BOUND, .. } := BCharacteristicFunctions21
  -- @@SCOPE END

  let TRAPEZOIDAL_LOWER_CONTINUOUS ← prove
    r"!x h y:real. &0 < h
    ==> (\y. max (&0) (min (&1) ((x - y) / h))) real_continuous atreal y"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [real_continuous_atreal] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"e * (h:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"w:real") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"abs((x - w:real) / h - (x - y) / h)") THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"(x - w:real) / h"), (← q r"(x - y:real) / h")] CLAMP_LIPSCHITZ) THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [real_div, (← GSYM REAL_SUB_RDISTRIB)] THEN SUBGOAL_THEN (← q r"(x - w) - (x - y:real) = y - w") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(inv h) = inv h") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(y - w:real) = abs(w - y)") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_SUB], ALL_TAC] THEN REWRITE_TAC [(← GSYM real_div)] THEN ASM_SIMP_TAC [REAL_LT_LDIV_EQ])

  let SIMPLE_CDF_LOWER_TRAPEZOIDAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= a ==> &0 <= min (&1) a")
    let r2 ← REAL_ARITH (← q r"&0 <= a /\ a <= &1 ==> max (&0) a <= &1")
    prove
      r"!p:A prob_space Y x h.
      simple_rv p Y /\ &0 < h
      ==> simple_expectation p (\a. max (&0) (min (&1) ((x - Y a) / h)))
          <= simple_cdf p Y x"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_LE_CDF THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN MATCH_MP_TAC r2 THEN REWRITE_TAC [REAL_MIN_MIN] THEN MATCH_MP_TAC r1 THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN REWRITE_TAC [REAL_MAX_LE] THEN CONJ_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [REAL_MIN_LE] THEN DISJ2_TAC THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]])

  let GAUSSIAN_TRAPEZOIDAL_LOWER_BOUND ← prove
    r"!x h. &0 < h
    ==> std_normal_cdf(x - h) <=
        real_integral (:real)
          (\y. max (&0) (min (&1) ((x - y) / h)) * std_normal_density y) /\
        real_integral (:real)
          (\y. max (&0) (min (&1) ((x - y) / h)) * std_normal_density y) <=
        std_normal_cdf x"
    (REPEAT STRIP_TAC THENL [MATCH_MP_TAC CDF_LE_INTEGRAL_BOUNDED THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&1 <= (x - y) / h") MP_TAC THENL [ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [real_max, real_min] THEN REAL_ARITH_TAC], GEN_TAC THEN MATCH_MP_TAC TRAPEZOIDAL_LOWER_CONTINUOUS THEN ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRAL_BOUNDED_LE_CDF THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(x - y) / h < &0") MP_TAC THENL [ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [real_max, real_min] THEN REAL_ARITH_TAC], GEN_TAC THEN MATCH_MP_TAC TRAPEZOIDAL_LOWER_CONTINUOUS THEN ASM_REWRITE_TAC []]])

  let QUANTITATIVE_CDF_LOWER ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a <= b ==> c - b <= c - a")
    prove
      r"!p:A prob_space Y x h M CC BB e
      (nn:num) (a:num->real) (b:num->real) (freq:num->real).
      simple_rv p Y /\ &0 < h /\ &0 < M /\ &0 < CC /\ &0 < BB /\ &0 < e /\
      simple_expectation p (\z. Y z pow 2) <= CC /\
      (!y:real. abs(sum(0..nn) (\k. a k * cos(freq k * y) +
                                      b k * sin(freq k * y))) <= BB) /\
      (!y:real. abs(max (&0) (min (&1) ((x - y) / h))) <= BB) /\
      (!y:real. abs y <= M ==>
        abs(max (&0) (min (&1) ((x - y) / h)) -
            sum(0..nn) (\k. a k * cos(freq k * y) +
                             b k * sin(freq k * y))) < e / &6)
      ==> std_normal_cdf x - simple_cdf p Y x <=
          sum(0..nn)
            (\k. abs(a k) *
                 abs(simple_char_fn_re p Y (freq k) -
                     exp(--(freq k pow 2 / &2))) +
                 abs(b k) * abs(simple_char_fn_im p Y (freq k))) +
          (e / &6 + &2 * BB * CC / M pow 2) +
          (e / &6 + &2 * BB / M pow 2) +
          inv(sqrt(&2 * pi)) * h"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"g_low = \y:real. max (&0) (min (&1) ((x - y) / h))") THEN ABBREV_TAC (← q r"T' = \y:real. sum(0..nn) (\k. (a:num->real) k *
      cos((freq:num->real) k * y) + (b:num->real) k * sin(freq k * y))") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"std_normal_cdf x -
      simple_expectation (p:A prob_space)
        (\a:A. (g_low:real->real) ((Y:A->real) a))") THEN CONJ_TAC THENL [MATCH_MP_TAC r1 THEN EXPAND_TAC "g_low" THEN MATCH_MP_TAC SIMPLE_CDF_LOWER_TRAPEZOIDAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(simple_expectation (p:A prob_space) (\a:A. (g_low:real->real)
         ((Y:A->real) a)) -
           simple_expectation p (\a. (T':real->real) (Y a))) +
       abs(simple_expectation p (\a. T' (Y a)) -
           real_integral (:real) (\y. T' y * std_normal_density y)) +
       abs(real_integral (:real) (\y. T' y * std_normal_density y) -
           real_integral (:real) (\y. g_low y * std_normal_density y)) +
       (std_normal_cdf x -
        real_integral (:real) (\y. g_low y * std_normal_density y))") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(simple_expectation (p:A prob_space) (\a:A. (g_low:real->real)
        ((Y:A->real) a)) -
        simple_expectation p (\a. (T':real->real) (Y a))) <=
       e / &6 + &2 * BB * CC / M pow 2") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. (Y:A->real)"), (← q r"g_low:real->real"), (← q r"T':real->real"), (← q r"BB:real"), (← q r"CC:real"), (← q r"e:real"), (← q r"M:real")] SIMPLE_STEP_C_BOUND) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [EXPAND_TAC "g_low" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [EXPAND_TAC "T'" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN EXPAND_TAC "g_low" THEN EXPAND_TAC "T'" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], DISCH_THEN (MP_TAC o (SPEC (← q r"0"))) THEN SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(simple_expectation (p:A prob_space) (\a:A. (T':real->real)
        ((Y:A->real) a)) -
        real_integral (:real) (\y. T' y * std_normal_density y)) <=
       sum(0..nn)
         (\k. abs((a:num->real) k) *
              abs(simple_char_fn_re p Y ((freq:num->real) k) -
                  exp(--((freq k) pow 2 / &2))) +
              abs((b:num->real) k) * abs(simple_char_fn_im p Y (freq k)))") ASSUME_TAC THENL [EXPAND_TAC "T'" THEN MATCH_MP_TAC TRIG_POLY_EXPECTATION_DIFF_BOUND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(real_integral (:real) (\y. (T':real->real) y * std_normal_density y) -
        real_integral (:real) (\y. (g_low:real->real) y * std_normal_density y)) <=
       e / &6 + &2 * BB / M pow 2") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"g_low:real->real"), (← q r"T':real->real"), (← q r"BB:real"), (← q r"e:real"), (← q r"M:real"), (← q r"real_integral (:real) (\y:real. (T':real->real) y *
         std_normal_density y)")] STEP_D_BOUND) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN EXPAND_TAC "g_low" THEN MATCH_MP_TAC TRAPEZOIDAL_LOWER_CONTINUOUS THEN ASM_REWRITE_TAC [], EXPAND_TAC "g_low" THEN ASM_REWRITE_TAC [], EXPAND_TAC "T'" THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"y:real") THEN DISCH_TAC THEN EXPAND_TAC "g_low" THEN EXPAND_TAC "T'" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], EXPAND_TAC "T'" THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_INTEGRABLE THEN EXISTS_TAC (← q r"sum(0..nn) (\k. (a:num->real) k *
         exp(--((freq:num->real) k pow 2 / &2)))") THEN REWRITE_TAC [GAUSSIAN_INTEGRAL_TRIG_POLY]], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"std_normal_cdf x -
       real_integral (:real) (\y. (g_low:real->real) y * std_normal_density y) <=
       inv(sqrt(&2 * pi)) * h") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\y. (g_low:real->real) y * std_normal_density y) =
        (\y. max (&0) (min (&1) ((x - y) / h)) * std_normal_density y)") SUBST1_TAC THENL [EXPAND_TAC "g_low" THEN REFL_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"h:real")] GAUSSIAN_TRAPEZOIDAL_LOWER_BOUND) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"std_normal_cdf x - std_normal_cdf(x - h)") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"x - h:real"), (← q r"x:real")] STD_NORMAL_CDF_LIPSCHITZ) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_SUB_SUB2], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let LAPLACE_SIN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < x ==> ~(x = &0)")
    prove
      r"!v TT. &0 < v /\ &0 <= TT ==>
     ((\t. sin(t) * exp(--v * t)) has_real_integral
      (&1 - exp(--v * TT) * (cos TT + v * sin TT)) / (&1 + v pow 2))
     (real_interval[&0, TT])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(&1 + v pow 2 = &0)") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LTE_ADD THEN REWRITE_TAC [REAL_LT_01, REAL_LE_POW_2], ALL_TAC] THEN SUBGOAL_THEN (← q r"(&1 - exp(--v * TT) * (cos TT + v * sin TT)) / (&1 + v pow 2) =
       exp(--v * TT) * (--v * sin TT - cos TT) * inv(&1 + v pow 2) -
       exp(--v * &0) * (--v * sin(&0) - cos(&0)) * inv(&1 + v pow 2)") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_RZERO, REAL_NEG_0, SIN_0, COS_0, REAL_EXP_0, REAL_MUL_LZERO, REAL_SUB_RZERO, REAL_MUL_LID, real_div] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN UNDISCH_TAC (← q r"~(&1 + v pow 2 = &0)") THEN CONV_TAC REAL_FIELD)

  let EXP_INTEGRAL_REP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(t = &0) ==> --inv t * (--t * e) = e")
    let r2 ← REAL_FIELD (← q r"~(t = &0) ==>
     --inv t * e - --inv t * &1 = (&1 - e) / t")
    prove
      r"!s t. &0 <= s /\ &0 < t ==>
     ((\u. exp(--u * t)) has_real_integral ((&1 - exp(--s * t)) / t))
     (real_interval[&0, s])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~(t = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(&1 - exp(--s * t)) / t =
       (--inv(t)) * exp(--s * t) - (--inv(t)) * exp(--(&0) * t)") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_LZERO, REAL_NEG_0, REAL_EXP_0] THEN ASM_SIMP_TAC [r2], ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN SUBGOAL_THEN (← q r"exp(--x * t) = --inv(t) * (--t * exp(--x * t))") SUBST1_TAC THENL [ASM_SIMP_TAC [r1], ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC)

  let INTEGRAL_INV_ONE_PLUS_SQ ← prove
    r"!s. &0 <= s ==>
   ((\u. inv(&1 + u pow 2)) has_real_integral atn(s))
   (real_interval[&0, s])"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"atn(s) = atn(s) - atn(&0)") SUBST1_TAC THENL [REWRITE_TAC [ATN_0, REAL_SUB_RZERO], ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REWRITE_TAC [HAS_REAL_DERIVATIVE_ATN])

  let SIN_EXP_2D_CONTINUOUS ← prove
    r"(\z. lift(sin(drop(fstcart z)) * exp(--drop(sndcart z) * drop(fstcart z))))
     continuous_on (:real^(1,1)finite_sum)"
    (SUBGOAL_THEN (← q r"(\z:real^(1,1)finite_sum. lift(sin(drop(fstcart z)) *
       exp(--drop(sndcart z) * drop(fstcart z)))) =
     (\z. lift(((lift(sin(drop(fstcart z))):real^1) dot
                (lift(exp(--drop(sndcart z) * drop(fstcart z))):real^1))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, DOT_1, LIFT_COMPONENT, DIMINDEX_1, ARITH], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_DOT2 THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\z:real^(1,1)finite_sum. lift(sin(drop(fstcart z)))) =
      (lift o sin o drop) o (fstcart:real^(1,1)finite_sum->real^1)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_DEF], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC [LINEAR_FSTCART], MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real^1)") THEN REWRITE_TAC [SUBSET_UNIV, (← GSYM IMAGE_LIFT_UNIV), (← GSYM REAL_CONTINUOUS_ON), REAL_CONTINUOUS_ON_SIN]], SUBGOAL_THEN (← q r"(\z:real^(1,1)finite_sum.
        lift(exp(--drop(sndcart z) * drop(fstcart z)))) =
      (lift o exp o drop) o
      (\z:real^(1,1)finite_sum.
        lift(--drop(sndcart z) * drop(fstcart z)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_DEF, LIFT_DROP], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\z:real^(1,1)finite_sum.
         lift(--drop(sndcart z) * drop(fstcart z))) =
       (\z. --(lift((sndcart z:real^1) dot (fstcart z:real^1))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, DOT_1, DIMINDEX_1, ARITH, (← GSYM drop), (← GSYM LIFT_NEG), LIFT_EQ, REAL_MUL_LNEG], ALL_TAC] THEN MATCH_MP_TAC CONTINUOUS_ON_NEG THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_DOT2 THEN CONJ_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC [LINEAR_SNDCART, LINEAR_FSTCART], MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real^1)") THEN REWRITE_TAC [SUBSET_UNIV, (← GSYM IMAGE_LIFT_UNIV), (← GSYM REAL_CONTINUOUS_ON), REAL_CONTINUOUS_ON_EXP]]])

  let SIN_EXP_FUBINI ← prove
    r"!s TT. &0 <= s /\ &0 <= TT ==>
    integral (interval [lift (&0),lift TT])
      (\t. integral (interval [lift (&0),lift s])
             (\u. lift (sin (drop t) * exp (--drop u * drop t)))) =
    integral (interval [lift (&0),lift s])
      (\u. integral (interval [lift (&0),lift TT])
             (\t. lift (sin (drop t) * exp (--drop u * drop t))))"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\t u:real^1. lift(sin(drop t) * exp(--drop u * drop t))"), (← q r"lift(&0):real^1"), (← q r"lift TT:real^1"), (← q r"lift(&0):real^1"), (← q r"lift s:real^1")] INTEGRAL_SWAP_CONTINUOUS) THEN REWRITE_TAC [BETA_THM] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real^(1,1)finite_sum)") THEN REWRITE_TAC [SUBSET_UNIV, SIN_EXP_2D_CONTINUOUS])

  let LIFT_INTEGRAL_BRIDGE ← prove
    r"!f a b y. (f has_real_integral y) (real_interval[a,b]) ==>
    integral (interval[lift a, lift b]) (\x. lift(f(drop x))) = lift y"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [has_real_integral])) THEN REWRITE_TAC [o_DEF, IMAGE_LIFT_REAL_INTERVAL, LIFT_DROP])

  let INNER_INTEGRAL_U ← prove
    r"!s t. &0 <= s /\ &0 <= t ==>
    integral (interval [lift (&0),lift s])
      (\u. lift (sin t * exp (--drop u * t))) =
    lift (sin t * (&1 - exp (--s * t)) / t)"
    (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"t = &0") THENL [ASM_REWRITE_TAC [SIN_0, REAL_MUL_LZERO, REAL_EXP_0, REAL_MUL_RZERO, REAL_NEG_0, REAL_SUB_REFL, real_div, LIFT_NUM] THEN REWRITE_TAC [(← GSYM LIFT_NUM), INTEGRAL_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < t") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\u:real^1. lift (sin t * exp (--drop u * t))) =
     (\u. sin(t) % lift(exp(--drop u * t)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, (← GSYM LIFT_CMUL)], ALL_TAC] THEN SUBGOAL_THEN (← q r"integral (interval[lift(&0), lift s]) (\u:real^1. lift(exp(--drop u * t)))
     = lift((&1 - exp(--s * t)) / t)") ASSUME_TAC THENL [MATCH_MP_TAC LIFT_INTEGRAL_BRIDGE THEN MATCH_MP_TAC EXP_INTEGRAL_REP THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\u:real^1. lift(exp(--drop u * t))) integrable_on interval[lift(&0), lift s]") ASSUME_TAC THENL [REWRITE_TAC [integrable_on] THEN EXISTS_TAC (← q r"lift((&1 - exp(--s * t)) / t)") THEN MP_TAC (← SPECL [(← q r"s:real"), (← q r"t:real")] EXP_INTEGRAL_REP) THEN ASM_REWRITE_TAC [has_real_integral, o_DEF, IMAGE_LIFT_REAL_INTERVAL, LIFT_DROP], ALL_TAC] THEN ASM_SIMP_TAC [INTEGRAL_CMUL] THEN REWRITE_TAC [(← GSYM LIFT_CMUL)] THEN AP_TERM_TAC THEN ASM_REWRITE_TAC [])

  let INNER_INTEGRAL_T ← prove
    r"!u TT. &0 <= u /\ &0 <= TT ==>
    integral (interval [lift (&0),lift TT])
      (\t. lift (sin (drop t) * exp (--u * drop t))) =
    lift ((&1 - exp (--u * TT) * (cos TT + u * sin TT)) / (&1 + u pow 2))"
    (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"u = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_NEG_0, REAL_EXP_0, REAL_MUL_LID, REAL_MUL_RZERO, REAL_MUL_RID, REAL_ADD_RID] THEN CONV_TAC (ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC [REAL_DIV_1] THEN MATCH_MP_TAC LIFT_INTEGRAL_BRIDGE THEN SUBGOAL_THEN (← q r"&1 - cos TT = --cos TT - --cos(&0)") SUBST1_TAC THENL [REWRITE_TAC [COS_0] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < u") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC LIFT_INTEGRAL_BRIDGE THEN MATCH_MP_TAC LAPLACE_SIN THEN ASM_REWRITE_TAC [])

  let SINC_EXP_EQ ← prove
    r"!s t. sin(t) * (&1 - exp(--(s * t))) * inv(t) =
         (if t = &0 then &1 else sin(t) * inv(t)) * (&1 - exp(--(s * t)))"
    (REPEAT GEN_TAC THEN COND_CASES_TAC THENL [ASM_REWRITE_TAC [SIN_0, REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_NEG_0, REAL_EXP_0, REAL_SUB_REFL, REAL_MUL_LID], REWRITE_TAC [REAL_MUL_AC]])

  let LHS_INTEGRABLE ← prove
    r"!s TT. &0 <= s /\ &0 <= TT ==>
    (\t. sin t * (&1 - exp(--(s * t))) * inv t)
      real_integrable_on real_interval[&0,TT]"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_EQ THEN EXISTS_TAC (← q r"\t. (if t = &0 then &1 else sin t * inv t) *
                   (&1 - exp(--(s * t)))") THEN CONJ_TAC THENL [REWRITE_TAC [BETA_THM] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM SINC_EXP_EQ)], MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM real_div), SINC_CONTINUOUS], MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_EXP]]]])

  let RHS_INTEGRABLE ← prove
    r"!s TT. &0 <= s /\ &0 <= TT ==>
    (\u. (&1 - exp(--u * TT) * (cos TT + u * sin TT)) / (&1 + u pow 2))
      real_integrable_on real_interval[&0,s]"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN SUBGOAL_THEN (← q r"(--) = (\x:real. --x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_CONST]], REWRITE_TAC [REAL_CONTINUOUS_ON_EXP]], MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST]], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"u:real") REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC])

  let SINC_INTEGRAL_IDENTITY ← prove
    r"!s TT. &0 <= s /\ &0 < TT ==>
    real_integral (real_interval[&0,TT])
      (\t. sin t * (&1 - exp(--(s * t))) * inv t) =
    real_integral (real_interval[&0,s])
      (\u. (&1 - exp(--u * TT) * (cos TT + u * sin TT)) / (&1 + u pow 2))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 <= TT") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\t. sin t * (&1 - exp(--(s * t))) * inv t)
    real_integrable_on real_interval[&0,TT]") ASSUME_TAC THENL [MATCH_MP_TAC LHS_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\u. (&1 - exp(--u * TT) * (cos TT + u * sin TT)) /
    (&1 + u pow 2)) real_integrable_on real_interval[&0,s]") ASSUME_TAC THENL [MATCH_MP_TAC RHS_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [REAL_INTEGRAL, IMAGE_LIFT_REAL_INTERVAL] THEN REWRITE_TAC [o_DEF] THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"integral (interval [lift (&0),lift TT])
       (\x. lift (sin (drop x) * (&1 - exp (--(s * drop x))) * inv (drop x))) =
     integral (interval [lift (&0),lift TT])
       (\t. integral (interval [lift (&0),lift s])
              (\u. lift (sin (drop t) * exp (--drop u * drop t))))") SUBST1_TAC THENL [MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC [BETA_THM] THEN X_GEN_TAC (← q r"t:real^1") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"s:real"), (← q r"drop(t:real^1)")] INNER_INTEGRAL_U) THEN SUBGOAL_THEN (← q r"&0 <= s /\ &0 <= drop t") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"t IN interval [lift (&0),lift TT]") THEN REWRITE_TAC [IN_INTERVAL, DIMINDEX_1, FORALL_1, (← GSYM drop), LIFT_DROP] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN AP_TERM_TAC THEN REWRITE_TAC [real_div, REAL_MUL_LNEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"integral (interval [lift (&0),lift TT])
       (\t. integral (interval [lift (&0),lift s])
              (\u. lift (sin (drop t) * exp (--drop u * drop t)))) =
     integral (interval [lift (&0),lift s])
       (\u. integral (interval [lift (&0),lift TT])
              (\t. lift (sin (drop t) * exp (--drop u * drop t))))") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"s:real"), (← q r"TT:real")] SIN_EXP_FUBINI) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRAL_EQ THEN REWRITE_TAC [BETA_THM] THEN X_GEN_TAC (← q r"u:real^1") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"drop(u:real^1)"), (← q r"TT:real")] INNER_INTEGRAL_T) THEN SUBGOAL_THEN (← q r"&0 <= drop u") ASSUME_TAC THENL [UNDISCH_TAC (← q r"u IN interval [lift (&0),lift s]") THEN REWRITE_TAC [IN_INTERVAL, DIMINDEX_1, FORALL_1, (← GSYM drop), LIFT_DROP] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [])

  let SINC_INTEGRAL_SPLIT ← prove
    r"!s TT. &0 <= s /\ &0 <= TT ==>
    real_integral (real_interval[&0,s])
      (\u. (&1 - exp(--u * TT) * (cos TT + u * sin TT)) / (&1 + u pow 2)) =
    atn(s) -
    real_integral (real_interval[&0,s])
      (\u. exp(--u * TT) * (cos TT + u * sin TT) / (&1 + u pow 2))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!u. (&1 - exp(--u * TT) * (cos TT + u * sin TT)) / (&1 + u pow 2) =
         inv(&1 + u pow 2) -
         exp(--u * TT) * (cos TT + u * sin TT) / (&1 + u pow 2)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [real_div, REAL_SUB_RDISTRIB, REAL_MUL_LID] THEN REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\u. inv(&1 + u pow 2)) real_integrable_on
    real_interval[&0,s]") ASSUME_TAC THENL [REWRITE_TAC [real_integrable_on] THEN EXISTS_TAC (← q r"atn(s)") THEN MATCH_MP_TAC INTEGRAL_INV_ONE_PLUS_SQ THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\u. exp(--u * TT) * (cos TT + u * sin TT) / (&1 + u pow 2))
       real_integrable_on real_interval[&0,s]") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN SUBGOAL_THEN (← q r"(--) = (\x:real. --x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_CONST]], REWRITE_TAC [REAL_CONTINUOUS_ON_EXP]], MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST], SUBGOAL_THEN (← q r"(\u:real. inv (&1 + u pow 2)) =
       (\u. inv((\u. &1 + u pow 2) u))") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN REWRITE_TAC [real_differentiable] THEN EXISTS_TAC (← q r"--(&2 * u) / (&1 + u pow 2) pow 2") THEN REAL_DIFF_TAC THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"&0 < &1 + u pow 2") MP_TAC THENL [MATCH_MP_TAC REAL_LTE_ADD THEN REWRITE_TAC [REAL_LT_01, REAL_LE_POW_2], REAL_ARITH_TAC], CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_POW_1] THEN REAL_ARITH_TAC]]], ALL_TAC] THEN ASM_SIMP_TAC [REAL_INTEGRAL_SUB] THEN AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC INTEGRAL_INV_ONE_PLUS_SQ THEN ASM_REWRITE_TAC [])

  let SINC_INV_INTEGRABLE ← prove
    r"!TT. &0 < TT ==>
   (\t. sin t * inv t) real_integrable_on real_interval[&0,TT]"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"\t:real. if t = &0 then &1 else sin t / t"), (← q r"\t:real. sin t * inv t"), (← q r"{&0:real}"), (← q r"real_interval[&0,TT]")] REAL_INTEGRABLE_SPIKE) THEN ANTS_TAC THENL [REWRITE_TAC [REAL_NEGLIGIBLE_SING] THEN X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_DIFF, IN_SING] THEN STRIP_TAC THEN ASM_REWRITE_TAC [real_div], DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SINC_INTEGRABLE THEN ASM_REAL_ARITH_TAC])

  let SINC_EXP_DECAY_INTEGRABLE ← prove
    r"!TT. &0 < TT ==>
   (\t. sin t * exp(--(TT * t)) * inv t) real_integrable_on
   real_interval[&0,TT]"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"\t:real. (if t = &0 then &1 else sin t / t) *
                 exp(--(TT * t))"), (← q r"\t:real. sin t * exp(--(TT * t)) * inv t"), (← q r"{&0:real}"), (← q r"real_interval[&0,TT]")] REAL_INTEGRABLE_SPIKE) THEN ANTS_TAC THENL [REWRITE_TAC [REAL_NEGLIGIBLE_SING] THEN X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_DIFF, IN_SING] THEN STRIP_TAC THEN ASM_REWRITE_TAC [real_div] THEN REAL_ARITH_TAC, DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [REWRITE_TAC [SINC_CONTINUOUS], MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST, REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_EXP]]]])

  let SINC_DECOMPOSITION ← prove
    r"!TT. &0 < TT ==>
   real_integral (real_interval[&0,TT]) (\t. sin t * inv t) =
   real_integral (real_interval[&0,TT])
     (\t. sin t * (&1 - exp(--(TT * t))) * inv t) +
   real_integral (real_interval[&0,TT])
     (\t. sin t * exp(--(TT * t)) * inv t)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\t. sin t * inv t) =
     (\t. (sin t * (&1 - exp(--(TT * t))) * inv t) +
          (sin t * exp(--(TT * t)) * inv t))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"t:real") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRAL_ADD THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\t. sin t * (&1 - exp(--(TT * t))) * inv t) =
       (\t. sin t * inv t - sin t * exp(--(TT * t)) * inv t)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"t:real") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC SINC_INV_INTEGRABLE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SINC_EXP_DECAY_INTEGRABLE THEN ASM_REWRITE_TAC []]], MATCH_MP_TAC SINC_EXP_DECAY_INTEGRABLE THEN ASM_REWRITE_TAC []]])

  let EXP_DECAY_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"--a - --(&1) = &1 - a")
    prove
      r"!TT. &0 < TT ==>
     ((\t. exp(--(TT * t))) has_real_integral
      inv TT * (&1 - exp(--(TT * TT)))) (real_interval[&0,TT])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"((\x. TT * exp(--(TT * x))) has_real_integral
        (&1 - exp(--(TT * TT)))) (real_interval[&0,TT])") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"\x:real. --exp(--(TT * x))"), (← q r"\x:real. TT * exp(--(TT * x))"), (← q r"&0"), (← q r"TT:real")] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_RZERO, REAL_NEG_0, REAL_EXP_0] THEN REWRITE_TAC [r1]], MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC (← q r"\x:real. inv TT * (TT * exp(--(TT * x)))") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN SUBGOAL_THEN (← q r"inv TT * TT = &1") SUBST1_TAC THENL [MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_LID]], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC []]])

  let SINC_EXP_DECAY_BOUND ← prove
    r"!TT. &0 < TT ==>
   abs(real_integral (real_interval[&0,TT])
       (\t. sin t * exp(--(TT * t)) * inv t)) <= inv TT"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_integral (real_interval[&0,TT])
    (\t. exp(--(TT * t)))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN BETA_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC SINC_EXP_DECAY_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST, REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_EXP]], X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"sin x * exp(--(TT * x)) * inv x =
                  (sin x * inv x) * exp(--(TT * x))") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_EXP] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_LID)] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS, REAL_EXP_POS_LE, REAL_LE_REFL] THEN REWRITE_TAC [(← GSYM REAL_ABS_MUL)] THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_POS], ALL_TAC] THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [SIN_0, REAL_MUL_LZERO, REAL_ABS_NUM, REAL_POS], MP_TAC (← SPEC (← q r"x:real") SINC_BOUND) THEN ASM_REWRITE_TAC [real_div]]], SUBGOAL_THEN (← q r"real_integral (real_interval[&0,TT]) (\t. exp(--(TT * t))) =
      inv TT * (&1 - exp(--(TT * TT)))") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC EXP_DECAY_INTEGRAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"(--(TT * TT)):real") REAL_EXP_POS_LE) THEN REAL_ARITH_TAC]])

  let ATN_PI2_BOUND ← prove
    r"!TT. &0 < TT ==> abs(atn TT - pi / &2) <= inv TT"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"TT:real") ATN_INV) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"atn TT - pi / &2 = --(atn(inv TT))") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_NEG] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(inv TT)") THEN REWRITE_TAC [ATN_ABS_LE_X] THEN REWRITE_TAC [REAL_ABS_INV] THEN SUBGOAL_THEN (← q r"abs TT = TT") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_REFL]])

  -- @@RETURN BEGIN
  return { TRAPEZOIDAL_LOWER_CONTINUOUS, SIMPLE_CDF_LOWER_TRAPEZOIDAL,
           GAUSSIAN_TRAPEZOIDAL_LOWER_BOUND, QUANTITATIVE_CDF_LOWER, LAPLACE_SIN,
           EXP_INTEGRAL_REP, INTEGRAL_INV_ONE_PLUS_SQ, SIN_EXP_2D_CONTINUOUS,
           SIN_EXP_FUBINI, LIFT_INTEGRAL_BRIDGE, INNER_INTEGRAL_U, INNER_INTEGRAL_T,
           SINC_EXP_EQ, LHS_INTEGRABLE, RHS_INTEGRABLE, SINC_INTEGRAL_IDENTITY,
           SINC_INTEGRAL_SPLIT, SINC_INV_INTEGRABLE, SINC_EXP_DECAY_INTEGRABLE,
           SINC_DECOMPOSITION, EXP_DECAY_INTEGRAL, SINC_EXP_DECAY_BOUND, ATN_PI2_BOUND }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 15614 to 16315           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions23 where
  -- @@FIELDS
  ERROR_INTEGRAL_BOUND : thm
  SINC_INTEGRAL_BOUND : thm
  DIRICHLET_INTEGRAL : thm
  DIRICHLET_TAIL_BOUND : thm
  SIN_SQUARED_IBP : thm
  SIN2X_INV_X_SUBSTITUTION : thm
  SINC_SQUARED_CONTINUOUS : thm
  SINC_SQUARED_LE_ONE : thm
  SINC_LE_ONE : thm
  SIN_SQUARED_INV_LE : thm
  SINC_MUL_INTEGRABLE : thm
  SINC_SQUARED_INTEGRABLE : thm
  SINC_SQUARED_IDENTITY : thm
  SINC_SQUARED_INTEGRAL_BOUND : thm
  SINC_SQUARED_INTEGRAL : thm
  fejer_kernel_real : thm
  FEJER_KERNEL_REAL_POS : thm
  FEJER_KERNEL_REAL_TAIL_BOUND : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions23 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions21 : CharacteristicFunctions21) (BCharacteristicFunctions22 : CharacteristicFunctions22) :
    ExceptT String IO CharacteristicFunctions23 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_REAL_ARITH_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD,
        new_definition, .. } := D
  let { ARITH, COS_BOUND, FUN_EQ_THM, HAS_REAL_DERIVATIVE_ATREAL_WITHIN,
        HAS_REAL_DERIVATIVE_INV_BASIC, HAS_REAL_DERIVATIVE_NEG,
        HAS_REAL_DERIVATIVE_POW_ATREAL, HAS_REAL_DERIVATIVE_SIN,
        HAS_REAL_INTEGRAL_AFFINITY, HAS_REAL_INTEGRAL_BOUND, HAS_REAL_INTEGRAL_LMUL,
        HAS_REAL_INTEGRAL_NEG, .. } := D.core1
  let { IMAGE_AFFINITY_REAL_INTERVAL, IMP_CONJ, IN_DIFF, IN_REAL_INTERVAL, IN_SING,
        PI_POS, REALLIM_AT_POSINFINITY, .. } := D.core2
  let { REAL_ABS_DIV, REAL_ABS_EXP, REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ABS_POW, REAL_ABS_REFL, REAL_ABS_SIN_BOUND_LE,
        REAL_ABS_TRIANGLE, REAL_ADD_RID, REAL_CONTINUOUS_ON_ADD,
        REAL_CONTINUOUS_ON_COMPOSE, REAL_CONTINUOUS_ON_CONST, REAL_CONTINUOUS_ON_EQ,
        REAL_CONTINUOUS_ON_EXP, REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_INV,
        REAL_CONTINUOUS_ON_LMUL, REAL_CONTINUOUS_ON_MUL, REAL_CONTINUOUS_ON_NEG,
        REAL_CONTINUOUS_ON_POW, REAL_CONTINUOUS_ON_SIN, REAL_CONTINUOUS_ON_SUBSET,
        REAL_EXP_POS_LE, REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRABLE_INTEGRAL,
        REAL_INTEGRABLE_ON_EMPTY, REAL_INTEGRABLE_SPIKE,
        REAL_INTEGRAL_ABS_BOUND_INTEGRAL, REAL_INTEGRAL_COMBINE, REAL_INTEGRAL_LMUL, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_INTEGRATION_BY_PARTS_SIMPLE, REAL_INTERVAL_EQ_EMPTY,
        REAL_INV_0, REAL_INV_INV, REAL_INV_MUL, REAL_LET_TRANS, REAL_LE_01,
        REAL_LE_ADD2, REAL_LE_DIV, REAL_LE_INV, REAL_LE_INV2, REAL_LE_INV_EQ,
        REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_MUL2, REAL_LE_POW_2,
        REAL_LE_RDIV_EQ, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LTE_TRANS,
        REAL_LT_IMP_LE, REAL_LT_LDIV_EQ, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LNEG,
        REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RINV, REAL_MUL_RZERO, REAL_MUL_SYM,
        REAL_NEGLIGIBLE_SING, REAL_NEG_NEG, REAL_NOT_LT, REAL_POS, REAL_POW2_ABS,
        REAL_POW_1, REAL_POW_1_LE, REAL_POW_2, REAL_POW_INV, REAL_POW_LE2,
        REAL_POW_MUL, REAL_POW_ZERO, REAL_SUB_RZERO, .. } := D.core4
  let { SIN_0, SIN_BOUND, SIN_DOUBLE, SUBSET_UNIV, o_DEF, o_THM, real_div, real_ge, .. } := D.core5
  let { SINC_CONTINUOUS, .. } := BCharacteristicFunctions21
  let { ATN_PI2_BOUND, EXP_DECAY_INTEGRAL, SINC_DECOMPOSITION, SINC_EXP_DECAY_BOUND,
        SINC_INTEGRAL_IDENTITY, SINC_INTEGRAL_SPLIT, SINC_INV_INTEGRABLE, .. } := BCharacteristicFunctions22
  -- @@SCOPE END

  let ERROR_INTEGRAL_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < &2")
    let r2 ← REAL_ARITH (← q r"&0 <= u ==> abs u = u")
    let r3 ← REAL_ARITH (← q r"x * y = y * x:real")
    prove
      r"!TT. &0 < TT ==>
     abs(real_integral (real_interval[&0,TT])
         (\u. exp(--u * TT) * (cos TT + u * sin TT) / (&1 + u pow 2)))
     <= &3 / &2 * inv TT"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_integral (real_interval[&0,TT])
      (\u. &3 / &2 * exp(--(TT * u)))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_ABS_BOUND_INTEGRAL THEN BETA_TAC THEN SUBGOAL_THEN (← q r"(\u. exp(--u * TT) * (cos TT + u * sin TT) / (&1 + u pow 2))
        real_integrable_on real_interval[&0,TT]") (fun th => REWRITE_TAC [th]) THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN SUBGOAL_THEN (← q r"(--) = (\x:real. --x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_EXP]], REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST], MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"u:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC]]], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST], REWRITE_TAC [REAL_CONTINUOUS_ON_EXP]], X_GEN_TAC (← q r"u:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN REWRITE_TAC [REAL_MUL_LNEG, r3] THEN REWRITE_TAC [real_div, REAL_ABS_MUL, REAL_ABS_EXP] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_EXP_POS_LE] THEN REWRITE_TAC [(← GSYM REAL_ABS_MUL)] THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"&0 < &1 + u pow 2") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"u:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(inv(&1 + u pow 2)) = inv(&1 + u pow 2)") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(&1 + u) * inv(&1 + u pow 2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(cos TT) + abs(u * sin TT)") THEN REWRITE_TAC [REAL_ABS_TRIANGLE] THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MP_TAC (← SPEC (← q r"TT:real") COS_BOUND) THEN REAL_ARITH_TAC, GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_SIMP_TAC [r2] THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_POS], ALL_TAC] THEN MP_TAC (← SPEC (← q r"TT:real") SIN_BOUND) THEN REAL_ARITH_TAC], REWRITE_TAC [(← GSYM real_div)] THEN SUBGOAL_THEN (← q r"&0 < &1 + u pow 2") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"u:real") REAL_LE_POW_2) THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN SUBGOAL_THEN (← q r"&3 / &2 * (&1 + u pow 2) = &3 * (&1 + u pow 2) / &2") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_MUL_ASSOC], ALL_TAC] THEN SIMP_TAC [REAL_LE_RDIV_EQ, r1] THEN MP_TAC (← SPEC (← q r"u - &1 / &3") REAL_LE_POW_2) THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC]], SUBGOAL_THEN (← q r"(\t. exp(--(TT * t))) real_integrable_on real_interval[&0,TT]") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC (← REWRITE_RULE [o_DEF] REAL_CONTINUOUS_ON_COMPOSE) THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_CONST], REWRITE_TAC [REAL_CONTINUOUS_ON_EXP]], ALL_TAC] THEN ASM_SIMP_TAC [REAL_INTEGRAL_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[&0,TT]) (\t. exp(--(TT * t))) =
        inv TT * (&1 - exp(--(TT * TT)))") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC EXP_DECAY_INTEGRAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"(--(TT * TT)):real") REAL_EXP_POS_LE) THEN REAL_ARITH_TAC]])

  let SINC_INTEGRAL_BOUND ← prove
    r"!TT. &0 < TT ==>
   abs(real_integral (real_interval[&0,TT]) (\t. sin t * inv t) - pi / &2)
   <= &4 * inv TT"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"TT:real") SINC_DECOMPOSITION) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"TT:real"), (← q r"TT:real")] SINC_INTEGRAL_IDENTITY) THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"TT:real"), (← q r"TT:real")] SINC_INTEGRAL_SPLIT) THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(atn TT - pi / &2) +
   abs(real_integral (real_interval[&0,TT])
       (\u. exp(--u * TT) * (cos TT + u * sin TT) / (&1 + u pow 2))) +
   abs(real_integral (real_interval[&0,TT])
       (\t. sin t * exp(--(TT * t)) * inv t))") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv TT + &3 / &2 * inv TT + inv TT") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MATCH_MP_TAC ATN_PI2_BOUND THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MATCH_MP_TAC ERROR_INTEGRAL_BOUND THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SINC_EXP_DECAY_BOUND THEN ASM_REWRITE_TAC []]], SUBGOAL_THEN (← q r"&0 <= inv TT") MP_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]])

  let DIRICHLET_INTEGRAL ← prove
    r"((\TT. real_integral (real_interval[&0,TT]) (\t. sin t * inv t))
   ---> pi / &2) at_posinfinity"
    (REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"&4 * inv e + &1") THEN X_GEN_TAC (← q r"TT:real") THEN REWRITE_TAC [real_ge] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < TT") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&4 * inv e + &1") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&0 + &1") THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_ADD2 THEN REWRITE_TAC [REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC]], ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&4 * inv TT") THEN CONJ_TAC THENL [MATCH_MP_TAC SINC_INTEGRAL_BOUND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&4 < e * TT") MP_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"e * (&4 * inv e + &1)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"e * (&4 * inv e + &1) = &4 + e") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"e * inv e = &1") MP_TAC THENL [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], ASM_REAL_ARITH_TAC], MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC], DISCH_TAC THEN SUBGOAL_THEN (← q r"&4 * inv TT = &4 / TT") SUBST1_TAC THENL [REWRITE_TAC [real_div], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []])

  let DIRICHLET_TAIL_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a + b:real = c ==> c - a = b")
    prove
      r"!TT B. &0 < TT /\ TT <= B ==>
     abs(real_integral (real_interval[TT,B]) (\t. sin t * inv t)) <=
     &8 * inv TT"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < B") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\t:real. sin t * inv t) real_integrable_on
      real_interval[&0,B]") ASSUME_TAC THENL [MATCH_MP_TAC SINC_INV_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[TT,B]) (\t. sin t * inv t) =
       real_integral (real_interval[&0,B]) (\t. sin t * inv t) -
       real_integral (real_interval[&0,TT]) (\t. sin t * inv t)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(real_integral (real_interval[&0,B]) (\t. sin t * inv t) -
                    pi / &2) +
                abs(real_integral (real_interval[&0,TT]) (\t. sin t * inv t) -
                    pi / &2)") THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&4 * inv B + &4 * inv TT") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MATCH_MP_TAC SINC_INTEGRAL_BOUND THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SINC_INTEGRAL_BOUND THEN ASM_REWRITE_TAC []], SUBGOAL_THEN (← q r"&4 * inv B <= &4 * inv TT") MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], REAL_ARITH_TAC]]])

  let SIN_SQUARED_IBP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"2 - 1 = 1")
    prove
      r"!a b. &0 < a /\ a <= b ==>
     ((\x. sin(x) pow 2 * inv(x pow 2)) has_real_integral
      (sin(a) pow 2 * inv(a) - sin(b) pow 2 * inv(b) +
       real_integral (real_interval[a,b]) (\x. sin(&2 * x) * inv(x))))
     (real_interval[a,b])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:real. sin(&2 * x) * inv x) real_integrable_on real_interval[a,b]") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:real. sin(&2 * x)) = sin o (\x. &2 * x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, o_THM], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_SIN]], SUBGOAL_THEN (← q r"(inv:real->real) = (\x. inv((\x. x) x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID] THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:real. sin x pow 2 * inv(x pow 2)) = (\x. inv(x pow 2) * sin x pow 2)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_INTEGRATION_BY_PARTS_SIMPLE THEN EXISTS_TAC (← q r"\x:real. --(inv x)") THEN EXISTS_TAC (← q r"\x:real. sin(&2 * x)") THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN MP_TAC (← SPEC (← q r"x:real") HAS_REAL_DERIVATIVE_INV_BASIC) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (MATCH_MP HAS_REAL_DERIVATIVE_NEG)) THEN REWRITE_TAC [REAL_NEG_NEG], MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN SUBGOAL_THEN (← q r"sin(&2 * x) = &2 * sin x pow 1 * cos x") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_1, SIN_DOUBLE] THEN REAL_ARITH_TAC, MP_TAC (← SPECL [(← q r"sin"), (← q r"cos x"), (← q r"x:real"), (← q r"2")] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN REWRITE_TAC [r1, HAS_REAL_DERIVATIVE_SIN] THEN SIMP_TAC []]], SUBGOAL_THEN (← q r"--inv b * sin b pow 2 - --inv a * sin a pow 2 -
        (sin a pow 2 * inv a - sin b pow 2 * inv b +
         real_integral (real_interval [a,b]) (\x. sin (&2 * x) * inv x)) =
        --(real_integral (real_interval [a,b]) (\x. sin (&2 * x) * inv x))") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:real. --inv x * sin(&2 * x)) = (\x. --((\x. sin(&2 * x) * inv x) x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_NEG THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC []])

  let SIN2X_INV_X_SUBSTITUTION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(x = &0) ==> inv(&2 * x) * &2 = inv x")
    prove
      r"!a b. &0 < a /\ a <= b ==>
     ((\x. sin(&2 * x) * inv x) has_real_integral
      real_integral (real_interval[&2 * a, &2 * b]) (\t. sin t * inv t))
     (real_interval[a,b])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\t:real. sin t * inv t) real_integrable_on
                  real_interval[&2*a, &2*b]") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_ON_SIN], SUBGOAL_THEN (← q r"(inv:real->real) = (\x. inv((\x. x) x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_INV THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID, IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:real. sin(&2 * x) * inv x = (sin(&2 * x) * inv(&2 * x)) * &2") (fun th => REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:real") THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_INV_0, REAL_MUL_LZERO], SUBGOAL_THEN (← q r"inv(&2 * x) * &2 = inv x") (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM REAL_MUL_ASSOC), th])) THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\t:real. sin t * inv t"), (← q r"real_integral (real_interval [&2 * a, &2 * b]) (\t:real. sin t * inv t)"), (← q r"&2 * a"), (← q r"&2 * b"), (← q r"&2"), (← q r"&0")] HAS_REAL_INTEGRAL_AFFINITY) THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_SUB_RZERO, REAL_ABS_NUM, REAL_INV_INV, REAL_ADD_RID] THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (\x. inv (&2) * x) (real_interval [&2 * a, &2 * b]) =
       real_interval[a, b]") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\x:real. inv(&2) * x) = (\x. inv(&2) * x + &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_ADD_RID], ALL_TAC] THEN REWRITE_TAC [IMAGE_AFFINITY_REAL_INTERVAL] THEN COND_CASES_TAC THENL [SUBGOAL_THEN (← q r"F") (fun th => REWRITE_TAC [th]) THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REAL_INTERVAL_EQ_EMPTY])) THEN ASM_REAL_ARITH_TAC, COND_CASES_TAC THENL [AP_TERM_TAC THEN SUBGOAL_THEN (← q r"inv(&2) * (&2 * a) + &0 = a /\
                     inv(&2) * (&2 * b) + &0 = b") (fun th => REWRITE_TAC [th]) THEN CONJ_TAC THEN CONV_TAC REAL_FIELD, SUBGOAL_THEN (← q r"F") (fun th => REWRITE_TAC [th]) THEN FIRST_X_ASSUM MP_TAC THEN REAL_ARITH_TAC]], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"real_integral (real_interval [&2 * a,&2 * b]) (\t:real. sin t * inv t) =
       &2 * (inv(&2) * real_integral (real_interval [&2 * a,&2 * b])
              (\t. sin t * inv t))") SUBST1_TAC THENL [CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:real. (sin(&2 * x) * inv(&2 * x)) * &2) =
       (\x. &2 * (sin(&2 * x) * inv(&2 * x)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC []])

  let SINC_SQUARED_CONTINUOUS ← prove
    r"!s. (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2))
       real_continuous_on s"
    (GEN_TAC THEN SUBGOAL_THEN (← q r"(\x:real. (if x = &0 then &1 else sin x / x) *
               (if x = &0 then &1 else sin x / x))
     real_continuous_on s") MP_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC [SINC_CONTINUOUS], ALL_TAC] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] REAL_CONTINUOUS_ON_EQ) THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [real_div, (← GSYM REAL_MUL_ASSOC)] THEN REWRITE_TAC [REAL_POW_2, REAL_INV_MUL] THEN REAL_ARITH_TAC)

  let SINC_SQUARED_LE_ONE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"~(x = &0) ==> &0 < abs x")
    prove
      r"!x. abs(sin x pow 2 * inv(x pow 2)) <= &1"
      (GEN_TAC THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [SIN_0, REAL_POW_ZERO, ARITH, REAL_MUL_LZERO, REAL_ABS_NUM, REAL_LE_01], REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_POW] THEN SUBGOAL_THEN (← q r"abs(sin x) pow 2 * inv(abs x pow 2) =
                   (abs(sin x) * inv(abs x)) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_MUL, REAL_POW_INV], ALL_TAC] THEN MATCH_MP_TAC REAL_POW_1_LE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_POS], MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC [REAL_ABS_POS]], REWRITE_TAC [(← GSYM real_div), REAL_ABS_DIV] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ, r1] THEN REWRITE_TAC [REAL_MUL_LID, REAL_ABS_SIN_BOUND_LE]]])

  let SINC_LE_ONE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"~(t = &0) ==> &0 < abs t")
    prove
      r"!t. abs(sin t * inv t) <= &1"
      (GEN_TAC THEN ASM_CASES_TAC (← q r"t = &0") THENL [ASM_REWRITE_TAC [SIN_0, REAL_MUL_LZERO, REAL_ABS_NUM, REAL_LE_01], REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV] THEN REWRITE_TAC [(← GSYM real_div), REAL_ABS_DIV] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ, r1] THEN REWRITE_TAC [REAL_MUL_LID, REAL_ABS_SIN_BOUND_LE]])

  let SIN_SQUARED_INV_LE ← prove
    r"!a. &0 < a ==> abs(sin a pow 2 * inv a) <= a"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs(sin a pow 2 * inv a) = sin a pow 2 * inv a") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_POW_2], MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], ASM_SIMP_TAC [(← GSYM real_div), REAL_LE_LDIV_EQ] THEN REWRITE_TAC [(← GSYM REAL_POW_2)] THEN SUBGOAL_THEN (← q r"sin a pow 2 = abs(sin a) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW2_ABS], ALL_TAC] THEN SUBGOAL_THEN (← q r"a pow 2 = abs a pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW2_ABS], ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC [REAL_ABS_POS, REAL_ABS_SIN_BOUND_LE]])

  let SINC_MUL_INTEGRABLE ← prove
    r"!TT. &0 <= TT ==>
   (\t. sin t * inv t) real_integrable_on real_interval[&0,TT]"
    (GEN_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"(\t. if t = &0 then &1 else sin t * inv t)"), (← q r"(\t:real. sin t * inv t)"), (← q r"{&0:real}"), (← q r"real_interval[&0,TT]")] (← REWRITE_RULE [IMP_CONJ] REAL_INTEGRABLE_SPIKE)) THEN ANTS_TAC THENL [REWRITE_TAC [REAL_NEGLIGIBLE_SING], ALL_TAC] THEN ANTS_TAC THENL [REWRITE_TAC [IN_DIFF, IN_SING] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN SUBGOAL_THEN (← q r"(\t:real. if t = &0 then &1 else sin t * inv t) =
                (\t. if t = &0 then &1 else sin t / t)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV, SINC_CONTINUOUS])

  let SINC_SQUARED_INTEGRABLE ← prove
    r"!TT. (\x. sin(x) pow 2 * inv(x pow 2)) real_integrable_on
        real_interval[&0,TT]"
    (GEN_TAC THEN ASM_CASES_TAC (← q r"TT < &0") THENL [SUBGOAL_THEN (← q r"real_interval[&0,TT] = {}") SUBST1_TAC THENL [REWRITE_TAC [REAL_INTERVAL_EQ_EMPTY] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_INTEGRABLE_ON_EMPTY]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"(\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2))"), (← q r"(\x. sin x pow 2 * inv(x pow 2))"), (← q r"{&0:real}"), (← q r"real_interval[&0,TT]")] (← REWRITE_RULE [IMP_CONJ] REAL_INTEGRABLE_SPIKE)) THEN ANTS_TAC THENL [REWRITE_TAC [REAL_NEGLIGIBLE_SING], ALL_TAC] THEN ANTS_TAC THENL [REWRITE_TAC [IN_DIFF, IN_SING] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV, SINC_SQUARED_CONTINUOUS])

  let SINC_SQUARED_IDENTITY ← do
    -- every quotation and rule built with the tactics, in OCaml's order
    let q1 ← q r"&0 < a ==> &0 <= &2 * a"
    let r2 ← REAL_ARITH q1
    let q3 ← q r"&1"
    let q4 ← q r"real_integral (real_interval[&0,&2*a]) (\t. sin t * inv t)"
    let q5 ← q r"&2 * a"
    let q6 ← q r"&0"
    let q7 ← q r"\t:real. sin t * inv t"
    let v8 ← ISPECL [q7, q6, q5, q4, q3] HAS_REAL_INTEGRAL_BOUND
    let q9 ← q r"&1 * (&2 * a - &0)"
    let q10 ← q r"&1"
    let q11 ← q r"real_integral (real_interval[&0,a]) (\x. sin x pow 2 * inv(x pow 2))"
    let q12 ← q r"a:real"
    let q13 ← q r"&0"
    let q14 ← q r"\x:real. sin x pow 2 * inv(x pow 2)"
    let v15 ← ISPECL [q14, q13, q12, q11, q10] HAS_REAL_INTEGRAL_BOUND
    let q16 ← q r"&1 * (a - &0)"
    let q17 ← q r"abs x <= a /\ abs y <= a /\ abs z <= &2 * a
     ==> abs(x + y - z) <= &4 * a"
    let r18 ← REAL_ARITH q17
    let q19 ← q r"real_integral (real_interval [&0,a]) (\x. sin x pow 2 * inv(x pow 2)) +
     sin a pow 2 * inv a +
     real_integral (real_interval [&2*a,&2*TT]) (\t. sin t * inv t) -
     (real_integral (real_interval [&0,&2*a]) (\t. sin t * inv t) +
      real_integral (real_interval [&2*a,&2*TT]) (\t. sin t * inv t)) =
     real_integral (real_interval [&0,a]) (\x. sin x pow 2 * inv(x pow 2)) +
     sin a pow 2 * inv a -
     real_integral (real_interval [&0,&2*a]) (\t. sin t * inv t)"
    let q20 ← q r"real_integral (real_interval[&0, &2 * TT]) (\t. sin t * inv t) =
     real_integral (real_interval[&0, &2 * a]) (\t. sin t * inv t) +
     real_integral (real_interval[&2 * a, &2 * TT]) (\t. sin t * inv t)"
    let q21 ← q r"(\t:real. sin t * inv t) real_integrable_on real_interval[&0, &2 * TT]"
    let q22 ← q r"(real_integral (real_interval [&0,a]) (\x. sin x pow 2 * inv(x pow 2)) +
      sin a pow 2 * inv a - sin TT pow 2 * inv TT +
      real_integral (real_interval [&2*a,&2*TT]) (\t. sin t * inv t)) -
     (--(sin TT pow 2 * inv TT) +
      real_integral (real_interval [&0,&2*TT]) (\t. sin t * inv t)) =
     real_integral (real_interval [&0,a]) (\x. sin x pow 2 * inv(x pow 2)) +
     sin a pow 2 * inv a +
     real_integral (real_interval [&2*a,&2*TT]) (\t. sin t * inv t) -
     real_integral (real_interval [&0,&2*TT]) (\t. sin t * inv t)"
    let q23 ← q r"real_integral (real_interval[a,TT]) (\x. sin(&2 * x) * inv x) =
     real_integral (real_interval[&2 * a, &2 * TT]) (\t. sin t * inv t)"
    let q24 ← q r"real_integral (real_interval[a,TT]) (\x. sin x pow 2 * inv(x pow 2)) =
     sin(a) pow 2 * inv(a) - sin(TT) pow 2 * inv(TT) +
     real_integral (real_interval[a,TT]) (\x. sin(&2 * x) * inv(x))"
    let q25 ← q r"real_integral (real_interval[&0,TT]) (\x. sin x pow 2 * inv(x pow 2)) =
     real_integral (real_interval[&0,a]) (\x. sin x pow 2 * inv(x pow 2)) +
     real_integral (real_interval[a,TT]) (\x. sin x pow 2 * inv(x pow 2))"
    let q26 ← q r"&4 * a"
    let q27 ← q r"&0 < a /\ a < TT /\ a <= TT /\ &4 * a < e"
    let q28 ← q r"a = min (e / &5) (TT / &2)"
    let q29 ← q r"e:real"
    let q30 ← q r"abs(x:real) / &2"
    let v31 ← GSYM REAL_NOT_LT
    let p32 ← prove r"(!e. &0 < e ==> abs(x:real) <= e) ==> abs x <= &0" (DISCH_TAC THEN REWRITE_TAC [v31] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC q30)) THEN ASM_REAL_ARITH_TAC)
    let q33 ← q r"abs x <= &0 ==> abs x = &0"
    let r34 ← REAL_ARITH q33
    let q35 ← q r"abs(a - b) = &0 ==> a = b"
    let r36 ← REAL_ARITH q35
    prove
      r"!TT. &0 < TT ==>
     real_integral (real_interval[&0,TT])
       (\x. sin(x) pow 2 * inv(x pow 2)) =
     --(sin(TT) pow 2 * inv(TT)) +
     real_integral (real_interval[&0, &2 * TT]) (\t. sin t * inv t)"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r36 THEN MATCH_MP_TAC r34 THEN MATCH_MP_TAC p32 THEN X_GEN_TAC q29 THEN DISCH_TAC THEN ABBREV_TAC q28 THEN SUBGOAL_THEN q27 STRIP_ASSUME_TAC THENL [EXPAND_TAC "a" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC q26 THEN CONJ_TAC THENL [ALL_TAC, ASM_REAL_ARITH_TAC] THEN SUBGOAL_THEN q25 SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_SIMP_TAC [REAL_LT_IMP_LE, SINC_SQUARED_INTEGRABLE], ALL_TAC] THEN SUBGOAL_THEN q24 SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC SIN_SQUARED_IBP THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN q23 SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC SIN2X_INV_X_SUBSTITUTION THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN q22 SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN q21 ASSUME_TAC THENL [MATCH_MP_TAC SINC_MUL_INTEGRABLE THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN q20 SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN q19 SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r18 THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC q16 THEN CONJ_TAC THENL [MATCH_MP_TAC v15 THEN REWRITE_TAC [REAL_POS] THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN REWRITE_TAC [SINC_SQUARED_INTEGRABLE], REWRITE_TAC [IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [SINC_SQUARED_LE_ONE]], ASM_REAL_ARITH_TAC], MATCH_MP_TAC SIN_SQUARED_INV_LE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC q9 THEN CONJ_TAC THENL [MATCH_MP_TAC v8 THEN REWRITE_TAC [REAL_POS] THEN ASM_SIMP_TAC [r2] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC SINC_MUL_INTEGRABLE THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [SINC_LE_ONE]], ASM_REAL_ARITH_TAC]])

  let SINC_SQUARED_INTEGRAL_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> &4 * (inv(&2) * x) <= &6 * x")
    let r2 ← REAL_ARITH (← q r"b <= c ==> a <= b ==> a <= c")
    prove
      r"!TT. &0 < TT ==>
     abs(real_integral (real_interval[&0,TT])
         (\x. sin(x) pow 2 * inv(x pow 2)) - pi / &2)
     <= &7 * inv TT"
      (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"TT:real") SINC_SQUARED_IDENTITY) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(sin TT pow 2 * inv TT) +
                abs(real_integral (real_interval[&0,&2 * TT])
                    (\t. sin t * inv t) - pi / &2)") THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * inv TT + &6 * inv TT") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * inv(abs TT)") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"sin TT"), (← q r"2")] REAL_ABS_POW) THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC [REAL_ABS_POS, SIN_BOUND], REWRITE_TAC [REAL_LE_INV_EQ, REAL_ABS_POS]], SUBGOAL_THEN (← q r"abs TT = TT") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]], MP_TAC (← SPEC (← q r"&2 * TT") SINC_INTEGRAL_BOUND) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r2 THEN REWRITE_TAC [REAL_INV_MUL] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], REAL_ARITH_TAC]])

  let SINC_SQUARED_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= a ==> &0 < a + &1")
    prove
      r"((\TT. real_integral (real_interval[&0,TT])
            (\x. sin(x) pow 2 * inv(x pow 2))) ---> pi / &2) at_posinfinity"
      (REWRITE_TAC [REALLIM_AT_POSINFINITY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"&7 * inv e + &1") THEN X_GEN_TAC (← q r"TT:real") THEN REWRITE_TAC [real_ge] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < TT") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&7 * inv e + &1") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&7 * inv TT") THEN CONJ_TAC THENL [MATCH_MP_TAC SINC_SQUARED_INTEGRAL_BOUND THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"&7 < e * TT") MP_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"e * (&7 * inv e + &1)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"e * (&7 * inv e + &1) = &7 + e") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"e * inv e = &1") MP_TAC THENL [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], ASM_REAL_ARITH_TAC], MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC], DISCH_TAC THEN SUBGOAL_THEN (← q r"&7 * inv TT = &7 / TT") SUBST1_TAC THENL [REWRITE_TAC [real_div], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []]])

  let fejer_kernel_real ← new_definition
    r"fejer_kernel_real TT x =
     if x = &0 then TT / (&2 * pi)
     else &2 * sin(TT * x / &2) pow 2 / (pi * TT * x pow 2)"

  let FEJER_KERNEL_REAL_POS ← prove
    r"!TT x. &0 < TT ==> &0 <= fejer_kernel_real TT x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [fejer_kernel_real] THEN COND_CASES_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC]])

  let FEJER_KERNEL_REAL_TAIL_BOUND ← prove
    r"!TT x. &0 < TT /\ ~(x = &0) ==>
   fejer_kernel_real TT x <= &2 / (pi * TT * x pow 2)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [fejer_kernel_real] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_LID)] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"sin(TT * x * inv(&2)) pow 2 =
                 abs(sin(TT * x * inv(&2))) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW2_ABS], ALL_TAC] THEN MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC [REAL_ABS_POS, SIN_BOUND], REWRITE_TAC [REAL_LE_INV_EQ] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC]])

  -- @@RETURN BEGIN
  return { ERROR_INTEGRAL_BOUND, SINC_INTEGRAL_BOUND, DIRICHLET_INTEGRAL,
           DIRICHLET_TAIL_BOUND, SIN_SQUARED_IBP, SIN2X_INV_X_SUBSTITUTION,
           SINC_SQUARED_CONTINUOUS, SINC_SQUARED_LE_ONE, SINC_LE_ONE, SIN_SQUARED_INV_LE,
           SINC_MUL_INTEGRABLE, SINC_SQUARED_INTEGRABLE, SINC_SQUARED_IDENTITY,
           SINC_SQUARED_INTEGRAL_BOUND, SINC_SQUARED_INTEGRAL, fejer_kernel_real,
           FEJER_KERNEL_REAL_POS, FEJER_KERNEL_REAL_TAIL_BOUND }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 16336 to 16962           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions24 where
  -- @@FIELDS
  SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV : thm
  SINC_SQUARED_HAS_REAL_INTEGRAL_HALFLINE : thm
  ONE_MINUS_COS_HAS_REAL_INTEGRAL_UNIV : thm
  ONE_MINUS_COS_HAS_REAL_INTEGRAL_HALFLINE : thm
  ONE_MINUS_COS_SCALED_HAS_REAL_INTEGRAL_HALFLINE : thm
  COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE : thm
  COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_GEN : thm
  COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL : thm
  TRAPEZOIDAL_ALG_IDENTITY : thm
  TRAPEZOIDAL_FOURIER_IDENTITY : thm
  TRIG_COS_DIFF_EXPAND : thm
  SUM_TRIG_FACTOR : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions24 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions10 : CharacteristicFunctions10) (BCharacteristicFunctions23 : CharacteristicFunctions23) :
    ExceptT String IO CharacteristicFunctions24 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, COND_ELIM_CONV, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_FIELD, REAL_RING, .. } := D
  let { ARITH, ARITH_EQ, COS_0, COS_ABS, COS_DOUBLE_SIN, COS_NEG, COS_SUB, EXTENSION,
        FUN_EQ_THM, HAS_REAL_INTEGRAL_ALT, HAS_REAL_INTEGRAL_LMUL,
        HAS_REAL_INTEGRAL_NEG, HAS_REAL_INTEGRAL_REFLECT_GEN, HAS_REAL_INTEGRAL_SPIKE,
        HAS_REAL_INTEGRAL_SUB, .. } := D.core1
  let { HAS_REAL_INTEGRAL_UNION, HAS_REAL_INTEGRAL_UNIQUE, IN_DIFF, IN_ELIM_THM,
        IN_IMAGE, IN_INTER, IN_REAL_INTERVAL, IN_SING, IN_UNION, IN_UNIV, NOT_IN_EMPTY,
        PI_POS, .. } := D.core2
  let { REAL_ABS_MUL, REAL_ABS_NUM, REAL_ABS_NZ, REAL_CONTINUOUS_ON_SUBSET,
        REAL_ENTIRE, REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRABLE_INTEGRAL,
        REAL_INTEGRABLE_ON_SUBINTERVAL_GEN, REAL_INTEGRAL_COMBINE,
        REAL_INTEGRAL_REFLECT_GEN, REAL_INTEGRAL_SPIKE, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_INV_INV, REAL_INV_MUL, REAL_LET_TRANS, REAL_LE_DIV,
        REAL_LE_INV, REAL_LE_INV2, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL,
        REAL_LTE_TRANS, REAL_LT_IMP_LE, REAL_LT_IMP_NZ, REAL_LT_INV, REAL_LT_INV2,
        REAL_LT_LMUL, REAL_LT_MUL, REAL_LT_RDIV_EQ, REAL_MUL_LINV, REAL_MUL_LNEG,
        REAL_MUL_LZERO, REAL_MUL_RNEG, REAL_MUL_RZERO, REAL_NEGLIGIBLE_EMPTY,
        REAL_NEGLIGIBLE_SING, REAL_NEG_0, REAL_NEG_NEG, REAL_POW2_ABS, REAL_POW_MUL,
        REAL_POW_NEG, REAL_POW_ZERO, REAL_SUB_LZERO, REAL_SUB_RZERO, .. } := D.core4
  let { SIN_NEG, SUBSET_REAL_INTERVAL, SUBSET_UNIV, SUM_RMUL, SUM_SUB, is_realinterval,
        real_div, real_integrable_on, .. } := D.core5
  let { HAS_REAL_INTEGRAL_STRETCH_UNIV, .. } := BCharacteristicFunctions10
  let { SINC_SQUARED_CONTINUOUS, SINC_SQUARED_INTEGRAL_BOUND, .. } := BCharacteristicFunctions23
  -- @@SCOPE END

  let SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= a ==> &0 < a + &1")
    let r2 ← REAL_ARITH (← q r"&0 <= a ==> &0 < a + &1")
    prove
      r"((\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2))
      has_real_integral pi) (:real)"
      (REWRITE_TAC [HAS_REAL_INTEGRAL_ALT, IN_UNIV] THEN CONV_TAC (ONCE_DEPTH_CONV COND_ELIM_CONV) THEN REWRITE_TAC [] THEN CONJ_TAC THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV, SINC_SQUARED_CONTINUOUS], ALL_TAC] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN EXISTS_TAC (← q r"&14 * inv e + &1") THEN CONJ_TAC THENL [MATCH_MP_TAC r2 THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < &14 * inv e + &1") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"a <= --(&14 * inv e + &1) /\ &14 * inv e + &1 <= b") STRIP_ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET_REAL_INTERVAL])) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < b") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"a < &0") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"a <= b:real") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[a,b])
         (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2)) =
       real_integral (real_interval[a,&0])
         (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2)) +
       real_integral (real_interval[&0,b])
         (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_COMBINE THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [SUBSET_UNIV, SINC_SQUARED_CONTINUOUS], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[a,&0])
         (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2)) =
       real_integral (real_interval[&0,--a])
         (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2))") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"\x:real. if x = &0 then &1 else sin x pow 2 * inv(x pow 2)"), (← q r"real_interval[&0,--a]")] REAL_INTEGRAL_REFLECT_GEN) THEN SIMP_TAC [] THEN SUBGOAL_THEN (← q r"(!x:real. (if --x = &0 then &1 else sin(--x) pow 2 * inv((--x) pow 2)) =
                  (if x = &0 then &1 else sin x pow 2 * inv(x pow 2)))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(--x = &0) <=> (x = &0)") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN REWRITE_TAC [SIN_NEG, REAL_POW_NEG, ARITH, REAL_NEG_NEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (--) (real_interval[&0,--a]) = real_interval[a,&0]") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_REAL_INTERVAL] THEN X_GEN_TAC (← q r"y:real") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, STRIP_TAC THEN EXISTS_TAC (← q r"--y:real") THEN ASM_REAL_ARITH_TAC], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!TT. &0 < TT ==>
       real_integral (real_interval[&0,TT])
         (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2)) =
       real_integral (real_interval[&0,TT])
         (\x. sin x pow 2 * inv(x pow 2))") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC (← q r"{&0:real}") THEN REWRITE_TAC [REAL_NEGLIGIBLE_SING] THEN REWRITE_TAC [IN_DIFF, IN_SING] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&7 * inv(&14 * inv e + &1) < e / &2") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&7 * inv(&14 * inv e)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_INV2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC], REAL_ARITH_TAC]], SUBGOAL_THEN (← q r"&7 * inv(&14 * inv e) = e / &2") SUBST1_TAC THENL [REWRITE_TAC [REAL_INV_MUL, REAL_INV_INV] THEN SUBGOAL_THEN (← q r"~(e = &0)") MP_TAC THENL [ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(real_integral (real_interval[&0,--a])
         (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2)) -
       pi / &2) < e / &2") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"&0 < --a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&7 * inv(--a)") THEN CONJ_TAC THENL [MATCH_MP_TAC SINC_SQUARED_INTEGRAL_BOUND THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&7 * inv(&14 * inv e + &1)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(real_integral (real_interval[&0,b])
         (\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2)) -
       pi / &2) < e / &2") ASSUME_TAC THENL [ASM_SIMP_TAC [] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&7 * inv b") THEN CONJ_TAC THENL [MATCH_MP_TAC SINC_SQUARED_INTEGRAL_BOUND THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"&7 * inv(&14 * inv e + &1)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"pi = pi / &2 + pi / &2") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let SINC_SQUARED_HAS_REAL_INTEGRAL_HALFLINE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x + x = y ==> x = y / &2")
    prove
      r"((\x. if x = &0 then &1 else sin x pow 2 * inv(x pow 2))
      has_real_integral (pi / &2)) {t | &0 <= t}"
      (ABBREV_TAC (← q r"f = \x:real. if x = &0 then &1 else sin x pow 2 * inv(x pow 2)") THEN SUBGOAL_THEN (← q r"(f has_real_integral pi) (:real)") ASSUME_TAC THENL [EXPAND_TAC "f" THEN REWRITE_TAC [SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t:real. (f:real->real)(--t) = f t") ASSUME_TAC THENL [EXPAND_TAC "f" THEN GEN_TAC THEN ASM_CASES_TAC (← q r"t = &0") THEN ASM_REWRITE_TAC [REAL_NEG_0] THEN SUBGOAL_THEN (← q r"~(--t = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC [SIN_NEG, REAL_POW_NEG, ARITH]], ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on (:real)") ASSUME_TAC THENL [REWRITE_TAC [real_integrable_on] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on {t | &0 <= t}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on {t:real | t <= &0}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f has_real_integral real_integral {t | &0 <= t} f)
                  {t:real | t <= &0}") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"real_integral {t:real | &0 <= t} (f:real->real)"), (← q r"{t:real | &0 <= t}")] HAS_REAL_INTEGRAL_REFLECT_GEN) THEN SUBGOAL_THEN (← q r"IMAGE ((--):real->real) {t | &0 <= t} = {t:real | t <= &0}") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN EXISTS_TAC (← q r"--x:real") THEN ASM_REWRITE_TAC [REAL_NEG_NEG] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. (f:real->real)(--x)) = f") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE th)))))) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], MESON_TAC []])), ALL_TAC] THEN SUBGOAL_THEN (← q r"(f has_real_integral (real_integral {t | &0 <= t} f +
                             real_integral {t | &0 <= t} f))
       ({t:real | &0 <= t} UNION {t | t <= &0})") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"{t:real | &0 <= t} INTER {t | t <= &0} = {&0}") (fun th => REWRITE_TAC [th, REAL_NEGLIGIBLE_SING]) THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM, IN_SING] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"{t:real | &0 <= t} UNION {t | t <= &0} = (:real)") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, IN_UNIV] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t} f + real_integral {t | &0 <= t} f = pi") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN EXISTS_TAC (← q r"f:real->real") THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t} f = pi / &2") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← GSYM th)])) THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [])

  let ONE_MINUS_COS_HAS_REAL_INTEGRAL_UNIV ← prove
    r"((\t. if t = &0 then &1 / &2 else (&1 - cos t) * inv(t pow 2))
    has_real_integral pi) (:real)"
    (ABBREV_TAC (← q r"h = \t:real. if t = &0 then &1 / &2
                            else (&1 - cos t) * inv(t pow 2)") THEN ABBREV_TAC (← q r"f = \x:real. if x = &0 then &1
                            else sin x pow 2 * inv(x pow 2)") THEN SUBGOAL_THEN (← q r"(f has_real_integral pi) (:real)") ASSUME_TAC THENL [EXPAND_TAC "f" THEN REWRITE_TAC [SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. h(&2 * x)) = (\x. inv(&2) * (f:real->real) x)") ASSUME_TAC THENL [EXPAND_TAC "h" THEN EXPAND_TAC "f" THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_RZERO] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&2 * x = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"x:real") COS_DOUBLE_SIN) THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [REAL_POW_MUL] THEN UNDISCH_TAC (← q r"~(x = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\x. h(&2 * x)) has_real_integral (pi / &2)) (:real)") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"pi / &2 = inv(&2) * pi") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\x:real. (h:real->real)(&2 * x)"), (← q r"pi / &2"), (← q r"inv(&2)")] HAS_REAL_INTEGRAL_STRETCH_UNIV) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. (\x. (h:real->real) (&2 * x)) (inv (&2) * x)) = h") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real") THEN BETA_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(inv(&2)) * pi / &2 = pi") SUBST1_TAC THENL [REWRITE_TAC [REAL_INV_INV] THEN REAL_ARITH_TAC, SIMP_TAC []])

  let ONE_MINUS_COS_HAS_REAL_INTEGRAL_HALFLINE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x + x = y ==> x = y / &2")
    prove
      r"((\t. if t = &0 then &1 / &2 else (&1 - cos t) * inv(t pow 2))
      has_real_integral (pi / &2)) {t | &0 <= t}"
      (ABBREV_TAC (← q r"h = \t:real. if t = &0 then &1 / &2
                              else (&1 - cos t) * inv(t pow 2)") THEN SUBGOAL_THEN (← q r"(h has_real_integral pi) (:real)") ASSUME_TAC THENL [EXPAND_TAC "h" THEN REWRITE_TAC [ONE_MINUS_COS_HAS_REAL_INTEGRAL_UNIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t:real. (h:real->real)(--t) = h t") ASSUME_TAC THENL [EXPAND_TAC "h" THEN GEN_TAC THEN ASM_CASES_TAC (← q r"t = &0") THEN ASM_REWRITE_TAC [REAL_NEG_0] THEN SUBGOAL_THEN (← q r"~(--t = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC [COS_NEG, REAL_POW_NEG, ARITH]], ALL_TAC] THEN SUBGOAL_THEN (← q r"h real_integrable_on (:real)") ASSUME_TAC THENL [REWRITE_TAC [real_integrable_on] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"h real_integrable_on {t | &0 <= t}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"h real_integrable_on {t:real | t <= &0}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(h has_real_integral real_integral {t | &0 <= t} h)
                  {t:real | t <= &0}") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"h:real->real"), (← q r"real_integral {t:real | &0 <= t} (h:real->real)"), (← q r"{t:real | &0 <= t}")] HAS_REAL_INTEGRAL_REFLECT_GEN) THEN SUBGOAL_THEN (← q r"IMAGE ((--):real->real) {t | &0 <= t} = {t:real | t <= &0}") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN EXISTS_TAC (← q r"--x:real") THEN ASM_REWRITE_TAC [REAL_NEG_NEG] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. (h:real->real)(--x)) = h") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE th)))))) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], MESON_TAC []])), ALL_TAC] THEN SUBGOAL_THEN (← q r"(h has_real_integral (real_integral {t | &0 <= t} h +
                             real_integral {t | &0 <= t} h))
       ({t:real | &0 <= t} UNION {t | t <= &0})") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"{t:real | &0 <= t} INTER {t | t <= &0} = {&0}") (fun th => REWRITE_TAC [th, REAL_NEGLIGIBLE_SING]) THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM, IN_SING] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"{t:real | &0 <= t} UNION {t | t <= &0} = (:real)") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, IN_UNIV] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t} h + real_integral {t | &0 <= t} h = pi") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN EXISTS_TAC (← q r"h:real->real") THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t} h = pi / &2") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (fun th => tactic_of do pure (ONCE_REWRITE_TAC [(← GSYM th)])) THEN MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [])

  let ONE_MINUS_COS_SCALED_HAS_REAL_INTEGRAL_HALFLINE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(c = &0) /\ ~(t = &0) ==>
        (&1 - cos(c * t)) * inv(t pow 2) =
        c pow 2 * ((&1 - cos(c * t)) * (inv(c pow 2) * inv(t pow 2)))")
    prove
      r"!c. &0 < c ==>
     ((\t. if t = &0 then c pow 2 / &2 else (&1 - cos(c * t)) * inv(t pow 2))
      has_real_integral (pi * c / &2)) {t | &0 <= t}"
      (GEN_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\t:real. if t = &0 then &1 / &2
                              else (&1 - cos t) * inv(t pow 2)"), (← q r"pi:real"), (← q r"c:real")] HAS_REAL_INTEGRAL_STRETCH_UNIV) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [ONE_MINUS_COS_HAS_REAL_INTEGRAL_UNIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. (\t. if t = &0 then &1 / &2
      else (&1 - cos t) * inv(t pow 2)) (c * x))
      = (\x. if x = &0 then &1 / &2
              else (&1 - cos(c * x)) * inv((c * x) pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_RZERO], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(c * x = &0)") (fun th => REWRITE_TAC [th]) THEN ASM_SIMP_TAC [REAL_ENTIRE, REAL_LT_IMP_NZ], ALL_TAC] THEN DISCH_TAC THEN ABBREV_TAC (← q r"f = \t:real. if t = &0 then c pow 2 / &2
                              else (&1 - cos(c * t)) * inv(t pow 2)") THEN SUBGOAL_THEN (← q r"(f has_real_integral (c pow 2 * (inv c * pi))) (:real)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(f:real->real) = (\t. c pow 2 * (if t = &0 then &1 / &2
                        else (&1 - cos(c * t)) * inv((c * t) pow 2)))") SUBST1_TAC THENL [EXPAND_TAC "f" THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"t:real") THEN ASM_CASES_TAC (← q r"t = &0") THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC [REAL_POW_MUL, REAL_INV_MUL] THEN MATCH_MP_TAC r1 THEN ASM_REAL_ARITH_TAC], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"c pow 2 * inv c * pi = c * pi") ASSUME_TAC THENL [UNDISCH_TAC (← q r"&0 < c") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f has_real_integral (c * pi)) (:real)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t:real. (f:real->real)(--t) = f t") ASSUME_TAC THENL [EXPAND_TAC "f" THEN GEN_TAC THEN ASM_CASES_TAC (← q r"t = &0") THEN ASM_REWRITE_TAC [REAL_NEG_0] THEN SUBGOAL_THEN (← q r"~(--t = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_RNEG, COS_NEG, REAL_POW_NEG, ARITH], ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on (:real)") ASSUME_TAC THENL [REWRITE_TAC [real_integrable_on] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on {t | &0 <= t}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"f real_integrable_on {t:real | t <= &0}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_ON_SUBINTERVAL_GEN THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [SUBSET_UNIV] THEN REWRITE_TAC [is_realinterval, IN_ELIM_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f has_real_integral real_integral {t | &0 <= t} f)
                  {t:real | t <= &0}") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"real_integral {t:real | &0 <= t} (f:real->real)"), (← q r"{t:real | &0 <= t}")] HAS_REAL_INTEGRAL_REFLECT_GEN) THEN SUBGOAL_THEN (← q r"IMAGE ((--):real->real) {t | &0 <= t} = {t:real | t <= &0}") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN EXISTS_TAC (← q r"--x:real") THEN ASM_REWRITE_TAC [REAL_NEG_NEG] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x. (f:real->real)(--x)) = f") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE th)))))) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], MESON_TAC []])), ALL_TAC] THEN SUBGOAL_THEN (← q r"(f has_real_integral (real_integral {t | &0 <= t} f +
                             real_integral {t | &0 <= t} f))
       ({t:real | &0 <= t} UNION {t | t <= &0})") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"{t:real | &0 <= t} INTER {t | t <= &0} = {&0}") (fun th => REWRITE_TAC [th, REAL_NEGLIGIBLE_SING]) THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM, IN_SING] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t} f + real_integral {t | &0 <= t} f = c * pi") ASSUME_TAC THENL [MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN EXISTS_TAC (← q r"f:real->real") THEN EXISTS_TAC (← q r"(:real)") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"{t:real | &0 <= t} UNION {t | t <= &0} = (:real)") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, IN_UNIV] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"pi * c / &2 = c * pi / &2") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t} (f:real->real) = c * pi / &2") (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THENL [ABBREV_TAC (← q r"J = real_integral {t | &0 <= t} (f:real->real)") THEN UNDISCH_TAC (← q r"J + J = c * pi") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC []])

  let COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE ← prove
    r"!a b. &0 < a /\ &0 < b ==>
   ((\t. if t = &0 then (b pow 2 - a pow 2) / &2
         else (cos(a * t) - cos(b * t)) * inv(t pow 2))
    has_real_integral (pi * (b - a) / &2)) {t | &0 <= t}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\t. if t = &0 then (b pow 2 - a pow 2) / &2
          else (cos(a * t) - cos(b * t)) * inv(t pow 2)) =
     (\t. (if t = &0 then b pow 2 / &2 else (&1 - cos(b * t)) * inv(t pow 2)) -
          (if t = &0 then a pow 2 / &2 else (&1 - cos(a * t)) * inv(t pow 2)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"t:real") THEN ASM_CASES_TAC (← q r"t = &0") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"pi * (b - a) / &2 = pi * b / &2 - pi * a / &2") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN CONJ_TAC THEN MATCH_MP_TAC ONE_MINUS_COS_SCALED_HAS_REAL_INTEGRAL_HALFLINE THEN ASM_REWRITE_TAC [])

  let COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_GEN ← prove
    r"!alpha beta. ~(alpha = &0) /\ ~(beta = &0) ==>
   ((\t. if t = &0 then (beta pow 2 - alpha pow 2) / &2
         else (cos(alpha * t) - cos(beta * t)) * inv(t pow 2))
    has_real_integral (pi * (abs beta - abs alpha) / &2)) {t | &0 <= t}"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN EXISTS_TAC (← q r"\t. if t = &0 then (abs beta pow 2 - abs alpha pow 2) / &2
                  else (cos(abs alpha * t) - cos(abs beta * t)) * inv(t pow 2)") THEN EXISTS_TAC (← q r"{}:real->bool") THEN REWRITE_TAC [REAL_NEGLIGIBLE_EMPTY, IN_DIFF, NOT_IN_EMPTY] THEN CONJ_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:real") THEN DISCH_TAC THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_POW2_ABS], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < x") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"cos(alpha * x) = cos(abs alpha * x) /\
                 cos(beta * x) = cos(abs beta * x)") (fun th => REWRITE_TAC [th]) THEN CONJ_TAC THEN ONCE_REWRITE_TAC [(← GSYM COS_ABS)] THEN AP_TERM_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs x = x") (fun th => REWRITE_TAC [th]) THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE THEN ASM_REWRITE_TAC [(← GSYM REAL_ABS_NZ)]])

  let COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL ← prove
    r"!a b. a < b ==>
   ((\t. if t = &0 then (b pow 2 - a pow 2) / &2
         else (cos(a * t) - cos(b * t)) * inv(t pow 2))
    has_real_integral (pi * (abs b - abs a) / &2)) {t | &0 <= t}"
    (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"a = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_LZERO, COS_0, REAL_ABS_NUM, REAL_SUB_LZERO, REAL_POW_ZERO, ARITH_EQ, REAL_SUB_RZERO] THEN SUBGOAL_THEN (← q r"&0 < b") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs b = b") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC ONE_MINUS_COS_SCALED_HAS_REAL_INTEGRAL_HALFLINE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_CASES_TAC (← q r"b = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_LZERO, COS_0, REAL_ABS_NUM, REAL_SUB_RZERO, REAL_POW_ZERO, ARITH_EQ] THEN SUBGOAL_THEN (← q r"a < &0") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs a = --a") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < --a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN EXISTS_TAC (← q r"\t. --((if t = &0 then (--a) pow 2 / &2
                       else (&1 - cos((--a) * t)) * inv(t pow 2)))") THEN EXISTS_TAC (← q r"{&0}") THEN REWRITE_TAC [REAL_NEGLIGIBLE_SING] THEN CONJ_TAC THENL [REWRITE_TAC [IN_DIFF, IN_ELIM_THM, IN_SING] THEN X_GEN_TAC (← q r"t:real") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_LNEG, COS_NEG] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"pi * (&0 - --a) / &2 = --(pi * (--a) / &2)") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_NEG THEN MATCH_MP_TAC ONE_MINUS_COS_SCALED_HAS_REAL_INTEGRAL_HALFLINE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_GEN THEN ASM_REWRITE_TAC [])

  let TRAPEZOIDAL_ALG_IDENTITY ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"&0 < h ==> ((y - x - h) - (y - x)) / (&2 * h) = -- &1 / &2")
    let r2 ← REAL_FIELD (← q r"&0 < h ==> ((x + h - y) - (y - x)) / (&2 * h) = &1 - (y - x) / h - &1 / &2")
    let r3 ← REAL_FIELD (← q r"&0 < h ==> (x + h - y - (x - y)) / (&2 * h) = &1 / &2")
    let r4 ← REAL_ARITH (← q r"max (&0) (&1) = &1")
    prove
      r"!x h y. &0 < h ==>
     max (&0) (min (&1) (&1 - (y - x) / h)) =
     &1 / &2 + (abs(x + h - y) - abs(x - y)) / (&2 * h)"
      (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"y <= x") THENL [SUBGOAL_THEN (← q r"abs(x + h - y) = x + h - y") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(x - y) = x - y") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(y - x) / h <= &0") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"min (&1) (&1 - (y - x) / h) = &1") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [r4] THEN MP_TAC r3 THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ASM_CASES_TAC (← q r"y <= x + h") THENL [SUBGOAL_THEN (← q r"abs(x + h - y) = x + h - y") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(x - y) = y - x") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(y - x) / h <= &1") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= (y - x) / h") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"min (&1) (&1 - (y - x) / h) = &1 - (y - x) / h") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"max (&0) (&1 - (y - x) / h) = &1 - (y - x) / h") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC r2 THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"abs(x + h - y) = y - x - h") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(x - y) = y - x") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 < (y - x) / h") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"min (&1) (&1 - (y - x) / h) = &1 - (y - x) / h") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"max (&0) (&1 - (y - x) / h) = &0") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC r1 THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC]])

  let TRAPEZOIDAL_FOURIER_IDENTITY ← prove
    r"!x h y. &0 < h ==>
   max (&0) (min (&1) (&1 - (y - x) / h)) =
   &1 / &2 + inv(pi * h) *
   real_integral {t | &0 <= t}
     (\t. if t = &0 then ((x + h - y) pow 2 - (x - y) pow 2) / &2
          else (cos((x - y) * t) - cos((x + h - y) * t)) * inv(t pow 2))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"((\t. if t = &0 then ((x + h - y) pow 2 - (x - y) pow 2) / &2
           else (cos((x - y) * t) - cos((x + h - y) * t)) * inv(t pow 2))
     has_real_integral (pi * (abs(x + h - y) - abs(x - y)) / &2)) {t | &0 <= t}") ASSUME_TAC THENL [MATCH_MP_TAC COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral {t | &0 <= t}
     (\t. if t = &0 then ((x + h - y) pow 2 - (x - y) pow 2) / &2
          else (cos((x - y) * t) - cos((x + h - y) * t)) * inv(t pow 2)) =
     pi * (abs(x + h - y) - abs(x - y)) / &2") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(pi = &0) /\ ~(h = &0)") STRIP_ASSUME_TAC THENL [MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(pi * h) * pi * (abs(x + h - y) - abs(x - y)) / &2 =
                (abs(x + h - y) - abs(x - y)) / (&2 * h)") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_INV_MUL] THEN SUBGOAL_THEN (← q r"(inv pi * inv h) * pi * (abs(x + h - y) - abs(x - y)) * inv(&2) =
                 (inv pi * pi) * (abs(x + h - y) - abs(x - y)) * inv(&2) * inv h") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_MUL_LINV] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [(← GSYM TRAPEZOIDAL_ALG_IDENTITY)])

  let TRIG_COS_DIFF_EXPAND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_RING (← q r"!x h u t:real. (x + h - u) * t = t * (x + h) - t * u")
    let r2 ← REAL_RING (← q r"!x u t:real. (x - u) * t = t * x - t * u")
    prove
      r"!x h u t:real.
     cos((x - u) * t) - cos((x + h - u) * t) =
     cos(t * u) * (cos(t * x) - cos(t * (x + h))) -
     sin(t * u) * (sin(t * (x + h)) - sin(t * x))"
      (REWRITE_TAC [r2, r1] THEN REWRITE_TAC [COS_SUB] THEN REAL_ARITH_TAC)

  let SUM_TRIG_FACTOR ← prove
    r"!S:real->bool. FINITE S ==>
   !(pp:real->real) a1 b1 c1 t:real.
   sum S (\u. pp u * (cos(t * u) * a1 - sin(t * u) * b1) * c1) =
   (sum S (\u. pp u * cos(t * u)) * a1 - sum S (\u. pp u * sin(t * u)) * b1) * c1"
    (GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"!u:real. (pp:real->real) u * (cos(t * u) * a1 - sin(t * u) * b1) * c1 =
    (pp u * cos(t * u)) * (a1 * c1) - (pp u * sin(t * u)) * (b1 * c1)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\u:real. ((pp:real->real) u * cos(t * u)) * a1 * c1"), (← q r"\u:real. ((pp:real->real) u * sin(t * u)) * b1 * c1"), (← q r"S:real->bool")] SUM_SUB) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [SUM_RMUL] THEN REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV, SINC_SQUARED_HAS_REAL_INTEGRAL_HALFLINE,
           ONE_MINUS_COS_HAS_REAL_INTEGRAL_UNIV,
           ONE_MINUS_COS_HAS_REAL_INTEGRAL_HALFLINE,
           ONE_MINUS_COS_SCALED_HAS_REAL_INTEGRAL_HALFLINE,
           COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE, COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_GEN,
           COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL, TRAPEZOIDAL_ALG_IDENTITY,
           TRAPEZOIDAL_FOURIER_IDENTITY, TRIG_COS_DIFF_EXPAND, SUM_TRIG_FACTOR }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- characteristic_functions.ml phrases from line 16978 to 17645           -/
/- ---------------------------------------------------------------------- -/

structure CharacteristicFunctions25 where
  -- @@FIELDS
  SIMPLE_EXPECTATION_TRAPEZOIDAL_FOURIER : thm
  FEJER_KERNEL_REAL_EQ_SINC_SQUARED : thm
  FEJER_KERNEL_REAL_INTEGRAL : thm
  COS_HAS_REAL_INTEGRAL : thm
  T_COS_HAS_REAL_INTEGRAL : thm
  FEJER_KERNEL_REAL_COSINE : thm
  SIMPLE_CHAR_FN_RE_CONTINUOUS : thm
  SIMPLE_CHAR_FN_IM_CONTINUOUS : thm
  SMOOTHING_INTEGRAND_MEASURABLE : thm
  SMOOTHING_INTEGRAND_INTEGRABLE : thm
  COS_LIPSCHITZ : thm
  SIN_LIPSCHITZ : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupCharacteristicFunctions25 [HolBase] (D : CharacteristicFunctionsDeps) (BCharacteristicFunctions01 : CharacteristicFunctions01) (BCharacteristicFunctions02 : CharacteristicFunctions02) (BCharacteristicFunctions10 : CharacteristicFunctions10) (BCharacteristicFunctions23 : CharacteristicFunctions23) (BCharacteristicFunctions24 : CharacteristicFunctions24) :
    ExceptT String IO CharacteristicFunctions25 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH,
        REAL_ARITH_TAC, REAL_DIFF_CONV, REAL_FIELD, SET_TAC, .. } := D
  let { CONTINUOUS_IMP_REAL_MEASURABLE_ON,
        CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET, COS_0, COS_ADD, COS_BOUND,
        COS_BOUNDS, COS_DOUBLE_SIN, COS_SUB, FUN_EQ_THM,
        HAS_REAL_DERIVATIVE_ATREAL_WITHIN, HAS_REAL_INTEGRAL_EQ,
        HAS_REAL_INTEGRAL_LMUL, HAS_REAL_INTEGRAL_SPIKE, .. } := D.core1
  let { HAS_REAL_INTEGRAL_SUM, IMAGE, IN_DIFF, IN_ELIM_THM, IN_REAL_INTERVAL, IN_SING,
        IN_UNIV, PI_POS, .. } := D.core2
  let { REAL_ABS_ABS, REAL_ABS_DIV, REAL_ABS_MUL, REAL_ABS_NEG, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ABS_REFL, REAL_ABS_SIN_BOUND_LE, REAL_ADD_LDISTRIB,
        REAL_CLOSED_REAL_INTERVAL, REAL_CONTINUOUS_ON_ABS, REAL_CONTINUOUS_ON_ADD,
        REAL_CONTINUOUS_ON_COMPOSE, REAL_CONTINUOUS_ON_CONST, REAL_CONTINUOUS_ON_COS,
        REAL_CONTINUOUS_ON_EXP, REAL_CONTINUOUS_ON_ID, REAL_CONTINUOUS_ON_MUL,
        REAL_CONTINUOUS_ON_NEG, REAL_CONTINUOUS_ON_POW, REAL_CONTINUOUS_ON_RMUL,
        REAL_CONTINUOUS_ON_SIN, REAL_CONTINUOUS_ON_SUB, REAL_CONTINUOUS_ON_SUBSET,
        REAL_CONTINUOUS_ON_SUM, REAL_DIV_1, REAL_ENTIRE, REAL_EXP_0, REAL_EXP_MONO_LE,
        REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS, REAL_INTEGRABLE_CONST,
        REAL_INTEGRABLE_CONTINUOUS, REAL_INTEGRABLE_LMUL, REAL_INTEGRAL_LMUL,
        REAL_INTEGRAL_SUB, .. } := D.core3
  let { REAL_INTEGRAL_UNIQUE, REAL_INV_MUL, REAL_LE_ADD2, REAL_LE_DIV, REAL_LE_LDIV_EQ,
        REAL_LE_LMUL, REAL_LE_MUL2, REAL_LE_POW_2, REAL_LE_RMUL, REAL_LE_TRANS,
        REAL_LT_01, REAL_LT_IMP_LE,
        REAL_MEASURABLE_BOUNDED_AE_BY_INTEGRABLE_IMP_INTEGRABLE,
        REAL_MEASURABLE_ON_DIV, REAL_MUL_AC, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_MUL_SYM,
        REAL_NEGLIGIBLE_SING, REAL_POW2_ABS, REAL_POW_1, REAL_POW_2, REAL_POW_LE2,
        REAL_POW_MUL, REAL_SUB_RZERO, SIMPLE_EXPECTATION_ABS_LE,
        SIMPLE_EXPECTATION_CONST, SIMPLE_EXPECTATION_MONO, .. } := D.core4
  let { SIMPLE_IMAGE, SIMPLE_RV_ABS, SIMPLE_RV_BOUNDED, SIMPLE_RV_CONST, SIN_0,
        SIN_ADD, SIN_BOUND, SIN_SUB, SUM_ADD, SUM_LMUL, SUM_RMUL, o_DEF, real_div,
        simple_rv, .. } := D.core5
  let { ONE_MINUS_COS_LE, SIMPLE_EXPECTATION_COMPOSE_SUM, SIMPLE_PROB_SUM_ONE,
        SIMPLE_RV_REAL_COMPOSE, simple_char_fn_im, simple_char_fn_re, .. } := BCharacteristicFunctions01
  let { ONE_MINUS_EXP_NEG_LE, .. } := BCharacteristicFunctions02
  let { HAS_REAL_INTEGRAL_STRETCH_UNIV, .. } := BCharacteristicFunctions10
  let { fejer_kernel_real, .. } := BCharacteristicFunctions23
  let { COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL, SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV,
        SUM_TRIG_FACTOR, TRAPEZOIDAL_FOURIER_IDENTITY, TRIG_COS_DIFF_EXPAND, .. } := BCharacteristicFunctions24
  -- @@SCOPE END

  let SIMPLE_EXPECTATION_TRAPEZOIDAL_FOURIER ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&1 * &1 / &2 = &1 / &2")
    prove
      r"!p:A prob_space Y x h.
      simple_rv p Y /\ &0 < h
      ==> simple_expectation p
            (\a. max (&0) (min (&1) (&1 - (Y a - x) / h))) =
          &1 / &2 +
          inv (pi * h) *
          real_integral {t | &0 <= t}
            (\t. (simple_char_fn_re p Y t * (cos(t * x) - cos(t * (x + h))) -
                  simple_char_fn_im p Y t * (sin(t * (x + h)) - sin(t * x))) *
                 inv (t pow 2))"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"S = IMAGE (Y:A->real) (prob_carrier p)") THEN ABBREV_TAC (← q r"pp = (\u:real. prob p {a:A | a IN prob_carrier p /\ Y a = u})") THEN SUBGOAL_THEN (← q r"FINITE (S:real->bool)") ASSUME_TAC THENL [EXPAND_TAC "S" THEN REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum S (pp:real->real) = &1") ASSUME_TAC THENL [EXPAND_TAC "pp" THEN EXPAND_TAC "S" THEN MATCH_MP_TAC SIMPLE_PROB_SUM_ONE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"(\y. max (&0) (min (&1) (&1 - (y - x) / h))):real->real")] SIMPLE_EXPECTATION_COMPOSE_SUM) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\u:real. max (&0) (min (&1) (&1 - (u - x) / h)) *
      prob p {a:A | a IN prob_carrier p /\ Y a = u}) =
     (\u. pp u * max (&0) (min (&1) (&1 - (u - x) / h)))") SUBST1_TAC THENL [EXPAND_TAC "pp" THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [REAL_MUL_SYM], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u:real. u IN S ==> max (&0) (min (&1) (&1 - (u - x) / h)) =
       &1 / &2 + inv(pi * h) * real_integral {t | &0 <= t}
         (\t. if t = &0 then ((x + h - u) pow 2 - (x - u) pow 2) / &2
              else (cos((x - u) * t) - cos((x + h - u) * t)) * inv(t pow 2))") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"h:real"), (← q r"u:real")] TRAPEZOIDAL_FOURIER_IDENTITY) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [] THEN SUBGOAL_THEN (← q r"!u:real. pp u * (&1 / &2 + inv(pi * h) * real_integral {t | &0 <= t}
       (\t. if t = &0 then ((x + h - u) pow 2 - (x - u) pow 2) / &2
            else (cos((x - u) * t) - cos((x + h - u) * t)) * inv(t pow 2))) =
       pp u * &1 / &2 + pp u * (inv(pi * h) * real_integral {t | &0 <= t}
       (\t. if t = &0 then ((x + h - u) pow 2 - (x - u) pow 2) / &2
            else (cos((x - u) * t) - cos((x + h - u) * t)) * inv(t pow 2)))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [REAL_ADD_LDISTRIB], ALL_TAC] THEN ASM_SIMP_TAC [SUM_ADD] THEN REWRITE_TAC [SUM_RMUL] THEN ASM_REWRITE_TAC [r1] THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"!u:real. pp u * (inv (pi * h) *
       real_integral {t | &0 <= t}
         (\t. if t = &0 then ((x + h - u) pow 2 - (x - u) pow 2) / &2
              else (cos ((x - u) * t) - cos ((x + h - u) * t)) * inv (t pow 2))) =
       inv(pi * h) * (pp u * real_integral {t | &0 <= t}
         (\t. if t = &0 then ((x + h - u) pow 2 - (x - u) pow 2) / &2
              else (cos ((x - u) * t) - cos ((x + h - u) * t)) * inv (t pow 2)))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [REAL_MUL_AC], ALL_TAC] THEN REWRITE_TAC [SUM_LMUL] THEN AP_TERM_TAC THEN ABBREV_TAC (← q r"V = sum S (\u:real. pp u * pi * (abs(x + h - u) - abs(x - u)) / &2)") THEN SUBGOAL_THEN (← q r"sum S (\x':real. pp x' * real_integral {t | &0 <= t}
       (\t. if t = &0 then ((x + h - x') pow 2 - (x - x') pow 2) / &2
            else (cos((x - x') * t) - cos((x + h - x') * t)) * inv(t pow 2))) = V") SUBST1_TAC THENL [EXPAND_TAC "V" THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"u:real") THEN AP_TERM_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC (← SPECL [(← q r"x - u:real"), (← q r"x + h - u:real")] COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN EXPAND_TAC "V" THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN EXISTS_TAC (← q r"(\t. sum S (\u:real. pp u * (cos((x - u) * t) - cos((x + h - u) * t)) *
     inv(t pow 2)))") THEN EXISTS_TAC (← q r"{&0}") THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [REAL_NEGLIGIBLE_SING], REWRITE_TAC [IN_DIFF, IN_SING, IN_ELIM_THM] THEN X_GEN_TAC (← q r"t:real") THEN STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"!u':real. pp u' * (cos((x - u') * t) - cos((x + h - u') * t)) *
       inv(t pow 2) =
       pp u' * (cos(t * u') * (cos(t * x) - cos(t * (x + h))) -
               sin(t * u') * (sin(t * (x + h)) - sin(t * x))) * inv(t pow 2)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"cos((x - u') * t) - cos((x + h - u') * t) =
         cos(t * u') * (cos(t * x) - cos(t * (x + h))) -
         sin(t * u') * (sin(t * (x + h)) - sin(t * x))") (fun th => REWRITE_TAC [th]) THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"h:real"), (← q r"u':real"), (← q r"t:real")] TRIG_COS_DIFF_EXPAND) THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPEC (← q r"S:real->bool") SUM_TRIG_FACTOR) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [simple_char_fn_re, simple_char_fn_im] THEN EXPAND_TAC "pp" THEN EXPAND_TAC "S" THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_EXPECTATION_COMPOSE_SUM) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_EXPECTATION_COMPOSE_SUM) THEN ASM_REWRITE_TAC [] THEN REPEAT (DISCH_THEN (fun th => REWRITE_TAC [th])) THEN REWRITE_TAC [REAL_MUL_SYM], MATCH_MP_TAC HAS_REAL_INTEGRAL_SUM THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN EXISTS_TAC (← q r"(\t. pp u * (if t = &0
       then ((x + h - u) pow 2 - (x - u) pow 2) / &2
       else (cos((x - u) * t) - cos((x + h - u) * t)) * inv(t pow 2))):real->real") THEN EXISTS_TAC (← q r"{&0}") THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [REAL_NEGLIGIBLE_SING], REWRITE_TAC [IN_DIFF, IN_SING, IN_ELIM_THM] THEN X_GEN_TAC (← q r"t:real") THEN STRIP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC [], MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN MATCH_MP_TAC (← SPECL [(← q r"x - u:real"), (← q r"x + h - u:real")] COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL) THEN ASM_REAL_ARITH_TAC]])

  let FEJER_KERNEL_REAL_EQ_SINC_SQUARED ← prove
    r"!TT x. &0 < TT ==>
   fejer_kernel_real TT x =
   inv(pi) * (TT / &2) *
   (if (TT / &2) * x = &0 then &1
    else sin((TT / &2) * x) pow 2 * inv(((TT / &2) * x) pow 2))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [fejer_kernel_real] THEN SUBGOAL_THEN (← q r"~(TT / &2 = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((TT / &2) * x = &0) <=> (x = &0)") SUBST1_TAC THENL [EQ_TAC THENL [ASM_SIMP_TAC [REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO]], ALL_TAC] THEN COND_CASES_TAC THENL [SUBGOAL_THEN (← q r"~(pi = &0)") MP_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC, CONV_TAC REAL_FIELD], REWRITE_TAC [REAL_POW_MUL, REAL_INV_MUL] THEN SUBGOAL_THEN (← q r"TT * x / &2 = (TT / &2) * x") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(pi = &0) /\ ~(TT = &0) /\ ~(x = &0)") MP_TAC THENL [MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD]])

  let FEJER_KERNEL_REAL_INTEGRAL ← prove
    r"!TT. &0 < TT ==>
   ((\x. fejer_kernel_real TT x) has_real_integral &1) (:real)"
    (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < TT / &2") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"m = TT / &2") THEN SUBGOAL_THEN (← q r"&0 < m") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN EXISTS_TAC (← q r"\x:real. inv(pi) * m *
    (if m * x = &0 then &1
     else sin(m * x) pow 2 * inv((m * x) pow 2))") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:real") THEN REWRITE_TAC [IN_UNIV] THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN ASM_SIMP_TAC [FEJER_KERNEL_REAL_EQ_SINC_SQUARED] THEN EXPAND_TAC "m" THEN REWRITE_TAC [], BETA_TAC THEN MP_TAC SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← CONJ th (← ASSUME (← q r"&0 < m"))))) THEN DISCH_THEN (MP_TAC o (MATCH_MP HAS_REAL_INTEGRAL_STRETCH_UNIV)) THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"inv(pi) * m") (← MATCH_MP HAS_REAL_INTEGRAL_LMUL th)))) THEN SUBGOAL_THEN (← q r"(inv(pi) * m) * (inv m * pi) = &1") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"~(pi = &0) /\ ~(m = &0)") MP_TAC THENL [MP_TAC PI_POS THEN ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], DISCH_THEN (fun th => tactic_of do pure (ACCEPT_TAC (← REWRITE_RULE [(← GSYM REAL_MUL_ASSOC)] th)))]])

  let COS_HAS_REAL_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(x = &0) ==> c = ((&1 * x) * c) * inv x")
    prove
      r"!TT x. &0 < TT /\ ~(x = &0) ==>
     ((\t. cos(t * x)) has_real_integral (sin(TT * x) * inv x))
     (real_interval[&0, TT])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sin(TT * x) * inv x =
     (sin(TT * x) * inv x) - (sin(&0 * x) * inv x)") SUBST1_TAC THENL [REWRITE_TAC [SIN_0, REAL_MUL_LZERO, REAL_SUB_RZERO], ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"cos(u * x) =
      ((&1 * x) * cos(u * x)) * inv x") SUBST1_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ACCEPT_TAC (← SPEC (← q r"u:real") (← GEN (← q r"t:real") (← ExceptT.mk (REAL_DIFF_CONV (← q r"((\t. sin(t * x) * inv x) has_real_derivative f) (atreal t)")))))])

  let T_COS_HAS_REAL_INTEGRAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(x = &0) ==>
     u * c = ((u * ((&1 * x) * c) * inv x + &1 * s * inv x) +
              ((&1 * x) * --s) * inv(x * x))")
    prove
      r"!TT x. &0 < TT /\ ~(x = &0) ==>
     ((\t. t * cos(t * x)) has_real_integral
      (TT * sin(TT * x) * inv x + cos(TT * x) * inv(x pow 2) - inv(x pow 2)))
     (real_interval[&0, TT])"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"TT * sin(TT * x) * inv x + cos(TT * x) * inv(x pow 2) - inv(x pow 2) =
       (TT * sin(TT * x) * inv x + cos(TT * x) * inv(x pow 2)) -
       (&0 * sin(&0 * x) * inv x + cos(&0 * x) * inv(x pow 2))") SUBST1_TAC THENL [REWRITE_TAC [SIN_0, COS_0, REAL_MUL_LZERO, REAL_MUL_LID] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"u * cos(u * x) =
      ((u * ((&1 * x) * cos(u * x)) * inv x + &1 * sin(u * x) * inv x) +
       ((&1 * x) * --sin(u * x)) * inv(x pow 2))") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ACCEPT_TAC (← SPEC (← q r"u:real") (← GEN (← q r"t:real") (← ExceptT.mk (REAL_DIFF_CONV (← q r"((\t. t * sin(t * x) * inv x + cos(t * x) * inv(x pow 2))
           has_real_derivative f) (atreal t)")))))])

  let FEJER_KERNEL_REAL_COSINE ← prove
    r"!TT x. &0 < TT ==>
   fejer_kernel_real TT x =
   inv pi * real_integral (real_interval[&0,TT])
     (\t. (&1 - t / TT) * cos(t * x))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [fejer_kernel_real] THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_RZERO, COS_0, REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[&0,TT]) (\t:real. &1 - t / TT) =
                 TT / &2") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN SUBGOAL_THEN (← q r"TT / &2 = (\t:real. t - t pow 2 / (&2 * TT)) TT -
                              (\t:real. t - t pow 2 / (&2 * TT)) (&0)") SUBST1_TAC THENL [BETA_TAC THEN SUBGOAL_THEN (← q r"~(TT = &0)") MP_TAC THENL [ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], ALL_TAC] THEN MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"u:real") (← GEN (← q r"t:real") (← ExceptT.mk (REAL_DIFF_CONV (← q r"((\t. t - t pow 2 / (&2 * TT)) has_real_derivative f) (atreal t)"))))) THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_MUL_RID, REAL_POW_1] THEN SUBGOAL_THEN (← q r"&1 - (&2 * u) / (&2 * TT) = &1 - u / TT") (fun th => REWRITE_TAC [th]) THENL [SUBGOAL_THEN (← q r"~(TT = &0)") MP_TAC THENL [ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], ALL_TAC] THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"~(TT = &0)") MP_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC PI_POS THEN CONV_TAC REAL_FIELD], ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"real_integral (real_interval[&0,TT]) (\t. (&1 - t / TT) * cos(t * x)) =
      real_integral (real_interval[&0,TT]) (\t. cos(t * x)) -
      inv TT * real_integral (real_interval[&0,TT]) (\t. t * cos(t * x))") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\t:real. (&1 - t / TT) * cos(t * x)) =
     (\t. cos(t * x) - inv TT * (t * cos(t * x)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\t. cos(t * x)) real_integrable_on real_interval[&0,TT] /\
                  (\t. t * cos(t * x)) real_integrable_on real_interval[&0,TT]") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC [REAL_CONTINUOUS_ON_COS] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_CONTINUOUS_ON_ID], GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC [REAL_CONTINUOUS_ON_COS] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID]]], ASM_SIMP_TAC [REAL_INTEGRAL_SUB, REAL_INTEGRABLE_LMUL] THEN ASM_SIMP_TAC [REAL_INTEGRAL_LMUL]], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"TT:real"), (← q r"x:real")] COS_HAS_REAL_INTEGRAL) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"TT:real"), (← q r"x:real")] T_COS_HAS_REAL_INTEGRAL) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"real_integral (real_interval [&0,TT]) (\t. cos (t * x)) =
     sin(TT * x) * inv x") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_integral (real_interval [&0,TT]) (\t. t * cos (t * x)) =
     TT * sin(TT * x) * inv x + cos(TT * x) * inv(x pow 2) - inv(x pow 2)") SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sin (TT * x) * inv x -
     inv TT * (TT * sin (TT * x) * inv x + cos (TT * x) * inv (x pow 2) -
               inv (x pow 2)) =
     (&1 - cos(TT * x)) * inv(TT * x pow 2)") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2, real_div, REAL_INV_MUL] THEN SUBGOAL_THEN (← q r"~(TT = &0) /\ ~(x = &0)") MP_TAC THENL [ASM_REAL_ARITH_TAC, CONV_TAC REAL_FIELD], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 - cos(TT * x) = &2 * sin(TT * x / &2) pow 2") SUBST1_TAC THENL [MP_TAC (← SPEC (← q r"TT * x / &2") COS_DOUBLE_SIN) THEN SUBGOAL_THEN (← q r"&2 * (TT * x / &2) = TT * x") (fun th => REWRITE_TAC [th]) THENL [REAL_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN REWRITE_TAC [real_div, REAL_INV_MUL] THEN SUBGOAL_THEN (← q r"~(pi = &0)") MP_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC, CONV_TAC REAL_FIELD]])

  let SIMPLE_CHAR_FN_RE_CONTINUOUS ← prove
    r"!p:A prob_space Y:A->real.
    simple_rv p Y ==>
    (\t. simple_char_fn_re p Y t) real_continuous_on (:real)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_re] THEN SUBGOAL_THEN (← q r"!t:real. simple_expectation (p:A prob_space)
    (\x:A. cos(t * (Y:A->real) x)) =
    sum (IMAGE Y (prob_carrier p))
      (\u. cos(t * u) * prob p {x | x IN prob_carrier p /\ Y x = u})") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. cos(t * y)")] SIMPLE_EXPECTATION_COMPOSE_SUM) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN REWRITE_TAC [] THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [simple_rv])) THEN STRIP_TAC THEN ASM_REWRITE_TAC [IMAGE, (← GSYM SIMPLE_IMAGE)], ALL_TAC] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_COS]], REWRITE_TAC [REAL_CONTINUOUS_ON_CONST]])

  let SIMPLE_CHAR_FN_IM_CONTINUOUS ← prove
    r"!p:A prob_space Y:A->real.
    simple_rv p Y ==>
    (\t. simple_char_fn_im p Y t) real_continuous_on (:real)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_char_fn_im] THEN SUBGOAL_THEN (← q r"!t:real. simple_expectation (p:A prob_space)
    (\x:A. sin(t * (Y:A->real) x)) =
    sum (IMAGE Y (prob_carrier p))
      (\u. sin(t * u) * prob p {x | x IN prob_carrier p /\ Y x = u})") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"\y:real. sin(t * y)")] SIMPLE_EXPECTATION_COMPOSE_SUM) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUM THEN REWRITE_TAC [] THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [simple_rv])) THEN STRIP_TAC THEN ASM_REWRITE_TAC [IMAGE, (← GSYM SIMPLE_IMAGE)], ALL_TAC] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL [GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], REWRITE_TAC [REAL_CONTINUOUS_ON_SIN]], REWRITE_TAC [REAL_CONTINUOUS_ON_CONST]])

  let SMOOTHING_INTEGRAND_MEASURABLE ← prove
    r"!p:A prob_space Y:A->real D:real a b.
    simple_rv p Y /\ &0 < D ==>
    (\t. (abs(simple_char_fn_re p Y (t / D) - exp(--(t pow 2 / &2))) +
          abs(simple_char_fn_im p Y (t / D))) / t)
    real_measurable_on real_interval[a,b]"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_MEASURABLE_ON_DIV THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_ABS THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\t:real. simple_char_fn_re (p:A prob_space) (Y:A->real) (t / D)) =
         (\t. simple_char_fn_re p Y t) o (\t. t * inv D)") SUBST1_TAC THENL [REWRITE_TAC [o_DEF, real_div], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_CHAR_FN_RE_CONTINUOUS THEN ASM_REWRITE_TAC [], SET_TAC []]], GEN_REWRITE_TAC LAND_CONV [(← GSYM o_DEF)] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN REWRITE_TAC [REAL_CONTINUOUS_ON_EXP] THEN SET_TAC []]], SUBGOAL_THEN (← q r"(\t:real. simple_char_fn_im (p:A prob_space) (Y:A->real) (t / D)) =
        (\t. simple_char_fn_im p Y t) o (\t. t * inv D)") SUBST1_TAC THENL [REWRITE_TAC [o_DEF, real_div], ALL_TAC] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC (← q r"(:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_CHAR_FN_IM_CONTINUOUS THEN ASM_REWRITE_TAC [], SET_TAC []]]], SET_TAC []], REWRITE_TAC [REAL_CLOSED_REAL_INTERVAL]], MATCH_MP_TAC CONTINUOUS_IMP_REAL_MEASURABLE_ON THEN REWRITE_TAC [REAL_CONTINUOUS_ON_ID], SUBGOAL_THEN (← q r"{x:real | x = &0} = {&0}") SUBST1_TAC THENL [SET_TAC [], REWRITE_TAC [REAL_NEGLIGIBLE_SING]]])

  let SMOOTHING_INTEGRAND_INTEGRABLE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> &0 <= x + &1")
    let r2 ← REAL_ARITH (← q r"&0 <= x ==> --x <= &0")
    let r3 ← REAL_ARITH (← q r"a <= b ==> c <= a ==> c <= b")
    let r4 ← REAL_ARITH (← q r"&0 <= a /\ &0 <= b ==> &0 <= a + b")
    prove
      r"!p:A prob_space Y TT.
      simple_rv p Y /\ &0 < TT
      ==> (\t. (abs(simple_char_fn_re p Y t - exp(--(t pow 2 / &2))) +
                abs(simple_char_fn_im p Y t)) / t)
          real_integrable_on real_interval[&0, TT]"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?M:real. !x:A. x IN prob_carrier p ==> abs((Y:A->real) x) <= M") STRIP_ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. abs((Y:A->real) x)")] SIMPLE_RV_BOUNDED) THEN ASM_SIMP_TAC [SIMPLE_RV_ABS] THEN MESON_TAC [REAL_ABS_ABS], ALL_TAC] THEN MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_AE_BY_INTEGRABLE_IMP_INTEGRABLE THEN EXISTS_TAC (← q r"(\t:real. TT * (M pow 2 + &1) / &2 + M):real->real") THEN EXISTS_TAC (← q r"{&0:real}") THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"&1"), (← q r"&0"), (← q r"TT:real")] SMOOTHING_INTEGRAND_MEASURABLE) THEN ASM_REWRITE_TAC [REAL_LT_01, REAL_DIV_1], REWRITE_TAC [REAL_INTEGRABLE_CONST], REWRITE_TAC [REAL_NEGLIGIBLE_SING], X_GEN_TAC (← q r"t:real") THEN REWRITE_TAC [IN_DIFF, IN_SING, IN_REAL_INTERVAL] THEN BETA_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < t") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs((abs (simple_char_fn_re (p:A prob_space) (Y:A->real) t -
       exp (--(t pow 2 / &2))) +
       abs (simple_char_fn_im p Y t)) / t) =
       (abs (simple_char_fn_re p Y t - exp (--(t pow 2 / &2))) +
       abs (simple_char_fn_im p Y t)) / t") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [MATCH_MP_TAC r4 THEN REWRITE_TAC [REAL_ABS_POS], ASM_REAL_ARITH_TAC], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN SUBGOAL_THEN (← q r"simple_char_fn_re (p:A prob_space) (Y:A->real) t <= &1") ASSUME_TAC THENL [REWRITE_TAC [simple_char_fn_re] THEN SUBGOAL_THEN (← q r"&1 = simple_expectation (p:A prob_space) (\x:A. &1)") SUBST1_TAC THENL [REWRITE_TAC [SIMPLE_EXPECTATION_CONST], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN ASM_REWRITE_TAC [], REWRITE_TAC [SIMPLE_RV_CONST], GEN_TAC THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (Y:A->real) x") COS_BOUNDS) THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 - t pow 2 * M pow 2 / &2 <=
       simple_char_fn_re (p:A prob_space) (Y:A->real) t") ASSUME_TAC THENL [REWRITE_TAC [simple_char_fn_re] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
        (\x:A. &1 - (t * (Y:A->real) x) pow 2 / &2)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"&1 - t pow 2 * M pow 2 / &2 =
         simple_expectation (p:A prob_space)
           (\x:A. &1 - t pow 2 * M pow 2 / &2)") SUBST1_TAC THENL [REWRITE_TAC [SIMPLE_EXPECTATION_CONST], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST], SUBGOAL_THEN (← q r"(\x:A. &1 - (t * (Y:A->real) x) pow 2 / &2) =
          (\x. (\y:real. &1 - (t * y) pow 2 / &2) (Y x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN REFL_TAC, MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN ASM_REWRITE_TAC []], BETA_TAC THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(t * (Y:A->real) x) pow 2 <= t pow 2 * M pow 2") MP_TAC THENL [REWRITE_TAC [REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_LE_POW_2] THEN ONCE_REWRITE_TAC [(← GSYM REAL_POW2_ABS)] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC [REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [real_div] THEN REAL_ARITH_TAC]], MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. &1 - (t * (Y:A->real) x) pow 2 / &2) =
         (\x. (\y:real. &1 - (t * y) pow 2 / &2) (Y x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN REFL_TAC, MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (Y:A->real) x") ONE_MINUS_COS_LE) THEN REWRITE_TAC [real_div] THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(simple_char_fn_im (p:A prob_space) (Y:A->real) t)
       <= t * M") ASSUME_TAC THENL [REWRITE_TAC [simple_char_fn_im] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
        (\x:A. abs(sin(t * (Y:A->real) x)))") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_ABS_LE THEN MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space) (\x:A. t * M)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. abs(sin(t * (Y:A->real) x))) =
          (\x. (\y:real. abs(sin(t * y))) (Y x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN REFL_TAC, MATCH_MP_TAC SIMPLE_RV_REAL_COMPOSE THEN ASM_REWRITE_TAC []], REWRITE_TAC [SIMPLE_RV_CONST], GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"t * (Y:A->real) x") REAL_ABS_SIN_BOUND_LE) THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs t = t") SUBST1_TAC THENL [REWRITE_TAC [REAL_ABS_REFL] THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC r3 THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]], REWRITE_TAC [SIMPLE_EXPECTATION_CONST] THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--(t pow 2 / &2)) <= &1") ASSUME_TAC THENL [GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_EXP_0)] THEN REWRITE_TAC [REAL_EXP_MONO_LE] THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_LE_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&1 - t pow 2 / &2 <= exp(--(t pow 2 / &2))") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"t pow 2 / &2") ONE_MINUS_EXP_NEG_LE) THEN SUBGOAL_THEN (← q r"&0 <= t pow 2 / &2") MP_TAC THENL [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC [REAL_LE_POW_2] THEN REAL_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(simple_char_fn_re (p:A prob_space) (Y:A->real) t -
       exp(--(t pow 2 / &2))) <= t pow 2 * M pow 2 / &2 + t pow 2 / &2") ASSUME_TAC THENL [MP_TAC (← ASSUME (← q r"&1 - t pow 2 * M pow 2 / &2 <=
        simple_char_fn_re (p:A prob_space) (Y:A->real) t")) THEN MP_TAC (← ASSUME (← q r"simple_char_fn_re (p:A prob_space) (Y:A->real) t <= &1")) THEN MP_TAC (← ASSUME (← q r"&1 - t pow 2 / &2 <= exp(--(t pow 2 / &2))")) THEN MP_TAC (← ASSUME (← q r"exp(--(t pow 2 / &2)) <= &1")) THEN REWRITE_TAC [real_div] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(t pow 2 * M pow 2 / &2 + t pow 2 / &2) + t * M") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"t pow 2 * M pow 2 / &2 + t pow 2 / &2 =
        t pow 2 * (M pow 2 + &1) / &2") SUBST1_TAC THENL [REWRITE_TAC [real_div] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"t pow 2 * (M pow 2 + &1) / &2 + t * M =
        t * (t * (M pow 2 + &1) / &2 + M)") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2, real_div] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(TT * (M pow 2 + &1) / &2 + M) * t =
        t * (TT * (M pow 2 + &1) / &2 + M)") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [MATCH_MP_TAC r1 THEN REWRITE_TAC [REAL_LE_POW_2], REAL_ARITH_TAC]], REAL_ARITH_TAC]]]])

  let COS_LIPSCHITZ ← prove
    r"!a b. abs(cos a - cos b) <= abs(a - b)"
    (REPEAT GEN_TAC THEN MP_TAC (← ISPECL [(← q r"(a + b) / &2"), (← q r"(a - b) / &2")] COS_ADD) THEN MP_TAC (← ISPECL [(← q r"(a + b) / &2"), (← q r"(a - b) / &2")] COS_SUB) THEN SUBGOAL_THEN (← q r"(a + b) / &2 + (a - b) / &2 = a /\
                (a + b) / &2 - (a - b) / &2 = b") (fun th => REWRITE_TAC [th]) THENL [CONV_TAC REAL_FIELD, ALL_TAC] THEN REPEAT DISCH_TAC THEN SUBGOAL_THEN (← q r"cos a - cos b = -- &2 * sin((a + b) / &2) * sin((a - b) / &2)") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_NEG, REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&2 * &1 * abs((a - b) / &2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN CONJ_TAC THENL [REWRITE_TAC [SIN_BOUND], REWRITE_TAC [REAL_ABS_SIN_BOUND_LE]]], REWRITE_TAC [REAL_ABS_DIV, REAL_ABS_NUM] THEN REAL_ARITH_TAC])

  let SIN_LIPSCHITZ ← prove
    r"!a b. abs(sin a - sin b) <= abs(a - b)"
    (REPEAT GEN_TAC THEN MP_TAC (← ISPECL [(← q r"(a + b) / &2"), (← q r"(a - b) / &2")] SIN_ADD) THEN MP_TAC (← ISPECL [(← q r"(a + b) / &2"), (← q r"(a - b) / &2")] SIN_SUB) THEN SUBGOAL_THEN (← q r"(a + b) / &2 + (a - b) / &2 = a /\
                (a + b) / &2 - (a - b) / &2 = b") (fun th => REWRITE_TAC [th]) THENL [CONV_TAC REAL_FIELD, ALL_TAC] THEN REPEAT DISCH_TAC THEN SUBGOAL_THEN (← q r"sin a - sin b = &2 * cos((a + b) / &2) * sin((a - b) / &2)") SUBST1_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&2 * &1 * abs((a - b) / &2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS, COS_BOUND, REAL_ABS_SIN_BOUND_LE]], REWRITE_TAC [REAL_ABS_DIV, REAL_ABS_NUM] THEN REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { SIMPLE_EXPECTATION_TRAPEZOIDAL_FOURIER, FEJER_KERNEL_REAL_EQ_SINC_SQUARED,
           FEJER_KERNEL_REAL_INTEGRAL, COS_HAS_REAL_INTEGRAL, T_COS_HAS_REAL_INTEGRAL,
           FEJER_KERNEL_REAL_COSINE, SIMPLE_CHAR_FN_RE_CONTINUOUS,
           SIMPLE_CHAR_FN_IM_CONTINUOUS, SMOOTHING_INTEGRAND_MEASURABLE,
           SMOOTHING_INTEGRAND_INTEGRABLE, COS_LIPSCHITZ, SIN_LIPSCHITZ }
  -- @@RETURN END

end HolProbability.CharacteristicFunctions

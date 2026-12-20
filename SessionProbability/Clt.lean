/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/clt.ml                                        . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/Clt.lean

  The session half of the clt.ml translation: it supplies HolProbability.Clt's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/clt.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.Clt
import SessionLibrary.Binomial
import SessionLibrary.Frag
import SessionLibrary.Wo
import SessionLibrary.Card
import SessionLibrary.Prime
import SessionLibrary.GroupTheory
import SessionLibrary.Products
import SessionLibrary.Floor
import SessionMultiLib.Misc
import SessionLibrary.Iter
import SessionMultiLib.Metric
import SessionMultiLib.Homology
import SessionLibrary.Matroids
import SessionMultiLib.Vectors
import SessionLibrary.Permutations
import SessionMultiLib.Determinants
import SessionMultiLib.Topology
import SessionMultiLib.Convex
import SessionMultiLib.Paths
import SessionMultiLib.Polytope
import SessionMultiLib.Degree
import SessionMultiLib.Derivatives
import SessionMultiLib.Integration
import SessionMultiLib.Measure
import SessionMultiLib.ComplexAlgebra
import SessionMultiLib.Complexes
import SessionMultiLib.Canal
import SessionMultiLib.Transcendentals
import SessionMultiLib.RealAnalysis
import SessionMultiLib.LpSpaces
import SessionMultiLib.Fourier
import SessionLibrary.InclusionExclusion
import SessionProbability.Measure
import SessionProbability.RandomVariables
import SessionProbability.Independence
import SessionProbability.Expectation
import SessionProbability.Martingales
import SessionProbability.MartingaleConvergence
import SessionProbability.CharacteristicFunctions

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.Clt

/-- The core theorems clt.ml uses. -/
def core1 : HolProbability.Clt.CoreThms1 where
  ABS_GE_IN_EVENTS := SessionProbability.CharacteristicFunctions.«ABS_GE_IN_EVENTS»
  ADD1 := Session.ADD1
  ADD_ASSOC := Session.ADD_ASSOC
  ADD_CLAUSES := Session.ADD_CLAUSES
  ADD_SYM := Session.ADD_SYM
  ALMOST_SURELY_COUNTABLE_INTER := SessionProbability.Expectation.«ALMOST_SURELY_COUNTABLE_INTER»
  ALMOST_SURELY_INTER := SessionProbability.Expectation.«ALMOST_SURELY_INTER»
  ALMOST_SURELY_SUBSET := SessionProbability.Expectation.«ALMOST_SURELY_SUBSET»
  ALMOST_SURE_IMP_IN_PROB := SessionProbability.Expectation.«ALMOST_SURE_IMP_IN_PROB»
  ALWAYS_EVENTUALLY := SessionMultiLib.Metric.«ALWAYS_EVENTUALLY»
  ARITH := Session.ARITH
  ARITH_EQ := Session.ARITH_EQ
  BETA_THM := Session.BETA_THM
  BOUNDED_CONTINUOUS_TRIG_APPROX := SessionProbability.CharacteristicFunctions.«BOUNDED_CONTINUOUS_TRIG_APPROX»
  BOUNDED_CONVERGENCE_EXPECTATION := SessionProbability.Expectation.«BOUNDED_CONVERGENCE_EXPECTATION»
  BOUNDED_CONVERGENCE_EXPECTATION_GEN := SessionProbability.Expectation.«BOUNDED_CONVERGENCE_EXPECTATION_GEN»
  BOUNDED_EXPECTATION_ADD := SessionProbability.Expectation.«BOUNDED_EXPECTATION_ADD»
  BOUNDED_EXPECTATION_CMUL := SessionProbability.Expectation.«BOUNDED_EXPECTATION_CMUL»
  BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ := SessionProbability.CharacteristicFunctions.«BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ»
  CDF_BOUNDS_FROM_TIGHTNESS := SessionProbability.CharacteristicFunctions.«CDF_BOUNDS_FROM_TIGHTNESS»
  CDF_LE_INTEGRAL_BOUNDED := SessionProbability.CharacteristicFunctions.«CDF_LE_INTEGRAL_BOUNDED»
  CDF_SIMPLE_AGREE := SessionProbability.CharacteristicFunctions.«CDF_SIMPLE_AGREE»
  CHAR_FN_IM_BOUND := SessionProbability.Expectation.«CHAR_FN_IM_BOUND»
  CHAR_FN_RE_BOUND := SessionProbability.Expectation.«CHAR_FN_RE_BOUND»
  CHAR_FN_RE_ZERO := SessionProbability.Expectation.«CHAR_FN_RE_ZERO»
  CHEBYSHEV_INEQUALITY := SessionProbability.Expectation.«CHEBYSHEV_INEQUALITY»
  CONTINUOUS_AT_SEQUENTIALLY := SessionMultiLib.Topology.«CONTINUOUS_AT_SEQUENTIALLY»
  CONTINUOUS_LIMIT_SANDWICH := SessionProbability.CharacteristicFunctions.«CONTINUOUS_LIMIT_SANDWICH»
  CONVERGENCE_SET_IN_EVENTS := SessionProbability.CharacteristicFunctions.«CONVERGENCE_SET_IN_EVENTS»
  CONVERGENT_BOUNDED_INCREASING := SessionMultiLib.Misc.«CONVERGENT_BOUNDED_INCREASING»
  CONVERGENT_REAL_BOUNDED_MONOTONE := SessionMultiLib.RealAnalysis.«CONVERGENT_REAL_BOUNDED_MONOTONE»
  CONVERGES_L2_IMP_IN_PROB := SessionProbability.Expectation.«CONVERGES_L2_IMP_IN_PROB»
  COS_0 := SessionMultiLib.Transcendentals.«COS_0»
  COS_ADD := SessionMultiLib.Transcendentals.«COS_ADD»
  COS_APPROX_BOUND := SessionProbability.CharacteristicFunctions.«COS_APPROX_BOUND»
  COS_BOUND := SessionMultiLib.Transcendentals.«COS_BOUND»
  COS_BOUNDS := SessionMultiLib.Transcendentals.«COS_BOUNDS»
  COS_LIPSCHITZ := SessionProbability.CharacteristicFunctions.«COS_LIPSCHITZ»
  COS_NEG := SessionMultiLib.Transcendentals.«COS_NEG»
  COS_PI2 := SessionMultiLib.Transcendentals.«COS_PI2»
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  COUNTABLE_SING := SessionLibrary.Card.«COUNTABLE_SING»
  COVARIANCE_ALT := SessionProbability.Expectation.«COVARIANCE_ALT»
  COVARIANCE_SHIFT := SessionProbability.Expectation.«COVARIANCE_SHIFT»
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  DIRICHLET_INTEGRAL := SessionProbability.CharacteristicFunctions.«DIRICHLET_INTEGRAL»
  DISJOINT := Session.DISJOINT
  DISJOINT_EMPTY := Session.DISJOINT_EMPTY
  DIST_FN_LE_1 := SessionProbability.Expectation.«DIST_FN_LE_1»
  DIST_FN_MONO := SessionProbability.Expectation.«DIST_FN_MONO»
  DIST_FN_NONNEG := SessionProbability.Expectation.«DIST_FN_NONNEG»
  DOMINATED_CONVERGENCE := SessionProbability.Expectation.«DOMINATED_CONVERGENCE»
  DOMINATED_CONVERGENCE_NULL := SessionProbability.Expectation.«DOMINATED_CONVERGENCE_NULL»
  EMPTY_UNION := Session.EMPTY_UNION
  EQ_SYM_EQ := Session.EQ_SYM_EQ
  EQ_TRANS := Session.EQ_TRANS
  ETA_AX := Session.ETA_AX
  EVEN := Session.EVEN
  EVENTUALLY_AT_POSINFINITY := SessionMultiLib.Topology.«EVENTUALLY_AT_POSINFINITY»
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EVEN_ADD := Session.EVEN_ADD
  EVEN_DOUBLE := Session.EVEN_DOUBLE
  EXPECTATION_ABS_BOUND := SessionProbability.Expectation.«EXPECTATION_ABS_BOUND»
  EXPECTATION_ABS_LE := SessionProbability.Expectation.«EXPECTATION_ABS_LE»
  EXPECTATION_ADD := SessionProbability.Expectation.«EXPECTATION_ADD»
  EXPECTATION_BOUND := SessionProbability.Expectation.«EXPECTATION_BOUND»
  EXPECTATION_CMUL := SessionProbability.Expectation.«EXPECTATION_CMUL»
  EXPECTATION_CONST := SessionProbability.Expectation.«EXPECTATION_CONST»
  EXPECTATION_EXT := SessionProbability.Expectation.«EXPECTATION_EXT»
  EXPECTATION_INDICATOR := SessionProbability.Expectation.«EXPECTATION_INDICATOR»
  EXPECTATION_MIN_ABS_LIMIT := SessionProbability.Expectation.«EXPECTATION_MIN_ABS_LIMIT»
  EXPECTATION_MONO := SessionProbability.Expectation.«EXPECTATION_MONO»
  EXPECTATION_NEG := SessionProbability.Expectation.«EXPECTATION_NEG»
  EXPECTATION_NEG_INTEGRABLE := SessionProbability.Expectation.«EXPECTATION_NEG_INTEGRABLE»
  EXPECTATION_NONNEG_EQ_NN := SessionProbability.Expectation.«EXPECTATION_NONNEG_EQ_NN»
  EXPECTATION_POS := SessionProbability.Expectation.«EXPECTATION_POS»
  EXPECTATION_PRODUCT_INDEP_SIMPLE := SessionProbability.Expectation.«EXPECTATION_PRODUCT_INDEP_SIMPLE»
  EXPECTATION_SIMPLE_AGREE := SessionProbability.Expectation.«EXPECTATION_SIMPLE_AGREE»
  EXPECTATION_SUB := SessionProbability.Expectation.«EXPECTATION_SUB»
  EXPECTATION_SUM := SessionProbability.Expectation.«EXPECTATION_SUM»
  EXP_DIFF_LE := SessionProbability.CharacteristicFunctions.«EXP_DIFF_LE»
  EXP_EQ_0 := Session.EXP_EQ_0
  EXP_LOG := SessionMultiLib.Transcendentals.«EXP_LOG»
  EXTENSION := Session.EXTENSION
  FINITE_DELETE := Session.FINITE_DELETE
  FINITE_DIFF := Session.FINITE_DIFF
  FINITE_EMPTY := Session.FINITE_EMPTY
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_IMP_COUNTABLE := SessionLibrary.Card.«FINITE_IMP_COUNTABLE»
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_RESTRICT := Session.FINITE_RESTRICT
  FINITE_SUBSET := Session.FINITE_SUBSET
  FIRST_BOREL_CANTELLI := SessionProbability.Independence.«FIRST_BOREL_CANTELLI»
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FROM_INTER_NUMSEG := SessionMultiLib.Misc.«FROM_INTER_NUMSEG»
  FROM_INTER_NUMSEG_MAX := SessionMultiLib.Misc.«FROM_INTER_NUMSEG_MAX»
  FUN_EQ_THM := Session.FUN_EQ_THM
  GAUSSIAN_INTEGRAL_TRIG_POLY := SessionProbability.CharacteristicFunctions.«GAUSSIAN_INTEGRAL_TRIG_POLY»
  GE := Session.GE
  GSEQ_MONOTONE := SessionProbability.Expectation.«GSEQ_MONOTONE»
  GSEQ_POS := SessionProbability.Expectation.«GSEQ_POS»
  GSEQ_SUC_GT := SessionProbability.Expectation.«GSEQ_SUC_GT»
  HAS_REAL_DERIVATIVE_ID := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_ID»
  HAS_REAL_DERIVATIVE_LMUL_WITHIN := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_LMUL_WITHIN»
  HAS_REAL_INTEGRAL_BOUND := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_BOUND»
  HAS_REAL_INTEGRAL_CONST := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_CONST»
  HAS_REAL_INTEGRAL_EQ := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_EQ»
  HAS_REAL_INTEGRAL_SUBSTITUTION_STRONG := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_SUBSTITUTION_STRONG»
  IMAGE_CLAUSES := Session.IMAGE_CLAUSES
  IMAGE_EQ := Session.IMAGE_EQ
  IMAGE_EQ_EMPTY := Session.IMAGE_EQ_EMPTY
  IMAGE_UNION := Session.IMAGE_UNION
  IMP_CONJ := Session.IMP_CONJ
  IMP_IMP := Session.IMP_IMP
  IN := Session.IN
  INDEP_RV_IMP_RV := SessionProbability.Expectation.«INDEP_RV_IMP_RV»
  INDICATOR_FN_INTER := SessionProbability.Martingales.«INDICATOR_FN_INTER»
  INF_FINITE := Session.INF_FINITE
  INTEGRABLE_ABS := SessionProbability.Expectation.«INTEGRABLE_ABS»
  INTEGRABLE_ADD := SessionProbability.Expectation.«INTEGRABLE_ADD»
  INTEGRABLE_BOUNDED := SessionProbability.Expectation.«INTEGRABLE_BOUNDED»
  INTEGRABLE_CMUL := SessionProbability.Expectation.«INTEGRABLE_CMUL»
  INTEGRABLE_CONST := SessionProbability.Expectation.«INTEGRABLE_CONST»
  INTEGRABLE_COS_CMUL := SessionProbability.Expectation.«INTEGRABLE_COS_CMUL»
  INTEGRABLE_DOMINATED := SessionProbability.Expectation.«INTEGRABLE_DOMINATED»
  INTEGRABLE_IMP_RANDOM_VARIABLE := SessionProbability.Expectation.«INTEGRABLE_IMP_RANDOM_VARIABLE»
  INTEGRABLE_INDICATOR := SessionProbability.Expectation.«INTEGRABLE_INDICATOR»
  INTEGRABLE_MAX := SessionProbability.Expectation.«INTEGRABLE_MAX»
  INTEGRABLE_MIN := SessionProbability.Expectation.«INTEGRABLE_MIN»
/-- The core theorems clt.ml uses. -/
def core2 : HolProbability.Clt.CoreThms2 where
  INTEGRABLE_MUL_INDICATOR_FN := SessionProbability.Expectation.«INTEGRABLE_MUL_INDICATOR_FN»
  INTEGRABLE_MUL_SQUARE := SessionProbability.Expectation.«INTEGRABLE_MUL_SQUARE»
  INTEGRABLE_NEG := SessionProbability.Expectation.«INTEGRABLE_NEG»
  INTEGRABLE_NEG_PART := SessionProbability.Expectation.«INTEGRABLE_NEG_PART»
  INTEGRABLE_POS_PART := SessionProbability.Expectation.«INTEGRABLE_POS_PART»
  INTEGRABLE_SIMPLE := SessionProbability.Expectation.«INTEGRABLE_SIMPLE»
  INTEGRABLE_SIN_CMUL := SessionProbability.Expectation.«INTEGRABLE_SIN_CMUL»
  INTEGRABLE_SUB := SessionProbability.Expectation.«INTEGRABLE_SUB»
  INTEGRABLE_SUM := SessionProbability.Expectation.«INTEGRABLE_SUM»
  INTEGRABLE_SUM_SQUARE := SessionProbability.Expectation.«INTEGRABLE_SUM_SQUARE»
  INTEGRAL_BOUNDED_LE_CDF := SessionProbability.CharacteristicFunctions.«INTEGRAL_BOUNDED_LE_CDF»
  INTERS_0 := Session.INTERS_0
  INTERS_1 := Session.INTERS_1
  INTERS_2 := Session.INTERS_2
  INTERS_GSPEC := Session.INTERS_GSPEC
  INTERS_INSERT := Session.INTERS_INSERT
  INTERS_UNION := Session.INTERS_UNION
  INTER_ASSOC := Session.INTER_ASSOC
  INTER_COMM := Session.INTER_COMM
  INTER_UNIV := Session.INTER_UNIV
  IN_DELETE := Session.IN_DELETE
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_FROM := SessionMultiLib.Misc.«IN_FROM»
  IN_IMAGE := Session.IN_IMAGE
  IN_INSERT := Session.IN_INSERT
  IN_INTER := Session.IN_INTER
  IN_INTERS := Session.IN_INTERS
  IN_NUMSEG := Session.IN_NUMSEG
  IN_REAL_INTERVAL := SessionMultiLib.Misc.«IN_REAL_INTERVAL»
  IN_SING := Session.IN_SING
  IN_UNION := Session.IN_UNION
  IN_UNIONS := Session.IN_UNIONS
  IN_UNIV := Session.IN_UNIV
  ITERATE_UNION := Session.ITERATE_UNION
  KOLMOGOROV_MAXIMAL_INEQ_SHIFTED := SessionProbability.Expectation.«KOLMOGOROV_MAXIMAL_INEQ_SHIFTED»
  LE := Session.LE
  LE_0 := Session.LE_0
  LE_1 := Session.LE_1
  LE_ADD := Session.LE_ADD
  LE_ADDR := Session.LE_ADDR
  LE_REFL := Session.LE_REFL
  LE_TRANS := Session.LE_TRANS
  LIFT_DROP := SessionMultiLib.Vectors.«LIFT_DROP»
  LIMSUP_EVENTS_ALT := SessionProbability.Independence.«LIMSUP_EVENTS_ALT»
  LIMSUP_EVENTS_IN_EVENTS := SessionProbability.Independence.«LIMSUP_EVENTS_IN_EVENTS»
  LOG_LOWER_BOUND := SessionProbability.CharacteristicFunctions.«LOG_LOWER_BOUND»
  LT := Session.LT
  LTE_TRANS := Session.LTE_TRANS
  LT_0 := Session.LT_0
  LT_IMP_LE := Session.LT_IMP_LE
  LT_NZ := Session.LT_NZ
  MCT_NN_EXPECTATION_INTEGRABLE := SessionProbability.Expectation.«MCT_NN_EXPECTATION_INTEGRABLE»
  MCT_NN_EXPECTATION_RV := SessionProbability.Expectation.«MCT_NN_EXPECTATION_RV»
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  MONOIDAL_REAL_MUL := Session.MONOIDAL_REAL_MUL
  MONOTONE_CONTINUITY_DENSE := SessionProbability.CharacteristicFunctions.«MONOTONE_CONTINUITY_DENSE»
  MONO_EXISTS := Session.MONO_EXISTS
  MULT_CLAUSES := Session.MULT_CLAUSES
  MUTUALLY_INDEP_RV_SUM_INDEP_RV := SessionProbability.CharacteristicFunctions.«MUTUALLY_INDEP_RV_SUM_INDEP_RV»
  NETLIMIT_WITHINREAL := SessionMultiLib.RealAnalysis.«NETLIMIT_WITHINREAL»
  NN_EXPECTATION_EXT := SessionProbability.Expectation.«NN_EXPECTATION_EXT»
  NN_EXPECTATION_MIN_LIMIT := SessionProbability.Expectation.«NN_EXPECTATION_MIN_LIMIT»
  NN_EXPECTATION_SIMPLE := SessionProbability.Expectation.«NN_EXPECTATION_SIMPLE»
  NONDECREASING_CONVERGENCE_GSEQ := SessionProbability.Expectation.«NONDECREASING_CONVERGENCE_GSEQ»
  NONNEG_APPROX_INDEX_FINITE := SessionProbability.Expectation.«NONNEG_APPROX_INDEX_FINITE»
  NONNEG_PARTIAL_SUMS_UNBOUNDED := SessionProbability.Independence.«NONNEG_PARTIAL_SUMS_UNBOUNDED»
  NONNEG_SIMPLE_FN_APPROX_CONVERGES := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_CONVERGES»
  NONNEG_SIMPLE_FN_APPROX_IN_GRID := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_IN_GRID»
  NONNEG_SIMPLE_FN_APPROX_LE := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_LE»
  NONNEG_SIMPLE_FN_APPROX_MONO := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_MONO»
  NONNEG_SIMPLE_FN_APPROX_NONNEG := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_NONNEG»
  NONNEG_SIMPLE_FN_APPROX_RV := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_RV»
  NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV»
  NONNEG_SLLN := SessionProbability.Expectation.«NONNEG_SLLN»
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_INSERT_EMPTY := Session.NOT_INSERT_EMPTY
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_LE := Session.NOT_LE
  NOT_LT := Session.NOT_LT
  NOT_SUC := Session.NOT_SUC
  NUMSEG_SING := Session.NUMSEG_SING
  NUM_COUNTABLE := SessionLibrary.Card.«NUM_COUNTABLE»
  ONE_MINUS_COS_LE := SessionProbability.CharacteristicFunctions.«ONE_MINUS_COS_LE»
  PI_POS := SessionMultiLib.Transcendentals.«PI_POS»
  POW_2_SQRT_ABS := Session.POW_2_SQRT_ABS
  PROB_ADDITIVE := SessionProbability.Measure.«PROB_ADDITIVE»
  PROB_CARRIER_IN_EVENTS := SessionProbability.Measure.«PROB_CARRIER_IN_EVENTS»
  PROB_CARRIER_NONEMPTY := SessionProbability.Expectation.«PROB_CARRIER_NONEMPTY»
  PROB_COMPL := SessionProbability.Measure.«PROB_COMPL»
  PROB_COMPL_IN_EVENTS := SessionProbability.Measure.«PROB_COMPL_IN_EVENTS»
  PROB_CONTINUITY_FROM_ABOVE := SessionProbability.RandomVariables.«PROB_CONTINUITY_FROM_ABOVE»
  PROB_CONTINUITY_FROM_BELOW := SessionProbability.RandomVariables.«PROB_CONTINUITY_FROM_BELOW»
  PROB_COUNTABLE_INTERS_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_INTERS_IN_EVENTS»
  PROB_COUNTABLE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_UNION_IN_EVENTS»
  PROB_DIFF_IN_EVENTS := SessionProbability.Measure.«PROB_DIFF_IN_EVENTS»
  PROB_DIFF_SUBSET := SessionProbability.Measure.«PROB_DIFF_SUBSET»
  PROB_EMPTY := SessionProbability.Measure.«PROB_EMPTY»
  PROB_FINITE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_FINITE_UNION_IN_EVENTS»
  PROB_INDEXED_INTER_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_INTER_IN_EVENTS»
  PROB_INDEXED_UNION_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_UNION_IN_EVENTS»
  PROB_INTER_IN_EVENTS := SessionProbability.Measure.«PROB_INTER_IN_EVENTS»
  PROB_LE_1 := SessionProbability.Measure.«PROB_LE_1»
  PROB_MONO := SessionProbability.Measure.«PROB_MONO»
  PROB_POSITIVE := SessionProbability.Measure.«PROB_POSITIVE»
  PROB_SPACE := SessionProbability.Measure.«PROB_SPACE»
  PROB_SPACE_SIGMA_ALGEBRA := SessionProbability.Measure.«PROB_SPACE_SIGMA_ALGEBRA»
  PROB_STRICT_INEQ_LIMIT := SessionProbability.Expectation.«PROB_STRICT_INEQ_LIMIT»
  PROB_SUBADDITIVE := SessionProbability.Measure.«PROB_SUBADDITIVE»
  PROB_UNION := SessionProbability.Measure.«PROB_UNION»
  PROB_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_UNION_IN_EVENTS»
  PRODUCT_ABS := SessionLibrary.Products.«PRODUCT_ABS»
  PRODUCT_CLAUSES := Session.PRODUCT_CLAUSES
  PRODUCT_CLAUSES_NUMSEG := SessionLibrary.Products.«PRODUCT_CLAUSES_NUMSEG»
  PRODUCT_CONST := SessionLibrary.Products.«PRODUCT_CONST»
  PRODUCT_CONST_NUMSEG := SessionLibrary.Products.«PRODUCT_CONST_NUMSEG»
  PRODUCT_EQ := SessionLibrary.Products.«PRODUCT_EQ»
  PRODUCT_EQ_0 := SessionLibrary.Products.«PRODUCT_EQ_0»
  PRODUCT_LE := SessionLibrary.Products.«PRODUCT_LE»
  PRODUCT_LE_NUMSEG := SessionLibrary.Products.«PRODUCT_LE_NUMSEG»
  PRODUCT_POS_LE_NUMSEG := SessionLibrary.Products.«PRODUCT_POS_LE_NUMSEG»
  PRODUCT_UNION := SessionLibrary.Products.«PRODUCT_UNION»
  RANDOM_VARIABLE_ABS := SessionProbability.Expectation.«RANDOM_VARIABLE_ABS»
  RANDOM_VARIABLE_ADD := SessionProbability.Expectation.«RANDOM_VARIABLE_ADD»
  RANDOM_VARIABLE_CMUL := SessionProbability.Expectation.«RANDOM_VARIABLE_CMUL»
  RANDOM_VARIABLE_COMP_CONTINUOUS := SessionProbability.Expectation.«RANDOM_VARIABLE_COMP_CONTINUOUS»
  RANDOM_VARIABLE_CONST := SessionProbability.RandomVariables.«RANDOM_VARIABLE_CONST»
  RANDOM_VARIABLE_COS := SessionProbability.Expectation.«RANDOM_VARIABLE_COS»
  RANDOM_VARIABLE_LEVEL_SET := SessionProbability.Expectation.«RANDOM_VARIABLE_LEVEL_SET»
  RANDOM_VARIABLE_MAX := SessionProbability.Expectation.«RANDOM_VARIABLE_MAX»
/-- The core theorems clt.ml uses. -/
def core3 : HolProbability.Clt.CoreThms3 where
  RANDOM_VARIABLE_MIN := SessionProbability.Expectation.«RANDOM_VARIABLE_MIN»
  RANDOM_VARIABLE_MUL := SessionProbability.Expectation.«RANDOM_VARIABLE_MUL»
  RANDOM_VARIABLE_NEG := SessionProbability.RandomVariables.«RANDOM_VARIABLE_NEG»
  RANDOM_VARIABLE_POW := SessionProbability.Expectation.«RANDOM_VARIABLE_POW»
  RANDOM_VARIABLE_SHIFT := SessionProbability.Expectation.«RANDOM_VARIABLE_SHIFT»
  RANDOM_VARIABLE_SIN := SessionProbability.Expectation.«RANDOM_VARIABLE_SIN»
  RANDOM_VARIABLE_SQUARE := SessionProbability.Expectation.«RANDOM_VARIABLE_SQUARE»
  RANDOM_VARIABLE_SUB := SessionProbability.Expectation.«RANDOM_VARIABLE_SUB»
  RANDOM_VARIABLE_SUB_CONST := SessionProbability.Expectation.«RANDOM_VARIABLE_SUB_CONST»
  RANDOM_VARIABLE_SUM := SessionProbability.Expectation.«RANDOM_VARIABLE_SUM»
  REALLIM_1_OVER_N_OFFSET := SessionMultiLib.RealAnalysis.«REALLIM_1_OVER_N_OFFSET»
  REALLIM_ABS := SessionMultiLib.RealAnalysis.«REALLIM_ABS»
  REALLIM_ADD := SessionMultiLib.RealAnalysis.«REALLIM_ADD»
  REALLIM_ATREAL := SessionMultiLib.RealAnalysis.«REALLIM_ATREAL»
  REALLIM_AT_POSINFINITY := SessionMultiLib.RealAnalysis.«REALLIM_AT_POSINFINITY»
  REALLIM_CONST := SessionMultiLib.RealAnalysis.«REALLIM_CONST»
  REALLIM_INV_SQRT_SUC := SessionProbability.CharacteristicFunctions.«REALLIM_INV_SQRT_SUC»
  REALLIM_LE := SessionMultiLib.RealAnalysis.«REALLIM_LE»
  REALLIM_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_LMUL»
  REALLIM_MUL := SessionMultiLib.RealAnalysis.«REALLIM_MUL»
  REALLIM_NEG := SessionMultiLib.RealAnalysis.«REALLIM_NEG»
  REALLIM_NULL_COMPARISON := SessionMultiLib.RealAnalysis.«REALLIM_NULL_COMPARISON»
  REALLIM_NULL_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_NULL_LMUL»
  REALLIM_POW := SessionMultiLib.RealAnalysis.«REALLIM_POW»
  REALLIM_POW_EXP_NEG_PERTURB := SessionProbability.CharacteristicFunctions.«REALLIM_POW_EXP_NEG_PERTURB»
  REALLIM_REAL_CONTINUOUS_FUNCTION := SessionMultiLib.RealAnalysis.«REALLIM_REAL_CONTINUOUS_FUNCTION»
  REALLIM_RMUL := SessionMultiLib.RealAnalysis.«REALLIM_RMUL»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
  REALLIM_SUB := SessionMultiLib.RealAnalysis.«REALLIM_SUB»
  REALLIM_SUBSEQUENCE := SessionProbability.CharacteristicFunctions.«REALLIM_SUBSEQUENCE»
  REALLIM_SUBSEQ_SAME_LIMIT := SessionProbability.CharacteristicFunctions.«REALLIM_SUBSEQ_SAME_LIMIT»
  REALLIM_SUM := SessionMultiLib.RealAnalysis.«REALLIM_SUM»
  REALLIM_TRANSFORM := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM»
  REALLIM_TRANSFORM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM_EVENTUALLY»
  REALLIM_UBOUND := SessionMultiLib.RealAnalysis.«REALLIM_UBOUND»
  REALLIM_UNIQUE := SessionMultiLib.RealAnalysis.«REALLIM_UNIQUE»
  REAL_ABS_0 := Session.REAL_ABS_0
  REAL_ABS_ABS := Session.REAL_ABS_ABS
  REAL_ABS_BOUNDS := Session.REAL_ABS_BOUNDS
  REAL_ABS_DIV := Session.REAL_ABS_DIV
  REAL_ABS_INV := Session.REAL_ABS_INV
  REAL_ABS_MUL := Session.REAL_ABS_MUL
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_NZ := Session.REAL_ABS_NZ
  REAL_ABS_POS := Session.REAL_ABS_POS
  REAL_ABS_POW := Session.REAL_ABS_POW
  REAL_ABS_REFL := Session.REAL_ABS_REFL
  REAL_ABS_SUB := Session.REAL_ABS_SUB
  REAL_ABS_TRIANGLE := Session.REAL_ABS_TRIANGLE
  REAL_ABS_ZERO := Session.REAL_ABS_ZERO
  REAL_ADD_ASSOC := Session.REAL_ADD_ASSOC
  REAL_ADD_LDISTRIB := Session.REAL_ADD_LDISTRIB
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ADD_RDISTRIB := Session.REAL_ADD_RDISTRIB
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ARCH := Session.REAL_ARCH
  REAL_ARCH_INV := Session.REAL_ARCH_INV
  REAL_ARCH_SIMPLE := Session.REAL_ARCH_SIMPLE
  REAL_BOUNDED_POS_LT := SessionMultiLib.RealAnalysis.«REAL_BOUNDED_POS_LT»
  REAL_CESARO_MEAN := SessionProbability.Expectation.«REAL_CESARO_MEAN»
  REAL_CLOSED_UNIV := SessionMultiLib.Metric.«REAL_CLOSED_UNIV»
  REAL_COMPACT_INTERVAL := SessionMultiLib.Metric.«REAL_COMPACT_INTERVAL»
  REAL_COMPACT_UNIFORMLY_CONTINUOUS := SessionMultiLib.RealAnalysis.«REAL_COMPACT_UNIFORMLY_CONTINUOUS»
  REAL_CONTINUOUS_ATREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ATREAL»
  REAL_CONTINUOUS_ATREAL_WITHINREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ATREAL_WITHINREAL»
  REAL_CONTINUOUS_AT_COS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_COS»
  REAL_CONTINUOUS_AT_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_ID»
  REAL_CONTINUOUS_AT_SIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_SIN»
  REAL_CONTINUOUS_AT_SQRT := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_SQRT»
  REAL_CONTINUOUS_CONST := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_CONST»
  REAL_CONTINUOUS_CONTINUOUS_ATREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_CONTINUOUS_ATREAL»
  REAL_CONTINUOUS_DIV_ATREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_DIV_ATREAL»
  REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET»
  REAL_CONTINUOUS_INV := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_INV»
  REAL_CONTINUOUS_INV_WITHINREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_INV_WITHINREAL»
  REAL_CONTINUOUS_MAX := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_MAX»
  REAL_CONTINUOUS_MIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_MIN»
  REAL_CONTINUOUS_MUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_MUL»
  REAL_CONTINUOUS_ON_COMPOSE := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_COMPOSE»
  REAL_CONTINUOUS_ON_CONST := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_CONST»
  REAL_CONTINUOUS_ON_COS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_COS»
  REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN»
  REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT»
  REAL_CONTINUOUS_ON_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_ID»
  REAL_CONTINUOUS_ON_LMUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_LMUL»
  REAL_CONTINUOUS_ON_MUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_MUL»
  REAL_CONTINUOUS_ON_RMUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_RMUL»
  REAL_CONTINUOUS_ON_SIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SIN»
  REAL_CONTINUOUS_ON_SUB := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SUB»
  REAL_CONTINUOUS_SUB := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_SUB»
  REAL_CONTINUOUS_WITHINREAL_COMPOSE := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_WITHINREAL_COMPOSE»
  REAL_CONTINUOUS_WITHINREAL_SUBSET := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_WITHINREAL_SUBSET»
  REAL_CONTINUOUS_WITHIN_COS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_WITHIN_COS»
  REAL_CONTINUOUS_WITHIN_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_WITHIN_ID»
  REAL_CONTINUOUS_WITHIN_SIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_WITHIN_SIN»
  REAL_CONVERGENT_IMP_BOUNDED := SessionMultiLib.RealAnalysis.«REAL_CONVERGENT_IMP_BOUNDED»
  REAL_DIFF_SQ_BOUND := SessionProbability.CharacteristicFunctions.«REAL_DIFF_SQ_BOUND»
  REAL_DIV_LMUL := Session.REAL_DIV_LMUL
  REAL_DIV_REFL := Session.REAL_DIV_REFL
  REAL_DIV_RMUL := Session.REAL_DIV_RMUL
  REAL_EQ_ADD_LCANCEL := Session.REAL_EQ_ADD_LCANCEL
  REAL_EQ_IMP_LE := Session.REAL_EQ_IMP_LE
  REAL_EQ_MUL_LCANCEL := Session.REAL_EQ_MUL_LCANCEL
  REAL_EXP_0 := SessionMultiLib.Transcendentals.«REAL_EXP_0»
  REAL_EXP_ADD := SessionMultiLib.Transcendentals.«REAL_EXP_ADD»
  REAL_EXP_LE_X := SessionMultiLib.Transcendentals.«REAL_EXP_LE_X»
  REAL_EXP_MONO_LE := SessionMultiLib.Transcendentals.«REAL_EXP_MONO_LE»
  REAL_EXP_MONO_LT := SessionMultiLib.Transcendentals.«REAL_EXP_MONO_LT»
  REAL_EXP_N := SessionMultiLib.Transcendentals.«REAL_EXP_N»
  REAL_EXP_POS_LE := SessionMultiLib.Transcendentals.«REAL_EXP_POS_LE»
  REAL_HALF := SessionMultiLib.Misc.«REAL_HALF»
  REAL_INTEGRABLE_0 := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_0»
  REAL_INTEGRABLE_CONST := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_CONST»
  REAL_INTEGRABLE_INTEGRAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_INTEGRAL»
  REAL_INTEGRABLE_NEG := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_NEG»
  REAL_INTEGRABLE_ON_EMPTY := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_ON_EMPTY»
  REAL_INTEGRABLE_ON_SUBINTERVAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_ON_SUBINTERVAL»
  REAL_INTEGRABLE_SUB := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_SUB»
  REAL_INTEGRAL_0 := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_0»
  REAL_INTEGRAL_ABS_BOUND_INTEGRAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_ABS_BOUND_INTEGRAL»
  REAL_INTEGRAL_COMBINE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_COMBINE»
  REAL_INTEGRAL_CONST := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_CONST»
  REAL_INTEGRAL_EQ := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_EQ»
  REAL_INTEGRAL_NEG := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_NEG»
  REAL_INTEGRAL_REFL := SessionProbability.CharacteristicFunctions.«REAL_INTEGRAL_REFL»
  REAL_INTEGRAL_REFLECT := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_REFLECT»
  REAL_INTEGRAL_SUB := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_SUB»
  REAL_INTEGRAL_UNIQUE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_UNIQUE»
  REAL_INTERVAL_EQ_EMPTY := SessionMultiLib.Misc.«REAL_INTERVAL_EQ_EMPTY»
  REAL_INV_0 := Session.REAL_INV_0
  REAL_INV_1 := Session.REAL_INV_1
/-- The core theorems clt.ml uses. -/
def core4 : HolProbability.Clt.CoreThms4 where
  REAL_INV_INV := Session.REAL_INV_INV
  REAL_INV_LE_1 := Session.REAL_INV_LE_1
  REAL_INV_MUL := Session.REAL_INV_MUL
  REAL_INV_NEG := Session.REAL_INV_NEG
  REAL_LEBESGUE_MEASURABLE_INTERVAL := SessionMultiLib.RealAnalysis.«REAL_LEBESGUE_MEASURABLE_INTERVAL»
  REAL_LET_TRANS := Session.REAL_LET_TRANS
  REAL_LE_ADD := Session.REAL_LE_ADD
  REAL_LE_ADD2 := Session.REAL_LE_ADD2
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_DIV := Session.REAL_LE_DIV
  REAL_LE_DIV2_EQ := Session.REAL_LE_DIV2_EQ
  REAL_LE_INV := Session.REAL_LE_INV
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_INV_EQ := Session.REAL_LE_INV_EQ
  REAL_LE_LADD_IMP := Session.REAL_LE_LADD_IMP
  REAL_LE_LDIV_EQ := Session.REAL_LE_LDIV_EQ
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_LMUL_EQ := Session.REAL_LE_LMUL_EQ
  REAL_LE_MAX := Session.REAL_LE_MAX
  REAL_LE_MIN := Session.REAL_LE_MIN
  REAL_LE_MUL := Session.REAL_LE_MUL
  REAL_LE_MUL2 := Session.REAL_LE_MUL2
  REAL_LE_MUL_EQ := Session.REAL_LE_MUL_EQ
  REAL_LE_NEG2 := Session.REAL_LE_NEG2
  REAL_LE_POW_2 := Session.REAL_LE_POW_2
  REAL_LE_RADD := Session.REAL_LE_RADD
  REAL_LE_RDIV_EQ := Session.REAL_LE_RDIV_EQ
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_RMUL_EQ := Session.REAL_LE_RMUL_EQ
  REAL_LE_RSQRT := Session.REAL_LE_RSQRT
  REAL_LE_SQUARE_ABS := Session.REAL_LE_SQUARE_ABS
  REAL_LE_SUB_LADD := Session.REAL_LE_SUB_LADD
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LTE_ADD2 := Session.REAL_LTE_ADD2
  REAL_LTE_TRANS := Session.REAL_LTE_TRANS
  REAL_LT_01 := Session.REAL_LT_01
  REAL_LT_DIV := Session.REAL_LT_DIV
  REAL_LT_DIV2_EQ := Session.REAL_LT_DIV2_EQ
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_IMP_NZ := Session.REAL_LT_IMP_NZ
  REAL_LT_INF_FINITE := Session.REAL_LT_INF_FINITE
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_LT_INV2 := Session.REAL_LT_INV2
  REAL_LT_LDIV_EQ := Session.REAL_LT_LDIV_EQ
  REAL_LT_LMUL := Session.REAL_LT_LMUL
  REAL_LT_LMUL_EQ := Session.REAL_LT_LMUL_EQ
  REAL_LT_MIN := Session.REAL_LT_MIN
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_LT_MUL2 := Session.REAL_LT_MUL2
  REAL_LT_POW_2 := Session.REAL_LT_POW_2
  REAL_LT_RDIV_EQ := Session.REAL_LT_RDIV_EQ
  REAL_LT_REFL := Session.REAL_LT_REFL
  REAL_LT_RMUL := Session.REAL_LT_RMUL
  REAL_LT_TRANS := Session.REAL_LT_TRANS
  REAL_MAX_LE := Session.REAL_MAX_LE
  REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE := SessionMultiLib.RealAnalysis.«REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE»
  REAL_MEASURABLE_ON_COMPOSE_CONTINUOUS := SessionMultiLib.RealAnalysis.«REAL_MEASURABLE_ON_COMPOSE_CONTINUOUS»
  REAL_MEASURABLE_ON_INV := SessionMultiLib.RealAnalysis.«REAL_MEASURABLE_ON_INV»
  REAL_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET := SessionMultiLib.RealAnalysis.«REAL_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET»
  REAL_MEASURABLE_ON_MUL := SessionMultiLib.RealAnalysis.«REAL_MEASURABLE_ON_MUL»
  REAL_MIN_LE := Session.REAL_MIN_LE
  REAL_MIN_MIN := Session.REAL_MIN_MIN
  REAL_MUL_AC := Session.REAL_MUL_AC
  REAL_MUL_ASSOC := Session.REAL_MUL_ASSOC
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LINV := Session.REAL_MUL_LINV
  REAL_MUL_LNEG := Session.REAL_MUL_LNEG
  REAL_MUL_LZERO := Session.REAL_MUL_LZERO
  REAL_MUL_RID := Session.REAL_MUL_RID
  REAL_MUL_RINV := Session.REAL_MUL_RINV
  REAL_MUL_RNEG := Session.REAL_MUL_RNEG
  REAL_MUL_RZERO := Session.REAL_MUL_RZERO
  REAL_MUL_SYM := Session.REAL_MUL_SYM
  REAL_NEGLIGIBLE_SING := SessionMultiLib.RealAnalysis.«REAL_NEGLIGIBLE_SING»
  REAL_NEG_0 := Session.REAL_NEG_0
  REAL_NEG_ADD := Session.REAL_NEG_ADD
  REAL_NEG_MUL2 := Session.REAL_NEG_MUL2
  REAL_NEG_NEG := Session.REAL_NEG_NEG
  REAL_NEG_SUB := Session.REAL_NEG_SUB
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_NOT_LT := Session.REAL_NOT_LT
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_LE := Session.REAL_OF_NUM_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_MUL := Session.REAL_OF_NUM_MUL
  REAL_OF_NUM_SUB := Session.REAL_OF_NUM_SUB
  REAL_OF_NUM_SUC := Session.REAL_OF_NUM_SUC
  REAL_OPEN_UNIV := SessionMultiLib.Metric.«REAL_OPEN_UNIV»
  REAL_POS := Session.REAL_POS
  REAL_POW2_ABS := Session.REAL_POW2_ABS
  REAL_POW_1 := Session.REAL_POW_1
  REAL_POW_1_LE := Session.REAL_POW_1_LE
  REAL_POW_1_LT := Session.REAL_POW_1_LT
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_ADD := Session.REAL_POW_ADD
  REAL_POW_DIFF_BOUND := SessionProbability.CharacteristicFunctions.«REAL_POW_DIFF_BOUND»
  REAL_POW_DIV := Session.REAL_POW_DIV
  REAL_POW_EQ_0 := Session.REAL_POW_EQ_0
  REAL_POW_INV := Session.REAL_POW_INV
  REAL_POW_LE := Session.REAL_POW_LE
  REAL_POW_LE2 := Session.REAL_POW_LE2
  REAL_POW_LE2_REV := Session.REAL_POW_LE2_REV
  REAL_POW_LT := Session.REAL_POW_LT
  REAL_POW_MUL := Session.REAL_POW_MUL
  REAL_POW_NEG := Session.REAL_POW_NEG
  REAL_POW_ONE := Session.REAL_POW_ONE
  REAL_POW_POW := Session.REAL_POW_POW
  REAL_POW_ZERO := Session.REAL_POW_ZERO
  REAL_SERIES_FROM := SessionMultiLib.RealAnalysis.«REAL_SERIES_FROM»
  REAL_SERIES_TERMS_TOZERO := SessionMultiLib.RealAnalysis.«REAL_SERIES_TERMS_TOZERO»
  REAL_SQ_LE_ABS := SessionProbability.CharacteristicFunctions.«REAL_SQ_LE_ABS»
  REAL_SUB_0 := Session.REAL_SUB_0
  REAL_SUB_LDISTRIB := Session.REAL_SUB_LDISTRIB
  REAL_SUB_LE := Session.REAL_SUB_LE
  REAL_SUB_LT := Session.REAL_SUB_LT
  REAL_SUB_RDISTRIB := Session.REAL_SUB_RDISTRIB
  REAL_SUB_REFL := Session.REAL_SUB_REFL
  REAL_SUB_RZERO := Session.REAL_SUB_RZERO
  REAL_SUMMABLE_ADD := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_ADD»
  REAL_SUMMABLE_BOUND_PARTIAL := SessionProbability.Expectation.«REAL_SUMMABLE_BOUND_PARTIAL»
  REAL_SUMMABLE_CAUCHY := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_CAUCHY»
  REAL_SUMMABLE_COMPARISON := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_COMPARISON»
  REAL_SUMMABLE_EQ := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_EQ»
  REAL_SUMMABLE_LMUL := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_LMUL»
  REAL_SUMMABLE_ZETA_INTEGER := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_ZETA_INTEGER»
  REAL_TENDSTO := SessionMultiLib.RealAnalysis.«REAL_TENDSTO»
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  RV_LEVEL_GE_IN_EVENTS := SessionProbability.Expectation.«RV_LEVEL_GE_IN_EVENTS»
  RV_LEVEL_GT_IN_EVENTS := SessionProbability.Expectation.«RV_LEVEL_GT_IN_EVENTS»
  RV_PREIMAGE_GE := SessionProbability.RandomVariables.«RV_PREIMAGE_GE»
/-- The core theorems clt.ml uses. -/
def core5 : HolProbability.Clt.CoreThms5 where
  RV_PREIMAGE_LT := SessionProbability.RandomVariables.«RV_PREIMAGE_LT»
  SECOND_BOREL_CANTELLI := SessionProbability.Independence.«SECOND_BOREL_CANTELLI»
  SIGMA_ALGEBRA_CARRIER := SessionProbability.Measure.«SIGMA_ALGEBRA_CARRIER»
  SIGMA_ALGEBRA_EMPTY := SessionProbability.Measure.«SIGMA_ALGEBRA_EMPTY»
  SIGMA_ALGEBRA_INTER := SessionProbability.Measure.«SIGMA_ALGEBRA_INTER»
  SIMPLE_CHAR_FN_SUM_IID_TRIANGLE := SessionProbability.CharacteristicFunctions.«SIMPLE_CHAR_FN_SUM_IID_TRIANGLE»
  SIMPLE_EXPECTATION_CMUL := SessionProbability.Expectation.«SIMPLE_EXPECTATION_CMUL»
  SIMPLE_EXPECTATION_COMPOSE_SUM := SessionProbability.CharacteristicFunctions.«SIMPLE_EXPECTATION_COMPOSE_SUM»
  SIMPLE_EXPECTATION_CONST := SessionProbability.Expectation.«SIMPLE_EXPECTATION_CONST»
  SIMPLE_EXPECTATION_EXT := SessionProbability.Expectation.«SIMPLE_EXPECTATION_EXT»
  SIMPLE_EXPECTATION_INDICATOR := SessionProbability.Expectation.«SIMPLE_EXPECTATION_INDICATOR»
  SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP := SessionProbability.CharacteristicFunctions.«SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP»
  SIMPLE_EXPECTATION_SUM_FINITE := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUM_FINITE»
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SIMPLE_RV_CMUL := SessionProbability.Expectation.«SIMPLE_RV_CMUL»
  SIMPLE_RV_COMPOSE_SUM_INDICATOR := SessionProbability.CharacteristicFunctions.«SIMPLE_RV_COMPOSE_SUM_INDICATOR»
  SIMPLE_RV_CONST := SessionProbability.Expectation.«SIMPLE_RV_CONST»
  SIMPLE_RV_GAP_BELOW := SessionProbability.Expectation.«SIMPLE_RV_GAP_BELOW»
  SIMPLE_RV_INDICATOR := SessionProbability.Expectation.«SIMPLE_RV_INDICATOR»
  SIMPLE_RV_MUL := SessionProbability.Expectation.«SIMPLE_RV_MUL»
  SIMPLE_RV_REAL_COMPOSE := SessionProbability.CharacteristicFunctions.«SIMPLE_RV_REAL_COMPOSE»
  SIMPLE_RV_SUB := SessionProbability.Expectation.«SIMPLE_RV_SUB»
  SINC_INTEGRAL_BOUND := SessionProbability.CharacteristicFunctions.«SINC_INTEGRAL_BOUND»
  SIN_0 := SessionMultiLib.Transcendentals.«SIN_0»
  SIN_ADD := SessionMultiLib.Transcendentals.«SIN_ADD»
  SIN_APPROX_BOUND := SessionProbability.CharacteristicFunctions.«SIN_APPROX_BOUND»
  SIN_BOUND := SessionMultiLib.Transcendentals.«SIN_BOUND»
  SIN_CIRCLE := SessionMultiLib.Transcendentals.«SIN_CIRCLE»
  SIN_LIPSCHITZ := SessionProbability.CharacteristicFunctions.«SIN_LIPSCHITZ»
  SIN_NEG := SessionMultiLib.Transcendentals.«SIN_NEG»
  SIN_PI2 := SessionMultiLib.Transcendentals.«SIN_PI2»
  SIN_SUB := SessionMultiLib.Transcendentals.«SIN_SUB»
  SKOLEM_THM := Session.SKOLEM_THM
  SLLN_SUBSEQ_GSEQ := SessionProbability.Expectation.«SLLN_SUBSEQ_GSEQ»
  SQRT_0 := Session.SQRT_0
  SQRT_MONO_LE := Session.SQRT_MONO_LE
  SQRT_POS_LE := Session.SQRT_POS_LE
  SQRT_POS_LT := Session.SQRT_POS_LT
  SQRT_POW2 := Session.SQRT_POW2
  SQRT_POW_2 := Session.SQRT_POW_2
  STD_NORMAL_CDF_CONTINUOUS := SessionProbability.CharacteristicFunctions.«STD_NORMAL_CDF_CONTINUOUS»
  STEP_D_BOUND := SessionProbability.CharacteristicFunctions.«STEP_D_BOUND»
  SUBSET := Session.SUBSET
  SUBSET_REAL_INTERVAL := SessionMultiLib.Misc.«SUBSET_REAL_INTERVAL»
  SUBSET_TRANS := Session.SUBSET_TRANS
  SUBSET_UNIV := Session.SUBSET_UNIV
  SUB_0 := Session.SUB_0
  SUC_SUB1 := Session.SUC_SUB1
  SUM_0 := Session.SUM_0
  SUM_ABS_LE := Session.SUM_ABS_LE
  SUM_ABS_NUMSEG := Session.SUM_ABS_NUMSEG
  SUM_ADD_NUMSEG := Session.SUM_ADD_NUMSEG
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_COMBINE_L := Session.SUM_COMBINE_L
  SUM_COMBINE_R := Session.SUM_COMBINE_R
  SUM_CONST_NUMSEG := Session.SUM_CONST_NUMSEG
  SUM_DELETE := Session.SUM_DELETE
  SUM_DIFFS_ALT := Session.SUM_DIFFS_ALT
  SUM_EQ := Session.SUM_EQ
  SUM_EQ_0 := Session.SUM_EQ_0
  SUM_EQ_0_NUMSEG := Session.SUM_EQ_0_NUMSEG
  SUM_EQ_NUMSEG := Session.SUM_EQ_NUMSEG
  SUM_LE_NUMSEG := Session.SUM_LE_NUMSEG
  SUM_LMUL := Session.SUM_LMUL
  SUM_NEG := Session.SUM_NEG
  SUM_OFFSET := Session.SUM_OFFSET
  SUM_OFFSET_0 := Session.SUM_OFFSET_0
  SUM_POS_LE := Session.SUM_POS_LE
  SUM_POS_LE_NUMSEG := Session.SUM_POS_LE_NUMSEG
  SUM_RESTRICT_SET := Session.SUM_RESTRICT_SET
  SUM_RMUL := Session.SUM_RMUL
  SUM_SING := Session.SUM_SING
  SUM_SING_NUMSEG := Session.SUM_SING_NUMSEG
  SUM_SUBSET_SIMPLE := Session.SUM_SUBSET_SIMPLE
  SUM_SUB_NUMSEG := Session.SUM_SUB_NUMSEG
  SUM_TRIV_NUMSEG := Session.SUM_TRIV_NUMSEG
  SUP_FINITE := Session.SUP_FINITE
  S_SQ_DECOMP_BOUND := SessionProbability.CharacteristicFunctions.«S_SQ_DECOMP_BOUND»
  TAIL_PROB_SUMMABLE := SessionProbability.Expectation.«TAIL_PROB_SUMMABLE»
  TENDSTO_REAL := SessionMultiLib.RealAnalysis.«TENDSTO_REAL»
  TIGHT_HELLY_LIMIT_PROPER := SessionProbability.CharacteristicFunctions.«TIGHT_HELLY_LIMIT_PROPER»
  TRIVIAL_LIMIT_SEQUENTIALLY := SessionMultiLib.Metric.«TRIVIAL_LIMIT_SEQUENTIALLY»
  TRUNCATED_VARIANCE_SUMMABLE := SessionProbability.Expectation.«TRUNCATED_VARIANCE_SUMMABLE»
  UNIONS_GSPEC := Session.UNIONS_GSPEC
  UNIONS_IMAGE := Session.UNIONS_IMAGE
  UNION_EMPTY := Session.UNION_EMPTY
  UNIV_NOT_EMPTY := Session.UNIV_NOT_EMPTY
  VARIANCE_ALT := SessionProbability.Expectation.«VARIANCE_ALT»
  VARIANCE_NONNEG := SessionProbability.Expectation.«VARIANCE_NONNEG»
  VARIANCE_SHIFT := SessionProbability.Expectation.«VARIANCE_SHIFT»
  VARIANCE_SUM_UNCORRELATED := SessionProbability.Expectation.«VARIANCE_SUM_UNCORRELATED»
  WITHINREAL_UNIV := SessionMultiLib.RealAnalysis.«WITHINREAL_UNIV»
  almost_surely := SessionProbability.Expectation.«almost_surely»
  cdf := SessionProbability.Expectation.«cdf»
  char_fn_im := SessionProbability.Expectation.«char_fn_im»
  char_fn_re := SessionProbability.Expectation.«char_fn_re»
  converges_in_distribution := SessionProbability.CharacteristicFunctions.«converges_in_distribution»
  converges_in_prob := SessionProbability.Expectation.«converges_in_prob»
  dist_fn_seq := SessionProbability.CharacteristicFunctions.«dist_fn_seq»
  distribution_fn := SessionProbability.Expectation.«distribution_fn»
  expectation := SessionProbability.Expectation.«expectation»
  «from» := SessionMultiLib.Misc.«from»
  indep_events_seq := SessionProbability.Independence.«indep_events_seq»
  indep_rv := SessionProbability.Expectation.«indep_rv»
  indicator_fn := SessionProbability.RandomVariables.«indicator_fn»
  integrable := SessionProbability.Expectation.«integrable»
  limsup_events := SessionProbability.Independence.«limsup_events»
  mutually_indep_rv := SessionProbability.CharacteristicFunctions.«mutually_indep_rv»
  nonneg_simple_fn_approx := SessionProbability.Expectation.«nonneg_simple_fn_approx»
  null_event := SessionProbability.Expectation.«null_event»
  num_WOP := Session.num_WOP
  o_DEF := Session.o_DEF
  prob_carrier := SessionProbability.Measure.«prob_carrier»
  product := Session.product
  random_variable := SessionProbability.RandomVariables.«random_variable»
  real_abs := Session.real_abs
  real_bounded := SessionMultiLib.Metric.«real_bounded»
  real_continuous_atreal := SessionMultiLib.RealAnalysis.«real_continuous_atreal»
  real_div := Session.real_div
  real_ge := Session.real_ge
  real_gt := Session.real_gt
  real_max := Session.real_max
  real_min := Session.real_min
  real_pow := Session.real_pow
  real_sub := Session.real_sub
  real_summable := SessionMultiLib.RealAnalysis.«real_summable»
  real_sums := SessionMultiLib.RealAnalysis.«real_sums»
  real_uniformly_continuous_on := SessionMultiLib.RealAnalysis.«real_uniformly_continuous_on»
  simple_rv := SessionProbability.Expectation.«simple_rv»
  tendsto_real := SessionMultiLib.RealAnalysis.«tendsto_real»
  tight_sequence := SessionProbability.CharacteristicFunctions.«tight_sequence»
  variance := SessionProbability.Expectation.«variance»

/-- What clt.ml uses from Session. -/
def deps : HolProbability.Clt.CltDeps where
  new_definition s := do ExceptT.mk (Session.new_definition (← HolLight.q s))
  define s := do ExceptT.mk (Session.define (← HolLight.q s))
  ARITH_RULE t := ExceptT.mk (Session.ARITH_RULE t)
  ARITH_TAC := Session.ARITH_TAC
  new_recursive_definition ax s := do
    ExceptT.mk (Session.new_recursive_definition ax (← HolLight.q s))
  LIST_INDUCT_TAC := Session.LIST_INDUCT_TAC
  ASM_ARITH_TAC := Session.ASM_ARITH_TAC
  MESON ths t := ExceptT.mk (Session.MESON ths t)
  MESON_TAC := Session.MESON_TAC
  ASM_MESON_TAC := Session.ASM_MESON_TAC
  METIS_TAC := Session.METIS_TAC
  ASM_METIS_TAC := Session.ASM_METIS_TAC
  SET_RULE t := ExceptT.mk (Session.SET_RULE t)
  SET_TAC := Session.SET_TAC
  TAUT t := ExceptT.mk (Session.TAUT t)
  ITAUT t := ExceptT.mk (Session.ITAUT t)
  REAL_ARITH t := ExceptT.mk (Session.REAL_ARITH t)
  REAL_FIELD t := ExceptT.mk (Session.REAL_FIELD t)
  REAL_ARITH_TAC := Session.REAL_ARITH_TAC
  ASM_REAL_ARITH_TAC := Session.ASM_REAL_ARITH_TAC
  INDUCT_TAC := Session.INDUCT_TAC
  INT_ARITH t := ExceptT.mk (Session.INT_ARITH t)
  INT_ARITH_TAC := Session.INT_ARITH_TAC
  ASM_INT_ARITH_TAC := Session.ASM_INT_ARITH_TAC
  INTEGER_RULE t := ExceptT.mk (Session.INTEGER_RULE t)
  INTEGER_TAC := Session.INTEGER_TAC
  NUMBER_RULE := Session.NUMBER_RULE
  NUM_REDUCE_CONV := Session.NUM_REDUCE_CONV
  INT_REDUCE_CONV := Session.INT_REDUCE_CONV
  INT_RED_CONV := Session.INT_RED_CONV
  INT_REM_DOWN_CONV := Session.INT_REM_DOWN_CONV
  HAS_SIZE_CONV := Session.HAS_SIZE_CONV
  let_CONV := Session.let_CONV
  num_CONV := Session.num_CONV
  mk_numeral := Session.mk_numeral
  LET_TAC := Session.LET_TAC
  GROUP_RULE t := ExceptT.mk (SessionLibrary.GroupTheory.GROUP_RULE t)
  basic_ss := Session.basic_ss
  NUM_SUB_CONV := Session.NUM_SUB_CONV
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  NUM_EQ_CONV := Session.NUM_EQ_CONV
  NUM_DIV_CONV := Session.NUM_DIV_CONV
  EXP_MOD_CONV := Session.EXP_MOD_CONV
  EXPAND_CASES_CONV := Session.EXPAND_CASES_CONV
  DIVIDES_CONV := SessionLibrary.Prime.DIVIDES_CONV
  COPRIME_CONV := SessionLibrary.Prime.COPRIME_CONV
  FAIL_TAC := HolCore.Tactics.FAIL_TAC
  ALPHA_CONV v := pure (.ok (fun tm => pure (HolCore.Equal.ALPHA_CONV v tm)))
  ETA_CONV t := pure (Session.ETA_CONV t)
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  SELECT_CONV t := pure (Session.SELECT_CONV t)
  core1 := core1
  core2 := core2
  core3 := core3
  core4 := core4
  core5 := core5

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in clt.ml order. -/
initialize BClt01 : HolProbability.Clt.Clt01 ←
  ioB "setupClt01" (HolProbability.Clt.setupClt01 deps).run
initialize BClt02 : HolProbability.Clt.Clt02 ←
  ioB "setupClt02" (HolProbability.Clt.setupClt02 deps BClt01).run
initialize BClt03 : HolProbability.Clt.Clt03 ←
  ioB "setupClt03" (HolProbability.Clt.setupClt03 deps BClt02).run
initialize BClt04 : HolProbability.Clt.Clt04 ←
  ioB "setupClt04" (HolProbability.Clt.setupClt04 deps BClt01 BClt02 BClt03).run
initialize BClt05 : HolProbability.Clt.Clt05 ←
  ioB "setupClt05" (HolProbability.Clt.setupClt05 deps BClt04).run
initialize BClt06 : HolProbability.Clt.Clt06 ←
  ioB "setupClt06" (HolProbability.Clt.setupClt06 deps BClt05).run
initialize BClt07 : HolProbability.Clt.Clt07 ←
  ioB "setupClt07" (HolProbability.Clt.setupClt07 deps BClt01 BClt05 BClt06).run
initialize BClt08 : HolProbability.Clt.Clt08 ←
  ioB "setupClt08" (HolProbability.Clt.setupClt08 deps BClt01 BClt02 BClt03 BClt05 BClt06 BClt07).run
initialize BClt09 : HolProbability.Clt.Clt09 ←
  ioB "setupClt09" (HolProbability.Clt.setupClt09 deps BClt08).run
initialize BClt10 : HolProbability.Clt.Clt10 ←
  ioB "setupClt10" (HolProbability.Clt.setupClt10 deps BClt09).run
initialize BClt11 : HolProbability.Clt.Clt11 ←
  ioB "setupClt11" (HolProbability.Clt.setupClt11 deps BClt03 BClt09).run
initialize BClt12 : HolProbability.Clt.Clt12 ←
  ioB "setupClt12" (HolProbability.Clt.setupClt12 deps BClt02 BClt08 BClt09 BClt10 BClt11).run
initialize BClt13 : HolProbability.Clt.Clt13 ←
  ioB "setupClt13" (HolProbability.Clt.setupClt13 deps BClt12).run
initialize BClt14 : HolProbability.Clt.Clt14 ←
  ioB "setupClt14" (HolProbability.Clt.setupClt14 deps BClt12 BClt13).run
initialize BClt15 : HolProbability.Clt.Clt15 ←
  ioB "setupClt15" (HolProbability.Clt.setupClt15 deps BClt02 BClt13 BClt14).run
initialize BClt16 : HolProbability.Clt.Clt16 ←
  ioB "setupClt16" (HolProbability.Clt.setupClt16 deps BClt08 BClt09 BClt12 BClt15).run
initialize BClt17 : HolProbability.Clt.Clt17 ←
  ioB "setupClt17" (HolProbability.Clt.setupClt17 deps BClt01 BClt06).run
initialize BClt18 : HolProbability.Clt.Clt18 ←
  ioB "setupClt18" (HolProbability.Clt.setupClt18 deps BClt05 BClt17).run
initialize BClt19 : HolProbability.Clt.Clt19 ←
  ioB "setupClt19" (HolProbability.Clt.setupClt19 deps BClt03 BClt18).run
initialize BClt20 : HolProbability.Clt.Clt20 ←
  ioB "setupClt20" (HolProbability.Clt.setupClt20 deps BClt19).run
initialize BClt21 : HolProbability.Clt.Clt21 ←
  ioB "setupClt21" (HolProbability.Clt.setupClt21 deps BClt03 BClt18 BClt19 BClt20).run
initialize BClt22 : HolProbability.Clt.Clt22 ←
  ioB "setupClt22" (HolProbability.Clt.setupClt22 deps BClt04 BClt19 BClt20 BClt21).run
initialize BClt23 : HolProbability.Clt.Clt23 ←
  ioB "setupClt23" (HolProbability.Clt.setupClt23 deps BClt04 BClt22).run
initialize BClt24 : HolProbability.Clt.Clt24 ←
  ioB "setupClt24" (HolProbability.Clt.setupClt24 deps BClt01 BClt03 BClt07 BClt22 BClt23).run
initialize BClt25 : HolProbability.Clt.Clt25 ←
  ioB "setupClt25" (HolProbability.Clt.setupClt25 deps BClt13).run
initialize BClt26 : HolProbability.Clt.Clt26 ←
  ioB "setupClt26" (HolProbability.Clt.setupClt26 deps BClt12 BClt13 BClt14 BClt15 BClt25).run
initialize BClt27 : HolProbability.Clt.Clt27 ←
  ioB "setupClt27" (HolProbability.Clt.setupClt27 deps BClt26).run
initialize BClt28 : HolProbability.Clt.Clt28 ←
  ioB "setupClt28" (HolProbability.Clt.setupClt28 deps BClt01 BClt26 BClt27).run
initialize BClt29 : HolProbability.Clt.Clt29 ←
  ioB "setupClt29" (HolProbability.Clt.setupClt29 deps BClt27 BClt28).run
initialize BClt30 : HolProbability.Clt.Clt30 ←
  ioB "setupClt30" (HolProbability.Clt.setupClt30 deps BClt15 BClt26 BClt27 BClt28 BClt29).run
initialize BClt31 : HolProbability.Clt.Clt31 ←
  ioB "setupClt31" (HolProbability.Clt.setupClt31 deps BClt12 BClt26 BClt30).run
initialize BClt32 : HolProbability.Clt.Clt32 ←
  ioB "setupClt32" (HolProbability.Clt.setupClt32 deps BClt12 BClt15 BClt25 BClt26).run
initialize BClt33 : HolProbability.Clt.Clt33 ←
  ioB "setupClt33" (HolProbability.Clt.setupClt33 deps BClt12 BClt13 BClt15 BClt25 BClt26 BClt31 BClt32).run

-- Clt01
def IN_PROB_IMP_IN_DIST : thm := BClt01.IN_PROB_IMP_IN_DIST
def AS_IMP_IN_PROB : thm := BClt01.AS_IMP_IN_PROB
def L2_IMP_IN_DIST : thm := BClt01.L2_IMP_IN_DIST
def AS_IMP_IN_DIST : thm := BClt01.AS_IMP_IN_DIST
def ONE_MINUS_COS_NONNEG : thm := BClt01.ONE_MINUS_COS_NONNEG
def COS_LOWER_BOUND : thm := BClt01.COS_LOWER_BOUND
def CHAR_FN_RE_LOWER_BOUND : thm := BClt01.CHAR_FN_RE_LOWER_BOUND
def CHAR_FN_RE_UPPER_BOUND : thm := BClt01.CHAR_FN_RE_UPPER_BOUND
def TIGHTNESS_FROM_SECOND_MOMENTS : thm := BClt01.TIGHTNESS_FROM_SECOND_MOMENTS
def VARIANCE_MEAN_ZERO : thm := BClt01.VARIANCE_MEAN_ZERO
def INDEP_RV_STRICT_INEQ : thm := BClt01.INDEP_RV_STRICT_INEQ
def NSFA_CDF_CHAR : thm := BClt01.NSFA_CDF_CHAR
def NSFA_CDF_EQUIV : thm := BClt01.NSFA_CDF_EQUIV

-- Clt02
def INDEP_RV_NSFA : thm := BClt02.INDEP_RV_NSFA
def NN_EXPECTATION_PRODUCT_BOUNDED_INDEP : thm := BClt02.NN_EXPECTATION_PRODUCT_BOUNDED_INDEP
def BOUNDED_EXPECTATION_NONNEG_EQ_NN : thm := BClt02.BOUNDED_EXPECTATION_NONNEG_EQ_NN
def INDEP_RV_SHIFT : thm := BClt02.INDEP_RV_SHIFT
def EXPECTATION_PRODUCT_BOUNDED_INDEP : thm := BClt02.EXPECTATION_PRODUCT_BOUNDED_INDEP
def EXPECTATION_TRUNCATION_LIMIT : thm := BClt02.EXPECTATION_TRUNCATION_LIMIT
def INDEP_RV_MIN_CONST : thm := BClt02.INDEP_RV_MIN_CONST
def INDEP_RV_MAX_CONST : thm := BClt02.INDEP_RV_MAX_CONST
def TRUNC_SAME_SIGN : thm := BClt02.TRUNC_SAME_SIGN
def TRUNC_ABS : thm := BClt02.TRUNC_ABS

-- Clt03
def ABS_DIFF_SAME_SIGN : thm := BClt03.ABS_DIFF_SAME_SIGN
def PROD_REARRANGE : thm := BClt03.PROD_REARRANGE
def EXPECTATION_TRUNCATION_PRODUCT_LIMIT : thm := BClt03.EXPECTATION_TRUNCATION_PRODUCT_LIMIT
def EXPECTATION_PRODUCT_INDEP : thm := BClt03.EXPECTATION_PRODUCT_INDEP
def COVARIANCE_INDEP : thm := BClt03.COVARIANCE_INDEP
def ABS_MUL_BOUND : thm := BClt03.ABS_MUL_BOUND
def REALLIM_CONTINUOUS_FUNCTION : thm := BClt03.REALLIM_CONTINUOUS_FUNCTION
def REALLIM_COS : thm := BClt03.REALLIM_COS
def REALLIM_SIN : thm := BClt03.REALLIM_SIN
def REALLIM_TRUNCATION : thm := BClt03.REALLIM_TRUNCATION
def EXPECTATION_PRODUCT_COMPOSE_SIMPLE_INDEP : thm := BClt03.EXPECTATION_PRODUCT_COMPOSE_SIMPLE_INDEP

-- Clt04
def CHAR_FN_ADD_INDEP_RE : thm := BClt04.CHAR_FN_ADD_INDEP_RE
def CHAR_FN_ADD_INDEP_IM : thm := BClt04.CHAR_FN_ADD_INDEP_IM
def SIN_MINUS_X_SQ_BOUND : thm := BClt04.SIN_MINUS_X_SQ_BOUND
def COS_TAYLOR_NONNEG : thm := BClt04.COS_TAYLOR_NONNEG
def COS_TAYLOR_UPPER : thm := BClt04.COS_TAYLOR_UPPER
def COS_TAYLOR_BOUND_4 : thm := BClt04.COS_TAYLOR_BOUND_4
def REALLIM_1_OVER_SUC : thm := BClt04.REALLIM_1_OVER_SUC
def SIN_SCALED_ERROR_VANISHES : thm := BClt04.SIN_SCALED_ERROR_VANISHES
def TAYLOR_REMAINDER_EXPECTATION : thm := BClt04.TAYLOR_REMAINDER_EXPECTATION
def INTEGRABLE_TAYLOR_REMAINDER : thm := BClt04.INTEGRABLE_TAYLOR_REMAINDER

-- Clt05
def CLT_RE_PERTURBATION_VANISHES : thm := BClt05.CLT_RE_PERTURBATION_VANISHES
def CLT_IM_ERROR_VANISHES : thm := BClt05.CLT_IM_ERROR_VANISHES
def CHAR_FN_RE_POW_CONV_EXP : thm := BClt05.CHAR_FN_RE_POW_CONV_EXP
def CHAR_FN_SUM_IID_RE_BOUND : thm := BClt05.CHAR_FN_SUM_IID_RE_BOUND
def CLT_CHAR_FN_CONVERGENCE : thm := BClt05.CLT_CHAR_FN_CONVERGENCE
def CDF_BOUNDS : thm := BClt05.CDF_BOUNDS
def CHAR_FN_RE_DIV : thm := BClt05.CHAR_FN_RE_DIV
def CHAR_FN_IM_DIV : thm := BClt05.CHAR_FN_IM_DIV
def EXPECTATION_LE_CDF : thm := BClt05.EXPECTATION_LE_CDF
def CDF_LE_EXPECTATION : thm := BClt05.CDF_LE_EXPECTATION
def CHAR_FN_SUM_IID_MODULUS_RV : thm := BClt05.CHAR_FN_SUM_IID_MODULUS_RV

-- Clt06
def CHAR_FN_MODULUS_LE : thm := BClt06.CHAR_FN_MODULUS_LE
def CHAR_FN_SUM_IID_IM_SQ_BOUND : thm := BClt06.CHAR_FN_SUM_IID_IM_SQ_BOUND
def REALLIM_SQRT_NULL : thm := BClt06.REALLIM_SQRT_NULL
def CLT_CHAR_FN_IM_CONVERGENCE : thm := BClt06.CLT_CHAR_FN_IM_CONVERGENCE
def TRIG_POLY_WEAK_CONVERGENCE : thm := BClt06.TRIG_POLY_WEAK_CONVERGENCE
def STEP_C_BOUND : thm := BClt06.STEP_C_BOUND

-- Clt07
def WEAK_CONVERGENCE_FROM_CHAR_FN : thm := BClt07.WEAK_CONVERGENCE_FROM_CHAR_FN
def CHAR_FN_DETERMINES_NORMAL_CDF_LIMIT : thm := BClt07.CHAR_FN_DETERMINES_NORMAL_CDF_LIMIT
def LEVY_CONTINUITY_CLT : thm := BClt07.LEVY_CONTINUITY_CLT

-- Clt08
def INTEGRABLE_CLT : thm := BClt08.INTEGRABLE_CLT
def INDEP_RV_NEG : thm := BClt08.INDEP_RV_NEG
def INTEGRABLE_MAX_ZERO_POW2 : thm := BClt08.INTEGRABLE_MAX_ZERO_POW2
def VARIANCE_MAX_ZERO_BOUND : thm := BClt08.VARIANCE_MAX_ZERO_BOUND
def VARIANCE_NEG : thm := BClt08.VARIANCE_NEG
def SUMMABLE_VARIANCE_MAX_ZERO : thm := BClt08.SUMMABLE_VARIANCE_MAX_ZERO
def KOLMOGOROV_SLLN : thm := BClt08.KOLMOGOROV_SLLN

-- Clt09
def KOLMOGOROV_SLLN' : thm := BClt09.KOLMOGOROV_SLLN'
def INDEP_RV_MIN_DIFF_CONST : thm := BClt09.INDEP_RV_MIN_DIFF_CONST
def EQUIDIST_TAIL_PROB_GT : thm := BClt09.EQUIDIST_TAIL_PROB_GT
def RIEMANN_LOWER_MIN : thm := BClt09.RIEMANN_LOWER_MIN
def EXPECTATION_IF_GT : thm := BClt09.EXPECTATION_IF_GT
def REAL_EQ_SQUEEZE_DIV : thm := BClt09.REAL_EQ_SQUEEZE_DIV
def EQUIDIST_NONNEG_MIN_EXPECTATION : thm := BClt09.EQUIDIST_NONNEG_MIN_EXPECTATION
def EQUIDIST_NONNEG_MIN_SQ_EXPECTATION : thm := BClt09.EQUIDIST_NONNEG_MIN_SQ_EXPECTATION
def EQUIDIST_MAX_ZERO : thm := BClt09.EQUIDIST_MAX_ZERO
def EQUIDIST_PROB_LT : thm := BClt09.EQUIDIST_PROB_LT

-- Clt10
def EQUIDIST_NEG_MAX_ZERO : thm := BClt10.EQUIDIST_NEG_MAX_ZERO
def EQUIDIST_NONNEG_EXPECTATION : thm := BClt10.EQUIDIST_NONNEG_EXPECTATION

-- Clt11
def IID_SLLN_NONNEG : thm := BClt11.IID_SLLN_NONNEG

-- Clt12
def IID_SLLN : thm := BClt12.IID_SLLN
def REAL_SUMMABLE_TAIL_BOUND : thm := BClt12.REAL_SUMMABLE_TAIL_BOUND
def FORALL_SHIFT_INDEX : thm := BClt12.FORALL_SHIFT_INDEX
def SUM_REINDEX_SHIFT : thm := BClt12.SUM_REINDEX_SHIFT
def FROM_0_INTER_NUMSEG : thm := BClt12.FROM_0_INTER_NUMSEG
def KOLMOGOROV_CONVERGENCE_CRITERION : thm := BClt12.KOLMOGOROV_CONVERGENCE_CRITERION
def CLAMP_BOUND : thm := BClt12.CLAMP_BOUND
def INTEGRABLE_CLAMP : thm := BClt12.INTEGRABLE_CLAMP
def INTEGRABLE_CLAMP_POW2 : thm := BClt12.INTEGRABLE_CLAMP_POW2
def RANDOM_VARIABLE_CLAMP : thm := BClt12.RANDOM_VARIABLE_CLAMP
def INDEP_RV_CLAMP : thm := BClt12.INDEP_RV_CLAMP
def CLAMP_EXPECTATION_BOUND : thm := BClt12.CLAMP_EXPECTATION_BOUND
def EXPECTATION_SUB_CONST : thm := BClt12.EXPECTATION_SUB_CONST
def VARIANCE_SUB_CONST : thm := BClt12.VARIANCE_SUB_CONST
def CLAMP_CENTERED_BOUND : thm := BClt12.CLAMP_CENTERED_BOUND
def INTEGRABLE_CLAMP_CENTERED : thm := BClt12.INTEGRABLE_CLAMP_CENTERED
def INTEGRABLE_CLAMP_CENTERED_POW2 : thm := BClt12.INTEGRABLE_CLAMP_CENTERED_POW2
def BOREL_CANTELLI_ALMOST_SURELY : thm := BClt12.BOREL_CANTELLI_ALMOST_SURELY
def TAIL_EQUIVALENCE_CONVERGENCE : thm := BClt12.TAIL_EQUIVALENCE_CONVERGENCE

-- Clt13
def THREE_SERIES_SUFFICIENCY : thm := BClt13.THREE_SERIES_SUFFICIENCY
def CONVERGENT_SERIES_TERMS_VANISH : thm := BClt13.CONVERGENT_SERIES_TERMS_VANISH
def ALMOST_SURELY_NONEMPTY : thm := BClt13.ALMOST_SURELY_NONEMPTY
def THREE_SERIES_REDUCTION : thm := BClt13.THREE_SERIES_REDUCTION
def EXPECTATION_CAUCHY_SCHWARZ : thm := BClt13.EXPECTATION_CAUCHY_SCHWARZ
def EXPECTATION_SPLIT : thm := BClt13.EXPECTATION_SPLIT
def PALEY_ZYGMUND : thm := BClt13.PALEY_ZYGMUND
def NONNEG_DIVERGENT_UNBOUNDED : thm := BClt13.NONNEG_DIVERGENT_UNBOUNDED
def FINITE_REAL_SEQUENCE_BOUNDED : thm := BClt13.FINITE_REAL_SEQUENCE_BOUNDED
def REALLIM_IMP_BOUNDED_NUM : thm := BClt13.REALLIM_IMP_BOUNDED_NUM
def PALEY_ZYGMUND_LOWER_BOUND : thm := BClt13.PALEY_ZYGMUND_LOWER_BOUND
def PROB_INDEXED_UNION_EVENTS_LEMMA : thm := BClt13.PROB_INDEXED_UNION_EVENTS_LEMMA
def PARTIAL_SUM_INTERS_SUBSET_NULL : thm := BClt13.PARTIAL_SUM_INTERS_SUBSET_NULL

-- Clt14
def PARTIAL_SUM_LEVEL_PROB_VANISHES : thm := BClt14.PARTIAL_SUM_LEVEL_PROB_VANISHES
def BOUNDED_INDEP_DIVERGENT_VARIANCE_DIVERGES : thm := BClt14.BOUNDED_INDEP_DIVERGENT_VARIANCE_DIVERGES
def THREE_SERIES_CONDITION3 : thm := BClt14.THREE_SERIES_CONDITION3
def THREE_SERIES_CONDITION2 : thm := BClt14.THREE_SERIES_CONDITION2
def SUMMABLE_VARIANCE_FROM_CONVERGENCE : thm := BClt14.SUMMABLE_VARIANCE_FROM_CONVERGENCE
def UNBOUNDED_EVENTUALLY : thm := BClt14.UNBOUNDED_EVENTUALLY

-- Clt15
def BIDVD_EVENTUALLY : thm := BClt15.BIDVD_EVENTUALLY
def SUMMABLE_VARIANCE_FROM_CONVERGENCE_V2 : thm := BClt15.SUMMABLE_VARIANCE_FROM_CONVERGENCE_V2
def EXPECTATION_PRODUCT_POW_BOUNDED_INDEP : thm := BClt15.EXPECTATION_PRODUCT_POW_BOUNDED_INDEP
def THREE_SERIES_CONDITION1 : thm := BClt15.THREE_SERIES_CONDITION1
def COVARIANCE_BOUNDED_INDEP : thm := BClt15.COVARIANCE_BOUNDED_INDEP
def CLAMP_EQ_WHEN_BOUNDED : thm := BClt15.CLAMP_EQ_WHEN_BOUNDED
def AS_CONVERGENCE_TRUNCATED : thm := BClt15.AS_CONVERGENCE_TRUNCATED
def CLAMP_DISTRIBUTION_EQ : thm := BClt15.CLAMP_DISTRIBUTION_EQ
def PARTITION_EXISTENCE : thm := BClt15.PARTITION_EXISTENCE

-- Clt16
def EQUIDIST_BOUNDED_LIPSCHITZ : thm := BClt16.EQUIDIST_BOUNDED_LIPSCHITZ
def CHAR_FN_EQ_OF_SAME_DIST : thm := BClt16.CHAR_FN_EQ_OF_SAME_DIST
def INTEGRABLE_CLT_IID : thm := BClt16.INTEGRABLE_CLT_IID

-- Clt17
def GENERAL_TRIG_POLY_WEAK_CONVERGENCE : thm := BClt17.GENERAL_TRIG_POLY_WEAK_CONVERGENCE
def REAL_EQ_OF_ABS_LT_ALL : thm := BClt17.REAL_EQ_OF_ABS_LT_ALL
def GENERAL_WEAK_CONVERGENCE_CONVERGENT : thm := BClt17.GENERAL_WEAK_CONVERGENCE_CONVERGENT
def PROHOROV_FORWARD : thm := BClt17.PROHOROV_FORWARD

-- Clt18
def LEVY_CONTINUITY_GENERAL : thm := BClt18.LEVY_CONTINUITY_GENERAL
def LEVY_CONTINUITY_GENERAL_CID : thm := BClt18.LEVY_CONTINUITY_GENERAL_CID
def CDF_MONO : thm := BClt18.CDF_MONO
def CDF_RIGHT_CONTINUOUS : thm := BClt18.CDF_RIGHT_CONTINUOUS
def RIGHT_CONTINUOUS_MONOTONE_AGREE : thm := BClt18.RIGHT_CONTINUOUS_MONOTONE_AGREE
def REAL_EQ_FROM_APPROX : thm := BClt18.REAL_EQ_FROM_APPROX
def CHAR_FN_UNIQUENESS : thm := BClt18.CHAR_FN_UNIQUENESS
def INVERSION_TRIG_IDENTITY : thm := BClt18.INVERSION_TRIG_IDENTITY
def INVERSION_KERNEL_BOUNDED : thm := BClt18.INVERSION_KERNEL_BOUNDED
def SINC_SCALED_INTEGRABLE : thm := BClt18.SINC_SCALED_INTEGRABLE

-- Clt19
def DIRICHLET_INTEGRAL_SCALED : thm := BClt19.DIRICHLET_INTEGRAL_SCALED
def DIRICHLET_INTEGRAL_SCALED_NEG : thm := BClt19.DIRICHLET_INTEGRAL_SCALED_NEG
def SINC_INTEGRAL_UNIFORM_BOUND : thm := BClt19.SINC_INTEGRAL_UNIFORM_BOUND
def INVERSION_KERNEL_BOUNDED_NZ : thm := BClt19.INVERSION_KERNEL_BOUNDED_NZ
def SINC_SCALED_NEG_INTEGRABLE : thm := BClt19.SINC_SCALED_NEG_INTEGRABLE
def SINC_SCALED_INTEGRABLE_NZ : thm := BClt19.SINC_SCALED_INTEGRABLE_NZ
def INVERSION_KERNEL_CONVERGES_INSIDE : thm := BClt19.INVERSION_KERNEL_CONVERGES_INSIDE
def INVERSION_KERNEL_CONVERGES_OUTSIDE : thm := BClt19.INVERSION_KERNEL_CONVERGES_OUTSIDE
def SINC_INTEGRAL_BOUND_ALL : thm := BClt19.SINC_INTEGRAL_BOUND_ALL
def INVERSION_KERNEL_UNIFORM_BOUND : thm := BClt19.INVERSION_KERNEL_UNIFORM_BOUND
def REAL_INTEGRAL_EVEN_SYMMETRIC : thm := BClt19.REAL_INTEGRAL_EVEN_SYMMETRIC
def INVERSION_SINC_EVEN : thm := BClt19.INVERSION_SINC_EVEN
def REALLIM_AT_POSINFINITY_IMP_SEQUENTIALLY : thm := BClt19.REALLIM_AT_POSINFINITY_IMP_SEQUENTIALLY
def REALLIM_AT_POSINFINITY_FROM_SUBSEQUENCES : thm := BClt19.REALLIM_AT_POSINFINITY_FROM_SUBSEQUENCES
def INVERSION_KERNEL_CONVERGES_AT_A : thm := BClt19.INVERSION_KERNEL_CONVERGES_AT_A
def INVERSION_KERNEL_CONVERGES_AT_B : thm := BClt19.INVERSION_KERNEL_CONVERGES_AT_B
def DISTRIBUTION_FN_CONTINUOUS_PROB_ZERO : thm := BClt19.DISTRIBUTION_FN_CONTINUOUS_PROB_ZERO

-- Clt20
def INVERSION_KERNEL_RV : thm := BClt20.INVERSION_KERNEL_RV
def SINC_SCALED_DIFF_INTEGRABLE : thm := BClt20.SINC_SCALED_DIFF_INTEGRABLE
def INTEGRAL_SPLIT_NUMSEG : thm := BClt20.INTEGRAL_SPLIT_NUMSEG
def RIEMANN_SUM_CONVERGES : thm := BClt20.RIEMANN_SUM_CONVERGES
def INTEGRAL_EXPECTATION_EXCHANGE : thm := BClt20.INTEGRAL_EXPECTATION_EXCHANGE

-- Clt21
def REAL_CONTINUOUS_ATREAL_SEQUENTIALLY : thm := BClt21.REAL_CONTINUOUS_ATREAL_SEQUENTIALLY
def CHAR_FN_RE_CONTINUOUS : thm := BClt21.CHAR_FN_RE_CONTINUOUS
def CHAR_FN_IM_CONTINUOUS : thm := BClt21.CHAR_FN_IM_CONTINUOUS
def INVERSION_FUBINI : thm := BClt21.INVERSION_FUBINI

-- Clt22
def LEVY_INVERSION : thm := BClt22.LEVY_INVERSION
def PRODUCT_DIFF_SUM_BOUND : thm := BClt22.PRODUCT_DIFF_SUM_BOUND
def PRODUCT_1_MINUS_LE_EXP : thm := BClt22.PRODUCT_1_MINUS_LE_EXP
def EXP_NEG_DIV_LE_1_MINUS : thm := BClt22.EXP_NEG_DIV_LE_1_MINUS
def EXP_LE_PRODUCT_1_MINUS : thm := BClt22.EXP_LE_PRODUCT_1_MINUS
def CHAR_FN_SUM_RE_PRODUCT_BOUND : thm := BClt22.CHAR_FN_SUM_RE_PRODUCT_BOUND
def TAYLOR_COS_SPLIT_BOUND : thm := BClt22.TAYLOR_COS_SPLIT_BOUND
def SIN_MINUS_X_SPLIT_BOUND : thm := BClt22.SIN_MINUS_X_SPLIT_BOUND
def RANDOM_VARIABLE_INDICATOR_GT : thm := BClt22.RANDOM_VARIABLE_INDICATOR_GT
def RANDOM_VARIABLE_INDICATOR_LE : thm := BClt22.RANDOM_VARIABLE_INDICATOR_LE

-- Clt23
def INTEGRABLE_INDICATOR_WEIGHTED_POW2 : thm := BClt23.INTEGRABLE_INDICATOR_WEIGHTED_POW2
def INTEGRABLE_INDICATOR_WEIGHTED_POW2_LE : thm := BClt23.INTEGRABLE_INDICATOR_WEIGHTED_POW2_LE
def CHAR_FN_RE_COMPONENT_BOUND : thm := BClt23.CHAR_FN_RE_COMPONENT_BOUND
def CHAR_FN_IM_COMPONENT_BOUND : thm := BClt23.CHAR_FN_IM_COMPONENT_BOUND
def CHAR_FN_SUM_IM_BOUND : thm := BClt23.CHAR_FN_SUM_IM_BOUND
def LOCAL_ASM_REAL_ARITH_TAC : HolCore.Tactics.tactic := BClt23.LOCAL_ASM_REAL_ARITH_TAC
def REAL_EQ_SUB_RADD : thm := BClt23.REAL_EQ_SUB_RADD
def REAL_POW2_ABS_LE : thm := BClt23.REAL_POW2_ABS_LE

-- Clt24
def LINDEBERG_FELLER_CLT : thm := BClt24.LINDEBERG_FELLER_CLT

-- Clt25
def FOURTH_POWER_SUM_BOUND : thm := BClt25.FOURTH_POWER_SUM_BOUND
def INTEGRABLE_BOUNDED_SUM_POW : thm := BClt25.INTEGRABLE_BOUNDED_SUM_POW
def NONNEG_BOUNDED_PARTIAL_SUMS_SUMMABLE : thm := BClt25.NONNEG_BOUNDED_PARTIAL_SUMS_SUMMABLE
def PROB_LIM_HELPER : thm := BClt25.PROB_LIM_HELPER
def SECOND_MOMENT_BOUNDED_FROM_AS_CONVERGENCE : thm := BClt25.SECOND_MOMENT_BOUNDED_FROM_AS_CONVERGENCE
def EXPAND_CURRY_TAC : String → HolCore.Tactics.tactic := BClt25.EXPAND_CURRY_TAC
def FOLD_CURRY_TAC : String → HolCore.Tactics.tactic := BClt25.FOLD_CURRY_TAC

-- Clt26
def THREE_SERIES_NECESSITY : thm := BClt26.THREE_SERIES_NECESSITY
def mutually_indep_rv_seq : thm := BClt26.mutually_indep_rv_seq
def PRODUCT_2 : thm := BClt26.PRODUCT_2
def MUTUALLY_INDEP_RV_SEQ_PAIRWISE : thm := BClt26.MUTUALLY_INDEP_RV_SEQ_PAIRWISE

-- Clt27
def MUTUALLY_INDEP_CDF_POINT_MASS_MIXED : thm := BClt27.MUTUALLY_INDEP_CDF_POINT_MASS_MIXED
def MUTUALLY_INDEP_POINT_MASS : thm := BClt27.MUTUALLY_INDEP_POINT_MASS
def RV_CDF_EVENTS : thm := BClt27.RV_CDF_EVENTS
def MUTUALLY_INDEP_RV_SEQ_SHIFT : thm := BClt27.MUTUALLY_INDEP_RV_SEQ_SHIFT
def REALLIM_PRODUCT_FINITE : thm := BClt27.REALLIM_PRODUCT_FINITE
def MUTUALLY_INDEP_RV_SEQ_STRICT_INEQ : thm := BClt27.MUTUALLY_INDEP_RV_SEQ_STRICT_INEQ

-- Clt28
def MUTUALLY_INDEP_RV_SEQ_NSFA : thm := BClt28.MUTUALLY_INDEP_RV_SEQ_NSFA
def PRODUCT_INDICATOR_FN_INTERS : thm := BClt28.PRODUCT_INDICATOR_FN_INTERS
def SIMPLE_RV_PRODUCT_FINITE : thm := BClt28.SIMPLE_RV_PRODUCT_FINITE

-- Clt29
def MUTUALLY_INDEP_INDICATOR_PRODUCT_EXPECTATION : thm := BClt29.MUTUALLY_INDEP_INDICATOR_PRODUCT_EXPECTATION
def MUTUALLY_INDEP_SIMPLE_EXPECTATION_PRODUCT : thm := BClt29.MUTUALLY_INDEP_SIMPLE_EXPECTATION_PRODUCT
def RANDOM_VARIABLE_PRODUCT_FINITE : thm := BClt29.RANDOM_VARIABLE_PRODUCT_FINITE

-- Clt30
def MUTUALLY_INDEP_EXPECTATION_PRODUCT_POW : thm := BClt30.MUTUALLY_INDEP_EXPECTATION_PRODUCT_POW
def INDEP_RV_RV_LEFT : thm := BClt30.INDEP_RV_RV_LEFT
def INDEP_RV_RV_RIGHT : thm := BClt30.INDEP_RV_RV_RIGHT
def MUTUALLY_INDEP_RV_SEQ_IMP_FINITE : thm := BClt30.MUTUALLY_INDEP_RV_SEQ_IMP_FINITE
def BLOCK_INDEP_SUM_POW : thm := BClt30.BLOCK_INDEP_SUM_POW
def EXPECTATION_SUM_CENTERED : thm := BClt30.EXPECTATION_SUM_CENTERED

-- Clt31
def FOURTH_MOMENT_BOUND_INDEP_CENTERED : thm := BClt31.FOURTH_MOMENT_BOUND_INDEP_CENTERED
def MUTUALLY_INDEP_RV_SEQ_CLAMP : thm := BClt31.MUTUALLY_INDEP_RV_SEQ_CLAMP

-- Clt32
def MUTUALLY_INDEP_RV_SEQ_SHIFT_VARYING : thm := BClt32.MUTUALLY_INDEP_RV_SEQ_SHIFT_VARYING
def EXPECTATION_SUMMABLE_CHEBYSHEV : thm := BClt32.EXPECTATION_SUMMABLE_CHEBYSHEV

-- Clt33
def THREE_SERIES_NECESSITY_INDEP : thm := BClt33.THREE_SERIES_NECESSITY_INDEP

/-- `needs "Probability/clt.ml"`: already done by importing this module. -/
def ensureClt : IO Unit := pure ()

end SessionProbability.Clt

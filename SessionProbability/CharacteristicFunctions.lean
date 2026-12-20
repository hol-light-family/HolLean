/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/characteristic_functions.ml                   . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/CharacteristicFunctions.lean

  The session half of the characteristic_functions.ml translation: it supplies HolProbability.CharacteristicFunctions's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/characteristic_functions.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.CharacteristicFunctions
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

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.CharacteristicFunctions

/-- The core theorems characteristic_functions.ml uses. -/
def core1 : HolProbability.CharacteristicFunctions.CoreThms1 where
  ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT := SessionMultiLib.RealAnalysis.«ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT»
  ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE := SessionMultiLib.RealAnalysis.«ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE»
  ADAPTIVE_SELECTOR_DEP := SessionProbability.Expectation.«ADAPTIVE_SELECTOR_DEP»
  ADD_0 := Session.ADD_0
  ADD_CLAUSES := Session.ADD_CLAUSES
  ADD_SUB := Session.ADD_SUB
  ADD_SYM := Session.ADD_SYM
  ALWAYS_EVENTUALLY := SessionMultiLib.Metric.«ALWAYS_EVENTUALLY»
  ARITH := Session.ARITH
  ARITH_EQ := Session.ARITH_EQ
  ATN_0 := SessionMultiLib.Transcendentals.«ATN_0»
  ATN_1 := SessionMultiLib.Transcendentals.«ATN_1»
  ATN_ABS_LE_X := SessionMultiLib.Transcendentals.«ATN_ABS_LE_X»
  ATN_INV := SessionMultiLib.Transcendentals.«ATN_INV»
  BETA_THM := Session.BETA_THM
  CHOICE_DEF := Session.CHOICE_DEF
  COMPLEX_DIV_1 := SessionMultiLib.ComplexAlgebra.«COMPLEX_DIV_1»
  COMPLEX_MUL_LID := SessionMultiLib.ComplexAlgebra.«COMPLEX_MUL_LID»
  COMPLEX_MUL_RID := SessionMultiLib.ComplexAlgebra.«COMPLEX_MUL_RID»
  COMPLEX_NORM_CX := SessionMultiLib.ComplexAlgebra.«COMPLEX_NORM_CX»
  COMPLEX_POW_1 := SessionMultiLib.ComplexAlgebra.«COMPLEX_POW_1»
  COND_EXP_CONDITIONING := SessionProbability.MartingaleConvergence.«COND_EXP_CONDITIONING»
  COND_EXP_INTEGRABLE := SessionProbability.MartingaleConvergence.«COND_EXP_INTEGRABLE»
  COND_EXP_MEASURABLE_WRT := SessionProbability.MartingaleConvergence.«COND_EXP_MEASURABLE_WRT»
  CONTINUOUS_IMP_REAL_MEASURABLE_ON := SessionMultiLib.RealAnalysis.«CONTINUOUS_IMP_REAL_MEASURABLE_ON»
  CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET := SessionMultiLib.RealAnalysis.«CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET»
  CONTINUOUS_ON_ADD := SessionMultiLib.Topology.«CONTINUOUS_ON_ADD»
  CONTINUOUS_ON_CMUL := SessionMultiLib.Topology.«CONTINUOUS_ON_CMUL»
  CONTINUOUS_ON_COMPOSE := SessionMultiLib.Topology.«CONTINUOUS_ON_COMPOSE»
  CONTINUOUS_ON_CONST := SessionMultiLib.Topology.«CONTINUOUS_ON_CONST»
  CONTINUOUS_ON_LIFT_DOT2 := SessionMultiLib.Topology.«CONTINUOUS_ON_LIFT_DOT2»
  CONTINUOUS_ON_LIFT_POW := SessionMultiLib.Topology.«CONTINUOUS_ON_LIFT_POW»
  CONTINUOUS_ON_MUL := SessionMultiLib.Topology.«CONTINUOUS_ON_MUL»
  CONTINUOUS_ON_NEG := SessionMultiLib.Topology.«CONTINUOUS_ON_NEG»
  CONTINUOUS_ON_SUBSET := SessionMultiLib.Topology.«CONTINUOUS_ON_SUBSET»
  CONVERGENT_BOUNDED_MONOTONE := SessionMultiLib.Misc.«CONVERGENT_BOUNDED_MONOTONE»
  CONVERGENT_REAL_BOUNDED_MONOTONE := SessionMultiLib.RealAnalysis.«CONVERGENT_REAL_BOUNDED_MONOTONE»
  COS_0 := SessionMultiLib.Transcendentals.«COS_0»
  COS_ABS := SessionMultiLib.Transcendentals.«COS_ABS»
  COS_ADD := SessionMultiLib.Transcendentals.«COS_ADD»
  COS_BOUND := SessionMultiLib.Transcendentals.«COS_BOUND»
  COS_BOUNDS := SessionMultiLib.Transcendentals.«COS_BOUNDS»
  COS_DOUBLE_SIN := SessionMultiLib.Transcendentals.«COS_DOUBLE_SIN»
  COS_NEG := SessionMultiLib.Transcendentals.«COS_NEG»
  COS_PERIODIC := SessionMultiLib.Transcendentals.«COS_PERIODIC»
  COS_SUB := SessionMultiLib.Transcendentals.«COS_SUB»
  COUNTABLE_EMPTY := SessionLibrary.Card.«COUNTABLE_EMPTY»
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  COVARIANCE_INDEP_SIMPLE := SessionProbability.Expectation.«COVARIANCE_INDEP_SIMPLE»
  CX_ADD := SessionMultiLib.ComplexAlgebra.«CX_ADD»
  CX_COS := SessionMultiLib.Transcendentals.«CX_COS»
  CX_DIV := SessionMultiLib.ComplexAlgebra.«CX_DIV»
  CX_MUL := SessionMultiLib.ComplexAlgebra.«CX_MUL»
  CX_NEG := SessionMultiLib.ComplexAlgebra.«CX_NEG»
  CX_POW := SessionMultiLib.ComplexAlgebra.«CX_POW»
  CX_SIN := SessionMultiLib.Transcendentals.«CX_SIN»
  CX_SUB := SessionMultiLib.ComplexAlgebra.«CX_SUB»
  DIFF_EMPTY := Session.DIFF_EMPTY
  DIMINDEX_1 := Session.DIMINDEX_1
  DISJOINT := Session.DISJOINT
  DIST_FN_IN_EVENTS := SessionProbability.Expectation.«DIST_FN_IN_EVENTS»
  DIST_FN_LE_1 := SessionProbability.Expectation.«DIST_FN_LE_1»
  DIST_FN_MONO := SessionProbability.Expectation.«DIST_FN_MONO»
  DIST_FN_NONNEG := SessionProbability.Expectation.«DIST_FN_NONNEG»
  DOOB_MARTINGALE := SessionProbability.MartingaleConvergence.«DOOB_MARTINGALE»
  DOT_1 := SessionMultiLib.Vectors.«DOT_1»
  DROP_CMUL := SessionMultiLib.Vectors.«DROP_CMUL»
  DROP_EQ := SessionMultiLib.Vectors.«DROP_EQ»
  DROP_VEC := SessionMultiLib.Vectors.«DROP_VEC»
  EMPTY_SUBSET := Session.EMPTY_SUBSET
  EQ_SYM_EQ := Session.EQ_SYM_EQ
  EQ_TRANS := Session.EQ_TRANS
  ETA_AX := Session.ETA_AX
  EVENTUALLY_AT_POSINFINITY := SessionMultiLib.Topology.«EVENTUALLY_AT_POSINFINITY»
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EXISTS_IN_IMAGE := Session.EXISTS_IN_IMAGE
  EXPECTATION_ADD := SessionProbability.Expectation.«EXPECTATION_ADD»
  EXPECTATION_CMUL := SessionProbability.Expectation.«EXPECTATION_CMUL»
  EXPECTATION_CONST := SessionProbability.Expectation.«EXPECTATION_CONST»
  EXPECTATION_EXT := SessionProbability.Expectation.«EXPECTATION_EXT»
  EXPECTATION_INDICATOR := SessionProbability.Expectation.«EXPECTATION_INDICATOR»
  EXPECTATION_MONO := SessionProbability.Expectation.«EXPECTATION_MONO»
  EXPECTATION_SIMPLE_AGREE := SessionProbability.Expectation.«EXPECTATION_SIMPLE_AGREE»
  EXP_LOG := SessionMultiLib.Transcendentals.«EXP_LOG»
  EXTENSION := Session.EXTENSION
  FACT := Session.FACT
  FILTRATION_MONO := SessionProbability.Martingales.«FILTRATION_MONO»
  FINITE_EMPTY := Session.FINITE_EMPTY
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_IMP_COUNTABLE := SessionLibrary.Card.«FINITE_IMP_COUNTABLE»
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_NUMSEG_LE := Session.FINITE_NUMSEG_LE
  FINITE_NUMSEG_LT := Session.FINITE_NUMSEG_LT
  FINITE_POWERSET := Session.FINITE_POWERSET
  FINITE_PRODUCT_DEPENDENT := Session.FINITE_PRODUCT_DEPENDENT
  FINITE_SING := Session.FINITE_SING
  FINITE_SUBSET := Session.FINITE_SUBSET
  FINITE_UNION := Session.FINITE_UNION
  FIRST_BOREL_CANTELLI := SessionProbability.Independence.«FIRST_BOREL_CANTELLI»
  FIRST_CROSSING_EVENTS_MEASURABLE := SessionProbability.Expectation.«FIRST_CROSSING_EVENTS_MEASURABLE»
  FORALL_1 := SessionMultiLib.Vectors.«FORALL_1»
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FST := Session.FST
  FSTCART_PASTECART := Session.FSTCART_PASTECART
  FUN_EQ_THM := Session.FUN_EQ_THM
  GE := Session.GE
  HAS_INTEGRAL_AFFINITY := SessionMultiLib.Integration.«HAS_INTEGRAL_AFFINITY»
  HAS_INTEGRAL_EQ := SessionMultiLib.Integration.«HAS_INTEGRAL_EQ»
  HAS_INTEGRAL_REFL := SessionMultiLib.Integration.«HAS_INTEGRAL_REFL»
  HAS_REAL_DERIVATIVE_ATN := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_ATN»
  HAS_REAL_DERIVATIVE_ATREAL := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_ATREAL»
  HAS_REAL_DERIVATIVE_ATREAL_WITHIN := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_ATREAL_WITHIN»
  HAS_REAL_DERIVATIVE_COS := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_COS»
  HAS_REAL_DERIVATIVE_INV_BASIC := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_INV_BASIC»
  HAS_REAL_DERIVATIVE_LMUL_ATREAL := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_LMUL_ATREAL»
  HAS_REAL_DERIVATIVE_LOG := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_LOG»
  HAS_REAL_DERIVATIVE_MUL_ATREAL := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_MUL_ATREAL»
  HAS_REAL_DERIVATIVE_MUL_WITHIN := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_MUL_WITHIN»
  HAS_REAL_DERIVATIVE_NEG := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_NEG»
  HAS_REAL_DERIVATIVE_POW_ATREAL := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_POW_ATREAL»
  HAS_REAL_DERIVATIVE_POW_WITHIN := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_POW_WITHIN»
  HAS_REAL_DERIVATIVE_SIN := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_SIN»
  HAS_REAL_DERIVATIVE_ZERO_UNIQUE := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_ZERO_UNIQUE»
  HAS_REAL_INTEGRAL_ADD := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_ADD»
  HAS_REAL_INTEGRAL_AFFINITY := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_AFFINITY»
  HAS_REAL_INTEGRAL_ALT := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_ALT»
  HAS_REAL_INTEGRAL_BOUND := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_BOUND»
  HAS_REAL_INTEGRAL_EQ := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_EQ»
  HAS_REAL_INTEGRAL_INTEGRABLE := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_INTEGRABLE»
  HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_INTEGRABLE_INTEGRAL»
  HAS_REAL_INTEGRAL_LE := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_LE»
  HAS_REAL_INTEGRAL_LMUL := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_LMUL»
  HAS_REAL_INTEGRAL_NEG := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_NEG»
  HAS_REAL_INTEGRAL_REFLECT_GEN := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_REFLECT_GEN»
  HAS_REAL_INTEGRAL_RESTRICT_UNIV := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_RESTRICT_UNIV»
  HAS_REAL_INTEGRAL_SPIKE := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_SPIKE»
  HAS_REAL_INTEGRAL_SUB := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_SUB»
  HAS_REAL_INTEGRAL_SUBSET_LE := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_SUBSET_LE»
  HAS_REAL_INTEGRAL_SUBSTITUTION := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_SUBSTITUTION»
/-- The core theorems characteristic_functions.ml uses. -/
def core2 : HolProbability.CharacteristicFunctions.CoreThms2 where
  HAS_REAL_INTEGRAL_SUM := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_SUM»
  HAS_REAL_INTEGRAL_UNION := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_UNION»
  HAS_REAL_INTEGRAL_UNIQUE := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_UNIQUE»
  IMAGE := Session.IMAGE
  IMAGE_AFFINITY_REAL_INTERVAL := SessionMultiLib.RealAnalysis.«IMAGE_AFFINITY_REAL_INTERVAL»
  IMAGE_CLAUSES := Session.IMAGE_CLAUSES
  IMAGE_I := Session.IMAGE_I
  IMAGE_ID := Session.IMAGE_ID
  IMAGE_LIFT_REAL_INTERVAL := SessionMultiLib.Topology.«IMAGE_LIFT_REAL_INTERVAL»
  IMAGE_LIFT_UNIV := SessionMultiLib.Vectors.«IMAGE_LIFT_UNIV»
  IMAGE_UNION := Session.IMAGE_UNION
  IMAGE_o := Session.IMAGE_o
  IMP_CONJ := Session.IMP_CONJ
  IM_CX := SessionMultiLib.ComplexAlgebra.«IM_CX»
  IN := Session.IN
  INDEP_RV_POINT_MASS := SessionProbability.Expectation.«INDEP_RV_POINT_MASS»
  INDICATOR_FN_INTER := SessionProbability.Martingales.«INDICATOR_FN_INTER»
  INF_APPROACH := Session.INF_APPROACH
  INTEGRABLE_ADD := SessionProbability.Expectation.«INTEGRABLE_ADD»
  INTEGRABLE_CMUL := SessionProbability.Expectation.«INTEGRABLE_CMUL»
  INTEGRABLE_CONST := SessionProbability.Expectation.«INTEGRABLE_CONST»
  INTEGRABLE_IMP_RANDOM_VARIABLE := SessionProbability.Expectation.«INTEGRABLE_IMP_RANDOM_VARIABLE»
  INTEGRABLE_INDICATOR := SessionProbability.Expectation.«INTEGRABLE_INDICATOR»
  INTEGRABLE_INTEGRAL := SessionMultiLib.Integration.«INTEGRABLE_INTEGRAL»
  INTEGRABLE_MUL_INDICATOR_FN := SessionProbability.Expectation.«INTEGRABLE_MUL_INDICATOR_FN»
  INTEGRABLE_SIMPLE := SessionProbability.Expectation.«INTEGRABLE_SIMPLE»
  INTEGRABLE_SUBINTERVALS_IMP_REAL_MEASURABLE := SessionMultiLib.RealAnalysis.«INTEGRABLE_SUBINTERVALS_IMP_REAL_MEASURABLE»
  INTEGRABLE_SUM := SessionProbability.Expectation.«INTEGRABLE_SUM»
  INTEGRAL_0 := SessionMultiLib.Integration.«INTEGRAL_0»
  INTEGRAL_CMUL := SessionMultiLib.Integration.«INTEGRAL_CMUL»
  INTEGRAL_EQ := SessionMultiLib.Integration.«INTEGRAL_EQ»
  INTEGRAL_SWAP_CONTINUOUS := SessionMultiLib.Measure.«INTEGRAL_SWAP_CONTINUOUS»
  INTEGRAL_UNIQUE := SessionMultiLib.Integration.«INTEGRAL_UNIQUE»
  INTERS_1 := Session.INTERS_1
  INTERS_2 := Session.INTERS_2
  INTERS_UNION := Session.INTERS_UNION
  INTER_UNIONS := Session.INTER_UNIONS
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_IMAGE := Session.IN_IMAGE
  IN_INSERT := Session.IN_INSERT
  IN_INTER := Session.IN_INTER
  IN_INTERS := Session.IN_INTERS
  IN_INTERVAL := SessionMultiLib.Vectors.«IN_INTERVAL»
  IN_INTERVAL_1 := SessionMultiLib.Topology.«IN_INTERVAL_1»
  IN_NUMSEG := Session.IN_NUMSEG
  IN_REAL_INTERVAL := SessionMultiLib.Misc.«IN_REAL_INTERVAL»
  IN_SING := Session.IN_SING
  IN_UNION := Session.IN_UNION
  IN_UNIONS := Session.IN_UNIONS
  IN_UNIV := Session.IN_UNIV
  IS_REALINTERVAL_CLAUSES := SessionMultiLib.RealAnalysis.«IS_REALINTERVAL_CLAUSES»
  IS_REALINTERVAL_UNIV := SessionMultiLib.Misc.«IS_REALINTERVAL_UNIV»
  I_THM := Session.I_THM
  KOLMOGOROV_MAXIMAL_INEQ := SessionProbability.Expectation.«KOLMOGOROV_MAXIMAL_INEQ»
  LE := Session.LE
  LE_0 := Session.LE_0
  LE_REFL := Session.LE_REFL
  LIFT_ADD := SessionMultiLib.Vectors.«LIFT_ADD»
  LIFT_CMUL := SessionMultiLib.Vectors.«LIFT_CMUL»
  LIFT_COMPONENT := SessionMultiLib.Vectors.«LIFT_COMPONENT»
  LIFT_DROP := SessionMultiLib.Vectors.«LIFT_DROP»
  LIFT_EQ := SessionMultiLib.Vectors.«LIFT_EQ»
  LIFT_NEG := SessionMultiLib.Vectors.«LIFT_NEG»
  LIFT_NUM := SessionMultiLib.Vectors.«LIFT_NUM»
  LIMINF_EVENTS_ALT := SessionProbability.Expectation.«LIMINF_EVENTS_ALT»
  LIMINF_EVENTS_IN_EVENTS := SessionProbability.Expectation.«LIMINF_EVENTS_IN_EVENTS»
  LIMSUP_EVENTS_IN_EVENTS := SessionProbability.Independence.«LIMSUP_EVENTS_IN_EVENTS»
  LINEAR_CONTINUOUS_ON := SessionMultiLib.Topology.«LINEAR_CONTINUOUS_ON»
  LINEAR_FSTCART := SessionMultiLib.Vectors.«LINEAR_FSTCART»
  LINEAR_SNDCART := SessionMultiLib.Vectors.«LINEAR_SNDCART»
  LOG_1 := SessionMultiLib.Transcendentals.«LOG_1»
  LOG_INV := SessionMultiLib.Transcendentals.«LOG_INV»
  LOG_LE_STRONG := SessionMultiLib.Transcendentals.«LOG_LE_STRONG»
  LT := Session.LT
  LTE_TRANS := Session.LTE_TRANS
  LT_0 := Session.LT_0
  LT_IMP_LE := Session.LT_IMP_LE
  LT_REFL := Session.LT_REFL
  LT_SUC_LE := Session.LT_SUC_LE
  LT_TRANS := Session.LT_TRANS
  MARKOV_INEQUALITY_SIMPLE := SessionProbability.Expectation.«MARKOV_INEQUALITY_SIMPLE»
  MARTINGALE_NEG := SessionProbability.MartingaleConvergence.«MARTINGALE_NEG»
  MEASURABLE_WRT_ADD := SessionProbability.MartingaleConvergence.«MEASURABLE_WRT_ADD»
  MEASURABLE_WRT_CONST := SessionProbability.Martingales.«MEASURABLE_WRT_CONST»
  MEASURABLE_WRT_CONSTANT_ON_ATOM := SessionProbability.MartingaleConvergence.«MEASURABLE_WRT_CONSTANT_ON_ATOM»
  MEASURABLE_WRT_LEVEL_SET := SessionProbability.MartingaleConvergence.«MEASURABLE_WRT_LEVEL_SET»
  MEASURABLE_WRT_MONO := SessionProbability.Martingales.«MEASURABLE_WRT_MONO»
  MEASURABLE_WRT_NEG := SessionProbability.MartingaleConvergence.«MEASURABLE_WRT_NEG»
  MEASURABLE_WRT_SUB := SessionProbability.MartingaleConvergence.«MEASURABLE_WRT_SUB»
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  MIN := Session.MIN
  MONOTONE_SUBSEQUENCE := SessionMultiLib.Misc.«MONOTONE_SUBSEQUENCE»
  MONO_EXISTS := Session.MONO_EXISTS
  MONO_FORALL := Session.MONO_FORALL
  MONO_IMP := Session.MONO_IMP
  MULT_SYM := Session.MULT_SYM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_INSERT_EMPTY := Session.NOT_INSERT_EMPTY
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_LT := Session.NOT_LT
  NOT_SUC := Session.NOT_SUC
  NUMSEG_EMPTY := Session.NUMSEG_EMPTY
  OFF_LIMSUP_CONVERGES := SessionProbability.Expectation.«OFF_LIMSUP_CONVERGES»
  PI_POS := SessionMultiLib.Transcendentals.«PI_POS»
  PROB_CARRIER_IN_EVENTS := SessionProbability.Measure.«PROB_CARRIER_IN_EVENTS»
  PROB_COMPL := SessionProbability.Measure.«PROB_COMPL»
  PROB_COMPL_IN_EVENTS := SessionProbability.Measure.«PROB_COMPL_IN_EVENTS»
  PROB_DIFF_IN_EVENTS := SessionProbability.Measure.«PROB_DIFF_IN_EVENTS»
  PROB_EMPTY := SessionProbability.Measure.«PROB_EMPTY»
  PROB_EMPTY_IN_EVENTS := SessionProbability.Measure.«PROB_EMPTY_IN_EVENTS»
  PROB_FINITE_ADDITIVE_IMAGE := SessionProbability.Expectation.«PROB_FINITE_ADDITIVE_IMAGE»
  PROB_FINITE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_FINITE_UNION_IN_EVENTS»
  PROB_INDEXED_INTER_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_INTER_IN_EVENTS»
  PROB_INTER_IN_EVENTS := SessionProbability.Measure.«PROB_INTER_IN_EVENTS»
  PROB_LE_1 := SessionProbability.Measure.«PROB_LE_1»
  PROB_MONO := SessionProbability.Measure.«PROB_MONO»
  PROB_POSITIVE := SessionProbability.Measure.«PROB_POSITIVE»
  PROB_SPACE := SessionProbability.Measure.«PROB_SPACE»
  PROB_SPACE_SIGMA_ALGEBRA := SessionProbability.Measure.«PROB_SPACE_SIGMA_ALGEBRA»
  PROB_SUBADDITIVE := SessionProbability.Measure.«PROB_SUBADDITIVE»
  PROB_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_UNION_IN_EVENTS»
  PRODUCT_CLAUSES := Session.PRODUCT_CLAUSES
  PRODUCT_EQ := SessionLibrary.Products.«PRODUCT_EQ»
  PRODUCT_POS_LT := SessionLibrary.Products.«PRODUCT_POS_LT»
  PRODUCT_SING := SessionLibrary.Products.«PRODUCT_SING»
  PRODUCT_UNION := SessionLibrary.Products.«PRODUCT_UNION»
  RANDOM_VARIABLE_ABS := SessionProbability.Expectation.«RANDOM_VARIABLE_ABS»
  RANDOM_VARIABLE_ADD := SessionProbability.Expectation.«RANDOM_VARIABLE_ADD»
  RANDOM_VARIABLE_CONST := SessionProbability.RandomVariables.«RANDOM_VARIABLE_CONST»
  RANDOM_VARIABLE_LEVEL_SET := SessionProbability.Expectation.«RANDOM_VARIABLE_LEVEL_SET»
  RANDOM_VARIABLE_OPEN_INTERVAL := SessionProbability.Expectation.«RANDOM_VARIABLE_OPEN_INTERVAL»
  RANDOM_VARIABLE_SUB := SessionProbability.Expectation.«RANDOM_VARIABLE_SUB»
  RATIONAL_BETWEEN := SessionLibrary.Floor.«RATIONAL_BETWEEN»
  RATIONAL_ENUMERATION := SessionProbability.MartingaleConvergence.«RATIONAL_ENUMERATION»
  REALLIM_1_OVER_N_OFFSET := SessionMultiLib.RealAnalysis.«REALLIM_1_OVER_N_OFFSET»
  REALLIM_ADD := SessionMultiLib.RealAnalysis.«REALLIM_ADD»
  REALLIM_ATREAL := SessionMultiLib.RealAnalysis.«REALLIM_ATREAL»
  REALLIM_AT_POSINFINITY := SessionMultiLib.RealAnalysis.«REALLIM_AT_POSINFINITY»
  REALLIM_CONST := SessionMultiLib.RealAnalysis.«REALLIM_CONST»
  REALLIM_LBOUND := SessionMultiLib.RealAnalysis.«REALLIM_LBOUND»
/-- The core theorems characteristic_functions.ml uses. -/
def core3 : HolProbability.CharacteristicFunctions.CoreThms3 where
  REALLIM_LE := SessionMultiLib.RealAnalysis.«REALLIM_LE»
  REALLIM_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_LMUL»
  REALLIM_NULL_COMPARISON := SessionMultiLib.RealAnalysis.«REALLIM_NULL_COMPARISON»
  REALLIM_NULL_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_NULL_LMUL»
  REALLIM_REAL_CONTINUOUS_FUNCTION := SessionMultiLib.RealAnalysis.«REALLIM_REAL_CONTINUOUS_FUNCTION»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
  REALLIM_SIN_OVER_X := SessionMultiLib.RealAnalysis.«REALLIM_SIN_OVER_X»
  REALLIM_SUM := SessionMultiLib.RealAnalysis.«REALLIM_SUM»
  REALLIM_TRANSFORM := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM»
  REALLIM_TRANSFORM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM_EVENTUALLY»
  REALLIM_UBOUND := SessionMultiLib.RealAnalysis.«REALLIM_UBOUND»
  REALLIM_UNIQUE := SessionMultiLib.RealAnalysis.«REALLIM_UNIQUE»
  REALLIM_WITHINREAL := SessionMultiLib.RealAnalysis.«REALLIM_WITHINREAL»
  REAL_ABS_0 := Session.REAL_ABS_0
  REAL_ABS_ABS := Session.REAL_ABS_ABS
  REAL_ABS_BOUNDS := Session.REAL_ABS_BOUNDS
  REAL_ABS_DIV := Session.REAL_ABS_DIV
  REAL_ABS_EXP := SessionMultiLib.Transcendentals.«REAL_ABS_EXP»
  REAL_ABS_INV := Session.REAL_ABS_INV
  REAL_ABS_LE := Session.REAL_ABS_LE
  REAL_ABS_MUL := Session.REAL_ABS_MUL
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_NZ := Session.REAL_ABS_NZ
  REAL_ABS_POS := Session.REAL_ABS_POS
  REAL_ABS_POW := Session.REAL_ABS_POW
  REAL_ABS_REFL := Session.REAL_ABS_REFL
  REAL_ABS_SIN_BOUND_LE := SessionMultiLib.Transcendentals.«REAL_ABS_SIN_BOUND_LE»
  REAL_ABS_SUB := Session.REAL_ABS_SUB
  REAL_ABS_TRIANGLE := Session.REAL_ABS_TRIANGLE
  REAL_ADD_ASSOC := Session.REAL_ADD_ASSOC
  REAL_ADD_LDISTRIB := Session.REAL_ADD_LDISTRIB
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ADD_RDISTRIB := Session.REAL_ADD_RDISTRIB
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ADD_SUB := Session.REAL_ADD_SUB
  REAL_ARCH := Session.REAL_ARCH
  REAL_ARCH_INV := Session.REAL_ARCH_INV
  REAL_ARCH_INV_SUC := SessionProbability.Expectation.«REAL_ARCH_INV_SUC»
  REAL_ARCH_LT := Session.REAL_ARCH_LT
  REAL_CLOSED_REAL_INTERVAL := SessionMultiLib.Metric.«REAL_CLOSED_REAL_INTERVAL»
  REAL_CLOSED_UNIV := SessionMultiLib.Metric.«REAL_CLOSED_UNIV»
  REAL_CONTINUOUS_ADD := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ADD»
  REAL_CONTINUOUS_ATREAL_COMPOSE := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ATREAL_COMPOSE»
  REAL_CONTINUOUS_ATREAL_WITHINREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ATREAL_WITHINREAL»
  REAL_CONTINUOUS_AT_EXP := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_EXP»
  REAL_CONTINUOUS_AT_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_ID»
  REAL_CONTINUOUS_AT_SIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_SIN»
  REAL_CONTINUOUS_AT_SQRT := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_SQRT»
  REAL_CONTINUOUS_CONST := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_CONST»
  REAL_CONTINUOUS_DIV_ATREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_DIV_ATREAL»
  REAL_CONTINUOUS_DIV_WITHINREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_DIV_WITHINREAL»
  REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET»
  REAL_CONTINUOUS_LMUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_LMUL»
  REAL_CONTINUOUS_MAX := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_MAX»
  REAL_CONTINUOUS_MIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_MIN»
  REAL_CONTINUOUS_MUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_MUL»
  REAL_CONTINUOUS_NEG := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_NEG»
  REAL_CONTINUOUS_ON := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON»
  REAL_CONTINUOUS_ON_ABS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_ABS»
  REAL_CONTINUOUS_ON_ADD := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_ADD»
  REAL_CONTINUOUS_ON_COMPOSE := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_COMPOSE»
  REAL_CONTINUOUS_ON_CONST := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_CONST»
  REAL_CONTINUOUS_ON_COS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_COS»
  REAL_CONTINUOUS_ON_DIV := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_DIV»
  REAL_CONTINUOUS_ON_EQ := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_EQ»
  REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN»
  REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT»
  REAL_CONTINUOUS_ON_EXP := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_EXP»
  REAL_CONTINUOUS_ON_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_ID»
  REAL_CONTINUOUS_ON_INV := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_INV»
  REAL_CONTINUOUS_ON_LMUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_LMUL»
  REAL_CONTINUOUS_ON_MAX := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_MAX»
  REAL_CONTINUOUS_ON_MIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_MIN»
  REAL_CONTINUOUS_ON_MUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_MUL»
  REAL_CONTINUOUS_ON_NEG := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_NEG»
  REAL_CONTINUOUS_ON_POW := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_POW»
  REAL_CONTINUOUS_ON_RMUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_RMUL»
  REAL_CONTINUOUS_ON_SIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SIN»
  REAL_CONTINUOUS_ON_SUB := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SUB»
  REAL_CONTINUOUS_ON_SUBSET := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SUBSET»
  REAL_CONTINUOUS_ON_SUM := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SUM»
  REAL_CONTINUOUS_POW := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_POW»
  REAL_CONTINUOUS_SUB := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_SUB»
  REAL_CONTINUOUS_TRANSFORM_WITHINREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_TRANSFORM_WITHINREAL»
  REAL_CONTINUOUS_WITHINREAL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_WITHINREAL»
  REAL_CONTINUOUS_WITHIN_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_WITHIN_ID»
  REAL_CONTINUOUS_WITHIN_SIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_WITHIN_SIN»
  REAL_CONVEX_ON_EXP := SessionMultiLib.RealAnalysis.«REAL_CONVEX_ON_EXP»
  REAL_CONVEX_ON_IMP_JENSEN := SessionMultiLib.RealAnalysis.«REAL_CONVEX_ON_IMP_JENSEN»
  REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL := SessionMultiLib.RealAnalysis.«REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL»
  REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE := SessionMultiLib.RealAnalysis.«REAL_DIFFERENTIABLE_ON_DIFFERENTIABLE»
  REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON := SessionMultiLib.RealAnalysis.«REAL_DIFFERENTIABLE_ON_IMP_REAL_CONTINUOUS_ON»
  REAL_DIV_1 := Session.REAL_DIV_1
  REAL_DIV_EQ_0 := Session.REAL_DIV_EQ_0
  REAL_DIV_LMUL := Session.REAL_DIV_LMUL
  REAL_DIV_REFL := Session.REAL_DIV_REFL
  REAL_DIV_RMUL := Session.REAL_DIV_RMUL
  REAL_ENTIRE := Session.REAL_ENTIRE
  REAL_EQ_IMP_LE := Session.REAL_EQ_IMP_LE
  REAL_EVENPOW_ABS := Session.REAL_EVENPOW_ABS
  REAL_EXP_0 := SessionMultiLib.Transcendentals.«REAL_EXP_0»
  REAL_EXP_ADD := SessionMultiLib.Transcendentals.«REAL_EXP_ADD»
  REAL_EXP_LE_X := SessionMultiLib.Transcendentals.«REAL_EXP_LE_X»
  REAL_EXP_MONO_LE := SessionMultiLib.Transcendentals.«REAL_EXP_MONO_LE»
  REAL_EXP_N := SessionMultiLib.Transcendentals.«REAL_EXP_N»
  REAL_EXP_NEG := SessionMultiLib.Transcendentals.«REAL_EXP_NEG»
  REAL_EXP_NZ := SessionMultiLib.Transcendentals.«REAL_EXP_NZ»
  REAL_EXP_POS_LE := SessionMultiLib.Transcendentals.«REAL_EXP_POS_LE»
  REAL_EXP_POS_LT := SessionMultiLib.Transcendentals.«REAL_EXP_POS_LT»
  REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS := SessionMultiLib.RealAnalysis.«REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS»
  REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR := SessionMultiLib.RealAnalysis.«REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR»
  REAL_HALF := SessionMultiLib.Misc.«REAL_HALF»
  REAL_INF_BOUNDS := Session.REAL_INF_BOUNDS
  REAL_INF_LE := Session.REAL_INF_LE
  REAL_INTEGRABLE_ADD := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_ADD»
  REAL_INTEGRABLE_CONST := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_CONST»
  REAL_INTEGRABLE_CONTINUOUS := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_CONTINUOUS»
  REAL_INTEGRABLE_EQ := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_EQ»
  REAL_INTEGRABLE_INTEGRAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_INTEGRAL»
  REAL_INTEGRABLE_LMUL := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_LMUL»
  REAL_INTEGRABLE_ON_EMPTY := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_ON_EMPTY»
  REAL_INTEGRABLE_ON_SUBINTERVAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_ON_SUBINTERVAL»
  REAL_INTEGRABLE_ON_SUBINTERVAL_GEN := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_ON_SUBINTERVAL_GEN»
  REAL_INTEGRABLE_SPIKE := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_SPIKE»
  REAL_INTEGRABLE_SUB := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_SUB»
  REAL_INTEGRAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL»
  REAL_INTEGRAL_0 := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_0»
  REAL_INTEGRAL_ABS_BOUND_INTEGRAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_ABS_BOUND_INTEGRAL»
  REAL_INTEGRAL_ADD := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_ADD»
  REAL_INTEGRAL_COMBINE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_COMBINE»
  REAL_INTEGRAL_CONST := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_CONST»
  REAL_INTEGRAL_HAS_REAL_DERIVATIVE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_HAS_REAL_DERIVATIVE»
  REAL_INTEGRAL_LE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_LE»
  REAL_INTEGRAL_LMUL := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_LMUL»
  REAL_INTEGRAL_NULL := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_NULL»
  REAL_INTEGRAL_POS := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_POS»
  REAL_INTEGRAL_REFLECT_GEN := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_REFLECT_GEN»
  REAL_INTEGRAL_RESTRICT_UNIV := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_RESTRICT_UNIV»
  REAL_INTEGRAL_SPIKE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_SPIKE»
  REAL_INTEGRAL_SUB := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_SUB»
  REAL_INTEGRAL_SUBSET_LE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_SUBSET_LE»
/-- The core theorems characteristic_functions.ml uses. -/
def core4 : HolProbability.CharacteristicFunctions.CoreThms4 where
  REAL_INTEGRAL_UBOUND := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_UBOUND»
  REAL_INTEGRAL_UNIQUE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_UNIQUE»
  REAL_INTEGRATION_BY_PARTS_SIMPLE := SessionMultiLib.RealAnalysis.«REAL_INTEGRATION_BY_PARTS_SIMPLE»
  REAL_INTERVAL_EQ_EMPTY := SessionMultiLib.Misc.«REAL_INTERVAL_EQ_EMPTY»
  REAL_INTERVAL_INTERVAL := SessionMultiLib.Topology.«REAL_INTERVAL_INTERVAL»
  REAL_INV_0 := Session.REAL_INV_0
  REAL_INV_INV := Session.REAL_INV_INV
  REAL_INV_LE_1 := Session.REAL_INV_LE_1
  REAL_INV_MUL := Session.REAL_INV_MUL
  REAL_LET_TRANS := Session.REAL_LET_TRANS
  REAL_LE_01 := Session.REAL_LE_01
  REAL_LE_ADD2 := Session.REAL_LE_ADD2
  REAL_LE_DIV := Session.REAL_LE_DIV
  REAL_LE_DIV2_EQ := Session.REAL_LE_DIV2_EQ
  REAL_LE_INF := Session.REAL_LE_INF
  REAL_LE_INF_SUBSET := Session.REAL_LE_INF_SUBSET
  REAL_LE_INV := Session.REAL_LE_INV
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_INV_EQ := Session.REAL_LE_INV_EQ
  REAL_LE_LDIV_EQ := Session.REAL_LE_LDIV_EQ
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_LMUL_EQ := Session.REAL_LE_LMUL_EQ
  REAL_LE_MUL := Session.REAL_LE_MUL
  REAL_LE_MUL2 := Session.REAL_LE_MUL2
  REAL_LE_NEG2 := Session.REAL_LE_NEG2
  REAL_LE_POW_2 := Session.REAL_LE_POW_2
  REAL_LE_RDIV_EQ := Session.REAL_LE_RDIV_EQ
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_RMUL_EQ := Session.REAL_LE_RMUL_EQ
  REAL_LE_SQUARE_ABS := Session.REAL_LE_SQUARE_ABS
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LTE_ADD := Session.REAL_LTE_ADD
  REAL_LTE_TRANS := Session.REAL_LTE_TRANS
  REAL_LT_01 := Session.REAL_LT_01
  REAL_LT_DIV := Session.REAL_LT_DIV
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_IMP_NZ := Session.REAL_LT_IMP_NZ
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_LT_INV2 := Session.REAL_LT_INV2
  REAL_LT_INV_EQ := Session.REAL_LT_INV_EQ
  REAL_LT_LDIV_EQ := Session.REAL_LT_LDIV_EQ
  REAL_LT_LE := Session.REAL_LT_LE
  REAL_LT_LMUL := Session.REAL_LT_LMUL
  REAL_LT_LMUL_EQ := Session.REAL_LT_LMUL_EQ
  REAL_LT_MIN := Session.REAL_LT_MIN
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_LT_MUL2 := Session.REAL_LT_MUL2
  REAL_LT_POW_2 := Session.REAL_LT_POW_2
  REAL_LT_RCANCEL_IMP := Session.REAL_LT_RCANCEL_IMP
  REAL_LT_RDIV_EQ := Session.REAL_LT_RDIV_EQ
  REAL_LT_RMUL := Session.REAL_LT_RMUL
  REAL_LT_RMUL_EQ := Session.REAL_LT_RMUL_EQ
  REAL_LT_SQUARE_ABS := Session.REAL_LT_SQUARE_ABS
  REAL_LT_TRANS := Session.REAL_LT_TRANS
  REAL_MAX_LE := Session.REAL_MAX_LE
  REAL_MEASURABLE_BOUNDED_AE_BY_INTEGRABLE_IMP_INTEGRABLE := SessionMultiLib.RealAnalysis.«REAL_MEASURABLE_BOUNDED_AE_BY_INTEGRABLE_IMP_INTEGRABLE»
  REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE := SessionMultiLib.RealAnalysis.«REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE»
  REAL_MEASURABLE_ON_DIV := SessionMultiLib.RealAnalysis.«REAL_MEASURABLE_ON_DIV»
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
  REAL_NEGLIGIBLE_EMPTY := SessionMultiLib.RealAnalysis.«REAL_NEGLIGIBLE_EMPTY»
  REAL_NEGLIGIBLE_SING := SessionMultiLib.RealAnalysis.«REAL_NEGLIGIBLE_SING»
  REAL_NEGLIGIBLE_SUBSET := SessionMultiLib.RealAnalysis.«REAL_NEGLIGIBLE_SUBSET»
  REAL_NEG_0 := Session.REAL_NEG_0
  REAL_NEG_ADD := Session.REAL_NEG_ADD
  REAL_NEG_LE0 := Session.REAL_NEG_LE0
  REAL_NEG_NEG := Session.REAL_NEG_NEG
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_NOT_LT := Session.REAL_NOT_LT
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_LE := Session.REAL_OF_NUM_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_SUB := Session.REAL_OF_NUM_SUB
  REAL_OF_NUM_SUC := Session.REAL_OF_NUM_SUC
  REAL_OPEN_UNIV := SessionMultiLib.Metric.«REAL_OPEN_UNIV»
  REAL_POS := Session.REAL_POS
  REAL_POW2_ABS := Session.REAL_POW2_ABS
  REAL_POW_1 := Session.REAL_POW_1
  REAL_POW_1_LE := Session.REAL_POW_1_LE
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_DIV := Session.REAL_POW_DIV
  REAL_POW_INV := Session.REAL_POW_INV
  REAL_POW_LE2 := Session.REAL_POW_LE2
  REAL_POW_LT := Session.REAL_POW_LT
  REAL_POW_LT2 := Session.REAL_POW_LT2
  REAL_POW_MONO_INV := Session.REAL_POW_MONO_INV
  REAL_POW_MUL := Session.REAL_POW_MUL
  REAL_POW_NEG := Session.REAL_POW_NEG
  REAL_POW_ONE := Session.REAL_POW_ONE
  REAL_POW_POW := Session.REAL_POW_POW
  REAL_POW_ZERO := Session.REAL_POW_ZERO
  REAL_SEQ_OFFSET := SessionMultiLib.RealAnalysis.«REAL_SEQ_OFFSET»
  REAL_SUB_0 := Session.REAL_SUB_0
  REAL_SUB_ADD := Session.REAL_SUB_ADD
  REAL_SUB_LDISTRIB := Session.REAL_SUB_LDISTRIB
  REAL_SUB_LE := Session.REAL_SUB_LE
  REAL_SUB_LT := Session.REAL_SUB_LT
  REAL_SUB_LZERO := Session.REAL_SUB_LZERO
  REAL_SUB_RDISTRIB := Session.REAL_SUB_RDISTRIB
  REAL_SUB_REFL := Session.REAL_SUB_REFL
  REAL_SUB_RZERO := Session.REAL_SUB_RZERO
  REAL_SUB_SUB2 := Session.REAL_SUB_SUB2
  REAL_SUMMABLE_COMPARISON := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_COMPARISON»
  REAL_SUMMABLE_GP := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_GP»
  REAL_TAYLOR := SessionMultiLib.RealAnalysis.«REAL_TAYLOR»
  RV_LEVEL_GE_IN_EVENTS := SessionProbability.Expectation.«RV_LEVEL_GE_IN_EVENTS»
  RV_PREIMAGE_GE := SessionProbability.RandomVariables.«RV_PREIMAGE_GE»
  SELECT_AX := Session.SELECT_AX
  SELECT_UNIQUE := Session.SELECT_UNIQUE
  SET_IN_SIMP := SessionProbability.Expectation.«SET_IN_SIMP»
  SIGMA_ALGEBRA_INTER := SessionProbability.Measure.«SIGMA_ALGEBRA_INTER»
  SIGMA_ALGEBRA_UNION_COUNTABLE := SessionProbability.Measure.«SIGMA_ALGEBRA_UNION_COUNTABLE»
  SIGMA_ATOM_CONTAINS := SessionProbability.MartingaleConvergence.«SIGMA_ATOM_CONTAINS»
  SIGMA_ATOM_IN_G := SessionProbability.MartingaleConvergence.«SIGMA_ATOM_IN_G»
  SIGMA_ATOM_SUBSET := SessionProbability.MartingaleConvergence.«SIGMA_ATOM_SUBSET»
  SIMPLE_COND_EXP_PROPERTY := SessionProbability.MartingaleConvergence.«SIMPLE_COND_EXP_PROPERTY»
  SIMPLE_COND_EXP_SIMPLE_RV := SessionProbability.MartingaleConvergence.«SIMPLE_COND_EXP_SIMPLE_RV»
  SIMPLE_COND_EXP_SIMPLE_RV_WRT := SessionProbability.MartingaleConvergence.«SIMPLE_COND_EXP_SIMPLE_RV_WRT»
  SIMPLE_COVARIANCE_INDEP := SessionProbability.Expectation.«SIMPLE_COVARIANCE_INDEP»
  SIMPLE_EXPECTATION_ABS_LE := SessionProbability.Expectation.«SIMPLE_EXPECTATION_ABS_LE»
  SIMPLE_EXPECTATION_ADD := SessionProbability.Expectation.«SIMPLE_EXPECTATION_ADD»
  SIMPLE_EXPECTATION_CMUL := SessionProbability.Expectation.«SIMPLE_EXPECTATION_CMUL»
  SIMPLE_EXPECTATION_CONST := SessionProbability.Expectation.«SIMPLE_EXPECTATION_CONST»
  SIMPLE_EXPECTATION_EXT := SessionProbability.Expectation.«SIMPLE_EXPECTATION_EXT»
  SIMPLE_EXPECTATION_INDICATOR := SessionProbability.Expectation.«SIMPLE_EXPECTATION_INDICATOR»
  SIMPLE_EXPECTATION_MONO := SessionProbability.Expectation.«SIMPLE_EXPECTATION_MONO»
  SIMPLE_EXPECTATION_POS := SessionProbability.Expectation.«SIMPLE_EXPECTATION_POS»
  SIMPLE_EXPECTATION_POW2_DIV := SessionProbability.Expectation.«SIMPLE_EXPECTATION_POW2_DIV»
  SIMPLE_EXPECTATION_PRODUCT_INDEP := SessionProbability.Expectation.«SIMPLE_EXPECTATION_PRODUCT_INDEP»
  SIMPLE_EXPECTATION_SUB := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUB»
/-- The core theorems characteristic_functions.ml uses. -/
def core5 : HolProbability.CharacteristicFunctions.CoreThms5 where
  SIMPLE_EXPECTATION_SUM_FINITE := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUM_FINITE»
  SIMPLE_EXPECTATION_SUM_NUMSEG := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUM_NUMSEG»
  SIMPLE_EXPECTATION_SUM_ZERO := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUM_ZERO»
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SIMPLE_IMP_MARTINGALE := SessionProbability.Martingales.«SIMPLE_IMP_MARTINGALE»
  SIMPLE_MARTINGALE_EXPECTATION_CONST := SessionProbability.Martingales.«SIMPLE_MARTINGALE_EXPECTATION_CONST»
  SIMPLE_RV_ABS := SessionProbability.Expectation.«SIMPLE_RV_ABS»
  SIMPLE_RV_ADD := SessionProbability.Expectation.«SIMPLE_RV_ADD»
  SIMPLE_RV_BOUNDED := SessionProbability.Expectation.«SIMPLE_RV_BOUNDED»
  SIMPLE_RV_CMUL := SessionProbability.Expectation.«SIMPLE_RV_CMUL»
  SIMPLE_RV_CONST := SessionProbability.Expectation.«SIMPLE_RV_CONST»
  SIMPLE_RV_INDICATOR := SessionProbability.Expectation.«SIMPLE_RV_INDICATOR»
  SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS := SessionProbability.Expectation.«SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS»
  SIMPLE_RV_MUL := SessionProbability.Expectation.«SIMPLE_RV_MUL»
  SIMPLE_RV_NEG := SessionProbability.Expectation.«SIMPLE_RV_NEG»
  SIMPLE_RV_SQUARE := SessionProbability.Expectation.«SIMPLE_RV_SQUARE»
  SIMPLE_RV_SUB := SessionProbability.Expectation.«SIMPLE_RV_SUB»
  SIMPLE_RV_SUM := SessionProbability.Expectation.«SIMPLE_RV_SUM»
  SIMPLE_RV_SUM_FINITE := SessionProbability.Expectation.«SIMPLE_RV_SUM_FINITE»
  SIMPLE_RV_SUM_NUMSEG := SessionProbability.Expectation.«SIMPLE_RV_SUM_NUMSEG»
  SIMPLE_RV_WRT_IMP_SIMPLE_RV := SessionProbability.Martingales.«SIMPLE_RV_WRT_IMP_SIMPLE_RV»
  SIMPLE_VARIANCE_ALT := SessionProbability.Expectation.«SIMPLE_VARIANCE_ALT»
  SIMPLE_VARIANCE_NONNEG := SessionProbability.Expectation.«SIMPLE_VARIANCE_NONNEG»
  SIMPLE_VARIANCE_SUM_IID := SessionProbability.Expectation.«SIMPLE_VARIANCE_SUM_IID»
  SIN_0 := SessionMultiLib.Transcendentals.«SIN_0»
  SIN_ADD := SessionMultiLib.Transcendentals.«SIN_ADD»
  SIN_BOUND := SessionMultiLib.Transcendentals.«SIN_BOUND»
  SIN_BOUNDS := SessionMultiLib.Transcendentals.«SIN_BOUNDS»
  SIN_CIRCLE := SessionMultiLib.Transcendentals.«SIN_CIRCLE»
  SIN_DOUBLE := SessionMultiLib.Transcendentals.«SIN_DOUBLE»
  SIN_NEG := SessionMultiLib.Transcendentals.«SIN_NEG»
  SIN_PERIODIC := SessionMultiLib.Transcendentals.«SIN_PERIODIC»
  SIN_SUB := SessionMultiLib.Transcendentals.«SIN_SUB»
  SND := Session.SND
  SNDCART_PASTECART := Session.SNDCART_PASTECART
  SQRT_0 := Session.SQRT_0
  SQRT_INV := Session.SQRT_INV
  SQRT_MUL := Session.SQRT_MUL
  SQRT_POS_LE := Session.SQRT_POS_LE
  SQRT_POS_LT := Session.SQRT_POS_LT
  SQRT_POW2 := Session.SQRT_POW2
  SQRT_POW_2 := Session.SQRT_POW_2
  SUBSEQUENCE_STEPWISE := SessionMultiLib.Misc.«SUBSEQUENCE_STEPWISE»
  SUBSET := Session.SUBSET
  SUBSET_ANTISYM := Session.SUBSET_ANTISYM
  SUBSET_NUMSEG := Session.SUBSET_NUMSEG
  SUBSET_REAL_INTERVAL := SessionMultiLib.Misc.«SUBSET_REAL_INTERVAL»
  SUBSET_REFL := Session.SUBSET_REFL
  SUBSET_TRANS := Session.SUBSET_TRANS
  SUBSET_UNIV := Session.SUBSET_UNIV
  SUB_SIGMA_ALGEBRA_IN_EVENTS := SessionProbability.Martingales.«SUB_SIGMA_ALGEBRA_IN_EVENTS»
  SUC_SUB1 := Session.SUC_SUB1
  SUM_ABS_LE := Session.SUM_ABS_LE
  SUM_ABS_NUMSEG := Session.SUM_ABS_NUMSEG
  SUM_ADD := Session.SUM_ADD
  SUM_CLAUSES := Session.SUM_CLAUSES
  SUM_CLAUSES_LEFT := Session.SUM_CLAUSES_LEFT
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_CLAUSES_RIGHT := Session.SUM_CLAUSES_RIGHT
  SUM_CONST_NUMSEG := Session.SUM_CONST_NUMSEG
  SUM_DELTA := Session.SUM_DELTA
  SUM_EQ := Session.SUM_EQ
  SUM_EQ_0 := Session.SUM_EQ_0
  SUM_EQ_0_NUMSEG := Session.SUM_EQ_0_NUMSEG
  SUM_EQ_NUMSEG := Session.SUM_EQ_NUMSEG
  SUM_LE := Session.SUM_LE
  SUM_LE_NUMSEG := Session.SUM_LE_NUMSEG
  SUM_LMUL := Session.SUM_LMUL
  SUM_LT_ALL := Session.SUM_LT_ALL
  SUM_POS_LT_ALL := Session.SUM_POS_LT_ALL
  SUM_RMUL := Session.SUM_RMUL
  SUM_SING_NUMSEG := Session.SUM_SING_NUMSEG
  SUM_SUB := Session.SUM_SUB
  SUM_SUB_NUMSEG := Session.SUM_SUB_NUMSEG
  SUM_TRIV_NUMSEG := Session.SUM_TRIV_NUMSEG
  SUPERMARTINGALE_NEG_SUBMARTINGALE := SessionProbability.MartingaleConvergence.«SUPERMARTINGALE_NEG_SUBMARTINGALE»
  TAYLOR_CCOS := SessionMultiLib.Transcendentals.«TAYLOR_CCOS»
  TAYLOR_CSIN := SessionMultiLib.Transcendentals.«TAYLOR_CSIN»
  TRANSITIVE_STEPWISE_LE := Session.TRANSITIVE_STEPWISE_LE
  TRANSITIVE_STEPWISE_LT := Session.TRANSITIVE_STEPWISE_LT
  TRIVIAL_LIMIT_SEQUENTIALLY := SessionMultiLib.Metric.«TRIVIAL_LIMIT_SEQUENTIALLY»
  UNIONS_GSPEC := Session.UNIONS_GSPEC
  UNIONS_IMAGE := Session.UNIONS_IMAGE
  UNION_EMPTY := Session.UNION_EMPTY
  VARIANCE_SIMPLE := SessionProbability.Expectation.«VARIANCE_SIMPLE»
  VECTOR_ADD_RID := SessionMultiLib.Vectors.«VECTOR_ADD_RID»
  VECTOR_MUL_ASSOC := SessionMultiLib.Vectors.«VECTOR_MUL_ASSOC»
  VECTOR_MUL_LID := SessionMultiLib.Vectors.«VECTOR_MUL_LID»
  VECTOR_MUL_RZERO := SessionMultiLib.Vectors.«VECTOR_MUL_RZERO»
  VECTOR_NEG_0 := SessionMultiLib.Vectors.«VECTOR_NEG_0»
  VSUM_CLAUSES_LEFT := SessionMultiLib.Vectors.«VSUM_CLAUSES_LEFT»
  VSUM_CLAUSES_NUMSEG := SessionMultiLib.Vectors.«VSUM_CLAUSES_NUMSEG»
  WEIERSTRASS_TRIG_POLYNOMIAL := SessionMultiLib.Fourier.«WEIERSTRASS_TRIG_POLYNOMIAL»
  WITHINREAL_UNIV := SessionMultiLib.RealAnalysis.«WITHINREAL_UNIV»
  absolutely_real_integrable_on := SessionMultiLib.RealAnalysis.«absolutely_real_integrable_on»
  adapted := SessionProbability.Martingales.«adapted»
  cdf := SessionProbability.Expectation.«cdf»
  char_fn_im := SessionProbability.Expectation.«char_fn_im»
  char_fn_re := SessionProbability.Expectation.«char_fn_re»
  complex_pow := SessionMultiLib.ComplexAlgebra.«complex_pow»
  cond_exp := SessionProbability.MartingaleConvergence.«cond_exp»
  converges_as := SessionProbability.Expectation.«converges_as»
  converges_in_prob := SessionProbability.Expectation.«converges_in_prob»
  distribution_fn := SessionProbability.Expectation.«distribution_fn»
  drop := SessionMultiLib.Vectors.«drop»
  filtration := SessionProbability.Martingales.«filtration»
  has_real_integral := SessionMultiLib.RealAnalysis.«has_real_integral»
  indep_rv := SessionProbability.Expectation.«indep_rv»
  indicator_fn := SessionProbability.RandomVariables.«indicator_fn»
  integrable_on := SessionMultiLib.Integration.«integrable_on»
  is_realinterval := SessionMultiLib.Misc.«is_realinterval»
  martingale := SessionProbability.Martingales.«martingale»
  measurable_wrt := SessionProbability.Martingales.«measurable_wrt»
  num_CASES := Session.num_CASES
  num_RECURSION := Session.num_RECURSION
  num_WOP := Session.num_WOP
  o_DEF := Session.o_DEF
  o_THM := Session.o_THM
  pairwise := Session.pairwise
  predictable := SessionProbability.Martingales.«predictable»
  random_variable := SessionProbability.RandomVariables.«random_variable»
  real_bounded := SessionMultiLib.Metric.«real_bounded»
  real_continuous_atreal := SessionMultiLib.RealAnalysis.«real_continuous_atreal»
  real_convex_on := SessionMultiLib.RealAnalysis.«real_convex_on»
  real_differentiable := SessionMultiLib.RealAnalysis.«real_differentiable»
  real_div := Session.real_div
  real_ge := Session.real_ge
  real_integrable_on := SessionMultiLib.RealAnalysis.«real_integrable_on»
  real_max := Session.real_max
  real_min := Session.real_min
  real_pow := Session.real_pow
  sigma_algebra := SessionProbability.Measure.«sigma_algebra»
  sigma_atom := SessionProbability.MartingaleConvergence.«sigma_atom»
  simple_adapted := SessionProbability.Martingales.«simple_adapted»
  simple_expectation := SessionProbability.Expectation.«simple_expectation»
  simple_martingale := SessionProbability.Martingales.«simple_martingale»
  simple_rv := SessionProbability.Expectation.«simple_rv»
  simple_rv_wrt := SessionProbability.Martingales.«simple_rv_wrt»
  simple_submartingale := SessionProbability.Martingales.«simple_submartingale»
  sub_sigma_algebra := SessionProbability.Martingales.«sub_sigma_algebra»
  submartingale := SessionProbability.Martingales.«submartingale»

/-- What characteristic_functions.ml uses from Session. -/
def deps : HolProbability.CharacteristicFunctions.CharacteristicFunctionsDeps where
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
  COND_ELIM_CONV := Session.COND_ELIM_CONV
  REAL_DIFF_CONV t := (SessionMultiLib.RealAnalysis.REAL_DIFF_CONV t).run
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  SELECT_CONV t := pure (Session.SELECT_CONV t)
  REAL_DIFFERENTIABLE_TAC := SessionMultiLib.RealAnalysis.REAL_DIFFERENTIABLE_TAC
  REAL_DIFF_TAC := SessionMultiLib.RealAnalysis.REAL_DIFF_TAC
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

/- The bundles, in characteristic_functions.ml order. -/
initialize BCharacteristicFunctions01 : HolProbability.CharacteristicFunctions.CharacteristicFunctions01 ←
  ioB "setupCharacteristicFunctions01" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions01 deps).run
initialize BCharacteristicFunctions02 : HolProbability.CharacteristicFunctions.CharacteristicFunctions02 ←
  ioB "setupCharacteristicFunctions02" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions02 deps BCharacteristicFunctions01).run
initialize BCharacteristicFunctions03 : HolProbability.CharacteristicFunctions.CharacteristicFunctions03 ←
  ioB "setupCharacteristicFunctions03" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions03 deps BCharacteristicFunctions01 BCharacteristicFunctions02).run
initialize BCharacteristicFunctions04 : HolProbability.CharacteristicFunctions.CharacteristicFunctions04 ←
  ioB "setupCharacteristicFunctions04" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions04 deps BCharacteristicFunctions01 BCharacteristicFunctions03).run
initialize BCharacteristicFunctions05 : HolProbability.CharacteristicFunctions.CharacteristicFunctions05 ←
  ioB "setupCharacteristicFunctions05" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions05 deps BCharacteristicFunctions01 BCharacteristicFunctions04).run
initialize BCharacteristicFunctions06 : HolProbability.CharacteristicFunctions.CharacteristicFunctions06 ←
  ioB "setupCharacteristicFunctions06" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions06 deps BCharacteristicFunctions04 BCharacteristicFunctions05).run
initialize BCharacteristicFunctions07 : HolProbability.CharacteristicFunctions.CharacteristicFunctions07 ←
  ioB "setupCharacteristicFunctions07" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions07 deps BCharacteristicFunctions06).run
initialize BCharacteristicFunctions08 : HolProbability.CharacteristicFunctions.CharacteristicFunctions08 ←
  ioB "setupCharacteristicFunctions08" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions08 deps BCharacteristicFunctions06 BCharacteristicFunctions07).run
initialize BCharacteristicFunctions09 : HolProbability.CharacteristicFunctions.CharacteristicFunctions09 ←
  ioB "setupCharacteristicFunctions09" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions09 deps BCharacteristicFunctions01 BCharacteristicFunctions08).run
initialize BCharacteristicFunctions10 : HolProbability.CharacteristicFunctions.CharacteristicFunctions10 ←
  ioB "setupCharacteristicFunctions10" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions10 deps BCharacteristicFunctions07 BCharacteristicFunctions08 BCharacteristicFunctions09).run
initialize BCharacteristicFunctions11 : HolProbability.CharacteristicFunctions.CharacteristicFunctions11 ←
  ioB "setupCharacteristicFunctions11" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions11 deps BCharacteristicFunctions10).run
initialize BCharacteristicFunctions12 : HolProbability.CharacteristicFunctions.CharacteristicFunctions12 ←
  ioB "setupCharacteristicFunctions12" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions12 deps BCharacteristicFunctions10 BCharacteristicFunctions11).run
initialize BCharacteristicFunctions13 : HolProbability.CharacteristicFunctions.CharacteristicFunctions13 ←
  ioB "setupCharacteristicFunctions13" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions13 deps BCharacteristicFunctions12).run
initialize BCharacteristicFunctions14 : HolProbability.CharacteristicFunctions.CharacteristicFunctions14 ←
  ioB "setupCharacteristicFunctions14" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions14 deps BCharacteristicFunctions01 BCharacteristicFunctions12 BCharacteristicFunctions13).run
initialize BCharacteristicFunctions15 : HolProbability.CharacteristicFunctions.CharacteristicFunctions15 ←
  ioB "setupCharacteristicFunctions15" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions15 deps BCharacteristicFunctions01 BCharacteristicFunctions13 BCharacteristicFunctions14).run
initialize BCharacteristicFunctions16 : HolProbability.CharacteristicFunctions.CharacteristicFunctions16 ←
  ioB "setupCharacteristicFunctions16" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions16 deps BCharacteristicFunctions01 BCharacteristicFunctions13 BCharacteristicFunctions14 BCharacteristicFunctions15).run
initialize BCharacteristicFunctions17 : HolProbability.CharacteristicFunctions.CharacteristicFunctions17 ←
  ioB "setupCharacteristicFunctions17" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions17 deps BCharacteristicFunctions01 BCharacteristicFunctions04 BCharacteristicFunctions08 BCharacteristicFunctions13 BCharacteristicFunctions14 BCharacteristicFunctions15 BCharacteristicFunctions16).run
initialize BCharacteristicFunctions18 : HolProbability.CharacteristicFunctions.CharacteristicFunctions18 ←
  ioB "setupCharacteristicFunctions18" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions18 deps BCharacteristicFunctions08 BCharacteristicFunctions17).run
initialize BCharacteristicFunctions19 : HolProbability.CharacteristicFunctions.CharacteristicFunctions19 ←
  ioB "setupCharacteristicFunctions19" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions19 deps BCharacteristicFunctions08 BCharacteristicFunctions14 BCharacteristicFunctions17 BCharacteristicFunctions18).run
initialize BCharacteristicFunctions20 : HolProbability.CharacteristicFunctions.CharacteristicFunctions20 ←
  ioB "setupCharacteristicFunctions20" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions20 deps BCharacteristicFunctions14 BCharacteristicFunctions19).run
initialize BCharacteristicFunctions21 : HolProbability.CharacteristicFunctions.CharacteristicFunctions21 ←
  ioB "setupCharacteristicFunctions21" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions21 deps BCharacteristicFunctions01 BCharacteristicFunctions13 BCharacteristicFunctions15 BCharacteristicFunctions16 BCharacteristicFunctions20).run
initialize BCharacteristicFunctions22 : HolProbability.CharacteristicFunctions.CharacteristicFunctions22 ←
  ioB "setupCharacteristicFunctions22" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions22 deps BCharacteristicFunctions11 BCharacteristicFunctions15 BCharacteristicFunctions16 BCharacteristicFunctions21).run
initialize BCharacteristicFunctions23 : HolProbability.CharacteristicFunctions.CharacteristicFunctions23 ←
  ioB "setupCharacteristicFunctions23" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions23 deps BCharacteristicFunctions21 BCharacteristicFunctions22).run
initialize BCharacteristicFunctions24 : HolProbability.CharacteristicFunctions.CharacteristicFunctions24 ←
  ioB "setupCharacteristicFunctions24" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions24 deps BCharacteristicFunctions10 BCharacteristicFunctions23).run
initialize BCharacteristicFunctions25 : HolProbability.CharacteristicFunctions.CharacteristicFunctions25 ←
  ioB "setupCharacteristicFunctions25" (HolProbability.CharacteristicFunctions.setupCharacteristicFunctions25 deps BCharacteristicFunctions01 BCharacteristicFunctions02 BCharacteristicFunctions10 BCharacteristicFunctions23 BCharacteristicFunctions24).run

-- CharacteristicFunctions01
def simple_cdf : thm := BCharacteristicFunctions01.simple_cdf
def simple_char_fn_re : thm := BCharacteristicFunctions01.simple_char_fn_re
def simple_char_fn_im : thm := BCharacteristicFunctions01.simple_char_fn_im
def SIMPLE_CHAR_FN_ZERO : thm := BCharacteristicFunctions01.SIMPLE_CHAR_FN_ZERO
def SIMPLE_CDF_BOUNDS : thm := BCharacteristicFunctions01.SIMPLE_CDF_BOUNDS
def SIMPLE_RV_REAL_COMPOSE : thm := BCharacteristicFunctions01.SIMPLE_RV_REAL_COMPOSE
def SIMPLE_EXPECTATION_UPPER_BOUND : thm := BCharacteristicFunctions01.SIMPLE_EXPECTATION_UPPER_BOUND
def SIMPLE_EXPECTATION_LOWER_BOUND : thm := BCharacteristicFunctions01.SIMPLE_EXPECTATION_LOWER_BOUND
def SIMPLE_CHAR_FN_RE_BOUND : thm := BCharacteristicFunctions01.SIMPLE_CHAR_FN_RE_BOUND
def SIMPLE_CHAR_FN_IM_BOUND : thm := BCharacteristicFunctions01.SIMPLE_CHAR_FN_IM_BOUND
def SIN_POW2_LE : thm := BCharacteristicFunctions01.SIN_POW2_LE
def ONE_MINUS_COS_LE : thm := BCharacteristicFunctions01.ONE_MINUS_COS_LE
def SIMPLE_RV_COMPOSE_SUM_INDICATOR : thm := BCharacteristicFunctions01.SIMPLE_RV_COMPOSE_SUM_INDICATOR
def SIMPLE_EXPECTATION_COMPOSE_SUM : thm := BCharacteristicFunctions01.SIMPLE_EXPECTATION_COMPOSE_SUM
def SIMPLE_PROB_SUM_ONE : thm := BCharacteristicFunctions01.SIMPLE_PROB_SUM_ONE
def SIMPLE_JENSEN : thm := BCharacteristicFunctions01.SIMPLE_JENSEN
def SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP : thm := BCharacteristicFunctions01.SIMPLE_EXPECTATION_PRODUCT_COMPOSE_INDEP
def SIMPLE_CHAR_FN_ADD_INDEP_RE : thm := BCharacteristicFunctions01.SIMPLE_CHAR_FN_ADD_INDEP_RE

-- CharacteristicFunctions02
def SIMPLE_CHAR_FN_ADD_INDEP_IM : thm := BCharacteristicFunctions02.SIMPLE_CHAR_FN_ADD_INDEP_IM
def SIMPLE_EXPECTATION_SQ_LE : thm := BCharacteristicFunctions02.SIMPLE_EXPECTATION_SQ_LE
def SIMPLE_CHAR_FN_MODULUS_LE : thm := BCharacteristicFunctions02.SIMPLE_CHAR_FN_MODULUS_LE
def COMPLEX_PRODUCT_MODULUS_SQ : thm := BCharacteristicFunctions02.COMPLEX_PRODUCT_MODULUS_SQ
def SIMPLE_CHAR_FN_SUM_IID_MODULUS : thm := BCharacteristicFunctions02.SIMPLE_CHAR_FN_SUM_IID_MODULUS
def COS_APPROX_BOUND : thm := BCharacteristicFunctions02.COS_APPROX_BOUND
def SIMPLE_CHAR_FN_RE_APPROX : thm := BCharacteristicFunctions02.SIMPLE_CHAR_FN_RE_APPROX
def LOG_LOWER_BOUND : thm := BCharacteristicFunctions02.LOG_LOWER_BOUND
def POW_LE_EXP_NEG : thm := BCharacteristicFunctions02.POW_LE_EXP_NEG
def EXP_NEG_LE_POW : thm := BCharacteristicFunctions02.EXP_NEG_LE_POW
def ONE_MINUS_EXP_NEG_LE : thm := BCharacteristicFunctions02.ONE_MINUS_EXP_NEG_LE
def EXP_DIFF_LE : thm := BCharacteristicFunctions02.EXP_DIFF_LE
def POW_EXP_NEG_DIFF : thm := BCharacteristicFunctions02.POW_EXP_NEG_DIFF
def REALLIM_POW_EXP_NEG : thm := BCharacteristicFunctions02.REALLIM_POW_EXP_NEG
def POW_DIFF_BOUND_UNIT : thm := BCharacteristicFunctions02.POW_DIFF_BOUND_UNIT

-- CharacteristicFunctions03
def REALLIM_POW_EXP_NEG_PERTURB : thm := BCharacteristicFunctions03.REALLIM_POW_EXP_NEG_PERTURB
def SIMPLE_CHAR_FN_RE_POW_CONV_EXP : thm := BCharacteristicFunctions03.SIMPLE_CHAR_FN_RE_POW_CONV_EXP
def REAL_MUL_SUB_REARRANGE : thm := BCharacteristicFunctions03.REAL_MUL_SUB_REARRANGE
def SIMPLE_CHAR_FN_SUM_IID_TRIANGLE : thm := BCharacteristicFunctions03.SIMPLE_CHAR_FN_SUM_IID_TRIANGLE
def SIMPLE_CHAR_FN_SUM_IID_RE_BOUND : thm := BCharacteristicFunctions03.SIMPLE_CHAR_FN_SUM_IID_RE_BOUND
def SIN_APPROX_BOUND : thm := BCharacteristicFunctions03.SIN_APPROX_BOUND
def SIMPLE_CHAR_FN_IM_MEAN_ZERO_BOUND : thm := BCharacteristicFunctions03.SIMPLE_CHAR_FN_IM_MEAN_ZERO_BOUND
def REALLIM_INV_SQRT_SUC : thm := BCharacteristicFunctions03.REALLIM_INV_SQRT_SUC
def SIMPLE_CLT_IM_ERROR_VANISHES : thm := BCharacteristicFunctions03.SIMPLE_CLT_IM_ERROR_VANISHES
def SIMPLE_CLT_CHAR_FN_CONVERGENCE : thm := BCharacteristicFunctions03.SIMPLE_CLT_CHAR_FN_CONVERGENCE
def REAL_MUL_SUB_DECOMP : thm := BCharacteristicFunctions03.REAL_MUL_SUB_DECOMP
def REAL_POW_DIFF_BOUND : thm := BCharacteristicFunctions03.REAL_POW_DIFF_BOUND
def REALLIM_NULL_SQABS : thm := BCharacteristicFunctions03.REALLIM_NULL_SQABS
def REAL_SQ_DIFF_FACTOR : thm := BCharacteristicFunctions03.REAL_SQ_DIFF_FACTOR
def REAL_DIFF_SQ_BOUND : thm := BCharacteristicFunctions03.REAL_DIFF_SQ_BOUND
def REAL_SQ_LE_ABS : thm := BCharacteristicFunctions03.REAL_SQ_LE_ABS
def REAL_POW_POW_SWAP : thm := BCharacteristicFunctions03.REAL_POW_POW_SWAP
def S_SQ_DECOMP_BOUND : thm := BCharacteristicFunctions03.S_SQ_DECOMP_BOUND
def SIMPLE_CHAR_FN_SUM_IID_IM_SQ_BOUND : thm := BCharacteristicFunctions03.SIMPLE_CHAR_FN_SUM_IID_IM_SQ_BOUND
def SIMPLE_CLT_CHAR_FN_IM_CONVERGENCE : thm := BCharacteristicFunctions03.SIMPLE_CLT_CHAR_FN_IM_CONVERGENCE
def CLT_CHAR_FN_CONVERGENCE_FULL : thm := BCharacteristicFunctions03.CLT_CHAR_FN_CONVERGENCE_FULL

-- CharacteristicFunctions04
def CLT_STANDARDIZED : thm := BCharacteristicFunctions04.CLT_STANDARDIZED
def SIMPLE_VARIANCE_MEAN_ZERO : thm := BCharacteristicFunctions04.SIMPLE_VARIANCE_MEAN_ZERO
def CLT_VARIANCE_FORM : thm := BCharacteristicFunctions04.CLT_VARIANCE_FORM
def simple_mgf : thm := BCharacteristicFunctions04.simple_mgf
def SIMPLE_RV_EXP : thm := BCharacteristicFunctions04.SIMPLE_RV_EXP
def SIMPLE_MGF_NONNEG : thm := BCharacteristicFunctions04.SIMPLE_MGF_NONNEG
def CHERNOFF_BOUND : thm := BCharacteristicFunctions04.CHERNOFF_BOUND
def CONVEX_BOUND_EXP : thm := BCharacteristicFunctions04.CONVEX_BOUND_EXP
def FOUR_AB_LE_APB_SQ : thm := BCharacteristicFunctions04.FOUR_AB_LE_APB_SQ
def AM_GM_FRAC_BOUND : thm := BCharacteristicFunctions04.AM_GM_FRAC_BOUND
def HOEFFDING_DENOM_POS : thm := BCharacteristicFunctions04.HOEFFDING_DENOM_POS
def HOEFFDING_SECOND_DERIV_BOUND : thm := BCharacteristicFunctions04.HOEFFDING_SECOND_DERIV_BOUND
def HOEFFDING_L_HAS_DERIV : thm := BCharacteristicFunctions04.HOEFFDING_L_HAS_DERIV
def HOEFFDING_LPRIME_HAS_DERIV : thm := BCharacteristicFunctions04.HOEFFDING_LPRIME_HAS_DERIV
def HOEFFDING_L_AT_ZERO : thm := BCharacteristicFunctions04.HOEFFDING_L_AT_ZERO
def HOEFFDING_LPRIME_AT_ZERO : thm := BCharacteristicFunctions04.HOEFFDING_LPRIME_AT_ZERO
def HOEFFDING_SECOND_DERIV_ABS_BOUND : thm := BCharacteristicFunctions04.HOEFFDING_SECOND_DERIV_ABS_BOUND
def HOEFFDING_L_TAYLOR_BOUND : thm := BCharacteristicFunctions04.HOEFFDING_L_TAYLOR_BOUND
def HOEFFDING_EXP_L_EQ : thm := BCharacteristicFunctions04.HOEFFDING_EXP_L_EQ
def HOEFFDING_ANALYTIC_LEMMA : thm := BCharacteristicFunctions04.HOEFFDING_ANALYTIC_LEMMA
def SIMPLE_MGF_CONVEX_BOUND : thm := BCharacteristicFunctions04.SIMPLE_MGF_CONVEX_BOUND
def HOEFFDING_LEMMA : thm := BCharacteristicFunctions04.HOEFFDING_LEMMA
def HOEFFDING_SINGLE : thm := BCharacteristicFunctions04.HOEFFDING_SINGLE
def SIMPLE_MGF_ADD_INDEP : thm := BCharacteristicFunctions04.SIMPLE_MGF_ADD_INDEP
def HOEFFDING_MGF_SUM_BOUND : thm := BCharacteristicFunctions04.HOEFFDING_MGF_SUM_BOUND
def HOEFFDING_SUM : thm := BCharacteristicFunctions04.HOEFFDING_SUM

-- CharacteristicFunctions05
def INDEP_RV_ADD_CONST : thm := BCharacteristicFunctions05.INDEP_RV_ADD_CONST
def HOEFFDING_SUM_GENERAL : thm := BCharacteristicFunctions05.HOEFFDING_SUM_GENERAL
def SIMPLE_MARTINGALE_DIFF_INDICATOR_ZERO : thm := BCharacteristicFunctions05.SIMPLE_MARTINGALE_DIFF_INDICATOR_ZERO
def MEASURABLE_WRT_COMPOSE : thm := BCharacteristicFunctions05.MEASURABLE_WRT_COMPOSE
def SIMPLE_MARTINGALE_DIFF_CONVEX_INDICATOR : thm := BCharacteristicFunctions05.SIMPLE_MARTINGALE_DIFF_CONVEX_INDICATOR
def SIMPLE_MARTINGALE_DIFF_EXP_INDICATOR_BOUND : thm := BCharacteristicFunctions05.SIMPLE_MARTINGALE_DIFF_EXP_INDICATOR_BOUND
def SIMPLE_MARTINGALE_DIFF_EXP_ADAPTED_BOUND : thm := BCharacteristicFunctions05.SIMPLE_MARTINGALE_DIFF_EXP_ADAPTED_BOUND
def AZUMA_MGF_BOUND : thm := BCharacteristicFunctions05.AZUMA_MGF_BOUND

-- CharacteristicFunctions06
def SIMPLE_AZUMA_HOEFFDING : thm := BCharacteristicFunctions06.SIMPLE_AZUMA_HOEFFDING
def MEASURABLE_WRT_FINITE_SIMPLE_RV : thm := BCharacteristicFunctions06.MEASURABLE_WRT_FINITE_SIMPLE_RV
def MARTINGALE_IMP_MARTINGALE : thm := BCharacteristicFunctions06.MARTINGALE_IMP_MARTINGALE
def AZUMA_HOEFFDING : thm := BCharacteristicFunctions06.AZUMA_HOEFFDING
def SIMPLE_EXPECTATION_INDICATOR_MEASURABLE : thm := BCharacteristicFunctions06.SIMPLE_EXPECTATION_INDICATOR_MEASURABLE
def SIMPLE_SUBMARTINGALE_COND_EXP_GE : thm := BCharacteristicFunctions06.SIMPLE_SUBMARTINGALE_COND_EXP_GE
def SIMPLE_RV_SUM_NUMSEG_1 : thm := BCharacteristicFunctions06.SIMPLE_RV_SUM_NUMSEG_1
def MEASURABLE_WRT_SUM_FILTRATION_1 : thm := BCharacteristicFunctions06.MEASURABLE_WRT_SUM_FILTRATION_1
def COND_EXP_INDICATOR_DIFF_ZERO : thm := BCharacteristicFunctions06.COND_EXP_INDICATOR_DIFF_ZERO
def SIMPLE_DOOB_DECOMPOSITION : thm := BCharacteristicFunctions06.SIMPLE_DOOB_DECOMPOSITION
def doob_compensator : thm := BCharacteristicFunctions06.doob_compensator
def SUBMARTINGALE_IMP_SUBMARTINGALE : thm := BCharacteristicFunctions06.SUBMARTINGALE_IMP_SUBMARTINGALE
def DOOB_COMPENSATOR_SIMPLE_RV : thm := BCharacteristicFunctions06.DOOB_COMPENSATOR_SIMPLE_RV

-- CharacteristicFunctions07
def DOOB_COMPENSATOR_MEASURABLE : thm := BCharacteristicFunctions07.DOOB_COMPENSATOR_MEASURABLE
def DOOB_COMPENSATOR_PREDICTABLE : thm := BCharacteristicFunctions07.DOOB_COMPENSATOR_PREDICTABLE
def DOOB_COMPENSATOR_INCREASING : thm := BCharacteristicFunctions07.DOOB_COMPENSATOR_INCREASING
def DOOB_COMPENSATOR_MARTINGALE : thm := BCharacteristicFunctions07.DOOB_COMPENSATOR_MARTINGALE
def DOOB_DECOMPOSITION : thm := BCharacteristicFunctions07.DOOB_DECOMPOSITION
def SE_MEASURABLE_INDICATOR_ATOM : thm := BCharacteristicFunctions07.SE_MEASURABLE_INDICATOR_ATOM
def PREDICTABLE_MARTINGALE_ZERO : thm := BCharacteristicFunctions07.PREDICTABLE_MARTINGALE_ZERO
def SIMPLE_RV_WRT_SUB : thm := BCharacteristicFunctions07.SIMPLE_RV_WRT_SUB
def SIMPLE_MARTINGALE_SUB : thm := BCharacteristicFunctions07.SIMPLE_MARTINGALE_SUB
def PREDICTABLE_SUB : thm := BCharacteristicFunctions07.PREDICTABLE_SUB
def SIMPLE_DOOB_DECOMPOSITION_UNIQUE : thm := BCharacteristicFunctions07.SIMPLE_DOOB_DECOMPOSITION_UNIQUE
def SIMPLE_RV_WRT_NEG : thm := BCharacteristicFunctions07.SIMPLE_RV_WRT_NEG
def PREDICTABLE_NEG : thm := BCharacteristicFunctions07.PREDICTABLE_NEG
def AZUMA_HOEFFDING_TWO_SIDED : thm := BCharacteristicFunctions07.AZUMA_HOEFFDING_TWO_SIDED

-- CharacteristicFunctions08
def DOOB_CONCENTRATION : thm := BCharacteristicFunctions08.DOOB_CONCENTRATION
def DOOB_CONCENTRATION_TWO_SIDED : thm := BCharacteristicFunctions08.DOOB_CONCENTRATION_TWO_SIDED
def rv_sigma : thm := BCharacteristicFunctions08.rv_sigma
def SIGMA_ALGEBRA_RV_SIGMA : thm := BCharacteristicFunctions08.SIGMA_ALGEBRA_RV_SIGMA
def RV_SIGMA_TRIVIAL : thm := BCharacteristicFunctions08.RV_SIGMA_TRIVIAL
def RV_SIGMA_MONO : thm := BCharacteristicFunctions08.RV_SIGMA_MONO
def MEASURABLE_WRT_RV_SIGMA : thm := BCharacteristicFunctions08.MEASURABLE_WRT_RV_SIGMA
def UNIONS_RV_SIGMA : thm := BCharacteristicFunctions08.UNIONS_RV_SIGMA
def rv_sigma_atom : thm := BCharacteristicFunctions08.rv_sigma_atom
def RV_SIGMA_ATOM_EQ : thm := BCharacteristicFunctions08.RV_SIGMA_ATOM_EQ
def RV_SIGMA_ATOM_IN_SIGMA : thm := BCharacteristicFunctions08.RV_SIGMA_ATOM_IN_SIGMA
def RV_SIGMA_UNION_OF_ATOMS : thm := BCharacteristicFunctions08.RV_SIGMA_UNION_OF_ATOMS
def RV_SIGMA_ATOM_IN_EVENTS : thm := BCharacteristicFunctions08.RV_SIGMA_ATOM_IN_EVENTS
def FINITE_RV_SIGMA_ATOMS : thm := BCharacteristicFunctions08.FINITE_RV_SIGMA_ATOMS
def RV_SIGMA_IN_EVENTS : thm := BCharacteristicFunctions08.RV_SIGMA_IN_EVENTS
def SUB_SIGMA_ALGEBRA_RV_SIGMA : thm := BCharacteristicFunctions08.SUB_SIGMA_ALGEBRA_RV_SIGMA
def FINITE_RV_SIGMA : thm := BCharacteristicFunctions08.FINITE_RV_SIGMA
def FILTRATION_RV_SIGMA : thm := BCharacteristicFunctions08.FILTRATION_RV_SIGMA
def COND_EXP_RV_SIGMA_TRIVIAL : thm := BCharacteristicFunctions08.COND_EXP_RV_SIGMA_TRIVIAL
def COND_EXP_SELF : thm := BCharacteristicFunctions08.COND_EXP_SELF
def mutually_indep_rv : thm := BCharacteristicFunctions08.mutually_indep_rv
def bounded_differences : thm := BCharacteristicFunctions08.bounded_differences
def POSITIVE_PROB_RV_SIGMA_ATOM : thm := BCharacteristicFunctions08.POSITIVE_PROB_RV_SIGMA_ATOM
def COND_EXP_RV_SIGMA_N : thm := BCharacteristicFunctions08.COND_EXP_RV_SIGMA_N
def SIGMA_ATOM_RV_SIGMA_0 : thm := BCharacteristicFunctions08.SIGMA_ATOM_RV_SIGMA_0
def BOUND_FROM_PRODUCT : thm := BCharacteristicFunctions08.BOUND_FROM_PRODUCT
def COND_EXP_ITERATED : thm := BCharacteristicFunctions08.COND_EXP_ITERATED
def MUTUALLY_INDEP_RV_MONO : thm := BCharacteristicFunctions08.MUTUALLY_INDEP_RV_MONO
def INTEGRABLE_SUM_FINITE : thm := BCharacteristicFunctions08.INTEGRABLE_SUM_FINITE
def EXPECTATION_SUM_FINITE : thm := BCharacteristicFunctions08.EXPECTATION_SUM_FINITE
def WITNESS_EXISTS_RV : thm := BCharacteristicFunctions08.WITNESS_EXISTS_RV

-- CharacteristicFunctions09
def FIBER_BOUNDED_DIFF : thm := BCharacteristicFunctions09.FIBER_BOUNDED_DIFF
def COND_EXP_SUM_REPR : thm := BCharacteristicFunctions09.COND_EXP_SUM_REPR
def COND_EXP_PRESERVES_BD : thm := BCharacteristicFunctions09.COND_EXP_PRESERVES_BD
def COND_EXP_BOUNDED_VARIATION : thm := BCharacteristicFunctions09.COND_EXP_BOUNDED_VARIATION

-- CharacteristicFunctions10
def BOUNDED_DIFFERENCES_DOOB_INCREMENT : thm := BCharacteristicFunctions10.BOUNDED_DIFFERENCES_DOOB_INCREMENT
def MCDIARMID_INEQUALITY : thm := BCharacteristicFunctions10.MCDIARMID_INEQUALITY
def MCDIARMID_INEQUALITY_TWO_SIDED : thm := BCharacteristicFunctions10.MCDIARMID_INEQUALITY_TWO_SIDED
def DOOB_DECOMPOSITION_SUPER : thm := BCharacteristicFunctions10.DOOB_DECOMPOSITION_SUPER
def HAS_REAL_INTEGRAL_STRETCH_UNIV : thm := BCharacteristicFunctions10.HAS_REAL_INTEGRAL_STRETCH_UNIV
def FTC_SQUARE_DERIV : thm := BCharacteristicFunctions10.FTC_SQUARE_DERIV
def FTC_SQUARE : thm := BCharacteristicFunctions10.FTC_SQUARE
def ARCTAN_INTEGRAL : thm := BCharacteristicFunctions10.ARCTAN_INTEGRAL
def EXP_QUAD_ANTIDERIV : thm := BCharacteristicFunctions10.EXP_QUAD_ANTIDERIV
def EXP_NEG_X2_INTEGRABLE : thm := BCharacteristicFunctions10.EXP_NEG_X2_INTEGRABLE
def EXP_NEG_X2_CONTINUOUS : thm := BCharacteristicFunctions10.EXP_NEG_X2_CONTINUOUS
def REALLIM_EXP_NEG : thm := BCharacteristicFunctions10.REALLIM_EXP_NEG
def REALLIM_EXP_NEG_SQ : thm := BCharacteristicFunctions10.REALLIM_EXP_NEG_SQ

-- CharacteristicFunctions11
def INTEGRAND_BOUND : thm := BCharacteristicFunctions11.INTEGRAND_BOUND
def H_LIMIT_ZERO : thm := BCharacteristicFunctions11.H_LIMIT_ZERO
def GAUSS_SUBSTITUTION : thm := BCharacteristicFunctions11.GAUSS_SUBSTITUTION
def INNER_X_INTEGRAL : thm := BCharacteristicFunctions11.INNER_X_INTEGRAL
def LIFT_ZERO : thm := BCharacteristicFunctions11.LIFT_ZERO
def REAL_INTEGRAL_REFL : thm := BCharacteristicFunctions11.REAL_INTEGRAL_REFL
def EXP_NEG_ADD : thm := BCharacteristicFunctions11.EXP_NEG_ADD
def IMAGE_LIFT_REAL_INTERVAL : thm := BCharacteristicFunctions11.IMAGE_LIFT_REAL_INTERVAL
def LIFT_DROP_FSTCART : thm := BCharacteristicFunctions11.LIFT_DROP_FSTCART
def LIFT_DROP_SNDCART : thm := BCharacteristicFunctions11.LIFT_DROP_SNDCART
def LIFT_EXP_DROP_CONTINUOUS : thm := BCharacteristicFunctions11.LIFT_EXP_DROP_CONTINUOUS
def EXP_NEG_SQ_REAL_CONTINUOUS : thm := BCharacteristicFunctions11.EXP_NEG_SQ_REAL_CONTINUOUS
def INNER_INTEGRAND_INTEGRABLE : thm := BCharacteristicFunctions11.INNER_INTEGRAND_INTEGRABLE
def OUTER_INTEGRAND_INTEGRABLE : thm := BCharacteristicFunctions11.OUTER_INTEGRAND_INTEGRABLE
def GAUSS_INTEGRAL_DERIV : thm := BCharacteristicFunctions11.GAUSS_INTEGRAL_DERIV
def GAUSS_SQ_FTC : thm := BCharacteristicFunctions11.GAUSS_SQ_FTC
def GAUSS_INNER_REWRITE : thm := BCharacteristicFunctions11.GAUSS_INNER_REWRITE
def INNER_VEC_CONV : thm := BCharacteristicFunctions11.INNER_VEC_CONV
def OUTER_VEC_CONV : thm := BCharacteristicFunctions11.OUTER_VEC_CONV
def GAUSS_2D_CONTINUOUS : thm := BCharacteristicFunctions11.GAUSS_2D_CONTINUOUS
def INTEGRAND_SUM_EQ_INV : thm := BCharacteristicFunctions11.INTEGRAND_SUM_EQ_INV
def H_INTEGRAND_INTEGRABLE : thm := BCharacteristicFunctions11.H_INTEGRAND_INTEGRABLE
def J_OUTER_INTEGRAND_INTEGRABLE : thm := BCharacteristicFunctions11.J_OUTER_INTEGRAND_INTEGRABLE
def J_EQUALS_OUTER : thm := BCharacteristicFunctions11.J_EQUALS_OUTER
def H_PLUS_J : thm := BCharacteristicFunctions11.H_PLUS_J
def IB_NONNEG : thm := BCharacteristicFunctions11.IB_NONNEG
def IB_SQ_EQ : thm := BCharacteristicFunctions11.IB_SQ_EQ
def HB_NONNEG : thm := BCharacteristicFunctions11.HB_NONNEG
def SQRT_PI_HALF_SQ : thm := BCharacteristicFunctions11.SQRT_PI_HALF_SQ

-- CharacteristicFunctions12
def HALF_GAUSSIAN_CONVERGES : thm := BCharacteristicFunctions12.HALF_GAUSSIAN_CONVERGES
def GAUSSIAN_INTEGRAL : thm := BCharacteristicFunctions12.GAUSSIAN_INTEGRAL
def GAUSSIAN_INTEGRAL_SCALED : thm := BCharacteristicFunctions12.GAUSSIAN_INTEGRAL_SCALED
def GAUSSIAN_COS_INTEGRABLE : thm := BCharacteristicFunctions12.GAUSSIAN_COS_INTEGRABLE
def REAL_EXP_DECAY_BOUND : thm := BCharacteristicFunctions12.REAL_EXP_DECAY_BOUND
def GAUSSIAN_T2_POINTWISE_BOUND : thm := BCharacteristicFunctions12.GAUSSIAN_T2_POINTWISE_BOUND
def GAUSSIAN_T2_INTEGRABLE : thm := BCharacteristicFunctions12.GAUSSIAN_T2_INTEGRABLE
def ABS_LE_1_PLUS_POW2 : thm := BCharacteristicFunctions12.ABS_LE_1_PLUS_POW2
def GAUSSIAN_T_SIN_INTEGRABLE : thm := BCharacteristicFunctions12.GAUSSIAN_T_SIN_INTEGRABLE
def COS_TAYLOR2_BOUND : thm := BCharacteristicFunctions12.COS_TAYLOR2_BOUND
def SIN_TAYLOR2_BOUND : thm := BCharacteristicFunctions12.SIN_TAYLOR2_BOUND
def GAUSSIAN_ANTIDERIV_BOUND : thm := BCharacteristicFunctions12.GAUSSIAN_ANTIDERIV_BOUND
def GAUSSIAN_FT_ANTIDERIV_DERIV : thm := BCharacteristicFunctions12.GAUSSIAN_FT_ANTIDERIV_DERIV
def REAL_EXP_NEG_LT_INV : thm := BCharacteristicFunctions12.REAL_EXP_NEG_LT_INV
def GAUSSIAN_EXP_DECAY : thm := BCharacteristicFunctions12.GAUSSIAN_EXP_DECAY
def GAUSSIAN_FT_IBP : thm := BCharacteristicFunctions12.GAUSSIAN_FT_IBP

-- CharacteristicFunctions13
def GAUSSIAN_COS_INTEGRAL_HAS_DERIV : thm := BCharacteristicFunctions13.GAUSSIAN_COS_INTEGRAL_HAS_DERIV
def REAL_EQ_RDIV_CANCEL : thm := BCharacteristicFunctions13.REAL_EQ_RDIV_CANCEL
def HAS_REAL_DERIVATIVE_ZERO_CONSTANT : thm := BCharacteristicFunctions13.HAS_REAL_DERIVATIVE_ZERO_CONSTANT
def GAUSSIAN_FT : thm := BCharacteristicFunctions13.GAUSSIAN_FT
def GAUSSIAN_FT_SIN : thm := BCharacteristicFunctions13.GAUSSIAN_FT_SIN
def GAUSSIAN_FT_HALFLINE : thm := BCharacteristicFunctions13.GAUSSIAN_FT_HALFLINE
def std_normal_density : thm := BCharacteristicFunctions13.std_normal_density
def std_normal_cdf : thm := BCharacteristicFunctions13.std_normal_cdf
def STD_NORMAL_DENSITY_POS : thm := BCharacteristicFunctions13.STD_NORMAL_DENSITY_POS
def STD_NORMAL_DENSITY_NONNEG : thm := BCharacteristicFunctions13.STD_NORMAL_DENSITY_NONNEG
def STD_NORMAL_DENSITY_INTEGRAL : thm := BCharacteristicFunctions13.STD_NORMAL_DENSITY_INTEGRAL
def STD_NORMAL_DENSITY_INTEGRABLE : thm := BCharacteristicFunctions13.STD_NORMAL_DENSITY_INTEGRABLE
def STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE : thm := BCharacteristicFunctions13.STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE
def STD_NORMAL_CDF_MONO : thm := BCharacteristicFunctions13.STD_NORMAL_CDF_MONO
def STD_NORMAL_CDF_BOUNDS : thm := BCharacteristicFunctions13.STD_NORMAL_CDF_BOUNDS
def STD_NORMAL_DENSITY_BOUND : thm := BCharacteristicFunctions13.STD_NORMAL_DENSITY_BOUND
def STD_NORMAL_CDF_INTERVAL : thm := BCharacteristicFunctions13.STD_NORMAL_CDF_INTERVAL
def STD_NORMAL_CDF_CONTINUOUS : thm := BCharacteristicFunctions13.STD_NORMAL_CDF_CONTINUOUS
def STD_NORMAL_DENSITY_SYM : thm := BCharacteristicFunctions13.STD_NORMAL_DENSITY_SYM
def STD_NORMAL_DENSITY_INTEGRABLE_UPPER_HALFLINE : thm := BCharacteristicFunctions13.STD_NORMAL_DENSITY_INTEGRABLE_UPPER_HALFLINE
def STD_NORMAL_CDF_ZERO : thm := BCharacteristicFunctions13.STD_NORMAL_CDF_ZERO
def SQRT_2PI_INV : thm := BCharacteristicFunctions13.SQRT_2PI_INV
def SQRT_2PI_CANCEL : thm := BCharacteristicFunctions13.SQRT_2PI_CANCEL
def STD_NORMAL_CHAR_FN_RE : thm := BCharacteristicFunctions13.STD_NORMAL_CHAR_FN_RE
def STD_NORMAL_CHAR_FN_IM : thm := BCharacteristicFunctions13.STD_NORMAL_CHAR_FN_IM

-- CharacteristicFunctions14
def ABS_LE_EXP_QUARTER : thm := BCharacteristicFunctions14.ABS_LE_EXP_QUARTER
def ABS_X_GAUSSIAN_BOUND : thm := BCharacteristicFunctions14.ABS_X_GAUSSIAN_BOUND
def GAUSSIAN_QUARTER_INTEGRABLE : thm := BCharacteristicFunctions14.GAUSSIAN_QUARTER_INTEGRABLE
def X_GAUSSIAN_INTEGRABLE : thm := BCharacteristicFunctions14.X_GAUSSIAN_INTEGRABLE
def IMAGE_NEG_UNIV_REAL : thm := BCharacteristicFunctions14.IMAGE_NEG_UNIV_REAL
def STD_NORMAL_MEAN_ZERO : thm := BCharacteristicFunctions14.STD_NORMAL_MEAN_ZERO
def STD_NORMAL_MEAN_ZERO_INTEGRAL : thm := BCharacteristicFunctions14.STD_NORMAL_MEAN_ZERO_INTEGRAL
def DERIV_NEG_X_GAUSSIAN : thm := BCharacteristicFunctions14.DERIV_NEG_X_GAUSSIAN
def X2_MINUS_1_GAUSSIAN_HAS_INTEGRAL_0 : thm := BCharacteristicFunctions14.X2_MINUS_1_GAUSSIAN_HAS_INTEGRAL_0
def X2_GAUSSIAN_HAS_INTEGRAL : thm := BCharacteristicFunctions14.X2_GAUSSIAN_HAS_INTEGRAL
def STD_NORMAL_SECOND_MOMENT : thm := BCharacteristicFunctions14.STD_NORMAL_SECOND_MOMENT
def STD_NORMAL_SECOND_MOMENT_INTEGRAL : thm := BCharacteristicFunctions14.STD_NORMAL_SECOND_MOMENT_INTEGRAL
def ABS_GE_IFF_POW2_GE : thm := BCharacteristicFunctions14.ABS_GE_IFF_POW2_GE
def MARKOV_SECOND_MOMENT : thm := BCharacteristicFunctions14.MARKOV_SECOND_MOMENT
def SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS : thm := BCharacteristicFunctions14.SIMPLE_TIGHTNESS_FROM_SECOND_MOMENTS
def CONVERGENCE_SET_IN_EVENTS : thm := BCharacteristicFunctions14.CONVERGENCE_SET_IN_EVENTS
def CONVERGES_AS_FROM_RATE : thm := BCharacteristicFunctions14.CONVERGES_AS_FROM_RATE
def CONVERGES_IN_PROB_AE_SUBSEQUENCE : thm := BCharacteristicFunctions14.CONVERGES_IN_PROB_AE_SUBSEQUENCE
def INTERS_TAIL_UNIONS_SUBSET_COMPL : thm := BCharacteristicFunctions14.INTERS_TAIL_UNIONS_SUBSET_COMPL
def BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ : thm := BCharacteristicFunctions14.BOUNDED_REAL_SEQ_HAS_CONVERGENT_SUBSEQ
def INFINITE_EXTRACT_SUBSEQ : thm := BCharacteristicFunctions14.INFINITE_EXTRACT_SUBSEQ
def REALLIM_SUBSEQ_SAME_LIMIT : thm := BCharacteristicFunctions14.REALLIM_SUBSEQ_SAME_LIMIT
def CONTINUOUS_LIMIT_SANDWICH : thm := BCharacteristicFunctions14.CONTINUOUS_LIMIT_SANDWICH
def STRICTLY_INCREASING_GE : thm := BCharacteristicFunctions14.STRICTLY_INCREASING_GE
def REALLIM_SUBSEQUENCE : thm := BCharacteristicFunctions14.REALLIM_SUBSEQUENCE
def CONVERGES_IN_PROB_SUBSEQUENCE : thm := BCharacteristicFunctions14.CONVERGES_IN_PROB_SUBSEQUENCE
def CONVERGES_IN_PROB_SUBSEQUENCE_PRINCIPLE : thm := BCharacteristicFunctions14.CONVERGES_IN_PROB_SUBSEQUENCE_PRINCIPLE
def SIMPLE_CDF_AS_EXPECTATION : thm := BCharacteristicFunctions14.SIMPLE_CDF_AS_EXPECTATION

-- CharacteristicFunctions15
def SIMPLE_EXPECTATION_LE_CDF : thm := BCharacteristicFunctions15.SIMPLE_EXPECTATION_LE_CDF
def SIMPLE_CDF_LE_EXPECTATION : thm := BCharacteristicFunctions15.SIMPLE_CDF_LE_EXPECTATION
def STD_NORMAL_DENSITY_CONTINUOUS : thm := BCharacteristicFunctions15.STD_NORMAL_DENSITY_CONTINUOUS
def BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE : thm := BCharacteristicFunctions15.BOUNDED_CONT_TIMES_DENSITY_INTEGRABLE
def STD_NORMAL_DENSITY_EVEN : thm := BCharacteristicFunctions15.STD_NORMAL_DENSITY_EVEN
def IMAGE_NEG_UNIV : thm := BCharacteristicFunctions15.IMAGE_NEG_UNIV
def SIN_DENSITY_INTEGRABLE : thm := BCharacteristicFunctions15.SIN_DENSITY_INTEGRABLE
def SIN_PERIODIC_N : thm := BCharacteristicFunctions15.SIN_PERIODIC_N
def COS_PERIODIC_N : thm := BCharacteristicFunctions15.COS_PERIODIC_N
def PERIODIC_REAL_BOUND : thm := BCharacteristicFunctions15.PERIODIC_REAL_BOUND
def SCALED_APPROX_BOUND : thm := BCharacteristicFunctions15.SCALED_APPROX_BOUND
def BOUNDED_CONTINUOUS_TRIG_APPROX : thm := BCharacteristicFunctions15.BOUNDED_CONTINUOUS_TRIG_APPROX
def SIMPLE_EXPECTATION_TRIG_TERM : thm := BCharacteristicFunctions15.SIMPLE_EXPECTATION_TRIG_TERM
def SIMPLE_TRIG_POLY_WEAK_CONVERGENCE : thm := BCharacteristicFunctions15.SIMPLE_TRIG_POLY_WEAK_CONVERGENCE
def HAS_INTEGRAL_TRIG_TERM : thm := BCharacteristicFunctions15.HAS_INTEGRAL_TRIG_TERM
def GAUSSIAN_INTEGRAL_TRIG_POLY : thm := BCharacteristicFunctions15.GAUSSIAN_INTEGRAL_TRIG_POLY

-- CharacteristicFunctions16
def SIMPLE_STEP_C_BOUND : thm := BCharacteristicFunctions16.SIMPLE_STEP_C_BOUND
def STEP_D_BOUND : thm := BCharacteristicFunctions16.STEP_D_BOUND
def SIMPLE_WEAK_CONVERGENCE_FROM_CHAR_FN : thm := BCharacteristicFunctions16.SIMPLE_WEAK_CONVERGENCE_FROM_CHAR_FN
def INTEGRAL_BOUNDED_LE_CDF : thm := BCharacteristicFunctions16.INTEGRAL_BOUNDED_LE_CDF
def CDF_LE_INTEGRAL_BOUNDED : thm := BCharacteristicFunctions16.CDF_LE_INTEGRAL_BOUNDED

-- CharacteristicFunctions17
def SIMPLE_CHAR_FN_DETERMINES_NORMAL_CDF_LIMIT : thm := BCharacteristicFunctions17.SIMPLE_CHAR_FN_DETERMINES_NORMAL_CDF_LIMIT
def SIMPLE_LEVY_CONTINUITY_CLT : thm := BCharacteristicFunctions17.SIMPLE_LEVY_CONTINUITY_CLT
def SIMPLE_CHAR_FN_RE_DIV : thm := BCharacteristicFunctions17.SIMPLE_CHAR_FN_RE_DIV
def SIMPLE_CHAR_FN_IM_DIV : thm := BCharacteristicFunctions17.SIMPLE_CHAR_FN_IM_DIV
def SIMPLE_RV_DIV : thm := BCharacteristicFunctions17.SIMPLE_RV_DIV
def SIMPLE_RV_SUM_DIV : thm := BCharacteristicFunctions17.SIMPLE_RV_SUM_DIV
def CLT_CONVERGENCE_IN_DISTRIBUTION : thm := BCharacteristicFunctions17.CLT_CONVERGENCE_IN_DISTRIBUTION
def CDF_SIMPLE_AGREE : thm := BCharacteristicFunctions17.CDF_SIMPLE_AGREE
def CHAR_FN_RE_SIMPLE : thm := BCharacteristicFunctions17.CHAR_FN_RE_SIMPLE
def CHAR_FN_IM_SIMPLE : thm := BCharacteristicFunctions17.CHAR_FN_IM_SIMPLE
def GENERAL_CLT : thm := BCharacteristicFunctions17.GENERAL_CLT
def SIMPLE_RV_CDF_DECOMPOSE : thm := BCharacteristicFunctions17.SIMPLE_RV_CDF_DECOMPOSE
def SIMPLE_RV_CDF_AS_SUM : thm := BCharacteristicFunctions17.SIMPLE_RV_CDF_AS_SUM
def SIMPLE_RV_JOINT_CDF_AS_DOUBLE_SUM : thm := BCharacteristicFunctions17.SIMPLE_RV_JOINT_CDF_AS_DOUBLE_SUM
def MUTUALLY_INDEP_RV_IMP_INDEP_RV : thm := BCharacteristicFunctions17.MUTUALLY_INDEP_RV_IMP_INDEP_RV

-- CharacteristicFunctions18
def RV_SIGMA_ATOM_INDEP_POINT_MASS : thm := BCharacteristicFunctions18.RV_SIGMA_ATOM_INDEP_POINT_MASS
def RV_SIGMA_ATOM_INDEP_CDF : thm := BCharacteristicFunctions18.RV_SIGMA_ATOM_INDEP_CDF
def MUTUALLY_INDEP_RV_SUM_INDEP_RV : thm := BCharacteristicFunctions18.MUTUALLY_INDEP_RV_SUM_INDEP_RV
def GENERAL_CLT_MUTUAL : thm := BCharacteristicFunctions18.GENERAL_CLT_MUTUAL
def RV_SIGMA_ATOM_INDEP_POINT_MASS_GEN : thm := BCharacteristicFunctions18.RV_SIGMA_ATOM_INDEP_POINT_MASS_GEN
def INDEP_RV_SIGMA_EVENT_POINT_MASS : thm := BCharacteristicFunctions18.INDEP_RV_SIGMA_EVENT_POINT_MASS

-- CharacteristicFunctions19
def INDEP_RV_SIGMA_EVENT_CDF : thm := BCharacteristicFunctions19.INDEP_RV_SIGMA_EVENT_CDF
def INDEP_RV_RV_SIGMA_SIMPLE : thm := BCharacteristicFunctions19.INDEP_RV_RV_SIGMA_SIMPLE
def KOLMOGOROV_CROSS_TERM_VANISH : thm := BCharacteristicFunctions19.KOLMOGOROV_CROSS_TERM_VANISH
def KOLMOGOROV_MAXIMAL_INEQ_INDEP : thm := BCharacteristicFunctions19.KOLMOGOROV_MAXIMAL_INEQ_INDEP
def STRICTLY_INCREASING_COMPOSE : thm := BCharacteristicFunctions19.STRICTLY_INCREASING_COMPOSE
def DIAGONAL_BOUNDED_CONVERGENCE : thm := BCharacteristicFunctions19.DIAGONAL_BOUNDED_CONVERGENCE
def dist_fn_seq : thm := BCharacteristicFunctions19.dist_fn_seq
def HELLY_RATIONAL_CONVERGENCE : thm := BCharacteristicFunctions19.HELLY_RATIONAL_CONVERGENCE
def helly_limit : thm := BCharacteristicFunctions19.helly_limit

-- CharacteristicFunctions20
def HELLY_LIMIT_SET_PROPS : thm := BCharacteristicFunctions20.HELLY_LIMIT_SET_PROPS
def HELLY_LIMIT_BOUNDS : thm := BCharacteristicFunctions20.HELLY_LIMIT_BOUNDS
def HELLY_LIMIT_MONO : thm := BCharacteristicFunctions20.HELLY_LIMIT_MONO
def HELLY_LIMIT_APPROACH : thm := BCharacteristicFunctions20.HELLY_LIMIT_APPROACH
def HELLY_LIMIT_LE_RATIONAL : thm := BCharacteristicFunctions20.HELLY_LIMIT_LE_RATIONAL
def HELLY_SELECTION_THEOREM : thm := BCharacteristicFunctions20.HELLY_SELECTION_THEOREM
def tight_sequence : thm := BCharacteristicFunctions20.tight_sequence
def TIGHT_HELLY_LIMIT_PROPER : thm := BCharacteristicFunctions20.TIGHT_HELLY_LIMIT_PROPER
def CDF_BOUNDS_FROM_TIGHTNESS : thm := BCharacteristicFunctions20.CDF_BOUNDS_FROM_TIGHTNESS
def ABS_GE_IN_EVENTS : thm := BCharacteristicFunctions20.ABS_GE_IN_EVENTS
def PROHOROV_FORWARD_SIMPLE : thm := BCharacteristicFunctions20.PROHOROV_FORWARD_SIMPLE
def SUM_TELESCOPE_ALT : thm := BCharacteristicFunctions20.SUM_TELESCOPE_ALT
def MONOTONE_SMALL_OSC_SUBINTERVAL : thm := BCharacteristicFunctions20.MONOTONE_SMALL_OSC_SUBINTERVAL

-- CharacteristicFunctions21
def MONOTONE_CONTINUITY_DENSE : thm := BCharacteristicFunctions21.MONOTONE_CONTINUITY_DENSE
def converges_in_distribution : thm := BCharacteristicFunctions21.converges_in_distribution
def SINC_CONTINUOUS : thm := BCharacteristicFunctions21.SINC_CONTINUOUS
def SINC_BOUND : thm := BCharacteristicFunctions21.SINC_BOUND
def SINC_INTEGRABLE : thm := BCharacteristicFunctions21.SINC_INTEGRABLE
def INTEGRAL_INV_1_T : thm := BCharacteristicFunctions21.INTEGRAL_INV_1_T
def SINC_ABS_INTEGRAL_BOUND_LOG : thm := BCharacteristicFunctions21.SINC_ABS_INTEGRAL_BOUND_LOG
def TRIG_POLY_EXPECTATION_DIFF : thm := BCharacteristicFunctions21.TRIG_POLY_EXPECTATION_DIFF
def TRIG_POLY_EXPECTATION_DIFF_BOUND : thm := BCharacteristicFunctions21.TRIG_POLY_EXPECTATION_DIFF_BOUND
def CLAMP_LIPSCHITZ : thm := BCharacteristicFunctions21.CLAMP_LIPSCHITZ
def TRAPEZOIDAL_CONTINUOUS : thm := BCharacteristicFunctions21.TRAPEZOIDAL_CONTINUOUS
def SIMPLE_CDF_UPPER_TRAPEZOIDAL : thm := BCharacteristicFunctions21.SIMPLE_CDF_UPPER_TRAPEZOIDAL
def GAUSSIAN_TRAPEZOIDAL_BOUND : thm := BCharacteristicFunctions21.GAUSSIAN_TRAPEZOIDAL_BOUND
def STD_NORMAL_CDF_LIPSCHITZ : thm := BCharacteristicFunctions21.STD_NORMAL_CDF_LIPSCHITZ
def QUANTITATIVE_CDF_UPPER : thm := BCharacteristicFunctions21.QUANTITATIVE_CDF_UPPER

-- CharacteristicFunctions22
def TRAPEZOIDAL_LOWER_CONTINUOUS : thm := BCharacteristicFunctions22.TRAPEZOIDAL_LOWER_CONTINUOUS
def SIMPLE_CDF_LOWER_TRAPEZOIDAL : thm := BCharacteristicFunctions22.SIMPLE_CDF_LOWER_TRAPEZOIDAL
def GAUSSIAN_TRAPEZOIDAL_LOWER_BOUND : thm := BCharacteristicFunctions22.GAUSSIAN_TRAPEZOIDAL_LOWER_BOUND
def QUANTITATIVE_CDF_LOWER : thm := BCharacteristicFunctions22.QUANTITATIVE_CDF_LOWER
def LAPLACE_SIN : thm := BCharacteristicFunctions22.LAPLACE_SIN
def EXP_INTEGRAL_REP : thm := BCharacteristicFunctions22.EXP_INTEGRAL_REP
def INTEGRAL_INV_ONE_PLUS_SQ : thm := BCharacteristicFunctions22.INTEGRAL_INV_ONE_PLUS_SQ
def SIN_EXP_2D_CONTINUOUS : thm := BCharacteristicFunctions22.SIN_EXP_2D_CONTINUOUS
def SIN_EXP_FUBINI : thm := BCharacteristicFunctions22.SIN_EXP_FUBINI
def LIFT_INTEGRAL_BRIDGE : thm := BCharacteristicFunctions22.LIFT_INTEGRAL_BRIDGE
def INNER_INTEGRAL_U : thm := BCharacteristicFunctions22.INNER_INTEGRAL_U
def INNER_INTEGRAL_T : thm := BCharacteristicFunctions22.INNER_INTEGRAL_T
def SINC_EXP_EQ : thm := BCharacteristicFunctions22.SINC_EXP_EQ
def LHS_INTEGRABLE : thm := BCharacteristicFunctions22.LHS_INTEGRABLE
def RHS_INTEGRABLE : thm := BCharacteristicFunctions22.RHS_INTEGRABLE
def SINC_INTEGRAL_IDENTITY : thm := BCharacteristicFunctions22.SINC_INTEGRAL_IDENTITY
def SINC_INTEGRAL_SPLIT : thm := BCharacteristicFunctions22.SINC_INTEGRAL_SPLIT
def SINC_INV_INTEGRABLE : thm := BCharacteristicFunctions22.SINC_INV_INTEGRABLE
def SINC_EXP_DECAY_INTEGRABLE : thm := BCharacteristicFunctions22.SINC_EXP_DECAY_INTEGRABLE
def SINC_DECOMPOSITION : thm := BCharacteristicFunctions22.SINC_DECOMPOSITION
def EXP_DECAY_INTEGRAL : thm := BCharacteristicFunctions22.EXP_DECAY_INTEGRAL
def SINC_EXP_DECAY_BOUND : thm := BCharacteristicFunctions22.SINC_EXP_DECAY_BOUND
def ATN_PI2_BOUND : thm := BCharacteristicFunctions22.ATN_PI2_BOUND

-- CharacteristicFunctions23
def ERROR_INTEGRAL_BOUND : thm := BCharacteristicFunctions23.ERROR_INTEGRAL_BOUND
def SINC_INTEGRAL_BOUND : thm := BCharacteristicFunctions23.SINC_INTEGRAL_BOUND
def DIRICHLET_INTEGRAL : thm := BCharacteristicFunctions23.DIRICHLET_INTEGRAL
def DIRICHLET_TAIL_BOUND : thm := BCharacteristicFunctions23.DIRICHLET_TAIL_BOUND
def SIN_SQUARED_IBP : thm := BCharacteristicFunctions23.SIN_SQUARED_IBP
def SIN2X_INV_X_SUBSTITUTION : thm := BCharacteristicFunctions23.SIN2X_INV_X_SUBSTITUTION
def SINC_SQUARED_CONTINUOUS : thm := BCharacteristicFunctions23.SINC_SQUARED_CONTINUOUS
def SINC_SQUARED_LE_ONE : thm := BCharacteristicFunctions23.SINC_SQUARED_LE_ONE
def SINC_LE_ONE : thm := BCharacteristicFunctions23.SINC_LE_ONE
def SIN_SQUARED_INV_LE : thm := BCharacteristicFunctions23.SIN_SQUARED_INV_LE
def SINC_MUL_INTEGRABLE : thm := BCharacteristicFunctions23.SINC_MUL_INTEGRABLE
def SINC_SQUARED_INTEGRABLE : thm := BCharacteristicFunctions23.SINC_SQUARED_INTEGRABLE
def SINC_SQUARED_IDENTITY : thm := BCharacteristicFunctions23.SINC_SQUARED_IDENTITY
def SINC_SQUARED_INTEGRAL_BOUND : thm := BCharacteristicFunctions23.SINC_SQUARED_INTEGRAL_BOUND
def SINC_SQUARED_INTEGRAL : thm := BCharacteristicFunctions23.SINC_SQUARED_INTEGRAL
def fejer_kernel_real : thm := BCharacteristicFunctions23.fejer_kernel_real
def FEJER_KERNEL_REAL_POS : thm := BCharacteristicFunctions23.FEJER_KERNEL_REAL_POS
def FEJER_KERNEL_REAL_TAIL_BOUND : thm := BCharacteristicFunctions23.FEJER_KERNEL_REAL_TAIL_BOUND

-- CharacteristicFunctions24
def SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV : thm := BCharacteristicFunctions24.SINC_SQUARED_HAS_REAL_INTEGRAL_UNIV
def SINC_SQUARED_HAS_REAL_INTEGRAL_HALFLINE : thm := BCharacteristicFunctions24.SINC_SQUARED_HAS_REAL_INTEGRAL_HALFLINE
def ONE_MINUS_COS_HAS_REAL_INTEGRAL_UNIV : thm := BCharacteristicFunctions24.ONE_MINUS_COS_HAS_REAL_INTEGRAL_UNIV
def ONE_MINUS_COS_HAS_REAL_INTEGRAL_HALFLINE : thm := BCharacteristicFunctions24.ONE_MINUS_COS_HAS_REAL_INTEGRAL_HALFLINE
def ONE_MINUS_COS_SCALED_HAS_REAL_INTEGRAL_HALFLINE : thm := BCharacteristicFunctions24.ONE_MINUS_COS_SCALED_HAS_REAL_INTEGRAL_HALFLINE
def COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE : thm := BCharacteristicFunctions24.COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE
def COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_GEN : thm := BCharacteristicFunctions24.COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_GEN
def COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL : thm := BCharacteristicFunctions24.COS_DIFF_HAS_REAL_INTEGRAL_HALFLINE_FULL
def TRAPEZOIDAL_ALG_IDENTITY : thm := BCharacteristicFunctions24.TRAPEZOIDAL_ALG_IDENTITY
def TRAPEZOIDAL_FOURIER_IDENTITY : thm := BCharacteristicFunctions24.TRAPEZOIDAL_FOURIER_IDENTITY
def TRIG_COS_DIFF_EXPAND : thm := BCharacteristicFunctions24.TRIG_COS_DIFF_EXPAND
def SUM_TRIG_FACTOR : thm := BCharacteristicFunctions24.SUM_TRIG_FACTOR

-- CharacteristicFunctions25
def SIMPLE_EXPECTATION_TRAPEZOIDAL_FOURIER : thm := BCharacteristicFunctions25.SIMPLE_EXPECTATION_TRAPEZOIDAL_FOURIER
def FEJER_KERNEL_REAL_EQ_SINC_SQUARED : thm := BCharacteristicFunctions25.FEJER_KERNEL_REAL_EQ_SINC_SQUARED
def FEJER_KERNEL_REAL_INTEGRAL : thm := BCharacteristicFunctions25.FEJER_KERNEL_REAL_INTEGRAL
def COS_HAS_REAL_INTEGRAL : thm := BCharacteristicFunctions25.COS_HAS_REAL_INTEGRAL
def T_COS_HAS_REAL_INTEGRAL : thm := BCharacteristicFunctions25.T_COS_HAS_REAL_INTEGRAL
def FEJER_KERNEL_REAL_COSINE : thm := BCharacteristicFunctions25.FEJER_KERNEL_REAL_COSINE
def SIMPLE_CHAR_FN_RE_CONTINUOUS : thm := BCharacteristicFunctions25.SIMPLE_CHAR_FN_RE_CONTINUOUS
def SIMPLE_CHAR_FN_IM_CONTINUOUS : thm := BCharacteristicFunctions25.SIMPLE_CHAR_FN_IM_CONTINUOUS
def SMOOTHING_INTEGRAND_MEASURABLE : thm := BCharacteristicFunctions25.SMOOTHING_INTEGRAND_MEASURABLE
def SMOOTHING_INTEGRAND_INTEGRABLE : thm := BCharacteristicFunctions25.SMOOTHING_INTEGRAND_INTEGRABLE
def COS_LIPSCHITZ : thm := BCharacteristicFunctions25.COS_LIPSCHITZ
def SIN_LIPSCHITZ : thm := BCharacteristicFunctions25.SIN_LIPSCHITZ

/-- `needs "Probability/characteristic_functions.ml"`: already done by importing this module. -/
def ensureCharacteristicFunctions : IO Unit := pure ()

end SessionProbability.CharacteristicFunctions

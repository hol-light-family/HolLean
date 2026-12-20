/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/martingale_convergence.ml                     . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/MartingaleConvergence.lean

  The session half of the martingale_convergence.ml translation: it supplies HolProbability.MartingaleConvergence's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/martingale_convergence.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.MartingaleConvergence
import SessionLibrary.InclusionExclusion
import SessionLibrary.Wo
import SessionLibrary.Card
import SessionLibrary.Binomial
import SessionLibrary.Frag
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
import SessionProbability.Measure
import SessionProbability.RandomVariables
import SessionProbability.Independence
import SessionProbability.Expectation
import SessionProbability.Martingales

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.MartingaleConvergence

/-- The core theorems martingale_convergence.ml uses. -/
def core1 : HolProbability.MartingaleConvergence.CoreThms1 where
  ABSOLUTELY_CONTINUOUS_FROM_INTEGRAL := SessionProbability.Expectation.«ABSOLUTELY_CONTINUOUS_FROM_INTEGRAL»
  ADD1 := Session.ADD1
  ADD_0 := Session.ADD_0
  ADD_CLAUSES := Session.ADD_CLAUSES
  ALMOST_SURELY_CARRIER := SessionProbability.Expectation.«ALMOST_SURELY_CARRIER»
  ALMOST_SURELY_COUNTABLE_INTER := SessionProbability.Expectation.«ALMOST_SURELY_COUNTABLE_INTER»
  ALMOST_SURELY_INTER := SessionProbability.Expectation.«ALMOST_SURELY_INTER»
  ALMOST_SURELY_SUBSET := SessionProbability.Expectation.«ALMOST_SURELY_SUBSET»
  ARITH := Session.ARITH
  ARITH_EQ := Session.ARITH_EQ
  BETA_THM := Session.BETA_THM
  BOUNDED_NN_EXPECTATION_GE_SIMPLE := SessionProbability.Expectation.«BOUNDED_NN_EXPECTATION_GE_SIMPLE»
  COND_CLAUSES := Session.COND_CLAUSES
  COND_ID := Session.COND_ID
  CONTRAPOS_THM := Session.CONTRAPOS_THM
  CONVERGENT_REAL_BOUNDED_MONOTONE := SessionMultiLib.RealAnalysis.«CONVERGENT_REAL_BOUNDED_MONOTONE»
  COUNTABLE_AS_IMAGE := SessionLibrary.Card.«COUNTABLE_AS_IMAGE»
  COUNTABLE_EMPTY := SessionLibrary.Card.«COUNTABLE_EMPTY»
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  COUNTABLE_RATIONAL := SessionMultiLib.Misc.«COUNTABLE_RATIONAL»
  COUNTABLE_SUBSET := SessionLibrary.Card.«COUNTABLE_SUBSET»
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  DISJOINT := Session.DISJOINT
  DOMINATED_CONVERGENCE := SessionProbability.Expectation.«DOMINATED_CONVERGENCE»
  DOMINATED_CONVERGENCE_AE := SessionProbability.Expectation.«DOMINATED_CONVERGENCE_AE»
  DOMINATED_IMP_UI := SessionProbability.Expectation.«DOMINATED_IMP_UI»
  DOOB_MAXIMAL_INEQUALITY := SessionProbability.Martingales.«DOOB_MAXIMAL_INEQUALITY»
  DOOB_OPTIONAL_STOPPING := SessionProbability.Martingales.«DOOB_OPTIONAL_STOPPING»
  ELEMENT_LE_SUP := Session.ELEMENT_LE_SUP
  EMPTY_SUBSET := Session.EMPTY_SUBSET
  EQ_IMP := Session.EQ_IMP
  EQ_SYM_EQ := Session.EQ_SYM_EQ
  EQ_TRANS := Session.EQ_TRANS
  ETA_AX := Session.ETA_AX
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EVENTUALLY_TRUE := SessionMultiLib.Metric.«EVENTUALLY_TRUE»
  EXISTS_IN_IMAGE := Session.EXISTS_IN_IMAGE
  EXPECTATION_ABS_BOUND := SessionProbability.Expectation.«EXPECTATION_ABS_BOUND»
  EXPECTATION_ABS_LE := SessionProbability.Expectation.«EXPECTATION_ABS_LE»
  EXPECTATION_ADD := SessionProbability.Expectation.«EXPECTATION_ADD»
  EXPECTATION_CMUL := SessionProbability.Expectation.«EXPECTATION_CMUL»
  EXPECTATION_CONST := SessionProbability.Expectation.«EXPECTATION_CONST»
  EXPECTATION_EXT := SessionProbability.Expectation.«EXPECTATION_EXT»
  EXPECTATION_INDICATOR := SessionProbability.Expectation.«EXPECTATION_INDICATOR»
  EXPECTATION_MONO := SessionProbability.Expectation.«EXPECTATION_MONO»
  EXPECTATION_NEG_INTEGRABLE := SessionProbability.Expectation.«EXPECTATION_NEG_INTEGRABLE»
  EXPECTATION_POS := SessionProbability.Expectation.«EXPECTATION_POS»
  EXPECTATION_SIMPLE_AGREE := SessionProbability.Expectation.«EXPECTATION_SIMPLE_AGREE»
  EXPECTATION_SUB := SessionProbability.Expectation.«EXPECTATION_SUB»
  EXPECTATION_TAIL_POS := SessionProbability.Expectation.«EXPECTATION_TAIL_POS»
  EXTENSION := Session.EXTENSION
  FATOU_EVENTS_LIMINF := SessionProbability.Expectation.«FATOU_EVENTS_LIMINF»
  FILTRATION_MONO := SessionProbability.Martingales.«FILTRATION_MONO»
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_INTSEG := SessionLibrary.Floor.«FINITE_INTSEG»
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_SUBSET := Session.FINITE_SUBSET
  FLOOR := SessionLibrary.Floor.«FLOOR»
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FROM_INTER_NUMSEG := SessionMultiLib.Misc.«FROM_INTER_NUMSEG»
  FST := Session.FST
  FUN_EQ_THM := Session.FUN_EQ_THM
  GE := Session.GE
  HAS_LIMINF_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«HAS_LIMINF_SEQUENTIALLY»
  HAS_LIMSUP_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«HAS_LIMSUP_SEQUENTIALLY»
  IMAGE_EQ_EMPTY := Session.IMAGE_EQ_EMPTY
  IMP_CONJ := Session.IMP_CONJ
  IMP_IMP := Session.IMP_IMP
  IN := Session.IN
  INDICATOR_FN_DISJOINT_UNION := SessionProbability.Martingales.«INDICATOR_FN_DISJOINT_UNION»
  INDICATOR_FN_INTER := SessionProbability.Martingales.«INDICATOR_FN_INTER»
  INF := Session.INF
  INF_APPROACH := Session.INF_APPROACH
  INF_LE_ELEMENT := Session.INF_LE_ELEMENT
  INTEGRABLE_ABS := SessionProbability.Expectation.«INTEGRABLE_ABS»
  INTEGRABLE_ADD := SessionProbability.Expectation.«INTEGRABLE_ADD»
  INTEGRABLE_BOUNDED := SessionProbability.Expectation.«INTEGRABLE_BOUNDED»
  INTEGRABLE_CMUL := SessionProbability.Expectation.«INTEGRABLE_CMUL»
  INTEGRABLE_CMUL_ALT := SessionProbability.Expectation.«INTEGRABLE_CMUL_ALT»
  INTEGRABLE_CONST := SessionProbability.Expectation.«INTEGRABLE_CONST»
  INTEGRABLE_DOMINATED := SessionProbability.Expectation.«INTEGRABLE_DOMINATED»
  INTEGRABLE_IMP_RANDOM_VARIABLE := SessionProbability.Expectation.«INTEGRABLE_IMP_RANDOM_VARIABLE»
  INTEGRABLE_INDICATOR := SessionProbability.Expectation.«INTEGRABLE_INDICATOR»
  INTEGRABLE_MAX := SessionProbability.Expectation.«INTEGRABLE_MAX»
  INTEGRABLE_MAX_SUB_CONST := SessionProbability.Expectation.«INTEGRABLE_MAX_SUB_CONST»
  INTEGRABLE_MIN := SessionProbability.Expectation.«INTEGRABLE_MIN»
  INTEGRABLE_MUL_INDICATOR_FN := SessionProbability.Expectation.«INTEGRABLE_MUL_INDICATOR_FN»
  INTEGRABLE_NEG := SessionProbability.Expectation.«INTEGRABLE_NEG»
  INTEGRABLE_NEG_PART := SessionProbability.Expectation.«INTEGRABLE_NEG_PART»
  INTEGRABLE_POINTWISE_LIMIT_UI := SessionProbability.Expectation.«INTEGRABLE_POINTWISE_LIMIT_UI»
  INTEGRABLE_POS_PART := SessionProbability.Expectation.«INTEGRABLE_POS_PART»
  INTEGRABLE_SIMPLE := SessionProbability.Expectation.«INTEGRABLE_SIMPLE»
  INTEGRABLE_SUB := SessionProbability.Expectation.«INTEGRABLE_SUB»
  INTEGRABLE_SUM := SessionProbability.Expectation.«INTEGRABLE_SUM»
  INTEGRABLE_TAIL_VANISHES := SessionProbability.Expectation.«INTEGRABLE_TAIL_VANISHES»
  INTERS_IMAGE := Session.INTERS_IMAGE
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
  IS_REALINTERVAL_UNIV := SessionMultiLib.Misc.«IS_REALINTERVAL_UNIV»
  KRONECKER_LEMMA := SessionProbability.Expectation.«KRONECKER_LEMMA»
  LE := Session.LE
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LE_0 := Session.LE_0
  LE_ADD := Session.LE_ADD
  LE_REFL := Session.LE_REFL
  LE_TRANS := Session.LE_TRANS
  LIMINF_EXISTS := SessionMultiLib.RealAnalysis.«LIMINF_EXISTS»
/-- The core theorems martingale_convergence.ml uses. -/
def core2 : HolProbability.MartingaleConvergence.CoreThms2 where
  LIMSUP_EVENTS_ALT := SessionProbability.Independence.«LIMSUP_EVENTS_ALT»
  LIMSUP_EXISTS := SessionMultiLib.RealAnalysis.«LIMSUP_EXISTS»
  LT := Session.LT
  LT_0 := Session.LT_0
  MARKOV_INEQUALITY_SIMPLE := SessionProbability.Expectation.«MARKOV_INEQUALITY_SIMPLE»
  MARTINGALE_IMP_SUBMARTINGALE := SessionProbability.Martingales.«MARTINGALE_IMP_SUBMARTINGALE»
  MARTINGALE_TOWER := SessionProbability.Martingales.«MARTINGALE_TOWER»
  MAX_ABS_SUB_TRIANGLE := SessionProbability.Expectation.«MAX_ABS_SUB_TRIANGLE»
  MEASURABLE_WRT_CONST := SessionProbability.Martingales.«MEASURABLE_WRT_CONST»
  MEASURABLE_WRT_EQ_ON_CARRIER := SessionProbability.Martingales.«MEASURABLE_WRT_EQ_ON_CARRIER»
  MEASURABLE_WRT_EVENTS := SessionProbability.Martingales.«MEASURABLE_WRT_EVENTS»
  MEASURABLE_WRT_GE := SessionProbability.Martingales.«MEASURABLE_WRT_GE»
  MEASURABLE_WRT_IMP_RV := SessionProbability.Martingales.«MEASURABLE_WRT_IMP_RV»
  MEASURABLE_WRT_MONO := SessionProbability.Martingales.«MEASURABLE_WRT_MONO»
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  MIN := Session.MIN
  MONO_EXISTS := Session.MONO_EXISTS
  MONO_FORALL := Session.MONO_FORALL
  MONO_IMP := Session.MONO_IMP
  MULT_CLAUSES := Session.MULT_CLAUSES
  NN_EXPECTATION_LE_FROM_SIMPLE := SessionProbability.Expectation.«NN_EXPECTATION_LE_FROM_SIMPLE»
  NN_EXPECTATION_MONO := SessionProbability.Expectation.«NN_EXPECTATION_MONO»
  NONNEG_SIMPLE_FN_APPROX_CONVERGES := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_CONVERGES»
  NONNEG_SIMPLE_FN_APPROX_LE := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_LE»
  NONNEG_SIMPLE_FN_APPROX_MONO := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_MONO»
  NONNEG_SIMPLE_FN_APPROX_NONNEG := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_NONNEG»
  NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV»
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_LE := Session.NOT_LE
  NULL_EVENT_COUNTABLE_UNION := SessionProbability.Expectation.«NULL_EVENT_COUNTABLE_UNION»
  NULL_EVENT_EMPTY := SessionProbability.Expectation.«NULL_EVENT_EMPTY»
  NULL_EVENT_UNION := SessionProbability.Expectation.«NULL_EVENT_UNION»
  NUMPAIR_DEST := Session.NUMPAIR_DEST
  NUM_COUNTABLE := SessionLibrary.Card.«NUM_COUNTABLE»
  OPEN_HALFLINE_AS_UNION := SessionProbability.Expectation.«OPEN_HALFLINE_AS_UNION»
  PROB_ADDITIVE := SessionProbability.Measure.«PROB_ADDITIVE»
  PROB_CARRIER_IN_EVENTS := SessionProbability.Measure.«PROB_CARRIER_IN_EVENTS»
  PROB_CARRIER_NONEMPTY := SessionProbability.Expectation.«PROB_CARRIER_NONEMPTY»
  PROB_COMPL_IN_EVENTS := SessionProbability.Measure.«PROB_COMPL_IN_EVENTS»
  PROB_CONTINUITY_FROM_BELOW := SessionProbability.RandomVariables.«PROB_CONTINUITY_FROM_BELOW»
  PROB_COUNTABLE_INTERS_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_INTERS_IN_EVENTS»
  PROB_COUNTABLE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_UNION_IN_EVENTS»
  PROB_COUNTABLY_ADDITIVE := SessionProbability.Measure.«PROB_COUNTABLY_ADDITIVE»
  PROB_DIFF_IN_EVENTS := SessionProbability.Measure.«PROB_DIFF_IN_EVENTS»
  PROB_EMPTY := SessionProbability.Measure.«PROB_EMPTY»
  PROB_EMPTY_IN_EVENTS := SessionProbability.Measure.«PROB_EMPTY_IN_EVENTS»
  PROB_EVENT_SUBSET := SessionProbability.Measure.«PROB_EVENT_SUBSET»
  PROB_INDEXED_INTER_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_INTER_IN_EVENTS»
  PROB_INDEXED_UNION_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_UNION_IN_EVENTS»
  PROB_INTER_IN_EVENTS := SessionProbability.Measure.«PROB_INTER_IN_EVENTS»
  PROB_MONO := SessionProbability.Measure.«PROB_MONO»
  PROB_POSITIVE := SessionProbability.Measure.«PROB_POSITIVE»
  PROB_SPACE := SessionProbability.Measure.«PROB_SPACE»
  PROB_SPACE_SIGMA_ALGEBRA := SessionProbability.Measure.«PROB_SPACE_SIGMA_ALGEBRA»
  PROB_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_UNION_IN_EVENTS»
  RADON_NIKODYM := SessionProbability.Expectation.«RADON_NIKODYM»
  RANDOM_VARIABLE_ABS := SessionProbability.Expectation.«RANDOM_VARIABLE_ABS»
  RANDOM_VARIABLE_ADD := SessionProbability.Expectation.«RANDOM_VARIABLE_ADD»
  RANDOM_VARIABLE_CMUL := SessionProbability.Expectation.«RANDOM_VARIABLE_CMUL»
  RANDOM_VARIABLE_CONST := SessionProbability.RandomVariables.«RANDOM_VARIABLE_CONST»
  RANDOM_VARIABLE_INF_SEQ := SessionProbability.Expectation.«RANDOM_VARIABLE_INF_SEQ»
  RANDOM_VARIABLE_LEVEL_SET := SessionProbability.Expectation.«RANDOM_VARIABLE_LEVEL_SET»
  RANDOM_VARIABLE_MAX := SessionProbability.Expectation.«RANDOM_VARIABLE_MAX»
  RANDOM_VARIABLE_MIN := SessionProbability.Expectation.«RANDOM_VARIABLE_MIN»
  RANDOM_VARIABLE_MUL := SessionProbability.Expectation.«RANDOM_VARIABLE_MUL»
  RANDOM_VARIABLE_NEG := SessionProbability.RandomVariables.«RANDOM_VARIABLE_NEG»
  RANDOM_VARIABLE_POINTWISE_LIMIT := SessionProbability.Expectation.«RANDOM_VARIABLE_POINTWISE_LIMIT»
  RANDOM_VARIABLE_POW := SessionProbability.Expectation.«RANDOM_VARIABLE_POW»
  RANDOM_VARIABLE_SQUARE := SessionProbability.Expectation.«RANDOM_VARIABLE_SQUARE»
  RANDOM_VARIABLE_SUB := SessionProbability.Expectation.«RANDOM_VARIABLE_SUB»
  RANDOM_VARIABLE_SUM := SessionProbability.Expectation.«RANDOM_VARIABLE_SUM»
  RATIONAL_APPROXIMATION := SessionLibrary.Floor.«RATIONAL_APPROXIMATION»
  RATIONAL_BETWEEN := SessionLibrary.Floor.«RATIONAL_BETWEEN»
  RATIONAL_NEG := SessionLibrary.Floor.«RATIONAL_NEG»
  RATIONAL_NUM := SessionLibrary.Floor.«RATIONAL_NUM»
  REALLIM_ABS := SessionMultiLib.RealAnalysis.«REALLIM_ABS»
  REALLIM_ADD := SessionMultiLib.RealAnalysis.«REALLIM_ADD»
  REALLIM_CONST := SessionMultiLib.RealAnalysis.«REALLIM_CONST»
  REALLIM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_EVENTUALLY»
  REALLIM_LBOUND := SessionMultiLib.RealAnalysis.«REALLIM_LBOUND»
  REALLIM_LE := SessionMultiLib.RealAnalysis.«REALLIM_LE»
  REALLIM_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_LMUL»
  REALLIM_MIN := SessionMultiLib.RealAnalysis.«REALLIM_MIN»
  REALLIM_MUL := SessionMultiLib.RealAnalysis.«REALLIM_MUL»
  REALLIM_NEG := SessionMultiLib.RealAnalysis.«REALLIM_NEG»
  REALLIM_NULL := SessionMultiLib.RealAnalysis.«REALLIM_NULL»
  REALLIM_NULL_ABS := SessionMultiLib.RealAnalysis.«REALLIM_NULL_ABS»
  REALLIM_NULL_COMPARISON := SessionMultiLib.RealAnalysis.«REALLIM_NULL_COMPARISON»
  REALLIM_POWN := SessionMultiLib.RealAnalysis.«REALLIM_POWN»
  REALLIM_REAL_CONTINUOUS_FUNCTION := SessionMultiLib.RealAnalysis.«REALLIM_REAL_CONTINUOUS_FUNCTION»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
  REALLIM_SUB := SessionMultiLib.RealAnalysis.«REALLIM_SUB»
  REALLIM_TRANSFORM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM_EVENTUALLY»
  REALLIM_UBOUND := SessionMultiLib.RealAnalysis.«REALLIM_UBOUND»
  REALLIM_UNIQUE := SessionMultiLib.RealAnalysis.«REALLIM_UNIQUE»
  REAL_ABS_1 := Session.REAL_ABS_1
  REAL_ABS_ABS := Session.REAL_ABS_ABS
  REAL_ABS_BOUNDS := Session.REAL_ABS_BOUNDS
  REAL_ABS_DIV := Session.REAL_ABS_DIV
  REAL_ABS_INV := Session.REAL_ABS_INV
  REAL_ABS_MUL := Session.REAL_ABS_MUL
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_POS := Session.REAL_ABS_POS
  REAL_ABS_POW := Session.REAL_ABS_POW
  REAL_ADD_ASSOC := Session.REAL_ADD_ASSOC
  REAL_ADD_LDISTRIB := Session.REAL_ADD_LDISTRIB
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ADD_RDISTRIB := Session.REAL_ADD_RDISTRIB
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ARCH := Session.REAL_ARCH
  REAL_ARCH_INV := Session.REAL_ARCH_INV
  REAL_ARCH_LT := Session.REAL_ARCH_LT
  REAL_ARCH_POW2 := Session.REAL_ARCH_POW2
  REAL_ARCH_SIMPLE := Session.REAL_ARCH_SIMPLE
  REAL_BOUNDED_POS := SessionMultiLib.Metric.«REAL_BOUNDED_POS»
  REAL_CONTINUOUS_ABS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ABS»
  REAL_CONTINUOUS_AT_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_ID»
/-- The core theorems martingale_convergence.ml uses. -/
def core3 : HolProbability.MartingaleConvergence.CoreThms3 where
  REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT»
  REAL_CONVERGENT_IMP_BOUNDED := SessionMultiLib.RealAnalysis.«REAL_CONVERGENT_IMP_BOUNDED»
  REAL_CONVEX_ON_CONTINUOUS := SessionMultiLib.RealAnalysis.«REAL_CONVEX_ON_CONTINUOUS»
  REAL_CONVEX_ON_EXP := SessionMultiLib.RealAnalysis.«REAL_CONVEX_ON_EXP»
  REAL_CONVEX_ON_LEFT_SECANT_MUL := SessionMultiLib.RealAnalysis.«REAL_CONVEX_ON_LEFT_SECANT_MUL»
  REAL_CONVEX_ON_SECOND_DERIVATIVE := SessionMultiLib.RealAnalysis.«REAL_CONVEX_ON_SECOND_DERIVATIVE»
  REAL_DIV_1 := Session.REAL_DIV_1
  REAL_DIV_RMUL := Session.REAL_DIV_RMUL
  REAL_FLOOR_LE := SessionLibrary.Floor.«REAL_FLOOR_LE»
  REAL_HALF := SessionMultiLib.Misc.«REAL_HALF»
  REAL_INV_1 := Session.REAL_INV_1
  REAL_INV_INV := Session.REAL_INV_INV
  REAL_INV_LE_1 := Session.REAL_INV_LE_1
  REAL_INV_MUL := Session.REAL_INV_MUL
  REAL_INV_POW := Session.REAL_INV_POW
  REAL_LET_TRANS := Session.REAL_LET_TRANS
  REAL_LE_ADD := Session.REAL_LE_ADD
  REAL_LE_ADD2 := Session.REAL_LE_ADD2
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_DIV := Session.REAL_LE_DIV
  REAL_LE_FLOOR := SessionLibrary.Floor.«REAL_LE_FLOOR»
  REAL_LE_INV := Session.REAL_LE_INV
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_INV_EQ := Session.REAL_LE_INV_EQ
  REAL_LE_LDIV_EQ := Session.REAL_LE_LDIV_EQ
  REAL_LE_LINV := Session.REAL_LE_LINV
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_LMUL_EQ := Session.REAL_LE_LMUL_EQ
  REAL_LE_MUL := Session.REAL_LE_MUL
  REAL_LE_MUL2 := Session.REAL_LE_MUL2
  REAL_LE_NEG2 := Session.REAL_LE_NEG2
  REAL_LE_POW_2 := Session.REAL_LE_POW_2
  REAL_LE_RADD := Session.REAL_LE_RADD
  REAL_LE_RDIV_EQ := Session.REAL_LE_RDIV_EQ
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_RSQRT := Session.REAL_LE_RSQRT
  REAL_LE_SQUARE := Session.REAL_LE_SQUARE
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LIMINF_UBOUND := SessionProbability.Expectation.«REAL_LIMINF_UBOUND»
  REAL_LTE_TRANS := Session.REAL_LTE_TRANS
  REAL_LT_01 := Session.REAL_LT_01
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_LT_INV_EQ := Session.REAL_LT_INV_EQ
  REAL_LT_LDIV_EQ := Session.REAL_LT_LDIV_EQ
  REAL_LT_LE := Session.REAL_LT_LE
  REAL_LT_LMUL := Session.REAL_LT_LMUL
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_LT_RDIV_EQ := Session.REAL_LT_RDIV_EQ
  REAL_LT_RMUL := Session.REAL_LT_RMUL
  REAL_LT_TRANS := Session.REAL_LT_TRANS
  REAL_MAX_GE := SessionProbability.Martingales.«REAL_MAX_GE»
  REAL_MAX_LE := Session.REAL_MAX_LE
  REAL_MUL_AC := Session.REAL_MUL_AC
  REAL_MUL_ASSOC := Session.REAL_MUL_ASSOC
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LINV := Session.REAL_MUL_LINV
  REAL_MUL_LNEG := Session.REAL_MUL_LNEG
  REAL_MUL_LZERO := Session.REAL_MUL_LZERO
  REAL_MUL_RID := Session.REAL_MUL_RID
  REAL_MUL_RINV := Session.REAL_MUL_RINV
  REAL_MUL_RZERO := Session.REAL_MUL_RZERO
  REAL_MUL_SYM := Session.REAL_MUL_SYM
  REAL_NEG_0 := Session.REAL_NEG_0
  REAL_NEG_NEG := Session.REAL_NEG_NEG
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
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_DIV := Session.REAL_POW_DIV
  REAL_POW_INV := Session.REAL_POW_INV
  REAL_POW_LE := Session.REAL_POW_LE
  REAL_POW_LE2 := Session.REAL_POW_LE2
  REAL_POW_LE_1 := Session.REAL_POW_LE_1
  REAL_POW_LT := Session.REAL_POW_LT
  REAL_POW_MUL := Session.REAL_POW_MUL
  REAL_POW_NEG := Session.REAL_POW_NEG
  REAL_POW_NZ := Session.REAL_POW_NZ
  REAL_RSQRT_LE := Session.REAL_RSQRT_LE
  REAL_SEGMENT_INTERVAL := SessionMultiLib.RealAnalysis.«REAL_SEGMENT_INTERVAL»
  REAL_SUB_LDISTRIB := Session.REAL_SUB_LDISTRIB
  REAL_SUB_LE := Session.REAL_SUB_LE
  REAL_SUB_REFL := Session.REAL_SUB_REFL
  REAL_SUB_RZERO := Session.REAL_SUB_RZERO
  REAL_SUMMABLE_COMPARISON := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_COMPARISON»
  REAL_SUP_LE := Session.REAL_SUP_LE
  REAL_SUP_LE_SUBSET := Session.REAL_SUP_LE_SUBSET
  REAL_SUP_UNIQUE := Session.REAL_SUP_UNIQUE
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  RIGHT_IMP_FORALL_THM := Session.RIGHT_IMP_FORALL_THM
  RUNNING_MAX_EXCEEDS_IN_FILTRATION := SessionProbability.Martingales.«RUNNING_MAX_EXCEEDS_IN_FILTRATION»
  RV_LEVEL_GE_IN_EVENTS := SessionProbability.Expectation.«RV_LEVEL_GE_IN_EVENTS»
  RV_PREIMAGE_GE := SessionProbability.RandomVariables.«RV_PREIMAGE_GE»
  SET_INTEGRAL_ZERO_ON_NULL := SessionProbability.Expectation.«SET_INTEGRAL_ZERO_ON_NULL»
  SIGMA_ALGEBRA_CARRIER := SessionProbability.Measure.«SIGMA_ALGEBRA_CARRIER»
  SIGMA_ALGEBRA_COMPL := SessionProbability.Measure.«SIGMA_ALGEBRA_COMPL»
  SIGMA_ALGEBRA_DIFF := SessionProbability.Measure.«SIGMA_ALGEBRA_DIFF»
  SIGMA_ALGEBRA_EMPTY := SessionProbability.Measure.«SIGMA_ALGEBRA_EMPTY»
  SIGMA_ALGEBRA_INTER := SessionProbability.Measure.«SIGMA_ALGEBRA_INTER»
  SIGMA_ALGEBRA_INTERS_COUNTABLE := SessionProbability.Measure.«SIGMA_ALGEBRA_INTERS_COUNTABLE»
  SIGMA_ALGEBRA_INTERS_FINITE := SessionProbability.Measure.«SIGMA_ALGEBRA_INTERS_FINITE»
  SIGMA_ALGEBRA_SUBSET := SessionProbability.Measure.«SIGMA_ALGEBRA_SUBSET»
  SIGMA_ALGEBRA_UNION := SessionProbability.Measure.«SIGMA_ALGEBRA_UNION»
  SIGMA_ALGEBRA_UNIONS_FINITE := SessionProbability.Measure.«SIGMA_ALGEBRA_UNIONS_FINITE»
  SIGMA_ALGEBRA_UNION_COUNTABLE := SessionProbability.Measure.«SIGMA_ALGEBRA_UNION_COUNTABLE»
  SIMPLE_EXPECTATION_ABS_LE := SessionProbability.Expectation.«SIMPLE_EXPECTATION_ABS_LE»
  SIMPLE_EXPECTATION_ADD := SessionProbability.Expectation.«SIMPLE_EXPECTATION_ADD»
  SIMPLE_EXPECTATION_CMUL := SessionProbability.Expectation.«SIMPLE_EXPECTATION_CMUL»
  SIMPLE_EXPECTATION_CONST := SessionProbability.Expectation.«SIMPLE_EXPECTATION_CONST»
/-- The core theorems martingale_convergence.ml uses. -/
def core4 : HolProbability.MartingaleConvergence.CoreThms4 where
  SIMPLE_EXPECTATION_EXT := SessionProbability.Expectation.«SIMPLE_EXPECTATION_EXT»
  SIMPLE_EXPECTATION_INDICATOR := SessionProbability.Expectation.«SIMPLE_EXPECTATION_INDICATOR»
  SIMPLE_EXPECTATION_MONO := SessionProbability.Expectation.«SIMPLE_EXPECTATION_MONO»
  SIMPLE_EXPECTATION_POS := SessionProbability.Expectation.«SIMPLE_EXPECTATION_POS»
  SIMPLE_EXPECTATION_SUB := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUB»
  SIMPLE_EXPECTATION_SUM_FINITE := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUM_FINITE»
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SIMPLE_MCT_NN_EXPECTATION := SessionProbability.Expectation.«SIMPLE_MCT_NN_EXPECTATION»
  SIMPLE_RV_ABS := SessionProbability.Expectation.«SIMPLE_RV_ABS»
  SIMPLE_RV_ADD := SessionProbability.Expectation.«SIMPLE_RV_ADD»
  SIMPLE_RV_BOUNDED := SessionProbability.Expectation.«SIMPLE_RV_BOUNDED»
  SIMPLE_RV_CMUL := SessionProbability.Expectation.«SIMPLE_RV_CMUL»
  SIMPLE_RV_CONST := SessionProbability.Expectation.«SIMPLE_RV_CONST»
  SIMPLE_RV_EXT := SessionProbability.Martingales.«SIMPLE_RV_EXT»
  SIMPLE_RV_GE_EVENT := SessionProbability.Expectation.«SIMPLE_RV_GE_EVENT»
  SIMPLE_RV_INDICATOR := SessionProbability.Expectation.«SIMPLE_RV_INDICATOR»
  SIMPLE_RV_MUL := SessionProbability.Expectation.«SIMPLE_RV_MUL»
  SIMPLE_RV_NEG := SessionProbability.Expectation.«SIMPLE_RV_NEG»
  SIMPLE_RV_SQUARE := SessionProbability.Expectation.«SIMPLE_RV_SQUARE»
  SIMPLE_RV_SUB := SessionProbability.Expectation.«SIMPLE_RV_SUB»
  SIMPLE_RV_WRT_IMP_SIMPLE_RV := SessionProbability.Martingales.«SIMPLE_RV_WRT_IMP_SIMPLE_RV»
  SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING := SessionProbability.Martingales.«SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING»
  SKOLEM_THM := Session.SKOLEM_THM
  SND := Session.SND
  SUBMARTINGALE_OPTIONAL_STOPPING_GE := SessionProbability.Martingales.«SUBMARTINGALE_OPTIONAL_STOPPING_GE»
  SUBSET := Session.SUBSET
  SUBSET_ANTISYM := Session.SUBSET_ANTISYM
  SUBSET_REFL := Session.SUBSET_REFL
  SUBSET_TRANS := Session.SUBSET_TRANS
  SUBSET_UNIV := Session.SUBSET_UNIV
  SUB_0 := Session.SUB_0
  SUB_SIGMA_ALGEBRA_CARRIER_IN := SessionProbability.Martingales.«SUB_SIGMA_ALGEBRA_CARRIER_IN»
  SUB_SIGMA_ALGEBRA_COMPL := SessionProbability.Martingales.«SUB_SIGMA_ALGEBRA_COMPL»
  SUB_SIGMA_ALGEBRA_DIFF := SessionProbability.Martingales.«SUB_SIGMA_ALGEBRA_DIFF»
  SUB_SIGMA_ALGEBRA_INTER := SessionProbability.Martingales.«SUB_SIGMA_ALGEBRA_INTER»
  SUB_SIGMA_ALGEBRA_IN_EVENTS := SessionProbability.Martingales.«SUB_SIGMA_ALGEBRA_IN_EVENTS»
  SUB_SIGMA_ALGEBRA_UNION := SessionProbability.Martingales.«SUB_SIGMA_ALGEBRA_UNION»
  SUM_ABS_LE := Session.SUM_ABS_LE
  SUM_ABS_NUMSEG := Session.SUM_ABS_NUMSEG
  SUM_ADD_SPLIT := Session.SUM_ADD_SPLIT
  SUM_CLAUSES := Session.SUM_CLAUSES
  SUM_CLAUSES_LEFT := Session.SUM_CLAUSES_LEFT
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_CONST_NUMSEG := Session.SUM_CONST_NUMSEG
  SUM_DELETE := Session.SUM_DELETE
  SUM_DELTA := Session.SUM_DELTA
  SUM_EQ := Session.SUM_EQ
  SUM_EQ_0 := Session.SUM_EQ_0
  SUM_EQ_0_NUMSEG := Session.SUM_EQ_0_NUMSEG
  SUM_EQ_NUMSEG := Session.SUM_EQ_NUMSEG
  SUM_LE_NUMSEG := Session.SUM_LE_NUMSEG
  SUM_LMUL := Session.SUM_LMUL
  SUM_NEG := Session.SUM_NEG
  SUM_OFFSET := Session.SUM_OFFSET
  SUM_POS_LE_NUMSEG := Session.SUM_POS_LE_NUMSEG
  SUM_RMUL := Session.SUM_RMUL
  SUM_SING_NUMSEG := Session.SUM_SING_NUMSEG
  SUM_SUBSET_SIMPLE := Session.SUM_SUBSET_SIMPLE
  SUM_SUB_NUMSEG := Session.SUM_SUB_NUMSEG
  SUM_UNION := Session.SUM_UNION
  SUPERMARTINGALE_OPTIONAL_STOPPING_LE := SessionProbability.Martingales.«SUPERMARTINGALE_OPTIONAL_STOPPING_LE»
  SUP_FINITE := Session.SUP_FINITE
  TRANSITIVE_STEPWISE_LE := Session.TRANSITIVE_STEPWISE_LE
  TRIVIAL_LIMIT_SEQUENTIALLY := SessionMultiLib.Metric.«TRIVIAL_LIMIT_SEQUENTIALLY»
  UI_IMP_L1_BOUNDED := SessionProbability.Expectation.«UI_IMP_L1_BOUNDED»
  UI_POINTWISE_L1 := SessionProbability.Expectation.«UI_POINTWISE_L1»
  UNIONS_0 := Session.UNIONS_0
  UNIONS_IMAGE := Session.UNIONS_IMAGE
  UNIONS_INSERT := Session.UNIONS_INSERT
  UNION_SUBSET := Session.UNION_SUBSET
  VARIANCE_ALT := SessionProbability.Expectation.«VARIANCE_ALT»
  absolutely_continuous := SessionProbability.Measure.«absolutely_continuous»
  adapted := SessionProbability.Martingales.«adapted»
  almost_surely := SessionProbability.Expectation.«almost_surely»
  backward_martingale := SessionProbability.Martingales.«backward_martingale»
  bounded_stopping_time := SessionProbability.Martingales.«bounded_stopping_time»
  decreasing_filtration := SessionProbability.Martingales.«decreasing_filtration»
  expectation := SessionProbability.Expectation.«expectation»
  filtration := SessionProbability.Martingales.«filtration»
  indicator_fn := SessionProbability.RandomVariables.«indicator_fn»
  integrable := SessionProbability.Expectation.«integrable»
  liminf_events := SessionProbability.Expectation.«liminf_events»
  martingale := SessionProbability.Martingales.«martingale»
  measurable_wrt := SessionProbability.Martingales.«measurable_wrt»
  nonneg_simple_fn_approx := SessionProbability.Expectation.«nonneg_simple_fn_approx»
  null_event := SessionProbability.Expectation.«null_event»
  num_CASES := Session.num_CASES
  num_WF := Session.num_WF
  num_WOP := Session.num_WOP
  prob := SessionProbability.Measure.«prob»
  prob_carrier := SessionProbability.Measure.«prob_carrier»
  prob_events := SessionProbability.Measure.«prob_events»
  prob_space_tybij := SessionProbability.Measure.«prob_space_tybij»
  random_variable := SessionProbability.RandomVariables.«random_variable»
  real_abs := Session.real_abs
  real_bounded := SessionMultiLib.Metric.«real_bounded»
  real_div := Session.real_div
  real_ge := Session.real_ge
  real_gt := Session.real_gt
  real_max := Session.real_max
  real_min := Session.real_min
  real_pow := Session.real_pow
  real_sub := Session.real_sub
  real_summable := SessionMultiLib.RealAnalysis.«real_summable»
  real_sums := SessionMultiLib.RealAnalysis.«real_sums»
  reallim := SessionMultiLib.RealAnalysis.«reallim»
  running_max := SessionProbability.Martingales.«running_max»
  sigma_algebra := SessionProbability.Measure.«sigma_algebra»
  signed_measure := SessionProbability.Measure.«signed_measure»
  simple_adapted := SessionProbability.Martingales.«simple_adapted»
  simple_backward_martingale := SessionProbability.Martingales.«simple_backward_martingale»
  simple_expectation := SessionProbability.Expectation.«simple_expectation»
  simple_rv := SessionProbability.Expectation.«simple_rv»
  simple_rv_wrt := SessionProbability.Martingales.«simple_rv_wrt»
  simple_submartingale := SessionProbability.Martingales.«simple_submartingale»
  stopped_process := SessionProbability.Martingales.«stopped_process»
  stopping_time := SessionProbability.Martingales.«stopping_time»
  sub_sigma_algebra := SessionProbability.Martingales.«sub_sigma_algebra»
  submartingale := SessionProbability.Martingales.«submartingale»
  supermartingale := SessionProbability.Martingales.«supermartingale»
  uniformly_integrable := SessionProbability.Expectation.«uniformly_integrable»

/-- What martingale_convergence.ml uses from Session. -/
def deps : HolProbability.MartingaleConvergence.MartingaleConvergenceDeps where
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
  CONTR_TAC := Session.CONTR_TAC
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  REAL_DIFF_TAC := SessionMultiLib.RealAnalysis.REAL_DIFF_TAC
  core1 := core1
  core2 := core2
  core3 := core3
  core4 := core4

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in martingale_convergence.ml order. -/
initialize BMartingaleConvergence01 : HolProbability.MartingaleConvergence.MartingaleConvergence01 ←
  ioB "setupMartingaleConvergence01" (HolProbability.MartingaleConvergence.setupMartingaleConvergence01 deps).run
initialize BMartingaleConvergence02 : HolProbability.MartingaleConvergence.MartingaleConvergence02 ←
  ioB "setupMartingaleConvergence02" (HolProbability.MartingaleConvergence.setupMartingaleConvergence02 deps BMartingaleConvergence01).run
initialize BMartingaleConvergence03 : HolProbability.MartingaleConvergence.MartingaleConvergence03 ←
  ioB "setupMartingaleConvergence03" (HolProbability.MartingaleConvergence.setupMartingaleConvergence03 deps BMartingaleConvergence01 BMartingaleConvergence02).run
initialize BMartingaleConvergence04 : HolProbability.MartingaleConvergence.MartingaleConvergence04 ←
  ioB "setupMartingaleConvergence04" (HolProbability.MartingaleConvergence.setupMartingaleConvergence04 deps BMartingaleConvergence03).run
initialize BMartingaleConvergence05 : HolProbability.MartingaleConvergence.MartingaleConvergence05 ←
  ioB "setupMartingaleConvergence05" (HolProbability.MartingaleConvergence.setupMartingaleConvergence05 deps BMartingaleConvergence01 BMartingaleConvergence02 BMartingaleConvergence03 BMartingaleConvergence04).run
initialize BMartingaleConvergence06 : HolProbability.MartingaleConvergence.MartingaleConvergence06 ←
  ioB "setupMartingaleConvergence06" (HolProbability.MartingaleConvergence.setupMartingaleConvergence06 deps BMartingaleConvergence03 BMartingaleConvergence05).run
initialize BMartingaleConvergence07 : HolProbability.MartingaleConvergence.MartingaleConvergence07 ←
  ioB "setupMartingaleConvergence07" (HolProbability.MartingaleConvergence.setupMartingaleConvergence07 deps BMartingaleConvergence01 BMartingaleConvergence02 BMartingaleConvergence03 BMartingaleConvergence05 BMartingaleConvergence06).run
initialize BMartingaleConvergence08 : HolProbability.MartingaleConvergence.MartingaleConvergence08 ←
  ioB "setupMartingaleConvergence08" (HolProbability.MartingaleConvergence.setupMartingaleConvergence08 deps BMartingaleConvergence01 BMartingaleConvergence02 BMartingaleConvergence03 BMartingaleConvergence07).run
initialize BMartingaleConvergence09 : HolProbability.MartingaleConvergence.MartingaleConvergence09 ←
  ioB "setupMartingaleConvergence09" (HolProbability.MartingaleConvergence.setupMartingaleConvergence09 deps BMartingaleConvergence08).run
initialize BMartingaleConvergence10 : HolProbability.MartingaleConvergence.MartingaleConvergence10 ←
  ioB "setupMartingaleConvergence10" (HolProbability.MartingaleConvergence.setupMartingaleConvergence10 deps BMartingaleConvergence08 BMartingaleConvergence09).run
initialize BMartingaleConvergence11 : HolProbability.MartingaleConvergence.MartingaleConvergence11 ←
  ioB "setupMartingaleConvergence11" (HolProbability.MartingaleConvergence.setupMartingaleConvergence11 deps BMartingaleConvergence04 BMartingaleConvergence09 BMartingaleConvergence10).run
initialize BMartingaleConvergence12 : HolProbability.MartingaleConvergence.MartingaleConvergence12 ←
  ioB "setupMartingaleConvergence12" (HolProbability.MartingaleConvergence.setupMartingaleConvergence12 deps BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence11).run
initialize BMartingaleConvergence13 : HolProbability.MartingaleConvergence.MartingaleConvergence13 ←
  ioB "setupMartingaleConvergence13" (HolProbability.MartingaleConvergence.setupMartingaleConvergence13 deps BMartingaleConvergence01 BMartingaleConvergence09 BMartingaleConvergence10).run
initialize BMartingaleConvergence14 : HolProbability.MartingaleConvergence.MartingaleConvergence14 ←
  ioB "setupMartingaleConvergence14" (HolProbability.MartingaleConvergence.setupMartingaleConvergence14 deps BMartingaleConvergence01 BMartingaleConvergence02 BMartingaleConvergence13).run
initialize BMartingaleConvergence15 : HolProbability.MartingaleConvergence.MartingaleConvergence15 ←
  ioB "setupMartingaleConvergence15" (HolProbability.MartingaleConvergence.setupMartingaleConvergence15 deps BMartingaleConvergence01 BMartingaleConvergence08 BMartingaleConvergence13 BMartingaleConvergence14).run
initialize BMartingaleConvergence16 : HolProbability.MartingaleConvergence.MartingaleConvergence16 ←
  ioB "setupMartingaleConvergence16" (HolProbability.MartingaleConvergence.setupMartingaleConvergence16 deps BMartingaleConvergence01 BMartingaleConvergence02 BMartingaleConvergence03 BMartingaleConvergence06 BMartingaleConvergence07 BMartingaleConvergence08 BMartingaleConvergence14 BMartingaleConvergence15).run
initialize BMartingaleConvergence17 : HolProbability.MartingaleConvergence.MartingaleConvergence17 ←
  ioB "setupMartingaleConvergence17" (HolProbability.MartingaleConvergence.setupMartingaleConvergence17 deps BMartingaleConvergence01 BMartingaleConvergence02 BMartingaleConvergence03 BMartingaleConvergence06 BMartingaleConvergence14 BMartingaleConvergence15 BMartingaleConvergence16).run
initialize BMartingaleConvergence18 : HolProbability.MartingaleConvergence.MartingaleConvergence18 ←
  ioB "setupMartingaleConvergence18" (HolProbability.MartingaleConvergence.setupMartingaleConvergence18 deps BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence17).run
initialize BMartingaleConvergence19 : HolProbability.MartingaleConvergence.MartingaleConvergence19 ←
  ioB "setupMartingaleConvergence19" (HolProbability.MartingaleConvergence.setupMartingaleConvergence19 deps BMartingaleConvergence09 BMartingaleConvergence11 BMartingaleConvergence13 BMartingaleConvergence18).run
initialize BMartingaleConvergence20 : HolProbability.MartingaleConvergence.MartingaleConvergence20 ←
  ioB "setupMartingaleConvergence20" (HolProbability.MartingaleConvergence.setupMartingaleConvergence20 deps BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence12 BMartingaleConvergence13 BMartingaleConvergence19).run
initialize BMartingaleConvergence21 : HolProbability.MartingaleConvergence.MartingaleConvergence21 ←
  ioB "setupMartingaleConvergence21" (HolProbability.MartingaleConvergence.setupMartingaleConvergence21 deps BMartingaleConvergence10 BMartingaleConvergence11 BMartingaleConvergence13 BMartingaleConvergence20).run
initialize BMartingaleConvergence22 : HolProbability.MartingaleConvergence.MartingaleConvergence22 ←
  ioB "setupMartingaleConvergence22" (HolProbability.MartingaleConvergence.setupMartingaleConvergence22 deps BMartingaleConvergence01 BMartingaleConvergence04 BMartingaleConvergence05 BMartingaleConvergence10 BMartingaleConvergence20 BMartingaleConvergence21).run
initialize BMartingaleConvergence23 : HolProbability.MartingaleConvergence.MartingaleConvergence23 ←
  ioB "setupMartingaleConvergence23" (HolProbability.MartingaleConvergence.setupMartingaleConvergence23 deps BMartingaleConvergence04 BMartingaleConvergence05 BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence11 BMartingaleConvergence13 BMartingaleConvergence20 BMartingaleConvergence22).run
initialize BMartingaleConvergence24 : HolProbability.MartingaleConvergence.MartingaleConvergence24 ←
  ioB "setupMartingaleConvergence24" (HolProbability.MartingaleConvergence.setupMartingaleConvergence24 deps BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence13 BMartingaleConvergence20 BMartingaleConvergence22 BMartingaleConvergence23).run
initialize BMartingaleConvergence25 : HolProbability.MartingaleConvergence.MartingaleConvergence25 ←
  ioB "setupMartingaleConvergence25" (HolProbability.MartingaleConvergence.setupMartingaleConvergence25 deps BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence20 BMartingaleConvergence23 BMartingaleConvergence24).run
initialize BMartingaleConvergence26 : HolProbability.MartingaleConvergence.MartingaleConvergence26 ←
  ioB "setupMartingaleConvergence26" (HolProbability.MartingaleConvergence.setupMartingaleConvergence26 deps BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence13 BMartingaleConvergence19 BMartingaleConvergence20 BMartingaleConvergence23 BMartingaleConvergence24 BMartingaleConvergence25).run
initialize BMartingaleConvergence27 : HolProbability.MartingaleConvergence.MartingaleConvergence27 ←
  ioB "setupMartingaleConvergence27" (HolProbability.MartingaleConvergence.setupMartingaleConvergence27 deps BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence17 BMartingaleConvergence19 BMartingaleConvergence20 BMartingaleConvergence23 BMartingaleConvergence24 BMartingaleConvergence25 BMartingaleConvergence26).run
initialize BMartingaleConvergence28 : HolProbability.MartingaleConvergence.MartingaleConvergence28 ←
  ioB "setupMartingaleConvergence28" (HolProbability.MartingaleConvergence.setupMartingaleConvergence28 deps BMartingaleConvergence09 BMartingaleConvergence10 BMartingaleConvergence17).run

-- MartingaleConvergence01
def pos_part : thm := BMartingaleConvergence01.pos_part
def POS_PART_POS : thm := BMartingaleConvergence01.POS_PART_POS
def POS_PART_NONNEG : thm := BMartingaleConvergence01.POS_PART_NONNEG
def POS_PART_NEG : thm := BMartingaleConvergence01.POS_PART_NEG
def POS_PART_LE_IFF : thm := BMartingaleConvergence01.POS_PART_LE_IFF
def upcrossing_phase : thm := BMartingaleConvergence01.upcrossing_phase
def upcrossing_count : thm := BMartingaleConvergence01.upcrossing_count
def downcrossing_phase : thm := BMartingaleConvergence01.downcrossing_phase
def downcrossing_count : thm := BMartingaleConvergence01.downcrossing_count
def num_upcrossings : thm := BMartingaleConvergence01.num_upcrossings
def UPCROSSING_COUNT_MONO : thm := BMartingaleConvergence01.UPCROSSING_COUNT_MONO
def UPCROSSING_COUNT_INCREASING : thm := BMartingaleConvergence01.UPCROSSING_COUNT_INCREASING
def UPCROSSING_PHASE_BINARY : thm := BMartingaleConvergence01.UPCROSSING_PHASE_BINARY
def UPCROSSING_PHASE_SUC_1 : thm := BMartingaleConvergence01.UPCROSSING_PHASE_SUC_1
def UPCROSSING_PHASE_SUC_0 : thm := BMartingaleConvergence01.UPCROSSING_PHASE_SUC_0
def upcrossing_bet : thm := BMartingaleConvergence01.upcrossing_bet
def bet_gain : thm := BMartingaleConvergence01.bet_gain
def UPCROSSING_BOUND_INVARIANT : thm := BMartingaleConvergence01.UPCROSSING_BOUND_INVARIANT
def UPCROSSING_BOUND : thm := BMartingaleConvergence01.UPCROSSING_BOUND
def not_bet_gain : thm := BMartingaleConvergence01.not_bet_gain
def BET_GAIN_DECOMPOSITION : thm := BMartingaleConvergence01.BET_GAIN_DECOMPOSITION
def UPCROSSING_PHASE_SHIFT : thm := BMartingaleConvergence01.UPCROSSING_PHASE_SHIFT
def UPCROSSING_COUNT_SHIFT : thm := BMartingaleConvergence01.UPCROSSING_COUNT_SHIFT
def UPCROSSING_INEQUALITY_POINTWISE : thm := BMartingaleConvergence01.UPCROSSING_INEQUALITY_POINTWISE
def SIMPLE_RV_POS_PART : thm := BMartingaleConvergence01.SIMPLE_RV_POS_PART
def SIMPLE_RV_POS_PART_SUB : thm := BMartingaleConvergence01.SIMPLE_RV_POS_PART_SUB
def SIMPLE_SUBMARTINGALE_SUB_CONST_STEP : thm := BMartingaleConvergence01.SIMPLE_SUBMARTINGALE_SUB_CONST_STEP
def POS_PART_INDICATOR_FORM : thm := BMartingaleConvergence01.POS_PART_INDICATOR_FORM
def SIMPLE_SUBMARTINGALE_POS_PART_STEP : thm := BMartingaleConvergence01.SIMPLE_SUBMARTINGALE_POS_PART_STEP
def MEASURABLE_WRT_LT : thm := BMartingaleConvergence01.MEASURABLE_WRT_LT
def UPCROSSING_PHASE_SET_IN_FILTRATION : thm := BMartingaleConvergence01.UPCROSSING_PHASE_SET_IN_FILTRATION
def SIMPLE_RV_NOT_BET_INDICATOR : thm := BMartingaleConvergence01.SIMPLE_RV_NOT_BET_INDICATOR

-- MartingaleConvergence02
def NOT_BET_GAIN_POS_PART_NONNEG : thm := BMartingaleConvergence02.NOT_BET_GAIN_POS_PART_NONNEG
def SIMPLE_RV_AGREE : thm := BMartingaleConvergence02.SIMPLE_RV_AGREE
def REAL_OF_NUM_COND_01 : thm := BMartingaleConvergence02.REAL_OF_NUM_COND_01
def SIMPLE_RV_NUM_UPCROSSINGS : thm := BMartingaleConvergence02.SIMPLE_RV_NUM_UPCROSSINGS
def UPCROSSING_POINTWISE_SUM_BOUND : thm := BMartingaleConvergence02.UPCROSSING_POINTWISE_SUM_BOUND
def SIMPLE_DOOB_UPCROSSING_INEQUALITY : thm := BMartingaleConvergence02.SIMPLE_DOOB_UPCROSSING_INEQUALITY
def POS_PART_BOUND : thm := BMartingaleConvergence02.POS_PART_BOUND
def SIMPLE_UPCROSSING_EXPECTATION_BOUND : thm := BMartingaleConvergence02.SIMPLE_UPCROSSING_EXPECTATION_BOUND
def NUM_UPCROSSINGS_MONO : thm := BMartingaleConvergence02.NUM_UPCROSSINGS_MONO
def SIMPLE_NUM_UPCROSSINGS_GE_EVENT : thm := BMartingaleConvergence02.SIMPLE_NUM_UPCROSSINGS_GE_EVENT
def SIMPLE_UPCROSSING_PROB_BOUND : thm := BMartingaleConvergence02.SIMPLE_UPCROSSING_PROB_BOUND
def PROB_UNIONS_INCREASING_BOUND : thm := BMartingaleConvergence02.PROB_UNIONS_INCREASING_BOUND
def SIMPLE_INFINITE_UPCROSSINGS_NULL : thm := BMartingaleConvergence02.SIMPLE_INFINITE_UPCROSSINGS_NULL
def REAL_EQ_0_FROM_INV_BOUND : thm := BMartingaleConvergence02.REAL_EQ_0_FROM_INV_BOUND

-- MartingaleConvergence03
def SIMPLE_FINITE_UPCROSSINGS_AS : thm := BMartingaleConvergence03.SIMPLE_FINITE_UPCROSSINGS_AS
def UPCROSSING_PHASE_BELOW : thm := BMartingaleConvergence03.UPCROSSING_PHASE_BELOW
def UPCROSSING_PHASE_TRANSITION_1 : thm := BMartingaleConvergence03.UPCROSSING_PHASE_TRANSITION_1
def UPCROSSING_COUNT_AT_TRANSITION : thm := BMartingaleConvergence03.UPCROSSING_COUNT_AT_TRANSITION
def UPCROSSING_COUNT_PHASE1_INCREMENT : thm := BMartingaleConvergence03.UPCROSSING_COUNT_PHASE1_INCREMENT
def UPCROSSING_COUNT_INCREMENT : thm := BMartingaleConvergence03.UPCROSSING_COUNT_INCREMENT
def UPCROSSING_COUNT_ITERATE : thm := BMartingaleConvergence03.UPCROSSING_COUNT_ITERATE
def BOUNDED_NOT_CONVERGENT_IMP_OSCILLATION : thm := BMartingaleConvergence03.BOUNDED_NOT_CONVERGENT_IMP_OSCILLATION
def BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT : thm := BMartingaleConvergence03.BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT
def RATIONAL_ENUMERATION : thm := BMartingaleConvergence03.RATIONAL_ENUMERATION
def ALMOST_SURELY_UNIV : thm := BMartingaleConvergence03.ALMOST_SURELY_UNIV
def SIMPLE_MARTINGALE_CONVERGENCE_BOUNDED : thm := BMartingaleConvergence03.SIMPLE_MARTINGALE_CONVERGENCE_BOUNDED
def sigma_atom : thm := BMartingaleConvergence03.sigma_atom
def SIGMA_ATOM_CONTAINS : thm := BMartingaleConvergence03.SIGMA_ATOM_CONTAINS
def SIGMA_ATOM_SUBSET : thm := BMartingaleConvergence03.SIGMA_ATOM_SUBSET
def SIGMA_ATOM_SUBSET_CARRIER : thm := BMartingaleConvergence03.SIGMA_ATOM_SUBSET_CARRIER
def SIGMA_ATOM_IN_G : thm := BMartingaleConvergence03.SIGMA_ATOM_IN_G
def SIGMA_ATOM_SAME : thm := BMartingaleConvergence03.SIGMA_ATOM_SAME
def SIGMA_ATOM_EQUAL_OR_DISJOINT : thm := BMartingaleConvergence03.SIGMA_ATOM_EQUAL_OR_DISJOINT
def FINITE_SIGMA_ATOMS : thm := BMartingaleConvergence03.FINITE_SIGMA_ATOMS
def G_SET_UNION_OF_ATOMS : thm := BMartingaleConvergence03.G_SET_UNION_OF_ATOMS
def simple_cond_exp : thm := BMartingaleConvergence03.simple_cond_exp
def SIMPLE_COND_EXP_CONSTANT_ON_ATOM : thm := BMartingaleConvergence03.SIMPLE_COND_EXP_CONSTANT_ON_ATOM
def SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB : thm := BMartingaleConvergence03.SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB
def SIMPLE_COND_EXP_RANGE_FINITE : thm := BMartingaleConvergence03.SIMPLE_COND_EXP_RANGE_FINITE

-- MartingaleConvergence04
def SIMPLE_COND_EXP_MEASURABLE_WRT_G : thm := BMartingaleConvergence04.SIMPLE_COND_EXP_MEASURABLE_WRT_G
def SIMPLE_COND_EXP_ATOM_COND : thm := BMartingaleConvergence04.SIMPLE_COND_EXP_ATOM_COND
def SIMPLE_COND_EXP_CONDITIONING : thm := BMartingaleConvergence04.SIMPLE_COND_EXP_CONDITIONING
def SIMPLE_COND_EXP_EXISTS : thm := BMartingaleConvergence04.SIMPLE_COND_EXP_EXISTS
def SIMPLE_COND_EXP_PROPERTY : thm := BMartingaleConvergence04.SIMPLE_COND_EXP_PROPERTY
def SIMPLE_COND_EXP_SIMPLE_RV_WRT : thm := BMartingaleConvergence04.SIMPLE_COND_EXP_SIMPLE_RV_WRT
def SIMPLE_COND_EXP_SIMPLE_RV : thm := BMartingaleConvergence04.SIMPLE_COND_EXP_SIMPLE_RV
def MEASURABLE_WRT_CONSTANT_ON_ATOM : thm := BMartingaleConvergence04.MEASURABLE_WRT_CONSTANT_ON_ATOM
def cond_exp : thm := BMartingaleConvergence04.cond_exp
def COND_EXP_CONSTANT_ON_ATOM : thm := BMartingaleConvergence04.COND_EXP_CONSTANT_ON_ATOM
def COND_EXP_RANGE_FINITE : thm := BMartingaleConvergence04.COND_EXP_RANGE_FINITE
def COND_EXP_MEASURABLE_WRT : thm := BMartingaleConvergence04.COND_EXP_MEASURABLE_WRT
def COND_EXP_SIMPLE_RV : thm := BMartingaleConvergence04.COND_EXP_SIMPLE_RV
def COND_EXP_INTEGRABLE : thm := BMartingaleConvergence04.COND_EXP_INTEGRABLE
def EXPECTATION_MUL_INDICATOR_ZERO_PROB : thm := BMartingaleConvergence04.EXPECTATION_MUL_INDICATOR_ZERO_PROB
def COND_EXP_ATOM_COND : thm := BMartingaleConvergence04.COND_EXP_ATOM_COND

-- MartingaleConvergence05
def COND_EXP_CONDITIONING : thm := BMartingaleConvergence05.COND_EXP_CONDITIONING
def COND_EXP_TOWER : thm := BMartingaleConvergence05.COND_EXP_TOWER
def COND_EXP_AGREES_SIMPLE : thm := BMartingaleConvergence05.COND_EXP_AGREES_SIMPLE
def COND_EXP_TAKE_OUT : thm := BMartingaleConvergence05.COND_EXP_TAKE_OUT
def DOOB_MARTINGALE : thm := BMartingaleConvergence05.DOOB_MARTINGALE
def POS_PART_SUB_LE_ABS : thm := BMartingaleConvergence05.POS_PART_SUB_LE_ABS
def SIMPLE_UPCROSSING_EXPECTATION_BOUND_L1 : thm := BMartingaleConvergence05.SIMPLE_UPCROSSING_EXPECTATION_BOUND_L1
def SIMPLE_UPCROSSING_PROB_BOUND_L1 : thm := BMartingaleConvergence05.SIMPLE_UPCROSSING_PROB_BOUND_L1
def SIMPLE_INFINITE_UPCROSSINGS_NULL_L1 : thm := BMartingaleConvergence05.SIMPLE_INFINITE_UPCROSSINGS_NULL_L1
def SIMPLE_FINITE_UPCROSSINGS_AS_L1 : thm := BMartingaleConvergence05.SIMPLE_FINITE_UPCROSSINGS_AS_L1
def SIMPLE_SUBMARTINGALE_POS_PART : thm := BMartingaleConvergence05.SIMPLE_SUBMARTINGALE_POS_PART
def SIMPLE_DOOB_MAXIMAL_POS_PART : thm := BMartingaleConvergence05.SIMPLE_DOOB_MAXIMAL_POS_PART
def FINITE_PREFIX_LOWER_BOUND : thm := BMartingaleConvergence05.FINITE_PREFIX_LOWER_BOUND

-- MartingaleConvergence06
def FINITE_UPCROSSINGS_CONVERGENT_OR_MINUS_INF : thm := BMartingaleConvergence06.FINITE_UPCROSSINGS_CONVERGENT_OR_MINUS_INF
def SIMPLE_RUNNING_MAX_POS_PART_EVENT : thm := BMartingaleConvergence06.SIMPLE_RUNNING_MAX_POS_PART_EVENT
def RUNNING_MAX_MONO_SUC : thm := BMartingaleConvergence06.RUNNING_MAX_MONO_SUC
def RUNNING_MAX_GE : thm := BMartingaleConvergence06.RUNNING_MAX_GE
def SIMPLE_RV_LE_EVENT : thm := BMartingaleConvergence06.SIMPLE_RV_LE_EVENT
def INTERS_UNIONS_IN_EVENTS : thm := BMartingaleConvergence06.INTERS_UNIONS_IN_EVENTS
def SIMPLE_RUNNING_MAX_NEG_PART_EVENT : thm := BMartingaleConvergence06.SIMPLE_RUNNING_MAX_NEG_PART_EVENT
def SIMPLE_EXPECTATION_PARTITION : thm := BMartingaleConvergence06.SIMPLE_EXPECTATION_PARTITION
def SIMPLE_SUBMARTINGALE_NEG_PART_MAXIMAL : thm := BMartingaleConvergence06.SIMPLE_SUBMARTINGALE_NEG_PART_MAXIMAL

-- MartingaleConvergence07
def SIMPLE_MARTINGALE_CONVERGENCE_L1_BOUNDED : thm := BMartingaleConvergence07.SIMPLE_MARTINGALE_CONVERGENCE_L1_BOUNDED
def SIMPLE_UI_SUBMARTINGALE_CONVERGENCE_AS : thm := BMartingaleConvergence07.SIMPLE_UI_SUBMARTINGALE_CONVERGENCE_AS
def SIMPLE_EXPECTATION_NULL_EVENT : thm := BMartingaleConvergence07.SIMPLE_EXPECTATION_NULL_EVENT
def UP_PHASE_WHEN_LE_A : thm := BMartingaleConvergence07.UP_PHASE_WHEN_LE_A
def UP_PHASE_1_NOT_GE_B : thm := BMartingaleConvergence07.UP_PHASE_1_NOT_GE_B
def DC_PHASE_STAYS_1 : thm := BMartingaleConvergence07.DC_PHASE_STAYS_1
def DC_RESTART : thm := BMartingaleConvergence07.DC_RESTART
def DC_CONTINUATION : thm := BMartingaleConvergence07.DC_CONTINUATION
def DC_PHASE_SHIFT : thm := BMartingaleConvergence07.DC_PHASE_SHIFT
def UP_PHASE_01 : thm := BMartingaleConvergence07.UP_PHASE_01
def UC_PREFIX : thm := BMartingaleConvergence07.UC_PREFIX
def UC_INCREMENT_PHASE_CHANGE : thm := BMartingaleConvergence07.UC_INCREMENT_PHASE_CHANGE
def UC_COMPLETES : thm := BMartingaleConvergence07.UC_COMPLETES
def DC_LE_REV_UC_CASE_LT : thm := BMartingaleConvergence07.DC_LE_REV_UC_CASE_LT
def DC_LE_REV_UC_CASE_GE : thm := BMartingaleConvergence07.DC_LE_REV_UC_CASE_GE
def DC_LE_REV_UC : thm := BMartingaleConvergence07.DC_LE_REV_UC

-- MartingaleConvergence08
def SIMPLE_REVERSED_IS_SUBMARTINGALE : thm := BMartingaleConvergence08.SIMPLE_REVERSED_IS_SUBMARTINGALE
def num_downcrossings : thm := BMartingaleConvergence08.num_downcrossings
def DOWNCROSSING_PHASE_EQ_NEG : thm := BMartingaleConvergence08.DOWNCROSSING_PHASE_EQ_NEG
def DOWNCROSSING_COUNT_EQ_NEG : thm := BMartingaleConvergence08.DOWNCROSSING_COUNT_EQ_NEG
def NUM_DOWNCROSSINGS_MONO : thm := BMartingaleConvergence08.NUM_DOWNCROSSINGS_MONO
def SUB_SIGMA_ALGEBRA_SELF : thm := BMartingaleConvergence08.SUB_SIGMA_ALGEBRA_SELF
def SIMPLE_RV_NUM_DOWNCROSSINGS : thm := BMartingaleConvergence08.SIMPLE_RV_NUM_DOWNCROSSINGS
def SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT : thm := BMartingaleConvergence08.SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT
def BACKWARD_DOWNCROSSING_EXPECTATION_BOUND : thm := BMartingaleConvergence08.BACKWARD_DOWNCROSSING_EXPECTATION_BOUND
def DOWNCROSSING_PROB_BOUND : thm := BMartingaleConvergence08.DOWNCROSSING_PROB_BOUND
def INFINITE_DOWNCROSSINGS_NULL : thm := BMartingaleConvergence08.INFINITE_DOWNCROSSINGS_NULL
def FINITE_DOWNCROSSINGS_AS : thm := BMartingaleConvergence08.FINITE_DOWNCROSSINGS_AS
def BOUNDED_FINITE_DOWNCROSSINGS_IMP_CONVERGENT : thm := BMartingaleConvergence08.BOUNDED_FINITE_DOWNCROSSINGS_IMP_CONVERGENT
def SIMPLE_BACKWARD_MARTINGALE_CONVERGENCE_BOUNDED : thm := BMartingaleConvergence08.SIMPLE_BACKWARD_MARTINGALE_CONVERGENCE_BOUNDED
def REVERSED_IS_SUBMARTINGALE : thm := BMartingaleConvergence08.REVERSED_IS_SUBMARTINGALE
def FILTRATION_CONST_EVENTS : thm := BMartingaleConvergence08.FILTRATION_CONST_EVENTS
def ADAPTED_NEG_BACKWARD : thm := BMartingaleConvergence08.ADAPTED_NEG_BACKWARD
def SUB_SIGMA_ALGEBRA_PRED : thm := BMartingaleConvergence08.SUB_SIGMA_ALGEBRA_PRED
def restrict_prob_space : thm := BMartingaleConvergence08.restrict_prob_space
def RESTRICT_PROB_SPACE_OPS : thm := BMartingaleConvergence08.RESTRICT_PROB_SPACE_OPS
def RESTRICT_PROB_SPACE_EVENTS : thm := BMartingaleConvergence08.RESTRICT_PROB_SPACE_EVENTS
def RESTRICT_PROB_SPACE_PROB : thm := BMartingaleConvergence08.RESTRICT_PROB_SPACE_PROB
def RESTRICT_PROB_SPACE_CARRIER : thm := BMartingaleConvergence08.RESTRICT_PROB_SPACE_CARRIER
def SIMPLE_EXPECTATION_RESTRICT : thm := BMartingaleConvergence08.SIMPLE_EXPECTATION_RESTRICT
def IN_SUBSET_TRANSFER : thm := BMartingaleConvergence08.IN_SUBSET_TRANSFER
def SUB_SIGMA_ALGEBRA_SUBSET : thm := BMartingaleConvergence08.SUB_SIGMA_ALGEBRA_SUBSET
def SIMPLE_RV_RESTRICT_FORWARD : thm := BMartingaleConvergence08.SIMPLE_RV_RESTRICT_FORWARD
def RANDOM_VARIABLE_RESTRICT_FORWARD : thm := BMartingaleConvergence08.RANDOM_VARIABLE_RESTRICT_FORWARD
def NONNEG_SIMPLE_FN_APPROX_RESTRICT : thm := BMartingaleConvergence08.NONNEG_SIMPLE_FN_APPROX_RESTRICT
def NN_EXPECTATION_RESTRICT_BOUNDED : thm := BMartingaleConvergence08.NN_EXPECTATION_RESTRICT_BOUNDED

-- MartingaleConvergence09
def INTEGRABLE_RESTRICT_IMP : thm := BMartingaleConvergence09.INTEGRABLE_RESTRICT_IMP
def NN_EXPECTATION_RESTRICT : thm := BMartingaleConvergence09.NN_EXPECTATION_RESTRICT
def EXPECTATION_RESTRICT : thm := BMartingaleConvergence09.EXPECTATION_RESTRICT
def gen_cond_exp : thm := BMartingaleConvergence09.gen_cond_exp
def ABSOLUTELY_CONTINUOUS_RESTRICT : thm := BMartingaleConvergence09.ABSOLUTELY_CONTINUOUS_RESTRICT
def GEN_COND_EXP_EXISTS : thm := BMartingaleConvergence09.GEN_COND_EXP_EXISTS
def GEN_COND_EXP_CONDITIONING : thm := BMartingaleConvergence09.GEN_COND_EXP_CONDITIONING
def GEN_COND_EXP_MEASURABLE_WRT : thm := BMartingaleConvergence09.GEN_COND_EXP_MEASURABLE_WRT
def GEN_COND_EXP_INTEGRABLE : thm := BMartingaleConvergence09.GEN_COND_EXP_INTEGRABLE
def GEN_COND_EXP_TOWER : thm := BMartingaleConvergence09.GEN_COND_EXP_TOWER
def GEN_DOOB_MARTINGALE : thm := BMartingaleConvergence09.GEN_DOOB_MARTINGALE
def MEASURABLE_WRT_STRICT_LT : thm := BMartingaleConvergence09.MEASURABLE_WRT_STRICT_LT
def MEASURABLE_WRT_LEVEL_SET : thm := BMartingaleConvergence09.MEASURABLE_WRT_LEVEL_SET
def SIMPLE_RV_ABS_BOUNDED : thm := BMartingaleConvergence09.SIMPLE_RV_ABS_BOUNDED
def SIMPLE_RV_SUM_INDICATOR : thm := BMartingaleConvergence09.SIMPLE_RV_SUM_INDICATOR
def INTEGRABLE_SUM_FINITE : thm := BMartingaleConvergence09.INTEGRABLE_SUM_FINITE
def EXPECTATION_SUM_FINITE : thm := BMartingaleConvergence09.EXPECTATION_SUM_FINITE
def TO_POINTWISE : thm := BMartingaleConvergence09.TO_POINTWISE
def EXP_SIMPLE_MUL_DECOMP : thm := BMartingaleConvergence09.EXP_SIMPLE_MUL_DECOMP
def MEASURABLE_WRT_NEG : thm := BMartingaleConvergence09.MEASURABLE_WRT_NEG
def MEASURABLE_WRT_CMUL : thm := BMartingaleConvergence09.MEASURABLE_WRT_CMUL
def NONNEG_RATIONALS_DENSE : thm := BMartingaleConvergence09.NONNEG_RATIONALS_DENSE

-- MartingaleConvergence10
def MEASURABLE_WRT_DIFF_LT : thm := BMartingaleConvergence10.MEASURABLE_WRT_DIFF_LT
def MEASURABLE_WRT_SUB : thm := BMartingaleConvergence10.MEASURABLE_WRT_SUB
def MEASURABLE_WRT_ADD : thm := BMartingaleConvergence10.MEASURABLE_WRT_ADD
def NONNEG_MEASURABLE_WRT_ZERO_INTEGRALS_AE_ZERO : thm := BMartingaleConvergence10.NONNEG_MEASURABLE_WRT_ZERO_INTEGRALS_AE_ZERO
def EXPECTATION_NONNEG_ZERO_AE_ZERO : thm := BMartingaleConvergence10.EXPECTATION_NONNEG_ZERO_AE_ZERO
def GEN_COND_EXP_AE_UNIQUE : thm := BMartingaleConvergence10.GEN_COND_EXP_AE_UNIQUE
def RADON_NIKODYM_UNIQUE : thm := BMartingaleConvergence10.RADON_NIKODYM_UNIQUE
def GEN_COND_EXP_NONNEG : thm := BMartingaleConvergence10.GEN_COND_EXP_NONNEG

-- MartingaleConvergence11
def GEN_COND_EXP_CMUL : thm := BMartingaleConvergence11.GEN_COND_EXP_CMUL
def GEN_COND_EXP_ADD : thm := BMartingaleConvergence11.GEN_COND_EXP_ADD
def GEN_COND_EXP_SUB : thm := BMartingaleConvergence11.GEN_COND_EXP_SUB
def GEN_COND_EXP_MONOTONE : thm := BMartingaleConvergence11.GEN_COND_EXP_MONOTONE
def GEN_COND_EXP_SEQ_MONO_AE : thm := BMartingaleConvergence11.GEN_COND_EXP_SEQ_MONO_AE
def INTEGRAL_GAP_TENDS_0 : thm := BMartingaleConvergence11.INTEGRAL_GAP_TENDS_0
def MEASURABLE_WRT_REALLIM : thm := BMartingaleConvergence11.MEASURABLE_WRT_REALLIM
def DECR_INTEGRAL_TENDS_0 : thm := BMartingaleConvergence11.DECR_INTEGRAL_TENDS_0
def DECR_INTEGRAL_TENDS_0_AE : thm := BMartingaleConvergence11.DECR_INTEGRAL_TENDS_0_AE
def EXPECTATION_MUL_INDICATOR_CONULL : thm := BMartingaleConvergence11.EXPECTATION_MUL_INDICATOR_CONULL

-- MartingaleConvergence12
def GEN_COND_EXP_DECR_TENDS_0 : thm := BMartingaleConvergence12.GEN_COND_EXP_DECR_TENDS_0
def GEN_COND_EXP_MCT : thm := BMartingaleConvergence12.GEN_COND_EXP_MCT
def GEN_COND_EXP_ABS_BOUND : thm := BMartingaleConvergence12.GEN_COND_EXP_ABS_BOUND
def SUP_SEQ_VIA_INF : thm := BMartingaleConvergence12.SUP_SEQ_VIA_INF
def RANDOM_VARIABLE_SUP_SEQ_FN : thm := BMartingaleConvergence12.RANDOM_VARIABLE_SUP_SEQ_FN
def SUP_TAIL_TENDS_0 : thm := BMartingaleConvergence12.SUP_TAIL_TENDS_0
def GEN_COND_EXP_DCT : thm := BMartingaleConvergence12.GEN_COND_EXP_DCT

-- MartingaleConvergence13
def GEN_COND_EXP_SELF : thm := BMartingaleConvergence13.GEN_COND_EXP_SELF
def GEN_COND_EXP_CONST : thm := BMartingaleConvergence13.GEN_COND_EXP_CONST
def GEN_COND_EXP_ITERATED : thm := BMartingaleConvergence13.GEN_COND_EXP_ITERATED
def MEASURABLE_WRT_INDICATOR : thm := BMartingaleConvergence13.MEASURABLE_WRT_INDICATOR
def MEASURABLE_WRT_SUM : thm := BMartingaleConvergence13.MEASURABLE_WRT_SUM
def MEASURABLE_WRT_MUL_INDICATOR : thm := BMartingaleConvergence13.MEASURABLE_WRT_MUL_INDICATOR
def GEN_COND_EXP_TAKE_OUT_INDICATOR : thm := BMartingaleConvergence13.GEN_COND_EXP_TAKE_OUT_INDICATOR
def RV_LE_EVENT : thm := BMartingaleConvergence13.RV_LE_EVENT
def SUBMARTINGALE_MULTI_STEP : thm := BMartingaleConvergence13.SUBMARTINGALE_MULTI_STEP
def SUBMARTINGALE_POS_PART : thm := BMartingaleConvergence13.SUBMARTINGALE_POS_PART
def INTEGRABLE_CARRIER_AGREE : thm := BMartingaleConvergence13.INTEGRABLE_CARRIER_AGREE
def SUBMARTINGALE_SUB_CONST : thm := BMartingaleConvergence13.SUBMARTINGALE_SUB_CONST

-- MartingaleConvergence14
def NOT_BET_GAIN_NONNEG_EXPECTATION : thm := BMartingaleConvergence14.NOT_BET_GAIN_NONNEG_EXPECTATION
def DOOB_UPCROSSING_INEQUALITY : thm := BMartingaleConvergence14.DOOB_UPCROSSING_INEQUALITY
def NONNEG_SUBMARTINGALE_MAXIMAL : thm := BMartingaleConvergence14.NONNEG_SUBMARTINGALE_MAXIMAL
def DOOB_MAXIMAL_POS_PART : thm := BMartingaleConvergence14.DOOB_MAXIMAL_POS_PART
def ADAPTED_IMP_RV : thm := BMartingaleConvergence14.ADAPTED_IMP_RV

-- MartingaleConvergence15
def SUBMARTINGALE_NEG_PART_MAXIMAL : thm := BMartingaleConvergence15.SUBMARTINGALE_NEG_PART_MAXIMAL
def RUNNING_MAX_POS_PART_EVENT : thm := BMartingaleConvergence15.RUNNING_MAX_POS_PART_EVENT
def RUNNING_MAX_NEG_PART_EVENT : thm := BMartingaleConvergence15.RUNNING_MAX_NEG_PART_EVENT
def UPCROSSING_EXPECTATION_BOUND_L1 : thm := BMartingaleConvergence15.UPCROSSING_EXPECTATION_BOUND_L1
def RV_NUM_UPCROSSINGS : thm := BMartingaleConvergence15.RV_NUM_UPCROSSINGS
def NUM_UPCROSSINGS_GE_EVENT : thm := BMartingaleConvergence15.NUM_UPCROSSINGS_GE_EVENT
def UPCROSSING_COUNT_LE : thm := BMartingaleConvergence15.UPCROSSING_COUNT_LE
def INTEGRABLE_NUM_UPCROSSINGS : thm := BMartingaleConvergence15.INTEGRABLE_NUM_UPCROSSINGS
def MARKOV_GE : thm := BMartingaleConvergence15.MARKOV_GE
def NUM_DOWNCROSSINGS_GE_EVENT : thm := BMartingaleConvergence15.NUM_DOWNCROSSINGS_GE_EVENT
def RV_NUM_DOWNCROSSINGS : thm := BMartingaleConvergence15.RV_NUM_DOWNCROSSINGS
def INTEGRABLE_NUM_DOWNCROSSINGS : thm := BMartingaleConvergence15.INTEGRABLE_NUM_DOWNCROSSINGS

-- MartingaleConvergence16
def BACKWARD_DOWNCROSSING_EXPECTATION_BOUND_L1 : thm := BMartingaleConvergence16.BACKWARD_DOWNCROSSING_EXPECTATION_BOUND_L1
def BACKWARD_DOWNCROSSING_PROB_BOUND_L1 : thm := BMartingaleConvergence16.BACKWARD_DOWNCROSSING_PROB_BOUND_L1
def FINITE_DOWNCROSSINGS_AS_L1_BACKWARD : thm := BMartingaleConvergence16.FINITE_DOWNCROSSINGS_AS_L1_BACKWARD
def RUNNING_MAX_BOUNDED : thm := BMartingaleConvergence16.RUNNING_MAX_BOUNDED
def RUNNING_MAX_REV : thm := BMartingaleConvergence16.RUNNING_MAX_REV
def BACKWARD_MARTINGALE_RV : thm := BMartingaleConvergence16.BACKWARD_MARTINGALE_RV
def BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT : thm := BMartingaleConvergence16.BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT
def BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT : thm := BMartingaleConvergence16.BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT
def BACKWARD_MAXIMAL_POS_PART : thm := BMartingaleConvergence16.BACKWARD_MAXIMAL_POS_PART
def BACKWARD_NEG_PART_MAXIMAL : thm := BMartingaleConvergence16.BACKWARD_NEG_PART_MAXIMAL
def BACKWARD_MARTINGALE_ALMOST_SURELY_BOUNDED : thm := BMartingaleConvergence16.BACKWARD_MARTINGALE_ALMOST_SURELY_BOUNDED
def BACKWARD_MARTINGALE_CONVERGENCE_L1_BOUNDED : thm := BMartingaleConvergence16.BACKWARD_MARTINGALE_CONVERGENCE_L1_BOUNDED

-- MartingaleConvergence17
def UPCROSSING_PROB_BOUND_L1 : thm := BMartingaleConvergence17.UPCROSSING_PROB_BOUND_L1
def PROB_INCREASING_UNION_BOUND : thm := BMartingaleConvergence17.PROB_INCREASING_UNION_BOUND
def INFINITE_UPCROSSINGS_NULL_L1 : thm := BMartingaleConvergence17.INFINITE_UPCROSSINGS_NULL_L1
def REAL_LE_ZERO_FROM_BOUND : thm := BMartingaleConvergence17.REAL_LE_ZERO_FROM_BOUND
def FINITE_UPCROSSINGS_AS_L1 : thm := BMartingaleConvergence17.FINITE_UPCROSSINGS_AS_L1
def SUBMARTINGALE_ALMOST_SURELY_BOUNDED : thm := BMartingaleConvergence17.SUBMARTINGALE_ALMOST_SURELY_BOUNDED
def SUBMARTINGALE_CONVERGENCE_L1_BOUNDED : thm := BMartingaleConvergence17.SUBMARTINGALE_CONVERGENCE_L1_BOUNDED
def UI_SUBMARTINGALE_CONVERGENCE_AS : thm := BMartingaleConvergence17.UI_SUBMARTINGALE_CONVERGENCE_AS
def UI_BACKWARD_MARTINGALE_CONVERGENCE_AS : thm := BMartingaleConvergence17.UI_BACKWARD_MARTINGALE_CONVERGENCE_AS
def MIN_LE_RIGHT : thm := BMartingaleConvergence17.MIN_LE_RIGHT
def MIN_LE_IFF : thm := BMartingaleConvergence17.MIN_LE_IFF
def STOPPING_TIME_MIN : thm := BMartingaleConvergence17.STOPPING_TIME_MIN
def STOPPED_PROCESS_TRUNCATION_AGREE : thm := BMartingaleConvergence17.STOPPED_PROCESS_TRUNCATION_AGREE
def STOPPED_PROCESS_POINTWISE_LIMIT : thm := BMartingaleConvergence17.STOPPED_PROCESS_POINTWISE_LIMIT

-- MartingaleConvergence18
def OPTIONAL_STOPPING_UI : thm := BMartingaleConvergence18.OPTIONAL_STOPPING_UI
def SUBMARTINGALE_OPTIONAL_STOPPING_UI : thm := BMartingaleConvergence18.SUBMARTINGALE_OPTIONAL_STOPPING_UI
def SUPERMARTINGALE_OPTIONAL_STOPPING_UI : thm := BMartingaleConvergence18.SUPERMARTINGALE_OPTIONAL_STOPPING_UI
def gen_predictable : thm := BMartingaleConvergence18.gen_predictable
def gen_doob_compensator : thm := BMartingaleConvergence18.gen_doob_compensator
def SUBMARTINGALE_GEN_COND_EXP_GE : thm := BMartingaleConvergence18.SUBMARTINGALE_GEN_COND_EXP_GE
def GEN_DOOB_COMPENSATOR_INTEGRABLE : thm := BMartingaleConvergence18.GEN_DOOB_COMPENSATOR_INTEGRABLE
def GEN_DOOB_COMPENSATOR_MEASURABLE_WRT : thm := BMartingaleConvergence18.GEN_DOOB_COMPENSATOR_MEASURABLE_WRT
def GEN_DOOB_COMPENSATOR_GEN_PREDICTABLE : thm := BMartingaleConvergence18.GEN_DOOB_COMPENSATOR_GEN_PREDICTABLE
def GEN_DOOB_COMPENSATOR_AE_INCREASING : thm := BMartingaleConvergence18.GEN_DOOB_COMPENSATOR_AE_INCREASING
def GEN_DOOB_COMPENSATOR_MARTINGALE : thm := BMartingaleConvergence18.GEN_DOOB_COMPENSATOR_MARTINGALE

-- MartingaleConvergence19
def GEN_DOOB_DECOMPOSITION : thm := BMartingaleConvergence19.GEN_DOOB_DECOMPOSITION
def SUPERMARTINGALE_NEG_SUBMARTINGALE : thm := BMartingaleConvergence19.SUPERMARTINGALE_NEG_SUBMARTINGALE
def MARTINGALE_NEG : thm := BMartingaleConvergence19.MARTINGALE_NEG
def GEN_DOOB_DECOMPOSITION_SUPER : thm := BMartingaleConvergence19.GEN_DOOB_DECOMPOSITION_SUPER
def INDICATOR_SUM_SUBMARTINGALE : thm := BMartingaleConvergence19.INDICATOR_SUM_SUBMARTINGALE
def TELESCOPING_STEP : thm := BMartingaleConvergence19.TELESCOPING_STEP
def TELESCOPING_SUM_BOUND : thm := BMartingaleConvergence19.TELESCOPING_SUM_BOUND
def TELESCOPING_SUM_BOUND_SIMPLE : thm := BMartingaleConvergence19.TELESCOPING_SUM_BOUND_SIMPLE
def SUMMATION_BY_PARTS : thm := BMartingaleConvergence19.SUMMATION_BY_PARTS
def INDICATOR_SUM_BOUNDED : thm := BMartingaleConvergence19.INDICATOR_SUM_BOUNDED
def LIMSUP_EVENTS_IFF_SUM_UNBOUNDED : thm := BMartingaleConvergence19.LIMSUP_EVENTS_IFF_SUM_UNBOUNDED
def TELESCOPING_VARIANCE_BOUND : thm := BMartingaleConvergence19.TELESCOPING_VARIANCE_BOUND
def TELESCOPING_VARIANCE_BOUND_SIMPLE : thm := BMartingaleConvergence19.TELESCOPING_VARIANCE_BOUND_SIMPLE
def INDICATOR_SUM_COND_EXP_STEP : thm := BMartingaleConvergence19.INDICATOR_SUM_COND_EXP_STEP
def INDICATOR_SUM_COMPENSATOR_IDENTITY : thm := BMartingaleConvergence19.INDICATOR_SUM_COMPENSATOR_IDENTITY
def KRONECKER_RESCALED : thm := BMartingaleConvergence19.KRONECKER_RESCALED

-- MartingaleConvergence20
def ABEL_SUMMATION_CONVERGENCE : thm := BMartingaleConvergence20.ABEL_SUMMATION_CONVERGENCE
def DECOMPOSITION_UNBOUNDED_IFF : thm := BMartingaleConvergence20.DECOMPOSITION_UNBOUNDED_IFF
def MEASURABLE_WRT_POW2 : thm := BMartingaleConvergence20.MEASURABLE_WRT_POW2
def MEASURABLE_WRT_MUL : thm := BMartingaleConvergence20.MEASURABLE_WRT_MUL
def MWRT_AFFINE : thm := BMartingaleConvergence20.MWRT_AFFINE
def INTEGRABLE_AFFINE_IND_MUL : thm := BMartingaleConvergence20.INTEGRABLE_AFFINE_IND_MUL
def EXP_AFFINE_DECOMP : thm := BMartingaleConvergence20.EXP_AFFINE_DECOMP
def GEN_COND_EXP_TAKE_OUT_AFFINE : thm := BMartingaleConvergence20.GEN_COND_EXP_TAKE_OUT_AFFINE
def INTEGRABLE_MUL_BOUNDED : thm := BMartingaleConvergence20.INTEGRABLE_MUL_BOUNDED
def GEN_COND_EXP_TAKE_OUT_SIMPLE : thm := BMartingaleConvergence20.GEN_COND_EXP_TAKE_OUT_SIMPLE
def DYADIC_APPROX_BOUND : thm := BMartingaleConvergence20.DYADIC_APPROX_BOUND
def DYADIC_LEVEL : thm := BMartingaleConvergence20.DYADIC_LEVEL
def DYADIC_MEASURABLE : thm := BMartingaleConvergence20.DYADIC_MEASURABLE
def DYADIC_SIMPLE : thm := BMartingaleConvergence20.DYADIC_SIMPLE
def DYADIC_CONV : thm := BMartingaleConvergence20.DYADIC_CONV
def DYADIC_BOUND : thm := BMartingaleConvergence20.DYADIC_BOUND
def GEN_COND_EXP_TAKE_OUT_BOUNDED : thm := BMartingaleConvergence20.GEN_COND_EXP_TAKE_OUT_BOUNDED

-- MartingaleConvergence21
def DISCRIMINANT_NONNEG : thm := BMartingaleConvergence21.DISCRIMINANT_NONNEG
def RATIONAL_DISCRIMINANT_DENSITY : thm := BMartingaleConvergence21.RATIONAL_DISCRIMINANT_DENSITY
def RATIONAL_DISCRIMINANT : thm := BMartingaleConvergence21.RATIONAL_DISCRIMINANT
def GEN_COND_EXP_LINEAR3 : thm := BMartingaleConvergence21.GEN_COND_EXP_LINEAR3
def GEN_COND_EXP_CAUCHY_SCHWARZ : thm := BMartingaleConvergence21.GEN_COND_EXP_CAUCHY_SCHWARZ
def THREE_SLOPES : thm := BMartingaleConvergence21.THREE_SLOPES
def REAL_CONVEX_SUPPORTING_LINE : thm := BMartingaleConvergence21.REAL_CONVEX_SUPPORTING_LINE
def SUPPORTING_SLOPE : thm := BMartingaleConvergence21.SUPPORTING_SLOPE
def CONVEX_CONT_AT : thm := BMartingaleConvergence21.CONVEX_CONT_AT
def CONTINUOUS_COMPOSE_SEQ : thm := BMartingaleConvergence21.CONTINUOUS_COMPOSE_SEQ
def ABS_CONT : thm := BMartingaleConvergence21.ABS_CONT
def ABS_LIM : thm := BMartingaleConvergence21.ABS_LIM
def CONVEX_AFFINE_MINORANT_SUP : thm := BMartingaleConvergence21.CONVEX_AFFINE_MINORANT_SUP
def GEN_COND_EXP_AFFINE : thm := BMartingaleConvergence21.GEN_COND_EXP_AFFINE
def GEN_COND_EXP_JENSEN : thm := BMartingaleConvergence21.GEN_COND_EXP_JENSEN
def X2_CONVEX : thm := BMartingaleConvergence21.X2_CONVEX
def GEN_COND_EXP_L2_CONTRACTION : thm := BMartingaleConvergence21.GEN_COND_EXP_L2_CONTRACTION
def GEN_COND_EXP_JENSEN_EXP : thm := BMartingaleConvergence21.GEN_COND_EXP_JENSEN_EXP
def GEN_COND_EXP_TRIANGLE : thm := BMartingaleConvergence21.GEN_COND_EXP_TRIANGLE
def INTEGRABLE_PRODUCT_INDICATOR : thm := BMartingaleConvergence21.INTEGRABLE_PRODUCT_INDICATOR
def INTEGRABLE_ABS_INDICATOR : thm := BMartingaleConvergence21.INTEGRABLE_ABS_INDICATOR

-- MartingaleConvergence22
def EXPECTATION_ZERO_HALVING : thm := BMartingaleConvergence22.EXPECTATION_ZERO_HALVING
def POW2_SHRINK_ZERO : thm := BMartingaleConvergence22.POW2_SHRINK_ZERO
def EXPECTATION_ZERO_BOUNDED_MEASURABLE : thm := BMartingaleConvergence22.EXPECTATION_ZERO_BOUNDED_MEASURABLE
def COND_EXP_L2_CONTRACTION : thm := BMartingaleConvergence22.COND_EXP_L2_CONTRACTION
def cond_variance : thm := BMartingaleConvergence22.cond_variance

-- MartingaleConvergence23
def LAW_OF_TOTAL_VARIANCE : thm := BMartingaleConvergence23.LAW_OF_TOTAL_VARIANCE
def SHIFTED_FILTRATION : thm := BMartingaleConvergence23.SHIFTED_FILTRATION
def MEASURABLE_WRT_MAX_CONST : thm := BMartingaleConvergence23.MEASURABLE_WRT_MAX_CONST
def MEASURABLE_WRT_INV_GE_ONE : thm := BMartingaleConvergence23.MEASURABLE_WRT_INV_GE_ONE
def EXPECTATION_ABS_FROM_SQUARE : thm := BMartingaleConvergence23.EXPECTATION_ABS_FROM_SQUARE
def EXPECTATION_AE_ZERO : thm := BMartingaleConvergence23.EXPECTATION_AE_ZERO
def EXPECTATION_ZERO_AE_BOUNDED_MEASURABLE : thm := BMartingaleConvergence23.EXPECTATION_ZERO_AE_BOUNDED_MEASURABLE
def EXPECTATION_MONO_AE : thm := BMartingaleConvergence23.EXPECTATION_MONO_AE
def COND_EXP_INDICATOR_BOUNDED_AE : thm := BMartingaleConvergence23.COND_EXP_INDICATOR_BOUNDED_AE
def MEASURABLE_WRT_MIN_CONST : thm := BMartingaleConvergence23.MEASURABLE_WRT_MIN_CONST
def MARTINGALE_DIFF_ORTHOGONAL : thm := BMartingaleConvergence23.MARTINGALE_DIFF_ORTHOGONAL

-- MartingaleConvergence24
def RESCALED_MAX_MARTINGALE : thm := BMartingaleConvergence24.RESCALED_MAX_MARTINGALE
def TRUNCATED_DIFF_EXPECTATION_ZERO : thm := BMartingaleConvergence24.TRUNCATED_DIFF_EXPECTATION_ZERO

-- MartingaleConvergence25
def TRUNCATED_DIFF_SQ_BOUND : thm := BMartingaleConvergence25.TRUNCATED_DIFF_SQ_BOUND
def RANDOM_VARIABLE_DIV_POS : thm := BMartingaleConvergence25.RANDOM_VARIABLE_DIV_POS
def REAL_DIV_ABS_LE_1 : thm := BMartingaleConvergence25.REAL_DIV_ABS_LE_1
def REAL_ABS_DIV_LE : thm := BMartingaleConvergence25.REAL_ABS_DIV_LE
def EXPECTATION_SQ_ORTHOGONAL : thm := BMartingaleConvergence25.EXPECTATION_SQ_ORTHOGONAL

-- MartingaleConvergence26
def RESCALED_TRUNCATED_L2 : thm := BMartingaleConvergence26.RESCALED_TRUNCATED_L2

-- MartingaleConvergence27
def RESCALED_MAX_L2_BOUNDED : thm := BMartingaleConvergence27.RESCALED_MAX_L2_BOUNDED
def RESCALED_INDICATOR_CONVERGENCE_MAX : thm := BMartingaleConvergence27.RESCALED_INDICATOR_CONVERGENCE_MAX
def RESCALED_INDICATOR_CONVERGENCE : thm := BMartingaleConvergence27.RESCALED_INDICATOR_CONVERGENCE
def LEVY_CONDITIONAL_BOREL_CANTELLI : thm := BMartingaleConvergence27.LEVY_CONDITIONAL_BOREL_CANTELLI
def TRUNCATION_ABS_DIFF : thm := BMartingaleConvergence27.TRUNCATION_ABS_DIFF
def TRUNCATION_PRESERVES_LIMIT : thm := BMartingaleConvergence27.TRUNCATION_PRESERVES_LIMIT
def RANDOM_VARIABLE_TRUNCATION : thm := BMartingaleConvergence27.RANDOM_VARIABLE_TRUNCATION
def INTEGRABLE_TRUNCATION : thm := BMartingaleConvergence27.INTEGRABLE_TRUNCATION

-- MartingaleConvergence28
def UI_POINTWISE_L1_AE : thm := BMartingaleConvergence28.UI_POINTWISE_L1_AE
def REAL_EQ_EPSILON : thm := BMartingaleConvergence28.REAL_EQ_EPSILON
def UI_MARTINGALE_CLOSURE : thm := BMartingaleConvergence28.UI_MARTINGALE_CLOSURE

/-- `needs "Probability/martingale_convergence.ml"`: already done by importing this module. -/
def ensureMartingaleConvergence : IO Unit := pure ()

end SessionProbability.MartingaleConvergence

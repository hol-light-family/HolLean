/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/ergodic.ml                                    . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/Ergodic.lean

  The session half of the ergodic.ml translation: it supplies HolProbability.Ergodic's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/ergodic.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.Ergodic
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
import SessionProbability.Clt

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.Ergodic

/-- The core theorems ergodic.ml uses. -/
def core1 : HolProbability.Ergodic.CoreThms1 where
  ADD1 := Session.ADD1
  ADD_CLAUSES := Session.ADD_CLAUSES
  ADD_SYM := Session.ADD_SYM
  ALMOST_SURELY_SUBSET := SessionProbability.Expectation.«ALMOST_SURELY_SUBSET»
  ARITH := Session.ARITH
  BETA_THM := Session.BETA_THM
  BOUNDED_NN_EXPECTATION_GE_SIMPLE := SessionProbability.Expectation.«BOUNDED_NN_EXPECTATION_GE_SIMPLE»
  CONTRAPOS_THM := Session.CONTRAPOS_THM
  CONVERGENT_EQ_CAUCHY := SessionMultiLib.Topology.«CONVERGENT_EQ_CAUCHY»
  COUNTABLE_AS_IMAGE := SessionLibrary.Card.«COUNTABLE_AS_IMAGE»
  COUNTABLE_CROSS := SessionLibrary.Card.«COUNTABLE_CROSS»
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  COUNTABLE_RATIONAL := SessionMultiLib.Misc.«COUNTABLE_RATIONAL»
  COUNTABLE_SUBSET := SessionLibrary.Card.«COUNTABLE_SUBSET»
  CROSS := Session.CROSS
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  DIST_LIFT := SessionMultiLib.Vectors.«DIST_LIFT»
  DOMINATED_CONVERGENCE := SessionProbability.Expectation.«DOMINATED_CONVERGENCE»
  DOMINATED_CONVERGENCE_AE := SessionProbability.Expectation.«DOMINATED_CONVERGENCE_AE»
  ELEMENT_LE_SUP := Session.ELEMENT_LE_SUP
  ETA_AX := Session.ETA_AX
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EXISTS_IN_GSPEC := Session.EXISTS_IN_GSPEC
  EXISTS_IN_IMAGE := Session.EXISTS_IN_IMAGE
  EXISTS_PAIR_THM := Session.EXISTS_PAIR_THM
  EXPECTATION_ABS_BOUND := SessionProbability.Expectation.«EXPECTATION_ABS_BOUND»
  EXPECTATION_ADD := SessionProbability.Expectation.«EXPECTATION_ADD»
  EXPECTATION_CARRIER_INDICATOR := SessionProbability.Martingales.«EXPECTATION_CARRIER_INDICATOR»
  EXPECTATION_CMUL := SessionProbability.Expectation.«EXPECTATION_CMUL»
  EXPECTATION_CONST := SessionProbability.Expectation.«EXPECTATION_CONST»
  EXPECTATION_EXT := SessionProbability.Expectation.«EXPECTATION_EXT»
  EXPECTATION_INDICATOR := SessionProbability.Expectation.«EXPECTATION_INDICATOR»
  EXPECTATION_MONO := SessionProbability.Expectation.«EXPECTATION_MONO»
  EXPECTATION_NEG := SessionProbability.Expectation.«EXPECTATION_NEG»
  EXPECTATION_POS := SessionProbability.Expectation.«EXPECTATION_POS»
  EXPECTATION_SUB := SessionProbability.Expectation.«EXPECTATION_SUB»
  EXPECTATION_SUM := SessionProbability.Expectation.«EXPECTATION_SUM»
  EXTENSION := Session.EXTENSION
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_SUBSET := Session.FINITE_SUBSET
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FORALL_PAIR_THM := Session.FORALL_PAIR_THM
  FST := Session.FST
  FUN_EQ_THM := Session.FUN_EQ_THM
  GE := Session.GE
  IMAGE_EQ_EMPTY := Session.IMAGE_EQ_EMPTY
  IMP_IMP := Session.IMP_IMP
  IN := Session.IN
  INF_APPROACH := Session.INF_APPROACH
  INF_LE_ELEMENT := Session.INF_LE_ELEMENT
  INF_UNIQUE := Session.INF_UNIQUE
  INTEGRABLE_ABS := SessionProbability.Expectation.«INTEGRABLE_ABS»
  INTEGRABLE_ADD := SessionProbability.Expectation.«INTEGRABLE_ADD»
  INTEGRABLE_BOUNDED := SessionProbability.Expectation.«INTEGRABLE_BOUNDED»
  INTEGRABLE_CMUL := SessionProbability.Expectation.«INTEGRABLE_CMUL»
  INTEGRABLE_CONST := SessionProbability.Expectation.«INTEGRABLE_CONST»
  INTEGRABLE_DOMINATED := SessionProbability.Expectation.«INTEGRABLE_DOMINATED»
  INTEGRABLE_IMP_RANDOM_VARIABLE := SessionProbability.Expectation.«INTEGRABLE_IMP_RANDOM_VARIABLE»
  INTEGRABLE_INDICATOR := SessionProbability.Expectation.«INTEGRABLE_INDICATOR»
  INTEGRABLE_MAX := SessionProbability.Expectation.«INTEGRABLE_MAX»
  INTEGRABLE_MIN := SessionProbability.Expectation.«INTEGRABLE_MIN»
  INTEGRABLE_MUL_INDICATOR_FN := SessionProbability.Expectation.«INTEGRABLE_MUL_INDICATOR_FN»
  INTEGRABLE_NEG := SessionProbability.Expectation.«INTEGRABLE_NEG»
  INTEGRABLE_NEG_PART := SessionProbability.Expectation.«INTEGRABLE_NEG_PART»
  INTEGRABLE_POS_PART := SessionProbability.Expectation.«INTEGRABLE_POS_PART»
  INTEGRABLE_SUB := SessionProbability.Expectation.«INTEGRABLE_SUB»
  INTEGRABLE_SUM := SessionProbability.Expectation.«INTEGRABLE_SUM»
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_IMAGE := Session.IN_IMAGE
  IN_INTER := Session.IN_INTER
  IN_INTERS := Session.IN_INTERS
  IN_NUMSEG := Session.IN_NUMSEG
  IN_UNION := Session.IN_UNION
  IN_UNIONS := Session.IN_UNIONS
  IN_UNIV := Session.IN_UNIV
  ITER := SessionLibrary.Iter.«ITER»
  LE_0 := Session.LE_0
  LE_ADD := Session.LE_ADD
  LE_ADDR := Session.LE_ADDR
  LE_REFL := Session.LE_REFL
  LE_SUC := Session.LE_SUC
  LIFT_DROP := SessionMultiLib.Vectors.«LIFT_DROP»
  LIM_SEQUENTIALLY := SessionMultiLib.Topology.«LIM_SEQUENTIALLY»
  LT_0 := Session.LT_0
  MAX := Session.MAX
  MCT_NN_EXPECTATION := SessionProbability.Expectation.«MCT_NN_EXPECTATION»
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  MONO_EXISTS := Session.MONO_EXISTS
  NN_EXPECTATION_INTEGRABLE_BOUND := SessionProbability.Expectation.«NN_EXPECTATION_INTEGRABLE_BOUND»
  NN_EXPECTATION_LE_FROM_SIMPLE := SessionProbability.Expectation.«NN_EXPECTATION_LE_FROM_SIMPLE»
  NN_EXPECTATION_MONO := SessionProbability.Expectation.«NN_EXPECTATION_MONO»
  NONNEG_SIMPLE_FN_APPROX_CONVERGES := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_CONVERGES»
  NONNEG_SIMPLE_FN_APPROX_MONO := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_MONO»
  NONNEG_SIMPLE_FN_APPROX_NONNEG := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_NONNEG»
  NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV := SessionProbability.Expectation.«NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV»
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_SUC := Session.NOT_SUC
  NULL_EVENT_COUNTABLE_UNION := SessionProbability.Expectation.«NULL_EVENT_COUNTABLE_UNION»
  NULL_EVENT_UNION := SessionProbability.Expectation.«NULL_EVENT_UNION»
  NUM_COUNTABLE := SessionLibrary.Card.«NUM_COUNTABLE»
  PAIR_EQ := Session.PAIR_EQ
  PROB_CARRIER_IN_EVENTS := SessionProbability.Measure.«PROB_CARRIER_IN_EVENTS»
  PROB_CARRIER_NONEMPTY := SessionProbability.Expectation.«PROB_CARRIER_NONEMPTY»
  PROB_COMPL := SessionProbability.Measure.«PROB_COMPL»
  PROB_COUNTABLE_INTERS_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_INTERS_IN_EVENTS»
  PROB_COUNTABLE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_UNION_IN_EVENTS»
  PROB_DIFF_IN_EVENTS := SessionProbability.Measure.«PROB_DIFF_IN_EVENTS»
  PROB_EMPTY := SessionProbability.Measure.«PROB_EMPTY»
  PROB_EVENT_SUBSET := SessionProbability.Measure.«PROB_EVENT_SUBSET»
  PROB_INDEXED_UNION_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_UNION_IN_EVENTS»
  PROB_MONO := SessionProbability.Measure.«PROB_MONO»
  PROB_POSITIVE := SessionProbability.Measure.«PROB_POSITIVE»
  PROB_SPACE_SIGMA_ALGEBRA := SessionProbability.Measure.«PROB_SPACE_SIGMA_ALGEBRA»
  PROB_SUBADDITIVE := SessionProbability.Measure.«PROB_SUBADDITIVE»
  PROB_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_UNION_IN_EVENTS»
  RANDOM_VARIABLE_ABS := SessionProbability.Expectation.«RANDOM_VARIABLE_ABS»
  RANDOM_VARIABLE_ADD := SessionProbability.Expectation.«RANDOM_VARIABLE_ADD»
  RANDOM_VARIABLE_CONST := SessionProbability.RandomVariables.«RANDOM_VARIABLE_CONST»
  RANDOM_VARIABLE_MAX := SessionProbability.Expectation.«RANDOM_VARIABLE_MAX»
  RANDOM_VARIABLE_MIN := SessionProbability.Expectation.«RANDOM_VARIABLE_MIN»
  RANDOM_VARIABLE_NEG := SessionProbability.RandomVariables.«RANDOM_VARIABLE_NEG»
  RANDOM_VARIABLE_POW := SessionProbability.Expectation.«RANDOM_VARIABLE_POW»
  RANDOM_VARIABLE_REAL_LIMINF := SessionProbability.Expectation.«RANDOM_VARIABLE_REAL_LIMINF»
  RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED := SessionProbability.Expectation.«RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED»
  RANDOM_VARIABLE_SUB := SessionProbability.Expectation.«RANDOM_VARIABLE_SUB»
  RANDOM_VARIABLE_SUM := SessionProbability.Expectation.«RANDOM_VARIABLE_SUM»
  RATIONAL_BETWEEN := SessionLibrary.Floor.«RATIONAL_BETWEEN»
  RATIONAL_CLOSED := SessionLibrary.Floor.«RATIONAL_CLOSED»
  REALLIM_ABS := SessionMultiLib.RealAnalysis.«REALLIM_ABS»
  REALLIM_LBOUND := SessionMultiLib.RealAnalysis.«REALLIM_LBOUND»
  REALLIM_NULL_COMPARISON := SessionMultiLib.RealAnalysis.«REALLIM_NULL_COMPARISON»
  REALLIM_NULL_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_NULL_LMUL»
  REALLIM_POW := SessionMultiLib.RealAnalysis.«REALLIM_POW»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
/-- The core theorems ergodic.ml uses. -/
def core2 : HolProbability.Ergodic.CoreThms2 where
  REALLIM_SUB := SessionMultiLib.RealAnalysis.«REALLIM_SUB»
  REALLIM_UNIQUE := SessionMultiLib.RealAnalysis.«REALLIM_UNIQUE»
  REAL_ABS_ABS := Session.REAL_ABS_ABS
  REAL_ABS_INV := Session.REAL_ABS_INV
  REAL_ABS_LE := Session.REAL_ABS_LE
  REAL_ABS_MUL := Session.REAL_ABS_MUL
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_NZ := Session.REAL_ABS_NZ
  REAL_ABS_POS := Session.REAL_ABS_POS
  REAL_ABS_POW := Session.REAL_ABS_POW
  REAL_ABS_SUB := Session.REAL_ABS_SUB
  REAL_ADD_LDISTRIB := Session.REAL_ADD_LDISTRIB
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ARCH := Session.REAL_ARCH
  REAL_ARCH_INV := Session.REAL_ARCH_INV
  REAL_ARCH_INV_SUC := SessionProbability.Expectation.«REAL_ARCH_INV_SUC»
  REAL_ARCH_SIMPLE := Session.REAL_ARCH_SIMPLE
  REAL_INV_INV := Session.REAL_INV_INV
  REAL_INV_MUL := Session.REAL_INV_MUL
  REAL_LET_TRANS := Session.REAL_LET_TRANS
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_INF := Session.REAL_LE_INF
  REAL_LE_INF_SUBSET := Session.REAL_LE_INF_SUBSET
  REAL_LE_INV := Session.REAL_LE_INV
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_INV_EQ := Session.REAL_LE_INV_EQ
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_MIN := Session.REAL_LE_MIN
  REAL_LE_MUL := Session.REAL_LE_MUL
  REAL_LE_MUL2 := Session.REAL_LE_MUL2
  REAL_LE_NEG2 := Session.REAL_LE_NEG2
  REAL_LE_POW_2 := Session.REAL_LE_POW_2
  REAL_LE_RDIV_EQ := Session.REAL_LE_RDIV_EQ
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_SQUARE := Session.REAL_LE_SQUARE
  REAL_LE_SUP := Session.REAL_LE_SUP
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LIMINF_SUB_CONST := SessionProbability.Expectation.«REAL_LIMINF_SUB_CONST»
  REAL_LTE_TRANS := Session.REAL_LTE_TRANS
  REAL_LT_ADDR := Session.REAL_LT_ADDR
  REAL_LT_DIV := Session.REAL_LT_DIV
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_LT_INV2 := Session.REAL_LT_INV2
  REAL_LT_INV_EQ := Session.REAL_LT_INV_EQ
  REAL_LT_LCANCEL_IMP := Session.REAL_LT_LCANCEL_IMP
  REAL_LT_LMUL := Session.REAL_LT_LMUL
  REAL_LT_LMUL_EQ := Session.REAL_LT_LMUL_EQ
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_LT_MUL2 := Session.REAL_LT_MUL2
  REAL_LT_NEG2 := Session.REAL_LT_NEG2
  REAL_MUL_AC := Session.REAL_MUL_AC
  REAL_MUL_ASSOC := Session.REAL_MUL_ASSOC
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LINV := Session.REAL_MUL_LINV
  REAL_MUL_LZERO := Session.REAL_MUL_LZERO
  REAL_MUL_RID := Session.REAL_MUL_RID
  REAL_MUL_RINV := Session.REAL_MUL_RINV
  REAL_MUL_RNEG := Session.REAL_MUL_RNEG
  REAL_MUL_RZERO := Session.REAL_MUL_RZERO
  REAL_MUL_SYM := Session.REAL_MUL_SYM
  REAL_NEG_NEG := Session.REAL_NEG_NEG
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_NOT_LT := Session.REAL_NOT_LT
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_LE := Session.REAL_OF_NUM_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_MUL := Session.REAL_OF_NUM_MUL
  REAL_OF_NUM_SUC := Session.REAL_OF_NUM_SUC
  REAL_POS := Session.REAL_POS
  REAL_POW2_ABS := Session.REAL_POW2_ABS
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_LE2 := Session.REAL_POW_LE2
  REAL_POW_MUL := Session.REAL_POW_MUL
  REAL_SUB_LDISTRIB := Session.REAL_SUB_LDISTRIB
  REAL_SUB_LZERO := Session.REAL_SUB_LZERO
  REAL_SUB_RZERO := Session.REAL_SUB_RZERO
  REAL_SUP_BOUNDS := Session.REAL_SUP_BOUNDS
  REAL_SUP_LE := Session.REAL_SUP_LE
  REAL_SUP_LE_SUBSET := Session.REAL_SUP_LE_SUBSET
  RIGHT_IMP_FORALL_THM := Session.RIGHT_IMP_FORALL_THM
  RV_LE_EVENT := SessionProbability.MartingaleConvergence.«RV_LE_EVENT»
  SIGMA_ALGEBRA_COMPL := SessionProbability.Measure.«SIGMA_ALGEBRA_COMPL»
  SIGMA_ALGEBRA_DIFF := SessionProbability.Measure.«SIGMA_ALGEBRA_DIFF»
  SIGMA_ALGEBRA_INTER := SessionProbability.Measure.«SIGMA_ALGEBRA_INTER»
  SIGMA_ALGEBRA_UNION_COUNTABLE := SessionProbability.Measure.«SIGMA_ALGEBRA_UNION_COUNTABLE»
  SIMPLE_MCT_NN_EXPECTATION := SessionProbability.Expectation.«SIMPLE_MCT_NN_EXPECTATION»
  SKOLEM_THM := Session.SKOLEM_THM
  SND := Session.SND
  SUBSET := Session.SUBSET
  SUBSET_ANTISYM := Session.SUBSET_ANTISYM
  SUBSET_TRANS := Session.SUBSET_TRANS
  SUB_0 := Session.SUB_0
  SUM_ABS_LE := Session.SUM_ABS_LE
  SUM_ABS_NUMSEG := Session.SUM_ABS_NUMSEG
  SUM_ADD_NUMSEG := Session.SUM_ADD_NUMSEG
  SUM_CLAUSES_LEFT := Session.SUM_CLAUSES_LEFT
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_CONST_NUMSEG := Session.SUM_CONST_NUMSEG
  SUM_EQ := Session.SUM_EQ
  SUM_EQ_NUMSEG := Session.SUM_EQ_NUMSEG
  SUM_LE_NUMSEG := Session.SUM_LE_NUMSEG
  SUM_LMUL := Session.SUM_LMUL
  SUM_NEG := Session.SUM_NEG
  SUM_OFFSET := Session.SUM_OFFSET
  SUM_POS_LE_NUMSEG := Session.SUM_POS_LE_NUMSEG
  SUM_RMUL := Session.SUM_RMUL
  SUM_SING_NUMSEG := Session.SUM_SING_NUMSEG
  SUM_SUB_NUMSEG := Session.SUM_SUB_NUMSEG
  SUM_SUPERSET := Session.SUM_SUPERSET
  SUP_APPROACH := Session.SUP_APPROACH
  SUP_FINITE := Session.SUP_FINITE
  SUP_UNIQUE := Session.SUP_UNIQUE
  TRANSITIVE_STEPWISE_LE := Session.TRANSITIVE_STEPWISE_LE
  TRIVIAL_LIMIT_SEQUENTIALLY := SessionMultiLib.Metric.«TRIVIAL_LIMIT_SEQUENTIALLY»
  UNIV_NOT_EMPTY := Session.UNIV_NOT_EMPTY
  almost_surely := SessionProbability.Expectation.«almost_surely»
  cauchy := SessionMultiLib.Topology.«cauchy»
  expectation := SessionProbability.Expectation.«expectation»
  indicator_fn := SessionProbability.RandomVariables.«indicator_fn»
  integrable := SessionProbability.Expectation.«integrable»
  null_event := SessionProbability.Expectation.«null_event»
  prob_carrier := SessionProbability.Measure.«prob_carrier»
  random_variable := SessionProbability.RandomVariables.«random_variable»
  real_div := Session.real_div
  real_ge := Session.real_ge
  real_gt := Session.real_gt
  real_liminf := SessionProbability.Expectation.«real_liminf»
  real_limsup := SessionProbability.Expectation.«real_limsup»
  real_sub := Session.real_sub
  sigma_algebra := SessionProbability.Measure.«sigma_algebra»
  simple_expectation := SessionProbability.Expectation.«simple_expectation»
  simple_rv := SessionProbability.Expectation.«simple_rv»
  sub_sigma_algebra := SessionProbability.Martingales.«sub_sigma_algebra»
  tendsto_real := SessionMultiLib.RealAnalysis.«tendsto_real»

/-- What ergodic.ml uses from Session. -/
def deps : HolProbability.Ergodic.ErgodicDeps where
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
  core1 := core1
  core2 := core2

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in ergodic.ml order. -/
initialize BErgodic01 : HolProbability.Ergodic.Ergodic01 ←
  ioB "setupErgodic01" (HolProbability.Ergodic.setupErgodic01 deps).run
initialize BErgodic02 : HolProbability.Ergodic.Ergodic02 ←
  ioB "setupErgodic02" (HolProbability.Ergodic.setupErgodic02 deps BErgodic01).run
initialize BErgodic03 : HolProbability.Ergodic.Ergodic03 ←
  ioB "setupErgodic03" (HolProbability.Ergodic.setupErgodic03 deps BErgodic01 BErgodic02).run
initialize BErgodic04 : HolProbability.Ergodic.Ergodic04 ←
  ioB "setupErgodic04" (HolProbability.Ergodic.setupErgodic04 deps BErgodic01 BErgodic02 BErgodic03).run
initialize BErgodic05 : HolProbability.Ergodic.Ergodic05 ←
  ioB "setupErgodic05" (HolProbability.Ergodic.setupErgodic05 deps BErgodic01 BErgodic02 BErgodic03).run
initialize BErgodic06 : HolProbability.Ergodic.Ergodic06 ←
  ioB "setupErgodic06" (HolProbability.Ergodic.setupErgodic06 deps BErgodic01 BErgodic02 BErgodic04 BErgodic05).run
initialize BErgodic07 : HolProbability.Ergodic.Ergodic07 ←
  ioB "setupErgodic07" (HolProbability.Ergodic.setupErgodic07 deps BErgodic01 BErgodic02 BErgodic04 BErgodic06).run
initialize BErgodic08 : HolProbability.Ergodic.Ergodic08 ←
  ioB "setupErgodic08" (HolProbability.Ergodic.setupErgodic08 deps BErgodic01 BErgodic04 BErgodic07).run

-- Ergodic01
def ITER_ADD : thm := BErgodic01.ITER_ADD
def ITER_1 : thm := BErgodic01.ITER_1
def REAL_LE_EPSILON : thm := BErgodic01.REAL_LE_EPSILON
def measure_preserving : thm := BErgodic01.measure_preserving
def invariant_event : thm := BErgodic01.invariant_event
def ergodic : thm := BErgodic01.ergodic
def MEASURE_PRESERVING_CARRIER : thm := BErgodic01.MEASURE_PRESERVING_CARRIER
def MEASURE_PRESERVING_EVENTS : thm := BErgodic01.MEASURE_PRESERVING_EVENTS
def MEASURE_PRESERVING_PROB : thm := BErgodic01.MEASURE_PRESERVING_PROB
def MEASURE_PRESERVING_ITER : thm := BErgodic01.MEASURE_PRESERVING_ITER
def RANDOM_VARIABLE_COMP_MP : thm := BErgodic01.RANDOM_VARIABLE_COMP_MP
def RANDOM_VARIABLE_ITER_COMP_MP : thm := BErgodic01.RANDOM_VARIABLE_ITER_COMP_MP
def RV_STRICT_INEQ_EVENT : thm := BErgodic01.RV_STRICT_INEQ_EVENT
def RV_LEVEL_SET_EVENT : thm := BErgodic01.RV_LEVEL_SET_EVENT
def SIMPLE_EXPECTATION_COMP_PRESERVED : thm := BErgodic01.SIMPLE_EXPECTATION_COMP_PRESERVED
def SIMPLE_RV_COMP_MP : thm := BErgodic01.SIMPLE_RV_COMP_MP
def NN_EXPECTATION_COMP_PRESERVED_BOUNDED : thm := BErgodic01.NN_EXPECTATION_COMP_PRESERVED_BOUNDED
def NN_EXPECTATION_COMP_PRESERVED : thm := BErgodic01.NN_EXPECTATION_COMP_PRESERVED
def INTEGRABLE_COMP_MP : thm := BErgodic01.INTEGRABLE_COMP_MP
def EXPECTATION_COMP_PRESERVED : thm := BErgodic01.EXPECTATION_COMP_PRESERVED
def EXPECTATION_ITER_COMP_PRESERVED : thm := BErgodic01.EXPECTATION_ITER_COMP_PRESERVED
def ERGODIC_SUM_INTEGRABLE : thm := BErgodic01.ERGODIC_SUM_INTEGRABLE
def ERGODIC_SUM_EXPECTATION : thm := BErgodic01.ERGODIC_SUM_EXPECTATION
def ERGODIC_AVG_INTEGRABLE : thm := BErgodic01.ERGODIC_AVG_INTEGRABLE
def ERGODIC_AVG_EXPECTATION : thm := BErgodic01.ERGODIC_AVG_EXPECTATION
def INVARIANT_EVENTS_SUB_SIGMA_ALGEBRA : thm := BErgodic01.INVARIANT_EVENTS_SUB_SIGMA_ALGEBRA
def ergodic_maxsum : thm := BErgodic01.ergodic_maxsum
def ERGODIC_MAXSUM_POS : thm := BErgodic01.ERGODIC_MAXSUM_POS

-- Ergodic02
def ERGODIC_SUM_SHIFT : thm := BErgodic02.ERGODIC_SUM_SHIFT
def ERGODIC_MAXSUM_MONO : thm := BErgodic02.ERGODIC_MAXSUM_MONO
def ERGODIC_MAXSUM_GE_SUM : thm := BErgodic02.ERGODIC_MAXSUM_GE_SUM
def ERGODIC_MAXSUM_KEY_INEQ : thm := BErgodic02.ERGODIC_MAXSUM_KEY_INEQ
def ERGODIC_MAXSUM_RV : thm := BErgodic02.ERGODIC_MAXSUM_RV
def ERGODIC_MAXSUM_INTEGRABLE : thm := BErgodic02.ERGODIC_MAXSUM_INTEGRABLE
def ERGODIC_MAXSUM_POS_EVENT : thm := BErgodic02.ERGODIC_MAXSUM_POS_EVENT
def MAXIMAL_ERGODIC_LEMMA : thm := BErgodic02.MAXIMAL_ERGODIC_LEMMA
def MAXIMAL_ERGODIC_INFINITE : thm := BErgodic02.MAXIMAL_ERGODIC_INFINITE
def ITER_IN_INVARIANT : thm := BErgodic02.ITER_IN_INVARIANT
def MEL_INVARIANT_SET : thm := BErgodic02.MEL_INVARIANT_SET
def REAL_LIMSUP_GT_EXISTS_BOUNDED : thm := BErgodic02.REAL_LIMSUP_GT_EXISTS_BOUNDED
def REAL_LIMINF_LT_EXISTS_BOUNDED : thm := BErgodic02.REAL_LIMINF_LT_EXISTS_BOUNDED
def AVG_GT_IMP_SUM_POS : thm := BErgodic02.AVG_GT_IMP_SUM_POS
def AVG_LT_IMP_SUM_POS : thm := BErgodic02.AVG_LT_IMP_SUM_POS
def ERGODIC_AVG_BOUNDED : thm := BErgodic02.ERGODIC_AVG_BOUNDED
def AVG_SHIFT_DIFF : thm := BErgodic02.AVG_SHIFT_DIFF
def ERGODIC_OSCILLATION_MEASURABLE : thm := BErgodic02.ERGODIC_OSCILLATION_MEASURABLE
def ARCHIMEDEAN_INV_BOUND : thm := BErgodic02.ARCHIMEDEAN_INV_BOUND
def INF_PERTURB_BOUND : thm := BErgodic02.INF_PERTURB_BOUND
def INF_SUBSET_LE : thm := BErgodic02.INF_SUBSET_LE
def SUP_PERTURB_BOUND : thm := BErgodic02.SUP_PERTURB_BOUND
def SUP_SUBSET_GE : thm := BErgodic02.SUP_SUBSET_GE

-- Ergodic03
def REAL_LIMSUP_LE_SUP' : thm := BErgodic03.REAL_LIMSUP_LE_SUP'
def REAL_LIMINF_LE_PERTURB : thm := BErgodic03.REAL_LIMINF_LE_PERTURB
def REAL_LIMINF_PERTURB_NULL : thm := BErgodic03.REAL_LIMINF_PERTURB_NULL
def REAL_LIMSUP_LE_PERTURB : thm := BErgodic03.REAL_LIMSUP_LE_PERTURB
def REAL_LIMSUP_PERTURB_NULL : thm := BErgodic03.REAL_LIMSUP_PERTURB_NULL
def ERGODIC_AVG_DIFF_BOUND : thm := BErgodic03.ERGODIC_AVG_DIFF_BOUND
def ERGODIC_LIMSUP_SHIFT : thm := BErgodic03.ERGODIC_LIMSUP_SHIFT
def ERGODIC_LIMINF_SHIFT : thm := BErgodic03.ERGODIC_LIMINF_SHIFT
def ERGODIC_OSCILLATION_INVARIANT : thm := BErgodic03.ERGODIC_OSCILLATION_INVARIANT
def ERGODIC_OSCILLATION_NULL : thm := BErgodic03.ERGODIC_OSCILLATION_NULL
def BOUNDED_LIMSUP_LIMINF_CONVERGE : thm := BErgodic03.BOUNDED_LIMSUP_LIMINF_CONVERGE
def REAL_LIMINF_LE_LIMSUP_ABS : thm := BErgodic03.REAL_LIMINF_LE_LIMSUP_ABS

-- Ergodic04
def BIRKHOFF_ERGODIC_THEOREM_BOUNDED : thm := BErgodic04.BIRKHOFF_ERGODIC_THEOREM_BOUNDED
def WIENER_MAXIMAL_INEQUALITY : thm := BErgodic04.WIENER_MAXIMAL_INEQUALITY
def ERGODIC_TRUNCATION_INTEGRABLE : thm := BErgodic04.ERGODIC_TRUNCATION_INTEGRABLE
def ERGODIC_TRUNCATION_ABS_BOUND : thm := BErgodic04.ERGODIC_TRUNCATION_ABS_BOUND
def ERGODIC_TRUNCATION_POINTWISE : thm := BErgodic04.ERGODIC_TRUNCATION_POINTWISE
def ERGODIC_TRUNCATION_L1 : thm := BErgodic04.ERGODIC_TRUNCATION_L1
def AVG_GT_IMP_MAXSUM_POS : thm := BErgodic04.AVG_GT_IMP_MAXSUM_POS
def BIRKHOFF_OSCILLATION_CONTAINMENT : thm := BErgodic04.BIRKHOFF_OSCILLATION_CONTAINMENT
def NOT_CONVERGENT_OSCILLATION : thm := BErgodic04.NOT_CONVERGENT_OSCILLATION
def BIRKHOFF_ERGODIC_THEOREM : thm := BErgodic04.BIRKHOFF_ERGODIC_THEOREM

-- Ergodic05
def BIRKHOFF_LIMIT_INVARIANT : thm := BErgodic05.BIRKHOFF_LIMIT_INVARIANT
def ERGODIC_LIMSUP_NULL : thm := BErgodic05.ERGODIC_LIMSUP_NULL
def REAL_LIMSUP_NEG : thm := BErgodic05.REAL_LIMSUP_NEG
def ERGODIC_LIMINF_NULL : thm := BErgodic05.ERGODIC_LIMINF_NULL
def BIRKHOFF_ERGODIC_BOUNDED : thm := BErgodic05.BIRKHOFF_ERGODIC_BOUNDED

-- Ergodic06
def BIRKHOFF_ERGODIC : thm := BErgodic06.BIRKHOFF_ERGODIC
def BIRKHOFF_ERGODIC_BOUNDED_L1 : thm := BErgodic06.BIRKHOFF_ERGODIC_BOUNDED_L1

-- Ergodic07
def BIRKHOFF_ERGODIC_L1 : thm := BErgodic07.BIRKHOFF_ERGODIC_L1
def IID_SLLN_VIA_BIRKHOFF : thm := BErgodic07.IID_SLLN_VIA_BIRKHOFF
def IID_SLLN_L1_VIA_BIRKHOFF : thm := BErgodic07.IID_SLLN_L1_VIA_BIRKHOFF
def INTEGRABLE_BOUNDED_POW2 : thm := BErgodic07.INTEGRABLE_BOUNDED_POW2
def MEAN_ERGODIC_BOUNDED : thm := BErgodic07.MEAN_ERGODIC_BOUNDED
def SUM_SQUARE_CAUCHY_SCHWARZ : thm := BErgodic07.SUM_SQUARE_CAUCHY_SCHWARZ
def ERGODIC_AVG_VARIANCE_BOUND : thm := BErgodic07.ERGODIC_AVG_VARIANCE_BOUND
def TRUNCATION_L2_CONVERGENCE : thm := BErgodic07.TRUNCATION_L2_CONVERGENCE

-- Ergodic08
def ERGODIC_AVG_INTEGRABLE_POW2 : thm := BErgodic08.ERGODIC_AVG_INTEGRABLE_POW2
def SQ_SUM_BOUND : thm := BErgodic08.SQ_SUM_BOUND
def MEAN_ERGODIC_THEOREM : thm := BErgodic08.MEAN_ERGODIC_THEOREM

/-- `needs "Probability/ergodic.ml"`: already done by importing this module. -/
def ensureErgodic : IO Unit := pure ()

end SessionProbability.Ergodic

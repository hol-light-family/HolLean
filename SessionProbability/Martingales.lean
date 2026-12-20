/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/martingales.ml                                . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/Martingales.lean

  The session half of the martingales.ml translation: it supplies HolProbability.Martingales's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/martingales.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.Martingales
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

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.Martingales

/-- The core theorems martingales.ml uses. -/
def core1 : HolProbability.Martingales.CoreThms1 where
  ADD_CLAUSES := Session.ADD_CLAUSES
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  DISJOINT := Session.DISJOINT
  EQ_IMP := Session.EQ_IMP
  ETA_AX := Session.ETA_AX
  EXPECTATION_ADD := SessionProbability.Expectation.«EXPECTATION_ADD»
  EXPECTATION_EXT := SessionProbability.Expectation.«EXPECTATION_EXT»
  EXPECTATION_SIMPLE_AGREE := SessionProbability.Expectation.«EXPECTATION_SIMPLE_AGREE»
  EXPECTATION_SUB := SessionProbability.Expectation.«EXPECTATION_SUB»
  EXTENSION := Session.EXTENSION
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_SING := Session.FINITE_SING
  FINITE_SUBSET := Session.FINITE_SUBSET
  FUN_EQ_THM := Session.FUN_EQ_THM
  GT := Session.GT
  IMP_IMP := Session.IMP_IMP
  INTEGRABLE_ABS := SessionProbability.Expectation.«INTEGRABLE_ABS»
  INTEGRABLE_ADD := SessionProbability.Expectation.«INTEGRABLE_ADD»
  INTEGRABLE_DOMINATED := SessionProbability.Expectation.«INTEGRABLE_DOMINATED»
  INTEGRABLE_MUL_INDICATOR_FN := SessionProbability.Expectation.«INTEGRABLE_MUL_INDICATOR_FN»
  INTEGRABLE_SIMPLE := SessionProbability.Expectation.«INTEGRABLE_SIMPLE»
  INTEGRABLE_SUB := SessionProbability.Expectation.«INTEGRABLE_SUB»
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_INTER := Session.IN_INTER
  IN_NUMSEG := Session.IN_NUMSEG
  IN_UNION := Session.IN_UNION
  IN_UNIV := Session.IN_UNIV
  LE := Session.LE
  LE_0 := Session.LE_0
  LE_ADD := Session.LE_ADD
  LE_CASES := Session.LE_CASES
  LE_REFL := Session.LE_REFL
  MIN := Session.MIN
  NN_EXPECTATION_EXT := SessionProbability.Expectation.«NN_EXPECTATION_EXT»
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_LE := Session.NOT_LE
  NUM_COUNTABLE := SessionLibrary.Card.«NUM_COUNTABLE»
  OPEN_HALFLINE_AS_UNION := SessionProbability.Expectation.«OPEN_HALFLINE_AS_UNION»
  PROB_ADDITIVE := SessionProbability.Measure.«PROB_ADDITIVE»
  PROB_CARRIER_IN_EVENTS := SessionProbability.Measure.«PROB_CARRIER_IN_EVENTS»
  PROB_DIFF_IN_EVENTS := SessionProbability.Measure.«PROB_DIFF_IN_EVENTS»
  PROB_INTER_IN_EVENTS := SessionProbability.Measure.«PROB_INTER_IN_EVENTS»
  PROB_SPACE := SessionProbability.Measure.«PROB_SPACE»
  PROB_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_UNION_IN_EVENTS»
  REAL_ADD_LDISTRIB := Session.REAL_ADD_LDISTRIB
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_MUL_RID := Session.REAL_MUL_RID
  REAL_MUL_RZERO := Session.REAL_MUL_RZERO
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_OF_NUM_SUC := Session.REAL_OF_NUM_SUC
  REAL_SUB_LE := Session.REAL_SUB_LE
  REAL_SUB_REFL := Session.REAL_SUB_REFL
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  RIGHT_IMP_FORALL_THM := Session.RIGHT_IMP_FORALL_THM
  RV_PREIMAGE_GE := SessionProbability.RandomVariables.«RV_PREIMAGE_GE»
  SIGMA_ALGEBRA_CARRIER := SessionProbability.Measure.«SIGMA_ALGEBRA_CARRIER»
  SIGMA_ALGEBRA_COMPL := SessionProbability.Measure.«SIGMA_ALGEBRA_COMPL»
  SIGMA_ALGEBRA_DIFF := SessionProbability.Measure.«SIGMA_ALGEBRA_DIFF»
  SIGMA_ALGEBRA_EMPTY := SessionProbability.Measure.«SIGMA_ALGEBRA_EMPTY»
  SIGMA_ALGEBRA_INTER := SessionProbability.Measure.«SIGMA_ALGEBRA_INTER»
  SIGMA_ALGEBRA_UNION := SessionProbability.Measure.«SIGMA_ALGEBRA_UNION»
  SIGMA_ALGEBRA_UNION_COUNTABLE := SessionProbability.Measure.«SIGMA_ALGEBRA_UNION_COUNTABLE»
  SIMPLE_EXPECTATION_ADD := SessionProbability.Expectation.«SIMPLE_EXPECTATION_ADD»
  SIMPLE_EXPECTATION_CMUL := SessionProbability.Expectation.«SIMPLE_EXPECTATION_CMUL»
  SIMPLE_EXPECTATION_EXT := SessionProbability.Expectation.«SIMPLE_EXPECTATION_EXT»
  SIMPLE_EXPECTATION_INDICATOR := SessionProbability.Expectation.«SIMPLE_EXPECTATION_INDICATOR»
  SIMPLE_EXPECTATION_MONO := SessionProbability.Expectation.«SIMPLE_EXPECTATION_MONO»
  SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER := SessionProbability.Expectation.«SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER»
  SIMPLE_EXPECTATION_SUB := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUB»
  SIMPLE_EXPECTATION_SUM_NUMSEG := SessionProbability.Expectation.«SIMPLE_EXPECTATION_SUM_NUMSEG»
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SIMPLE_RV_ADD := SessionProbability.Expectation.«SIMPLE_RV_ADD»
  SIMPLE_RV_CONST := SessionProbability.Expectation.«SIMPLE_RV_CONST»
  SIMPLE_RV_INDICATOR := SessionProbability.Expectation.«SIMPLE_RV_INDICATOR»
  SIMPLE_RV_MUL := SessionProbability.Expectation.«SIMPLE_RV_MUL»
  SIMPLE_RV_SUB := SessionProbability.Expectation.«SIMPLE_RV_SUB»
  SUBSET := Session.SUBSET
  SUB_0 := Session.SUB_0
  SUM_CONST_NUMSEG := Session.SUM_CONST_NUMSEG
  SUM_EQ := Session.SUM_EQ
  SUM_EQ_0 := Session.SUM_EQ_0
  SUM_LMUL := Session.SUM_LMUL
  SUM_UNION := Session.SUM_UNION
  expectation := SessionProbability.Expectation.«expectation»
  indicator_fn := SessionProbability.RandomVariables.«indicator_fn»
  num_CASES := Session.num_CASES
  random_variable := SessionProbability.RandomVariables.«random_variable»
  real_ge := Session.real_ge
  real_max := Session.real_max
  sigma_algebra := SessionProbability.Measure.«sigma_algebra»
  simple_rv := SessionProbability.Expectation.«simple_rv»

/-- What martingales.ml uses from Session. -/
def deps : HolProbability.Martingales.MartingalesDeps where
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
  ETA_CONV t := pure (Session.ETA_CONV t)
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in martingales.ml order. -/
initialize BMartingales01 : HolProbability.Martingales.Martingales01 ←
  ioB "setupMartingales01" (HolProbability.Martingales.setupMartingales01 deps).run
initialize BMartingales02 : HolProbability.Martingales.Martingales02 ←
  ioB "setupMartingales02" (HolProbability.Martingales.setupMartingales02 deps BMartingales01).run
initialize BMartingales03 : HolProbability.Martingales.Martingales03 ←
  ioB "setupMartingales03" (HolProbability.Martingales.setupMartingales03 deps BMartingales01 BMartingales02).run
initialize BMartingales04 : HolProbability.Martingales.Martingales04 ←
  ioB "setupMartingales04" (HolProbability.Martingales.setupMartingales04 deps BMartingales01 BMartingales03).run

-- Martingales01
def sub_sigma_algebra : thm := BMartingales01.sub_sigma_algebra
def SUB_SIGMA_ALGEBRA_CARRIER_IN : thm := BMartingales01.SUB_SIGMA_ALGEBRA_CARRIER_IN
def SUB_SIGMA_ALGEBRA_IN_EVENTS : thm := BMartingales01.SUB_SIGMA_ALGEBRA_IN_EVENTS
def measurable_wrt : thm := BMartingales01.measurable_wrt
def MEASURABLE_WRT_IMP_RV : thm := BMartingales01.MEASURABLE_WRT_IMP_RV
def MEASURABLE_WRT_EVENTS : thm := BMartingales01.MEASURABLE_WRT_EVENTS
def MEASURABLE_WRT_CONST : thm := BMartingales01.MEASURABLE_WRT_CONST
def simple_rv_wrt : thm := BMartingales01.simple_rv_wrt
def SIMPLE_RV_WRT_IMP_SIMPLE_RV : thm := BMartingales01.SIMPLE_RV_WRT_IMP_SIMPLE_RV
def SUB_SIGMA_ALGEBRA_INTER : thm := BMartingales01.SUB_SIGMA_ALGEBRA_INTER
def SUB_SIGMA_ALGEBRA_UNION : thm := BMartingales01.SUB_SIGMA_ALGEBRA_UNION
def SUB_SIGMA_ALGEBRA_DIFF : thm := BMartingales01.SUB_SIGMA_ALGEBRA_DIFF
def SUB_SIGMA_ALGEBRA_COMPL : thm := BMartingales01.SUB_SIGMA_ALGEBRA_COMPL
def filtration : thm := BMartingales01.filtration
def adapted : thm := BMartingales01.adapted
def simple_adapted : thm := BMartingales01.simple_adapted
def natural_filtration : thm := BMartingales01.natural_filtration
def simple_martingale : thm := BMartingales01.simple_martingale
def simple_submartingale : thm := BMartingales01.simple_submartingale
def simple_supermartingale : thm := BMartingales01.simple_supermartingale
def SIMPLE_MARTINGALE_IMP_SUBMARTINGALE : thm := BMartingales01.SIMPLE_MARTINGALE_IMP_SUBMARTINGALE
def SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE : thm := BMartingales01.SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE
def SIMPLE_MARTINGALE_SUB_SUPER : thm := BMartingales01.SIMPLE_MARTINGALE_SUB_SUPER
def FILTRATION_MONO : thm := BMartingales01.FILTRATION_MONO
def SIMPLE_MARTINGALE_CONST : thm := BMartingales01.SIMPLE_MARTINGALE_CONST
def stopping_time : thm := BMartingales01.stopping_time
def bounded_stopping_time : thm := BMartingales01.bounded_stopping_time
def SIMPLE_MARTINGALE_EXPECTATION_CONST : thm := BMartingales01.SIMPLE_MARTINGALE_EXPECTATION_CONST
def SIMPLE_SUBMARTINGALE_EXPECTATION_MONO : thm := BMartingales01.SIMPLE_SUBMARTINGALE_EXPECTATION_MONO
def SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO : thm := BMartingales01.SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO
def SIMPLE_SUBMARTINGALE_EXPECTATION_INCREASING : thm := BMartingales01.SIMPLE_SUBMARTINGALE_EXPECTATION_INCREASING
def SIMPLE_SUPERMARTINGALE_EXPECTATION_DECREASING : thm := BMartingales01.SIMPLE_SUPERMARTINGALE_EXPECTATION_DECREASING
def SIMPLE_MARTINGALE_COND_EXP : thm := BMartingales01.SIMPLE_MARTINGALE_COND_EXP
def martingale_transform : thm := BMartingales01.martingale_transform
def predictable : thm := BMartingales01.predictable
def stopped_process : thm := BMartingales01.stopped_process
def STOPPING_TIME_INDICATOR_PREDICTABLE : thm := BMartingales01.STOPPING_TIME_INDICATOR_PREDICTABLE
def STOPPED_PROCESS_ZERO : thm := BMartingales01.STOPPED_PROCESS_ZERO
def STOPPED_PROCESS_INCREMENT : thm := BMartingales01.STOPPED_PROCESS_INCREMENT
def SIMPLE_RV_STOPPING_TIME_INDICATOR : thm := BMartingales01.SIMPLE_RV_STOPPING_TIME_INDICATOR
def SIMPLE_RV_EXT : thm := BMartingales01.SIMPLE_RV_EXT
def SIMPLE_RV_STOPPED_PROCESS : thm := BMartingales01.SIMPLE_RV_STOPPED_PROCESS
def SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED : thm := BMartingales01.SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED
def SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE : thm := BMartingales01.SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE

-- Martingales02
def SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE : thm := BMartingales02.SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE
def MEASURABLE_WRT_MONO : thm := BMartingales02.MEASURABLE_WRT_MONO
def MEASURABLE_WRT_IF : thm := BMartingales02.MEASURABLE_WRT_IF
def INDICATOR_FN_INTER : thm := BMartingales02.INDICATOR_FN_INTER
def MEASURABLE_WRT_EQ_ON_CARRIER : thm := BMartingales02.MEASURABLE_WRT_EQ_ON_CARRIER
def STOPPED_PROCESS_MEASURABLE_WRT : thm := BMartingales02.STOPPED_PROCESS_MEASURABLE_WRT
def SIMPLE_ADAPTED_STOPPED_PROCESS : thm := BMartingales02.SIMPLE_ADAPTED_STOPPED_PROCESS
def SIMPLE_SUBMARTINGALE_STOPPED_PROCESS : thm := BMartingales02.SIMPLE_SUBMARTINGALE_STOPPED_PROCESS
def SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS : thm := BMartingales02.SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS
def SIMPLE_MARTINGALE_STOPPED_PROCESS : thm := BMartingales02.SIMPLE_MARTINGALE_STOPPED_PROCESS
def SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING : thm := BMartingales02.SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING
def running_max : thm := BMartingales02.running_max
def REAL_MAX_GE : thm := BMartingales02.REAL_MAX_GE
def MEASURABLE_WRT_GE : thm := BMartingales02.MEASURABLE_WRT_GE
def RUNNING_MAX_EXCEEDS_IN_FILTRATION : thm := BMartingales02.RUNNING_MAX_EXCEEDS_IN_FILTRATION
def INDICATOR_FN_DISJOINT_UNION : thm := BMartingales02.INDICATOR_FN_DISJOINT_UNION

-- Martingales03
def SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG : thm := BMartingales03.SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG
def DOOB_MAXIMAL_INEQUALITY : thm := BMartingales03.DOOB_MAXIMAL_INEQUALITY
def SIMPLE_DOOB_OPTIONAL_STOPPING : thm := BMartingales03.SIMPLE_DOOB_OPTIONAL_STOPPING
def DOOB_MAXIMAL_INEQUALITY_GENERAL : thm := BMartingales03.DOOB_MAXIMAL_INEQUALITY_GENERAL
def STOPPING_TIME_GT_IN_FF : thm := BMartingales03.STOPPING_TIME_GT_IN_FF
def SIMPLE_RV_EQ_ON_CARRIER : thm := BMartingales03.SIMPLE_RV_EQ_ON_CARRIER
def SUM_RANDOM_INDEX : thm := BMartingales03.SUM_RANDOM_INDEX
def STOPPING_TIME_GE_EVENT : thm := BMartingales03.STOPPING_TIME_GE_EVENT
def STOPPING_TIME_SUC_GE_IN_FF : thm := BMartingales03.STOPPING_TIME_SUC_GE_IN_FF
def WALD_TERM_EXPECTATION : thm := BMartingales03.WALD_TERM_EXPECTATION
def INDICATOR_SUM_STOPPING_TIME : thm := BMartingales03.INDICATOR_SUM_STOPPING_TIME
def WALD_EQUATION : thm := BMartingales03.WALD_EQUATION
def decreasing_filtration : thm := BMartingales03.decreasing_filtration
def simple_backward_martingale : thm := BMartingales03.simple_backward_martingale
def martingale : thm := BMartingales03.martingale
def submartingale : thm := BMartingales03.submartingale
def supermartingale : thm := BMartingales03.supermartingale
def backward_martingale : thm := BMartingales03.backward_martingale
def EXPECTATION_CARRIER_INDICATOR : thm := BMartingales03.EXPECTATION_CARRIER_INDICATOR
def SIMPLE_IMP_MARTINGALE : thm := BMartingales03.SIMPLE_IMP_MARTINGALE
def SIMPLE_IMP_SUBMARTINGALE : thm := BMartingales03.SIMPLE_IMP_SUBMARTINGALE
def SIMPLE_IMP_SUPERMARTINGALE : thm := BMartingales03.SIMPLE_IMP_SUPERMARTINGALE
def SIMPLE_IMP_BACKWARD_MARTINGALE : thm := BMartingales03.SIMPLE_IMP_BACKWARD_MARTINGALE
def MARTINGALE_IMP_SUBMARTINGALE : thm := BMartingales03.MARTINGALE_IMP_SUBMARTINGALE
def MARTINGALE_IMP_SUPERMARTINGALE : thm := BMartingales03.MARTINGALE_IMP_SUPERMARTINGALE
def MARTINGALE_SUB_SUPER : thm := BMartingales03.MARTINGALE_SUB_SUPER
def SUBMARTINGALE_EXPECTATION_MONO : thm := BMartingales03.SUBMARTINGALE_EXPECTATION_MONO
def SUBMARTINGALE_EXPECTATION_INCREASING : thm := BMartingales03.SUBMARTINGALE_EXPECTATION_INCREASING
def SUPERMARTINGALE_EXPECTATION_MONO : thm := BMartingales03.SUPERMARTINGALE_EXPECTATION_MONO

-- Martingales04
def SUPERMARTINGALE_EXPECTATION_DECREASING : thm := BMartingales04.SUPERMARTINGALE_EXPECTATION_DECREASING
def MARTINGALE_EXPECTATION_CONST : thm := BMartingales04.MARTINGALE_EXPECTATION_CONST
def MARTINGALE_CONST : thm := BMartingales04.MARTINGALE_CONST
def RANDOM_VARIABLE_STOPPED_PROCESS : thm := BMartingales04.RANDOM_VARIABLE_STOPPED_PROCESS
def INTEGRABLE_STOPPED_PROCESS : thm := BMartingales04.INTEGRABLE_STOPPED_PROCESS
def DOOB_OPTIONAL_STOPPING : thm := BMartingales04.DOOB_OPTIONAL_STOPPING
def SUBMARTINGALE_OPTIONAL_STOPPING_GE : thm := BMartingales04.SUBMARTINGALE_OPTIONAL_STOPPING_GE
def SUPERMARTINGALE_OPTIONAL_STOPPING_LE : thm := BMartingales04.SUPERMARTINGALE_OPTIONAL_STOPPING_LE
def SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE_GENERAL : thm := BMartingales04.SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE_GENERAL
def SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE_GENERAL : thm := BMartingales04.SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE_GENERAL
def MARTINGALE_TOWER : thm := BMartingales04.MARTINGALE_TOWER
def SUBMARTINGALE_TOWER : thm := BMartingales04.SUBMARTINGALE_TOWER
def SUPERMARTINGALE_TOWER : thm := BMartingales04.SUPERMARTINGALE_TOWER
def MARTINGALE_TOWER_EQ : thm := BMartingales04.MARTINGALE_TOWER_EQ
def MARTINGALE_CHARACTERIZATION : thm := BMartingales04.MARTINGALE_CHARACTERIZATION

/-- `needs "Probability/martingales.ml"`: already done by importing this module. -/
def ensureMartingales : IO Unit := pure ()

end SessionProbability.Martingales

/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/random_variables.ml                           . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/RandomVariables.lean

  The session half of the random_variables.ml translation: it supplies HolProbability.RandomVariables's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/random_variables.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.RandomVariables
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

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.RandomVariables

/-- The core theorems random_variables.ml uses. -/
def core1 : HolProbability.RandomVariables.CoreThms1 where
  ADD1 := Session.ADD1
  CLOSED_IMP_BOREL_IN := SessionMultiLib.Metric.«CLOSED_IMP_BOREL_IN»
  CONTINUOUS_IMP_BOREL_MEASURABLE_MAP := SessionMultiLib.Metric.«CONTINUOUS_IMP_BOREL_MEASURABLE_MAP»
  CONTINUOUS_MAP_ID := SessionMultiLib.Metric.«CONTINUOUS_MAP_ID»
  CONTINUOUS_MAP_REAL_LMUL := SessionMultiLib.Metric.«CONTINUOUS_MAP_REAL_LMUL»
  CONTINUOUS_MAP_REAL_NEG := SessionMultiLib.Metric.«CONTINUOUS_MAP_REAL_NEG»
  COUNTABLE_CROSS := SessionLibrary.Card.«COUNTABLE_CROSS»
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  COUNTABLE_SUBSET := SessionLibrary.Card.«COUNTABLE_SUBSET»
  CROSS_UNIV := Session.CROSS_UNIV
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  DISJOINT := Session.DISJOINT
  EMPTY_GSPEC := Session.EMPTY_GSPEC
  ETA_AX := Session.ETA_AX
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EXTENSION := Session.EXTENSION
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FROM_0 := SessionMultiLib.Misc.«FROM_0»
  IMAGE_CLAUSES := Session.IMAGE_CLAUSES
  IMAGE_DROP_INTERVAL := SessionMultiLib.Topology.«IMAGE_DROP_INTERVAL»
  IMAGE_ID := Session.IMAGE_ID
  IMAGE_UNIONS := Session.IMAGE_UNIONS
  IMAGE_o := Session.IMAGE_o
  INTERS_GSPEC := Session.INTERS_GSPEC
  INTER_UNIV := Session.INTER_UNIV
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_FROM := SessionMultiLib.Misc.«IN_FROM»
  IN_IMAGE := Session.IN_IMAGE
  IN_INTER := Session.IN_INTER
  IN_INTERS := Session.IN_INTERS
  IN_NUMSEG := Session.IN_NUMSEG
  IN_REAL_INTERVAL := SessionMultiLib.Misc.«IN_REAL_INTERVAL»
  IN_UNION := Session.IN_UNION
  IN_UNIONS := Session.IN_UNIONS
  IN_UNIV := Session.IN_UNIV
  LE := Session.LE
  LE_0 := Session.LE_0
  LE_REFL := Session.LE_REFL
  LIFT_DROP := SessionMultiLib.Vectors.«LIFT_DROP»
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NUMSEG_CLAUSES := Session.NUMSEG_CLAUSES
  NUMSEG_SING := Session.NUMSEG_SING
  NUM_COUNTABLE := SessionLibrary.Card.«NUM_COUNTABLE»
  OPEN_COUNTABLE_UNION_OPEN_INTERVALS := SessionMultiLib.Topology.«OPEN_COUNTABLE_UNION_OPEN_INTERVALS»
  PROB_ADDITIVE := SessionProbability.Measure.«PROB_ADDITIVE»
  PROB_CARRIER_IN_EVENTS := SessionProbability.Measure.«PROB_CARRIER_IN_EVENTS»
  PROB_COMPL_IN_EVENTS := SessionProbability.Measure.«PROB_COMPL_IN_EVENTS»
  PROB_COUNTABLE_INTERS_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_INTERS_IN_EVENTS»
  PROB_COUNTABLE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_UNION_IN_EVENTS»
  PROB_COUNTABLY_ADDITIVE := SessionProbability.Measure.«PROB_COUNTABLY_ADDITIVE»
  PROB_DIFF_IN_EVENTS := SessionProbability.Measure.«PROB_DIFF_IN_EVENTS»
  PROB_DIFF_SUBSET := SessionProbability.Measure.«PROB_DIFF_SUBSET»
  PROB_EMPTY := SessionProbability.Measure.«PROB_EMPTY»
  PROB_EMPTY_IN_EVENTS := SessionProbability.Measure.«PROB_EMPTY_IN_EVENTS»
  PROB_FINITE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_FINITE_UNION_IN_EVENTS»
  PROB_INTER_IN_EVENTS := SessionProbability.Measure.«PROB_INTER_IN_EVENTS»
  PROB_LE_1 := SessionProbability.Measure.«PROB_LE_1»
  PROB_MONO := SessionProbability.Measure.«PROB_MONO»
  PROB_POSITIVE := SessionProbability.Measure.«PROB_POSITIVE»
  PROB_SPACE := SessionProbability.Measure.«PROB_SPACE»
  PROB_SUBADDITIVE := SessionProbability.Measure.«PROB_SUBADDITIVE»
  REALLIM_LBOUND := SessionMultiLib.RealAnalysis.«REALLIM_LBOUND»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ARCH_INV := Session.REAL_ARCH_INV
  REAL_CLOSED_HALFSPACE_LE := SessionMultiLib.Metric.«REAL_CLOSED_HALFSPACE_LE»
  REAL_CLOSED_IN := SessionMultiLib.Metric.«REAL_CLOSED_IN»
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LT_INV_EQ := Session.REAL_LT_INV_EQ
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_OF_NUM_LE := Session.REAL_OF_NUM_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OPEN := SessionMultiLib.RealAnalysis.«REAL_OPEN»
  REAL_OPEN_IN := SessionMultiLib.Metric.«REAL_OPEN_IN»
  REAL_SUB_LT := Session.REAL_SUB_LT
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SUBSET := Session.SUBSET
  SUBSET_REFL := Session.SUBSET_REFL
  SUBSET_TRANS := Session.SUBSET_TRANS
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_DIFFS_ALT := Session.SUM_DIFFS_ALT
  SUM_SING := Session.SUM_SING
  TOPSPACE_EUCLIDEANREAL := SessionMultiLib.Metric.«TOPSPACE_EUCLIDEANREAL»
  TRIVIAL_LIMIT_SEQUENTIALLY := SessionMultiLib.Metric.«TRIVIAL_LIMIT_SEQUENTIALLY»
  UNIONS_0 := Session.UNIONS_0
  UNIONS_GSPEC := Session.UNIONS_GSPEC
  UNIONS_IMAGE := Session.UNIONS_IMAGE
  UNIONS_INSERT := Session.UNIONS_INSERT
  UNION_EMPTY := Session.UNION_EMPTY
  borel_in_INDUCT := SessionMultiLib.Metric.«borel_in_INDUCT»
  borel_measurable_map := SessionMultiLib.Metric.«borel_measurable_map»
  o_DEF := Session.o_DEF
  real_sums := SessionMultiLib.RealAnalysis.«real_sums»

/-- What random_variables.ml uses from Session. -/
def deps : HolProbability.RandomVariables.RandomVariablesDeps where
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

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in random_variables.ml order. -/
initialize BRandomVariables : HolProbability.RandomVariables.RandomVariables ←
  ioB "setupRandomVariables" (HolProbability.RandomVariables.setupRandomVariables deps).run

-- RandomVariables
def random_variable : thm := BRandomVariables.random_variable
def RANDOM_VARIABLE_CONST : thm := BRandomVariables.RANDOM_VARIABLE_CONST
def indicator_fn : thm := BRandomVariables.indicator_fn
def RV_PREIMAGE_LT_EQ_UNIONS : thm := BRandomVariables.RV_PREIMAGE_LT_EQ_UNIONS
def RV_PREIMAGE_LE : thm := BRandomVariables.RV_PREIMAGE_LE
def RV_PREIMAGE_LT : thm := BRandomVariables.RV_PREIMAGE_LT
def RV_PREIMAGE_GE : thm := BRandomVariables.RV_PREIMAGE_GE
def RV_PREIMAGE_GT : thm := BRandomVariables.RV_PREIMAGE_GT
def RV_PREIMAGE_REAL_INTERVAL : thm := BRandomVariables.RV_PREIMAGE_REAL_INTERVAL
def REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL : thm := BRandomVariables.REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL
def RV_PREIMAGE_REAL_OPEN : thm := BRandomVariables.RV_PREIMAGE_REAL_OPEN
def RANDOM_VARIABLE_PREIMAGE_BOREL_IN : thm := BRandomVariables.RANDOM_VARIABLE_PREIMAGE_BOREL_IN
def RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE : thm := BRandomVariables.RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE
def RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE : thm := BRandomVariables.RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE
def RANDOM_VARIABLE_GT_SUFFICIENT : thm := BRandomVariables.RANDOM_VARIABLE_GT_SUFFICIENT
def RV_LIMIT_GT_EQ : thm := BRandomVariables.RV_LIMIT_GT_EQ
def RANDOM_VARIABLE_LIMIT : thm := BRandomVariables.RANDOM_VARIABLE_LIMIT
def RANDOM_VARIABLE_NEG : thm := BRandomVariables.RANDOM_VARIABLE_NEG
def RANDOM_VARIABLE_SCALE : thm := BRandomVariables.RANDOM_VARIABLE_SCALE
def PROB_INDEXED_UNION_IN_EVENTS : thm := BRandomVariables.PROB_INDEXED_UNION_IN_EVENTS
def PROB_INDEXED_INTER_IN_EVENTS : thm := BRandomVariables.PROB_INDEXED_INTER_IN_EVENTS
def PROB_FINITE_INDEXED_UNION_IN_EVENTS : thm := BRandomVariables.PROB_FINITE_INDEXED_UNION_IN_EVENTS
def PROB_FINITE_SUBADDITIVE : thm := BRandomVariables.PROB_FINITE_SUBADDITIVE
def INCREASING_MONO : thm := BRandomVariables.INCREASING_MONO
def INCREASING_UNION_DECOMP : thm := BRandomVariables.INCREASING_UNION_DECOMP
def INCREASING_A0_DISJOINT_DIFFS : thm := BRandomVariables.INCREASING_A0_DISJOINT_DIFFS
def PROB_CONTINUITY_FROM_BELOW : thm := BRandomVariables.PROB_CONTINUITY_FROM_BELOW
def PROB_CONTINUITY_FROM_ABOVE : thm := BRandomVariables.PROB_CONTINUITY_FROM_ABOVE
def distribution : thm := BRandomVariables.distribution
def DISTRIBUTION_IN_EVENTS : thm := BRandomVariables.DISTRIBUTION_IN_EVENTS
def DISTRIBUTION_POS : thm := BRandomVariables.DISTRIBUTION_POS
def DISTRIBUTION_LE_1 : thm := BRandomVariables.DISTRIBUTION_LE_1
def DISTRIBUTION_UNIV : thm := BRandomVariables.DISTRIBUTION_UNIV
def DISTRIBUTION_EMPTY : thm := BRandomVariables.DISTRIBUTION_EMPTY
def DISTRIBUTION_MONO : thm := BRandomVariables.DISTRIBUTION_MONO
def DISTRIBUTION_COUNTABLY_ADDITIVE : thm := BRandomVariables.DISTRIBUTION_COUNTABLY_ADDITIVE
def JOINT_RECTANGLE_IN_EVENTS : thm := BRandomVariables.JOINT_RECTANGLE_IN_EVENTS
def joint_distribution_fn : thm := BRandomVariables.joint_distribution_fn
def JOINT_DISTRIBUTION_SYM : thm := BRandomVariables.JOINT_DISTRIBUTION_SYM

/-- `needs "Probability/random_variables.ml"`: already done by importing this module. -/
def ensureRandomVariables : IO Unit := pure ()

end SessionProbability.RandomVariables

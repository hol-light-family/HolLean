/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/measure.ml                                    . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/Measure.lean

  The session half of the measure.ml translation: it supplies HolProbability.Measure's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/measure.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.Measure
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

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.Measure

/-- The core theorems measure.ml uses. -/
def core1 : HolProbability.Measure.CoreThms1 where
  ARITH_EQ := Session.ARITH_EQ
  BOREL_IN_SUBSET_TOPSPACE := SessionMultiLib.Metric.«BOREL_IN_SUBSET_TOPSPACE»
  BOREL_IN_TOPSPACE := SessionMultiLib.Metric.«BOREL_IN_TOPSPACE»
  BOREL_IN_UNIONS := SessionMultiLib.Metric.«BOREL_IN_UNIONS»
  COUNTABLE_EMPTY := SessionLibrary.Card.«COUNTABLE_EMPTY»
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  COUNTABLE_INSERT := SessionLibrary.Card.«COUNTABLE_INSERT»
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  DIFF_EMPTY := Session.DIFF_EMPTY
  DISJOINT := Session.DISJOINT
  DISJOINT_EMPTY := Session.DISJOINT_EMPTY
  DISJOINT_SYM := Session.DISJOINT_SYM
  ELEMENT_LE_SUP := Session.ELEMENT_LE_SUP
  EQ_SYM_EQ := Session.EQ_SYM_EQ
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EXISTS_IN_IMAGE := Session.EXISTS_IN_IMAGE
  EXISTS_UNPAIR_THM := Session.EXISTS_UNPAIR_THM
  EXTENSION := Session.EXTENSION
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_IMP_COUNTABLE := SessionLibrary.Card.«FINITE_IMP_COUNTABLE»
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_NUMSEG_LT := Session.FINITE_NUMSEG_LT
  FINITE_SING := Session.FINITE_SING
  FINITE_SUBSET := Session.FINITE_SUBSET
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FORALL_IN_INSERT := Session.FORALL_IN_INSERT
  FROM_0 := SessionMultiLib.Misc.«FROM_0»
  IMAGE_CLAUSES := Session.IMAGE_CLAUSES
  IMP_CONJ := Session.IMP_CONJ
  INCLUSION_EXCLUSION_REAL_RESTRICTED := SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION_REAL_RESTRICTED»
  INTER_COMM := Session.INTER_COMM
  INTER_EMPTY := Session.INTER_EMPTY
  INTER_SUBSET := Session.INTER_SUBSET
  INTER_UNIV := Session.INTER_UNIV
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_FROM := SessionMultiLib.Misc.«IN_FROM»
  IN_IMAGE := Session.IN_IMAGE
  IN_INSERT := Session.IN_INSERT
  IN_INTER := Session.IN_INTER
  IN_INTERS := Session.IN_INTERS
  IN_NUMSEG := Session.IN_NUMSEG
  IN_SING := Session.IN_SING
  IN_UNION := Session.IN_UNION
  IN_UNIONS := Session.IN_UNIONS
  IN_UNIV := Session.IN_UNIV
  LE := Session.LE
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LE_0 := Session.LE_0
  LE_REFL := Session.LE_REFL
  LT_CASES := Session.LT_CASES
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  MINIMAL := Session.MINIMAL
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_INSERT_EMPTY := Session.NOT_INSERT_EMPTY
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_LT := Session.NOT_LT
  NUMSEG_CLAUSES := Session.NUMSEG_CLAUSES
  NUMSEG_SING := Session.NUMSEG_SING
  NUM_COUNTABLE := SessionLibrary.Card.«NUM_COUNTABLE»
  REALLIM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_EVENTUALLY»
  REALLIM_NEG := SessionMultiLib.RealAnalysis.«REALLIM_NEG»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
  REAL_ARCH_INV := Session.REAL_ARCH_INV
  REAL_ARCH_SIMPLE := Session.REAL_ARCH_SIMPLE
  REAL_DIV_RMUL := Session.REAL_DIV_RMUL
  REAL_LE_ADD := Session.REAL_LE_ADD
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_DIV := Session.REAL_LE_DIV
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_LADD_IMP := Session.REAL_LE_LADD_IMP
  REAL_LE_LDIV_EQ := Session.REAL_LE_LDIV_EQ
  REAL_LE_NEG2 := Session.REAL_LE_NEG2
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LTE_TRANS := Session.REAL_LTE_TRANS
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_NEG_0 := Session.REAL_NEG_0
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_NOT_LT := Session.REAL_NOT_LT
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_OF_NUM_LE := Session.REAL_OF_NUM_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_SUB := Session.REAL_OF_NUM_SUB
  REAL_SERIES_0 := SessionMultiLib.RealAnalysis.«REAL_SERIES_0»
  REAL_SERIES_LE := SessionMultiLib.RealAnalysis.«REAL_SERIES_LE»
  REAL_SERIES_SUM := SessionMultiLib.RealAnalysis.«REAL_SERIES_SUM»
  REAL_SERIES_TERMS_TOZERO := SessionMultiLib.RealAnalysis.«REAL_SERIES_TERMS_TOZERO»
  REAL_SERIES_UNIQUE := SessionMultiLib.RealAnalysis.«REAL_SERIES_UNIQUE»
  REAL_SUB_RNEG := Session.REAL_SUB_RNEG
  RIGHT_IMP_FORALL_THM := Session.RIGHT_IMP_FORALL_THM
  SELECT_AX := Session.SELECT_AX
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SKOLEM_THM := Session.SKOLEM_THM
  SUBSET := Session.SUBSET
  SUBSET_ANTISYM := Session.SUBSET_ANTISYM
  SUBSET_REFL := Session.SUBSET_REFL
  SUBSET_TRANS := Session.SUBSET_TRANS
  SUBSET_UNION := Session.SUBSET_UNION
  SUBSET_UNIONS := Session.SUBSET_UNIONS
  SUBSET_UNIV := Session.SUBSET_UNIV
  SUM_CLAUSES := Session.SUM_CLAUSES
  SUM_CLAUSES_LEFT := Session.SUM_CLAUSES_LEFT
  SUM_EQ_0_NUMSEG := Session.SUM_EQ_0_NUMSEG
  SUM_NEG := Session.SUM_NEG
  SUM_SING := Session.SUM_SING
  SUP_APPROACH := Session.SUP_APPROACH
  UNIONS_0 := Session.UNIONS_0
  UNIONS_1 := Session.UNIONS_1
  UNIONS_2 := Session.UNIONS_2
  UNIONS_GSPEC := Session.UNIONS_GSPEC
  UNIONS_INSERT := Session.UNIONS_INSERT
  UNIONS_SUBSET := Session.UNIONS_SUBSET
  UNION_EMPTY := Session.UNION_EMPTY
  borel_in_RULES := SessionMultiLib.Metric.«borel_in_RULES»
  num_RECURSION := Session.num_RECURSION
  real_sums := SessionMultiLib.RealAnalysis.«real_sums»

/-- What measure.ml uses from Session. -/
def deps : HolProbability.Measure.MeasureDeps where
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
  SELECT_CONV t := pure (Session.SELECT_CONV t)
  new_type_definition ty names th :=
  ExceptT.mk (Session.new_type_definition ty names.1 names.2 th)
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in measure.ml order. -/
initialize BMeasure01 : HolProbability.Measure.Measure01 ←
  ioB "setupMeasure01" (HolProbability.Measure.setupMeasure01 deps).run
initialize BMeasure02 : HolProbability.Measure.Measure02 ←
  ioB "setupMeasure02" (HolProbability.Measure.setupMeasure02 deps BMeasure01).run
initialize BMeasure03 : HolProbability.Measure.Measure03 ←
  ioB "setupMeasure03" (HolProbability.Measure.setupMeasure03 deps BMeasure01 BMeasure02).run
initialize BMeasure04 : HolProbability.Measure.Measure04 ←
  ioB "setupMeasure04" (HolProbability.Measure.setupMeasure04 deps BMeasure01 BMeasure02 BMeasure03).run

-- Measure01
def sigma_algebra : thm := BMeasure01.sigma_algebra
def SIGMA_ALGEBRA_SUBSET : thm := BMeasure01.SIGMA_ALGEBRA_SUBSET
def SIGMA_ALGEBRA_CARRIER : thm := BMeasure01.SIGMA_ALGEBRA_CARRIER
def SIGMA_ALGEBRA_EMPTY : thm := BMeasure01.SIGMA_ALGEBRA_EMPTY
def SIGMA_ALGEBRA_COMPL : thm := BMeasure01.SIGMA_ALGEBRA_COMPL
def SIGMA_ALGEBRA_UNION_COUNTABLE : thm := BMeasure01.SIGMA_ALGEBRA_UNION_COUNTABLE
def SIGMA_ALGEBRA_UNION : thm := BMeasure01.SIGMA_ALGEBRA_UNION
def SIGMA_ALGEBRA_INTER : thm := BMeasure01.SIGMA_ALGEBRA_INTER
def SIGMA_ALGEBRA_DIFF : thm := BMeasure01.SIGMA_ALGEBRA_DIFF
def SIGMA_ALGEBRA_UNIONS_FINITE : thm := BMeasure01.SIGMA_ALGEBRA_UNIONS_FINITE
def INTERS_COMPL_UNIONS : thm := BMeasure01.INTERS_COMPL_UNIONS
def SIGMA_ALGEBRA_INTERS_FINITE : thm := BMeasure01.SIGMA_ALGEBRA_INTERS_FINITE
def SIGMA_ALGEBRA_INTERS_COUNTABLE : thm := BMeasure01.SIGMA_ALGEBRA_INTERS_COUNTABLE
def SIGMA_ALGEBRA_SYM_DIFF : thm := BMeasure01.SIGMA_ALGEBRA_SYM_DIFF
def BOREL_IN_SIGMA_ALGEBRA : thm := BMeasure01.BOREL_IN_SIGMA_ALGEBRA
def prob_space_tybij : thm := BMeasure01.prob_space_tybij
def prob_events : thm := BMeasure01.prob_events
def prob : thm := BMeasure01.prob
def prob_carrier : thm := BMeasure01.prob_carrier
def PROB_SPACE_EXTRACT : thm := BMeasure01.PROB_SPACE_EXTRACT
def PROB_SPACE_SIGMA_ALGEBRA : thm := BMeasure01.PROB_SPACE_SIGMA_ALGEBRA
def PROB_POSITIVE : thm := BMeasure01.PROB_POSITIVE
def PROB_SPACE : thm := BMeasure01.PROB_SPACE
def PROB_EMPTY : thm := BMeasure01.PROB_EMPTY
def PROB_COUNTABLY_ADDITIVE : thm := BMeasure01.PROB_COUNTABLY_ADDITIVE
def PROB_CARRIER_IN_EVENTS : thm := BMeasure01.PROB_CARRIER_IN_EVENTS
def PROB_EMPTY_IN_EVENTS : thm := BMeasure01.PROB_EMPTY_IN_EVENTS
def PROB_COMPL_IN_EVENTS : thm := BMeasure01.PROB_COMPL_IN_EVENTS
def PROB_UNION_IN_EVENTS : thm := BMeasure01.PROB_UNION_IN_EVENTS
def PROB_INTER_IN_EVENTS : thm := BMeasure01.PROB_INTER_IN_EVENTS
def PROB_DIFF_IN_EVENTS : thm := BMeasure01.PROB_DIFF_IN_EVENTS
def PROB_EVENT_SUBSET : thm := BMeasure01.PROB_EVENT_SUBSET
def PROB_ADDITIVE : thm := BMeasure01.PROB_ADDITIVE
def PROB_COMPL : thm := BMeasure01.PROB_COMPL
def PROB_LE_1 : thm := BMeasure01.PROB_LE_1
def PROB_MONO : thm := BMeasure01.PROB_MONO
def PROB_UNION : thm := BMeasure01.PROB_UNION
def PROB_UNION_3 : thm := BMeasure01.PROB_UNION_3
def PROB_SUBADDITIVE : thm := BMeasure01.PROB_SUBADDITIVE
def PROB_SUBADDITIVE_3 : thm := BMeasure01.PROB_SUBADDITIVE_3
def PROB_INCLUSION_EXCLUSION : thm := BMeasure01.PROB_INCLUSION_EXCLUSION
def PROB_SUBADDITIVE_FINITE : thm := BMeasure01.PROB_SUBADDITIVE_FINITE
def PROB_DIFF : thm := BMeasure01.PROB_DIFF
def PROB_DIFF_SUBSET : thm := BMeasure01.PROB_DIFF_SUBSET
def PROB_COUNTABLE_UNION_IN_EVENTS : thm := BMeasure01.PROB_COUNTABLE_UNION_IN_EVENTS
def PROB_FINITE_UNION_IN_EVENTS : thm := BMeasure01.PROB_FINITE_UNION_IN_EVENTS
def PROB_COUNTABLE_INTERS_IN_EVENTS : thm := BMeasure01.PROB_COUNTABLE_INTERS_IN_EVENTS
def cond_prob : thm := BMeasure01.cond_prob
def BAYES_THEOREM : thm := BMeasure01.BAYES_THEOREM
def COND_PROB_BOUNDS : thm := BMeasure01.COND_PROB_BOUNDS
def PROB_TOTAL_TWO : thm := BMeasure01.PROB_TOTAL_TWO
def PROB_ZERO_UNION : thm := BMeasure01.PROB_ZERO_UNION
def PROB_ONE_INTER : thm := BMeasure01.PROB_ONE_INTER
def PROB_ZERO_INTER : thm := BMeasure01.PROB_ZERO_INTER
def PROB_ONE_UNION : thm := BMeasure01.PROB_ONE_UNION

-- Measure02
def PROB_INTER_LOWER_BOUND : thm := BMeasure02.PROB_INTER_LOWER_BOUND
def PROB_SYMMETRIC_DIFFERENCE : thm := BMeasure02.PROB_SYMMETRIC_DIFFERENCE
def signed_measure : thm := BMeasure02.signed_measure
def positive_set : thm := BMeasure02.positive_set
def negative_set : thm := BMeasure02.negative_set
def SIGNED_MEASURE_EMPTY : thm := BMeasure02.SIGNED_MEASURE_EMPTY
def SIGNED_MEASURE_FINITELY_ADDITIVE : thm := BMeasure02.SIGNED_MEASURE_FINITELY_ADDITIVE
def SIGNED_MEASURE_DIFF : thm := BMeasure02.SIGNED_MEASURE_DIFF
def PROB_IS_SIGNED_MEASURE : thm := BMeasure02.PROB_IS_SIGNED_MEASURE
def POSITIVE_SET_EMPTY : thm := BMeasure02.POSITIVE_SET_EMPTY
def NEGATIVE_SET_EMPTY : thm := BMeasure02.NEGATIVE_SET_EMPTY
def POSITIVE_SET_SUBSET : thm := BMeasure02.POSITIVE_SET_SUBSET
def NEGATIVE_SET_SUBSET : thm := BMeasure02.NEGATIVE_SET_SUBSET
def POSITIVE_SET_UNION : thm := BMeasure02.POSITIVE_SET_UNION
def NEGATIVE_SET_UNION : thm := BMeasure02.NEGATIVE_SET_UNION
def IMAGE_NUMSEG_IN_EVENTS : thm := BMeasure02.IMAGE_NUMSEG_IN_EVENTS
def POSITIVE_SET_COUNTABLE_UNION : thm := BMeasure02.POSITIVE_SET_COUNTABLE_UNION
def POSITIVE_SET_MONOTONE : thm := BMeasure02.POSITIVE_SET_MONOTONE
def NOT_POSITIVE_HAS_NEG_INV : thm := BMeasure02.NOT_POSITIVE_HAS_NEG_INV

-- Measure03
def EXTRACT_POSITIVE_SUBSET : thm := BMeasure03.EXTRACT_POSITIVE_SUBSET
def SUP_POSITIVE_MEASURE_BOUNDED : thm := BMeasure03.SUP_POSITIVE_MEASURE_BOUNDED
def HAHN_DECOMPOSITION : thm := BMeasure03.HAHN_DECOMPOSITION
def hahn_pos_set : thm := BMeasure03.hahn_pos_set
def HAHN_POS_SET_WORKS : thm := BMeasure03.HAHN_POS_SET_WORKS
def jordan_pos : thm := BMeasure03.jordan_pos
def jordan_neg : thm := BMeasure03.jordan_neg
def JORDAN_POS_NONNEG : thm := BMeasure03.JORDAN_POS_NONNEG
def JORDAN_NEG_NONNEG : thm := BMeasure03.JORDAN_NEG_NONNEG

-- Measure04
def JORDAN_DECOMPOSITION : thm := BMeasure04.JORDAN_DECOMPOSITION
def absolutely_continuous : thm := BMeasure04.absolutely_continuous
def ABSOLUTELY_CONTINUOUS_SUBSET : thm := BMeasure04.ABSOLUTELY_CONTINUOUS_SUBSET
def ABSOLUTELY_CONTINUOUS_JORDAN : thm := BMeasure04.ABSOLUTELY_CONTINUOUS_JORDAN
def JORDAN_POS_SIGNED_MEASURE : thm := BMeasure04.JORDAN_POS_SIGNED_MEASURE
def JORDAN_NEG_SIGNED_MEASURE : thm := BMeasure04.JORDAN_NEG_SIGNED_MEASURE
def JORDAN_POS_ABSOLUTELY_CONTINUOUS : thm := BMeasure04.JORDAN_POS_ABSOLUTELY_CONTINUOUS
def JORDAN_NEG_ABSOLUTELY_CONTINUOUS : thm := BMeasure04.JORDAN_NEG_ABSOLUTELY_CONTINUOUS

/-- `needs "Probability/measure.ml"`: already done by importing this module. -/
def ensureMeasure : IO Unit := pure ()

end SessionProbability.Measure

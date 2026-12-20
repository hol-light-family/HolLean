/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/independence.ml                               . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/Independence.lean

  The session half of the independence.ml translation: it supplies HolProbability.Independence's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/independence.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.Independence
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

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.Independence

/-- The core theorems independence.ml uses. -/
def core1 : HolProbability.Independence.CoreThms1 where
  ADD_CLAUSES := Session.ADD_CLAUSES
  CONVERGENT_REAL_BOUNDED_MONOTONE := SessionMultiLib.RealAnalysis.«CONVERGENT_REAL_BOUNDED_MONOTONE»
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  COUNTABLE_SUBSET := SessionLibrary.Card.«COUNTABLE_SUBSET»
  COUNTABLE_SUBSET_NUM := SessionLibrary.Card.«COUNTABLE_SUBSET_NUM»
  EQ_SYM_EQ := Session.EQ_SYM_EQ
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EXP_LOG := SessionMultiLib.Transcendentals.«EXP_LOG»
  EXTENSION := Session.EXTENSION
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_IMP_COUNTABLE := SessionLibrary.Card.«FINITE_IMP_COUNTABLE»
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_SING := Session.FINITE_SING
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FROM_INTER_NUMSEG := SessionMultiLib.Misc.«FROM_INTER_NUMSEG»
  FUN_EQ_THM := Session.FUN_EQ_THM
  GE := Session.GE
  IMAGE_CLAUSES := Session.IMAGE_CLAUSES
  IMAGE_EQ_EMPTY := Session.IMAGE_EQ_EMPTY
  IMAGE_SUBSET := Session.IMAGE_SUBSET
  INTERS_1 := Session.INTERS_1
  INTERS_INSERT := Session.INTERS_INSERT
  INTER_COMM := Session.INTER_COMM
  INTER_EMPTY := Session.INTER_EMPTY
  INTER_SUBSET := Session.INTER_SUBSET
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_FROM := SessionMultiLib.Misc.«IN_FROM»
  IN_IMAGE := Session.IN_IMAGE
  IN_INSERT := Session.IN_INSERT
  IN_INTERS := Session.IN_INTERS
  IN_NUMSEG := Session.IN_NUMSEG
  IN_SING := Session.IN_SING
  IN_UNIONS := Session.IN_UNIONS
  IN_UNIV := Session.IN_UNIV
  LE_0 := Session.LE_0
  LE_REFL := Session.LE_REFL
  LE_TRANS := Session.LE_TRANS
  LT_0 := Session.LT_0
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_INSERT_EMPTY := Session.NOT_INSERT_EMPTY
  NOT_LT := Session.NOT_LT
  NUMSEG_CLAUSES := Session.NUMSEG_CLAUSES
  NUMSEG_EMPTY := Session.NUMSEG_EMPTY
  NUMSEG_SING := Session.NUMSEG_SING
  NUM_COUNTABLE := SessionLibrary.Card.«NUM_COUNTABLE»
  PROB_ADDITIVE := SessionProbability.Measure.«PROB_ADDITIVE»
  PROB_CARRIER_IN_EVENTS := SessionProbability.Measure.«PROB_CARRIER_IN_EVENTS»
  PROB_COMPL := SessionProbability.Measure.«PROB_COMPL»
  PROB_COMPL_IN_EVENTS := SessionProbability.Measure.«PROB_COMPL_IN_EVENTS»
  PROB_CONTINUITY_FROM_ABOVE := SessionProbability.RandomVariables.«PROB_CONTINUITY_FROM_ABOVE»
  PROB_CONTINUITY_FROM_BELOW := SessionProbability.RandomVariables.«PROB_CONTINUITY_FROM_BELOW»
  PROB_COUNTABLE_INTERS_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_INTERS_IN_EVENTS»
  PROB_COUNTABLE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_UNION_IN_EVENTS»
  PROB_DIFF := SessionProbability.Measure.«PROB_DIFF»
  PROB_DIFF_IN_EVENTS := SessionProbability.Measure.«PROB_DIFF_IN_EVENTS»
  PROB_EMPTY := SessionProbability.Measure.«PROB_EMPTY»
  PROB_EMPTY_IN_EVENTS := SessionProbability.Measure.«PROB_EMPTY_IN_EVENTS»
  PROB_EVENT_SUBSET := SessionProbability.Measure.«PROB_EVENT_SUBSET»
  PROB_FINITE_INDEXED_UNION_IN_EVENTS := SessionProbability.RandomVariables.«PROB_FINITE_INDEXED_UNION_IN_EVENTS»
  PROB_FINITE_SUBADDITIVE := SessionProbability.RandomVariables.«PROB_FINITE_SUBADDITIVE»
  PROB_INDEXED_UNION_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_UNION_IN_EVENTS»
  PROB_INTER_IN_EVENTS := SessionProbability.Measure.«PROB_INTER_IN_EVENTS»
  PROB_LE_1 := SessionProbability.Measure.«PROB_LE_1»
  PROB_MONO := SessionProbability.Measure.«PROB_MONO»
  PROB_POSITIVE := SessionProbability.Measure.«PROB_POSITIVE»
  PROB_SPACE := SessionProbability.Measure.«PROB_SPACE»
  PRODUCT_CLAUSES := Session.PRODUCT_CLAUSES
  PRODUCT_CLAUSES_NUMSEG := SessionLibrary.Products.«PRODUCT_CLAUSES_NUMSEG»
  PRODUCT_LE_NUMSEG := SessionLibrary.Products.«PRODUCT_LE_NUMSEG»
  PRODUCT_POS_LE_NUMSEG := SessionLibrary.Products.«PRODUCT_POS_LE_NUMSEG»
  PRODUCT_SING := SessionLibrary.Products.«PRODUCT_SING»
  PRODUCT_SING_NUMSEG := SessionLibrary.Products.«PRODUCT_SING_NUMSEG»
  REALLIM_CONST := SessionMultiLib.RealAnalysis.«REALLIM_CONST»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
  REALLIM_SUB := SessionMultiLib.RealAnalysis.«REALLIM_SUB»
  REALLIM_UBOUND := SessionMultiLib.RealAnalysis.«REALLIM_UBOUND»
  REALLIM_UNIQUE := SessionMultiLib.RealAnalysis.«REALLIM_UNIQUE»
  REAL_DIV_REFL := Session.REAL_DIV_REFL
  REAL_DIV_RMUL := Session.REAL_DIV_RMUL
  REAL_EXP_LE_X := SessionMultiLib.Transcendentals.«REAL_EXP_LE_X»
  REAL_EXP_MONO_LT := SessionMultiLib.Transcendentals.«REAL_EXP_MONO_LT»
  REAL_EXP_SUM := SessionMultiLib.Transcendentals.«REAL_EXP_SUM»
  REAL_INFSUM_0 := SessionMultiLib.RealAnalysis.«REAL_INFSUM_0»
  REAL_INFSUM_UNIQUE := SessionMultiLib.RealAnalysis.«REAL_INFSUM_UNIQUE»
  REAL_LET_TRANS := Session.REAL_LET_TRANS
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LT_IMP_NZ := Session.REAL_LT_IMP_NZ
  REAL_MUL_ASSOC := Session.REAL_MUL_ASSOC
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LZERO := Session.REAL_MUL_LZERO
  REAL_MUL_RID := Session.REAL_MUL_RID
  REAL_MUL_RINV := Session.REAL_MUL_RINV
  REAL_MUL_SYM := Session.REAL_MUL_SYM
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_NOT_LT := Session.REAL_NOT_LT
  REAL_PARTIAL_SUMS_LE_INFSUM := SessionMultiLib.RealAnalysis.«REAL_PARTIAL_SUMS_LE_INFSUM»
  REAL_SERIES_FROM := SessionMultiLib.RealAnalysis.«REAL_SERIES_FROM»
  REAL_SUB_RDISTRIB := Session.REAL_SUB_RDISTRIB
  REAL_SUB_RZERO := Session.REAL_SUB_RZERO
  REAL_SUMMABLE_0 := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_0»
  REAL_SUMMABLE_FROM_ELSEWHERE := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_FROM_ELSEWHERE»
  REAL_SUMS_INFSUM := SessionMultiLib.RealAnalysis.«REAL_SUMS_INFSUM»
  REAL_SUMS_OFFSET := SessionMultiLib.RealAnalysis.«REAL_SUMS_OFFSET»
  REAL_SUMS_REINDEX := SessionMultiLib.RealAnalysis.«REAL_SUMS_REINDEX»
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SIMPLE_IMAGE_GEN := Session.SIMPLE_IMAGE_GEN
  SUBSET := Session.SUBSET
  SUBSET_NUMSEG := Session.SUBSET_NUMSEG
  SUBSET_UNIONS := Session.SUBSET_UNIONS
  SUC_SUB1 := Session.SUC_SUB1
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_COMBINE_R := Session.SUM_COMBINE_R
  SUM_NEG := Session.SUM_NEG
  SUM_POS_LE_NUMSEG := Session.SUM_POS_LE_NUMSEG
  SUM_SUBSET_SIMPLE := Session.SUM_SUBSET_SIMPLE
  TRIVIAL_LIMIT_SEQUENTIALLY := SessionMultiLib.Metric.«TRIVIAL_LIMIT_SEQUENTIALLY»
  UNIONS_GSPEC := Session.UNIONS_GSPEC
  UNIONS_IMAGE := Session.UNIONS_IMAGE
  UNIV_NOT_EMPTY := Session.UNIV_NOT_EMPTY
  cond_prob := SessionProbability.Measure.«cond_prob»
  real_abs := Session.real_abs
  real_bounded := SessionMultiLib.Metric.«real_bounded»
  real_div := Session.real_div
  real_summable := SessionMultiLib.RealAnalysis.«real_summable»
  real_sums := SessionMultiLib.RealAnalysis.«real_sums»

/-- What independence.ml uses from Session. -/
def deps : HolProbability.Independence.IndependenceDeps where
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
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in independence.ml order. -/
initialize BIndependence01 : HolProbability.Independence.Independence01 ←
  ioB "setupIndependence01" (HolProbability.Independence.setupIndependence01 deps).run
initialize BIndependence02 : HolProbability.Independence.Independence02 ←
  ioB "setupIndependence02" (HolProbability.Independence.setupIndependence02 deps BIndependence01).run

-- Independence01
def indep_events : thm := BIndependence01.indep_events
def INDEP_EVENTS_SYM : thm := BIndependence01.INDEP_EVENTS_SYM
def INDEP_EVENTS_EMPTY : thm := BIndependence01.INDEP_EVENTS_EMPTY
def INDEP_EVENTS_SPACE : thm := BIndependence01.INDEP_EVENTS_SPACE
def INDEP_EVENTS_COMPL : thm := BIndependence01.INDEP_EVENTS_COMPL
def INDEP_EVENTS_COMPL_BOTH : thm := BIndependence01.INDEP_EVENTS_COMPL_BOTH
def INDEP_EVENTS_PROB_ZERO : thm := BIndependence01.INDEP_EVENTS_PROB_ZERO
def INDEP_EVENTS_PROB_ONE : thm := BIndependence01.INDEP_EVENTS_PROB_ONE
def limsup_events : thm := BIndependence01.limsup_events
def LIMSUP_EVENTS_ALT : thm := BIndependence01.LIMSUP_EVENTS_ALT
def COND_PROB_SELF : thm := BIndependence01.COND_PROB_SELF
def COND_PROB_INTER : thm := BIndependence01.COND_PROB_INTER
def INDEP_EVENTS_COND_PROB : thm := BIndependence01.INDEP_EVENTS_COND_PROB
def LIMSUP_EVENTS_IN_EVENTS : thm := BIndependence01.LIMSUP_EVENTS_IN_EVENTS
def LIMSUP_SUBSET_TAIL : thm := BIndependence01.LIMSUP_SUBSET_TAIL
def TAIL_UNION_DECREASING : thm := BIndependence01.TAIL_UNION_DECREASING
def COUNTABLE_GSPEC_NUM : thm := BIndependence01.COUNTABLE_GSPEC_NUM
def TAIL_UNION_IN_EVENTS : thm := BIndependence01.TAIL_UNION_IN_EVENTS
def UNIONS_IMAGE_NUMSEG_FULL : thm := BIndependence01.UNIONS_IMAGE_NUMSEG_FULL
def PROB_FINITE_SUBADDITIVE' : thm := BIndependence01.PROB_FINITE_SUBADDITIVE'
def PROB_CONTINUITY_FROM_BELOW' : thm := BIndependence01.PROB_CONTINUITY_FROM_BELOW'
def FINITE_UNION_CONVERGENCE : thm := BIndependence01.FINITE_UNION_CONVERGENCE
def FINITE_UNION_BOUNDED_BY_INFSUM : thm := BIndependence01.FINITE_UNION_BOUNDED_BY_INFSUM
def PROB_COUNTABLE_SUBADDITIVE_INDEXED : thm := BIndependence01.PROB_COUNTABLE_SUBADDITIVE_INDEXED
def PROB_COUNTABLE_UNION_ZERO : thm := BIndependence01.PROB_COUNTABLE_UNION_ZERO
def PROB_COUNTABLE_INTER_ONE : thm := BIndependence01.PROB_COUNTABLE_INTER_ONE
def REAL_LE_SEQUENTIALLY : thm := BIndependence01.REAL_LE_SEQUENTIALLY
def UNIONS_GEQ_SHIFT : thm := BIndependence01.UNIONS_GEQ_SHIFT
def PROB_TAIL_SUBADDITIVE : thm := BIndependence01.PROB_TAIL_SUBADDITIVE
def TAIL_INFSUM_TENDS_TO_ZERO : thm := BIndependence01.TAIL_INFSUM_TENDS_TO_ZERO
def FIRST_BOREL_CANTELLI : thm := BIndependence01.FIRST_BOREL_CANTELLI
def indep_events_seq : thm := BIndependence01.indep_events_seq
def INTERS_IMAGE_NUMSEG_SUC : thm := BIndependence01.INTERS_IMAGE_NUMSEG_SUC
def INDEP_COMPL_SINGLE_INTER : thm := BIndependence01.INDEP_COMPL_SINGLE_INTER

-- Independence02
def INDEP_COMPL_INTERS_NUMSEG_BOTH : thm := BIndependence02.INDEP_COMPL_INTERS_NUMSEG_BOTH
def INDEP_COMPL_INTERS_NUMSEG : thm := BIndependence02.INDEP_COMPL_INTERS_NUMSEG
def PRODUCT_ONE_MINUS_LE_EXP_NEG : thm := BIndependence02.PRODUCT_ONE_MINUS_LE_EXP_NEG
def NONNEG_PARTIAL_SUMS_UNBOUNDED : thm := BIndependence02.NONNEG_PARTIAL_SUMS_UNBOUNDED
def PRODUCT_ONE_MINUS_TENDS_TO_ZERO : thm := BIndependence02.PRODUCT_ONE_MINUS_TENDS_TO_ZERO
def TAIL_UNION_PROB_ONE : thm := BIndependence02.TAIL_UNION_PROB_ONE
def SECOND_BOREL_CANTELLI : thm := BIndependence02.SECOND_BOREL_CANTELLI

/-- `needs "Probability/independence.ml"`: already done by importing this module. -/
def ensureIndependence : IO Unit := pure ()

end SessionProbability.Independence

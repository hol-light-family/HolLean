/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/expectation.ml                                . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/Expectation.lean

  The session half of the expectation.ml translation: it supplies HolProbability.Expectation's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/expectation.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.Expectation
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

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionProbability.Expectation

/-- The core theorems expectation.ml uses. -/
def core1 : HolProbability.Expectation.CoreThms1 where
  ADD1 := Session.ADD1
  ADD_ASSOC := Session.ADD_ASSOC
  ADD_CLAUSES := Session.ADD_CLAUSES
  ADD_SYM := Session.ADD_SYM
  ARITH := Session.ARITH
  ARITH_EQ := Session.ARITH_EQ
  BETA_THM := Session.BETA_THM
  BOREL_IN_SIGMA_ALGEBRA := SessionProbability.Measure.«BOREL_IN_SIGMA_ALGEBRA»
  BOREL_IN_TOPSPACE := SessionMultiLib.Metric.«BOREL_IN_TOPSPACE»
  CARD_NUMSEG := Session.CARD_NUMSEG
  CLOSED_IMP_BOREL_IN := SessionMultiLib.Metric.«CLOSED_IMP_BOREL_IN»
  CONVERGENT_BOUNDED_INCREASING := SessionMultiLib.Misc.«CONVERGENT_BOUNDED_INCREASING»
  CONVERGENT_BOUNDED_MONOTONE := SessionMultiLib.Misc.«CONVERGENT_BOUNDED_MONOTONE»
  CONVERGENT_REAL_BOUNDED_MONOTONE := SessionMultiLib.RealAnalysis.«CONVERGENT_REAL_BOUNDED_MONOTONE»
  COS_0 := SessionMultiLib.Transcendentals.«COS_0»
  COS_BOUND := SessionMultiLib.Transcendentals.«COS_BOUND»
  COUNTABLE_AS_IMAGE := SessionLibrary.Card.«COUNTABLE_AS_IMAGE»
  COUNTABLE_EMPTY := SessionLibrary.Card.«COUNTABLE_EMPTY»
  COUNTABLE_GSPEC_NUM := SessionProbability.Independence.«COUNTABLE_GSPEC_NUM»
  COUNTABLE_IMAGE := SessionLibrary.Card.«COUNTABLE_IMAGE»
  COUNTABLE_INSERT := SessionLibrary.Card.«COUNTABLE_INSERT»
  COUNTABLE_PRODUCT_DEPENDENT := SessionLibrary.Card.«COUNTABLE_PRODUCT_DEPENDENT»
  COUNTABLE_RATIONAL := SessionMultiLib.Misc.«COUNTABLE_RATIONAL»
  COUNTABLE_SUBSET := SessionLibrary.Card.«COUNTABLE_SUBSET»
  COUNTABLE_SUBSET_NUM := SessionLibrary.Card.«COUNTABLE_SUBSET_NUM»
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  DISJOINT := Session.DISJOINT
  DISJOINT_SYM := Session.DISJOINT_SYM
  DIVISION := Session.DIVISION
  DIV_MUL_LE := Session.DIV_MUL_LE
  ELEMENT_LE_SUP := Session.ELEMENT_LE_SUP
  EMPTY_GSPEC := Session.EMPTY_GSPEC
  EQ_IMP := Session.EQ_IMP
  EQ_SYM := Session.EQ_SYM
  EQ_SYM_EQ := Session.EQ_SYM_EQ
  EQ_TRANS := Session.EQ_TRANS
  ETA_AX := Session.ETA_AX
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EXISTS_IN_GSPEC := Session.EXISTS_IN_GSPEC
  EXISTS_IN_IMAGE := Session.EXISTS_IN_IMAGE
  EXP := Session.EXP
  EXP_ADD := Session.EXP_ADD
  EXP_EQ_0 := Session.EXP_EQ_0
  EXP_LT_0 := Session.EXP_LT_0
  EXTENSION := Session.EXTENSION
  EXTRACT_POSITIVE_SUBSET := SessionProbability.Measure.«EXTRACT_POSITIVE_SUBSET»
  FINITE_EMPTY := Session.FINITE_EMPTY
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_IMP_COUNTABLE := SessionLibrary.Card.«FINITE_IMP_COUNTABLE»
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_NUMSEG_LE := Session.FINITE_NUMSEG_LE
  FINITE_PRODUCT_DEPENDENT := Session.FINITE_PRODUCT_DEPENDENT
  FINITE_SING := Session.FINITE_SING
  FINITE_SUBSET := Session.FINITE_SUBSET
  FINITE_SUBSET_NUMSEG := Session.FINITE_SUBSET_NUMSEG
  FINITE_UNION := Session.FINITE_UNION
  FIRST_BOREL_CANTELLI := SessionProbability.Independence.«FIRST_BOREL_CANTELLI»
  FORALL_AND_THM := Session.FORALL_AND_THM
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FROM_0 := SessionMultiLib.Misc.«FROM_0»
  FROM_INTER_NUMSEG := SessionMultiLib.Misc.«FROM_INTER_NUMSEG»
  FUN_EQ_THM := Session.FUN_EQ_THM
  GE := Session.GE
  IMAGE_CLAUSES := Session.IMAGE_CLAUSES
  IMAGE_CONST := Session.IMAGE_CONST
  IMAGE_EQ_EMPTY := Session.IMAGE_EQ_EMPTY
  IMAGE_SUBSET := Session.IMAGE_SUBSET
  IMAGE_UNION := Session.IMAGE_UNION
  IMAGE_o := Session.IMAGE_o
  IMP_CONJ := Session.IMP_CONJ
  IMP_IMP := Session.IMP_IMP
  IN := Session.IN
  INF_APPROACH := Session.INF_APPROACH
  INF_LE_ELEMENT := Session.INF_LE_ELEMENT
  INTERS_0 := Session.INTERS_0
  INTERS_1 := Session.INTERS_1
  INTERS_GSPEC := Session.INTERS_GSPEC
  INTERS_IMAGE := Session.INTERS_IMAGE
  INTERS_UNION := Session.INTERS_UNION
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
  IN_REAL_INTERVAL := SessionMultiLib.Misc.«IN_REAL_INTERVAL»
  IN_REAL_SEGMENT := SessionMultiLib.RealAnalysis.«IN_REAL_SEGMENT»
  IN_SING := Session.IN_SING
  IN_UNION := Session.IN_UNION
  IN_UNIONS := Session.IN_UNIONS
  IN_UNIV := Session.IN_UNIV
  JOINT_RECTANGLE_IN_EVENTS := SessionProbability.RandomVariables.«JOINT_RECTANGLE_IN_EVENTS»
  JORDAN_DECOMPOSITION := SessionProbability.Measure.«JORDAN_DECOMPOSITION»
  JORDAN_NEG_ABSOLUTELY_CONTINUOUS := SessionProbability.Measure.«JORDAN_NEG_ABSOLUTELY_CONTINUOUS»
  JORDAN_NEG_NONNEG := SessionProbability.Measure.«JORDAN_NEG_NONNEG»
  JORDAN_POS_ABSOLUTELY_CONTINUOUS := SessionProbability.Measure.«JORDAN_POS_ABSOLUTELY_CONTINUOUS»
  JORDAN_POS_NONNEG := SessionProbability.Measure.«JORDAN_POS_NONNEG»
  LE := Session.LE
  LEFT_ADD_DISTRIB := Session.LEFT_ADD_DISTRIB
  LE_0 := Session.LE_0
  LE_ADD := Session.LE_ADD
  LE_EXP := Session.LE_EXP
  LE_MULT2 := Session.LE_MULT2
  LE_MULT_LCANCEL := Session.LE_MULT_LCANCEL
  LE_REFL := Session.LE_REFL
  LE_SUC_LT := Session.LE_SUC_LT
  LE_TRANS := Session.LE_TRANS
  LIFT_CMUL := SessionMultiLib.Vectors.«LIFT_CMUL»
  LIFT_DROP := SessionMultiLib.Vectors.«LIFT_DROP»
  LIFT_EQ := SessionMultiLib.Vectors.«LIFT_EQ»
  LIFT_NUM := SessionMultiLib.Vectors.«LIFT_NUM»
  LIFT_SUB := SessionMultiLib.Vectors.«LIFT_SUB»
  LIMSUP_EVENTS_ALT := SessionProbability.Independence.«LIMSUP_EVENTS_ALT»
  LIMSUP_EVENTS_IN_EVENTS := SessionProbability.Independence.«LIMSUP_EVENTS_IN_EVENTS»
/-- The core theorems expectation.ml uses. -/
def core2 : HolProbability.Expectation.CoreThms2 where
  LIM_CESARO := SessionMultiLib.Topology.«LIM_CESARO»
  LIM_EVENTUALLY := SessionMultiLib.Topology.«LIM_EVENTUALLY»
  LIM_TRANSFORM := SessionMultiLib.Topology.«LIM_TRANSFORM»
  LT := Session.LT
  LTE_TRANS := Session.LTE_TRANS
  LT_0 := Session.LT_0
  LT_EXP := Session.LT_EXP
  LT_IMP_LE := Session.LT_IMP_LE
  LT_MULT2 := Session.LT_MULT2
  LT_NZ := Session.LT_NZ
  LT_POW2_REFL := Session.LT_POW2_REFL
  LT_SUC_LE := Session.LT_SUC_LE
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  METRIC_CONTINUOUS_MAP := SessionMultiLib.Metric.«METRIC_CONTINUOUS_MAP»
  MONO_EXISTS := Session.MONO_EXISTS
  MONO_FORALL := Session.MONO_FORALL
  MONO_IMP := Session.MONO_IMP
  MTOPOLOGY_REAL_EUCLIDEAN_METRIC := SessionMultiLib.Metric.«MTOPOLOGY_REAL_EUCLIDEAN_METRIC»
  MULT_2 := Session.MULT_2
  MULT_ASSOC := Session.MULT_ASSOC
  MULT_CLAUSES := Session.MULT_CLAUSES
  MULT_EQ_0 := Session.MULT_EQ_0
  MULT_SYM := Session.MULT_SYM
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_INSERT_EMPTY := Session.NOT_INSERT_EMPTY
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_LT := Session.NOT_LT
  NOT_SUC := Session.NOT_SUC
  NUMSEG_CLAUSES := Session.NUMSEG_CLAUSES
  NUMSEG_SING := Session.NUMSEG_SING
  NUM_COUNTABLE := SessionLibrary.Card.«NUM_COUNTABLE»
  ONE := Session.ONE
  PROB_ADDITIVE := SessionProbability.Measure.«PROB_ADDITIVE»
  PROB_CARRIER_IN_EVENTS := SessionProbability.Measure.«PROB_CARRIER_IN_EVENTS»
  PROB_COMPL := SessionProbability.Measure.«PROB_COMPL»
  PROB_COMPL_IN_EVENTS := SessionProbability.Measure.«PROB_COMPL_IN_EVENTS»
  PROB_CONTINUITY_FROM_ABOVE := SessionProbability.RandomVariables.«PROB_CONTINUITY_FROM_ABOVE»
  PROB_CONTINUITY_FROM_BELOW := SessionProbability.RandomVariables.«PROB_CONTINUITY_FROM_BELOW»
  PROB_COUNTABLE_INTERS_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_INTERS_IN_EVENTS»
  PROB_COUNTABLE_SUBADDITIVE_INDEXED := SessionProbability.Independence.«PROB_COUNTABLE_SUBADDITIVE_INDEXED»
  PROB_COUNTABLE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_COUNTABLE_UNION_IN_EVENTS»
  PROB_COUNTABLY_ADDITIVE := SessionProbability.Measure.«PROB_COUNTABLY_ADDITIVE»
  PROB_DIFF := SessionProbability.Measure.«PROB_DIFF»
  PROB_DIFF_IN_EVENTS := SessionProbability.Measure.«PROB_DIFF_IN_EVENTS»
  PROB_DIFF_SUBSET := SessionProbability.Measure.«PROB_DIFF_SUBSET»
  PROB_EMPTY := SessionProbability.Measure.«PROB_EMPTY»
  PROB_EMPTY_IN_EVENTS := SessionProbability.Measure.«PROB_EMPTY_IN_EVENTS»
  PROB_EVENT_SUBSET := SessionProbability.Measure.«PROB_EVENT_SUBSET»
  PROB_FINITE_SUBADDITIVE := SessionProbability.RandomVariables.«PROB_FINITE_SUBADDITIVE»
  PROB_FINITE_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_FINITE_UNION_IN_EVENTS»
  PROB_INDEXED_INTER_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_INTER_IN_EVENTS»
  PROB_INDEXED_UNION_IN_EVENTS := SessionProbability.RandomVariables.«PROB_INDEXED_UNION_IN_EVENTS»
  PROB_INTER_IN_EVENTS := SessionProbability.Measure.«PROB_INTER_IN_EVENTS»
  PROB_IS_SIGNED_MEASURE := SessionProbability.Measure.«PROB_IS_SIGNED_MEASURE»
  PROB_LE_1 := SessionProbability.Measure.«PROB_LE_1»
  PROB_MONO := SessionProbability.Measure.«PROB_MONO»
  PROB_POSITIVE := SessionProbability.Measure.«PROB_POSITIVE»
  PROB_SPACE := SessionProbability.Measure.«PROB_SPACE»
  PROB_SPACE_SIGMA_ALGEBRA := SessionProbability.Measure.«PROB_SPACE_SIGMA_ALGEBRA»
  PROB_SUBADDITIVE := SessionProbability.Measure.«PROB_SUBADDITIVE»
  PROB_UNION := SessionProbability.Measure.«PROB_UNION»
  PROB_UNION_IN_EVENTS := SessionProbability.Measure.«PROB_UNION_IN_EVENTS»
  PRODUCT_UNION := SessionLibrary.Products.«PRODUCT_UNION»
  RANDOM_VARIABLE_CONST := SessionProbability.RandomVariables.«RANDOM_VARIABLE_CONST»
  RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE := SessionProbability.RandomVariables.«RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE»
  RANDOM_VARIABLE_NEG := SessionProbability.RandomVariables.«RANDOM_VARIABLE_NEG»
  RANDOM_VARIABLE_SCALE := SessionProbability.RandomVariables.«RANDOM_VARIABLE_SCALE»
  RATIONAL_BETWEEN := SessionLibrary.Floor.«RATIONAL_BETWEEN»
  RAT_LEMMA5 := Session.RAT_LEMMA5
  REALLIM_1_OVER_N := SessionMultiLib.RealAnalysis.«REALLIM_1_OVER_N»
  REALLIM_1_OVER_N_OFFSET := SessionMultiLib.RealAnalysis.«REALLIM_1_OVER_N_OFFSET»
  REALLIM_ABS := SessionMultiLib.RealAnalysis.«REALLIM_ABS»
  REALLIM_ADD := SessionMultiLib.RealAnalysis.«REALLIM_ADD»
  REALLIM_CONST := SessionMultiLib.RealAnalysis.«REALLIM_CONST»
  REALLIM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_EVENTUALLY»
  REALLIM_LBOUND := SessionMultiLib.RealAnalysis.«REALLIM_LBOUND»
  REALLIM_LE := SessionMultiLib.RealAnalysis.«REALLIM_LE»
  REALLIM_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_LMUL»
  REALLIM_MIN := SessionMultiLib.RealAnalysis.«REALLIM_MIN»
  REALLIM_NEG := SessionMultiLib.RealAnalysis.«REALLIM_NEG»
  REALLIM_NULL := SessionMultiLib.RealAnalysis.«REALLIM_NULL»
  REALLIM_NULL_ADD := SessionMultiLib.RealAnalysis.«REALLIM_NULL_ADD»
  REALLIM_NULL_COMPARISON := SessionMultiLib.RealAnalysis.«REALLIM_NULL_COMPARISON»
  REALLIM_NULL_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_NULL_LMUL»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
  REALLIM_SUB := SessionMultiLib.RealAnalysis.«REALLIM_SUB»
  REALLIM_TRANSFORM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM_EVENTUALLY»
  REALLIM_TRANSFORM_STRADDLE := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM_STRADDLE»
  REALLIM_UBOUND := SessionMultiLib.RealAnalysis.«REALLIM_UBOUND»
  REALLIM_UNIQUE := SessionMultiLib.RealAnalysis.«REALLIM_UNIQUE»
  REAL_ABS_0 := Session.REAL_ABS_0
  REAL_ABS_ABS := Session.REAL_ABS_ABS
  REAL_ABS_BOUNDS := Session.REAL_ABS_BOUNDS
  REAL_ABS_INV := Session.REAL_ABS_INV
  REAL_ABS_MUL := Session.REAL_ABS_MUL
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_POS := Session.REAL_ABS_POS
  REAL_ABS_POW := Session.REAL_ABS_POW
  REAL_ABS_REFL := Session.REAL_ABS_REFL
  REAL_ABS_SUB := Session.REAL_ABS_SUB
  REAL_ABS_SUB_ABS := Session.REAL_ABS_SUB_ABS
  REAL_ABS_TRIANGLE := Session.REAL_ABS_TRIANGLE
  REAL_ABS_ZERO := Session.REAL_ABS_ZERO
  REAL_ADD_ASSOC := Session.REAL_ADD_ASSOC
  REAL_ADD_LDISTRIB := Session.REAL_ADD_LDISTRIB
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ADD_RDISTRIB := Session.REAL_ADD_RDISTRIB
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ADD_SUB := Session.REAL_ADD_SUB
  REAL_ADD_SYM := Session.REAL_ADD_SYM
  REAL_ARCH_INV := Session.REAL_ARCH_INV
  REAL_ARCH_LT := Session.REAL_ARCH_LT
  REAL_ARCH_POW_INV := Session.REAL_ARCH_POW_INV
  REAL_ARCH_SIMPLE := Session.REAL_ARCH_SIMPLE
  REAL_CLOSED_HALFSPACE_LE := SessionMultiLib.Metric.«REAL_CLOSED_HALFSPACE_LE»
  REAL_CLOSED_IN := SessionMultiLib.Metric.«REAL_CLOSED_IN»
  REAL_COMPACT_INTERVAL := SessionMultiLib.Metric.«REAL_COMPACT_INTERVAL»
  REAL_COMPACT_UNIFORMLY_CONTINUOUS := SessionMultiLib.RealAnalysis.«REAL_COMPACT_UNIFORMLY_CONTINUOUS»
/-- The core theorems expectation.ml uses. -/
def core3 : HolProbability.Expectation.CoreThms3 where
  REAL_CONTINUOUS_ON_ABS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_ABS»
  REAL_CONTINUOUS_ON_COS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_COS»
  REAL_CONTINUOUS_ON_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_ID»
  REAL_CONTINUOUS_ON_POW := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_POW»
  REAL_CONTINUOUS_ON_SIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SIN»
  REAL_CONTINUOUS_ON_SUBSET := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SUBSET»
  REAL_CONVEX_ON_LEFT_SECANT_MUL := SessionMultiLib.RealAnalysis.«REAL_CONVEX_ON_LEFT_SECANT_MUL»
  REAL_DIV_LMUL := Session.REAL_DIV_LMUL
  REAL_DIV_RMUL := Session.REAL_DIV_RMUL
  REAL_ENTIRE := Session.REAL_ENTIRE
  REAL_EQ_ADD_LCANCEL := Session.REAL_EQ_ADD_LCANCEL
  REAL_EQ_MUL_LCANCEL := Session.REAL_EQ_MUL_LCANCEL
  REAL_EUCLIDEAN_METRIC := SessionMultiLib.Metric.«REAL_EUCLIDEAN_METRIC»
  REAL_HALF := SessionMultiLib.Misc.«REAL_HALF»
  REAL_INFSUM_0 := SessionMultiLib.RealAnalysis.«REAL_INFSUM_0»
  REAL_INF_UNIQUE := Session.REAL_INF_UNIQUE
  REAL_INV_INV := Session.REAL_INV_INV
  REAL_INV_MUL := Session.REAL_INV_MUL
  REAL_INV_NEG := Session.REAL_INV_NEG
  REAL_INV_POW := Session.REAL_INV_POW
  REAL_LET_TRANS := Session.REAL_LET_TRANS
  REAL_LE_ADD := Session.REAL_LE_ADD
  REAL_LE_ADD2 := Session.REAL_LE_ADD2
  REAL_LE_ADDR := Session.REAL_LE_ADDR
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_DIV := Session.REAL_LE_DIV
  REAL_LE_DIV2_EQ := Session.REAL_LE_DIV2_EQ
  REAL_LE_INF := Session.REAL_LE_INF
  REAL_LE_INV := Session.REAL_LE_INV
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_LDIV_EQ := Session.REAL_LE_LDIV_EQ
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_LT := Session.REAL_LE_LT
  REAL_LE_MAX := Session.REAL_LE_MAX
  REAL_LE_MIN := Session.REAL_LE_MIN
  REAL_LE_MUL := Session.REAL_LE_MUL
  REAL_LE_MUL2 := Session.REAL_LE_MUL2
  REAL_LE_NEG2 := Session.REAL_LE_NEG2
  REAL_LE_POW_2 := Session.REAL_LE_POW_2
  REAL_LE_RDIV_EQ := Session.REAL_LE_RDIV_EQ
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_SQUARE := Session.REAL_LE_SQUARE
  REAL_LE_SQUARE_ABS := Session.REAL_LE_SQUARE_ABS
  REAL_LE_SUB_LADD := Session.REAL_LE_SUB_LADD
  REAL_LE_SUP := Session.REAL_LE_SUP
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LTE_TRANS := Session.REAL_LTE_TRANS
  REAL_LT_01 := Session.REAL_LT_01
  REAL_LT_ADD2 := Session.REAL_LT_ADD2
  REAL_LT_ADDR := Session.REAL_LT_ADDR
  REAL_LT_DIV := Session.REAL_LT_DIV
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_IMP_NZ := Session.REAL_LT_IMP_NZ
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_LT_INV2 := Session.REAL_LT_INV2
  REAL_LT_INV_EQ := Session.REAL_LT_INV_EQ
  REAL_LT_LDIV_EQ := Session.REAL_LT_LDIV_EQ
  REAL_LT_LE := Session.REAL_LT_LE
  REAL_LT_LMUL := Session.REAL_LT_LMUL
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_LT_MUL2 := Session.REAL_LT_MUL2
  REAL_LT_RMUL := Session.REAL_LT_RMUL
  REAL_LT_TRANS := Session.REAL_LT_TRANS
  REAL_MAX_LE := Session.REAL_MAX_LE
  REAL_MIN_LE := Session.REAL_MIN_LE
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
  REAL_NEG_LE0 := Session.REAL_NEG_LE0
  REAL_NEG_NEG := Session.REAL_NEG_NEG
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_NOT_LT := Session.REAL_NOT_LT
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_GE := Session.REAL_OF_NUM_GE
  REAL_OF_NUM_LE := Session.REAL_OF_NUM_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_MUL := Session.REAL_OF_NUM_MUL
  REAL_OF_NUM_POW := Session.REAL_OF_NUM_POW
  REAL_OF_NUM_SUB := Session.REAL_OF_NUM_SUB
  REAL_OF_NUM_SUC := Session.REAL_OF_NUM_SUC
  REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL := SessionProbability.RandomVariables.«REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL»
  REAL_OPEN_IN := SessionMultiLib.Metric.«REAL_OPEN_IN»
  REAL_PARTIAL_SUMS_LE_INFSUM := SessionMultiLib.RealAnalysis.«REAL_PARTIAL_SUMS_LE_INFSUM»
  REAL_POS := Session.REAL_POS
  REAL_POW2_ABS := Session.REAL_POW2_ABS
  REAL_POW_1_LT := Session.REAL_POW_1_LT
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_DIV := Session.REAL_POW_DIV
  REAL_POW_INV := Session.REAL_POW_INV
  REAL_POW_LE := Session.REAL_POW_LE
  REAL_POW_LE2 := Session.REAL_POW_LE2
  REAL_POW_LT := Session.REAL_POW_LT
  REAL_POW_LT2 := Session.REAL_POW_LT2
  REAL_POW_MONO_INV := Session.REAL_POW_MONO_INV
  REAL_POW_MUL := Session.REAL_POW_MUL
  REAL_POW_ONE := Session.REAL_POW_ONE
  REAL_POW_ZERO := Session.REAL_POW_ZERO
  REAL_SERIES_LMUL := SessionMultiLib.RealAnalysis.«REAL_SERIES_LMUL»
  REAL_SERIES_SUB := SessionMultiLib.RealAnalysis.«REAL_SERIES_SUB»
  REAL_SERIES_UNIQUE := SessionMultiLib.RealAnalysis.«REAL_SERIES_UNIQUE»
  REAL_SUB_0 := Session.REAL_SUB_0
  REAL_SUB_LDISTRIB := Session.REAL_SUB_LDISTRIB
  REAL_SUB_LT := Session.REAL_SUB_LT
  REAL_SUB_RDISTRIB := Session.REAL_SUB_RDISTRIB
  REAL_SUB_REFL := Session.REAL_SUB_REFL
  REAL_SUB_RZERO := Session.REAL_SUB_RZERO
  REAL_SUMMABLE_0 := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_0»
  REAL_SUMMABLE_COMPARISON := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_COMPARISON»
  REAL_SUMMABLE_EQ := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_EQ»
  REAL_SUMMABLE_LMUL := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_LMUL»
  REAL_SUMMABLE_ZETA_INTEGER := SessionMultiLib.RealAnalysis.«REAL_SUMMABLE_ZETA_INTEGER»
/-- The core theorems expectation.ml uses. -/
def core4 : HolProbability.Expectation.CoreThms4 where
  REAL_SUP_LE := Session.REAL_SUP_LE
  REAL_SUP_LE_SUBSET := Session.REAL_SUP_LE_SUBSET
  REAL_SUP_UNIQUE := Session.REAL_SUP_UNIQUE
  RIGHT_ADD_DISTRIB := Session.RIGHT_ADD_DISTRIB
  RIGHT_IMP_FORALL_THM := Session.RIGHT_IMP_FORALL_THM
  RV_PREIMAGE_GE := SessionProbability.RandomVariables.«RV_PREIMAGE_GE»
  RV_PREIMAGE_GT := SessionProbability.RandomVariables.«RV_PREIMAGE_GT»
  RV_PREIMAGE_LT := SessionProbability.RandomVariables.«RV_PREIMAGE_LT»
  SELECT_AX := Session.SELECT_AX
  SIGMA_ALGEBRA_CARRIER := SessionProbability.Measure.«SIGMA_ALGEBRA_CARRIER»
  SIGMA_ALGEBRA_COMPL := SessionProbability.Measure.«SIGMA_ALGEBRA_COMPL»
  SIGMA_ALGEBRA_DIFF := SessionProbability.Measure.«SIGMA_ALGEBRA_DIFF»
  SIGMA_ALGEBRA_EMPTY := SessionProbability.Measure.«SIGMA_ALGEBRA_EMPTY»
  SIGMA_ALGEBRA_SUBSET := SessionProbability.Measure.«SIGMA_ALGEBRA_SUBSET»
  SIGMA_ALGEBRA_UNION_COUNTABLE := SessionProbability.Measure.«SIGMA_ALGEBRA_UNION_COUNTABLE»
  SIGNED_MEASURE_DIFF := SessionProbability.Measure.«SIGNED_MEASURE_DIFF»
  SIGNED_MEASURE_FINITELY_ADDITIVE := SessionProbability.Measure.«SIGNED_MEASURE_FINITELY_ADDITIVE»
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SIMPLE_IMAGE_GEN := Session.SIMPLE_IMAGE_GEN
  SING_SUBSET := Session.SING_SUBSET
  SIN_BOUND := SessionMultiLib.Transcendentals.«SIN_BOUND»
  SKOLEM_THM := Session.SKOLEM_THM
  SQRT_POS_LT := Session.SQRT_POS_LT
  SQRT_POW_2 := Session.SQRT_POW_2
  SUBSET := Session.SUBSET
  SUBSET_ANTISYM := Session.SUBSET_ANTISYM
  SUBSET_REFL := Session.SUBSET_REFL
  SUBSET_TRANS := Session.SUBSET_TRANS
  SUBSET_UNION := Session.SUBSET_UNION
  SUBSET_UNIONS := Session.SUBSET_UNIONS
  SUBSET_UNIV := Session.SUBSET_UNIV
  SUB_0 := Session.SUB_0
  SUM_0 := Session.SUM_0
  SUM_ABS_LE := Session.SUM_ABS_LE
  SUM_ABS_NUMSEG := Session.SUM_ABS_NUMSEG
  SUM_ADD := Session.SUM_ADD
  SUM_ADD_NUMSEG := Session.SUM_ADD_NUMSEG
  SUM_ADD_SPLIT := Session.SUM_ADD_SPLIT
  SUM_CLAUSES := Session.SUM_CLAUSES
  SUM_CLAUSES_LEFT := Session.SUM_CLAUSES_LEFT
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_COMBINE_L := Session.SUM_COMBINE_L
  SUM_COMBINE_R := Session.SUM_COMBINE_R
  SUM_CONST_NUMSEG := Session.SUM_CONST_NUMSEG
  SUM_DELTA := Session.SUM_DELTA
  SUM_DIFFS_ALT := Session.SUM_DIFFS_ALT
  SUM_EQ := Session.SUM_EQ
  SUM_EQ_0 := Session.SUM_EQ_0
  SUM_EQ_0_NUMSEG := Session.SUM_EQ_0_NUMSEG
  SUM_EQ_NUMSEG := Session.SUM_EQ_NUMSEG
  SUM_IMAGE := Session.SUM_IMAGE
  SUM_LE_NUMSEG := Session.SUM_LE_NUMSEG
  SUM_LMUL := Session.SUM_LMUL
  SUM_OFFSET := Session.SUM_OFFSET
  SUM_OFFSET_0 := Session.SUM_OFFSET_0
  SUM_POS_LE := Session.SUM_POS_LE
  SUM_POS_LE_NUMSEG := Session.SUM_POS_LE_NUMSEG
  SUM_RMUL := Session.SUM_RMUL
  SUM_SING := Session.SUM_SING
  SUM_SING_NUMSEG := Session.SUM_SING_NUMSEG
  SUM_SUBSET_SIMPLE := Session.SUM_SUBSET_SIMPLE
  SUM_SUB_NUMSEG := Session.SUM_SUB_NUMSEG
  SUM_SUPERSET := Session.SUM_SUPERSET
  SUM_SWAP := Session.SUM_SWAP
  SUM_TRIV_NUMSEG := Session.SUM_TRIV_NUMSEG
  SUP := Session.SUP
  SUP_APPROACH := Session.SUP_APPROACH
  SUP_FINITE := Session.SUP_FINITE
  SUP_SING := Session.SUP_SING
  TAIL_UNION_DECREASING := SessionProbability.Independence.«TAIL_UNION_DECREASING»
  TAIL_UNION_IN_EVENTS := SessionProbability.Independence.«TAIL_UNION_IN_EVENTS»
  TENDSTO_REAL := SessionMultiLib.RealAnalysis.«TENDSTO_REAL»
  TOPSPACE_EUCLIDEANREAL := SessionMultiLib.Metric.«TOPSPACE_EUCLIDEANREAL»
  TRANSITIVE_STEPWISE_LE := Session.TRANSITIVE_STEPWISE_LE
  TRIVIAL_LIMIT_SEQUENTIALLY := SessionMultiLib.Metric.«TRIVIAL_LIMIT_SEQUENTIALLY»
  UNIONS_0 := Session.UNIONS_0
  UNIONS_1 := Session.UNIONS_1
  UNIONS_2 := Session.UNIONS_2
  UNIONS_GSPEC := Session.UNIONS_GSPEC
  UNIONS_IMAGE := Session.UNIONS_IMAGE
  UNIONS_INSERT := Session.UNIONS_INSERT
  UNIONS_UNION := Session.UNIONS_UNION
  UNION_SUBSET := Session.UNION_SUBSET
  UNIV_NOT_EMPTY := Session.UNIV_NOT_EMPTY
  VSUM_REAL := SessionMultiLib.Vectors.«VSUM_REAL»
  absolutely_continuous := SessionProbability.Measure.«absolutely_continuous»
  borel_in_INDUCT := SessionMultiLib.Metric.«borel_in_INDUCT»
  distribution := SessionProbability.RandomVariables.«distribution»
  «from» := SessionMultiLib.Misc.«from»
  indep_events_seq := SessionProbability.Independence.«indep_events_seq»
  indicator_fn := SessionProbability.RandomVariables.«indicator_fn»
  joint_distribution_fn := SessionProbability.RandomVariables.«joint_distribution_fn»
  limsup_events := SessionProbability.Independence.«limsup_events»
  num_CASES := Session.num_CASES
  num_RECURSION := Session.num_RECURSION
  num_WF := Session.num_WF
  num_WOP := Session.num_WOP
  o_DEF := Session.o_DEF
  o_THM := Session.o_THM
  positive_set := SessionProbability.Measure.«positive_set»
  prob_carrier := SessionProbability.Measure.«prob_carrier»
  random_variable := SessionProbability.RandomVariables.«random_variable»
  real_bounded := SessionMultiLib.Metric.«real_bounded»
  real_continuous_on := SessionMultiLib.RealAnalysis.«real_continuous_on»
  real_div := Session.real_div
  real_ge := Session.real_ge
  real_gt := Session.real_gt
  real_infsum := SessionMultiLib.RealAnalysis.«real_infsum»
  real_interval := SessionMultiLib.Misc.«real_interval»
  real_max := Session.real_max
  real_min := Session.real_min
  real_open := SessionMultiLib.Metric.«real_open»
  real_pow := Session.real_pow
  real_sub := Session.real_sub
  real_summable := SessionMultiLib.RealAnalysis.«real_summable»
  real_sums := SessionMultiLib.RealAnalysis.«real_sums»
  real_uniformly_continuous_on := SessionMultiLib.RealAnalysis.«real_uniformly_continuous_on»
  sigma_algebra := SessionProbability.Measure.«sigma_algebra»
  signed_measure := SessionProbability.Measure.«signed_measure»
  tendsto_real := SessionMultiLib.RealAnalysis.«tendsto_real»

/-- What expectation.ml uses from Session. -/
def deps : HolProbability.Expectation.ExpectationDeps where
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
  REAL_RAT_EQ_CONV := Session.REAL_RAT_EQ_CONV
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  SELECT_CONV t := pure (Session.SELECT_CONV t)
  prove_recursive_functions_exist ax t :=
  ExceptT.mk (Session.prove_recursive_functions_exist ax t)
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

/- The bundles, in expectation.ml order. -/
initialize BExpectation01 : HolProbability.Expectation.Expectation01 ←
  ioB "setupExpectation01" (HolProbability.Expectation.setupExpectation01 deps).run
initialize BExpectation02 : HolProbability.Expectation.Expectation02 ←
  ioB "setupExpectation02" (HolProbability.Expectation.setupExpectation02 deps BExpectation01).run
initialize BExpectation03 : HolProbability.Expectation.Expectation03 ←
  ioB "setupExpectation03" (HolProbability.Expectation.setupExpectation03 deps BExpectation01 BExpectation02).run
initialize BExpectation04 : HolProbability.Expectation.Expectation04 ←
  ioB "setupExpectation04" (HolProbability.Expectation.setupExpectation04 deps BExpectation01 BExpectation03).run
initialize BExpectation05 : HolProbability.Expectation.Expectation05 ←
  ioB "setupExpectation05" (HolProbability.Expectation.setupExpectation05 deps BExpectation01 BExpectation02 BExpectation03 BExpectation04).run
initialize BExpectation06 : HolProbability.Expectation.Expectation06 ←
  ioB "setupExpectation06" (HolProbability.Expectation.setupExpectation06 deps BExpectation01 BExpectation03 BExpectation05).run
initialize BExpectation07 : HolProbability.Expectation.Expectation07 ←
  ioB "setupExpectation07" (HolProbability.Expectation.setupExpectation07 deps BExpectation01 BExpectation03 BExpectation05 BExpectation06).run
initialize BExpectation08 : HolProbability.Expectation.Expectation08 ←
  ioB "setupExpectation08" (HolProbability.Expectation.setupExpectation08 deps BExpectation01 BExpectation02 BExpectation03 BExpectation04 BExpectation06 BExpectation07).run
initialize BExpectation09 : HolProbability.Expectation.Expectation09 ←
  ioB "setupExpectation09" (HolProbability.Expectation.setupExpectation09 deps BExpectation01 BExpectation03 BExpectation04 BExpectation05 BExpectation06 BExpectation07 BExpectation08).run
initialize BExpectation10 : HolProbability.Expectation.Expectation10 ←
  ioB "setupExpectation10" (HolProbability.Expectation.setupExpectation10 deps BExpectation01 BExpectation03 BExpectation06 BExpectation07 BExpectation08 BExpectation09).run
initialize BExpectation11 : HolProbability.Expectation.Expectation11 ←
  ioB "setupExpectation11" (HolProbability.Expectation.setupExpectation11 deps BExpectation01 BExpectation03 BExpectation06 BExpectation07 BExpectation08 BExpectation09 BExpectation10).run
initialize BExpectation12 : HolProbability.Expectation.Expectation12 ←
  ioB "setupExpectation12" (HolProbability.Expectation.setupExpectation12 deps BExpectation01 BExpectation06 BExpectation08 BExpectation09 BExpectation10 BExpectation11).run
initialize BExpectation13 : HolProbability.Expectation.Expectation13 ←
  ioB "setupExpectation13" (HolProbability.Expectation.setupExpectation13 deps BExpectation01 BExpectation02 BExpectation04 BExpectation05 BExpectation06 BExpectation08 BExpectation09 BExpectation10 BExpectation11 BExpectation12).run
initialize BExpectation14 : HolProbability.Expectation.Expectation14 ←
  ioB "setupExpectation14" (HolProbability.Expectation.setupExpectation14 deps BExpectation01 BExpectation05 BExpectation06 BExpectation07 BExpectation10 BExpectation12 BExpectation13).run
initialize BExpectation15 : HolProbability.Expectation.Expectation15 ←
  ioB "setupExpectation15" (HolProbability.Expectation.setupExpectation15 deps BExpectation01 BExpectation02 BExpectation06 BExpectation07 BExpectation08 BExpectation09 BExpectation10 BExpectation14).run
initialize BExpectation16 : HolProbability.Expectation.Expectation16 ←
  ioB "setupExpectation16" (HolProbability.Expectation.setupExpectation16 deps BExpectation01 BExpectation02 BExpectation03 BExpectation14 BExpectation15).run
initialize BExpectation17 : HolProbability.Expectation.Expectation17 ←
  ioB "setupExpectation17" (HolProbability.Expectation.setupExpectation17 deps BExpectation01 BExpectation06 BExpectation08 BExpectation09 BExpectation13 BExpectation14 BExpectation15).run
initialize BExpectation18 : HolProbability.Expectation.Expectation18 ←
  ioB "setupExpectation18" (HolProbability.Expectation.setupExpectation18 deps BExpectation01 BExpectation06 BExpectation08 BExpectation09 BExpectation11 BExpectation12 BExpectation13 BExpectation14 BExpectation15 BExpectation16 BExpectation17).run
initialize BExpectation19 : HolProbability.Expectation.Expectation19 ←
  ioB "setupExpectation19" (HolProbability.Expectation.setupExpectation19 deps BExpectation01 BExpectation03 BExpectation04 BExpectation06 BExpectation09 BExpectation11 BExpectation12).run
initialize BExpectation20 : HolProbability.Expectation.Expectation20 ←
  ioB "setupExpectation20" (HolProbability.Expectation.setupExpectation20 deps BExpectation01 BExpectation04 BExpectation09 BExpectation19).run
initialize BExpectation21 : HolProbability.Expectation.Expectation21 ←
  ioB "setupExpectation21" (HolProbability.Expectation.setupExpectation21 deps BExpectation01 BExpectation06 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation15 BExpectation18 BExpectation20).run
initialize BExpectation22 : HolProbability.Expectation.Expectation22 ←
  ioB "setupExpectation22" (HolProbability.Expectation.setupExpectation22 deps BExpectation01 BExpectation06 BExpectation08 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation13 BExpectation18 BExpectation21).run
initialize BExpectation23 : HolProbability.Expectation.Expectation23 ←
  ioB "setupExpectation23" (HolProbability.Expectation.setupExpectation23 deps BExpectation01 BExpectation02 BExpectation04 BExpectation05 BExpectation06 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation13).run
initialize BExpectation24 : HolProbability.Expectation.Expectation24 ←
  ioB "setupExpectation24" (HolProbability.Expectation.setupExpectation24 deps BExpectation01 BExpectation02 BExpectation04 BExpectation05 BExpectation06 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation13 BExpectation23).run
initialize BExpectation25 : HolProbability.Expectation.Expectation25 ←
  ioB "setupExpectation25" (HolProbability.Expectation.setupExpectation25 deps BExpectation01 BExpectation06 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation13 BExpectation18 BExpectation24).run
initialize BExpectation26 : HolProbability.Expectation.Expectation26 ←
  ioB "setupExpectation26" (HolProbability.Expectation.setupExpectation26 deps BExpectation01 BExpectation06 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation13 BExpectation18 BExpectation25).run
initialize BExpectation27 : HolProbability.Expectation.Expectation27 ←
  ioB "setupExpectation27" (HolProbability.Expectation.setupExpectation27 deps BExpectation02 BExpectation05 BExpectation06 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation14 BExpectation18 BExpectation24 BExpectation25 BExpectation26).run
initialize BExpectation28 : HolProbability.Expectation.Expectation28 ←
  ioB "setupExpectation28" (HolProbability.Expectation.setupExpectation28 deps BExpectation01 BExpectation06 BExpectation08 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation13 BExpectation24 BExpectation27).run
initialize BExpectation29 : HolProbability.Expectation.Expectation29 ←
  ioB "setupExpectation29" (HolProbability.Expectation.setupExpectation29 deps BExpectation02 BExpectation05 BExpectation09 BExpectation10 BExpectation11 BExpectation18 BExpectation21 BExpectation24 BExpectation28).run
initialize BExpectation30 : HolProbability.Expectation.Expectation30 ←
  ioB "setupExpectation30" (HolProbability.Expectation.setupExpectation30 deps BExpectation01 BExpectation06 BExpectation08 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation13 BExpectation18 BExpectation21 BExpectation22 BExpectation25 BExpectation29).run
initialize BExpectation31 : HolProbability.Expectation.Expectation31 ←
  ioB "setupExpectation31" (HolProbability.Expectation.setupExpectation31 deps BExpectation01 BExpectation03 BExpectation06 BExpectation09 BExpectation10 BExpectation11 BExpectation12 BExpectation18 BExpectation22 BExpectation25 BExpectation30).run
initialize BExpectation32 : HolProbability.Expectation.Expectation32 ←
  ioB "setupExpectation32" (HolProbability.Expectation.setupExpectation32 deps BExpectation01 BExpectation03 BExpectation06 BExpectation07 BExpectation10 BExpectation11 BExpectation14 BExpectation18 BExpectation25 BExpectation31).run
initialize BExpectation33 : HolProbability.Expectation.Expectation33 ←
  ioB "setupExpectation33" (HolProbability.Expectation.setupExpectation33 deps BExpectation01 BExpectation03 BExpectation06 BExpectation11 BExpectation25 BExpectation30 BExpectation31 BExpectation32).run
initialize BExpectation34 : HolProbability.Expectation.Expectation34 ←
  ioB "setupExpectation34" (HolProbability.Expectation.setupExpectation34 deps BExpectation11 BExpectation25 BExpectation33).run

-- Expectation01
def OPEN_HALFLINE_AS_UNION_BACKWARD : thm := BExpectation01.OPEN_HALFLINE_AS_UNION_BACKWARD
def OPEN_HALFLINE_AS_UNION_FORWARD : thm := BExpectation01.OPEN_HALFLINE_AS_UNION_FORWARD
def OPEN_HALFLINE_AS_UNION : thm := BExpectation01.OPEN_HALFLINE_AS_UNION
def RANDOM_VARIABLE_LEVEL_SET : thm := BExpectation01.RANDOM_VARIABLE_LEVEL_SET
def RANDOM_VARIABLE_OPEN_INTERVAL : thm := BExpectation01.RANDOM_VARIABLE_OPEN_INTERVAL
def REAL_OPEN_HALFSPACE_LT : thm := BExpectation01.REAL_OPEN_HALFSPACE_LT
def RANDOM_VARIABLE_PREIMAGE_OPEN : thm := BExpectation01.RANDOM_VARIABLE_PREIMAGE_OPEN
def CONTINUOUS_MAP_EUCLIDEANREAL : thm := BExpectation01.CONTINUOUS_MAP_EUCLIDEANREAL
def RANDOM_VARIABLE_COMP_CONTINUOUS : thm := BExpectation01.RANDOM_VARIABLE_COMP_CONTINUOUS
def RANDOM_VARIABLE_MAX : thm := BExpectation01.RANDOM_VARIABLE_MAX
def RANDOM_VARIABLE_MIN : thm := BExpectation01.RANDOM_VARIABLE_MIN
def RANDOM_VARIABLE_ABS : thm := BExpectation01.RANDOM_VARIABLE_ABS
def simple_rv : thm := BExpectation01.simple_rv
def SIMPLE_RV_CONST : thm := BExpectation01.SIMPLE_RV_CONST
def SIMPLE_RV_INDICATOR : thm := BExpectation01.SIMPLE_RV_INDICATOR
def RANDOM_VARIABLE_SHIFT : thm := BExpectation01.RANDOM_VARIABLE_SHIFT
def RANDOM_VARIABLE_SUB_CONST : thm := BExpectation01.RANDOM_VARIABLE_SUB_CONST
def RANDOM_VARIABLE_POS_PART : thm := BExpectation01.RANDOM_VARIABLE_POS_PART
def RANDOM_VARIABLE_NEG_PART : thm := BExpectation01.RANDOM_VARIABLE_NEG_PART
def RANDOM_VARIABLE_SQUARE : thm := BExpectation01.RANDOM_VARIABLE_SQUARE
def NEG_DIV_NEG : thm := BExpectation01.NEG_DIV_NEG
def MUL_LNEG_LE : thm := BExpectation01.MUL_LNEG_LE
def RANDOM_VARIABLE_CMUL : thm := BExpectation01.RANDOM_VARIABLE_CMUL
def REAL_ARCH_INV_SUC : thm := BExpectation01.REAL_ARCH_INV_SUC
def SUM_OPEN_HALFLINE_AS_RATIONAL_UNION : thm := BExpectation01.SUM_OPEN_HALFLINE_AS_RATIONAL_UNION
def COUNTABLE_RATIONAL_SETS : thm := BExpectation01.COUNTABLE_RATIONAL_SETS
def RANDOM_VARIABLE_ADD : thm := BExpectation01.RANDOM_VARIABLE_ADD
def RANDOM_VARIABLE_SUB : thm := BExpectation01.RANDOM_VARIABLE_SUB
def RV_LEVEL_LE_RV : thm := BExpectation01.RV_LEVEL_LE_RV
def PROB_CARRIER_NONEMPTY : thm := BExpectation01.PROB_CARRIER_NONEMPTY
def simple_expectation : thm := BExpectation01.simple_expectation
def SET_IN_SIMP : thm := BExpectation01.SET_IN_SIMP
def SIMPLE_EXPECTATION_CONST : thm := BExpectation01.SIMPLE_EXPECTATION_CONST
def INDICATOR_FN_ETA : thm := BExpectation01.INDICATOR_FN_ETA
def SIMPLE_EXPECTATION_INDICATOR : thm := BExpectation01.SIMPLE_EXPECTATION_INDICATOR
def SIMPLE_EXPECTATION_POS : thm := BExpectation01.SIMPLE_EXPECTATION_POS
def SIMPLE_EXPECTATION_CMUL : thm := BExpectation01.SIMPLE_EXPECTATION_CMUL
def SIMPLE_RV_ADD : thm := BExpectation01.SIMPLE_RV_ADD
def null_event : thm := BExpectation01.null_event
def almost_surely : thm := BExpectation01.almost_surely
def NULL_EVENT_EMPTY : thm := BExpectation01.NULL_EVENT_EMPTY

-- Expectation02
def NULL_EVENT_SUBSET : thm := BExpectation02.NULL_EVENT_SUBSET
def NULL_EVENT_UNION : thm := BExpectation02.NULL_EVENT_UNION
def NULL_EVENT_COUNTABLE_UNION : thm := BExpectation02.NULL_EVENT_COUNTABLE_UNION
def NULL_EVENT_COMPL_ONE : thm := BExpectation02.NULL_EVENT_COMPL_ONE
def NULL_EVENT_INTER : thm := BExpectation02.NULL_EVENT_INTER
def NULL_EVENT_DIFF : thm := BExpectation02.NULL_EVENT_DIFF
def NULL_EVENT_COMPL : thm := BExpectation02.NULL_EVENT_COMPL
def NULL_EVENT_IFF_PROB_ZERO : thm := BExpectation02.NULL_EVENT_IFF_PROB_ZERO
def ALMOST_SURELY_INTER : thm := BExpectation02.ALMOST_SURELY_INTER
def ALMOST_SURELY_EVENT : thm := BExpectation02.ALMOST_SURELY_EVENT
def ALMOST_SURELY_FROM_PROB_ONE : thm := BExpectation02.ALMOST_SURELY_FROM_PROB_ONE
def ALMOST_SURELY_COUNTABLE_INTER : thm := BExpectation02.ALMOST_SURELY_COUNTABLE_INTER
def ALMOST_SURELY_UNION : thm := BExpectation02.ALMOST_SURELY_UNION
def ALMOST_SURELY_CARRIER : thm := BExpectation02.ALMOST_SURELY_CARRIER
def ALMOST_SURELY_EQ : thm := BExpectation02.ALMOST_SURELY_EQ
def liminf_events : thm := BExpectation02.liminf_events
def LIMINF_EVENTS_ALT : thm := BExpectation02.LIMINF_EVENTS_ALT
def LIMINF_SUBSET_LIMSUP : thm := BExpectation02.LIMINF_SUBSET_LIMSUP
def LIMINF_EVENTS_IN_EVENTS : thm := BExpectation02.LIMINF_EVENTS_IN_EVENTS
def distribution_fn : thm := BExpectation02.distribution_fn
def DIST_FN_IN_EVENTS : thm := BExpectation02.DIST_FN_IN_EVENTS
def DIST_FN_NONNEG : thm := BExpectation02.DIST_FN_NONNEG
def DIST_FN_LE_1 : thm := BExpectation02.DIST_FN_LE_1
def DIST_FN_MONO : thm := BExpectation02.DIST_FN_MONO
def indep_rv : thm := BExpectation02.indep_rv
def INDEP_RV_SYM : thm := BExpectation02.INDEP_RV_SYM
def INDEP_RV_IMP_RV : thm := BExpectation02.INDEP_RV_IMP_RV
def INDEP_RV_DIST_FN : thm := BExpectation02.INDEP_RV_DIST_FN
def DISTRIBUTION_CDF : thm := BExpectation02.DISTRIBUTION_CDF
def JOINT_DISTRIBUTION_LE_MARGINAL_X : thm := BExpectation02.JOINT_DISTRIBUTION_LE_MARGINAL_X
def INDEP_RV_JOINT_DISTRIBUTION : thm := BExpectation02.INDEP_RV_JOINT_DISTRIBUTION
def SIGMA_ALGEBRA_POWERSET : thm := BExpectation02.SIGMA_ALGEBRA_POWERSET
def SIGMA_ALGEBRA_POWERSET_CARRIER : thm := BExpectation02.SIGMA_ALGEBRA_POWERSET_CARRIER
def sigma_generated : thm := BExpectation02.sigma_generated
def SIGMA_GENERATED_SUPERSET : thm := BExpectation02.SIGMA_GENERATED_SUPERSET
def IN_SIGMA_GENERATED_GEN : thm := BExpectation02.IN_SIGMA_GENERATED_GEN
def SIGMA_GENERATED_MEM : thm := BExpectation02.SIGMA_GENERATED_MEM
def SIGMA_GENERATED_CARRIER : thm := BExpectation02.SIGMA_GENERATED_CARRIER
def SIGMA_GENERATED_IS_SIGMA_ALGEBRA : thm := BExpectation02.SIGMA_GENERATED_IS_SIGMA_ALGEBRA
def SIGMA_GENERATED_MINIMAL : thm := BExpectation02.SIGMA_GENERATED_MINIMAL
def pi_system : thm := BExpectation02.pi_system
def SIGMA_ALGEBRA_IS_PI_SYSTEM : thm := BExpectation02.SIGMA_ALGEBRA_IS_PI_SYSTEM
def lambda_system : thm := BExpectation02.lambda_system
def LAMBDA_SYSTEM_EMPTY : thm := BExpectation02.LAMBDA_SYSTEM_EMPTY
def LAMBDA_SYSTEM_UNION2 : thm := BExpectation02.LAMBDA_SYSTEM_UNION2
def LAMBDA_SYSTEM_DIFF : thm := BExpectation02.LAMBDA_SYSTEM_DIFF
def COUNTABLE_UNION_DISJOINT_DECOMP : thm := BExpectation02.COUNTABLE_UNION_DISJOINT_DECOMP
def COUNTABLE_DISJOINT_DECOMP_DISJOINT : thm := BExpectation02.COUNTABLE_DISJOINT_DECOMP_DISJOINT
def LAMBDA_SYSTEM_INTER_IMP_SIGMA : thm := BExpectation02.LAMBDA_SYSTEM_INTER_IMP_SIGMA
def lambda_generated : thm := BExpectation02.lambda_generated
def LAMBDA_GENERATED_MEM : thm := BExpectation02.LAMBDA_GENERATED_MEM
def LAMBDA_GENERATED_IS_LAMBDA : thm := BExpectation02.LAMBDA_GENERATED_IS_LAMBDA
def LAMBDA_GENERATED_SUBSET : thm := BExpectation02.LAMBDA_GENERATED_SUBSET
def LAMBDA_GENERATED_MINIMAL : thm := BExpectation02.LAMBDA_GENERATED_MINIMAL

-- Expectation03
def LAMBDA_GENERATED_SUBSET_U : thm := BExpectation03.LAMBDA_GENERATED_SUBSET_U
def LAMBDA_GENERATED_GA_IS_LAMBDA : thm := BExpectation03.LAMBDA_GENERATED_GA_IS_LAMBDA
def LAMBDA_GENERATED_INTER_PI : thm := BExpectation03.LAMBDA_GENERATED_INTER_PI
def LAMBDA_GENERATED_INTER_CLOSED : thm := BExpectation03.LAMBDA_GENERATED_INTER_CLOSED
def DYNKIN_PI_LAMBDA : thm := BExpectation03.DYNKIN_PI_LAMBDA
def PROB_FINITE_ADDITIVE_IMAGE : thm := BExpectation03.PROB_FINITE_ADDITIVE_IMAGE
def JOINT_LEVEL_SETS_DISJOINT_Y : thm := BExpectation03.JOINT_LEVEL_SETS_DISJOINT_Y
def PROB_LEVEL_SET_AS_SUM : thm := BExpectation03.PROB_LEVEL_SET_AS_SUM
def SIMPLE_EXPECTATION_DOUBLE_SUM : thm := BExpectation03.SIMPLE_EXPECTATION_DOUBLE_SUM
def SUM_SUPPORT_EQ : thm := BExpectation03.SUM_SUPPORT_EQ
def INNER_SUM_REINDEX : thm := BExpectation03.INNER_SUM_REINDEX
def SIMPLE_EXPECTATION_ADD : thm := BExpectation03.SIMPLE_EXPECTATION_ADD
def SIMPLE_RV_CMUL : thm := BExpectation03.SIMPLE_RV_CMUL
def SIMPLE_RV_NEG : thm := BExpectation03.SIMPLE_RV_NEG
def SIMPLE_RV_SUB : thm := BExpectation03.SIMPLE_RV_SUB
def SIMPLE_RV_ABS : thm := BExpectation03.SIMPLE_RV_ABS
def SIMPLE_RV_MUL : thm := BExpectation03.SIMPLE_RV_MUL
def SIMPLE_RV_SQUARE : thm := BExpectation03.SIMPLE_RV_SQUARE
def SIMPLE_EXPECTATION_NEG : thm := BExpectation03.SIMPLE_EXPECTATION_NEG
def SIMPLE_EXPECTATION_SUB : thm := BExpectation03.SIMPLE_EXPECTATION_SUB
def SIMPLE_EXPECTATION_MONO : thm := BExpectation03.SIMPLE_EXPECTATION_MONO
def SIMPLE_EXPECTATION_ABS_LE : thm := BExpectation03.SIMPLE_EXPECTATION_ABS_LE

-- Expectation04
def MARKOV_INEQUALITY_SIMPLE : thm := BExpectation04.MARKOV_INEQUALITY_SIMPLE
def SIMPLE_EXPECTATION_QUADRATIC : thm := BExpectation04.SIMPLE_EXPECTATION_QUADRATIC
def SIMPLE_EXPECTATION_CAUCHY_SCHWARZ : thm := BExpectation04.SIMPLE_EXPECTATION_CAUCHY_SCHWARZ
def simple_variance : thm := BExpectation04.simple_variance
def SIMPLE_VARIANCE_NONNEG : thm := BExpectation04.SIMPLE_VARIANCE_NONNEG
def SIMPLE_VARIANCE_ALT : thm := BExpectation04.SIMPLE_VARIANCE_ALT
def CHEBYSHEV_INEQUALITY_SIMPLE : thm := BExpectation04.CHEBYSHEV_INEQUALITY_SIMPLE
def SIMPLE_VARIANCE_CMUL : thm := BExpectation04.SIMPLE_VARIANCE_CMUL
def converges_in_prob : thm := BExpectation04.converges_in_prob
def converges_as : thm := BExpectation04.converges_as
def converges_in_prob_const : thm := BExpectation04.converges_in_prob_const
def simple_converges_L2 : thm := BExpectation04.simple_converges_L2
def SIMPLE_CHEBYSHEV_CONVERGENCE : thm := BExpectation04.SIMPLE_CHEBYSHEV_CONVERGENCE
def simple_covariance : thm := BExpectation04.simple_covariance
def SIMPLE_VARIANCE_ADD : thm := BExpectation04.SIMPLE_VARIANCE_ADD
def SIMPLE_VARIANCE_ADD_UNCORRELATED : thm := BExpectation04.SIMPLE_VARIANCE_ADD_UNCORRELATED
def SIMPLE_RV_SUM_NUMSEG : thm := BExpectation04.SIMPLE_RV_SUM_NUMSEG
def SIMPLE_EXPECTATION_SUM_NUMSEG : thm := BExpectation04.SIMPLE_EXPECTATION_SUM_NUMSEG
def SIMPLE_COVARIANCE_ADD_LEFT : thm := BExpectation04.SIMPLE_COVARIANCE_ADD_LEFT
def SIMPLE_COVARIANCE_SUM_LEFT : thm := BExpectation04.SIMPLE_COVARIANCE_SUM_LEFT
def SIMPLE_VARIANCE_SUM_UNCORRELATED : thm := BExpectation04.SIMPLE_VARIANCE_SUM_UNCORRELATED
def SIMPLE_EXPECTATION_POW2_DIV : thm := BExpectation04.SIMPLE_EXPECTATION_POW2_DIV
def SIMPLE_EXPECTATION_SUM_ZERO : thm := BExpectation04.SIMPLE_EXPECTATION_SUM_ZERO
def SIMPLE_VARIANCE_SUM_IID : thm := BExpectation04.SIMPLE_VARIANCE_SUM_IID
def WEAK_LAW_OF_LARGE_NUMBERS_SIMPLE : thm := BExpectation04.WEAK_LAW_OF_LARGE_NUMBERS_SIMPLE
def NUM_SQRT_EXISTS : thm := BExpectation04.NUM_SQRT_EXISTS

-- Expectation05
def SUMMABLE_INV_SUC_SQUARES : thm := BExpectation05.SUMMABLE_INV_SUC_SQUARES
def REALLIM_SUBSEQUENCE_SQUARES : thm := BExpectation05.REALLIM_SUBSEQUENCE_SQUARES
def BCL1_CONVERGENCE : thm := BExpectation05.BCL1_CONVERGENCE
def SIMPLE_SLLN_SUBSEQ : thm := BExpectation05.SIMPLE_SLLN_SUBSEQ
def ALMOST_SURELY_SUBSET : thm := BExpectation05.ALMOST_SURELY_SUBSET
def SAMPLE_MEAN_INTERPOLATION : thm := BExpectation05.SAMPLE_MEAN_INTERPOLATION
def CROSS_MULT_BOUND : thm := BExpectation05.CROSS_MULT_BOUND
def REAL_LE_INV_CROSS : thm := BExpectation05.REAL_LE_INV_CROSS
def GAP_LIMIT : thm := BExpectation05.GAP_LIMIT
def STRONG_LAW_OF_LARGE_NUMBERS_SIMPLE : thm := BExpectation05.STRONG_LAW_OF_LARGE_NUMBERS_SIMPLE
def nonneg_simple_fn_approx : thm := BExpectation05.nonneg_simple_fn_approx
def NONNEG_APPROX_INDEX_FINITE : thm := BExpectation05.NONNEG_APPROX_INDEX_FINITE
def NONNEG_APPROX_SET_FINITE : thm := BExpectation05.NONNEG_APPROX_SET_FINITE
def NONNEG_APPROX_INDEX_NONEMPTY : thm := BExpectation05.NONNEG_APPROX_INDEX_NONEMPTY
def NONNEG_APPROX_SET_NONEMPTY : thm := BExpectation05.NONNEG_APPROX_SET_NONEMPTY
def NONNEG_SIMPLE_FN_APPROX_NONNEG : thm := BExpectation05.NONNEG_SIMPLE_FN_APPROX_NONNEG
def NONNEG_SIMPLE_FN_APPROX_LE : thm := BExpectation05.NONNEG_SIMPLE_FN_APPROX_LE
def NONNEG_SIMPLE_FN_APPROX_IN_GRID : thm := BExpectation05.NONNEG_SIMPLE_FN_APPROX_IN_GRID
def NONNEG_SIMPLE_FN_APPROX_RV : thm := BExpectation05.NONNEG_SIMPLE_FN_APPROX_RV

-- Expectation06
def NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV : thm := BExpectation06.NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV
def NONNEG_SIMPLE_FN_APPROX_MONO : thm := BExpectation06.NONNEG_SIMPLE_FN_APPROX_MONO
def NONNEG_SIMPLE_FN_APPROX_GAP : thm := BExpectation06.NONNEG_SIMPLE_FN_APPROX_GAP
def NONNEG_SIMPLE_FN_APPROX_CONVERGES : thm := BExpectation06.NONNEG_SIMPLE_FN_APPROX_CONVERGES
def nn_expectation : thm := BExpectation06.nn_expectation
def NN_EXPECT_SET_NONEMPTY : thm := BExpectation06.NN_EXPECT_SET_NONEMPTY
def NN_EXPECTATION_SIMPLE : thm := BExpectation06.NN_EXPECTATION_SIMPLE
def BOUNDED_NN_EXPECTATION_MONO : thm := BExpectation06.BOUNDED_NN_EXPECTATION_MONO
def SIMPLE_RV_BOUNDED : thm := BExpectation06.SIMPLE_RV_BOUNDED
def SIMPLE_RV_GE_EVENT : thm := BExpectation06.SIMPLE_RV_GE_EVENT
def SIMPLE_EXPECTATION_GE_ON_EVENT : thm := BExpectation06.SIMPLE_EXPECTATION_GE_ON_EVENT
def BOUNDED_NN_EXPECTATION_GE_SIMPLE : thm := BExpectation06.BOUNDED_NN_EXPECTATION_GE_SIMPLE
def NN_EXPECTATION_UPPER_BOUND : thm := BExpectation06.NN_EXPECTATION_UPPER_BOUND
def NN_EXPECTATION_LE_FROM_SIMPLE : thm := BExpectation06.NN_EXPECTATION_LE_FROM_SIMPLE
def NN_EXPECTATION_ADD_GE : thm := BExpectation06.NN_EXPECTATION_ADD_GE
def SIMPLE_RV_MAX : thm := BExpectation06.SIMPLE_RV_MAX
def integrable : thm := BExpectation06.integrable
def expectation : thm := BExpectation06.expectation
def INTEGRABLE_SIMPLE : thm := BExpectation06.INTEGRABLE_SIMPLE
def EXPECTATION_SIMPLE_AGREE : thm := BExpectation06.EXPECTATION_SIMPLE_AGREE
def SIMPLE_EXPECTATION_EXT : thm := BExpectation06.SIMPLE_EXPECTATION_EXT
def SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER : thm := BExpectation06.SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER
def REAL_LE_FROM_SCALE : thm := BExpectation06.REAL_LE_FROM_SCALE

-- Expectation07
def SIMPLE_MCT_NN_EXPECTATION : thm := BExpectation07.SIMPLE_MCT_NN_EXPECTATION
def BOUNDED_NN_EXPECTATION_ADD : thm := BExpectation07.BOUNDED_NN_EXPECTATION_ADD
def REAL_SUB_MUL_FACTOR : thm := BExpectation07.REAL_SUB_MUL_FACTOR
def SIMPLE_RV_GAP_BELOW : thm := BExpectation07.SIMPLE_RV_GAP_BELOW

-- Expectation08
def INDEP_RV_POINT_MASS : thm := BExpectation08.INDEP_RV_POINT_MASS
def REAL_MUL_4_FACTOR : thm := BExpectation08.REAL_MUL_4_FACTOR
def SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS : thm := BExpectation08.SIMPLE_RV_LEVEL_SET_INTER_IN_EVENTS
def SIMPLE_RV_CMUL_INDICATOR_PAIR : thm := BExpectation08.SIMPLE_RV_CMUL_INDICATOR_PAIR
def SIMPLE_EXPECTATION_CMUL_INDICATOR_PAIR : thm := BExpectation08.SIMPLE_EXPECTATION_CMUL_INDICATOR_PAIR
def SIMPLE_RV_PRODUCT_SUM_INDICATOR : thm := BExpectation08.SIMPLE_RV_PRODUCT_SUM_INDICATOR
def SIMPLE_RV_SUM_FINITE : thm := BExpectation08.SIMPLE_RV_SUM_FINITE
def SIMPLE_EXPECTATION_SUM_FINITE : thm := BExpectation08.SIMPLE_EXPECTATION_SUM_FINITE
def SIMPLE_EXPECTATION_PRODUCT_DOUBLE_SUM : thm := BExpectation08.SIMPLE_EXPECTATION_PRODUCT_DOUBLE_SUM
def SIMPLE_EXPECTATION_PRODUCT_INDEP : thm := BExpectation08.SIMPLE_EXPECTATION_PRODUCT_INDEP
def SIMPLE_COVARIANCE_ALT : thm := BExpectation08.SIMPLE_COVARIANCE_ALT
def SIMPLE_COVARIANCE_INDEP : thm := BExpectation08.SIMPLE_COVARIANCE_INDEP
def variance : thm := BExpectation08.variance
def char_fn_re : thm := BExpectation08.char_fn_re
def char_fn_im : thm := BExpectation08.char_fn_im
def cdf : thm := BExpectation08.cdf
def INTEGRABLE_BOUNDED : thm := BExpectation08.INTEGRABLE_BOUNDED
def VARIANCE_SIMPLE : thm := BExpectation08.VARIANCE_SIMPLE
def NN_EXPECTATION_EXT : thm := BExpectation08.NN_EXPECTATION_EXT

-- Expectation09
def NN_EXPECTATION_POS : thm := BExpectation09.NN_EXPECTATION_POS
def EXPECTATION_EXT : thm := BExpectation09.EXPECTATION_EXT
def EXPECTATION_CONST : thm := BExpectation09.EXPECTATION_CONST
def BOUNDED_EXPECTATION_POS : thm := BExpectation09.BOUNDED_EXPECTATION_POS
def SIMPLE_CHEBYSHEV_INEQUALITY : thm := BExpectation09.SIMPLE_CHEBYSHEV_INEQUALITY
def SIMPLE_STRONG_LAW_OF_LARGE_NUMBERS : thm := BExpectation09.SIMPLE_STRONG_LAW_OF_LARGE_NUMBERS
def covariance : thm := BExpectation09.covariance
def COVARIANCE_SIMPLE_AGREE : thm := BExpectation09.COVARIANCE_SIMPLE_AGREE
def EXPECTATION_PRODUCT_INDEP_SIMPLE : thm := BExpectation09.EXPECTATION_PRODUCT_INDEP_SIMPLE
def COVARIANCE_INDEP_SIMPLE : thm := BExpectation09.COVARIANCE_INDEP_SIMPLE
def VARIANCE_SUM_UNCORRELATED_SIMPLE : thm := BExpectation09.VARIANCE_SUM_UNCORRELATED_SIMPLE
def VARIANCE_SUM_IID : thm := BExpectation09.VARIANCE_SUM_IID
def converges_L2 : thm := BExpectation09.converges_L2
def CONVERGES_L2_AGREE : thm := BExpectation09.CONVERGES_L2_AGREE
def REAL_MAX_MUL_NONNEG : thm := BExpectation09.REAL_MAX_MUL_NONNEG
def BOUNDED_NN_EXPECTATION_CMUL : thm := BExpectation09.BOUNDED_NN_EXPECTATION_CMUL
def EXPECTATION_NEG : thm := BExpectation09.EXPECTATION_NEG
def EXPECTATION_CMUL_NONNEG : thm := BExpectation09.EXPECTATION_CMUL_NONNEG
def BOUNDED_EXPECTATION_CMUL : thm := BExpectation09.BOUNDED_EXPECTATION_CMUL
def BOUNDED_EXPECTATION_ADD : thm := BExpectation09.BOUNDED_EXPECTATION_ADD
def BOUNDED_EXPECTATION_MONO : thm := BExpectation09.BOUNDED_EXPECTATION_MONO
def EXPECTATION_BOUND : thm := BExpectation09.EXPECTATION_BOUND
def BOUNDED_EXPECTATION_SUB : thm := BExpectation09.BOUNDED_EXPECTATION_SUB
def EXPECTATION_AFFINE : thm := BExpectation09.EXPECTATION_AFFINE
def RANDOM_VARIABLE_MUL : thm := BExpectation09.RANDOM_VARIABLE_MUL
def COVARIANCE_SYM : thm := BExpectation09.COVARIANCE_SYM
def COVARIANCE_SELF : thm := BExpectation09.COVARIANCE_SELF

-- Expectation10
def BOUNDED_COVARIANCE_ALT : thm := BExpectation10.BOUNDED_COVARIANCE_ALT
def BOUNDED_COVARIANCE_CMUL : thm := BExpectation10.BOUNDED_COVARIANCE_CMUL
def BOUNDED_VARIANCE_ADD : thm := BExpectation10.BOUNDED_VARIANCE_ADD
def SIMPLE_RV_MIN : thm := BExpectation10.SIMPLE_RV_MIN
def INTEGRABLE_NONNEG_NN_BOUNDED : thm := BExpectation10.INTEGRABLE_NONNEG_NN_BOUNDED
def NN_EXPECTATION_INTEGRABLE_BOUND : thm := BExpectation10.NN_EXPECTATION_INTEGRABLE_BOUND
def NN_EXPECTATION_GE_SIMPLE : thm := BExpectation10.NN_EXPECTATION_GE_SIMPLE
def NN_EXPECTATION_MONO : thm := BExpectation10.NN_EXPECTATION_MONO
def NN_EXPECTATION_ADD : thm := BExpectation10.NN_EXPECTATION_ADD
def INTEGRABLE_ABS : thm := BExpectation10.INTEGRABLE_ABS
def INTEGRABLE_NEG : thm := BExpectation10.INTEGRABLE_NEG
def INTEGRABLE_POS_PART : thm := BExpectation10.INTEGRABLE_POS_PART
def INTEGRABLE_NEG_PART : thm := BExpectation10.INTEGRABLE_NEG_PART
def INTEGRABLE_CMUL : thm := BExpectation10.INTEGRABLE_CMUL

-- Expectation11
def INTEGRABLE_ADD : thm := BExpectation11.INTEGRABLE_ADD
def NN_EXPECTATION_LE : thm := BExpectation11.NN_EXPECTATION_LE
def NN_EXPECTATION_CMUL : thm := BExpectation11.NN_EXPECTATION_CMUL
def EXPECTATION_CMUL : thm := BExpectation11.EXPECTATION_CMUL
def EXPECTATION_NEG_INTEGRABLE : thm := BExpectation11.EXPECTATION_NEG_INTEGRABLE
def EXPECTATION_ADD : thm := BExpectation11.EXPECTATION_ADD
def EXPECTATION_POS : thm := BExpectation11.EXPECTATION_POS
def EXPECTATION_MONO : thm := BExpectation11.EXPECTATION_MONO
def EXPECTATION_SUB : thm := BExpectation11.EXPECTATION_SUB
def EXPECTATION_ABS_BOUND : thm := BExpectation11.EXPECTATION_ABS_BOUND
def INTEGRABLE_SUB : thm := BExpectation11.INTEGRABLE_SUB
def INTEGRABLE_CONST : thm := BExpectation11.INTEGRABLE_CONST
def RV_LEVEL_GT_IN_EVENTS : thm := BExpectation11.RV_LEVEL_GT_IN_EVENTS
def RV_LEVEL_GE_IN_EVENTS : thm := BExpectation11.RV_LEVEL_GE_IN_EVENTS
def INTEGRABLE_INDICATOR : thm := BExpectation11.INTEGRABLE_INDICATOR
def EXPECTATION_INDICATOR : thm := BExpectation11.EXPECTATION_INDICATOR
def VARIANCE_CONST : thm := BExpectation11.VARIANCE_CONST
def SIMPLE_VARIANCE_CONST : thm := BExpectation11.SIMPLE_VARIANCE_CONST
def VARIANCE_NONNEG : thm := BExpectation11.VARIANCE_NONNEG
def VARIANCE_ALT : thm := BExpectation11.VARIANCE_ALT
def VARIANCE_CMUL : thm := BExpectation11.VARIANCE_CMUL
def VARIANCE_SHIFT : thm := BExpectation11.VARIANCE_SHIFT

-- Expectation12
def MARKOV_INEQUALITY : thm := BExpectation12.MARKOV_INEQUALITY
def CHEBYSHEV_INEQUALITY : thm := BExpectation12.CHEBYSHEV_INEQUALITY
def SIMPLE_RV_SUM : thm := BExpectation12.SIMPLE_RV_SUM
def INTEGRABLE_SUM : thm := BExpectation12.INTEGRABLE_SUM
def EXPECTATION_SUM : thm := BExpectation12.EXPECTATION_SUM
def AM_GM_ABS : thm := BExpectation12.AM_GM_ABS
def INTEGRABLE_DOMINATED : thm := BExpectation12.INTEGRABLE_DOMINATED
def INTEGRABLE_MUL_SQUARE : thm := BExpectation12.INTEGRABLE_MUL_SQUARE
def COVARIANCE_ALT : thm := BExpectation12.COVARIANCE_ALT
def COVARIANCE_ADD_LEFT : thm := BExpectation12.COVARIANCE_ADD_LEFT
def INTEGRABLE_SUM_SQUARE : thm := BExpectation12.INTEGRABLE_SUM_SQUARE
def COVARIANCE_SUM_LEFT : thm := BExpectation12.COVARIANCE_SUM_LEFT
def VARIANCE_ADD : thm := BExpectation12.VARIANCE_ADD
def COVARIANCE_CMUL : thm := BExpectation12.COVARIANCE_CMUL
def VARIANCE_SUM_UNCORRELATED : thm := BExpectation12.VARIANCE_SUM_UNCORRELATED
def WEAK_LAW_OF_LARGE_NUMBERS : thm := BExpectation12.WEAK_LAW_OF_LARGE_NUMBERS
def EXPECTATION_ABS_LE : thm := BExpectation12.EXPECTATION_ABS_LE
def REAL_CONVEX_ON_SUBGRADIENT : thm := BExpectation12.REAL_CONVEX_ON_SUBGRADIENT

-- Expectation13
def JENSEN : thm := BExpectation13.JENSEN
def BCL1_CONVERGENCE_RV : thm := BExpectation13.BCL1_CONVERGENCE_RV
def SLLN_SUBSEQ : thm := BExpectation13.SLLN_SUBSEQ
def CHEBYSHEV_CONVERGENCE : thm := BExpectation13.CHEBYSHEV_CONVERGENCE
def WLLN_CONVERGENCE : thm := BExpectation13.WLLN_CONVERGENCE
def STRONG_LAW_OF_LARGE_NUMBERS : thm := BExpectation13.STRONG_LAW_OF_LARGE_NUMBERS
def PROB_STRICT_INEQ_LIMIT : thm := BExpectation13.PROB_STRICT_INEQ_LIMIT
def RANDOM_VARIABLE_POW : thm := BExpectation13.RANDOM_VARIABLE_POW
def RANDOM_VARIABLE_SUM : thm := BExpectation13.RANDOM_VARIABLE_SUM
def RANDOM_VARIABLE_POINTWISE_LIMIT : thm := BExpectation13.RANDOM_VARIABLE_POINTWISE_LIMIT
def RANDOM_VARIABLE_COS : thm := BExpectation13.RANDOM_VARIABLE_COS
def RANDOM_VARIABLE_SIN : thm := BExpectation13.RANDOM_VARIABLE_SIN
def INTEGRABLE_COS_CMUL : thm := BExpectation13.INTEGRABLE_COS_CMUL
def INTEGRABLE_SIN_CMUL : thm := BExpectation13.INTEGRABLE_SIN_CMUL
def CHAR_FN_RE_BOUND : thm := BExpectation13.CHAR_FN_RE_BOUND
def CHAR_FN_IM_BOUND : thm := BExpectation13.CHAR_FN_IM_BOUND
def CHAR_FN_RE_ZERO : thm := BExpectation13.CHAR_FN_RE_ZERO
def LE_2_EXP : thm := BExpectation13.LE_2_EXP
def MONO_SEQ_LE : thm := BExpectation13.MONO_SEQ_LE

-- Expectation14
def MCT_NN_EXPECTATION_RV : thm := BExpectation14.MCT_NN_EXPECTATION_RV
def MCT_NN_EXPECTATION : thm := BExpectation14.MCT_NN_EXPECTATION
def MCT_NN_EXPECTATION_INTEGRABLE : thm := BExpectation14.MCT_NN_EXPECTATION_INTEGRABLE
def real_liminf : thm := BExpectation14.real_liminf
def REAL_LIMINF_LBOUND : thm := BExpectation14.REAL_LIMINF_LBOUND
def REAL_LIMINF_UBOUND : thm := BExpectation14.REAL_LIMINF_UBOUND
def REAL_LIMINF_MONO : thm := BExpectation14.REAL_LIMINF_MONO
def REALLIM_IMP_REAL_LIMINF : thm := BExpectation14.REALLIM_IMP_REAL_LIMINF
def iter_min : thm := BExpectation14.iter_min
def ITER_MIN_MONO : thm := BExpectation14.ITER_MIN_MONO
def ITER_MIN_LE : thm := BExpectation14.ITER_MIN_LE
def ITER_MIN_POS : thm := BExpectation14.ITER_MIN_POS
def RANDOM_VARIABLE_ITER_MIN : thm := BExpectation14.RANDOM_VARIABLE_ITER_MIN
def RANDOM_VARIABLE_INF_SEQ : thm := BExpectation14.RANDOM_VARIABLE_INF_SEQ
def MONOTONE_EXTENDS : thm := BExpectation14.MONOTONE_EXTENDS
def INCREASING_BOUNDED_CONVERGES_TO_SUP : thm := BExpectation14.INCREASING_BOUNDED_CONVERGES_TO_SUP

-- Expectation15
def FATOU_NN_EXPECTATION : thm := BExpectation15.FATOU_NN_EXPECTATION
def real_limsup : thm := BExpectation15.real_limsup
def REAL_LIMINF_EVENTUALLY_LBOUND : thm := BExpectation15.REAL_LIMINF_EVENTUALLY_LBOUND
def BOUNDED_LIMINF_SANDWICH : thm := BExpectation15.BOUNDED_LIMINF_SANDWICH
def NN_EXPECTATION_CONST : thm := BExpectation15.NN_EXPECTATION_CONST
def NN_EXPECTATION_CONST_MINUS : thm := BExpectation15.NN_EXPECTATION_CONST_MINUS
def BOUNDED_CONVERGENCE_NN : thm := BExpectation15.BOUNDED_CONVERGENCE_NN
def FATOU_INTEGRABLE : thm := BExpectation15.FATOU_INTEGRABLE
def REAL_LIMINF_MIN_CONST_LE : thm := BExpectation15.REAL_LIMINF_MIN_CONST_LE
def FATOU_LEMMA_GEN : thm := BExpectation15.FATOU_LEMMA_GEN
def FATOU_LEMMA : thm := BExpectation15.FATOU_LEMMA
def tail_sigma : thm := BExpectation15.tail_sigma
def fin_inters : thm := BExpectation15.fin_inters
def INTERS_IMAGE_IN_EVENTS : thm := BExpectation15.INTERS_IMAGE_IN_EVENTS
def FIN_INTERS_PI_SYSTEM : thm := BExpectation15.FIN_INTERS_PI_SYSTEM
def SIGMA_GENERATED_SUBSET_EVENTS : thm := BExpectation15.SIGMA_GENERATED_SUBSET_EVENTS

-- Expectation16
def INDEP_LAMBDA_SYSTEM : thm := BExpectation16.INDEP_LAMBDA_SYSTEM
def INDEP_EXTENDS_TO_SIGMA : thm := BExpectation16.INDEP_EXTENDS_TO_SIGMA
def MEASURE_AGREE_LAMBDA_SYSTEM : thm := BExpectation16.MEASURE_AGREE_LAMBDA_SYSTEM
def MEASURE_UNIQUE_ON_PI_SYSTEM : thm := BExpectation16.MEASURE_UNIQUE_ON_PI_SYSTEM
def SIGMA_GENERATED_MONO : thm := BExpectation16.SIGMA_GENERATED_MONO
def real_halflines : thm := BExpectation16.real_halflines
def HALFLINES_SUBSET_UNIV : thm := BExpectation16.HALFLINES_SUBSET_UNIV
def SIGMA_ALGEBRA_SIGMA_GENERATED_HALFLINES : thm := BExpectation16.SIGMA_ALGEBRA_SIGMA_GENERATED_HALFLINES
def UNIONS_SIGMA_GENERATED_HALFLINES : thm := BExpectation16.UNIONS_SIGMA_GENERATED_HALFLINES
def REAL_HALFLINE_LE_IN_SIGMA : thm := BExpectation16.REAL_HALFLINE_LE_IN_SIGMA
def REAL_HALFLINE_LT_IN_SIGMA : thm := BExpectation16.REAL_HALFLINE_LT_IN_SIGMA
def REAL_INTERVAL_IN_SIGMA : thm := BExpectation16.REAL_INTERVAL_IN_SIGMA
def REAL_OPEN_IN_SIGMA : thm := BExpectation16.REAL_OPEN_IN_SIGMA
def BOREL_IN_EUCLIDEANREAL_EQ_SIGMA_GENERATED : thm := BExpectation16.BOREL_IN_EUCLIDEANREAL_EQ_SIGMA_GENERATED
def INDEP_FIN_INTER_SIGMA_FUTURE : thm := BExpectation16.INDEP_FIN_INTER_SIGMA_FUTURE
def KOLMOGOROV_ZERO_ONE : thm := BExpectation16.KOLMOGOROV_ZERO_ONE
def TAIL_INTERS_INCREASING : thm := BExpectation16.TAIL_INTERS_INCREASING
def TAIL_INTERS_IN_EVENTS : thm := BExpectation16.TAIL_INTERS_IN_EVENTS
def FATOU_EVENTS_LIMINF : thm := BExpectation16.FATOU_EVENTS_LIMINF
def FATOU_EVENTS_LIMSUP : thm := BExpectation16.FATOU_EVENTS_LIMSUP

-- Expectation17
def REAL_LIMINF_LE_LIMSUP : thm := BExpectation17.REAL_LIMINF_LE_LIMSUP
def REAL_LIMSUP_EVENTUALLY_UBOUND : thm := BExpectation17.REAL_LIMSUP_EVENTUALLY_UBOUND
def REAL_LIMINF_LIMSUP_CONVERGES : thm := BExpectation17.REAL_LIMINF_LIMSUP_CONVERGES
def REAL_LIMSUP_LBOUND : thm := BExpectation17.REAL_LIMSUP_LBOUND
def REAL_LIMSUP_UBOUND : thm := BExpectation17.REAL_LIMSUP_UBOUND
def REAL_LIMSUP_MONO : thm := BExpectation17.REAL_LIMSUP_MONO
def REAL_LT_SUB_SWAP : thm := BExpectation17.REAL_LT_SUB_SWAP
def REAL_LIMINF_CONST_MINUS : thm := BExpectation17.REAL_LIMINF_CONST_MINUS
def REVERSE_FATOU_LEMMA : thm := BExpectation17.REVERSE_FATOU_LEMMA
def RANDOM_VARIABLE_REAL_LIMINF : thm := BExpectation17.RANDOM_VARIABLE_REAL_LIMINF
def RANDOM_VARIABLE_REAL_LIMSUP : thm := BExpectation17.RANDOM_VARIABLE_REAL_LIMSUP
def REAL_LIMSUP_SUB_CONST : thm := BExpectation17.REAL_LIMSUP_SUB_CONST

-- Expectation18
def REAL_LIMINF_SUB_CONST : thm := BExpectation18.REAL_LIMINF_SUB_CONST
def EXPECTATION_NONNEG_EQ_NN : thm := BExpectation18.EXPECTATION_NONNEG_EQ_NN
def REVERSE_FATOU_EXPECTATION : thm := BExpectation18.REVERSE_FATOU_EXPECTATION
def RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED : thm := BExpectation18.RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED
def INTEGRABLE_IMP_RANDOM_VARIABLE : thm := BExpectation18.INTEGRABLE_IMP_RANDOM_VARIABLE
def REVERSE_FATOU_DOMINATED : thm := BExpectation18.REVERSE_FATOU_DOMINATED
def FATOU_EXPECTATION : thm := BExpectation18.FATOU_EXPECTATION
def PROB_CONVERGENCE_EVENTS : thm := BExpectation18.PROB_CONVERGENCE_EVENTS

-- Expectation19
def LIMSUP_BAD_SUBSET_COMPL_CONV : thm := BExpectation19.LIMSUP_BAD_SUBSET_COMPL_CONV
def ALMOST_SURE_IMP_IN_PROB : thm := BExpectation19.ALMOST_SURE_IMP_IN_PROB
def L2_IMP_IN_PROB : thm := BExpectation19.L2_IMP_IN_PROB
def CONVERGES_L2_IMP_IN_PROB : thm := BExpectation19.CONVERGES_L2_IMP_IN_PROB
def CONVERGES_IN_PROB_ADD : thm := BExpectation19.CONVERGES_IN_PROB_ADD
def CONVERGES_IN_PROB_NEG : thm := BExpectation19.CONVERGES_IN_PROB_NEG
def CONVERGES_IN_PROB_SUB : thm := BExpectation19.CONVERGES_IN_PROB_SUB
def CONVERGES_IN_PROB_CMUL : thm := BExpectation19.CONVERGES_IN_PROB_CMUL
def CONVERGES_IN_PROB_CONST : thm := BExpectation19.CONVERGES_IN_PROB_CONST
def CONVERGES_IN_PROB_UNIQUE : thm := BExpectation19.CONVERGES_IN_PROB_UNIQUE
def CONVERGES_IN_PROB_ABS : thm := BExpectation19.CONVERGES_IN_PROB_ABS
def CONVERGES_IN_PROB_MAX : thm := BExpectation19.CONVERGES_IN_PROB_MAX
def CONVERGES_IN_PROB_MIN : thm := BExpectation19.CONVERGES_IN_PROB_MIN

-- Expectation20
def PROB_ABS_GE_TENDS_TO_ZERO : thm := BExpectation20.PROB_ABS_GE_TENDS_TO_ZERO
def ABS_MUL_LT_SQRT : thm := BExpectation20.ABS_MUL_LT_SQRT
def ABS_MUL_GE_SPLIT : thm := BExpectation20.ABS_MUL_GE_SPLIT
def CONVERGES_IN_PROB_NULL_MUL : thm := BExpectation20.CONVERGES_IN_PROB_NULL_MUL
def ABS_MUL_GE_SPLIT_BOUND : thm := BExpectation20.ABS_MUL_GE_SPLIT_BOUND
def CONVERGES_IN_PROB_BOUNDED_MUL : thm := BExpectation20.CONVERGES_IN_PROB_BOUNDED_MUL
def CONVERGES_IN_PROB_DIFF_ZERO : thm := BExpectation20.CONVERGES_IN_PROB_DIFF_ZERO
def CONVERGES_IN_PROB_NULL_ADD : thm := BExpectation20.CONVERGES_IN_PROB_NULL_ADD
def CONVERGES_IN_PROB_MUL : thm := BExpectation20.CONVERGES_IN_PROB_MUL
def CONVERGES_IN_PROB_CONTINUOUS_COMPOSE : thm := BExpectation20.CONVERGES_IN_PROB_CONTINUOUS_COMPOSE
def ADAPTIVE_SELECTOR_DEP : thm := BExpectation20.ADAPTIVE_SELECTOR_DEP
def OFF_LIMSUP_CONVERGES : thm := BExpectation20.OFF_LIMSUP_CONVERGES
def ABEL_SUMMATION_IDENTITY : thm := BExpectation20.ABEL_SUMMATION_IDENTITY
def REAL_ABS_TRIANGLE_SUB : thm := BExpectation20.REAL_ABS_TRIANGLE_SUB

-- Expectation21
def KRONECKER_LEMMA : thm := BExpectation21.KRONECKER_LEMMA
def REAL_MIN_REFL : thm := BExpectation21.REAL_MIN_REFL
def REALLIM_MIN_CONST : thm := BExpectation21.REALLIM_MIN_CONST
def SIMPLE_RV_UPPER_BOUND : thm := BExpectation21.SIMPLE_RV_UPPER_BOUND
def NN_EXPECTATION_MIN_LIMIT : thm := BExpectation21.NN_EXPECTATION_MIN_LIMIT
def SCHEFFE_LEMMA : thm := BExpectation21.SCHEFFE_LEMMA
def INTEGRABLE_MAX : thm := BExpectation21.INTEGRABLE_MAX
def INTEGRABLE_MIN : thm := BExpectation21.INTEGRABLE_MIN

-- Expectation22
def PROB_POINTWISE_TAIL_VANISHES : thm := BExpectation22.PROB_POINTWISE_TAIL_VANISHES
def BOUNDED_CONVERGENCE_EXPECTATION_GEN : thm := BExpectation22.BOUNDED_CONVERGENCE_EXPECTATION_GEN
def BOUNDED_CONVERGENCE_EXPECTATION : thm := BExpectation22.BOUNDED_CONVERGENCE_EXPECTATION
def DOMINATED_CONVERGENCE_NULL : thm := BExpectation22.DOMINATED_CONVERGENCE_NULL
def DOMINATED_CONVERGENCE : thm := BExpectation22.DOMINATED_CONVERGENCE
def DOMINATED_CONVERGENCE_NN : thm := BExpectation22.DOMINATED_CONVERGENCE_NN

-- Expectation23
def CHEBYSHEV_SHIFTED_SUM : thm := BExpectation23.CHEBYSHEV_SHIFTED_SUM
def SLLN_GAP_CONTROL : thm := BExpectation23.SLLN_GAP_CONTROL
def STRONG_LAW_FINITE_VARIANCE : thm := BExpectation23.STRONG_LAW_FINITE_VARIANCE
def CHEBYSHEV_SHIFTED_SUM_BOUNDED : thm := BExpectation23.CHEBYSHEV_SHIFTED_SUM_BOUNDED

-- Expectation24
def SLLN_SUBSEQ_BOUNDED : thm := BExpectation24.SLLN_SUBSEQ_BOUNDED
def SLLN_GAP_CONTROL_BOUNDED : thm := BExpectation24.SLLN_GAP_CONTROL_BOUNDED
def COVARIANCE_SHIFT : thm := BExpectation24.COVARIANCE_SHIFT
def SLLN_BOUNDED_VARIANCE : thm := BExpectation24.SLLN_BOUNDED_VARIANCE
def DYADIC_PARTITION_SUM : thm := BExpectation24.DYADIC_PARTITION_SUM
def DYADIC_BLOCK_INV_BOUND : thm := BExpectation24.DYADIC_BLOCK_INV_BOUND
def REAL_SUMMABLE_BOUND_PARTIAL : thm := BExpectation24.REAL_SUMMABLE_BOUND_PARTIAL

-- Expectation25
def SUMMABLE_VARIANCE_DYADIC_BLOCK : thm := BExpectation25.SUMMABLE_VARIANCE_DYADIC_BLOCK
def SUMMABLE_VARIANCE_DYADIC : thm := BExpectation25.SUMMABLE_VARIANCE_DYADIC
def SLLN_SUBSEQ_DYADIC : thm := BExpectation25.SLLN_SUBSEQ_DYADIC
def FIRST_CROSSING_EVENTS_MEASURABLE : thm := BExpectation25.FIRST_CROSSING_EVENTS_MEASURABLE
def FIRST_CROSSING_EVENTS_DISJOINT : thm := BExpectation25.FIRST_CROSSING_EVENTS_DISJOINT
def FIRST_CROSSING_EVENTS_UNION : thm := BExpectation25.FIRST_CROSSING_EVENTS_UNION
def INTEGRABLE_MUL_INDICATOR_FN : thm := BExpectation25.INTEGRABLE_MUL_INDICATOR_FN
def INTEGRABLE_CMUL_ALT : thm := BExpectation25.INTEGRABLE_CMUL_ALT

-- Expectation26
def KOLMOGOROV_MAXIMAL_INEQ : thm := BExpectation26.KOLMOGOROV_MAXIMAL_INEQ
def KOLMOGOROV_MAXIMAL_INEQ_SHIFTED : thm := BExpectation26.KOLMOGOROV_MAXIMAL_INEQ_SHIFTED
def SLLN_GAP_DYADIC : thm := BExpectation26.SLLN_GAP_DYADIC

-- Expectation27
def SLLN_SUMMABLE_VARIANCE : thm := BExpectation27.SLLN_SUMMABLE_VARIANCE
def REAL_CESARO_MEAN : thm := BExpectation27.REAL_CESARO_MEAN
def SUM_INDICATOR_LE_REAL : thm := BExpectation27.SUM_INDICATOR_LE_REAL
def TAIL_PROB_SUM_LE_EXPECTATION : thm := BExpectation27.TAIL_PROB_SUM_LE_EXPECTATION
def TAIL_PROB_SUMMABLE : thm := BExpectation27.TAIL_PROB_SUMMABLE
def SUM_INDICATOR_EQ_NAT : thm := BExpectation27.SUM_INDICATOR_EQ_NAT
def TAIL_SUM_EQ_NN_EXPECTATION : thm := BExpectation27.TAIL_SUM_EQ_NN_EXPECTATION
def EXPECTATION_EQ_TAIL_SUM : thm := BExpectation27.EXPECTATION_EQ_TAIL_SUM
def SUM_TELESCOPING_INV : thm := BExpectation27.SUM_TELESCOPING_INV
def SUM_INV_SQ_LE_INV : thm := BExpectation27.SUM_INV_SQ_LE_INV
def SUM_INV_SQ_BOUND : thm := BExpectation27.SUM_INV_SQ_BOUND
def MIN_POW2_SPLIT : thm := BExpectation27.MIN_POW2_SPLIT
def REAL_FLOOR_EXISTS : thm := BExpectation27.REAL_FLOOR_EXISTS
def MIN_EQ_LEFT : thm := BExpectation27.MIN_EQ_LEFT
def MINPOW_DIV_LE_ONE : thm := BExpectation27.MINPOW_DIV_LE_ONE
def TRUNCATED_VARIANCE_SUM_BOUND : thm := BExpectation27.TRUNCATED_VARIANCE_SUM_BOUND

-- Expectation28
def TRUNCATED_VARIANCE_SUMMABLE : thm := BExpectation28.TRUNCATED_VARIANCE_SUMMABLE
def gseq : thm := BExpectation28.gseq
def GSEQ_SUC_GT : thm := BExpectation28.GSEQ_SUC_GT
def GSEQ_POS : thm := BExpectation28.GSEQ_POS
def GSEQ_LINEAR_LOWER : thm := BExpectation28.GSEQ_LINEAR_LOWER
def GSEQ_NZ : thm := BExpectation28.GSEQ_NZ
def GSEQ_MONOTONE : thm := BExpectation28.GSEQ_MONOTONE
def GSEQ_UNBOUNDED : thm := BExpectation28.GSEQ_UNBOUNDED
def REAL_DIV_FLOOR_LE : thm := BExpectation28.REAL_DIV_FLOOR_LE
def GSEQ_DIV_IDENTITY : thm := BExpectation28.GSEQ_DIV_IDENTITY
def GSEQ_GROWTH_STEP : thm := BExpectation28.GSEQ_GROWTH_STEP
def GSEQ_UPPER_STEP_NAT : thm := BExpectation28.GSEQ_UPPER_STEP_NAT
def GSEQ_UPPER_STEP : thm := BExpectation28.GSEQ_UPPER_STEP
def GSEQ_GROWTH_ITERATED : thm := BExpectation28.GSEQ_GROWTH_ITERATED
def GSEQ_GEOMETRIC_LOWER : thm := BExpectation28.GSEQ_GEOMETRIC_LOWER
def GSEQ_INV_POW2_RATIO : thm := BExpectation28.GSEQ_INV_POW2_RATIO
def GSEQ_SUM_SPLIT : thm := BExpectation28.GSEQ_SUM_SPLIT
def SUMMABLE_VARIANCE_GSEQ : thm := BExpectation28.SUMMABLE_VARIANCE_GSEQ
def SLLN_SUBSEQ_GSEQ : thm := BExpectation28.SLLN_SUBSEQ_GSEQ
def REAL_LE_DIV_MONO : thm := BExpectation28.REAL_LE_DIV_MONO
def GSEQ_BRACKET : thm := BExpectation28.GSEQ_BRACKET
def GSEQ_STEP_BOUND : thm := BExpectation28.GSEQ_STEP_BOUND
def GSEQ_STEP_RATIO : thm := BExpectation28.GSEQ_STEP_RATIO

-- Expectation29
def NONDECREASING_CONVERGENCE_GSEQ : thm := BExpectation29.NONDECREASING_CONVERGENCE_GSEQ
def NONNEG_SLLN : thm := BExpectation29.NONNEG_SLLN
def uniformly_integrable : thm := BExpectation29.uniformly_integrable
def MAX_ABS_SUB_TRIANGLE : thm := BExpectation29.MAX_ABS_SUB_TRIANGLE
def INTEGRABLE_MAX_SUB_CONST : thm := BExpectation29.INTEGRABLE_MAX_SUB_CONST
def EXPECTATION_TAIL_BOUND : thm := BExpectation29.EXPECTATION_TAIL_BOUND
def EXPECTATION_TAIL_POS : thm := BExpectation29.EXPECTATION_TAIL_POS
def EXPECTATION_MIN_ABS_LIMIT : thm := BExpectation29.EXPECTATION_MIN_ABS_LIMIT
def EXPECTATION_TAIL_DECOMP : thm := BExpectation29.EXPECTATION_TAIL_DECOMP
def INTEGRABLE_TAIL_VANISHES : thm := BExpectation29.INTEGRABLE_TAIL_VANISHES
def UI_IMP_L1_BOUNDED : thm := BExpectation29.UI_IMP_L1_BOUNDED
def DOMINATED_IMP_UI : thm := BExpectation29.DOMINATED_IMP_UI

-- Expectation30
def INTEGRABLE_POINTWISE_LIMIT_UI : thm := BExpectation30.INTEGRABLE_POINTWISE_LIMIT_UI
def UI_POINTWISE_L1 : thm := BExpectation30.UI_POINTWISE_L1
def TAIL_MUL_LE_SQ : thm := BExpectation30.TAIL_MUL_LE_SQ
def TAIL_LE_SQ_DIV : thm := BExpectation30.TAIL_LE_SQ_DIV
def INTEGRABLE_POW2_IMP : thm := BExpectation30.INTEGRABLE_POW2_IMP
def L2_BOUNDED_IMP_UI : thm := BExpectation30.L2_BOUNDED_IMP_UI
def SIGNED_MEASURE_DIFFERENCE : thm := BExpectation30.SIGNED_MEASURE_DIFFERENCE
def SET_INTEGRAL_ZERO_ON_NULL : thm := BExpectation30.SET_INTEGRAL_ZERO_ON_NULL

-- Expectation31
def DOMINATED_CONVERGENCE_AE : thm := BExpectation31.DOMINATED_CONVERGENCE_AE
def SIGNED_MEASURE_FROM_INTEGRAL : thm := BExpectation31.SIGNED_MEASURE_FROM_INTEGRAL
def SIGNED_MEASURE_CMUL : thm := BExpectation31.SIGNED_MEASURE_CMUL
def MAX_IN_FEASIBLE_SET : thm := BExpectation31.MAX_IN_FEASIBLE_SET
def ABSOLUTELY_CONTINUOUS_FROM_INTEGRAL : thm := BExpectation31.ABSOLUTELY_CONTINUOUS_FROM_INTEGRAL
def SIMPLE_EXPECTATION_ZERO_MUL : thm := BExpectation31.SIMPLE_EXPECTATION_ZERO_MUL
def SIMPLE_EXPECTATION_ON_CARRIER : thm := BExpectation31.SIMPLE_EXPECTATION_ON_CARRIER
def SIMPLE_EXPECTATION_NULL_SET : thm := BExpectation31.SIMPLE_EXPECTATION_NULL_SET

-- Expectation32
def MCT_SIMPLE_NONNEG : thm := BExpectation32.MCT_SIMPLE_NONNEG

-- Expectation33
def FEASIBLE_IMPROVEMENT_BOUND : thm := BExpectation33.FEASIBLE_IMPROVEMENT_BOUND
def RADON_NIKODYM_NONNEG : thm := BExpectation33.RADON_NIKODYM_NONNEG

-- Expectation34
def RADON_NIKODYM : thm := BExpectation34.RADON_NIKODYM

/-- `needs "Probability/expectation.ml"`: already done by importing this module. -/
def ensureExpectation : IO Unit := pure ()

end SessionProbability.Expectation

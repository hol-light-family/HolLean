/- ---------------------------------------------------------------------- -/
/- Session wiring for Probability/distributions.ml                              . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionProbability/Distributions.lean

  The session half of the distributions.ml translation: it supplies HolProbability.Distributions's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Probability/distributions.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolProbability.Distributions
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

namespace SessionProbability.Distributions

/-- The core theorems distributions.ml uses. -/
def core1 : HolProbability.Distributions.CoreThms1 where
  ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT := SessionMultiLib.RealAnalysis.«ABSOLUTELY_REAL_INTEGRABLE_BOUNDED_MEASURABLE_PRODUCT»
  ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE := SessionMultiLib.RealAnalysis.«ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE»
  ADD := Session.ADD
  ADD1 := Session.ADD1
  ADD_CLAUSES := Session.ADD_CLAUSES
  ARITH := Session.ARITH
  ARITH_EQ := Session.ARITH_EQ
  BERNSTEIN_LEMMA := SessionMultiLib.RealAnalysis.«BERNSTEIN_LEMMA»
  BINOM_BOTTOM_STEP := SessionLibrary.Binomial.«BINOM_BOTTOM_STEP»
  BINOM_FACT := SessionLibrary.Binomial.«BINOM_FACT»
  BINOM_REFL := SessionLibrary.Binomial.«BINOM_REFL»
  CEXP_CONVERGES := SessionMultiLib.Transcendentals.«CEXP_CONVERGES»
  CEXP_N := SessionMultiLib.Transcendentals.«CEXP_N»
  CHAR_FN_IM_SIMPLE := SessionProbability.CharacteristicFunctions.«CHAR_FN_IM_SIMPLE»
  CHAR_FN_RE_SIMPLE := SessionProbability.CharacteristicFunctions.«CHAR_FN_RE_SIMPLE»
  COMPLEX_DIV_1 := SessionMultiLib.ComplexAlgebra.«COMPLEX_DIV_1»
  COMPLEX_INV_CNJ := SessionMultiLib.ComplexAlgebra.«COMPLEX_INV_CNJ»
  COMPLEX_MUL_LID := SessionMultiLib.ComplexAlgebra.«COMPLEX_MUL_LID»
  COMPLEX_NORM_CX := SessionMultiLib.ComplexAlgebra.«COMPLEX_NORM_CX»
  COMPLEX_NORM_MUL := SessionMultiLib.ComplexAlgebra.«COMPLEX_NORM_MUL»
  COMPLEX_POW_MUL := SessionMultiLib.ComplexAlgebra.«COMPLEX_POW_MUL»
  COMPLEX_SQNORM := SessionMultiLib.ComplexAlgebra.«COMPLEX_SQNORM»
  CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET := SessionMultiLib.RealAnalysis.«CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET»
  COS_0 := SessionMultiLib.Transcendentals.«COS_0»
  COS_ADD := SessionMultiLib.Transcendentals.«COS_ADD»
  COS_BOUND := SessionMultiLib.Transcendentals.«COS_BOUND»
  CX_DIV := SessionMultiLib.ComplexAlgebra.«CX_DIV»
  CX_EXP := SessionMultiLib.Transcendentals.«CX_EXP»
  CX_INV := SessionMultiLib.ComplexAlgebra.«CX_INV»
  CX_MUL := SessionMultiLib.ComplexAlgebra.«CX_MUL»
  CX_POW := SessionMultiLib.ComplexAlgebra.«CX_POW»
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  DIMINDEX_1 := Session.DIMINDEX_1
  DOMINATED_CONVERGENCE := SessionProbability.Expectation.«DOMINATED_CONVERGENCE»
  DROP_ADD := SessionMultiLib.Vectors.«DROP_ADD»
  DROP_CMUL := SessionMultiLib.Vectors.«DROP_CMUL»
  EQ_IMP := Session.EQ_IMP
  EQ_MULT_LCANCEL := Session.EQ_MULT_LCANCEL
  ETA_AX := Session.ETA_AX
  EVENTUALLY_MONO := SessionMultiLib.Metric.«EVENTUALLY_MONO»
  EVENTUALLY_SEQUENTIALLY := SessionMultiLib.Metric.«EVENTUALLY_SEQUENTIALLY»
  EXP := Session.EXP
  EXPECTATION_MONO := SessionProbability.Expectation.«EXPECTATION_MONO»
  EXPECTATION_POS := SessionProbability.Expectation.«EXPECTATION_POS»
  EXPECTATION_SUB := SessionProbability.Expectation.«EXPECTATION_SUB»
  EXP_MONO_LE_IMP := Session.EXP_MONO_LE_IMP
  EXTENSION := Session.EXTENSION
  FACT := Session.FACT
  FACT_NZ := Session.FACT_NZ
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_SUBSET := Session.FINITE_SUBSET
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FROM_0 := SessionMultiLib.Misc.«FROM_0»
  FROM_INTER_NUMSEG := SessionMultiLib.Misc.«FROM_INTER_NUMSEG»
  FUN_EQ_THM := Session.FUN_EQ_THM
  HAS_INTEGRAL_AFFINITY := SessionMultiLib.Integration.«HAS_INTEGRAL_AFFINITY»
  HAS_REAL_DERIVATIVE_ATREAL_WITHIN := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_ATREAL_WITHIN»
  HAS_REAL_DERIVATIVE_SUM := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_SUM»
  HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL := SessionMultiLib.RealAnalysis.«HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL»
  HAS_REAL_INTEGRAL_ADD := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_ADD»
  HAS_REAL_INTEGRAL_CONST := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_CONST»
  HAS_REAL_INTEGRAL_EQ := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_EQ»
  HAS_REAL_INTEGRAL_INTEGRABLE := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_INTEGRABLE»
  HAS_REAL_INTEGRAL_INTEGRAL := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_INTEGRAL»
  HAS_REAL_INTEGRAL_LMUL := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_LMUL»
  HAS_REAL_INTEGRAL_POS := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_POS»
  HAS_REAL_INTEGRAL_RESTRICT_UNIV := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_RESTRICT_UNIV»
  HAS_REAL_INTEGRAL_RMUL := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_RMUL»
  HAS_REAL_INTEGRAL_SUB := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_SUB»
  HAS_REAL_INTEGRAL_SUBSET_LE := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_SUBSET_LE»
  HAS_REAL_INTEGRAL_UNION := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_UNION»
  HAS_REAL_INTEGRAL_UNIQUE := SessionMultiLib.RealAnalysis.«HAS_REAL_INTEGRAL_UNIQUE»
  IMAGE_LIFT_UNIV := SessionMultiLib.Vectors.«IMAGE_LIFT_UNIV»
  IMP_CONJ := Session.IMP_CONJ
  IM_CEXP := SessionMultiLib.Transcendentals.«IM_CEXP»
  IM_CNJ := SessionMultiLib.ComplexAlgebra.«IM_CNJ»
  IM_CX := SessionMultiLib.ComplexAlgebra.«IM_CX»
  IM_MUL_CX := SessionMultiLib.ComplexAlgebra.«IM_MUL_CX»
  IM_MUL_II := SessionMultiLib.ComplexAlgebra.«IM_MUL_II»
  IM_SUB := SessionMultiLib.ComplexAlgebra.«IM_SUB»
  INTEGRABLE_BOUNDED := SessionProbability.Expectation.«INTEGRABLE_BOUNDED»
  INTEGRABLE_CONST := SessionProbability.Expectation.«INTEGRABLE_CONST»
  INTEGRABLE_MAX := SessionProbability.Expectation.«INTEGRABLE_MAX»
  INTEGRABLE_NEG := SessionProbability.Expectation.«INTEGRABLE_NEG»
  INTER_UNIV := Session.INTER_UNIV
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_FROM := SessionMultiLib.Misc.«IN_FROM»
  IN_IMAGE := Session.IN_IMAGE
  IN_INTER := Session.IN_INTER
  IN_NUMSEG := Session.IN_NUMSEG
  IN_REAL_INTERVAL := SessionMultiLib.Misc.«IN_REAL_INTERVAL»
  IN_SING := Session.IN_SING
  IN_UNION := Session.IN_UNION
  IN_UNIV := Session.IN_UNIV
  LE := Session.LE
  LE_0 := Session.LE_0
  LE_ADD2 := Session.LE_ADD2
  LE_MULT2 := Session.LE_MULT2
  LE_REFL := Session.LE_REFL
  LE_TRANS := Session.LE_TRANS
  LIFT_CMUL := SessionMultiLib.Vectors.«LIFT_CMUL»
  LIFT_DROP := SessionMultiLib.Vectors.«LIFT_DROP»
  LIM_N_TIMES_POWN := SessionMultiLib.Transcendentals.«LIM_N_TIMES_POWN»
  MULT_2 := Session.MULT_2
  MULT_AC := Session.MULT_AC
  MULT_ASSOC := Session.MULT_ASSOC
  MULT_CLAUSES := Session.MULT_CLAUSES
  MULT_EQ_0 := Session.MULT_EQ_0
  MULT_EXP := Session.MULT_EXP
  NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE := SessionMultiLib.RealAnalysis.«NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE»
  NORM_CEXP_II := SessionMultiLib.Transcendentals.«NORM_CEXP_II»
  NOT_IMP := Session.NOT_IMP
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_SUC := Session.NOT_SUC
  PROB_COMPL := SessionProbability.Measure.«PROB_COMPL»
  PROB_COMPL_IN_EVENTS := SessionProbability.Measure.«PROB_COMPL_IN_EVENTS»
  PROB_EMPTY := SessionProbability.Measure.«PROB_EMPTY»
  PROB_EVENT_SUBSET := SessionProbability.Measure.«PROB_EVENT_SUBSET»
  PROB_LE_1 := SessionProbability.Measure.«PROB_LE_1»
  PROB_POSITIVE := SessionProbability.Measure.«PROB_POSITIVE»
  RANDOM_VARIABLE_CMUL := SessionProbability.Expectation.«RANDOM_VARIABLE_CMUL»
  RANDOM_VARIABLE_COMP_CONTINUOUS := SessionProbability.Expectation.«RANDOM_VARIABLE_COMP_CONTINUOUS»
  RANDOM_VARIABLE_CONST := SessionProbability.RandomVariables.«RANDOM_VARIABLE_CONST»
  RANDOM_VARIABLE_COS := SessionProbability.Expectation.«RANDOM_VARIABLE_COS»
  RANDOM_VARIABLE_MIN := SessionProbability.Expectation.«RANDOM_VARIABLE_MIN»
  RANDOM_VARIABLE_SIN := SessionProbability.Expectation.«RANDOM_VARIABLE_SIN»
  REALLIM_1_OVER_N := SessionMultiLib.RealAnalysis.«REALLIM_1_OVER_N»
/-- The core theorems distributions.ml uses. -/
def core2 : HolProbability.Distributions.CoreThms2 where
  REALLIM_ADD := SessionMultiLib.RealAnalysis.«REALLIM_ADD»
  REALLIM_AT_NEGINFINITY := SessionMultiLib.RealAnalysis.«REALLIM_AT_NEGINFINITY»
  REALLIM_AT_POSINFINITY := SessionMultiLib.RealAnalysis.«REALLIM_AT_POSINFINITY»
  REALLIM_COMPLEX := SessionMultiLib.RealAnalysis.«REALLIM_COMPLEX»
  REALLIM_CONST := SessionMultiLib.RealAnalysis.«REALLIM_CONST»
  REALLIM_DIV := SessionMultiLib.RealAnalysis.«REALLIM_DIV»
  REALLIM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_EVENTUALLY»
  REALLIM_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_LMUL»
  REALLIM_MUL := SessionMultiLib.RealAnalysis.«REALLIM_MUL»
  REALLIM_NULL_COMPARISON := SessionMultiLib.RealAnalysis.«REALLIM_NULL_COMPARISON»
  REALLIM_NULL_LMUL := SessionMultiLib.RealAnalysis.«REALLIM_NULL_LMUL»
  REALLIM_NULL_POW := SessionMultiLib.RealAnalysis.«REALLIM_NULL_POW»
  REALLIM_POSINFINITY_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_POSINFINITY_SEQUENTIALLY»
  REALLIM_POW := SessionMultiLib.RealAnalysis.«REALLIM_POW»
  REALLIM_POWN := SessionMultiLib.RealAnalysis.«REALLIM_POWN»
  REALLIM_POW_EXP_NEG := SessionProbability.CharacteristicFunctions.«REALLIM_POW_EXP_NEG»
  REALLIM_RMUL := SessionMultiLib.RealAnalysis.«REALLIM_RMUL»
  REALLIM_SEQUENTIALLY := SessionMultiLib.RealAnalysis.«REALLIM_SEQUENTIALLY»
  REALLIM_SUB := SessionMultiLib.RealAnalysis.«REALLIM_SUB»
  REALLIM_TRANSFORM := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM»
  REALLIM_TRANSFORM_EVENTUALLY := SessionMultiLib.RealAnalysis.«REALLIM_TRANSFORM_EVENTUALLY»
  REALLIM_UNIQUE := SessionMultiLib.RealAnalysis.«REALLIM_UNIQUE»
  REAL_ABS_0 := Session.REAL_ABS_0
  REAL_ABS_EXP := SessionMultiLib.Transcendentals.«REAL_ABS_EXP»
  REAL_ABS_INV := Session.REAL_ABS_INV
  REAL_ABS_MUL := Session.REAL_ABS_MUL
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_POS := Session.REAL_ABS_POS
  REAL_ABS_POW := Session.REAL_ABS_POW
  REAL_ABS_REFL := Session.REAL_ABS_REFL
  REAL_ADD_ASSOC := Session.REAL_ADD_ASSOC
  REAL_ADD_LDISTRIB := Session.REAL_ADD_LDISTRIB
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ADD_LINV := Session.REAL_ADD_LINV
  REAL_ADD_RDISTRIB := Session.REAL_ADD_RDISTRIB
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ADD_SYM := Session.REAL_ADD_SYM
  REAL_ARCH_SIMPLE := Session.REAL_ARCH_SIMPLE
  REAL_BINOMIAL_THEOREM := SessionLibrary.Binomial.«REAL_BINOMIAL_THEOREM»
  REAL_CLOSED_UNIV := SessionMultiLib.Metric.«REAL_CLOSED_UNIV»
  REAL_CONTINUOUS_ATREAL_COMPOSE := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ATREAL_COMPOSE»
  REAL_CONTINUOUS_AT_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_AT_ID»
  REAL_CONTINUOUS_CONST := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_CONST»
  REAL_CONTINUOUS_ON_COMPOSE := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_COMPOSE»
  REAL_CONTINUOUS_ON_CONST := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_CONST»
  REAL_CONTINUOUS_ON_COS := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_COS»
  REAL_CONTINUOUS_ON_EXP := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_EXP»
  REAL_CONTINUOUS_ON_ID := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_ID»
  REAL_CONTINUOUS_ON_LMUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_LMUL»
  REAL_CONTINUOUS_ON_MAX := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_MAX»
  REAL_CONTINUOUS_ON_MIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_MIN»
  REAL_CONTINUOUS_ON_NEG := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_NEG»
  REAL_CONTINUOUS_ON_POW := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_POW»
  REAL_CONTINUOUS_ON_SIN := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SIN»
  REAL_CONTINUOUS_ON_SUB := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_ON_SUB»
  REAL_CONTINUOUS_RMUL := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_RMUL»
  REAL_CONTINUOUS_SUB := SessionMultiLib.RealAnalysis.«REAL_CONTINUOUS_SUB»
  REAL_DERIVATIVE_UNIQUE_ATREAL := SessionMultiLib.RealAnalysis.«REAL_DERIVATIVE_UNIQUE_ATREAL»
  REAL_DIV_1 := Session.REAL_DIV_1
  REAL_DIV_LMUL := Session.REAL_DIV_LMUL
  REAL_DIV_REFL := Session.REAL_DIV_REFL
  REAL_DOMINATED_CONVERGENCE := SessionMultiLib.RealAnalysis.«REAL_DOMINATED_CONVERGENCE»
  REAL_EQ_RCANCEL_IMP := Session.REAL_EQ_RCANCEL_IMP
  REAL_EXP_0 := SessionMultiLib.Transcendentals.«REAL_EXP_0»
  REAL_EXP_ADD := SessionMultiLib.Transcendentals.«REAL_EXP_ADD»
  REAL_EXP_LE_X := SessionMultiLib.Transcendentals.«REAL_EXP_LE_X»
  REAL_EXP_MONO_LE := SessionMultiLib.Transcendentals.«REAL_EXP_MONO_LE»
  REAL_EXP_MONO_LT := SessionMultiLib.Transcendentals.«REAL_EXP_MONO_LT»
  REAL_EXP_N := SessionMultiLib.Transcendentals.«REAL_EXP_N»
  REAL_EXP_NEG := SessionMultiLib.Transcendentals.«REAL_EXP_NEG»
  REAL_EXP_POS_LE := SessionMultiLib.Transcendentals.«REAL_EXP_POS_LE»
  REAL_EXP_POS_LT := SessionMultiLib.Transcendentals.«REAL_EXP_POS_LT»
  REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS := SessionMultiLib.RealAnalysis.«REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS»
  REAL_INTEGRABLE_INTEGRAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_INTEGRAL»
  REAL_INTEGRABLE_ON_SUBINTERVAL := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_ON_SUBINTERVAL»
  REAL_INTEGRABLE_ON_SUBINTERVAL_GEN := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_ON_SUBINTERVAL_GEN»
  REAL_INTEGRABLE_RESTRICT_UNIV := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_RESTRICT_UNIV»
  REAL_INTEGRABLE_SUB := SessionMultiLib.RealAnalysis.«REAL_INTEGRABLE_SUB»
  REAL_INTEGRAL_POS := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_POS»
  REAL_INTEGRAL_REFLECT_GEN := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_REFLECT_GEN»
  REAL_INTEGRAL_RESTRICT_UNIV := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_RESTRICT_UNIV»
  REAL_INTEGRAL_SUB := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_SUB»
  REAL_INTEGRAL_UNIQUE := SessionMultiLib.RealAnalysis.«REAL_INTEGRAL_UNIQUE»
  REAL_INV_1 := Session.REAL_INV_1
  REAL_INV_EQ_0 := Session.REAL_INV_EQ_0
  REAL_INV_INV := Session.REAL_INV_INV
  REAL_INV_MUL := Session.REAL_INV_MUL
  REAL_LET_TRANS := Session.REAL_LET_TRANS
  REAL_LE_ADD := Session.REAL_LE_ADD
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_DIV := Session.REAL_LE_DIV
  REAL_LE_DIV2_EQ := Session.REAL_LE_DIV2_EQ
  REAL_LE_INV := Session.REAL_LE_INV
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_LDIV_EQ := Session.REAL_LE_LDIV_EQ
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_MAX := Session.REAL_LE_MAX
  REAL_LE_MIN := Session.REAL_LE_MIN
  REAL_LE_MUL := Session.REAL_LE_MUL
  REAL_LE_MUL2 := Session.REAL_LE_MUL2
  REAL_LE_POW_2 := Session.REAL_LE_POW_2
  REAL_LE_RDIV_EQ := Session.REAL_LE_RDIV_EQ
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LTE_TRANS := Session.REAL_LTE_TRANS
  REAL_LT_01 := Session.REAL_LT_01
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_IMP_NZ := Session.REAL_LT_IMP_NZ
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_LT_INV2 := Session.REAL_LT_INV2
  REAL_LT_LDIV_EQ := Session.REAL_LT_LDIV_EQ
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_LT_REFL := Session.REAL_LT_REFL
  REAL_LT_TRANS := Session.REAL_LT_TRANS
  REAL_MIN_LE := Session.REAL_MIN_LE
  REAL_MONOTONE_CONVERGENCE_INCREASING := SessionMultiLib.RealAnalysis.«REAL_MONOTONE_CONVERGENCE_INCREASING»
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
/-- The core theorems distributions.ml uses. -/
def core3 : HolProbability.Distributions.CoreThms3 where
  REAL_NEGLIGIBLE_SUBSET := SessionMultiLib.RealAnalysis.«REAL_NEGLIGIBLE_SUBSET»
  REAL_NEG_0 := Session.REAL_NEG_0
  REAL_NEG_LE0 := Session.REAL_NEG_LE0
  REAL_NEG_MUL2 := Session.REAL_NEG_MUL2
  REAL_NEG_NEG := Session.REAL_NEG_NEG
  REAL_NOT_LT := Session.REAL_NOT_LT
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_LE := Session.REAL_OF_NUM_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_MUL := Session.REAL_OF_NUM_MUL
  REAL_OF_NUM_POW := Session.REAL_OF_NUM_POW
  REAL_OF_NUM_SUB := Session.REAL_OF_NUM_SUB
  REAL_OF_NUM_SUC := Session.REAL_OF_NUM_SUC
  REAL_POS := Session.REAL_POS
  REAL_POW_1 := Session.REAL_POW_1
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_ADD := Session.REAL_POW_ADD
  REAL_POW_DIV := Session.REAL_POW_DIV
  REAL_POW_EQ := Session.REAL_POW_EQ
  REAL_POW_EQ_0 := Session.REAL_POW_EQ_0
  REAL_POW_LE := Session.REAL_POW_LE
  REAL_POW_LT := Session.REAL_POW_LT
  REAL_POW_MUL := Session.REAL_POW_MUL
  REAL_POW_ONE := Session.REAL_POW_ONE
  REAL_POW_POW := Session.REAL_POW_POW
  REAL_POW_SUB := Session.REAL_POW_SUB
  REAL_POW_ZERO := Session.REAL_POW_ZERO
  REAL_SERIES_ADD := SessionMultiLib.RealAnalysis.«REAL_SERIES_ADD»
  REAL_SERIES_LMUL := SessionMultiLib.RealAnalysis.«REAL_SERIES_LMUL»
  REAL_SERIES_UNIQUE := SessionMultiLib.RealAnalysis.«REAL_SERIES_UNIQUE»
  REAL_SUB_ADD2 := Session.REAL_SUB_ADD2
  REAL_SUB_LZERO := Session.REAL_SUB_LZERO
  REAL_SUB_RDISTRIB := Session.REAL_SUB_RDISTRIB
  REAL_SUB_REFL := Session.REAL_SUB_REFL
  REAL_SUB_RZERO := Session.REAL_SUB_RZERO
  REAL_SUMS_COMPLEX := SessionMultiLib.RealAnalysis.«REAL_SUMS_COMPLEX»
  REAL_SUMS_EQ := SessionMultiLib.RealAnalysis.«REAL_SUMS_EQ»
  REAL_SUMS_GP := SessionMultiLib.RealAnalysis.«REAL_SUMS_GP»
  REAL_SUMS_IM := SessionMultiLib.RealAnalysis.«REAL_SUMS_IM»
  REAL_SUMS_OFFSET_REV := SessionMultiLib.RealAnalysis.«REAL_SUMS_OFFSET_REV»
  REAL_SUMS_RE := SessionMultiLib.RealAnalysis.«REAL_SUMS_RE»
  REAL_SUMS_REINDEX := SessionMultiLib.RealAnalysis.«REAL_SUMS_REINDEX»
  RE_CEXP := SessionMultiLib.Transcendentals.«RE_CEXP»
  RE_CNJ := SessionMultiLib.ComplexAlgebra.«RE_CNJ»
  RE_CX := SessionMultiLib.ComplexAlgebra.«RE_CX»
  RE_MUL_CX := SessionMultiLib.ComplexAlgebra.«RE_MUL_CX»
  RE_MUL_II := SessionMultiLib.ComplexAlgebra.«RE_MUL_II»
  RE_SUB := SessionMultiLib.ComplexAlgebra.«RE_SUB»
  SIMPLE_EXPECTATION_COMPOSE_SUM := SessionProbability.CharacteristicFunctions.«SIMPLE_EXPECTATION_COMPOSE_SUM»
  SIMPLE_EXPECTATION_INDICATOR := SessionProbability.Expectation.«SIMPLE_EXPECTATION_INDICATOR»
  SIMPLE_RV_INDICATOR := SessionProbability.Expectation.«SIMPLE_RV_INDICATOR»
  SIMPLE_VARIANCE_ALT := SessionProbability.Expectation.«SIMPLE_VARIANCE_ALT»
  SIN_0 := SessionMultiLib.Transcendentals.«SIN_0»
  SIN_ADD := SessionMultiLib.Transcendentals.«SIN_ADD»
  SIN_BOUND := SessionMultiLib.Transcendentals.«SIN_BOUND»
  SIN_CIRCLE := SessionMultiLib.Transcendentals.«SIN_CIRCLE»
  SQRT_1 := Session.SQRT_1
  SQRT_MONO_LT_EQ := Session.SQRT_MONO_LT_EQ
  SQRT_POS_LE := Session.SQRT_POS_LE
  SQRT_POW2 := Session.SQRT_POW2
  SQRT_POW_2 := Session.SQRT_POW_2
  STD_NORMAL_CDF_BOUNDS := SessionProbability.CharacteristicFunctions.«STD_NORMAL_CDF_BOUNDS»
  STD_NORMAL_CDF_CONTINUOUS := SessionProbability.CharacteristicFunctions.«STD_NORMAL_CDF_CONTINUOUS»
  STD_NORMAL_CDF_INTERVAL := SessionProbability.CharacteristicFunctions.«STD_NORMAL_CDF_INTERVAL»
  STD_NORMAL_CDF_MONO := SessionProbability.CharacteristicFunctions.«STD_NORMAL_CDF_MONO»
  STD_NORMAL_CHAR_FN_IM := SessionProbability.CharacteristicFunctions.«STD_NORMAL_CHAR_FN_IM»
  STD_NORMAL_CHAR_FN_RE := SessionProbability.CharacteristicFunctions.«STD_NORMAL_CHAR_FN_RE»
  STD_NORMAL_DENSITY_INTEGRABLE := SessionProbability.CharacteristicFunctions.«STD_NORMAL_DENSITY_INTEGRABLE»
  STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE := SessionProbability.CharacteristicFunctions.«STD_NORMAL_DENSITY_INTEGRABLE_HALFLINE»
  STD_NORMAL_DENSITY_INTEGRAL := SessionProbability.CharacteristicFunctions.«STD_NORMAL_DENSITY_INTEGRAL»
  STD_NORMAL_DENSITY_NONNEG := SessionProbability.CharacteristicFunctions.«STD_NORMAL_DENSITY_NONNEG»
  STD_NORMAL_DENSITY_POS := SessionProbability.CharacteristicFunctions.«STD_NORMAL_DENSITY_POS»
  STD_NORMAL_DENSITY_SYM := SessionProbability.CharacteristicFunctions.«STD_NORMAL_DENSITY_SYM»
  STD_NORMAL_MEAN_ZERO := SessionProbability.CharacteristicFunctions.«STD_NORMAL_MEAN_ZERO»
  STD_NORMAL_SECOND_MOMENT := SessionProbability.CharacteristicFunctions.«STD_NORMAL_SECOND_MOMENT»
  SUB := Session.SUB
  SUBSET := Session.SUBSET
  SUBSET_TRANS := Session.SUBSET_TRANS
  SUBSET_UNIV := Session.SUBSET_UNIV
  SUB_0 := Session.SUB_0
  SUB_REFL := Session.SUB_REFL
  SUMS_GP := SessionMultiLib.Canal.«SUMS_GP»
  SUM_ADD_NUMSEG := Session.SUM_ADD_NUMSEG
  SUM_BERNSTEIN := SessionMultiLib.RealAnalysis.«SUM_BERNSTEIN»
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_EQ := Session.SUM_EQ
  SUM_EQ_NUMSEG := Session.SUM_EQ_NUMSEG
  SUM_GP := SessionMultiLib.Misc.«SUM_GP»
  SUM_IMAGE := Session.SUM_IMAGE
  SUM_LMUL := Session.SUM_LMUL
  SUM_OFFSET_0 := Session.SUM_OFFSET_0
  SUM_RMUL := Session.SUM_RMUL
  SUM_SING_NUMSEG := Session.SUM_SING_NUMSEG
  SUM_SUB_NUMSEG := Session.SUM_SUB_NUMSEG
  SUM_SUPERSET := Session.SUM_SUPERSET
  TRIVIAL_LIMIT_SEQUENTIALLY := SessionMultiLib.Metric.«TRIVIAL_LIMIT_SEQUENTIALLY»
  VECTOR_ADD_LDISTRIB := SessionMultiLib.Vectors.«VECTOR_ADD_LDISTRIB»
  VECTOR_MUL_ASSOC := SessionMultiLib.Vectors.«VECTOR_MUL_ASSOC»
  VECTOR_MUL_RNEG := SessionMultiLib.Vectors.«VECTOR_MUL_RNEG»
  bernstein := SessionMultiLib.RealAnalysis.«bernstein»
  binom := SessionLibrary.Binomial.«binom»
  char_fn_im := SessionProbability.Expectation.«char_fn_im»
  char_fn_re := SessionProbability.Expectation.«char_fn_re»
  complex_div := SessionMultiLib.ComplexAlgebra.«complex_div»
  complex_pow := SessionMultiLib.ComplexAlgebra.«complex_pow»
  has_real_integral := SessionMultiLib.RealAnalysis.«has_real_integral»
  indicator_fn := SessionProbability.RandomVariables.«indicator_fn»
  is_realinterval := SessionMultiLib.Misc.«is_realinterval»
  o_DEF := Session.o_DEF
  o_THM := Session.o_THM
  random_variable := SessionProbability.RandomVariables.«random_variable»
  real_abs := Session.real_abs
  real_bounded := SessionMultiLib.Metric.«real_bounded»
  real_div := Session.real_div
  real_ge := Session.real_ge
  real_integrable_on := SessionMultiLib.RealAnalysis.«real_integrable_on»
  real_min := Session.real_min
  real_pow := Session.real_pow
  real_sums := SessionMultiLib.RealAnalysis.«real_sums»
  simple_char_fn_im := SessionProbability.CharacteristicFunctions.«simple_char_fn_im»
  simple_char_fn_re := SessionProbability.CharacteristicFunctions.«simple_char_fn_re»
  simple_expectation := SessionProbability.Expectation.«simple_expectation»
  simple_rv := SessionProbability.Expectation.«simple_rv»
  std_normal_cdf := SessionProbability.CharacteristicFunctions.«std_normal_cdf»
  std_normal_density := SessionProbability.CharacteristicFunctions.«std_normal_density»
  variance := SessionProbability.Expectation.«variance»

/-- What distributions.ml uses from Session. -/
def deps : HolProbability.Distributions.DistributionsDeps where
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
  VECTOR_ARITH_TAC := SessionMultiLib.Vectors.VECTOR_ARITH_TAC
  REAL_DIFF_TAC := SessionMultiLib.RealAnalysis.REAL_DIFF_TAC
  core1 := core1
  core2 := core2
  core3 := core3

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in distributions.ml order. -/
initialize BDistributions01 : HolProbability.Distributions.Distributions01 ←
  ioB "setupDistributions01" (HolProbability.Distributions.setupDistributions01 deps).run
initialize BDistributions02 : HolProbability.Distributions.Distributions02 ←
  ioB "setupDistributions02" (HolProbability.Distributions.setupDistributions02 deps BDistributions01).run
initialize BDistributions03 : HolProbability.Distributions.Distributions03 ←
  ioB "setupDistributions03" (HolProbability.Distributions.setupDistributions03 deps BDistributions02).run
initialize BDistributions04 : HolProbability.Distributions.Distributions04 ←
  ioB "setupDistributions04" (HolProbability.Distributions.setupDistributions04 deps BDistributions02 BDistributions03).run
initialize BDistributions05 : HolProbability.Distributions.Distributions05 ←
  ioB "setupDistributions05" (HolProbability.Distributions.setupDistributions05 deps BDistributions03 BDistributions04).run
initialize BDistributions06 : HolProbability.Distributions.Distributions06 ←
  ioB "setupDistributions06" (HolProbability.Distributions.setupDistributions06 deps BDistributions01 BDistributions04 BDistributions05).run
initialize BDistributions07 : HolProbability.Distributions.Distributions07 ←
  ioB "setupDistributions07" (HolProbability.Distributions.setupDistributions07 deps BDistributions01 BDistributions04 BDistributions05 BDistributions06).run
initialize BDistributions08 : HolProbability.Distributions.Distributions08 ←
  ioB "setupDistributions08" (HolProbability.Distributions.setupDistributions08 deps BDistributions01 BDistributions02 BDistributions04 BDistributions05 BDistributions06 BDistributions07).run

-- Distributions01
def bernoulli_rv : thm := BDistributions01.bernoulli_rv
def BERNOULLI_RV_PROB_ZERO : thm := BDistributions01.BERNOULLI_RV_PROB_ZERO
def BERNOULLI_RV_EXPECTATION : thm := BDistributions01.BERNOULLI_RV_EXPECTATION
def BERNOULLI_RV_VARIANCE : thm := BDistributions01.BERNOULLI_RV_VARIANCE
def INDICATOR_BERNOULLI : thm := BDistributions01.INDICATOR_BERNOULLI
def binomial_rv : thm := BDistributions01.binomial_rv
def BERNOULLI_IS_BINOMIAL_1 : thm := BDistributions01.BERNOULLI_IS_BINOMIAL_1
def SUM_BINOMIAL_FIRST_MOMENT : thm := BDistributions01.SUM_BINOMIAL_FIRST_MOMENT
def SUM_BINOMIAL_SECOND_MOMENT : thm := BDistributions01.SUM_BINOMIAL_SECOND_MOMENT
def BINOMIAL_RV_EXPECTATION : thm := BDistributions01.BINOMIAL_RV_EXPECTATION
def SUM_BINOMIAL_SECOND_RAW_MOMENT : thm := BDistributions01.SUM_BINOMIAL_SECOND_RAW_MOMENT
def BINOMIAL_RV_VARIANCE : thm := BDistributions01.BINOMIAL_RV_VARIANCE
def REAL_EXP_CONVERGES : thm := BDistributions01.REAL_EXP_CONVERGES
def poisson_pmf : thm := BDistributions01.poisson_pmf
def POISSON_PMF_SUMS : thm := BDistributions01.POISSON_PMF_SUMS
def POISSON_PMF_POS : thm := BDistributions01.POISSON_PMF_POS
def REALLIM_SHIFT_SUC : thm := BDistributions01.REALLIM_SHIFT_SUC
def REALLIM_POW_EXP_NEG' : thm := BDistributions01.REALLIM_POW_EXP_NEG'
def REALLIM_RATIO_TO_1 : thm := BDistributions01.REALLIM_RATIO_TO_1
def REALLIM_BINOM_OVER_NPOWER : thm := BDistributions01.REALLIM_BINOM_OVER_NPOWER
def POISSON_LIMIT : thm := BDistributions01.POISSON_LIMIT
def geometric_pmf : thm := BDistributions01.geometric_pmf
def GEOMETRIC_PMF_SUMS : thm := BDistributions01.GEOMETRIC_PMF_SUMS
def GEOMETRIC_PMF_POS : thm := BDistributions01.GEOMETRIC_PMF_POS
def SUM_GP_DERIVATIVE : thm := BDistributions01.SUM_GP_DERIVATIVE

-- Distributions02
def SUM_KX_POW : thm := BDistributions02.SUM_KX_POW
def REALLIM_N_TIMES_POWN : thm := BDistributions02.REALLIM_N_TIMES_POWN
def REAL_SUMS_KX_POW : thm := BDistributions02.REAL_SUMS_KX_POW
def GEOMETRIC_MEAN_SERIES : thm := BDistributions02.GEOMETRIC_MEAN_SERIES
def REAL_POW_OFFSET2 : thm := BDistributions02.REAL_POW_OFFSET2
def REALLIM_NSQUARED_TIMES_POWN : thm := BDistributions02.REALLIM_NSQUARED_TIMES_POWN
def POLY_IDENTITY : thm := BDistributions02.POLY_IDENTITY
def SUM_GP_SECOND_DERIVATIVE : thm := BDistributions02.SUM_GP_SECOND_DERIVATIVE
def SUM_KK1X_POW : thm := BDistributions02.SUM_KK1X_POW
def POW_PRED : thm := BDistributions02.POW_PRED
def NUMERATOR_LIMIT : thm := BDistributions02.NUMERATOR_LIMIT
def REAL_SUMS_KK1X_POW : thm := BDistributions02.REAL_SUMS_KK1X_POW
def GEOMETRIC_SECOND_FACTORIAL_MOMENT : thm := BDistributions02.GEOMETRIC_SECOND_FACTORIAL_MOMENT
def GEOMETRIC_SECOND_MOMENT : thm := BDistributions02.GEOMETRIC_SECOND_MOMENT
def GEOMETRIC_VARIANCE_SERIES : thm := BDistributions02.GEOMETRIC_VARIANCE_SERIES
def REALLIM_POW_TIMES_POWN : thm := BDistributions02.REALLIM_POW_TIMES_POWN
def BINOM_LE_POW : thm := BDistributions02.BINOM_LE_POW
def BINOM_SYMM_ADD : thm := BDistributions02.BINOM_SYMM_ADD
def REALLIM_BINOM_POWN : thm := BDistributions02.REALLIM_BINOM_POWN
def BINOM_DIAG : thm := BDistributions02.BINOM_DIAG
def BINOM_PASCAL_ADD : thm := BDistributions02.BINOM_PASCAL_ADD
def NB_SERIES_TELESCOPING : thm := BDistributions02.NB_SERIES_TELESCOPING
def NB_SERIES : thm := BDistributions02.NB_SERIES
def neg_binomial_pmf : thm := BDistributions02.neg_binomial_pmf
def NEG_BINOMIAL_PMF_POS : thm := BDistributions02.NEG_BINOMIAL_PMF_POS
def NEG_BINOMIAL_PMF_SUMS : thm := BDistributions02.NEG_BINOMIAL_PMF_SUMS
def GEOMETRIC_IS_NEG_BINOMIAL_1 : thm := BDistributions02.GEOMETRIC_IS_NEG_BINOMIAL_1

-- Distributions03
def BINOM_KBINOM_IDENTITY : thm := BDistributions03.BINOM_KBINOM_IDENTITY
def NEG_BINOMIAL_MEAN_SERIES : thm := BDistributions03.NEG_BINOMIAL_MEAN_SERIES
def BINOM_KBINOM_IDENTITY2 : thm := BDistributions03.BINOM_KBINOM_IDENTITY2
def NEG_BINOMIAL_SECOND_FACTORIAL_MOMENT : thm := BDistributions03.NEG_BINOMIAL_SECOND_FACTORIAL_MOMENT
def NEG_BINOMIAL_VARIANCE_SERIES : thm := BDistributions03.NEG_BINOMIAL_VARIANCE_SERIES
def STD_NORMAL_CDF_COMPLEMENT : thm := BDistributions03.STD_NORMAL_CDF_COMPLEMENT
def STD_NORMAL_CDF_ZERO : thm := BDistributions03.STD_NORMAL_CDF_ZERO
def STD_NORMAL_INTEGRAL_INTERVAL_TENDS_1 : thm := BDistributions03.STD_NORMAL_INTEGRAL_INTERVAL_TENDS_1
def STD_NORMAL_CDF_SEQ_TENDS_1 : thm := BDistributions03.STD_NORMAL_CDF_SEQ_TENDS_1
def STD_NORMAL_CDF_LIMIT_POS : thm := BDistributions03.STD_NORMAL_CDF_LIMIT_POS
def STD_NORMAL_CDF_LIMIT_NEG : thm := BDistributions03.STD_NORMAL_CDF_LIMIT_NEG
def normal_density : thm := BDistributions03.normal_density
def normal_cdf : thm := BDistributions03.normal_cdf
def NORMAL_DENSITY_STANDARDIZE : thm := BDistributions03.NORMAL_DENSITY_STANDARDIZE
def NORMAL_DENSITY_STANDARD : thm := BDistributions03.NORMAL_DENSITY_STANDARD
def NORMAL_CDF_STANDARD : thm := BDistributions03.NORMAL_CDF_STANDARD
def NORMAL_DENSITY_POS : thm := BDistributions03.NORMAL_DENSITY_POS
def NORMAL_DENSITY_NONNEG : thm := BDistributions03.NORMAL_DENSITY_NONNEG
def NORMAL_DENSITY_SYM : thm := BDistributions03.NORMAL_DENSITY_SYM
def NORMAL_CDF_BOUNDS : thm := BDistributions03.NORMAL_CDF_BOUNDS
def NORMAL_CDF_MONO : thm := BDistributions03.NORMAL_CDF_MONO
def NORMAL_CDF_CONTINUOUS : thm := BDistributions03.NORMAL_CDF_CONTINUOUS
def NORMAL_CDF_COMPLEMENT : thm := BDistributions03.NORMAL_CDF_COMPLEMENT
def NORMAL_CDF_MEAN : thm := BDistributions03.NORMAL_CDF_MEAN
def NORMAL_CDF_LIMIT_POS : thm := BDistributions03.NORMAL_CDF_LIMIT_POS
def NORMAL_CDF_LIMIT_NEG : thm := BDistributions03.NORMAL_CDF_LIMIT_NEG
def HAS_REAL_INTEGRAL_AFFINITY_UNIV : thm := BDistributions03.HAS_REAL_INTEGRAL_AFFINITY_UNIV

-- Distributions04
def NORMAL_DENSITY_INTEGRAL : thm := BDistributions04.NORMAL_DENSITY_INTEGRAL
def NORMAL_DENSITY_INTEGRABLE : thm := BDistributions04.NORMAL_DENSITY_INTEGRABLE
def NORMAL_MEAN_HELPER : thm := BDistributions04.NORMAL_MEAN_HELPER
def NORMAL_MEAN : thm := BDistributions04.NORMAL_MEAN
def NORMAL_MEAN_INTEGRAL : thm := BDistributions04.NORMAL_MEAN_INTEGRAL
def NORMAL_VARIANCE : thm := BDistributions04.NORMAL_VARIANCE
def NORMAL_VARIANCE_INTEGRAL : thm := BDistributions04.NORMAL_VARIANCE_INTEGRAL
def exponential_density : thm := BDistributions04.exponential_density
def EXPONENTIAL_DENSITY_NONNEG : thm := BDistributions04.EXPONENTIAL_DENSITY_NONNEG
def EXPONENTIAL_DENSITY_POS : thm := BDistributions04.EXPONENTIAL_DENSITY_POS
def EXPONENTIAL_DENSITY_ZERO : thm := BDistributions04.EXPONENTIAL_DENSITY_ZERO
def EXPONENTIAL_HAS_REAL_DERIVATIVE : thm := BDistributions04.EXPONENTIAL_HAS_REAL_DERIVATIVE
def EXPONENTIAL_HAS_REAL_DERIVATIVE_WITHIN : thm := BDistributions04.EXPONENTIAL_HAS_REAL_DERIVATIVE_WITHIN
def EXPONENTIAL_INTEGRAL_INTERVAL : thm := BDistributions04.EXPONENTIAL_INTEGRAL_INTERVAL
def EXPONENTIAL_REAL_CONTINUOUS : thm := BDistributions04.EXPONENTIAL_REAL_CONTINUOUS
def EXPONENTIAL_INTEGRABLE_INTERVAL : thm := BDistributions04.EXPONENTIAL_INTEGRABLE_INTERVAL
def EXPONENTIAL_LIMIT_POSINFINITY : thm := BDistributions04.EXPONENTIAL_LIMIT_POSINFINITY
def EXPONENTIAL_INTEGRAL_SEQ_TENDS_1 : thm := BDistributions04.EXPONENTIAL_INTEGRAL_SEQ_TENDS_1
def EXPONENTIAL_DENSITY_INTEGRAL : thm := BDistributions04.EXPONENTIAL_DENSITY_INTEGRAL
def exponential_cdf : thm := BDistributions04.exponential_cdf
def EXPONENTIAL_CDF_ZERO : thm := BDistributions04.EXPONENTIAL_CDF_ZERO
def EXPONENTIAL_CDF_NONNEG : thm := BDistributions04.EXPONENTIAL_CDF_NONNEG
def EXPONENTIAL_CDF_LE_1 : thm := BDistributions04.EXPONENTIAL_CDF_LE_1
def EXPONENTIAL_MEMORYLESS : thm := BDistributions04.EXPONENTIAL_MEMORYLESS
def REAL_EXP_QUADRATIC_BOUND : thm := BDistributions04.REAL_EXP_QUADRATIC_BOUND
def EXPONENTIAL_LINEAR_DECAY_SEQ : thm := BDistributions04.EXPONENTIAL_LINEAR_DECAY_SEQ
def EXPONENTIAL_MEAN_ANTIDERIV : thm := BDistributions04.EXPONENTIAL_MEAN_ANTIDERIV
def EXPONENTIAL_MEAN_INTEGRAL_INTERVAL : thm := BDistributions04.EXPONENTIAL_MEAN_INTEGRAL_INTERVAL
def EXPONENTIAL_MEAN_SEQ_TENDS : thm := BDistributions04.EXPONENTIAL_MEAN_SEQ_TENDS
def EXPONENTIAL_MEAN : thm := BDistributions04.EXPONENTIAL_MEAN
def EXPONENTIAL_MEAN_INTEGRAL : thm := BDistributions04.EXPONENTIAL_MEAN_INTEGRAL
def EXPONENTIAL_QUADRATIC_DECAY_SEQ : thm := BDistributions04.EXPONENTIAL_QUADRATIC_DECAY_SEQ
def EXPONENTIAL_PRODUCT_DECAY_SEQ : thm := BDistributions04.EXPONENTIAL_PRODUCT_DECAY_SEQ

-- Distributions05
def EXPONENTIAL_SECOND_MOMENT_ANTIDERIV : thm := BDistributions05.EXPONENTIAL_SECOND_MOMENT_ANTIDERIV
def EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL : thm := BDistributions05.EXPONENTIAL_SECOND_MOMENT_INTEGRAL_INTERVAL
def EXPONENTIAL_SECOND_MOMENT_SEQ_TENDS : thm := BDistributions05.EXPONENTIAL_SECOND_MOMENT_SEQ_TENDS
def EXPONENTIAL_SECOND_MOMENT : thm := BDistributions05.EXPONENTIAL_SECOND_MOMENT
def EXPONENTIAL_SECOND_MOMENT_INTEGRAL : thm := BDistributions05.EXPONENTIAL_SECOND_MOMENT_INTEGRAL
def EXPONENTIAL_VARIANCE_INTEGRAL : thm := BDistributions05.EXPONENTIAL_VARIANCE_INTEGRAL
def uniform_density : thm := BDistributions05.uniform_density
def uniform_cdf : thm := BDistributions05.uniform_cdf
def UNIFORM_DENSITY_NONNEG : thm := BDistributions05.UNIFORM_DENSITY_NONNEG
def UNIFORM_DENSITY_POS : thm := BDistributions05.UNIFORM_DENSITY_POS
def UNIFORM_DENSITY_ZERO : thm := BDistributions05.UNIFORM_DENSITY_ZERO
def UNIFORM_DENSITY_VALUE : thm := BDistributions05.UNIFORM_DENSITY_VALUE
def UNIFORM_DENSITY_INTEGRAL : thm := BDistributions05.UNIFORM_DENSITY_INTEGRAL
def UNIFORM_DENSITY_INTEGRABLE : thm := BDistributions05.UNIFORM_DENSITY_INTEGRABLE
def UNIFORM_CDF_LEFT : thm := BDistributions05.UNIFORM_CDF_LEFT
def UNIFORM_CDF_RIGHT : thm := BDistributions05.UNIFORM_CDF_RIGHT
def UNIFORM_CDF_BOUNDS : thm := BDistributions05.UNIFORM_CDF_BOUNDS
def UNIFORM_CDF_MONO : thm := BDistributions05.UNIFORM_CDF_MONO
def IDENTITY_HAS_REAL_INTEGRAL : thm := BDistributions05.IDENTITY_HAS_REAL_INTEGRAL
def UNIFORM_MEAN : thm := BDistributions05.UNIFORM_MEAN
def UNIFORM_MEAN_INTEGRAL : thm := BDistributions05.UNIFORM_MEAN_INTEGRAL
def SQUARE_HAS_REAL_INTEGRAL : thm := BDistributions05.SQUARE_HAS_REAL_INTEGRAL
def UNIFORM_SECOND_MOMENT : thm := BDistributions05.UNIFORM_SECOND_MOMENT
def UNIFORM_SECOND_MOMENT_INTEGRAL : thm := BDistributions05.UNIFORM_SECOND_MOMENT_INTEGRAL
def UNIFORM_VARIANCE_INTEGRAL : thm := BDistributions05.UNIFORM_VARIANCE_INTEGRAL
def NORMAL_SHIFTED_COS_INTEGRAL : thm := BDistributions05.NORMAL_SHIFTED_COS_INTEGRAL
def NORMAL_SHIFTED_SIN_INTEGRAL : thm := BDistributions05.NORMAL_SHIFTED_SIN_INTEGRAL
def NORMAL_CHAR_FN_RE : thm := BDistributions05.NORMAL_CHAR_FN_RE
def NORMAL_CHAR_FN_IM : thm := BDistributions05.NORMAL_CHAR_FN_IM
def COS_HAS_REAL_INTEGRAL : thm := BDistributions05.COS_HAS_REAL_INTEGRAL

-- Distributions06
def SIN_HAS_REAL_INTEGRAL : thm := BDistributions06.SIN_HAS_REAL_INTEGRAL
def UNIFORM_CHAR_FN_RE : thm := BDistributions06.UNIFORM_CHAR_FN_RE
def UNIFORM_CHAR_FN_IM : thm := BDistributions06.UNIFORM_CHAR_FN_IM
def EXP_COS_ANTIDERIV : thm := BDistributions06.EXP_COS_ANTIDERIV
def EXP_SIN_ANTIDERIV : thm := BDistributions06.EXP_SIN_ANTIDERIV
def EXP_COS_INTEGRAL_INTERVAL : thm := BDistributions06.EXP_COS_INTEGRAL_INTERVAL
def EXP_SIN_INTEGRAL_INTERVAL : thm := BDistributions06.EXP_SIN_INTEGRAL_INTERVAL
def EXPONENTIAL_DENSITY_INTEGRABLE_NONNEG : thm := BDistributions06.EXPONENTIAL_DENSITY_INTEGRABLE_NONNEG
def EXPONENTIAL_CHAR_FN_RE : thm := BDistributions06.EXPONENTIAL_CHAR_FN_RE
def EXPONENTIAL_CHAR_FN_IM : thm := BDistributions06.EXPONENTIAL_CHAR_FN_IM
def BERNOULLI_CHAR_FN_RE : thm := BDistributions06.BERNOULLI_CHAR_FN_RE
def BERNOULLI_CHAR_FN_IM : thm := BDistributions06.BERNOULLI_CHAR_FN_IM
def BINOMIAL_CHAR_FN_RE : thm := BDistributions06.BINOMIAL_CHAR_FN_RE
def BINOMIAL_CHAR_FN_IM : thm := BDistributions06.BINOMIAL_CHAR_FN_IM

-- Distributions07
def POISSON_CHAR_FN_RE : thm := BDistributions07.POISSON_CHAR_FN_RE
def POISSON_CHAR_FN_IM : thm := BDistributions07.POISSON_CHAR_FN_IM
def GEOMETRIC_CHAR_FN_RE : thm := BDistributions07.GEOMETRIC_CHAR_FN_RE
def GEOMETRIC_CHAR_FN_IM : thm := BDistributions07.GEOMETRIC_CHAR_FN_IM
def has_density : thm := BDistributions07.has_density
def HAS_DENSITY_RV : thm := BDistributions07.HAS_DENSITY_RV
def HAS_DENSITY_NONNEG : thm := BDistributions07.HAS_DENSITY_NONNEG
def HAS_DENSITY_INTEGRAL_ONE : thm := BDistributions07.HAS_DENSITY_INTEGRAL_ONE
def HAS_DENSITY_INTERVAL_PROB : thm := BDistributions07.HAS_DENSITY_INTERVAL_PROB
def HAS_DENSITY_INTEGRABLE : thm := BDistributions07.HAS_DENSITY_INTEGRABLE
def LOTUS_BOUNDED_CONTINUOUS : thm := BDistributions07.LOTUS_BOUNDED_CONTINUOUS
def LOTUS_NONNEG_CONTINUOUS : thm := BDistributions07.LOTUS_NONNEG_CONTINUOUS
def LOTUS_CONTINUOUS : thm := BDistributions07.LOTUS_CONTINUOUS
def LOTUS_COS : thm := BDistributions07.LOTUS_COS
def LOTUS_SIN : thm := BDistributions07.LOTUS_SIN
def normal_distributed : thm := BDistributions07.normal_distributed
def uniform_distributed : thm := BDistributions07.uniform_distributed
def exponential_distributed : thm := BDistributions07.exponential_distributed
def CHAR_FN_RE_NORMAL_DIST : thm := BDistributions07.CHAR_FN_RE_NORMAL_DIST
def CHAR_FN_IM_NORMAL_DIST : thm := BDistributions07.CHAR_FN_IM_NORMAL_DIST
def CHAR_FN_RE_UNIFORM_DIST : thm := BDistributions07.CHAR_FN_RE_UNIFORM_DIST
def CHAR_FN_IM_UNIFORM_DIST : thm := BDistributions07.CHAR_FN_IM_UNIFORM_DIST
def CHAR_FN_RE_EXPONENTIAL_DIST : thm := BDistributions07.CHAR_FN_RE_EXPONENTIAL_DIST
def CHAR_FN_IM_EXPONENTIAL_DIST : thm := BDistributions07.CHAR_FN_IM_EXPONENTIAL_DIST
def EXPECTATION_NORMAL_DIST : thm := BDistributions07.EXPECTATION_NORMAL_DIST
def VARIANCE_NORMAL_DIST : thm := BDistributions07.VARIANCE_NORMAL_DIST
def EXPECTATION_UNIFORM_DIST : thm := BDistributions07.EXPECTATION_UNIFORM_DIST
def VARIANCE_UNIFORM_DIST : thm := BDistributions07.VARIANCE_UNIFORM_DIST

-- Distributions08
def EXPECTATION_EXPONENTIAL_DIST : thm := BDistributions08.EXPECTATION_EXPONENTIAL_DIST
def VARIANCE_EXPONENTIAL_DIST : thm := BDistributions08.VARIANCE_EXPONENTIAL_DIST
def POISSON_PMF_RECURSION : thm := BDistributions08.POISSON_PMF_RECURSION
def POISSON_MEAN_SERIES : thm := BDistributions08.POISSON_MEAN_SERIES
def POISSON_SECOND_FACTORIAL_MOMENT : thm := BDistributions08.POISSON_SECOND_FACTORIAL_MOMENT
def POISSON_SECOND_MOMENT : thm := BDistributions08.POISSON_SECOND_MOMENT
def POISSON_VARIANCE_SERIES : thm := BDistributions08.POISSON_VARIANCE_SERIES
def has_pmf : thm := BDistributions08.has_pmf
def HAS_PMF_RV : thm := BDistributions08.HAS_PMF_RV
def HAS_PMF_NONNEG : thm := BDistributions08.HAS_PMF_NONNEG
def HAS_PMF_SUMS_ONE : thm := BDistributions08.HAS_PMF_SUMS_ONE
def HAS_PMF_PROB : thm := BDistributions08.HAS_PMF_PROB
def LOTUS_PMF_COS : thm := BDistributions08.LOTUS_PMF_COS
def LOTUS_PMF_SIN : thm := BDistributions08.LOTUS_PMF_SIN
def LOTUS_PMF_INTEGRABLE : thm := BDistributions08.LOTUS_PMF_INTEGRABLE
def poisson_distributed : thm := BDistributions08.poisson_distributed
def geometric_distributed : thm := BDistributions08.geometric_distributed
def CHAR_FN_RE_POISSON_DIST : thm := BDistributions08.CHAR_FN_RE_POISSON_DIST
def CHAR_FN_IM_POISSON_DIST : thm := BDistributions08.CHAR_FN_IM_POISSON_DIST
def CHAR_FN_RE_GEOMETRIC_DIST : thm := BDistributions08.CHAR_FN_RE_GEOMETRIC_DIST
def CHAR_FN_IM_GEOMETRIC_DIST : thm := BDistributions08.CHAR_FN_IM_GEOMETRIC_DIST
def EXPECTATION_POISSON_DIST : thm := BDistributions08.EXPECTATION_POISSON_DIST
def VARIANCE_POISSON_DIST : thm := BDistributions08.VARIANCE_POISSON_DIST
def EXPECTATION_GEOMETRIC_DIST : thm := BDistributions08.EXPECTATION_GEOMETRIC_DIST
def VARIANCE_GEOMETRIC_DIST : thm := BDistributions08.VARIANCE_GEOMETRIC_DIST
def CHAR_FN_RE_BINOMIAL_RV : thm := BDistributions08.CHAR_FN_RE_BINOMIAL_RV
def CHAR_FN_IM_BINOMIAL_RV : thm := BDistributions08.CHAR_FN_IM_BINOMIAL_RV

/-- `needs "Probability/distributions.ml"`: already done by importing this module. -/
def ensureDistributions : IO Unit := pure ()

end SessionProbability.Distributions

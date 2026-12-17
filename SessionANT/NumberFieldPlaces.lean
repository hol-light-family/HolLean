/- ---------------------------------------------------------------------- -/
/- Session wiring for ANT/number_field_places.ml                        . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionANT/NumberFieldPlaces.lean

  The session half of the number_field_places.ml translation: it supplies HolANT.NumberFieldPlaces's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "ANT/number_field_places.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolANT.NumberFieldPlaces
import SessionLibrary.Binomial
import SessionLibrary.Iter
import SessionLibrary.Prime
import SessionLibrary.Pocklington
import SessionLibrary.Wo
import SessionLibrary.Card
import SessionLibrary.RingTheory
import SessionLibrary.Frag
import SessionLibrary.GroupTheory
import SessionLibrary.Products
import SessionANT.Algmisc
import SessionLibrary.Matroids
import SessionLibrary.Permutations
import SessionLibrary.RingDet
import SessionLibrary.FieldTheory
import SessionANT.Integral
import SessionANT.IdealArith
import SessionANT.Dedekind
import SessionANT.DedekindStruct
import SessionANT.IdealNorm
import SessionLibrary.Isum
import SessionANT.Zlattice
import SessionLibrary.Floor
import SessionANT.Numfield
import SessionANT.RingOfIntegers
import SessionANT.DedekindLocal
import SessionANT.DedekindValuation
import SessionANT.NormIndex
import SessionANT.Classgroup
import SessionANT.NfValuation
import SessionANT.ClassgroupGroup
import SessionLibrary.RingGroups
import SessionANT.FingenGroup
import SessionANT.PrimeSplit
import SessionANT.Discriminant
import SessionANT.TraceForm
import SessionANT.RelativeSplit
import SessionANT.Integrality
import SessionMultiLib.Misc
import SessionMultiLib.Metric
import SessionMultiLib.Homology
import SessionMultiLib.Vectors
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
import SessionMultiLib.MoreTop
import SessionMultiLib.Cauchy
import SessionMultiLib.ComplexRing
import SessionMultiLib.ComplexField
import SessionANT.ComplexEmbeddings
import SessionANT.FractionalIdeals
import SessionANT.DedekindCriteria
import SessionANT.SIntegers
import SessionANT.Sunits
import SessionANT.PowerBasis
import SessionANT.InfinitePlaces
import SessionANT.LinearForms
import SessionANT.FiniteFieldTrace
import SessionANT.Ramification
import SessionANT.Quadratic
import SessionANT.MinkowskiTheory
import SessionANT.UnitTheorem
import SessionANT.ValuationRing
import SessionANT.DedekindAbsolute
import SessionANT.ProductFormula
import SessionANT.Regulator
import SessionANT.SunitRank
import SessionANT.Different
import SessionANT.AbsoluteValues
import SessionANT.Places

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionANT.NumberFieldPlaces

/-- The core theorems number_field_places.ml uses. -/
def core1 : HolANT.NumberFieldPlaces.CoreThms1 where
  ABELIAN_SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«ABELIAN_SUBGROUP_GENERATED»
  ABELIAN_UNIT_GROUP := SessionLibrary.RingGroups.«ABELIAN_UNIT_GROUP»
  ABSOLUTE_VALUE_0 := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_0»
  ABSOLUTE_VALUE_1 := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_1»
  ABSOLUTE_VALUE_DIV := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_DIV»
  ABSOLUTE_VALUE_EQUIVALENT_SYM := SessionANT.AbsoluteValues.«ABSOLUTE_VALUE_EQUIVALENT_SYM»
  ABSOLUTE_VALUE_INV := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_INV»
  ABSOLUTE_VALUE_MUL := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_MUL»
  ABSOLUTE_VALUE_NEG := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_NEG»
  ABSOLUTE_VALUE_POS := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_POS»
  ABSOLUTE_VALUE_POW := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_POW»
  ABSOLUTE_VALUE_RING_OF_NUM_LE := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_RING_OF_NUM_LE»
  ABSOLUTE_VALUE_RING_SUM := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_RING_SUM»
  ABSOLUTE_VALUE_SUBFIELD_GENERATED := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_SUBFIELD_GENERATED»
  ABSOLUTE_VALUE_SUB_LE := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_SUB_LE»
  ABSOLUTE_VALUE_WEAK_APPROXIMATION := SessionANT.AbsoluteValues.«ABSOLUTE_VALUE_WEAK_APPROXIMATION»
  ALGEBRA_TRACE_NORM_IN_CARRIER := SessionLibrary.RingDet.«ALGEBRA_TRACE_NORM_IN_CARRIER»
  CARD_EQ_0 := Session.CARD_EQ_0
  CARD_IMAGE_INJ := Session.CARD_IMAGE_INJ
  CARD_UNION := Session.CARD_UNION
  CARRIER_SUBGROUP_GENERATED_SUBGROUP := SessionLibrary.GroupTheory.«CARRIER_SUBGROUP_GENERATED_SUBGROUP»
  COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE := SessionANT.ProductFormula.«COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE»
  COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE_ARCHIMEDEAN := SessionANT.Places.«COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE_ARCHIMEDEAN»
  COMPLEX_EMBEDDINGS_NORM_FUN_EQ := SessionANT.InfinitePlaces.«COMPLEX_EMBEDDINGS_NORM_FUN_EQ»
  COMPLEX_NORM_CX := SessionMultiLib.ComplexAlgebra.«COMPLEX_NORM_CX»
  COMPLEX_NORM_DIV := SessionMultiLib.ComplexAlgebra.«COMPLEX_NORM_DIV»
  COMPLEX_NORM_MUL := SessionMultiLib.ComplexAlgebra.«COMPLEX_NORM_MUL»
  COMPLEX_NORM_POW := SessionMultiLib.ComplexAlgebra.«COMPLEX_NORM_POW»
  COMPLEX_RING_CLAUSES := SessionMultiLib.ComplexRing.«COMPLEX_RING_CLAUSES»
  COMPLEX_RING_DIV := SessionMultiLib.ComplexRing.«COMPLEX_RING_DIV»
  COMPLEX_RING_OF_INT := SessionMultiLib.ComplexRing.«COMPLEX_RING_OF_INT»
  COMPLEX_RING_OF_NUM := SessionMultiLib.ComplexRing.«COMPLEX_RING_OF_NUM»
  COMPLEX_RING_POW := SessionMultiLib.ComplexRing.«COMPLEX_RING_POW»
  CONJ_ASSOC := Session.CONJ_ASSOC
  DEDEKIND_VALUATION_ABSOLUTE_VALUE_UNIQUE := SessionANT.AbsoluteValues.«DEDEKIND_VALUATION_ABSOLUTE_VALUE_UNIQUE»
  DEDEKIND_VALUATION_NORMALIZED_ABSOLUTE_VALUE := SessionANT.DedekindAbsolute.«DEDEKIND_VALUATION_NORMALIZED_ABSOLUTE_VALUE»
  DIVIDES_ZERO := SessionLibrary.Prime.«DIVIDES_ZERO»
  EMPTY_SUBSET := Session.EMPTY_SUBSET
  EQ_IMP := Session.EQ_IMP
  EQ_TRANS := Session.EQ_TRANS
  EXISTS_UNIQUE_THM := Session.EXISTS_UNIQUE_THM
  EXTENSION := Session.EXTENSION
  EXTENSIONAL := Session.EXTENSIONAL
  FIELD_HOMOMORPHISM_DIV := SessionLibrary.RingTheory.«FIELD_HOMOMORPHISM_DIV»
  FIELD_IMP_INTEGRAL_DOMAIN := SessionLibrary.RingTheory.«FIELD_IMP_INTEGRAL_DOMAIN»
  FIELD_INV_EQ_0 := SessionLibrary.RingTheory.«FIELD_INV_EQ_0»
  FIELD_NONTRIVIAL := SessionLibrary.RingTheory.«FIELD_NONTRIVIAL»
  FIELD_SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«FIELD_SUBFIELD_GENERATED»
  FIELD_UNIT := SessionLibrary.RingTheory.«FIELD_UNIT»
  FINITELY_GENERATED_ABELIAN_SUBGROUP := SessionLibrary.GroupTheory.«FINITELY_GENERATED_ABELIAN_SUBGROUP»
  FINITELY_GENERATED_S_UNIT_GROUP := SessionANT.Sunits.«FINITELY_GENERATED_S_UNIT_GROUP»
  FINITE_COMPLEX_EMBEDDINGS := SessionANT.ComplexEmbeddings.«FINITE_COMPLEX_EMBEDDINGS»
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_IMAGE_INJ_GENERAL := Session.FINITE_IMAGE_INJ_GENERAL
  FINITE_INFINITE_PLACES := SessionANT.InfinitePlaces.«FINITE_INFINITE_PLACES»
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_NUMSEG_LT := Session.FINITE_NUMSEG_LT
  FINITE_RESTRICT := Session.FINITE_RESTRICT
  FINITE_SUBSET := Session.FINITE_SUBSET
  FINITE_UNION := Session.FINITE_UNION
  FORALL_INT_CASES := Session.FORALL_INT_CASES
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FORALL_IN_INSERT := Session.FORALL_IN_INSERT
  FREE_BASIS_IN_CARRIER := SessionLibrary.RingDet.«FREE_BASIS_IN_CARRIER»
  FUN_EQ_THM := Session.FUN_EQ_THM
  FUN_IN_IMAGE := Session.FUN_IN_IMAGE
  GROUPS_EQ := SessionLibrary.GroupTheory.«GROUPS_EQ»
  GROUP_ID := SessionLibrary.GroupTheory.«GROUP_ID»
  GROUP_INV := SessionLibrary.GroupTheory.«GROUP_INV»
  GROUP_MUL := SessionLibrary.GroupTheory.«GROUP_MUL»
  GROUP_POW_SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«GROUP_POW_SUBGROUP_GENERATED»
  IMAGE_EQ_EMPTY := Session.IMAGE_EQ_EMPTY
  INFINITE := Session.INFINITE
  INFINITE_IMAGE := Session.INFINITE_IMAGE
  INFINITE_PLACES_NONEMPTY := SessionANT.InfinitePlaces.«INFINITE_PLACES_NONEMPTY»
  INTEGRAL_DOMAIN_MUL_EQ_0 := SessionLibrary.RingTheory.«INTEGRAL_DOMAIN_MUL_EQ_0»
  INT_NEG_EQ_0 := Session.INT_NEG_EQ_0
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_IMAGE := Session.IN_IMAGE
  IN_INSERT := Session.IN_INSERT
  IN_INTER := Session.IN_INTER
  IN_RING_IDEAL_0 := SessionLibrary.RingTheory.«IN_RING_IDEAL_0»
  IN_SING := Session.IN_SING
  IN_UNION := Session.IN_UNION
  I_THM := Session.I_THM
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LE_1 := Session.LE_1
  MONO_EXISTS := Session.MONO_EXISTS
  NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED := SessionANT.DedekindAbsolute.«NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED»
  NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS := SessionANT.Places.«NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS»
  NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM := SessionANT.DedekindAbsolute.«NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM»
  NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBFIELD_GENERATED := SessionANT.DedekindAbsolute.«NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBFIELD_GENERATED»
  NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE := SessionANT.DedekindAbsolute.«NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE»
  NORM_POS_LE := SessionMultiLib.Vectors.«NORM_POS_LE»
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NUMBER_FIELD_CODIFFERENT_ADJUGATE := SessionANT.Different.«NUMBER_FIELD_CODIFFERENT_ADJUGATE»
  NUMBER_FIELD_DISCRIMINANT_NONZERO := SessionANT.Discriminant.«NUMBER_FIELD_DISCRIMINANT_NONZERO»
  NUMBER_FIELD_IMP_FIELD := SessionANT.Numfield.«NUMBER_FIELD_IMP_FIELD»
  NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT := SessionANT.Places.«NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT»
  NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS := SessionANT.PrimeSplit.«NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS»
  NUMBER_FIELD_PRODUCT_FORMULA_ABSOLUTE_VALUES := SessionANT.ProductFormula.«NUMBER_FIELD_PRODUCT_FORMULA_ABSOLUTE_VALUES»
  NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS := SessionANT.InfinitePlaces.«NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS»
/-- The core theorems number_field_places.ml uses. -/
def core2 : HolANT.NumberFieldPlaces.CoreThms2 where
  NUMBER_FIELD_TRACE_MUL_LINCOMB := SessionANT.Numfield.«NUMBER_FIELD_TRACE_MUL_LINCOMB»
  NUMBER_FIELD_TRACE_SCALAR_MUL := SessionANT.Numfield.«NUMBER_FIELD_TRACE_SCALAR_MUL»
  NUMBER_FIELD_VALUATION_PRIME_IDEAL := SessionANT.NfValuation.«NUMBER_FIELD_VALUATION_PRIME_IDEAL»
  OSTROWSKI_PRIME_SUBFIELD := SessionANT.Places.«OSTROWSKI_PRIME_SUBFIELD»
  PRIMES_INFINITE := SessionLibrary.Prime.«PRIMES_INFINITE»
  PRIME_0 := SessionLibrary.Prime.«PRIME_0»
  PRIME_IMP_RING_IDEAL := SessionLibrary.RingTheory.«PRIME_IMP_RING_IDEAL»
  PRIME_SUBFIELD_CHAR_0 := SessionANT.Numfield.«PRIME_SUBFIELD_CHAR_0»
  PRODUCT_CONST := SessionLibrary.Products.«PRODUCT_CONST»
  PRODUCT_EQ := SessionLibrary.Products.«PRODUCT_EQ»
  PRODUCT_IMAGE := SessionLibrary.Products.«PRODUCT_IMAGE»
  PRODUCT_IMAGE_GEN := SessionLibrary.Products.«PRODUCT_IMAGE_GEN»
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ARCH_POW_INV := Session.REAL_ARCH_POW_INV
  REAL_INV_1 := Session.REAL_INV_1
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LT_01 := Session.REAL_LT_01
  REAL_LT_DIV := Session.REAL_LT_DIV
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_IMP_NZ := Session.REAL_LT_IMP_NZ
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_LT_RDIV_EQ := Session.REAL_LT_RDIV_EQ
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_RINV := Session.REAL_MUL_RINV
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_POW_1 := Session.REAL_POW_1
  REAL_POW_EQ_1 := Session.REAL_POW_EQ_1
  REAL_POW_LE := Session.REAL_POW_LE
  REAL_POW_LE2 := Session.REAL_POW_LE2
  REAL_POW_LE_1 := Session.REAL_POW_LE_1
  REAL_ZPOW_EQ_1_LT := SessionANT.Algmisc.«REAL_ZPOW_EQ_1_LT»
  RING_0 := SessionLibrary.RingTheory.«RING_0»
  RING_1 := SessionLibrary.RingTheory.«RING_1»
  RING_CARRIER_SUBFIELD_GENERATED_SUBSET := SessionLibrary.FieldTheory.«RING_CARRIER_SUBFIELD_GENERATED_SUBSET»
  RING_HOMOMORPHISM_MUL := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_MUL»
  RING_HOMOMORPHISM_POW := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_POW»
  RING_HOMOMORPHISM_RING_OF_INT := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_RING_OF_INT»
  RING_HOMOMORPHISM_RING_OF_NUM := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_RING_OF_NUM»
  RING_IDEAL_IMP_SUBSET := SessionLibrary.RingTheory.«RING_IDEAL_IMP_SUBSET»
  RING_INV := SessionLibrary.RingTheory.«RING_INV»
  RING_INV_IN_SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«RING_INV_IN_SUBFIELD_GENERATED»
  RING_MUL := SessionLibrary.RingTheory.«RING_MUL»
  RING_MUL_LINV := SessionLibrary.RingTheory.«RING_MUL_LINV»
  RING_MUL_RID := SessionLibrary.RingTheory.«RING_MUL_RID»
  RING_MUL_RZERO := SessionLibrary.RingTheory.«RING_MUL_RZERO»
  RING_MUL_SYM := SessionLibrary.RingTheory.«RING_MUL_SYM»
  RING_OF_INT := SessionLibrary.RingTheory.«RING_OF_INT»
  RING_OF_INTEGERS := SessionANT.Numfield.«RING_OF_INTEGERS»
  RING_OF_INTEGERS_FINITE_QUOTIENT := SessionANT.RingOfIntegers.«RING_OF_INTEGERS_FINITE_QUOTIENT»
  RING_OF_INTEGERS_FRACTION_FIELD := SessionANT.NfValuation.«RING_OF_INTEGERS_FRACTION_FIELD»
  RING_OF_INTEGERS_FREE := SessionANT.RingOfIntegers.«RING_OF_INTEGERS_FREE»
  RING_OF_INTEGERS_FREE_BASIS_FIELD := SessionANT.RingOfIntegers.«RING_OF_INTEGERS_FREE_BASIS_FIELD»
  RING_OF_INTEGERS_PRIME_IDEAL_ABOVE := SessionANT.PrimeSplit.«RING_OF_INTEGERS_PRIME_IDEAL_ABOVE»
  RING_OF_INTEGERS_ROOT_OF_UNITY := SessionANT.ComplexEmbeddings.«RING_OF_INTEGERS_ROOT_OF_UNITY»
  RING_OF_INTEGERS_SUBSET := SessionANT.Numfield.«RING_OF_INTEGERS_SUBSET»
  RING_OF_INT_CASES := SessionLibrary.RingTheory.«RING_OF_INT_CASES»
  RING_OF_INT_EQ_0_CHAR_0 := SessionLibrary.RingTheory.«RING_OF_INT_EQ_0_CHAR_0»
  RING_OF_INT_IN_SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«RING_OF_INT_IN_SUBFIELD_GENERATED»
  RING_OF_NUM := SessionLibrary.RingTheory.«RING_OF_NUM»
  RING_OF_NUM_EQ_0 := SessionLibrary.RingTheory.«RING_OF_NUM_EQ_0»
  RING_POW := SessionLibrary.RingTheory.«RING_POW»
  RING_POW_ZERO := SessionLibrary.RingTheory.«RING_POW_ZERO»
  RING_SUB := SessionLibrary.RingTheory.«RING_SUB»
  RING_SUB_RZERO := SessionLibrary.RingTheory.«RING_SUB_RZERO»
  RING_SUM := SessionLibrary.RingTheory.«RING_SUM»
  RING_SUM_DELTA := SessionLibrary.RingTheory.«RING_SUM_DELTA»
  RING_SUM_EQ := SessionLibrary.RingTheory.«RING_SUM_EQ»
  RING_UNIT_IN_CARRIER := SessionLibrary.RingTheory.«RING_UNIT_IN_CARRIER»
  RPOW_DIV := SessionMultiLib.Transcendentals.«RPOW_DIV»
  RPOW_INJ := SessionMultiLib.Transcendentals.«RPOW_INJ»
  RPOW_LE2 := SessionMultiLib.Transcendentals.«RPOW_LE2»
  RPOW_LT2 := SessionMultiLib.Transcendentals.«RPOW_LT2»
  RPOW_LT_1 := SessionMultiLib.Transcendentals.«RPOW_LT_1»
  RPOW_MONO_LE_EQ := SessionMultiLib.Transcendentals.«RPOW_MONO_LE_EQ»
  RPOW_MUL := SessionMultiLib.Transcendentals.«RPOW_MUL»
  RPOW_ONE := SessionMultiLib.Transcendentals.«RPOW_ONE»
  RPOW_POS_LE := SessionMultiLib.Transcendentals.«RPOW_POS_LE»
  RPOW_POW := SessionMultiLib.Transcendentals.«RPOW_POW»
  RPOW_RPOW := SessionMultiLib.Transcendentals.«RPOW_RPOW»
  SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED»
  SUBGROUP_GENERATED_MONO := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED_MONO»
  SUBSET := Session.SUBSET
  SUBSET_REFL := Session.SUBSET_REFL
  SUM_LE := Session.SUM_LE
  SUM_RMUL := Session.SUM_RMUL
  S_UNIT_GROUP_EMPTY := SessionANT.Sunits.«S_UNIT_GROUP_EMPTY»
  S_UNIT_GROUP_FUNDAMENTAL := SessionANT.SunitRank.«S_UNIT_GROUP_FUNDAMENTAL»
  UNIT_GROUP := SessionLibrary.RingGroups.«UNIT_GROUP»
  UNIT_GROUP_POW := SessionLibrary.RingGroups.«UNIT_GROUP_POW»
  VSUM_NORM_LE := SessionMultiLib.Vectors.«VSUM_NORM_LE»
  complex_embeddings := SessionANT.ComplexEmbeddings.«complex_embeddings»
  free_basis := SessionLibrary.RingDet.«free_basis»
  infinite_places := SessionANT.InfinitePlaces.«infinite_places»
  int_neg_th := Session.int_neg_th
  int_of_num_th := Session.int_of_num_th
  number_field := SessionANT.Numfield.«number_field»
  o_DEF := Session.o_DEF
  real_div := Session.real_div
  s_unit_group := SessionANT.Sunits.«s_unit_group»
  subgroup_of := SessionLibrary.GroupTheory.«subgroup_of»

/-- What number_field_places.ml uses from Session. -/
def deps : HolANT.NumberFieldPlaces.NumberFieldPlacesDeps where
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
  PRIME_CONV t := ExceptT.mk (SessionLibrary.Pocklington.PRIME_CONV t)
  PRIME_RULE := SessionLibrary.Pocklington.PRIME_RULE
  RING_RULE t := ExceptT.mk (SessionLibrary.RingTheory.RING_RULE t)
  INTEGRAL_DOMAIN_RULE t := ExceptT.mk (SessionLibrary.RingTheory.INTEGRAL_DOMAIN_RULE t)
  FIELD_TAC := SessionLibrary.RingTheory.FIELD_TAC
  RING_CARRIER_TAC := SessionLibrary.RingTheory.RING_CARRIER_TAC
  RING_TAC := SessionLibrary.RingTheory.RING_TAC
  RING_PULL_DIV_TAC := SessionLibrary.RingTheory.RING_PULL_DIV_TAC
  LET_TAC := Session.LET_TAC
  GROUP_RULE t := ExceptT.mk (SessionLibrary.GroupTheory.GROUP_RULE t)
  basic_ss := Session.basic_ss
  INTEGER_MOD_RING_RED_CONV := SessionLibrary.RingTheory.INTEGER_MOD_RING_RED_CONV
  NUM_SUB_CONV := Session.NUM_SUB_CONV
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  NUM_EQ_CONV := Session.NUM_EQ_CONV
  NUM_DIV_CONV := Session.NUM_DIV_CONV
  EXP_MOD_CONV := Session.EXP_MOD_CONV
  EXPAND_CASES_CONV := Session.EXPAND_CASES_CONV
  DIVIDES_CONV := SessionLibrary.Prime.DIVIDES_CONV
  COPRIME_CONV := SessionLibrary.Prime.COPRIME_CONV
  SELECT_CONV t := pure (Session.SELECT_CONV t)
  core1 := core1
  core2 := core2

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in number_field_places.ml order. -/
initialize BNumberFieldPlaces01 : HolANT.NumberFieldPlaces.NumberFieldPlaces01 ←
  ioB "setupNumberFieldPlaces01" (HolANT.NumberFieldPlaces.setupNumberFieldPlaces01 deps).run
initialize BNumberFieldPlaces02 : HolANT.NumberFieldPlaces.NumberFieldPlaces02 ←
  ioB "setupNumberFieldPlaces02" (HolANT.NumberFieldPlaces.setupNumberFieldPlaces02 deps BNumberFieldPlaces01).run

-- NumberFieldPlaces01
def finite_place : thm := BNumberFieldPlaces01.finite_place
def finite_places : thm := BNumberFieldPlaces01.finite_places
def places : thm := BNumberFieldPlaces01.places
def FINITE_PLACE_0 : thm := BNumberFieldPlaces01.FINITE_PLACE_0
def FINITE_PLACE : thm := BNumberFieldPlaces01.FINITE_PLACE
def FINITE_PLACE_INJ : thm := BNumberFieldPlaces01.FINITE_PLACE_INJ
def IN_PLACES : thm := BNumberFieldPlaces01.IN_PLACES
def IN_FINITE_PLACES : thm := BNumberFieldPlaces01.IN_FINITE_PLACES
def FINITE_PLACE_IN_PLACES : thm := BNumberFieldPlaces01.FINITE_PLACE_IN_PLACES
def FINITE_PLACE_IN_FINITE_PLACES : thm := BNumberFieldPlaces01.FINITE_PLACE_IN_FINITE_PLACES
def INFINITE_PLACES_SUBSET_PLACES : thm := BNumberFieldPlaces01.INFINITE_PLACES_SUBSET_PLACES
def FINITE_PLACES_SUBSET_PLACES : thm := BNumberFieldPlaces01.FINITE_PLACES_SUBSET_PLACES
def INFINITE_FINITE_PLACES : thm := BNumberFieldPlaces01.INFINITE_FINITE_PLACES
def FINITE_PLACES_INFINITE_PLACES_DISJOINT : thm := BNumberFieldPlaces01.FINITE_PLACES_INFINITE_PLACES_DISJOINT
def PLACES_ABSOLUTE_VALUE : thm := BNumberFieldPlaces01.PLACES_ABSOLUTE_VALUE
def FINITE_FINITE_PLACE_PREIMAGE : thm := BNumberFieldPlaces01.FINITE_FINITE_PLACE_PREIMAGE
def s_unit_group_places : thm := BNumberFieldPlaces01.s_unit_group_places
def S_UNIT_GROUP_PLACES : thm := BNumberFieldPlaces01.S_UNIT_GROUP_PLACES
def S_UNIT_GROUP_PLACES_POW : thm := BNumberFieldPlaces01.S_UNIT_GROUP_PLACES_POW
def ABELIAN_S_UNIT_GROUP_PLACES : thm := BNumberFieldPlaces01.ABELIAN_S_UNIT_GROUP_PLACES
def S_UNIT_GROUP_PLACES_MONO : thm := BNumberFieldPlaces01.S_UNIT_GROUP_PLACES_MONO
def S_UNIT_GROUP_EQ : thm := BNumberFieldPlaces01.S_UNIT_GROUP_EQ
def S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP : thm := BNumberFieldPlaces01.S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP
def S_UNIT_GROUP_EQ_S_UNIT_GROUP_PLACES : thm := BNumberFieldPlaces01.S_UNIT_GROUP_EQ_S_UNIT_GROUP_PLACES
def S_UNIT_GROUP_PLACES_INFINITE_PLACES : thm := BNumberFieldPlaces01.S_UNIT_GROUP_PLACES_INFINITE_PLACES
def S_UNIT_GROUP_PLACES_EMPTY : thm := BNumberFieldPlaces01.S_UNIT_GROUP_PLACES_EMPTY
def INFINITE_PLACES_PRODUCT : thm := BNumberFieldPlaces01.INFINITE_PLACES_PRODUCT
def NUMBER_FIELD_PRODUCT_FORMULA_PLACES : thm := BNumberFieldPlaces01.NUMBER_FIELD_PRODUCT_FORMULA_PLACES
def FINITELY_GENERATED_S_UNIT_GROUP_PLACES : thm := BNumberFieldPlaces01.FINITELY_GENERATED_S_UNIT_GROUP_PLACES
def S_UNIT_GROUP_PLACES_FUNDAMENTAL : thm := BNumberFieldPlaces01.S_UNIT_GROUP_PLACES_FUNDAMENTAL
def REAL_RPOW_EQ_RPOW_IMP : thm := BNumberFieldPlaces01.REAL_RPOW_EQ_RPOW_IMP
def REAL_MUL_LT_INV_ABS_ADD1 : thm := BNumberFieldPlaces01.REAL_MUL_LT_INV_ABS_ADD1
def ARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT : thm := BNumberFieldPlaces01.ARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT
def NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD : thm := BNumberFieldPlaces01.NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD
def NUMBER_FIELD_DUAL_BASIS : thm := BNumberFieldPlaces01.NUMBER_FIELD_DUAL_BASIS

-- NumberFieldPlaces02
def NUMBER_FIELD_DUAL_BASIS_EXPANSION : thm := BNumberFieldPlaces02.NUMBER_FIELD_DUAL_BASIS_EXPANSION
def NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND : thm := BNumberFieldPlaces02.NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND
def COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM : thm := BNumberFieldPlaces02.COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM
def INFINITE_PLACES_POS_LE : thm := BNumberFieldPlaces02.INFINITE_PLACES_POS_LE
def INFINITE_PLACES_RING_OF_NUM : thm := BNumberFieldPlaces02.INFINITE_PLACES_RING_OF_NUM
def INFINITE_PLACES_INEQUIVALENT : thm := BNumberFieldPlaces02.INFINITE_PLACES_INEQUIVALENT
def NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT : thm := BNumberFieldPlaces02.NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT
def NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE : thm := BNumberFieldPlaces02.NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE
def FINITE_PLACE_RING_OF_NUM : thm := BNumberFieldPlaces02.FINITE_PLACE_RING_OF_NUM
def FINITE_PLACE_NONTRIVIAL : thm := BNumberFieldPlaces02.FINITE_PLACE_NONTRIVIAL
def FINITE_PLACE_INEQUIVALENT : thm := BNumberFieldPlaces02.FINITE_PLACE_INEQUIVALENT
def PLACES_INEQUIVALENT : thm := BNumberFieldPlaces02.PLACES_INEQUIVALENT
def PLACES_NONTRIVIAL : thm := BNumberFieldPlaces02.PLACES_NONTRIVIAL
def PLACES_NONARCHIMEDEAN : thm := BNumberFieldPlaces02.PLACES_NONARCHIMEDEAN
def NUMBER_FIELD_ABSOLUTE_VALUE_PLACE : thm := BNumberFieldPlaces02.NUMBER_FIELD_ABSOLUTE_VALUE_PLACE
def NUMBER_FIELD_WEAK_APPROXIMATION_PLACES : thm := BNumberFieldPlaces02.NUMBER_FIELD_WEAK_APPROXIMATION_PLACES

/-- `needs "ANT/number_field_places.ml"`: already done by importing this module. -/
def ensureNumberFieldPlaces : IO Unit := pure ()

end SessionANT.NumberFieldPlaces

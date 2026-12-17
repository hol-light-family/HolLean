/- ---------------------------------------------------------------------- -/
/- Session wiring for ANT/frobenius_congruence.ml                       . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionANT/FrobeniusCongruence.lean

  The session half of the frobenius_congruence.ml translation: it supplies HolANT.FrobeniusCongruence's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "ANT/frobenius_congruence.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolANT.FrobeniusCongruence
import SessionLibrary.Wo
import SessionLibrary.Card
import SessionLibrary.Matroids
import SessionLibrary.Binomial
import SessionLibrary.Iter
import SessionLibrary.Prime
import SessionLibrary.Pocklington
import SessionLibrary.RingTheory
import SessionLibrary.Permutations
import SessionLibrary.RingDet
import SessionLibrary.FieldTheory
import SessionLibrary.Frag
import SessionLibrary.GroupTheory
import SessionLibrary.SymmetricGroup
import SessionLibrary.Galois
import SessionLibrary.Products
import SessionLibrary.Floor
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
import SessionLibrary.Isum
import SessionANT.Algmisc
import SessionANT.IdealArith
import SessionANT.Integral
import SessionANT.Dedekind
import SessionANT.DedekindStruct
import SessionANT.IdealNorm
import SessionANT.Zlattice
import SessionANT.Numfield
import SessionANT.RingOfIntegers
import SessionANT.NormIndex
import SessionANT.Classgroup
import SessionANT.PrimeSplit
import SessionANT.DedekindLocal
import SessionANT.DedekindValuation
import SessionANT.Discriminant
import SessionANT.TraceForm
import SessionANT.RelativeSplit
import SessionANT.FiniteFieldTrace
import SessionANT.Ramification
import SessionANT.RelativeDegree
import SessionANT.SplittingTypes
import SessionLibrary.RingGroups
import SessionLibrary.FiniteFields
import SessionANT.Decomposition
import SessionANT.NfValuation
import SessionANT.NfDecomposition
import SessionANT.DecompositionField
import SessionANT.Integrality
import SessionANT.FingenGroup
import SessionMultiLib.MoreTop
import SessionMultiLib.Cauchy
import SessionMultiLib.ComplexRing
import SessionMultiLib.ComplexField
import SessionANT.ComplexEmbeddings
import SessionANT.PowerBasis
import SessionANT.InfinitePlaces
import SessionANT.DedekindZeta
import SessionANT.FrobeniusDensity
import SessionLibrary.Integer
import SessionLibrary.Multiplicative
import SessionLibrary.Primitive
import SessionLibrary.ModmulGroup
import SessionLibrary.Cyclotomic
import SessionANT.DedekindKummer
import SessionANT.CyclotomicPoly
import SessionANT.CyclotomicField
import SessionANT.CyclotomicGalois

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionANT.FrobeniusCongruence

/-- The core theorems frobenius_congruence.ml uses. -/
def core1 : HolANT.FrobeniusCongruence.CoreThms1 where
  ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD := SessionLibrary.FieldTheory.«ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD»
  ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY := SessionLibrary.FieldTheory.«ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY»
  ALGEBRAIC_IMP_FIELD_EXTENSION := SessionLibrary.FieldTheory.«ALGEBRAIC_IMP_FIELD_EXTENSION»
  CONJ_ASSOC := Session.CONJ_ASSOC
  CONTRAPOS_THM := Session.CONTRAPOS_THM
  CYCLOTOMIC_FIELD_GALOIS_GROUP_EXISTS := SessionANT.CyclotomicGalois.«CYCLOTOMIC_FIELD_GALOIS_GROUP_EXISTS»
  DECOMPOSITION_GROUP := SessionANT.Decomposition.«DECOMPOSITION_GROUP»
  DECOMPOSITION_GROUP_FROBENIUS_EXISTS := SessionANT.Decomposition.«DECOMPOSITION_GROUP_FROBENIUS_EXISTS»
  DERIVED_SUBGROUP_EPIMORPHIC_IMAGE := SessionLibrary.GroupTheory.«DERIVED_SUBGROUP_EPIMORPHIC_IMAGE»
  DIVIDES_ZERO := SessionLibrary.Prime.«DIVIDES_ZERO»
  EMPTY_SUBSET := Session.EMPTY_SUBSET
  EXISTS_ALGEBRAIC_CLOSURE := SessionLibrary.FieldTheory.«EXISTS_ALGEBRAIC_CLOSURE»
  EXP_2 := Session.EXP_2
  EXTENSION := Session.EXTENSION
  FIELD_IMP_INTEGRAL_DOMAIN := SessionLibrary.RingTheory.«FIELD_IMP_INTEGRAL_DOMAIN»
  FIELD_IMP_NONTRIVIAL_RING := SessionLibrary.RingTheory.«FIELD_IMP_NONTRIVIAL_RING»
  FIELD_RING_HOMOMORPHISM_MONOMORPHISM := SessionLibrary.RingTheory.«FIELD_RING_HOMOMORPHISM_MONOMORPHISM»
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_SUBSET := Session.FINITE_SUBSET
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FUN_EQ_THM := Session.FUN_EQ_THM
  GALOIS_EXTENSION_ADJOIN_ROOT_OF_UNITY := SessionLibrary.Galois.«GALOIS_EXTENSION_ADJOIN_ROOT_OF_UNITY»
  GALOIS_GROUP := SessionLibrary.Galois.«GALOIS_GROUP»
  GALOIS_GROUP_COMMUTE_ROOT_OF_UNITY := SessionLibrary.Galois.«GALOIS_GROUP_COMMUTE_ROOT_OF_UNITY»
  GALOIS_GROUP_COMPOSE := SessionLibrary.Galois.«GALOIS_GROUP_COMPOSE»
  GALOIS_GROUP_DERIVED_SUBGROUP_ROOT_OF_UNITY := SessionLibrary.Galois.«GALOIS_GROUP_DERIVED_SUBGROUP_ROOT_OF_UNITY»
  GALOIS_GROUP_EQ_OVERFIELD := SessionLibrary.Galois.«GALOIS_GROUP_EQ_OVERFIELD»
  GALOIS_GROUP_EXTEND_HOMOMORPHISM := SessionLibrary.Galois.«GALOIS_GROUP_EXTEND_HOMOMORPHISM»
  GALOIS_GROUP_FIXED_FIELD := SessionLibrary.Galois.«GALOIS_GROUP_FIXED_FIELD»
  GALOIS_GROUP_FIXES := SessionLibrary.Galois.«GALOIS_GROUP_FIXES»
  GALOIS_GROUP_IMAGE_NORMAL_INTERMEDIATE := SessionLibrary.Galois.«GALOIS_GROUP_IMAGE_NORMAL_INTERMEDIATE»
  GALOIS_GROUP_INVERSE := SessionLibrary.Galois.«GALOIS_GROUP_INVERSE»
  GALOIS_GROUP_IN_CARRIER := SessionLibrary.Galois.«GALOIS_GROUP_IN_CARRIER»
  GALOIS_GROUP_PERMUTES := SessionLibrary.Galois.«GALOIS_GROUP_PERMUTES»
  GALOIS_GROUP_RESTRICT := SessionLibrary.Galois.«GALOIS_GROUP_RESTRICT»
  GALOIS_GROUP_RESTRICTION_OVERFIELD := SessionLibrary.Galois.«GALOIS_GROUP_RESTRICTION_OVERFIELD»
  GALOIS_GROUP_RESTRICT_OVERFIELD := SessionLibrary.Galois.«GALOIS_GROUP_RESTRICT_OVERFIELD»
  GALOIS_GROUP_RING_HOMOMORPHISM := SessionLibrary.Galois.«GALOIS_GROUP_RING_HOMOMORPHISM»
  GALOIS_GROUP_RING_OF_INTEGERS := SessionANT.NfDecomposition.«GALOIS_GROUP_RING_OF_INTEGERS»
  GALOIS_IMP_FIELD_EXTENSION := SessionLibrary.Galois.«GALOIS_IMP_FIELD_EXTENSION»
  GALOIS_IMP_NORMAL_EXTENSION := SessionLibrary.Galois.«GALOIS_IMP_NORMAL_EXTENSION»
  GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET := SessionLibrary.GroupTheory.«GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET»
  GROUP_HOMOMORPHISM_MUL := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM_MUL»
  GROUP_HOMOMORPHISM_OF_CONJUGATION := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM_OF_CONJUGATION»
  GROUP_ID := SessionLibrary.GroupTheory.«GROUP_ID»
  GROUP_INV := SessionLibrary.GroupTheory.«GROUP_INV»
  GROUP_MUL := SessionLibrary.GroupTheory.«GROUP_MUL»
  IDEAL_NORM_RESIDUE_IMAGE := SessionANT.NfDecomposition.«IDEAL_NORM_RESIDUE_IMAGE»
  IMAGE_CLAUSES := Session.IMAGE_CLAUSES
  IMAGE_SUBSET := Session.IMAGE_SUBSET
  IMAGE_o := Session.IMAGE_o
  IMP_CONJ := Session.IMP_CONJ
  IMP_CONJ_ALT := Session.IMP_CONJ_ALT
  INFINITE := Session.INFINITE
  INFINITE_DIFF_FINITE := Session.INFINITE_DIFF_FINITE
  INFINITE_SUPERSET := Session.INFINITE_SUPERSET
  INTEGRAL_DOMAIN_RING_OF_INTEGERS := SessionANT.Numfield.«INTEGRAL_DOMAIN_RING_OF_INTEGERS»
  INT_ABS_NUM := Session.INT_ABS_NUM
  INT_OF_NUM_EQ := Session.INT_OF_NUM_EQ
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_GALOIS_GROUP := SessionLibrary.Galois.«IN_GALOIS_GROUP»
  IN_GALOIS_GROUP_INTERMEDIATE := SessionLibrary.Galois.«IN_GALOIS_GROUP_INTERMEDIATE»
  IN_IMAGE := Session.IN_IMAGE
  IN_INSERT := Session.IN_INSERT
  IN_SING := Session.IN_SING
  I_O_ID := Session.I_O_ID
  I_THM := Session.I_THM
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  MONO_EXISTS := Session.MONO_EXISTS
  MULT_EQ_1 := Session.MULT_EQ_1
  MULT_SYM := Session.MULT_SYM
  NUMBER_FIELD_FINITE_EXTENSION := SessionANT.CyclotomicField.«NUMBER_FIELD_FINITE_EXTENSION»
  NUMBER_FIELD_FROBENIUS_ELEMENT := SessionANT.NfDecomposition.«NUMBER_FIELD_FROBENIUS_ELEMENT»
  NUMBER_FIELD_FROBENIUS_INFINITE := SessionANT.FrobeniusDensity.«NUMBER_FIELD_FROBENIUS_INFINITE»
  NUMBER_FIELD_GALOIS_SPLITTING_TYPES := SessionANT.DecompositionField.«NUMBER_FIELD_GALOIS_SPLITTING_TYPES»
  NUMBER_FIELD_HOMOMORPHIC_PREIMAGE := SessionANT.RelativeSplit.«NUMBER_FIELD_HOMOMORPHIC_PREIMAGE»
  NUMBER_FIELD_IMP_FIELD := SessionANT.Numfield.«NUMBER_FIELD_IMP_FIELD»
  NUMBER_FIELD_PRIME_IDEAL_ABOVE := SessionANT.RelativeSplit.«NUMBER_FIELD_PRIME_IDEAL_ABOVE»
/-- The core theorems frobenius_congruence.ml uses. -/
def core2 : HolANT.FrobeniusCongruence.CoreThms2 where
  NUMBER_FIELD_PRIME_SUBFIELD := SessionANT.Numfield.«NUMBER_FIELD_PRIME_SUBFIELD»
  NUMBER_FIELD_RAMIFICATION_INDEX_TOWER := SessionANT.RelativeSplit.«NUMBER_FIELD_RAMIFICATION_INDEX_TOWER»
  NUMBER_FIELD_SUBFIELD_GENERATED := SessionANT.RelativeSplit.«NUMBER_FIELD_SUBFIELD_GENERATED»
  NUMBER_FIELD_TOWER_LAW := SessionANT.RelativeSplit.«NUMBER_FIELD_TOWER_LAW»
  NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP := SessionANT.NfDecomposition.«NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP»
  NUMBER_FIELD_VALUATION_FINITE := SessionANT.NfValuation.«NUMBER_FIELD_VALUATION_FINITE»
  NUMBER_FIELD_VALUATION_PRIME_IDEAL := SessionANT.NfValuation.«NUMBER_FIELD_VALUATION_PRIME_IDEAL»
  NUM_OF_INT_OF_NUM := Session.NUM_OF_INT_OF_NUM
  PERMUTES_INVERSES := SessionLibrary.Permutations.«PERMUTES_INVERSES»
  PRIME_0 := SessionLibrary.Prime.«PRIME_0»
  PRIME_IDEAL_HOMOMORPHIC_PREIMAGE := SessionLibrary.RingTheory.«PRIME_IDEAL_HOMOMORPHIC_PREIMAGE»
  PRIME_IMP_RING_IDEAL := SessionLibrary.RingTheory.«PRIME_IMP_RING_IDEAL»
  PRIME_SUBFIELD_IDEAL_NORM_INTEGER := SessionANT.RingOfIntegers.«PRIME_SUBFIELD_IDEAL_NORM_INTEGER»
  PRIME_SUBFIELD_MONOMORPHIC_IMAGE := SessionLibrary.FieldTheory.«PRIME_SUBFIELD_MONOMORPHIC_IMAGE»
  RING_CHAR_EQ_0 := SessionLibrary.RingTheory.«RING_CHAR_EQ_0»
  RING_CHAR_MONOMORPHIC_IMAGE := SessionLibrary.RingTheory.«RING_CHAR_MONOMORPHIC_IMAGE»
  RING_HOMOMORPHISM_1 := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_1»
  RING_HOMOMORPHISM_COMPOSE := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_COMPOSE»
  RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ := SessionLibrary.FieldTheory.«RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ»
  RING_HOMOMORPHISM_IN_CARRIER := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_IN_CARRIER»
  RING_HOMOMORPHISM_POW := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_POW»
  RING_HOMOMORPHISM_RING_OF_INTEGERS := SessionANT.Numfield.«RING_HOMOMORPHISM_RING_OF_INTEGERS»
  RING_HOMOMORPHISM_RING_OF_NUM := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_RING_OF_NUM»
  RING_HOMOMORPHISM_SUB := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_SUB»
  RING_IDEAL_IMP_SUBSET := SessionLibrary.RingTheory.«RING_IDEAL_IMP_SUBSET»
  RING_ISOMORPHISM := SessionLibrary.RingTheory.«RING_ISOMORPHISM»
  RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE := SessionLibrary.FieldTheory.«RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE»
  RING_MONOMORPHISM_IMP_HOMOMORPHISM := SessionLibrary.RingTheory.«RING_MONOMORPHISM_IMP_HOMOMORPHISM»
  RING_OF_INTEGERS := SessionANT.Numfield.«RING_OF_INTEGERS»
  RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL := SessionANT.RelativeSplit.«RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL»
  RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL := SessionANT.RelativeSplit.«RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL»
  RING_OF_INTEGERS_SUBRING := SessionANT.Numfield.«RING_OF_INTEGERS_SUBRING»
  RING_OF_INTEGERS_SUBSET := SessionANT.Numfield.«RING_OF_INTEGERS_SUBSET»
  RING_OF_INT_IN_RING_OF_INTEGERS := SessionANT.Numfield.«RING_OF_INT_IN_RING_OF_INTEGERS»
  RING_OF_INT_OF_NUM := SessionLibrary.RingTheory.«RING_OF_INT_OF_NUM»
  RING_OF_NUM := SessionLibrary.RingTheory.«RING_OF_NUM»
  RING_ORDER_SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«RING_ORDER_SUBFIELD_GENERATED»
  RING_POW := SessionLibrary.RingTheory.«RING_POW»
  RING_POW_1 := SessionLibrary.RingTheory.«RING_POW_1»
  RING_POW_EQ_GEN := SessionLibrary.RingTheory.«RING_POW_EQ_GEN»
  RING_POW_MUL := SessionLibrary.RingTheory.«RING_POW_MUL»
  RING_POW_ONE := SessionLibrary.RingTheory.«RING_POW_ONE»
  RING_POW_POW := SessionLibrary.RingTheory.«RING_POW_POW»
  RING_POW_RING_ORDER := SessionLibrary.RingTheory.«RING_POW_RING_ORDER»
  RING_POW_SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«RING_POW_SUBFIELD_GENERATED»
  RING_SUB := SessionLibrary.RingTheory.«RING_SUB»
  ROOTS_OF_UNITY_EQ_MOD_IDEAL := SessionLibrary.RingTheory.«ROOTS_OF_UNITY_EQ_MOD_IDEAL»
  ROOTS_OF_UNITY_RING_ORDER := SessionLibrary.RingTheory.«ROOTS_OF_UNITY_RING_ORDER»
  ROOT_OF_UNITY_IN_RING_OF_INTEGERS := SessionANT.Numfield.«ROOT_OF_UNITY_IN_RING_OF_INTEGERS»
  SING_SUBSET := Session.SING_SUBSET
  SPLITTING_TYPES_PRIME_SUBFIELD := SessionANT.SplittingTypes.«SPLITTING_TYPES_PRIME_SUBFIELD»
  SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«SUBFIELD_GENERATED»
  SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED»
  SUBFIELD_GENERATED_IDEMPOT_GEN := SessionLibrary.FieldTheory.«SUBFIELD_GENERATED_IDEMPOT_GEN»
  SUBFIELD_GENERATED_INC_GEN := SessionLibrary.FieldTheory.«SUBFIELD_GENERATED_INC_GEN»
  SUBFIELD_GENERATED_MINIMAL := SessionLibrary.FieldTheory.«SUBFIELD_GENERATED_MINIMAL»
  SUBFIELD_GENERATED_MONO := SessionLibrary.FieldTheory.«SUBFIELD_GENERATED_MONO»
  SUBFIELD_OF_HOMOMORPHIC_EQUALITIES := SessionLibrary.FieldTheory.«SUBFIELD_OF_HOMOMORPHIC_EQUALITIES»
  SUBFIELD_SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«SUBFIELD_SUBFIELD_GENERATED»
  SUBGROUP_DERIVED_SUBGROUP := SessionLibrary.GroupTheory.«SUBGROUP_DERIVED_SUBGROUP»
  SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE»
  SUBGROUP_GENERATED_INC := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED_INC»
  SUBGROUP_GENERATED_MINIMAL := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED_MINIMAL»
  SUBGROUP_OF_IMP_SUBSET := SessionLibrary.GroupTheory.«SUBGROUP_OF_IMP_SUBSET»
  SUBSET := Session.SUBSET
  SUBSET_CARRIER_SUBFIELD_GENERATED := SessionLibrary.FieldTheory.«SUBSET_CARRIER_SUBFIELD_GENERATED»
  SUBSET_TRANS := Session.SUBSET_TRANS
  UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED := SessionANT.SplittingTypes.«UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED»
  algebraic_closure := SessionLibrary.FieldTheory.«algebraic_closure»
  field_extension := SessionLibrary.FieldTheory.«field_extension»
  frobenius_element := SessionANT.Decomposition.«frobenius_element»
  group_conjugation := SessionLibrary.GroupTheory.«group_conjugation»
  group_homomorphism := SessionLibrary.GroupTheory.«group_homomorphism»
  number_field := SessionANT.Numfield.«number_field»
  o_THM := Session.o_THM
  ring_homomorphism := SessionLibrary.RingTheory.«ring_homomorphism»
  subgroup_of := SessionLibrary.GroupTheory.«subgroup_of»
  weakly_unramified := SessionANT.SplittingTypes.«weakly_unramified»

/-- What frobenius_congruence.ml uses from Session. -/
def deps : HolANT.FrobeniusCongruence.FrobeniusCongruenceDeps where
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
  core1 := core1
  core2 := core2

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in frobenius_congruence.ml order. -/
initialize BFrobeniusCongruence01 : HolANT.FrobeniusCongruence.FrobeniusCongruence01 ←
  ioB "setupFrobeniusCongruence01" (HolANT.FrobeniusCongruence.setupFrobeniusCongruence01 deps).run
initialize BFrobeniusCongruence02 : HolANT.FrobeniusCongruence.FrobeniusCongruence02 ←
  ioB "setupFrobeniusCongruence02" (HolANT.FrobeniusCongruence.setupFrobeniusCongruence02 deps BFrobeniusCongruence01).run

-- FrobeniusCongruence01
def NUMBER_FIELD_FROBENIUS_ROOT_OF_UNITY : thm := BFrobeniusCongruence01.NUMBER_FIELD_FROBENIUS_ROOT_OF_UNITY
def NUMBER_FIELD_FROBENIUS_ELEMENT_OVERFIELD : thm := BFrobeniusCongruence01.NUMBER_FIELD_FROBENIUS_ELEMENT_OVERFIELD
def NUMBER_FIELD_FROBENIUS_INFINITE_ROOT_OF_UNITY : thm := BFrobeniusCongruence01.NUMBER_FIELD_FROBENIUS_INFINITE_ROOT_OF_UNITY
def NUMBER_FIELD_FROBENIUS_CONGRUENCE : thm := BFrobeniusCongruence01.NUMBER_FIELD_FROBENIUS_CONGRUENCE
def NUMBER_FIELD_FROBENIUS_CONGRUENCE_OVERFIELD : thm := BFrobeniusCongruence01.NUMBER_FIELD_FROBENIUS_CONGRUENCE_OVERFIELD

-- FrobeniusCongruence02
def NUMBER_FIELD_CYCLOTOMIC_OVERFIELD : thm := BFrobeniusCongruence02.NUMBER_FIELD_CYCLOTOMIC_OVERFIELD
def NUMBER_FIELD_PRIME_SUBFIELD_PRIMES_INFINITE : thm := BFrobeniusCongruence02.NUMBER_FIELD_PRIME_SUBFIELD_PRIMES_INFINITE
def NUMBER_FIELD_FROBENIUS_CONGRUENCE_DERIVED_COSET : thm := BFrobeniusCongruence02.NUMBER_FIELD_FROBENIUS_CONGRUENCE_DERIVED_COSET
def NUMBER_FIELD_FROBENIUS_CONGRUENCE_Q : thm := BFrobeniusCongruence02.NUMBER_FIELD_FROBENIUS_CONGRUENCE_Q

/-- `needs "ANT/frobenius_congruence.ml"`: already done by importing this module. -/
def ensureFrobeniusCongruence : IO Unit := pure ()

end SessionANT.FrobeniusCongruence

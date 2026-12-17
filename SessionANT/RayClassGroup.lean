/- ---------------------------------------------------------------------- -/
/- Session wiring for ANT/ray_class_group.ml                            . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionANT/RayClassGroup.lean

  The session half of the ray_class_group.ml translation: it supplies HolANT.RayClassGroup's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "ANT/ray_class_group.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolANT.RayClassGroup
import SessionLibrary.Binomial
import SessionLibrary.Iter
import SessionLibrary.Prime
import SessionLibrary.Pocklington
import SessionLibrary.Wo
import SessionLibrary.Card
import SessionLibrary.RingTheory
import SessionLibrary.Matroids
import SessionLibrary.Permutations
import SessionLibrary.RingDet
import SessionLibrary.FieldTheory
import SessionLibrary.Frag
import SessionLibrary.GroupTheory
import SessionLibrary.RingGroups
import SessionANT.IdealArith
import SessionLibrary.Products
import SessionANT.Algmisc
import SessionANT.Integral
import SessionANT.Dedekind
import SessionANT.DedekindStruct
import SessionANT.DedekindLocal
import SessionANT.DedekindValuation
import SessionLibrary.Isum
import SessionANT.IdealNorm
import SessionANT.Zlattice
import SessionLibrary.Floor
import SessionANT.Numfield
import SessionANT.RingOfIntegers
import SessionANT.NormIndex
import SessionANT.Classgroup
import SessionANT.ClassgroupGroup
import SessionANT.FractionalIdeals
import SessionANT.NfValuation
import SessionANT.Discriminant
import SessionANT.PowerBasis
import SessionANT.PrimeSplit
import SessionANT.TraceForm
import SessionANT.RelativeSplit
import SessionANT.Integrality
import SessionANT.FingenGroup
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
import SessionANT.InfinitePlaces

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionANT.RayClassGroup

/-- The core theorems ray_class_group.ml uses. -/
def core1 : HolANT.RayClassGroup.CoreThms1 where
  ABELIAN_FRACTIONAL_IDEAL_GROUP := SessionANT.FractionalIdeals.«ABELIAN_FRACTIONAL_IDEAL_GROUP»
  ABELIAN_GROUP_NORMAL_SUBGROUP := SessionLibrary.GroupTheory.«ABELIAN_GROUP_NORMAL_SUBGROUP»
  ABELIAN_QUOTIENT_GROUP := SessionLibrary.GroupTheory.«ABELIAN_QUOTIENT_GROUP»
  ABELIAN_SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«ABELIAN_SUBGROUP_GENERATED»
  CARRIER_SUBGROUP_GENERATED_SUBGROUP := SessionLibrary.GroupTheory.«CARRIER_SUBGROUP_GENERATED_SUBGROUP»
  CLASS_GROUP := SessionANT.ClassgroupGroup.«CLASS_GROUP»
  DEDEKIND_RING_OF_INTEGERS := SessionANT.RingOfIntegers.«DEDEKIND_RING_OF_INTEGERS»
  EXTENSION := Session.EXTENSION
  FIELD_IMP_INTEGRAL_DOMAIN := SessionLibrary.RingTheory.«FIELD_IMP_INTEGRAL_DOMAIN»
  FIELD_INV_EQ_0 := SessionLibrary.RingTheory.«FIELD_INV_EQ_0»
  FIELD_NONTRIVIAL := SessionLibrary.RingTheory.«FIELD_NONTRIVIAL»
  FIELD_UNIT := SessionLibrary.RingTheory.«FIELD_UNIT»
  FIELD_UNIT_GROUP := SessionLibrary.RingGroups.«FIELD_UNIT_GROUP»
  FINITE_CLASS_GROUP := SessionANT.ClassgroupGroup.«FINITE_CLASS_GROUP»
  FINITE_COMPLEX_EMBEDDINGS := SessionANT.ComplexEmbeddings.«FINITE_COMPLEX_EMBEDDINGS»
  FINITE_CROSS := Session.FINITE_CROSS
  FINITE_GROUP_KERNEL_IMAGE := SessionLibrary.GroupTheory.«FINITE_GROUP_KERNEL_IMAGE»
  FINITE_IMAGE_FACTOR := SessionANT.Algmisc.«FINITE_IMAGE_FACTOR»
  FINITE_POWERSET := Session.FINITE_POWERSET
  FINITE_SUBSET := Session.FINITE_SUBSET
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FRACTIONAL_IDEAL_CLASS_GROUP_EXACT := SessionANT.FractionalIdeals.«FRACTIONAL_IDEAL_CLASS_GROUP_EXACT»
  FRACTIONAL_IDEAL_GROUP := SessionANT.FractionalIdeals.«FRACTIONAL_IDEAL_GROUP»
  FRACTIONAL_IDEAL_PRINCIPAL := SessionANT.FractionalIdeals.«FRACTIONAL_IDEAL_PRINCIPAL»
  FRACTIONAL_IDEAL_VALUATION_CARRIER := SessionANT.FractionalIdeals.«FRACTIONAL_IDEAL_VALUATION_CARRIER»
  FRACTIONAL_IDEAL_VALUATION_IMAGE := SessionANT.FractionalIdeals.«FRACTIONAL_IDEAL_VALUATION_IMAGE»
  FRACTIONAL_IDEAL_VALUATION_INV := SessionANT.FractionalIdeals.«FRACTIONAL_IDEAL_VALUATION_INV»
  FRACTIONAL_IDEAL_VALUATION_MUL := SessionANT.FractionalIdeals.«FRACTIONAL_IDEAL_VALUATION_MUL»
  FRACTIONAL_IDEAL_VALUATION_PRINCIPAL := SessionANT.FractionalIdeals.«FRACTIONAL_IDEAL_VALUATION_PRINCIPAL»
  GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET := SessionLibrary.GroupTheory.«GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET»
  GROUP_HOMOMORPHISM := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM»
  GROUP_HOMOMORPHISM_DIV := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM_DIV»
  GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED»
  GROUP_HOMOMORPHISM_PRINCIPAL_FRACTIONAL_IDEAL := SessionANT.FractionalIdeals.«GROUP_HOMOMORPHISM_PRINCIPAL_FRACTIONAL_IDEAL»
  GROUP_ID := SessionLibrary.GroupTheory.«GROUP_ID»
  GROUP_INV := SessionLibrary.GroupTheory.«GROUP_INV»
  GROUP_MONOMORPHISM := SessionLibrary.GroupTheory.«GROUP_MONOMORPHISM»
  GROUP_MONOMORPHISM_EPIMORPHISM := SessionLibrary.GroupTheory.«GROUP_MONOMORPHISM_EPIMORPHISM»
  GROUP_MUL := SessionLibrary.GroupTheory.«GROUP_MUL»
  GROUP_SETINV_SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«GROUP_SETINV_SUBGROUP_GENERATED»
  GROUP_SETMUL_SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«GROUP_SETMUL_SUBGROUP_GENERATED»
  IDEAL_CLASS_EQ := SessionANT.Classgroup.«IDEAL_CLASS_EQ»
  IDEAL_VALUATION_EQ_0 := SessionANT.Dedekind.«IDEAL_VALUATION_EQ_0»
  INTEGRAL_DOMAIN_MUL_EQ_0 := SessionLibrary.RingTheory.«INTEGRAL_DOMAIN_MUL_EQ_0»
  INTEGRAL_DOMAIN_RING_OF_INTEGERS := SessionANT.Numfield.«INTEGRAL_DOMAIN_RING_OF_INTEGERS»
  INT_ADD_LID := Session.INT_ADD_LID
  INT_NEG_0 := Session.INT_NEG_0
  INT_OF_NUM_EQ := Session.INT_OF_NUM_EQ
  IN_CROSS := Session.IN_CROSS
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_IMAGE := Session.IN_IMAGE
  IN_INTER := Session.IN_INTER
  IN_RING_IDEAL_0 := SessionLibrary.RingTheory.«IN_RING_IDEAL_0»
  IN_RING_IDEAL_ADD := SessionLibrary.RingTheory.«IN_RING_IDEAL_ADD»
  IN_RING_IDEAL_LMUL := SessionLibrary.RingTheory.«IN_RING_IDEAL_LMUL»
  IN_RING_IDEAL_NEG := SessionLibrary.RingTheory.«IN_RING_IDEAL_NEG»
  IN_RING_IDEAL_RMUL := SessionLibrary.RingTheory.«IN_RING_IDEAL_RMUL»
  IN_RING_IDEAL_SUB := SessionLibrary.RingTheory.«IN_RING_IDEAL_SUB»
  IN_SING := Session.IN_SING
  IN_SUBGROUP_DIV := SessionLibrary.GroupTheory.«IN_SUBGROUP_DIV»
  I_THM := Session.I_THM
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NUMBER_FIELD_IDEAL_CLASS_COPRIME := SessionANT.Classgroup.«NUMBER_FIELD_IDEAL_CLASS_COPRIME»
  NUMBER_FIELD_IMP_FIELD := SessionANT.Numfield.«NUMBER_FIELD_IMP_FIELD»
  NUMBER_FIELD_VALUATION_APPROXIMATION := SessionANT.NfValuation.«NUMBER_FIELD_VALUATION_APPROXIMATION»
  NUMBER_FIELD_VALUATION_FINITE := SessionANT.NfValuation.«NUMBER_FIELD_VALUATION_FINITE»
  NUMBER_FIELD_VALUATION_INTEGRAL := SessionANT.NfValuation.«NUMBER_FIELD_VALUATION_INTEGRAL»
  NUMBER_FIELD_VALUATION_MUL := SessionANT.NfValuation.«NUMBER_FIELD_VALUATION_MUL»
  NUMBER_FIELD_VALUATION_PRIME_IDEAL := SessionANT.NfValuation.«NUMBER_FIELD_VALUATION_PRIME_IDEAL»
  PAIR_EQ := Session.PAIR_EQ
  PRIME_IMP_PROPER_IDEAL := SessionLibrary.RingTheory.«PRIME_IMP_PROPER_IDEAL»
  PRIME_IMP_RING_IDEAL := SessionLibrary.RingTheory.«PRIME_IMP_RING_IDEAL»
  PROPER_IDEAL := SessionLibrary.RingTheory.«PROPER_IDEAL»
  QUOTIENT_GROUP := SessionLibrary.GroupTheory.«QUOTIENT_GROUP»
  QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM := SessionLibrary.GroupTheory.«QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM»
  QUOTIENT_RING_CARRIER := SessionLibrary.RingTheory.«QUOTIENT_RING_CARRIER»
  REAL_EMBEDDINGS_MONOMORPHISM := SessionANT.InfinitePlaces.«REAL_EMBEDDINGS_MONOMORPHISM»
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_LT_SQUARE := Session.REAL_LT_SQUARE
  REAL_RING_CLAUSES := SessionLibrary.RingTheory.«REAL_RING_CLAUSES»
  RIGHT_COSET_EQ := SessionLibrary.GroupTheory.«RIGHT_COSET_EQ»
  RIGHT_COSET_EQ_SUBGROUP := SessionLibrary.GroupTheory.«RIGHT_COSET_EQ_SUBGROUP»
  RIGHT_COSET_ID := SessionLibrary.GroupTheory.«RIGHT_COSET_ID»
  RIGHT_COSET_SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«RIGHT_COSET_SUBGROUP_GENERATED»
  RING_0 := SessionLibrary.RingTheory.«RING_0»
  RING_1 := SessionLibrary.RingTheory.«RING_1»
  RING_ADD := SessionLibrary.RingTheory.«RING_ADD»
  RING_COSET_EQ := SessionLibrary.RingTheory.«RING_COSET_EQ»
  RING_HOMOMORPHISM_0 := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_0»
  RING_HOMOMORPHISM_1 := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_1»
  RING_HOMOMORPHISM_MUL := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_MUL»
  RING_IDEAL_CARRIER := SessionLibrary.RingTheory.«RING_IDEAL_CARRIER»
  RING_IDEAL_COPRIME_INVERTIBLE := SessionLibrary.RingTheory.«RING_IDEAL_COPRIME_INVERTIBLE»
  RING_IDEAL_EQ_CARRIER := SessionLibrary.RingTheory.«RING_IDEAL_EQ_CARRIER»
  RING_IDEAL_IMP_FRACTIONAL_IDEAL := SessionANT.FractionalIdeals.«RING_IDEAL_IMP_FRACTIONAL_IDEAL»
  RING_IDEAL_IMP_SUBSET := SessionLibrary.RingTheory.«RING_IDEAL_IMP_SUBSET»
  RING_INV := SessionLibrary.RingTheory.«RING_INV»
  RING_INV_1 := SessionLibrary.RingTheory.«RING_INV_1»
  RING_INV_INV := SessionLibrary.RingTheory.«RING_INV_INV»
  RING_INV_MUL := SessionLibrary.RingTheory.«RING_INV_MUL»
  RING_MONOMORPHISM_IMP_HOMOMORPHISM := SessionLibrary.RingTheory.«RING_MONOMORPHISM_IMP_HOMOMORPHISM»
  RING_MUL := SessionLibrary.RingTheory.«RING_MUL»
  RING_MUL_LZERO := SessionLibrary.RingTheory.«RING_MUL_LZERO»
  RING_MUL_RID := SessionLibrary.RingTheory.«RING_MUL_RID»
  RING_MUL_RINV := SessionLibrary.RingTheory.«RING_MUL_RINV»
  RING_MUL_SYM := SessionLibrary.RingTheory.«RING_MUL_SYM»
  RING_NEG_NEG := SessionLibrary.RingTheory.«RING_NEG_NEG»
  RING_OF_INTEGERS := SessionANT.Numfield.«RING_OF_INTEGERS»
  RING_OF_INTEGERS_FINITE_QUOTIENT := SessionANT.RingOfIntegers.«RING_OF_INTEGERS_FINITE_QUOTIENT»
  RING_OF_INTEGERS_FRACTION_FIELD := SessionANT.NfValuation.«RING_OF_INTEGERS_FRACTION_FIELD»
  RING_OF_INTEGERS_SUBSET := SessionANT.Numfield.«RING_OF_INTEGERS_SUBSET»
  RING_SUB := SessionLibrary.RingTheory.«RING_SUB»
  RING_SUB_LZERO := SessionLibrary.RingTheory.«RING_SUB_LZERO»
  RING_SUB_REFL := SessionLibrary.RingTheory.«RING_SUB_REFL»
  SUBGROUP_GENERATED_INDUCT := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED_INDUCT»
  SUBGROUP_GENERATED_MINIMAL := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED_MINIMAL»
  SUBGROUP_GENERATED_MONO := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED_MONO»
  SUBGROUP_GENERATED_SUBSET_CARRIER := SessionLibrary.GroupTheory.«SUBGROUP_GENERATED_SUBSET_CARRIER»
  SUBGROUP_GROUP_KERNEL := SessionLibrary.GroupTheory.«SUBGROUP_GROUP_KERNEL»
  SUBGROUP_OF_IMP_SUBSET := SessionLibrary.GroupTheory.«SUBGROUP_OF_IMP_SUBSET»
  SUBGROUP_OF_SUBGROUP_GENERATED_EQ := SessionLibrary.GroupTheory.«SUBGROUP_OF_SUBGROUP_GENERATED_EQ»
  SUBGROUP_SUBGROUP_GENERATED := SessionLibrary.GroupTheory.«SUBGROUP_SUBGROUP_GENERATED»
  SUBSET := Session.SUBSET
  SUBSET_ANTISYM := Session.SUBSET_ANTISYM
  UNIT_GROUP := SessionLibrary.RingGroups.«UNIT_GROUP»
  field_of_fractions := SessionLibrary.RingTheory.«field_of_fractions»
  group_div := SessionLibrary.GroupTheory.«group_div»
  group_epimorphism := SessionLibrary.GroupTheory.«group_epimorphism»
  group_exactness := SessionLibrary.GroupTheory.«group_exactness»
  group_homomorphism := SessionLibrary.GroupTheory.«group_homomorphism»
  group_image := SessionLibrary.GroupTheory.«group_image»
  group_kernel := SessionLibrary.GroupTheory.«group_kernel»
  ideal_class := SessionANT.DedekindStruct.«ideal_class»
  ideal_classes := SessionANT.Classgroup.«ideal_classes»
  isomorphic_group := SessionLibrary.GroupTheory.«isomorphic_group»
  prime_ideal := SessionLibrary.RingTheory.«prime_ideal»
  real_embeddings := SessionANT.InfinitePlaces.«real_embeddings»
  ring_div := SessionLibrary.RingTheory.«ring_div»
  ring_monomorphism := SessionLibrary.RingTheory.«ring_monomorphism»
  ring_setadd := SessionLibrary.RingTheory.«ring_setadd»
  subgroup_of := SessionLibrary.GroupTheory.«subgroup_of»

/-- What ray_class_group.ml uses from Session. -/
def deps : HolANT.RayClassGroup.RayClassGroupDeps where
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
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in ray_class_group.ml order. -/
initialize BRayClassGroup01 : HolANT.RayClassGroup.RayClassGroup01 ←
  ioB "setupRayClassGroup01" (HolANT.RayClassGroup.setupRayClassGroup01 deps).run
initialize BRayClassGroup02 : HolANT.RayClassGroup.RayClassGroup02 ←
  ioB "setupRayClassGroup02" (HolANT.RayClassGroup.setupRayClassGroup02 deps BRayClassGroup01).run

-- RayClassGroup01
def REAL_SAME_SIGN_MUL_POS : thm := BRayClassGroup01.REAL_SAME_SIGN_MUL_POS
def NUMBER_FIELD_FINITE_PRIMES_CONTAINING : thm := BRayClassGroup01.NUMBER_FIELD_FINITE_PRIMES_CONTAINING
def NUMBER_FIELD_COPRIME_INVERTIBLE : thm := BRayClassGroup01.NUMBER_FIELD_COPRIME_INVERTIBLE
def NUMBER_FIELD_COPRIME_FRACTION : thm := BRayClassGroup01.NUMBER_FIELD_COPRIME_FRACTION
def REAL_EMBEDDING_RE_MUL : thm := BRayClassGroup01.REAL_EMBEDDING_RE_MUL
def PRINCIPAL_FRACTIONAL_IDEAL_DIV : thm := BRayClassGroup01.PRINCIPAL_FRACTIONAL_IDEAL_DIV
def coprime_fractional_ideals : thm := BRayClassGroup01.coprime_fractional_ideals
def ray_principal_ideals : thm := BRayClassGroup01.ray_principal_ideals
def ray_class_group : thm := BRayClassGroup01.ray_class_group
def COPRIME_FRACTIONAL_IDEALS_MONO : thm := BRayClassGroup01.COPRIME_FRACTIONAL_IDEALS_MONO
def RAY_PRINCIPAL_IDEALS_MONO : thm := BRayClassGroup01.RAY_PRINCIPAL_IDEALS_MONO
def COPRIME_FRACTIONAL_IDEALS_SUBGROUP : thm := BRayClassGroup01.COPRIME_FRACTIONAL_IDEALS_SUBGROUP
def COPRIME_FRACTIONAL_IDEALS_INTEGRAL : thm := BRayClassGroup01.COPRIME_FRACTIONAL_IDEALS_INTEGRAL
def RAY_GENERATOR_NOT_IN_PRIME : thm := BRayClassGroup01.RAY_GENERATOR_NOT_IN_PRIME
def RAY_GENERATOR_VALUATION : thm := BRayClassGroup01.RAY_GENERATOR_VALUATION
def RAY_GENERATOR_1 : thm := BRayClassGroup01.RAY_GENERATOR_1
def RAY_GENERATOR_MUL : thm := BRayClassGroup01.RAY_GENERATOR_MUL
def RAY_GENERATOR_SQUARE : thm := BRayClassGroup01.RAY_GENERATOR_SQUARE
def RAY_PRINCIPAL_IDEALS_GENERATOR : thm := BRayClassGroup01.RAY_PRINCIPAL_IDEALS_GENERATOR
def RAY_PRINCIPAL_IDEALS_GENERATOR_DIV : thm := BRayClassGroup01.RAY_PRINCIPAL_IDEALS_GENERATOR_DIV
def RAY_PRINCIPAL_IDEALS_SUBSET : thm := BRayClassGroup01.RAY_PRINCIPAL_IDEALS_SUBSET
def RAY_PRINCIPAL_IDEALS_SUBGROUP : thm := BRayClassGroup01.RAY_PRINCIPAL_IDEALS_SUBGROUP
def IN_RAY_PRINCIPAL_IDEALS : thm := BRayClassGroup01.IN_RAY_PRINCIPAL_IDEALS

-- RayClassGroup02
def RAY_CLASS_GROUP : thm := BRayClassGroup02.RAY_CLASS_GROUP
def ABELIAN_RAY_CLASS_GROUP : thm := BRayClassGroup02.ABELIAN_RAY_CLASS_GROUP
def RAY_CLASS_PRINCIPAL_COSET_EQ : thm := BRayClassGroup02.RAY_CLASS_PRINCIPAL_COSET_EQ
def RAY_CLASS_GROUP_EPIMORPHISM : thm := BRayClassGroup02.RAY_CLASS_GROUP_EPIMORPHISM
def RAY_CLASS_GROUP_TRIVIAL_MODULUS : thm := BRayClassGroup02.RAY_CLASS_GROUP_TRIVIAL_MODULUS
def RAY_CLASS_RESIDUE_SIGN : thm := BRayClassGroup02.RAY_CLASS_RESIDUE_SIGN
def RAY_CLASS_INTEGRAL_REPRESENTATIVE : thm := BRayClassGroup02.RAY_CLASS_INTEGRAL_REPRESENTATIVE
def FINITE_RAY_CLASS_GROUP : thm := BRayClassGroup02.FINITE_RAY_CLASS_GROUP

/-- `needs "ANT/ray_class_group.ml"`: already done by importing this module. -/
def ensureRayClassGroup : IO Unit := pure ()

end SessionANT.RayClassGroup

/- ========================================================================= -/
/- ANT: The places of a number field k, the finite places (the norma       -/
/- ========================================================================= -/
/- File: HolANT/NumberFieldPlaces.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `ANT/number_field_places.ml` (078839e), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/ant/ml2lean.py (disclosed; the user agreed to a converter for ANT/,
  2026-11-11) and checked against the .ml (quotations and tokens) and by
  tools/antnumberfieldplacesdiff; the rest is by hand.  Its `needs` closure is
  Library/binomial.ml, Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/wo.ml, Library/card.ml, Library/ringtheory.ml, Library/frag.ml, Library/grouptheory.ml, Library/products.ml, ANT/algmisc.ml, Library/matroids.ml, Library/permutations.ml, Library/ring_det.ml, Library/fieldtheory.ml, ANT/integral.ml, ANT/ideal_arith.ml, ANT/dedekind.ml, ANT/dedekind_struct.ml, ANT/ideal_norm.ml, Library/isum.ml, ANT/zlattice.ml, Library/floor.ml, ANT/numfield.ml, ANT/ring_of_integers.ml, ANT/dedekind_local.ml, ANT/dedekind_valuation.ml, ANT/norm_index.ml, ANT/classgroup.ml, ANT/nf_valuation.ml, ANT/classgroup_group.ml, Library/ring_groups.ml, ANT/fingen_group.ml, ANT/prime_split.ml, ANT/discriminant.ml, ANT/trace_form.ml, ANT/relative_split.ml, ANT/integrality.ml, Multivariate/misc.ml, Multivariate/metric.ml, Multivariate/homology.ml, Multivariate/vectors.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Multivariate/moretop.ml, Multivariate/cauchy.ml, Multivariate/complex_ring.ml, Multivariate/complex_field.ml, ANT/complex_embeddings.ml, ANT/fractional_ideals.ml, ANT/dedekind_criteria.ml, ANT/s_integers.ml, ANT/sunits.ml, ANT/power_basis.ml, ANT/infinite_places.ml, ANT/linear_forms.ml, ANT/finite_field_trace.ml, ANT/ramification.ml, ANT/quadratic.ml, ANT/minkowski_theory.ml, ANT/unit_theorem.ml, ANT/valuation_ring.ml, ANT/dedekind_absolute.ml, ANT/product_formula.ml, ANT/regulator.ml, ANT/sunit_rank.ml, ANT/different.ml, ANT/absolute_values.ml, ANT/places.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionANT.NumberFieldPlaces fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left; where a proof applies rules that print or use
  counters (MESON, ARITH_RULE, ...) they are bound first, in OCaml's order.
-/

import HolANT.Prelude
import HolLibrary.Binomial
import HolLibrary.Iter
import HolLibrary.Prime
import HolLibrary.Pocklington
import HolLibrary.Wo
import HolLibrary.Card
import HolLibrary.RingTheory
import HolLibrary.Frag
import HolLibrary.GroupTheory
import HolLibrary.Products
import HolANT.Algmisc
import HolLibrary.Matroids
import HolLibrary.Permutations
import HolLibrary.RingDet
import HolLibrary.FieldTheory
import HolANT.Integral
import HolANT.IdealArith
import HolANT.Dedekind
import HolANT.DedekindStruct
import HolANT.IdealNorm
import HolLibrary.Isum
import HolANT.Zlattice
import HolLibrary.Floor
import HolANT.Numfield
import HolANT.RingOfIntegers
import HolANT.DedekindLocal
import HolANT.DedekindValuation
import HolANT.NormIndex
import HolANT.Classgroup
import HolANT.NfValuation
import HolANT.ClassgroupGroup
import HolLibrary.RingGroups
import HolANT.FingenGroup
import HolANT.PrimeSplit
import HolANT.Discriminant
import HolANT.TraceForm
import HolANT.RelativeSplit
import HolANT.Integrality
import HolMultiLib.Misc
import HolMultiLib.Metric
import HolMultiLib.Homology
import HolMultiLib.Vectors
import HolMultiLib.Determinants
import HolMultiLib.Topology
import HolMultiLib.Convex
import HolMultiLib.Paths
import HolMultiLib.Polytope
import HolMultiLib.Degree
import HolMultiLib.Derivatives
import HolMultiLib.Integration
import HolMultiLib.Measure
import HolMultiLib.ComplexAlgebra
import HolMultiLib.Complexes
import HolMultiLib.Canal
import HolMultiLib.Transcendentals
import HolMultiLib.RealAnalysis
import HolMultiLib.MoreTop
import HolMultiLib.Cauchy
import HolMultiLib.ComplexRing
import HolMultiLib.ComplexField
import HolANT.ComplexEmbeddings
import HolANT.FractionalIdeals
import HolANT.DedekindCriteria
import HolANT.SIntegers
import HolANT.Sunits
import HolANT.PowerBasis
import HolANT.InfinitePlaces
import HolANT.LinearForms
import HolANT.FiniteFieldTrace
import HolANT.Ramification
import HolANT.Quadratic
import HolANT.MinkowskiTheory
import HolANT.UnitTheorem
import HolANT.ValuationRing
import HolANT.DedekindAbsolute
import HolANT.ProductFormula
import HolANT.Regulator
import HolANT.SunitRank
import HolANT.Different
import HolANT.AbsoluteValues
import HolANT.Places

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolANT.Prelude
open HolANT.Algmisc
open HolANT.Integral
open HolANT.IdealArith
open HolANT.Dedekind
open HolANT.DedekindStruct
open HolANT.IdealNorm
open HolANT.Zlattice
open HolANT.Numfield
open HolANT.RingOfIntegers
open HolANT.DedekindLocal
open HolANT.DedekindValuation
open HolANT.NormIndex
open HolANT.Classgroup
open HolANT.NfValuation
open HolANT.ClassgroupGroup
open HolANT.FingenGroup
open HolANT.PrimeSplit
open HolANT.Discriminant
open HolANT.TraceForm
open HolANT.RelativeSplit
open HolANT.Integrality
open HolANT.ComplexEmbeddings
open HolANT.FractionalIdeals
open HolANT.DedekindCriteria
open HolANT.SIntegers
open HolANT.Sunits
open HolANT.PowerBasis
open HolANT.InfinitePlaces
open HolANT.LinearForms
open HolANT.FiniteFieldTrace
open HolANT.Ramification
open HolANT.Quadratic
open HolANT.MinkowskiTheory
open HolANT.UnitTheorem
open HolANT.ValuationRing
open HolANT.DedekindAbsolute
open HolANT.ProductFormula
open HolANT.Regulator
open HolANT.SunitRank
open HolANT.Different
open HolANT.AbsoluteValues
open HolANT.Places

namespace HolANT.NumberFieldPlaces

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ABELIAN_SUBGROUP_GENERATED ABELIAN_UNIT_GROUP ABSOLUTE_VALUE_0
   ABSOLUTE_VALUE_1 ABSOLUTE_VALUE_DIV ABSOLUTE_VALUE_EQUIVALENT_SYM
   ABSOLUTE_VALUE_INV ABSOLUTE_VALUE_MUL ABSOLUTE_VALUE_NEG ABSOLUTE_VALUE_POS
   ABSOLUTE_VALUE_POW ABSOLUTE_VALUE_RING_OF_NUM_LE ABSOLUTE_VALUE_RING_SUM
   ABSOLUTE_VALUE_SUBFIELD_GENERATED ABSOLUTE_VALUE_SUB_LE
   ABSOLUTE_VALUE_WEAK_APPROXIMATION ALGEBRA_TRACE_NORM_IN_CARRIER CARD_EQ_0
   CARD_IMAGE_INJ CARD_UNION CARRIER_SUBGROUP_GENERATED_SUBGROUP
   COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE
   COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE_ARCHIMEDEAN COMPLEX_EMBEDDINGS_NORM_FUN_EQ
   COMPLEX_NORM_CX COMPLEX_NORM_DIV COMPLEX_NORM_MUL COMPLEX_NORM_POW
   COMPLEX_RING_CLAUSES COMPLEX_RING_DIV COMPLEX_RING_OF_INT COMPLEX_RING_OF_NUM
   COMPLEX_RING_POW CONJ_ASSOC DEDEKIND_VALUATION_ABSOLUTE_VALUE_UNIQUE
   DEDEKIND_VALUATION_NORMALIZED_ABSOLUTE_VALUE DIVIDES_ZERO EMPTY_SUBSET EQ_IMP
   EQ_TRANS EXISTS_UNIQUE_THM EXTENSION EXTENSIONAL FIELD_HOMOMORPHISM_DIV
   FIELD_IMP_INTEGRAL_DOMAIN FIELD_INV_EQ_0 FIELD_NONTRIVIAL
   FIELD_SUBFIELD_GENERATED FIELD_UNIT FINITELY_GENERATED_ABELIAN_SUBGROUP
   FINITELY_GENERATED_S_UNIT_GROUP FINITE_COMPLEX_EMBEDDINGS FINITE_IMAGE
   FINITE_IMAGE_INJ_GENERAL FINITE_INFINITE_PLACES FINITE_INSERT
   FINITE_NUMSEG_LT FINITE_RESTRICT FINITE_SUBSET FINITE_UNION FORALL_INT_CASES
   FORALL_IN_IMAGE FORALL_IN_INSERT FREE_BASIS_IN_CARRIER FUN_EQ_THM
   FUN_IN_IMAGE GROUPS_EQ GROUP_ID GROUP_INV GROUP_MUL
   GROUP_POW_SUBGROUP_GENERATED IMAGE_EQ_EMPTY INFINITE INFINITE_IMAGE
   INFINITE_PLACES_NONEMPTY INTEGRAL_DOMAIN_MUL_EQ_0 INT_NEG_EQ_0 IN_ELIM_THM
   IN_IMAGE IN_INSERT IN_INTER IN_RING_IDEAL_0 IN_SING IN_UNION I_THM
   LEFT_IMP_EXISTS_THM LE_1 MONO_EXISTS NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED
   NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS
   NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM
   NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBFIELD_GENERATED
   NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE NORM_POS_LE NOT_EXISTS_THM NOT_FORALL_THM
   NOT_IN_EMPTY NUMBER_FIELD_CODIFFERENT_ADJUGATE
   NUMBER_FIELD_DISCRIMINANT_NONZERO NUMBER_FIELD_IMP_FIELD
   NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT
   NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS
   NUMBER_FIELD_PRODUCT_FORMULA_ABSOLUTE_VALUES
   NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (NUMBER_FIELD_TRACE_MUL_LINCOMB NUMBER_FIELD_TRACE_SCALAR_MUL
   NUMBER_FIELD_VALUATION_PRIME_IDEAL OSTROWSKI_PRIME_SUBFIELD PRIMES_INFINITE
   PRIME_0 PRIME_IMP_RING_IDEAL PRIME_SUBFIELD_CHAR_0 PRODUCT_CONST PRODUCT_EQ
   PRODUCT_IMAGE PRODUCT_IMAGE_GEN REAL_ABS_NEG REAL_ABS_NUM REAL_ARCH_POW_INV
   REAL_INV_1 REAL_LE_LMUL REAL_LE_RMUL REAL_LE_TRANS REAL_LT_01 REAL_LT_DIV
   REAL_LT_IMP_LE REAL_LT_IMP_NZ REAL_LT_INV REAL_LT_RDIV_EQ REAL_MUL_LID
   REAL_MUL_RINV REAL_NOT_LE REAL_OF_NUM_LT REAL_POW_1 REAL_POW_EQ_1 REAL_POW_LE
   REAL_POW_LE2 REAL_POW_LE_1 REAL_ZPOW_EQ_1_LT RING_0 RING_1
   RING_CARRIER_SUBFIELD_GENERATED_SUBSET RING_HOMOMORPHISM_MUL
   RING_HOMOMORPHISM_POW RING_HOMOMORPHISM_RING_OF_INT
   RING_HOMOMORPHISM_RING_OF_NUM RING_IDEAL_IMP_SUBSET RING_INV
   RING_INV_IN_SUBFIELD_GENERATED RING_MUL RING_MUL_LINV RING_MUL_RID
   RING_MUL_RZERO RING_MUL_SYM RING_OF_INT RING_OF_INTEGERS
   RING_OF_INTEGERS_FINITE_QUOTIENT RING_OF_INTEGERS_FRACTION_FIELD
   RING_OF_INTEGERS_FREE RING_OF_INTEGERS_FREE_BASIS_FIELD
   RING_OF_INTEGERS_PRIME_IDEAL_ABOVE RING_OF_INTEGERS_ROOT_OF_UNITY
   RING_OF_INTEGERS_SUBSET RING_OF_INT_CASES RING_OF_INT_EQ_0_CHAR_0
   RING_OF_INT_IN_SUBFIELD_GENERATED RING_OF_NUM RING_OF_NUM_EQ_0 RING_POW
   RING_POW_ZERO RING_SUB RING_SUB_RZERO RING_SUM RING_SUM_DELTA RING_SUM_EQ
   RING_UNIT_IN_CARRIER RPOW_DIV RPOW_INJ RPOW_LE2 RPOW_LT2 RPOW_LT_1
   RPOW_MONO_LE_EQ RPOW_MUL RPOW_ONE RPOW_POS_LE RPOW_POW RPOW_RPOW
   SUBGROUP_GENERATED SUBGROUP_GENERATED_MONO SUBSET SUBSET_REFL SUM_LE SUM_RMUL
   S_UNIT_GROUP_EMPTY S_UNIT_GROUP_FUNDAMENTAL UNIT_GROUP UNIT_GROUP_POW
   VSUM_NORM_LE complex_embeddings free_basis infinite_places int_neg_th
   int_of_num_th number_field o_DEF real_div s_unit_group subgroup_of : thm)
  deriving Inhabited

/-- What number_field_places.ml uses from Session besides theorems. -/
structure NumberFieldPlacesDeps where
  new_definition : String → ExceptT String IO thm
  define : String → ExceptT String IO thm
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  new_recursive_definition : thm → String → ExceptT String IO thm
  LIST_INDUCT_TAC : tactic
  ASM_ARITH_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  METIS_TAC : List thm → tactic
  ASM_METIS_TAC : List thm → tactic
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
  ITAUT : term → ExceptT String IO thm
  REAL_ARITH : term → ExceptT String IO thm
  REAL_FIELD : term → ExceptT String IO thm
  REAL_ARITH_TAC : tactic
  ASM_REAL_ARITH_TAC : tactic
  INDUCT_TAC : tactic
  INT_ARITH : term → ExceptT String IO thm
  INT_ARITH_TAC : tactic
  ASM_INT_ARITH_TAC : tactic
  INTEGER_RULE : term → ExceptT String IO thm  -- ints.ml's INTEGER_RULE
  INTEGER_TAC : tactic
  NUMBER_RULE : ioconv  -- ints.ml's NUMBER_RULE
  NUM_REDUCE_CONV : ioconv
  INT_REDUCE_CONV : ioconv
  INT_RED_CONV : ioconv
  INT_REM_DOWN_CONV : ioconv
  HAS_SIZE_CONV : ioconv  -- card.ml's HAS_SIZE_CONV
  let_CONV : ioconv
  num_CONV : ioconv
  mk_numeral : Rat → Except String term
  PRIME_CONV : term → ExceptT String IO thm  -- pocklington.ml's PRIME_CONV
  PRIME_RULE : List String → term → ExceptT String IO thm  -- pocklington.ml's PRIME_RULE
  RING_RULE : term → ExceptT String IO thm  -- ringtheory.ml's RING_RULE
  INTEGRAL_DOMAIN_RULE : term → ExceptT String IO thm
  FIELD_TAC : tactic  -- ringtheory.ml's FIELD_TAC
  RING_CARRIER_TAC : tactic
  RING_TAC : tactic
  RING_PULL_DIV_TAC : tactic
  LET_TAC : tactic
  GROUP_RULE : term → ExceptT String IO thm  -- grouptheory.ml's GROUP_RULE
  basic_ss : List thm → IO (Except String HolCore.Simp.simpset)
  INTEGER_MOD_RING_RED_CONV : ioconv
  NUM_SUB_CONV : ioconv
  REAL_RAT_REDUCE_CONV : ioconv
  NUM_EQ_CONV : ioconv
  NUM_DIV_CONV : ioconv
  EXP_MOD_CONV : ioconv
  EXPAND_CASES_CONV : ioconv
  DIVIDES_CONV : ioconv  -- prime.ml's DIVIDES_CONV
  COPRIME_CONV : ioconv
  SELECT_CONV : ioconv
  core1 : CoreThms1
  core2 : CoreThms2

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)



/- ---------------------------------------------------------------------- -/
/- number_field_places.ml phrases from line 86 to 820                     -/
/- ---------------------------------------------------------------------- -/

structure NumberFieldPlaces01 where
  -- @@FIELDS
  finite_place : thm
  finite_places : thm
  places : thm
  FINITE_PLACE_0 : thm
  FINITE_PLACE : thm
  FINITE_PLACE_INJ : thm
  IN_PLACES : thm
  IN_FINITE_PLACES : thm
  FINITE_PLACE_IN_PLACES : thm
  FINITE_PLACE_IN_FINITE_PLACES : thm
  INFINITE_PLACES_SUBSET_PLACES : thm
  FINITE_PLACES_SUBSET_PLACES : thm
  INFINITE_FINITE_PLACES : thm
  FINITE_PLACES_INFINITE_PLACES_DISJOINT : thm
  PLACES_ABSOLUTE_VALUE : thm
  FINITE_FINITE_PLACE_PREIMAGE : thm
  s_unit_group_places : thm
  S_UNIT_GROUP_PLACES : thm
  S_UNIT_GROUP_PLACES_POW : thm
  ABELIAN_S_UNIT_GROUP_PLACES : thm
  S_UNIT_GROUP_PLACES_MONO : thm
  S_UNIT_GROUP_EQ : thm
  S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP : thm
  S_UNIT_GROUP_EQ_S_UNIT_GROUP_PLACES : thm
  S_UNIT_GROUP_PLACES_INFINITE_PLACES : thm
  S_UNIT_GROUP_PLACES_EMPTY : thm
  INFINITE_PLACES_PRODUCT : thm
  NUMBER_FIELD_PRODUCT_FORMULA_PLACES : thm
  FINITELY_GENERATED_S_UNIT_GROUP_PLACES : thm
  S_UNIT_GROUP_PLACES_FUNDAMENTAL : thm
  REAL_RPOW_EQ_RPOW_IMP : thm
  REAL_MUL_LT_INV_ABS_ADD1 : thm
  ARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT : thm
  NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD : thm
  NUMBER_FIELD_DUAL_BASIS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupNumberFieldPlaces01 [HolBase] (D : NumberFieldPlacesDeps) :
    ExceptT String IO NumberFieldPlaces01 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, RING_RULE, SELECT_CONV, SET_RULE, SET_TAC, new_definition, .. } := D
  let { ABELIAN_SUBGROUP_GENERATED, ABELIAN_UNIT_GROUP, ABSOLUTE_VALUE_0,
        ABSOLUTE_VALUE_1, ABSOLUTE_VALUE_DIV, ABSOLUTE_VALUE_INV, ABSOLUTE_VALUE_MUL,
        ABSOLUTE_VALUE_NEG, ABSOLUTE_VALUE_POS, ABSOLUTE_VALUE_POW,
        ABSOLUTE_VALUE_SUBFIELD_GENERATED, CARD_EQ_0, CARD_IMAGE_INJ, CARD_UNION,
        CARRIER_SUBGROUP_GENERATED_SUBGROUP, COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE,
        COMPLEX_NORM_CX, COMPLEX_NORM_DIV, COMPLEX_RING_DIV, COMPLEX_RING_OF_INT,
        COMPLEX_RING_OF_NUM, CONJ_ASSOC, DEDEKIND_VALUATION_ABSOLUTE_VALUE_UNIQUE,
        DEDEKIND_VALUATION_NORMALIZED_ABSOLUTE_VALUE, DIVIDES_ZERO, EMPTY_SUBSET,
        EQ_IMP, EQ_TRANS, EXISTS_UNIQUE_THM, EXTENSION, FIELD_HOMOMORPHISM_DIV,
        FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0, FIELD_NONTRIVIAL,
        FIELD_SUBFIELD_GENERATED, FIELD_UNIT, FINITELY_GENERATED_ABELIAN_SUBGROUP,
        FINITELY_GENERATED_S_UNIT_GROUP, FINITE_COMPLEX_EMBEDDINGS, FINITE_IMAGE,
        FINITE_IMAGE_INJ_GENERAL, FINITE_INFINITE_PLACES, FINITE_RESTRICT,
        FINITE_SUBSET, FINITE_UNION, FORALL_INT_CASES, FORALL_IN_IMAGE,
        FREE_BASIS_IN_CARRIER, FUN_IN_IMAGE, GROUPS_EQ, GROUP_ID, GROUP_INV, GROUP_MUL,
        GROUP_POW_SUBGROUP_GENERATED, INFINITE, INFINITE_IMAGE,
        INFINITE_PLACES_NONEMPTY, INTEGRAL_DOMAIN_MUL_EQ_0, INT_NEG_EQ_0, IN_ELIM_THM,
        IN_IMAGE, IN_INTER, IN_SING, IN_UNION, LEFT_IMP_EXISTS_THM, LE_1, MONO_EXISTS,
        NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED,
        NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS,
        NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBFIELD_GENERATED,
        NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE, NOT_FORALL_THM, NOT_IN_EMPTY,
        NUMBER_FIELD_CODIFFERENT_ADJUGATE, NUMBER_FIELD_DISCRIMINANT_NONZERO,
        NUMBER_FIELD_IMP_FIELD, NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS,
        NUMBER_FIELD_PRODUCT_FORMULA_ABSOLUTE_VALUES, .. } := D.core1
  let { NUMBER_FIELD_TRACE_SCALAR_MUL, OSTROWSKI_PRIME_SUBFIELD, PRIMES_INFINITE,
        PRIME_0, PRIME_IMP_RING_IDEAL, PRIME_SUBFIELD_CHAR_0, PRODUCT_CONST,
        PRODUCT_EQ, PRODUCT_IMAGE, PRODUCT_IMAGE_GEN, REAL_ABS_NEG, REAL_ABS_NUM,
        REAL_INV_1, REAL_LE_RMUL, REAL_LT_IMP_NZ, REAL_LT_RDIV_EQ, REAL_MUL_LID,
        REAL_MUL_RINV, REAL_NOT_LE, REAL_OF_NUM_LT, REAL_POW_1, REAL_POW_EQ_1,
        REAL_ZPOW_EQ_1_LT, RING_1, RING_CARRIER_SUBFIELD_GENERATED_SUBSET,
        RING_HOMOMORPHISM_RING_OF_INT, RING_HOMOMORPHISM_RING_OF_NUM, RING_INV,
        RING_INV_IN_SUBFIELD_GENERATED, RING_MUL, RING_MUL_LINV, RING_MUL_RZERO,
        RING_OF_INT, RING_OF_INTEGERS, RING_OF_INTEGERS_FINITE_QUOTIENT,
        RING_OF_INTEGERS_FRACTION_FIELD, RING_OF_INTEGERS_FREE,
        RING_OF_INTEGERS_FREE_BASIS_FIELD, RING_OF_INTEGERS_PRIME_IDEAL_ABOVE,
        RING_OF_INTEGERS_ROOT_OF_UNITY, RING_OF_INTEGERS_SUBSET, RING_OF_INT_CASES,
        RING_OF_INT_EQ_0_CHAR_0, RING_OF_INT_IN_SUBFIELD_GENERATED, RING_OF_NUM,
        RING_OF_NUM_EQ_0, RING_POW_ZERO, RING_SUM, RING_UNIT_IN_CARRIER, RPOW_DIV,
        RPOW_POW, RPOW_RPOW, SUBGROUP_GENERATED, SUBGROUP_GENERATED_MONO, SUBSET,
        SUBSET_REFL, S_UNIT_GROUP_EMPTY, S_UNIT_GROUP_FUNDAMENTAL, UNIT_GROUP,
        UNIT_GROUP_POW, complex_embeddings, infinite_places, int_neg_th, int_of_num_th,
        number_field, o_DEF, real_div, s_unit_group, subgroup_of, .. } := D.core2
  -- @@SCOPE END

  let finite_place ← new_definition
    r"finite_place (k:A ring) P =
    \x. if x = ring_0 k then &0
        else &(ideal_norm (ring_of_integers k) P) zpow
             --(dedekind_valuation (ring_of_integers k,k) I P x)"

  let finite_places ← new_definition
    r"finite_places (k:A ring) =
    IMAGE (finite_place k)
          {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}"

  let places ← new_definition
    r"places (k:A ring) = finite_places k UNION infinite_places k"

  let FINITE_PLACE_0 ← prove
    r"!(k:A ring) P. finite_place k P (ring_0 k) = &0"
    (REWRITE_TAC [finite_place])

  let FINITE_PLACE ← prove
    r"!(k:A ring) P.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k})
        ==> 1 < ideal_norm (ring_of_integers k) P /\
            nonarchimedean_absolute_value k (finite_place k P) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> finite_place k P x =
                     &(ideal_norm (ring_of_integers k) P) zpow
                     --(dedekind_valuation (ring_of_integers k,k) I P x)) /\
            (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                 ==> (finite_place k P x = &1 <=>
                      dedekind_valuation (ring_of_integers k,k) I P x = &0)) /\
            (!x. x IN ring_carrier(ring_of_integers k)
                 ==> finite_place k P x <= &1)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"P:A->bool"), (← q r"finite_place (k:A ring) P")] DEDEKIND_VALUATION_NORMALIZED_ABSOLUTE_VALUE) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN ANTS_TAC THENL [REWRITE_TAC [finite_place] THEN MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_SIMP_TAC [PRIME_IMP_RING_IDEAL], STRIP_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [SIMP_TAC [finite_place], REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [finite_place] THEN ASM_SIMP_TAC [REAL_ZPOW_EQ_1_LT, REAL_OF_NUM_LT, INT_NEG_EQ_0], REPEAT STRIP_TAC THEN MATCH_MP_TAC NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INTEGERS THEN EXISTS_TAC (← q r"k:A ring") THEN ASM_SIMP_TAC [NUMBER_FIELD_IMP_FIELD]])

  let FINITE_PLACE_INJ ← prove
    r"!(k:A ring) P Q.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k})
        ==> (finite_place k P = finite_place k Q <=> P = Q)"
    (REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool")] FINITE_PLACE) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"Q:A->bool")] FINITE_PLACE) THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"P:A->bool"), (← q r"Q:A->bool"), (← q r"&(ideal_norm (ring_of_integers (k:A ring)) P):real"), (← q r"&(ideal_norm (ring_of_integers (k:A ring)) Q):real")] DEDEKIND_VALUATION_ABSOLUTE_VALUE_UNIQUE) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS, REAL_OF_NUM_LT] THEN ANTS_TAC THENL [ALL_TAC, SIMP_TAC []] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_MESON_TAC [])

  let IN_PLACES ← prove
    r"!(k:A ring) v.
        v IN places k <=>
        (?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             v = finite_place k P) \/
        v IN infinite_places k"
    (REWRITE_TAC [places, finite_places, IN_UNION, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC [])

  let IN_FINITE_PLACES ← prove
    r"!(k:A ring) v.
        v IN finite_places k <=>
        ?P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
            v = finite_place k P"
    (REWRITE_TAC [finite_places, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC [])

  let FINITE_PLACE_IN_PLACES ← prove
    r"!(k:A ring) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_place k P IN places k"
    (REWRITE_TAC [IN_PLACES] THEN MESON_TAC [])

  let FINITE_PLACE_IN_FINITE_PLACES ← prove
    r"!(k:A ring) P.
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> finite_place k P IN finite_places k"
    (REWRITE_TAC [IN_FINITE_PLACES] THEN MESON_TAC [])

  let INFINITE_PLACES_SUBSET_PLACES ← prove
    r"!k:A ring. infinite_places k SUBSET places k"
    (REWRITE_TAC [places] THEN SET_TAC [])

  let FINITE_PLACES_SUBSET_PLACES ← prove
    r"!k:A ring. finite_places k SUBSET places k"
    (REWRITE_TAC [places] THEN SET_TAC [])

  let INFINITE_FINITE_PLACES ← prove
    r"!k:A ring. number_field k ==> INFINITE(finite_places k)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [finite_places] THEN MATCH_MP_TAC INFINITE_IMAGE THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [ALL_TAC, ASM_MESON_TAC [FINITE_PLACE_INJ]] THEN REWRITE_TAC [INFINITE] THEN DISCH_TAC THEN MP_TAC PRIMES_INFINITE THEN REWRITE_TAC [INFINITE] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\P. @p. prime p /\ ring_of_num (k:A ring) p IN P)
          {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})}") THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE] THEN X_GEN_TAC (← q r"p:num") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"p:num")] NUMBER_FIELD_PRIME_IDEAL_ABOVE_Q_EXISTS) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(P = {ring_0 k:A})") ASSUME_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC (← q r"ring_of_num k p IN {ring_0 k:A}") THEN REWRITE_TAC [IN_SING, RING_OF_NUM_EQ_0] THEN RULE_ASSUM_TAC (REWRITE_RULE [number_field]) THEN ASM_REWRITE_TAC [DIVIDES_ZERO] THEN ASM_MESON_TAC [PRIME_0], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool")] RING_OF_INTEGERS_PRIME_IDEAL_ABOVE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (CONJUNCT2 o (GEN_REWRITE_RULE id [EXISTS_UNIQUE_THM]))) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONV_TAC SELECT_CONV THEN ASM_MESON_TAC [])

  let FINITE_PLACES_INFINITE_PLACES_DISJOINT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring.
          number_field k ==> DISJOINT (finite_places k) (infinite_places k)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [(← SET_RULE (← q r"DISJOINT (s:B->bool) t <=> !x. x IN s ==> ~(x IN t)"))] THEN REWRITE_TAC [finite_places, FORALL_IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN REWRITE_TAC [infinite_places, IN_IMAGE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"g:A->complex") STRIP_ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool")] FINITE_PLACE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN ((fun (ocq1 : _) => fun z4 => tactic_of do pure (MP_TAC (← SPEC ocq1 (← (do let z5 ← (pure (CONJUNCTS z4)); liftExcept (last z5)))))) (← q r"ring_of_num k 2:A")) THEN ANTS_TAC THENL [MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"2")] RING_OF_NUM) THEN REWRITE_TAC [RING_OF_INTEGERS], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o ((REWRITE_RULE [complex_embeddings, IN_ELIM_THM]) o (checkM (fun th => (do let z3 ← (q r"(g:A->complex) IN complex_embeddings k"); let z2 ← (do let z1 ← (pure th); pure (concl z1)); pure (z2 == z3)))))) THEN DISCH_THEN (MP_TAC o ((MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM) o CONJUNCT1)) THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [COMPLEX_RING_OF_NUM, COMPLEX_NORM_CX, REAL_ABS_NUM] THEN REAL_ARITH_TAC)

  let PLACES_ABSOLUTE_VALUE ← prove
    r"!(k:A ring) v. number_field k /\ v IN places k ==> absolute_value k v"
    (REWRITE_TAC [IN_PLACES, infinite_places, IN_IMAGE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THENL [MATCH_MP_TAC NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE THEN ASM_SMT_TAC [FINITE_PLACE], MATCH_MP_TAC COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE THEN ASM_SIMP_TAC [NUMBER_FIELD_IMP_FIELD]])

  let FINITE_FINITE_PLACE_PREIMAGE ← prove
    r"!k:A ring S.
        number_field k /\ FINITE S
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\
                        ~(P = {ring_0 k}) /\ finite_place k P IN S}"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"finite_place (k:A ring)"), (← q r"S:(A->real)->bool"), (← q r"{P | prime_ideal (ring_of_integers k) P /\
                       ~(P = {ring_0 k:A})}")] FINITE_IMAGE_INJ_GENERAL) THEN ASM_REWRITE_TAC [IN_ELIM_THM, (← GSYM CONJ_ASSOC)] THEN ANTS_TAC THENL [ASM_MESON_TAC [FINITE_PLACE_INJ], SIMP_TAC []])

  let s_unit_group_places ← new_definition
    r"s_unit_group_places (k:A ring) (S:(A->real)->bool) =
  subgroup_generated (unit_group k)
   {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
        !v. v IN places k /\ ~(v IN S) ==> v x = &1}"

  let S_UNIT_GROUP_PLACES ← prove
    r"!k:A ring S.
        number_field k
        ==> group_carrier(s_unit_group_places k S) =
            {x | x IN ring_carrier k /\ ~(x = ring_0 k) /\
                 !v. v IN places k /\ ~(v IN S) ==> v x = &1} /\
            group_id(s_unit_group_places k S) = ring_1 k /\
            group_inv(s_unit_group_places k S) = ring_inv k /\
            group_mul(s_unit_group_places k S) = ring_mul k"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN REWRITE_TAC [s_unit_group_places, (← CONJUNCT2 SUBGROUP_GENERATED), UNIT_GROUP] THEN MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN REWRITE_TAC [subgroup_of, UNIT_GROUP, SUBSET, IN_ELIM_THM] THEN ASM_SIMP_TAC [FIELD_UNIT, RING_1, FIELD_NONTRIVIAL] THEN REPEAT CONJ_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_MESON_TAC [PLACES_ABSOLUTE_VALUE, FIELD_NONTRIVIAL], X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_SIMP_TAC [RING_INV, FIELD_INV_EQ_0] THEN X_GEN_TAC (← q r"v:A->real") THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->real"), (← q r"x:A")] ABSOLUTE_VALUE_INV) THEN ASM_SMT_TAC [PLACES_ABSOLUTE_VALUE, REAL_INV_1], MAP_EVERY X_GEN_TAC [(← q r"x:A"), (← q r"y:A")] THEN STRIP_TAC THEN ASM_SIMP_TAC [RING_MUL, INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN] THEN X_GEN_TAC (← q r"v:A->real") THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->real"), (← q r"x:A"), (← q r"y:A")] ABSOLUTE_VALUE_MUL) THEN ASM_SMT_TAC [PLACES_ABSOLUTE_VALUE, REAL_MUL_LID]])

  let S_UNIT_GROUP_PLACES_POW ← prove
    r"!k:A ring S x n.
        group_pow (s_unit_group_places k S) x n = ring_pow k x n"
    (REWRITE_TAC [s_unit_group_places, GROUP_POW_SUBGROUP_GENERATED, UNIT_GROUP_POW])

  let ABELIAN_S_UNIT_GROUP_PLACES ← prove
    r"!k:A ring S. abelian_group(s_unit_group_places k S)"
    (SIMP_TAC [s_unit_group_places, ABELIAN_SUBGROUP_GENERATED, ABELIAN_UNIT_GROUP])

  let S_UNIT_GROUP_PLACES_MONO ← prove
    r"!k:A ring S T.
        S SUBSET T
        ==> group_carrier(s_unit_group_places k S) SUBSET
            group_carrier(s_unit_group_places k T)"
    (REWRITE_TAC [s_unit_group_places] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN ASM SET_TAC [])

  let S_UNIT_GROUP_EQ ← prove
    r"!k:A ring S T.
        (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
             ==> (P IN S <=> P IN T))
        ==> s_unit_group k S = s_unit_group k T"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [s_unit_group] THEN AP_TERM_TAC THEN GEN_REWRITE_TAC id [EXTENSION] THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [])

  let S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP ← prove
    r"!k:A ring S.
        number_field k /\ infinite_places k SUBSET S
        ==> s_unit_group_places k S =
            s_unit_group k {P | prime_ideal (ring_of_integers k) P /\
                                ~(P = {ring_0 k}) /\ finite_place k P IN S}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [s_unit_group_places, s_unit_group] THEN AP_TERM_TAC THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"(x:A) IN ring_carrier k") THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [IN_PLACES] THEN EQ_TAC THEN DISCH_TAC THENL [X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"finite_place k (P:A->bool)"))) THEN ANTS_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool")] FINITE_PLACE) THEN ASM_SIMP_TAC [REAL_ZPOW_EQ_1_LT, REAL_OF_NUM_LT, INT_NEG_EQ_0], X_GEN_TAC (← q r"v:A->real") THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN DISCH_THEN (DISJ_CASES_THEN MP_TAC) THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"P:A->bool") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool")] FINITE_PLACE) THEN ASM_SIMP_TAC [REAL_ZPOW_EQ_1_LT, REAL_OF_NUM_LT, INT_NEG_EQ_0] THEN ASM_MESON_TAC [], ASM SET_TAC []]])

  let S_UNIT_GROUP_EQ_S_UNIT_GROUP_PLACES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring S.
          number_field k
          ==> s_unit_group k S =
              s_unit_group_places k
               (infinite_places k UNION
                IMAGE (finite_place k)
                      {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                           ~(P = {ring_0 k})})"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"infinite_places k UNION
       IMAGE (finite_place k)
             {P | P IN S /\ prime_ideal (ring_of_integers k) P /\
                  ~(P = {ring_0 k:A})}")] S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN SET_TAC [], DISCH_THEN SUBST1_TAC] THEN MATCH_MP_TAC S_UNIT_GROUP_EQ THEN X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN ASM_REWRITE_TAC [IN_ELIM_THM, IN_UNION, IN_IMAGE] THEN MP_TAC (← ISPEC (← q r"k:A ring") FINITE_PLACES_INFINITE_PLACES_DISJOINT) THEN ASM_REWRITE_TAC [(← SET_RULE (← q r"DISJOINT (s:B->bool) t <=> !x. x IN s ==> ~(x IN t)"))] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"finite_place k (P:A->bool)"))) THEN ANTS_TAC THENL [REWRITE_TAC [finite_places] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC [IN_ELIM_THM], DISCH_TAC THEN ASM_REWRITE_TAC []] THEN EQ_TAC THENL [DISCH_TAC THEN EXISTS_TAC (← q r"P:A->bool") THEN ASM_REWRITE_TAC [], DISCH_THEN (X_CHOOSE_THEN (← q r"Q:A->bool") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"P:A->bool = Q") (fun th => ASM_REWRITE_TAC [th]) THEN ASM_MESON_TAC [FINITE_PLACE_INJ]])

  let S_UNIT_GROUP_PLACES_INFINITE_PLACES ← prove
    r"!k:A ring.
        number_field k
        ==> group_carrier(s_unit_group_places k (infinite_places k)) =
            {x | ring_unit (ring_of_integers k) x}"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"infinite_places(k:A ring)")] S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP) THEN ASM_REWRITE_TAC [SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         finite_place k P IN infinite_places k} = {}:(A->bool)->bool") SUBST1_TAC THENL [MP_TAC (← ISPEC (← q r"k:A ring") FINITE_PLACES_INFINITE_PLACES_DISJOINT) THEN ASM_REWRITE_TAC [finite_places] THEN SET_TAC [], ASM_SIMP_TAC [S_UNIT_GROUP_EMPTY]])

  let S_UNIT_GROUP_PLACES_EMPTY ← prove
    r"!k:A ring.
        number_field k
        ==> group_carrier(s_unit_group_places k {}) =
            {x | x IN ring_carrier k /\
                 ?n. 1 <= n /\ ring_pow k x n = ring_1 k}"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"{}:(A->real)->bool"), (← q r"infinite_places(k:A ring)")] S_UNIT_GROUP_PLACES_MONO) THEN ASM_REWRITE_TAC [EMPTY_SUBSET, SUBSET] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_SIMP_TAC [S_UNIT_GROUP_PLACES_INFINITE_PLACES] THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier(ring_of_integers k)") ASSUME_TAC THENL [ASM_MESON_TAC [RING_UNIT_IN_CARRIER], ALL_TAC] THEN CONJ_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"x:A")] RING_OF_INTEGERS_ROOT_OF_UNITY) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN X_GEN_TAC (← q r"g:A->complex") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(x:A) IN group_carrier(s_unit_group_places k {})") THEN ASM_SIMP_TAC [S_UNIT_GROUP_PLACES, IN_ELIM_THM, NOT_IN_EMPTY] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"\y:A. norm((g:A->complex) y)")) o (CONJUNCT2 o CONJUNCT2))) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC (← REWRITE_RULE [SUBSET] INFINITE_PLACES_SUBSET_PLACES) THEN REWRITE_TAC [infinite_places, IN_IMAGE] THEN EXISTS_TAC (← q r"g:A->complex") THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC)) THEN ASM_SIMP_TAC [S_UNIT_GROUP_PLACES, IN_ELIM_THM, NOT_IN_EMPTY] THEN CONJ_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC (← q r"ring_pow k (ring_0 k:A) n = ring_1 k") THEN ASM_SIMP_TAC [RING_POW_ZERO, LE_1, FIELD_NONTRIVIAL] THEN ASM_MESON_TAC [FIELD_NONTRIVIAL], ALL_TAC] THEN X_GEN_TAC (← q r"v:A->real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(v:A->real) x pow n = &1") MP_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->real"), (← q r"x:A"), (← q r"n:num")] ABSOLUTE_VALUE_POW) THEN ASM_SIMP_TAC [PLACES_ABSOLUTE_VALUE, FIELD_NONTRIVIAL] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ABSOLUTE_VALUE_1 THEN ASM_SIMP_TAC [PLACES_ABSOLUTE_VALUE, FIELD_NONTRIVIAL], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->real"), (← q r"x:A")] ABSOLUTE_VALUE_POS) THEN ASM_SIMP_TAC [PLACES_ABSOLUTE_VALUE] THEN REWRITE_TAC [REAL_POW_EQ_1] THEN UNDISCH_TAC (← q r"1 <= n") THEN ARITH_TAC])

  let INFINITE_PLACES_PRODUCT ← prove
    r"!k (f:(A->real)->real).
        number_field k
        ==> product (infinite_places k)
              (\v. f v pow CARD {g | g IN complex_embeddings k /\
                                     (\x. norm(g x)) = v}) =
            product (complex_embeddings k) (\g. f (\x. norm(g x)))"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP FINITE_COMPLEX_EMBEDDINGS)) THEN MP_TAC (← ISPECL [(← q r"\g:A->complex. \x. norm(g x)"), (← q r"\g:A->complex. (f:(A->real)->real) (\x. norm(g x))"), (← q r"complex_embeddings(k:A ring)")] PRODUCT_IMAGE_GEN) THEN ASM_REWRITE_TAC [(← GSYM infinite_places)] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC PRODUCT_EQ THEN X_GEN_TAC (← q r"v:A->real") THEN DISCH_TAC THEN REWRITE_TAC [] THEN CONV_TAC SYM_CONV THEN TRANS_TAC EQ_TRANS (← q r"product {g | g IN complex_embeddings k /\ (\x. norm(g x)) = v}
        (\g:A->complex. (f:(A->real)->real) v)") THEN CONJ_TAC THENL [MATCH_MP_TAC PRODUCT_EQ THEN SIMP_TAC [IN_ELIM_THM], MATCH_MP_TAC PRODUCT_CONST THEN MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC []])

  let NUMBER_FIELD_PRODUCT_FORMULA_PLACES ← prove
    r"!(k:A ring) x.
        number_field k /\ x IN ring_carrier k /\ ~(x = ring_0 k)
        ==> FINITE {v | v IN finite_places k /\ ~(v x = &1)} /\
            product {v | v IN finite_places k /\ ~(v x = &1)} (\v. v x) *
            product (infinite_places k)
              (\v. v x pow CARD {g | g IN complex_embeddings k /\
                                     (\y. norm(g y)) = v}) = &1"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"finite_place(k:A ring)")] NUMBER_FIELD_PRODUCT_FORMULA_ABSOLUTE_VALUES) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [finite_place], ALL_TAC] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"x:A")) o (CONJUNCT2 o CONJUNCT2))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{v | v IN finite_places k /\ ~(v x = &1)} =
    IMAGE (finite_place k)
          {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               ~(finite_place k P (x:A) = &1)}") SUBST1_TAC THENL [REWRITE_TAC [finite_places] THEN SET_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN wPart (lhand o lhand) (lhand o rand) PRODUCT_IMAGE THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN ASM_SMT_TAC [FINITE_PLACE_INJ], DISCH_THEN SUBST1_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"\v:A->real. v x")] INFINITE_PLACES_PRODUCT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_REWRITE_TAC [o_DEF])

  let FINITELY_GENERATED_S_UNIT_GROUP_PLACES ← prove
    r"!k:A ring S.
        number_field k /\ FINITE S
        ==> finitely_generated_group(s_unit_group_places k S)"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"S' = (S:(A->real)->bool) UNION infinite_places k") THEN SUBGOAL_THEN (← q r"finitely_generated_group(s_unit_group_places k (S':(A->real)->bool))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"S':(A->real)->bool")] S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN EXPAND_TAC "S'" THEN SET_TAC [], DISCH_THEN SUBST1_TAC] THEN MATCH_MP_TAC FINITELY_GENERATED_S_UNIT_GROUP THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC FINITE_FINITE_PLACE_PREIMAGE THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "S'" THEN ASM_SIMP_TAC [FINITE_UNION, FINITE_INFINITE_PLACES], ALL_TAC] THEN SUBGOAL_THEN (← q r"group_carrier(s_unit_group_places k (S:(A->real)->bool)) subgroup_of
    s_unit_group_places k S'") ASSUME_TAC THENL [REWRITE_TAC [subgroup_of] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"S:(A->real)->bool"), (← q r"S':(A->real)->bool")] S_UNIT_GROUP_PLACES_MONO) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN EXPAND_TAC "S'" THEN SET_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC []] THEN MP_TAC (← ISPEC (← q r"s_unit_group_places k (S:(A->real)->bool)") GROUP_ID) THEN MP_TAC (← ISPEC (← q r"s_unit_group_places k (S:(A->real)->bool)") GROUP_INV) THEN MP_TAC (← ISPEC (← q r"s_unit_group_places k (S:(A->real)->bool)") GROUP_MUL) THEN ASM_SIMP_TAC [S_UNIT_GROUP_PLACES], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"s_unit_group_places k (S':(A->real)->bool)"), (← q r"group_carrier(s_unit_group_places k (S:(A->real)->bool))")] FINITELY_GENERATED_ABELIAN_SUBGROUP) THEN ASM_REWRITE_TAC [ABELIAN_S_UNIT_GROUP_PLACES] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC [GROUPS_EQ] THEN ASM_SIMP_TAC [CARRIER_SUBGROUP_GENERATED_SUBGROUP] THEN REWRITE_TAC [(← CONJUNCT2 SUBGROUP_GENERATED)] THEN ASM_SIMP_TAC [S_UNIT_GROUP_PLACES])

  let S_UNIT_GROUP_PLACES_FUNDAMENTAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k (S:(A->real)->bool).
          number_field k /\ FINITE S /\
          infinite_places k SUBSET S /\ S SUBSET places k
          ==> ?t. t HAS_SIZE (CARD S - 1) /\
                  t SUBSET group_carrier(s_unit_group_places k S) /\
                  (!n. group_sum (s_unit_group_places k S) t
                         (\u. group_zpow (s_unit_group_places k S) u (n u)) =
                       ring_1 k
                       ==> !u. u IN t ==> n u = &0) /\
                  !x. x IN group_carrier(s_unit_group_places k S)
                      ==> ?z n. z IN ring_carrier k /\
                                (?m. 1 <= m /\ ring_pow k z m = ring_1 k) /\
                                x = ring_mul k z
                                     (group_sum (s_unit_group_places k S) t
                                       (\u. group_zpow
                                             (s_unit_group_places k S) u
                                             (n u)))"
      (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP] THEN ABBREV_TAC (← q r"SP = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                finite_place k P IN (S:(A->real)->bool)}") THEN SUBGOAL_THEN (← q r"!P. P IN SP <=>
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          finite_place k P IN (S:(A->real)->bool)") ASSUME_TAC THENL [EXPAND_TAC "SP" THEN REWRITE_TAC [IN_ELIM_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE(SP:(A->bool)->bool)") ASSUME_TAC THENL [EXPAND_TAC "SP" THEN MATCH_MP_TAC FINITE_FINITE_PLACE_PREIMAGE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"S = infinite_places k UNION
          IMAGE (finite_place(k:A ring)) (SP:(A->bool)->bool)") ASSUME_TAC THENL [GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"v:A->real") THEN ASM_REWRITE_TAC [IN_UNION, IN_IMAGE] THEN EQ_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"(S:(A->real)->bool) SUBSET places k") THEN REWRITE_TAC [SUBSET, IN_PLACES] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:A->real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (DISJ_CASES_THEN MP_TAC) THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"P:A->bool") STRIP_ASSUME_TAC) THEN DISJ2_TAC THEN EXISTS_TAC (← q r"P:A->bool") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], SIMP_TAC []], STRIP_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o ((REWRITE_RULE [SUBSET]) o (checkM (fun th => (do let z8 ← (q r"infinite_places k SUBSET (S:(A->real)->bool)"); let z7 ← (do let z6 ← (pure th); pure (concl z6)); pure (z7 == z8)))))) THEN ASM_REWRITE_TAC [], ASM_MESON_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"CARD(S:(A->real)->bool) - 1 =
      (CARD(infinite_places(k:A ring)) - 1) + CARD(SP:(A->bool)->bool)") SUBST1_TAC THENL [FIRST_X_ASSUM (SUBST1_TAC o (checkM (fun th => (do let z5 ← (q r"S:(A->real)->bool"); let z4 ← (do let z2 ← (do let z3 ← (pure th); pure (concl z3)); liftExcept (lhs z2)); pure (z4 == z5))))) THEN MP_TAC (← MATCH_MP FINITE_PLACES_INFINITE_PLACES_DISJOINT (← ASSUME (← q r"number_field (k:A ring)"))) THEN REWRITE_TAC [(← SET_RULE (← q r"DISJOINT (s:B->bool) t <=> !x. x IN s ==> ~(x IN t)"))] THEN REWRITE_TAC [finite_places, FORALL_IN_IMAGE, IN_ELIM_THM] THEN DISCH_TAC THEN wPart (lhand o lhand) (lhand o rand) CARD_UNION THEN ANTS_TAC THENL [ASM_SIMP_TAC [FINITE_INFINITE_PLACES, FINITE_IMAGE] THEN GEN_REWRITE_TAC id [EXTENSION] THEN REWRITE_TAC [IN_INTER, NOT_IN_EMPTY, IN_IMAGE] THEN X_GEN_TAC (← q r"v:A->real") THEN STRIP_TAC THEN ASM_MESON_TAC [], DISCH_THEN SUBST1_TAC] THEN wPart (rand o lhand o lhand) (lhand o rand) CARD_IMAGE_INJ THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"P:A->bool"), (← q r"Q:A->bool")] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool"), (← q r"Q:A->bool")] FINITE_PLACE_INJ) THEN ASM_REWRITE_TAC [], DISCH_THEN SUBST1_TAC] THEN MP_TAC (← ISPEC (← q r"k:A ring") INFINITE_PLACES_NONEMPTY) THEN MP_TAC (← ISPEC (← q r"k:A ring") FINITE_INFINITE_PLACES) THEN ASM_SIMP_TAC [(← GSYM CARD_EQ_0)] THEN ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC S_UNIT_GROUP_FUNDAMENTAL THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [])

  let REAL_RPOW_EQ_RPOW_IMP ← prove
    r"!a b s t. &0 <= a /\ &0 <= b /\ &0 < t /\ a rpow s = b rpow t
             ==> b = a rpow (s / t)"
    (REPEAT STRIP_TAC THEN TRANS_TAC EQ_TRANS (← q r"(b rpow t) rpow (inv t)") THEN CONJ_TAC THENL [ASM_SIMP_TAC [RPOW_RPOW, REAL_MUL_RINV, REAL_LT_IMP_NZ] THEN REWRITE_TAC [RPOW_POW, REAL_POW_1], FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC [RPOW_RPOW, real_div]])

  let REAL_MUL_LT_INV_ABS_ADD1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!c q. &0 <= q /\ q < inv(abs c + &1) ==> c * q < &1"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"q * (abs(c:real) + &1) < &1") MP_TAC THENL [UNDISCH_TAC (← q r"q < inv(abs c + &1)") THEN SIMP_TAC [(← GSYM REAL_LT_RDIV_EQ), (← REAL_ARITH (← q r"&0 < abs(c:real) + &1"))] THEN REWRITE_TAC [real_div, REAL_MUL_LID], ALL_TAC] THEN SUBGOAL_THEN (← q r"(c:real) * q <= abs c * q") MP_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let ARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT ← prove
    r"!k (f:A->real).
        field k /\ ring_char k = 0 /\
        absolute_value k f /\ ~nonarchimedean_absolute_value k f
        ==> ?s. &0 < s /\ s <= &1 /\
                !a. f(ring_of_int k a) = abs(real_of_int a) rpow s"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] OSTROWSKI_PRIME_SUBFIELD) THEN ASM_SIMP_TAC [ABSOLUTE_VALUE_SUBFIELD_GENERATED, NONARCHIMEDEAN_ABSOLUTE_VALUE_SUBFIELD_GENERATED] THEN ANTS_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED) THEN ASM_REWRITE_TAC [NOT_FORALL_THM, REAL_NOT_LE] THEN DISCH_THEN ((X_CHOOSE_TAC (← q r"n:int")) o CONJUNCT1) THEN EXISTS_TAC (← q r"ring_of_int k n:A") THEN REWRITE_TAC [RING_OF_INT_IN_SUBFIELD_GENERATED] THEN CONJ_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE []) THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z8 => (do let z10 ← (do let z11 ← (pure z8); pure (concl z11)); let z9 ← (pure "real_lt"); pure (is_binary z9 z10))))) THEN ASM_SIMP_TAC [ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (checkM (fun z4 => (do let z6 ← (do let z7 ← (pure z4); pure (concl z7)); let z5 ← (pure "real_lt"); pure (is_binary z5 z6))))) THEN REAL_ARITH_TAC], ALL_TAC] THEN DISCH_THEN (fun z1 => tactic_of do pure (MP_TAC (← (do let z2 ← (pure (CONJUNCTS z1)); let z3 ← (pure 0); liftExcept (el z3 z2))))) THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"s:real") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [FORALL_INT_CASES, RING_OF_INT_CASES, int_of_num_th, int_neg_th, REAL_ABS_NEG, REAL_ABS_NUM] THEN ASM_SIMP_TAC [ABSOLUTE_VALUE_NEG, RING_OF_NUM])

  let NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD ← prove
    r"!k (f:A->real).
        number_field k /\
        absolute_value k f /\ ~nonarchimedean_absolute_value k f
        ==> ?s. &0 < s /\ s <= &1 /\
                !g x. g IN complex_embeddings k /\
                      x IN ring_carrier(subfield_generated k {})
                      ==> f x = norm(g x) rpow s"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN FIRST_ASSUM (ASSUME_TAC o (CONJUNCT1 o (GEN_REWRITE_RULE id [number_field]))) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] ARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"s:real") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"g:A->complex"), (← q r"y:A")] THEN STRIP_TAC THEN MP_TAC (← ISPEC (← q r"k:A ring") PRIME_SUBFIELD_CHAR_0) THEN ASM_REWRITE_TAC [EXTENSION] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:A"))) THEN ASM_REWRITE_TAC [IN_ELIM_THM, LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"a:int"), (← q r"b:int")] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN SUBGOAL_THEN (← q r"ring_homomorphism(k,complex_ring) (g:A->complex)") ASSUME_TAC THENL [RULE_ASSUM_TAC (REWRITE_RULE [complex_embeddings, IN_ELIM_THM]) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"complex_ring"), (← q r"g:A->complex")] FIELD_HOMOMORPHISM_DIV) THEN ASM_SIMP_TAC [ABSOLUTE_VALUE_DIV, RING_OF_INT, COMPLEX_RING_DIV] THEN DISCH_THEN (fun (_ : thm) => ALL_TAC) THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP RING_HOMOMORPHISM_RING_OF_INT th)])) THEN REWRITE_TAC [COMPLEX_RING_OF_INT, COMPLEX_NORM_DIV, COMPLEX_NORM_CX, RPOW_DIV])

  let NUMBER_FIELD_DUAL_BASIS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring.
          number_field k
          ==> ?n w w'.
                free_basis (subfield_generated k {},k) I n w /\
                (!j. j < n ==> w' j IN ring_carrier k) /\
                (!i j. i < n /\ j < n
                       ==> algebra_trace (subfield_generated k {},k) I
                             (ring_mul k (w i) (w' j)) =
                           if i = j then ring_1 k else ring_0 k)"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN FIRST_ASSUM ((X_CHOOSE_TAC (← q r"w:num->A")) o (MATCH_MP RING_OF_INTEGERS_FREE)) THEN ABBREV_TAC (← q r"n = extension_degree (subfield_generated k {},k)
                      (I:A->A)") THEN SUBGOAL_THEN (← q r"!i. i < n ==> (w:num->A) i IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [FREE_BASIS_IN_CARRIER, RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"n:num"), (← q r"w:num->A")] NUMBER_FIELD_CODIFFERENT_ADJUGATE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M:num->num->int") (ASSUME_TAC o CONJUNCT2)) THEN ABBREV_TAC (← q r"d = ring_of_int k (number_field_discriminant k):A") THEN ABBREV_TAC (← q r"g = \j. ring_sum k {m | m < n}
       (\m. ring_mul k (ring_of_int k ((M:num->num->int) j m))
                       ((w:num->A) m))") THEN SUBGOAL_THEN (← q r"(d:A) IN ring_carrier(subfield_generated k {}) /\
      ~(d = ring_0 k) /\ (!j. (g:num->A) j IN ring_carrier k)") STRIP_ASSUME_TAC THENL [MAP_EVERY EXPAND_TAC ["d", "g"] THEN REWRITE_TAC [RING_OF_INT_IN_SUBFIELD_GENERATED, RING_SUM] THEN FIRST_ASSUM (MP_TAC o (CONJUNCT1 o (GEN_REWRITE_RULE id [number_field]))) THEN ASM_SIMP_TAC [RING_OF_INT_EQ_0_CHAR_0, NUMBER_FIELD_DISCRIMINANT_NONZERO], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_inv k d IN ring_carrier(subfield_generated k {}) /\
      ring_inv k d IN ring_carrier k /\
      ring_mul k (ring_inv k d) d = ring_1 (k:A ring)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [RING_INV_IN_SUBFIELD_GENERATED, FIELD_SUBFIELD_GENERATED] THEN SUBGOAL_THEN (← q r"(d:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_SMT_TAC [RING_CARRIER_SUBFIELD_GENERATED_SUBSET, SUBSET], ASM_SIMP_TAC [RING_INV, RING_MUL_LINV, FIELD_UNIT]], ALL_TAC] THEN MAP_EVERY EXISTS_TAC [(← q r"n:num"), (← q r"w:num->A"), (← q r"\j. ring_mul k (ring_inv k d) ((g:num->A) j)")] THEN REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [ASM_SMT_TAC [RING_OF_INTEGERS_FREE_BASIS_FIELD], ASM_SIMP_TAC [RING_MUL], MAP_EVERY X_GEN_TAC [(← q r"i:num"), (← q r"j:num")] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"ring_mul k (w i) (ring_mul k (ring_inv k d) ((g:num->A) j)) =
        ring_mul k (ring_inv k d) (ring_mul k ((w:num->A) i) (g j))") SUBST1_TAC THENL [MATCH_MP_TAC (← RING_RULE (← q r"ring_mul (r:A ring) a (ring_mul r b c) =
        ring_mul r b (ring_mul r a c)")) THEN ASM_SIMP_TAC [], ASM_SIMP_TAC [NUMBER_FIELD_TRACE_SCALAR_MUL, RING_MUL] THEN EXPAND_TAC "g" THEN ASM_SIMP_TAC [] THEN COND_CASES_TAC THEN ASM_SIMP_TAC [RING_MUL_RZERO]]])

  -- @@RETURN BEGIN
  return { finite_place, finite_places, places, FINITE_PLACE_0, FINITE_PLACE,
           FINITE_PLACE_INJ, IN_PLACES, IN_FINITE_PLACES, FINITE_PLACE_IN_PLACES,
           FINITE_PLACE_IN_FINITE_PLACES, INFINITE_PLACES_SUBSET_PLACES,
           FINITE_PLACES_SUBSET_PLACES, INFINITE_FINITE_PLACES,
           FINITE_PLACES_INFINITE_PLACES_DISJOINT, PLACES_ABSOLUTE_VALUE,
           FINITE_FINITE_PLACE_PREIMAGE, s_unit_group_places, S_UNIT_GROUP_PLACES,
           S_UNIT_GROUP_PLACES_POW, ABELIAN_S_UNIT_GROUP_PLACES,
           S_UNIT_GROUP_PLACES_MONO, S_UNIT_GROUP_EQ,
           S_UNIT_GROUP_PLACES_EQ_S_UNIT_GROUP, S_UNIT_GROUP_EQ_S_UNIT_GROUP_PLACES,
           S_UNIT_GROUP_PLACES_INFINITE_PLACES, S_UNIT_GROUP_PLACES_EMPTY,
           INFINITE_PLACES_PRODUCT, NUMBER_FIELD_PRODUCT_FORMULA_PLACES,
           FINITELY_GENERATED_S_UNIT_GROUP_PLACES, S_UNIT_GROUP_PLACES_FUNDAMENTAL,
           REAL_RPOW_EQ_RPOW_IMP, REAL_MUL_LT_INV_ABS_ADD1,
           ARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_INT,
           NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD, NUMBER_FIELD_DUAL_BASIS }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- number_field_places.ml phrases from line 885 to 1500                   -/
/- ---------------------------------------------------------------------- -/

structure NumberFieldPlaces02 where
  -- @@FIELDS
  NUMBER_FIELD_DUAL_BASIS_EXPANSION : thm
  NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND : thm
  COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM : thm
  INFINITE_PLACES_POS_LE : thm
  INFINITE_PLACES_RING_OF_NUM : thm
  INFINITE_PLACES_INEQUIVALENT : thm
  NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT : thm
  NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE : thm
  FINITE_PLACE_RING_OF_NUM : thm
  FINITE_PLACE_NONTRIVIAL : thm
  FINITE_PLACE_INEQUIVALENT : thm
  PLACES_INEQUIVALENT : thm
  PLACES_NONTRIVIAL : thm
  PLACES_NONARCHIMEDEAN : thm
  NUMBER_FIELD_ABSOLUTE_VALUE_PLACE : thm
  NUMBER_FIELD_WEAK_APPROXIMATION_PLACES : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupNumberFieldPlaces02 [HolBase] (D : NumberFieldPlacesDeps) (BNumberFieldPlaces01 : NumberFieldPlaces01) :
    ExceptT String IO NumberFieldPlaces02 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INT_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_RAT_REDUCE_CONV, RING_RULE, SET_RULE, SET_TAC, TAUT, .. } := D
  let { ABSOLUTE_VALUE_0, ABSOLUTE_VALUE_EQUIVALENT_SYM, ABSOLUTE_VALUE_MUL,
        ABSOLUTE_VALUE_POS, ABSOLUTE_VALUE_POW, ABSOLUTE_VALUE_RING_OF_NUM_LE,
        ABSOLUTE_VALUE_RING_SUM, ABSOLUTE_VALUE_SUB_LE,
        ABSOLUTE_VALUE_WEAK_APPROXIMATION, ALGEBRA_TRACE_NORM_IN_CARRIER,
        COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE_ARCHIMEDEAN, COMPLEX_EMBEDDINGS_NORM_FUN_EQ,
        COMPLEX_NORM_CX, COMPLEX_NORM_MUL, COMPLEX_NORM_POW, COMPLEX_RING_CLAUSES,
        COMPLEX_RING_OF_NUM, COMPLEX_RING_POW, EQ_TRANS, EXISTS_UNIQUE_THM,
        EXTENSIONAL, FIELD_NONTRIVIAL, FINITE_COMPLEX_EMBEDDINGS,
        FINITE_INFINITE_PLACES, FINITE_INSERT, FINITE_NUMSEG_LT, FORALL_IN_INSERT,
        FREE_BASIS_IN_CARRIER, FUN_EQ_THM, FUN_IN_IMAGE, IMAGE_EQ_EMPTY,
        INFINITE_PLACES_NONEMPTY, IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_RING_IDEAL_0,
        I_THM, LEFT_IMP_EXISTS_THM, NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED,
        NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM, NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE,
        NORM_POS_LE, NOT_EXISTS_THM, NOT_FORALL_THM, NUMBER_FIELD_IMP_FIELD,
        NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT,
        NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS, .. } := D.core1
  let { NUMBER_FIELD_TRACE_MUL_LINCOMB, NUMBER_FIELD_VALUATION_PRIME_IDEAL,
        PRIME_IMP_RING_IDEAL, REAL_ABS_NUM, REAL_ARCH_POW_INV, REAL_LE_LMUL,
        REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_01, REAL_LT_DIV, REAL_LT_IMP_LE,
        REAL_LT_INV, REAL_NOT_LE, REAL_POW_1, REAL_POW_LE, REAL_POW_LE2, REAL_POW_LE_1,
        RING_0, RING_CARRIER_SUBFIELD_GENERATED_SUBSET, RING_HOMOMORPHISM_MUL,
        RING_HOMOMORPHISM_POW, RING_HOMOMORPHISM_RING_OF_NUM, RING_IDEAL_IMP_SUBSET,
        RING_MUL, RING_MUL_RID, RING_MUL_RZERO, RING_MUL_SYM, RING_OF_INT,
        RING_OF_INTEGERS, RING_OF_INTEGERS_SUBSET, RING_OF_NUM, RING_POW, RING_SUB,
        RING_SUB_RZERO, RING_SUM_DELTA, RING_SUM_EQ, RPOW_INJ, RPOW_LE2, RPOW_LT2,
        RPOW_LT_1, RPOW_MONO_LE_EQ, RPOW_MUL, RPOW_ONE, RPOW_POS_LE, RPOW_POW,
        RPOW_RPOW, SUBSET, SUM_LE, SUM_RMUL, VSUM_NORM_LE, complex_embeddings,
        free_basis, infinite_places, .. } := D.core2
  let { FINITE_PLACE, FINITE_PLACES_INFINITE_PLACES_DISJOINT, FINITE_PLACE_IN_PLACES,
        INFINITE_PLACES_SUBSET_PLACES, IN_PLACES,
        NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD, NUMBER_FIELD_DUAL_BASIS,
        PLACES_ABSOLUTE_VALUE, REAL_MUL_LT_INV_ABS_ADD1, REAL_RPOW_EQ_RPOW_IMP,
        finite_place, finite_places, .. } := BNumberFieldPlaces01
  -- @@SCOPE END

  let NUMBER_FIELD_DUAL_BASIS_EXPANSION ← prove
    r"!k:A ring n w w' y.
        number_field k /\
        free_basis (subfield_generated k {},k) I n w /\
        (!j. j < n ==> w' j IN ring_carrier k) /\
        (!i j. i < n /\ j < n
               ==> algebra_trace (subfield_generated k {},k) I
                     (ring_mul k (w i) (w' j)) =
                   if i = j then ring_1 k else ring_0 k) /\
        y IN ring_carrier k
        ==> y = ring_sum k {i | i < n}
                  (\i. ring_mul k
                         (algebra_trace (subfield_generated k {},k) I
                            (ring_mul k (w' i) y))
                         (w i))"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP FREE_BASIS_IN_CARRIER)) THEN FIRST_ASSUM (MP_TAC o ((SPEC (← q r"y:A")) o (CONJUNCT1 o (CONJUNCT2 o (GEN_REWRITE_RULE id [free_basis]))))) THEN ASM_REWRITE_TAC [I_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"c:num->A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"!i. i < n ==> (c:num->A) i IN ring_carrier k") ASSUME_TAC THENL [ASM_SMT_TAC [RING_CARRIER_SUBFIELD_GENERATED_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"!j. j < n
        ==> algebra_trace (subfield_generated k {},k) I
              (ring_mul k ((w':num->A) j) y) = (c:num->A) j") ASSUME_TAC THENL [X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (fun th => GEN_REWRITE_TAC (LAND_CONV o (RAND_CONV o RAND_CONV)) [th]) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"{i:num | i < n}"), (← q r"c:num->A"), (← q r"w:num->A"), (← q r"(w':num->A) j")] NUMBER_FIELD_TRACE_MUL_LINCOMB) THEN ASM_SIMP_TAC [FINITE_NUMSEG_LT, IN_ELIM_THM] THEN DISCH_THEN (fun (_ : thm) => ALL_TAC) THEN TRANS_TAC EQ_TRANS (← q r"ring_sum k {i | i < n} (\i. if i = j then (c:num->A) j
                                  else ring_0 k)") THEN CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"ring_mul k ((w':num->A) j) ((w:num->A) i) =
        ring_mul k (w i) (w' j)") SUBST1_TAC THENL [ASM_MESON_TAC [RING_MUL_SYM], ALL_TAC] THEN ASM_SIMP_TAC [] THEN COND_CASES_TAC THEN ASM_SIMP_TAC [RING_MUL_RID, RING_MUL_RZERO], ASM_SIMP_TAC [RING_SUM_DELTA, IN_ELIM_THM]], ALL_TAC] THEN FIRST_X_ASSUM (fun th => GEN_REWRITE_TAC LAND_CONV [th]) THEN MATCH_MP_TAC RING_SUM_EQ THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN ASM_SIMP_TAC [])

  let NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k (f:A->real).
          number_field k /\
          absolute_value k f /\ ~nonarchimedean_absolute_value k f
          ==> ?s C. &0 < s /\ s <= &1 /\
                    !y d. y IN ring_carrier k /\ &0 <= d /\
                          (!g. g IN complex_embeddings k ==> norm(g y) <= d)
                          ==> f y <= C * d rpow s"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] NUMBER_FIELD_ARCHIMEDEAN_PRIME_SUBFIELD) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"s:real") STRIP_ASSUME_TAC) THEN FIRST_ASSUM (MP_TAC o (MATCH_MP NUMBER_FIELD_DUAL_BASIS)) THEN REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"w:num->A"), (← q r"w':num->A")] THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP FREE_BASIS_IN_CARRIER)) THEN SUBGOAL_THEN (← q r"?g0:A->complex. g0 IN complex_embeddings k") STRIP_ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"k:A ring") INFINITE_PLACES_NONEMPTY) THEN ASM_REWRITE_TAC [infinite_places, IMAGE_EQ_EMPTY] THEN SET_TAC [], ALL_TAC] THEN MAP_EVERY EXISTS_TAC [(← q r"s:real"), (← q r"sum {i | i < n}
         (\i. sum (complex_embeddings k)
                (\g. norm((g:A->complex)((w':num->A) i))) rpow s *
              (f:A->real)((w:num->A) i))")] THEN ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"y:A"), (← q r"d:real")] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"n:num"), (← q r"w:num->A"), (← q r"w':num->A"), (← q r"y:A")] NUMBER_FIELD_DUAL_BASIS_EXPANSION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN ABBREV_TAC (← q r"t = \i. algebra_trace (subfield_generated k {},k) I
                (ring_mul k ((w':num->A) i) y)") THEN SUBGOAL_THEN (← q r"!i. (t:num->A) i IN ring_carrier(subfield_generated k {}) /\
          t i IN ring_carrier k") ASSUME_TAC THENL [EXPAND_TAC "t" THEN MESON_TAC [ALGEBRA_TRACE_NORM_IN_CARRIER, RING_CARRIER_SUBFIELD_GENERATED_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. algebra_trace (subfield_generated k {},k) I
            (ring_mul k ((w':num->A) i) y) = (t:num->A) i") (fun th => REWRITE_TAC [th]) THENL [EXPAND_TAC "t" THEN REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum {i | i < n}
          (\i. (f:A->real)(ring_mul k ((t:num->A) i) ((w:num->A) i)))") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real"), (← q r"\i. ring_mul k ((t:num->A) i) ((w:num->A) i)"), (← q r"{i:num | i < n}")] ABSOLUTE_VALUE_RING_SUM) THEN ASM_SIMP_TAC [FINITE_NUMSEG_LT, IN_ELIM_THM, RING_MUL], ALL_TAC] THEN REWRITE_TAC [(← GSYM SUM_RMUL)] THEN MATCH_MP_TAC SUM_LE THEN REWRITE_TAC [FINITE_NUMSEG_LT, IN_ELIM_THM] THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(w:num->A) i IN ring_carrier k /\ (w':num->A) i IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real"), (← q r"(t:num->A) i"), (← q r"(w:num->A) i")] ABSOLUTE_VALUE_MUL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"(f:A->real)((t:num->A) i) = norm((g0:A->complex)(t i)) rpow s") SUBST1_TAC THENL [ASM_SMT_TAC [], ALL_TAC] THEN ONCE_REWRITE_TAC [(← REAL_ARITH (← q r"(a * b) * c:real = (a * c) * b"))] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC, ASM_SMT_TAC [ABSOLUTE_VALUE_POS]] THEN REWRITE_TAC [(← GSYM RPOW_MUL)] THEN MATCH_MP_TAC RPOW_LE2 THEN REWRITE_TAC [NORM_POS_LE] THEN CONJ_TAC THENL [ALL_TAC, ASM_REAL_ARITH_TAC] THEN EXPAND_TAC "t" THEN SUBGOAL_THEN (← q r"ring_mul k ((w':num->A) i) y IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [RING_MUL], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"g0:A->complex"), (← q r"ring_mul k ((w':num->A) i) y")] NUMBER_FIELD_TRACE_COMPLEX_EMBEDDINGS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [(← GSYM SUM_RMUL)] THEN MATCH_MP_TAC VSUM_NORM_LE THEN CONJ_TAC THENL [ASM_SMT_TAC [FINITE_COMPLEX_EMBEDDINGS], ALL_TAC] THEN X_GEN_TAC (← q r"h:A->complex") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"ring_homomorphism(k,complex_ring) (h:A->complex)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(h:A->complex) IN complex_embeddings k") THEN SIMP_TAC [complex_embeddings, IN_ELIM_THM], ALL_TAC] THEN FIRST_ASSUM (MP_TAC o ((SPECL [(← q r"(w':num->A) i"), (← q r"y:A")]) o (MATCH_MP RING_HOMOMORPHISM_MUL))) THEN ASM_REWRITE_TAC [COMPLEX_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC [NORM_POS_LE])

  let COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM ← prove
    r"!k (g:A->complex) n.
        g IN complex_embeddings k ==> norm(g(ring_of_num k n)) = &n"
    (REWRITE_TAC [complex_embeddings, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM th)])) THEN REWRITE_TAC [COMPLEX_RING_OF_NUM, COMPLEX_NORM_CX, REAL_ABS_NUM])

  let INFINITE_PLACES_POS_LE ← prove
    r"!k (v:A->real) x. v IN infinite_places k ==> &0 <= v x"
    (REWRITE_TAC [infinite_places, IN_IMAGE, LEFT_IMP_EXISTS_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [NORM_POS_LE])

  let INFINITE_PLACES_RING_OF_NUM ← prove
    r"!k (v:A->real) n.
        v IN infinite_places k ==> v(ring_of_num k n) = &n"
    (REWRITE_TAC [infinite_places, IN_IMAGE, LEFT_IMP_EXISTS_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN RULE_ASSUM_TAC (REWRITE_RULE [complex_embeddings, IN_ELIM_THM]) THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM (← CONJUNCT1 th))])) THEN REWRITE_TAC [COMPLEX_RING_OF_NUM, COMPLEX_NORM_CX, REAL_ABS_NUM])

  let INFINITE_PLACES_INEQUIVALENT ← prove
    r"!k (v:A->real) w s.
        v IN infinite_places k /\ w IN infinite_places k /\
        (!x. x IN ring_carrier k ==> w x = v x rpow s)
        ==> w = v"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"s:real = &1") SUBST_ALL_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"ring_of_num k 2:A"))) THEN ASM_SIMP_TAC [RING_OF_NUM, INFINITE_PLACES_RING_OF_NUM] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"&2:real"), (← q r"s:real"), (← q r"&1:real")] RPOW_INJ) THEN REWRITE_TAC [RPOW_POW, REAL_POW_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_MESON_TAC [], ALL_TAC] THEN RULE_ASSUM_TAC (REWRITE_RULE [RPOW_POW, REAL_POW_1]) THEN REPEAT (FIRST_X_ASSUM (MP_TAC o (checkM (fun th => (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); canM (fun z3 => (do let z6 ← (pure z3); let z5 ← (q r"(x:A->real) IN infinite_places (k:A ring)"); let z4 ← (pure []); term_match z4 z5 z6)) z1))))) THEN REWRITE_TAC [infinite_places, IN_IMAGE, LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC (← q r"g:A->complex") THEN DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN X_GEN_TAC (← q r"h:A->complex") THEN DISCH_THEN (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN ring_carrier k") THEN ASM_SIMP_TAC [] THEN RULE_ASSUM_TAC (REWRITE_RULE [complex_embeddings, IN_ELIM_THM, EXTENSIONAL]) THEN ASM_SIMP_TAC [])

  let NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k (f:A->real).
          number_field k /\
          absolute_value k f /\ ~nonarchimedean_absolute_value k f
          ==> ?!v. v IN infinite_places k /\
                   ?s. &0 < s /\ !x. x IN ring_carrier k ==> f x = v x rpow s"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN REWRITE_TAC [EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL [ALL_TAC, MAP_EVERY X_GEN_TAC [(← q r"v1:A->real"), (← q r"v2:A->real")] THEN DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"s1:real") STRIP_ASSUME_TAC)) (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"s2:real") STRIP_ASSUME_TAC))) THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC INFINITE_PLACES_INEQUIVALENT THEN MAP_EVERY EXISTS_TAC [(← q r"k:A ring"), (← q r"s1 / s2:real")] THEN ASM_SIMP_TAC [REAL_LT_DIV] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_RPOW_EQ_RPOW_IMP THEN ASM_SMT_TAC [INFINITE_PLACES_POS_LE]] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"s:real") (X_CHOOSE_THEN (← q r"C:real") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bound"))))) THEN SUBGOAL_THEN (← q r"?a:A. a IN ring_carrier k /\ &1 < (f:A->real) a") STRIP_ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] NONARCHIMEDEAN_ABSOLUTE_VALUE_BOUNDED) THEN ASM_REWRITE_TAC [NOT_FORALL_THM, REAL_NOT_LE] THEN MESON_TAC [RING_OF_INT], ALL_TAC] THEN GEN_REWRITE_TAC id [(← TAUT (← q r"p <=> ~ ~p"))] THEN PURE_REWRITE_TAC [NOT_EXISTS_THM] THEN DISCH_THEN (LABEL_TAC "no") THEN SUBGOAL_THEN (← q r"~((f:A->real) IN infinite_places k)") ASSUME_TAC THENL [DISCH_TAC THEN USE_THEN "no" (MP_TAC o (SPEC (← q r"f:A->real"))) THEN REWRITE_TAC [] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN EXISTS_TAC (← q r"&1:real") THEN REWRITE_TAC [REAL_LT_01, RPOW_POW, REAL_POW_1], ALL_TAC] THEN ABBREV_TAC (← q r"e = min (&1 / &2) (((f:A->real) a - &1) / &2)") THEN SUBGOAL_THEN (← q r"&0 < e /\ e < &1 /\ &1 + e < (f:A->real) a") STRIP_ASSUME_TAC THENL [EXPAND_TAC "e" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"k:A ring"), (← q r"\v:A->real. v"), (← q r"\v:A->real. if v = f then (a:A) else ring_0 k"), (← q r"(f:A->real) INSERT infinite_places k"), (← q r"e:real")] ABSOLUTE_VALUE_WEAK_APPROXIMATION)) THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ASM_SIMP_TAC [FINITE_INSERT, FINITE_INFINITE_PLACES], ALL_TAC] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [FORALL_IN_INSERT] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"a:A") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC (← q r"&1 < (f:A->real)(ring_0 k)") THEN ASM_SIMP_TAC [ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC], X_GEN_TAC (← q r"v:A->real") THEN DISCH_TAC THEN CONJ_TAC THENL [ASM_SMT_TAC [PLACES_ABSOLUTE_VALUE, INFINITE_PLACES_SUBSET_PLACES, SUBSET], ALL_TAC] THEN EXISTS_TAC (← q r"ring_of_num k 2:A") THEN ASM_SIMP_TAC [RING_OF_NUM, INFINITE_PLACES_RING_OF_NUM] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (AP_TERM (← q r"v:A->real"))) THEN ASM_SIMP_TAC [INFINITE_PLACES_RING_OF_NUM] THEN SUBGOAL_THEN (← q r"absolute_value k (v:A->real)") ASSUME_TAC THENL [ASM_SMT_TAC [PLACES_ABSOLUTE_VALUE, INFINITE_PLACES_SUBSET_PLACES, SUBSET], ASM_SIMP_TAC [ABSOLUTE_VALUE_0] THEN REAL_ARITH_TAC]], REWRITE_TAC [IN_INSERT] THEN MAP_EVERY X_GEN_TAC [(← q r"v:A->real"), (← q r"w:A->real")] THEN ASM_CASES_TAC (← q r"v:A->real = f") THEN ASM_CASES_TAC (← q r"w:A->real = f") THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THENL [DISCH_TAC THEN USE_THEN "no" (MP_TAC o (SPEC (← q r"w:A->real"))) THEN REWRITE_TAC [] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN MATCH_MP_TAC ABSOLUTE_VALUE_EQUIVALENT_SYM THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC, DISCH_TAC THEN USE_THEN "no" (MP_TAC o (SPEC (← q r"v:A->real"))) THEN REWRITE_TAC [] THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC, DISCH_THEN (X_CHOOSE_THEN (← q r"c:real") STRIP_ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->real"), (← q r"w:A->real"), (← q r"c:real")] INFINITE_PLACES_INEQUIVALENT) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []], GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC [RING_0], ASM_REWRITE_TAC []], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"x:A") (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN REWRITE_TAC [FORALL_IN_INSERT] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "small")) THEN SUBGOAL_THEN (← q r"!g:A->complex. g IN complex_embeddings k ==> norm(g x) <= e") ASSUME_TAC THENL [X_GEN_TAC (← q r"g:A->complex") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\y:A. norm((g:A->complex) y)) IN infinite_places k") ASSUME_TAC THENL [REWRITE_TAC [infinite_places, IN_IMAGE] THEN EXISTS_TAC (← q r"g:A->complex") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN USE_THEN "small" (MP_TAC o (SPEC (← q r"\y:A. norm((g:A->complex) y)"))) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC, REWRITE_TAC []] THEN COND_CASES_TAC THENL [ASM_SMT_TAC [], ALL_TAC] THEN SIMP_TAC [RING_SUB_RZERO, (← ASSUME (← q r"(x:A) IN ring_carrier k"))] THEN REAL_ARITH_TAC, ALL_TAC] THEN REMOVE_THEN "small" (fun (_ : thm) => ALL_TAC) THEN REMOVE_THEN "no" (fun (_ : thm) => ALL_TAC) THEN SUBGOAL_THEN (← q r"&1 < (f:A->real) x") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real"), (← q r"x:A"), (← q r"ring_sub k x (a:A)")] ABSOLUTE_VALUE_SUB_LE) THEN ASM_SIMP_TAC [RING_SUB] THEN SUBGOAL_THEN (← q r"ring_sub k x (ring_sub k x a) = (a:A)") SUBST1_TAC THENL [MATCH_MP_TAC (← RING_RULE (← q r"ring_sub (r:A ring) x (ring_sub r x a) = a")) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. (f:A->real) x pow m <= C * (e rpow s) pow m") (LABEL_TAC "pow") THENL [X_GEN_TAC (← q r"m:num") THEN REMOVE_THEN "bound" (MP_TAC o (SPECL [(← q r"ring_pow k (x:A) m"), (← q r"(e:real) pow m")])) THEN ASM_SIMP_TAC [RING_POW, ABSOLUTE_VALUE_POW, FIELD_NONTRIVIAL, REAL_POW_LE, REAL_LT_IMP_LE] THEN ANTS_TAC THENL [X_GEN_TAC (← q r"g:A->complex") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"ring_homomorphism(k,complex_ring) (g:A->complex)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(g:A->complex) IN complex_embeddings k") THEN SIMP_TAC [complex_embeddings, IN_ELIM_THM], ALL_TAC] THEN FIRST_ASSUM (fun th => tactic_of do pure (ASM_SIMP_TAC [(← MATCH_MP RING_HOMOMORPHISM_POW th)])) THEN REWRITE_TAC [COMPLEX_RING_POW, COMPLEX_NORM_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC [NORM_POS_LE], MATCH_MP_TAC (← REAL_ARITH (← q r"b = c ==> a <= b ==> a <= (c:real)")) THEN AP_TERM_TAC THEN REWRITE_TAC [(← GSYM RPOW_POW)] THEN ASM_SIMP_TAC [RPOW_RPOW, RPOW_POS_LE, REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"(e:real) rpow s"), (← q r"inv(abs C + &1)")] REAL_ARCH_POW_INV) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM (← SPEC (← q r"s:real") RPOW_ONE))] THEN MATCH_MP_TAC RPOW_LT2 THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"m:num")) THEN REMOVE_THEN "pow" (MP_TAC o (SPEC (← q r"m:num"))) THEN MP_TAC (← SPECL [(← q r"m:num"), (← q r"(f:A->real) x")] REAL_POW_LE_1) THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN MP_TAC (← ISPECL [(← q r"C:real"), (← q r"((e:real) rpow s) pow m")] REAL_MUL_LT_INV_ABS_ADD1) THEN ASM_SIMP_TAC [REAL_POW_LE, RPOW_POS_LE, REAL_LT_IMP_LE] THEN REAL_ARITH_TAC)

  let NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k (f:A->real).
          number_field k /\
          absolute_value k f /\ ~nonarchimedean_absolute_value k f
          ==> ?g s. g IN complex_embeddings k /\ &0 < s /\ s <= &1 /\
                    (!x. x IN ring_carrier k ==> f x = norm(g x) rpow s) /\
                    !h t. h IN complex_embeddings k /\ &0 < t /\
                          (!x. x IN ring_carrier k ==> f x = norm(h x) rpow t)
                          ==> t = s /\
                              (h = g \/
                               h = RESTRICTION (ring_carrier k) (cnj o g))"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!h t. (h:A->complex) IN complex_embeddings k /\
            (!x. x IN ring_carrier k ==> (f:A->real) x = norm(h x) rpow t)
            ==> f(ring_of_num k 2) = &2 rpow t") (LABEL_TAC "two") THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC [RING_OF_NUM, COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT) THEN ASM_REWRITE_TAC [EXISTS_UNIQUE_THM] THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "uniq")) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"v:A->real") (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN (← q r"s:real") STRIP_ASSUME_TAC))) THEN REWRITE_TAC [infinite_places, IN_IMAGE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"g:A->complex") (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN RULE_ASSUM_TAC BETA_RULE THEN MAP_EVERY EXISTS_TAC [(← q r"g:A->complex"), (← q r"s:real")] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [USE_THEN "two" (MP_TAC o (SPECL [(← q r"g:A->complex"), (← q r"s:real")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real"), (← q r"2")] ABSOLUTE_VALUE_RING_OF_NUM_LE) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"s:real"), (← q r"&1:real"), (← q r"&2:real")] RPOW_MONO_LE_EQ) THEN REWRITE_TAC [RPOW_POW, REAL_POW_1] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN MESON_TAC [], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"h:A->complex"), (← q r"t:real")] THEN STRIP_TAC THEN CONJ_TAC THENL [USE_THEN "two" (MP_TAC o (SPECL [(← q r"h:A->complex"), (← q r"t:real")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN USE_THEN "two" (MP_TAC o (SPECL [(← q r"g:A->complex"), (← q r"s:real")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN SUBST1_TAC] THEN SIMP_TAC [RPOW_INJ, (← REAL_ARITH (← q r"&0 < &2:real"))] THEN REAL_ARITH_TAC, ALL_TAC] THEN USE_THEN "uniq" (MP_TAC o (SPECL [(← q r"\x:A. norm((h:A->complex) x)"), (← q r"\x:A. norm((g:A->complex) x)")])) THEN ANTS_TAC THENL [REWRITE_TAC [infinite_places, IN_IMAGE] THEN CONJ_TAC THEN CONJ_TAC THENL [EXISTS_TAC (← q r"h:A->complex") THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"t:real") THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"g:A->complex") THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"s:real") THEN ASM_REWRITE_TAC []], ASM_SIMP_TAC [COMPLEX_EMBEDDINGS_NORM_FUN_EQ]])

  let FINITE_PLACE_RING_OF_NUM ← prove
    r"!k (P:A->bool) n.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> &0 <= finite_place k P (ring_of_num k n) /\
            finite_place k P (ring_of_num k n) <= &1"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP FINITE_PLACE)) THEN STRIP_TAC THEN ASM_SIMP_TAC [NONARCHIMEDEAN_ABSOLUTE_VALUE_RING_OF_NUM] THEN MATCH_MP_TAC ABSOLUTE_VALUE_POS THEN EXISTS_TAC (← q r"k:A ring") THEN ASM_SIMP_TAC [NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE, RING_OF_NUM])

  let FINITE_PLACE_NONTRIVIAL ← prove
    r"!k (P:A->bool).
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
        ==> ?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                ~(finite_place k P x = &1)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?x:A. x IN P /\ ~(x = ring_0 k)") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (ASSUME_TAC o (MATCH_MP PRIME_IMP_RING_IDEAL)) THEN FIRST_ASSUM (MP_TAC o (MATCH_MP IN_RING_IDEAL_0)) THEN REWRITE_TAC [RING_OF_INTEGERS] THEN UNDISCH_TAC (← q r"~(P:A->bool = {ring_0 k})") THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier(ring_of_integers k)") ASSUME_TAC THENL [ASM_MESON_TAC [RING_IDEAL_IMP_SUBSET, PRIME_IMP_RING_IDEAL, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool")] FINITE_PLACE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"x:A")) o (CONJUNCT1 o (CONJUNCT2 o (CONJUNCT2 o CONJUNCT2))))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool"), (← q r"x:A")] NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC)

  let FINITE_PLACE_INEQUIVALENT ← prove
    r"!k (P:A->bool) Q s.
        number_field k /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        prime_ideal (ring_of_integers k) Q /\ ~(Q = {ring_0 k}) /\
        &0 < s /\
        (!x. x IN ring_carrier k
             ==> finite_place k Q x = finite_place k P x rpow s)
        ==> Q = P"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"finite_place k (Q:A->bool)")] NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT) THEN ANTS_TAC THENL [ASM_SIMP_TAC [FINITE_PLACE, FINITE_PLACE_NONTRIVIAL], ALL_TAC] THEN REWRITE_TAC [EXISTS_UNIQUE_THM] THEN DISCH_THEN (MATCH_MP_TAC o CONJUNCT2) THEN RULE_ASSUM_TAC (REWRITE_RULE [finite_place]) THEN REWRITE_TAC [finite_place] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"&1:real") THEN REWRITE_TAC [REAL_LT_01, RPOW_POW, REAL_POW_1], EXISTS_TAC (← q r"s:real") THEN ASM_REWRITE_TAC []])

  let PLACES_INEQUIVALENT ← prove
    r"!k (v:A->real) w s.
        number_field k /\ v IN places k /\ w IN places k /\ &0 < s /\
        (!x. x IN ring_carrier k ==> w x = v x rpow s)
        ==> w = v"
    (REPEAT GEN_TAC THEN REWRITE_TAC [IN_PLACES] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "v") (CONJUNCTS_THEN2 (LABEL_TAC "w") STRIP_ASSUME_TAC))) THEN REMOVE_THEN "v" (DISJ_CASES_THEN2 (X_CHOOSE_THEN (← q r"P:A->bool") STRIP_ASSUME_TAC) ASSUME_TAC) THEN REMOVE_THEN "w" (DISJ_CASES_THEN2 (X_CHOOSE_THEN (← q r"Q:A->bool") STRIP_ASSUME_TAC) ASSUME_TAC) THEN REPEAT (FIRST_X_ASSUM (SUBST_ALL_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (do let z4 ← (pure z1); pure (concl z4)); liftExcept (lhs z3)); pure (is_var z2)))))) THENL [AP_TERM_TAC THEN MATCH_MP_TAC FINITE_PLACE_INEQUIVALENT THEN MAP_EVERY EXISTS_TAC [(← q r"k:A ring"), (← q r"s:real")] THEN ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"ring_of_num k 2:A"))) THEN ASM_SIMP_TAC [RING_OF_NUM, INFINITE_PLACES_RING_OF_NUM] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool"), (← q r"2")] FINITE_PLACE_RING_OF_NUM) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"finite_place k (P:A->bool) (ring_of_num k 2)"), (← q r"&1:real"), (← q r"s:real")] RPOW_LE2) THEN ASM_SIMP_TAC [RPOW_ONE, REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"ring_of_num k 2:A"))) THEN ASM_SIMP_TAC [RING_OF_NUM, INFINITE_PLACES_RING_OF_NUM] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"Q:A->bool"), (← q r"2")] FINITE_PLACE_RING_OF_NUM) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"&2:real"), (← q r"s:real")] RPOW_LT_1) THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC INFINITE_PLACES_INEQUIVALENT THEN MAP_EVERY EXISTS_TAC [(← q r"k:A ring"), (← q r"s:real")] THEN ASM_REWRITE_TAC []])

  let PLACES_NONTRIVIAL ← prove
    r"!k (v:A->real).
        number_field k /\ v IN places k
        ==> ?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\ ~(v x = &1)"
    (REWRITE_TAC [IN_PLACES] THEN REPEAT STRIP_TAC THENL [ASM_SMT_TAC [FINITE_PLACE_NONTRIVIAL], ALL_TAC] THEN EXISTS_TAC (← q r"ring_of_num k 2:A") THEN ASM_SIMP_TAC [RING_OF_NUM, INFINITE_PLACES_RING_OF_NUM] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (AP_TERM (← q r"v:A->real"))) THEN SUBGOAL_THEN (← q r"absolute_value k (v:A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [PLACES_ABSOLUTE_VALUE, INFINITE_PLACES_SUBSET_PLACES, SUBSET], ASM_SIMP_TAC [ABSOLUTE_VALUE_0, INFINITE_PLACES_RING_OF_NUM] THEN REAL_ARITH_TAC])

  let PLACES_NONARCHIMEDEAN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k (v:A->real).
          number_field k /\ v IN places k
          ==> (nonarchimedean_absolute_value k v <=> v IN finite_places k)"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN FIRST_X_ASSUM (DISJ_CASES_TAC o (GEN_REWRITE_RULE id [IN_PLACES])) THENL [FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"P:A->bool") STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC [FINITE_PLACE] THEN REWRITE_TAC [finite_places] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC [IN_ELIM_THM], MP_TAC (← ISPEC (← q r"k:A ring") FINITE_PLACES_INFINITE_PLACES_DISJOINT) THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(v:A->real) IN infinite_places k") THEN REWRITE_TAC [infinite_places, IN_IMAGE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"g:A->complex") STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC [COMPLEX_EMBEDDINGS_ABSOLUTE_VALUE_ARCHIMEDEAN] THEN REWRITE_TAC [(← GSYM infinite_places)] THEN MATCH_MP_TAC (← SET_RULE (← q r"(x:B) IN t ==> DISJOINT s t ==> ~(x IN s)")) THEN REWRITE_TAC [infinite_places, IN_IMAGE] THEN EXISTS_TAC (← q r"g:A->complex") THEN ASM_REWRITE_TAC []])

  let NUMBER_FIELD_ABSOLUTE_VALUE_PLACE ← prove
    r"!k (f:A->real).
        number_field k /\ absolute_value k f /\
        (?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\ ~(f x = &1))
        ==> ?!v. v IN places k /\
                 ?s. &0 < s /\ !x. x IN ring_carrier k ==> f x = v x rpow s"
    (REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN REWRITE_TAC [EXISTS_UNIQUE_THM] THEN CONJ_TAC THENL [ASM_CASES_TAC (← q r"nonarchimedean_absolute_value k (f:A->real)") THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] NUMBER_FIELD_NONARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN ((X_CHOOSE_THEN (← q r"P:A->bool") STRIP_ASSUME_TAC) o (CONJUNCT1 o (GEN_REWRITE_RULE id [EXISTS_UNIQUE_THM]))) THEN EXISTS_TAC (← q r"finite_place k (P:A->bool)") THEN ASM_SIMP_TAC [FINITE_PLACE_IN_PLACES] THEN EXISTS_TAC (← q r"s:real") THEN ASM_REWRITE_TAC [finite_place], MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"f:A->real")] NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (CONJUNCT1 o (GEN_REWRITE_RULE id [EXISTS_UNIQUE_THM]))) THEN MESON_TAC [INFINITE_PLACES_SUBSET_PLACES, SUBSET]], MAP_EVERY X_GEN_TAC [(← q r"v1:A->real"), (← q r"v2:A->real")] THEN DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"s1:real") STRIP_ASSUME_TAC)) (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"s2:real") STRIP_ASSUME_TAC))) THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC PLACES_INEQUIVALENT THEN MAP_EVERY EXISTS_TAC [(← q r"k:A ring"), (← q r"s1 / s2:real")] THEN ASM_SIMP_TAC [REAL_LT_DIV] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_RPOW_EQ_RPOW_IMP THEN ASM_SMT_TAC [ABSOLUTE_VALUE_POS, PLACES_ABSOLUTE_VALUE]])

  let NUMBER_FIELD_WEAK_APPROXIMATION_PLACES ← prove
    r"!k (s:(A->real)->bool) a e.
        number_field k /\ FINITE s /\ s SUBSET places k /\
        (!v. v IN s ==> a v IN ring_carrier k) /\ &0 < e
        ==> ?x. x IN ring_carrier k /\
                !v. v IN s ==> v(ring_sub k x (a v)) < e"
    (REPEAT STRIP_TAC THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"k:A ring"), (← q r"\v:A->real. v"), (← q r"a:(A->real)->A"), (← q r"s:(A->real)->bool"), (← q r"e:real")] ABSOLUTE_VALUE_WEAK_APPROXIMATION)) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [NUMBER_FIELD_IMP_FIELD] THEN CONJ_TAC THENL [ASM_SMT_TAC [PLACES_ABSOLUTE_VALUE, PLACES_NONTRIVIAL, SUBSET], MAP_EVERY X_GEN_TAC [(← q r"v:A->real"), (← q r"w:A->real")] THEN STRIP_TAC THEN DISCH_THEN (X_CHOOSE_THEN (← q r"c:real") STRIP_ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->real"), (← q r"w:A->real"), (← q r"c:real")] PLACES_INEQUIVALENT) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SUBSET]])

  -- @@RETURN BEGIN
  return { NUMBER_FIELD_DUAL_BASIS_EXPANSION,
           NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_BOUND,
           COMPLEX_EMBEDDINGS_NORM_RING_OF_NUM, INFINITE_PLACES_POS_LE,
           INFINITE_PLACES_RING_OF_NUM, INFINITE_PLACES_INEQUIVALENT,
           NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE_EQUIVALENT,
           NUMBER_FIELD_ARCHIMEDEAN_ABSOLUTE_VALUE, FINITE_PLACE_RING_OF_NUM,
           FINITE_PLACE_NONTRIVIAL, FINITE_PLACE_INEQUIVALENT, PLACES_INEQUIVALENT,
           PLACES_NONTRIVIAL, PLACES_NONARCHIMEDEAN, NUMBER_FIELD_ABSOLUTE_VALUE_PLACE,
           NUMBER_FIELD_WEAK_APPROXIMATION_PLACES }
  -- @@RETURN END

end HolANT.NumberFieldPlaces

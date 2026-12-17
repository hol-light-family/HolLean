/- ========================================================================= -/
/- ANT: The Frobenius density theorem with a congruence condition: f       -/
/- ========================================================================= -/
/- File: HolANT/FrobeniusCongruence.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `ANT/frobenius_congruence.ml` (078839e), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/ant/ml2lean.py (disclosed; the user agreed to a converter for ANT/,
  2026-11-11) and checked against the .ml (quotations and tokens) and by
  tools/antfrobeniuscongruencediff; the rest is by hand.  Its `needs` closure is
  Library/wo.ml, Library/card.ml, Library/matroids.ml, Library/binomial.ml, Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/ringtheory.ml, Library/permutations.ml, Library/ring_det.ml, Library/fieldtheory.ml, Library/frag.ml, Library/grouptheory.ml, Library/symmetric_group.ml, Library/galois.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Multivariate/metric.ml, Multivariate/homology.ml, Multivariate/vectors.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Library/isum.ml, ANT/algmisc.ml, ANT/ideal_arith.ml, ANT/integral.ml, ANT/dedekind.ml, ANT/dedekind_struct.ml, ANT/ideal_norm.ml, ANT/zlattice.ml, ANT/numfield.ml, ANT/ring_of_integers.ml, ANT/norm_index.ml, ANT/classgroup.ml, ANT/prime_split.ml, ANT/dedekind_local.ml, ANT/dedekind_valuation.ml, ANT/discriminant.ml, ANT/trace_form.ml, ANT/relative_split.ml, ANT/finite_field_trace.ml, ANT/ramification.ml, ANT/relative_degree.ml, ANT/splitting_types.ml, Library/ring_groups.ml, Library/finite_fields.ml, ANT/decomposition.ml, ANT/nf_valuation.ml, ANT/nf_decomposition.ml, ANT/decomposition_field.ml, ANT/integrality.ml, ANT/fingen_group.ml, Multivariate/moretop.ml, Multivariate/cauchy.ml, Multivariate/complex_ring.ml, Multivariate/complex_field.ml, ANT/complex_embeddings.ml, ANT/power_basis.ml, ANT/infinite_places.ml, ANT/dedekind_zeta.ml, ANT/frobenius_density.ml, Library/integer.ml, Library/multiplicative.ml, Library/primitive.ml, Library/modmul_group.ml, Library/cyclotomic.ml, ANT/dedekind_kummer.ml, ANT/cyclotomic_poly.ml, ANT/cyclotomic_field.ml, ANT/cyclotomic_galois.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionANT.FrobeniusCongruence fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left; where a proof applies rules that print or use
  counters (MESON, ARITH_RULE, ...) they are bound first, in OCaml's order.
-/

import HolANT.Prelude
import HolLibrary.Wo
import HolLibrary.Card
import HolLibrary.Matroids
import HolLibrary.Binomial
import HolLibrary.Iter
import HolLibrary.Prime
import HolLibrary.Pocklington
import HolLibrary.RingTheory
import HolLibrary.Permutations
import HolLibrary.RingDet
import HolLibrary.FieldTheory
import HolLibrary.Frag
import HolLibrary.GroupTheory
import HolLibrary.SymmetricGroup
import HolLibrary.Galois
import HolLibrary.Products
import HolLibrary.Floor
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
import HolLibrary.Isum
import HolANT.Algmisc
import HolANT.IdealArith
import HolANT.Integral
import HolANT.Dedekind
import HolANT.DedekindStruct
import HolANT.IdealNorm
import HolANT.Zlattice
import HolANT.Numfield
import HolANT.RingOfIntegers
import HolANT.NormIndex
import HolANT.Classgroup
import HolANT.PrimeSplit
import HolANT.DedekindLocal
import HolANT.DedekindValuation
import HolANT.Discriminant
import HolANT.TraceForm
import HolANT.RelativeSplit
import HolANT.FiniteFieldTrace
import HolANT.Ramification
import HolANT.RelativeDegree
import HolANT.SplittingTypes
import HolLibrary.RingGroups
import HolLibrary.FiniteFields
import HolANT.Decomposition
import HolANT.NfValuation
import HolANT.NfDecomposition
import HolANT.DecompositionField
import HolANT.Integrality
import HolANT.FingenGroup
import HolMultiLib.MoreTop
import HolMultiLib.Cauchy
import HolMultiLib.ComplexRing
import HolMultiLib.ComplexField
import HolANT.ComplexEmbeddings
import HolANT.PowerBasis
import HolANT.InfinitePlaces
import HolANT.DedekindZeta
import HolANT.FrobeniusDensity
import HolLibrary.Integer
import HolLibrary.Multiplicative
import HolLibrary.Primitive
import HolLibrary.ModmulGroup
import HolLibrary.Cyclotomic
import HolANT.DedekindKummer
import HolANT.CyclotomicPoly
import HolANT.CyclotomicField
import HolANT.CyclotomicGalois

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolANT.Prelude
open HolANT.Algmisc
open HolANT.IdealArith
open HolANT.Integral
open HolANT.Dedekind
open HolANT.DedekindStruct
open HolANT.IdealNorm
open HolANT.Zlattice
open HolANT.Numfield
open HolANT.RingOfIntegers
open HolANT.NormIndex
open HolANT.Classgroup
open HolANT.PrimeSplit
open HolANT.DedekindLocal
open HolANT.DedekindValuation
open HolANT.Discriminant
open HolANT.TraceForm
open HolANT.RelativeSplit
open HolANT.FiniteFieldTrace
open HolANT.Ramification
open HolANT.RelativeDegree
open HolANT.SplittingTypes
open HolANT.Decomposition
open HolANT.NfValuation
open HolANT.NfDecomposition
open HolANT.DecompositionField
open HolANT.Integrality
open HolANT.FingenGroup
open HolANT.ComplexEmbeddings
open HolANT.PowerBasis
open HolANT.InfinitePlaces
open HolANT.DedekindZeta
open HolANT.FrobeniusDensity
open HolANT.DedekindKummer
open HolANT.CyclotomicPoly
open HolANT.CyclotomicField
open HolANT.CyclotomicGalois

namespace HolANT.FrobeniusCongruence

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD
   ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY
   ALGEBRAIC_IMP_FIELD_EXTENSION CONJ_ASSOC CONTRAPOS_THM
   CYCLOTOMIC_FIELD_GALOIS_GROUP_EXISTS DECOMPOSITION_GROUP
   DECOMPOSITION_GROUP_FROBENIUS_EXISTS DERIVED_SUBGROUP_EPIMORPHIC_IMAGE
   DIVIDES_ZERO EMPTY_SUBSET EXISTS_ALGEBRAIC_CLOSURE EXP_2 EXTENSION
   FIELD_IMP_INTEGRAL_DOMAIN FIELD_IMP_NONTRIVIAL_RING
   FIELD_RING_HOMOMORPHISM_MONOMORPHISM FINITE_IMAGE FINITE_SUBSET
   FORALL_IN_IMAGE FUN_EQ_THM GALOIS_EXTENSION_ADJOIN_ROOT_OF_UNITY GALOIS_GROUP
   GALOIS_GROUP_COMMUTE_ROOT_OF_UNITY GALOIS_GROUP_COMPOSE
   GALOIS_GROUP_DERIVED_SUBGROUP_ROOT_OF_UNITY GALOIS_GROUP_EQ_OVERFIELD
   GALOIS_GROUP_EXTEND_HOMOMORPHISM GALOIS_GROUP_FIXED_FIELD GALOIS_GROUP_FIXES
   GALOIS_GROUP_IMAGE_NORMAL_INTERMEDIATE GALOIS_GROUP_INVERSE
   GALOIS_GROUP_IN_CARRIER GALOIS_GROUP_PERMUTES GALOIS_GROUP_RESTRICT
   GALOIS_GROUP_RESTRICTION_OVERFIELD GALOIS_GROUP_RESTRICT_OVERFIELD
   GALOIS_GROUP_RING_HOMOMORPHISM GALOIS_GROUP_RING_OF_INTEGERS
   GALOIS_IMP_FIELD_EXTENSION GALOIS_IMP_NORMAL_EXTENSION
   GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET GROUP_HOMOMORPHISM_MUL
   GROUP_HOMOMORPHISM_OF_CONJUGATION GROUP_ID GROUP_INV GROUP_MUL
   IDEAL_NORM_RESIDUE_IMAGE IMAGE_CLAUSES IMAGE_SUBSET IMAGE_o IMP_CONJ
   IMP_CONJ_ALT INFINITE INFINITE_DIFF_FINITE INFINITE_SUPERSET
   INTEGRAL_DOMAIN_RING_OF_INTEGERS INT_ABS_NUM INT_OF_NUM_EQ IN_DIFF
   IN_ELIM_THM IN_GALOIS_GROUP IN_GALOIS_GROUP_INTERMEDIATE IN_IMAGE IN_INSERT
   IN_SING I_O_ID I_THM LEFT_IMP_EXISTS_THM MONO_EXISTS MULT_EQ_1 MULT_SYM
   NUMBER_FIELD_FINITE_EXTENSION NUMBER_FIELD_FROBENIUS_ELEMENT
   NUMBER_FIELD_FROBENIUS_INFINITE NUMBER_FIELD_GALOIS_SPLITTING_TYPES
   NUMBER_FIELD_HOMOMORPHIC_PREIMAGE NUMBER_FIELD_IMP_FIELD
   NUMBER_FIELD_PRIME_IDEAL_ABOVE : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (NUMBER_FIELD_PRIME_SUBFIELD NUMBER_FIELD_RAMIFICATION_INDEX_TOWER
   NUMBER_FIELD_SUBFIELD_GENERATED NUMBER_FIELD_TOWER_LAW
   NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP NUMBER_FIELD_VALUATION_FINITE
   NUMBER_FIELD_VALUATION_PRIME_IDEAL NUM_OF_INT_OF_NUM PERMUTES_INVERSES
   PRIME_0 PRIME_IDEAL_HOMOMORPHIC_PREIMAGE PRIME_IMP_RING_IDEAL
   PRIME_SUBFIELD_IDEAL_NORM_INTEGER PRIME_SUBFIELD_MONOMORPHIC_IMAGE
   RING_CHAR_EQ_0 RING_CHAR_MONOMORPHIC_IMAGE RING_HOMOMORPHISM_1
   RING_HOMOMORPHISM_COMPOSE RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ
   RING_HOMOMORPHISM_IN_CARRIER RING_HOMOMORPHISM_POW
   RING_HOMOMORPHISM_RING_OF_INTEGERS RING_HOMOMORPHISM_RING_OF_NUM
   RING_HOMOMORPHISM_SUB RING_IDEAL_IMP_SUBSET RING_ISOMORPHISM
   RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE RING_MONOMORPHISM_IMP_HOMOMORPHISM
   RING_OF_INTEGERS RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL
   RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL RING_OF_INTEGERS_SUBRING
   RING_OF_INTEGERS_SUBSET RING_OF_INT_IN_RING_OF_INTEGERS RING_OF_INT_OF_NUM
   RING_OF_NUM RING_ORDER_SUBFIELD_GENERATED RING_POW RING_POW_1 RING_POW_EQ_GEN
   RING_POW_MUL RING_POW_ONE RING_POW_POW RING_POW_RING_ORDER
   RING_POW_SUBFIELD_GENERATED RING_SUB ROOTS_OF_UNITY_EQ_MOD_IDEAL
   ROOTS_OF_UNITY_RING_ORDER ROOT_OF_UNITY_IN_RING_OF_INTEGERS SING_SUBSET
   SPLITTING_TYPES_PRIME_SUBFIELD SUBFIELD_GENERATED
   SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED SUBFIELD_GENERATED_IDEMPOT_GEN
   SUBFIELD_GENERATED_INC_GEN SUBFIELD_GENERATED_MINIMAL SUBFIELD_GENERATED_MONO
   SUBFIELD_OF_HOMOMORPHIC_EQUALITIES SUBFIELD_SUBFIELD_GENERATED
   SUBGROUP_DERIVED_SUBGROUP SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE
   SUBGROUP_GENERATED_INC SUBGROUP_GENERATED_MINIMAL SUBGROUP_OF_IMP_SUBSET
   SUBSET SUBSET_CARRIER_SUBFIELD_GENERATED SUBSET_TRANS
   UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED algebraic_closure field_extension
   frobenius_element group_conjugation group_homomorphism number_field o_THM
   ring_homomorphism subgroup_of weakly_unramified : thm)
  deriving Inhabited

/-- What frobenius_congruence.ml uses from Session besides theorems. -/
structure FrobeniusCongruenceDeps where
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
/- frobenius_congruence.ml phrases from line 104 to 540                   -/
/- ---------------------------------------------------------------------- -/

structure FrobeniusCongruence01 where
  -- @@FIELDS
  NUMBER_FIELD_FROBENIUS_ROOT_OF_UNITY : thm
  NUMBER_FIELD_FROBENIUS_ELEMENT_OVERFIELD : thm
  NUMBER_FIELD_FROBENIUS_INFINITE_ROOT_OF_UNITY : thm
  NUMBER_FIELD_FROBENIUS_CONGRUENCE : thm
  NUMBER_FIELD_FROBENIUS_CONGRUENCE_OVERFIELD : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFrobeniusCongruence01 [HolBase] (D : FrobeniusCongruenceDeps) :
    ExceptT String IO FrobeniusCongruence01 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, INT_ARITH_TAC, MESON_TAC, SET_RULE, SET_TAC, TAUT, .. } := D
  let { CONJ_ASSOC, DECOMPOSITION_GROUP, DECOMPOSITION_GROUP_FROBENIUS_EXISTS, EXP_2,
        FIELD_IMP_INTEGRAL_DOMAIN, FINITE_SUBSET, FORALL_IN_IMAGE,
        GALOIS_EXTENSION_ADJOIN_ROOT_OF_UNITY, GALOIS_GROUP,
        GALOIS_GROUP_COMMUTE_ROOT_OF_UNITY, GALOIS_GROUP_EQ_OVERFIELD,
        GALOIS_GROUP_IMAGE_NORMAL_INTERMEDIATE, GALOIS_GROUP_INVERSE,
        GALOIS_GROUP_PERMUTES, GALOIS_GROUP_RESTRICT,
        GALOIS_GROUP_RESTRICTION_OVERFIELD, GALOIS_GROUP_RESTRICT_OVERFIELD,
        GALOIS_GROUP_RING_HOMOMORPHISM, GALOIS_GROUP_RING_OF_INTEGERS,
        GALOIS_IMP_FIELD_EXTENSION, GALOIS_IMP_NORMAL_EXTENSION,
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET, GROUP_HOMOMORPHISM_OF_CONJUGATION,
        GROUP_ID, GROUP_INV, GROUP_MUL, IDEAL_NORM_RESIDUE_IMAGE, IMAGE_CLAUSES,
        IMAGE_SUBSET, IMAGE_o, IMP_CONJ, IMP_CONJ_ALT, INFINITE_DIFF_FINITE,
        INFINITE_SUPERSET, INTEGRAL_DOMAIN_RING_OF_INTEGERS, IN_DIFF, IN_ELIM_THM,
        IN_GALOIS_GROUP, IN_IMAGE, IN_INSERT, IN_SING, I_THM, MULT_EQ_1, MULT_SYM,
        NUMBER_FIELD_FINITE_EXTENSION, NUMBER_FIELD_FROBENIUS_ELEMENT,
        NUMBER_FIELD_FROBENIUS_INFINITE, NUMBER_FIELD_GALOIS_SPLITTING_TYPES,
        NUMBER_FIELD_HOMOMORPHIC_PREIMAGE, NUMBER_FIELD_IMP_FIELD,
        NUMBER_FIELD_PRIME_IDEAL_ABOVE, .. } := D.core1
  let { NUMBER_FIELD_RAMIFICATION_INDEX_TOWER, NUMBER_FIELD_TOWER_LAW,
        NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP, NUMBER_FIELD_VALUATION_FINITE,
        NUMBER_FIELD_VALUATION_PRIME_IDEAL, PERMUTES_INVERSES,
        PRIME_IDEAL_HOMOMORPHIC_PREIMAGE, PRIME_IMP_RING_IDEAL, RING_CHAR_EQ_0,
        RING_HOMOMORPHISM_1, RING_HOMOMORPHISM_COMPOSE,
        RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ, RING_HOMOMORPHISM_IN_CARRIER,
        RING_HOMOMORPHISM_POW, RING_HOMOMORPHISM_RING_OF_INTEGERS,
        RING_HOMOMORPHISM_RING_OF_NUM, RING_HOMOMORPHISM_SUB, RING_IDEAL_IMP_SUBSET,
        RING_MONOMORPHISM_IMP_HOMOMORPHISM, RING_OF_INTEGERS, RING_OF_INTEGERS_SUBRING,
        RING_OF_INTEGERS_SUBSET, RING_OF_INT_IN_RING_OF_INTEGERS, RING_OF_INT_OF_NUM,
        RING_OF_NUM, RING_ORDER_SUBFIELD_GENERATED, RING_POW, RING_POW_1,
        RING_POW_EQ_GEN, RING_POW_MUL, RING_POW_ONE, RING_POW_POW, RING_POW_RING_ORDER,
        RING_POW_SUBFIELD_GENERATED, RING_SUB, ROOTS_OF_UNITY_EQ_MOD_IDEAL,
        ROOT_OF_UNITY_IN_RING_OF_INTEGERS, SING_SUBSET,
        SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED, SUBFIELD_GENERATED_INC_GEN,
        SUBFIELD_SUBFIELD_GENERATED, SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE,
        SUBGROUP_GENERATED_INC, SUBGROUP_GENERATED_MINIMAL, SUBSET,
        SUBSET_CARRIER_SUBFIELD_GENERATED, SUBSET_TRANS,
        UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED, field_extension, frobenius_element,
        group_conjugation, group_homomorphism, number_field, o_THM, ring_homomorphism,
        subgroup_of, weakly_unramified, .. } := D.core2
  -- @@SCOPE END

  let NUMBER_FIELD_FROBENIUS_ROOT_OF_UNITY ← prove
    r"!(h:A->B) k l p Q z n.
        number_field l /\ galois_extension(k,l) h /\
        prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
        prime_ideal (ring_of_integers l) Q /\ IMAGE h p SUBSET Q /\
        z IN ring_carrier l /\ ~(n = 0) /\ ring_pow l z n = ring_1 l /\
        ~(ring_of_num k n IN p)
        ==> frobenius_element (k,l) h (ring_of_integers l) Q z =
            ring_pow l z (ideal_norm (ring_of_integers k) p)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"field k /\ ring_homomorphism(k,l) (h:A->B)") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (MATCH_MP GALOIS_IMP_FIELD_EXTENSION)) THEN SIMP_TAC [field_extension, RING_MONOMORPHISM_IMP_HOMOMORPHISM], ALL_TAC] THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"l:B ring"), (← q r"h:A->B")] NUMBER_FIELD_TOWER_LAW) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ASSUME_TAC o CONJUNCT1) THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"p:A->bool"), (← q r"Q:B->bool")] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q IN
    group_carrier(galois_group(k,l) h) /\
    !x. x IN ring_carrier(ring_of_integers l)
        ==> ring_sub l (frobenius_element (k,l) h (ring_of_integers l) Q x)
                       (ring_pow l x (ideal_norm (ring_of_integers k) p))
            IN Q") MP_TAC THENL [MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"p:A->bool"), (← q r"Q:B->bool")] IDEAL_NORM_RESIDUE_IMAGE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"ring_of_integers l:B ring"), (← q r"Q:B->bool")] DECOMPOSITION_GROUP_FROBENIUS_EXISTS) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS_SUBRING] THEN ANTS_TAC THENL [MESON_TAC [GALOIS_GROUP_RING_OF_INTEGERS], ALL_TAC] THEN REWRITE_TAC [DECOMPOSITION_GROUP, IN_ELIM_THM, (← GSYM CONJ_ASSOC)] THEN DISCH_THEN (MP_TAC o SELECT_RULE) THEN REWRITE_TAC [(← GSYM frobenius_element)] THEN SIMP_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"w = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"ring_homomorphism(l,l) (w:B->B)") ASSUME_TAC THENL [FIRST_ASSUM (MATCH_ACCEPT_TAC o (MATCH_MP GALOIS_GROUP_RING_HOMOMORPHISM)), ALL_TAC] THEN SUBGOAL_THEN (← q r"(z:B) IN ring_carrier(ring_of_integers l)") ASSUME_TAC THENL [MATCH_MP_TAC ROOT_OF_UNITY_IN_RING_OF_INTEGERS THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"ring_of_integers l:B ring"), (← q r"Q:B->bool"), (← q r"n:num"), (← q r"(w:B->B) z"), (← q r"ring_pow l (z:B)
                   (ideal_norm (ring_of_integers (k:A ring)) p)")] ROOTS_OF_UNITY_EQ_MOD_IDEAL) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_RING_OF_INTEGERS, RING_OF_INTEGERS, PRIME_IMP_RING_IDEAL] THEN REPEAT CONJ_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~(ring_of_num k n IN (p:A->bool))") THEN REWRITE_TAC [] THEN FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do if ← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); pure (is_eq z1)) then (do let z6 ← (q r"p:A->bool"); let z5 ← (do let z3 ← (do let z4 ← (pure th); pure (concl z4)); liftExcept (rhs z3)); pure (z5 == z6)) else pure false))))) THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_SMT_TAC [RING_HOMOMORPHISM_RING_OF_NUM, RING_OF_NUM], MP_TAC (← MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS (← ASSUME (← q r"(w:B->B) IN group_carrier(galois_group(k,l) (h:A->B))"))) THEN UNDISCH_TAC (← q r"(z:B) IN ring_carrier(ring_of_integers l)") THEN SET_TAC [], MP_TAC (← ISPECL [(← q r"ring_of_integers l:B ring"), (← q r"z:B"), (← q r"ideal_norm (ring_of_integers k) (p:A->bool)")] RING_POW) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS], ASM_SIMP_TAC [(← GSYM (← MATCH_MP RING_HOMOMORPHISM_POW (← ASSUME (← q r"ring_homomorphism(l,l) (w:B->B)"))))] THEN ASM_SMT_TAC [RING_HOMOMORPHISM_1], ASM_SIMP_TAC [RING_POW_POW] THEN ONCE_REWRITE_TAC [MULT_SYM] THEN ASM_SIMP_TAC [RING_POW_MUL, RING_POW_ONE]])

  let NUMBER_FIELD_FROBENIUS_ELEMENT_OVERFIELD ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(h:A->B) (j:B->C) k l m p W.
          number_field l /\ number_field m /\ ring_homomorphism(l,m) j /\
          galois_extension(k,l) h /\ galois_extension(k,m) (j o h) /\
          prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
          prime_ideal (ring_of_integers m) W /\ IMAGE (j o h) p SUBSET W /\
          ramification_index
           (ring_of_integers k,ring_of_integers m) (j o h) W = 1
          ==> prime_ideal (ring_of_integers l)
               {y | y IN ring_carrier(ring_of_integers l) /\ j y IN W} /\
              IMAGE h p SUBSET
              {y | y IN ring_carrier(ring_of_integers l) /\ j y IN W} /\
              ramification_index (ring_of_integers k,ring_of_integers l) h
               {y | y IN ring_carrier(ring_of_integers l) /\ j y IN W} = 1 /\
              !x. x IN ring_carrier l
                  ==> frobenius_element (k,m) (j o h) (ring_of_integers m) W
                       (j x) =
                      j(frobenius_element (k,l) h (ring_of_integers l)
                         {y | y IN ring_carrier(ring_of_integers l) /\
                              j y IN W} x)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"Q = {y | y IN ring_carrier(ring_of_integers l) /\ (j:B->C) y IN W}") THEN SUBGOAL_THEN (← q r"field k /\ ring_homomorphism(k,l) (h:A->B)") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((MATCH_MP GALOIS_IMP_FIELD_EXTENSION) o (checkM (fun th => (do let z7 ← (q r"galois_extension(k:A ring,l:B ring) h"); let z6 ← (do let z5 ← (pure th); pure (concl z5)); pure (z6 == z7)))))) THEN SIMP_TAC [field_extension, RING_MONOMORPHISM_IMP_HOMOMORPHISM], ALL_TAC] THEN SUBGOAL_THEN (← q r"field(l:B ring) /\ field(m:C ring)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [NUMBER_FIELD_IMP_FIELD], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_homomorphism(k,m) ((j:B->C) o (h:A->B))") ASSUME_TAC THENL [MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN EXISTS_TAC (← q r"l:B ring") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_homomorphism(ring_of_integers l,ring_of_integers m) (j:B->C) /\
      ring_homomorphism(ring_of_integers k,ring_of_integers l) (h:A->B)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [RING_HOMOMORPHISM_RING_OF_INTEGERS], ALL_TAC] THEN SUBGOAL_THEN (← q r"prime_ideal (ring_of_integers l) (Q:B->bool)") ASSUME_TAC THENL [EXPAND_TAC "Q" THEN MATCH_MP_TAC PRIME_IDEAL_HOMOMORPHIC_PREIMAGE THEN EXISTS_TAC (← q r"ring_of_integers m:C ring") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (h:A->B) p SUBSET Q") ASSUME_TAC THENL [EXPAND_TAC "Q" THEN REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(a:A) IN ring_carrier(ring_of_integers k)") MP_TAC THENL [ASM_SMT_TAC [PRIME_IMP_RING_IDEAL, RING_IDEAL_IMP_SUBSET, SUBSET], ASM_SMT_TAC [RING_HOMOMORPHISM_IN_CARRIER]], UNDISCH_TAC (← q r"IMAGE ((j:B->C) o (h:A->B)) p SUBSET W") THEN REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, o_THM] THEN ASM_SIMP_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"p:A->bool"), (← q r"Q:B->bool")] NUMBER_FIELD_PRIME_IDEAL_ABOVE) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"IMAGE (j:B->C) Q SUBSET W") ASSUME_TAC THENL [EXPAND_TAC "Q" THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ramification_index (ring_of_integers k,ring_of_integers l) (h:A->B) Q = 1") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"l:B ring"), (← q r"m:C ring"), (← q r"h:A->B"), (← q r"j:B->C"), (← q r"Q:B->bool"), (← q r"W:C->bool")] NUMBER_FIELD_RAMIFICATION_INDEX_TOWER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SYM) THEN SIMP_TAC [MULT_EQ_1], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"p:A->bool"), (← q r"Q:B->bool")] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN MP_TAC (← ISPECL [(← q r"(j:B->C) o (h:A->B)"), (← q r"k:A ring"), (← q r"m:C ring"), (← q r"p:A->bool"), (← q r"W:C->bool")] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"u = frobenius_element (k,m) ((j:B->C) o (h:A->B)) (ring_of_integers m)
                            W") THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"u:C->C")) o (CONJUNCT1 o CONJUNCT2))) THEN REWRITE_TAC [] THEN STRIP_TAC THEN DISCH_THEN (MP_TAC o (CONJUNCT1 o CONJUNCT2)) THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"j:B->C"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"m:C ring"), (← q r"u:C->C")] GALOIS_GROUP_RESTRICT_OVERFIELD) THEN ANTS_TAC THENL [ASM_SIMP_TAC [GALOIS_IMP_NORMAL_EXTENSION] THEN UNDISCH_TAC (← q r"u IN group_carrier(galois_group(k,m) ((j:B->C) o (h:A->B)))") THEN REWRITE_TAC [IN_GALOIS_GROUP, o_THM] THEN SIMP_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"t:B->B") STRIP_ASSUME_TAC) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"t:B->B"))) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (← TAUT (← q r"p /\ (q ==> r) ==> (p <=> q) ==> r")) THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:B") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(t:B->B) x IN ring_carrier(ring_of_integers l)") ASSUME_TAC THENL [MP_TAC (← MATCH_MP GALOIS_GROUP_RING_OF_INTEGERS (← ASSUME (← q r"(t:B->B) IN group_carrier(galois_group(k,l) (h:A->B))"))) THEN UNDISCH_TAC (← q r"(x:B) IN ring_carrier(ring_of_integers l)") THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:B) IN ring_carrier l /\ (t:B->B) x IN ring_carrier l") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN ABBREV_TAC (← q r"q = ideal_norm (ring_of_integers k) (p:A->bool)") THEN EXPAND_TAC "Q" THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"ring_of_integers l:B ring"), (← q r"(t:B->B) x"), (← q r"ring_pow (ring_of_integers l) (x:B) q")] RING_SUB) THEN ASM_SIMP_TAC [RING_POW] THEN REWRITE_TAC [RING_OF_INTEGERS], ALL_TAC] THEN SUBGOAL_THEN (← q r"(j:B->C)(ring_sub l (t x) (ring_pow l x q)) =
        ring_sub m (u(j x)) (ring_pow m (j x) q)") SUBST1_TAC THENL [FIRST_ASSUM ((fun th => tactic_of do pure (ASM_SIMP_TAC [RING_POW, (← MATCH_MP RING_HOMOMORPHISM_SUB th), (← MATCH_MP RING_HOMOMORPHISM_POW th)])) o (checkM (fun th => (do let z3 ← (q r"ring_homomorphism(l:B ring,m:C ring) j"); let z2 ← (do let z1 ← (pure th); pure (concl z1)); pure (z2 == z3))))), FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SMT_TAC [RING_HOMOMORPHISM_IN_CARRIER]], DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC []])

  let NUMBER_FIELD_FROBENIUS_INFINITE_ROOT_OF_UNITY ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(h:A->B) k l a z n.
          number_field l /\ galois_extension(k,l) h /\
          a IN group_carrier(galois_group(k,l) h) /\
          z IN ring_carrier l /\ ~(n = 0) /\ ring_pow l z n = ring_1 l /\
          a(a z) = z
          ==> INFINITE
               {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                    unramified (ring_of_integers k,ring_of_integers l) h p /\
                    ring_pow l z (ideal_norm (ring_of_integers k) p) = a z /\
                    ?Q u. prime_ideal (ring_of_integers l) Q /\
                          IMAGE h p SUBSET Q /\
                          u IN group_carrier(galois_group(k,l) h) /\
                          group_carrier
                           (subgroup_generated (galois_group(k,l) h)
                            {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                          IMAGE (group_conjugation (galois_group(k,l) h) u)
                           (group_carrier
                            (subgroup_generated (galois_group(k,l) h) {a}))}"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"field k /\ ring_homomorphism(k,l) (h:A->B)") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (MATCH_MP GALOIS_IMP_FIELD_EXTENSION)) THEN SIMP_TAC [field_extension, RING_MONOMORPHISM_IMP_HOMOMORPHISM], ALL_TAC] THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"number_field(k:A ring)") ASSUME_TAC THENL [ASM_MESON_TAC [NUMBER_FIELD_HOMOMORPHIC_PREIMAGE], ALL_TAC] THEN SUBGOAL_THEN (← q r"integral_domain(l:B ring)") ASSUME_TAC THENL [ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN SUBGOAL_THEN (← q r"!f f'. f IN group_carrier(galois_group(k,l) (h:A->B)) /\
             f' IN group_carrier(galois_group(k,l) h)
             ==> f(f'(z:B)) = f'(f z)") (LABEL_TAC "com") THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_COMMUTE_ROOT_OF_UNITY THEN MAP_EVERY EXISTS_TAC [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"n:num")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u f. u IN group_carrier(galois_group(k,l) (h:A->B)) /\
            f IN group_carrier(galois_group(k,l) h)
            ==> group_conjugation (galois_group(k,l) h) u f (z:B) = f z") (LABEL_TAC "conj") THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [group_conjugation, (← CONJUNCT2 GALOIS_GROUP), o_THM] THEN SUBGOAL_THEN (← q r"inverse (u:B->B) IN group_carrier(galois_group(k,l) (h:A->B))") ASSUME_TAC THENL [ASM_SIMP_TAC [GALOIS_GROUP_INVERSE], ALL_TAC] THEN USE_THEN "com" (MP_TAC o (SPECL [(← q r"f:B->B"), (← q r"inverse(u:B->B)")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN SUBST1_TAC] THEN ASM_MESON_TAC [GALOIS_GROUP_PERMUTES, PERMUTES_INVERSES], ALL_TAC] THEN SUBGOAL_THEN (← q r"{f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
           (f (z:B) = z \/ f z = (a:B->B) z)}
      subgroup_of galois_group(k,l) h /\
      {f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\ f (z:B) = z}
      subgroup_of galois_group(k,l) h") STRIP_ASSUME_TAC THENL [REWRITE_TAC [subgroup_of, SUBSET, IN_ELIM_THM] THEN SIMP_TAC [GROUP_ID, GROUP_INV, GROUP_MUL] THEN REWRITE_TAC [(← CONJUNCT2 GALOIS_GROUP), I_THM, o_THM] THEN SUBGOAL_THEN (← q r"!f. f IN group_carrier(galois_group(k,l) (h:A->B))
            ==> f((a:B->B) (z:B)) = a(f z) /\
                (!x. inverse f (f x) = x)") MP_TAC THENL [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL [USE_THEN "com" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [GALOIS_GROUP_PERMUTES, PERMUTES_INVERSES]], UNDISCH_TAC (← q r"(a:B->B)(a(z:B)) = z") THEN SMT_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"a:B->B")] NUMBER_FIELD_FROBENIUS_INFINITE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"{p | prime_ideal (ring_of_integers (k:A ring)) p /\
           ~(p = {ring_0 k}) /\ ring_of_num k n IN p}")) o (MATCH_MP (← REWRITE_RULE [IMP_CONJ] INFINITE_DIFF_FINITE)))) THEN ANTS_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{P | prime_ideal (ring_of_integers (k:A ring)) P /\
             ~(P = {ring_0 k}) /\
             ~(dedekind_valuation (ring_of_integers k,k) I P
                 (ring_of_num (k:A ring) n) = &0)}") THEN SUBGOAL_THEN (← q r"~(ring_of_num (k:A ring) n = ring_0 k)") ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"k:A ring") RING_CHAR_EQ_0) THEN UNDISCH_TAC (← q r"number_field(k:A ring)") THEN REWRITE_TAC [number_field] THEN ASM_SMT_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [NUMBER_FIELD_VALUATION_FINITE, RING_OF_NUM] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"q:A->bool") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"q:A->bool"), (← q r"ring_of_num (k:A ring) n")] NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REWRITE_TAC [(← GSYM RING_OF_INT_OF_NUM), RING_OF_INT_IN_RING_OF_INTEGERS], INT_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] INFINITE_SUPERSET) THEN GEN_REWRITE_TAC id [SUBSET] THEN REWRITE_TAC [IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"p:A->bool") THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"Q:B->bool") (X_CHOOSE_THEN (← q r"u:B->B") STRIP_ASSUME_TAC)) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (← TAUT (← q r"q /\ p ==> p /\ q")) THEN CONJ_TAC THENL [MAP_EVERY EXISTS_TAC [(← q r"Q:B->bool"), (← q r"u:B->B")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"w = frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q") THEN SUBGOAL_THEN (← q r"(w:B->B) IN group_carrier(galois_group(k,l) (h:A->B))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"p:A->bool"), (← q r"Q:B->bool")] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN ANTS_TAC THENL [ASM_SMT_TAC [UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED, weakly_unramified], ALL_TAC] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC [DECOMPOSITION_GROUP] THEN SIMP_TAC [IN_ELIM_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_pow l z (ideal_norm (ring_of_integers k) (p:A->bool)) = (w:B->B) z") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN EXPAND_TAC "w" THEN MATCH_MP_TAC NUMBER_FIELD_FROBENIUS_ROOT_OF_UNITY THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN ASM_SMT_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(w:B->B) IN
      group_carrier(subgroup_generated (galois_group(k,l) (h:A->B)) {w})") MP_TAC THENL [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM_REWRITE_TAC [SING_SUBSET, IN_SING], ALL_TAC] THEN ASM_REWRITE_TAC [IN_IMAGE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"y:B->B") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(y:B->B) IN group_carrier(galois_group(k,l) (h:A->B)) /\
      (y (z:B) = z \/ y z = (a:B->B) z)") STRIP_ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"galois_group(k,l) (h:A->B)"), (← q r"{f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\
              (f (z:B) = z \/ f z = (a:B->B) z)}"), (← q r"{a:B->B}")] SUBGROUP_GENERATED_MINIMAL) THEN ASM_REWRITE_TAC [SING_SUBSET, IN_ELIM_THM] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_SMT_TAC [], SUBGOAL_THEN (← q r"(w:B->B) z = z") ASSUME_TAC THENL [UNDISCH_TAC (← q r"w = group_conjugation (galois_group(k,l) (h:A->B)) u (y:B->B)") THEN DISCH_THEN (fun th => GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"galois_group(k,l) (h:A->B)"), (← q r"{f | f IN group_carrier(galois_group(k,l) (h:A->B)) /\ f (z:B) = z}"), (← q r"{w:B->B}")] SUBGROUP_GENERATED_MINIMAL) THEN ASM_REWRITE_TAC [SING_SUBSET, IN_ELIM_THM] THEN REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"a:B->B"))) THEN ANTS_TAC THENL [MATCH_MP_TAC SUBGROUP_GENERATED_INC THEN ASM_REWRITE_TAC [SING_SUBSET, IN_SING], ASM_SIMP_TAC [] THEN MESON_TAC []], UNDISCH_TAC (← q r"w = group_conjugation (galois_group(k,l) (h:A->B)) u (y:B->B)") THEN DISCH_THEN (fun th => GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [th]) THEN ASM_SIMP_TAC []])

  let NUMBER_FIELD_FROBENIUS_CONGRUENCE ← prove
    r"!(h:A->B) k l a z n c.
        number_field l /\ galois_extension(k,l) h /\
        a IN group_carrier(galois_group(k,l) h) /\
        z IN ring_carrier l /\ ring_order l z = n /\ ~(n = 0) /\
        a z = ring_pow l z c /\ (c EXP 2 == 1) (mod n)
        ==> INFINITE
             {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                  unramified (ring_of_integers k,ring_of_integers l) h p /\
                  (ideal_norm (ring_of_integers k) p == c) (mod n) /\
                  ?Q u. prime_ideal (ring_of_integers l) Q /\
                        IMAGE h p SUBSET Q /\
                        u IN group_carrier(galois_group(k,l) h) /\
                        group_carrier
                         (subgroup_generated (galois_group(k,l) h)
                          {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                        IMAGE (group_conjugation (galois_group(k,l) h) u)
                         (group_carrier
                          (subgroup_generated (galois_group(k,l) h) {a}))}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"ring_pow l (z:B) n = ring_1 l") ASSUME_TAC THENL [ASM_MESON_TAC [RING_POW_RING_ORDER], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_homomorphism(l,l) (a:B->B)") ASSUME_TAC THENL [ASM_MESON_TAC [GALOIS_GROUP_RING_HOMOMORPHISM], ALL_TAC] THEN SUBGOAL_THEN (← q r"!e e'. ring_pow l (z:B) e = ring_pow l z e' <=> (e == e') (mod n)") ASSUME_TAC THENL [REPEAT GEN_TAC THEN MP_TAC (← ISPECL [(← q r"l:B ring"), (← q r"z:B"), (← q r"e:num"), (← q r"e':num")] RING_POW_EQ_GEN) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"a:B->B"), (← q r"z:B"), (← q r"n:num")] NUMBER_FIELD_FROBENIUS_INFINITE_ROOT_OF_UNITY) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [FIRST_ASSUM (fun th => tactic_of do pure (ASM_SIMP_TAC [(← MATCH_MP RING_HOMOMORPHISM_POW th)])) THEN ASM_SIMP_TAC [RING_POW_POW, (← GSYM EXP_2)] THEN SUBGOAL_THEN (← q r"(z:B) = ring_pow l z 1") (fun th => GEN_REWRITE_TAC RAND_CONV [th]) THENL [ASM_SIMP_TAC [RING_POW_1], ASM_REWRITE_TAC []], REWRITE_TAC []])

  let NUMBER_FIELD_FROBENIUS_CONGRUENCE_OVERFIELD ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(h:A->B) (j:B->C) k l m a f z n c.
          number_field l /\ galois_extension(k,l) h /\
          field m /\ ring_homomorphism(l,m) j /\
          a IN group_carrier(galois_group(k,l) h) /\
          f IN group_carrier(galois_group(k,m) (j o h)) /\
          (!x. x IN ring_carrier l ==> f(j x) = j(a x)) /\
          z IN ring_carrier m /\ ring_order m z = n /\ ~(n = 0) /\
          f z = ring_pow m z c /\ (c EXP 2 == 1) (mod n)
          ==> INFINITE
               {p | prime_ideal (ring_of_integers k) p /\ ~(p = {ring_0 k}) /\
                    unramified (ring_of_integers k,ring_of_integers l) h p /\
                    (ideal_norm (ring_of_integers k) p == c) (mod n) /\
                    ?Q u. prime_ideal (ring_of_integers l) Q /\
                          IMAGE h p SUBSET Q /\
                          u IN group_carrier(galois_group(k,l) h) /\
                          group_carrier
                           (subgroup_generated (galois_group(k,l) h)
                            {frobenius_element (k,l) h (ring_of_integers l) Q}) =
                          IMAGE (group_conjugation (galois_group(k,l) h) u)
                           (group_carrier
                            (subgroup_generated (galois_group(k,l) h) {a}))}"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"field k /\ ring_homomorphism(k,l) (h:A->B)") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (MATCH_MP GALOIS_IMP_FIELD_EXTENSION)) THEN SIMP_TAC [field_extension, RING_MONOMORPHISM_IMP_HOMOMORPHISM], ALL_TAC] THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"number_field(k:A ring)") ASSUME_TAC THENL [ASM_SMT_TAC [NUMBER_FIELD_HOMOMORPHIC_PREIMAGE], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"l:B ring"), (← q r"h:A->B")] NUMBER_FIELD_TOWER_LAW) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ASSUME_TAC o CONJUNCT1) THEN SUBGOAL_THEN (← q r"ring_pow m (z:C) n = ring_1 m") ASSUME_TAC THENL [ASM_MESON_TAC [RING_POW_RING_ORDER], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"j:B->C"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"m:C ring"), (← q r"z:C"), (← q r"n:num")] GALOIS_EXTENSION_ADJOIN_ROOT_OF_UNITY) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"ring_carrier
       (subfield_generated m ((z:C) INSERT IMAGE (j:B->C) (ring_carrier l)))
      subfield_of m /\
      subfield_generated m
       (ring_carrier
         (subfield_generated m ((z:C) INSERT IMAGE (j:B->C) (ring_carrier l)))) =
      subfield_generated m (z INSERT IMAGE j (ring_carrier l)) /\
      z IN ring_carrier
            (subfield_generated m (z INSERT IMAGE (j:B->C) (ring_carrier l))) /\
      IMAGE j (ring_carrier l) SUBSET
      ring_carrier
       (subfield_generated m ((z:C) INSERT IMAGE (j:B->C) (ring_carrier l)))") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [SUBFIELD_SUBFIELD_GENERATED, SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED] THEN CONJ_TAC THENL [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC [IN_INSERT], MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN ASM_SMT_TAC [RING_HOMOMORPHISM_IN_CARRIER], SET_TAC []]], ALL_TAC] THEN ABBREV_TAC (← q r"m' = subfield_generated m ((z:C) INSERT IMAGE (j:B->C) (ring_carrier l))") THEN ABBREV_TAC (← q r"t = ring_carrier(m':C ring)") THEN SUBGOAL_THEN (← q r"number_field(m':C ring)") ASSUME_TAC THENL [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN MAP_EVERY EXISTS_TAC [(← q r"k:A ring"), (← q r"(j:B->C) o (h:A->B)")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_homomorphism(l,m') (j:B->C)") ASSUME_TAC THENL [EXPAND_TAC "m'" THEN REWRITE_TAC [RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_order m' (z:C) = n /\ ring_pow m' = ring_pow (m:C ring)") STRIP_ASSUME_TAC THENL [EXPAND_TAC "m'" THEN REWRITE_TAC [RING_POW_SUBFIELD_GENERATED] THEN FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do let z46 ← (q r"ring_order m (z:C) = n"); let z45 ← (do let z44 ← (pure th); pure (concl z44)); pure (z45 == z46)))))) THEN MATCH_MP_TAC RING_ORDER_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE ((j:B->C) o (h:A->B)) (ring_carrier k) SUBSET t") ASSUME_TAC THENL [TRANS_TAC SUBSET_TRANS (← q r"IMAGE (j:B->C) (ring_carrier l)") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [IMAGE_o] THEN MATCH_MP_TAC IMAGE_SUBSET THEN ASM_SMT_TAC [ring_homomorphism], ALL_TAC] THEN ABBREV_TAC (← q r"f' = \x:C. if x IN t then (f:C->C) x else x") THEN SUBGOAL_THEN (← q r"(f':C->C) IN group_carrier(galois_group(k,m') ((j:B->C) o (h:A->B)))") ASSUME_TAC THENL [EXPAND_TAC "f'" THEN FIRST_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do let z43 ← (q r"subfield_generated m (t:C->bool) = m'"); let z42 ← (do let z41 ← (pure th); pure (concl z41)); pure (z42 == z43)))))) THEN MATCH_MP_TAC GALOIS_GROUP_RESTRICT THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC GALOIS_GROUP_IMAGE_NORMAL_INTERMEDIATE THEN MAP_EVERY EXISTS_TAC [(← q r"(j:B->C) o (h:A->B)"), (← q r"k:A ring"), (← q r"m:C ring")] THEN ASM_SIMP_TAC [GALOIS_IMP_NORMAL_EXTENSION], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"(j:B->C) o (h:A->B)"), (← q r"k:A ring"), (← q r"m':C ring"), (← q r"f':C->C"), (← q r"z:C"), (← q r"n:num"), (← q r"c:num")] NUMBER_FIELD_FROBENIUS_CONGRUENCE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN EXPAND_TAC "f'" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] INFINITE_SUPERSET) THEN GEN_REWRITE_TAC id [SUBSET] THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"p:A->bool") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"W:C->bool") (X_CHOOSE_THEN (← q r"v:C->C") STRIP_ASSUME_TAC)) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"j:B->C"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"m':C ring"), (← q r"p:A->bool"), (← q r"W:C->bool")] NUMBER_FIELD_FROBENIUS_ELEMENT_OVERFIELD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_SMT_TAC [UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED, weakly_unramified], ALL_TAC] THEN ABBREV_TAC (← q r"Q = {y | y IN ring_carrier(ring_of_integers l) /\ (j:B->C) y IN W}") THEN STRIP_TAC THEN MATCH_MP_TAC (← TAUT (← q r"p /\ q ==> p /\ q")) THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"p:A->bool"), (← q r"Q:B->bool")] NUMBER_FIELD_GALOIS_SPLITTING_TYPES) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o CONJUNCT1) THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"p:A->bool"), (← q r"Q:B->bool")] NUMBER_FIELD_UNRAMIFIED_INERTIA_GROUP) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"j:B->C"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"m':C ring")] GALOIS_GROUP_RESTRICTION_OVERFIELD) THEN ASM_SIMP_TAC [GALOIS_IMP_NORMAL_EXTENSION, NUMBER_FIELD_IMP_FIELD] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:(C->C)->B->B") STRIP_ASSUME_TAC) THEN ABBREV_TAC (← q r"w = frobenius_element (k,m') ((j:B->C) o (h:A->B)) (ring_of_integers m')
                            W") THEN SUBGOAL_THEN (← q r"(w:C->C) IN group_carrier(galois_group(k,m') ((j:B->C) o (h:A->B)))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"(j:B->C) o (h:A->B)"), (← q r"k:A ring"), (← q r"m':C ring"), (← q r"p:A->bool"), (← q r"W:C->bool")] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_SMT_TAC [UNRAMIFIED_IMP_WEAKLY_UNRAMIFIED, weakly_unramified], ALL_TAC] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC [DECOMPOSITION_GROUP] THEN SIMP_TAC [IN_ELIM_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x. x IN group_carrier(galois_group(k,m') ((j:B->C) o (h:A->B)))
          ==> (r:(C->C)->B->B) x IN group_carrier(galois_group(k,l) (h:A->B))") ASSUME_TAC THENL [UNDISCH_TAC (← q r"group_homomorphism
         (galois_group(k,m') ((j:B->C) o (h:A->B)),galois_group(k,l) h)
         (r:(C->C)->B->B)") THEN REWRITE_TAC [group_homomorphism, SUBSET, FORALL_IN_IMAGE] THEN SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x x'. x IN group_carrier(galois_group(k,l) (h:A->B)) /\
             x' IN group_carrier(galois_group(k,l) h) /\
             (!y. y IN ring_carrier l ==> (j:B->C)(x y) = j(x' y))
             ==> x = x'") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC GALOIS_GROUP_EQ_OVERFIELD THEN MAP_EVERY EXISTS_TAC [(← q r"h:A->B"), (← q r"j:B->C"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"m:C ring")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(r:(C->C)->B->B) w =
      frobenius_element (k,l) (h:A->B) (ring_of_integers l) Q /\
      r (f':C->C) = (a:B->B)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [] THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"k:A ring"), (← q r"l:B ring"), (← q r"p:A->bool"), (← q r"Q:B->bool")] NUMBER_FIELD_FROBENIUS_ELEMENT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN REWRITE_TAC [DECOMPOSITION_GROUP] THEN SIMP_TAC [IN_ELIM_THM], X_GEN_TAC (← q r"y:B") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o ((SPECL [(← q r"w:C->C"), (← q r"y:B")]) o (checkM (fun th => (do if ← (do if ← (do let z26 ← (do let z27 ← (pure th); pure (concl z27)); pure (is_forall z26)) then (do let z32 ← (pure 2); let z31 ← (do let z28 ← (do pure (Prod.fst (← (do let z29 ← (do let z30 ← (pure th); pure (concl z30)); pure (strip_forall z29))))); pure (length z28)); pure (z31 == z32)) else pure false) then (do let z33 ← (do let z34 ← (pure th); pure (concl z34)); canM (fun z35 => (do let z36 ← (pure z35); find_termM (fun z37 => (do let z39 ← (pure z37); let z38 ← (q r"r:(C->C)->B->B"); pure (z38 == z39))) z36)) z33) else pure false))))) THEN ASM_SIMP_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"y:B") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o ((SPECL [(← q r"f':C->C"), (← q r"y:B")]) o (checkM (fun th => (do if ← (do if ← (do let z12 ← (do let z13 ← (pure th); pure (concl z13)); pure (is_forall z12)) then (do let z18 ← (pure 2); let z17 ← (do let z14 ← (do pure (Prod.fst (← (do let z15 ← (do let z16 ← (pure th); pure (concl z16)); pure (strip_forall z15))))); pure (length z14)); pure (z17 == z18)) else pure false) then (do let z19 ← (do let z20 ← (pure th); pure (concl z20)); canM (fun z21 => (do let z22 ← (pure z21); find_termM (fun z23 => (do let z25 ← (pure z23); let z24 ← (q r"r:(C->C)->B->B"); pure (z24 == z25))) z22)) z19) else pure false))))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN EXPAND_TAC "f'" THEN SUBGOAL_THEN (← q r"(j:B->C) y IN t") (fun th => REWRITE_TAC [th]) THENL [ASM SET_TAC [], ASM_SIMP_TAC []]], ALL_TAC] THEN MAP_EVERY EXISTS_TAC [(← q r"Q:B->bool"), (← q r"(r:(C->C)->B->B) v")] THEN ASM_SIMP_TAC [] THEN REPEAT (FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do if ← (do if ← (do let z2 ← (do let z3 ← (pure th); pure (concl z3)); pure (is_eq z2)) then (do let z4 ← (do let z5 ← (do let z6 ← (pure th); pure (concl z6)); liftExcept (lhs z5)); pure (is_comb z4)) else pure false) then (do let z11 ← (q r"r:(C->C)->B->B"); let z10 ← (do let z7 ← (do let z8 ← (do let z9 ← (pure th); pure (concl z9)); liftExcept (lhs z8)); liftExcept (rator z7)); pure (z10 == z11)) else pure false)))))) THEN MP_TAC (← ISPECL [(← q r"galois_group(k,m') ((j:B->C) o (h:A->B))"), (← q r"galois_group(k,l) (h:A->B)"), (← q r"r:(C->C)->B->B")] SUBGROUP_GENERATED_BY_HOMOMORPHIC_IMAGE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"{w:C->C}") th) THEN MP_TAC (← SPEC (← q r"{f':C->C}") th))) THEN ASM_REWRITE_TAC [SING_SUBSET, IMAGE_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [(← GSYM IMAGE_o)] THEN MATCH_MP_TAC (← SET_RULE (← q r"(!x. x IN s ==> (u:(C->C)->B->B) x = u' x)
    ==> IMAGE u s = IMAGE u' s")) THEN X_GEN_TAC (← q r"x:C->C") THEN DISCH_TAC THEN REWRITE_TAC [o_THM] THEN MATCH_MP_TAC GROUP_HOMOMORPHISM_OF_CONJUGATION THEN ASM_REWRITE_TAC [] THEN ASM_SMT_TAC [GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET, SUBSET])

  -- @@RETURN BEGIN
  return { NUMBER_FIELD_FROBENIUS_ROOT_OF_UNITY,
           NUMBER_FIELD_FROBENIUS_ELEMENT_OVERFIELD,
           NUMBER_FIELD_FROBENIUS_INFINITE_ROOT_OF_UNITY,
           NUMBER_FIELD_FROBENIUS_CONGRUENCE,
           NUMBER_FIELD_FROBENIUS_CONGRUENCE_OVERFIELD }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- frobenius_congruence.ml phrases from line 776 to 1184                  -/
/- ---------------------------------------------------------------------- -/

structure FrobeniusCongruence02 where
  -- @@FIELDS
  NUMBER_FIELD_CYCLOTOMIC_OVERFIELD : thm
  NUMBER_FIELD_PRIME_SUBFIELD_PRIMES_INFINITE : thm
  NUMBER_FIELD_FROBENIUS_CONGRUENCE_DERIVED_COSET : thm
  NUMBER_FIELD_FROBENIUS_CONGRUENCE_Q : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFrobeniusCongruence02 [HolBase] (D : FrobeniusCongruenceDeps) (BFrobeniusCongruence01 : FrobeniusCongruence01) :
    ExceptT String IO FrobeniusCongruence02 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, MESON_TAC, NUMBER_RULE, SET_TAC, TAUT, .. } := D
  let { ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD,
        ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY,
        ALGEBRAIC_IMP_FIELD_EXTENSION, CONTRAPOS_THM,
        CYCLOTOMIC_FIELD_GALOIS_GROUP_EXISTS, DERIVED_SUBGROUP_EPIMORPHIC_IMAGE,
        DIVIDES_ZERO, EMPTY_SUBSET, EXISTS_ALGEBRAIC_CLOSURE, EXP_2, EXTENSION,
        FIELD_IMP_INTEGRAL_DOMAIN, FIELD_IMP_NONTRIVIAL_RING,
        FIELD_RING_HOMOMORPHISM_MONOMORPHISM, FINITE_IMAGE, FINITE_SUBSET,
        FORALL_IN_IMAGE, FUN_EQ_THM, GALOIS_EXTENSION_ADJOIN_ROOT_OF_UNITY,
        GALOIS_GROUP, GALOIS_GROUP_COMPOSE,
        GALOIS_GROUP_DERIVED_SUBGROUP_ROOT_OF_UNITY, GALOIS_GROUP_EXTEND_HOMOMORPHISM,
        GALOIS_GROUP_FIXED_FIELD, GALOIS_GROUP_FIXES, GALOIS_GROUP_INVERSE,
        GALOIS_GROUP_IN_CARRIER, GALOIS_GROUP_PERMUTES,
        GALOIS_GROUP_RESTRICTION_OVERFIELD, GALOIS_GROUP_RING_HOMOMORPHISM,
        GALOIS_IMP_NORMAL_EXTENSION, GROUP_HOMOMORPHISM_MUL, IMP_CONJ_ALT, INFINITE,
        INFINITE_SUPERSET, INT_ABS_NUM, INT_OF_NUM_EQ, IN_ELIM_THM,
        IN_GALOIS_GROUP_INTERMEDIATE, IN_IMAGE, IN_INSERT, IN_SING, I_O_ID, I_THM,
        LEFT_IMP_EXISTS_THM, MONO_EXISTS, MULT_SYM, NUMBER_FIELD_FINITE_EXTENSION,
        NUMBER_FIELD_IMP_FIELD, .. } := D.core1
  let { NUMBER_FIELD_PRIME_SUBFIELD, NUMBER_FIELD_SUBFIELD_GENERATED,
        NUM_OF_INT_OF_NUM, PERMUTES_INVERSES, PRIME_0, PRIME_IMP_RING_IDEAL,
        PRIME_SUBFIELD_IDEAL_NORM_INTEGER, PRIME_SUBFIELD_MONOMORPHIC_IMAGE,
        RING_CHAR_MONOMORPHIC_IMAGE, RING_HOMOMORPHISM_1,
        RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ, RING_HOMOMORPHISM_IN_CARRIER,
        RING_HOMOMORPHISM_POW, RING_ISOMORPHISM, RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE,
        RING_MONOMORPHISM_IMP_HOMOMORPHISM, RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL,
        RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL, RING_OF_INT_OF_NUM,
        RING_ORDER_SUBFIELD_GENERATED, RING_POW, RING_POW_POW, RING_POW_RING_ORDER,
        RING_POW_SUBFIELD_GENERATED, ROOTS_OF_UNITY_RING_ORDER, SING_SUBSET,
        SPLITTING_TYPES_PRIME_SUBFIELD, SUBFIELD_GENERATED,
        SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED, SUBFIELD_GENERATED_IDEMPOT_GEN,
        SUBFIELD_GENERATED_INC_GEN, SUBFIELD_GENERATED_MINIMAL,
        SUBFIELD_GENERATED_MONO, SUBFIELD_OF_HOMOMORPHIC_EQUALITIES,
        SUBFIELD_SUBFIELD_GENERATED, SUBGROUP_DERIVED_SUBGROUP, SUBGROUP_OF_IMP_SUBSET,
        SUBSET, SUBSET_CARRIER_SUBFIELD_GENERATED, algebraic_closure, field_extension,
        group_homomorphism, number_field, o_THM, .. } := D.core2
  let { NUMBER_FIELD_FROBENIUS_CONGRUENCE_OVERFIELD, .. } := BFrobeniusCongruence01
  -- @@SCOPE END

  let NUMBER_FIELD_CYCLOTOMIC_OVERFIELD ← prove
    r"!(l:A ring) n.
        number_field l /\ galois_extension(subfield_generated l {},l) I /\
        ~(n = 0)
        ==> ?(m:(A#num)ring) j z.
                number_field m /\ ring_homomorphism(l,m) j /\
                galois_extension(subfield_generated l {},m) j /\
                z IN ring_carrier m /\ ring_order m z = n /\
                !c. coprime(c,n)
                    ==> ?f. f IN group_carrier
                                  (galois_group
                                    (subfield_generated l {},m) j) /\
                            f z = ring_pow m z c"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"ring_char(l:A ring) = 0 /\
    finite_extension(subfield_generated l {},l) (I:A->A)") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [number_field], ALL_TAC] THEN MP_TAC (← ISPEC (← q r"l:A ring") NUMBER_FIELD_PRIME_SUBFIELD) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ASSUME_TAC o CONJUNCT1) THEN MP_TAC (← ISPEC (← q r"l:A ring") EXISTS_ALGEBRAIC_CLOSURE) THEN ASM_REWRITE_TAC [algebraic_closure, LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"mc:(A#num)ring"), (← q r"j:A->A#num")] THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)) THEN FIRST_ASSUM (ASSUME_TAC o (CONJUNCT2 o (CONJUNCT2 o ((GEN_REWRITE_RULE id [field_extension]) o (MATCH_MP ALGEBRAIC_IMP_FIELD_EXTENSION))))) THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)) THEN SUBGOAL_THEN (← q r"ring_char(mc:(A#num)ring) = 0") ASSUME_TAC THENL [ASM_MESON_TAC [RING_CHAR_MONOMORPHIC_IMAGE], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"mc:(A#num)ring"), (← q r"n:num")] ALGEBRAICALLY_CLOSED_FIELD_PRIMITIVE_ROOT_OF_UNITY) THEN ASM_REWRITE_TAC [DIVIDES_ZERO] THEN DISCH_THEN ((X_CHOOSE_THEN (← q r"z:A#num") STRIP_ASSUME_TAC) o CONJUNCT2) THEN SUBGOAL_THEN (← q r"ring_pow mc (z:A#num) n = ring_1 mc") ASSUME_TAC THENL [ASM_MESON_TAC [RING_POW_RING_ORDER], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"I:A->A"), (← q r"j:A->A#num"), (← q r"subfield_generated l {}:A ring"), (← q r"l:A ring"), (← q r"mc:(A#num)ring"), (← q r"z:A#num"), (← q r"n:num")] GALOIS_EXTENSION_ADJOIN_ROOT_OF_UNITY) THEN ASM_REWRITE_TAC [I_O_ID] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(z:A#num) IN
    ring_carrier
     (subfield_generated mc (z INSERT IMAGE (j:A->A#num) (ring_carrier l))) /\
    IMAGE j (ring_carrier l) SUBSET
    ring_carrier
     (subfield_generated mc (z INSERT IMAGE (j:A->A#num) (ring_carrier l)))") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC [IN_INSERT], MATCH_MP_TAC SUBSET_CARRIER_SUBFIELD_GENERATED THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN ASM_SMT_TAC [RING_HOMOMORPHISM_IN_CARRIER], SET_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_order
     (subfield_generated mc (z INSERT IMAGE (j:A->A#num) (ring_carrier l)))
     (z:A#num) = n") ASSUME_TAC THENL [FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do let z15 ← (q r"ring_order mc (z:A#num) = n"); let z14 ← (do let z13 ← (pure th); pure (concl z13)); pure (z14 == z15)))))) THEN MATCH_MP_TAC RING_ORDER_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_homomorphism
     (l,subfield_generated mc (z INSERT IMAGE (j:A->A#num) (ring_carrier l)))
     j") ASSUME_TAC THENL [ASM_REWRITE_TAC [RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_pow
     (subfield_generated mc (z INSERT IMAGE (j:A->A#num) (ring_carrier l))) =
    ring_pow mc") ASSUME_TAC THENL [REWRITE_TAC [RING_POW_SUBFIELD_GENERATED], ALL_TAC] THEN ABBREV_TAC (← q r"m = subfield_generated mc
         ((z:A#num) INSERT IMAGE (j:A->A#num) (ring_carrier l))") THEN SUBGOAL_THEN (← q r"number_field(m:(A#num)ring)") ASSUME_TAC THENL [MATCH_MP_TAC NUMBER_FIELD_FINITE_EXTENSION THEN MAP_EVERY EXISTS_TAC [(← q r"subfield_generated l {}:A ring"), (← q r"j:A->A#num")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_ASSUM (ASSUME_TAC o ((MATCH_MP NUMBER_FIELD_IMP_FIELD) o (checkM (fun th => (do let z12 ← (q r"number_field(m:(A#num)ring)"); let z11 ← (do let z10 ← (pure th); pure (concl z10)); pure (z11 == z12)))))) THEN MAP_EVERY EXISTS_TAC [(← q r"m:(A#num)ring"), (← q r"j:A->A#num"), (← q r"z:A#num")] THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"c:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(z:A#num) IN ring_carrier(subfield_generated m {z})") ASSUME_TAC THENL [MATCH_MP_TAC SUBFIELD_GENERATED_INC_GEN THEN ASM_REWRITE_TAC [IN_SING], ALL_TAC] THEN SUBGOAL_THEN (← q r"number_field(subfield_generated m {z:A#num}) /\
    ring_order (subfield_generated m {z}) (z:A#num) = n /\
    subfield_generated (subfield_generated m {z}) {z:A#num} =
    subfield_generated m {z} /\
    subfield_generated (subfield_generated m {z:A#num}) {} =
    subfield_generated m {} /\
    ring_carrier(subfield_generated m {z:A#num}) subfield_of m /\
    subfield_generated m (ring_carrier(subfield_generated m {z:A#num})) =
    subfield_generated m {z} /\
    ring_pow (subfield_generated m {z:A#num}) = ring_pow m") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [NUMBER_FIELD_SUBFIELD_GENERATED, SUBFIELD_SUBFIELD_GENERATED, SUBFIELD_GENERATED_BY_SUBFIELD_GENERATED, RING_POW_SUBFIELD_GENERATED] THEN REPEAT CONJ_TAC THENL [FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do let z9 ← (q r"ring_order m (z:A#num) = n"); let z8 ← (do let z7 ← (pure th); pure (concl z7)); pure (z8 == z9)))))) THEN MATCH_MP_TAC RING_ORDER_SUBFIELD_GENERATED THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN ASM_REWRITE_TAC [SING_SUBSET], MATCH_MP_TAC SUBFIELD_GENERATED_IDEMPOT_GEN THEN REWRITE_TAC [EMPTY_SUBSET]], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_carrier(subfield_generated m {}:(A#num)ring) SUBSET
    ring_carrier(subfield_generated m {z:A#num})") ASSUME_TAC THENL [MATCH_MP_TAC SUBFIELD_GENERATED_MONO THEN REWRITE_TAC [EMPTY_SUBSET], ALL_TAC] THEN ABBREV_TAC (← q r"cy = subfield_generated m {z:A#num}") THEN MP_TAC (← ISPECL [(← q r"cy:(A#num)ring"), (← q r"z:A#num"), (← q r"n:num"), (← q r"c:num")] CYCLOTOMIC_FIELD_GALOIS_GROUP_EXISTS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"v:A#num->A#num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"ring_monomorphism(l,m) (j:A->A#num)") ASSUME_TAC THENL [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN ASM_SIMP_TAC [FIELD_IMP_NONTRIVIAL_RING], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"m:(A#num)ring"), (← q r"j:A->A#num")] PRIME_SUBFIELD_MONOMORPHIC_IMAGE) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"j:A->A#num"), (← q r"v:A#num->A#num"), (← q r"subfield_generated l {}:A ring"), (← q r"m:(A#num)ring"), (← q r"ring_carrier(cy:(A#num)ring)")] GALOIS_GROUP_EXTEND_HOMOMORPHISM) THEN ANTS_TAC THENL [ASM_SIMP_TAC [GALOIS_IMP_NORMAL_EXTENSION] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"I:A#num->A#num"), (← q r"v:A#num->A#num"), (← q r"subfield_generated cy {}:(A#num)ring"), (← q r"cy:(A#num)ring")] GALOIS_GROUP_RING_HOMOMORPHISM) THEN ASM_REWRITE_TAC [] THEN GEN_REWRITE_TAC (LAND_CONV o (LAND_CONV o RAND_CONV)) [(← SYM (← ASSUME (← q r"subfield_generated m {z:A#num} = cy")))] THEN SIMP_TAC [RING_HOMOMORPHISM_INTO_SUBFIELD_GENERATED_EQ], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"I:A#num->A#num"), (← q r"v:A#num->A#num"), (← q r"subfield_generated cy {}:(A#num)ring"), (← q r"cy:(A#num)ring"), (← q r"(j:A->A#num) x")] GALOIS_GROUP_FIXES) THEN ASM_REWRITE_TAC [I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do if ← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); pure (is_eq z1)) then (do let z6 ← (q r"ring_carrier(subfield_generated m {}:(A#num)ring)"); let z5 ← (do let z3 ← (do let z4 ← (pure th); pure (concl z4)); liftExcept (rhs z3)); pure (z5 == z6)) else pure false))))) THEN ASM SET_TAC []], ALL_TAC] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"f:A#num->A#num") THEN STRIP_TAC THEN ASM_SIMP_TAC [])

  let NUMBER_FIELD_PRIME_SUBFIELD_PRIMES_INFINITE ← prove
    r"!(l:A ring) P.
        field l /\ ring_char l = 0 /\
        INFINITE
         {q | prime_ideal (ring_of_integers(subfield_generated l {})) q /\
              ~(q = {ring_0 l}) /\ P q}
        ==> INFINITE
             {p | prime p /\
                  P(ideal_generated
                     (ring_of_integers(subfield_generated l {}))
                     {ring_of_num l p})}"
    (REPEAT GEN_TAC THEN REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN REWRITE_TAC [INFINITE, CONTRAPOS_THM] THEN DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\p. ideal_generated (ring_of_integers(subfield_generated l {}))
                               {ring_of_num (l:A ring) p})
          {p | prime p /\
               P(ideal_generated
                  (ring_of_integers(subfield_generated l {}))
                  {ring_of_num l p})}") THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE] THEN X_GEN_TAC (← q r"q:A->bool") THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"q:A->bool")] RING_OF_INTEGERS_PRIME_SUBFIELD_PRIME_IDEAL) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MONO_EXISTS THEN ASM_SMT_TAC [])

  let NUMBER_FIELD_FROBENIUS_CONGRUENCE_DERIVED_COSET ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(l:A ring) n c.
          number_field l /\ galois_extension(subfield_generated l {},l) I /\
          ~(n = 0) /\ (c EXP 2 == 1) (mod n)
          ==> ?a. a IN group_carrier
                        (galois_group(subfield_generated l {},l) I) /\
                  (!z. z IN ring_carrier l /\ ring_pow l z n = ring_1 l
                       ==> a z = ring_pow l z c) /\
                  !d. d IN derived_subgroup
                            (galois_group(subfield_generated l {},l) I)
                      ==> INFINITE
                           {p | prime p /\ (p == c) (mod n) /\
                                unramified (integer_ring,ring_of_integers l)
                                  (ring_of_int l)
                                  (ideal_generated integer_ring {&p}) /\
                                ?Q u. prime_ideal (ring_of_integers l) Q /\
                                      ring_of_num l p IN Q /\
                                      u IN group_carrier
                                            (galois_group
                                              (subfield_generated l {},l) I) /\
                                      group_carrier
                                       (subgroup_generated
                                         (galois_group
                                           (subfield_generated l {},l) I)
                                         {frobenius_element
                                           (subfield_generated l {},l) I
                                           (ring_of_integers l) Q}) =
                                      IMAGE (group_conjugation
                                              (galois_group
                                                (subfield_generated l {},l) I)
                                              u)
                                       (group_carrier
                                        (subgroup_generated
                                          (galois_group
                                            (subfield_generated l {},l) I)
                                          {a o d}))}"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"ring_char(l:A ring) = 0") ASSUME_TAC THENL [ASM_MESON_TAC [number_field], ALL_TAC] THEN SUBGOAL_THEN (← q r"coprime(c:num,n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(c EXP 2 == 1) (mod n)") THEN REWRITE_TAC [EXP_2] THEN CONV_TAC NUMBER_RULE, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"n:num")] NUMBER_FIELD_CYCLOTOMIC_OVERFIELD) THEN ASM_REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"m:(A#num)ring"), (← q r"j:A->A#num"), (← q r"z:A#num")] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (SPEC (← q r"c:num")))))))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"s0:A#num->A#num") STRIP_ASSUME_TAC) THEN FIRST_ASSUM (ASSUME_TAC o ((MATCH_MP NUMBER_FIELD_IMP_FIELD) o (checkM (fun th => (do let z38 ← (q r"number_field(m:(A#num)ring)"); let z37 ← (do let z36 ← (pure th); pure (concl z36)); pure (z37 == z38)))))) THEN SUBGOAL_THEN (← q r"integral_domain(m:(A#num)ring)") ASSUME_TAC THENL [ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_pow m (z:A#num) n = ring_1 m") ASSUME_TAC THENL [ASM_MESON_TAC [RING_POW_RING_ORDER], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"I:A->A"), (← q r"j:A->A#num"), (← q r"subfield_generated l {}:A ring"), (← q r"l:A ring"), (← q r"m:(A#num)ring")] GALOIS_GROUP_RESTRICTION_OVERFIELD) THEN ASM_SIMP_TAC [GALOIS_IMP_NORMAL_EXTENSION, I_O_ID] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:(A#num->A#num)->A->A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"!x. x IN group_carrier(galois_group(subfield_generated l {},m)
                                          (j:A->A#num))
          ==> (r:(A#num->A#num)->A->A) x IN
              group_carrier(galois_group(subfield_generated l {},l) I)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"group_homomorphism
         (galois_group(subfield_generated l {},m) (j:A->A#num),
          galois_group(subfield_generated l {},l) I)
         (r:(A#num->A#num)->A->A)") THEN REWRITE_TAC [group_homomorphism, SUBSET, FORALL_IN_IMAGE] THEN SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x y. x IN ring_carrier l /\ y IN ring_carrier l /\
            (j:A->A#num) x = j y ==> x = y") (LABEL_TAC "inj") THENL [MP_TAC (← ISPECL [(← q r"j:A->A#num"), (← q r"l:A ring"), (← q r"m:(A#num)ring")] RING_ISOMORPHISM_ONTO_SUBFIELD_IMAGE) THEN ASM_REWRITE_TAC [RING_ISOMORPHISM] THEN MESON_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"(r:(A#num->A#num)->A->A) s0") THEN CONJ_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN USE_THEN "inj" MATCH_MP_TAC THEN SUBGOAL_THEN (← q r"(r:(A#num->A#num)->A->A) s0 w IN ring_carrier l") ASSUME_TAC THENL [ASM_SMT_TAC [GALOIS_GROUP_IN_CARRIER], ALL_TAC] THEN ASM_SIMP_TAC [RING_POW] THEN FIRST_X_ASSUM (MP_TAC o ((SPECL [(← q r"s0:A#num->A#num"), (← q r"w:A")]) o (checkM (fun th => (do if ← (do if ← (do let z22 ← (do let z23 ← (pure th); pure (concl z23)); pure (is_forall z22)) then (do let z28 ← (pure 2); let z27 ← (do let z24 ← (do pure (Prod.fst (← (do let z25 ← (do let z26 ← (pure th); pure (concl z26)); pure (strip_forall z25))))); pure (length z24)); pure (z27 == z28)) else pure false) then (do let z29 ← (do let z30 ← (pure th); pure (concl z30)); canM (fun z31 => (do let z32 ← (pure z31); find_termM (fun z33 => (do let z35 ← (pure z33); let z34 ← (q r"r:(A#num->A#num)->A->A"); pure (z34 == z35))) z32)) z29) else pure false))))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN FIRST_ASSUM ((fun th => tactic_of do pure (ASM_SIMP_TAC [(← MATCH_MP RING_HOMOMORPHISM_POW th)])) o (checkM (fun th => (do let z21 ← (q r"ring_homomorphism(l,m) (j:A->A#num)"); let z20 ← (do let z19 ← (pure th); pure (concl z19)); pure (z20 == z21))))) THEN MP_TAC (← ISPECL [(← q r"m:(A#num)ring"), (← q r"z:A#num"), (← q r"n:num")] ROOTS_OF_UNITY_RING_ORDER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"(j:A->A#num) w")) o ((GEN_REWRITE_RULE id [EXTENSION]) o CONJUNCT1))) THEN REWRITE_TAC [IN_ELIM_THM, IN_IMAGE] THEN SUBGOAL_THEN (← q r"(j:A->A#num) w IN ring_carrier m /\ ring_pow m (j w) n = ring_1 m") (fun th => REWRITE_TAC [th]) THENL [FIRST_ASSUM ((fun th => tactic_of do pure (ASM_SIMP_TAC [(← GSYM (← MATCH_MP RING_HOMOMORPHISM_POW th))])) o (checkM (fun th => (do let z18 ← (q r"ring_homomorphism(l,m) (j:A->A#num)"); let z17 ← (do let z16 ← (pure th); pure (concl z16)); pure (z17 == z18))))) THEN ASM_SMT_TAC [RING_HOMOMORPHISM_IN_CARRIER, RING_HOMOMORPHISM_1], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"i:num") (SUBST1_TAC o CONJUNCT1)) THEN SUBGOAL_THEN (← q r"ring_homomorphism(m,m) (s0:A#num->A#num)") ASSUME_TAC THENL [ASM_SMT_TAC [GALOIS_GROUP_RING_HOMOMORPHISM], ALL_TAC] THEN FIRST_ASSUM (fun th => tactic_of do pure (ASM_SIMP_TAC [(← MATCH_MP RING_HOMOMORPHISM_POW th)])) THEN ASM_SIMP_TAC [RING_POW_POW] THEN AP_TERM_TAC THEN REWRITE_TAC [MULT_SYM], ALL_TAC] THEN X_GEN_TAC (← q r"d:A->A") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"galois_group(subfield_generated l {},m) (j:A->A#num)"), (← q r"galois_group(subfield_generated l {},l) (I:A->A)"), (← q r"r:(A#num->A#num)->A->A")] DERIVED_SUBGROUP_EPIMORPHIC_IMAGE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"d:A->A")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN ASM_REWRITE_TAC [IN_IMAGE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"t:A#num->A#num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(t:A#num->A#num) IN
      group_carrier(galois_group(subfield_generated l {},m) (j:A->A#num))") ASSUME_TAC THENL [ASM_SMT_TAC [SUBGROUP_DERIVED_SUBGROUP, SUBGROUP_OF_IMP_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(t:A#num->A#num) z = z") ASSUME_TAC THENL [MATCH_MP_TAC GALOIS_GROUP_DERIVED_SUBGROUP_ROOT_OF_UNITY THEN MAP_EVERY EXISTS_TAC [(← q r"j:A->A#num"), (← q r"subfield_generated l {}:A ring"), (← q r"m:(A#num)ring"), (← q r"n:num")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(r:(A#num->A#num)->A->A) (s0 o t) = r s0 o r t") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"galois_group(subfield_generated l {},m) (j:A->A#num)"), (← q r"galois_group(subfield_generated l {},l) (I:A->A)"), (← q r"r:(A#num->A#num)->A->A")] GROUP_HOMOMORPHISM_MUL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"s0:A#num->A#num"), (← q r"t:A#num->A#num")])) THEN ASM_REWRITE_TAC [(← CONJUNCT2 GALOIS_GROUP)], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"I:A->A"), (← q r"j:A->A#num"), (← q r"subfield_generated l {}:A ring"), (← q r"l:A ring"), (← q r"m:(A#num)ring"), (← q r"(r:(A#num->A#num)->A->A) s0 o (d:A->A)"), (← q r"(s0:A#num->A#num) o (t:A#num->A#num)"), (← q r"z:A#num"), (← q r"n:num"), (← q r"c:num")] NUMBER_FIELD_FROBENIUS_CONGRUENCE_OVERFIELD) THEN ASM_REWRITE_TAC [I_O_ID] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_SIMP_TAC [] THEN ASM_MESON_TAC [SUBGROUP_DERIVED_SUBGROUP, SUBGROUP_OF_IMP_SUBSET, SUBSET], MATCH_MP_TAC GALOIS_GROUP_COMPOSE THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o ((SPECL [(← q r"(s0:A#num->A#num) o (t:A#num->A#num)"), (← q r"x:A")]) o (checkM (fun th => (do if ← (do if ← (do let z2 ← (do let z3 ← (pure th); pure (concl z3)); pure (is_forall z2)) then (do let z8 ← (pure 2); let z7 ← (do let z4 ← (do pure (Prod.fst (← (do let z5 ← (do let z6 ← (pure th); pure (concl z6)); pure (strip_forall z5))))); pure (length z4)); pure (z7 == z8)) else pure false) then (do let z9 ← (do let z10 ← (pure th); pure (concl z10)); canM (fun z11 => (do let z12 ← (pure z11); find_termM (fun z13 => (do let z15 ← (pure z13); let z14 ← (q r"r:(A#num->A#num)->A->A"); pure (z14 == z15))) z12)) z9) else pure false))))) THEN ASM_SIMP_TAC [GALOIS_GROUP_COMPOSE], ASM_REWRITE_TAC [o_THM]], ALL_TAC] THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [(← CONJUNCT1 (← CONJUNCT2 SUBFIELD_GENERATED))] THEN DISCH_THEN (MP_TAC o (MATCH_MP (← ONCE_REWRITE_RULE [(← TAUT (← q r"a /\ b /\ c ==> d <=> c ==> a /\ b ==> d"))] NUMBER_FIELD_PRIME_SUBFIELD_PRIMES_INFINITE))) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ_ALT] INFINITE_SUPERSET) THEN GEN_REWRITE_TAC id [SUBSET] THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"p:num") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"p:num")] SPLITTING_TYPES_PRIME_SUBFIELD) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"&p:int")] PRIME_SUBFIELD_IDEAL_NORM_INTEGER) THEN ASM_REWRITE_TAC [RING_OF_INT_OF_NUM, INT_ABS_NUM, NUM_OF_INT_OF_NUM, INT_OF_NUM_EQ] THEN ANTS_TAC THENL [ASM_SMT_TAC [PRIME_0], ALL_TAC] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC [], MAP_EVERY EXISTS_TAC [(← q r"Q:A->bool"), (← q r"u:A->A")] THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"p:num")] RING_OF_INTEGERS_PRIME_SUBFIELD_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"Q:A->bool")) o (CONJUNCT2 o CONJUNCT2))) THEN ASM_SIMP_TAC [PRIME_IMP_RING_IDEAL] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC []])

  let NUMBER_FIELD_FROBENIUS_CONGRUENCE_Q ← prove
    r"!(l:A ring) a n c.
        number_field l /\ galois_extension(subfield_generated l {},l) I /\
        a IN group_carrier(galois_group(subfield_generated l {},l) I) /\
        ~(n = 0) /\ (c EXP 2 == 1) (mod n) /\
        fixed_field l
         (derived_subgroup(galois_group(subfield_generated l {},l) I))
        SUBSET
        ring_carrier
         (subfield_generated l
           {z | z IN ring_carrier l /\ ring_pow l z n = ring_1 l}) /\
        (!z. z IN ring_carrier l /\ ring_pow l z n = ring_1 l
             ==> a z = ring_pow l z c)
        ==> INFINITE
             {p | prime p /\ (p == c) (mod n) /\
                  unramified (integer_ring,ring_of_integers l)
                    (ring_of_int l) (ideal_generated integer_ring {&p}) /\
                  ?Q u. prime_ideal (ring_of_integers l) Q /\
                        ring_of_num l p IN Q /\
                        u IN group_carrier
                              (galois_group(subfield_generated l {},l) I) /\
                        group_carrier
                         (subgroup_generated
                           (galois_group(subfield_generated l {},l) I)
                           {frobenius_element (subfield_generated l {},l) I
                             (ring_of_integers l) Q}) =
                        IMAGE (group_conjugation
                                (galois_group(subfield_generated l {},l) I) u)
                         (group_carrier
                          (subgroup_generated
                            (galois_group(subfield_generated l {},l) I)
                            {a}))}"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"finite_extension(subfield_generated l {},l) (I:A->A)") ASSUME_TAC THENL [ASM_MESON_TAC [number_field], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"n:num"), (← q r"c:num")] NUMBER_FIELD_FROBENIUS_CONGRUENCE_DERIVED_COSET) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"b:A->A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(a:A->A) permutes ring_carrier l /\ (b:A->A) permutes ring_carrier l /\
    ring_homomorphism(l,l) a /\ ring_homomorphism(l,l) b") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [GALOIS_GROUP_PERMUTES, GALOIS_GROUP_RING_HOMOMORPHISM], ALL_TAC] THEN SUBGOAL_THEN (← q r"inverse (b:A->A) o (a:A->A) IN
    derived_subgroup(galois_group(subfield_generated l {},l) I)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"I:A->A"), (← q r"subfield_generated l {}:A ring"), (← q r"l:A ring"), (← q r"derived_subgroup(galois_group(subfield_generated l {},l) (I:A->A))")] GALOIS_GROUP_FIXED_FIELD) THEN ASM_REWRITE_TAC [SUBGROUP_DERIVED_SUBGROUP] THEN STRIP_TAC THEN FIRST_X_ASSUM (fun th => tactic_of do pure (GEN_REWRITE_TAC RAND_CONV [(← SYM th)])) THEN MP_TAC (← ISPECL [(← q r"I:A->A"), (← q r"inverse (b:A->A) o (a:A->A)"), (← q r"subfield_generated l {}:A ring"), (← q r"l:A ring"), (← q r"fixed_field l
        (derived_subgroup(galois_group(subfield_generated l {},l) (I:A->A)))")] IN_GALOIS_GROUP_INTERMEDIATE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC [GALOIS_GROUP_COMPOSE, GALOIS_GROUP_INVERSE] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [o_THM] THEN SUBGOAL_THEN (← q r"(a:A->A) x = (b:A->A) x") SUBST1_TAC THENL [ALL_TAC, ASM_SMT_TAC [PERMUTES_INVERSES]] THEN MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"l:A ring"), (← q r"a:A->A"), (← q r"b:A->A")] SUBFIELD_OF_HOMOMORPHIC_EQUALITIES) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"l:A ring"), (← q r"{x | x IN ring_carrier l /\ (a:A->A) x = (b:A->A) x}"), (← q r"{z | z IN ring_carrier l /\ ring_pow l z n = ring_1 (l:A ring)}")] SUBFIELD_GENERATED_MINIMAL) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_SIMP_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"(x:A) IN
      fixed_field l
       (derived_subgroup(galois_group(subfield_generated l {},l) I))") THEN UNDISCH_TAC (← q r"fixed_field l
       (derived_subgroup(galois_group(subfield_generated l {},l) I))
      SUBSET
      ring_carrier
       (subfield_generated l
         {z | z IN ring_carrier l /\ ring_pow l z n = ring_1 (l:A ring)})") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"inverse (b:A->A) o (a:A->A)"))) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(b:A->A) o inverse b o (a:A->A) = a") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [FUN_EQ_THM, o_THM] THEN ASM_SMT_TAC [PERMUTES_INVERSES])

  -- @@RETURN BEGIN
  return { NUMBER_FIELD_CYCLOTOMIC_OVERFIELD,
           NUMBER_FIELD_PRIME_SUBFIELD_PRIMES_INFINITE,
           NUMBER_FIELD_FROBENIUS_CONGRUENCE_DERIVED_COSET,
           NUMBER_FIELD_FROBENIUS_CONGRUENCE_Q }
  -- @@RETURN END

end HolANT.FrobeniusCongruence

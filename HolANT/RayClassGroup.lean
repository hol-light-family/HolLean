/- ========================================================================= -/
/- ANT: Ray class groups of a number field k for a modulus (m,s): m        -/
/- ========================================================================= -/
/- File: HolANT/RayClassGroup.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `ANT/ray_class_group.ml` (078839e), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/ant/ml2lean.py (disclosed; the user agreed to a converter for ANT/,
  2026-11-11) and checked against the .ml (quotations and tokens) and by
  tools/antrayclassgroupdiff; the rest is by hand.  Its `needs` closure is
  Library/binomial.ml, Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/wo.ml, Library/card.ml, Library/ringtheory.ml, Library/matroids.ml, Library/permutations.ml, Library/ring_det.ml, Library/fieldtheory.ml, Library/frag.ml, Library/grouptheory.ml, Library/ring_groups.ml, ANT/ideal_arith.ml, Library/products.ml, ANT/algmisc.ml, ANT/integral.ml, ANT/dedekind.ml, ANT/dedekind_struct.ml, ANT/dedekind_local.ml, ANT/dedekind_valuation.ml, Library/isum.ml, ANT/ideal_norm.ml, ANT/zlattice.ml, Library/floor.ml, ANT/numfield.ml, ANT/ring_of_integers.ml, ANT/norm_index.ml, ANT/classgroup.ml, ANT/classgroup_group.ml, ANT/fractional_ideals.ml, ANT/nf_valuation.ml, ANT/discriminant.ml, ANT/power_basis.ml, ANT/prime_split.ml, ANT/trace_form.ml, ANT/relative_split.ml, ANT/integrality.ml, ANT/fingen_group.ml, Multivariate/misc.ml, Multivariate/metric.ml, Multivariate/homology.ml, Multivariate/vectors.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Multivariate/moretop.ml, Multivariate/cauchy.ml, Multivariate/complex_ring.ml, Multivariate/complex_field.ml, ANT/complex_embeddings.ml, ANT/infinite_places.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionANT.RayClassGroup fills them).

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
import HolLibrary.Matroids
import HolLibrary.Permutations
import HolLibrary.RingDet
import HolLibrary.FieldTheory
import HolLibrary.Frag
import HolLibrary.GroupTheory
import HolLibrary.RingGroups
import HolANT.IdealArith
import HolLibrary.Products
import HolANT.Algmisc
import HolANT.Integral
import HolANT.Dedekind
import HolANT.DedekindStruct
import HolANT.DedekindLocal
import HolANT.DedekindValuation
import HolLibrary.Isum
import HolANT.IdealNorm
import HolANT.Zlattice
import HolLibrary.Floor
import HolANT.Numfield
import HolANT.RingOfIntegers
import HolANT.NormIndex
import HolANT.Classgroup
import HolANT.ClassgroupGroup
import HolANT.FractionalIdeals
import HolANT.NfValuation
import HolANT.Discriminant
import HolANT.PowerBasis
import HolANT.PrimeSplit
import HolANT.TraceForm
import HolANT.RelativeSplit
import HolANT.Integrality
import HolANT.FingenGroup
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
import HolANT.InfinitePlaces

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolANT.Prelude
open HolANT.IdealArith
open HolANT.Algmisc
open HolANT.Integral
open HolANT.Dedekind
open HolANT.DedekindStruct
open HolANT.DedekindLocal
open HolANT.DedekindValuation
open HolANT.IdealNorm
open HolANT.Zlattice
open HolANT.Numfield
open HolANT.RingOfIntegers
open HolANT.NormIndex
open HolANT.Classgroup
open HolANT.ClassgroupGroup
open HolANT.FractionalIdeals
open HolANT.NfValuation
open HolANT.Discriminant
open HolANT.PowerBasis
open HolANT.PrimeSplit
open HolANT.TraceForm
open HolANT.RelativeSplit
open HolANT.Integrality
open HolANT.FingenGroup
open HolANT.ComplexEmbeddings
open HolANT.InfinitePlaces

namespace HolANT.RayClassGroup

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ABELIAN_FRACTIONAL_IDEAL_GROUP ABELIAN_GROUP_NORMAL_SUBGROUP
   ABELIAN_QUOTIENT_GROUP ABELIAN_SUBGROUP_GENERATED
   CARRIER_SUBGROUP_GENERATED_SUBGROUP CLASS_GROUP DEDEKIND_RING_OF_INTEGERS
   EXTENSION FIELD_IMP_INTEGRAL_DOMAIN FIELD_INV_EQ_0 FIELD_NONTRIVIAL
   FIELD_UNIT FIELD_UNIT_GROUP FINITE_CLASS_GROUP FINITE_COMPLEX_EMBEDDINGS
   FINITE_CROSS FINITE_GROUP_KERNEL_IMAGE FINITE_IMAGE_FACTOR FINITE_POWERSET
   FINITE_SUBSET FORALL_IN_GSPEC FORALL_IN_IMAGE
   FRACTIONAL_IDEAL_CLASS_GROUP_EXACT FRACTIONAL_IDEAL_GROUP
   FRACTIONAL_IDEAL_PRINCIPAL FRACTIONAL_IDEAL_VALUATION_CARRIER
   FRACTIONAL_IDEAL_VALUATION_IMAGE FRACTIONAL_IDEAL_VALUATION_INV
   FRACTIONAL_IDEAL_VALUATION_MUL FRACTIONAL_IDEAL_VALUATION_PRINCIPAL
   GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET GROUP_HOMOMORPHISM
   GROUP_HOMOMORPHISM_DIV GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED
   GROUP_HOMOMORPHISM_PRINCIPAL_FRACTIONAL_IDEAL GROUP_ID GROUP_INV
   GROUP_MONOMORPHISM GROUP_MONOMORPHISM_EPIMORPHISM GROUP_MUL
   GROUP_SETINV_SUBGROUP_GENERATED GROUP_SETMUL_SUBGROUP_GENERATED
   IDEAL_CLASS_EQ IDEAL_VALUATION_EQ_0 INTEGRAL_DOMAIN_MUL_EQ_0
   INTEGRAL_DOMAIN_RING_OF_INTEGERS INT_ADD_LID INT_NEG_0 INT_OF_NUM_EQ IN_CROSS
   IN_DIFF IN_ELIM_THM IN_IMAGE IN_INTER IN_RING_IDEAL_0 IN_RING_IDEAL_ADD
   IN_RING_IDEAL_LMUL IN_RING_IDEAL_NEG IN_RING_IDEAL_RMUL IN_RING_IDEAL_SUB
   IN_SING IN_SUBGROUP_DIV I_THM NOT_IN_EMPTY NUMBER_FIELD_IDEAL_CLASS_COPRIME
   NUMBER_FIELD_IMP_FIELD NUMBER_FIELD_VALUATION_APPROXIMATION
   NUMBER_FIELD_VALUATION_FINITE NUMBER_FIELD_VALUATION_INTEGRAL
   NUMBER_FIELD_VALUATION_MUL NUMBER_FIELD_VALUATION_PRIME_IDEAL PAIR_EQ
   PRIME_IMP_PROPER_IDEAL PRIME_IMP_RING_IDEAL PROPER_IDEAL QUOTIENT_GROUP
   QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM QUOTIENT_RING_CARRIER
   REAL_EMBEDDINGS_MONOMORPHISM REAL_LT_MUL REAL_LT_SQUARE REAL_RING_CLAUSES
   RIGHT_COSET_EQ RIGHT_COSET_EQ_SUBGROUP RIGHT_COSET_ID
   RIGHT_COSET_SUBGROUP_GENERATED RING_0 RING_1 RING_ADD RING_COSET_EQ
   RING_HOMOMORPHISM_0 RING_HOMOMORPHISM_1 RING_HOMOMORPHISM_MUL
   RING_IDEAL_CARRIER RING_IDEAL_COPRIME_INVERTIBLE RING_IDEAL_EQ_CARRIER
   RING_IDEAL_IMP_FRACTIONAL_IDEAL RING_IDEAL_IMP_SUBSET RING_INV RING_INV_1
   RING_INV_INV RING_INV_MUL RING_MONOMORPHISM_IMP_HOMOMORPHISM RING_MUL
   RING_MUL_LZERO RING_MUL_RID RING_MUL_RINV RING_MUL_SYM RING_NEG_NEG
   RING_OF_INTEGERS RING_OF_INTEGERS_FINITE_QUOTIENT
   RING_OF_INTEGERS_FRACTION_FIELD RING_OF_INTEGERS_SUBSET RING_SUB
   RING_SUB_LZERO RING_SUB_REFL SUBGROUP_GENERATED_INDUCT
   SUBGROUP_GENERATED_MINIMAL SUBGROUP_GENERATED_MONO
   SUBGROUP_GENERATED_SUBSET_CARRIER SUBGROUP_GROUP_KERNEL
   SUBGROUP_OF_IMP_SUBSET SUBGROUP_OF_SUBGROUP_GENERATED_EQ
   SUBGROUP_SUBGROUP_GENERATED SUBSET SUBSET_ANTISYM UNIT_GROUP
   field_of_fractions group_div group_epimorphism group_exactness
   group_homomorphism group_image group_kernel ideal_class ideal_classes
   isomorphic_group prime_ideal real_embeddings ring_div ring_monomorphism
   ring_setadd subgroup_of : thm)
  deriving Inhabited

/-- What ray_class_group.ml uses from Session besides theorems. -/
structure RayClassGroupDeps where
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
  REAL_RING : term → ExceptT String IO thm
  core1 : CoreThms1

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)



/- ---------------------------------------------------------------------- -/
/- ray_class_group.ml phrases from line 66 to 689                         -/
/- ---------------------------------------------------------------------- -/

structure RayClassGroup01 where
  -- @@FIELDS
  REAL_SAME_SIGN_MUL_POS : thm
  NUMBER_FIELD_FINITE_PRIMES_CONTAINING : thm
  NUMBER_FIELD_COPRIME_INVERTIBLE : thm
  NUMBER_FIELD_COPRIME_FRACTION : thm
  REAL_EMBEDDING_RE_MUL : thm
  PRINCIPAL_FRACTIONAL_IDEAL_DIV : thm
  coprime_fractional_ideals : thm
  ray_principal_ideals : thm
  ray_class_group : thm
  COPRIME_FRACTIONAL_IDEALS_MONO : thm
  RAY_PRINCIPAL_IDEALS_MONO : thm
  COPRIME_FRACTIONAL_IDEALS_SUBGROUP : thm
  COPRIME_FRACTIONAL_IDEALS_INTEGRAL : thm
  RAY_GENERATOR_NOT_IN_PRIME : thm
  RAY_GENERATOR_VALUATION : thm
  RAY_GENERATOR_1 : thm
  RAY_GENERATOR_MUL : thm
  RAY_GENERATOR_SQUARE : thm
  RAY_PRINCIPAL_IDEALS_GENERATOR : thm
  RAY_PRINCIPAL_IDEALS_GENERATOR_DIV : thm
  RAY_PRINCIPAL_IDEALS_SUBSET : thm
  RAY_PRINCIPAL_IDEALS_SUBGROUP : thm
  IN_RAY_PRINCIPAL_IDEALS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupRayClassGroup01 [HolBase] (D : RayClassGroupDeps) :
    ExceptT String IO RayClassGroup01 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INT_ARITH_TAC, MESON_TAC, REAL_ARITH_TAC,
        REAL_RING, RING_RULE, SET_TAC, new_definition, .. } := D
  let { CARRIER_SUBGROUP_GENERATED_SUBGROUP, FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0,
        FIELD_NONTRIVIAL, FIELD_UNIT, FINITE_SUBSET, FORALL_IN_GSPEC,
        FRACTIONAL_IDEAL_GROUP, FRACTIONAL_IDEAL_PRINCIPAL,
        FRACTIONAL_IDEAL_VALUATION_CARRIER, FRACTIONAL_IDEAL_VALUATION_IMAGE,
        FRACTIONAL_IDEAL_VALUATION_INV, FRACTIONAL_IDEAL_VALUATION_MUL,
        FRACTIONAL_IDEAL_VALUATION_PRINCIPAL, GROUP_HOMOMORPHISM_DIV,
        GROUP_HOMOMORPHISM_PRINCIPAL_FRACTIONAL_IDEAL, GROUP_ID, GROUP_INV, GROUP_MUL,
        IDEAL_VALUATION_EQ_0, INTEGRAL_DOMAIN_MUL_EQ_0, INT_ADD_LID, INT_NEG_0,
        INT_OF_NUM_EQ, IN_ELIM_THM, IN_INTER, IN_RING_IDEAL_0, IN_RING_IDEAL_ADD,
        IN_RING_IDEAL_LMUL, IN_RING_IDEAL_NEG, IN_RING_IDEAL_SUB, IN_SUBGROUP_DIV,
        I_THM, NUMBER_FIELD_IMP_FIELD, NUMBER_FIELD_VALUATION_APPROXIMATION,
        NUMBER_FIELD_VALUATION_FINITE, NUMBER_FIELD_VALUATION_INTEGRAL,
        NUMBER_FIELD_VALUATION_MUL, NUMBER_FIELD_VALUATION_PRIME_IDEAL,
        PRIME_IMP_PROPER_IDEAL, PROPER_IDEAL, REAL_EMBEDDINGS_MONOMORPHISM,
        REAL_LT_MUL, REAL_LT_SQUARE, REAL_RING_CLAUSES, RING_0, RING_1, RING_ADD,
        RING_HOMOMORPHISM_0, RING_HOMOMORPHISM_1, RING_HOMOMORPHISM_MUL,
        RING_IDEAL_COPRIME_INVERTIBLE, RING_IDEAL_EQ_CARRIER,
        RING_IDEAL_IMP_FRACTIONAL_IDEAL, RING_IDEAL_IMP_SUBSET, RING_INV, RING_INV_1,
        RING_INV_INV, RING_INV_MUL, RING_MONOMORPHISM_IMP_HOMOMORPHISM, RING_MUL,
        RING_MUL_LZERO, RING_MUL_RID, RING_MUL_RINV, RING_MUL_SYM, RING_NEG_NEG,
        RING_OF_INTEGERS, RING_OF_INTEGERS_FRACTION_FIELD, RING_OF_INTEGERS_SUBSET,
        RING_SUB, RING_SUB_LZERO, RING_SUB_REFL, SUBGROUP_GENERATED_INDUCT,
        SUBGROUP_GENERATED_MINIMAL, SUBGROUP_GENERATED_MONO,
        SUBGROUP_GENERATED_SUBSET_CARRIER, SUBGROUP_OF_SUBGROUP_GENERATED_EQ,
        SUBGROUP_SUBGROUP_GENERATED, SUBSET, UNIT_GROUP, field_of_fractions, group_div,
        group_homomorphism, ring_div, ring_monomorphism, ring_setadd, subgroup_of, .. } := D.core1
  -- @@SCOPE END

  let REAL_SAME_SIGN_MUL_POS ← prove
    r"!u a b:real.
        ~(u = &0) /\ ~(a = &0) /\ ~(b = &0) /\ (&0 < a <=> &0 < b)
        ==> &0 < (u * a) * (u * b)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(u * a) * (u * b) = (u * u) * (a * b:real)") SUBST1_TAC THENL [CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [REAL_LT_SQUARE] THEN ASM_CASES_TAC (← q r"&0 < (a:real)") THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_MESON_TAC [], SUBGOAL_THEN (← q r"a * b = (--a) * (--b:real)") SUBST1_TAC THENL [CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC])

  let NUMBER_FIELD_FINITE_PRIMES_CONTAINING ← prove
    r"!k:A ring m.
        number_field k /\ ring_ideal (ring_of_integers k) m /\
        ~(m = {ring_0 k})
        ==> FINITE {P | prime_ideal (ring_of_integers k) P /\ m SUBSET P}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?t:A. t IN m /\ ~(t = ring_0 k)") STRIP_ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"m:A->bool")] IN_RING_IDEAL_0) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(t:A) IN ring_carrier(ring_of_integers k)") ASSUME_TAC THENL [ASM_MESON_TAC [RING_IDEAL_IMP_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(t:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
         ~(dedekind_valuation (ring_of_integers k,k) I P (t:A) = &0)}") THEN ASM_SIMP_TAC [NUMBER_FIELD_VALUATION_FINITE] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(t:A) IN P") ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool"), (← q r"t:A")] NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM SET_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC)

  let NUMBER_FIELD_COPRIME_INVERTIBLE ← prove
    r"!k:A ring m c.
        number_field k /\ ring_ideal (ring_of_integers k) m /\
        c IN ring_carrier(ring_of_integers k) /\
        (!P. prime_ideal (ring_of_integers k) P /\ m SUBSET P ==> ~(c IN P))
        ==> ?u. u IN ring_carrier(ring_of_integers k) /\ ~(u = ring_0 k) /\
                ring_sub k (ring_mul k u c) (ring_1 k) IN m"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"m:A->bool"), (← q r"c:A")] RING_IDEAL_COPRIME_INVERTIBLE) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"u:A") STRIP_ASSUME_TAC) THEN ASM_CASES_TAC (← q r"u:A = ring_0 k") THENL [EXISTS_TAC (← q r"ring_1 k:A") THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN ASM_SIMP_TAC [FIELD_NONTRIVIAL] THEN CONJ_TAC THENL [MESON_TAC [RING_OF_INTEGERS, RING_1], ALL_TAC] THEN SUBGOAL_THEN (← q r"m = ring_carrier(ring_of_integers k:A ring)") SUBST1_TAC THENL [ASM_SIMP_TAC [RING_IDEAL_EQ_CARRIER] THEN SUBGOAL_THEN (← q r"ring_1 (ring_of_integers k:A ring) =
        ring_neg (ring_of_integers k)
         (ring_sub k (ring_mul k u c) (ring_1 k))") SUBST1_TAC THENL [ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN SUBGOAL_THEN (← q r"(c:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN ASM_SIMP_TAC [RING_MUL_LZERO, RING_SUB_LZERO, RING_NEG_NEG, RING_1], MATCH_MP_TAC IN_RING_IDEAL_NEG THEN ASM_REWRITE_TAC []], ONCE_REWRITE_TAC [(← GSYM (← (do let z3 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z4 ← (pure 5); liftExcept (el z4 z3))))] THEN MATCH_MP_TAC RING_SUB THEN CONJ_TAC THENL [ONCE_REWRITE_TAC [(← GSYM (← (do let z1 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z2 ← (pure 4); liftExcept (el z2 z1))))] THEN MATCH_MP_TAC RING_MUL THEN ASM_REWRITE_TAC [] THEN MESON_TAC [RING_OF_INTEGERS, RING_1], MESON_TAC [RING_OF_INTEGERS, RING_1]]], EXISTS_TAC (← q r"u:A") THEN ASM_REWRITE_TAC []])

  let NUMBER_FIELD_COPRIME_FRACTION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring m x.
          number_field k /\ ring_ideal (ring_of_integers k) m /\
          ~(m = {ring_0 k}) /\ x IN ring_carrier k /\ ~(x = ring_0 k) /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               m SUBSET P
               ==> dedekind_valuation (ring_of_integers k,k) I P x = &0)
          ==> ?a b. a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
                    b IN ring_carrier(ring_of_integers k) /\ ~(b = ring_0 k) /\
                    (!P. prime_ideal (ring_of_integers k) P /\ m SUBSET P
                         ==> ~(a IN P) /\ ~(b IN P)) /\
                    x = ring_div k a b"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM ((LABEL_TAC "xval") o (checkM (fun z8 => (do let z9 ← (do let z10 ← (pure z8); pure (concl z10)); pure (is_forall z9))))) THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o ((SPEC (← q r"x:A")) o (CONJUNCT2 o (CONJUNCT2 o (GEN_REWRITE_RULE id [field_of_fractions]))))) THEN ASM_REWRITE_TAC [I_THM, RING_OF_INTEGERS] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"a0:A") (X_CHOOSE_THEN (← q r"b0:A") STRIP_ASSUME_TAC)) THEN SUBGOAL_THEN (← q r"(a0:A) IN ring_carrier k /\ (b0:A) IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(a0:A = ring_0 k)") ASSUME_TAC THENL [FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do let z7 ← (q r"ring_mul k b0 x = (a0:A)"); let z6 ← (do let z5 ← (pure th); pure (concl z5)); pure (z6 == z7)))))) THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN ABBREV_TAC (← q r"TP = {P | prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
                (m:A->bool) SUBSET P}") THEN SUBGOAL_THEN (← q r"FINITE(TP:(A->bool)->bool)") ASSUME_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{P | prime_ideal (ring_of_integers k) P /\ (m:A->bool) SUBSET P}") THEN ASM_SIMP_TAC [NUMBER_FIELD_FINITE_PRIMES_CONTAINING] THEN EXPAND_TAC "TP" THEN SET_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"TP:(A->bool)->bool"), (← q r"\P. --(dedekind_valuation (ring_of_integers k,k) I P (b0:A))")] NUMBER_FIELD_VALUATION_APPROXIMATION) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN EXPAND_TAC "TP" THEN SIMP_TAC [IN_ELIM_THM], REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"c:A") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cin") (LABEL_TAC "cout")))))] THEN SUBGOAL_THEN (← q r"!P. P IN TP <=>
          prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
          (m:A->bool) SUBSET P") ASSUME_TAC THENL [EXPAND_TAC "TP" THEN SIMP_TAC [IN_ELIM_THM], ALL_TAC] THEN SUBGOAL_THEN (← q r"!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &0 <= dedekind_valuation (ring_of_integers k,k) I P (a0:A) /\
              &0 <= dedekind_valuation (ring_of_integers k,k) I P (b0:A) /\
              dedekind_valuation (ring_of_integers k,k) I P a0 =
              dedekind_valuation (ring_of_integers k,k) I P b0 +
              dedekind_valuation (ring_of_integers k,k) I P x") (LABEL_TAC "base") THENL [REPEAT STRIP_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"a0:A")] NUMBER_FIELD_VALUATION_INTEGRAL), MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"b0:A")] NUMBER_FIELD_VALUATION_INTEGRAL), FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do let z4 ← (q r"ring_mul k b0 x = (a0:A)"); let z3 ← (do let z2 ← (pure th); pure (concl z2)); pure (z3 == z4)))))) THEN MATCH_MP_TAC NUMBER_FIELD_VALUATION_MUL] THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> dedekind_valuation (ring_of_integers k,k) I P
                (ring_mul k a0 c) =
              dedekind_valuation (ring_of_integers k,k) I P a0 +
              dedekind_valuation (ring_of_integers k,k) I P (c:A) /\
              dedekind_valuation (ring_of_integers k,k) I P
                (ring_mul k b0 c) =
              dedekind_valuation (ring_of_integers k,k) I P b0 +
              dedekind_valuation (ring_of_integers k,k) I P c") (LABEL_TAC "mul") THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC NUMBER_FIELD_VALUATION_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k})
          ==> &0 <= dedekind_valuation (ring_of_integers k,k) I P
                      (ring_mul k a0 (c:A)) /\
              &0 <= dedekind_valuation (ring_of_integers k,k) I P
                      (ring_mul k b0 c) /\
              ((m:A->bool) SUBSET P
               ==> dedekind_valuation (ring_of_integers k,k) I P
                     (ring_mul k a0 c) = &0 /\
                   dedekind_valuation (ring_of_integers k,k) I P
                     (ring_mul k b0 c) = &0)") (LABEL_TAC "val") THENL [X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN REMOVE_THEN "base" (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN REMOVE_THEN "mul" (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN REMOVE_THEN "cin" (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN REMOVE_THEN "cout" (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN REMOVE_THEN "xval" (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"(m:A->bool) SUBSET P") THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(ring_mul k a0 c:A = ring_0 k) /\ ~(ring_mul k b0 c = ring_0 k)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_mul k a0 c IN ring_carrier(ring_of_integers k) /\
      ring_mul k b0 (c:A) IN ring_carrier(ring_of_integers k)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [NUMBER_FIELD_VALUATION_INTEGRAL, RING_MUL] THEN CONJ_TAC THEN X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN REMOVE_THEN "val" (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN ASM_SIMP_TAC [], ALL_TAC] THEN MAP_EVERY EXISTS_TAC [(← q r"ring_mul k a0 (c:A)"), (← q r"ring_mul k b0 (c:A)")] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(P = {ring_0 k:A})") ASSUME_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC (← q r"~(m = {ring_0 k:A})") THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"m:A->bool")] IN_RING_IDEAL_0) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN ASM SET_TAC [], ALL_TAC] THEN REMOVE_THEN "val" (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [NUMBER_FIELD_VALUATION_PRIME_IDEAL] THEN INT_ARITH_TAC, REWRITE_TAC [ring_div] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"b0:A"), (← q r"c:A")] RING_INV_MUL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"a0:A"), (← q r"b0:A"), (← q r"c:A"), (← q r"ring_inv k b0:A"), (← q r"ring_inv k c:A"), (← q r"x:A")] (← RING_RULE (← q r"!r a0 b0 c ib ic x:A.
        a0 IN ring_carrier r /\ b0 IN ring_carrier r /\
        c IN ring_carrier r /\ ib IN ring_carrier r /\
        ic IN ring_carrier r /\ x IN ring_carrier r /\
        ring_mul r b0 ib = ring_1 r /\ ring_mul r c ic = ring_1 r /\
        ring_mul r b0 x = a0
        ==> x = ring_mul r (ring_mul r a0 c) (ring_mul r ib ic)"))) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [RING_INV, RING_MUL_RINV, FIELD_UNIT]])

  let REAL_EMBEDDING_RE_MUL ← prove
    r"!k:A ring g x y.
        field k /\ g IN real_embeddings k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> Re(g(ring_mul k x y)) = Re(g x) * Re(g y) /\
            (Re(g x) = &0 <=> x = ring_0 k)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"g:A->complex")] REAL_EMBEDDINGS_MONOMORPHISM) THEN ASM_REWRITE_TAC [ring_monomorphism] THEN STRIP_TAC THEN CONJ_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPECL [(← q r"x:A"), (← q r"y:A")]) o (MATCH_MP RING_HOMOMORPHISM_MUL))) THEN ASM_REWRITE_TAC [REAL_RING_CLAUSES], FIRST_ASSUM (MP_TAC o (MATCH_MP RING_HOMOMORPHISM_0)) THEN REWRITE_TAC [REAL_RING_CLAUSES] THEN DISCH_TAC THEN EQ_TAC THENL [ALL_TAC, DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC []] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [RING_0]])

  let PRINCIPAL_FRACTIONAL_IDEAL_DIV ← prove
    r"!k:A ring x y.
        number_field k /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> group_div (fractional_ideal_group (ring_of_integers k,k) I)
              (ring_span (ring_of_integers k,k) I {x})
              (ring_span (ring_of_integers k,k) I {y}) =
            ring_span (ring_of_integers k,k) I {ring_div k x y}"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A")] GROUP_HOMOMORPHISM_PRINCIPAL_FRACTIONAL_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o ((SPECL [(← q r"x:A"), (← q r"y:A")]) o (MATCH_MP GROUP_HOMOMORPHISM_DIV))) THEN ASM_SIMP_TAC [UNIT_GROUP, IN_ELIM_THM, FIELD_UNIT, group_div, ring_div] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REFL_TAC)

  let coprime_fractional_ideals ← new_definition
    r"coprime_fractional_ideals (k:A ring) (m:A->bool) =
    {J | fractional_ideal (ring_of_integers k,k) I J /\
         !P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
             m SUBSET P
             ==> fractional_ideal_valuation (ring_of_integers k,k) I P J =
                 &0}"

  let ray_principal_ideals ← new_definition
    r"ray_principal_ideals (k:A ring) (m:A->bool) (s:(A->complex)->bool) =
    group_carrier
     (subgroup_generated (fractional_ideal_group (ring_of_integers k,k) I)
       {ring_span (ring_of_integers k,k) I {a} | a |
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        ring_sub k a (ring_1 k) IN m /\
        !g. g IN s ==> &0 < Re(g a)})"

  let ray_class_group ← new_definition
    r"ray_class_group (k:A ring) (m:A->bool) (s:(A->complex)->bool) =
    quotient_group
     (subgroup_generated (fractional_ideal_group (ring_of_integers k,k) I)
                         (coprime_fractional_ideals k m))
     (ray_principal_ideals k m s)"

  let COPRIME_FRACTIONAL_IDEALS_MONO ← prove
    r"!(k:A ring) m m'.
        m SUBSET m'
        ==> coprime_fractional_ideals k m SUBSET
            coprime_fractional_ideals k m'"
    (REWRITE_TAC [coprime_fractional_ideals, SUBSET, IN_ELIM_THM] THEN MESON_TAC [])

  let RAY_PRINCIPAL_IDEALS_MONO ← prove
    r"!(k:A ring) m m' s s'.
        m SUBSET m' /\ s' SUBSET s
        ==> ray_principal_ideals k m s SUBSET
            ray_principal_ideals k m' s'"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [ray_principal_ideals] THEN MATCH_MP_TAC SUBGROUP_GENERATED_MONO THEN ASM SET_TAC [])

  let COPRIME_FRACTIONAL_IDEALS_SUBGROUP ← prove
    r"!k:A ring m.
        number_field k
        ==> coprime_fractional_ideals k m subgroup_of
            fractional_ideal_group (ring_of_integers k,k) I"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPEC (← q r"fractional_ideal_group (ring_of_integers k:A ring,k) I") GROUP_ID) THEN MP_TAC (← ISPEC (← q r"fractional_ideal_group (ring_of_integers k:A ring,k) I") GROUP_INV) THEN MP_TAC (← ISPEC (← q r"fractional_ideal_group (ring_of_integers k:A ring,k) I") GROUP_MUL) THEN ASM_SIMP_TAC [FRACTIONAL_IDEAL_GROUP, IN_ELIM_THM] THEN REPEAT DISCH_TAC THEN ASM_SIMP_TAC [subgroup_of, FRACTIONAL_IDEAL_GROUP, coprime_fractional_ideals, SUBSET, IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A")] FRACTIONAL_IDEAL_VALUATION_CARRIER) THEN ASM_SIMP_TAC [RING_OF_INTEGERS], REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A")] FRACTIONAL_IDEAL_VALUATION_INV) THEN ASM_SIMP_TAC [RING_OF_INTEGERS, INT_NEG_0], REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A")] FRACTIONAL_IDEAL_VALUATION_MUL) THEN ASM_SIMP_TAC [RING_OF_INTEGERS, INT_ADD_LID]])

  let COPRIME_FRACTIONAL_IDEALS_INTEGRAL ← prove
    r"!k:A ring m l.
        number_field k /\
        ring_ideal (ring_of_integers k) l /\ ~(l = {ring_0 k}) /\
        ring_setadd (ring_of_integers k) l m =
        ring_carrier(ring_of_integers k)
        ==> IMAGE I l IN coprime_fractional_ideals k m"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN REWRITE_TAC [coprime_fractional_ideals, IN_ELIM_THM] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"l:A->bool")] RING_IDEAL_IMP_FRACTIONAL_IDEAL) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS], ALL_TAC] THEN X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"P:A->bool"), (← q r"l:A->bool")] FRACTIONAL_IDEAL_VALUATION_IMAGE) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [INT_OF_NUM_EQ] THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"P:A->bool"), (← q r"l:A->bool")] IDEAL_VALUATION_EQ_0) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN FIRST_ASSUM (MP_TAC o ((MATCH_MP PRIME_IMP_PROPER_IDEAL) o (checkM (fun th => (do let z3 ← (q r"prime_ideal (ring_of_integers k) (P:A->bool)"); let z2 ← (do let z1 ← (pure th); pure (concl z1)); pure (z2 == z3)))))) THEN REWRITE_TAC [PROPER_IDEAL] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"~(ring_1 (ring_of_integers k:A ring) IN P)") THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"ring_1 (ring_of_integers k:A ring) IN
                ring_setadd (ring_of_integers k) l m") MP_TAC THENL [ASM_REWRITE_TAC [RING_1], ALL_TAC] THEN REWRITE_TAC [ring_setadd, IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"y:A") (X_CHOOSE_THEN (← q r"t:A") STRIP_ASSUME_TAC)) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM SET_TAC [])

  let RAY_GENERATOR_NOT_IN_PRIME ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring m a P.
          a IN ring_carrier(ring_of_integers k) /\
          ring_sub k a (ring_1 k) IN m /\
          prime_ideal (ring_of_integers k) P /\ m SUBSET P
          ==> ~(a IN P)"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC o ((MATCH_MP PRIME_IMP_PROPER_IDEAL) o (checkM (fun th => (do let z13 ← (q r"prime_ideal (ring_of_integers k) (P:A->bool)"); let z12 ← (do let z11 ← (pure th); pure (concl z11)); pure (z12 == z13)))))) THEN REWRITE_TAC [PROPER_IDEAL] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun th => (do if ← (do let z2 ← (do let z3 ← (pure th); pure (concl z3)); pure (is_neg z2)) then (do let z4 ← (do let z5 ← (pure th); pure (concl z5)); canM (fun z6 => (do let z7 ← (pure z6); find_termM (fun z8 => (do let z10 ← (pure z8); let z9 ← (q r"ring_1 (ring_of_integers k:A ring)"); pure (z9 == z10))) z7)) z4) else pure false)))) THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"ring_1 (ring_of_integers k:A ring) =
                  ring_sub (ring_of_integers k) a (ring_sub k a (ring_1 k))") SUBST1_TAC THENL [REWRITE_TAC [RING_OF_INTEGERS] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"a:A")] (← RING_RULE (← q r"!r a:A. a IN ring_carrier r
              ==> ring_1 r = ring_sub r a (ring_sub r a (ring_1 r))"))) THEN ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], MATCH_MP_TAC IN_RING_IDEAL_SUB THEN ASM SET_TAC []])

  let RAY_GENERATOR_VALUATION ← prove
    r"!k:A ring m a P.
        number_field k /\ ring_ideal (ring_of_integers k) m /\
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        ring_sub k a (ring_1 k) IN m /\
        prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
        m SUBSET P
        ==> dedekind_valuation (ring_of_integers k,k) I P a = &0"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"a:A"), (← q r"P:A->bool")] RAY_GENERATOR_NOT_IN_PRIME) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"P:A->bool"), (← q r"a:A")] NUMBER_FIELD_VALUATION_PRIME_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"a:A")] NUMBER_FIELD_VALUATION_INTEGRAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"P:A->bool"))) THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC)

  let RAY_GENERATOR_1 ← prove
    r"!k:A ring m s.
        number_field k /\ ring_ideal (ring_of_integers k) m /\
        s SUBSET real_embeddings k
        ==> ring_1 k IN ring_carrier(ring_of_integers k) /\
            ~(ring_1 k = ring_0 k) /\
            ring_sub k (ring_1 k) (ring_1 k) IN m /\
            (!g. g IN s ==> &0 < Re(g (ring_1 k)))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN ASM_SIMP_TAC [RING_SUB_REFL, RING_1, FIELD_NONTRIVIAL] THEN REPEAT CONJ_TAC THENL [MESON_TAC [RING_OF_INTEGERS, RING_1], MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"m:A->bool")] IN_RING_IDEAL_0) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS], X_GEN_TAC (← q r"g:A->complex") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"g:A->complex")] REAL_EMBEDDINGS_MONOMORPHISM) THEN ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)) THEN DISCH_THEN (MP_TAC o (MATCH_MP RING_HOMOMORPHISM_1)) THEN REWRITE_TAC [REAL_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC])

  let RAY_GENERATOR_MUL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring m s a b.
          number_field k /\ ring_ideal (ring_of_integers k) m /\
          s SUBSET real_embeddings k /\
          a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
          ring_sub k a (ring_1 k) IN m /\ (!g. g IN s ==> &0 < Re(g a)) /\
          b IN ring_carrier(ring_of_integers k) /\ ~(b = ring_0 k) /\
          ring_sub k b (ring_1 k) IN m /\ (!g. g IN s ==> &0 < Re(g b))
          ==> ring_mul k a b IN ring_carrier(ring_of_integers k) /\
              ~(ring_mul k a b = ring_0 k) /\
              ring_sub k (ring_mul k a b) (ring_1 k) IN m /\
              (!g. g IN s ==> &0 < Re(g (ring_mul k a b)))"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"(a:A) IN ring_carrier k /\ b IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN REPEAT CONJ_TAC THENL [ONCE_REWRITE_TAC [(← GSYM (← (do let z2 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z3 ← (pure 4); liftExcept (el z3 z2))))] THEN ASM_SIMP_TAC [RING_MUL], ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN], SUBGOAL_THEN (← q r"ring_sub k (ring_mul k a b) (ring_1 k) =
        ring_add (ring_of_integers k)
         (ring_mul (ring_of_integers k) a (ring_sub k b (ring_1 k)))
         (ring_sub k a (ring_1 k:A))") SUBST1_TAC THENL [REWRITE_TAC [RING_OF_INTEGERS] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"a:A"), (← q r"b:A")] (← RING_RULE (← q r"!r a b:A. a IN ring_carrier r /\ b IN ring_carrier r
                  ==> ring_sub r (ring_mul r a b) (ring_1 r) =
                      ring_add r (ring_mul r a (ring_sub r b (ring_1 r)))
                                 (ring_sub r a (ring_1 r))"))) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"g:A->complex") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"g:A->complex")] REAL_EMBEDDINGS_MONOMORPHISM) THEN ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM)) THEN DISCH_THEN (MP_TAC o ((SPECL [(← q r"a:A"), (← q r"b:A")]) o (MATCH_MP RING_HOMOMORPHISM_MUL))) THEN ASM_REWRITE_TAC [REAL_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC []])

  let RAY_GENERATOR_SQUARE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring m s w.
          number_field k /\ ring_ideal (ring_of_integers k) m /\
          s SUBSET real_embeddings k /\
          w IN ring_carrier(ring_of_integers k) /\ ~(w = ring_0 k) /\
          ring_sub k w (ring_1 k) IN m
          ==> ring_mul k w w IN ring_carrier(ring_of_integers k) /\
              ~(ring_mul k w w = ring_0 k) /\
              ring_sub k (ring_mul k w w) (ring_1 k) IN m /\
              (!g. g IN s ==> &0 < Re(g (ring_mul k w w)))"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"(w:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN REPEAT CONJ_TAC THENL [ONCE_REWRITE_TAC [(← GSYM (← (do let z4 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z5 ← (pure 4); liftExcept (el z5 z4))))] THEN ASM_SIMP_TAC [RING_MUL], ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN], SUBGOAL_THEN (← q r"ring_sub k (ring_mul k w w) (ring_1 k) =
        ring_mul (ring_of_integers k)
         (ring_add k w (ring_1 k)) (ring_sub k w (ring_1 k:A))") SUBST1_TAC THENL [REWRITE_TAC [RING_OF_INTEGERS] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A")] (← RING_RULE (← q r"!r w:A. w IN ring_carrier r
                ==> ring_sub r (ring_mul r w w) (ring_1 r) =
                    ring_mul r (ring_add r w (ring_1 r))
                               (ring_sub r w (ring_1 r))"))) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_REWRITE_TAC [] THEN ONCE_REWRITE_TAC [(← GSYM (← (do let z1 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z2 ← (pure 3); liftExcept (el z2 z1))))] THEN MATCH_MP_TAC RING_ADD THEN ASM_REWRITE_TAC [] THEN MESON_TAC [RING_OF_INTEGERS, RING_1]], X_GEN_TAC (← q r"g:A->complex") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"g:A->complex")] REAL_EMBEDDINGS_MONOMORPHISM) THEN ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN REWRITE_TAC [ring_monomorphism] THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o ((SPECL [(← q r"w:A"), (← q r"w:A")]) o (MATCH_MP RING_HOMOMORPHISM_MUL))) THEN ASM_REWRITE_TAC [REAL_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [REAL_LT_SQUARE] THEN FIRST_ASSUM (MP_TAC o (MATCH_MP RING_HOMOMORPHISM_0)) THEN REWRITE_TAC [REAL_RING_CLAUSES] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"w:A"), (← q r"ring_0 k:A")])) THEN ASM_SIMP_TAC [RING_0]])

  let RAY_PRINCIPAL_IDEALS_GENERATOR ← prove
    r"!k:A ring m s a.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        ring_sub k a (ring_1 k) IN m /\ (!g. g IN s ==> &0 < Re(g a))
        ==> ring_span (ring_of_integers k,k) I {a} IN
            ray_principal_ideals k m s"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [ray_principal_ideals] THEN MATCH_MP_TAC (← REWRITE_RULE [SUBSET] SUBGROUP_GENERATED_SUBSET_CARRIER) THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_SIMP_TAC [IN_INTER, FRACTIONAL_IDEAL_GROUP, IN_ELIM_THM] THEN CONJ_TAC THENL [MATCH_MP_TAC FRACTIONAL_IDEAL_PRINCIPAL THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], EXISTS_TAC (← q r"a:A") THEN ASM_REWRITE_TAC []])

  let RAY_PRINCIPAL_IDEALS_GENERATOR_DIV ← prove
    r"!k:A ring m s a b.
        number_field k /\
        a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
        ring_sub k a (ring_1 k) IN m /\ (!g. g IN s ==> &0 < Re(g a)) /\
        b IN ring_carrier(ring_of_integers k) /\ ~(b = ring_0 k) /\
        ring_sub k b (ring_1 k) IN m /\ (!g. g IN s ==> &0 < Re(g b))
        ==> ring_span (ring_of_integers k,k) I {ring_div k a b} IN
            ray_principal_ideals k m s"
    (REPEAT STRIP_TAC THEN wPart lhand (rand o rand) PRINCIPAL_FRACTIONAL_IDEAL_DIV THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC IN_SUBGROUP_DIV THEN REWRITE_TAC [ray_principal_ideals, SUBGROUP_SUBGROUP_GENERATED] THEN REWRITE_TAC [(← GSYM ray_principal_ideals)] THEN CONJ_TAC THEN MATCH_MP_TAC RAY_PRINCIPAL_IDEALS_GENERATOR THEN ASM_REWRITE_TAC [])

  let RAY_PRINCIPAL_IDEALS_SUBSET ← prove
    r"!k:A ring m s.
        number_field k /\ ring_ideal (ring_of_integers k) m
        ==> ray_principal_ideals k m s SUBSET coprime_fractional_ideals k m"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [ray_principal_ideals] THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_SIMP_TAC [COPRIME_FRACTIONAL_IDEALS_SUBGROUP] THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN GEN_REWRITE_TAC id [SUBSET] THEN REWRITE_TAC [FORALL_IN_GSPEC, coprime_fractional_ideals, IN_ELIM_THM] THEN X_GEN_TAC (← q r"a:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN ASM_SIMP_TAC [FRACTIONAL_IDEAL_PRINCIPAL] THEN X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"P:A->bool"), (← q r"a:A")] FRACTIONAL_IDEAL_VALUATION_PRINCIPAL) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RAY_GENERATOR_VALUATION THEN EXISTS_TAC (← q r"m:A->bool") THEN ASM_REWRITE_TAC [])

  let RAY_PRINCIPAL_IDEALS_SUBGROUP ← prove
    r"!k:A ring m s.
        number_field k /\ ring_ideal (ring_of_integers k) m
        ==> ray_principal_ideals k m s subgroup_of
            subgroup_generated
             (fractional_ideal_group (ring_of_integers k,k) I)
             (coprime_fractional_ideals k m)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [SUBGROUP_OF_SUBGROUP_GENERATED_EQ] THEN ASM_SIMP_TAC [CARRIER_SUBGROUP_GENERATED_SUBGROUP, COPRIME_FRACTIONAL_IDEALS_SUBGROUP, RAY_PRINCIPAL_IDEALS_SUBSET] THEN REWRITE_TAC [ray_principal_ideals, SUBGROUP_SUBGROUP_GENERATED])

  let IN_RAY_PRINCIPAL_IDEALS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring m s J.
          number_field k /\ ring_ideal (ring_of_integers k) m /\
          s SUBSET real_embeddings k
          ==> (J IN ray_principal_ideals k m s <=>
               ?a b. a IN ring_carrier(ring_of_integers k) /\ ~(a = ring_0 k) /\
                     ring_sub k a (ring_1 k) IN m /\
                     (!g. g IN s ==> &0 < Re(g a)) /\
                     b IN ring_carrier(ring_of_integers k) /\ ~(b = ring_0 k) /\
                     ring_sub k b (ring_1 k) IN m /\
                     (!g. g IN s ==> &0 < Re(g b)) /\
                     J = ring_span (ring_of_integers k,k) I {ring_div k a b})"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN EQ_TAC THENL [ALL_TAC, STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RAY_PRINCIPAL_IDEALS_GENERATOR_DIV THEN ASM_REWRITE_TAC []] THEN REWRITE_TAC [ray_principal_ideals] THEN SPEC_TAC ((← q r"J:A->bool"), (← q r"J:A->bool")) THEN MATCH_MP_TAC SUBGROUP_GENERATED_INDUCT THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!a:A. a IN ring_carrier(ring_of_integers k) ==> a IN ring_carrier k") ASSUME_TAC THENL [MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"s:(A->complex)->bool")] RAY_GENERATOR_1) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"J:A->bool") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN ((X_CHOOSE_THEN (← q r"a:A") STRIP_ASSUME_TAC) o CONJUNCT2) THEN MAP_EVERY EXISTS_TAC [(← q r"a:A"), (← q r"ring_1 k:A")] THEN ASM_SIMP_TAC [ring_div, RING_INV_1, RING_MUL_RID], MAP_EVERY EXISTS_TAC [(← q r"ring_1 k:A"), (← q r"ring_1 k:A")] THEN ASM_SIMP_TAC [FRACTIONAL_IDEAL_GROUP, ring_div, RING_INV_1, RING_MUL_RID, RING_1] THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A")] GROUP_HOMOMORPHISM_PRINCIPAL_FRACTIONAL_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (CONJUNCT1 o (CONJUNCT2 o (GEN_REWRITE_RULE id [group_homomorphism])))) THEN ASM_SIMP_TAC [UNIT_GROUP, FRACTIONAL_IDEAL_GROUP], X_GEN_TAC (← q r"J:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"a:A") (X_CHOOSE_THEN (← q r"b:A") STRIP_ASSUME_TAC)) THEN MAP_EVERY EXISTS_TAC [(← q r"b:A"), (← q r"a:A")] THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A")] GROUP_HOMOMORPHISM_PRINCIPAL_FRACTIONAL_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"ring_div k a (b:A)")) o (CONJUNCT1 o (CONJUNCT2 o (CONJUNCT2 o (GEN_REWRITE_RULE id [group_homomorphism])))))) THEN ASM_SIMP_TAC [UNIT_GROUP, IN_ELIM_THM, FIELD_UNIT, ring_div, RING_MUL, RING_INV, INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"a:A"), (← q r"ring_inv k b:A")] RING_INV_MUL) THEN ASM_SIMP_TAC [RING_INV] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC [RING_INV_INV, FIELD_UNIT, RING_MUL_SYM, RING_INV], MAP_EVERY X_GEN_TAC [(← q r"J1:A->bool"), (← q r"J2:A->bool")] THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"a:A") (X_CHOOSE_THEN (← q r"b:A") STRIP_ASSUME_TAC)) (X_CHOOSE_THEN (← q r"c:A") (X_CHOOSE_THEN (← q r"d:A") STRIP_ASSUME_TAC))) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"s:(A->complex)->bool"), (← q r"a:A"), (← q r"c:A")] RAY_GENERATOR_MUL) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"s:(A->complex)->bool"), (← q r"b:A"), (← q r"d:A")] RAY_GENERATOR_MUL) THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [(← q r"ring_mul k a (c:A)"), (← q r"ring_mul k b (d:A)")] THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A")] GROUP_HOMOMORPHISM_PRINCIPAL_FRACTIONAL_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o ((SPECL [(← q r"ring_div k a (b:A)"), (← q r"ring_div k c (d:A)")]) o (CONJUNCT2 o (CONJUNCT2 o (CONJUNCT2 o (GEN_REWRITE_RULE id [group_homomorphism])))))) THEN ASM_SIMP_TAC [UNIT_GROUP, IN_ELIM_THM, FIELD_UNIT, ring_div, RING_MUL, RING_INV, INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"b:A"), (← q r"d:A")] RING_INV_MUL) THEN ASM_SIMP_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC (← RING_RULE (← q r"!r a b c d:A.
        a IN ring_carrier r /\ b IN ring_carrier r /\
        c IN ring_carrier r /\ d IN ring_carrier r
        ==> ring_mul r (ring_mul r a b) (ring_mul r c d) =
            ring_mul r (ring_mul r a c) (ring_mul r b d)")) THEN ASM_SIMP_TAC [RING_INV]])

  -- @@RETURN BEGIN
  return { REAL_SAME_SIGN_MUL_POS, NUMBER_FIELD_FINITE_PRIMES_CONTAINING,
           NUMBER_FIELD_COPRIME_INVERTIBLE, NUMBER_FIELD_COPRIME_FRACTION,
           REAL_EMBEDDING_RE_MUL, PRINCIPAL_FRACTIONAL_IDEAL_DIV,
           coprime_fractional_ideals, ray_principal_ideals, ray_class_group,
           COPRIME_FRACTIONAL_IDEALS_MONO, RAY_PRINCIPAL_IDEALS_MONO,
           COPRIME_FRACTIONAL_IDEALS_SUBGROUP, COPRIME_FRACTIONAL_IDEALS_INTEGRAL,
           RAY_GENERATOR_NOT_IN_PRIME, RAY_GENERATOR_VALUATION, RAY_GENERATOR_1,
           RAY_GENERATOR_MUL, RAY_GENERATOR_SQUARE, RAY_PRINCIPAL_IDEALS_GENERATOR,
           RAY_PRINCIPAL_IDEALS_GENERATOR_DIV, RAY_PRINCIPAL_IDEALS_SUBSET,
           RAY_PRINCIPAL_IDEALS_SUBGROUP, IN_RAY_PRINCIPAL_IDEALS }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- ray_class_group.ml phrases from line 785 to 1309                       -/
/- ---------------------------------------------------------------------- -/

structure RayClassGroup02 where
  -- @@FIELDS
  RAY_CLASS_GROUP : thm
  ABELIAN_RAY_CLASS_GROUP : thm
  RAY_CLASS_PRINCIPAL_COSET_EQ : thm
  RAY_CLASS_GROUP_EPIMORPHISM : thm
  RAY_CLASS_GROUP_TRIVIAL_MODULUS : thm
  RAY_CLASS_RESIDUE_SIGN : thm
  RAY_CLASS_INTEGRAL_REPRESENTATIVE : thm
  FINITE_RAY_CLASS_GROUP : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupRayClassGroup02 [HolBase] (D : RayClassGroupDeps) (BRayClassGroup01 : RayClassGroup01) :
    ExceptT String IO RayClassGroup02 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, MESON_TAC, RING_RULE, SET_RULE, SET_TAC, .. } := D
  let { ABELIAN_FRACTIONAL_IDEAL_GROUP, ABELIAN_GROUP_NORMAL_SUBGROUP,
        ABELIAN_QUOTIENT_GROUP, ABELIAN_SUBGROUP_GENERATED,
        CARRIER_SUBGROUP_GENERATED_SUBGROUP, CLASS_GROUP, DEDEKIND_RING_OF_INTEGERS,
        EXTENSION, FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0, FIELD_NONTRIVIAL,
        FIELD_UNIT, FIELD_UNIT_GROUP, FINITE_CLASS_GROUP, FINITE_COMPLEX_EMBEDDINGS,
        FINITE_CROSS, FINITE_GROUP_KERNEL_IMAGE, FINITE_IMAGE_FACTOR, FINITE_POWERSET,
        FINITE_SUBSET, FORALL_IN_GSPEC, FORALL_IN_IMAGE,
        FRACTIONAL_IDEAL_CLASS_GROUP_EXACT, FRACTIONAL_IDEAL_GROUP,
        FRACTIONAL_IDEAL_PRINCIPAL, FRACTIONAL_IDEAL_VALUATION_PRINCIPAL,
        GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET, GROUP_HOMOMORPHISM,
        GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED, GROUP_MONOMORPHISM,
        GROUP_MONOMORPHISM_EPIMORPHISM, GROUP_SETINV_SUBGROUP_GENERATED,
        GROUP_SETMUL_SUBGROUP_GENERATED, IDEAL_CLASS_EQ, INTEGRAL_DOMAIN_MUL_EQ_0,
        INTEGRAL_DOMAIN_RING_OF_INTEGERS, IN_CROSS, IN_DIFF, IN_ELIM_THM, IN_IMAGE,
        IN_RING_IDEAL_ADD, IN_RING_IDEAL_LMUL, IN_RING_IDEAL_RMUL, IN_SING, I_THM,
        NOT_IN_EMPTY, NUMBER_FIELD_IDEAL_CLASS_COPRIME, NUMBER_FIELD_IMP_FIELD,
        PAIR_EQ, PRIME_IMP_RING_IDEAL, QUOTIENT_GROUP,
        QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM, QUOTIENT_RING_CARRIER, RIGHT_COSET_EQ,
        RIGHT_COSET_EQ_SUBGROUP, RIGHT_COSET_ID, RIGHT_COSET_SUBGROUP_GENERATED,
        RING_1, RING_COSET_EQ, RING_IDEAL_CARRIER, RING_INV, RING_MUL, RING_MUL_RINV,
        RING_OF_INTEGERS, RING_OF_INTEGERS_FINITE_QUOTIENT,
        RING_OF_INTEGERS_FRACTION_FIELD, RING_OF_INTEGERS_SUBSET, RING_SUB,
        SUBGROUP_GENERATED_MINIMAL, SUBGROUP_GROUP_KERNEL, SUBGROUP_OF_IMP_SUBSET,
        SUBGROUP_SUBGROUP_GENERATED, SUBSET, SUBSET_ANTISYM, field_of_fractions,
        group_epimorphism, group_exactness, group_homomorphism, group_image,
        group_kernel, ideal_class, ideal_classes, isomorphic_group, prime_ideal,
        real_embeddings, ring_div, subgroup_of, .. } := D.core1
  let { COPRIME_FRACTIONAL_IDEALS_INTEGRAL, COPRIME_FRACTIONAL_IDEALS_SUBGROUP,
        NUMBER_FIELD_COPRIME_FRACTION, NUMBER_FIELD_COPRIME_INVERTIBLE,
        PRINCIPAL_FRACTIONAL_IDEAL_DIV, RAY_GENERATOR_NOT_IN_PRIME,
        RAY_GENERATOR_SQUARE, RAY_PRINCIPAL_IDEALS_GENERATOR,
        RAY_PRINCIPAL_IDEALS_GENERATOR_DIV, RAY_PRINCIPAL_IDEALS_SUBGROUP,
        RAY_PRINCIPAL_IDEALS_SUBSET, REAL_EMBEDDING_RE_MUL, REAL_SAME_SIGN_MUL_POS,
        coprime_fractional_ideals, ray_class_group, ray_principal_ideals, .. } := BRayClassGroup01
  -- @@SCOPE END

  let RAY_CLASS_GROUP ← prove
    r"!k:A ring m s.
        number_field k /\ ring_ideal (ring_of_integers k) m
        ==> group_carrier(ray_class_group k m s) =
              {right_coset (fractional_ideal_group (ring_of_integers k,k) I)
                           (ray_principal_ideals k m s) J |
               J | J IN coprime_fractional_ideals k m} /\
            group_id(ray_class_group k m s) = ray_principal_ideals k m s /\
            group_inv(ray_class_group k m s) =
              group_setinv (fractional_ideal_group (ring_of_integers k,k) I) /\
            group_mul(ray_class_group k m s) =
              group_setmul (fractional_ideal_group (ring_of_integers k,k) I)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"ray_principal_ideals k m s normal_subgroup_of
    subgroup_generated (fractional_ideal_group (ring_of_integers k,k) I)
                       (coprime_fractional_ideals (k:A ring) m)") ASSUME_TAC THENL [ASM_SIMP_TAC [ABELIAN_GROUP_NORMAL_SUBGROUP, ABELIAN_SUBGROUP_GENERATED, ABELIAN_FRACTIONAL_IDEAL_GROUP, RAY_PRINCIPAL_IDEALS_SUBGROUP], ALL_TAC] THEN ASM_SIMP_TAC [ray_class_group, QUOTIENT_GROUP] THEN ASM_SIMP_TAC [CARRIER_SUBGROUP_GENERATED_SUBGROUP, COPRIME_FRACTIONAL_IDEALS_SUBGROUP] THEN REWRITE_TAC [RIGHT_COSET_SUBGROUP_GENERATED, GROUP_SETINV_SUBGROUP_GENERATED, GROUP_SETMUL_SUBGROUP_GENERATED])

  let ABELIAN_RAY_CLASS_GROUP ← prove
    r"!k:A ring m s.
        number_field k /\ ring_ideal (ring_of_integers k) m
        ==> abelian_group(ray_class_group k m s)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN REWRITE_TAC [ray_class_group] THEN MATCH_MP_TAC ABELIAN_QUOTIENT_GROUP THEN ASM_SIMP_TAC [ABELIAN_SUBGROUP_GENERATED, ABELIAN_FRACTIONAL_IDEAL_GROUP, RAY_PRINCIPAL_IDEALS_SUBGROUP])

  let RAY_CLASS_PRINCIPAL_COSET_EQ ← prove
    r"!k:A ring m s x y.
        number_field k /\
        x IN ring_carrier k /\ ~(x = ring_0 k) /\
        y IN ring_carrier k /\ ~(y = ring_0 k)
        ==> (right_coset (fractional_ideal_group (ring_of_integers k,k) I)
                         (ray_principal_ideals k m s)
                         (ring_span (ring_of_integers k,k) I {x}) =
             right_coset (fractional_ideal_group (ring_of_integers k,k) I)
                         (ray_principal_ideals k m s)
                         (ring_span (ring_of_integers k,k) I {y}) <=>
             ring_span (ring_of_integers k,k) I {ring_div k x y} IN
             ray_principal_ideals k m s)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN wPart lhand (lhand o rand) RIGHT_COSET_EQ THEN ANTS_TAC THENL [REWRITE_TAC [ray_principal_ideals, SUBGROUP_SUBGROUP_GENERATED] THEN ASM_SIMP_TAC [FRACTIONAL_IDEAL_GROUP, IN_ELIM_THM, FRACTIONAL_IDEAL_PRINCIPAL], DISCH_THEN SUBST1_TAC] THEN ASM_SIMP_TAC [PRINCIPAL_FRACTIONAL_IDEAL_DIV])

  let RAY_CLASS_GROUP_EPIMORPHISM ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring m s.
          number_field k /\ ring_ideal (ring_of_integers k) m /\
          ~(m = {ring_0 k})
          ==> ?f. group_epimorphism
                    (ray_class_group k m s,class_group(ring_of_integers k)) f /\
                  (!j. ring_ideal (ring_of_integers k) j /\ ~(j = {ring_0 k}) /\
                       IMAGE I j IN coprime_fractional_ideals k m
                       ==> f(right_coset
                              (fractional_ideal_group (ring_of_integers k,k) I)
                              (ray_principal_ideals k m s) (IMAGE I j)) =
                           ideal_class (ring_of_integers k) j) /\
                  (!J. J IN coprime_fractional_ideals k m
                       ==> (f(right_coset
                               (fractional_ideal_group (ring_of_integers k,k) I)
                               (ray_principal_ideals k m s) J) =
                            group_id(class_group(ring_of_integers k)) <=>
                            ?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                                J = ring_span (ring_of_integers k,k) I {x}))"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A")] FRACTIONAL_IDEAL_CLASS_GROUP_EXACT) THEN ASM_REWRITE_TAC [group_exactness, RING_OF_INTEGERS] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"f0:(A->bool)->(A->bool)->bool") STRIP_ASSUME_TAC) THEN FIRST_ASSUM ((LABEL_TAC "f0j") o (checkM (fun th => (do if ← (do let z16 ← (do let z17 ← (pure th); pure (concl z17)); pure (is_forall z16)) then (do let z18 ← (do let z19 ← (pure th); pure (concl z19)); canM (fun z20 => (do let z21 ← (pure z20); find_termM (fun z22 => (do let z24 ← (pure z22); let z23 ← (q r"ideal_class (ring_of_integers k:A ring)"); pure (z23 == z24))) z21)) z18) else pure false)))) THEN FIRST_ASSUM ((LABEL_TAC "exact") o (checkM (fun th => (do if ← (do let z11 ← (do let z12 ← (pure th); pure (concl z12)); pure (is_eq z11)) then (do let z14 ← (do let z15 ← (pure th); pure (concl z15)); let z13 ← (q r"f0:(A->bool)->(A->bool)->bool"); pure (free_in z13 z14)) else pure false)))) THEN SUBGOAL_THEN (← q r"!J. J IN group_carrier(fractional_ideal_group (ring_of_integers k,k) I)
          ==> ((f0:(A->bool)->(A->bool)->bool) J =
               group_id(class_group(ring_of_integers k)) <=>
               ?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                   J = ring_span (ring_of_integers k,k) I {x})") (LABEL_TAC "ker") THENL [X_GEN_TAC (← q r"J:A->bool") THEN DISCH_TAC THEN USE_THEN "exact" (MP_TAC o ((SPEC (← q r"J:A->bool")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [group_image, group_kernel, IN_ELIM_THM, IN_IMAGE] THEN ASM_SIMP_TAC [FIELD_UNIT_GROUP, IN_DIFF, IN_SING] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ray_principal_ideals k m s SUBSET
      group_kernel (fractional_ideal_group (ring_of_integers k,k) I,
                    class_group(ring_of_integers k))
                   (f0:(A->bool)->(A->bool)->bool)") ASSUME_TAC THENL [REWRITE_TAC [ray_principal_ideals] THEN MATCH_MP_TAC SUBGROUP_GENERATED_MINIMAL THEN ASM_SIMP_TAC [SUBGROUP_GROUP_KERNEL] THEN REMOVE_THEN "exact" (SUBST1_TAC o SYM) THEN REWRITE_TAC [group_image, SUBSET, FORALL_IN_GSPEC, IN_IMAGE] THEN X_GEN_TAC (← q r"a:A") THEN STRIP_TAC THEN EXISTS_TAC (← q r"a:A") THEN ASM_SIMP_TAC [FIELD_UNIT_GROUP, IN_DIFF, IN_SING] THEN ASM_SMT_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"ray_principal_ideals k m s normal_subgroup_of
      subgroup_generated (fractional_ideal_group (ring_of_integers k,k) I)
                         (coprime_fractional_ideals (k:A ring) m)") ASSUME_TAC THENL [ASM_SIMP_TAC [ABELIAN_GROUP_NORMAL_SUBGROUP, ABELIAN_SUBGROUP_GENERATED, ABELIAN_FRACTIONAL_IDEAL_GROUP, RAY_PRINCIPAL_IDEALS_SUBGROUP], ALL_TAC] THEN SUBGOAL_THEN (← q r"coprime_fractional_ideals (k:A ring) m SUBSET
      group_carrier(fractional_ideal_group (ring_of_integers k,k) I)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool")] COPRIME_FRACTIONAL_IDEALS_SUBGROUP) THEN ASM_SIMP_TAC [SUBGROUP_OF_IMP_SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"subgroup_generated (fractional_ideal_group (ring_of_integers k,k) I)
                          (coprime_fractional_ideals (k:A ring) m)"), (← q r"class_group(ring_of_integers k:A ring)"), (← q r"ray_principal_ideals (k:A ring) m s"), (← q r"f0:(A->bool)->(A->bool)->bool")] QUOTIENT_GROUP_UNIVERSAL_EPIMORPHISM) THEN ASM_SIMP_TAC [CARRIER_SUBGROUP_GENERATED_SUBGROUP, COPRIME_FRACTIONAL_IDEALS_SUBGROUP] THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [group_epimorphism] THEN ASM_SIMP_TAC [GROUP_HOMOMORPHISM_FROM_SUBGROUP_GENERATED, CARRIER_SUBGROUP_GENERATED_SUBGROUP, COPRIME_FRACTIONAL_IDEALS_SUBGROUP] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [MATCH_MP_TAC (← SET_RULE (← q r"!f:(A->bool)->(A->bool)->bool s t u.
            t SUBSET s /\ IMAGE f s SUBSET u ==> IMAGE f t SUBSET u")) THEN EXISTS_TAC (← q r"group_carrier
             (fractional_ideal_group (ring_of_integers k:A ring,k) I)") THEN ASM_REWRITE_TAC [] THEN FIRST_ASSUM (MP_TAC o ((GEN_REWRITE_RULE id [GROUP_HOMOMORPHISM]) o (checkM (fun th => (do let z4 ← (do let z5 ← (pure th); pure (concl z5)); canM (fun z6 => (do let z9 ← (pure z6); let z8 ← (q r"group_homomorphism               (fractional_ideal_group (r:A ring,k:A ring) (h:A->A),                G:((A->bool)->bool)group)               (f:(A->bool)->(A->bool)->bool)"); let z7 ← (pure []); term_match z7 z8 z9)) z4))))) THEN SIMP_TAC [], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_IMAGE] THEN X_GEN_TAC (← q r"c:(A->bool)->bool") THEN ASM_SIMP_TAC [CLASS_GROUP, DEDEKIND_RING_OF_INTEGERS] THEN REWRITE_TAC [ideal_classes, IN_ELIM_THM, RING_OF_INTEGERS] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"i:A->bool") STRIP_ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"i:A->bool"), (← q r"m:A->bool")] NUMBER_FIELD_IDEAL_CLASS_COPRIME) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"l:A->bool") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"ring_ideal (ring_of_integers k) l /\ ~(l = {ring_0 k:A})") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"(l:A->bool) IN ideal_class (ring_of_integers k) i") THEN REWRITE_TAC [ideal_class, IN_ELIM_THM, RING_OF_INTEGERS] THEN SIMP_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"IMAGE (I:A->A) l") THEN CONJ_TAC THENL [ASM_SIMP_TAC [] THEN wPart Except.ok (lhand o rand) IDEAL_CLASS_EQ THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_RING_OF_INTEGERS] THEN REWRITE_TAC [RING_OF_INTEGERS] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COPRIME_FRACTIONAL_IDEALS_INTEGRAL THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC], REWRITE_TAC [group_kernel] THEN SUBGOAL_THEN (← q r"group_carrier(subgroup_generated
             (fractional_ideal_group (ring_of_integers k,k) I)
             (coprime_fractional_ideals (k:A ring) m)) =
          coprime_fractional_ideals k m") SUBST1_TAC THENL [MATCH_MP_TAC CARRIER_SUBGROUP_GENERATED_SUBGROUP THEN MATCH_MP_TAC COPRIME_FRACTIONAL_IDEALS_SUBGROUP THEN FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"s:(A->complex)->bool")] RAY_PRINCIPAL_IDEALS_SUBSET) THEN ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"ray_principal_ideals k m s SUBSET
          group_kernel (fractional_ideal_group (ring_of_integers k,k) I,
                        class_group(ring_of_integers k))
                       (f0:(A->bool)->(A->bool)->bool)") THEN REWRITE_TAC [group_kernel] THEN SET_TAC []], DISCH_THEN (X_CHOOSE_THEN (← q r"f:((A->bool)->bool)->(A->bool)->bool") (CONJUNCTS_THEN2 ASSUME_TAC ((LABEL_TAC "univ") o (REWRITE_RULE [RIGHT_COSET_SUBGROUP_GENERATED])))) THEN EXISTS_TAC (← q r"f:((A->bool)->bool)->(A->bool)->bool") THEN REWRITE_TAC [ray_class_group] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN CONJ_TAC THEN X_GEN_TAC (← q r"J:A->bool") THEN STRIP_TAC THENL [USE_THEN "univ" (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP th (← ASSUME (← q r"IMAGE (I:A->A) J IN coprime_fractional_ideals k m")))])) THEN USE_THEN "f0j" MATCH_MP_TAC THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC, USE_THEN "univ" (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP th (← ASSUME (← q r"(J:A->bool) IN coprime_fractional_ideals k m")))])) THEN REMOVE_THEN "ker" MATCH_MP_TAC THEN FIRST_X_ASSUM (MATCH_MP_TAC o ((REWRITE_RULE [SUBSET]) o (checkM (fun th => (do let z3 ← (q r"coprime_fractional_ideals (k:A ring) m SUBSET          group_carrier(fractional_ideal_group (ring_of_integers k,k) I)"); let z2 ← (do let z1 ← (pure th); pure (concl z1)); pure (z2 == z3)))))) THEN FIRST_ASSUM ACCEPT_TAC]])

  let RAY_CLASS_GROUP_TRIVIAL_MODULUS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring.
          number_field k
          ==> ray_class_group k (ring_carrier(ring_of_integers k)) {}
              isomorphic_group class_group(ring_of_integers k)"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ABBREV_TAC (← q r"O = ring_carrier(ring_of_integers k:A ring)") THEN SUBGOAL_THEN (← q r"ring_ideal (ring_of_integers k) (O:A->bool) /\
                  ~(O = {ring_0 k:A})") STRIP_ASSUME_TAC THENL [EXPAND_TAC "O" THEN REWRITE_TAC [RING_IDEAL_CARRIER] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"ring_1 k:A")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_SING] THEN MP_TAC (← ISPEC (← q r"ring_of_integers k:A ring") RING_1) THEN REWRITE_TAC [RING_OF_INTEGERS] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_SIMP_TAC [FIELD_NONTRIVIAL], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"O:A->bool"), (← q r"{}:(A->complex)->bool")] RAY_CLASS_GROUP_EPIMORPHISM) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"f:((A->bool)->bool)->(A->bool)->bool") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (fun (_ : thm) => ALL_TAC) (LABEL_TAC "ker")))) THEN REWRITE_TAC [isomorphic_group] THEN EXISTS_TAC (← q r"f:((A->bool)->bool)->(A->bool)->bool") THEN REWRITE_TAC [(← GSYM GROUP_MONOMORPHISM_EPIMORPHISM)] THEN ASM_REWRITE_TAC [GROUP_MONOMORPHISM] THEN CONJ_TAC THENL [FIRST_ASSUM (ACCEPT_TAC o (CONJUNCT1 o (GEN_REWRITE_RULE id [group_epimorphism]))), ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> ring_span (ring_of_integers k,k) I {x} IN
                ray_principal_ideals k O {}") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o ((SPEC (← q r"x:A")) o (CONJUNCT2 o (CONJUNCT2 o ((GEN_REWRITE_RULE id [field_of_fractions]) o (checkM (fun th => (do let z24 ← (q r"field_of_fractions (ring_of_integers k:A ring,k) I"); let z23 ← (do let z22 ← (pure th); pure (concl z22)); pure (z23 == z24))))))))) THEN ASM_REWRITE_TAC [I_THM, RING_OF_INTEGERS] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"a:A") (X_CHOOSE_THEN (← q r"b:A") STRIP_ASSUME_TAC)) THEN SUBGOAL_THEN (← q r"(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(a:A = ring_0 k)") ASSUME_TAC THENL [FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do let z21 ← (q r"ring_mul k b x = (a:A)"); let z20 ← (do let z19 ← (pure th); pure (concl z19)); pure (z20 == z21)))))) THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN SUBGOAL_THEN (← q r"x = ring_div k a (b:A)") SUBST1_TAC THENL [REWRITE_TAC [ring_div] THEN FIRST_X_ASSUM (SUBST1_TAC o (SYM o (checkM (fun th => (do let z18 ← (q r"ring_mul k b x = (a:A)"); let z17 ← (do let z16 ← (pure th); pure (concl z16)); pure (z17 == z18)))))) THEN MATCH_MP_TAC (← RING_RULE (← q r"!r b x ib:A. b IN ring_carrier r /\ x IN ring_carrier r /\
                     ib IN ring_carrier r /\ ring_mul r b ib = ring_1 r
                     ==> x = ring_mul r (ring_mul r b x) ib")) THEN ASM_SIMP_TAC [RING_INV, RING_MUL_RINV, FIELD_UNIT], MATCH_MP_TAC RAY_PRINCIPAL_IDEALS_GENERATOR_DIV THEN ASM_REWRITE_TAC [NOT_IN_EMPTY] THEN EXPAND_TAC "O" THEN ONCE_REWRITE_TAC [(← GSYM (← (do let z13 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z14 ← (pure 5); liftExcept (el z14 z13))))] THEN CONJ_TAC THEN MATCH_MP_TAC RING_SUB THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPEC (← q r"ring_of_integers k:A ring") RING_1) THEN REWRITE_TAC [RING_OF_INTEGERS] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"C:(A->bool)->bool") THEN REWRITE_TAC [group_kernel, IN_ELIM_THM, IN_SING] THEN ASM_SIMP_TAC [RAY_CLASS_GROUP, IN_ELIM_THM] THEN EQ_TAC THENL [DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"J:A->bool") STRIP_ASSUME_TAC) MP_TAC) THEN FIRST_X_ASSUM (SUBST_ALL_TAC o (checkM (fun th => (do if ← (do let z7 ← (do let z8 ← (pure th); pure (concl z8)); pure (is_eq z7)) then (do let z12 ← (q r"C:(A->bool)->bool"); let z11 ← (do let z9 ← (do let z10 ← (pure th); pure (concl z10)); liftExcept (lhs z9)); pure (z11 == z12)) else pure false)))) THEN USE_THEN "ker" (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP th (← ASSUME (← q r"(J:A->bool) IN coprime_fractional_ideals k O")))])) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"x:A") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (SUBST_ALL_TAC o (checkM (fun th => (do if ← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); pure (is_eq z1)) then (do let z6 ← (q r"J:A->bool"); let z5 ← (do let z3 ← (do let z4 ← (pure th); pure (concl z4)); liftExcept (lhs z3)); pure (z5 == z6)) else pure false)))) THEN wPart Except.ok (lhand o rand) RIGHT_COSET_EQ_SUBGROUP THEN ANTS_TAC THENL [REWRITE_TAC [ray_principal_ideals, SUBGROUP_SUBGROUP_GENERATED] THEN ASM_SIMP_TAC [FRACTIONAL_IDEAL_GROUP, IN_ELIM_THM, FRACTIONAL_IDEAL_PRINCIPAL], DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC []], DISCH_THEN SUBST1_TAC THEN CONJ_TAC THENL [EXISTS_TAC (← q r"group_id(fractional_ideal_group (ring_of_integers k,k) (I:A->A))") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"O:A->bool")] COPRIME_FRACTIONAL_IDEALS_SUBGROUP) THEN ASM_SIMP_TAC [subgroup_of], CONV_TAC SYM_CONV THEN MATCH_MP_TAC RIGHT_COSET_ID THEN REWRITE_TAC [ray_principal_ideals, GROUP_CARRIER_SUBGROUP_GENERATED_SUBSET]], FIRST_ASSUM (MP_TAC o (CONJUNCT1 o (CONJUNCT2 o ((GEN_REWRITE_RULE id [group_homomorphism]) o (CONJUNCT1 o (GEN_REWRITE_RULE id [group_epimorphism])))))) THEN ASM_SIMP_TAC [RAY_CLASS_GROUP]]])

  let RAY_CLASS_RESIDUE_SIGN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring m s c c'.
          number_field k /\ ring_ideal (ring_of_integers k) m /\
          s SUBSET real_embeddings k /\
          c IN ring_carrier(ring_of_integers k) /\ ~(c = ring_0 k) /\
          c' IN ring_carrier(ring_of_integers k) /\ ~(c' = ring_0 k) /\
          (!P. prime_ideal (ring_of_integers k) P /\ m SUBSET P
               ==> ~(c' IN P)) /\
          ring_sub k c c' IN m /\
          (!g. g IN s ==> (&0 < Re(g c) <=> &0 < Re(g c')))
          ==> ring_span (ring_of_integers k,k) I {ring_div k c c'} IN
              ray_principal_ideals k m s"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"(c:A) IN ring_carrier k /\ (c':A) IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"c':A")] NUMBER_FIELD_COPRIME_INVERTIBLE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"u:A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(u:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x y:A. x IN ring_carrier(ring_of_integers k) /\
              y IN ring_carrier(ring_of_integers k)
              ==> ring_mul k x y IN ring_carrier(ring_of_integers k)") ASSUME_TAC THENL [ONCE_REWRITE_TAC [(← GSYM (← (do let z2 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z3 ← (pure 4); liftExcept (el z3 z2))))] THEN SIMP_TAC [RING_MUL], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_div k c c' =
      ring_div k (ring_mul k (ring_mul k u c) (ring_mul k u c'))
                 (ring_mul k (ring_mul k u c') (ring_mul k u (c':A)))") SUBST1_TAC THENL [REWRITE_TAC [ring_div] THEN MATCH_MP_TAC (← RING_RULE (← q r"!r c c2 u ic id:A.
        c IN ring_carrier r /\ c2 IN ring_carrier r /\ u IN ring_carrier r /\
        ic IN ring_carrier r /\ id IN ring_carrier r /\
        ring_mul r c2 ic = ring_1 r /\
        ring_mul r (ring_mul r (ring_mul r u c2) (ring_mul r u c2)) id =
        ring_1 r
        ==> ring_mul r c ic =
            ring_mul r (ring_mul r (ring_mul r u c) (ring_mul r u c2))
                       id")) THEN ASM_SIMP_TAC [RING_INV, RING_MUL, RING_MUL_RINV, FIELD_UNIT, INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN MATCH_MP_TAC RAY_PRINCIPAL_IDEALS_GENERATOR_DIV THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"s:(A->complex)->bool"), (← q r"ring_mul k u (c':A)")] RAY_GENERATOR_SQUARE) THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN, RING_MUL], SUBGOAL_THEN (← q r"ring_sub k (ring_mul k (ring_mul k u c) (ring_mul k u c')) (ring_1 k) =
        ring_add (ring_of_integers k)
         (ring_add (ring_of_integers k)
           (ring_mul (ring_of_integers k) (ring_mul k u c)
             (ring_sub k (ring_mul k u c') (ring_1 k)))
           (ring_mul (ring_of_integers k) u (ring_sub k c c')))
         (ring_sub k (ring_mul k u c') (ring_1 k:A))") SUBST1_TAC THENL [REWRITE_TAC [RING_OF_INTEGERS] THEN UNDISCH_TAC (← q r"(u:A) IN ring_carrier k") THEN UNDISCH_TAC (← q r"(c:A) IN ring_carrier k") THEN UNDISCH_TAC (← q r"(c':A) IN ring_carrier k") THEN CONV_TAC RING_RULE, MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC IN_RING_IDEAL_ADD THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THEN MATCH_MP_TAC IN_RING_IDEAL_LMUL THEN ASM_SIMP_TAC []], X_GEN_TAC (← q r"g:A->complex") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(g:A->complex) IN real_embeddings k") ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [REAL_EMBEDDING_RE_MUL, RING_MUL] THEN MATCH_MP_TAC REAL_SAME_SIGN_MUL_POS THEN ASM_SIMP_TAC [REAL_EMBEDDING_RE_MUL] THEN ASM_SMT_TAC []])

  let RAY_CLASS_INTEGRAL_REPRESENTATIVE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k:A ring m s x.
          number_field k /\ ring_ideal (ring_of_integers k) m /\
          ~(m = {ring_0 k}) /\ s SUBSET real_embeddings k /\
          x IN ring_carrier k /\ ~(x = ring_0 k) /\
          (!P. prime_ideal (ring_of_integers k) P /\ ~(P = {ring_0 k}) /\
               m SUBSET P
               ==> dedekind_valuation (ring_of_integers k,k) I P x = &0)
          ==> ?c. c IN ring_carrier(ring_of_integers k) /\ ~(c = ring_0 k) /\
                  (!P. prime_ideal (ring_of_integers k) P /\ m SUBSET P
                       ==> ~(c IN P)) /\
                  ring_span (ring_of_integers k,k) I {ring_div k c x} IN
                  ray_principal_ideals k m s"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"x:A")] NUMBER_FIELD_COPRIME_FRACTION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"a:A") (X_CHOOSE_THEN (← q r"b:A") STRIP_ASSUME_TAC)) THEN FIRST_X_ASSUM (SUBST_ALL_TAC o (checkM (fun th => (do let z11 ← (q r"x = ring_div k a (b:A)"); let z10 ← (do let z9 ← (pure th); pure (concl z9)); pure (z10 == z11))))) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"b:A")] NUMBER_FIELD_COPRIME_INVERTIBLE) THEN ASM_SIMP_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"u:A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(a:A) IN ring_carrier k /\ (b:A) IN ring_carrier k /\
      (u:A) IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x y:A. x IN ring_carrier(ring_of_integers k) /\
              y IN ring_carrier(ring_of_integers k)
              ==> ring_mul k x y IN ring_carrier(ring_of_integers k)") ASSUME_TAC THENL [ONCE_REWRITE_TAC [(← GSYM (← (do let z7 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z8 ← (pure 4); liftExcept (el z8 z7))))] THEN SIMP_TAC [RING_MUL], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"s:(A->complex)->bool"), (← q r"ring_mul k u (b:A)")] RAY_GENERATOR_SQUARE) THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN] THEN STRIP_TAC THEN EXISTS_TAC (← q r"ring_mul k (ring_mul k a u) (ring_mul k u (b:A))") THEN REPEAT CONJ_TAC THENL [ASM_SIMP_TAC [], ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN, RING_MUL], X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(ring_mul k u (b:A) IN P)") ASSUME_TAC THENL [MATCH_MP_TAC RAY_GENERATOR_NOT_IN_PRIME THEN EXISTS_TAC (← q r"k:A ring") THEN EXISTS_TAC (← q r"m:A->bool") THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x y:A. x IN ring_carrier(ring_of_integers k) /\
                y IN ring_carrier(ring_of_integers k) /\
                ring_mul k x y IN P
                ==> x IN P \/ y IN P") ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (CONJUNCT2 o ((GEN_REWRITE_RULE id [prime_ideal]) o (checkM (fun th => (do let z6 ← (q r"prime_ideal (ring_of_integers k) (P:A->bool)"); let z5 ← (do let z4 ← (pure th); pure (concl z4)); pure (z5 == z6))))))) THEN REWRITE_TAC [RING_OF_INTEGERS], ALL_TAC] THEN SUBGOAL_THEN (← q r"~((u:A) IN P)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~(ring_mul k u (b:A) IN P)") THEN REWRITE_TAC [] THEN ONCE_REWRITE_TAC [(← GSYM (← (do let z2 ← (pure (CONJUNCTS RING_OF_INTEGERS)); let z3 ← (pure 4); liftExcept (el z3 z2))))] THEN MATCH_MP_TAC IN_RING_IDEAL_RMUL THEN ASM_SMT_TAC [PRIME_IMP_RING_IDEAL], ALL_TAC] THEN ASM_SMT_TAC [], SUBGOAL_THEN (← q r"ring_div k (ring_mul k (ring_mul k a u) (ring_mul k u b))
                   (ring_div k a b) =
        ring_mul k (ring_mul k u b) (ring_mul k u (b:A))") SUBST1_TAC THENL [REWRITE_TAC [ring_div] THEN MATCH_MP_TAC (← RING_RULE (← q r"!r a b u ib ix:A.
          a IN ring_carrier r /\ b IN ring_carrier r /\ u IN ring_carrier r /\
          ib IN ring_carrier r /\ ix IN ring_carrier r /\
          ring_mul r b ib = ring_1 r /\
          ring_mul r (ring_mul r a ib) ix = ring_1 r
          ==> ring_mul r (ring_mul r (ring_mul r a u) (ring_mul r u b)) ix =
              ring_mul r (ring_mul r u b) (ring_mul r u b)")) THEN EXISTS_TAC (← q r"ring_inv k b:A") THEN ASM_SIMP_TAC [RING_INV, RING_MUL, RING_MUL_RINV, FIELD_UNIT, INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0], MATCH_MP_TAC RAY_PRINCIPAL_IDEALS_GENERATOR THEN ASM_SIMP_TAC []]])

  let FINITE_RAY_CLASS_GROUP ← prove
    r"!k:A ring m s.
        number_field k /\ ring_ideal (ring_of_integers k) m /\
        ~(m = {ring_0 k}) /\ s SUBSET real_embeddings k
        ==> FINITE(group_carrier(ray_class_group k m s))"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP NUMBER_FIELD_IMP_FIELD)) THEN MP_TAC (← ISPEC (← q r"k:A ring") RING_OF_INTEGERS_FRACTION_FIELD) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"s:(A->complex)->bool")] RAY_CLASS_GROUP_EPIMORPHISM) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"f:((A->bool)->bool)->(A->bool)->bool") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (fun (_ : thm) => ALL_TAC) (LABEL_TAC "ker")))) THEN MATCH_MP_TAC (← ISPECL [(← q r"ray_class_group (k:A ring) m s"), (← q r"class_group(ring_of_integers k:A ring)"), (← q r"f:((A->bool)->bool)->(A->bool)->bool")] FINITE_GROUP_KERNEL_IMAGE) THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [group_epimorphism])) THEN ASM_SIMP_TAC [FINITE_CLASS_GROUP] THEN ABBREV_TAC (← q r"X = {c:A | c IN ring_carrier(ring_of_integers k) /\ ~(c = ring_0 k) /\
               !P. prime_ideal (ring_of_integers k) P /\ m SUBSET P
                   ==> ~(c IN P)}") THEN SUBGOAL_THEN (← q r"!c:A. c IN X <=>
          c IN ring_carrier(ring_of_integers k) /\ ~(c = ring_0 k) /\
          !P. prime_ideal (ring_of_integers k) P /\ m SUBSET P ==> ~(c IN P)") (LABEL_TAC "X") THENL [EXPAND_TAC "X" THEN SIMP_TAC [IN_ELIM_THM], ALL_TAC] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\c. right_coset (fractional_ideal_group (ring_of_integers k,k) I)
                           (ray_principal_ideals k m s)
                           (ring_span (ring_of_integers k,k) I {c:A})) X") THEN CONJ_TAC THENL [MATCH_MP_TAC (← ISPECL [(← q r"\c. right_coset (fractional_ideal_group (ring_of_integers k,k) I)
                       (ray_principal_ideals k m s)
                       (ring_span (ring_of_integers k,k) I {c:A})"), (← q r"\c:A. ring_coset (ring_of_integers k) m c,
             {g | g IN s /\ &0 < Re(g c)}"), (← q r"X:A->bool")] FINITE_IMAGE_FACTOR) THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"ring_carrier(quotient_ring (ring_of_integers k:A ring) m) CROSS
        {t:(A->complex)->bool | t SUBSET s}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_CROSS THEN CONJ_TAC THENL [MATCH_MP_TAC RING_OF_INTEGERS_FINITE_QUOTIENT THEN ASM_REWRITE_TAC [], MATCH_MP_TAC FINITE_POWERSET THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"complex_embeddings(k:A ring)") THEN ASM_SIMP_TAC [FINITE_COMPLEX_EMBEDDINGS] THEN UNDISCH_TAC (← q r"(s:(A->complex)->bool) SUBSET real_embeddings k") THEN REWRITE_TAC [real_embeddings] THEN SET_TAC []], REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_CROSS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"c:A") THEN DISCH_TAC THEN CONJ_TAC THENL [ALL_TAC, SET_TAC []] THEN ASM_SIMP_TAC [QUOTIENT_RING_CARRIER, IN_ELIM_THM] THEN EXISTS_TAC (← q r"c:A") THEN REWRITE_TAC [] THEN REMOVE_THEN "X" (MP_TAC o (SPEC (← q r"c:A"))) THEN ASM_SIMP_TAC []], MAP_EVERY X_GEN_TAC [(← q r"c:A"), (← q r"c':A")] THEN REWRITE_TAC [PAIR_EQ] THEN STRIP_TAC THEN USE_THEN "X" (MP_TAC o (SPEC (← q r"c:A"))) THEN USE_THEN "X" (MP_TAC o (SPEC (← q r"c':A"))) THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(c:A) IN ring_carrier k /\ (c':A) IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN wPart Except.ok (lhand o rand) RAY_CLASS_PRINCIPAL_COSET_EQ THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC RAY_CLASS_RESIDUE_SIGN THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"m:A->bool"), (← q r"c:A"), (← q r"c':A")] RING_COSET_EQ) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS], X_GEN_TAC (← q r"g:A->complex") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"g:A->complex")) o ((GEN_REWRITE_RULE id [EXTENSION]) o (checkM (fun th => (do if ← (do let z13 ← (do let z14 ← (pure th); pure (concl z14)); pure (is_eq z13)) then (do let z15 ← (do let z16 ← (pure th); pure (concl z16)); canM (fun z17 => (do let z18 ← (pure z17); find_termM (fun z19 => (do let z21 ← (pure z19); let z20 ← (q r"Re"); pure (z20 == z21))) z18)) z15) else pure false)))))) THEN ASM_REWRITE_TAC [IN_ELIM_THM]]], REWRITE_TAC [SUBSET, group_kernel, IN_ELIM_THM, IN_IMAGE] THEN X_GEN_TAC (← q r"C:(A->bool)->bool") THEN ASM_SIMP_TAC [RAY_CLASS_GROUP, IN_ELIM_THM] THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"J:A->bool") STRIP_ASSUME_TAC) MP_TAC) THEN FIRST_X_ASSUM (SUBST_ALL_TAC o (checkM (fun th => (do if ← (do let z7 ← (do let z8 ← (pure th); pure (concl z8)); pure (is_eq z7)) then (do let z12 ← (q r"C:(A->bool)->bool"); let z11 ← (do let z9 ← (do let z10 ← (pure th); pure (concl z10)); liftExcept (lhs z9)); pure (z11 == z12)) else pure false)))) THEN USE_THEN "ker" (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP th (← ASSUME (← q r"(J:A->bool) IN coprime_fractional_ideals k m")))])) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"x:A") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (SUBST_ALL_TAC o (checkM (fun th => (do if ← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); pure (is_eq z1)) then (do let z6 ← (q r"J:A->bool"); let z5 ← (do let z3 ← (do let z4 ← (pure th); pure (concl z4)); liftExcept (lhs z3)); pure (z5 == z6)) else pure false)))) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"m:A->bool"), (← q r"s:(A->complex)->bool"), (← q r"x:A")] RAY_CLASS_INTEGRAL_REPRESENTATIVE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"P:A->bool") THEN STRIP_TAC THEN UNDISCH_TAC (← q r"ring_span (ring_of_integers k,k) I {x:A} IN
        coprime_fractional_ideals k m") THEN REWRITE_TAC [coprime_fractional_ideals, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"P:A->bool")) o CONJUNCT2)) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"ring_of_integers k:A ring"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"P:A->bool"), (← q r"x:A")] FRACTIONAL_IDEAL_VALUATION_PRINCIPAL) THEN ASM_REWRITE_TAC [RING_OF_INTEGERS] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [], DISCH_THEN (X_CHOOSE_THEN (← q r"c:A") STRIP_ASSUME_TAC)] THEN EXISTS_TAC (← q r"c:A") THEN SUBGOAL_THEN (← q r"(c:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_SMT_TAC [RING_OF_INTEGERS_SUBSET, SUBSET], ALL_TAC] THEN REMOVE_THEN "X" (fun th => REWRITE_TAC [th]) THEN ASM_REWRITE_TAC [] THEN CONV_TAC SYM_CONV THEN wPart Except.ok (lhand o rand) RAY_CLASS_PRINCIPAL_COSET_EQ THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC])

  -- @@RETURN BEGIN
  return { RAY_CLASS_GROUP, ABELIAN_RAY_CLASS_GROUP, RAY_CLASS_PRINCIPAL_COSET_EQ,
           RAY_CLASS_GROUP_EPIMORPHISM, RAY_CLASS_GROUP_TRIVIAL_MODULUS,
           RAY_CLASS_RESIDUE_SIGN, RAY_CLASS_INTEGRAL_REPRESENTATIVE,
           FINITE_RAY_CLASS_GROUP }
  -- @@RETURN END

end HolANT.RayClassGroup

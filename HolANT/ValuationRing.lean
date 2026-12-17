/- ========================================================================= -/
/- ANT: Valuation rings, intrinsically and as valuation subrings of ...    -/
/- ========================================================================= -/
/- File: HolANT/ValuationRing.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `ANT/valuation_ring.ml` (078839e), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/ant/ml2lean.py (disclosed; the user agreed to a converter for ANT/,
  2026-11-11) and checked against the .ml (quotations and tokens) and by
  tools/antvaluationringdiff; the rest is by hand.  Its `needs` closure is
  Library/binomial.ml, Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/wo.ml, Library/card.ml, Library/ringtheory.ml, Library/matroids.ml, Library/permutations.ml, Library/ring_det.ml, Library/fieldtheory.ml, ANT/integral.ml, ANT/ideal_arith.ml, Library/products.ml, ANT/algmisc.ml, ANT/dedekind.ml, ANT/dedekind_struct.ml, ANT/dedekind_local.ml, ANT/dedekind_valuation.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionANT.ValuationRing fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left.  The `do` macro of HolCore/OcamlOrder.lean
  (HolLight.Syntax) binds each statement's `(← ...)` actions in that order,
  so quotations and rules (MESON, ARITH_RULE, ...) run as in HOL Light;
  where a rule is bound by a `let` before the proof, it is bound in OCaml's
  order.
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
import HolANT.Integral
import HolANT.IdealArith
import HolLibrary.Products
import HolANT.Algmisc
import HolANT.Dedekind
import HolANT.DedekindStruct
import HolANT.DedekindLocal
import HolANT.DedekindValuation

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolANT.Prelude
open HolANT.Integral
open HolANT.IdealArith
open HolANT.Algmisc
open HolANT.Dedekind
open HolANT.DedekindStruct
open HolANT.DedekindLocal
open HolANT.DedekindValuation

namespace HolANT.ValuationRing

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES ADD_SUB ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD BEZOUT_RING_2
   CARRIER_SUBFIELD_GENERATED_SUBFIELD CARRIER_SUBRING_GENERATED_SUBRING
   CARRIER_SUBRING_OF COEFF_ABOVE_DEG
   COEFF_COMPOSE COEFF_IN_CARRIER_ALT DEDEKIND_VALUATION_ADD
   DEDEKIND_VALUATION_INV DEDEKIND_VALUATION_MUL
   DEDEKIND_VALUATION_RING_LOCALIZATION
   DEDEKIND_VALUATION_WEAK_APPROXIMATION DE_MORGAN_THM
   DVR DVR_DEDEKIND_VALUATION
   DVR_IDEALS_TOTALLY_ORDERED DVR_IDEAL_MAXIMAL_POW
   DVR_IFF_LOCAL_DEDEKIND DVR_IMP_DEDEKIND
   EMPTY_GSPEC EMPTY_SUBSET EQ_SYM_EQ EQ_TRANS ETA_AX EXISTS_PAIR_THM
   EXISTS_UNIQUE EXTENSION FIELD_IMP_INTEGRAL_DOMAIN FIELD_INV_EQ_0
   FIELD_MUL_LINV FIELD_MUL_RINV
   FIELD_NONTRIVIAL FIELD_OF_FRACTIONS_FRACTION_RING FIELD_POW_EQ_0
   FIELD_SUBFIELD_GENERATED FIELD_UNIT FINITE_IMAGE FINITE_NUMSEG
   FINITE_NUMSEG_LT FINITE_SING
   FINITE_SUBSET_UNIONS_CHAIN FORALL_IN_GSPEC FORALL_IN_IMAGE
   FORALL_PAIR_THM FORALL_UNWIND_THM2 FST
   FUN_IN_IMAGE IDEAL_GENERATED_0 IDEAL_GENERATED_ADJOIN_EXPLICIT
   IDEAL_GENERATED_ADJOIN_INV IDEAL_GENERATED_ADJOIN_ROOT_UNIT
   IDEAL_GENERATED_EQ_0 IDEAL_GENERATED_EXPLICIT IDEAL_GENERATED_INC
   IDEAL_GENERATED_MINIMAL IDEAL_GENERATED_MONO
   IDEAL_GENERATED_RING_IDEAL IDEAL_GENERATED_SING
   IDEAL_POW_PRINCIPAL IMAGE_I IMP_CONJ IMP_IMP INSERT_SUBSET
   INTEGRALLY_CLOSED_ALT INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING
   INTEGRAL_DOMAIN_MUL_EQ_0 INTEGRAL_DOMAIN_POW_EQ_0
   INTEGRAL_DOMAIN_QUOTIENT_RING
   INTEGRAL_DOMAIN_REGULAR INTEGRAL_DOMAIN_SUBRING_GENERATED
   INTEGRAL_ELEMENT_EXPLICIT INTEGRAL_ELEMENT_IMAGE
   INTEGRAL_ELEMENT_IN_ADJOIN_INV INTEGRAL_ELEMENT_OVER_SUBRING
   INT_IMAGE INT_LE_REFL INT_MUL_EQ_1
   INT_MUL_LID INT_MUL_LZERO INT_OF_NUM_SUC INT_WOP IN_CROSS
   IN_ELIM_THM IN_IDEAL_GENERATED_SELF IN_IDEAL_GENERATED_SING
   IN_IDEAL_GENERATED_SING_EQ IN_IMAGE IN_INSERT IN_INTER IN_INTERS IN_NUMSEG
   IN_RING_IDEAL_0 IN_RING_IDEAL_LMUL IN_RING_IDEAL_RMUL
   IN_RING_POLYNOMIAL_CARRIER_COMPOSE IN_SING
   IN_SUBFIELD_INV IN_SUBRING_0 IN_SUBRING_1 IN_SUBRING_MUL IN_SUBRING_POW
   IN_UNIONS IN_UNIV ISOMORPHIC_RING_DVR ISOMORPHIC_RING_FIELDNESS I_DEF
   I_THM LEFT_IMP_EXISTS_THM LE_0
   LOCAL_RING_MAXIMAL_IDEAL_NONUNITS LT MAXIMAL_IDEAL_0
   MAXIMAL_IDEAL_EXISTS MAXIMAL_IMP_PRIME_IDEAL MAXIMAL_IMP_RING_IDEAL
   MAXIMAL_SUPERIDEAL_EXISTS MEMBER_NOT_EMPTY MONIC_SUBRING_GENERATED
   MONO_EXISTS MONO_OR NOT_EXISTS_THM
   PAIR_EQ PID PID_EQ_NOETHERIAN_BEZOUT_DOMAIN PID_IMP_INTEGRAL_DOMAIN
   PID_IMP_NOETHERIAN_RING POLY_CONST POLY_EXTEND_CONST POLY_EXTEND_CONST_VARPOW
   POLY_EXTEND_EVALUATE POLY_EXTEND_FROM_SUBRING_GENERATED
   POLY_EXTEND_RING_SUM POLY_EXTEND_UNIVARIATE
   POLY_EXTEND_VAR : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (POLY_TOP_EQ_0 POLY_VAR PRIME_IDEAL_IMP_SUBSET PRIME_IMP_RING_IDEAL PROD_RING
   PROPER_IDEAL_ALT PROPER_IDEAL_IDEAL_GENERATED_SING PSUBSET
   QUOTIENT_RING_CARRIER RIGHT_FORALL_IMP_THM RING_0 RING_1 RING_ADD
   RING_ADD_ASSOC RING_ADD_LDISTRIB RING_ADD_LNEG
   RING_ADD_LZERO RING_ADD_RNEG RING_ADD_RZERO RING_DIV
   RING_DIVIDES_0 RING_DIVIDES_HOMOMORPHIC_IMAGE
   RING_HOMOMORPHISM_0 RING_HOMOMORPHISM_1
   RING_HOMOMORPHISM_INCLUSION RING_HOMOMORPHISM_INV
   RING_HOMOMORPHISM_IN_CARRIER RING_HOMOMORPHISM_MUL RING_HOMOMORPHISM_PAIRED
   RING_HOMOMORPHISM_POLY_EXTEND RING_HOMOMORPHISM_POW
   RING_HOMOMORPHISM_RING_COSET RING_HOMOMORPHISM_SUM RING_IDEAL_IDEAL_GENERATED
   RING_IDEAL_IMP_SUBSET RING_IDEAL_POLY_COMMON_ROOT RING_IDEAL_RING_KERNEL
   RING_INV RING_INV_0 RING_INV_INV
   RING_INV_MUL RING_INV_SUBFIELD_GENERATED
   RING_ISOMORPHISM_IMP_EPIMORPHISM
   RING_ISOMORPHISM_IMP_HOMOMORPHISM
   RING_ISOMORPHISM_LOCALIZATION_SATURATION
   RING_ISOMORPHISM_ONTO_IMAGE RING_LINV_UNIQUE RING_MONOMORPHISM_ALT
   RING_MONOMORPHISM_IMP_HOMOMORPHISM RING_MONOMORPHISM_INCLUSION
   RING_MUL RING_MULTSYS_POWERS RING_MULTSYS_REGULAR
   RING_MUL_ASSOC RING_MUL_LID RING_MUL_LZERO
   RING_MUL_POW RING_MUL_RID RING_MUL_RZERO
   RING_NEG RING_NEG_0 RING_NEG_EQ_0 RING_POLYNOMIAL
   RING_POLYNOMIAL_CONST RING_POLYNOMIAL_MUL RING_POLYNOMIAL_POW
   RING_POLYNOMIAL_VAR RING_POW RING_POW_1
   RING_POW_ADD RING_POW_INV RING_POW_IN_IDEAL_POW RING_POW_IN_PRIME_IDEAL
   RING_POW_ONE RING_POW_SUBRING_GENERATED RING_POW_ZERO RING_RINV_UNIQUE
   RING_SUB_EQ_0 RING_SUM RING_SUM_ADD
   RING_SUM_CLAUSES RING_SUM_CLAUSES_LEFT RING_SUM_CLAUSES_NUMSEG
   RING_SUM_CLAUSES_RIGHT RING_SUM_EQ RING_SUM_EQ_GENERAL_INVERSES RING_SUM_LMUL
   RING_SUM_RESTRICT_SET RING_SUM_SUBRING_GENERATED RING_UNIT_1
   RING_UNIT_NOT_IN_PRIME_IDEAL RING_UNIT_SUBRING_OF_FIELD SELECT_UNIQUE
   SING_SUBSET SUBFIELD_GENERATED
   SUBFIELD_IMP_SUBRING_OF SUBFIELD_OF_FIELD_INV SUBFIELD_OF_IMP_SUBSET
   SUBRING_GENERATED SUBRING_GENERATED_BY_SUBRING_GENERATED SUBRING_GENERATED_INC
   SUBRING_GENERATED_INC_GEN SUBRING_GENERATED_RING_CARRIER
   SUBRING_OF_HOMOMORPHIC_IMAGE SUBRING_OF_UNIONS
   SUBRING_RING_IMAGE SUBRING_SUBRING_GENERATED SUBSET SUBSET_ANTISYM
   SUBSET_REFL SUBSET_TRANS SUB_0 SUB_ADD TRIVIAL_RING_10
   ZL_SUBSETS_UNIONS_NONEMPTY dedekind_domain
   field_extension field_of_fractions fraction_ring
   integral_element isomorphic_ring local_ring
   maximal_ideal num_WF o_DEF poly_eval
   poly_evaluate prime_ideal principal_ideal
   ring_div ring_divides ring_epimorphism
   ring_homomorphism ring_ideal ring_image
   ring_isomorphism ring_isomorphisms ring_kernel ring_pow ring_sub ring_unit
   subring_of : thm)
  deriving Inhabited

/-- What valuation_ring.ml uses from Session besides theorems. -/
structure ValuationRingDeps where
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
  GEN_BETA_CONV : ioconv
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
/- valuation_ring.ml phrases from line 73 to 482                          -/
/- ---------------------------------------------------------------------- -/

structure ValuationRing01 where
  -- @@FIELDS
  valuation_ring : thm
  valuation_subring : thm
  VALUATION_RING_IMP_INTEGRAL_DOMAIN : thm
  VALUATION_RING_IDEALS_TOTALLY_ORDERED : thm
  VALUATION_RING_IMP_LOCAL : thm
  VALUATION_RING_IMP_INTEGRALLY_CLOSED : thm
  VALUATION_RING_QUOTIENT_RING : thm
  VALUATION_SUBRING_SUPERSET : thm
  VALUATION_SUBRING_IMP_VALUATION_RING : thm
  VALUATION_SUBRING_IMP_LOCAL : thm
  VALUATION_SUBRING_MAXIMAL_IDEAL : thm
  VALUATION_SUBRING_INV_MAXIMAL_IDEAL : thm
  VALUATION_SUBRING_SUBFIELD : thm
  VALUATION_SUBRING_INTEGRAL_ELEMENT : thm
  VALUATION_SUBRING_INTEGRAL_CLOSURE : thm
  IDEAL_GENERATED_ADJOIN_OR_INV : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupValuationRing01 [HolBase] (D : ValuationRingDeps) :
    ExceptT String IO ValuationRing01 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, MESON_TAC, RING_RULE,
        RING_TAC, SET_RULE, SET_TAC, TAUT, new_definition, .. } := D
  let { ADD_CLAUSES, ADD_SUB, CARRIER_SUBFIELD_GENERATED_SUBFIELD,
        CARRIER_SUBRING_GENERATED_SUBRING, EMPTY_GSPEC, EQ_SYM_EQ, EQ_TRANS,
        EXISTS_UNIQUE, EXTENSION, FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0,
        FIELD_MUL_LINV, FIELD_MUL_RINV, FIELD_SUBFIELD_GENERATED, FIELD_UNIT,
        FINITE_NUMSEG, FINITE_NUMSEG_LT, FORALL_IN_GSPEC,
        IDEAL_GENERATED_ADJOIN_EXPLICIT, IMP_CONJ, INTEGRALLY_CLOSED_ALT,
        INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING, INTEGRAL_DOMAIN_MUL_EQ_0,
        INTEGRAL_DOMAIN_POW_EQ_0, INTEGRAL_DOMAIN_QUOTIENT_RING,
        INTEGRAL_DOMAIN_SUBRING_GENERATED, INTEGRAL_ELEMENT_EXPLICIT,
        INTEGRAL_ELEMENT_IMAGE, IN_ELIM_THM, IN_INTER, IN_NUMSEG, IN_RING_IDEAL_RMUL,
        IN_SUBFIELD_INV, I_DEF, I_THM, LE_0, LOCAL_RING_MAXIMAL_IDEAL_NONUNITS, LT,
        MAXIMAL_IDEAL_EXISTS, MAXIMAL_IMP_RING_IDEAL, MONO_EXISTS, MONO_OR, .. } := D.core1
  let { PRIME_IMP_RING_IDEAL, PSUBSET, QUOTIENT_RING_CARRIER, RIGHT_FORALL_IMP_THM,
        RING_0, RING_1, RING_ADD, RING_ADD_ASSOC, RING_ADD_LDISTRIB, RING_ADD_LNEG,
        RING_ADD_RZERO, RING_DIVIDES_0, RING_DIVIDES_HOMOMORPHIC_IMAGE,
        RING_HOMOMORPHISM_INCLUSION, RING_HOMOMORPHISM_RING_COSET,
        RING_IDEAL_IMP_SUBSET, RING_INV, RING_INV_INV, RING_INV_MUL,
        RING_INV_SUBFIELD_GENERATED, RING_MUL, RING_MUL_POW, RING_MUL_RID,
        RING_MUL_RZERO, RING_NEG, RING_POW, RING_POW_1, RING_POW_ADD, RING_POW_ONE,
        RING_SUM, RING_SUM_ADD, RING_SUM_CLAUSES, RING_SUM_CLAUSES_LEFT,
        RING_SUM_CLAUSES_NUMSEG, RING_SUM_CLAUSES_RIGHT, RING_SUM_EQ,
        RING_SUM_EQ_GENERAL_INVERSES, RING_SUM_LMUL, RING_SUM_RESTRICT_SET,
        RING_SUM_SUBRING_GENERATED, RING_UNIT_SUBRING_OF_FIELD, SUBFIELD_GENERATED,
        SUBFIELD_IMP_SUBRING_OF, SUBFIELD_OF_IMP_SUBSET, SUBRING_GENERATED, SUBSET,
        SUBSET_ANTISYM, SUB_0, TRIVIAL_RING_10, local_ring, maximal_ideal, num_WF,
        ring_divides, ring_ideal, ring_pow, ring_sub, subring_of, .. } := D.core2
  -- @@SCOPE END

  let valuation_ring ← new_definition
    r"valuation_ring (r:A ring) <=>
        integral_domain r /\
        !a b. a IN ring_carrier r /\ b IN ring_carrier r
              ==> ring_divides r a b \/ ring_divides r b a"

  let valuation_subring ← new_definition
    r"valuation_subring (k:A ring) (b:A->bool) <=>
        field k /\ b subring_of k /\
        !x. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> x IN b \/ ring_inv k x IN b"

  let VALUATION_RING_IMP_INTEGRAL_DOMAIN ← prove
    r"!r:A ring. valuation_ring r ==> integral_domain r"
    (SIMP_TAC [valuation_ring])

  let VALUATION_RING_IDEALS_TOTALLY_ORDERED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!r i j:A->bool.
          valuation_ring r /\ ring_ideal r i /\ ring_ideal r j
          ==> i SUBSET j \/ j SUBSET i"
      (REWRITE_TAC [valuation_ring] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [(← SET_RULE (← q r"s SUBSET t \/ t SUBSET s <=>
    ~(?a b:A. a IN s /\ ~(a IN t) /\ b IN t /\ ~(b IN s))"))] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"a:A"), (← q r"b:A")])) THEN ASM_MESON_TAC [RING_IDEAL_IMP_SUBSET, SUBSET, ring_divides, IN_RING_IDEAL_RMUL])

  let VALUATION_RING_IMP_LOCAL ← prove
    r"!r:A ring. valuation_ring r ==> local_ring r"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [local_ring, EXISTS_UNIQUE] THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP VALUATION_RING_IMP_INTEGRAL_DOMAIN)) THEN MP_TAC (← ISPEC (← q r"r:A ring") MAXIMAL_IDEAL_EXISTS) THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"m:A->bool") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"n:A->bool") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"m:A->bool"), (← q r"n:A->bool")] VALUATION_RING_IDEALS_TOTALLY_ORDERED) THEN ASM_SIMP_TAC [MAXIMAL_IMP_RING_IDEAL] THEN ASM_MESON_TAC [maximal_ideal, PSUBSET, SUBSET_ANTISYM])

  let VALUATION_RING_IMP_INTEGRALLY_CLOSED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!r:A ring. valuation_ring r ==> integrally_closed r"
      (GEN_TAC THEN REWRITE_TAC [valuation_ring, INTEGRALLY_CLOSED_ALT] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"a:A"), (← q r"b:A"), (← q r"c:num->A"), (← q r"n:num")] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"a:A"), (← q r"b:A")])) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (← TAUT (← q r"(p ==> q) ==> p \/ q ==> q")) THEN GEN_REWRITE_TAC LAND_CONV [ring_divides] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"d:A") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_CASES_TAC (← q r"a:A = ring_0 r") THENL [ASM_SIMP_TAC [RING_DIVIDES_0, RING_MUL, RING_0], ALL_TAC] THEN ABBREV_TAC (← q r"s = ring_sum r {i | i < n}
           (\i. ring_mul r (c i) (ring_pow r (d:A) (n - i)))") THEN SUBGOAL_THEN (← q r"(s:A) IN ring_carrier r") ASSUME_TAC THENL [EXPAND_TAC "s" THEN REWRITE_TAC [RING_SUM], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_sum r {i | i < n}
       (\i. ring_mul r (c i) (ring_mul r (ring_pow r a i)
                      (ring_pow r (ring_mul r a d) (n - i)))) =
      ring_mul r (ring_pow r a n) (s:A)") ASSUME_TAC THENL [EXPAND_TAC "s" THEN wPart rand (rand o rand) RING_SUM_LMUL THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_POW, FINITE_NUMSEG_LT, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC [RING_POW], DISCH_THEN (SUBST1_TAC o SYM)] THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(c:num->A) i IN ring_carrier r") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [RING_MUL_POW] THEN SUBGOAL_THEN (← q r"ring_pow r (a:A) n = ring_mul r (ring_pow r a i) (ring_pow r a (n - i))") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM RING_POW_ADD)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [RING_POW, (← RING_RULE (← q r"ring_mul r c (ring_mul r x (ring_mul r y z)) =
      ring_mul r (ring_mul r x y) (ring_mul r c (z:A))"))], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_add r (ring_1 r) (s:A) = ring_0 r") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (checkM (fun th => (do if ← (do let z4 ← (do let z5 ← (pure th); pure (concl z5)); pure (is_eq z4)) then (do let z9 ← (q r"ring_0 r:A"); let z8 ← (do let z6 ← (do let z7 ← (pure th); pure (concl z7)); liftExcept (rand z6)); pure (z8 == z9)) else pure false)))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"ring_pow r (a:A) n"), (← q r"ring_add r (ring_1 r) (s:A)")] INTEGRAL_DOMAIN_MUL_EQ_0) THEN ASM_SIMP_TAC [RING_POW, RING_ADD, RING_1, INTEGRAL_DOMAIN_POW_EQ_0, (← RING_RULE (← q r"ring_mul r x (ring_add r (ring_1 r) y) =
      ring_add r x (ring_mul r x (y:A))"))], ALL_TAC] THEN ASM_CASES_TAC (← q r"n = 0") THENL [UNDISCH_TAC (← q r"ring_add r (ring_1 r) (s:A) = ring_0 r") THEN EXPAND_TAC "s" THEN REWRITE_TAC [(← ASSUME (← q r"n = 0")), LT, EMPTY_GSPEC, RING_SUM_CLAUSES] THEN ASM_SIMP_TAC [RING_ADD_RZERO, RING_1, (← GSYM TRIVIAL_RING_10), INTEGRAL_DOMAIN_IMP_NONTRIVIAL_RING], ALL_TAC] THEN ABBREV_TAC (← q r"t = ring_sum r {i | i < n}
           (\i. ring_mul r (c i) (ring_pow r (d:A) (n - 1 - i)))") THEN SUBGOAL_THEN (← q r"(t:A) IN ring_carrier r /\ s = ring_mul r d t") STRIP_ASSUME_TAC THENL [EXPAND_TAC "t" THEN REWRITE_TAC [RING_SUM] THEN EXPAND_TAC "s" THEN wPart rand (rand o rand) RING_SUM_LMUL THEN ANTS_TAC THENL [ASM_SIMP_TAC [FINITE_NUMSEG_LT, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC [RING_POW], DISCH_THEN (SUBST1_TAC o SYM)] THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(c:num->A) i IN ring_carrier r") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"n - i = SUC(n - 1 - i)") SUBST1_TAC THENL [ASM_ARITH_TAC, REWRITE_TAC [ring_pow]] THEN ASM_SIMP_TAC [RING_POW, (← RING_RULE (← q r"ring_mul r c (ring_mul r d x) = ring_mul r d (ring_mul r c (x:A))"))], ALL_TAC] THEN REWRITE_TAC [ring_divides] THEN ASM_SIMP_TAC [RING_MUL] THEN EXISTS_TAC (← q r"ring_neg r (t:A)") THEN ASM_SIMP_TAC [RING_NEG] THEN UNDISCH_TAC (← q r"ring_add r (ring_1 r) (s:A) = ring_0 r") THEN ASM_REWRITE_TAC [] THEN MP_TAC (← RING_RULE (← q r"ring_add r (ring_1 r) (ring_mul r d t) = ring_0 r
    ==> a = ring_mul r (ring_mul r a d) (ring_neg r (t:A))")) THEN ASM_SIMP_TAC [])

  let VALUATION_RING_QUOTIENT_RING ← prove
    r"!r p:A->bool.
        valuation_ring r /\ prime_ideal r p
        ==> valuation_ring (quotient_ring r p)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [valuation_ring] THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP PRIME_IMP_RING_IDEAL)) THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_QUOTIENT_RING, QUOTIENT_RING_CARRIER] THEN REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM, FORALL_IN_GSPEC] THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN X_GEN_TAC (← q r"b:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"a:A"), (← q r"b:A")])) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RING_DIVIDES_HOMOMORPHIC_IMAGE THEN EXISTS_TAC (← q r"r:A ring") THEN ASM_SIMP_TAC [RING_HOMOMORPHISM_RING_COSET])

  let VALUATION_SUBRING_SUPERSET ← prove
    r"!k b c:A->bool.
        valuation_subring k b /\ b SUBSET c /\ c subring_of k
        ==> valuation_subring k c"
    (REWRITE_TAC [valuation_subring] THEN SET_TAC [])

  let VALUATION_SUBRING_IMP_VALUATION_RING ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k b:A->bool.
          valuation_subring k b ==> valuation_ring (subring_generated k b)"
      (REPEAT GEN_TAC THEN REWRITE_TAC [valuation_subring, valuation_ring] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC [INTEGRAL_DOMAIN_SUBRING_GENERATED, FIELD_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN ASM_SIMP_TAC [ring_divides, CARRIER_SUBRING_GENERATED_SUBRING, (← CONJUNCT2 SUBRING_GENERATED)] THEN MAP_EVERY X_GEN_TAC [(← q r"x:A"), (← q r"y:A")] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier k /\ y IN ring_carrier k /\
                  ring_0 k IN b") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [subring_of, SUBSET], ALL_TAC] THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THENL [DISJ2_TAC THEN EXISTS_TAC (← q r"ring_0 k:A") THEN ASM_SIMP_TAC [RING_MUL_RZERO], ALL_TAC] THEN ASM_CASES_TAC (← q r"y:A = ring_0 k") THENL [DISJ1_TAC THEN EXISTS_TAC (← q r"ring_0 k:A") THEN ASM_SIMP_TAC [RING_MUL_RZERO], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"ring_mul k y (ring_inv k x):A"))) THEN ASM_SIMP_TAC [RING_MUL, RING_INV, FIELD_IMP_INTEGRAL_DOMAIN, INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_INV_EQ_0] THEN SUBGOAL_THEN (← q r"ring_unit k (x:A) /\ ring_unit k (y:A)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [FIELD_UNIT], ALL_TAC] THEN ASM_SIMP_TAC [RING_INV_MUL, RING_INV, RING_INV_INV] THEN STRIP_TAC THENL [DISJ1_TAC THEN EXISTS_TAC (← q r"ring_mul k y (ring_inv k x):A") THEN ASM_REWRITE_TAC [] THEN MP_TAC (← RING_RULE (← q r"ring_mul k x (ring_inv k x) = ring_1 k
      ==> y = ring_mul k x (ring_mul k y (ring_inv k (x:A)))")) THEN ASM_SIMP_TAC [RING_INV, FIELD_MUL_RINV], DISJ2_TAC THEN EXISTS_TAC (← q r"ring_mul k (ring_inv k y) x:A") THEN ASM_REWRITE_TAC [] THEN MP_TAC (← RING_RULE (← q r"ring_mul k y (ring_inv k y) = ring_1 k
      ==> x = ring_mul k y (ring_mul k (ring_inv k y) (x:A))")) THEN ASM_SIMP_TAC [RING_INV, FIELD_MUL_RINV]])

  let VALUATION_SUBRING_IMP_LOCAL ← prove
    r"!k b:A->bool.
        valuation_subring k b ==> local_ring (subring_generated k b)"
    (SIMP_TAC [VALUATION_SUBRING_IMP_VALUATION_RING, VALUATION_RING_IMP_LOCAL])

  let VALUATION_SUBRING_MAXIMAL_IDEAL ← prove
    r"!k b m:A->bool.
        valuation_subring k b
        ==> (maximal_ideal (subring_generated k b) m <=>
             m = {x | x IN b /\ (x = ring_0 k \/ ~(ring_inv k x IN b))})"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN ASM_SIMP_TAC [LOCAL_RING_MAXIMAL_IDEAL_NONUNITS, VALUATION_SUBRING_IMP_LOCAL, CARRIER_SUBRING_GENERATED_SUBRING] THEN AP_TERM_TAC THEN GEN_REWRITE_TAC id [EXTENSION] THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN b") THEN ASM_SIMP_TAC [RING_UNIT_SUBRING_OF_FIELD] THEN CONV_TAC TAUT)

  let VALUATION_SUBRING_INV_MAXIMAL_IDEAL ← prove
    r"!(k:A ring) v m x.
        valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
        x IN ring_carrier k
        ==> (x IN v <=> x = ring_0 k \/ ~(ring_inv k x IN m))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->bool"), (← q r"m:A->bool")] VALUATION_SUBRING_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THEN ASM_REWRITE_TAC [] THENL [ASM_MESON_TAC [subring_of], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(ring_inv k (x:A) = ring_0 k) /\ ring_inv k (ring_inv k x) = x") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [FIELD_INV_EQ_0] THEN MATCH_MP_TAC RING_INV_INV THEN ASM_SIMP_TAC [FIELD_UNIT], ASM_REWRITE_TAC []] THEN ASM_MESON_TAC [])

  let VALUATION_SUBRING_SUBFIELD ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(k:A ring) v m l.
          valuation_subring k v /\ maximal_ideal (subring_generated k v) m /\
          l subfield_of k
          ==> valuation_subring (subfield_generated k l) (v INTER l) /\
              maximal_ideal
               (subring_generated (subfield_generated k l) (v INTER l))
               (m INTER l)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN SUBGOAL_THEN (← q r"field(subfield_generated k l) /\
      ring_carrier(subfield_generated k l) = (l:A->bool) /\
      l SUBSET ring_carrier k /\
      !x:A. x IN l /\ ~(x = ring_0 k)
            ==> ring_inv (subfield_generated k l) x = ring_inv k x /\
                ring_inv k x IN l") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [FIELD_SUBFIELD_GENERATED, CARRIER_SUBFIELD_GENERATED_SUBFIELD, IN_SUBFIELD_INV, SUBFIELD_OF_IMP_SUBSET] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_INV_SUBFIELD_GENERATED THEN ASM_SIMP_TAC [FIELD_SUBFIELD_GENERATED, CARRIER_SUBFIELD_GENERATED_SUBFIELD], ALL_TAC] THEN MATCH_MP_TAC (← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")) THEN CONJ_TAC THENL [ASM_REWRITE_TAC [valuation_subring, SUBFIELD_GENERATED] THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"(v:A->bool) subring_of k") THEN FIRST_ASSUM (MP_TAC o (MATCH_MP SUBFIELD_IMP_SUBRING_OF)) THEN ASM_REWRITE_TAC [subring_of, SUBFIELD_GENERATED] THEN SET_TAC [], ASM_SIMP_TAC [IN_INTER] THEN ASM SET_TAC []], DISCH_TAC THEN ASM_SIMP_TAC [VALUATION_SUBRING_MAXIMAL_IDEAL] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->bool"), (← q r"m:A->bool")] VALUATION_SUBRING_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [SUBFIELD_GENERATED, EXTENSION, IN_INTER, IN_ELIM_THM] THEN ASM_MESON_TAC []])

  let VALUATION_SUBRING_INTEGRAL_ELEMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k b x:A.
          valuation_subring k b /\
          integral_element (subring_generated k b,k) I x
          ==> x IN b"
      (REPEAT STRIP_TAC THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN MP_TAC (← ISPECL [(← q r"subring_generated k (b:A->bool)"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"x:A")] INTEGRAL_ELEMENT_EXPLICIT) THEN REWRITE_TAC [I_DEF, RING_HOMOMORPHISM_INCLUSION] THEN REWRITE_TAC [(← GSYM I_DEF), I_THM] THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"n:num") (X_CHOOSE_THEN (← q r"c:num->A") STRIP_ASSUME_TAC))) THEN MATCH_MP_TAC (← TAUT (← q r"(~p ==> p) ==> p")) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(!y:A. y IN b ==> y IN ring_carrier k) /\ ring_0 k IN b /\
      ring_1 k IN b /\ (!y:A. y IN b ==> ring_neg k y IN b) /\
      (!y z:A. y IN b /\ z IN b ==> ring_mul k y z IN b)") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"(b:A->bool) subring_of k") THEN SIMP_TAC [subring_of, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(x:A = ring_0 k)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"y = ring_inv k (x:A)") THEN SUBGOAL_THEN (← q r"(y:A) IN b /\ ring_mul k y x = ring_1 k") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [FIELD_MUL_LINV], ALL_TAC] THEN SUBGOAL_THEN (← q r"(y:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. i < n ==> (c:num->A) i IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. ring_mul k (ring_pow k y i) (ring_pow k x i) = ring_1 k:A") ASSUME_TAC THENL [ASM_SIMP_TAC [(← GSYM RING_MUL_POW), RING_POW_ONE], ALL_TAC] THEN ABBREV_TAC (← q r"t = ring_sum k {i | i < n}
           (\i. ring_mul k (c i) (ring_pow k (y:A) (n - 1 - i)))") THEN SUBGOAL_THEN (← q r"(t:A) IN b") ASSUME_TAC THENL [EXPAND_TAC "t" THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"b:A->bool"), (← q r"{i:num | i < n}"), (← q r"\i. ring_mul k (c i) (ring_pow k (y:A) (n - 1 - i))")] RING_SUM_SUBRING_GENERATED) THEN REWRITE_TAC [(← ASSUME (← q r"(b:A->bool) subring_of k"))] THEN SUBGOAL_THEN (← q r"{j | j IN {i:num | i < n} /\
             ring_mul k (c j) (ring_pow k (y:A) (n - 1 - j)) IN b} =
        {i | i < n}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"j:num") THEN EQ_TAC THEN SIMP_TAC [] THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [] THEN SPEC_TAC ((← q r"n - 1 - j"), (← q r"m:num")) THEN INDUCT_TAC THEN ASM_SIMP_TAC [ring_pow], DISCH_THEN (SUBST1_TAC o SYM) THEN MP_TAC (← ISPECL [(← q r"subring_generated k (b:A->bool)"), (← q r"{i:num | i < n}"), (← q r"\i. ring_mul k (c i) (ring_pow k (y:A) (n - 1 - i))")] RING_SUM) THEN SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING, (← ASSUME (← q r"(b:A->bool) subring_of k"))]], ALL_TAC] THEN SUBGOAL_THEN (← q r"x = ring_neg k (t:A)") SUBST1_TAC THENL [ALL_TAC, ASM_SIMP_TAC []] THEN SUBGOAL_THEN (← q r"ring_add k x (t:A) = ring_0 k") MP_TAC THENL [ALL_TAC, MP_TAC (← RING_RULE (← q r"ring_add k x t = ring_0 k ==> x = ring_neg k (t:A)")) THEN ASM_SIMP_TAC []] THEN FIRST_X_ASSUM (MP_TAC o ((AP_TERM (← q r"ring_mul k (ring_pow k (y:A) (n - 1))")) o (checkM (fun th => (do if ← (do let z3 ← (do let z4 ← (pure th); pure (concl z4)); pure (is_eq z3)) then (do let z8 ← (q r"ring_0 k:A"); let z7 ← (do let z5 ← (do let z6 ← (pure th); pure (concl z6)); liftExcept (rand z5)); pure (z7 == z8)) else pure false))))) THEN ASM_SIMP_TAC [RING_MUL_RZERO, RING_POW] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC [RING_ADD_LDISTRIB, RING_POW, RING_SUM] THEN BINOP_TAC THENL [SUBGOAL_THEN (← q r"n = (n - 1) + 1") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [RING_POW_ADD, RING_POW_1, ADD_SUB, RING_POW, (← RING_RULE (← q r"ring_mul k a b = ring_1 k ==> ring_mul k a (ring_mul k b x) = (x:A)"))], ALL_TAC] THEN wPart rand (rand o rand) RING_SUM_LMUL THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_POW, FINITE_NUMSEG_LT, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN ASM_SIMP_TAC [RING_POW], DISCH_THEN (SUBST1_TAC o SYM)] THEN EXPAND_TAC "t" THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"ring_pow k (y:A) (n - 1) =
                  ring_mul k (ring_pow k y (n - 1 - i)) (ring_pow k y i)") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM RING_POW_ADD)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(c:num->A) i IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [RING_POW, (← RING_RULE (← q r"ring_mul k b d = ring_1 k
    ==> ring_mul k (ring_mul k a b) (ring_mul k c d) = ring_mul k c (a:A)"))])

  let VALUATION_SUBRING_INTEGRAL_CLOSURE ← prove
    r"!k b:A->bool.
        valuation_subring k b
        ==> {x | integral_element (subring_generated k b,k) I x} = b"
    (REPEAT STRIP_TAC THEN GEN_REWRITE_TAC id [EXTENSION] THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [ASM_MESON_TAC [VALUATION_SUBRING_INTEGRAL_ELEMENT], ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"subring_generated k (b:A->bool)"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"x:A")] INTEGRAL_ELEMENT_IMAGE) THEN REWRITE_TAC [I_THM] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [I_DEF, RING_HOMOMORPHISM_INCLUSION] THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING])

  let IDEAL_GENERATED_ADJOIN_OR_INV ← do
    -- every quotation and rule built with the tactics, in OCaml's order
    let mul_lemma := (← prove r"!r cn dj a b e:A.
        cn IN ring_carrier r /\ dj IN ring_carrier r /\ a IN ring_carrier r /\
        b IN ring_carrier r /\ e IN ring_carrier r /\ ring_mul r b e = ring_1 r
        ==> ring_mul r (ring_mul r cn (ring_mul r a b)) (ring_mul r dj e) =
            ring_mul r (ring_mul r cn dj) a" (REPEAT STRIP_TAC THEN RING_TAC))
    let split_lemma := (← prove r"!r cn d0 a s:A.
        cn IN ring_carrier r /\ d0 IN ring_carrier r /\ a IN ring_carrier r /\
        s IN ring_carrier r /\
        ring_add r (ring_mul r (ring_mul r cn d0) a) s = ring_mul r cn a
        ==> s = ring_mul r (ring_sub r (ring_1 r) d0) (ring_mul r cn a)" (REPEAT STRIP_TAC THEN RING_TAC))
    let term1_lemma := (← prove r"!r w u ci e xi:A.
        w IN ring_carrier r /\ u IN ring_carrier r /\ ci IN ring_carrier r /\
        e IN ring_carrier r /\ xi IN ring_carrier r
        ==> ring_mul r (ring_mul r w (ring_add r (ring_mul r u ci) e)) xi =
            ring_mul r w (ring_add r (ring_mul r u (ring_mul r ci xi))
                                     (ring_mul r e xi))" (REPEAT STRIP_TAC THEN RING_TAC))
    let term0_lemma := (← prove r"!r w u ci xi:A.
        w IN ring_carrier r /\ u IN ring_carrier r /\ ci IN ring_carrier r /\
        xi IN ring_carrier r
        ==> ring_mul r (ring_mul r w (ring_add r (ring_mul r u ci) (ring_0 r)))
                       xi =
            ring_mul r w (ring_add r (ring_mul r u (ring_mul r ci xi))
                                     (ring_0 r))" (REPEAT STRIP_TAC THEN RING_TAC))
    let final_lemma := (← prove r"!r w u s cx:A.
        w IN ring_carrier r /\ u IN ring_carrier r /\ s IN ring_carrier r /\
        cx IN ring_carrier r /\
        ring_mul r w u = ring_1 r /\ ring_add r s cx = ring_1 r
        ==> ring_mul r w (ring_add r (ring_mul r u s) (ring_mul r u cx)) =
            ring_1 r" (REPEAT STRIP_TAC THEN RING_TAC))
    let reduce_lemma := (← prove r"!k r m x y (c:num->A) d n q.
        field k /\ r subring_of k /\ ring_ideal (subring_generated k r) m /\
        (!z. z IN r /\ ~(z IN m) ==> ring_inv k z IN r) /\ ~(ring_1 k IN m) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\
        ring_mul k x y = ring_1 k /\
        (!i. c i IN m) /\ (!j. d j IN m) /\
        ring_sum k (0..n) (\i. ring_mul k (c i) (ring_pow k x i)) = ring_1 k /\
        ring_sum k (0..q) (\j. ring_mul k (d j) (ring_pow k y j)) = ring_1 k /\
        q <= n
        ==> ~(n = 0) /\
            ?c'. (!i. c' i IN m) /\
                 ring_sum k (0..n-1) (\i. ring_mul k (c' i) (ring_pow k x i)) =
                 ring_1 k" (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"ring_carrier(subring_generated k r) = (r:A->bool)") ASSUME_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN UNDISCH_TAC (← q r"ring_ideal (subring_generated k r) (m:A->bool)") THEN ASM_REWRITE_TAC [ring_ideal, (← CONJUNCT2 SUBRING_GENERATED)] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"(r:A->bool) subring_of k") THEN REWRITE_TAC [subring_of] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!u:A. u IN m ==> u IN r /\ u IN ring_carrier k") ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(q = 0)") ASSUME_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC (← q r"ring_sum k (0..0) (\j. ring_mul k (d j) (ring_pow k (y:A) j)) =
        ring_1 k") THEN REWRITE_TAC [RING_SUM_CLAUSES_NUMSEG, ring_pow] THEN ASM_SIMP_TAC [RING_MUL_RID, RING_MUL, RING_1] THEN ASM_MESON_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"u = ring_sub k (ring_1 k) ((d:num->A) 0)") THEN SUBGOAL_THEN (← q r"(u:A) IN r /\ ~(u IN m)") STRIP_ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(d:num->A) 0 IN r /\ d 0 IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN EXPAND_TAC "u" THEN REWRITE_TAC [ring_sub] THEN CONJ_TAC THENL [ASM_MESON_TAC [], DISCH_TAC] THEN UNDISCH_TAC (← q r"~(ring_1 k IN (m:A->bool))") THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"ring_1 k = ring_add k (ring_add k (ring_1 k) (ring_neg k (d 0)))
                              ((d:num->A) 0)") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM RING_ADD_ASSOC), RING_ADD_LNEG, RING_ADD_RZERO, RING_NEG, RING_1], ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(u:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(u:A = ring_0 k)") ASSUME_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_inv k (u:A) IN r") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_mul k (ring_inv k u) (u:A) = ring_1 k") ASSUME_TAC THENL [ASM_SIMP_TAC [FIELD_MUL_LINV], ALL_TAC] THEN SUBGOAL_THEN (← q r"!j. ring_mul k (ring_pow k x j) (ring_pow k (y:A) j) = ring_1 k") ASSUME_TAC THENL [ASM_SIMP_TAC [(← GSYM RING_MUL_POW), RING_POW_ONE], ALL_TAC] THEN SUBGOAL_THEN (← q r"(c:num->A) n IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_sum k (0..q)
        (\j. ring_mul k (ring_mul k ((c:num->A) n) (d j))
                        (ring_pow k x (n - j))) =
      ring_mul k (c n) (ring_pow k x n)") ASSUME_TAC THENL [TRANS_TAC EQ_TRANS (← q r"ring_mul k (ring_mul k ((c:num->A) n) (ring_pow k x n))
                   (ring_sum k (0..q)
                      (\j. ring_mul k (d j) (ring_pow k (y:A) j)))") THEN CONJ_TAC THENL [ALL_TAC, ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RING_MUL_RID THEN ASM_MESON_TAC [RING_MUL, RING_POW]] THEN ASM_SIMP_TAC [(← GSYM RING_SUM_LMUL), FINITE_NUMSEG, RING_MUL, RING_POW] THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"j:num") THEN REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(d:num->A) j IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_pow k x n =
        ring_mul k (ring_pow k x (n - j)) (ring_pow k (x:A) j)") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM RING_POW_ADD)] THEN AP_TERM_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC mul_lemma THEN ASM_SIMP_TAC [RING_POW], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_add k
       (ring_mul k (ring_mul k ((c:num->A) n) (d 0)) (ring_pow k x n))
       (ring_sum k (1..q)
         (\j. ring_mul k (ring_mul k (c n) (d j)) (ring_pow k x (n - j)))) =
      ring_mul k (c n) (ring_pow k x n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ring_sum k (0..q)
         (\j. ring_mul k (ring_mul k ((c:num->A) n) (d j))
                         (ring_pow k x (n - j))) =
        ring_mul k (c n) (ring_pow k x n)") THEN DISCH_THEN (fun th => tactic_of do pure (GEN_REWRITE_TAC RAND_CONV [(← SYM th)])) THEN CONV_TAC SYM_CONV THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"\j. ring_mul k (ring_mul k ((c:num->A) n) (d j))
                                     (ring_pow k x (n - j))"), (← q r"0"), (← q r"q:num")] RING_SUM_CLAUSES_LEFT) THEN REWRITE_TAC [LE_0, ADD_CLAUSES, SUB_0] THEN SUBGOAL_THEN (← q r"(d:num->A) 0 IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [RING_MUL, RING_POW], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_sum k (1..q)
        (\j. ring_mul k (ring_mul k ((c:num->A) n) (d j))
                        (ring_pow k x (n - j))) =
      ring_mul k u (ring_mul k (c n) (ring_pow k x n))") ASSUME_TAC THENL [EXPAND_TAC "u" THEN MATCH_MP_TAC split_lemma THEN ASM_SIMP_TAC [RING_SUM, RING_POW] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_sum k (0..n-1)
        (\i. if n <= i + q
             then ring_mul k (ring_mul k ((c:num->A) n) (d (n - i)))
                             (ring_pow k x i)
             else ring_0 k) =
      ring_mul k u (ring_mul k (c n) (ring_pow k x n))") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ring_sum k (1..q)
         (\j. ring_mul k (ring_mul k ((c:num->A) n) (d j))
                         (ring_pow k x (n - j))) =
        ring_mul k u (ring_mul k (c n) (ring_pow k x n))") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC [(← GSYM RING_SUM_RESTRICT_SET)] THEN MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN MAP_EVERY EXISTS_TAC [(← q r"\i:num. n - i"), (← q r"\j:num. n - j")] THEN REWRITE_TAC [IN_ELIM_THM, IN_NUMSEG] THEN CONJ_TAC THEN X_GEN_TAC (← q r"i:num") THEN STRIP_TAC THENL [ASM_ARITH_TAC, SUBGOAL_THEN (← q r"n - (n - i) = i:num") SUBST1_TAC THENL [ASM_ARITH_TAC, REWRITE_TAC [] THEN ASM_ARITH_TAC]], ALL_TAC] THEN EXISTS_TAC (← q r"\i. ring_mul k (ring_inv k u)
           (ring_add k (ring_mul k u ((c:num->A) i))
              (if n <= i + q then ring_mul k (c n) (d (n - i))
               else ring_0 k))") THEN REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"i:num") THEN MATCH_MP_TAC (← ASSUME (← q r"!x y:A. x IN r /\ y IN m ==> ring_mul k x y IN m")) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (← ASSUME (← q r"!x y:A. x IN m /\ y IN m ==> ring_add k x y IN m")) THEN CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN COND_CASES_TAC THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_add k (ring_sum k (0..n-1)
                    (\i. ring_mul k ((c:num->A) i) (ring_pow k x i)))
                 (ring_mul k (c n) (ring_pow k x n)) = ring_1 k") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ring_sum k (0..n) (\i. ring_mul k ((c:num->A) i) (ring_pow k x i)) =
        ring_1 k") THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"\i. ring_mul k ((c:num->A) i) (ring_pow k x i)"), (← q r"0"), (← q r"n:num")] RING_SUM_CLAUSES_RIGHT) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [RING_MUL, RING_POW], ALL_TAC] THEN SUBGOAL_THEN (← q r"(!i. (c:num->A) i IN ring_carrier k) /\
      (!j. (d:num->A) j IN ring_carrier k)") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. (if n <= i + q
           then ring_mul k (ring_mul k ((c:num->A) n) (d (n - i)))
                           (ring_pow k x i)
           else ring_0 k) IN ring_carrier k") ASSUME_TAC THENL [GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC [RING_0, RING_MUL, RING_POW], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_inv k (u:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. ring_mul k ((c:num->A) i) (ring_pow k x i) IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [RING_MUL, RING_POW], ALL_TAC] THEN TRANS_TAC EQ_TRANS (← q r"ring_sum k (0..n-1)
       (\i. ring_mul k (ring_inv k u)
             (ring_add k (ring_mul k u (ring_mul k ((c:num->A) i)
                                                   (ring_pow k x i)))
                (if n <= i + q
                 then ring_mul k (ring_mul k (c n) (d (n - i)))
                                 (ring_pow k x i)
                 else ring_0 k)))") THEN CONJ_TAC THENL [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN COND_CASES_TAC THEN REWRITE_TAC [] THENL [MATCH_MP_TAC term1_lemma, MATCH_MP_TAC term0_lemma] THEN ASM_SIMP_TAC [RING_POW, RING_MUL], ALL_TAC] THEN ASM_SIMP_TAC [RING_SUM_LMUL, RING_SUM_ADD, FINITE_NUMSEG, RING_MUL, RING_POW, RING_ADD] THEN MATCH_MP_TAC final_lemma THEN ASM_SIMP_TAC [RING_SUM, RING_MUL, RING_POW]))
    prove
      r"!(k:A ring) r m x.
          field k /\ r subring_of k /\ ring_ideal (subring_generated k r) m /\
          (!z. z IN r /\ ~(z IN m) ==> ring_inv k z IN r) /\ ~(ring_1 k IN m) /\
          x IN ring_carrier k /\ ~(x = ring_0 k)
          ==> ~(ring_1 k IN
                ideal_generated (subring_generated k (x INSERT r)) m) \/
              ~(ring_1 k IN
                ideal_generated (subring_generated k (ring_inv k x INSERT r)) m)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"ring_inv k (x:A) IN ring_carrier k /\
    ring_mul k x (ring_inv k x) = ring_1 k /\
    ring_mul k (ring_inv k x) x = ring_1 k") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [RING_INV, FIELD_MUL_RINV, FIELD_MUL_LINV], ALL_TAC] THEN ASM_SIMP_TAC [IDEAL_GENERATED_ADJOIN_EXPLICIT] THEN REWRITE_TAC [(← TAUT (← q r"~p \/ ~q <=> ~(p /\ q)"))] THEN ABBREV_TAC (← q r"y = ring_inv k (x:A)") THEN ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN SUBGOAL_THEN (← q r"!N n q (c:num->A) d.
        n + q = N /\ (!i. c i IN m) /\ (!j. d j IN m) /\
        ring_sum k (0..n) (\i. ring_mul k (c i) (ring_pow k x i)) = ring_1 k /\
        ring_sum k (0..q) (\j. ring_mul k (d j) (ring_pow k y j)) = ring_1 k
        ==> F") (fun th => MESON_TAC [th]) THEN MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q r"N:num") THEN DISCH_THEN (LABEL_TAC "ind") THEN MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"q:num"), (← q r"c:num->A"), (← q r"d:num->A")] THEN STRIP_TAC THEN DISJ_CASES_TAC (← ARITH_RULE (← q r"q <= n \/ n <= q:num")) THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"r:A->bool"), (← q r"m:A->bool"), (← q r"x:A"), (← q r"y:A"), (← q r"c:num->A"), (← q r"d:num->A"), (← q r"n:num"), (← q r"q:num")] reduce_lemma) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"c':num->A") STRIP_ASSUME_TAC)) THEN USE_THEN "ind" (MP_TAC o (SPEC (← q r"(n - 1) + q:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n - 1:num"), (← q r"q:num"), (← q r"c':num->A"), (← q r"d:num->A")])) THEN ASM_REWRITE_TAC [], MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"r:A->bool"), (← q r"m:A->bool"), (← q r"y:A"), (← q r"x:A"), (← q r"d:num->A"), (← q r"c:num->A"), (← q r"q:num"), (← q r"n:num")] reduce_lemma) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"d':num->A") STRIP_ASSUME_TAC)) THEN USE_THEN "ind" (MP_TAC o (SPEC (← q r"n + (q - 1):num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n:num"), (← q r"q - 1:num"), (← q r"c:num->A"), (← q r"d':num->A")])) THEN ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { valuation_ring, valuation_subring, VALUATION_RING_IMP_INTEGRAL_DOMAIN,
           VALUATION_RING_IDEALS_TOTALLY_ORDERED, VALUATION_RING_IMP_LOCAL,
           VALUATION_RING_IMP_INTEGRALLY_CLOSED, VALUATION_RING_QUOTIENT_RING,
           VALUATION_SUBRING_SUPERSET, VALUATION_SUBRING_IMP_VALUATION_RING,
           VALUATION_SUBRING_IMP_LOCAL, VALUATION_SUBRING_MAXIMAL_IDEAL,
           VALUATION_SUBRING_INV_MAXIMAL_IDEAL, VALUATION_SUBRING_SUBFIELD,
           VALUATION_SUBRING_INTEGRAL_ELEMENT, VALUATION_SUBRING_INTEGRAL_CLOSURE,
           IDEAL_GENERATED_ADJOIN_OR_INV }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- valuation_ring.ml phrases from line 799 to 956                         -/
/- ---------------------------------------------------------------------- -/

structure ValuationRing02 where
  -- @@FIELDS
  RING_HOMOMORPHISM_ADJOIN_ROOT : thm
  VALUATION_SUBRING_DOMINATES : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupValuationRing02 [HolBase] (D : ValuationRingDeps) (BValuationRing01 : ValuationRing01) :
    ExceptT String IO ValuationRing02 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, MESON_TAC, RING_RULE, SET_RULE,
        SET_TAC, TAUT, .. } := D
  let { ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD, CARRIER_SUBRING_GENERATED_SUBRING,
        COEFF_ABOVE_DEG, COEFF_COMPOSE, COEFF_IN_CARRIER_ALT, EQ_TRANS, EXTENSION,
        FIELD_MUL_LINV, FINITE_IMAGE, FINITE_NUMSEG, FINITE_SUBSET_UNIONS_CHAIN,
        IDEAL_GENERATED_ADJOIN_EXPLICIT, IDEAL_GENERATED_ADJOIN_INV,
        IDEAL_GENERATED_ADJOIN_ROOT_UNIT, IDEAL_GENERATED_EXPLICIT,
        IDEAL_GENERATED_INC, IDEAL_GENERATED_MONO, IDEAL_GENERATED_RING_IDEAL,
        IN_ELIM_THM, IN_INSERT, IN_INTER, IN_RING_IDEAL_0, IN_RING_IDEAL_LMUL,
        IN_RING_POLYNOMIAL_CARRIER_COMPOSE, IN_UNIONS, I_DEF, MAXIMAL_IMP_PRIME_IDEAL,
        MAXIMAL_IMP_RING_IDEAL, MAXIMAL_SUPERIDEAL_EXISTS, MEMBER_NOT_EMPTY,
        MONO_EXISTS, NOT_EXISTS_THM, POLY_EXTEND_CONST_VARPOW, POLY_EXTEND_EVALUATE,
        POLY_EXTEND_RING_SUM, POLY_EXTEND_UNIVARIATE, .. } := D.core1
  let { POLY_TOP_EQ_0, PRIME_IDEAL_IMP_SUBSET, PRIME_IMP_RING_IDEAL, PROPER_IDEAL_ALT,
        RIGHT_FORALL_IMP_THM, RING_HOMOMORPHISM_0, RING_HOMOMORPHISM_INCLUSION,
        RING_HOMOMORPHISM_POLY_EXTEND, RING_IDEAL_IDEAL_GENERATED,
        RING_IDEAL_IMP_SUBSET, RING_IDEAL_POLY_COMMON_ROOT, RING_IDEAL_RING_KERNEL,
        RING_INV, RING_MUL, RING_MUL_ASSOC, RING_POLYNOMIAL, RING_POLYNOMIAL_CONST,
        RING_POLYNOMIAL_MUL, RING_POLYNOMIAL_POW, RING_POLYNOMIAL_VAR, RING_POW,
        RING_POW_IN_PRIME_IDEAL, RING_POW_SUBRING_GENERATED, RING_SUM, RING_SUM_EQ,
        RING_SUM_LMUL, RING_SUM_SUBRING_GENERATED, RING_UNIT_1,
        RING_UNIT_NOT_IN_PRIME_IDEAL, SUBRING_GENERATED,
        SUBRING_GENERATED_BY_SUBRING_GENERATED, SUBRING_GENERATED_INC_GEN,
        SUBRING_OF_UNIONS, SUBRING_SUBRING_GENERATED, SUBSET, SUBSET_REFL,
        SUBSET_TRANS, ZL_SUBSETS_UNIONS_NONEMPTY, poly_eval, prime_ideal, ring_kernel,
        ring_pow, subring_of, .. } := D.core2
  let { IDEAL_GENERATED_ADJOIN_OR_INV, valuation_subring, .. } := BValuationRing01
  -- @@SCOPE END

  let RING_HOMOMORPHISM_ADJOIN_ROOT ← do
    -- every quotation and rule built with the tactics, in OCaml's order
    let sum_lemma := (← prove r"!(r:A ring) (r':C ring) h x (c:num->A) n.
        ring_homomorphism(r,r') h /\ x IN ring_carrier r' /\
        (!i. c i IN ring_carrier r)
        ==> poly_extend (r,r') h (\v:1. x)
              (ring_sum (poly_ring r (:1)) (0..n)
                 (\i. poly_mul r (poly_const r (c i))
                        (poly_pow r (poly_var r one) i))) =
            ring_sum r' (0..n) (\i. ring_mul r' (h(c i)) (ring_pow r' x i))" (REPEAT STRIP_TAC THEN wPart lhand (lhand o rand) POLY_EXTEND_RING_SUM THEN ASM_REWRITE_TAC [FINITE_NUMSEG, (← GSYM RING_POLYNOMIAL)] THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_POLYNOMIAL_MUL, RING_POLYNOMIAL_CONST, RING_POLYNOMIAL_POW, RING_POLYNOMIAL_VAR], DISCH_THEN SUBST1_TAC] THEN MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC [POLY_EXTEND_CONST_VARPOW]))
    prove
      r"!(k:A ring) (l:B ring) s g y.
          field k /\ algebraically_closed_field l /\ s subring_of k /\
          ring_homomorphism(subring_generated k s,l) g /\
          (!z. z IN s /\ ~(g z = ring_0 l) ==> ring_inv k z IN s) /\
          y IN ring_carrier k /\
          ~(ring_1 k IN ideal_generated (subring_generated k (y INSERT s))
                         {z | z IN s /\ g z = ring_0 l})
          ==> ?w. w IN ring_carrier l /\
                  !n a. (!i. a i IN s) /\
                        ring_sum k (0..n)
                          (\i. ring_mul k (a i) (ring_pow k y i)) = ring_0 k
                        ==> ring_sum l (0..n)
                              (\i. ring_mul l (g(a i)) (ring_pow l w i)) =
                            ring_0 l"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"ring_carrier(subring_generated k s) = (s:A->bool)") ASSUME_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_ideal (subring_generated k s) {z:A | z IN s /\ (g:A->B) z = ring_0 l}") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"{z:A | z IN s /\ (g:A->B) z = ring_0 l} =
      ring_kernel(subring_generated k s,l) g") SUBST1_TAC THENL [ASM_REWRITE_TAC [ring_kernel], MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ABBREV_TAC (← q r"j = ring_kernel (poly_ring (subring_generated k s) (:1),k)
          (poly_extend (subring_generated k s,k) (\x:A. x) (\v:1. y))") THEN MP_TAC (← ISPECL [(← q r"subring_generated k (s:A->bool)"), (← q r"l:B ring"), (← q r"g:A->B"), (← q r"j:((1->num)->A)->bool")] RING_IDEAL_POLY_COMMON_ROOT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [EXPAND_TAC "j" THEN MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC [RING_HOMOMORPHISM_INCLUSION], ALL_TAC] THEN X_GEN_TAC (← q r"p:(1->num)->A") THEN EXPAND_TAC "j" THEN REWRITE_TAC [ring_kernel, IN_ELIM_THM] THEN STRIP_TAC THEN MATCH_MP_TAC (← TAUT (← q r"(~p ==> F) ==> p")) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"ring_polynomial (subring_generated k s) (p:(1->num)->A) /\
      ring_polynomial l ((g:A->B) o p)") STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC [RING_POLYNOMIAL] THEN MATCH_MP_TAC IN_RING_POLYNOMIAL_CARRIER_COMPOSE THEN EXISTS_TAC (← q r"subring_generated k (s:A->bool)") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. coeff i (p:(1->num)->A) IN s") ASSUME_TAC THENL [GEN_TAC THEN SUBST1_TAC (← SYM (← ASSUME (← q r"ring_carrier(subring_generated k s) =
                             (s:A->bool)"))) THEN MATCH_MP_TAC COEFF_IN_CARRIER_ALT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(coeff 0 ((g:A->B) o (p:(1->num)->A)) = ring_0 l) /\
      (!i. 1 <= i ==> coeff i ((g:A->B) o (p:(1->num)->A)) = ring_0 l)") MP_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"l:B ring"), (← q r"(g:A->B) o (p:(1->num)->A)")] POLY_TOP_EQ_0) THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN MATCH_MP_TAC COEFF_ABOVE_DEG THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC], REWRITE_TAC [COEFF_COMPOSE] THEN STRIP_TAC] THEN SUBGOAL_THEN (← q r"(coeff 0 (p:(1->num)->A)) IN ring_carrier k /\
      ~(coeff 0 (p:(1->num)->A) = ring_0 k)") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC [subring_of, SUBSET], DISCH_TAC THEN UNDISCH_TAC (← q r"~((g:A->B)(coeff 0 (p:(1->num)->A)) = ring_0 l)") THEN ASM_REWRITE_TAC [] THEN FIRST_ASSUM (MP_TAC o (MATCH_MP RING_HOMOMORPHISM_0)) THEN REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)]], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_sum k (0..poly_deg (subring_generated k s) p)
        (\i. ring_mul k (coeff i (p:(1->num)->A)) (ring_pow k y i)) =
      ring_0 k") ASSUME_TAC THENL [UNDISCH_TAC (← q r"poly_extend (subring_generated k s,k) (\x:A. x) (\v:1. y) p =
        ring_0 k") THEN MP_TAC (← ISPECL [(← q r"subring_generated k (s:A->bool)"), (← q r"k:A ring"), (← q r"\x:A. x"), (← q r"\v:1. (y:A)"), (← q r"p:(1->num)->A")] POLY_EXTEND_UNIVARIATE) THEN ASM_REWRITE_TAC [RING_HOMOMORPHISM_INCLUSION] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"~(ring_1 k IN ideal_generated (subring_generated k (y INSERT s))
                     {z:A | z IN s /\ (g:A->B) z = ring_0 l})") THEN REWRITE_TAC [] THEN MATCH_MP_TAC IDEAL_GENERATED_ADJOIN_ROOT_UNIT THEN MAP_EVERY EXISTS_TAC [(← q r"poly_deg (subring_generated k s) (p:(1->num)->A)"), (← q r"\i. coeff i (p:(1->num)->A)"), (← q r"ring_inv k (coeff 0 (p:(1->num)->A))")] THEN ASM_SIMP_TAC [FIELD_MUL_LINV, IN_ELIM_THM], ALL_TAC] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"w:B") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"a:num->A")] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"ring_sum (poly_ring (subring_generated k s) (:1)) (0..n)
      (\i. poly_mul (subring_generated k s)
             (poly_const (subring_generated k s) ((a:num->A) i))
             (poly_pow (subring_generated k s)
                (poly_var (subring_generated k s) one) i))")) o (checkM (fun th => (do if ← (do let z10 ← (do let z11 ← (pure th); pure (concl z11)); pure (is_forall z10)) then (do let z12 ← (do let z13 ← (pure th); pure (concl z13)); canM (fun z14 => (do let z15 ← (pure z14); find_termM (fun z16 => (do let z18 ← (pure z16); let z17 ← (q r"j:((1->num)->A)->bool"); pure (z17 == z18))) z15)) z12) else pure false))))) THEN EXPAND_TAC "j" THEN REWRITE_TAC [ring_kernel, IN_ELIM_THM, RING_SUM] THEN ASM_SIMP_TAC [sum_lemma, RING_HOMOMORPHISM_INCLUSION] THEN MP_TAC (← ISPECL [(← q r"subring_generated k (s:A->bool)"), (← q r"l:B ring"), (← q r"g:A->B"), (← q r"\v:1. (w:B)"), (← q r"ring_sum (poly_ring (subring_generated k s) (:1)) (0..n)
        (\i. poly_mul (subring_generated k s)
               (poly_const (subring_generated k s) ((a:num->A) i))
               (poly_pow (subring_generated k s)
                  (poly_var (subring_generated k s) one) i))")] POLY_EXTEND_EVALUATE) THEN ASM_REWRITE_TAC [(← GSYM poly_eval)] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC [sum_lemma])

  let VALUATION_SUBRING_DOMINATES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k a p:A->bool.
          field k /\ a subring_of k /\ prime_ideal (subring_generated k a) p
          ==> ?b m. valuation_subring k b /\ a SUBSET b /\
                    maximal_ideal (subring_generated k b) m /\ a INTER m = p"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP PRIME_IMP_RING_IDEAL)) THEN SUBGOAL_THEN (← q r"ring_carrier(subring_generated k a) = (a:A->bool)") ASSUME_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN SUBGOAL_THEN (← q r"p SUBSET a /\ a SUBSET ring_carrier k /\ ring_1 k IN a /\
      ring_0 k IN (p:A->bool) /\ ~(ring_1 k IN p) /\
      (!x y. x IN a /\ y IN a ==> ring_mul k x y IN a) /\
      (!x y. x IN a /\ y IN a /\ ring_mul k x y IN p ==> x IN p \/ y IN p)") STRIP_ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"subring_generated k (a:A->bool)"), (← q r"p:A->bool"), (← q r"ring_1(subring_generated k a):A")] RING_UNIT_NOT_IN_PRIME_IDEAL) THEN MP_TAC (← ISPECL [(← q r"subring_generated k (a:A->bool)"), (← q r"p:A->bool")] IN_RING_IDEAL_0) THEN MP_TAC (← ISPECL [(← q r"subring_generated k (a:A->bool)"), (← q r"p:A->bool")] PRIME_IDEAL_IMP_SUBSET) THEN UNDISCH_TAC (← q r"prime_ideal (subring_generated k a) (p:A->bool)") THEN UNDISCH_TAC (← q r"(a:A->bool) subring_of k") THEN ASM_SIMP_TAC [prime_ideal, (← CONJUNCT2 SUBRING_GENERATED), RING_UNIT_1] THEN SIMP_TAC [subring_of] THEN MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPEC (← q r"\R:A->bool. R subring_of k /\ a SUBSET R /\
                  !t. t IN a /\ ~(t IN p)
                      ==> ~(t IN ideal_generated (subring_generated k R) p)") ZL_SUBSETS_UNIONS_NONEMPTY) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [EXISTS_TAC (← q r"a:A->bool") THEN ASM_SIMP_TAC [SUBSET_REFL] THEN ASM_SIMP_TAC [IDEAL_GENERATED_RING_IDEAL], ALL_TAC] THEN X_GEN_TAC (← q r"c:(A->bool)->bool") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "allP") (LABEL_TAC "chain"))) THEN SUBGOAL_THEN (← q r"UNIONS c subring_of (k:A ring)") ASSUME_TAC THENL [MATCH_MP_TAC SUBRING_OF_UNIONS THEN ASM_SIMP_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN USE_THEN "allP" (fun th => MESON_TAC [th]), ALL_TAC] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [FIRST_X_ASSUM (X_CHOOSE_TAC (← q r"S0:A->bool")) THEN USE_THEN "allP" (MP_TAC o (SPEC (← q r"S0:A->bool"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN REWRITE_TAC [SUBSET, IN_UNIONS] THEN X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN EXISTS_TAC (← q r"S0:A->bool") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(a:A->bool) SUBSET S0") THEN UNDISCH_TAC (← q r"(z:A) IN a") THEN SET_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"t:A") THEN STRIP_TAC THEN ASM_SIMP_TAC [IDEAL_GENERATED_EXPLICIT, CARRIER_SUBRING_GENERATED_SUBRING, IN_ELIM_THM, (← CONJUNCT2 SUBRING_GENERATED), NOT_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"K:A->bool"), (← q r"f:A->A")] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"IMAGE (f:A->A) K SUBSET UNIONS c") ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"c:(A->bool)->bool"), (← q r"IMAGE (f:A->A) K")] FINITE_SUBSET_UNIONS_CHAIN) THEN ANTS_TAC THENL [ASM_SIMP_TAC [FINITE_IMAGE, (← GSYM MEMBER_NOT_EMPTY)], DISCH_THEN (X_CHOOSE_THEN (← q r"S:A->bool") STRIP_ASSUME_TAC)] THEN USE_THEN "allP" (MP_TAC o (SPEC (← q r"S:A->bool"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"t:A"))) THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [IDEAL_GENERATED_EXPLICIT, CARRIER_SUBRING_GENERATED_SUBRING, IN_ELIM_THM, (← CONJUNCT2 SUBRING_GENERATED)] THEN MAP_EVERY EXISTS_TAC [(← q r"K:A->bool"), (← q r"f:A->A")] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], ASM SET_TAC [], ASM SET_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (SUBST1_TAC o (checkM (fun th => (do if ← (do let z5 ← (do let z6 ← (pure th); pure (concl z6)); pure (is_eq z5)) then (do let z10 ← (q r"t:A"); let z9 ← (do let z7 ← (do let z8 ← (pure th); pure (concl z8)); liftExcept (lhs z7)); pure (z9 == z10)) else pure false)))) THEN SUBGOAL_THEN (← q r"UNIONS c SUBSET ring_carrier(k:A ring)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"UNIONS c subring_of (k:A ring)") THEN SIMP_TAC [subring_of], ALL_TAC] THEN SUBGOAL_THEN (← q r"(S:A->bool) SUBSET UNIONS c") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_UNIONS] THEN MESON_TAC [(← ASSUME (← q r"(S:A->bool) IN c"))], ALL_TAC] THEN ASM_SIMP_TAC [RING_SUM_SUBRING_GENERATED] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"i:A") THEN ASM_CASES_TAC (← q r"(i:A) IN K") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(f:A->A) i IN S /\ (i:A) IN S") STRIP_ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"(S:A->bool) subring_of k") THEN UNDISCH_TAC (← q r"UNIONS c subring_of (k:A ring)") THEN REWRITE_TAC [subring_of] THEN ASM SET_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"R:A->bool") (CONJUNCTS_THEN2 STRIP_ASSUME_TAC (LABEL_TAC "max"))) THEN SUBGOAL_THEN (← q r"p SUBSET (R:A->bool)") ASSUME_TAC THENL [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"a:A->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t:A. t IN a ==> t IN R") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(a:A->bool) SUBSET R") THEN REWRITE_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(!x:A. x IN R ==> x IN ring_carrier k) /\ ring_0 k IN R /\
      ring_1 k IN R /\ (!x y. x IN R /\ y IN R ==> ring_mul k x y IN R) /\
      ring_carrier(subring_generated k R) = R") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING] THEN UNDISCH_TAC (← q r"(R:A->bool) subring_of k") THEN SIMP_TAC [subring_of, SUBSET], ALL_TAC] THEN ABBREV_TAC (← q r"J = ideal_generated (subring_generated k R) (p:A->bool)") THEN SUBGOAL_THEN (← q r"ring_ideal (subring_generated k R) (J:A->bool) /\ p SUBSET J /\
      J SUBSET R") STRIP_ASSUME_TAC THENL [EXPAND_TAC "J" THEN REWRITE_TAC [RING_IDEAL_IDEAL_GENERATED] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_REWRITE_TAC [], MP_TAC (← ISPECL [(← q r"subring_generated k (R:A->bool)"), (← q r"ideal_generated (subring_generated k R) (p:A->bool)")] RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC [RING_IDEAL_IDEAL_GENERATED]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u:A. u IN J ==> u IN R") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(J:A->bool) SUBSET R") THEN REWRITE_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y:A. y IN ring_carrier k /\
            (!t. t IN a /\ ~(t IN p)
                 ==> ~(t IN ideal_generated (subring_generated k (y INSERT R))
                                             p))
            ==> y IN R") (LABEL_TAC "H") THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(R:A->bool) SUBSET ring_carrier(subring_generated k (y INSERT R))") ASSUME_TAC THENL [REWRITE_TAC [SUBSET] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC [IN_INSERT], ALL_TAC] THEN SUBGOAL_THEN (← q r"R = ring_carrier(subring_generated k ((y:A) INSERT R))") SUBST1_TAC THENL [USE_THEN "max" MATCH_MP_TAC THEN REWRITE_TAC [SUBRING_SUBRING_GENERATED, SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"R:A->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_REWRITE_TAC [IN_INSERT]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y u:A. u IN ideal_generated (subring_generated k (y INSERT R)) p
              ==> u IN ideal_generated (subring_generated k (y INSERT R)) J") ASSUME_TAC THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC (← SET_RULE (← q r"s SUBSET t ==> (x:A) IN s ==> x IN t")) THEN MATCH_MP_TAC IDEAL_GENERATED_MONO THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x y:A. x IN a /\ ~(x IN p) /\ y IN a /\ ~(y IN p)
              ==> ring_mul k x y IN a /\ ~(ring_mul k x y IN p)") ASSUME_TAC THENL [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC [] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"!x y:A. x IN a /\ y IN a /\ ring_mul k x y IN p ==> x IN p \/ y IN p") THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"x:A"), (← q r"y:A")])) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t:A n. t IN a /\ ~(t IN p)
              ==> ring_pow k t n IN a /\ ~(ring_pow k t n IN p)") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC [ring_pow], ALL_TAC] THEN SUBGOAL_THEN (← q r"!t:A. t IN a /\ ~(t IN p) ==> ~(t = ring_0 k) /\ ring_inv k t IN R") (LABEL_TAC "tunit") THENL [X_GEN_TAC (← q r"t:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(t:A = ring_0 k)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~((t:A) IN p)") THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []] THEN SUBGOAL_THEN (← q r"(t:A) IN R /\ t IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN USE_THEN "H" MATCH_MP_TAC THEN ASM_SIMP_TAC [RING_INV] THEN X_GEN_TAC (← q r"u:A") THEN STRIP_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"R:A->bool"), (← q r"J:A->bool"), (← q r"t:A"), (← q r"u:A")] IDEAL_GENERATED_ADJOIN_INV) THEN ANTS_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN SUBGOAL_THEN (← q r"ring_mul k u (ring_pow k t n) IN a /\
        ~(ring_mul k u (ring_pow k (t:A) n) IN p)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"!t:A. t IN a /\ ~(t IN p) ==> ~(t IN J)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"ring_mul k u (ring_pow k (t:A) n)"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"proper_ideal (subring_generated k R) (J:A->bool)") ASSUME_TAC THENL [ASM_REWRITE_TAC [PROPER_IDEAL_ALT] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"!t:A. t IN a /\ ~(t IN p) ==> ~(t IN J)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"ring_1 k:A"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_ASSUM (MP_TAC o (MATCH_MP MAXIMAL_SUPERIDEAL_EXISTS)) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m:A->bool") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"prime_ideal (subring_generated k R) (m:A->bool) /\
      ring_ideal (subring_generated k R) m") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [MAXIMAL_IMP_PRIME_IDEAL, MAXIMAL_IMP_RING_IDEAL], ALL_TAC] THEN SUBGOAL_THEN (← q r"m SUBSET R /\ ring_0 k IN m /\ ~(ring_1 k IN m) /\
      (!x y. x IN R /\ y IN m ==> ring_mul k x y IN m) /\
      (!x n. x IN R /\ ring_pow k x n IN m ==> x IN (m:A->bool))") STRIP_ASSUME_TAC THENL [REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"subring_generated k (R:A->bool)"), (← q r"m:A->bool")] RING_IDEAL_IMP_SUBSET) THEN ASM_REWRITE_TAC [], MP_TAC (← ISPECL [(← q r"subring_generated k (R:A->bool)"), (← q r"m:A->bool")] IN_RING_IDEAL_0) THEN ASM_REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)], MP_TAC (← ISPECL [(← q r"subring_generated k (R:A->bool)"), (← q r"m:A->bool"), (← q r"ring_1(subring_generated k R):A")] RING_UNIT_NOT_IN_PRIME_IDEAL) THEN ASM_REWRITE_TAC [RING_UNIT_1, (← CONJUNCT2 SUBRING_GENERATED)], MP_TAC (← ISPECL [(← q r"subring_generated k (R:A->bool)"), (← q r"m:A->bool")] IN_RING_IDEAL_LMUL) THEN ASM_REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)], REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"subring_generated k (R:A->bool)"), (← q r"m:A->bool"), (← q r"x:A"), (← q r"n:num")] RING_POW_IN_PRIME_IDEAL) THEN ASM_REWRITE_TAC [RING_POW_SUBRING_GENERATED] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u:A. u IN J ==> u IN m") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(J:A->bool) SUBSET m") THEN REWRITE_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"!z:A. z IN R /\ ~(z IN m) ==> ~(z = ring_0 k) /\ ring_inv k z IN R") (LABEL_TAC "local") THENL [X_GEN_TAC (← q r"z:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(z:A = ring_0 k)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~((z:A) IN m)") THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []] THEN SUBGOAL_THEN (← q r"(z:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN USE_THEN "H" MATCH_MP_TAC THEN ASM_SIMP_TAC [RING_INV] THEN X_GEN_TAC (← q r"u:A") THEN STRIP_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"R:A->bool"), (← q r"J:A->bool"), (← q r"z:A"), (← q r"u:A")] IDEAL_GENERATED_ADJOIN_INV) THEN ANTS_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN USE_THEN "tunit" (MP_TAC o (SPEC (← q r"u:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN SUBGOAL_THEN (← q r"(u:A) IN R /\ u IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"~(z:A IN m)") THEN REWRITE_TAC [] THEN UNDISCH_TAC (← q r"!x n. x IN R /\ ring_pow k x n IN m ==> x IN (m:A->bool)") THEN DISCH_THEN (MATCH_MP_TAC o (SPECL [(← q r"z:A"), (← q r"n:num")])) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"ring_pow k z n =
        ring_mul k (ring_inv k u) (ring_mul k u (ring_pow k (z:A) n))") SUBST1_TAC THENL [MP_TAC (← RING_RULE (← q r"ring_mul k (ring_inv k u) u = ring_1 k
        ==> ring_pow k z n =
            ring_mul k (ring_inv k u) (ring_mul k u (ring_pow k (z:A) n))")) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_INV, RING_POW], ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"!x y:A. x IN R /\ y IN m ==> ring_mul k x y IN m") THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_homomorphism(subring_generated k R,k) (I:A->A)") ASSUME_TAC THENL [REWRITE_TAC [I_DEF, RING_HOMOMORPHISM_INCLUSION], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u:A. u IN a /\ ~(u IN p) ==> ~(u IN m)") ASSUME_TAC THENL [X_GEN_TAC (← q r"u:A") THEN STRIP_TAC THEN DISCH_TAC THEN USE_THEN "tunit" (MP_TAC o (SPEC (← q r"u:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN UNDISCH_TAC (← q r"~(ring_1 k:A IN m)") THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(u:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_1 k = ring_mul k (ring_inv k u) (u:A)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"!x y:A. x IN R /\ y IN m ==> ring_mul k x y IN m") THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN EXISTS_TAC (← q r"R:A->bool") THEN EXISTS_TAC (← q r"m:A->bool") THEN ASM_REWRITE_TAC [valuation_subring] THEN CONJ_TAC THENL [ALL_TAC, GEN_REWRITE_TAC id [EXTENSION] THEN REWRITE_TAC [IN_INTER] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN MATCH_MP_TAC (← TAUT (← q r"(~p ==> F) ==> p")) THEN DISCH_TAC THEN UNDISCH_TAC (← q r"!u:A. u IN a /\ ~(u IN p) ==> ~(u IN m)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], DISCH_TAC THEN UNDISCH_TAC (← q r"p SUBSET (J:A->bool)") THEN UNDISCH_TAC (← q r"p SUBSET (a:A->bool)") THEN REWRITE_TAC [SUBSET] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_SIMP_TAC []]] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN R") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"?t:A. t IN a /\ ~(t IN p) /\
            t IN ideal_generated (subring_generated k (x INSERT R)) p") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"~((x:A) IN R)") THEN USE_THEN "H" (MP_TAC o (SPEC (← q r"x:A"))) THEN REWRITE_TAC [(← ASSUME (← q r"(x:A) IN ring_carrier k"))] THEN MESON_TAC [], ALL_TAC] THEN USE_THEN "tunit" (MP_TAC o (SPEC (← q r"t:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN SUBGOAL_THEN (← q r"(t:A) IN R /\ t IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"R:A->bool"), (← q r"J:A->bool"), (← q r"x:A"), (← q r"t:A")] IDEAL_GENERATED_ADJOIN_EXPLICIT) THEN ASM_SIMP_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") (X_CHOOSE_THEN (← q r"c:num->A") (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o SYM)))) THEN SUBGOAL_THEN (← q r"!i. (c:num->A) i IN m /\ c i IN R /\ c i IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. ring_mul k (ring_inv k t) ((c:num->A) i) IN m") ASSUME_TAC THENL [GEN_TAC THEN UNDISCH_TAC (← q r"!x y:A. x IN R /\ y IN m ==> ring_mul k x y IN m") THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_sum k (0..n)
       (\i. ring_mul k (ring_mul k (ring_inv k t) ((c:num->A) i))
                       (ring_pow k x i)) = ring_1 k") ASSUME_TAC THENL [TRANS_TAC EQ_TRANS (← q r"ring_mul k (ring_inv k t)
         (ring_sum k (0..n) (\i. ring_mul k ((c:num->A) i) (ring_pow k x i)))") THEN CONJ_TAC THENL [wPart rand (rand o rand) RING_SUM_LMUL THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_INV, FINITE_NUMSEG, RING_MUL, RING_POW], DISCH_THEN (SUBST1_TAC o SYM)] THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC (← GSYM RING_MUL_ASSOC) THEN ASM_SIMP_TAC [RING_INV, RING_POW], ASM_REWRITE_TAC [] THEN MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_1 k IN ideal_generated (subring_generated k (x INSERT R)) (m:A->bool)") ASSUME_TAC THENL [ASM_SIMP_TAC [IDEAL_GENERATED_ADJOIN_EXPLICIT] THEN MAP_EVERY EXISTS_TAC [(← q r"n:num"), (← q r"\i. ring_mul k (ring_inv k t) ((c:num->A) i)")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"R:A->bool"), (← q r"m:A->bool"), (← q r"x:A")] IDEAL_GENERATED_ADJOIN_OR_INV) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [USE_THEN "local" (fun th => MESON_TAC [th]), DISCH_TAC] THEN USE_THEN "H" MATCH_MP_TAC THEN ASM_SIMP_TAC [RING_INV] THEN X_GEN_TAC (← q r"u:A") THEN STRIP_TAC THEN DISCH_TAC THEN UNDISCH_TAC (← q r"~(ring_1 k IN
        ideal_generated (subring_generated k (ring_inv k x INSERT R))
          (m:A->bool))") THEN REWRITE_TAC [] THEN USE_THEN "tunit" (MP_TAC o (SPEC (← q r"u:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN SUBGOAL_THEN (← q r"(u:A) IN R /\ u IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(u:A) IN ideal_generated (subring_generated k (ring_inv k x INSERT R)) m") ASSUME_TAC THENL [MATCH_MP_TAC (← SET_RULE (← q r"!s. s SUBSET t /\ (x:A) IN s ==> x IN t")) THEN EXISTS_TAC (← q r"ideal_generated (subring_generated k (ring_inv k x INSERT R))
          (p:A->bool)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC IDEAL_GENERATED_MONO THEN ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_1 k = ring_mul k (ring_inv k u) (u:A)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_LINV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"subring_generated k (ring_inv k x INSERT (R:A->bool))"), (← q r"ideal_generated (subring_generated k
                      (ring_inv k x INSERT R)) (m:A->bool)"), (← q r"ring_inv k u:A"), (← q r"u:A")] IN_RING_IDEAL_LMUL) THEN ASM_REWRITE_TAC [RING_IDEAL_IDEAL_GENERATED, (← CONJUNCT2 SUBRING_GENERATED)] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_SIMP_TAC [RING_INV, IN_INSERT])

  -- @@RETURN BEGIN
  return { RING_HOMOMORPHISM_ADJOIN_ROOT, VALUATION_SUBRING_DOMINATES }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- valuation_ring.ml phrases from line 1359 to 1938                       -/
/- ---------------------------------------------------------------------- -/

structure ValuationRing03 where
  -- @@FIELDS
  VALUATION_SUBRING_EXTEND_HOMOMORPHISM : thm
  INTEGRAL_CLOSURE_EQ_INTERS_VALUATION_SUBRINGS : thm
  VALUATION_RING_IMP_BEZOUT_RING : thm
  DVR_IMP_VALUATION_RING : thm
  DVR_EQ_NOETHERIAN_VALUATION_RING : thm
  DVR_EQ_INTEGRALLY_CLOSED : thm
  DVR_DIVIDES_UNIFORMIZER_POW : thm
  VALUATION_SUBRING_DEDEKIND_VALUATION : thm
  ALGEBRAICALLY_CLOSED_VALUATION_SUBRING_RETRACTION : thm
  VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD : thm
  INTEGRAL_ELEMENT_IN_ALL_VALUATION_SUBRINGS : thm
  VALUATION_SUBRING_ISOMORPHIC_IMAGE : thm
  VALUATION_RING_FRACTIONS_IMAGE : thm
  DVR_FRACTIONS_IMAGE : thm
  DVR_LOCALIZATION_UNIFORMIZER_FIELD : thm
  VALUATION_SUBRING_CONTAINS_MONIC_ROOT : thm
  VALUATION_SUBRING_POW_IN : thm
  VALUATION_SUBRING_ROOT_OF_UNITY : thm
  VALUATION_SUBRING_DVR_SUPERSET : thm
  normalized_discrete_valuation : thm
  NORMALIZED_DISCRETE_VALUATION : thm
  VALUATION_SUBRING_FIELD_OF_FRACTIONS : thm
  NORMALIZED_DISCRETE_VALUATION_VALUATION_SUBRING : thm
  NORMALIZED_DISCRETE_VALUATION_MAXIMAL_IDEAL : thm
  NORMALIZED_DISCRETE_VALUATION_DVR : thm
  DEDEKIND_VALUATION_DISCRETE : thm
  NORMALIZED_DISCRETE_VALUATION_UNIQUE : thm
  DVR_VALUATION_SUBRING_DISCRETE : thm
  NORMALIZED_DISCRETE_VALUATION_DEDEKIND_VALUATION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupValuationRing03 [HolBase] (D : ValuationRingDeps) (BValuationRing01 : ValuationRing01) (BValuationRing02 : ValuationRing02) :
    ExceptT String IO ValuationRing03 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_INT_ARITH_TAC, ASM_MESON_TAC, GEN_BETA_CONV,
        INDUCT_TAC, INT_ARITH, INT_ARITH_TAC, MESON, MESON_TAC, RING_RULE, SELECT_CONV,
        SET_RULE, SET_TAC, TAUT, new_definition, .. } := D
  let { ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD, BEZOUT_RING_2,
        CARRIER_SUBFIELD_GENERATED_SUBFIELD, CARRIER_SUBRING_GENERATED_SUBRING,
        CARRIER_SUBRING_OF, COEFF_IN_CARRIER_ALT, DEDEKIND_VALUATION_ADD,
        DEDEKIND_VALUATION_INV, DEDEKIND_VALUATION_MUL,
        DEDEKIND_VALUATION_RING_LOCALIZATION, DEDEKIND_VALUATION_WEAK_APPROXIMATION,
        DE_MORGAN_THM, DVR, DVR_DEDEKIND_VALUATION, DVR_IDEALS_TOTALLY_ORDERED,
        DVR_IDEAL_MAXIMAL_POW, DVR_IFF_LOCAL_DEDEKIND, DVR_IMP_DEDEKIND, EMPTY_SUBSET,
        EQ_TRANS, ETA_AX, EXISTS_PAIR_THM, EXISTS_UNIQUE, EXTENSION,
        FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0, FIELD_MUL_LINV, FIELD_MUL_RINV,
        FIELD_NONTRIVIAL, FIELD_OF_FRACTIONS_FRACTION_RING, FIELD_POW_EQ_0, FIELD_UNIT,
        FINITE_NUMSEG, FINITE_SING, FORALL_IN_GSPEC, FORALL_IN_IMAGE, FORALL_PAIR_THM,
        FORALL_UNWIND_THM2, FST, FUN_IN_IMAGE, IDEAL_GENERATED_0, IDEAL_GENERATED_EQ_0,
        IDEAL_GENERATED_INC, IDEAL_GENERATED_MINIMAL, IDEAL_GENERATED_MONO,
        IDEAL_GENERATED_SING, IDEAL_POW_PRINCIPAL, IMAGE_I, IMP_IMP, INSERT_SUBSET,
        INTEGRAL_DOMAIN_MUL_EQ_0, INTEGRAL_DOMAIN_POW_EQ_0, INTEGRAL_DOMAIN_REGULAR,
        INTEGRAL_ELEMENT_IMAGE, INTEGRAL_ELEMENT_IN_ADJOIN_INV,
        INTEGRAL_ELEMENT_OVER_SUBRING, INT_IMAGE, INT_LE_REFL, INT_MUL_EQ_1,
        INT_MUL_LID, INT_MUL_LZERO, INT_OF_NUM_SUC, INT_WOP, IN_CROSS, IN_ELIM_THM,
        IN_IDEAL_GENERATED_SELF, IN_IDEAL_GENERATED_SING, IN_IDEAL_GENERATED_SING_EQ,
        IN_IMAGE, IN_INSERT, IN_INTERS, IN_NUMSEG, IN_RING_IDEAL_0, IN_RING_IDEAL_LMUL,
        IN_SING, IN_SUBRING_0, IN_SUBRING_1, IN_SUBRING_MUL, IN_SUBRING_POW, IN_UNIONS,
        IN_UNIV, ISOMORPHIC_RING_DVR, ISOMORPHIC_RING_FIELDNESS, I_DEF, I_THM,
        LEFT_IMP_EXISTS_THM, MAXIMAL_IDEAL_0, MAXIMAL_IMP_PRIME_IDEAL,
        MAXIMAL_IMP_RING_IDEAL, MAXIMAL_SUPERIDEAL_EXISTS, MEMBER_NOT_EMPTY,
        MONIC_SUBRING_GENERATED, PAIR_EQ, PID, PID_EQ_NOETHERIAN_BEZOUT_DOMAIN,
        PID_IMP_INTEGRAL_DOMAIN, PID_IMP_NOETHERIAN_RING, POLY_CONST,
        POLY_EXTEND_CONST, POLY_EXTEND_FROM_SUBRING_GENERATED, POLY_EXTEND_UNIVARIATE,
        POLY_EXTEND_VAR, .. } := D.core1
  let { POLY_VAR, PROD_RING, PROPER_IDEAL_IDEAL_GENERATED_SING, RIGHT_FORALL_IMP_THM,
        RING_0, RING_1, RING_ADD, RING_ADD_LZERO, RING_ADD_RNEG, RING_ADD_RZERO,
        RING_DIV, RING_HOMOMORPHISM_0, RING_HOMOMORPHISM_1,
        RING_HOMOMORPHISM_INCLUSION, RING_HOMOMORPHISM_INV,
        RING_HOMOMORPHISM_IN_CARRIER, RING_HOMOMORPHISM_MUL, RING_HOMOMORPHISM_PAIRED,
        RING_HOMOMORPHISM_POLY_EXTEND, RING_HOMOMORPHISM_POW, RING_HOMOMORPHISM_SUM,
        RING_IDEAL_IDEAL_GENERATED, RING_IDEAL_IMP_SUBSET, RING_IDEAL_RING_KERNEL,
        RING_INV, RING_INV_0, RING_INV_INV, RING_ISOMORPHISM_IMP_EPIMORPHISM,
        RING_ISOMORPHISM_IMP_HOMOMORPHISM, RING_ISOMORPHISM_LOCALIZATION_SATURATION,
        RING_ISOMORPHISM_ONTO_IMAGE, RING_LINV_UNIQUE, RING_MONOMORPHISM_ALT,
        RING_MONOMORPHISM_IMP_HOMOMORPHISM, RING_MONOMORPHISM_INCLUSION, RING_MUL,
        RING_MULTSYS_POWERS, RING_MULTSYS_REGULAR, RING_MUL_ASSOC, RING_MUL_LID,
        RING_MUL_LZERO, RING_MUL_POW, RING_MUL_RID, RING_MUL_RZERO, RING_NEG,
        RING_NEG_0, RING_NEG_EQ_0, RING_POLYNOMIAL, RING_POW, RING_POW_ADD,
        RING_POW_INV, RING_POW_IN_IDEAL_POW, RING_POW_ONE, RING_POW_SUBRING_GENERATED,
        RING_POW_ZERO, RING_RINV_UNIQUE, RING_SUB_EQ_0, RING_SUM, RING_SUM_EQ,
        RING_SUM_LMUL, RING_SUM_SUBRING_GENERATED, RING_UNIT_1,
        RING_UNIT_NOT_IN_PRIME_IDEAL, RING_UNIT_SUBRING_OF_FIELD, SELECT_UNIQUE,
        SING_SUBSET, SUBFIELD_OF_FIELD_INV, SUBRING_GENERATED,
        SUBRING_GENERATED_BY_SUBRING_GENERATED, SUBRING_GENERATED_INC,
        SUBRING_GENERATED_INC_GEN, SUBRING_GENERATED_RING_CARRIER,
        SUBRING_OF_HOMOMORPHIC_IMAGE, SUBRING_OF_UNIONS, SUBRING_RING_IMAGE,
        SUBRING_SUBRING_GENERATED, SUBSET, SUBSET_ANTISYM, SUBSET_REFL, SUBSET_TRANS,
        SUB_ADD, ZL_SUBSETS_UNIONS_NONEMPTY, dedekind_domain, field_extension,
        field_of_fractions, fraction_ring, integral_element, isomorphic_ring,
        local_ring, o_DEF, poly_eval, poly_evaluate, principal_ideal, ring_div,
        ring_divides, ring_epimorphism, ring_homomorphism, ring_image,
        ring_isomorphism, ring_isomorphisms, ring_kernel, ring_pow, ring_sub,
        ring_unit, subring_of, .. } := D.core2
  let { IDEAL_GENERATED_ADJOIN_OR_INV, VALUATION_RING_IMP_INTEGRAL_DOMAIN,
        VALUATION_RING_IMP_LOCAL, VALUATION_SUBRING_IMP_LOCAL,
        VALUATION_SUBRING_IMP_VALUATION_RING, VALUATION_SUBRING_INTEGRAL_ELEMENT,
        VALUATION_SUBRING_INV_MAXIMAL_IDEAL, VALUATION_SUBRING_MAXIMAL_IDEAL,
        valuation_ring, valuation_subring, .. } := BValuationRing01
  let { RING_HOMOMORPHISM_ADJOIN_ROOT, VALUATION_SUBRING_DOMINATES, .. } := BValuationRing02
  -- @@SCOPE END

  let VALUATION_SUBRING_EXTEND_HOMOMORPHISM ← do
    -- every quotation and rule built with the tactics, in OCaml's order
    let invpow_lemma := (← prove r"!(r:C ring) t (c:num->C) n.
          field r /\ t IN ring_carrier r /\ ~(t = ring_0 r) /\
          (!i. c i IN ring_carrier r)
          ==> ring_mul r (ring_pow r t n)
                (ring_sum r (0..n)
                   (\i. ring_mul r (c i) (ring_pow r (ring_inv r t) i))) =
              ring_sum r (0..n) (\i. ring_mul r (c i) (ring_pow r t (n - i)))" (REPEAT STRIP_TAC THEN wPart lhand (rand o rand) RING_SUM_LMUL THEN ANTS_TAC THENL [ASM_SIMP_TAC [FINITE_NUMSEG, RING_MUL, RING_POW, RING_INV], DISCH_THEN (SUBST1_TAC o SYM)] THEN MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"ring_pow r (t:C) n = ring_mul r (ring_pow r t (n - i)) (ring_pow r t i)") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM RING_POW_ADD), SUB_ADD], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_mul r (ring_pow r (t:C) i) (ring_pow r (ring_inv r t) i) = ring_1 r") ASSUME_TAC THENL [ASM_SIMP_TAC [(← GSYM RING_MUL_POW), RING_INV, FIELD_MUL_RINV, RING_POW_ONE], ALL_TAC] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] (← RING_RULE (← q r"!r p q c u:C.
          ring_mul r q u = ring_1 r
          ==> ring_mul r (ring_mul r p q) (ring_mul r c u) =
              ring_mul r c p"))) THEN ASM_SIMP_TAC [RING_POW, RING_INV]))
    let hom_sum_lemma := (← prove r"!(k:A ring) (l:B ring) s g (h:num->A) n.
          s subring_of k /\ ring_homomorphism(subring_generated k s,l) g /\
          (!i. h i IN s)
          ==> g(ring_sum k (0..n) h) = ring_sum l (0..n) (\i. g(h i))" (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"h:num->A"), (← q r"0..n")] (← MATCH_MP RING_HOMOMORPHISM_SUM (← ASSUME (← q r"ring_homomorphism(subring_generated k s,l) (g:A->B)")))) THEN ASM_SIMP_TAC [FINITE_NUMSEG, CARRIER_SUBRING_GENERATED_SUBRING, o_DEF] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN ASM_SIMP_TAC [RING_SUM_SUBRING_GENERATED] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN ASM_MESON_TAC []))
    prove
      r"!(k:A ring) (l:B ring) r f.
          field k /\ algebraically_closed_field l /\ r subring_of k /\
          ring_homomorphism(subring_generated k r,l) f
          ==> ?v m g. valuation_subring k v /\
                      maximal_ideal (subring_generated k v) m /\
                      r SUBSET v /\
                      ring_homomorphism(subring_generated k v,l) g /\
                      (!x. x IN r ==> g x = f x) /\
                      (!x. x IN v ==> (g x = ring_0 l <=> x IN m))"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP ALGEBRAICALLY_CLOSED_FIELD_IMP_FIELD)) THEN SUBGOAL_THEN (← q r"(f:A->B)(ring_0 k) = ring_0 l") ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (MATCH_MP RING_HOMOMORPHISM_0)) THEN REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)], ALL_TAC] THEN MP_TAC (← ISPEC (← q r"\G:A#B->bool. G subring_of prod_ring k l /\
                  (!z. (ring_0 k,z) IN G ==> z = ring_0 l) /\
                  (!x. x IN r ==> (x,(f:A->B) x) IN G)") ZL_SUBSETS_UNIONS_NONEMPTY) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [EXISTS_TAC (← q r"IMAGE (\x:A. x,(f:A->B) x) r") THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"IMAGE (\x:A. x,(f:A->B) x) r =
          IMAGE (\x. x,f x) (ring_carrier(subring_generated k r))") SUBST1_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC (← q r"subring_generated k (r:A->bool)") THEN REWRITE_TAC [CARRIER_SUBRING_OF, RING_HOMOMORPHISM_PAIRED] THEN ASM_REWRITE_TAC [RING_HOMOMORPHISM_INCLUSION], REWRITE_TAC [IN_IMAGE, PAIR_EQ] THEN ASM_MESON_TAC [], REWRITE_TAC [IN_IMAGE] THEN MESON_TAC []], X_GEN_TAC (← q r"c:(A#B->bool)->bool") THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SUBRING_OF_UNIONS THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN ASM_MESON_TAC [], REWRITE_TAC [IN_UNIONS] THEN ASM_MESON_TAC [], REWRITE_TAC [IN_UNIONS] THEN ASM_MESON_TAC []]], DISCH_THEN (X_CHOOSE_THEN (← q r"G:A#B->bool") (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "isg") ASSUME_TAC)) (fun th => tactic_of do pure (LABEL_TAC "maxp" (← MESON [th] (← q r"!G':A#B->bool p.
              G' subring_of prod_ring k l /\
              (!z. (ring_0 k,z) IN G' ==> z = ring_0 l) /\
              (!x. x IN r ==> (x,(f:A->B) x) IN G') /\
              G SUBSET G' /\ p IN G'
              ==> p IN G"))))))] THEN SUBGOAL_THEN (← q r"(!x:A z:B. (x,z) IN G ==> x IN ring_carrier k /\ z IN ring_carrier l) /\
    (ring_0 k,ring_0 l) IN G /\ (ring_1 k,ring_1 l) IN G /\
    (!x z. (x,z) IN G ==> (ring_neg k x,ring_neg l z) IN G) /\
    (!x z x' z'. (x,z) IN G /\ (x',z') IN G
                 ==> (ring_add k x x',ring_add l z z') IN G) /\
    (!x z x' z'. (x,z) IN G /\ (x',z') IN G
                 ==> (ring_mul k x x',ring_mul l z z') IN G)") (CONJUNCTS_THEN2 (LABEL_TAC "gcar") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "gneg") (CONJUNCTS_THEN2 (LABEL_TAC "gadd") (LABEL_TAC "gmul")))))) THENL [UNDISCH_TAC (← q r"(G:A#B->bool) subring_of prod_ring k l") THEN REWRITE_TAC [subring_of, PROD_RING, SUBSET, FORALL_PAIR_THM, IN_CROSS] THEN CONV_TAC (TOP_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A z z':B. (x,z) IN G /\ (x,z') IN G ==> z = z'") (LABEL_TAC "func") THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier k /\ (z:B) IN ring_carrier l /\
      (z':B) IN ring_carrier l") STRIP_ASSUME_TAC THENL [USE_THEN "gcar" (fun th => tactic_of do pure (MP_TAC (← MATCH_MP th (← ASSUME (← q r"(x:A,z:B) IN G"))) THEN MP_TAC (← MATCH_MP th (← ASSUME (← q r"(x:A,z':B) IN G"))))) THEN SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(ring_0 k,ring_sub l z z') IN (G:A#B->bool)") MP_TAC THENL [SUBGOAL_THEN (← q r"ring_0 k = ring_add k (x:A) (ring_neg k x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_ADD_RNEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [ring_sub] THEN USE_THEN "gadd" MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN USE_THEN "gneg" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN USE_THEN "isg" (fun th => DISCH_THEN (MP_TAC o (MATCH_MP th))) THEN MP_TAC (← ISPECL [(← q r"l:B ring"), (← q r"z:B"), (← q r"z':B")] RING_SUB_EQ_0) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], ALL_TAC] THEN REMOVE_THEN "isg" (fun (_ : thm) => ALL_TAC) THEN ABBREV_TAC (← q r"s = IMAGE FST (G:A#B->bool)") THEN ABBREV_TAC (← q r"g = \x:A. @z:B. (x,z) IN G") THEN SUBGOAL_THEN (← q r"!x:A z:B. (x,z) IN G <=> x IN s /\ g x = z") (LABEL_TAC "gr") THENL [REPEAT GEN_TAC THEN MAP_EVERY EXPAND_TAC ["s", "g"] THEN REWRITE_TAC [IN_IMAGE, EXISTS_PAIR_THM, FST] THEN EQ_TAC THENL [DISCH_TAC THEN CONJ_TAC THENL [MAP_EVERY EXISTS_TAC [(← q r"x:A"), (← q r"z:B")] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC [] THEN X_GEN_TAC (← q r"u:B") THEN EQ_TAC THENL [DISCH_TAC THEN USE_THEN "func" MATCH_MP_TAC THEN EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC [], DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC []]], DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"a:A") (X_CHOOSE_THEN (← q r"b:B") STRIP_ASSUME_TAC)) (SUBST1_TAC o SYM)) THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC (← q r"b:B") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(!x:A. x IN s ==> x IN ring_carrier k /\ (g:A->B) x IN ring_carrier l) /\
    (ring_0 k IN s /\ g(ring_0 k) = ring_0 l) /\
    (ring_1 k IN s /\ g(ring_1 k) = ring_1 l) /\
    (!x. x IN s ==> ring_neg k x IN s /\ g(ring_neg k x) = ring_neg l (g x)) /\
    (!x y. x IN s /\ y IN s
           ==> ring_add k x y IN s /\
               g(ring_add k x y) = ring_add l (g x) (g y)) /\
    (!x y. x IN s /\ y IN s
           ==> ring_mul k x y IN s /\
               g(ring_mul k x y) = ring_mul l (g x) (g y))") STRIP_ASSUME_TAC THENL [SUBGOAL_THEN (← q r"!x:A. x IN s ==> (x,(g:A->B) x) IN G") (LABEL_TAC "gin") THENL [USE_THEN "gr" (fun th => SIMP_TAC [th]), ALL_TAC] THEN USE_THEN "gr" (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN USE_THEN "gcar" MATCH_MP_TAC THEN USE_THEN "gin" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], FIRST_ASSUM ACCEPT_TAC, FIRST_ASSUM ACCEPT_TAC, REPEAT STRIP_TAC THEN USE_THEN "gneg" MATCH_MP_TAC THEN USE_THEN "gin" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN USE_THEN "gadd" MATCH_MP_TAC THEN CONJ_TAC THEN USE_THEN "gin" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN USE_THEN "gmul" MATCH_MP_TAC THEN CONJ_TAC THEN USE_THEN "gin" MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MAP_EVERY (fun t => REMOVE_THEN t (fun (_ : thm) => ALL_TAC)) ["func", "gcar", "gneg", "gadd", "gmul"] THEN SUBGOAL_THEN (← q r"(s:A->bool) subring_of k") ASSUME_TAC THENL [REWRITE_TAC [subring_of, SUBSET] THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_homomorphism(subring_generated k s,l) (g:A->B)") ASSUME_TAC THENL [ASM_SIMP_TAC [ring_homomorphism, CARRIER_SUBRING_GENERATED_SUBRING, (← CONJUNCT2 SUBRING_GENERATED), SUBSET, FORALL_IN_IMAGE], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A n. x IN s ==> (g:A->B)(ring_pow k x n) = ring_pow l (g x) n") ASSUME_TAC THENL [MP_TAC (← MATCH_MP RING_HOMOMORPHISM_POW (← ASSUME (← q r"ring_homomorphism(subring_generated k s,l) (g:A->B)"))) THEN ASM_SIMP_TAC [RING_POW_SUBRING_GENERATED, CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN SUBGOAL_THEN (← q r"(r:A->bool) SUBSET s /\ !x. x IN r ==> (g:A->B) x = f x") STRIP_ASSUME_TAC THENL [MP_TAC (← ASSUME (← q r"!x. x IN r ==> (x,(f:A->B) x) IN G")) THEN USE_THEN "gr" (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [SUBSET] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_ideal (subring_generated k s) {z:A | z IN s /\ (g:A->B) z = ring_0 l}") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"{z:A | z IN s /\ (g:A->B) z = ring_0 l} =
      ring_kernel(subring_generated k s,l) g") SUBST1_TAC THENL [ASM_SIMP_TAC [ring_kernel, CARRIER_SUBRING_GENERATED_SUBRING], MATCH_MP_TAC RING_IDEAL_RING_KERNEL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y. y IN ring_carrier k /\
        (?w. w IN ring_carrier l /\
             !n a. (!i. a i IN s) /\
                   ring_sum k (0..n)
                     (\i. ring_mul k (a i) (ring_pow k y i)) = ring_0 k
                   ==> ring_sum l (0..n)
                         (\i. ring_mul l ((g:A->B)(a i)) (ring_pow l w i)) =
                       ring_0 l)
        ==> y IN s") (LABEL_TAC "adj") THENL [X_GEN_TAC (← q r"y:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"w:B") STRIP_ASSUME_TAC)) THEN ABBREV_TAC (← q r"G' = IMAGE (\p:(1->num)->A.
                    poly_extend (subring_generated k s,k) (\x:A. x) (\u:1. y) p,
                    poly_extend (subring_generated k s,l) (g:A->B) (\u:1. w) p)
                 (ring_carrier(poly_ring (subring_generated k s) (:1)))") THEN SUBGOAL_THEN (← q r"(G':A#B->bool) subring_of prod_ring k l") ASSUME_TAC THENL [EXPAND_TAC "G'" THEN MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC (← q r"poly_ring (subring_generated k (s:A->bool)) (:1)") THEN REWRITE_TAC [CARRIER_SUBRING_OF, RING_HOMOMORPHISM_PAIRED, ETA_AX] THEN CONJ_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_POLY_EXTEND THEN ASM_REWRITE_TAC [RING_HOMOMORPHISM_INCLUSION, IN_UNIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"(G:A#B->bool) SUBSET G'") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"x:A"), (← q r"z:B")] THEN USE_THEN "gr" (fun th => REWRITE_TAC [th]) THEN STRIP_TAC THEN EXPAND_TAC "G'" THEN REWRITE_TAC [IN_IMAGE, PAIR_EQ] THEN EXISTS_TAC (← q r"poly_const (subring_generated k s) (x:A):(1->num)->A") THEN ASM_SIMP_TAC [POLY_CONST, POLY_EXTEND_CONST, RING_HOMOMORPHISM_INCLUSION, CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN SUBGOAL_THEN (← q r"!z. (ring_0 k,z) IN (G':A#B->bool) ==> z = ring_0 l") ASSUME_TAC THENL [X_GEN_TAC (← q r"z:B") THEN EXPAND_TAC "G'" THEN REWRITE_TAC [IN_IMAGE, PAIR_EQ] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:(1->num)->A") (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (ASSUME_TAC o SYM) SUBST1_TAC) ASSUME_TAC)) THEN MP_TAC (← ISPECL [(← q r"subring_generated k (s:A->bool)"), (← q r"l:B ring"), (← q r"g:A->B"), (← q r"\u:1. (w:B)"), (← q r"p:(1->num)->A")] POLY_EXTEND_UNIVARIATE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN SUBST1_TAC] THEN REWRITE_TAC [] THEN FIRST_X_ASSUM (MATCH_MP_TAC o (checkM (fun th => (do if ← (do let z80 ← (do let z81 ← (pure th); pure (concl z81)); pure (is_forall z80)) then (do let z82 ← (do let z83 ← (pure th); pure (concl z83)); canM (fun z84 => (do let z85 ← (pure z84); find_termM (fun z86 => (do let z88 ← (pure z86); let z87 ← (q r"w:B"); pure (z87 == z88))) z85)) z82) else pure false)))) THEN REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"subring_generated k (s:A->bool)"), (← q r"p:(1->num)->A"), (← q r"i:num")] COEFF_IN_CARRIER_ALT) THEN ASM_SIMP_TAC [RING_POLYNOMIAL, CARRIER_SUBRING_GENERATED_SUBRING], MP_TAC (← ISPECL [(← q r"subring_generated k (s:A->bool)"), (← q r"k:A ring"), (← q r"\x:A. x"), (← q r"\u:1. (y:A)"), (← q r"p:(1->num)->A")] POLY_EXTEND_UNIVARIATE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [RING_HOMOMORPHISM_INCLUSION], ALL_TAC] THEN DISCH_THEN (SUBST1_TAC o (SYM o BETA_RULE)) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(y:A,w:B) IN G") MP_TAC THENL [USE_THEN "maxp" MATCH_MP_TAC THEN EXISTS_TAC (← q r"G':A#B->bool") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MP_TAC (← ASSUME (← q r"!x. x IN r ==> (x,(f:A->B) x) IN G")) THEN UNDISCH_TAC (← q r"(G:A#B->bool) SUBSET G'") THEN REWRITE_TAC [SUBSET] THEN MESON_TAC [], EXPAND_TAC "G'" THEN REWRITE_TAC [IN_IMAGE, PAIR_EQ] THEN EXISTS_TAC (← q r"poly_var (subring_generated k (s:A->bool)) one") THEN ASM_SIMP_TAC [POLY_VAR, POLY_EXTEND_VAR, RING_HOMOMORPHISM_INCLUSION, IN_UNIV]], USE_THEN "gr" (fun th => REWRITE_TAC [th]) THEN SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN s /\ ~((g:A->B) x = ring_0 l) ==> ring_inv k x IN s") (LABEL_TAC "loc") THENL [X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN REMOVE_THEN "adj" MATCH_MP_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier k /\ ~(x = ring_0 k)") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [ASM_SIMP_TAC [], DISCH_TAC THEN UNDISCH_TAC (← q r"~((g:A->B) x = ring_0 l)") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [ASM_SIMP_TAC [RING_INV], ALL_TAC] THEN EXISTS_TAC (← q r"ring_inv l ((g:A->B) x)") THEN CONJ_TAC THENL [ASM_SIMP_TAC [RING_INV], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"a:num->A")] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!i. (a:num->A) i IN ring_carrier k /\ (g:A->B)(a i) IN ring_carrier l") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_sum k (0..n) (\i. ring_mul k ((a:num->A) i) (ring_pow k x (n - i))) =
      ring_0 k") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"x:A"), (← q r"a:num->A"), (← q r"n:num")] invpow_lemma) THEN ASM_SIMP_TAC [RING_MUL_RZERO, RING_POW] THEN DISCH_THEN (ACCEPT_TAC o SYM), ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_sum l (0..n)
        (\i. ring_mul l ((g:A->B)((a:num->A) i)) (ring_pow l (g x) (n - i))) =
      ring_0 l") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"l:B ring"), (← q r"s:A->bool"), (← q r"g:A->B"), (← q r"\i. ring_mul k ((a:num->A) i) (ring_pow k x (n - i))"), (← q r"n:num")] hom_sum_lemma) THEN ASM_SIMP_TAC [IN_SUBRING_POW] THEN DISCH_THEN (ACCEPT_TAC o SYM), ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"l:B ring"), (← q r"(g:A->B) x"), (← q r"\i. (g:A->B)((a:num->A) i)"), (← q r"n:num")] invpow_lemma) THEN ASM_SIMP_TAC [] THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN, RING_POW, RING_SUM, FIELD_POW_EQ_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"valuation_subring k (s:A->bool)") ASSUME_TAC THENL [ASM_REWRITE_TAC [valuation_subring] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"s:A->bool"), (← q r"{z:A | z IN s /\ (g:A->B) z = ring_0 l}"), (← q r"x:A")] IDEAL_GENERATED_ADJOIN_OR_INV) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [USE_THEN "loc" (fun th => MESON_TAC [th]), MATCH_MP_TAC FIELD_NONTRIVIAL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN DISCH_THEN (DISJ_CASES_THEN ASSUME_TAC) THENL [DISJ1_TAC, DISJ2_TAC] THEN REMOVE_THEN "adj" MATCH_MP_TAC THEN (CONJ_TAC THENL [ASM_SIMP_TAC [RING_INV], MATCH_MP_TAC RING_HOMOMORPHISM_ADJOIN_ROOT THEN ASM_SIMP_TAC [RING_INV]]), ALL_TAC] THEN REMOVE_THEN "adj" (fun (_ : thm) => ALL_TAC) THEN REMOVE_THEN "maxp" (fun (_ : thm) => ALL_TAC) THEN MAP_EVERY EXISTS_TAC [(← q r"s:A->bool"), (← q r"{x:A | x IN s /\ (x = ring_0 k \/ ~(ring_inv k x IN s))}"), (← q r"g:A->B")] THEN ASM_SIMP_TAC [VALUATION_SUBRING_MAXIMAL_IDEAL] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN EQ_TAC THENL [DISCH_TAC THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ASSUME (← q r"(g:A->B)(ring_1 k) = ring_1 l")) THEN SUBGOAL_THEN (← q r"ring_1 k = ring_mul k x (ring_inv k (x:A))") SUBST1_TAC THENL [ASM_SIMP_TAC [FIELD_MUL_RINV], ALL_TAC] THEN ASM_SIMP_TAC [RING_MUL_LZERO] THEN MP_TAC (← MATCH_MP FIELD_NONTRIVIAL (← ASSUME (← q r"field (l:B ring)"))) THEN MESON_TAC [], STRIP_TAC THENL [ASM_REWRITE_TAC [], REMOVE_THEN "loc" (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC []]])

  let INTEGRAL_CLOSURE_EQ_INTERS_VALUATION_SUBRINGS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k a:A->bool.
          field k /\ a subring_of k
          ==> {x | integral_element (subring_generated k a,k) I x} =
              INTERS {b | valuation_subring k b /\ a SUBSET b}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"ring_homomorphism(subring_generated k a,k) (I:A->A)") ASSUME_TAC THENL [REWRITE_TAC [I_DEF, RING_HOMOMORPHISM_INCLUSION], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_carrier(subring_generated k a) = (a:A->bool) /\
      a SUBSET ring_carrier k /\ ring_0 k IN a") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING] THEN UNDISCH_TAC (← q r"(a:A->bool) subring_of k") THEN SIMP_TAC [subring_of], ALL_TAC] THEN GEN_REWRITE_TAC id [EXTENSION] THEN REWRITE_TAC [IN_INTERS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [DISCH_TAC THEN X_GEN_TAC (← q r"b:A->bool") THEN STRIP_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN EXISTS_TAC (← q r"k:A ring") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_OVER_SUBRING THEN MAP_EVERY EXISTS_TAC [(← q r"subring_generated k (a:A->bool)"), (← q r"I:A->A")] THEN ASM_REWRITE_TAC [IMAGE_I] THEN FIRST_X_ASSUM (STRIP_ASSUME_TAC o ((GEN_REWRITE_RULE id [valuation_subring]) o (checkM (fun th => (tryCatch (do let z11 ← (pure "valuation_subring"); let z10 ← (do pure (Prod.fst (← (do let z7 ← (do pure (Prod.fst (← (do let z8 ← (do let z9 ← (pure th); pure (concl z9)); pure (strip_comb z8))))); liftExcept (dest_const z7))))); pure (z10 == z11)) (fun _ => (pure false))))))) THEN ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING], DISCH_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier k") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [valuation_subring, CARRIER_SUBRING_OF] THEN REWRITE_TAC [SUBSET_REFL] THEN MESON_TAC [], ALL_TAC] THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THENL [MP_TAC (← ISPECL [(← q r"subring_generated k (a:A->bool)"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"ring_0 k:A")] INTEGRAL_ELEMENT_IMAGE) THEN ASM_REWRITE_TAC [I_THM], ALL_TAC] THEN MATCH_MP_TAC (← TAUT (← q r"(~p ==> F) ==> p")) THEN DISCH_TAC THEN ABBREV_TAC (← q r"y = ring_inv k (x:A)") THEN SUBGOAL_THEN (← q r"(y:A) IN ring_carrier k /\ ~(y = ring_0 k) /\
                  ring_inv k y = x") STRIP_ASSUME_TAC THENL [EXPAND_TAC "y" THEN ASM_SIMP_TAC [RING_INV, FIELD_INV_EQ_0, RING_INV_INV, FIELD_UNIT], ALL_TAC] THEN ABBREV_TAC (← q r"a' = ring_carrier(subring_generated k ((y:A) INSERT a))") THEN SUBGOAL_THEN (← q r"a' subring_of (k:A ring) /\ subring_generated k a' =
      subring_generated k ((y:A) INSERT a) /\ a SUBSET a' /\ (y:A) IN a' /\
      ~(x IN a')") STRIP_ASSUME_TAC THENL [EXPAND_TAC "a'" THEN REWRITE_TAC [SUBRING_SUBRING_GENERATED, SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [SUBSET] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_REWRITE_TAC [IN_INSERT] THEN ASM SET_TAC [], MATCH_MP_TAC SUBRING_GENERATED_INC_GEN THEN ASM_REWRITE_TAC [IN_INSERT], DISCH_TAC THEN UNDISCH_TAC (← q r"~integral_element (subring_generated k a,k) I (x:A)") THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRAL_ELEMENT_IN_ADJOIN_INV THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "a'" THEN FIRST_ASSUM ACCEPT_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"~ring_unit (subring_generated k a') (y:A)") ASSUME_TAC THENL [ASM_SIMP_TAC [RING_UNIT_SUBRING_OF_FIELD], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"subring_generated k (a':A->bool)"), (← q r"ideal_generated (subring_generated k a') {y:A}")] MAXIMAL_SUPERIDEAL_EXISTS) THEN ANTS_TAC THENL [ASM_SIMP_TAC [PROPER_IDEAL_IDEAL_GENERATED_SING, CARRIER_SUBRING_GENERATED_SUBRING], DISCH_THEN (X_CHOOSE_THEN (← q r"m':A->bool") STRIP_ASSUME_TAC)] THEN SUBGOAL_THEN (← q r"(y:A) IN m'") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ideal_generated (subring_generated k a') {y:A} SUBSET m'") THEN REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC IDEAL_GENERATED_INC THEN ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING, IN_SING, SING_SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"a':A->bool"), (← q r"m':A->bool")] VALUATION_SUBRING_DOMINATES) THEN ANTS_TAC THENL [ASM_SIMP_TAC [MAXIMAL_IMP_PRIME_IDEAL], DISCH_THEN (X_CHOOSE_THEN (← q r"b:A->bool") (X_CHOOSE_THEN (← q r"m:A->bool") STRIP_ASSUME_TAC))] THEN SUBGOAL_THEN (← q r"(x:A) IN b /\ (y:A) IN m") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"a':A->bool") THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"a' INTER m = (m':A->bool)") THEN UNDISCH_TAC (← q r"(y:A) IN m'") THEN SET_TAC []], ALL_TAC] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o ((GEN_REWRITE_RULE id [valuation_subring]) o (checkM (fun th => (tryCatch (do let z5 ← (pure "valuation_subring"); let z4 ← (do pure (Prod.fst (← (do let z1 ← (do pure (Prod.fst (← (do let z2 ← (do let z3 ← (pure th); pure (concl z3)); pure (strip_comb z2))))); liftExcept (dest_const z1))))); pure (z4 == z5)) (fun _ => (pure false))))))) THEN MP_TAC (← ISPECL [(← q r"subring_generated k (b:A->bool)"), (← q r"m:A->bool"), (← q r"ring_1(subring_generated k b):A")] RING_UNIT_NOT_IN_PRIME_IDEAL) THEN ASM_SIMP_TAC [MAXIMAL_IMP_PRIME_IDEAL, RING_UNIT_1] THEN REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)] THEN SUBGOAL_THEN (← q r"ring_1 k = ring_mul k (x:A) y") SUBST1_TAC THENL [EXPAND_TAC "y" THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"subring_generated k (b:A->bool)"), (← q r"m:A->bool"), (← q r"x:A"), (← q r"y:A")] IN_RING_IDEAL_LMUL) THEN ASM_SIMP_TAC [MAXIMAL_IMP_RING_IDEAL, CARRIER_SUBRING_GENERATED_SUBRING, (← CONJUNCT2 SUBRING_GENERATED)])

  let VALUATION_RING_IMP_BEZOUT_RING ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!r:A ring. valuation_ring r ==> bezout_ring r"
      (SUBGOAL_THEN (← q r"!r a b:A. b IN ring_carrier r /\ ring_divides r a b
                ==> ideal_generated r {a,b} = ideal_generated r {a}") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN REWRITE_TAC [RING_IDEAL_IDEAL_GENERATED, INSERT_SUBSET, EMPTY_SUBSET] THEN CONJ_TAC THENL [ASM_MESON_TAC [ring_divides, IN_IDEAL_GENERATED_SELF], ASM_SIMP_TAC [IN_IDEAL_GENERATED_SING]], MATCH_MP_TAC IDEAL_GENERATED_MONO THEN SET_TAC []], ALL_TAC] THEN REWRITE_TAC [valuation_ring, BEZOUT_RING_2, principal_ideal] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"a:A"), (← q r"b:A")])) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THENL [EXISTS_TAC (← q r"a:A") THEN ASM_SIMP_TAC [], EXISTS_TAC (← q r"b:A") THEN ONCE_REWRITE_TAC [(← SET_RULE (← q r"{a:A,b} = {b,a}"))] THEN ASM_SIMP_TAC []])

  let DVR_IMP_VALUATION_RING ← prove
    r"!r:A ring. DVR r ==> valuation_ring r"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [valuation_ring] THEN CONJ_TAC THENL [ASM_MESON_TAC [DVR, PID_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"a:A"), (← q r"b:A")] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"ideal_generated r {a:A}"), (← q r"ideal_generated r {b:A}")] DVR_IDEALS_TOTALLY_ORDERED) THEN ASM_REWRITE_TAC [RING_IDEAL_IDEAL_GENERATED] THEN DISCH_THEN DISJ_CASES_TAC THENL [DISJ2_TAC, DISJ1_TAC] THEN ASM_SIMP_TAC [(← GSYM IN_IDEAL_GENERATED_SING_EQ)] THEN FIRST_X_ASSUM (MATCH_MP_TAC o (REWRITE_RULE [SUBSET])) THEN ASM_REWRITE_TAC [IN_IDEAL_GENERATED_SELF])

  let DVR_EQ_NOETHERIAN_VALUATION_RING ← prove
    r"!r:A ring. DVR r <=> valuation_ring r /\ noetherian_ring r /\ ~(field r)"
    (GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL [ASM_SIMP_TAC [DVR_IMP_VALUATION_RING] THEN ASM_MESON_TAC [DVR, PID_IMP_NOETHERIAN_RING], ASM_SIMP_TAC [DVR, VALUATION_RING_IMP_LOCAL, PID_EQ_NOETHERIAN_BEZOUT_DOMAIN, VALUATION_RING_IMP_BEZOUT_RING, VALUATION_RING_IMP_INTEGRAL_DOMAIN]])

  let DVR_EQ_INTEGRALLY_CLOSED ← prove
    r"!r:A ring.
        integral_domain r /\ noetherian_ring r /\ local_ring r /\
        ~(field r) /\
        (!p. prime_ideal r p /\ ~(p = {ring_0 r}) ==> maximal_ideal r p)
        ==> (DVR r <=> integrally_closed r) /\ (DVR r <=> valuation_ring r)"
    (REPEAT STRIP_TAC THENL [ASM_SIMP_TAC [DVR_IFF_LOCAL_DEDEKIND, dedekind_domain], ASM_SIMP_TAC [DVR_EQ_NOETHERIAN_VALUATION_RING]])

  let DVR_DIVIDES_UNIFORMIZER_POW ← prove
    r"!r (q:A) a.
        DVR r /\ maximal_ideal r (ideal_generated r {q}) /\
        q IN ring_carrier r /\ a IN ring_carrier r /\ ~(a = ring_0 r)
        ==> ?s d. d IN ring_carrier r /\ ring_mul r a d = ring_pow r q s"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"ideal_generated r {q:A}"), (← q r"ideal_generated r {a:A}")] DVR_IDEAL_MAXIMAL_POW) THEN ASM_REWRITE_TAC [RING_IDEAL_IDEAL_GENERATED, IDEAL_GENERATED_EQ_0] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN MAP_EVERY EXISTS_TAC [(← q r"n:num")] THEN SUBGOAL_THEN (← q r"ring_pow r (q:A) n IN ideal_generated r {a}") MP_TAC THENL [ASM_SIMP_TAC [IDEAL_POW_PRINCIPAL, IN_IDEAL_GENERATED_SELF, RING_POW], ALL_TAC] THEN ASM_SIMP_TAC [IN_IDEAL_GENERATED_SING_EQ, ring_divides] THEN MESON_TAC [])

  let VALUATION_SUBRING_DEDEKIND_VALUATION ← prove
    r"!r k (h:A->B) P.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> valuation_subring k
             {x | x IN ring_carrier k /\
                  (x = ring_0 k \/ &0 <= dedekind_valuation (r,k) h P x)}"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [field_of_fractions])) THEN REWRITE_TAC [valuation_subring] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"k:B ring"), (← q r"h:A->B"), (← q r"P:A->bool")] DEDEKIND_VALUATION_RING_LOCALIZATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"g:(A#A->bool)->B") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN MP_TAC (← ISPECL [(← q r"ring_localization r (ring_carrier r DIFF P:A->bool)"), (← q r"k:B ring"), (← q r"g:(A#A->bool)->B")] SUBRING_RING_IMAGE) THEN ASM_SIMP_TAC [RING_MONOMORPHISM_IMP_HOMOMORPHISM, ring_image], ALL_TAC] THEN X_GEN_TAC (← q r"x:B") THEN STRIP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_SIMP_TAC [RING_INV, FIELD_INV_EQ_0, DEDEKIND_VALUATION_INV] THEN INT_ARITH_TAC)

  let ALGEBRAICALLY_CLOSED_VALUATION_SUBRING_RETRACTION ← prove
    r"!k k' (i:A->C).
        algebraically_closed_field k /\ field_extension (k,k') i
        ==> ?(av:C->bool) (sg:C->A).
              valuation_subring k' av /\
              (!c. c IN ring_carrier k ==> i c IN av) /\
              ring_homomorphism(subring_generated k' av,k) sg /\
              (!y. y IN av
                   ==> (sg y = ring_0 k <=>
                        y = ring_0 k' \/ ~(ring_inv k' y IN av))) /\
              (!c. c IN ring_carrier k ==> sg(i c) = c)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [field_extension] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"i:A->C"), (← q r"k:A ring"), (← q r"k':C ring")] RING_ISOMORPHISM_ONTO_IMAGE) THEN ASM_REWRITE_TAC [ring_isomorphism, ring_isomorphisms] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"g:C->A") STRIP_ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"k':C ring"), (← q r"k:A ring"), (← q r"ring_image (k,k') (i:A->C)"), (← q r"g:C->A")] VALUATION_SUBRING_EXTEND_HOMOMORPHISM) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUBRING_RING_IMAGE THEN MATCH_MP_TAC RING_MONOMORPHISM_IMP_HOMOMORPHISM THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"v:C->bool"), (← q r"m:C->bool"), (← q r"sg:C->A")] THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC [(← q r"v:C->bool"), (← q r"sg:C->A")] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], X_GEN_TAC (← q r"c:A") THEN DISCH_TAC THEN FIRST_ASSUM (MATCH_MP_TAC o (GEN_REWRITE_RULE id [SUBSET])) THEN REWRITE_TAC [ring_image] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], MP_TAC (← ISPECL [(← q r"k':C ring"), (← q r"v:C->bool"), (← q r"m:C->bool")] VALUATION_SUBRING_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST_ALL_TAC THEN X_GEN_TAC (← q r"y:C") THEN DISCH_TAC THEN ASM_SIMP_TAC [IN_ELIM_THM], X_GEN_TAC (← q r"c:A") THEN DISCH_TAC THEN TRANS_TAC EQ_TRANS (← q r"(g:C->A)((i:A->C) c)") THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [ring_image] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC []]])

  let VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD ← prove
    r"!(k:A ring) v (fb:C ring) s.
        valuation_subring k v /\ field fb /\
        ring_homomorphism(subring_generated k v,fb) s /\
        (!a. a IN v
             ==> (s a = ring_0 fb <=> a = ring_0 k \/ ~(ring_inv k a IN v)))
        ==> IMAGE s v subfield_of fb /\
            ring_carrier(subfield_generated fb (IMAGE s v)) = IMAGE s v"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM ((LABEL_TAC "hs") o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_forall z2))))) THEN SUBGOAL_THEN (← q r"(v:A->bool) subring_of k /\ field (k:A ring)") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [valuation_subring], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_carrier(subring_generated (k:A ring) v) = v") ASSUME_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN SUBGOAL_THEN (← q r"(v:A->bool) SUBSET ring_carrier (k:A ring)") ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [subring_of])) THEN SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN v ==> (s:A->C) x IN ring_carrier fb") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ring_homomorphism(subring_generated (k:A ring) v,fb) (s:A->C)") THEN ASM_REWRITE_TAC [ring_homomorphism] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (s:A->C) v subring_of fb") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"subring_generated (k:A ring) v"), (← q r"fb:C ring"), (← q r"s:A->C"), (← q r"ring_carrier(subring_generated (k:A ring) v)")] SUBRING_OF_HOMOMORPHIC_IMAGE) THEN REWRITE_TAC [CARRIER_SUBRING_OF] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (s:A->C) v subfield_of fb") ASSUME_TAC THENL [MATCH_MP_TAC SUBFIELD_OF_FIELD_INV THEN ASM_REWRITE_TAC [FORALL_IN_IMAGE] THEN X_GEN_TAC (← q r"a:A") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"(s:A->C) a = ring_0 fb") THENL [ASM_REWRITE_TAC [RING_INV_0, IN_IMAGE] THEN EXISTS_TAC (← q r"a:A") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REMOVE_THEN "hs" (MP_TAC o (SPEC (← q r"a:A"))) THEN ASM_REWRITE_TAC [DE_MORGAN_THM] THEN STRIP_TAC THEN REWRITE_TAC [IN_IMAGE] THEN EXISTS_TAC (← q r"ring_inv k (a:A)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC [] THEN MP_TAC (← ISPECL [(← q r"subring_generated (k:A ring) v"), (← q r"fb:C ring"), (← q r"s:A->C")] RING_HOMOMORPHISM_MUL) THEN MP_TAC (← ISPECL [(← q r"subring_generated (k:A ring) v"), (← q r"fb:C ring"), (← q r"s:A->C")] RING_HOMOMORPHISM_1) THEN ASM_REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"a:A"), (← q r"ring_inv k (a:A)")])) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN MATCH_MP_TAC FIELD_MUL_RINV THEN ASM_REWRITE_TAC [] THEN ASM SET_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [CARRIER_SUBFIELD_GENERATED_SUBFIELD])

  let INTEGRAL_ELEMENT_IN_ALL_VALUATION_SUBRINGS ← prove
    r"!(l:B ring) (S:B->bool) u.
     field l /\ S SUBSET ring_carrier l /\
     (!V. valuation_subring l V /\ S SUBSET V ==> u IN V)
     ==> integral_element (subring_generated l S,l) I u"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"l:B ring"), (← q r"ring_carrier(subring_generated l (S:B->bool))")] INTEGRAL_CLOSURE_EQ_INTERS_VALUATION_SUBRINGS) THEN ASM_REWRITE_TAC [SUBRING_SUBRING_GENERATED, SUBRING_GENERATED_BY_SUBRING_GENERATED] THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_INTERS] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN X_GEN_TAC (← q r"V:B->bool") THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN TRANS_TAC SUBSET_TRANS (← q r"ring_carrier(subring_generated l (S:B->bool))") THEN ASM_REWRITE_TAC [SUBSET] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBRING_GENERATED_INC THEN ASM_REWRITE_TAC [])

  let VALUATION_SUBRING_ISOMORPHIC_IMAGE ← prove
    r"!k k' (f:A->B) b.
        ring_isomorphism (k,k') f /\ valuation_subring k b
        ==> valuation_subring k' (IMAGE f b)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [valuation_subring] THEN STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP RING_ISOMORPHISM_IMP_HOMOMORPHISM)) THEN REPEAT CONJ_TAC THENL [ASM_MESON_TAC [ISOMORPHIC_RING_FIELDNESS, isomorphic_ring], MATCH_MP_TAC SUBRING_OF_HOMOMORPHIC_IMAGE THEN EXISTS_TAC (← q r"k:A ring") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"y:B") THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (CONJUNCT2 o ((GEN_REWRITE_RULE id [ring_epimorphism]) o (MATCH_MP RING_ISOMORPHISM_IMP_EPIMORPHISM)))) THEN REWRITE_TAC [EXTENSION, IN_IMAGE] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:B"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"x:A") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~((f:A->B) x = ring_0 k')") THEN ASM_SIMP_TAC [(← MATCH_MP RING_HOMOMORPHISM_0 (← ASSUME (← q r"ring_homomorphism(k:A ring,k':B ring) f")))], ALL_TAC] THEN SUBGOAL_THEN (← q r"~((x:A) = ring_0 k)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~((f:A->B) x = ring_0 k')") THEN ASM_SIMP_TAC [(← MATCH_MP RING_HOMOMORPHISM_0 (← ASSUME (← q r"ring_homomorphism(k:A ring,k':B ring) f")))], ALL_TAC] THEN STRIP_TAC THENL [DISJ1_TAC THEN EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC [], DISJ2_TAC THEN EXISTS_TAC (← q r"ring_inv k (x:A)") THEN ASM_REWRITE_TAC []] THEN MP_TAC (← SPEC (← q r"x:A") (← MATCH_MP RING_HOMOMORPHISM_INV (← ASSUME (← q r"ring_homomorphism(k:A ring,k':B ring) f")))) THEN ASM_SIMP_TAC [FIELD_UNIT] THEN DISCH_THEN (ACCEPT_TAC o SYM))

  let VALUATION_RING_FRACTIONS_IMAGE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!r k (h:A->B).
          valuation_ring r /\ field_of_fractions (r,k) h
          ==> valuation_subring k (IMAGE h (ring_carrier r))"
      (REPEAT GEN_TAC THEN REWRITE_TAC [field_of_fractions, valuation_subring] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "frac")))) THEN ASM_REWRITE_TAC [] THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP VALUATION_RING_IMP_INTEGRAL_DOMAIN)) THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN)) THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [RING_MONOMORPHISM_ALT])) THEN SUBGOAL_THEN (← q r"!c:A. c IN ring_carrier r ==> (h:A->B) c IN ring_carrier k") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_HOMOMORPHISM_IN_CARRIER THEN EXISTS_TAC (← q r"r:A ring") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"k:B ring"), (← q r"h:A->B")] SUBRING_RING_IMAGE) THEN ASM_REWRITE_TAC [ring_image], ALL_TAC] THEN X_GEN_TAC (← q r"x:B") THEN STRIP_TAC THEN USE_THEN "frac" (MP_TAC o (SPEC (← q r"x:B"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"a:A") (X_CHOOSE_THEN (← q r"b:A") STRIP_ASSUME_TAC)) THEN SUBGOAL_THEN (← q r"~((h:A->B) b = ring_0 k)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"~((h:A->B) a = ring_0 k)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ring_mul k ((h:A->B) b) x = h a") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"(h:A->B) a IN ring_carrier k /\ h b IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"k:B ring"), (← q r"h:A->B")] RING_HOMOMORPHISM_MUL) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o ((SPECL [(← q r"a:A"), (← q r"b:A")]) o (CONJUNCT2 o (GEN_REWRITE_RULE id [valuation_ring])))) THEN ASM_REWRITE_TAC [ring_divides] THEN DISCH_THEN (DISJ_CASES_THEN (X_CHOOSE_THEN (← q r"c:A") STRIP_ASSUME_TAC)) THEN REWRITE_TAC [IN_IMAGE] THENL [DISJ2_TAC THEN EXISTS_TAC (← q r"c:A") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RING_RINV_UNIQUE THEN ASM_SIMP_TAC [] THEN MP_TAC (← INST [((← q r"(h:A->B) a"), (← q r"a':B")), ((← q r"(h:A->B) b"), (← q r"b':B")), ((← q r"ring_inv k ((h:A->B) a)"), (← q r"i:B")), ((← q r"(h:A->B) c"), (← q r"c':B"))] (← RING_RULE (← q r"ring_mul (k:B ring) a' i = ring_1 k /\ ring_mul k b' x = a' /\
        b' = ring_mul k a' c' ==> ring_mul k x c' = ring_1 k"))) THEN ASM_SIMP_TAC [RING_INV, FIELD_MUL_RINV] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [], DISJ1_TAC THEN EXISTS_TAC (← q r"c:A") THEN ASM_REWRITE_TAC [] THEN MP_TAC (← INST [((← q r"(h:A->B) a"), (← q r"a':B")), ((← q r"(h:A->B) b"), (← q r"b':B")), ((← q r"ring_inv k ((h:A->B) b)"), (← q r"j:B")), ((← q r"(h:A->B) c"), (← q r"c':B"))] (← RING_RULE (← q r"ring_mul (k:B ring) b' j = ring_1 k /\ ring_mul k b' x = a' /\
        a' = ring_mul k b' c' ==> x = c'"))) THEN ASM_SIMP_TAC [RING_INV, FIELD_MUL_RINV] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC []])

  let DVR_FRACTIONS_IMAGE ← prove
    r"!r k (h:A->B).
        DVR r /\ field_of_fractions (r,k) h
        ==> valuation_subring k (IMAGE h (ring_carrier r)) /\
            ~(IMAGE h (ring_carrier r) = ring_carrier k) /\
            DVR(subring_generated k (IMAGE h (ring_carrier r)))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [field_of_fractions])) THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [DVR])) THEN SUBGOAL_THEN (← q r"(r:A ring) isomorphic_ring
    subring_generated k (IMAGE (h:A->B) (ring_carrier r))") ASSUME_TAC THENL [REWRITE_TAC [isomorphic_ring] THEN EXISTS_TAC (← q r"h:A->B") THEN MP_TAC (← ISPECL [(← q r"h:A->B"), (← q r"r:A ring"), (← q r"k:B ring")] RING_ISOMORPHISM_ONTO_IMAGE) THEN ASM_REWRITE_TAC [ring_image], ALL_TAC] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC VALUATION_RING_FRACTIONS_IMAGE THEN ASM_SIMP_TAC [DVR_IMP_VALUATION_RING], DISCH_THEN (fun th => tactic_of do pure (UNDISCH_TAC (← q r"(r:A ring) isomorphic_ring
      subring_generated k (IMAGE (h:A->B) (ring_carrier r))") THEN REWRITE_TAC [th, SUBRING_GENERATED_RING_CARRIER])) THEN DISCH_THEN (MP_TAC o (MATCH_MP ISOMORPHIC_RING_FIELDNESS)) THEN ASM_REWRITE_TAC [], FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM (← MATCH_MP ISOMORPHIC_RING_DVR th))])) THEN ASM_REWRITE_TAC []])

  let DVR_LOCALIZATION_UNIFORMIZER_FIELD ← prove
    r"!(r:A ring) q.
        DVR r /\ q IN ring_carrier r /\
        maximal_ideal r (ideal_generated r {q})
        ==> field (ring_localization r {ring_pow r q k | k IN (:num)})"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"PID(r:A ring) /\ ~field r") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [DVR], ALL_TAC] THEN SUBGOAL_THEN (← q r"integral_domain(r:A ring)") ASSUME_TAC THENL [ASM_SIMP_TAC [PID_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(q:A = ring_0 r)") ASSUME_TAC THENL [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC (← q r"maximal_ideal (r:A ring) (ideal_generated r {ring_0 r})") THEN ASM_REWRITE_TAC [IDEAL_GENERATED_0, MAXIMAL_IDEAL_0], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"{ring_pow r (q:A) k | k IN (:num)}"), (← q r"{a:A | ring_regular r a}")] RING_ISOMORPHISM_LOCALIZATION_SATURATION) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_MULTSYS_POWERS, RING_MULTSYS_REGULAR] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_GSPEC, IN_UNIV, IN_ELIM_THM] THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_REGULAR, RING_POW, INTEGRAL_DOMAIN_POW_EQ_0], X_GEN_TAC (← q r"y:A") THEN ASM_SIMP_TAC [IN_ELIM_THM, INTEGRAL_DOMAIN_REGULAR] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"q:A"), (← q r"y:A")] DVR_DIVIDES_UNIFORMIZER_POW) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") (X_CHOOSE_THEN (← q r"d:A") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"ring_pow r (q:A) k") THEN REWRITE_TAC [IN_UNIV] THEN CONJ_TAC THENL [MESON_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [ring_divides, RING_POW] THEN ASM_MESON_TAC []], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"i:(A#A->bool)->(A#A->bool)") (ASSUME_TAC o CONJUNCT1)) THEN SUBGOAL_THEN (← q r"field(ring_localization r {a:A | ring_regular r a})") ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"r:A ring") FIELD_OF_FRACTIONS_FRACTION_RING) THEN ASM_REWRITE_TAC [field_of_fractions, fraction_ring] THEN SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"ring_localization r {ring_pow r (q:A) k | k IN (:num)}"), (← q r"ring_localization r {a:A | ring_regular r a}")] ISOMORPHIC_RING_FIELDNESS) THEN ANTS_TAC THENL [REWRITE_TAC [isomorphic_ring] THEN ASM_MESON_TAC [], ASM_SIMP_TAC []])

  let VALUATION_SUBRING_CONTAINS_MONIC_ROOT ← prove
    r"!(L:A ring) v p z.
       valuation_subring L v /\
       p IN ring_carrier(poly_ring (subring_generated L v) (:1)) /\
       monic L p /\ z IN ring_carrier L /\ poly_eval L p z = ring_0 L
       ==> z IN v"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC VALUATION_SUBRING_INTEGRAL_ELEMENT THEN EXISTS_TAC (← q r"L:A ring") THEN ASM_REWRITE_TAC [integral_element] THEN EXISTS_TAC (← q r"p:(1->num)->A") THEN ASM_REWRITE_TAC [MONIC_SUBRING_GENERATED, POLY_EXTEND_FROM_SUBRING_GENERATED] THEN UNDISCH_TAC (← q r"poly_eval L p (z:A) = ring_0 L") THEN REWRITE_TAC [poly_eval, poly_evaluate])

  let VALUATION_SUBRING_POW_IN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(k:A ring) v x n.
          valuation_subring k v /\ x IN ring_carrier k /\ ~(n = 0) /\
          ring_pow k x n IN v
          ==> x IN v"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN GEN_REWRITE_TAC id [(← TAUT (← q r"p <=> ~ ~p"))] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(x:A = ring_0 k)") ASSUME_TAC THENL [ASM_MESON_TAC [IN_SUBRING_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_inv k (x:A) IN v") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"~((x:A) IN v)") THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"ring_inv k (x:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_SIMP_TAC [RING_INV], ALL_TAC] THEN SUBGOAL_THEN (← q r"!p. ring_mul k (ring_pow k x (SUC p)) (ring_pow k (ring_inv k x) p) =
          (x:A)") (MP_TAC o (SPEC (← q r"n - 1"))) THENL [GEN_TAC THEN REWRITE_TAC [ring_pow] THEN ASM_SIMP_TAC [(← GSYM RING_MUL_ASSOC), RING_POW, (← GSYM RING_MUL_POW), FIELD_MUL_RINV, (← GEN_ALL RING_POW_ONE), RING_MUL_RID], ASM_SIMP_TAC [(← ARITH_RULE (← q r"~(n = 0) ==> SUC(n - 1) = n"))] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC IN_SUBRING_MUL THEN ASM_SIMP_TAC [IN_SUBRING_POW]])

  let VALUATION_SUBRING_ROOT_OF_UNITY ← prove
    r"!(k:B ring) v x n.
        valuation_subring k v /\ x IN ring_carrier k /\
        ring_pow k x n = ring_1 k /\ ~(n = 0)
        ==> x IN v"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (ASSUME_TAC o (CONJUNCT1 o (GEN_REWRITE_RULE id [valuation_subring]))) THEN SUBGOAL_THEN (← q r"~(x:B = ring_0 k)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"ring_pow k (x:B) n = ring_1 k") THEN ASM_SIMP_TAC [RING_POW_ZERO] THEN ASM_MESON_TAC [FIELD_NONTRIVIAL], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_mul k (x:B) (ring_pow k x (n - 1)) = ring_1 k") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ring_pow k (x:B) n = ring_1 k") THEN SUBGOAL_THEN (← q r"n = SUC(n - 1)") (fun th => GEN_REWRITE_TAC (LAND_CONV o (LAND_CONV o RAND_CONV)) [th]) THENL [ASM_ARITH_TAC, REWRITE_TAC [ring_pow]], ALL_TAC] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:B"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"x = ring_pow k (ring_inv k x:B) (n - 1)") SUBST1_TAC THENL [ASM_SIMP_TAC [RING_POW_INV] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_LINV_UNIQUE THEN ASM_SIMP_TAC [RING_POW], MATCH_MP_TAC IN_SUBRING_POW THEN ASM_REWRITE_TAC []])

  let VALUATION_SUBRING_DVR_SUPERSET ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(k:A ring) v b.
          valuation_subring k v /\ DVR(subring_generated k v) /\
          b subring_of k /\ v SUBSET b
          ==> b = v \/ b = ring_carrier k"
      (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"b:A->bool = v") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"?x:A. x IN b /\ ~(x IN v)") STRIP_ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN SUBGOAL_THEN (← q r"?m:A->bool. maximal_ideal (subring_generated k v) m") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [DVR])) THEN REWRITE_TAC [local_ring, EXISTS_UNIQUE] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [subring_of, SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->bool"), (← q r"m:A->bool"), (← q r"x:A")] VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC [DE_MORGAN_THM] THEN STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [ASM_MESON_TAC [subring_of], ALL_TAC] THEN REWRITE_TAC [SUBSET] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"(y:A) IN v") THENL [ASM SET_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"v:A->bool"), (← q r"m:A->bool"), (← q r"y:A")] VALUATION_SUBRING_INV_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC [DE_MORGAN_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"ring_carrier(subring_generated k v) = (v:A->bool)") ASSUME_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_ideal (subring_generated k v) (m:A->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [MAXIMAL_IMP_RING_IDEAL], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_inv k (y:A) IN v") ASSUME_TAC THENL [ASM_MESON_TAC [RING_IDEAL_IMP_SUBSET, SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"subring_generated k (v:A->bool)"), (← q r"m:A->bool"), (← q r"ideal_generated (subring_generated k v) {ring_inv k (y:A)}")] DVR_IDEAL_MAXIMAL_POW) THEN ASM_REWRITE_TAC [RING_IDEAL_IDEAL_GENERATED, IDEAL_GENERATED_EQ_0] THEN ANTS_TAC THENL [REWRITE_TAC [SUBRING_GENERATED] THEN ASM_SIMP_TAC [FIELD_INV_EQ_0], DISCH_THEN (X_CHOOSE_TAC (← q r"n:num"))] THEN MP_TAC (← ISPECL [(← q r"subring_generated k (v:A->bool)"), (← q r"m:A->bool"), (← q r"ring_inv k (x:A)"), (← q r"n:num")] RING_POW_IN_IDEAL_POW) THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN ASM_SIMP_TAC [IN_IDEAL_GENERATED_SING_EQ, ring_divides] THEN REWRITE_TAC [SUBRING_GENERATED, RING_POW_SUBRING_GENERATED] THEN DISCH_THEN (fun z2 => tactic_of do pure (MP_TAC (← (do let z3 ← (pure (CONJUNCTS z2)); liftExcept (last z3))))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"d:A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(d:A) IN ring_carrier k") ASSUME_TAC THENL [ASM_MESON_TAC [subring_of, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_mul k (ring_pow k (x:A) n) (ring_pow k (ring_inv k x) n) = ring_1 k") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"x:A"), (← q r"ring_inv k x:A"), (← q r"n:num")] RING_MUL_POW) THEN ASM_SIMP_TAC [RING_INV, FIELD_MUL_RINV, RING_POW_ONE] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"y = ring_mul k (ring_pow k x n) (d:A)") SUBST1_TAC THENL [ALL_TAC, ASM_MESON_TAC [IN_SUBRING_MUL, IN_SUBRING_POW, SUBSET]] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"ring_pow k x n:A"), (← q r"ring_pow k (ring_inv k x) n:A"), (← q r"ring_inv k y:A"), (← q r"d:A"), (← q r"y:A")] (← GENL [(← q r"r:A ring"), (← q r"X:A"), (← q r"W:A"), (← q r"z:A"), (← q r"d:A"), (← q r"y:A")] (← SPEC_ALL (← REWRITE_RULE [IMP_IMP] (← RING_RULE (← q r"ring_mul (r:A ring) X W = ring_1 r /\ W = ring_mul r z d /\
       ring_mul r y z = ring_1 r ==> y = ring_mul r X d")))))) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [RING_POW, RING_INV, FIELD_MUL_RINV])

  let normalized_discrete_valuation ← new_definition
    r"normalized_discrete_valuation (k:A ring) (w:A->int) <=>
        (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
               y IN ring_carrier k /\ ~(y = ring_0 k)
               ==> w(ring_mul k x y) = w x + w y) /\
        (!x y. x IN ring_carrier k /\ y IN ring_carrier k /\
               ~(x = ring_0 k) /\ ~(y = ring_0 k) /\
               ~(ring_add k x y = ring_0 k)
               ==> min (w x) (w y) <= w(ring_add k x y)) /\
        (?x. x IN ring_carrier k /\ ~(x = ring_0 k) /\ w x = &1)"

  let NORMALIZED_DISCRETE_VALUATION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k (w:A->int).
          field k /\ normalized_discrete_valuation k w
          ==> w(ring_1 k) = &0 /\
              (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                   ==> w(ring_inv k x) = --(w x)) /\
              (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
                   ==> w(ring_neg k x) = w x) /\
              (!x n. x IN ring_carrier k /\ ~(x = ring_0 k)
                     ==> w(ring_pow k x n) = &n * w x) /\
              (!x y. x IN ring_carrier k /\ ~(x = ring_0 k) /\
                     y IN ring_carrier k /\ ~(y = ring_0 k)
                     ==> w(ring_div k x y) = w x - w y)"
      (REPEAT GEN_TAC THEN REWRITE_TAC [normalized_discrete_valuation] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "mul") (fun (_ : thm) => ALL_TAC))) THEN SUBGOAL_THEN (← q r"~(ring_1 k = ring_0 (k:A ring)) /\ ring_1 k IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [FIELD_NONTRIVIAL, RING_1], ALL_TAC] THEN SUBGOAL_THEN (← q r"(w:A->int)(ring_1 k) = &0") ASSUME_TAC THENL [USE_THEN "mul" (MP_TAC o (SPECL [(← q r"ring_1 k:A"), (← q r"ring_1 k:A")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SIMP_TAC [RING_MUL_LID, (← ASSUME (← q r"ring_1 k IN ring_carrier (k:A ring)"))] THEN INT_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> (w:A->int)(ring_inv k x) = --(w x)") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN USE_THEN "mul" (MP_TAC o (SPECL [(← q r"x:A"), (← q r"ring_inv k x:A")])) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_INV, FIELD_INV_EQ_0], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"x:A")] FIELD_MUL_RINV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"(w:A->int)(ring_neg k (ring_1 k)) = &0") ASSUME_TAC THENL [USE_THEN "mul" (MP_TAC o (SPECL [(← q r"ring_neg k (ring_1 k):A"), (← q r"ring_neg k (ring_1 k):A")])) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_NEG, RING_NEG_EQ_0], ALL_TAC] THEN REWRITE_TAC [(← RING_RULE (← q r"ring_mul (r:A ring) (ring_neg r (ring_1 r)) (ring_neg r (ring_1 r)) =
        ring_1 r"))] THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC, ALL_TAC] THEN REPEAT STRIP_TAC THEN USE_THEN "mul" (MP_TAC o (SPECL [(← q r"ring_neg k (ring_1 k):A"), (← q r"x:A")])) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_NEG, RING_NEG_EQ_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_mul k (ring_neg k (ring_1 k)) x = ring_neg k (x:A)") SUBST1_TAC THENL [ASM_SIMP_TAC [(← RING_RULE (← q r"ring_mul (r:A ring) (ring_neg r (ring_1 r)) x = ring_neg r x"))], ASM_REWRITE_TAC [] THEN INT_ARITH_TAC], GEN_TAC THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [ring_pow, INT_MUL_LZERO] THEN USE_THEN "mul" (MP_TAC o (SPECL [(← q r"x:A"), (← q r"ring_pow k x n:A")])) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_POW, FIELD_POW_EQ_0], ALL_TAC] THEN ASM_REWRITE_TAC [(← GSYM INT_OF_NUM_SUC)] THEN INT_ARITH_TAC, REPEAT STRIP_TAC THEN REWRITE_TAC [ring_div] THEN SUBGOAL_THEN (← q r"(w:A->int)(ring_inv k y) = --(w y)") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN USE_THEN "mul" (MP_TAC o (SPECL [(← q r"x:A"), (← q r"ring_inv k y:A")])) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_INV, FIELD_INV_EQ_0], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC])

  let VALUATION_SUBRING_FIELD_OF_FRACTIONS ← prove
    r"!(l:B ring) w.
        valuation_subring l w
        ==> field_of_fractions (subring_generated l w,l) I"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN ASM_SIMP_TAC [field_of_fractions, CARRIER_SUBRING_GENERATED_SUBRING] THEN CONJ_TAC THENL [REWRITE_TAC [I_DEF, RING_MONOMORPHISM_INCLUSION], ALL_TAC] THEN X_GEN_TAC (← q r"x:B") THEN DISCH_TAC THEN REWRITE_TAC [I_THM, (← CONJUNCT2 SUBRING_GENERATED)] THEN ASM_CASES_TAC (← q r"(x:B) IN w") THENL [MAP_EVERY EXISTS_TAC [(← q r"x:B"), (← q r"ring_1 l:B")] THEN ASM_SIMP_TAC [IN_SUBRING_1, RING_MUL_LID, FIELD_NONTRIVIAL], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(x:B = ring_0 l)") ASSUME_TAC THENL [ASM_MESON_TAC [IN_SUBRING_0], ALL_TAC] THEN MAP_EVERY EXISTS_TAC [(← q r"ring_1 l:B"), (← q r"ring_inv l x:B")] THEN ASM_SIMP_TAC [IN_SUBRING_1, FIELD_MUL_LINV, FIELD_INV_EQ_0] THEN ASM_MESON_TAC [])

  let NORMALIZED_DISCRETE_VALUATION_VALUATION_SUBRING ← prove
    r"!k (w:A->int).
        field k /\ normalized_discrete_valuation k w
        ==> valuation_subring k
              {x | x IN ring_carrier k /\ (x = ring_0 k \/ &0 <= w x)}"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A->int")] NORMALIZED_DISCRETE_VALUATION) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [normalized_discrete_valuation])) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (fun (_ : thm) => ALL_TAC))) THEN REWRITE_TAC [valuation_subring, subring_of, SUBSET, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MESON_TAC [], REWRITE_TAC [RING_0], REWRITE_TAC [RING_1], REWRITE_TAC [INT_LE_REFL], X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THEN ASM_SIMP_TAC [RING_NEG, RING_NEG_0, RING_NEG_EQ_0, RING_0], MAP_EVERY X_GEN_TAC [(← q r"x:A"), (← q r"y:A")] THEN DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN ASM_SIMP_TAC [RING_ADD] THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THEN ASM_SIMP_TAC [RING_ADD_LZERO] THEN ASM_CASES_TAC (← q r"y:A = ring_0 k") THEN ASM_SIMP_TAC [RING_ADD_RZERO] THEN ASM_CASES_TAC (← q r"ring_add k x y = ring_0 (k:A ring)") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o ((SPECL [(← q r"x:A"), (← q r"y:A")]) o (checkM (fun th => (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); canM (fun z3 => (do let z4 ← (pure z3); find_termM (fun z5 => (do let z7 ← (pure z5); let z6 ← (q r"min:int->int->int"); pure (z6 == z7))) z4)) z1))))) THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC, MAP_EVERY X_GEN_TAC [(← q r"x:A"), (← q r"y:A")] THEN DISCH_THEN (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN ASM_SIMP_TAC [RING_MUL] THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THEN ASM_SIMP_TAC [RING_MUL_LZERO] THEN ASM_CASES_TAC (← q r"y:A = ring_0 k") THEN ASM_SIMP_TAC [RING_MUL_RZERO] THEN ASM_SIMP_TAC [INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN] THEN INT_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_SIMP_TAC [RING_INV, FIELD_INV_EQ_0] THEN INT_ARITH_TAC])

  let NORMALIZED_DISCRETE_VALUATION_MAXIMAL_IDEAL ← prove
    r"!k (w:A->int) m.
        field k /\ normalized_discrete_valuation k w
        ==> (maximal_ideal
              (subring_generated k
                {x | x IN ring_carrier k /\ (x = ring_0 k \/ &0 <= w x)}) m <=>
             m = {x | x IN ring_carrier k /\ (x = ring_0 k \/ &0 < w x)})"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A->int")] NORMALIZED_DISCRETE_VALUATION) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A->int")] NORMALIZED_DISCRETE_VALUATION_VALUATION_SUBRING) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP VALUATION_SUBRING_MAXIMAL_IDEAL th)])) THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN ring_carrier k") THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"x:A = ring_0 k") THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [RING_INV, FIELD_INV_EQ_0] THEN INT_ARITH_TAC)

  let NORMALIZED_DISCRETE_VALUATION_DVR ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k (w:A->int).
          field k /\ normalized_discrete_valuation k w
          ==> DVR(subring_generated k
                   {x | x IN ring_carrier k /\ (x = ring_0 k \/ &0 <= w x)})"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A->int")] NORMALIZED_DISCRETE_VALUATION) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A->int")] NORMALIZED_DISCRETE_VALUATION_VALUATION_SUBRING) THEN ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"V = {x:A | x IN ring_carrier k /\ (x = ring_0 k \/ &0 <= (w:A->int) x)}") THEN DISCH_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN SUBGOAL_THEN (← q r"(!x:A. x IN V
             ==> x IN ring_carrier k /\ (x = ring_0 k \/ &0 <= (w:A->int) x)) /\
      (!x:A. x IN ring_carrier k /\ (x = ring_0 k \/ &0 <= w x) ==> x IN V)") STRIP_ASSUME_TAC THENL [EXPAND_TAC "V" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ring_carrier(subring_generated k V) = (V:A->bool)") ASSUME_TAC THENL [ASM_SIMP_TAC [CARRIER_SUBRING_GENERATED_SUBRING], ALL_TAC] THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [normalized_discrete_valuation])) THEN DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "mul") (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"t:A") STRIP_ASSUME_TAC))) THEN REWRITE_TAC [DVR] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [PID] THEN CONJ_TAC THENL [ASM_SMT_TAC [VALUATION_RING_IMP_INTEGRAL_DOMAIN, VALUATION_SUBRING_IMP_VALUATION_RING], ALL_TAC] THEN X_GEN_TAC (← q r"j:A->bool") THEN DISCH_TAC THEN REWRITE_TAC [principal_ideal] THEN SUBGOAL_THEN (← q r"!x:A. x IN j ==> x IN V") ASSUME_TAC THENL [ASM_SMT_TAC [RING_IDEAL_IMP_SUBSET, SUBSET], ALL_TAC] THEN ASM_CASES_TAC (← q r"j = {ring_0 (k:A ring)}") THENL [EXISTS_TAC (← q r"ring_0 k:A") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_SMT_TAC [IN_SUBRING_0], ALL_TAC] THEN MP_TAC (← ISPEC (← q r"subring_generated k (V:A->bool)") IDEAL_GENERATED_0) THEN REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)], ALL_TAC] THEN MP_TAC (← BETA_RULE (← INST [((← q r"\n:int. ?x:A. x IN j /\ ~(x = ring_0 k) /\ w x = n"), (← q r"P:int->bool"))] INT_WOP)) THEN MATCH_MP_TAC (← TAUT (← q r"p /\ (q ==> r) ==> (p <=> q) ==> r")) THEN CONJ_TAC THENL [FIRST_ASSUM (MP_TAC o (MATCH_MP IN_RING_IDEAL_0)) THEN REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?x:A. x IN j /\ ~(x = ring_0 k)") STRIP_ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"(w:A->int) x") THEN ASM_SMT_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:int") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"a:A") STRIP_ASSUME_TAC) (LABEL_TAC "min")))) THEN SUBGOAL_THEN (← q r"(a:A) IN V /\ a IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"a:A") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [MATCH_MP_TAC IDEAL_GENERATED_MINIMAL THEN ASM SET_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [IDEAL_GENERATED_SING] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, ring_divides] THEN ASM_REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED)] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(y:A) IN V /\ y IN ring_carrier k") STRIP_ASSUME_TAC THENL [ASM_SMT_TAC [], ASM_REWRITE_TAC []] THEN ASM_CASES_TAC (← q r"y:A = ring_0 k") THENL [EXISTS_TAC (← q r"ring_0 k:A") THEN ASM_SIMP_TAC [RING_MUL_RZERO] THEN ASM_SMT_TAC [IN_SUBRING_0], ALL_TAC] THEN EXISTS_TAC (← q r"ring_mul k y (ring_inv k a):A") THEN SUBGOAL_THEN (← q r"ring_mul k a (ring_inv k a) = ring_1 (k:A ring)") ASSUME_TAC THENL [ASM_SIMP_TAC [FIELD_MUL_RINV], ALL_TAC] THEN SUBGOAL_THEN (← q r"(w:A->int)(ring_mul k y (ring_inv k a)) = w y - w a") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM ring_div)] THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= (w:A->int) y - w a") ASSUME_TAC THENL [REMOVE_THEN "min" (MP_TAC o (SPEC (← q r"(w:A->int) y"))) THEN ANTS_TAC THENL [ASM_SMT_TAC [], ASM_INT_ARITH_TAC], ALL_TAC] THEN CONJ_TAC THENL [ASM_SMT_TAC [RING_MUL, RING_INV], MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] (← RING_RULE (← q r"ring_mul (r:A ring) a i = ring_1 r
        ==> y = ring_mul r a (ring_mul r y i)"))) THEN ASM_SIMP_TAC [RING_INV]], MATCH_MP_TAC VALUATION_SUBRING_IMP_LOCAL THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(t:A) IN V") ASSUME_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (checkM (fun th => (do if ← (do if ← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); pure (is_forall z1)) then (do let z3 ← (do pure (Prod.snd (← (do let z4 ← (do let z5 ← (pure th); pure (concl z5)); pure (strip_forall z4))))); pure (is_imp z3)) else pure false) then (do let z6 ← (do let z7 ← (do pure (Prod.snd (← (do let z8 ← (do let z9 ← (pure th); pure (concl z9)); pure (strip_forall z8))))); liftExcept (rand z7)); canM (fun z10 => (do let z13 ← (pure z10); let z12 ← (q r"(x:A) IN V"); let z11 ← (pure []); term_match z11 z12 z13)) z6) else pure false)))) THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"subring_generated k (V:A->bool)"), (← q r"t:A")] FIELD_UNIT) THEN ASM_REWRITE_TAC [(← CONJUNCT2 SUBRING_GENERATED), ring_unit] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"y:A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"~(y:A = ring_0 k) /\ y IN ring_carrier k") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [DISCH_TAC, ASM_SMT_TAC []] THEN UNDISCH_TAC (← q r"ring_mul k t y = ring_1 (k:A ring)") THEN ASM_SIMP_TAC [RING_MUL_RZERO, FIELD_NONTRIVIAL] THEN ASM_MESON_TAC [], ALL_TAC] THEN USE_THEN "mul" (MP_TAC o (SPECL [(← q r"t:A"), (← q r"y:A")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&0 <= (w:A->int) y") MP_TAC THENL [ASM_SMT_TAC [], INT_ARITH_TAC]])

  let DEDEKIND_VALUATION_DISCRETE ← prove
    r"!r k (h:A->B) P.
        dedekind_domain r /\ field_of_fractions (r,k) h /\
        prime_ideal r P /\ ~(P = {ring_0 r})
        ==> normalized_discrete_valuation k (dedekind_valuation (r,k) h P)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [normalized_discrete_valuation] THEN REPEAT CONJ_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_MUL THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN MATCH_MP_TAC DEDEKIND_VALUATION_ADD THEN ASM_REWRITE_TAC [], FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [field_of_fractions])) THEN MP_TAC (← ISPECL [(← q r"r:A ring"), (← q r"k:B ring"), (← q r"h:A->B"), (← q r"{P:A->bool}"), (← q r"\Q:A->bool. &1:int")] DEDEKIND_VALUATION_WEAK_APPROXIMATION) THEN ASM_REWRITE_TAC [FINITE_SING, IN_SING, FORALL_UNWIND_THM2]])

  let NORMALIZED_DISCRETE_VALUATION_UNIQUE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!k (w1:A->int) w2.
          field k /\
          normalized_discrete_valuation k w1 /\
          normalized_discrete_valuation k w2 /\
          (!x. x IN ring_carrier k /\ ~(x = ring_0 k)
               ==> (&0 <= w1 x <=> &0 <= w2 x))
          ==> !x. x IN ring_carrier k /\ ~(x = ring_0 k) ==> w2 x = w1 x"
      (REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "same")))) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w1:A->int")] NORMALIZED_DISCRETE_VALUATION) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w2:A->int")] NORMALIZED_DISCRETE_VALUATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN UNDISCH_TAC (← q r"normalized_discrete_valuation k (w1:A->int)") THEN REWRITE_TAC [normalized_discrete_valuation] THEN DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "mul1") ((X_CHOOSE_THEN (← q r"t1:A") STRIP_ASSUME_TAC) o CONJUNCT2)) THEN UNDISCH_TAC (← q r"normalized_discrete_valuation k (w2:A->int)") THEN REWRITE_TAC [normalized_discrete_valuation] THEN DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "mul2") ((X_CHOOSE_THEN (← q r"t2:A") STRIP_ASSUME_TAC) o CONJUNCT2)) THEN SUBGOAL_THEN (← q r"!u:A. u IN ring_carrier k /\ ~(u = ring_0 k) /\ (w1:A->int) u = &0
            ==> (w2:A->int) u = &0") (LABEL_TAC "zero") THENL [REPEAT STRIP_TAC THEN USE_THEN "same" (MP_TAC o (SPEC (← q r"u:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN USE_THEN "same" (MP_TAC o (SPEC (← q r"ring_inv k u:A"))) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RING_INV, FIELD_INV_EQ_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"(w1:A->int)(ring_inv k u) = --(w1 u) /\
        (w2:A->int)(ring_inv k u) = --(w2 u)") (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_SIMP_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN ring_carrier k /\ ~(x = ring_0 k)
            ==> (w2:A->int) x = w2 t1 * (w1:A->int) x") (LABEL_TAC "prop") THENL [REPEAT STRIP_TAC THEN DISJ_CASES_THEN (X_CHOOSE_THEN (← q r"p:num") ASSUME_TAC) (← SPEC (← q r"(w1:A->int) x") INT_IMAGE) THENL [SUBGOAL_THEN (← q r"ring_pow k t1 p IN ring_carrier k /\
          ~(ring_pow k (t1:A) p = ring_0 k) /\
          ring_div k x (ring_pow k t1 p) IN ring_carrier k /\
          ~(ring_div k x (ring_pow k t1 p) = ring_0 k)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [RING_POW, FIELD_POW_EQ_0, RING_DIV, ring_div, RING_INV, INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN, FIELD_INV_EQ_0], ALL_TAC] THEN REMOVE_THEN "zero" (MP_TAC o (SPEC (← q r"ring_div k x (ring_pow k t1 p):A"))) THEN ASM_SIMP_TAC [] THEN INT_ARITH_TAC, SUBGOAL_THEN (← q r"ring_pow k t1 p IN ring_carrier k /\
          ~(ring_pow k (t1:A) p = ring_0 k) /\
          ring_mul k x (ring_pow k t1 p) IN ring_carrier k /\
          ~(ring_mul k x (ring_pow k t1 p) = ring_0 k)") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [RING_POW, FIELD_POW_EQ_0, RING_MUL, INTEGRAL_DOMAIN_MUL_EQ_0, FIELD_IMP_INTEGRAL_DOMAIN], ALL_TAC] THEN REMOVE_THEN "zero" (MP_TAC o (SPEC (← q r"ring_mul k x (ring_pow k t1 p):A"))) THEN ASM_SIMP_TAC [] THEN INT_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(w2:A->int) t1 = &1") ASSUME_TAC THENL [USE_THEN "prop" (MP_TAC o (SPEC (← q r"t2:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (MATCH_MP (← INT_ARITH (← q r"&1:int = a * b ==> a * b = &1")))) THEN REWRITE_TAC [INT_MUL_EQ_1] THEN USE_THEN "same" (MP_TAC o (SPEC (← q r"t1:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC, ALL_TAC] THEN REPEAT STRIP_TAC THEN USE_THEN "prop" (MP_TAC o (SPEC (← q r"x:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [INT_MUL_LID])

  let DVR_VALUATION_SUBRING_DISCRETE ← prove
    r"!k (b:A->bool) m.
        valuation_subring k b /\ DVR(subring_generated k b) /\
        maximal_ideal (subring_generated k b) m
        ==> normalized_discrete_valuation k
             (dedekind_valuation (subring_generated k b,k) I m) /\
            b = {x | x IN ring_carrier k /\
                     (x = ring_0 k \/
                      &0 <= dedekind_valuation (subring_generated k b,k) I m
                              x)}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [valuation_subring])) THEN FIRST_ASSUM (ASSUME_TAC o (MATCH_MP VALUATION_SUBRING_FIELD_OF_FRACTIONS)) THEN CONJ_TAC THENL [MATCH_MP_TAC DEDEKIND_VALUATION_DISCRETE THEN ASM_SIMP_TAC [DVR_IMP_DEDEKIND, MAXIMAL_IMP_PRIME_IDEAL] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"maximal_ideal (subring_generated k b) (m:A->bool)") THEN ASM_REWRITE_TAC [MAXIMAL_IDEAL_0] THEN ASM_MESON_TAC [DVR], MP_TAC (← ISPECL [(← q r"subring_generated k (b:A->bool)"), (← q r"k:A ring"), (← q r"I:A->A"), (← q r"m:A->bool")] DVR_DEDEKIND_VALUATION) THEN ASM_SIMP_TAC [IMAGE_I, CARRIER_SUBRING_GENERATED_SUBRING] THEN DISCH_THEN (ACCEPT_TAC o CONJUNCT1)])

  let NORMALIZED_DISCRETE_VALUATION_DEDEKIND_VALUATION ← prove
    r"!k (w:A->int).
        field k /\ normalized_discrete_valuation k w
        ==> !x. x IN ring_carrier k /\ ~(x = ring_0 k)
                ==> dedekind_valuation
                     (subring_generated k
                       {x | x IN ring_carrier k /\
                            (x = ring_0 k \/ &0 <= w x)},k) I
                     {x | x IN ring_carrier k /\ (x = ring_0 k \/ &0 < w x)}
                     x = w x"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A->int")] NORMALIZED_DISCRETE_VALUATION_VALUATION_SUBRING) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A->int")] NORMALIZED_DISCRETE_VALUATION_DVR) THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"w:A->int")] NORMALIZED_DISCRETE_VALUATION_MAXIMAL_IDEAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"{x | x IN ring_carrier k /\ (x = ring_0 k \/ &0 < (w:A->int) x)}"))) THEN REWRITE_TAC [] THEN ABBREV_TAC (← q r"V = {x:A | x IN ring_carrier k /\ (x = ring_0 k \/ &0 <= (w:A->int) x)}") THEN ABBREV_TAC (← q r"M = {x:A | x IN ring_carrier k /\ (x = ring_0 k \/ &0 < (w:A->int) x)}") THEN REPEAT DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"k:A ring"), (← q r"V:A->bool"), (← q r"M:A->bool")] DVR_VALUATION_SUBRING_DISCRETE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "vm")) THEN MATCH_MP_TAC NORMALIZED_DISCRETE_VALUATION_UNIQUE THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN REMOVE_THEN "vm" (MP_TAC o (AP_TERM (← q r"\s:A->bool. (x:A) IN s"))) THEN REWRITE_TAC [] THEN EXPAND_TAC "V" THEN ASM_REWRITE_TAC [IN_ELIM_THM])

  -- @@RETURN BEGIN
  return { VALUATION_SUBRING_EXTEND_HOMOMORPHISM,
           INTEGRAL_CLOSURE_EQ_INTERS_VALUATION_SUBRINGS, VALUATION_RING_IMP_BEZOUT_RING,
           DVR_IMP_VALUATION_RING, DVR_EQ_NOETHERIAN_VALUATION_RING,
           DVR_EQ_INTEGRALLY_CLOSED, DVR_DIVIDES_UNIFORMIZER_POW,
           VALUATION_SUBRING_DEDEKIND_VALUATION,
           ALGEBRAICALLY_CLOSED_VALUATION_SUBRING_RETRACTION,
           VALUATION_SUBRING_RESIDUE_IMAGE_SUBFIELD,
           INTEGRAL_ELEMENT_IN_ALL_VALUATION_SUBRINGS,
           VALUATION_SUBRING_ISOMORPHIC_IMAGE, VALUATION_RING_FRACTIONS_IMAGE,
           DVR_FRACTIONS_IMAGE, DVR_LOCALIZATION_UNIFORMIZER_FIELD,
           VALUATION_SUBRING_CONTAINS_MONIC_ROOT, VALUATION_SUBRING_POW_IN,
           VALUATION_SUBRING_ROOT_OF_UNITY, VALUATION_SUBRING_DVR_SUPERSET,
           normalized_discrete_valuation, NORMALIZED_DISCRETE_VALUATION,
           VALUATION_SUBRING_FIELD_OF_FRACTIONS,
           NORMALIZED_DISCRETE_VALUATION_VALUATION_SUBRING,
           NORMALIZED_DISCRETE_VALUATION_MAXIMAL_IDEAL,
           NORMALIZED_DISCRETE_VALUATION_DVR, DEDEKIND_VALUATION_DISCRETE,
           NORMALIZED_DISCRETE_VALUATION_UNIQUE, DVR_VALUATION_SUBRING_DISCRETE,
           NORMALIZED_DISCRETE_VALUATION_DEDEKIND_VALUATION }
  -- @@RETURN END

end HolANT.ValuationRing

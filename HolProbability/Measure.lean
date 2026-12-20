/- ========================================================================= -/
/- Probability measure spaces: sigma-algebras and probability measures.    -/
/- ========================================================================= -/
/- File: HolProbability/Measure.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Probability/measure.ml` (18bf208), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/prob/ml2lean.py (disclosed; the user agreed to a converter for Probability/,
  2026-12-20) and checked against the .ml (quotations and tokens) and by
  tools/probmeasurediff; the rest is by hand.  Its `needs` closure is
  100/inclusion_exclusion.ml, Library/wo.ml, Library/card.ml, Library/binomial.ml, Library/frag.ml, Library/prime.ml, Library/grouptheory.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Library/iter.ml, Multivariate/metric.ml, Multivariate/homology.ml, Library/matroids.ml, Multivariate/vectors.ml, Library/permutations.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionProbability.Measure fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left; where a proof applies rules that print or use
  counters (MESON, ARITH_RULE, ...) they are bound first, in OCaml's order.
-/

import HolProbability.Prelude
import HolLibrary.InclusionExclusion
import HolLibrary.Wo
import HolLibrary.Card
import HolLibrary.Binomial
import HolLibrary.Frag
import HolLibrary.Prime
import HolLibrary.GroupTheory
import HolLibrary.Products
import HolLibrary.Floor
import HolMultiLib.Misc
import HolLibrary.Iter
import HolMultiLib.Metric
import HolMultiLib.Homology
import HolLibrary.Matroids
import HolMultiLib.Vectors
import HolLibrary.Permutations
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

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolProbability.Prelude

namespace HolProbability.Measure

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ARITH_EQ BOREL_IN_SUBSET_TOPSPACE BOREL_IN_TOPSPACE BOREL_IN_UNIONS
   COUNTABLE_EMPTY COUNTABLE_IMAGE COUNTABLE_INSERT DE_MORGAN_THM DIFF_EMPTY
   DISJOINT DISJOINT_EMPTY DISJOINT_SYM ELEMENT_LE_SUP EQ_SYM_EQ
   EVENTUALLY_SEQUENTIALLY EXISTS_IN_IMAGE EXISTS_UNPAIR_THM EXTENSION
   FINITE_IMAGE FINITE_IMP_COUNTABLE FINITE_INDUCT_STRONG FINITE_NUMSEG
   FINITE_NUMSEG_LT FINITE_SING FINITE_SUBSET FORALL_IN_GSPEC FORALL_IN_IMAGE
   FORALL_IN_INSERT FROM_0 IMAGE_CLAUSES IMP_CONJ
   INCLUSION_EXCLUSION_REAL_RESTRICTED INTER_COMM INTER_EMPTY INTER_SUBSET
   INTER_UNIV IN_DIFF IN_ELIM_THM IN_FROM IN_IMAGE IN_INSERT IN_INTER IN_INTERS
   IN_NUMSEG IN_SING IN_UNION IN_UNIONS IN_UNIV LE LEFT_IMP_EXISTS_THM LE_0
   LE_REFL LT_CASES MEMBER_NOT_EMPTY MINIMAL NOT_EXISTS_THM NOT_FORALL_THM
   NOT_IMP NOT_INSERT_EMPTY NOT_IN_EMPTY NOT_LT NUMSEG_CLAUSES NUMSEG_SING
   NUM_COUNTABLE REALLIM_EVENTUALLY REALLIM_NEG REALLIM_SEQUENTIALLY
   REAL_ARCH_INV REAL_ARCH_SIMPLE REAL_DIV_RMUL REAL_LE_ADD REAL_LE_ANTISYM
   REAL_LE_DIV REAL_LE_INV2 REAL_LE_LADD_IMP REAL_LE_LDIV_EQ REAL_LE_NEG2
   REAL_LE_REFL REAL_LE_TRANS REAL_LTE_TRANS REAL_LT_IMP_LE REAL_LT_INV
   REAL_MUL_LID REAL_NEG_0 REAL_NOT_LE REAL_NOT_LT REAL_OF_NUM_ADD
   REAL_OF_NUM_LE REAL_OF_NUM_LT REAL_OF_NUM_SUB REAL_SERIES_0 REAL_SERIES_LE
   REAL_SERIES_SUM REAL_SERIES_TERMS_TOZERO REAL_SERIES_UNIQUE REAL_SUB_RNEG
   RIGHT_IMP_FORALL_THM SELECT_AX SIMPLE_IMAGE SKOLEM_THM SUBSET SUBSET_ANTISYM
   SUBSET_REFL SUBSET_TRANS SUBSET_UNION SUBSET_UNIONS SUBSET_UNIV SUM_CLAUSES
   SUM_CLAUSES_LEFT SUM_EQ_0_NUMSEG SUM_NEG SUM_SING SUP_APPROACH UNIONS_0
   UNIONS_1 UNIONS_2 UNIONS_GSPEC UNIONS_INSERT UNIONS_SUBSET UNION_EMPTY
   borel_in_RULES num_RECURSION real_sums : thm)
  deriving Inhabited

/-- What measure.ml uses from Session besides theorems. -/
structure MeasureDeps where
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
  LET_TAC : tactic
  GROUP_RULE : term → ExceptT String IO thm  -- grouptheory.ml's GROUP_RULE
  basic_ss : List thm → IO (Except String HolCore.Simp.simpset)
  NUM_SUB_CONV : ioconv
  REAL_RAT_REDUCE_CONV : ioconv
  NUM_EQ_CONV : ioconv
  NUM_DIV_CONV : ioconv
  EXP_MOD_CONV : ioconv
  EXPAND_CASES_CONV : ioconv
  DIVIDES_CONV : ioconv  -- prime.ml's DIVIDES_CONV
  COPRIME_CONV : ioconv
  SELECT_CONV : ioconv
  new_type_definition : String → String × String → thm → ExceptT String IO thm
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
/- measure.ml phrases from line 16 to 813                                 -/
/- ---------------------------------------------------------------------- -/

structure Measure01 where
  -- @@FIELDS
  sigma_algebra : thm
  SIGMA_ALGEBRA_SUBSET : thm
  SIGMA_ALGEBRA_CARRIER : thm
  SIGMA_ALGEBRA_EMPTY : thm
  SIGMA_ALGEBRA_COMPL : thm
  SIGMA_ALGEBRA_UNION_COUNTABLE : thm
  SIGMA_ALGEBRA_UNION : thm
  SIGMA_ALGEBRA_INTER : thm
  SIGMA_ALGEBRA_DIFF : thm
  SIGMA_ALGEBRA_UNIONS_FINITE : thm
  INTERS_COMPL_UNIONS : thm
  SIGMA_ALGEBRA_INTERS_FINITE : thm
  SIGMA_ALGEBRA_INTERS_COUNTABLE : thm
  SIGMA_ALGEBRA_SYM_DIFF : thm
  BOREL_IN_SIGMA_ALGEBRA : thm
  prob_space_tybij : thm
  prob_events : thm
  prob : thm
  prob_carrier : thm
  PROB_SPACE_EXTRACT : thm
  PROB_SPACE_SIGMA_ALGEBRA : thm
  PROB_POSITIVE : thm
  PROB_SPACE : thm
  PROB_EMPTY : thm
  PROB_COUNTABLY_ADDITIVE : thm
  PROB_CARRIER_IN_EVENTS : thm
  PROB_EMPTY_IN_EVENTS : thm
  PROB_COMPL_IN_EVENTS : thm
  PROB_UNION_IN_EVENTS : thm
  PROB_INTER_IN_EVENTS : thm
  PROB_DIFF_IN_EVENTS : thm
  PROB_EVENT_SUBSET : thm
  PROB_ADDITIVE : thm
  PROB_COMPL : thm
  PROB_LE_1 : thm
  PROB_MONO : thm
  PROB_UNION : thm
  PROB_UNION_3 : thm
  PROB_SUBADDITIVE : thm
  PROB_SUBADDITIVE_3 : thm
  PROB_INCLUSION_EXCLUSION : thm
  PROB_SUBADDITIVE_FINITE : thm
  PROB_DIFF : thm
  PROB_DIFF_SUBSET : thm
  PROB_COUNTABLE_UNION_IN_EVENTS : thm
  PROB_FINITE_UNION_IN_EVENTS : thm
  PROB_COUNTABLE_INTERS_IN_EVENTS : thm
  cond_prob : thm
  BAYES_THEOREM : thm
  COND_PROB_BOUNDS : thm
  PROB_TOTAL_TWO : thm
  PROB_ZERO_UNION : thm
  PROB_ONE_INTER : thm
  PROB_ZERO_INTER : thm
  PROB_ONE_UNION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMeasure01 [HolBase] (D : MeasureDeps) :
    ExceptT String IO Measure01 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, MESON, MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH,
        REAL_ARITH_TAC, SET_RULE, SET_TAC, new_definition, new_type_definition, .. } := D
  let { ARITH_EQ, BOREL_IN_SUBSET_TOPSPACE, BOREL_IN_TOPSPACE, BOREL_IN_UNIONS,
        COUNTABLE_EMPTY, COUNTABLE_IMAGE, COUNTABLE_INSERT, DIFF_EMPTY, DISJOINT,
        DISJOINT_EMPTY, DISJOINT_SYM, EQ_SYM_EQ, EVENTUALLY_SEQUENTIALLY,
        EXISTS_IN_IMAGE, EXISTS_UNPAIR_THM, EXTENSION, FINITE_IMAGE,
        FINITE_IMP_COUNTABLE, FINITE_INDUCT_STRONG, FINITE_SING, FORALL_IN_IMAGE,
        FORALL_IN_INSERT, FROM_0, IMP_CONJ, INCLUSION_EXCLUSION_REAL_RESTRICTED,
        INTER_COMM, INTER_SUBSET, INTER_UNIV, IN_DIFF, IN_ELIM_THM, IN_INSERT,
        IN_INTERS, IN_SING, IN_UNION, IN_UNIONS, IN_UNIV, MEMBER_NOT_EMPTY,
        NOT_INSERT_EMPTY, NOT_IN_EMPTY, REALLIM_EVENTUALLY, REAL_DIV_RMUL,
        REAL_LE_ANTISYM, REAL_LE_DIV, REAL_LE_LADD_IMP, REAL_LE_LDIV_EQ, REAL_LE_REFL,
        REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_MUL_LID, REAL_SERIES_0, REAL_SERIES_SUM,
        REAL_SERIES_UNIQUE, SUBSET, SUBSET_ANTISYM, SUBSET_REFL, SUBSET_TRANS,
        SUBSET_UNION, SUBSET_UNIONS, SUBSET_UNIV, SUM_CLAUSES, SUM_CLAUSES_LEFT,
        SUM_EQ_0_NUMSEG, SUM_SING, UNIONS_0, UNIONS_2, UNIONS_GSPEC, UNIONS_INSERT,
        UNIONS_SUBSET, UNION_EMPTY, borel_in_RULES, real_sums, .. } := D.core1
  -- @@SCOPE END

  let sigma_algebra ← new_definition
    r"sigma_algebra (f:(A->bool)->bool) <=>
   UNIONS f IN f /\
   (!a. a IN f ==> (UNIONS f DIFF a) IN f) /\
   (!s. s SUBSET f /\ COUNTABLE s ==> UNIONS s IN f)"

  let SIGMA_ALGEBRA_SUBSET ← prove
    r"!(f:(A->bool)->bool) a. a IN f ==> a SUBSET UNIONS f"
    (REWRITE_TAC [SUBSET, IN_UNIONS] THEN MESON_TAC [])

  let SIGMA_ALGEBRA_CARRIER ← prove
    r"!(f:(A->bool)->bool). sigma_algebra f ==> UNIONS f IN f"
    (SIMP_TAC [sigma_algebra])

  let SIGMA_ALGEBRA_EMPTY ← prove
    r"!(f:(A->bool)->bool). sigma_algebra f ==> {} IN f"
    (GEN_TAC THEN REWRITE_TAC [sigma_algebra] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{}:A->bool = UNIONS f DIFF UNIONS f") SUBST1_TAC THENL [SET_TAC [], ASM_MESON_TAC []])

  let SIGMA_ALGEBRA_COMPL ← prove
    r"!(f:(A->bool)->bool) a.
      sigma_algebra f /\ a IN f ==> (UNIONS f DIFF a) IN f"
    (REWRITE_TAC [sigma_algebra] THEN MESON_TAC [])

  let SIGMA_ALGEBRA_UNION_COUNTABLE ← prove
    r"!(f:(A->bool)->bool) s.
      sigma_algebra f /\ s SUBSET f /\ COUNTABLE s ==> UNIONS s IN f"
    (REWRITE_TAC [sigma_algebra] THEN MESON_TAC [])

  let SIGMA_ALGEBRA_UNION ← prove
    r"!(f:(A->bool)->bool) a b.
      sigma_algebra f /\ a IN f /\ b IN f ==> (a UNION b) IN f"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) UNION b = UNIONS {a, b}") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_2], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE THEN ASM_REWRITE_TAC [COUNTABLE_INSERT, COUNTABLE_EMPTY] THEN ASM SET_TAC [])

  let SIGMA_ALGEBRA_INTER ← prove
    r"!(f:(A->bool)->bool) a b.
      sigma_algebra f /\ a IN f /\ b IN f ==> (a INTER b) IN f"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) INTER b =
     UNIONS f DIFF ((UNIONS f DIFF a) UNION (UNIONS f DIFF b))") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"f:(A->bool)->bool"), (← q r"a:A->bool")] SIGMA_ALGEBRA_SUBSET) THEN MP_TAC (← ISPECL [(← q r"f:(A->bool)->bool"), (← q r"b:A->bool")] SIGMA_ALGEBRA_SUBSET) THEN ASM_REWRITE_TAC [] THEN SET_TAC [], MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION THEN ASM_SIMP_TAC [SIGMA_ALGEBRA_COMPL]])

  let SIGMA_ALGEBRA_DIFF ← prove
    r"!(f:(A->bool)->bool) a b.
      sigma_algebra f /\ a IN f /\ b IN f ==> (a DIFF b) IN f"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) DIFF b = a INTER (UNIONS f DIFF b)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"f:(A->bool)->bool"), (← q r"a:A->bool")] SIGMA_ALGEBRA_SUBSET) THEN ASM_REWRITE_TAC [] THEN SET_TAC [], MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_SIMP_TAC [SIGMA_ALGEBRA_COMPL]])

  let SIGMA_ALGEBRA_UNIONS_FINITE ← prove
    r"!(f:(A->bool)->bool) s.
      sigma_algebra f /\ s SUBSET f /\ FINITE s ==> UNIONS s IN f"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE THEN ASM_SIMP_TAC [FINITE_IMP_COUNTABLE])

  let INTERS_COMPL_UNIONS ← prove
    r"!(u:A->bool) s.
      ~(s = {}) /\ (!a. a IN s ==> a SUBSET u)
      ==> INTERS s = u DIFF UNIONS (IMAGE (\a. u DIFF a) s)"
    (REPEAT STRIP_TAC THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [IN_INTERS, IN_DIFF, IN_UNIONS, EXISTS_IN_IMAGE] THEN TRY BETA_TAC THEN REWRITE_TAC [IN_DIFF] THEN ASM_MESON_TAC [MEMBER_NOT_EMPTY, SUBSET])

  let SIGMA_ALGEBRA_INTERS_FINITE ← prove
    r"!(f:(A->bool)->bool) s.
      sigma_algebra f /\ s SUBSET f /\ FINITE s /\ ~(s = {})
      ==> INTERS s IN f"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"INTERS s :A->bool = UNIONS f DIFF UNIONS (IMAGE (\a. UNIONS f DIFF a) s)") SUBST1_TAC THENL [MATCH_MP_TAC INTERS_COMPL_UNIONS THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_SUBSET THEN ASM SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNIONS_FINITE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN ASM SET_TAC [], ASM_SIMP_TAC [FINITE_IMAGE]])

  let SIGMA_ALGEBRA_INTERS_COUNTABLE ← prove
    r"!(f:(A->bool)->bool) s.
      sigma_algebra f /\ s SUBSET f /\ COUNTABLE s /\ ~(s = {})
      ==> INTERS s IN f"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"INTERS s :A->bool = UNIONS f DIFF UNIONS (IMAGE (\a. UNIONS f DIFF a) s)") SUBST1_TAC THENL [MATCH_MP_TAC INTERS_COMPL_UNIONS THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_SUBSET THEN ASM SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN ASM SET_TAC [], ASM_SIMP_TAC [COUNTABLE_IMAGE]])

  let SIGMA_ALGEBRA_SYM_DIFF ← prove
    r"!(f:(A->bool)->bool) a b.
      sigma_algebra f /\ a IN f /\ b IN f
      ==> ((a DIFF b) UNION (b DIFF a)) IN f"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION THEN ASM_SIMP_TAC [SIGMA_ALGEBRA_DIFF])

  let BOREL_IN_SIGMA_ALGEBRA ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← SET_RULE (← q r"(x:A->bool) IN s ==> x SUBSET UNIONS s")
    prove
      r"!top:A topology. sigma_algebra {s | borel_in top s}"
      (GEN_TAC THEN REWRITE_TAC [sigma_algebra, IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"UNIONS {s:A->bool | borel_in top s} = topspace top") (fun th => REWRITE_TAC [th]) THENL [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [REWRITE_TAC [UNIONS_SUBSET, IN_ELIM_THM, BOREL_IN_SUBSET_TOPSPACE], MATCH_MP_TAC r1 THEN REWRITE_TAC [IN_ELIM_THM, BOREL_IN_TOPSPACE]], REWRITE_TAC [BOREL_IN_TOPSPACE, borel_in_RULES] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC BOREL_IN_UNIONS THEN ASM_REWRITE_TAC [] THEN RULE_ASSUM_TAC (REWRITE_RULE [SUBSET, IN_ELIM_THM]) THEN ASM_MESON_TAC []])

  let prob_space_tybij ← do
    let eth ← prove
      r"?ev:((A->bool)->bool) p:((A->bool)->real).
          sigma_algebra ev /\
          (!a. a IN ev ==> &0 <= p a) /\
          p (UNIONS ev) = &1 /\
          p {} = &0 /\
          (!A:num->A->bool.
             (!n. A n IN ev) /\
             (!i j. ~(i = j) ==> DISJOINT (A i) (A j))
             ==> ((\n. p(A n)) real_sums
                  p(UNIONS {A n | n IN (:num)})) (from 0))"
      (MAP_EVERY EXISTS_TAC [(← q r"{({ARB:A}):A->bool, ({}:A->bool)}"), (← q r"(\a:A->bool. if a = {ARB:A} then &1 else &0)")] THEN BETA_TAC THEN REWRITE_TAC [sigma_algebra, UNIONS_2, UNION_EMPTY] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [IN_INSERT], REWRITE_TAC [FORALL_IN_INSERT, NOT_IN_EMPTY] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"{ARB:A} DIFF {ARB:A} = {}") (fun th => REWRITE_TAC [th]) THENL [SET_TAC [], REWRITE_TAC [IN_INSERT]], REWRITE_TAC [DIFF_EMPTY, IN_INSERT]], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(UNIONS s:A->bool) SUBSET {ARB:A}") ASSUME_TAC THENL [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"UNIONS {({ARB:A}):A->bool, ({}:A->bool)}") THEN CONJ_TAC THENL [MATCH_MP_TAC SUBSET_UNIONS THEN ASM_REWRITE_TAC [], REWRITE_TAC [UNIONS_2, UNION_EMPTY, SUBSET_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"(UNIONS s:A->bool) = {} \/ UNIONS s = {ARB:A}") STRIP_ASSUME_TAC THENL [ASM SET_TAC [], ASM_REWRITE_TAC [IN_INSERT], ASM_REWRITE_TAC [IN_INSERT]], REWRITE_TAC [FORALL_IN_INSERT, NOT_IN_EMPTY] THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"~({}:A->bool = {ARB:A})") (fun th => REWRITE_TAC [th]) THEN ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN REWRITE_TAC [NOT_INSERT_EMPTY], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!n:num. (A:num->A->bool) n = {} \/ A n = {ARB:A}") ASSUME_TAC THENL [ASM_MESON_TAC [IN_INSERT, NOT_IN_EMPTY], ALL_TAC] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!n:num. (A:num->A->bool) n = {} \/ A n = {ARB:A}") ASSUME_TAC THENL [ASM_MESON_TAC [IN_INSERT, NOT_IN_EMPTY], ALL_TAC] THEN ASM_CASES_TAC (← q r"?k:num. (A:num->A->bool) k = {ARB:A}") THENL [FIRST_X_ASSUM (X_CHOOSE_TAC (← q r"k:num")) THEN SUBGOAL_THEN (← q r"!n:num. ~(n = k) ==> (A:num->A->bool) n = {}") ASSUME_TAC THENL [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"k:num")])) THEN ASM_REWRITE_TAC [DISJOINT] THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(A:num->A->bool) n | n IN (:num)} = {ARB:A}") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_GSPEC, IN_UNIV, EXTENSION, IN_ELIM_THM, IN_SING] THEN GEN_TAC THEN EQ_TAC THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") MP_TAC) THEN ASM_CASES_TAC (← q r"n:num = k") THENL [ASM_REWRITE_TAC [IN_SING], FIRST_X_ASSUM (fun th => tactic_of do pure (MP_TAC (← MATCH_MP th (← ASSUME (← q r"~(n:num = k)"))))) THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [NOT_IN_EMPTY]], DISCH_TAC THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [IN_SING]], ALL_TAC] THEN REWRITE_TAC [] THEN MATCH_MP_TAC REAL_SERIES_SUM THEN EXISTS_TAC (← q r"{k:num}") THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [FINITE_SING], REWRITE_TAC [FROM_0, SUBSET_UNIV], X_GEN_TAC (← q r"x:num") THEN REWRITE_TAC [IN_SING] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:num"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"~({}:A->bool = {ARB:A})") (fun th => REWRITE_TAC [th]) THEN ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN REWRITE_TAC [NOT_INSERT_EMPTY], REWRITE_TAC [SUM_SING] THEN ASM_REWRITE_TAC []], SUBGOAL_THEN (← q r"!n:num. (A:num->A->bool) n = {}") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(A:num->A->bool) n | n IN (:num)} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, UNIONS_GSPEC, IN_UNIV, IN_ELIM_THM, NOT_IN_EMPTY] THEN ASM_REWRITE_TAC [NOT_IN_EMPTY], ALL_TAC] THEN SUBGOAL_THEN (← q r"~({}:A->bool = {ARB:A})") ASSUME_TAC THENL [ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN REWRITE_TAC [NOT_INSERT_EMPTY], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MESON_TAC [REAL_SERIES_0]]])
    new_type_definition "prob_space" ("prob_space", "prob_space_operations")
     (← GEN_REWRITE_RULE DEPTH_CONV [EXISTS_UNPAIR_THM] eth)

  let prob_events ← new_definition
    r"prob_events (p:(A)prob_space) = FST(prob_space_operations p)"

  let prob ← new_definition
    r"prob (p:(A)prob_space) = SND(prob_space_operations p)"

  let prob_carrier ← new_definition
    r"prob_carrier (p:(A)prob_space) = UNIONS(prob_events p)"

  let PROB_SPACE_EXTRACT ← do
    -- every quotation and rule built with the tactics, in OCaml's order
    let q1 ← q r"(!a. mk(dest a) = a) /\ (!r. P r <=> dest(mk r) = r)
   ==> !a. P(dest a)"
    let r2 ← MESON [] q1
    MATCH_MP r2 prob_space_tybij

  let PROB_SPACE_SIGMA_ALGEBRA ← prove
    r"!p:A prob_space. sigma_algebra (prob_events p)"
    (GEN_TAC THEN MP_TAC (← SPEC (← q r"p:A prob_space") PROB_SPACE_EXTRACT) THEN REWRITE_TAC [prob_events, prob] THEN SIMP_TAC [])

  let PROB_POSITIVE ← prove
    r"!p:A prob_space a. a IN prob_events p ==> &0 <= prob p a"
    (GEN_TAC THEN MP_TAC (← SPEC (← q r"p:A prob_space") PROB_SPACE_EXTRACT) THEN REWRITE_TAC [prob_events, prob] THEN SIMP_TAC [])

  let PROB_SPACE ← prove
    r"!p:A prob_space. prob p (prob_carrier p) = &1"
    (GEN_TAC THEN MP_TAC (← SPEC (← q r"p:A prob_space") PROB_SPACE_EXTRACT) THEN REWRITE_TAC [prob_carrier, prob_events, prob] THEN SIMP_TAC [])

  let PROB_EMPTY ← prove
    r"!p:A prob_space. prob p {} = &0"
    (GEN_TAC THEN MP_TAC (← SPEC (← q r"p:A prob_space") PROB_SPACE_EXTRACT) THEN REWRITE_TAC [prob_events, prob] THEN SIMP_TAC [])

  let PROB_COUNTABLY_ADDITIVE ← prove
    r"!p:A prob_space A.
      (!n. A n IN prob_events p) /\
      (!i j. ~(i = j) ==> DISJOINT (A i) (A j))
      ==> ((\n. prob p (A n)) real_sums
           prob p (UNIONS {A n | n IN (:num)})) (from 0)"
    (GEN_TAC THEN MP_TAC (← SPEC (← q r"p:A prob_space") PROB_SPACE_EXTRACT) THEN REWRITE_TAC [prob_events, prob] THEN SIMP_TAC [])

  let PROB_CARRIER_IN_EVENTS ← prove
    r"!p:A prob_space. prob_carrier p IN prob_events p"
    (GEN_TAC THEN REWRITE_TAC [prob_carrier] THEN MP_TAC (← SPEC (← q r"p:A prob_space") PROB_SPACE_SIGMA_ALGEBRA) THEN REWRITE_TAC [sigma_algebra] THEN MESON_TAC [])

  let PROB_EMPTY_IN_EVENTS ← prove
    r"!p:A prob_space. {} IN prob_events p"
    (GEN_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_EMPTY THEN REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA])

  let PROB_COMPL_IN_EVENTS ← prove
    r"!p:A prob_space a. a IN prob_events p
      ==> (prob_carrier p DIFF a) IN prob_events p"
    (REWRITE_TAC [prob_carrier] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA])

  let PROB_UNION_IN_EVENTS ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> (a UNION b) IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA])

  let PROB_INTER_IN_EVENTS ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> (a INTER b) IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA])

  let PROB_DIFF_IN_EVENTS ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> (a DIFF b) IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_DIFF THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA])

  let PROB_EVENT_SUBSET ← prove
    r"!p:A prob_space a. a IN prob_events p ==> a SUBSET prob_carrier p"
    (REWRITE_TAC [prob_carrier, SUBSET, IN_UNIONS] THEN MESON_TAC [])

  let PROB_ADDITIVE ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ DISJOINT a b
      ==> prob p (a UNION b) = prob p a + prob p b"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(\n. if n = 0 then a
                       else if n = 1 then b
                       else ({}:A->bool)):num->A->bool")] PROB_COUNTABLY_ADDITIVE) THEN TRY BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [X_GEN_TAC (← q r"n:num") THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS], MAP_EVERY X_GEN_TAC [(← q r"i:num"), (← q r"j:num")] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"i = 0") THEN ASM_CASES_TAC (← q r"j = 0") THENL [ASM_MESON_TAC [], ASM_CASES_TAC (← q r"j = 1") THEN ASM_REWRITE_TAC [DISJOINT_EMPTY] THEN ASM_REWRITE_TAC [], ASM_CASES_TAC (← q r"i = 1") THEN ASM_REWRITE_TAC [DISJOINT_EMPTY] THEN ONCE_REWRITE_TAC [DISJOINT_SYM] THEN ASM_REWRITE_TAC [], ASM_CASES_TAC (← q r"i = 1") THENL [ASM_CASES_TAC (← q r"j = 1") THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [DISJOINT_EMPTY], ASM_CASES_TAC (← q r"j = 1") THENL [ASM_REWRITE_TAC [DISJOINT_EMPTY], ASM_REWRITE_TAC [DISJOINT_EMPTY]]]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(if n = 0 then a
               else if n = 1 then b
               else ({}:A->bool)) | n IN (:num)} = a UNION b") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [UNIONS_GSPEC, IN_UNIV, EXTENSION, IN_ELIM_THM, IN_UNION, NOT_IN_EMPTY] THEN GEN_TAC THEN EQ_TAC THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") MP_TAC) THEN COND_CASES_TAC THENL [MESON_TAC [], COND_CASES_TAC THENL [MESON_TAC [], REWRITE_TAC [NOT_IN_EMPTY]]], STRIP_TAC THENL [EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"1") THEN ASM_REWRITE_TAC [ARITH_EQ]]], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\n. prob p (if n = 0 then a
                    else if n = 1 then b
                    else ({}:A->bool))) real_sums
      (prob p a + prob p b)) (from 0)") (fun h2 => tactic_of do pure (FIRST_X_ASSUM (fun h1 => tactic_of do pure (ACCEPT_TAC (← MATCH_MP REAL_SERIES_UNIQUE (← CONJ h1 h2)))))) THEN REWRITE_TAC [real_sums, FROM_0, INTER_UNIV] THEN MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"1") THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"\n. prob (p:A prob_space) (if n = 0 then a
                   else if n = 1 then b else ({}:A->bool))"), (← q r"0"), (← q r"N:num")] SUM_CLAUSES_LEFT) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN TRY BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"\n. prob (p:A prob_space) (if n = 0 then a
                   else if n = 1 then b else ({}:A->bool))"), (← q r"1"), (← q r"N:num")] SUM_CLAUSES_LEFT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN TRY BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"sum (2..N) (\n. prob (p:A prob_space)
     (if n = 0 then a else if n = 1 then b else ({}:A->bool))) = &0") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC (← q r"i:num") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(i = 0) /\ ~(i = 1)") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, REWRITE_TAC [PROB_EMPTY]], REAL_ARITH_TAC])

  let PROB_COMPL ← prove
    r"!p:A prob_space a.
      a IN prob_events p ==> prob p (prob_carrier p DIFF a) = &1 - prob p a"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"a:A->bool SUBSET prob_carrier p") ASSUME_TAC THENL [ASM_MESON_TAC [PROB_EVENT_SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (prob_carrier p:A->bool) =
      prob p a + prob p (prob_carrier p DIFF a)") MP_TAC THENL [SUBGOAL_THEN (← q r"prob_carrier p = a UNION (prob_carrier p DIFF a:A->bool)") (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL [ASM SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_ADDITIVE THEN ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS] THEN REWRITE_TAC [DISJOINT] THEN ASM SET_TAC [], REWRITE_TAC [PROB_SPACE] THEN REAL_ARITH_TAC])

  let PROB_LE_1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= y ==> &1 = x + y ==> x <= &1")
    prove
      r"!p:A prob_space a. a IN prob_events p ==> prob p a <= &1"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&1 = prob p a + prob p (prob_carrier p DIFF a:A->bool)") MP_TAC THENL [ASM_SIMP_TAC [PROB_COMPL] THEN REAL_ARITH_TAC, MATCH_MP_TAC r1 THEN MATCH_MP_TAC PROB_POSITIVE THEN ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS]])

  let PROB_MONO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= y ==> x <= x + y")
    prove
      r"!p:A prob_space a b.
        a IN prob_events p /\ b IN prob_events p /\ a SUBSET b
        ==> prob p a <= prob p b"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"b = a UNION (b DIFF a:A->bool)") SUBST1_TAC THENL [ASM SET_TAC [], SUBGOAL_THEN (← q r"prob p (a UNION (b DIFF a):A->bool) = prob p a + prob p (b DIFF a)") SUBST1_TAC THENL [MATCH_MP_TAC PROB_ADDITIVE THEN ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN SET_TAC [], MATCH_MP_TAC r1 THEN MATCH_MP_TAC PROB_POSITIVE THEN ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS]]])

  let PROB_UNION ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p (a UNION b) = prob p a + prob p b - prob p (a INTER b)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"a UNION b = a UNION (b DIFF a):A->bool") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (a UNION (b DIFF a):A->bool) = prob p a + prob p (b DIFF a)") SUBST1_TAC THENL [MATCH_MP_TAC PROB_ADDITIVE THEN ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (b:A->bool) = prob p (a INTER b) + prob p (b DIFF a)") MP_TAC THENL [SUBGOAL_THEN (← q r"b = (a INTER b) UNION (b DIFF a):A->bool") (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL [SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_ADDITIVE THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS, PROB_DIFF_IN_EVENTS] THEN SET_TAC [], REAL_ARITH_TAC])

  let PROB_UNION_3 ← prove
    r"!p:A prob_space a b c.
      a IN prob_events p /\ b IN prob_events p /\ c IN prob_events p
      ==> prob p (a UNION b UNION c) =
          prob p a + prob p b + prob p c -
          prob p (a INTER b) - prob p (a INTER c) - prob p (b INTER c) +
          prob p (a INTER b INTER c)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool"), (← q r"b UNION c:A->bool")] PROB_UNION) THEN ASM_SIMP_TAC [PROB_UNION_IN_EVENTS] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"b:A->bool"), (← q r"c:A->bool")] PROB_UNION) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) INTER (b UNION c) = (a INTER b) UNION (a INTER c)") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a INTER b:A->bool"), (← q r"a INTER c:A->bool")] PROB_UNION) THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS] THEN SUBGOAL_THEN (← q r"((a:A->bool) INTER b) INTER (a INTER c) = a INTER (b INTER c)") (fun th => REWRITE_TAC [th]) THENL [SET_TAC [], ALL_TAC] THEN REAL_ARITH_TAC)

  let PROB_SUBADDITIVE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= z ==> x + y - z <= x + y")
    prove
      r"!p:A prob_space a b.
        a IN prob_events p /\ b IN prob_events p
        ==> prob p (a UNION b) <= prob p a + prob p b"
      (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [PROB_UNION] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC PROB_POSITIVE THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS])

  let PROB_SUBADDITIVE_3 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= ac /\ &0 <= bc /\ abc <= ab
      ==> a + b + c - ab - ac - bc + abc <= a + b + c")
    prove
      r"!p:A prob_space a b c.
        a IN prob_events p /\ b IN prob_events p /\ c IN prob_events p
        ==> prob p (a UNION b UNION c) <= prob p a + prob p b + prob p c"
      (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [PROB_UNION_3] THEN MATCH_MP_TAC r1 THEN ASM_SIMP_TAC [PROB_POSITIVE, PROB_INTER_IN_EVENTS] THEN MATCH_MP_TAC PROB_MONO THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS] THEN SET_TAC [])

  let PROB_INCLUSION_EXCLUSION ← prove
    r"!p:A prob_space A.
      FINITE A /\ A SUBSET prob_events p
      ==> prob p (UNIONS A) =
          sum {B | B SUBSET A /\ ~(B = {})}
              (\B. (-- &1) pow (CARD B + 1) * prob p (INTERS B))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC INCLUSION_EXCLUSION_REAL_RESTRICTED THEN EXISTS_TAC (← q r"\s:A->bool. s IN prob_events p") THEN ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS] THEN REPEAT CONJ_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_ADDITIVE THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THENL [MATCH_MP_TAC PROB_INTER_IN_EVENTS, MATCH_MP_TAC PROB_UNION_IN_EVENTS, MATCH_MP_TAC PROB_DIFF_IN_EVENTS] THEN ASM_REWRITE_TAC [], ASM SET_TAC []])

  let PROB_SUBADDITIVE_FINITE ← prove
    r"!p:A prob_space A.
      FINITE A /\ A SUBSET prob_events p
      ==> prob p (UNIONS A) <= sum A (prob p)"
    (GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL [REWRITE_TAC [UNIONS_0, SUM_CLAUSES, PROB_EMPTY, REAL_LE_REFL], REPEAT STRIP_TAC THEN ASM_SIMP_TAC [UNIONS_INSERT, SUM_CLAUSES] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob p (x:A->bool) + prob p (UNIONS A)") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_SUBADDITIVE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNIONS_FINITE THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN ASM SET_TAC [], MATCH_MP_TAC REAL_LE_LADD_IMP THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC []]])

  let PROB_DIFF ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p (a DIFF b) = prob p a - prob p (a INTER b)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"a:A->bool = (a INTER b) UNION (a DIFF b)") MP_TAC THENL [SET_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← AP_TERM (← q r"prob (p:A prob_space)") th))) THEN SUBGOAL_THEN (← q r"prob p ((a INTER b) UNION (a DIFF b):A->bool) =
      prob p (a INTER b) + prob p (a DIFF b)") SUBST1_TAC THENL [MATCH_MP_TAC PROB_ADDITIVE THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS, PROB_DIFF_IN_EVENTS] THEN SET_TAC [], REAL_ARITH_TAC])

  let PROB_DIFF_SUBSET ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ a SUBSET b
      ==> prob p (b DIFF a) = prob p b - prob p a"
    (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [PROB_DIFF] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC [])

  let PROB_COUNTABLE_UNION_IN_EVENTS ← prove
    r"!p:A prob_space s.
      s SUBSET prob_events p /\ COUNTABLE s
      ==> UNIONS s IN prob_events p"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"p:A prob_space") PROB_SPACE_SIGMA_ALGEBRA) THEN REWRITE_TAC [sigma_algebra] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

  let PROB_FINITE_UNION_IN_EVENTS ← prove
    r"!p:A prob_space s.
      s SUBSET prob_events p /\ FINITE s
      ==> UNIONS s IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN ASM_SIMP_TAC [FINITE_IMP_COUNTABLE])

  let PROB_COUNTABLE_INTERS_IN_EVENTS ← prove
    r"!p:A prob_space s.
      s SUBSET prob_events p /\ COUNTABLE s /\ ~(s = {})
      ==> INTERS s IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"INTERS s:A->bool =
      prob_carrier p DIFF UNIONS (IMAGE (\a. prob_carrier p DIFF a) s)") SUBST1_TAC THENL [MATCH_MP_TAC INTERS_COMPL_UNIONS THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [PROB_EVENT_SUBSET, SUBSET], ALL_TAC] THEN MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN ASM_SIMP_TAC [COUNTABLE_IMAGE] THEN REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_MESON_TAC [SUBSET])

  let cond_prob ← new_definition
    r"cond_prob (p:(A)prob_space) a b = prob p (a INTER b) / prob p b"

  let BAYES_THEOREM ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\
      ~(prob p a = &0) /\ ~(prob p b = &0)
      ==> cond_prob p a b * prob p b = cond_prob p b a * prob p a"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_prob] THEN SUBGOAL_THEN (← q r"prob p ((a:A->bool) INTER b) / prob p b * prob p b =
      prob p (a INTER b)") SUBST1_TAC THENL [MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p ((b:A->bool) INTER a) / prob p a * prob p a =
      prob p (b INTER a)") SUBST1_TAC THENL [MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [INTER_COMM])

  let COND_PROB_BOUNDS ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ &0 < prob p b
      ==> &0 <= cond_prob p a b /\ cond_prob p a b <= &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_prob] THENL [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC [PROB_POSITIVE, PROB_INTER_IN_EVENTS, REAL_LT_IMP_LE], ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN REWRITE_TAC [REAL_MUL_LID] THEN MATCH_MP_TAC PROB_MONO THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS] THEN SET_TAC []])

  let PROB_TOTAL_TWO ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\
      a UNION b = prob_carrier p /\ DISJOINT a b
      ==> !c. c IN prob_events p
              ==> prob p c = prob p (c INTER a) + prob p (c INTER b)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"c:A->bool = (c INTER a) UNION (c INTER b)") MP_TAC THENL [SUBGOAL_THEN (← q r"c SUBSET prob_carrier (p:A prob_space)") MP_TAC THENL [MATCH_MP_TAC PROB_EVENT_SUBSET THEN ASM_REWRITE_TAC [], ASM SET_TAC []], DISCH_THEN (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN MATCH_MP_TAC PROB_ADDITIVE THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [DISJOINT])) THEN SET_TAC []])

  let PROB_ZERO_UNION ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\
      prob p a = &0 /\ prob p b = &0
      ==> prob p (a UNION b) = &0"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool"), (← q r"b:A->bool")] PROB_SUBADDITIVE) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_POSITIVE THEN ASM_SIMP_TAC [PROB_UNION_IN_EVENTS]])

  let PROB_ONE_INTER ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\
      prob p a = &1 /\ prob p b = &1
      ==> prob p (a INTER b) = &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_LE_1 THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool"), (← q r"b:A->bool")] PROB_UNION) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a UNION b:A->bool")] PROB_LE_1) THEN ASM_SIMP_TAC [PROB_UNION_IN_EVENTS] THEN REAL_ARITH_TAC])

  let PROB_ZERO_INTER ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ prob p a = &0
      ==> prob p (a INTER b) = &0"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a INTER b:A->bool"), (← q r"a:A->bool")] PROB_MONO) THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS, INTER_SUBSET], MATCH_MP_TAC PROB_POSITIVE THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS]])

  let PROB_ONE_UNION ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ prob p a = &1
      ==> prob p (a UNION b) = &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_LE_1 THEN ASM_SIMP_TAC [PROB_UNION_IN_EVENTS], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool"), (← q r"a UNION b:A->bool")] PROB_MONO) THEN ASM_SIMP_TAC [PROB_UNION_IN_EVENTS, SUBSET_UNION]])

  -- @@RETURN BEGIN
  return { sigma_algebra, SIGMA_ALGEBRA_SUBSET, SIGMA_ALGEBRA_CARRIER,
           SIGMA_ALGEBRA_EMPTY, SIGMA_ALGEBRA_COMPL, SIGMA_ALGEBRA_UNION_COUNTABLE,
           SIGMA_ALGEBRA_UNION, SIGMA_ALGEBRA_INTER, SIGMA_ALGEBRA_DIFF,
           SIGMA_ALGEBRA_UNIONS_FINITE, INTERS_COMPL_UNIONS, SIGMA_ALGEBRA_INTERS_FINITE,
           SIGMA_ALGEBRA_INTERS_COUNTABLE, SIGMA_ALGEBRA_SYM_DIFF,
           BOREL_IN_SIGMA_ALGEBRA, prob_space_tybij, prob_events, prob, prob_carrier,
           PROB_SPACE_EXTRACT, PROB_SPACE_SIGMA_ALGEBRA, PROB_POSITIVE, PROB_SPACE,
           PROB_EMPTY, PROB_COUNTABLY_ADDITIVE, PROB_CARRIER_IN_EVENTS,
           PROB_EMPTY_IN_EVENTS, PROB_COMPL_IN_EVENTS, PROB_UNION_IN_EVENTS,
           PROB_INTER_IN_EVENTS, PROB_DIFF_IN_EVENTS, PROB_EVENT_SUBSET, PROB_ADDITIVE,
           PROB_COMPL, PROB_LE_1, PROB_MONO, PROB_UNION, PROB_UNION_3, PROB_SUBADDITIVE,
           PROB_SUBADDITIVE_3, PROB_INCLUSION_EXCLUSION, PROB_SUBADDITIVE_FINITE,
           PROB_DIFF, PROB_DIFF_SUBSET, PROB_COUNTABLE_UNION_IN_EVENTS,
           PROB_FINITE_UNION_IN_EVENTS, PROB_COUNTABLE_INTERS_IN_EVENTS, cond_prob,
           BAYES_THEOREM, COND_PROB_BOUNDS, PROB_TOTAL_TWO, PROB_ZERO_UNION,
           PROB_ONE_INTER, PROB_ZERO_INTER, PROB_ONE_UNION }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- measure.ml phrases from line 825 to 1198                               -/
/- ---------------------------------------------------------------------- -/

structure Measure02 where
  -- @@FIELDS
  PROB_INTER_LOWER_BOUND : thm
  PROB_SYMMETRIC_DIFFERENCE : thm
  signed_measure : thm
  positive_set : thm
  negative_set : thm
  SIGNED_MEASURE_EMPTY : thm
  SIGNED_MEASURE_FINITELY_ADDITIVE : thm
  SIGNED_MEASURE_DIFF : thm
  PROB_IS_SIGNED_MEASURE : thm
  POSITIVE_SET_EMPTY : thm
  NEGATIVE_SET_EMPTY : thm
  POSITIVE_SET_SUBSET : thm
  NEGATIVE_SET_SUBSET : thm
  POSITIVE_SET_UNION : thm
  NEGATIVE_SET_UNION : thm
  IMAGE_NUMSEG_IN_EVENTS : thm
  POSITIVE_SET_COUNTABLE_UNION : thm
  POSITIVE_SET_MONOTONE : thm
  NOT_POSITIVE_HAS_NEG_INV : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMeasure02 [HolBase] (D : MeasureDeps) (BMeasure01 : Measure01) :
    ExceptT String IO Measure02 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC,
        NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, TAUT, new_definition, .. } := D
  let { ARITH_EQ, COUNTABLE_IMAGE, DE_MORGAN_THM, DISJOINT, DISJOINT_EMPTY,
        DISJOINT_SYM, EVENTUALLY_SEQUENTIALLY, EXTENSION, FINITE_IMAGE, FINITE_NUMSEG,
        FINITE_NUMSEG_LT, FINITE_SUBSET, FORALL_IN_GSPEC, FORALL_IN_IMAGE, FROM_0,
        INTER_UNIV, IN_DIFF, IN_ELIM_THM, IN_FROM, IN_IMAGE, IN_INTER, IN_UNION,
        IN_UNIV, LT_CASES, MINIMAL, NOT_FORALL_THM, NOT_IMP, NOT_IN_EMPTY, NOT_LT,
        NUM_COUNTABLE, REALLIM_EVENTUALLY, REAL_ARCH_INV, REAL_LE_ADD, REAL_LE_REFL,
        REAL_NOT_LE, REAL_OF_NUM_ADD, REAL_OF_NUM_SUB, REAL_SERIES_0, REAL_SERIES_LE,
        REAL_SERIES_UNIQUE, SIMPLE_IMAGE, SUBSET, SUM_CLAUSES_LEFT, SUM_EQ_0_NUMSEG,
        UNIONS_GSPEC, real_sums, .. } := D.core1
  let { PROB_ADDITIVE, PROB_COUNTABLE_UNION_IN_EVENTS, PROB_COUNTABLY_ADDITIVE,
        PROB_DIFF, PROB_DIFF_IN_EVENTS, PROB_EMPTY, PROB_EMPTY_IN_EVENTS,
        PROB_FINITE_UNION_IN_EVENTS, PROB_INTER_IN_EVENTS, PROB_LE_1, PROB_UNION,
        PROB_UNION_IN_EVENTS, .. } := BMeasure01
  -- @@SCOPE END

  let PROB_INTER_LOWER_BOUND ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p a + prob p b - &1 <= prob p (a INTER b)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool"), (← q r"b:A->bool")] PROB_UNION) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a UNION b:A->bool")] PROB_LE_1) THEN ASM_SIMP_TAC [PROB_UNION_IN_EVENTS] THEN REAL_ARITH_TAC)

  let PROB_SYMMETRIC_DIFFERENCE ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p
      ==> prob p ((a DIFF b) UNION (b DIFF a)) =
          prob p a + prob p b - &2 * prob p (a INTER b)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"DISJOINT (a DIFF b) (b DIFF a:A->bool)") ASSUME_TAC THENL [SET_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a DIFF b:A->bool"), (← q r"b DIFF a:A->bool")] PROB_ADDITIVE) THEN ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool"), (← q r"b:A->bool")] PROB_DIFF) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"b:A->bool"), (← q r"a:A->bool")] PROB_DIFF) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"b INTER a = a INTER b:A->bool") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let signed_measure ← new_definition
    r"signed_measure (p:A prob_space) (mu:(A->bool)->real) <=>
   mu {} = &0 /\
   (!A. (!n. A n IN prob_events p) /\
        (!i j. ~(i = j) ==> DISJOINT (A i) (A j))
        ==> ((\n. mu(A n)) real_sums mu(UNIONS {A n | n IN (:num)})) (from 0))"

  let positive_set ← new_definition
    r"positive_set (p:A prob_space) (mu:(A->bool)->real) (A:A->bool) <=>
   A IN prob_events p /\
   (!B. B IN prob_events p /\ B SUBSET A ==> &0 <= mu B)"

  let negative_set ← new_definition
    r"negative_set (p:A prob_space) (mu:(A->bool)->real) (A:A->bool) <=>
   A IN prob_events p /\
   (!B. B IN prob_events p /\ B SUBSET A ==> mu B <= &0)"

  let SIGNED_MEASURE_EMPTY ← prove
    r"!p:A prob_space mu. signed_measure p mu ==> mu {} = &0"
    (SIMP_TAC [signed_measure])

  let SIGNED_MEASURE_FINITELY_ADDITIVE ← prove
    r"!p:A prob_space mu a b.
     signed_measure p mu /\
     a IN prob_events p /\ b IN prob_events p /\ DISJOINT a b
     ==> mu(a UNION b) = mu a + mu b"
    (REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [signed_measure])) THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(\n. if n = 0 then a
          else if n = 1 then b
          else ({}:A->bool)):num->A->bool"))) THEN TRY BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [X_GEN_TAC (← q r"n:num") THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS], MAP_EVERY X_GEN_TAC [(← q r"i:num"), (← q r"j:num")] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"i = 0") THEN ASM_CASES_TAC (← q r"j = 0") THENL [ASM_MESON_TAC [], ASM_CASES_TAC (← q r"j = 1") THEN ASM_REWRITE_TAC [DISJOINT_EMPTY] THEN ASM_REWRITE_TAC [], ASM_CASES_TAC (← q r"i = 1") THEN ASM_REWRITE_TAC [DISJOINT_EMPTY] THEN ONCE_REWRITE_TAC [DISJOINT_SYM] THEN ASM_REWRITE_TAC [], ASM_CASES_TAC (← q r"i = 1") THENL [ASM_CASES_TAC (← q r"j = 1") THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [DISJOINT_EMPTY], ASM_CASES_TAC (← q r"j = 1") THENL [ASM_REWRITE_TAC [DISJOINT_EMPTY], ASM_REWRITE_TAC [DISJOINT_EMPTY]]]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(if n = 0 then a
              else if n = 1 then b
              else ({}:A->bool)) | n IN (:num)} = a UNION b") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [UNIONS_GSPEC, IN_UNIV, EXTENSION, IN_ELIM_THM, IN_UNION, NOT_IN_EMPTY] THEN GEN_TAC THEN EQ_TAC THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") MP_TAC) THEN COND_CASES_TAC THENL [MESON_TAC [], COND_CASES_TAC THENL [MESON_TAC [], REWRITE_TAC [NOT_IN_EMPTY]]], STRIP_TAC THENL [EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"1") THEN ASM_REWRITE_TAC [ARITH_EQ]]], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\n. (mu:(A->bool)->real) (if n = 0 then a
                   else if n = 1 then b
                   else ({}:A->bool))) real_sums
     (mu a + mu b)) (from 0)") (fun h2 => tactic_of do pure (FIRST_X_ASSUM (fun h1 => tactic_of do pure (ACCEPT_TAC (← MATCH_MP REAL_SERIES_UNIQUE (← CONJ h1 h2)))))) THEN REWRITE_TAC [real_sums, FROM_0, INTER_UNIV] THEN MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"1") THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"\n. (mu:(A->bool)->real) (if n = 0 then a
                  else if n = 1 then b else ({}:A->bool))"), (← q r"0"), (← q r"N:num")] SUM_CLAUSES_LEFT) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN TRY BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"\n. (mu:(A->bool)->real) (if n = 0 then a
                  else if n = 1 then b else ({}:A->bool))"), (← q r"1"), (← q r"N:num")] SUM_CLAUSES_LEFT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN TRY BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"sum (2..N) (\n. (mu:(A->bool)->real)
    (if n = 0 then a else if n = 1 then b else ({}:A->bool))) = &0") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC (← q r"i:num") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~(i = 0) /\ ~(i = 1)") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ASM_REWRITE_TAC []], REAL_ARITH_TAC])

  let SIGNED_MEASURE_DIFF ← prove
    r"!p:A prob_space mu a b.
     signed_measure p mu /\
     a IN prob_events p /\ b IN prob_events p /\ b SUBSET a
     ==> mu(a DIFF b) = mu a - mu b"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real"), (← q r"b:A->bool"), (← q r"a DIFF b:A->bool")] SIGNED_MEASURE_FINITELY_ADDITIVE) THEN SUBGOAL_THEN (← q r"b UNION (a DIFF b) = a:A->bool") SUBST1_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN ANTS_TAC THENL [ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN SET_TAC [], DISCH_THEN (fun th => MP_TAC th) THEN REAL_ARITH_TAC])

  let PROB_IS_SIGNED_MEASURE ← prove
    r"!p:A prob_space. signed_measure p (prob p)"
    (GEN_TAC THEN REWRITE_TAC [signed_measure, PROB_EMPTY] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC (← REWRITE_RULE [] (← ISPEC (← q r"p:A prob_space") PROB_COUNTABLY_ADDITIVE)) THEN ASM_REWRITE_TAC [])

  let POSITIVE_SET_EMPTY ← prove
    r"!p:A prob_space mu. signed_measure p mu ==> positive_set p mu {}"
    (REWRITE_TAC [positive_set, PROB_EMPTY_IN_EVENTS] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"B = {}:A->bool") SUBST1_TAC THENL [ASM SET_TAC [], ASM_MESON_TAC [signed_measure, REAL_LE_REFL]])

  let NEGATIVE_SET_EMPTY ← prove
    r"!p:A prob_space mu. signed_measure p mu ==> negative_set p mu {}"
    (REWRITE_TAC [negative_set, PROB_EMPTY_IN_EVENTS] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"B = {}:A->bool") SUBST1_TAC THENL [ASM SET_TAC [], ASM_MESON_TAC [signed_measure, REAL_LE_REFL]])

  let POSITIVE_SET_SUBSET ← prove
    r"!p:A prob_space mu A B.
     positive_set p mu A /\ B IN prob_events p /\ B SUBSET A
     ==> positive_set p mu B"
    (REWRITE_TAC [positive_set] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM SET_TAC [])

  let NEGATIVE_SET_SUBSET ← prove
    r"!p:A prob_space mu A B.
     negative_set p mu A /\ B IN prob_events p /\ B SUBSET A
     ==> negative_set p mu B"
    (REWRITE_TAC [negative_set] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM SET_TAC [])

  let POSITIVE_SET_UNION ← prove
    r"!p:A prob_space mu A B.
     signed_measure p mu /\ positive_set p mu A /\ positive_set p mu B
     ==> positive_set p mu (A UNION B)"
    (REWRITE_TAC [positive_set] THEN REPEAT STRIP_TAC THENL [ASM_SIMP_TAC [PROB_UNION_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"B' = (B' INTER A) UNION (B' INTER (B DIFF A)):A->bool") SUBST1_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"B' INTER A IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"B' INTER (B DIFF A) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_SIMP_TAC [PROB_INTER_IN_EVENTS, PROB_DIFF_IN_EVENTS], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real"), (← q r"B' INTER A:A->bool"), (← q r"B' INTER (B DIFF A):A->bool")] SIGNED_MEASURE_FINITELY_ADDITIVE) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [SET_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"B' INTER A SUBSET A:A->bool") (fun th => ASM_MESON_TAC [th]) THEN SET_TAC [], SUBGOAL_THEN (← q r"B' INTER (B DIFF A) SUBSET B:A->bool") (fun th => ASM_MESON_TAC [th]) THEN SET_TAC []])

  let NEGATIVE_SET_UNION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a <= &0 /\ b <= &0 ==> a + b <= &0")
    prove
      r"!p:A prob_space mu A B.
       signed_measure p mu /\ negative_set p mu A /\ negative_set p mu B
       ==> negative_set p mu (A UNION B)"
      (REWRITE_TAC [negative_set] THEN REPEAT STRIP_TAC THENL [ASM_SIMP_TAC [PROB_UNION_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"B' = (B' INTER A) UNION (B' INTER (B DIFF A)):A->bool") SUBST1_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"B' INTER A IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"B' INTER (B DIFF A) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_SIMP_TAC [PROB_INTER_IN_EVENTS, PROB_DIFF_IN_EVENTS], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real"), (← q r"B' INTER A:A->bool"), (← q r"B' INTER (B DIFF A):A->bool")] SIGNED_MEASURE_FINITELY_ADDITIVE) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [SET_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"B' INTER A SUBSET A:A->bool") (fun th => ASM_MESON_TAC [th]) THEN SET_TAC [], SUBGOAL_THEN (← q r"B' INTER (B DIFF A) SUBSET B:A->bool") (fun th => ASM_MESON_TAC [th]) THEN SET_TAC []])

  let IMAGE_NUMSEG_IN_EVENTS ← prove
    r"!p:A prob_space A n.
     (!m. A m IN prob_events p)
     ==> UNIONS(IMAGE A (0..n)) IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN ASM_REWRITE_TAC [], SIMP_TAC [FINITE_IMAGE, FINITE_NUMSEG]])

  let POSITIVE_SET_COUNTABLE_UNION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"~((a /\ b /\ ~c) /\ d /\ e /\ ~f) <=>
     a /\ b /\ d /\ e ==> c \/ f")
    prove
      r"!p:A prob_space mu A.
       signed_measure p mu /\ (!n. positive_set p mu (A n))
       ==> positive_set p mu (UNIONS {A n | n IN (:num)})"
      (REWRITE_TAC [positive_set] THEN REPEAT STRIP_TAC THENL [MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_GSPEC, IN_UNIV] THEN ASM_MESON_TAC [], REWRITE_TAC [SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (A:num->A->bool) n IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"D = \n:num. B INTER ((A:num->A->bool) n DIFF
                    UNIONS {A j | j:num < n}):A->bool") THEN SUBGOAL_THEN (← q r"!n:num. (D:num->A->bool) n IN prob_events p") ASSUME_TAC THENL [X_GEN_TAC (← q r"n:num") THEN EXPAND_TAC "D" THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_GSPEC] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (A:num->A->bool) {j:num | j < n}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC [FINITE_NUMSEG_LT], REWRITE_TAC [SUBSET, FORALL_IN_GSPEC, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i j. ~(i = j) ==> DISJOINT ((D:num->A->bool) i) (D j)") ASSUME_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"i:num"), (← q r"j:num")] THEN DISCH_TAC THEN EXPAND_TAC "D" THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_DIFF, UNIONS_GSPEC, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [r1] THEN STRIP_TAC THEN DISJ_CASES_TAC (← SPECL [(← q r"i:num"), (← q r"j:num")] LT_CASES) THENL [DISJ2_TAC THEN EXISTS_TAC (← q r"i:num") THEN ASM_REWRITE_TAC [], FIRST_X_ASSUM DISJ_CASES_TAC THENL [DISJ1_TAC THEN EXISTS_TAC (← q r"j:num") THEN ASM_REWRITE_TAC [], ASM_MESON_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(D:num->A->bool) n | n IN (:num)} = B") ASSUME_TAC THENL [EXPAND_TAC "D" THEN REWRITE_TAC [EXTENSION, UNIONS_GSPEC, IN_ELIM_THM, IN_UNIV, IN_INTER, IN_DIFF] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [MESON_TAC [], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?m:num. (x:A) IN A m") MP_TAC THENL [UNDISCH_TAC (← q r"B SUBSET UNIONS {(A:num->A->bool) n | n IN (:num)}") THEN UNDISCH_TAC (← q r"(x:A) IN B") THEN REWRITE_TAC [SUBSET, UNIONS_GSPEC, IN_ELIM_THM, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"\n:num. (x:A) IN A n") MINIMAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (EXISTS_TAC (← q r"(minimal) (\n:num. (x:A) IN A n)") THEN MP_TAC th)) THEN REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:num") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"r:num"))) THEN ASM_MESON_TAC [NOT_LT], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. (D:num->A->bool) n SUBSET A n") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "D" THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. &0 <= mu((D:num->A->bool) n)") ASSUME_TAC THENL [GEN_TAC THEN FIRST_ASSUM (MP_TAC o (CONJUNCT2 o (SPEC (← q r"n:num")))) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [signed_measure])) THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"D:num->A->bool"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"\n:num. &0:real"), (← q r"\n:num. mu((D:num->A->bool) n):real"), (← q r"from 0"), (← q r"&0:real"), (← q r"mu(B:A->bool):real")] REAL_SERIES_LE) THEN ASM_REWRITE_TAC [REAL_SERIES_0] THEN ANTS_TAC THENL [REWRITE_TAC [IN_FROM] THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC])

  let POSITIVE_SET_MONOTONE ← prove
    r"!p:A prob_space mu A B.
     signed_measure p mu /\ positive_set p mu A /\
     B IN prob_events p /\ B SUBSET A
     ==> &0 <= mu B /\ mu B <= mu A"
    (REWRITE_TAC [positive_set] THEN REPEAT STRIP_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real"), (← q r"A:A->bool"), (← q r"B:A->bool")] SIGNED_MEASURE_DIFF) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 <= mu(A DIFF B:A->bool)") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS] THEN SET_TAC [], ASM_REAL_ARITH_TAC])

  let NOT_POSITIVE_HAS_NEG_INV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"~(n = 0) ==> 1 <= n")
    prove
      r"!p:A prob_space mu S.
       S IN prob_events p /\ ~(positive_set p mu S)
       ==> ?k D:A->bool. D IN prob_events p /\ D SUBSET S /\
           (mu:(A->bool)->real) D <= --inv(&(k + 1))"
      (REWRITE_TAC [positive_set] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [DE_MORGAN_THM, NOT_FORALL_THM, NOT_IMP])) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_NOT_LE] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < --((mu:(A->bool)->real) B)") MP_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"n - 1") THEN EXISTS_TAC (← q r"B:A->bool") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&(n - 1 + 1) = &n") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM REAL_OF_NUM_ADD), (← GSYM REAL_OF_NUM_SUB), r1] THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { PROB_INTER_LOWER_BOUND, PROB_SYMMETRIC_DIFFERENCE, signed_measure,
           positive_set, negative_set, SIGNED_MEASURE_EMPTY,
           SIGNED_MEASURE_FINITELY_ADDITIVE, SIGNED_MEASURE_DIFF, PROB_IS_SIGNED_MEASURE,
           POSITIVE_SET_EMPTY, NEGATIVE_SET_EMPTY, POSITIVE_SET_SUBSET,
           NEGATIVE_SET_SUBSET, POSITIVE_SET_UNION, NEGATIVE_SET_UNION,
           IMAGE_NUMSEG_IN_EVENTS, POSITIVE_SET_COUNTABLE_UNION, POSITIVE_SET_MONOTONE,
           NOT_POSITIVE_HAS_NEG_INV }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- measure.ml phrases from line 1223 to 1917                              -/
/- ---------------------------------------------------------------------- -/

structure Measure03 where
  -- @@FIELDS
  EXTRACT_POSITIVE_SUBSET : thm
  SUP_POSITIVE_MEASURE_BOUNDED : thm
  HAHN_DECOMPOSITION : thm
  hahn_pos_set : thm
  HAHN_POS_SET_WORKS : thm
  jordan_pos : thm
  jordan_neg : thm
  JORDAN_POS_NONNEG : thm
  JORDAN_NEG_NONNEG : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMeasure03 [HolBase] (D : MeasureDeps) (BMeasure01 : Measure01) (BMeasure02 : Measure02) :
    ExceptT String IO Measure03 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SELECT_CONV, SET_TAC, TAUT,
        new_definition, .. } := D
  let { COUNTABLE_IMAGE, DISJOINT, ELEMENT_LE_SUP, EXTENSION, FORALL_IN_GSPEC,
        IMAGE_CLAUSES, IN_DIFF, IN_ELIM_THM, IN_FROM, IN_IMAGE, IN_INTER, IN_NUMSEG,
        IN_UNIONS, IN_UNIV, LE, LEFT_IMP_EXISTS_THM, LE_0, LE_REFL, LT_CASES,
        MEMBER_NOT_EMPTY, MINIMAL, NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IMP,
        NOT_IN_EMPTY, NOT_LT, NUMSEG_CLAUSES, NUMSEG_SING, NUM_COUNTABLE,
        REALLIM_SEQUENTIALLY, REAL_ARCH_INV, REAL_ARCH_SIMPLE, REAL_LE_INV2,
        REAL_LE_NEG2, REAL_LE_REFL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_INV,
        REAL_NOT_LE, REAL_NOT_LT, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_LT,
        REAL_OF_NUM_SUB, REAL_SERIES_0, REAL_SERIES_LE, REAL_SERIES_TERMS_TOZERO,
        RIGHT_IMP_FORALL_THM, SELECT_AX, SIMPLE_IMAGE, SKOLEM_THM, SUBSET, SUBSET_REFL,
        SUBSET_TRANS, SUP_APPROACH, UNIONS_1, UNIONS_GSPEC, UNIONS_INSERT,
        UNIONS_SUBSET, num_RECURSION, .. } := D.core1
  let { PROB_COMPL_IN_EVENTS, PROB_COUNTABLE_UNION_IN_EVENTS, PROB_DIFF_IN_EVENTS,
        PROB_EVENT_SUBSET, PROB_INTER_IN_EVENTS, .. } := BMeasure01
  let { POSITIVE_SET_COUNTABLE_UNION, POSITIVE_SET_EMPTY, POSITIVE_SET_MONOTONE,
        POSITIVE_SET_UNION, SIGNED_MEASURE_DIFF, SIGNED_MEASURE_EMPTY,
        SIGNED_MEASURE_FINITELY_ADDITIVE, negative_set, positive_set, signed_measure, .. } := BMeasure02
  -- @@SCOPE END

  let EXTRACT_POSITIVE_SUBSET ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r50 ← ARITH_RULE (← q r"~(m = 0) ==> 1 <= m")
    let r51 ← ARITH_RULE (← q r"~(m = 0) ==> 1 <= m")
    let r52 ← ARITH_RULE (← q r"~(m = 0) ==> 1 <= m")
    let r53 ← REAL_ARITH (← q r"&0 < y ==> x <= --y ==> x <= &0")
    let r69 ← TAUT (← q r"~((a /\ ~b) /\ c /\ ~d) <=> a /\ c ==> b \/ d")
    prove
      r"!p:A prob_space mu A.
       signed_measure p mu /\ A IN prob_events p /\ &0 < mu A
       ==> ?B. B IN prob_events p /\ B SUBSET A /\
               positive_set p mu B /\ &0 < mu B"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"positive_set (p:A prob_space) mu (A:A->bool)") THENL [EXISTS_TAC (← q r"A:A->bool") THEN ASM_REWRITE_TAC [SUBSET_REFL] THEN ASM_MESON_TAC [positive_set], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"A:A->bool"), (← q r"\(S:A->bool) (n:num).
         if (?k:num. ?C:A->bool. C IN prob_events (p:A prob_space) /\
             C SUBSET S /\ (mu:(A->bool)->real) C <= --inv(&(k + 1)))
         then S DIFF (@D:A->bool. D IN prob_events p /\ D SUBSET S /\
                      mu D <= --inv(&((minimal)
                        (\k:num. ?E:A->bool. E IN prob_events p /\
                                 E SUBSET S /\ mu E <= --inv(&(k + 1))) + 1)))
         else S")] num_RECURSION) THEN REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"R:num->A->bool") STRIP_ASSUME_TAC) THEN ABBREV_TAC (← q r"hasneg = \S:A->bool.
         ?k:num. ?C:A->bool. C IN prob_events (p:A prob_space) /\
         C SUBSET S /\ (mu:(A->bool)->real) C <= --inv(&(k + 1))") THEN SUBGOAL_THEN (← q r"!n:num. (hasneg:(A->bool)->bool)((R:num->A->bool) n)
       ==> (@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
             (mu:(A->bool)->real) D <= --inv(&((minimal)
               (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                     mu E <= --inv(&(k + 1))) + 1)))
           IN prob_events p /\
           (@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
             mu D <= --inv(&((minimal)
               (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                     mu E <= --inv(&(k + 1))) + 1)))
           SUBSET R n /\
           mu(@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
                mu D <= --inv(&((minimal)
                  (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                        mu E <= --inv(&(k + 1))) + 1)))
           <= --inv(&((minimal)
                (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                      mu E <= --inv(&(k + 1))) + 1))") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "hasneg" THEN REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE (← REWRITE_RULE [] (← SPEC (← q r"\k:num. ?E:A->bool. E IN prob_events (p:A prob_space) /\        E SUBSET (R:num->A->bool) n /\        (mu:(A->bool)->real) E <= --inv(&(k + 1))") MINIMAL)))))))) THEN ANTS_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\D:A->bool. D IN prob_events (p:A prob_space) /\
         D SUBSET (R:num->A->bool) n /\
         (mu:(A->bool)->real) D <= --inv(&((minimal)
           (\k:num. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                 mu E <= --inv(&(k + 1))) + 1))"), (← q r"E:A->bool")] SELECT_AX) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (R:num->A->bool) n IN prob_events p /\ R n SUBSET A") ASSUME_TAC THENL [INDUCT_TAC THENL [ASM_REWRITE_TAC [SUBSET_REFL], ASM_REWRITE_TAC [] THEN COND_CASES_TAC THENL [SUBGOAL_THEN (← q r"hasneg((R:num->A->bool) n):bool") ASSUME_TAC THENL [EXPAND_TAC "hasneg" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_MESON_TAC [], MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"(R:num->A->bool) n") THEN ASM_REWRITE_TAC [] THEN SET_TAC []], ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (R:num->A->bool)(SUC n) SUBSET R n") ASSUME_TAC THENL [GEN_TAC THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REWRITE_TAC [SUBSET_REFL] THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m n:num. m <= n ==> (R:num->A->bool) n SUBSET R m") ASSUME_TAC THENL [GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [LE] THEN DISCH_TAC THEN ASM_REWRITE_TAC [SUBSET_REFL], REWRITE_TAC [LE] THEN STRIP_TAC THENL [ASM_REWRITE_TAC [SUBSET_REFL], MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"(R:num->A->bool) n") THEN ASM_SIMP_TAC []]], ALL_TAC] THEN ABBREV_TAC (← q r"C = \n:num. (R:num->A->bool) n DIFF R(SUC n)") THEN SUBGOAL_THEN (← q r"!n:num. (C:num->A->bool) n IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "C" THEN REWRITE_TAC [] THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i j:num. ~(i = j) ==> DISJOINT ((C:num->A->bool) i) (C j)") ASSUME_TAC THENL [REPEAT GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "C" THEN REWRITE_TAC [] THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, IN_DIFF, NOT_IN_EMPTY] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [r69] THEN STRIP_TAC THEN DISJ_CASES_TAC (← SPECL [(← q r"i:num"), (← q r"j:num")] LT_CASES) THENL [DISJ1_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"SUC i"), (← q r"j:num")])) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ASM SET_TAC []], FIRST_X_ASSUM DISJ_CASES_TAC THENL [DISJ2_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"SUC j"), (← q r"i:num")])) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ASM SET_TAC []], ASM_MESON_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (C:num->A->bool) n SUBSET A") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "C" THEN REWRITE_TAC [] THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"(R:num->A->bool) n") THEN ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. (mu:(A->bool)->real)((C:num->A->bool) n))
        real_sums mu(UNIONS {C n | n IN (:num)})) (from 0)") ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [signed_measure])) THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"C:num->A->bool"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"UC = UNIONS {(C:num->A->bool) n | n IN (:num)}") THEN SUBGOAL_THEN (← q r"(UC:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "UC" THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_GSPEC, IN_UNIV] THEN ASM_REWRITE_TAC [], REWRITE_TAC [SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]], ALL_TAC] THEN SUBGOAL_THEN (← q r"UC SUBSET A:A->bool") ASSUME_TAC THENL [EXPAND_TAC "UC" THEN REWRITE_TAC [UNIONS_SUBSET, FORALL_IN_GSPEC, IN_UNIV] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"A DIFF UC IN prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. A DIFF UC SUBSET (R:num->A->bool) n") ASSUME_TAC THENL [INDUCT_TAC THENL [ASM_REWRITE_TAC [] THEN SET_TAC [], REWRITE_TAC [SUBSET] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [IN_DIFF] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN R(n:num)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET])) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [IN_DIFF], ALL_TAC] THEN ASM_CASES_TAC (← q r"(x:A) IN R(SUC n):A->bool") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"~((x:A) IN UC:A->bool)") THEN REWRITE_TAC [] THEN EXPAND_TAC "UC" THEN REWRITE_TAC [UNIONS_GSPEC, IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"(C:num->A->bool) n = R n DIFF R(SUC n)") SUBST1_TAC THENL [EXPAND_TAC "C" THEN REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [IN_DIFF]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (mu:(A->bool)->real)((C:num->A->bool) n) <= &0") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(C:num->A->bool) n = R n DIFF R(SUC n)") SUBST1_TAC THENL [EXPAND_TAC "C" THEN REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"n:num")) o (checkM (fun th => (do if ← (do let z64 ← (do let z65 ← (pure th); pure (concl z65)); pure (is_forall z64)) then (do let z66 ← (do pure (Prod.snd (← (do let z67 ← (do let z68 ← (pure th); pure (concl z68)); liftExcept (dest_forall z67))))); pure (is_eq z66)) else pure false))))) THEN REWRITE_TAC [] THEN COND_CASES_TAC THENL [DISCH_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN SUBGOAL_THEN (← q r"hasneg((R:num->A->bool) n):bool") ASSUME_TAC THENL [EXPAND_TAC "hasneg" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(R:num->A->bool) n DIFF (R n DIFF (@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
          (mu:(A->bool)->real) D <= --inv(&((minimal)
            (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                  mu E <= --inv(&(k + 1))) + 1)))) =
         R n INTER (@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
          mu D <= --inv(&((minimal)
            (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                  mu E <= --inv(&(k + 1))) + 1)))") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"n:num")) o (checkM (fun th => (do if ← (do let z54 ← (do let z55 ← (pure th); pure (concl z55)); canM (fun z56 => (do let z57 ← (pure z56); find_termM (fun t => (do if ← (do let z58 ← (pure t); pure (is_var z58)) then (do let z61 ← (pure "hasneg"); let z60 ← (do pure (Prod.fst (← (do let z59 ← (pure t); liftExcept (dest_var z59))))); pure (z60 == z61)) else pure false)) z57)) z54) then (do let z62 ← (do let z63 ← (pure th); pure (concl z63)); pure (is_forall z62)) else pure false))))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(R:num->A->bool) n INTER (@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
          (mu:(A->bool)->real) D <= --inv(&((minimal)
            (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                  mu E <= --inv(&(k + 1))) + 1))) =
         (@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
          mu D <= --inv(&((minimal)
            (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                  mu E <= --inv(&(k + 1))) + 1)))") SUBST1_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN FIRST_X_ASSUM MP_TAC THEN MATCH_MP_TAC r53 THEN MATCH_MP_TAC REAL_LT_INV THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, DISCH_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN SUBGOAL_THEN (← q r"(R:num->A->bool) n DIFF R n = {}:A->bool") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [signed_measure])) THEN SIMP_TAC [] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(mu:(A->bool)->real) UC <= &0") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"\n:num. (mu:(A->bool)->real)((C:num->A->bool) n)"), (← q r"\n:num. &0:real"), (← q r"from 0"), (← q r"(mu:(A->bool)->real)(UC:A->bool)"), (← q r"&0:real")] REAL_SERIES_LE) THEN ASM_REWRITE_TAC [REAL_SERIES_0] THEN ANTS_TAC THENL [REWRITE_TAC [IN_FROM] THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"(mu:(A->bool)->real)(A DIFF UC:A->bool) = mu(A:A->bool) - mu(UC:A->bool)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real"), (← q r"A:A->bool"), (← q r"UC:A->bool")] SIGNED_MEASURE_DIFF) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"A DIFF UC:A->bool") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [SET_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ALL_TAC, ASM_REAL_ARITH_TAC] THEN REWRITE_TAC [positive_set] THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"E:A->bool") THEN STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!n:num. (E:A->bool) SUBSET (R:num->A->bool) n") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"A DIFF UC:A->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < --((mu:(A->bool)->real) E)") MP_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(mu:(A->bool)->real) E <= --inv(&m)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. hasneg((R:num->A->bool) n):bool") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "hasneg" THEN REWRITE_TAC [] THEN EXISTS_TAC (← q r"m - 1") THEN EXISTS_TAC (← q r"E:A->bool") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&(m - 1 + 1) = &m") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM REAL_OF_NUM_ADD), (← GSYM REAL_OF_NUM_SUB), r52] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (minimal)(\k. ?D:A->bool. D IN prob_events (p:A prob_space) /\
         D SUBSET (R:num->A->bool) n /\
         (mu:(A->bool)->real) D <= --inv(&(k + 1))) <= m - 1") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE (← REWRITE_RULE [] (← SPEC (← q r"\k:num. ?D:A->bool. D IN prob_events (p:A prob_space) /\        D SUBSET (R:num->A->bool) n /\        (mu:(A->bool)->real) D <= --inv(&(k + 1))") MINIMAL)))))))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"m - 1") THEN EXISTS_TAC (← q r"E:A->bool") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&(m - 1 + 1) = &m") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM REAL_OF_NUM_ADD), (← GSYM REAL_OF_NUM_SUB), r51] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC []], ALL_TAC] THEN STRIP_TAC THEN REWRITE_TAC [(← GSYM NOT_LT)] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m - 1"))) THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"E:A->bool") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&(m - 1 + 1) = &m") SUBST1_TAC THENL [ASM_SIMP_TAC [(← GSYM REAL_OF_NUM_ADD), (← GSYM REAL_OF_NUM_SUB), r50] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (mu:(A->bool)->real)((C:num->A->bool) n) <= --inv(&m)") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(C:num->A->bool) n = R n DIFF R(SUC n)") SUBST1_TAC THENL [EXPAND_TAC "C" THEN REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"n:num")) o (checkM (fun th => (do if ← (do let z45 ← (do let z46 ← (pure th); pure (concl z46)); pure (is_forall z45)) then (do let z47 ← (do pure (Prod.snd (← (do let z48 ← (do let z49 ← (pure th); pure (concl z49)); liftExcept (dest_forall z48))))); pure (is_eq z47)) else pure false))))) THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"?k:num. ?C:A->bool. C IN prob_events (p:A prob_space) /\
        C SUBSET (R:num->A->bool) n /\
        (mu:(A->bool)->real) C <= --inv(&(k + 1))") (fun th => REWRITE_TAC [th]) THENL [FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"n:num")) o (checkM (fun th => (do let z37 ← (do let z38 ← (pure th); pure (concl z38)); canM (fun z39 => (do let z40 ← (pure z39); find_termM (fun t => (do if ← (do let z41 ← (pure t); pure (is_var z41)) then (do let z44 ← (pure "hasneg"); let z43 ← (do pure (Prod.fst (← (do let z42 ← (pure t); liftExcept (dest_var z42))))); pure (z43 == z44)) else pure false)) z40)) z37))))) THEN EXPAND_TAC "hasneg" THEN REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"n:num")) o (checkM (fun th => (do if ← (do let z27 ← (do let z28 ← (pure th); pure (concl z28)); canM (fun z29 => (do let z30 ← (pure z29); find_termM (fun t => (do if ← (do let z31 ← (pure t); pure (is_var z31)) then (do let z34 ← (pure "hasneg"); let z33 ← (do pure (Prod.fst (← (do let z32 ← (pure t); liftExcept (dest_var z32))))); pure (z33 == z34)) else pure false)) z30)) z27) then (do let z35 ← (do let z36 ← (pure th); pure (concl z36)); pure (is_forall z35)) else pure false))))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(R:num->A->bool) n DIFF (R n DIFF (@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
         (mu:(A->bool)->real) D <= --inv(&((minimal)
           (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                 mu E <= --inv(&(k + 1))) + 1)))) =
        (@D:A->bool. D IN prob_events p /\ D SUBSET R n /\
         mu D <= --inv(&((minimal)
           (\k. ?E:A->bool. E IN prob_events p /\ E SUBSET R n /\
                 mu E <= --inv(&(k + 1))) + 1)))") SUBST1_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"--inv(&((minimal)
       (\k. ?E:A->bool. E IN prob_events (p:A prob_space) /\ E SUBSET
         (R:num->A->bool) n /\
         (mu:(A->bool)->real) E <= --inv(&(k + 1))) + 1))") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"n:num")) o (checkM (fun th => (do if ← (do let z17 ← (do let z18 ← (pure th); pure (concl z18)); canM (fun z19 => (do let z20 ← (pure z19); find_termM (fun t => (do if ← (do let z21 ← (pure t); pure (is_var z21)) then (do let z24 ← (pure "hasneg"); let z23 ← (do pure (Prod.fst (← (do let z22 ← (pure t); liftExcept (dest_var z22))))); pure (z23 == z24)) else pure false)) z20)) z17) then (do let z25 ← (do let z26 ← (pure th); pure (concl z26)); pure (is_forall z25)) else pure false))))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_LE_NEG2] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_OF_NUM_LE] THEN FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"n:num")) o (checkM (fun th => (do let z9 ← (do let z10 ← (pure th); pure (concl z10)); canM (fun z11 => (do let z12 ← (pure z11); find_termM (fun t => (do if ← (do let z13 ← (pure t); pure (is_const z13)) then (do let z16 ← (pure "minimal"); let z15 ← (do pure (Prod.fst (← (do let z14 ← (pure t); liftExcept (dest_const z14))))); pure (z15 == z16)) else pure false)) z12)) z9))))) THEN UNDISCH_TAC (← q r"~(m = 0)") THEN ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n:num. (mu:(A->bool)->real)((C:num->A->bool) n)) ---> &0)
                  sequentially") MP_TAC THENL [MATCH_MP_TAC REAL_SERIES_TERMS_TOZERO THEN ASM_MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"inv(&m)"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") (MP_TAC o (SPEC (← q r"N:num")))) THEN REWRITE_TAC [LE_REFL] THEN FIRST_X_ASSUM (MP_TAC o ((SPEC (← q r"N:num")) o (checkM (fun th => (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); canM (fun z3 => (do let z4 ← (pure z3); find_termM (fun t => (do if ← (do let z5 ← (pure t); pure (is_var z5)) then (do let z8 ← (pure "m"); let z7 ← (do pure (Prod.fst (← (do let z6 ← (pure t); liftExcept (dest_var z6))))); pure (z7 == z8)) else pure false)) z4)) z1))))) THEN REAL_ARITH_TAC)

  let SUP_POSITIVE_MEASURE_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"(~p ==> F) ==> p")
    prove
      r"!p:A prob_space mu. signed_measure p mu
       ==> ?B. !E:A->bool. positive_set p mu E ==> mu E <= B"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r1 THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IMP, REAL_NOT_LE])) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!n:num. ?E:A->bool. positive_set (p:A prob_space) mu E /\
      &n < mu E") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [SKOLEM_THM])) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"E:num->A->bool")) THEN ABBREV_TAC (← q r"P = UNIONS {(E:num->A->bool) n | n IN (:num)}") THEN SUBGOAL_THEN (← q r"positive_set (p:A prob_space) mu P") ASSUME_TAC THENL [EXPAND_TAC "P" THEN MATCH_MP_TAC POSITIVE_SET_COUNTABLE_UNION THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (mu:(A->bool)->real)((E:num->A->bool) n) <=
      mu(P:A->bool)") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real"), (← q r"P:A->bool"), (← q r"(E:num->A->bool) n")] POSITIVE_SET_MONOTONE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [positive_set], EXPAND_TAC "P" THEN REWRITE_TAC [SUBSET, UNIONS_GSPEC, IN_UNIV, IN_ELIM_THM] THEN MESON_TAC []], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. &n < (mu:(A->bool)->real)(P:A->bool)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"(mu:(A->bool)->real)((E:num->A->bool) n)") THEN CONJ_TAC THENL [ASM_MESON_TAC [], ASM_MESON_TAC []], ALL_TAC] THEN MP_TAC (← SPEC (← q r"(mu:(A->bool)->real)(P:A->bool)") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN UNDISCH_TAC (← q r"(mu:(A->bool)->real)(P:A->bool) <= &N") THEN REAL_ARITH_TAC)

  let HAHN_DECOMPOSITION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r9 ← REAL_ARITH (← q r"x <= &0 <=> ~(&0 < x)")
    let r10 ← REAL_ARITH (← q r"a <= b /\ b <= a ==> a = b")
    let r11 ← REAL_ARITH (← q r"s - x < s <=> &0 < x")
    prove
      r"!p:A prob_space mu.
       signed_measure p mu
       ==> ?P N. positive_set p mu P /\ negative_set p mu N /\
                 DISJOINT P N /\ P UNION N = prob_carrier p"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"s = sup {mu(E:A->bool) | E | positive_set (p:A prob_space) mu E}") THEN SUBGOAL_THEN (← q r"~({mu(E:A->bool) | E | positive_set (p:A prob_space) mu E} = {})") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"&0") THEN EXISTS_TAC (← q r"{}:A->bool") THEN ASM_MESON_TAC [POSITIVE_SET_EMPTY, SIGNED_MEASURE_EMPTY], ALL_TAC] THEN SUBGOAL_THEN (← q r"?B. !x:real. x IN {mu(E:A->bool) | E | positive_set (p:A prob_space) mu E}
      ==> x <= B") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real")] SUP_POSITIVE_MEASURE_BOUNDED) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:real")) THEN EXISTS_TAC (← q r"B:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!E:A->bool. positive_set (p:A prob_space) mu E ==> mu E <= s") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "s" THEN MATCH_MP_TAC (← REWRITE_RULE [RIGHT_IMP_FORALL_THM] ELEMENT_LE_SUP) THEN CONJ_TAC THENL [ASM_MESON_TAC [IN_ELIM_THM], REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= s") ASSUME_TAC THENL [ASM_MESON_TAC [POSITIVE_SET_EMPTY, SIGNED_MEASURE_EMPTY, REAL_LE_TRANS, REAL_LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. ?E:A->bool. positive_set (p:A prob_space) mu E /\
        s - inv(&(n + 1)) < mu E") MP_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"{mu(E:A->bool) | E | positive_set (p:A prob_space) mu E}"), (← q r"s - inv(&(n + 1))")] SUP_APPROACH) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [SUBGOAL_THEN (← q r"s - inv(&(n + 1)) < s") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [r11] THEN MATCH_MP_TAC REAL_LT_INV THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC (← q r"E:num->A->bool") THEN DISCH_TAC THEN ABBREV_TAC (← q r"Pn = \n:num. UNIONS(IMAGE (E:num->A->bool) (0..n))") THEN SUBGOAL_THEN (← q r"!n:num. positive_set (p:A prob_space) mu ((Pn:num->A->bool) n)") ASSUME_TAC THENL [INDUCT_TAC THENL [EXPAND_TAC "Pn" THEN REWRITE_TAC [NUMSEG_SING, IMAGE_CLAUSES] THEN REWRITE_TAC [UNIONS_1] THEN ASM_MESON_TAC [], ALL_TAC] THEN EXPAND_TAC "Pn" THEN SIMP_TAC [NUMSEG_CLAUSES, LE_0] THEN REWRITE_TAC [IMAGE_CLAUSES, UNIONS_INSERT] THEN MATCH_MP_TAC POSITIVE_SET_UNION THEN SUBGOAL_THEN (← q r"UNIONS(IMAGE (E:num->A->bool) (0..n)) = (Pn:num->A->bool) n") SUBST1_TAC THENL [EXPAND_TAC "Pn" THEN REWRITE_TAC [], ALL_TAC] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(Pn:num->A->bool) n | n IN (:num)} =
       UNIONS {(E:num->A->bool) n | n IN (:num)}") ASSUME_TAC THENL [EXPAND_TAC "Pn" THEN REWRITE_TAC [UNIONS_GSPEC, IN_UNIV] THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [IN_ELIM_THM] THEN REWRITE_TAC [IN_UNIONS, IN_IMAGE, IN_NUMSEG] THEN MESON_TAC [LE_REFL, LE_0], ALL_TAC] THEN ABBREV_TAC (← q r"P = UNIONS {(E:num->A->bool) n | n IN (:num)}") THEN SUBGOAL_THEN (← q r"positive_set (p:A prob_space) mu P") ASSUME_TAC THENL [EXPAND_TAC "P" THEN SUBGOAL_THEN (← q r"UNIONS {(E:num->A->bool) n | n IN (:num)} =
       UNIONS {(Pn:num->A->bool) n | n IN (:num)}") SUBST1_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC POSITIVE_SET_COUNTABLE_UNION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(mu:(A->bool)->real) P = s") ASSUME_TAC THENL [MATCH_MP_TAC r10 THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!n:num. (mu:(A->bool)->real)((E:num->A->bool) n) <= mu(P:A->bool)") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real"), (← q r"P:A->bool"), (← q r"(E:num->A->bool) n")] POSITIVE_SET_MONOTONE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [positive_set], EXPAND_TAC "P" THEN REWRITE_TAC [SUBSET, UNIONS_GSPEC, IN_UNIV, IN_ELIM_THM] THEN MESON_TAC []], REAL_ARITH_TAC], ALL_TAC] THEN MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE (← SPEC (← q r"s - (mu:(A->bool)->real)(P:A->bool)") REAL_ARCH_INV))))))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"(mu:(A->bool)->real)(P:A->bool) < s") THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"inv(&(N + 1)) <= inv(&N)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN UNDISCH_TAC (← q r"~(N = 0)") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"s - inv(&(N + 1)) < (mu:(A->bool)->real)((E:num->A->bool) N)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN UNDISCH_TAC (← q r"s - inv(&(N + 1)) < (mu:(A->bool)->real)((E:num->A->bool) N)") THEN UNDISCH_TAC (← q r"inv(&(N + 1)) <= inv(&N)") THEN UNDISCH_TAC (← q r"inv(&N) < s - (mu:(A->bool)->real)(P:A->bool)") THEN REAL_ARITH_TAC, ALL_TAC] THEN EXISTS_TAC (← q r"P:A->bool") THEN EXISTS_TAC (← q r"prob_carrier (p:A prob_space) DIFF P") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"P:A->bool IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [positive_set], ALL_TAC] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [negative_set] THEN CONJ_TAC THENL [ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS], ALL_TAC] THEN X_GEN_TAC (← q r"B:A->bool") THEN STRIP_TAC THEN REWRITE_TAC [r9] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real"), (← q r"B:A->bool")] EXTRACT_POSITIVE_SUBSET) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"Q:A->bool") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"positive_set (p:A prob_space) mu (P UNION Q)") ASSUME_TAC THENL [MATCH_MP_TAC POSITIVE_SET_UNION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT P (Q:A->bool)") ASSUME_TAC THENL [REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY] THEN ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(mu:(A->bool)->real)(P UNION Q) = mu P + mu Q") ASSUME_TAC THENL [MATCH_MP_TAC SIGNED_MEASURE_FINITELY_ADDITIVE THEN ASM_MESON_TAC [positive_set], ALL_TAC] THEN SUBGOAL_THEN (← q r"(mu:(A->bool)->real)(P UNION Q) <= s") MP_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (checkM (fun th => (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); canM (fun z3 => (do let z4 ← (pure z3); find_termM (fun t => (do if ← (do let z5 ← (pure t); pure (is_var z5)) then (do let z8 ← (pure "s"); let z7 ← (do pure (Prod.fst (← (do let z6 ← (pure t); liftExcept (dest_var z6))))); pure (z7 == z8)) else pure false)) z4)) z1)))) THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"(mu:(A->bool)->real)(P UNION Q:A->bool) = mu P + mu Q") THEN UNDISCH_TAC (← q r"(mu:(A->bool)->real)(P:A->bool) = s") THEN UNDISCH_TAC (← q r"&0 < (mu:(A->bool)->real)(Q:A->bool)") THEN REAL_ARITH_TAC], REWRITE_TAC [DISJOINT] THEN SET_TAC [], SUBGOAL_THEN (← q r"(P:A->bool) SUBSET prob_carrier p") MP_TAC THENL [ASM_MESON_TAC [PROB_EVENT_SUBSET], SET_TAC []]])

  let hahn_pos_set ← new_definition
    r"hahn_pos_set (p:A prob_space) (mu:(A->bool)->real) =
   @P. positive_set p mu P /\
       negative_set p mu (prob_carrier p DIFF P) /\
       P SUBSET prob_carrier p"

  let HAHN_POS_SET_WORKS ← prove
    r"!p:A prob_space mu. signed_measure p mu
     ==> positive_set p mu (hahn_pos_set p mu) /\
         negative_set p mu (prob_carrier p DIFF hahn_pos_set p mu) /\
         hahn_pos_set p mu SUBSET prob_carrier p"
    (GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [hahn_pos_set] THEN CONV_TAC SELECT_CONV THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real")] HAHN_DECOMPOSITION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"P:A->bool") (X_CHOOSE_THEN (← q r"N:A->bool") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"P:A->bool") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) DIFF P = N:A->bool") SUBST1_TAC THENL [ASM SET_TAC [], ASM_REWRITE_TAC []], ASM_MESON_TAC [positive_set, PROB_EVENT_SUBSET]])

  let jordan_pos ← new_definition
    r"jordan_pos (p:A prob_space) (mu:(A->bool)->real) (A:A->bool) =
   mu(A INTER hahn_pos_set p mu)"

  let jordan_neg ← new_definition
    r"jordan_neg (p:A prob_space) (mu:(A->bool)->real) (A:A->bool) =
   --(mu(A INTER (prob_carrier p DIFF hahn_pos_set p mu)))"

  let JORDAN_POS_NONNEG ← prove
    r"!p:A prob_space mu A.
     signed_measure p mu /\ A IN prob_events p
     ==> &0 <= jordan_pos p mu A"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [jordan_pos] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real")] HAHN_POS_SET_WORKS) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [positive_set] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS] THEN SET_TAC [])

  let JORDAN_NEG_NONNEG ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= --x <=> x <= &0")
    prove
      r"!p:A prob_space mu A.
       signed_measure p mu /\ A IN prob_events p
       ==> &0 <= jordan_neg p mu A"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [jordan_neg] THEN REWRITE_TAC [r1] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real")] HAHN_POS_SET_WORKS) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [negative_set] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS, PROB_COMPL_IN_EVENTS] THEN SET_TAC [])

  -- @@RETURN BEGIN
  return { EXTRACT_POSITIVE_SUBSET, SUP_POSITIVE_MEASURE_BOUNDED, HAHN_DECOMPOSITION,
           hahn_pos_set, HAHN_POS_SET_WORKS, jordan_pos, jordan_neg, JORDAN_POS_NONNEG,
           JORDAN_NEG_NONNEG }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- measure.ml phrases from line 1931 to 2118                              -/
/- ---------------------------------------------------------------------- -/

structure Measure04 where
  -- @@FIELDS
  JORDAN_DECOMPOSITION : thm
  absolutely_continuous : thm
  ABSOLUTELY_CONTINUOUS_SUBSET : thm
  ABSOLUTELY_CONTINUOUS_JORDAN : thm
  JORDAN_POS_SIGNED_MEASURE : thm
  JORDAN_NEG_SIGNED_MEASURE : thm
  JORDAN_POS_ABSOLUTELY_CONTINUOUS : thm
  JORDAN_NEG_ABSOLUTELY_CONTINUOUS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMeasure04 [HolBase] (D : MeasureDeps) (BMeasure01 : Measure01) (BMeasure02 : Measure02) (BMeasure03 : Measure03) :
    ExceptT String IO Measure04 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, new_definition, .. } := D
  let { DISJOINT, INTER_EMPTY, IN_ELIM_THM, IN_INTER, IN_UNIV, REALLIM_NEG, REAL_NEG_0,
        REAL_SUB_RNEG, SUM_NEG, UNIONS_GSPEC, real_sums, .. } := D.core1
  let { PROB_EVENT_SUBSET, PROB_INTER_IN_EVENTS, PROB_MONO, PROB_POSITIVE, .. } := BMeasure01
  let { SIGNED_MEASURE_FINITELY_ADDITIVE, negative_set, positive_set, signed_measure, .. } := BMeasure02
  let { HAHN_POS_SET_WORKS, jordan_neg, jordan_pos, .. } := BMeasure03
  -- @@SCOPE END

  let JORDAN_DECOMPOSITION ← prove
    r"!p:A prob_space mu A.
     signed_measure p mu /\ A IN prob_events p
     ==> mu A = jordan_pos p mu A - jordan_neg p mu A"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [jordan_pos, jordan_neg, REAL_SUB_RNEG] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real")] HAHN_POS_SET_WORKS) THEN ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"P = hahn_pos_set (p:A prob_space) mu") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(P:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [positive_set], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) DIFF P IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [negative_set], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) = (A INTER P) UNION (A INTER (prob_carrier p DIFF P))") (fun th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) THENL [SUBGOAL_THEN (← q r"(A:A->bool) SUBSET prob_carrier p") MP_TAC THENL [ASM_MESON_TAC [PROB_EVENT_SUBSET], SET_TAC []], ALL_TAC] THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space")] SIGNED_MEASURE_FINITELY_ADDITIVE) THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], REWRITE_TAC [DISJOINT] THEN SET_TAC []])

  let absolutely_continuous ← new_definition
    r"absolutely_continuous (p:A prob_space) (mu:(A->bool)->real) <=>
   signed_measure p mu /\
   (!A. A IN prob_events p /\ prob p A = &0 ==> mu A = &0)"

  let ABSOLUTELY_CONTINUOUS_SUBSET ← prove
    r"!p:A prob_space mu A.
     absolutely_continuous p mu /\ A IN prob_events p /\ prob p A = &0
     ==> !B. B IN prob_events p /\ B SUBSET A ==> mu B = &0"
    (REWRITE_TAC [absolutely_continuous] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&0 <= prob (p:A prob_space) B") MP_TAC THENL [ASM_MESON_TAC [PROB_POSITIVE], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) B <= prob p A") MP_TAC THENL [MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"prob (p:A prob_space) A = &0") THEN REAL_ARITH_TAC)

  let ABSOLUTELY_CONTINUOUS_JORDAN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"--x = &0 <=> x = &0")
    prove
      r"!p:A prob_space mu A.
       absolutely_continuous p mu /\ A IN prob_events p /\ prob p A = &0
       ==> jordan_pos p mu A = &0 /\ jordan_neg p mu A = &0"
      (REWRITE_TAC [absolutely_continuous] THEN REPEAT STRIP_TAC THENL [REWRITE_TAC [jordan_pos] THEN SUBGOAL_THEN (← q r"(mu:(A->bool)->real)(A INTER hahn_pos_set p mu) = &0") (fun th => REWRITE_TAC [th]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real")] HAHN_POS_SET_WORKS) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) INTER hahn_pos_set p mu IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_MESON_TAC [positive_set], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= prob (p:A prob_space) (A INTER hahn_pos_set p mu)") MP_TAC THENL [ASM_MESON_TAC [PROB_POSITIVE], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (A INTER hahn_pos_set p mu) <= prob p A") MP_TAC THENL [MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"prob (p:A prob_space) A = &0") THEN REAL_ARITH_TAC, REWRITE_TAC [jordan_neg] THEN REWRITE_TAC [r1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"mu:(A->bool)->real")] HAHN_POS_SET_WORKS) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) INTER (prob_carrier p DIFF hahn_pos_set p mu)
        IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_MESON_TAC [negative_set], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= prob (p:A prob_space)
         (A INTER (prob_carrier p DIFF hahn_pos_set p mu))") MP_TAC THENL [ASM_MESON_TAC [PROB_POSITIVE], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space)
         (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= prob p A") MP_TAC THENL [MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"prob (p:A prob_space) A = &0") THEN REAL_ARITH_TAC])

  let JORDAN_POS_SIGNED_MEASURE ← prove
    r"!p:A prob_space mu. signed_measure p mu
     ==> signed_measure p (jordan_pos p mu)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [signed_measure, jordan_pos] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"{} INTER hahn_pos_set (p:A prob_space) mu = {}:A->bool") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN ASM_MESON_TAC [signed_measure], ALL_TAC] THEN X_GEN_TAC (← q r"A:num->A->bool") THEN STRIP_TAC THEN ABBREV_TAC (← q r"H = hahn_pos_set (p:A prob_space) mu") THEN SUBGOAL_THEN (← q r"H:A->bool IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "H" THEN ASM_MESON_TAC [HAHN_POS_SET_WORKS, positive_set], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(A:num->A->bool) n | n IN (:num)} INTER H =
    UNIONS {A n INTER H | n IN (:num)}:A->bool") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_GSPEC, IN_ELIM_THM, IN_INTER, IN_UNIV] THEN SET_TAC [], ALL_TAC] THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [signed_measure])) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (SPEC (← q r"\n:num. (A:num->A->bool) n INTER H")))) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"i:num"), (← q r"j:num")])) THEN ASM_REWRITE_TAC [DISJOINT] THEN SET_TAC []], REWRITE_TAC []])

  let JORDAN_NEG_SIGNED_MEASURE ← prove
    r"!p:A prob_space mu. signed_measure p mu
     ==> signed_measure p (jordan_neg p mu)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [signed_measure, jordan_neg] THEN CONJ_TAC THENL [REWRITE_TAC [INTER_EMPTY, REAL_NEG_0] THEN SUBGOAL_THEN (← q r"(mu:(A->bool)->real) {} = &0") SUBST1_TAC THENL [ASM_MESON_TAC [signed_measure], REWRITE_TAC [REAL_NEG_0]], ALL_TAC] THEN X_GEN_TAC (← q r"A:num->A->bool") THEN STRIP_TAC THEN ABBREV_TAC (← q r"N = prob_carrier (p:A prob_space) DIFF hahn_pos_set p mu") THEN SUBGOAL_THEN (← q r"N:A->bool IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "N" THEN ASM_MESON_TAC [HAHN_POS_SET_WORKS, negative_set], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(A:num->A->bool) n | n IN (:num)} INTER N =
    UNIONS {A n INTER N | n IN (:num)}:A->bool") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_GSPEC, IN_ELIM_THM, IN_INTER, IN_UNIV] THEN SET_TAC [], ALL_TAC] THEN REWRITE_TAC [real_sums, SUM_NEG] THEN MATCH_MP_TAC REALLIM_NEG THEN REWRITE_TAC [(← GSYM real_sums)] THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [signed_measure])) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (SPEC (← q r"\n:num. (A:num->A->bool) n INTER N")))) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"i:num"), (← q r"j:num")])) THEN ASM_REWRITE_TAC [DISJOINT] THEN SET_TAC []], REWRITE_TAC []])

  let JORDAN_POS_ABSOLUTELY_CONTINUOUS ← prove
    r"!p:A prob_space mu.
     absolutely_continuous p mu
     ==> absolutely_continuous p (jordan_pos p mu)"
    (REWRITE_TAC [absolutely_continuous] THEN REPEAT STRIP_TAC THENL [ASM_MESON_TAC [JORDAN_POS_SIGNED_MEASURE], REWRITE_TAC [jordan_pos] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) INTER hahn_pos_set p mu IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_MESON_TAC [HAHN_POS_SET_WORKS, positive_set], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= prob (p:A prob_space)
     (A INTER hahn_pos_set p mu)") MP_TAC THENL [ASM_MESON_TAC [PROB_POSITIVE], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (A INTER hahn_pos_set p mu)
     <= prob p A") MP_TAC THENL [MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"prob (p:A prob_space) A = &0") THEN REAL_ARITH_TAC])

  let JORDAN_NEG_ABSOLUTELY_CONTINUOUS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"--x = &0 <=> x = &0")
    prove
      r"!p:A prob_space mu.
       absolutely_continuous p mu
       ==> absolutely_continuous p (jordan_neg p mu)"
      (REWRITE_TAC [absolutely_continuous] THEN REPEAT STRIP_TAC THENL [ASM_MESON_TAC [JORDAN_NEG_SIGNED_MEASURE], REWRITE_TAC [jordan_neg, r1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) INTER (prob_carrier p DIFF hahn_pos_set p mu)
       IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_MESON_TAC [HAHN_POS_SET_WORKS, negative_set], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= prob (p:A prob_space)
       (A INTER (prob_carrier p DIFF hahn_pos_set p mu))") MP_TAC THENL [ASM_MESON_TAC [PROB_POSITIVE], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space)
       (A INTER (prob_carrier p DIFF hahn_pos_set p mu)) <= prob p A") MP_TAC THENL [MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"prob (p:A prob_space) A = &0") THEN REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { JORDAN_DECOMPOSITION, absolutely_continuous, ABSOLUTELY_CONTINUOUS_SUBSET,
           ABSOLUTELY_CONTINUOUS_JORDAN, JORDAN_POS_SIGNED_MEASURE,
           JORDAN_NEG_SIGNED_MEASURE, JORDAN_POS_ABSOLUTELY_CONTINUOUS,
           JORDAN_NEG_ABSOLUTELY_CONTINUOUS }
  -- @@RETURN END

end HolProbability.Measure

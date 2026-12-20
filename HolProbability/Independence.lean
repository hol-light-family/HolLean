/- ========================================================================= -/
/- Independence of events and random variables; Borel-Cantelli lemmas.     -/
/- ========================================================================= -/
/- File: HolProbability/Independence.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Probability/independence.ml` (18bf208), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/prob/ml2lean.py (disclosed; the user agreed to a converter for Probability/,
  2026-12-20) and checked against the .ml (quotations and tokens) and by
  tools/probindependencediff; the rest is by hand.  Its `needs` closure is
  100/inclusion_exclusion.ml, Library/wo.ml, Library/card.ml, Library/binomial.ml, Library/frag.ml, Library/prime.ml, Library/grouptheory.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Library/iter.ml, Multivariate/metric.ml, Multivariate/homology.ml, Library/matroids.ml, Multivariate/vectors.ml, Library/permutations.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Probability/measure.ml, Probability/random_variables.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionProbability.Independence fills them).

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
import HolProbability.Measure
import HolProbability.RandomVariables

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolProbability.Prelude
open HolProbability.Measure
open HolProbability.RandomVariables

namespace HolProbability.Independence

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES CONVERGENT_REAL_BOUNDED_MONOTONE COUNTABLE_IMAGE COUNTABLE_SUBSET
   COUNTABLE_SUBSET_NUM EQ_SYM_EQ EVENTUALLY_SEQUENTIALLY EXP_LOG EXTENSION
   FINITE_IMAGE FINITE_IMP_COUNTABLE FINITE_INSERT FINITE_NUMSEG FINITE_SING
   FORALL_IN_GSPEC FORALL_IN_IMAGE FROM_INTER_NUMSEG FUN_EQ_THM GE IMAGE_CLAUSES
   IMAGE_EQ_EMPTY IMAGE_SUBSET INTERS_1 INTERS_INSERT INTER_COMM INTER_EMPTY
   INTER_SUBSET IN_DIFF IN_ELIM_THM IN_FROM IN_IMAGE IN_INSERT IN_INTERS
   IN_NUMSEG IN_SING IN_UNIONS IN_UNIV LE_0 LE_REFL LE_TRANS LT_0
   MEMBER_NOT_EMPTY NOT_EXISTS_THM NOT_INSERT_EMPTY NOT_LT NUMSEG_CLAUSES
   NUMSEG_EMPTY NUMSEG_SING NUM_COUNTABLE PROB_ADDITIVE PROB_CARRIER_IN_EVENTS
   PROB_COMPL PROB_COMPL_IN_EVENTS PROB_CONTINUITY_FROM_ABOVE
   PROB_CONTINUITY_FROM_BELOW PROB_COUNTABLE_INTERS_IN_EVENTS
   PROB_COUNTABLE_UNION_IN_EVENTS PROB_DIFF PROB_DIFF_IN_EVENTS PROB_EMPTY
   PROB_EMPTY_IN_EVENTS PROB_EVENT_SUBSET PROB_FINITE_INDEXED_UNION_IN_EVENTS
   PROB_FINITE_SUBADDITIVE PROB_INDEXED_UNION_IN_EVENTS PROB_INTER_IN_EVENTS
   PROB_LE_1 PROB_MONO PROB_POSITIVE PROB_SPACE PRODUCT_CLAUSES
   PRODUCT_CLAUSES_NUMSEG PRODUCT_LE_NUMSEG PRODUCT_POS_LE_NUMSEG PRODUCT_SING
   PRODUCT_SING_NUMSEG REALLIM_CONST REALLIM_SEQUENTIALLY REALLIM_SUB
   REALLIM_UBOUND REALLIM_UNIQUE REAL_DIV_REFL REAL_DIV_RMUL REAL_EXP_LE_X
   REAL_EXP_MONO_LT REAL_EXP_SUM REAL_INFSUM_0 REAL_INFSUM_UNIQUE REAL_LET_TRANS
   REAL_LE_ANTISYM REAL_LE_TRANS REAL_LT_IMP_NZ REAL_MUL_ASSOC REAL_MUL_LID
   REAL_MUL_LZERO REAL_MUL_RID REAL_MUL_RINV REAL_MUL_SYM REAL_NOT_LE
   REAL_NOT_LT REAL_PARTIAL_SUMS_LE_INFSUM REAL_SERIES_FROM REAL_SUB_RDISTRIB
   REAL_SUB_RZERO REAL_SUMMABLE_0 REAL_SUMMABLE_FROM_ELSEWHERE REAL_SUMS_INFSUM
   REAL_SUMS_OFFSET REAL_SUMS_REINDEX SIMPLE_IMAGE SIMPLE_IMAGE_GEN SUBSET
   SUBSET_NUMSEG SUBSET_UNIONS SUC_SUB1 SUM_CLAUSES_NUMSEG SUM_COMBINE_R SUM_NEG
   SUM_POS_LE_NUMSEG SUM_SUBSET_SIMPLE TRIVIAL_LIMIT_SEQUENTIALLY UNIONS_GSPEC
   UNIONS_IMAGE UNIV_NOT_EMPTY cond_prob real_abs real_bounded real_div
   real_summable real_sums : thm)
  deriving Inhabited

/-- What independence.ml uses from Session besides theorems. -/
structure IndependenceDeps where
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
/- independence.ml phrases from line 9 to 598                             -/
/- ---------------------------------------------------------------------- -/

structure Independence01 where
  -- @@FIELDS
  indep_events : thm
  INDEP_EVENTS_SYM : thm
  INDEP_EVENTS_EMPTY : thm
  INDEP_EVENTS_SPACE : thm
  INDEP_EVENTS_COMPL : thm
  INDEP_EVENTS_COMPL_BOTH : thm
  INDEP_EVENTS_PROB_ZERO : thm
  INDEP_EVENTS_PROB_ONE : thm
  limsup_events : thm
  LIMSUP_EVENTS_ALT : thm
  COND_PROB_SELF : thm
  COND_PROB_INTER : thm
  INDEP_EVENTS_COND_PROB : thm
  LIMSUP_EVENTS_IN_EVENTS : thm
  LIMSUP_SUBSET_TAIL : thm
  TAIL_UNION_DECREASING : thm
  COUNTABLE_GSPEC_NUM : thm
  TAIL_UNION_IN_EVENTS : thm
  UNIONS_IMAGE_NUMSEG_FULL : thm
  PROB_FINITE_SUBADDITIVE' : thm
  PROB_CONTINUITY_FROM_BELOW' : thm
  FINITE_UNION_CONVERGENCE : thm
  FINITE_UNION_BOUNDED_BY_INFSUM : thm
  PROB_COUNTABLE_SUBADDITIVE_INDEXED : thm
  PROB_COUNTABLE_UNION_ZERO : thm
  PROB_COUNTABLE_INTER_ONE : thm
  REAL_LE_SEQUENTIALLY : thm
  UNIONS_GEQ_SHIFT : thm
  PROB_TAIL_SUBADDITIVE : thm
  TAIL_INFSUM_TENDS_TO_ZERO : thm
  FIRST_BOREL_CANTELLI : thm
  indep_events_seq : thm
  INTERS_IMAGE_NUMSEG_SUC : thm
  INDEP_COMPL_SINGLE_INTER : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupIndependence01 [HolBase] (D : IndependenceDeps) :
    ExceptT String IO Independence01 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, SET_TAC, new_definition, .. } := D
  let { ADD_CLAUSES, COUNTABLE_IMAGE, COUNTABLE_SUBSET, COUNTABLE_SUBSET_NUM,
        EQ_SYM_EQ, EVENTUALLY_SEQUENTIALLY, EXTENSION, FINITE_IMAGE,
        FINITE_IMP_COUNTABLE, FINITE_INSERT, FORALL_IN_GSPEC, FORALL_IN_IMAGE,
        FROM_INTER_NUMSEG, FUN_EQ_THM, GE, IMAGE_CLAUSES, IMAGE_EQ_EMPTY, IMAGE_SUBSET,
        INTERS_INSERT, INTER_COMM, INTER_EMPTY, INTER_SUBSET, IN_DIFF, IN_ELIM_THM,
        IN_FROM, IN_IMAGE, IN_INTERS, IN_NUMSEG, IN_UNIONS, IN_UNIV, LE_0, LE_REFL,
        LT_0, MEMBER_NOT_EMPTY, NOT_INSERT_EMPTY, NUMSEG_CLAUSES, NUM_COUNTABLE,
        PROB_ADDITIVE, PROB_CARRIER_IN_EVENTS, PROB_COMPL, PROB_COMPL_IN_EVENTS,
        PROB_CONTINUITY_FROM_BELOW, PROB_COUNTABLE_INTERS_IN_EVENTS,
        PROB_COUNTABLE_UNION_IN_EVENTS, PROB_DIFF, PROB_DIFF_IN_EVENTS, PROB_EMPTY,
        PROB_EMPTY_IN_EVENTS, PROB_EVENT_SUBSET, PROB_FINITE_INDEXED_UNION_IN_EVENTS,
        PROB_FINITE_SUBADDITIVE, PROB_INDEXED_UNION_IN_EVENTS, PROB_INTER_IN_EVENTS,
        PROB_MONO, PROB_POSITIVE, PROB_SPACE, PRODUCT_CLAUSES, REALLIM_CONST,
        REALLIM_SEQUENTIALLY, REALLIM_SUB, REALLIM_UBOUND, REAL_DIV_REFL,
        REAL_DIV_RMUL, REAL_INFSUM_0, REAL_INFSUM_UNIQUE, REAL_LE_ANTISYM,
        REAL_LE_TRANS, REAL_LT_IMP_NZ, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LZERO,
        REAL_MUL_RID, REAL_MUL_RINV, REAL_MUL_SYM, REAL_NOT_LT,
        REAL_PARTIAL_SUMS_LE_INFSUM, REAL_SERIES_FROM, REAL_SUB_RDISTRIB,
        REAL_SUMMABLE_0, REAL_SUMMABLE_FROM_ELSEWHERE, REAL_SUMS_INFSUM,
        REAL_SUMS_OFFSET, REAL_SUMS_REINDEX, SIMPLE_IMAGE, SIMPLE_IMAGE_GEN, SUBSET,
        SUBSET_NUMSEG, SUBSET_UNIONS, SUC_SUB1, TRIVIAL_LIMIT_SEQUENTIALLY,
        UNIONS_GSPEC, UNIONS_IMAGE, UNIV_NOT_EMPTY, cond_prob, real_div, real_summable, .. } := D.core1
  -- @@SCOPE END

  let indep_events ← new_definition
    r"indep_events (p:(A)prob_space) a b <=>
   a IN prob_events p /\ b IN prob_events p /\
   prob p (a INTER b) = prob p a * prob p b"

  let INDEP_EVENTS_SYM ← prove
    r"!p:A prob_space a b. indep_events p a b <=> indep_events p b a"
    (REPEAT GEN_TAC THEN REWRITE_TAC [indep_events, INTER_COMM] THEN REWRITE_TAC [REAL_MUL_SYM] THEN MESON_TAC [])

  let INDEP_EVENTS_EMPTY ← prove
    r"!p:A prob_space a. a IN prob_events p ==> indep_events p a {}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [indep_events] THEN ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS, INTER_EMPTY, PROB_EMPTY] THEN REAL_ARITH_TAC)

  let INDEP_EVENTS_SPACE ← prove
    r"!p:A prob_space a. a IN prob_events p ==> indep_events p a (prob_carrier p)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [indep_events] THEN ASM_REWRITE_TAC [PROB_CARRIER_IN_EVENTS, PROB_SPACE, REAL_MUL_RID] THEN AP_TERM_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool")] PROB_EVENT_SUBSET) THEN ASM_REWRITE_TAC [] THEN SET_TAC [])

  let INDEP_EVENTS_COMPL ← prove
    r"!p:A prob_space a b.
      indep_events p a b
      ==> indep_events p a (prob_carrier p DIFF b)"
    (REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [indep_events])) THEN STRIP_TAC THEN REWRITE_TAC [indep_events] THEN ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS, PROB_COMPL] THEN SUBGOAL_THEN (← q r"a INTER (prob_carrier p DIFF b) = a DIFF b:A->bool") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a:A->bool")] PROB_EVENT_SUBSET) THEN ASM_REWRITE_TAC [] THEN SET_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [PROB_DIFF] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let INDEP_EVENTS_COMPL_BOTH ← prove
    r"!p:A prob_space a b.
      indep_events p a b
      ==> indep_events p (prob_carrier p DIFF a) (prob_carrier p DIFF b)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC INDEP_EVENTS_COMPL THEN ONCE_REWRITE_TAC [INDEP_EVENTS_SYM] THEN MATCH_MP_TAC INDEP_EVENTS_COMPL THEN ONCE_REWRITE_TAC [INDEP_EVENTS_SYM] THEN ASM_REWRITE_TAC [])

  let INDEP_EVENTS_PROB_ZERO ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ prob p a = &0
      ==> indep_events p a b"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [indep_events] THEN ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"a INTER b:A->bool"), (← q r"a:A->bool")] PROB_MONO) THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS, INTER_SUBSET], MATCH_MP_TAC PROB_POSITIVE THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS]])

  let INDEP_EVENTS_PROB_ONE ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ prob p a = &1
      ==> indep_events p a b"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [indep_events] THEN ASM_REWRITE_TAC [REAL_MUL_LID] THEN SUBGOAL_THEN (← q r"prob p (b DIFF a:A->bool) = &0") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"b DIFF a:A->bool"), (← q r"prob_carrier p DIFF a:A->bool")] PROB_MONO) THEN ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS, PROB_COMPL_IN_EVENTS, PROB_COMPL] THEN ANTS_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"b:A->bool")] PROB_EVENT_SUBSET) THEN ASM_REWRITE_TAC [] THEN SET_TAC [], REAL_ARITH_TAC], MATCH_MP_TAC PROB_POSITIVE THEN ASM_SIMP_TAC [PROB_DIFF_IN_EVENTS]], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (b:A->bool) =
     prob p (a INTER b) + prob p (b DIFF a)") MP_TAC THENL [SUBGOAL_THEN (← q r"b = (a INTER b) UNION (b DIFF a):A->bool") (fun th => GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL [SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_ADDITIVE THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS, PROB_DIFF_IN_EVENTS] THEN SET_TAC [], ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC])

  let limsup_events ← new_definition
    r"limsup_events (A:num->A->bool) =
   INTERS {UNIONS {A n | n >= m} | m IN (:num)}"

  let LIMSUP_EVENTS_ALT ← prove
    r"!A:num->A->bool. limsup_events A =
     {x | !m. ?n. n >= m /\ x IN A n}"
    (GEN_TAC THEN REWRITE_TAC [limsup_events, EXTENSION, IN_INTERS] THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV, IN_UNIONS] THEN GEN_TAC THEN EQ_TAC THENL [DISCH_TAC THEN X_GEN_TAC (← q r"m:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"UNIONS {(A:num->A->bool) n | n >= m}"))) THEN ANTS_TAC THENL [MESON_TAC [], REWRITE_TAC [IN_UNIONS, IN_ELIM_THM]] THEN MESON_TAC [], DISCH_TAC THEN X_GEN_TAC (← q r"t:A->bool") THEN REWRITE_TAC [IN_UNIONS, IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m:num"))) THEN REWRITE_TAC [IN_UNIONS, IN_ELIM_THM] THEN MESON_TAC []])

  let COND_PROB_SELF ← prove
    r"!p:A prob_space a.
      a IN prob_events p /\ &0 < prob p a
      ==> cond_prob p a a = &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_prob] THEN SUBGOAL_THEN (← q r"(a:A->bool) INTER a = a") SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_DIV_REFL THEN ASM_SIMP_TAC [REAL_LT_IMP_NZ])

  let COND_PROB_INTER ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ ~(prob p b = &0)
      ==> prob p (a INTER b) = cond_prob p a b * prob p b"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_prob] THEN ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REWRITE_TAC [])

  let INDEP_EVENTS_COND_PROB ← prove
    r"!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ &0 < prob p b
      ==> (indep_events p a b <=> cond_prob p a b = prob p a)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [indep_events, cond_prob] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"~(prob p (b:A->bool) = &0)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LT_IMP_NZ], ALL_TAC] THEN EQ_TAC THENL [DISCH_TAC THEN ASM_REWRITE_TAC [real_div, (← GSYM REAL_MUL_ASSOC)] THEN ASM_SIMP_TAC [REAL_MUL_RINV, REAL_MUL_RID], DISCH_TAC THEN SUBGOAL_THEN (← q r"prob p ((a:A->bool) INTER b) / prob p b * prob p b =
       prob p a * prob p b") MP_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC [REAL_DIV_RMUL]]])

  let LIMSUP_EVENTS_IN_EVENTS ← prove
    r"!p:A prob_space A.
      (!n. A n IN prob_events p)
      ==> limsup_events A IN prob_events p"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [limsup_events] THEN MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIV] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_MESON_TAC [], MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (A:num->A->bool) (:num)") THEN CONJ_TAC THENL [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM, IN_UNIV] THEN MESON_TAC []]], REWRITE_TAC [SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_UNIV] THEN MAP_EVERY EXISTS_TAC [(← q r"UNIONS {(A:num->A->bool) n | n >= 0}"), (← q r"0")] THEN REWRITE_TAC []])

  let LIMSUP_SUBSET_TAIL ← prove
    r"!A:num->A->bool m.
      limsup_events A SUBSET UNIONS {A n | n >= m}"
    (REPEAT GEN_TAC THEN REWRITE_TAC [limsup_events] THEN REWRITE_TAC [SUBSET, IN_INTERS, IN_ELIM_THM, IN_UNIV] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [])

  let TAIL_UNION_DECREASING ← prove
    r"!A:num->A->bool m.
      UNIONS {A n | n >= SUC m} SUBSET UNIONS {A n | n >= m}"
    (REPEAT GEN_TAC THEN MATCH_MP_TAC SUBSET_UNIONS THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"S:A->bool") THEN STRIP_TAC THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC)

  let COUNTABLE_GSPEC_NUM ← prove
    r"!(f:num->B) (P:num->bool). COUNTABLE {f n | P n}"
    (REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [COUNTABLE_SUBSET_NUM])

  let TAIL_UNION_IN_EVENTS ← prove
    r"!p:A prob_space (B:num->A->bool) m.
      (!n. B n IN prob_events p)
      ==> UNIONS {B n | n >= m} IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_GSPEC] THEN ASM_SIMP_TAC [], ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN] THEN TRY BETA_TAC THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [COUNTABLE_SUBSET_NUM]])

  let UNIONS_IMAGE_NUMSEG_FULL ← prove
    r"!(B:num->A->bool).
      UNIONS {UNIONS (IMAGE B (0..n)) | n IN (:num)} =
      UNIONS {B n | n IN (:num)}"
    (GEN_TAC THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [UNIONS_GSPEC, UNIONS_IMAGE, IN_ELIM_THM, IN_NUMSEG, IN_UNIV, LE_0] THEN MESON_TAC [LE_REFL])

  let PROB_FINITE_SUBADDITIVE' ← prove
    r"!p:A prob_space (B:num->A->bool) k.
      (!i. i <= k ==> B i IN prob_events p)
      ==> prob p (UNIONS (IMAGE B (0..k))) <= sum (0..k) (\i. prob p (B i))"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"k:num")] PROB_FINITE_SUBADDITIVE) THEN ASM_REWRITE_TAC [])

  let PROB_CONTINUITY_FROM_BELOW' ← prove
    r"!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p) /\ (!n. B n SUBSET B (SUC n))
      ==> ((\n. prob p (B n)) --->
           prob p (UNIONS {B n | n IN (:num)})) sequentially"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool")] PROB_CONTINUITY_FROM_BELOW) THEN ASM_REWRITE_TAC [])

  let FINITE_UNION_CONVERGENCE ← prove
    r"!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p)
      ==> ((\n. prob p (UNIONS (IMAGE B (0..n)))) --->
           prob p (UNIONS {B n | n IN (:num)})) sequentially"
    (REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [(← GSYM UNIONS_IMAGE_NUMSEG_FULL)] THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. UNIONS (IMAGE (B:num->A->bool) (0..n))")] PROB_CONTINUITY_FROM_BELOW')) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"n:num")] PROB_FINITE_INDEXED_UNION_IN_EVENTS) THEN ASM_REWRITE_TAC [], GEN_TAC THEN MATCH_MP_TAC SUBSET_UNIONS THEN MATCH_MP_TAC IMAGE_SUBSET THEN REWRITE_TAC [SUBSET_NUMSEG] THEN ARITH_TAC], SIMP_TAC []])

  let FINITE_UNION_BOUNDED_BY_INFSUM ← prove
    r"!p:A prob_space (B:num->A->bool) n.
      (!n. B n IN prob_events p) /\
      real_summable (from 0) (\i. prob p (B i))
      ==> prob p (UNIONS (IMAGE B (0..n))) <=
          real_infsum (from 0) (\i. prob p (B i))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum (0..n) (\i:num. prob (p:A prob_space) ((B:num->A->bool) i))") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"n:num")] PROB_FINITE_SUBADDITIVE') THEN ANTS_TAC THENL [ASM_MESON_TAC [], SIMP_TAC []], MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← REWRITE_RULE [FROM_INTER_NUMSEG] (← ISPECL [(← q r"\i:num. prob (p:A prob_space) ((B:num->A->bool) i)"), (← q r"from 0"), (← q r"n:num")] REAL_PARTIAL_SUMS_LE_INFSUM))) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [IN_FROM, LE_0] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], SIMP_TAC []]])

  let PROB_COUNTABLE_SUBADDITIVE_INDEXED ← prove
    r"!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p) /\
      real_summable (from 0) (\i. prob p (B i))
      ==> prob p (UNIONS {B n | n IN (:num)}) <=
          real_infsum (from 0) (\i. prob p (B i))"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n:num. prob (p:A prob_space) (UNIONS (IMAGE (B:num->A->bool) (0..n)))"), (← q r"prob (p:A prob_space) (UNIONS {(B:num->A->bool) n | n IN (:num)})"), (← q r"real_infsum (from 0) (\i:num. prob (p:A prob_space) ((B:num->A->bool) i))")] REALLIM_UBOUND) THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool")] FINITE_UNION_CONVERGENCE) THEN ASM_REWRITE_TAC [], REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"n:num")] FINITE_UNION_BOUNDED_BY_INFSUM) THEN ASM_REWRITE_TAC []])

  let PROB_COUNTABLE_UNION_ZERO ← prove
    r"!p:A prob_space (B:num->A->bool).
      (!n. B n IN prob_events p) /\ (!n. prob p (B n) = &0)
      ==> prob p (UNIONS {B n | n IN (:num)}) = &0"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool")] PROB_COUNTABLE_SUBADDITIVE_INDEXED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\i. prob (p:A prob_space) ((B:num->A->bool) i)) = (\i. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_SUMMABLE_0]], SUBGOAL_THEN (← q r"(\i. prob (p:A prob_space) ((B:num->A->bool) i)) = (\i. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_INFSUM_0] THEN REAL_ARITH_TAC]], MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN ASM_REWRITE_TAC []])

  let PROB_COUNTABLE_INTER_ONE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"b = &1 - a ==> a = &1 - b")
    prove
      r"!p:A prob_space (B:num->A->bool).
        (!n. B n IN prob_events p) /\ (!n. prob p (B n) = &1)
        ==> prob p (INTERS {B n | n IN (:num)}) = &1"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"INTERS {(B:num->A->bool) n | n IN (:num)} IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN REWRITE_TAC [SIMPLE_IMAGE, IMAGE_EQ_EMPTY, UNIV_NOT_EMPTY] THEN ASM_REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN MESON_TAC [COUNTABLE_IMAGE, NUM_COUNTABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (INTERS {(B:num->A->bool) n | n IN (:num)}) =
        &1 - prob p (prob_carrier p DIFF INTERS {B n | n IN (:num)})") SUBST1_TAC THENL [MATCH_MP_TAC r1 THEN MATCH_MP_TAC PROB_COMPL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (prob_carrier p DIFF INTERS {(B:num->A->bool) n | n IN (:num)}) = &0") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"prob_carrier p DIFF INTERS {(B:num->A->bool) n | n IN (:num)} SUBSET
         UNIONS {prob_carrier p DIFF B n | n IN (:num)}") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_DIFF, IN_INTERS, IN_UNIONS, IN_ELIM_THM, IN_UNIV] THEN MESON_TAC [IN_DIFF], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (UNIONS {prob_carrier p DIFF (B:num->A->bool) n | n IN (:num)}) = &0") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. prob_carrier p DIFF (B:num->A->bool) n")] PROB_COUNTABLE_UNION_ZERO) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS, PROB_COMPL] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"prob_carrier p DIFF INTERS {(B:num->A->bool) n | n IN (:num)}"), (← q r"UNIONS {prob_carrier p DIFF (B:num->A->bool) n | n IN (:num)}")] PROB_MONO) THEN ANTS_TAC THENL [ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS] THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS], ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], MATCH_MP_TAC PROB_POSITIVE THEN ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS]], REAL_ARITH_TAC])

  let REAL_LE_SEQUENTIALLY ← prove
    r"!c f. (!n. c <= f n) /\ (f ---> &0) sequentially ==> c <= &0"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"c:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") MP_TAC) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC [LE_REFL] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN REAL_ARITH_TAC)

  let UNIONS_GEQ_SHIFT ← prove
    r"!(B:num->A->bool) m.
      {B n | n >= m} = {B(n + m) | n IN (:num)}"
    (REPEAT GEN_TAC THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"s:A->bool") THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV, GE] THEN EQ_TAC THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN EXISTS_TAC (← q r"k - m:num") THEN AP_TERM_TAC THEN ASM_ARITH_TAC, DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN EXISTS_TAC (← q r"k + m:num") THEN ARITH_TAC])

  let PROB_TAIL_SUBADDITIVE ← prove
    r"!p:A prob_space (B:num->A->bool) m.
      (!n. B n IN prob_events p) /\
      real_summable (from 0) (\i. prob p (B i))
      ==> prob p (UNIONS {B n | n >= m}) <=
          real_infsum (from m) (\i. prob p (B i))"
    (REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [UNIONS_GEQ_SHIFT] THEN SUBGOAL_THEN (← q r"real_infsum (from m) (\i:num. prob (p:A prob_space) ((B:num->A->bool) i)) =
      real_infsum (from 0) (\i. prob p (B(i + m)))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← REWRITE_RULE [ADD_CLAUSES] (← ISPECL [(← q r"m:num"), (← q r"\i:num. prob (p:A prob_space) ((B:num->A->bool) i)"), (← q r"real_infsum (from m)
                    (\i:num. prob (p:A prob_space) ((B:num->A->bool) i))"), (← q r"0")] REAL_SUMS_REINDEX))) THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [REAL_SUMS_INFSUM] THEN MATCH_MP_TAC REAL_SUMMABLE_FROM_ELSEWHERE THEN EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. (B:num->A->bool)(n + m)")] PROB_COUNTABLE_SUBADDITIVE_INDEXED)) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [real_summable] THEN SUBGOAL_THEN (← q r"real_summable (from m)
          (\i:num. prob (p:A prob_space) ((B:num->A->bool) i))") MP_TAC THENL [MATCH_MP_TAC REAL_SUMMABLE_FROM_ELSEWHERE THEN EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [real_summable] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"l:real")) THEN EXISTS_TAC (← q r"l:real") THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← REWRITE_RULE [ADD_CLAUSES] (← ISPECL [(← q r"m:num"), (← q r"\i:num. prob (p:A prob_space) ((B:num->A->bool) i)"), (← q r"l:real"), (← q r"0")] REAL_SUMS_REINDEX))) THEN ASM_MESON_TAC []], SIMP_TAC []])

  let TAIL_INFSUM_TENDS_TO_ZERO ← prove
    r"!f. (!i. &0 <= f i) /\ real_summable (from 0) f
       ==> ((\n. real_infsum (from (SUC n)) f) ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"L = real_infsum (from 0) f") THEN SUBGOAL_THEN (← q r"(f real_sums L) (from 0)") ASSUME_TAC THENL [EXPAND_TAC "L" THEN REWRITE_TAC [REAL_SUMS_INFSUM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. real_infsum (from (SUC n)) f = L - sum (0..n) f") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN MATCH_MP_TAC REAL_INFSUM_UNIQUE THEN MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"L:real"), (← q r"0"), (← q r"SUC n")] REAL_SUMS_OFFSET) THEN ASM_REWRITE_TAC [LT_0, SUC_SUB1], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = L - L") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL [REWRITE_TAC [REALLIM_CONST], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REAL_SERIES_FROM])) THEN SIMP_TAC []])

  let FIRST_BOREL_CANTELLI ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space (B:num->A->bool).
        (!n. B n IN prob_events p) /\
        real_summable (from 0) (\i. prob p (B i))
        ==> prob p (limsup_events B) = &0"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC LIMSUP_EVENTS_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"prob (p:A prob_space) (limsup_events (B:num->A->bool))"), (← q r"\n:num. real_infsum (from (SUC n))
             (\i:num. prob (p:A prob_space) ((B:num->A->bool) i))")] REAL_LE_SEQUENTIALLY)) THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [X_GEN_TAC (← q r"N:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space)
        (UNIONS {(B:num->A->bool) n | n >= SUC N})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC LIMSUP_EVENTS_IN_EVENTS THEN ASM_REWRITE_TAC [], MATCH_MP_TAC TAIL_UNION_IN_EVENTS THEN ASM_REWRITE_TAC [], REWRITE_TAC [LIMSUP_SUBSET_TAIL]], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"SUC N")] PROB_TAIL_SUBADDITIVE) THEN ASM_REWRITE_TAC []], MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPEC (← q r"\i:num. prob (p:A prob_space) ((B:num->A->bool) i)") TAIL_INFSUM_TENDS_TO_ZERO)) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], SIMP_TAC []]])

  let indep_events_seq ← new_definition
    r"indep_events_seq (p:A prob_space) (B:num->A->bool) <=>
   (!n. B n IN prob_events p) /\
   (!S. FINITE S /\ ~(S = {}) ==>
        prob p (INTERS (IMAGE B S)) = product S (\i. prob p (B i)))"

  let INTERS_IMAGE_NUMSEG_SUC ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"m <= SUC n ==> m <= SUC n")
    prove
      r"!(f:num->A->bool) m n.
        m <= SUC n
        ==> INTERS(IMAGE f (m..SUC n)) = f(SUC n) INTER INTERS(IMAGE f (m..n))"
      (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [NUMSEG_CLAUSES, r1] THEN ASM_REWRITE_TAC [IMAGE_CLAUSES, INTERS_INSERT])

  let INDEP_COMPL_SINGLE_INTER ← prove
    r"!p:A prob_space (B:num->A->bool) m (idx:num->bool).
      indep_events_seq p B /\ FINITE idx /\ ~(idx = {}) /\ ~(m IN idx)
      ==> prob p ((prob_carrier p DIFF B m) INTER INTERS(IMAGE B idx)) =
          (&1 - prob p (B m)) * product idx (\j. prob p (B j))"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [indep_events_seq])) THEN SUBGOAL_THEN (← q r"INTERS(IMAGE (B:num->A->bool) idx) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE] THEN ASM_MESON_TAC [], ASM_SIMP_TAC [FINITE_IMP_COUNTABLE, FINITE_IMAGE, IMAGE_EQ_EMPTY]], ALL_TAC] THEN SUBGOAL_THEN (← q r"(prob_carrier p DIFF B m) INTER INTERS(IMAGE (B:num->A->bool) idx) =
      INTERS(IMAGE B idx) DIFF B m") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"INTERS(IMAGE (B:num->A->bool) idx) SUBSET prob_carrier (p:A prob_space)") MP_TAC THENL [ASM_MESON_TAC [PROB_EVENT_SUBSET], SET_TAC []], ALL_TAC] THEN ASM_SIMP_TAC [PROB_DIFF] THEN SUBGOAL_THEN (← q r"INTERS(IMAGE (B:num->A->bool) idx) INTER B m =
      INTERS(IMAGE B (m INSERT idx))") SUBST1_TAC THENL [REWRITE_TAC [IMAGE_CLAUSES, INTERS_INSERT] THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (INTERS(IMAGE (B:num->A->bool) idx)) =
      product idx (\j. prob p (B j))") SUBST1_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"idx:num->bool"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (INTERS(IMAGE (B:num->A->bool) (m INSERT idx))) =
      product (m INSERT idx) (\j. prob p (B j))") SUBST1_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m INSERT (idx:num->bool)"))) THEN ASM_SIMP_TAC [FINITE_INSERT, NOT_INSERT_EMPTY], ALL_TAC] THEN ASM_SIMP_TAC [PRODUCT_CLAUSES] THEN REWRITE_TAC [REAL_SUB_RDISTRIB, REAL_MUL_LID])

  -- @@RETURN BEGIN
  return { indep_events, INDEP_EVENTS_SYM, INDEP_EVENTS_EMPTY, INDEP_EVENTS_SPACE,
           INDEP_EVENTS_COMPL, INDEP_EVENTS_COMPL_BOTH, INDEP_EVENTS_PROB_ZERO,
           INDEP_EVENTS_PROB_ONE, limsup_events, LIMSUP_EVENTS_ALT, COND_PROB_SELF,
           COND_PROB_INTER, INDEP_EVENTS_COND_PROB, LIMSUP_EVENTS_IN_EVENTS,
           LIMSUP_SUBSET_TAIL, TAIL_UNION_DECREASING, COUNTABLE_GSPEC_NUM,
           TAIL_UNION_IN_EVENTS, UNIONS_IMAGE_NUMSEG_FULL, PROB_FINITE_SUBADDITIVE',
           PROB_CONTINUITY_FROM_BELOW', FINITE_UNION_CONVERGENCE,
           FINITE_UNION_BOUNDED_BY_INFSUM, PROB_COUNTABLE_SUBADDITIVE_INDEXED,
           PROB_COUNTABLE_UNION_ZERO, PROB_COUNTABLE_INTER_ONE, REAL_LE_SEQUENTIALLY,
           UNIONS_GEQ_SHIFT, PROB_TAIL_SUBADDITIVE, TAIL_INFSUM_TENDS_TO_ZERO,
           FIRST_BOREL_CANTELLI, indep_events_seq, INTERS_IMAGE_NUMSEG_SUC,
           INDEP_COMPL_SINGLE_INTER }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- independence.ml phrases from line 650 to 1072                          -/
/- ---------------------------------------------------------------------- -/

structure Independence02 where
  -- @@FIELDS
  INDEP_COMPL_INTERS_NUMSEG_BOTH : thm
  INDEP_COMPL_INTERS_NUMSEG : thm
  PRODUCT_ONE_MINUS_LE_EXP_NEG : thm
  NONNEG_PARTIAL_SUMS_UNBOUNDED : thm
  PRODUCT_ONE_MINUS_TENDS_TO_ZERO : thm
  TAIL_UNION_PROB_ONE : thm
  SECOND_BOREL_CANTELLI : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupIndependence02 [HolBase] (D : IndependenceDeps) (BIndependence01 : Independence01) :
    ExceptT String IO Independence02 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_RING, SET_TAC, .. } := D
  let { CONVERGENT_REAL_BOUNDED_MONOTONE, EXP_LOG, FINITE_IMAGE, FINITE_IMP_COUNTABLE,
        FINITE_INSERT, FINITE_NUMSEG, FINITE_SING, FORALL_IN_IMAGE, FROM_INTER_NUMSEG,
        FUN_EQ_THM, GE, IMAGE_CLAUSES, IMAGE_EQ_EMPTY, INTERS_1, INTERS_INSERT,
        IN_DIFF, IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_INTERS, IN_NUMSEG, IN_SING,
        IN_UNIONS, IN_UNIV, LE_0, LE_REFL, LE_TRANS, NOT_EXISTS_THM, NOT_INSERT_EMPTY,
        NOT_LT, NUMSEG_EMPTY, NUMSEG_SING, PROB_COMPL, PROB_COMPL_IN_EVENTS,
        PROB_CONTINUITY_FROM_ABOVE, PROB_COUNTABLE_INTERS_IN_EVENTS, PROB_DIFF,
        PROB_EVENT_SUBSET, PROB_INTER_IN_EVENTS, PROB_LE_1, PROB_MONO, PROB_POSITIVE,
        PRODUCT_CLAUSES, PRODUCT_CLAUSES_NUMSEG, PRODUCT_LE_NUMSEG,
        PRODUCT_POS_LE_NUMSEG, PRODUCT_SING, PRODUCT_SING_NUMSEG, REALLIM_CONST,
        REALLIM_SEQUENTIALLY, REALLIM_UNIQUE, REAL_EXP_LE_X, REAL_EXP_MONO_LT,
        REAL_EXP_SUM, REAL_LET_TRANS, REAL_LE_TRANS, REAL_NOT_LE, REAL_SUB_RZERO,
        SUBSET, SUM_CLAUSES_NUMSEG, SUM_COMBINE_R, SUM_NEG, SUM_POS_LE_NUMSEG,
        SUM_SUBSET_SIMPLE, TRIVIAL_LIMIT_SEQUENTIALLY, real_abs, real_bounded,
        real_summable, real_sums, .. } := D.core1
  let { INDEP_COMPL_SINGLE_INTER, INTERS_IMAGE_NUMSEG_SUC, REAL_LE_SEQUENTIALLY,
        TAIL_UNION_DECREASING, TAIL_UNION_IN_EVENTS, indep_events_seq, limsup_events, .. } := BIndependence01
  -- @@SCOPE END

  let INDEP_COMPL_INTERS_NUMSEG_BOTH ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"~(SUC n < SUC n)")
    let r2 ← ARITH_RULE (← q r"n < SUC n")
    let r3 ← ARITH_RULE (← q r"SUC n < j ==> n < j")
    let r4 ← ARITH_RULE (← q r"SUC n < j ==> n < j")
    prove
      r"!n.
       (!p:A prob_space (B:num->A->bool) m.
          indep_events_seq p B /\ m <= n
          ==> prob p (INTERS(IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
              product(m..n) (\i. &1 - prob p (B i))) /\
       (!p:A prob_space (B:num->A->bool) m (extra:num->bool).
          indep_events_seq p B /\ m <= n /\
          FINITE extra /\ ~(extra = {}) /\ (!j. j IN extra ==> n < j)
          ==> prob p (INTERS(IMAGE (\i. prob_carrier p DIFF B i) (m..n)) INTER
                       INTERS(IMAGE B extra)) =
              product(m..n) (\i. &1 - prob p (B i)) *
              product extra (\j. prob p (B j)))"
      (INDUCT_TAC THENL [CONJ_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"m = 0") SUBST_ALL_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [NUMSEG_SING, IMAGE_CLAUSES, INTERS_1, PRODUCT_SING_NUMSEG, PRODUCT_SING] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [indep_events_seq])) THEN ASM_SIMP_TAC [PROB_COMPL], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"m = 0") SUBST_ALL_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [NUMSEG_SING, IMAGE_CLAUSES, INTERS_1] THEN REWRITE_TAC [PRODUCT_SING_NUMSEG, PRODUCT_SING] THEN MATCH_MP_TAC INDEP_COMPL_SINGLE_INTER THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"~(0 IN extra)") ASSUME_TAC THENL [DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ASM_REWRITE_TAC []]], FIRST_X_ASSUM (CONJUNCTS_THEN2 (LABEL_TAC "IH1") (LABEL_TAC "IH2")) THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"m = SUC n") THENL [ASM_REWRITE_TAC [NUMSEG_SING, IMAGE_CLAUSES, INTERS_1, PRODUCT_SING_NUMSEG, PRODUCT_SING] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [indep_events_seq])) THEN ASM_SIMP_TAC [PROB_COMPL], SUBGOAL_THEN (← q r"m <= n:num") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [indep_events_seq])) THEN ASM_SIMP_TAC [INTERS_IMAGE_NUMSEG_SUC] THEN ABBREV_TAC (← q r"D_n = INTERS(IMAGE (\i. prob_carrier (p:A prob_space) DIFF B i) (m..n))") THEN SUBGOAL_THEN (← q r"D_n IN prob_events (p:A prob_space)") ASSUME_TAC THENL [EXPAND_TAC "D_n" THEN MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_NUMSEG] THEN ASM_MESON_TAC [PROB_COMPL_IN_EVENTS], ASM_SIMP_TAC [FINITE_IMAGE, FINITE_NUMSEG, IMAGE_EQ_EMPTY, FINITE_IMP_COUNTABLE, NUMSEG_EMPTY, NOT_LT, LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"D_n SUBSET prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [PROB_EVENT_SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(prob_carrier (p:A prob_space) DIFF B(SUC n)) INTER D_n =
           D_n DIFF B(SUC n)") SUBST1_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [PROB_DIFF] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) D_n =
           product(m..n) (\i. &1 - prob p (B i))") SUBST1_TAC THENL [EXPAND_TAC "D_n" THEN REMOVE_THEN "IH1" (MP_TAC o (SPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"m:num")])) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (D_n INTER B(SUC n)) =
           product(m..n) (\i. &1 - prob p (B i)) * prob p (B(SUC n))") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"D_n INTER (B:num->A->bool)(SUC n) =
            INTERS(IMAGE (\i. prob_carrier (p:A prob_space) DIFF B i) (m..n)) INTER
            INTERS(IMAGE B {SUC n})") SUBST1_TAC THENL [EXPAND_TAC "D_n" THEN REWRITE_TAC [IMAGE_CLAUSES, INTERS_1], ALL_TAC] THEN REMOVE_THEN "IH2" (MP_TAC o (SPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"m:num"), (← q r"{SUC n}")])) THEN ASM_REWRITE_TAC [FINITE_SING, NOT_INSERT_EMPTY, IN_SING] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (fun th => REWRITE_TAC [th, PRODUCT_SING]), ALL_TAC] THEN SUBGOAL_THEN (← q r"m <= SUC n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [PRODUCT_CLAUSES_NUMSEG] THEN CONV_TAC REAL_RING], REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"m = SUC n") THENL [ASM_REWRITE_TAC [NUMSEG_SING, IMAGE_CLAUSES, INTERS_1, PRODUCT_SING_NUMSEG, PRODUCT_SING] THEN MATCH_MP_TAC INDEP_COMPL_SINGLE_INTER THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"~(SUC n IN extra)") ASSUME_TAC THENL [DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"SUC n"))) THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ASM_REWRITE_TAC []], SUBGOAL_THEN (← q r"m <= n:num") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [indep_events_seq])) THEN ASM_SIMP_TAC [INTERS_IMAGE_NUMSEG_SUC] THEN ABBREV_TAC (← q r"D_n = INTERS(IMAGE (\i. prob_carrier (p:A prob_space) DIFF B i) (m..n))") THEN SUBGOAL_THEN (← q r"D_n IN prob_events (p:A prob_space)") ASSUME_TAC THENL [EXPAND_TAC "D_n" THEN MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE, IN_NUMSEG] THEN ASM_MESON_TAC [PROB_COMPL_IN_EVENTS], ASM_SIMP_TAC [FINITE_IMAGE, FINITE_NUMSEG, IMAGE_EQ_EMPTY, FINITE_IMP_COUNTABLE, NUMSEG_EMPTY, NOT_LT, LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"D_n SUBSET prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [PROB_EVENT_SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"INTERS(IMAGE (B:num->A->bool) extra) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE] THEN ASM_MESON_TAC [], ASM_SIMP_TAC [FINITE_IMP_COUNTABLE, FINITE_IMAGE, IMAGE_EQ_EMPTY]], ALL_TAC] THEN ABBREV_TAC (← q r"E = D_n INTER INTERS(IMAGE (B:num->A->bool) extra)") THEN SUBGOAL_THEN (← q r"E IN prob_events (p:A prob_space)") ASSUME_TAC THENL [EXPAND_TAC "E" THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"E SUBSET prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [PROB_EVENT_SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"((prob_carrier (p:A prob_space) DIFF B(SUC n)) INTER D_n) INTER
            INTERS(IMAGE (B:num->A->bool) extra) =
           E DIFF B(SUC n)") ASSUME_TAC THENL [EXPAND_TAC "E" THEN ASM SET_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [PROB_DIFF] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) E =
           product(m..n) (\i. &1 - prob p (B i)) *
           product extra (\j. prob p (B j))") SUBST1_TAC THENL [EXPAND_TAC "E" THEN EXPAND_TAC "D_n" THEN REMOVE_THEN "IH2" (MP_TAC o (SPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"m:num"), (← q r"extra:num->bool")])) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [ASM_MESON_TAC [r4], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (E INTER B(SUC n)) =
           product(m..n) (\i. &1 - prob p (B i)) *
           product (SUC n INSERT extra) (\j. prob p (B j))") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"E INTER (B:num->A->bool)(SUC n) =
            INTERS(IMAGE (\i. prob_carrier (p:A prob_space) DIFF B i) (m..n)) INTER
            INTERS(IMAGE B (SUC n INSERT extra))") ASSUME_TAC THENL [EXPAND_TAC "E" THEN EXPAND_TAC "D_n" THEN REWRITE_TAC [IMAGE_CLAUSES, INTERS_INSERT] THEN SET_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REMOVE_THEN "IH2" (MP_TAC o (SPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool"), (← q r"m:num"), (← q r"SUC n INSERT (extra:num->bool)")])) THEN ASM_SIMP_TAC [FINITE_INSERT, NOT_INSERT_EMPTY] THEN ANTS_TAC THENL [REWRITE_TAC [IN_INSERT] THEN ASM_MESON_TAC [r3, r2], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(SUC n IN extra)") ASSUME_TAC THENL [ASM_MESON_TAC [r1], ALL_TAC] THEN ASM_SIMP_TAC [PRODUCT_CLAUSES] THEN SUBGOAL_THEN (← q r"m <= SUC n") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [PRODUCT_CLAUSES_NUMSEG] THEN CONV_TAC REAL_RING]]])

  let INDEP_COMPL_INTERS_NUMSEG ← prove
    r"!p:A prob_space (B:num->A->bool) m n.
      indep_events_seq p B /\ m <= n
      ==> prob p (INTERS (IMAGE (\i. prob_carrier p DIFF B i) (m..n))) =
          product(m..n) (\i. &1 - prob p (B i))"
    (MESON_TAC [INDEP_COMPL_INTERS_NUMSEG_BOTH])

  let PRODUCT_ONE_MINUS_LE_EXP_NEG ← prove
    r"!f m n. (!i. m <= i /\ i <= n ==> &0 <= f i /\ f i <= &1)
            ==> product(m..n) (\i. &1 - f i) <= exp(--(sum(m..n) f))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"product(m..n) (\i:num. &1 - (f:num->real) i) <=
      product(m..n) (\i. exp(--f i))") ASSUME_TAC THENL [MATCH_MP_TAC PRODUCT_LE_NUMSEG THEN X_GEN_TAC (← q r"i:num") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:num"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MP_TAC (← SPEC (← q r"--((f:num->real) i)") REAL_EXP_LE_X) THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"product(m..n) (\i:num. exp(--(f i:real))) = exp(--(sum(m..n) f))") ASSUME_TAC THENL [MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"\i:num. --((f:num->real) i)"), (← q r"(m:num)..(n:num)")] REAL_EXP_SUM)) THEN REWRITE_TAC [FINITE_NUMSEG, SUM_NEG] THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])), ASM_REAL_ARITH_TAC])

  let NONNEG_PARTIAL_SUMS_UNBOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> a <= a + x")
    let r2 ← REAL_ARITH (← q r"&0 <= x /\ x < M ==> abs x <= abs M")
    prove
      r"!f. (!i. &0 <= f i) /\ ~real_summable (from 0) f
         ==> !M. ?N. M <= sum(0..N) f"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"M:real") THEN ASM_CASES_TAC (← q r"?N:num. M <= sum(0..N) (f:num->real)") THENL [ASM_MESON_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM])) THEN REWRITE_TAC [REAL_NOT_LE] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"~real_summable (from 0) (f:num->real)") THEN REWRITE_TAC [real_summable, real_sums, FROM_INTER_NUMSEG] THEN MP_TAC (← SPEC (← q r"\n:num. sum(0..n) (f:num->real)") CONVERGENT_REAL_BOUNDED_MONOTONE) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [real_bounded, FORALL_IN_IMAGE, IN_UNIV] THEN EXISTS_TAC (← q r"abs M") THEN GEN_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], DISJ1_TAC THEN GEN_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC []], MESON_TAC []]])

  let PRODUCT_ONE_MINUS_TENDS_TO_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x <= &1 ==> &0 <= &1 - x")
    prove
      r"!f m. (!i. &0 <= f i /\ f i <= &1) /\
            ~real_summable (from 0) f
            ==> ((\n. product(m..n) (\i. &1 - f i)) ---> &0) sequentially"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"f:num->real") NONNEG_PARTIAL_SUMS_UNBOUNDED) THEN ANTS_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"-- log e + sum(0..m) (f:num->real) + &1"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN EXISTS_TAC (← q r"N0 + m:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"m:num <= n") ASSUME_TAC THENL [UNDISCH_TAC (← q r"N0 + m:num <= n") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"N0:num <= n") ASSUME_TAC THENL [UNDISCH_TAC (← q r"N0 + m:num <= n") THEN ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_SUB_RZERO, real_abs] THEN SUBGOAL_THEN (← q r"&0 <= product(m..n) (\i. &1 - (f:num->real) i)") ASSUME_TAC THENL [MATCH_MP_TAC PRODUCT_POS_LE_NUMSEG THEN BETA_TAC THEN ASM_MESON_TAC [r1], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"exp(--sum(m..n) (f:num->real))") THEN CONJ_TAC THENL [MATCH_MP_TAC PRODUCT_ONE_MINUS_LE_EXP_NEG THEN X_GEN_TAC (← q r"i:num") THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"-- log e < sum(m..n) (f:num->real)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"sum(0..N0) (f:num->real) <= sum(0..n) f") ASSUME_TAC THENL [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC [FINITE_NUMSEG] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_NUMSEG] THEN UNDISCH_TAC (← q r"N0:num <= n") THEN ARITH_TAC, REWRITE_TAC [IN_DIFF, IN_NUMSEG] THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum(0..n) (f:num->real) <= sum(0..m) f + sum(m..n) f") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"0"), (← q r"m:num"), (← q r"n:num")] SUM_COMBINE_R) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"m:num <= n") THEN ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"sum(m + 1..n) (f:num->real) <= sum(m..n) f") ASSUME_TAC THENL [MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC [FINITE_NUMSEG] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_NUMSEG] THEN ARITH_TAC, REWRITE_TAC [IN_DIFF, IN_NUMSEG] THEN ASM_MESON_TAC []], ALL_TAC] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"exp(--sum(m..n) (f:num->real)) < exp(log e)") MP_TAC THENL [REWRITE_TAC [REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [EXP_LOG] THEN REAL_ARITH_TAC)

  let TAIL_UNION_PROB_ONE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    let r2 ← REAL_ARITH (← q r"&1 - x = &0 <=> x = &1")
    prove
      r"!p:A prob_space (B:num->A->bool) m.
        indep_events_seq p B /\
        ~real_summable (from 0) (\i. prob p (B i))
        ==> prob p (UNIONS {B n | n >= m}) = &1"
      (REPEAT STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [indep_events_seq])) THEN SUBGOAL_THEN (← q r"UNIONS {(B:num->A->bool) n | n >= m} IN prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC TAIL_UNION_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space)
         (prob_carrier p DIFF UNIONS {(B:num->A->bool) n | n >= m}) = &0") ASSUME_TAC THENL [ALL_TAC, FIRST_X_ASSUM (fun th => MP_TAC th THEN ASM_SIMP_TAC [PROB_COMPL]) THEN REWRITE_TAC [r2]] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"prob (p:A prob_space)
          (prob_carrier p DIFF UNIONS {(B:num->A->bool) n | n >= m})"), (← q r"\n:num. product(m..n)
          (\i:num. &1 - prob (p:A prob_space) ((B:num->A->bool) i))")] REAL_LE_SEQUENTIALLY) THEN ANTS_TAC THENL [CONJ_TAC THENL [BETA_TAC THEN X_GEN_TAC (← q r"n:num") THEN ASM_CASES_TAC (← q r"m:num <= n") THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space)
            (INTERS (IMAGE (\i. prob_carrier p DIFF B i) ((m:num)..n)))") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN REWRITE_TAC [IMAGE_EQ_EMPTY, NUMSEG_EMPTY, NOT_LT] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_NUMSEG] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_REWRITE_TAC [], MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC [FINITE_NUMSEG]], REWRITE_TAC [SUBSET, IN_DIFF, IN_INTERS, FORALL_IN_IMAGE, IN_NUMSEG, IN_UNIONS, IN_ELIM_THM, GE] THEN MESON_TAC [LE_TRANS]], ASM_SIMP_TAC [INDEP_COMPL_INTERS_NUMSEG] THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"(m:num)..n = {}") SUBST1_TAC THENL [REWRITE_TAC [NUMSEG_EMPTY] THEN ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [PRODUCT_CLAUSES] THEN MATCH_MP_TAC PROB_LE_1 THEN MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_REWRITE_TAC []], MATCH_MP_TAC PRODUCT_ONE_MINUS_TENDS_TO_ZERO THEN CONJ_TAC THENL [GEN_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_LE_1 THEN ASM_REWRITE_TAC []], ASM_REWRITE_TAC []]], REAL_ARITH_TAC])

  let SECOND_BOREL_CANTELLI ← prove
    r"!p:A prob_space (B:num->A->bool).
      indep_events_seq p B /\
      ~real_summable (from 0) (\i. prob p (B i))
      ==> prob p (limsup_events B) = &1"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [indep_events_seq])) THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"p:A prob_space"), (← q r"\m:num. UNIONS {(B:num->A->bool) n | n >= m}")] PROB_CONTINUITY_FROM_ABOVE)) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC TAIL_UNION_IN_EVENTS THEN ASM_REWRITE_TAC [], REWRITE_TAC [TAIL_UNION_DECREASING]], ALL_TAC] THEN REWRITE_TAC [(← GSYM limsup_events)] THEN SUBGOAL_THEN (← q r"(\m:num. prob (p:A prob_space) (UNIONS {(B:num->A->bool) n | n >= m})) =
      (\m. &1)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC TAIL_UNION_PROB_ONE THEN ASM_REWRITE_TAC [indep_events_seq], ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\m:num. &1"), (← q r"&1"), (← q r"prob (p:A prob_space) (limsup_events (B:num->A->bool))")] REALLIM_UNIQUE) THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, REALLIM_CONST] THEN DISCH_THEN (ACCEPT_TAC o GSYM))

  -- @@RETURN BEGIN
  return { INDEP_COMPL_INTERS_NUMSEG_BOTH, INDEP_COMPL_INTERS_NUMSEG,
           PRODUCT_ONE_MINUS_LE_EXP_NEG, NONNEG_PARTIAL_SUMS_UNBOUNDED,
           PRODUCT_ONE_MINUS_TENDS_TO_ZERO, TAIL_UNION_PROB_ONE, SECOND_BOREL_CANTELLI }
  -- @@RETURN END

end HolProbability.Independence

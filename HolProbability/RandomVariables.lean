/- ========================================================================= -/
/- Random variables: definitions, measurability, and probability tools.    -/
/- ========================================================================= -/
/- File: HolProbability/RandomVariables.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Probability/random_variables.ml` (18bf208), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/prob/ml2lean.py (disclosed; the user agreed to a converter for Probability/,
  2026-12-20) and checked against the .ml (quotations and tokens) and by
  tools/probrandomvariablesdiff; the rest is by hand.  Its `needs` closure is
  100/inclusion_exclusion.ml, Library/wo.ml, Library/card.ml, Library/binomial.ml, Library/frag.ml, Library/prime.ml, Library/grouptheory.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Library/iter.ml, Multivariate/metric.ml, Multivariate/homology.ml, Library/matroids.ml, Multivariate/vectors.ml, Library/permutations.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Probability/measure.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionProbability.RandomVariables fills them).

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

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolProbability.Prelude
open HolProbability.Measure

namespace HolProbability.RandomVariables

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD1 CLOSED_IMP_BOREL_IN CONTINUOUS_IMP_BOREL_MEASURABLE_MAP
   CONTINUOUS_MAP_ID CONTINUOUS_MAP_REAL_LMUL CONTINUOUS_MAP_REAL_NEG
   COUNTABLE_CROSS COUNTABLE_IMAGE COUNTABLE_SUBSET CROSS_UNIV DE_MORGAN_THM
   DISJOINT EMPTY_GSPEC ETA_AX EVENTUALLY_SEQUENTIALLY EXTENSION FINITE_IMAGE
   FINITE_NUMSEG FORALL_IN_GSPEC FORALL_IN_IMAGE FROM_0 IMAGE_CLAUSES
   IMAGE_DROP_INTERVAL IMAGE_ID IMAGE_UNIONS IMAGE_o INTERS_GSPEC INTER_UNIV
   IN_DIFF IN_ELIM_THM IN_FROM IN_IMAGE IN_INTER IN_INTERS IN_NUMSEG
   IN_REAL_INTERVAL IN_UNION IN_UNIONS IN_UNIV LE LE_0 LE_REFL LIFT_DROP
   MEMBER_NOT_EMPTY NOT_EXISTS_THM NOT_FORALL_THM NOT_IMP NOT_IN_EMPTY
   NUMSEG_CLAUSES NUMSEG_SING NUM_COUNTABLE OPEN_COUNTABLE_UNION_OPEN_INTERVALS
   PROB_ADDITIVE PROB_CARRIER_IN_EVENTS PROB_COMPL_IN_EVENTS
   PROB_COUNTABLE_INTERS_IN_EVENTS PROB_COUNTABLE_UNION_IN_EVENTS
   PROB_COUNTABLY_ADDITIVE PROB_DIFF_IN_EVENTS PROB_DIFF_SUBSET PROB_EMPTY
   PROB_EMPTY_IN_EVENTS PROB_FINITE_UNION_IN_EVENTS PROB_INTER_IN_EVENTS
   PROB_LE_1 PROB_MONO PROB_POSITIVE PROB_SPACE PROB_SUBADDITIVE REALLIM_LBOUND
   REALLIM_SEQUENTIALLY REAL_ABS_NEG REAL_ARCH_INV REAL_CLOSED_HALFSPACE_LE
   REAL_CLOSED_IN REAL_LE_INV2 REAL_LE_TRANS REAL_LT_INV_EQ REAL_OF_NUM_ADD
   REAL_OF_NUM_LE REAL_OF_NUM_LT REAL_OPEN REAL_OPEN_IN REAL_SUB_LT SIMPLE_IMAGE
   SUBSET SUBSET_REFL SUBSET_TRANS SUM_CLAUSES_NUMSEG SUM_DIFFS_ALT SUM_SING
   TOPSPACE_EUCLIDEANREAL TRIVIAL_LIMIT_SEQUENTIALLY UNIONS_0 UNIONS_GSPEC
   UNIONS_IMAGE UNIONS_INSERT UNION_EMPTY borel_in_INDUCT borel_measurable_map
   o_DEF real_sums : thm)
  deriving Inhabited

/-- What random_variables.ml uses from Session besides theorems. -/
structure RandomVariablesDeps where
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
/- random_variables.ml phrases from line 14 to 833                        -/
/- ---------------------------------------------------------------------- -/

structure RandomVariables where
  -- @@FIELDS
  random_variable : thm
  RANDOM_VARIABLE_CONST : thm
  indicator_fn : thm
  RV_PREIMAGE_LT_EQ_UNIONS : thm
  RV_PREIMAGE_LE : thm
  RV_PREIMAGE_LT : thm
  RV_PREIMAGE_GE : thm
  RV_PREIMAGE_GT : thm
  RV_PREIMAGE_REAL_INTERVAL : thm
  REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL : thm
  RV_PREIMAGE_REAL_OPEN : thm
  RANDOM_VARIABLE_PREIMAGE_BOREL_IN : thm
  RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE : thm
  RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE : thm
  RANDOM_VARIABLE_GT_SUFFICIENT : thm
  RV_LIMIT_GT_EQ : thm
  RANDOM_VARIABLE_LIMIT : thm
  RANDOM_VARIABLE_NEG : thm
  RANDOM_VARIABLE_SCALE : thm
  PROB_INDEXED_UNION_IN_EVENTS : thm
  PROB_INDEXED_INTER_IN_EVENTS : thm
  PROB_FINITE_INDEXED_UNION_IN_EVENTS : thm
  PROB_FINITE_SUBADDITIVE : thm
  INCREASING_MONO : thm
  INCREASING_UNION_DECOMP : thm
  INCREASING_A0_DISJOINT_DIFFS : thm
  PROB_CONTINUITY_FROM_BELOW : thm
  PROB_CONTINUITY_FROM_ABOVE : thm
  distribution : thm
  DISTRIBUTION_IN_EVENTS : thm
  DISTRIBUTION_POS : thm
  DISTRIBUTION_LE_1 : thm
  DISTRIBUTION_UNIV : thm
  DISTRIBUTION_EMPTY : thm
  DISTRIBUTION_MONO : thm
  DISTRIBUTION_COUNTABLY_ADDITIVE : thm
  JOINT_RECTANGLE_IN_EVENTS : thm
  joint_distribution_fn : thm
  JOINT_DISTRIBUTION_SYM : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupRandomVariables [HolBase] (D : RandomVariablesDeps) :
    ExceptT String IO RandomVariables := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_RULE, SET_TAC,
        new_definition, .. } := D
  let { ADD1, CLOSED_IMP_BOREL_IN, CONTINUOUS_IMP_BOREL_MEASURABLE_MAP,
        CONTINUOUS_MAP_ID, CONTINUOUS_MAP_REAL_LMUL, CONTINUOUS_MAP_REAL_NEG,
        COUNTABLE_CROSS, COUNTABLE_IMAGE, COUNTABLE_SUBSET, CROSS_UNIV, DE_MORGAN_THM,
        DISJOINT, EMPTY_GSPEC, ETA_AX, EVENTUALLY_SEQUENTIALLY, EXTENSION,
        FINITE_IMAGE, FINITE_NUMSEG, FORALL_IN_GSPEC, FORALL_IN_IMAGE, FROM_0,
        IMAGE_CLAUSES, IMAGE_DROP_INTERVAL, IMAGE_ID, IMAGE_UNIONS, IMAGE_o,
        INTERS_GSPEC, INTER_UNIV, IN_DIFF, IN_ELIM_THM, IN_FROM, IN_IMAGE, IN_INTER,
        IN_INTERS, IN_NUMSEG, IN_REAL_INTERVAL, IN_UNION, IN_UNIONS, IN_UNIV, LE, LE_0,
        LE_REFL, LIFT_DROP, MEMBER_NOT_EMPTY, NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IMP,
        NOT_IN_EMPTY, NUMSEG_CLAUSES, NUMSEG_SING, NUM_COUNTABLE,
        OPEN_COUNTABLE_UNION_OPEN_INTERVALS, PROB_ADDITIVE, PROB_CARRIER_IN_EVENTS,
        PROB_COMPL_IN_EVENTS, PROB_COUNTABLE_INTERS_IN_EVENTS,
        PROB_COUNTABLE_UNION_IN_EVENTS, PROB_COUNTABLY_ADDITIVE, PROB_DIFF_IN_EVENTS,
        PROB_DIFF_SUBSET, PROB_EMPTY, PROB_EMPTY_IN_EVENTS,
        PROB_FINITE_UNION_IN_EVENTS, PROB_INTER_IN_EVENTS, PROB_LE_1, PROB_MONO,
        PROB_POSITIVE, PROB_SPACE, PROB_SUBADDITIVE, REALLIM_LBOUND,
        REALLIM_SEQUENTIALLY, REAL_ABS_NEG, REAL_ARCH_INV, REAL_CLOSED_HALFSPACE_LE,
        REAL_CLOSED_IN, REAL_LE_INV2, REAL_LE_TRANS, REAL_LT_INV_EQ, REAL_OF_NUM_ADD,
        REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OPEN, REAL_OPEN_IN, REAL_SUB_LT,
        SIMPLE_IMAGE, SUBSET, SUBSET_REFL, SUBSET_TRANS, SUM_CLAUSES_NUMSEG,
        SUM_DIFFS_ALT, SUM_SING, TOPSPACE_EUCLIDEANREAL, TRIVIAL_LIMIT_SEQUENTIALLY,
        UNIONS_0, UNIONS_GSPEC, UNIONS_IMAGE, UNIONS_INSERT, UNION_EMPTY,
        borel_in_INDUCT, borel_measurable_map, o_DEF, real_sums, .. } := D.core1
  -- @@SCOPE END

  let random_variable ← new_definition
    r"random_variable (p:(A)prob_space) (X:A->real) <=>
   (!a. {x | x IN prob_carrier p /\ X x <= a} IN prob_events p)"

  let RANDOM_VARIABLE_CONST ← prove
    r"!p:A prob_space c. random_variable p (\x. c)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [random_variable] THEN TRY BETA_TAC THEN X_GEN_TAC (← q r"a:real") THEN ASM_CASES_TAC (← q r"c:real <= a") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ c:real <= a} = prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN ASM_MESON_TAC [], REWRITE_TAC [PROB_CARRIER_IN_EVENTS]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ c:real <= a} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY, NOT_EXISTS_THM] THEN ASM_MESON_TAC [], REWRITE_TAC [PROB_EMPTY_IN_EVENTS]]])

  let indicator_fn ← new_definition
    r"indicator_fn (a:A->bool) (x:A) = if x IN a then &1 else &0"

  let RV_PREIMAGE_LT_EQ_UNIONS ← prove
    r"!p (X:A->real) a.
     {x | x IN prob_carrier p /\ X x < a} =
     UNIONS {{x | x IN prob_carrier p /\ X x <= a - inv(&n + &1)} | n IN (:num)}"
    (REPEAT GEN_TAC THEN REWRITE_TAC [UNIONS_GSPEC, EXTENSION, IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"y:A") THEN EQ_TAC THENL [STRIP_TAC THEN MP_TAC (← SPEC (← q r"a - X(y:A):real") REAL_ARCH_INV) THEN ASM_REWRITE_TAC [REAL_SUB_LT] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"inv(&n + &1) <= inv(&n)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE, REAL_OF_NUM_ADD] THEN ASM_ARITH_TAC, ASM_REAL_ARITH_TAC], DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&0 < inv(&n + &1)") MP_TAC THENL [REWRITE_TAC [REAL_LT_INV_EQ] THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]])

  let RV_PREIMAGE_LE ← prove
    r"!p (X:A->real) a.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x <= a} IN prob_events p"
    (SIMP_TAC [random_variable])

  let RV_PREIMAGE_LT ← prove
    r"!p (X:A->real) a.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x < a} IN prob_events p"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [RV_PREIMAGE_LT_EQ_UNIONS] THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_GSPEC, IN_UNIV] THEN GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [random_variable])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"a - inv(&n + &1)"))) THEN REWRITE_TAC [], REWRITE_TAC [SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]])

  let RV_PREIMAGE_GE ← prove
    r"!p (X:A->real) a.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x >= a} IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x >= a} =
     prob_carrier p DIFF {x | x IN prob_carrier p /\ X x < a}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN ASM_CASES_TAC (← q r"(y:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_SIMP_TAC [RV_PREIMAGE_LT]])

  let RV_PREIMAGE_GT ← prove
    r"!p (X:A->real) a.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x > a} IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x > a} =
     prob_carrier p DIFF {x | x IN prob_carrier p /\ X x <= a}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN ASM_CASES_TAC (← q r"(y:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_SIMP_TAC [RV_PREIMAGE_LE]])

  let RV_PREIMAGE_REAL_INTERVAL ← prove
    r"!p (X:A->real) a b.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x IN real_interval(a,b)} IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x IN real_interval(a,b)} =
     {x | x IN prob_carrier p /\ X x > a} INTER
     {x | x IN prob_carrier p /\ X x < b}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM, IN_REAL_INTERVAL] THEN X_GEN_TAC (← q r"y:A") THEN ASM_CASES_TAC (← q r"(y:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_SIMP_TAC [RV_PREIMAGE_GT, RV_PREIMAGE_LT]])

  let REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← SET_RULE (← q r"j SUBSET IMAGE lift s
       ==> IMAGE drop j SUBSET IMAGE drop (IMAGE lift s)")
    prove
      r"!s:real->bool.
         real_open s
         ==> ?D. COUNTABLE D /\
                 (!i. i IN D ==> i SUBSET s /\ ?a b. i = real_interval(a,b)) /\
                 UNIONS D = s"
      (GEN_TAC THEN REWRITE_TAC [REAL_OPEN] THEN DISCH_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP OPEN_COUNTABLE_UNION_OPEN_INTERVALS)) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"D:(real^1->bool)->bool") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"IMAGE (IMAGE drop) D") THEN ASM_SIMP_TAC [COUNTABLE_IMAGE] THEN CONJ_TAC THENL [REWRITE_TAC [FORALL_IN_IMAGE] THEN X_GEN_TAC (← q r"j:real^1->bool") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"j:real^1->bool"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"a:real^1") (X_CHOOSE_THEN (← q r"b:real^1") SUBST_ALL_TAC))) THEN REWRITE_TAC [IMAGE_DROP_INTERVAL] THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (MATCH_MP r1)) THEN REWRITE_TAC [IMAGE_DROP_INTERVAL, (← GSYM IMAGE_o), o_DEF, LIFT_DROP, IMAGE_ID], MESON_TAC []], REWRITE_TAC [(← GSYM IMAGE_UNIONS)] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [(← GSYM IMAGE_o), o_DEF, LIFT_DROP, IMAGE_ID]])

  let RV_PREIMAGE_REAL_OPEN ← prove
    r"!p (X:A->real) t.
     random_variable p X /\ real_open t
     ==> {x | x IN prob_carrier p /\ X x IN t} IN prob_events p"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL)) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"D:(real->bool)->bool") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x IN UNIONS D} =
     UNIONS (IMAGE (\i:real->bool. {x:A | x IN prob_carrier p /\ X x IN i}) D)") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_IMAGE, UNIONS_GSPEC, EXTENSION, IN_ELIM_THM] THEN SET_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN ASM_SIMP_TAC [COUNTABLE_IMAGE] THEN REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN X_GEN_TAC (← q r"i:real->bool") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:real->bool"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"a:real") (X_CHOOSE_THEN (← q r"b:real") SUBST1_TAC)) THEN ASM_SIMP_TAC [RV_PREIMAGE_REAL_INTERVAL])

  let RANDOM_VARIABLE_PREIMAGE_BOREL_IN ← prove
    r"!p (X:A->real).
     random_variable p X <=>
     !b. borel_in euclideanreal b
         ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p"
    (REPEAT GEN_TAC THEN EQ_TAC THENL [DISCH_TAC THEN MATCH_MP_TAC borel_in_INDUCT THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [(← GSYM REAL_OPEN_IN)] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RV_PREIMAGE_REAL_OPEN THEN ASM_REWRITE_TAC [], REWRITE_TAC [TOPSPACE_EUCLIDEANREAL] THEN X_GEN_TAC (← q r"s:real->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x IN (:real) DIFF s} =
       prob_carrier p DIFF {x | x IN prob_carrier p /\ X x IN s}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_UNIV, IN_ELIM_THM] THEN SET_TAC [], MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"u:(real->bool)->bool") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x IN UNIONS u} =
       UNIONS (IMAGE (\s:real->bool. {x:A | x IN prob_carrier p /\ X x IN s}) u)") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_IMAGE, UNIONS_GSPEC, EXTENSION, IN_ELIM_THM] THEN SET_TAC [], MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN ASM_SIMP_TAC [COUNTABLE_IMAGE] THEN REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN ASM_SIMP_TAC []]], DISCH_TAC THEN REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"a:real") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{y:real | y <= a}"))) THEN ANTS_TAC THENL [MATCH_MP_TAC CLOSED_IMP_BOREL_IN THEN REWRITE_TAC [(← GSYM REAL_CLOSED_IN), REAL_CLOSED_HALFSPACE_LE], REWRITE_TAC [IN_ELIM_THM]]])

  let RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE ← prove
    r"!p (X:A->real) g.
     random_variable p X /\
     borel_measurable_map (euclideanreal,euclideanreal) g
     ==> random_variable p (\x. g(X x))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [RANDOM_VARIABLE_PREIMAGE_BOREL_IN] THEN X_GEN_TAC (← q r"b:real->bool") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [borel_measurable_map])) THEN REWRITE_TAC [TOPSPACE_EUCLIDEANREAL] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"b:real->bool"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (g:real->real) (X x) IN b} =
     {x:A | x IN prob_carrier p /\ X x IN {y:real | y IN (:real) /\ g y IN b}}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIV], UNDISCH_TAC (← q r"random_variable p (X:A->real)") THEN REWRITE_TAC [RANDOM_VARIABLE_PREIMAGE_BOREL_IN] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE ← prove
    r"!p (X:A->real) g.
     random_variable p X /\ continuous_map (euclideanreal,euclideanreal) g
     ==> random_variable p (\x. g(X x))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE THEN ASM_SIMP_TAC [CONTINUOUS_IMP_BOREL_MEASURABLE_MAP])

  let RANDOM_VARIABLE_GT_SUFFICIENT ← prove
    r"!p (X:A->real).
     (!a. {x | x IN prob_carrier p /\ X x > a} IN prob_events p)
     ==> random_variable p X"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"a:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x <= a} =
     prob_carrier p DIFF {x | x IN prob_carrier p /\ X x > a}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN ASM_CASES_TAC (← q r"(y:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_SIMP_TAC []])

  let RV_LIMIT_GT_EQ ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < inv(&j + &1) ==> a + inv(&j + &1) <= L ==> L > a")
    prove
      r"!p (X:num->A->real) L a.
       (!x. x IN prob_carrier p ==> ((\n. X n x) ---> L x) sequentially)
       ==> {x | x IN prob_carrier p /\ L x > a} =
           UNIONS {INTERS {{x | x IN prob_carrier p /\ X n x >= a + inv(&j + &1)}
                           | n IN from N} | j,N | T}"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [EXTENSION] THEN X_GEN_TAC (← q r"y:A") THEN REWRITE_TAC [IN_ELIM_THM, UNIONS_GSPEC, INTERS_GSPEC, IN_FROM] THEN REWRITE_TAC [IN_ELIM_THM] THEN EQ_TAC THENL [STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (ISPEC (← q r"y:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN BETA_TAC THEN DISCH_THEN (LABEL_TAC "lim") THEN SUBGOAL_THEN (← q r"?j. ~(j = 0) /\ &0 < inv(&j) /\ inv(&j) < L(y:A) - a") STRIP_ASSUME_TAC THENL [REWRITE_TAC [(← GSYM REAL_ARCH_INV)] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < L(y:A) - (a + inv(&j + &1))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"inv(&j + &1) <= inv(&j)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE, REAL_OF_NUM_ADD] THEN ASM_ARITH_TAC, ASM_REAL_ARITH_TAC], ALL_TAC] THEN REMOVE_THEN "lim" (MP_TAC o (SPEC (← q r"L(y:A) - (a + inv(&j + &1))"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") (LABEL_TAC "ev")) THEN MAP_EVERY EXISTS_TAC [(← q r"j:num"), (← q r"N:num")] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN REMOVE_THEN "ev" (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") (X_CHOOSE_THEN (← q r"N:num") ASSUME_TAC)) THEN SUBGOAL_THEN (← q r"y:A IN prob_carrier p") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC [LE_REFL] THEN SIMP_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"a + inv(&j + &1) <= L(y:A)") MP_TAC THENL [MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_LBOUND) THEN EXISTS_TAC (← q r"\n:num. (X:num->A->real) n y") THEN ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN BETA_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC r1 THEN REWRITE_TAC [REAL_LT_INV_EQ] THEN REAL_ARITH_TAC]])

  let RANDOM_VARIABLE_LIMIT ← prove
    r"!p (X:num->A->real) L.
     (!n. random_variable p (X n)) /\
     (!x. x IN prob_carrier p ==> ((\n. X n x) ---> L x) sequentially)
     ==> random_variable p L"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_GT_SUFFICIENT THEN X_GEN_TAC (← q r"a:real") THEN ASM_SIMP_TAC [RV_LIMIT_GT_EQ] THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_GSPEC, IN_FROM] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC RV_PREIMAGE_GE THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\n. {x:A | x IN prob_carrier p /\
        (X:num->A->real) n x >= a + inv(&j + &1)}) (:num)") THEN CONJ_TAC THENL [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_UNIV] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []], REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_FROM] THEN MAP_EVERY EXISTS_TAC [(← q r"{x:A | x IN prob_carrier p /\ (X:num->A->real) N x >= a + inv(&j + &1)}"), (← q r"N:num")] THEN REWRITE_TAC [LE_REFL]], MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\(j,N). INTERS {{x:A | x IN prob_carrier p /\
                 X n x >= a + inv(&j + &1)} | n IN from N}) (:num#num)") THEN CONJ_TAC THENL [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [(← GSYM CROSS_UNIV)] THEN MATCH_MP_TAC COUNTABLE_CROSS THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_UNIV] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"(j:num,N:num)") THEN REWRITE_TAC []]])

  let RANDOM_VARIABLE_NEG ← prove
    r"!p:A prob_space X.
      random_variable p X ==> random_variable p (\x. --(X x))"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. --y")] RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_NEG THEN REWRITE_TAC [CONTINUOUS_MAP_ID])

  let RANDOM_VARIABLE_SCALE ← prove
    r"!p:A prob_space X c.
      random_variable p X /\ &0 < c
      ==> random_variable p (\x. c * X x)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"\y:real. c * y")] RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC CONTINUOUS_MAP_REAL_LMUL THEN REWRITE_TAC [CONTINUOUS_MAP_ID])

  let PROB_INDEXED_UNION_IN_EVENTS ← prove
    r"!p:A prob_space A.
      (!n:num. A n IN prob_events p)
      ==> UNIONS {A n | n IN (:num)} IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIV] THEN ASM_MESON_TAC [], REWRITE_TAC [SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]])

  let PROB_INDEXED_INTER_IN_EVENTS ← prove
    r"!p:A prob_space A.
      (!n:num. A n IN prob_events p)
      ==> INTERS {A n | n IN (:num)} IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIV] THEN ASM_MESON_TAC [], REWRITE_TAC [SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY, IN_UNIV] THEN MESON_TAC []])

  let PROB_FINITE_INDEXED_UNION_IN_EVENTS ← prove
    r"!p:A prob_space (A:num->A->bool) n.
      (!i. i <= n ==> A i IN prob_events p)
      ==> UNIONS (IMAGE A (0..n)) IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [IN_NUMSEG])) THEN ARITH_TAC, MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC [FINITE_NUMSEG]])

  let PROB_FINITE_SUBADDITIVE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(b:real) <= c ==> a + b <= c + a")
    let r2 ← ARITH_RULE (← q r"0 <= SUC n")
    let r3 ← ARITH_RULE (← q r"0 <= SUC n")
    prove
      r"!p:A prob_space (A:num->A->bool) n.
        (!i. i <= n ==> A i IN prob_events p)
        ==> prob p (UNIONS (IMAGE A (0..n))) <= sum (0..n) (\i. prob p (A i))"
      (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [NUMSEG_SING, IMAGE_CLAUSES, UNIONS_INSERT, UNIONS_0] THEN REWRITE_TAC [SUM_SING, UNION_EMPTY] THEN TRY BETA_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, DISCH_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r3] THEN REWRITE_TAC [NUMSEG_CLAUSES, r2] THEN REWRITE_TAC [IMAGE_CLAUSES, UNIONS_INSERT] THEN TRY BETA_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob p (A (SUC n):A->bool) +
                  prob p (UNIONS (IMAGE (A:num->A->bool) (0..n)))") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_SUBADDITIVE THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC, MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_NUMSEG] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC [FINITE_NUMSEG]]], MATCH_MP_TAC r1 THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]])

  let INCREASING_MONO ← prove
    r"!(A:num->A->bool) m n.
      (!k. A k SUBSET A (SUC k)) /\ m <= n ==> A m SUBSET A n"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [SIMP_TAC [LE, SUBSET_REFL], STRIP_TAC THEN ASM_CASES_TAC (← q r"m = SUC n") THENL [ASM_REWRITE_TAC [SUBSET_REFL], MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"(A:num->A->bool) n") THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_ARITH_TAC], ASM_MESON_TAC []]]])

  let INCREASING_UNION_DECOMP ← prove
    r"!(A:num->A->bool).
      (!n. A n SUBSET A (SUC n))
      ==> UNIONS {A n | n IN (:num)} =
          A 0 UNION UNIONS {A (SUC n) DIFF A n | n IN (:num)}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [EXTENSION, IN_UNION, UNIONS_GSPEC, IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") MP_TAC) THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [DISCH_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC [], DISCH_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN A (n:num)") THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], DISJ2_TAC THEN EXISTS_TAC (← q r"n:num") THEN REWRITE_TAC [IN_DIFF] THEN ASM_REWRITE_TAC []]], DISCH_THEN DISJ_CASES_TAC THENL [EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [], FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"n:num") MP_TAC) THEN REWRITE_TAC [IN_DIFF] THEN STRIP_TAC THEN EXISTS_TAC (← q r"SUC n") THEN ASM_REWRITE_TAC []]])

  let INCREASING_A0_DISJOINT_DIFFS ← prove
    r"!(A:num->A->bool).
      (!n. A n SUBSET A (SUC n))
      ==> DISJOINT (A 0) (UNIONS {A (SUC n) DIFF A n | n IN (:num)})"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, UNIONS_GSPEC, IN_ELIM_THM, IN_UNIV, IN_DIFF] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN A 0") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [NOT_EXISTS_THM, DE_MORGAN_THM] THEN X_GEN_TAC (← q r"n:num") THEN DISJ2_TAC THEN SUBGOAL_THEN (← q r"(A:num->A->bool) 0 SUBSET A n") ASSUME_TAC THENL [MATCH_MP_TAC INCREASING_MONO THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [LE_0]], RULE_ASSUM_TAC (REWRITE_RULE [SUBSET]) THEN ASM_MESON_TAC []])

  let PROB_CONTINUITY_FROM_BELOW ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x - a - b = x - (a + b):real")
    prove
      r"!p:A prob_space A.
        (!n. A n IN prob_events p) /\
        (!n. A n SUBSET A (SUC n))
        ==> ((\n. prob p (A n)) --->
             prob p (UNIONS {A n | n IN (:num)})) sequentially"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"B = \n:num. A(SUC n) DIFF (A:num->A->bool) n") THEN SUBGOAL_THEN (← q r"!n:num. (B:num->A->bool) n IN prob_events (p:A prob_space)") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "B" THEN REWRITE_TAC [] THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i j. ~(i = j) ==> DISJOINT ((B:num->A->bool) i) (B j)") ASSUME_TAC THENL [EXPAND_TAC "B" THEN REWRITE_TAC [] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_DIFF] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"i:num < j") THENL [SUBGOAL_THEN (← q r"(A:num->A->bool) (SUC i) SUBSET A j") MP_TAC THENL [MATCH_MP_TAC INCREASING_MONO THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_ARITH_TAC], REWRITE_TAC [SUBSET] THEN MESON_TAC []], SUBGOAL_THEN (← q r"(A:num->A->bool) (SUC j) SUBSET A i") MP_TAC THENL [MATCH_MP_TAC INCREASING_MONO THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_ARITH_TAC], REWRITE_TAC [SUBSET] THEN MESON_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS {(B:num->A->bool) n | n IN (:num)} IN
                    prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (UNIONS {(A:num->A->bool) n | n IN (:num)}) =
        prob p (A 0) + prob p (UNIONS {(B:num->A->bool) n | n IN (:num)})") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"UNIONS {(A:num->A->bool) n | n IN (:num)} =
                     A 0 UNION UNIONS {(B:num->A->bool) n | n IN (:num)}") SUBST1_TAC THENL [EXPAND_TAC "B" THEN REWRITE_TAC [] THEN MATCH_MP_TAC INCREASING_UNION_DECOMP THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_ADDITIVE THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "B" THEN REWRITE_TAC [] THEN MATCH_MP_TAC INCREASING_A0_DISJOINT_DIFFS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!N. sum (0..N) (\n. prob (p:A prob_space) ((B:num->A->bool) n)) =
            prob p ((A:num->A->bool) (SUC N)) - prob p (A 0)") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"!n. prob (p:A prob_space) ((B:num->A->bool) n) =
                          prob p ((A:num->A->bool) (SUC n)) - prob p (A n)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN EXPAND_TAC "B" THEN REWRITE_TAC [] THEN MATCH_MP_TAC PROB_DIFF_SUBSET THEN ASM_REWRITE_TAC [], REWRITE_TAC [ADD1, SUM_DIFFS_ALT, LE_0]], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"B:num->A->bool")] PROB_COUNTABLY_ADDITIVE) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_sums, FROM_0, INTER_UNIV, REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN EXISTS_TAC (← q r"SUC N0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?m:num. n = SUC m /\ N0 <= m") (CHOOSE_THEN STRIP_ASSUME_TAC) THENL [EXISTS_TAC (← q r"n - 1") THEN ASM_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"m:num"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_ASSUM (SUBST1_TAC o (checkM (fun z2 => (do let z3 ← (do let z4 ← (pure z2); pure (concl z4)); pure (is_eq z3))))) THEN REWRITE_TAC [r1] THEN ASM_REWRITE_TAC [])

  let PROB_CONTINUITY_FROM_ABOVE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(a - x) - (a - y):real = --(x - y)")
    prove
      r"!p:A prob_space A.
        (!n. A n IN prob_events p) /\
        (!n. A (SUC n) SUBSET A n)
        ==> ((\n. prob p (A n)) --->
             prob p (INTERS {A n | n IN (:num)})) sequentially"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"C = \n:num. (A:num->A->bool) 0 DIFF A n") THEN SUBGOAL_THEN (← q r"!n:num. (A:num->A->bool) n SUBSET A 0") ASSUME_TAC THENL [INDUCT_TAC THEN REWRITE_TAC [SUBSET_REFL] THEN ASM_MESON_TAC [SUBSET_TRANS], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. (C:num->A->bool) n IN prob_events (p:A prob_space)") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "C" THEN REWRITE_TAC [] THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. (C:num->A->bool) n SUBSET C(SUC n)") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "C" THEN REWRITE_TAC [] THEN ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"INTERS {(A:num->A->bool) n | n IN (:num)} SUBSET A 0") ASSUME_TAC THENL [REWRITE_TAC [SUBSET, IN_INTERS, IN_ELIM_THM, IN_UNIV] THEN GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(A:num->A->bool) 0"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"0") THEN REWRITE_TAC [], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"INTERS {(A:num->A->bool) n | n IN (:num)} IN
                    prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. prob (p:A prob_space) ((C:num->A->bool) n) =
                         prob p ((A:num->A->bool) 0) - prob p (A n)") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "C" THEN REWRITE_TAC [] THEN MATCH_MP_TAC PROB_DIFF_SUBSET THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (UNIONS {(C:num->A->bool) n | n IN (:num)}) =
        prob p ((A:num->A->bool) 0) -
        prob p (INTERS {A n | n IN (:num)})") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"UNIONS {(C:num->A->bool) n | n IN (:num)} =
         (A:num->A->bool) 0 DIFF INTERS {A n | n IN (:num)}") SUBST1_TAC THENL [EXPAND_TAC "C" THEN REWRITE_TAC [] THEN REWRITE_TAC [EXTENSION] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [IN_UNIONS, IN_DIFF, IN_INTERS, IN_ELIM_THM, IN_UNIV] THEN EQ_TAC THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"S:A->bool") (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"m:num") ASSUME_TAC) MP_TAC)) THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC [IN_DIFF] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [NOT_FORALL_THM] THEN EXISTS_TAC (← q r"(A:num->A->bool) m") THEN REWRITE_TAC [NOT_IMP] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [], ASM_REWRITE_TAC []], STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_FORALL_THM])) THEN REWRITE_TAC [NOT_IMP] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"S:A->bool") (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"m:num") ASSUME_TAC) ASSUME_TAC)) THEN FIRST_X_ASSUM (fun th => SUBST_ALL_TAC th) THEN EXISTS_TAC (← q r"(A:num->A->bool) 0 DIFF A m") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [], REWRITE_TAC [IN_DIFF] THEN ASM_REWRITE_TAC []]], MATCH_MP_TAC PROB_DIFF_SUBSET THEN ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"C:num->A->bool")] PROB_CONTINUITY_FROM_BELOW) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [] THEN ASM_REWRITE_TAC [r1, REAL_ABS_NEG])

  let distribution ← new_definition
    r"distribution (p:A prob_space) (X:A->real) (b:real->bool) =
   prob p {x | x IN prob_carrier p /\ X x IN b}"

  let DISTRIBUTION_IN_EVENTS ← prove
    r"!p (X:A->real) b.
     random_variable p X /\ borel_in euclideanreal b
     ==> {x | x IN prob_carrier p /\ X x IN b} IN prob_events p"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"b:real->bool") (← REWRITE_RULE [RANDOM_VARIABLE_PREIMAGE_BOREL_IN] th)))) THEN ASM_REWRITE_TAC [])

  let DISTRIBUTION_POS ← prove
    r"!p (X:A->real) b.
     random_variable p X /\ borel_in euclideanreal b
     ==> &0 <= distribution p X b"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [distribution] THEN MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC DISTRIBUTION_IN_EVENTS THEN ASM_REWRITE_TAC [])

  let DISTRIBUTION_LE_1 ← prove
    r"!p (X:A->real) b.
     random_variable p X /\ borel_in euclideanreal b
     ==> distribution p X b <= &1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [distribution] THEN MATCH_MP_TAC PROB_LE_1 THEN MATCH_MP_TAC DISTRIBUTION_IN_EVENTS THEN ASM_REWRITE_TAC [])

  let DISTRIBUTION_UNIV ← prove
    r"!p (X:A->real). distribution p X (:real) = &1"
    (REPEAT GEN_TAC THEN REWRITE_TAC [distribution, IN_UNIV] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p} = prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM], REWRITE_TAC [PROB_SPACE]])

  let DISTRIBUTION_EMPTY ← prove
    r"!p (X:A->real). distribution p X {} = &0"
    (REPEAT GEN_TAC THEN REWRITE_TAC [distribution, NOT_IN_EMPTY, EMPTY_GSPEC, PROB_EMPTY])

  let DISTRIBUTION_MONO ← prove
    r"!p (X:A->real) b c.
     random_variable p X /\ borel_in euclideanreal b /\
     borel_in euclideanreal c /\ b SUBSET c
     ==> distribution p X b <= distribution p X c"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [distribution] THEN MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC DISTRIBUTION_IN_EVENTS THEN ASM_REWRITE_TAC [], MATCH_MP_TAC DISTRIBUTION_IN_EVENTS THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM SET_TAC []])

  let DISTRIBUTION_COUNTABLY_ADDITIVE ← prove
    r"!p (X:A->real) B.
     random_variable p X /\ (!n. borel_in euclideanreal (B n)) /\
     (!i j. ~(i = j) ==> DISJOINT (B i) (B j))
     ==> ((\n. distribution p X (B n)) real_sums
          distribution p X (UNIONS {B n | n IN (:num)})) (from 0)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [distribution] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x IN UNIONS {(B:num->real->bool) n | n IN (:num)}} =
     UNIONS {{x:A | x IN prob_carrier p /\ X x IN B n} | n IN (:num)}") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_GSPEC, EXTENSION, IN_ELIM_THM] THEN SET_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. {x:A | x IN prob_carrier p /\ X x IN (B:num->real->bool) n}")] PROB_COUNTABLY_ADDITIVE) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC DISTRIBUTION_IN_EVENTS THEN ASM_REWRITE_TAC [], MAP_EVERY X_GEN_TAC [(← q r"i:num"), (← q r"j:num")] THEN DISCH_TAC THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, IN_ELIM_THM, NOT_IN_EMPTY] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"i:num"), (← q r"j:num")])) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY] THEN ASM SET_TAC []], REWRITE_TAC []])

  let JOINT_RECTANGLE_IN_EVENTS ← prove
    r"!p (X:A->real) Y a b.
     random_variable p X /\ random_variable p Y
     ==> {w | w IN prob_carrier p /\ X w <= a /\ Y w <= b} IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{w:A | w IN prob_carrier p /\ X w <= a /\ Y w <= b} =
    {w | w IN prob_carrier p /\ X w <= a} INTER
    {w | w IN prob_carrier p /\ Y w <= b}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THEN FIRST_X_ASSUM (fun th => MP_TAC th THEN FIRST_X_ASSUM (fun th2 => MP_TAC th2)) THEN REWRITE_TAC [random_variable] THEN MESON_TAC [])

  let joint_distribution_fn ← new_definition
    r"joint_distribution_fn (p:A prob_space) (X:A->real) (Y:A->real)
                         (a:real) (b:real) =
   prob p {w | w IN prob_carrier p /\ X w <= a /\ Y w <= b}"

  let JOINT_DISTRIBUTION_SYM ← prove
    r"!p (X:A->real) Y a b.
     joint_distribution_fn p X Y a b = joint_distribution_fn p Y X b a"
    (REPEAT GEN_TAC THEN REWRITE_TAC [joint_distribution_fn] THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN MESON_TAC [])

  -- @@RETURN BEGIN
  return { random_variable, RANDOM_VARIABLE_CONST, indicator_fn,
           RV_PREIMAGE_LT_EQ_UNIONS, RV_PREIMAGE_LE, RV_PREIMAGE_LT, RV_PREIMAGE_GE,
           RV_PREIMAGE_GT, RV_PREIMAGE_REAL_INTERVAL,
           REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL, RV_PREIMAGE_REAL_OPEN,
           RANDOM_VARIABLE_PREIMAGE_BOREL_IN, RANDOM_VARIABLE_BOREL_MEASURABLE_COMPOSE,
           RANDOM_VARIABLE_CONTINUOUS_MAP_COMPOSE, RANDOM_VARIABLE_GT_SUFFICIENT,
           RV_LIMIT_GT_EQ, RANDOM_VARIABLE_LIMIT, RANDOM_VARIABLE_NEG,
           RANDOM_VARIABLE_SCALE, PROB_INDEXED_UNION_IN_EVENTS,
           PROB_INDEXED_INTER_IN_EVENTS, PROB_FINITE_INDEXED_UNION_IN_EVENTS,
           PROB_FINITE_SUBADDITIVE, INCREASING_MONO, INCREASING_UNION_DECOMP,
           INCREASING_A0_DISJOINT_DIFFS, PROB_CONTINUITY_FROM_BELOW,
           PROB_CONTINUITY_FROM_ABOVE, distribution, DISTRIBUTION_IN_EVENTS,
           DISTRIBUTION_POS, DISTRIBUTION_LE_1, DISTRIBUTION_UNIV, DISTRIBUTION_EMPTY,
           DISTRIBUTION_MONO, DISTRIBUTION_COUNTABLY_ADDITIVE, JOINT_RECTANGLE_IN_EVENTS,
           joint_distribution_fn, JOINT_DISTRIBUTION_SYM }
  -- @@RETURN END

end HolProbability.RandomVariables

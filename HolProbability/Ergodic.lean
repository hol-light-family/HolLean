/- ========================================================================= -/
/- Probability: Ergodic theory: Birkhoff's Ergodic Theorem (Wiedijk #66).  -/
/- ========================================================================= -/
/- File: HolProbability/Ergodic.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Probability/ergodic.ml` (18bf208), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/prob/ml2lean.py (disclosed; the user agreed to a converter for Probability/,
  2026-12-20) and checked against the .ml (quotations and tokens) and by
  tools/probergodicdiff; the rest is by hand.  Its `needs` closure is
  Library/binomial.ml, Library/frag.ml, Library/wo.ml, Library/card.ml, Library/prime.ml, Library/grouptheory.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Library/iter.ml, Multivariate/metric.ml, Multivariate/homology.ml, Library/matroids.ml, Multivariate/vectors.ml, Library/permutations.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Multivariate/lpspaces.ml, 100/fourier.ml, 100/inclusion_exclusion.ml, Probability/measure.ml, Probability/random_variables.ml, Probability/independence.ml, Probability/expectation.ml, Probability/martingales.ml, Probability/martingale_convergence.ml, Probability/characteristic_functions.ml, Probability/clt.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionProbability.Ergodic fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left; where a proof applies rules that print or use
  counters (MESON, ARITH_RULE, ...) they are bound first, in OCaml's order.
-/

import HolProbability.Prelude
import HolLibrary.Binomial
import HolLibrary.Frag
import HolLibrary.Wo
import HolLibrary.Card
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
import HolMultiLib.LpSpaces
import HolMultiLib.Fourier
import HolLibrary.InclusionExclusion
import HolProbability.Measure
import HolProbability.RandomVariables
import HolProbability.Independence
import HolProbability.Expectation
import HolProbability.Martingales
import HolProbability.MartingaleConvergence
import HolProbability.CharacteristicFunctions
import HolProbability.Clt

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolProbability.Prelude
open HolProbability.Measure
open HolProbability.RandomVariables
open HolProbability.Independence
open HolProbability.Expectation
open HolProbability.Martingales
open HolProbability.MartingaleConvergence
open HolProbability.CharacteristicFunctions
open HolProbability.Clt

namespace HolProbability.Ergodic

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD1 ADD_CLAUSES ADD_SYM ALMOST_SURELY_SUBSET ARITH BETA_THM
   BOUNDED_NN_EXPECTATION_GE_SIMPLE CONTRAPOS_THM CONVERGENT_EQ_CAUCHY
   COUNTABLE_AS_IMAGE COUNTABLE_CROSS COUNTABLE_IMAGE COUNTABLE_RATIONAL
   COUNTABLE_SUBSET CROSS DE_MORGAN_THM DIST_LIFT DOMINATED_CONVERGENCE
   DOMINATED_CONVERGENCE_AE ELEMENT_LE_SUP ETA_AX EVENTUALLY_SEQUENTIALLY
   EXISTS_IN_GSPEC EXISTS_IN_IMAGE EXISTS_PAIR_THM EXPECTATION_ABS_BOUND
   EXPECTATION_ADD EXPECTATION_CARRIER_INDICATOR EXPECTATION_CMUL
   EXPECTATION_CONST EXPECTATION_EXT EXPECTATION_INDICATOR EXPECTATION_MONO
   EXPECTATION_NEG EXPECTATION_POS EXPECTATION_SUB EXPECTATION_SUM EXTENSION
   FINITE_NUMSEG FINITE_SUBSET FORALL_IN_IMAGE FORALL_PAIR_THM FST FUN_EQ_THM GE
   IMAGE_EQ_EMPTY IMP_IMP IN INF_APPROACH INF_LE_ELEMENT INF_UNIQUE
   INTEGRABLE_ABS INTEGRABLE_ADD INTEGRABLE_BOUNDED INTEGRABLE_CMUL
   INTEGRABLE_CONST INTEGRABLE_DOMINATED INTEGRABLE_IMP_RANDOM_VARIABLE
   INTEGRABLE_INDICATOR INTEGRABLE_MAX INTEGRABLE_MIN
   INTEGRABLE_MUL_INDICATOR_FN INTEGRABLE_NEG INTEGRABLE_NEG_PART
   INTEGRABLE_POS_PART INTEGRABLE_SUB INTEGRABLE_SUM IN_DIFF IN_ELIM_THM
   IN_IMAGE IN_INTER IN_INTERS IN_NUMSEG IN_UNION IN_UNIONS IN_UNIV ITER LE_0
   LE_ADD LE_ADDR LE_REFL LE_SUC LIFT_DROP LIM_SEQUENTIALLY LT_0 MAX
   MCT_NN_EXPECTATION MEMBER_NOT_EMPTY MONO_EXISTS
   NN_EXPECTATION_INTEGRABLE_BOUND NN_EXPECTATION_LE_FROM_SIMPLE
   NN_EXPECTATION_MONO NONNEG_SIMPLE_FN_APPROX_CONVERGES
   NONNEG_SIMPLE_FN_APPROX_MONO NONNEG_SIMPLE_FN_APPROX_NONNEG
   NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV NOT_EXISTS_THM NOT_FORALL_THM NOT_IMP
   NOT_IN_EMPTY NOT_SUC NULL_EVENT_COUNTABLE_UNION NULL_EVENT_UNION
   NUM_COUNTABLE PAIR_EQ PROB_CARRIER_IN_EVENTS PROB_CARRIER_NONEMPTY PROB_COMPL
   PROB_COUNTABLE_INTERS_IN_EVENTS PROB_COUNTABLE_UNION_IN_EVENTS
   PROB_DIFF_IN_EVENTS PROB_EMPTY PROB_EVENT_SUBSET PROB_INDEXED_UNION_IN_EVENTS
   PROB_MONO PROB_POSITIVE PROB_SPACE_SIGMA_ALGEBRA PROB_SUBADDITIVE
   PROB_UNION_IN_EVENTS RANDOM_VARIABLE_ABS RANDOM_VARIABLE_ADD
   RANDOM_VARIABLE_CONST RANDOM_VARIABLE_MAX RANDOM_VARIABLE_MIN
   RANDOM_VARIABLE_NEG RANDOM_VARIABLE_POW RANDOM_VARIABLE_REAL_LIMINF
   RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED RANDOM_VARIABLE_SUB RANDOM_VARIABLE_SUM
   RATIONAL_BETWEEN RATIONAL_CLOSED REALLIM_ABS REALLIM_LBOUND
   REALLIM_NULL_COMPARISON REALLIM_NULL_LMUL REALLIM_POW REALLIM_SEQUENTIALLY : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (REALLIM_SUB REALLIM_UNIQUE REAL_ABS_ABS REAL_ABS_INV REAL_ABS_LE REAL_ABS_MUL
   REAL_ABS_NEG REAL_ABS_NUM REAL_ABS_NZ REAL_ABS_POS REAL_ABS_POW REAL_ABS_SUB
   REAL_ADD_LDISTRIB REAL_ADD_LID REAL_ARCH REAL_ARCH_INV REAL_ARCH_INV_SUC
   REAL_ARCH_SIMPLE REAL_INV_INV REAL_INV_MUL REAL_LET_TRANS REAL_LE_ANTISYM
   REAL_LE_INF REAL_LE_INF_SUBSET REAL_LE_INV REAL_LE_INV2 REAL_LE_INV_EQ
   REAL_LE_LMUL REAL_LE_MIN REAL_LE_MUL REAL_LE_MUL2 REAL_LE_NEG2 REAL_LE_POW_2
   REAL_LE_RDIV_EQ REAL_LE_REFL REAL_LE_RMUL REAL_LE_SQUARE REAL_LE_SUP
   REAL_LE_TRANS REAL_LIMINF_SUB_CONST REAL_LTE_TRANS REAL_LT_ADDR REAL_LT_DIV
   REAL_LT_IMP_LE REAL_LT_INV REAL_LT_INV2 REAL_LT_INV_EQ REAL_LT_LCANCEL_IMP
   REAL_LT_LMUL REAL_LT_LMUL_EQ REAL_LT_MUL REAL_LT_MUL2 REAL_LT_NEG2
   REAL_MUL_AC REAL_MUL_ASSOC REAL_MUL_LID REAL_MUL_LINV REAL_MUL_LZERO
   REAL_MUL_RID REAL_MUL_RINV REAL_MUL_RNEG REAL_MUL_RZERO REAL_MUL_SYM
   REAL_NEG_NEG REAL_NOT_LE REAL_NOT_LT REAL_OF_NUM_ADD REAL_OF_NUM_EQ
   REAL_OF_NUM_LE REAL_OF_NUM_LT REAL_OF_NUM_MUL REAL_OF_NUM_SUC REAL_POS
   REAL_POW2_ABS REAL_POW_2 REAL_POW_LE2 REAL_POW_MUL REAL_SUB_LDISTRIB
   REAL_SUB_LZERO REAL_SUB_RZERO REAL_SUP_BOUNDS REAL_SUP_LE REAL_SUP_LE_SUBSET
   RIGHT_IMP_FORALL_THM RV_LE_EVENT SIGMA_ALGEBRA_COMPL SIGMA_ALGEBRA_DIFF
   SIGMA_ALGEBRA_INTER SIGMA_ALGEBRA_UNION_COUNTABLE SIMPLE_MCT_NN_EXPECTATION
   SKOLEM_THM SND SUBSET SUBSET_ANTISYM SUBSET_TRANS SUB_0 SUM_ABS_LE
   SUM_ABS_NUMSEG SUM_ADD_NUMSEG SUM_CLAUSES_LEFT SUM_CLAUSES_NUMSEG
   SUM_CONST_NUMSEG SUM_EQ SUM_EQ_NUMSEG SUM_LE_NUMSEG SUM_LMUL SUM_NEG
   SUM_OFFSET SUM_POS_LE_NUMSEG SUM_RMUL SUM_SING_NUMSEG SUM_SUB_NUMSEG
   SUM_SUPERSET SUP_APPROACH SUP_FINITE SUP_UNIQUE TRANSITIVE_STEPWISE_LE
   TRIVIAL_LIMIT_SEQUENTIALLY UNIV_NOT_EMPTY almost_surely cauchy expectation
   indicator_fn integrable null_event prob_carrier random_variable real_div
   real_ge real_gt real_liminf real_limsup real_sub sigma_algebra
   simple_expectation simple_rv sub_sigma_algebra tendsto_real : thm)
  deriving Inhabited

/-- What ergodic.ml uses from Session besides theorems. -/
structure ErgodicDeps where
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
/- ergodic.ml phrases from line 15 to 774                                 -/
/- ---------------------------------------------------------------------- -/

structure Ergodic01 where
  -- @@FIELDS
  ITER_ADD : thm
  ITER_1 : thm
  REAL_LE_EPSILON : thm
  measure_preserving : thm
  invariant_event : thm
  ergodic : thm
  MEASURE_PRESERVING_CARRIER : thm
  MEASURE_PRESERVING_EVENTS : thm
  MEASURE_PRESERVING_PROB : thm
  MEASURE_PRESERVING_ITER : thm
  RANDOM_VARIABLE_COMP_MP : thm
  RANDOM_VARIABLE_ITER_COMP_MP : thm
  RV_STRICT_INEQ_EVENT : thm
  RV_LEVEL_SET_EVENT : thm
  SIMPLE_EXPECTATION_COMP_PRESERVED : thm
  SIMPLE_RV_COMP_MP : thm
  NN_EXPECTATION_COMP_PRESERVED_BOUNDED : thm
  NN_EXPECTATION_COMP_PRESERVED : thm
  INTEGRABLE_COMP_MP : thm
  EXPECTATION_COMP_PRESERVED : thm
  EXPECTATION_ITER_COMP_PRESERVED : thm
  ERGODIC_SUM_INTEGRABLE : thm
  ERGODIC_SUM_EXPECTATION : thm
  ERGODIC_AVG_INTEGRABLE : thm
  ERGODIC_AVG_EXPECTATION : thm
  INVARIANT_EVENTS_SUB_SIGMA_ALGEBRA : thm
  ergodic_maxsum : thm
  ERGODIC_MAXSUM_POS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupErgodic01 [HolBase] (D : ErgodicDeps) :
    ExceptT String IO Ergodic01 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_RULE, define, new_definition,
        num_CONV, .. } := D
  let { ADD1, ADD_CLAUSES, BOUNDED_NN_EXPECTATION_GE_SIMPLE, CONTRAPOS_THM,
        COUNTABLE_IMAGE, COUNTABLE_SUBSET, EVENTUALLY_SEQUENTIALLY, EXPECTATION_CMUL,
        EXPECTATION_SUM, EXTENSION, FINITE_SUBSET, FUN_EQ_THM, IMP_IMP,
        INTEGRABLE_BOUNDED, INTEGRABLE_CMUL, INTEGRABLE_CONST, INTEGRABLE_MIN,
        INTEGRABLE_NEG_PART, INTEGRABLE_POS_PART, INTEGRABLE_SUM, IN_DIFF, IN_ELIM_THM,
        IN_IMAGE, IN_UNIONS, IN_UNIV, ITER, LE_REFL, MCT_NN_EXPECTATION,
        NN_EXPECTATION_INTEGRABLE_BOUND, NN_EXPECTATION_LE_FROM_SIMPLE,
        NN_EXPECTATION_MONO, NONNEG_SIMPLE_FN_APPROX_CONVERGES,
        NONNEG_SIMPLE_FN_APPROX_MONO, NONNEG_SIMPLE_FN_APPROX_NONNEG,
        NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV, NOT_FORALL_THM, NOT_IN_EMPTY, NOT_SUC,
        NUM_COUNTABLE, PROB_CARRIER_IN_EVENTS, PROB_DIFF_IN_EVENTS, PROB_EMPTY,
        PROB_EVENT_SUBSET, PROB_SPACE_SIGMA_ALGEBRA, RANDOM_VARIABLE_ABS,
        RANDOM_VARIABLE_CONST, RANDOM_VARIABLE_MAX, RANDOM_VARIABLE_MIN,
        RANDOM_VARIABLE_NEG, .. } := D.core1
  let { REALLIM_UNIQUE, REAL_ABS_POS, REAL_ARCH_INV_SUC, REAL_ARCH_SIMPLE, REAL_LE_MIN,
        REAL_LE_REFL, REAL_LE_TRANS, REAL_LT_INV, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_LINV, REAL_MUL_RZERO, REAL_NOT_LT, REAL_OF_NUM_EQ, REAL_OF_NUM_LE,
        REAL_OF_NUM_SUC, SIGMA_ALGEBRA_COMPL, SIGMA_ALGEBRA_UNION_COUNTABLE,
        SIMPLE_MCT_NN_EXPECTATION, SUBSET, SUBSET_ANTISYM, SUB_0, SUM_CONST_NUMSEG,
        SUM_SUPERSET, SUP_FINITE, TRIVIAL_LIMIT_SEQUENTIALLY, expectation, integrable,
        prob_carrier, random_variable, sigma_algebra, simple_expectation, simple_rv,
        sub_sigma_algebra, tendsto_real, .. } := D.core2
  -- @@SCOPE END

  let ITER_ADD ← prove
    r"!f:A->A m n x. ITER (m + n) f x = ITER m f (ITER n f x)"
    (GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [ADD_CLAUSES, ITER])

  let ITER_1 ← prove
    r"!f:A->A x. ITER 1 f x = f x"
    (REWRITE_TAC [(← ExceptT.mk (num_CONV (← q r"1"))), ITER])

  let REAL_LE_EPSILON ← prove
    r"!x y:real. (!e. &0 < e ==> x <= y + e) ==> x <= y"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(x - y) / &2"))) THEN ASM_REAL_ARITH_TAC)

  let measure_preserving ← new_definition
    r"measure_preserving (p:A prob_space) (tt:A->A) <=>
   (!x. x IN prob_carrier p ==> tt x IN prob_carrier p) /\
   (!A. A IN prob_events p ==>
        {x | x IN prob_carrier p /\ tt x IN A} IN prob_events p) /\
   (!A. A IN prob_events p ==>
        prob p {x | x IN prob_carrier p /\ tt x IN A} = prob p A)"

  let invariant_event ← new_definition
    r"invariant_event (p:A prob_space) (tt:A->A) (A:A->bool) <=>
   A IN prob_events p /\
   {x | x IN prob_carrier p /\ tt x IN A} = A"

  let ergodic ← new_definition
    r"ergodic (p:A prob_space) (tt:A->A) <=>
   measure_preserving p tt /\
   (!A. invariant_event p tt A ==> prob p A = &0 \/ prob p A = &1)"

  let MEASURE_PRESERVING_CARRIER ← prove
    r"!p:A prob_space tt. measure_preserving p tt
    ==> (!x. x IN prob_carrier p ==> tt x IN prob_carrier p)"
    (REWRITE_TAC [measure_preserving] THEN MESON_TAC [])

  let MEASURE_PRESERVING_EVENTS ← prove
    r"!p:A prob_space tt A. measure_preserving p tt /\ A IN prob_events p
    ==> {x | x IN prob_carrier p /\ tt x IN A} IN prob_events p"
    (REWRITE_TAC [measure_preserving] THEN MESON_TAC [])

  let MEASURE_PRESERVING_PROB ← prove
    r"!p:A prob_space tt A. measure_preserving p tt /\ A IN prob_events p
    ==> prob p {x | x IN prob_carrier p /\ tt x IN A} = prob p A"
    (REWRITE_TAC [measure_preserving] THEN MESON_TAC [])

  let MEASURE_PRESERVING_ITER ← prove
    r"!p:A prob_space tt n. measure_preserving p tt
    ==> measure_preserving p (ITER n tt)"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [DISCH_TAC THEN REWRITE_TAC [ITER, measure_preserving] THEN SUBGOAL_THEN (← q r"!A:A->bool. A IN prob_events p ==>
     {x | x IN prob_carrier p /\ x IN A} = A") (fun th => SIMP_TAC [th]) THEN REPEAT STRIP_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [MESON_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"A:A->bool")] PROB_EVENT_SUBSET) THEN ASM_REWRITE_TAC [SUBSET] THEN ASM_MESON_TAC []], DISCH_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (ITER n tt)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [measure_preserving, ITER] THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(ITER n (tt:A->A) x) IN prob_carrier p") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"ITER n (tt:A->A)")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"A:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ tt (ITER n tt x) IN A} =
      {x | x IN prob_carrier p /\ ITER n tt x IN
        {y | y IN prob_carrier p /\ tt y IN A}}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"ITER n (tt:A->A)")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], MESON_TAC []], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"ITER n (tt:A->A)"), (← q r"{y:A | y IN prob_carrier p /\ tt y IN (A:A->bool)}")] MEASURE_PRESERVING_EVENTS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"A:A->bool")] MEASURE_PRESERVING_EVENTS) THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"A:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ tt (ITER n tt x) IN A} =
      {x | x IN prob_carrier p /\ ITER n tt x IN
        {y | y IN prob_carrier p /\ tt y IN A}}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"ITER n (tt:A->A)")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], MESON_TAC []], SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ tt y IN (A:A->bool)}
       IN prob_events p") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"A:A->bool")] MEASURE_PRESERVING_EVENTS) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"ITER n (tt:A->A)"), (← q r"{y:A | y IN prob_carrier p /\ tt y IN (A:A->bool)}")] MEASURE_PRESERVING_PROB) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"A:A->bool")] MEASURE_PRESERVING_PROB) THEN ASM_REWRITE_TAC []]]])

  let RANDOM_VARIABLE_COMP_MP ← prove
    r"!p:A prob_space tt X. measure_preserving p tt /\ random_variable p X
    ==> random_variable p (\x. X(tt x))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"a:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X((tt:A->A) x) <= a} =
     {x | x IN prob_carrier p /\
          tt x IN {y | y IN prob_carrier p /\ X y <= a}}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"measure_preserving (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [measure_preserving] THEN STRIP_TAC THEN ASM_MESON_TAC [], MESON_TAC []], MATCH_MP_TAC MEASURE_PRESERVING_EVENTS THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"random_variable (p:A prob_space) (X:A->real)") THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"a:real"))) THEN REWRITE_TAC []])

  let RANDOM_VARIABLE_ITER_COMP_MP ← prove
    r"!p:A prob_space tt X n. measure_preserving p tt /\ random_variable p X
    ==> random_variable p (\x. X(ITER n tt x))"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"ITER n (tt:A->A)"), (← q r"X:A->real")] RANDOM_VARIABLE_COMP_MP) THEN ANTS_TAC THENL [ASM_SIMP_TAC [MEASURE_PRESERVING_ITER], REWRITE_TAC []])

  let RV_STRICT_INEQ_EVENT ← prove
    r"!p:A prob_space h v. random_variable p h
    ==> {x | x IN prob_carrier p /\ h x < v} IN prob_events p"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"prob_events (p:A prob_space)"), (← q r"{t:A->bool | ?n:num. t = {y:A | y IN prob_carrier p /\
      (h:A->real) y <= v - inv(&n + &1)}}")] SIGMA_ALGEBRA_UNION_COUNTABLE) THEN ANTS_TAC THENL [REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN GEN_TAC THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"random_variable (p:A prob_space) (h:A->real)") THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v - inv(&n + &1)"))) THEN REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\n:num. {y:A | y IN prob_carrier p /\
      (h:A->real) y <= v - inv(&n + &1)}) (:num)") THEN CONJ_TAC THENL [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC []]], SUBGOAL_THEN (← q r"UNIONS {t:A->bool | ?n:num. t = {y | y IN prob_carrier p /\
       (h:A->real) y <= v - inv (&n + &1)}} =
     {x:A | x IN prob_carrier p /\ h x < v}") (fun th => REWRITE_TAC [th]) THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_UNIONS] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") STRIP_ASSUME_TAC) THEN UNDISCH_TAC (← q r"(t:A->bool) IN {t | ?n:num. t = {y:A | y IN prob_carrier p /\
      (h:A->real) y <= v - inv(&n + &1)}}") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"m:num")) THEN UNDISCH_TAC (← q r"(y:A) IN (t:A->bool)") THEN ASM_REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"&m + &1") REAL_LT_INV) THEN ANTS_TAC THENL [REAL_ARITH_TAC, ASM_REAL_ARITH_TAC], REWRITE_TAC [SUBSET, IN_UNIONS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN STRIP_TAC THEN MP_TAC (← SPEC (← q r"v - (h:A->real) y") REAL_ARCH_INV_SUC) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"m:num")) THEN EXISTS_TAC (← q r"{y':A | y' IN prob_carrier p /\
      (h:A->real) y' <= v - inv(&m + &1)}") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"m:num") THEN REFL_TAC, REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC]]])

  let RV_LEVEL_SET_EVENT ← prove
    r"!p:A prob_space h v. random_variable p h
    ==> {x | x IN prob_carrier p /\ h x = v} IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (h:A->real) x = v} =
    {x | x IN prob_carrier p /\ h x <= v} DIFF
    {x | x IN prob_carrier p /\ h x < v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN ASM_CASES_TAC (← q r"(y:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"random_variable (p:A prob_space) (h:A->real)") THEN REWRITE_TAC [random_variable] THEN MESON_TAC [], MATCH_MP_TAC RV_STRICT_INEQ_EVENT THEN ASM_REWRITE_TAC []]])

  let SIMPLE_EXPECTATION_COMP_PRESERVED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← SET_RULE (← q r"{v:real | v IN s} = s")
    prove
      r"!p:A prob_space tt h. measure_preserving p tt /\ simple_rv p h
      ==> simple_expectation p (\x. h(tt x)) = simple_expectation p h"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_expectation] THEN SUBGOAL_THEN (← q r"!v:real. prob p {x:A | x IN prob_carrier p /\ (h:A->real)((tt:A->A) x) = v} =
                prob p {x | x IN prob_carrier p /\ h x = v}") ASSUME_TAC THENL [X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (h:A->real)((tt:A->A) x) = v} =
       {x | x IN prob_carrier p /\ tt x IN {y | y IN prob_carrier p /\ h y = v}}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], MESON_TAC []], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"{y:A | y IN prob_carrier p /\ (h:A->real) y = v}")] MEASURE_PRESERVING_PROB) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [MATCH_MP_TAC RV_LEVEL_SET_EVENT THEN ASM_MESON_TAC [simple_rv], DISCH_THEN (fun th => REWRITE_TAC [th])]], ALL_TAC] THEN ASM_REWRITE_TAC [r1] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_IMAGE] THEN X_GEN_TAC (← q r"v:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"x:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(tt:A->A) x") THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [] THEN X_GEN_TAC (← q r"v:real") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"prob p {x:A | x IN prob_carrier p /\ (h:A->real) x = v} = &0") (fun th => REWRITE_TAC [th, REAL_MUL_RZERO]) THEN SUBGOAL_THEN (← q r"prob p {x:A | x IN prob_carrier p /\ (h:A->real)((tt:A->A) x) = v} = &0") MP_TAC THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (h:A->real)((tt:A->A) x) = v} = {}") (fun th => REWRITE_TAC [th, PROB_EMPTY]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN X_GEN_TAC (← q r"x:A") THEN UNDISCH_TAC (← q r"~(v IN IMAGE (\x:A. (h:A->real)(tt x)) (prob_carrier p))") THEN REWRITE_TAC [IN_IMAGE, CONTRAPOS_THM] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (fun th => tactic_of do pure (EXISTS_TAC (← q r"x:A") THEN REWRITE_TAC [th] THEN ASM_REWRITE_TAC []))), ASM_MESON_TAC []]])

  let SIMPLE_RV_COMP_MP ← prove
    r"!p:A prob_space tt h. measure_preserving p tt /\ simple_rv p h
    ==> simple_rv p (\x. h(tt x))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_rv] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_COMP_MP THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"{(\x:A. (h:A->real)(tt x)) x | x IN prob_carrier p} SUBSET
    {h x | x IN prob_carrier p}") MP_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"v:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"x:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(tt:A->A) x") THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], DISCH_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{(h:A->real) x | x IN prob_carrier p}") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [simple_rv]])

  let NN_EXPECTATION_COMP_PRESERVED_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"n <= SUC n")
    let r2 ← ARITH_RULE (← q r"n <= SUC n")
    prove
      r"!p:A prob_space tt f B.
      measure_preserving p tt /\
      random_variable p f /\
      (!x. x IN prob_carrier p ==> &0 <= f x) /\
      (!x. x IN prob_carrier p ==> f x <= B)
      ==> nn_expectation p (\x. f(tt x)) = nn_expectation p f"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"fn = \n:num. nonneg_simple_fn_approx (p:A prob_space) (f:A->real) n") THEN SUBGOAL_THEN (← q r"!n:num. simple_rv p ((fn:num->A->real) n)") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "fn" THEN MATCH_MP_TAC NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. simple_rv p (\x:A. (fn:num->A->real) n (tt x))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] SIMPLE_RV_COMP_MP) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. simple_expectation p ((fn:num->A->real) n)) ---> nn_expectation p f) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_MCT_NN_EXPECTATION THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "fn" THEN REWRITE_TAC [NONNEG_SIMPLE_FN_APPROX_NONNEG], GEN_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "fn" THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"f:A->real"), (← q r"n:num"), (← q r"SUC n")] NONNEG_SIMPLE_FN_APPROX_MONO) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_SIMP_TAC [LE_REFL, r2], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "fn" THEN MATCH_MP_TAC NONNEG_SIMPLE_FN_APPROX_CONVERGES THEN ASM_SIMP_TAC [], EXISTS_TAC (← q r"B:real") THEN ASM_SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. simple_expectation p (\x:A. (fn:num->A->real) n (tt x))) ---> nn_expectation p (\x. (f:A->real)(tt x))) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_MCT_NN_EXPECTATION THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "fn" THEN REWRITE_TAC [NONNEG_SIMPLE_FN_APPROX_NONNEG], GEN_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "fn" THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"f:A->real"), (← q r"n:num"), (← q r"SUC n")] NONNEG_SIMPLE_FN_APPROX_MONO) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(tt:A->A) x"))) THEN SUBGOAL_THEN (← q r"(tt:A->A) x IN prob_carrier p") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC [r1]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "fn" THEN SUBGOAL_THEN (← q r"(tt:A->A) x IN prob_carrier p") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], MATCH_MP_TAC NONNEG_SIMPLE_FN_APPROX_CONVERGES THEN ASM_SIMP_TAC []], EXISTS_TAC (← q r"B:real") THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. simple_expectation p (\x:A. (fn:num->A->real) n (tt x)) = simple_expectation p (fn n)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_COMP_PRESERVED THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n:num. simple_expectation p ((fn:num->A->real) n)) ---> nn_expectation p (\x:A. (f:A->real)(tt x))) sequentially") MP_TAC THENL [SUBGOAL_THEN (← q r"(\n:num. simple_expectation p ((fn:num->A->real) n)) = (\n. simple_expectation p (\x:A. fn n (tt x)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC SYM_CONV THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n:num. simple_expectation (p:A prob_space) ((fn:num->A->real) n)"), (← q r"nn_expectation (p:A prob_space) (\x:A. (f:A->real)(tt x))"), (← q r"nn_expectation (p:A prob_space) (f:A->real)")] REALLIM_UNIQUE) THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let NN_EXPECTATION_COMP_PRESERVED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= (f:A->real)((tt:A->A) x) ==> abs(min (f(tt x)) (&n)) <= &n")
    let r2 ← REAL_ARITH (← q r"x <= n ==> min x n = x")
    let r3 ← REAL_ARITH (← q r"a <= b ==> min x a <= min x b")
    let r4 ← REAL_ARITH (← q r"&0 <= x /\ &0 <= y ==> &0 <= min x y")
    prove
      r"!p:A prob_space tt f.
      measure_preserving p tt /\
      random_variable p f /\
      (!x. x IN prob_carrier p ==> &0 <= f x) /\
      integrable p f
      ==> nn_expectation p (\x. f(tt x)) = nn_expectation p f"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"Xn = \n:num. (\x:A. min ((f:A->real) x) (&n))") THEN SUBGOAL_THEN (← q r"!n:num. integrable p ((Xn:num->A->real) n)") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "Xn" THEN MATCH_MP_TAC INTEGRABLE_MIN THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num x:A. x IN prob_carrier p ==> &0 <= (Xn:num->A->real) n x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN EXPAND_TAC "Xn" THEN MATCH_MP_TAC r4 THEN ASM_SIMP_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num x:A. x IN prob_carrier p ==> (Xn:num->A->real) n x <= Xn (SUC n) x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN EXPAND_TAC "Xn" THEN MATCH_MP_TAC r3 THEN REWRITE_TAC [REAL_OF_NUM_LE] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==> ((\n. (Xn:num->A->real) n x) ---> (f:A->real) x) sequentially") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "Xn" THEN REWRITE_TAC [tendsto_real, EVENTUALLY_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← ISPEC (← q r"(f:A->real) x") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"min ((f:A->real) x) (&m) = f x") SUBST1_TAC THENL [MATCH_MP_TAC r2 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE], ASM_REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n:num. nn_expectation p ((Xn:num->A->real) n)) ---> nn_expectation p (f:A->real)) sequentially") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"Xn:num->A->real"), (← q r"f:A->real")] MCT_NN_EXPECTATION) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"f:A->real")] NN_EXPECTATION_INTEGRABLE_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"Bf:real")) THEN EXISTS_TAC (← q r"Bf:real") THEN GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(Xn:num->A->real) n"), (← q r"f:A->real")] NN_EXPECTATION_MONO) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "Xn" THEN REAL_ARITH_TAC, DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"nn_expectation (p:A prob_space) (f:A->real)") THEN ASM_REWRITE_TAC []], REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. nn_expectation p (\x:A. (Xn:num->A->real) n (tt x)) = nn_expectation p (Xn n)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC NN_EXPECTATION_COMP_PRESERVED_BOUNDED THEN EXISTS_TAC (← q r"&n") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [integrable], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "Xn" THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. integrable p (\x:A. (Xn:num->A->real) n (tt x))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&n") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. (Xn:num->A->real) n (tt x)) = (\x. min ((f:A->real)(tt x)) (&n))") SUBST1_TAC THENL [EXPAND_TAC "Xn" THEN REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN MATCH_MP_TAC RANDOM_VARIABLE_COMP_MP THEN ASM_MESON_TAC [integrable], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "Xn" THEN SUBGOAL_THEN (← q r"(tt:A->A) x IN prob_carrier p") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], MP_TAC r1 THEN ASM_SIMP_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n:num. nn_expectation p (\x:A. (Xn:num->A->real) n (tt x))) ---> nn_expectation p (\x. (f:A->real)(tt x))) sequentially") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\n:num. (\x:A. (Xn:num->A->real) n (tt x))"), (← q r"\x:A. (f:A->real)(tt x)")] MCT_NN_EXPECTATION) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(tt:A->A) x IN prob_carrier p") MP_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC []], GEN_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(tt:A->A) x IN prob_carrier p") MP_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(tt:A->A) x IN prob_carrier p") MP_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], DISCH_TAC THEN UNDISCH_TAC (← q r"!x:A. x IN prob_carrier p ==> ((\n. (Xn:num->A->real) n x) ---> (f:A->real) x) sequentially") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(tt:A->A) x"))) THEN ASM_REWRITE_TAC []], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"f:A->real")] NN_EXPECTATION_INTEGRABLE_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"Bf:real")) THEN EXISTS_TAC (← q r"Bf:real") THEN GEN_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"nn_expectation (p:A prob_space) ((Xn:num->A->real) n)") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [REAL_LE_REFL], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"nn_expectation (p:A prob_space) (f:A->real)") THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(Xn:num->A->real) n"), (← q r"f:A->real")] NN_EXPECTATION_MONO) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "Xn" THEN REAL_ARITH_TAC, REWRITE_TAC []]], REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\n:num. nn_expectation p (\x:A. (Xn:num->A->real) n (tt x))) = (\n. nn_expectation p (Xn n))") ASSUME_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n:num. nn_expectation (p:A prob_space) ((Xn:num->A->real) n)"), (← q r"nn_expectation (p:A prob_space) (\x:A. (f:A->real)(tt x))"), (← q r"nn_expectation (p:A prob_space) (f:A->real)")] REALLIM_UNIQUE) THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC [])

  let INTEGRABLE_COMP_MP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= a /\ &0 <= b ==> &0 <= min a b")
    let r2 ← REAL_ARITH (← q r"&0 <= a /\ &0 <= b ==> &0 <= min a b")
    prove
      r"!p:A prob_space tt f.
      measure_preserving p tt /\ integrable p f
      ==> integrable p (\x. f(tt x))"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [integrable] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_COMP_MP THEN ASM_MESON_TAC [integrable], ALL_TAC] THEN UNDISCH_TAC (← q r"integrable (p:A prob_space) (f:A->real)") THEN GEN_REWRITE_TAC LAND_CONV [integrable] THEN STRIP_TAC THEN EXISTS_TAC (← q r"B:real") THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?M. &0 <= M /\ !x:A. x IN prob_carrier p ==> (g:A->real) x <= M") (X_CHOOSE_THEN (← q r"M:real") STRIP_ASSUME_TAC) THENL [UNDISCH_TAC (← q r"simple_rv (p:A prob_space) (g:A->real)") THEN REWRITE_TAC [simple_rv] THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"prob_carrier (p:A prob_space) = {}") THENL [EXISTS_TAC (← q r"&0") THEN REWRITE_TAC [REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN UNDISCH_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [NOT_IN_EMPTY], ALL_TAC] THEN SUBGOAL_THEN (← q r"~({(g:A->real) x | x IN prob_carrier p} = {})") ASSUME_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY, NOT_FORALL_THM] THEN UNDISCH_TAC (← q r"~(prob_carrier (p:A prob_space) = {})") THEN REWRITE_TAC [EXTENSION, NOT_IN_EMPTY, NOT_FORALL_THM] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"z:A")) THEN EXISTS_TAC (← q r"(g:A->real) z") THEN EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"sup {(g:A->real) x | x IN prob_carrier p}") THEN MP_TAC (← ISPEC (← q r"{(g:A->real) x | x IN prob_carrier p}") SUP_FINITE) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"sup {(g:A->real) x | x IN prob_carrier p} IN {g x | x IN prob_carrier p}") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"y:A") STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(g:A->real) x"))) THEN REWRITE_TAC [IN_ELIM_THM] THEN ANTS_TAC THENL [EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (g:A->real) <= nn_expectation p (\x:A. min (abs((f:A->real)(tt x))) M)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (g:A->real) /\
      (!x:A. x IN prob_carrier p ==> &0 <= g x) /\
      (!x. x IN prob_carrier p ==> g x <= min (abs((f:A->real)((tt:A->A) x))) M) /\
      (?B'. !x. x IN prob_carrier p ==> min (abs (f(tt x))) M <= B')") MP_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_LE_MIN] THEN ASM_SIMP_TAC [], EXISTS_TAC (← q r"M:real") THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"g:A->real"), (← q r"\x:A. min (abs((f:A->real)((tt:A->A) x))) M")] BOUNDED_NN_EXPECTATION_GE_SIMPLE) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"nn_expectation p (\x:A. min (abs((f:A->real)(tt x))) M) = nn_expectation p (\x. min (abs(f x)) M)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. min (abs((f:A->real)((tt:A->A) x))) M) = (\x. (\y. min (abs(f y)) M)(tt x))") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC NN_EXPECTATION_COMP_PRESERVED_BOUNDED THEN EXISTS_TAC (← q r"M:real") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN MATCH_MP_TAC RANDOM_VARIABLE_ABS THEN ASM_REWRITE_TAC [], CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC r2 THEN ASM_REWRITE_TAC [REAL_ABS_POS], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"nn_expectation p (\x:A. min (abs((f:A->real) x)) M) <= B") MP_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. min (abs((f:A->real) x)) M"), (← q r"B:real")] NN_EXPECTATION_LE_FROM_SIMPLE) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [REAL_ABS_POS], X_GEN_TAC (← q r"h:A->real") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"h:A->real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"min (abs((f:A->real) x)) M") THEN CONJ_TAC THENL [ASM_SIMP_TAC [], REAL_ARITH_TAC]], ASM_REAL_ARITH_TAC])

  let EXPECTATION_COMP_PRESERVED ← prove
    r"!p:A prob_space tt f. measure_preserving p tt /\ integrable p f
    ==> integrable p (\x. f(tt x)) /\
        expectation p (\x. f(tt x)) = expectation p f"
    (REPEAT STRIP_TAC THENL [MATCH_MP_TAC INTEGRABLE_COMP_MP THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [expectation] THEN SUBGOAL_THEN (← q r"nn_expectation p (\x:A. max ((f:A->real)(tt x)) (&0)) = nn_expectation p (\x. max (f x) (&0))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. max ((f:A->real)((tt:A->A) x)) (&0)) = (\x. (\y. max (f y) (&0))(tt x))") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC NN_EXPECTATION_COMP_PRESERVED THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN ASM_MESON_TAC [integrable], CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC INTEGRABLE_POS_PART THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"nn_expectation p (\x:A. max (--((f:A->real)(tt x))) (&0)) = nn_expectation p (\x. max (--f x) (&0))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. max (--((f:A->real)((tt:A->A) x))) (&0)) = (\x. (\y. max (--f y) (&0))(tt x))") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC NN_EXPECTATION_COMP_PRESERVED THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN MATCH_MP_TAC RANDOM_VARIABLE_NEG THEN ASM_MESON_TAC [integrable], CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC INTEGRABLE_NEG_PART THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN ASM_REWRITE_TAC [])

  let EXPECTATION_ITER_COMP_PRESERVED ← prove
    r"!p:A prob_space tt f n. measure_preserving p tt /\ integrable p f
    ==> integrable p (\x. f(ITER n tt x)) /\
        expectation p (\x. f(ITER n tt x)) = expectation p f"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"ITER n (tt:A->A)"), (← q r"f:A->real")] EXPECTATION_COMP_PRESERVED) THEN ANTS_TAC THENL [ASM_SIMP_TAC [MEASURE_PRESERVING_ITER], REWRITE_TAC []])

  let ERGODIC_SUM_INTEGRABLE ← prove
    r"!p:A prob_space tt f n. measure_preserving p tt /\ integrable p f
    ==> integrable p (\x. sum(0..n) (\k. f(ITER k tt x)))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"i:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [])

  let ERGODIC_SUM_EXPECTATION ← prove
    r"!p:A prob_space tt f n. measure_preserving p tt /\ integrable p f
    ==> expectation p (\x. sum(0..n) (\k. f(ITER k tt x))) =
        &(SUC n) * expectation p f"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\k:num. (\x:A. (f:A->real)(ITER k tt x))"), (← q r"n:num")] EXPECTATION_SUM) THEN ANTS_TAC THENL [X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"i:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"(\i:num. expectation p (\x:A. (f:A->real)(ITER i tt x))) =
     (\i. expectation p f)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"i:num") THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"i:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0, ADD1] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)]]])

  let ERGODIC_AVG_INTEGRABLE ← prove
    r"!p:A prob_space tt f n. measure_preserving p tt /\ integrable p f
    ==> integrable p (\x. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC ERGODIC_SUM_INTEGRABLE THEN ASM_REWRITE_TAC [])

  let ERGODIC_AVG_EXPECTATION ← prove
    r"!p:A prob_space tt f n. measure_preserving p tt /\ integrable p f
    ==> expectation p (\x. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) =
        expectation p f"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\x:A. sum (0..n) (\k. (f:A->real) (ITER k tt x)))") ASSUME_TAC THENL [MATCH_MP_TAC ERGODIC_SUM_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC n))"), (← q r"\x:A. sum (0..n) (\k. (f:A->real) (ITER k tt x))")] EXPECTATION_CMUL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"n:num")] ERGODIC_SUM_EXPECTATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN MP_TAC (← SPEC (← q r"&(SUC n)") REAL_MUL_LINV) THEN REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC] THEN DISCH_THEN (fun th => REWRITE_TAC [th, REAL_MUL_LID]))

  let INVARIANT_EVENTS_SUB_SIGMA_ALGEBRA ← prove
    r"!p:A prob_space tt. measure_preserving p tt
    ==> sub_sigma_algebra p {A | invariant_event p tt A}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"UNIONS {A:A->bool | invariant_event p tt A} = prob_carrier p") ASSUME_TAC THENL [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_UNIONS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"A:A->bool") STRIP_ASSUME_TAC) THEN UNDISCH_TAC (← q r"invariant_event (p:A prob_space) (tt:A->A) (A:A->bool)") THEN REWRITE_TAC [invariant_event] THEN STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"A:A->bool")] PROB_EVENT_SUBSET) THEN ASM_REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_UNIONS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXISTS_TAC (← q r"prob_carrier (p:A prob_space)") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [invariant_event, PROB_CARRIER_IN_EVENTS] THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN EQ_TAC THENL [MESON_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN REWRITE_TAC [sub_sigma_algebra] THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ALL_TAC, REWRITE_TAC [SUBSET, IN_ELIM_THM, invariant_event] THEN MESON_TAC []] THEN REWRITE_TAC [sigma_algebra, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [invariant_event, PROB_CARRIER_IN_EVENTS] THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN EQ_TAC THENL [MESON_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"a:A->bool") THEN REWRITE_TAC [invariant_event] THEN STRIP_TAC THEN CONJ_TAC THENL [REWRITE_TAC [prob_carrier] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA, (← GSYM prob_carrier)] THEN ASM_REWRITE_TAC [], REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"x:A") THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A")] MEASURE_PRESERVING_CARRIER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!y:A. y IN prob_carrier p /\ (tt:A->A) y IN a <=> y IN a") ASSUME_TAC THENL [GEN_TAC THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\ tt x IN a} = a") THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN MESON_TAC [], EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []]]], X_GEN_TAC (← q r"s:(A->bool)->bool") THEN STRIP_TAC THEN REWRITE_TAC [invariant_event] THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"prob_events (p:A prob_space)"), (← q r"s:(A->bool)->bool")] SIGMA_ALGEBRA_UNION_COUNTABLE) THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN DISCH_THEN MATCH_MP_TAC THEN UNDISCH_TAC (← q r"(s:(A->bool)->bool) SUBSET {A | invariant_event p tt A}") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, invariant_event] THEN MESON_TAC [], REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIONS] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN SUBGOAL_THEN (← q r"invariant_event (p:A prob_space) (tt:A->A) (t:A->bool)") MP_TAC THENL [UNDISCH_TAC (← q r"(s:(A->bool)->bool) SUBSET {A | invariant_event p tt A}") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [invariant_event] THEN STRIP_TAC THEN EXISTS_TAC (← q r"t:A->bool") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\ tt x IN t} = t") THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN MESON_TAC []], STRIP_TAC THEN SUBGOAL_THEN (← q r"invariant_event (p:A prob_space) (tt:A->A) (t:A->bool)") MP_TAC THENL [UNDISCH_TAC (← q r"(s:(A->bool)->bool) SUBSET {A | invariant_event p tt A}") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [invariant_event] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN prob_carrier p") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"t:A->bool")] PROB_EVENT_SUBSET) THEN ASM_REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"t:A->bool") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\ (tt:A->A) x IN t} = t") THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN MESON_TAC []]]]]])

  let ergodic_maxsum ← define
    r"(ergodic_maxsum (f:A->real) (tt:A->A) 0 x = max (f x) (&0)) /\
   (ergodic_maxsum f tt (SUC n) x =
      max (ergodic_maxsum f tt n x)
          (sum(0..SUC n) (\k. f(ITER k tt x))))"

  let ERGODIC_MAXSUM_POS ← prove
    r"!f:A->real tt n x. &0 <= ergodic_maxsum f tt n x"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [ergodic_maxsum] THEN REAL_ARITH_TAC, GEN_TAC THEN REWRITE_TAC [ergodic_maxsum] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { ITER_ADD, ITER_1, REAL_LE_EPSILON, measure_preserving, invariant_event,
           ergodic, MEASURE_PRESERVING_CARRIER, MEASURE_PRESERVING_EVENTS,
           MEASURE_PRESERVING_PROB, MEASURE_PRESERVING_ITER, RANDOM_VARIABLE_COMP_MP,
           RANDOM_VARIABLE_ITER_COMP_MP, RV_STRICT_INEQ_EVENT, RV_LEVEL_SET_EVENT,
           SIMPLE_EXPECTATION_COMP_PRESERVED, SIMPLE_RV_COMP_MP,
           NN_EXPECTATION_COMP_PRESERVED_BOUNDED, NN_EXPECTATION_COMP_PRESERVED,
           INTEGRABLE_COMP_MP, EXPECTATION_COMP_PRESERVED,
           EXPECTATION_ITER_COMP_PRESERVED, ERGODIC_SUM_INTEGRABLE,
           ERGODIC_SUM_EXPECTATION, ERGODIC_AVG_INTEGRABLE, ERGODIC_AVG_EXPECTATION,
           INVARIANT_EVENTS_SUB_SIGMA_ALGEBRA, ergodic_maxsum, ERGODIC_MAXSUM_POS }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- ergodic.ml phrases from line 782 to 1510                               -/
/- ---------------------------------------------------------------------- -/

structure Ergodic02 where
  -- @@FIELDS
  ERGODIC_SUM_SHIFT : thm
  ERGODIC_MAXSUM_MONO : thm
  ERGODIC_MAXSUM_GE_SUM : thm
  ERGODIC_MAXSUM_KEY_INEQ : thm
  ERGODIC_MAXSUM_RV : thm
  ERGODIC_MAXSUM_INTEGRABLE : thm
  ERGODIC_MAXSUM_POS_EVENT : thm
  MAXIMAL_ERGODIC_LEMMA : thm
  MAXIMAL_ERGODIC_INFINITE : thm
  ITER_IN_INVARIANT : thm
  MEL_INVARIANT_SET : thm
  REAL_LIMSUP_GT_EXISTS_BOUNDED : thm
  REAL_LIMINF_LT_EXISTS_BOUNDED : thm
  AVG_GT_IMP_SUM_POS : thm
  AVG_LT_IMP_SUM_POS : thm
  ERGODIC_AVG_BOUNDED : thm
  AVG_SHIFT_DIFF : thm
  ERGODIC_OSCILLATION_MEASURABLE : thm
  ARCHIMEDEAN_INV_BOUND : thm
  INF_PERTURB_BOUND : thm
  INF_SUBSET_LE : thm
  SUP_PERTURB_BOUND : thm
  SUP_SUBSET_GE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupErgodic02 [HolBase] (D : ErgodicDeps) (BErgodic01 : Ergodic01) :
    ExceptT String IO Ergodic02 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, TAUT, .. } := D
  let { ADD1, ADD_CLAUSES, ADD_SYM, DOMINATED_CONVERGENCE, ELEMENT_LE_SUP, ETA_AX,
        EVENTUALLY_SEQUENTIALLY, EXPECTATION_MONO, EXPECTATION_SUB, EXTENSION,
        FUN_EQ_THM, GE, INF_LE_ELEMENT, INTEGRABLE_ABS, INTEGRABLE_CONST,
        INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_MAX, INTEGRABLE_MUL_INDICATOR_FN,
        INTEGRABLE_SUB, IN_DIFF, IN_ELIM_THM, IN_INTER, IN_UNIV, ITER, LE_0, LE_REFL,
        LE_SUC, LT_0, MEMBER_NOT_EMPTY, NOT_EXISTS_THM, NOT_SUC, PROB_EVENT_SUBSET,
        PROB_INDEXED_UNION_IN_EVENTS, PROB_SPACE_SIGMA_ALGEBRA, RANDOM_VARIABLE_ADD,
        RANDOM_VARIABLE_CONST, RANDOM_VARIABLE_MAX, RANDOM_VARIABLE_REAL_LIMINF,
        RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED, RANDOM_VARIABLE_SUM, REALLIM_LBOUND,
        REALLIM_SEQUENTIALLY, .. } := D.core1
  let { REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NUM, REAL_ARCH, REAL_LE_INF, REAL_LE_INV2,
        REAL_LE_INV_EQ, REAL_LE_LMUL, REAL_LE_REFL, REAL_LE_SUP, REAL_LE_TRANS,
        REAL_LIMINF_SUB_CONST, REAL_LT_LCANCEL_IMP, REAL_LT_LMUL_EQ, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RINV,
        REAL_MUL_RZERO, REAL_MUL_SYM, REAL_NOT_LT, REAL_OF_NUM_EQ, REAL_OF_NUM_LE,
        REAL_OF_NUM_LT, REAL_POS, REAL_SUB_LDISTRIB, REAL_SUB_LZERO, REAL_SUP_LE,
        REAL_SUP_LE_SUBSET, RV_LE_EVENT, SIGMA_ALGEBRA_COMPL, SIGMA_ALGEBRA_INTER,
        SUBSET, SUB_0, SUM_ABS_NUMSEG, SUM_CLAUSES_LEFT, SUM_CLAUSES_NUMSEG,
        SUM_CONST_NUMSEG, SUM_EQ_NUMSEG, SUM_LE_NUMSEG, SUM_OFFSET, SUM_SING_NUMSEG,
        SUM_SUB_NUMSEG, TRANSITIVE_STEPWISE_LE, TRIVIAL_LIMIT_SEQUENTIALLY,
        indicator_fn, integrable, prob_carrier, random_variable, real_gt, real_liminf,
        real_limsup, .. } := D.core2
  let { ERGODIC_AVG_INTEGRABLE, ERGODIC_MAXSUM_POS, ERGODIC_SUM_INTEGRABLE,
        EXPECTATION_COMP_PRESERVED, INTEGRABLE_COMP_MP, ITER_1, ITER_ADD,
        MEASURE_PRESERVING_CARRIER, MEASURE_PRESERVING_ITER,
        RANDOM_VARIABLE_ITER_COMP_MP, RV_STRICT_INEQ_EVENT, ergodic_maxsum,
        invariant_event, .. } := BErgodic01
  -- @@SCOPE END

  let ERGODIC_SUM_SHIFT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"k + 1 = SUC k")
    prove
      r"!f:A->real tt n x.
      sum(0..SUC n) (\k. f(ITER k tt x)) =
      f(x) + sum(0..n) (\k. f(ITER k tt (tt x)))"
      (REPEAT GEN_TAC THEN MP_TAC (← SPECL [(← q r"\k. (f:A->real)(ITER k tt x)"), (← q r"0"), (← q r"SUC n")] SUM_CLAUSES_LEFT) THEN REWRITE_TAC [LE_0, ITER, ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"sum (1..SUC n) (\k. (f:A->real) (ITER k tt x)) =
      sum(0..n) (\k. f(ITER (k + 1) tt x))") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"1"), (← q r"\k. (f:A->real)(ITER k tt x)"), (← q r"0"), (← q r"n:num")] SUM_OFFSET) THEN REWRITE_TAC [ADD_CLAUSES, ADD1], MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN REWRITE_TAC [] THEN AP_TERM_TAC THEN MP_TAC (← SPECL [(← q r"tt:A->A"), (← q r"k:num"), (← q r"1"), (← q r"x:A")] ITER_ADD) THEN REWRITE_TAC [ITER_1] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC [r1, ITER]])

  let ERGODIC_MAXSUM_MONO ← prove
    r"!f:A->real tt n x. ergodic_maxsum f tt n x <= ergodic_maxsum f tt (SUC n) x"
    (REPEAT GEN_TAC THEN REWRITE_TAC [ergodic_maxsum] THEN REAL_ARITH_TAC)

  let ERGODIC_MAXSUM_GE_SUM ← prove
    r"!f:A->real tt n x.
    sum(0..n) (\k. f(ITER k tt x)) <= ergodic_maxsum f tt n x"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [ergodic_maxsum, SUM_SING_NUMSEG, ITER] THEN REAL_ARITH_TAC, GEN_TAC THEN REWRITE_TAC [ergodic_maxsum] THEN REAL_ARITH_TAC])

  let ERGODIC_MAXSUM_KEY_INEQ ← prove
    r"!f:A->real tt n x.
    ergodic_maxsum f tt n x > &0
    ==> f x >= ergodic_maxsum f tt n x - ergodic_maxsum f tt n (tt x)"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [ergodic_maxsum, ITER] THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt (SUC n) x =
     max (ergodic_maxsum f tt n x)
         (sum(0..SUC n) (\k. f(ITER k tt x)))") ASSUME_TAC THENL [REWRITE_TAC [ergodic_maxsum], ALL_TAC] THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt (SUC n) (tt x) =
     max (ergodic_maxsum f tt n (tt x))
         (sum(0..SUC n) (\k. f(ITER k tt (tt x))))") ASSUME_TAC THENL [REWRITE_TAC [ergodic_maxsum], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum(0..SUC n) (\k. (f:A->real)(ITER k tt x)) =
     f x + sum(0..n) (\k. f(ITER k tt (tt x)))") ASSUME_TAC THENL [REWRITE_TAC [ERGODIC_SUM_SHIFT], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum(0..n) (\k. (f:A->real)(ITER k tt (tt x))) <=
     ergodic_maxsum f tt n (tt x)") ASSUME_TAC THENL [REWRITE_TAC [ERGODIC_MAXSUM_GE_SUM], ALL_TAC] THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt n (tt x) <=
     ergodic_maxsum f tt (SUC n) (tt x)") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_CASES_TAC (← q r"ergodic_maxsum (f:A->real) tt n x >=
     sum(0..SUC n) (\k. f(ITER k tt x))") THENL [SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt (SUC n) x =
      ergodic_maxsum f tt n x") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt n x > &0") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt (SUC n) x =
      sum(0..SUC n) (\k. f(ITER k tt x))") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC]])

  let ERGODIC_MAXSUM_RV ← prove
    r"!p:A prob_space tt f n.
    measure_preserving p tt /\ integrable p f
    ==> random_variable p (ergodic_maxsum f tt n)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [STRIP_TAC THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt 0 = (\x. max (f x) (&0))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, ergodic_maxsum], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN ASM_MESON_TAC [integrable], STRIP_TAC THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space) (ergodic_maxsum (f:A->real) tt n)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt (SUC n) =
     (\x. max (ergodic_maxsum f tt n x) (sum(0..SUC n) (\k. f(ITER k tt x))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, ergodic_maxsum], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\i:num. (\x:A. (f:A->real)(ITER i tt x))"), (← q r"SUC n")] RANDOM_VARIABLE_SUM) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_ITER_COMP_MP THEN ASM_MESON_TAC [integrable]]])

  let ERGODIC_MAXSUM_INTEGRABLE ← prove
    r"!p:A prob_space tt f n.
    measure_preserving p tt /\ integrable p f
    ==> integrable p (ergodic_maxsum f tt n)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [STRIP_TAC THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt 0 = (\x. max (f x) (&0))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, ergodic_maxsum], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_MAX THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (ergodic_maxsum (f:A->real) tt n)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt (SUC n) =
     (\x. max (ergodic_maxsum f tt n x) (sum(0..SUC n) (\k. f(ITER k tt x))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, ergodic_maxsum], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_MAX THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC ERGODIC_SUM_INTEGRABLE THEN ASM_REWRITE_TAC []]])

  let ERGODIC_MAXSUM_POS_EVENT ← prove
    r"!p:A prob_space tt f n.
    measure_preserving p tt /\ integrable p f
    ==> {x | x IN prob_carrier p /\ ergodic_maxsum f tt n x > &0} IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space) (ergodic_maxsum (f:A->real) tt n)") ASSUME_TAC THENL [MATCH_MP_TAC ERGODIC_MAXSUM_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ ergodic_maxsum (f:A->real) tt n x > &0} =
    prob_carrier p DIFF {x | x IN prob_carrier p /\ ergodic_maxsum f tt n x <= &0}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, REWRITE_TAC [prob_carrier] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN UNDISCH_TAC (← q r"random_variable (p:A prob_space) (ergodic_maxsum (f:A->real) tt n)") THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"&0"))) THEN REWRITE_TAC [(← GSYM prob_carrier)]])

  let MAXIMAL_ERGODIC_LEMMA ← prove
    r"!p:A prob_space tt f n.
    measure_preserving p tt /\ integrable p f
    ==> &0 <= expectation p
               (\x. f x * indicator_fn
                 {x | x IN prob_carrier p /\
                      ergodic_maxsum f tt n x > &0} x)"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\ ergodic_maxsum (f:A->real) tt n x > &0}") THEN SUBGOAL_THEN (← q r"A IN prob_events (p:A prob_space)") ASSUME_TAC THENL [EXPAND_TAC "A" THEN MATCH_MP_TAC ERGODIC_MAXSUM_POS_EVENT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (ergodic_maxsum (f:A->real) tt n)") ASSUME_TAC THENL [MATCH_MP_TAC ERGODIC_MAXSUM_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. ergodic_maxsum (f:A->real) tt n (tt x))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_COMP_MP THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. (f:A->real) x * indicator_fn A x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
    ergodic_maxsum (f:A->real) tt n x - ergodic_maxsum f tt n (tt x) <=
    f x * indicator_fn A x") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"ergodic_maxsum (f:A->real) tt n x > &0") THENL [SUBGOAL_THEN (← q r"(x:A) IN A") ASSUME_TAC THENL [EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"indicator_fn (A:A->bool) x = &1") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_RID] THEN MP_TAC (← SPECL [(← q r"f:A->real"), (← q r"tt:A->A"), (← q r"n:num"), (← q r"x:A")] ERGODIC_MAXSUM_KEY_INEQ) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt n x = &0") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"f:A->real"), (← q r"tt:A->A"), (← q r"n:num"), (← q r"x:A")] ERGODIC_MAXSUM_POS) THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~((x:A) IN A)") ASSUME_TAC THENL [EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"indicator_fn (A:A->bool) x = &0") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_RZERO] THEN ASM_REWRITE_TAC [REAL_SUB_LZERO] THEN MP_TAC (← SPECL [(← q r"f:A->real"), (← q r"tt:A->A"), (← q r"n:num"), (← q r"(tt:A->A) x")] ERGODIC_MAXSUM_POS) THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x. ergodic_maxsum (f:A->real) tt n x - ergodic_maxsum f tt n (tt x))") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ergodic_maxsum (f:A->real) tt n x - ergodic_maxsum f tt n (tt x)) =
    expectation p (ergodic_maxsum f tt n) - expectation p (\x. ergodic_maxsum f tt n (tt x))") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"ergodic_maxsum (f:A->real) tt n"), (← q r"\x:A. ergodic_maxsum (f:A->real) tt n (tt x)")] EXPECTATION_SUB) THEN ASM_REWRITE_TAC [ETA_AX] THEN DISCH_THEN (fun th => REWRITE_TAC [th]), ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ergodic_maxsum (f:A->real) tt n (tt x)) =
     expectation p (ergodic_maxsum f tt n)") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"ergodic_maxsum (f:A->real) tt n")] EXPECTATION_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], REAL_ARITH_TAC], MATCH_MP_TAC EXPECTATION_MONO THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX]])

  let MAXIMAL_ERGODIC_INFINITE ← prove
    r"!p:A prob_space tt f.
    measure_preserving p tt /\ integrable p f
    ==> &0 <= expectation p
               (\x. f x * indicator_fn
                 {x | x IN prob_carrier p /\
                      ?n. ergodic_maxsum f tt n x > &0} x)"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"Ainf = {x:A | x IN prob_carrier p /\ ?n. ergodic_maxsum (f:A->real) tt n x > &0}") THEN SUBGOAL_THEN (← q r"(Ainf:A->bool) IN prob_events p") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"Ainf = UNIONS {({x:A | x IN prob_carrier p /\ ergodic_maxsum (f:A->real) tt n x > &0}) | n IN (:num)}") SUBST1_TAC THENL [EXPAND_TAC "Ainf" THEN SET_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC ERGODIC_MAXSUM_POS_EVENT THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(\n:num. (\x:A. (f:A->real) x * indicator_fn {x | x IN prob_carrier p /\ ergodic_maxsum f tt n x > &0} x))"), (← q r"(\x:A. (f:A->real) x * indicator_fn (Ainf:A->bool) x)"), (← q r"(\x:A. abs((f:A->real) x))")] DOMINATED_CONVERGENCE) THEN ANTS_TAC THENL [BETA_TAC THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_MAXSUM_POS_EVENT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN Ainf") THENL [SUBGOAL_THEN (← q r"?n0. ergodic_maxsum (f:A->real) tt n0 x > &0") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"(x:A) IN Ainf") THEN EXPAND_TAC "Ainf" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"n0:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt n x > &0") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"ergodic_maxsum (f:A->real) tt n0 x <= ergodic_maxsum f tt n x") MP_TAC THENL [MP_TAC (← ISPECL [(← q r"\m n:num. ergodic_maxsum (f:A->real) tt m x <= ergodic_maxsum f tt n x")] TRANSITIVE_STEPWISE_LE) THEN BETA_TAC THEN ANTS_TAC THENL [REWRITE_TAC [REAL_LE_REFL] THEN CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC, GEN_TAC THEN REWRITE_TAC [ERGODIC_MAXSUM_MONO]], DISCH_THEN (MP_TAC o (SPECL [(← q r"n0:num"), (← q r"n:num")])) THEN ASM_REWRITE_TAC []], UNDISCH_TAC (← q r"ergodic_maxsum (f:A->real) tt n0 x > &0") THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"indicator_fn {x:A | x IN prob_carrier p /\ ergodic_maxsum (f:A->real) tt n x > &0} x = &1") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THENL [REFL_TAC, ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"indicator_fn (Ainf:A->bool) (x:A) = &1") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [], ASM_REAL_ARITH_TAC]], EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~((x:A) IN {x | x IN prob_carrier p /\ ergodic_maxsum (f:A->real) tt n x > &0})") ASSUME_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN UNDISCH_TAC (← q r"~((x:A) IN Ainf)") THEN EXPAND_TAC "Ainf" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], SUBGOAL_THEN (← q r"indicator_fn {x:A | x IN prob_carrier p /\ ergodic_maxsum (f:A->real) tt n x > &0} x = &0") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [ASM_MESON_TAC [], REFL_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"indicator_fn (Ainf:A->bool) (x:A) = &0") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [], ASM_REAL_ARITH_TAC]]], ALL_TAC] THEN STRIP_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_LBOUND) THEN EXISTS_TAC (← q r"\n:num. expectation (p:A prob_space) (\x:A. (f:A->real) x *
    indicator_fn {x | x IN prob_carrier p /\ ergodic_maxsum f tt n x > &0} x)") THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"((\n.
            expectation (p:A prob_space)
            ((\n x.
                  (f:A->real) x *
                  indicator_fn
                  {x | x IN prob_carrier p /\ ergodic_maxsum f tt n x > &0}
                  x)
            n)) --->
       expectation p (\x. f x * indicator_fn (Ainf:A->bool) x))
      sequentially") THEN BETA_TAC THEN REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC MAXIMAL_ERGODIC_LEMMA THEN ASM_REWRITE_TAC [])

  let ITER_IN_INVARIANT ← prove
    r"!p:A prob_space tt (A:A->bool) x k.
    measure_preserving p tt /\ invariant_event p tt A /\ x IN A
    ==> ITER k tt x IN A"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC ((← q r"k:num"), (← q r"k:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ITER] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ITER] THEN UNDISCH_TAC (← q r"invariant_event (p:A prob_space) (tt:A->A) (A:A->bool)") THEN REWRITE_TAC [invariant_event] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\ tt x IN A} = A") THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"ITER k (tt:A->A) x"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_MESON_TAC []])

  let MEL_INVARIANT_SET ← prove
    r"!p:A prob_space tt f (A:A->bool).
    measure_preserving p tt /\ integrable p f /\
    A IN prob_events p /\ invariant_event p tt A /\
    (!x. x IN A ==> ?n. sum(0..n) (\k. f(ITER k tt x)) > &0)
    ==> &0 <= expectation p (\x. f x * indicator_fn A x)"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"g = \x:A. (f:A->real) x * indicator_fn (A:A->bool) x") THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (g:A->real)") ASSUME_TAC THENL [EXPAND_TAC "g" THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!y:A. (g:A->real) y *
    indicator_fn {x:A | x IN prob_carrier p /\ (?n. ergodic_maxsum g tt n x > &0)} y = g y") ASSUME_TAC THENL [X_GEN_TAC (← q r"y:A") THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_RZERO] THEN EXPAND_TAC "g" THEN BETA_TAC THEN SUBGOAL_THEN (← q r"~((y:A) IN A)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~((y:A) IN prob_carrier p /\ (?n. ergodic_maxsum (g:A->real) tt n y > &0))") THEN REWRITE_TAC [] THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"A:A->bool")] PROB_EVENT_SUBSET) THEN ASM_REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"!x:A. x IN A ==> (?n. sum (0..n) (\k. (f:A->real) (ITER k tt x)) > &0)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN EXISTS_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"sum(0..n) (\k. (g:A->real)(ITER k tt y)) = sum(0..n) (\k. (f:A->real)(ITER k tt y))") ASSUME_TAC THENL [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN EXPAND_TAC "g" THEN BETA_TAC THEN SUBGOAL_THEN (← q r"indicator_fn (A:A->bool) (ITER k (tt:A->A) y) = &1") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn] THEN SUBGOAL_THEN (← q r"ITER k (tt:A->A) y IN A") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"A:A->bool"), (← q r"y:A"), (← q r"k:num")] ITER_IN_INVARIANT) THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], REWRITE_TAC [REAL_MUL_RID]], MP_TAC (← ISPECL [(← q r"g:A->real"), (← q r"tt:A->A"), (← q r"n:num"), (← q r"y:A")] ERGODIC_MAXSUM_GE_SUM) THEN ASM_REAL_ARITH_TAC]], REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [REAL_MUL_RZERO]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"g:A->real")] MAXIMAL_ERGODIC_INFINITE) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\x:A. (g:A->real) x *
    indicator_fn {x | x IN prob_carrier p /\ (?n. ergodic_maxsum g tt n x > &0)} x) = g") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]])

  let REAL_LIMSUP_GT_EXISTS_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"p ==> q <=> ~q ==> ~p")
    let r2 ← TAUT (← q r"(p /\ q /\ r ==> s) <=> (p /\ q ==> r ==> s)")
    prove
      r"!s:num->real b c B. (!n. c <= s n) /\ (!n. s n <= B) /\
      real_limsup s > b ==> ?n. s n > b"
      (REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [r2] THEN STRIP_TAC THEN ONCE_REWRITE_TAC [r1] THEN REWRITE_TAC [NOT_EXISTS_THM, real_gt, REAL_NOT_LT] THEN DISCH_TAC THEN REWRITE_TAC [real_limsup] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sup {(s:num->real) k | k >= 0}") THEN CONJ_TAC THENL [MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [EXISTS_TAC (← q r"c:real") THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"{(s:num->real) k | k >= n}"), (← q r"c:real"), (← q r"B:real"), (← q r"(s:num->real) n")] REAL_LE_SUP) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"n:num") THEN REWRITE_TAC [GE, LE_REFL], CONJ_TAC THENL [ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN ASM_REWRITE_TAC []]], ASM_REAL_ARITH_TAC], REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"0") THEN REFL_TAC], MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"(s:num->real) 0") THEN EXISTS_TAC (← q r"0") THEN REWRITE_TAC [GE, LE_REFL], REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC []]])

  let REAL_LIMINF_LT_EXISTS_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"p ==> q <=> ~q ==> ~p")
    let r2 ← TAUT (← q r"(p /\ q /\ r ==> s) <=> (p /\ q ==> r ==> s)")
    prove
      r"!s:num->real a c B. (!n. c <= s n) /\ (!n. s n <= B) /\
      real_liminf s < a ==> ?n. s n < a"
      (REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [r2] THEN STRIP_TAC THEN ONCE_REWRITE_TAC [r1] THEN REWRITE_TAC [NOT_EXISTS_THM, REAL_NOT_LT] THEN DISCH_TAC THEN REWRITE_TAC [real_liminf] THEN MP_TAC (← ISPECL [(← q r"{inf {(s:num->real) k | k >= n} | n IN (:num)}"), (← q r"a:real"), (← q r"B:real"), (← q r"inf {(s:num->real) k | k >= 0}")] REAL_LE_SUP) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"0") THEN REFL_TAC, CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INF THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"(s:num->real) 0") THEN EXISTS_TAC (← q r"0") THEN REWRITE_TAC [GE, LE_REFL], REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC []], REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(s:num->real) n") THEN CONJ_TAC THENL [MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [EXISTS_TAC (← q r"c:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"n:num") THEN REWRITE_TAC [GE, LE_REFL]], ASM_REWRITE_TAC []]]], SIMP_TAC []])

  let AVG_GT_IMP_SUM_POS ← prove
    r"!f:A->real tt (x:A) b n.
    inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) > b
    ==> sum(0..n) (\k. f(ITER k tt x) - b) > &0"
    (REPEAT GEN_TAC THEN REWRITE_TAC [real_gt] THEN DISCH_TAC THEN REWRITE_TAC [SUM_SUB_NUMSEG, SUM_CONST_NUMSEG, SUB_0, ADD1] THEN REWRITE_TAC [(← GSYM ADD1)] THEN ABBREV_TAC (← q r"S = sum(0..n) (\k. (f:A->real)(ITER k tt x))") THEN SUBGOAL_THEN (← q r"&0 < &(SUC n)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&(SUC n) * b < S") MP_TAC THENL [MP_TAC (← SPECL [(← q r"b:real"), (← q r"inv(&(SUC n)) * S"), (← q r"&(SUC n)")] REAL_LT_LMUL_EQ) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN ASM_SIMP_TAC [REAL_MUL_RINV] THEN REWRITE_TAC [REAL_MUL_LID] THEN SIMP_TAC [], ASM_REAL_ARITH_TAC])

  let AVG_LT_IMP_SUM_POS ← prove
    r"!f:A->real tt (x:A) a n.
    inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) < a
    ==> sum(0..n) (\k. a - f(ITER k tt x)) > &0"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [real_gt] THEN REWRITE_TAC [SUM_SUB_NUMSEG, SUM_CONST_NUMSEG, SUB_0, ADD1] THEN REWRITE_TAC [(← GSYM ADD1)] THEN ABBREV_TAC (← q r"S = sum(0..n) (\k. (f:A->real)(ITER k tt x))") THEN SUBGOAL_THEN (← q r"&0 < &(SUC n)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"S < &(SUC n) * a") MP_TAC THENL [MP_TAC (← SPECL [(← q r"inv(&(SUC n)) * S"), (← q r"a:real"), (← q r"&(SUC n)")] REAL_LT_LMUL_EQ) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN ASM_SIMP_TAC [REAL_MUL_RINV] THEN REWRITE_TAC [REAL_MUL_LID] THEN SIMP_TAC [], ASM_REAL_ARITH_TAC])

  let ERGODIC_AVG_BOUNDED ← prove
    r"!p:A prob_space tt f C n x.
    measure_preserving p tt /\
    (!x. x IN prob_carrier p ==> abs(f x) <= C) /\
    x IN prob_carrier p
    ==> abs(inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) <= C"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN SUBGOAL_THEN (← q r"!k:num. ITER k (tt:A->A) x IN prob_carrier p") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (ITER k tt)") MP_TAC THENL [MATCH_MP_TAC MEASURE_PRESERVING_ITER THEN ASM_REWRITE_TAC [], DISCH_THEN (MP_TAC o (MATCH_MP MEASURE_PRESERVING_CARRIER)) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC n)) * (&(SUC n) * C)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_INV_EQ, REAL_POS], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k. abs((f:A->real)(ITER k tt x)))") THEN CONJ_TAC THENL [REWRITE_TAC [SUM_ABS_NUMSEG], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k:num. C:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"i:num"))) THEN REWRITE_TAC [] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0, ADD1] THEN REAL_ARITH_TAC]], ASM_SIMP_TAC [REAL_MUL_ASSOC, REAL_MUL_LINV, REAL_MUL_LID, REAL_LE_REFL]])

  let AVG_SHIFT_DIFF ← prove
    r"!f:A->real tt (x:A) n.
   inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt (tt x))) -
   inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) =
   inv(&(SUC n)) * (f(ITER (SUC n) tt x) - f(x))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_SUB_LDISTRIB)] THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"!k. (f:A->real)(ITER k tt (tt x)) = f(ITER (SUC k) tt x)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN AP_TERM_TAC THEN MP_TAC (← SPECL [(← q r"tt:A->A"), (← q r"k:num"), (← q r"1"), (← q r"x:A")] ITER_ADD) THEN REWRITE_TAC [ITER_1, ADD_SYM, (← GSYM ADD1)] THEN SIMP_TAC [], ALL_TAC] THEN REWRITE_TAC [(← GSYM SUM_SUB_NUMSEG)] THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [SUM_SING_NUMSEG, ITER, (← GSYM ADD1)] THEN REAL_ARITH_TAC, REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ITER] THEN REAL_ARITH_TAC])

  let ERGODIC_OSCILLATION_MEASURABLE ← prove
    r"!p:A prob_space tt f a b C.
    measure_preserving p tt /\ integrable p f /\ a < b /\
    (!x. x IN prob_carrier p ==> abs(f x) <= C)
    ==> {x | x IN prob_carrier p /\
                    real_liminf (\n. inv(&(SUC n)) *
                      sum(0..n) (\k. f(ITER k tt x))) < a /\
                    real_limsup (\n. inv(&(SUC n)) *
                      sum(0..n) (\k. f(ITER k tt x))) > b} IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space)
    (\x. real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n (x:A). inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))"), (← q r"\x:A. C:real")] RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE THEN ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST], REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
    real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) > b} IN
    prob_events p") ASSUME_TAC THENL [REWRITE_TAC [real_gt] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
     b < real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)))} =
     prob_carrier p DIFF {x | x IN prob_carrier p /\
       real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) <= b}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [prob_carrier] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)))"), (← q r"b:real")] RV_LE_EVENT) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [(← GSYM prob_carrier)], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
    real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) < a} IN
    prob_events p") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
     real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) < a} =
     {x | x IN prob_carrier p /\
       real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) + C) < a + C}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) =
      real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) + C) - C") (fun th => REWRITE_TAC [th] THEN REAL_ARITH_TAC) THEN MP_TAC (← ISPECL [(← q r"\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) + C"), (← q r"&0"), (← q r"&2 * C"), (← q r"C:real")] REAL_LIMINF_SUB_CONST) THEN BETA_TAC THEN SUBGOAL_THEN (← q r"(\n. (inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) + C) - C) =
      (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)))") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) + C)"), (← q r"a + C:real")] RV_STRICT_INEQ_EVENT) THEN ANTS_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n (x:A). inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) + C"), (← q r"&2 * C")] RANDOM_VARIABLE_REAL_LIMINF) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(\x:A. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) + C) =
       (\x. (\x. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) x + (\x. C) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN REFL_TAC, MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE THEN ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST]]], REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
    real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) < a /\
    real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) > b} =
    {x | x IN prob_carrier p /\
      real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) < a} INTER
    {x | x IN prob_carrier p /\
      real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) > b}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA])

  let ARCHIMEDEAN_INV_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"0 < m ==> ~(m = 0)")
    prove
      r"!c eps. &0 <= c /\ &0 < eps ==> ?N. c * inv(&(SUC N)) < eps"
      (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"c = &0") THENL [EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [REAL_MUL_LZERO], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < c") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"eps:real") REAL_ARCH) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"c:real"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"m:num")) THEN SUBGOAL_THEN (← q r"0 < m") ASSUME_TAC THENL [ASM_CASES_TAC (← q r"m = 0") THENL [UNDISCH_TAC (← q r"c < &m * eps") THEN ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC, ASM_ARITH_TAC], ALL_TAC] THEN EXISTS_TAC (← q r"m - 1") THEN SUBGOAL_THEN (← q r"SUC(m - 1) = m") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC (← q r"&m") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC, SUBGOAL_THEN (← q r"&m * c * inv(&m) = c") SUBST1_TAC THENL [GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)] THEN ASM_SIMP_TAC [REAL_MUL_LINV, REAL_OF_NUM_EQ, r1] THEN REWRITE_TAC [REAL_MUL_RID], ASM_REWRITE_TAC []]])

  let INF_PERTURB_BOUND ← prove
    r"!s t lb ub c N.
  (!n. lb <= s n) /\ (!n. s n <= ub) /\
  (!n. lb <= t n) /\ (!n. t n <= ub) /\
  (!n. abs(s n - t n) <= c * inv(&(SUC n))) /\ &0 <= c
  ==> inf {t k | k >= N} - c * inv(&(SUC N)) <= inf {s k | k >= N}"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INF THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MESON_TAC [GE, LE_REFL], REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN SUBGOAL_THEN (← q r"inf {(t:num->real) k | k >= N} <= t k") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"{(t:num->real) k | k >= N}"), (← q r"(t:num->real) k")] INF_LE_ELEMENT) THEN ANTS_TAC THENL [CONJ_TAC THENL [EXISTS_TAC (← q r"lb:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC []], REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n - t n) <= c * inv(&(SUC n))"))) THEN SUBGOAL_THEN (← q r"c * inv(&(SUC k)) <= c * inv(&(SUC N))") MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE, LT_0, LE_SUC] THEN ASM_MESON_TAC [GE], ABBREV_TAC (← q r"inft:real = inf {(t:num->real) k | k >= N}") THEN ASM_REAL_ARITH_TAC]])

  let INF_SUBSET_LE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"a ==> (a ==> b) ==> b")
    prove
      r"!s lb ub M N. (!n. lb <= s n) /\ (!n. s n <= ub) /\ M <= N
    ==> inf {s k | k >= M} <= inf {(s:num->real) k | k >= N}"
      (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q r"inf {(s:num->real) k | k >= M}") (← INST [((← q r"{(s:num->real) k | k >= N}"), (← q r"s:real->bool"))] REAL_LE_INF)) THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MESON_TAC [GE, LE_REFL], REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"{(s:num->real) k | k >= M}"), (← q r"(s:num->real) k")] INF_LE_ELEMENT) THEN ANTS_TAC THENL [CONJ_TAC THENL [EXISTS_TAC (← q r"lb:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [GE] THEN ASM_ARITH_TAC], REWRITE_TAC []]])

  let SUP_PERTURB_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"b <= d ==> abs(a - c) <= b ==> a <= c + d")
    prove
      r"!s t lb ub c N.
    (!n. lb <= s n) /\ (!n. s n <= ub) /\
    (!n. lb <= t n) /\ (!n. t n <= ub) /\
    (!n. abs(s n - t n) <= c * inv(&(SUC n))) /\ &0 <= c
    ==> sup {s k | k >= N} <= sup {t k | k >= N} + c * inv(&(SUC N))"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"S' = sup {(t:num->real) k | k >= N}") THEN MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MESON_TAC [GE, LE_REFL], ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN SUBGOAL_THEN (← q r"(s:num->real) k <= t k + c * inv(&(SUC N))") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n - t n) <= c * inv(&(SUC n))"))) THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE, LT_0, LE_SUC] THEN ASM_MESON_TAC [GE], ALL_TAC] THEN SUBGOAL_THEN (← q r"(t:num->real) k <= S'") ASSUME_TAC THENL [EXPAND_TAC "S'" THEN MP_TAC (← ISPECL [(← q r"{(t:num->real) k | k >= N}"), (← q r"(t:num->real) k")] ELEMENT_LE_SUP) THEN ANTS_TAC THENL [CONJ_TAC THENL [EXISTS_TAC (← q r"ub:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC []], REWRITE_TAC []], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let SUP_SUBSET_GE ← prove
    r"!s lb ub M N. (!n. lb <= s n) /\ (!n. s n <= ub) /\ M <= N
  ==> sup {s k | k >= N} <= sup {(s:num->real) k | k >= M}"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUP_LE_SUBSET THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MESON_TAC [GE, LE_REFL], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [GE] THEN ASM_ARITH_TAC, EXISTS_TAC (← q r"ub:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC []])

  -- @@RETURN BEGIN
  return { ERGODIC_SUM_SHIFT, ERGODIC_MAXSUM_MONO, ERGODIC_MAXSUM_GE_SUM,
           ERGODIC_MAXSUM_KEY_INEQ, ERGODIC_MAXSUM_RV, ERGODIC_MAXSUM_INTEGRABLE,
           ERGODIC_MAXSUM_POS_EVENT, MAXIMAL_ERGODIC_LEMMA, MAXIMAL_ERGODIC_INFINITE,
           ITER_IN_INVARIANT, MEL_INVARIANT_SET, REAL_LIMSUP_GT_EXISTS_BOUNDED,
           REAL_LIMINF_LT_EXISTS_BOUNDED, AVG_GT_IMP_SUM_POS, AVG_LT_IMP_SUM_POS,
           ERGODIC_AVG_BOUNDED, AVG_SHIFT_DIFF, ERGODIC_OSCILLATION_MEASURABLE,
           ARCHIMEDEAN_INV_BOUND, INF_PERTURB_BOUND, INF_SUBSET_LE, SUP_PERTURB_BOUND,
           SUP_SUBSET_GE }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- ergodic.ml phrases from line 1525 to 2190                              -/
/- ---------------------------------------------------------------------- -/

structure Ergodic03 where
  -- @@FIELDS
  REAL_LIMSUP_LE_SUP' : thm
  REAL_LIMINF_LE_PERTURB : thm
  REAL_LIMINF_PERTURB_NULL : thm
  REAL_LIMSUP_LE_PERTURB : thm
  REAL_LIMSUP_PERTURB_NULL : thm
  ERGODIC_AVG_DIFF_BOUND : thm
  ERGODIC_LIMSUP_SHIFT : thm
  ERGODIC_LIMINF_SHIFT : thm
  ERGODIC_OSCILLATION_INVARIANT : thm
  ERGODIC_OSCILLATION_NULL : thm
  BOUNDED_LIMSUP_LIMINF_CONVERGE : thm
  REAL_LIMINF_LE_LIMSUP_ABS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupErgodic03 [HolBase] (D : ErgodicDeps) (BErgodic01 : Ergodic01) (BErgodic02 : Ergodic02) :
    ExceptT String IO Ergodic03 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, SET_TAC, .. } := D
  let { ADD1, ARITH, ELEMENT_LE_SUP, ETA_AX, EXPECTATION_ADD, EXPECTATION_CMUL,
        EXPECTATION_INDICATOR, EXTENSION, FUN_EQ_THM, GE, IMP_IMP, INF_APPROACH,
        INF_LE_ELEMENT, INTEGRABLE_CONST, INTEGRABLE_INDICATOR,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_SUB, IN_ELIM_THM, IN_UNIV, LE_ADD,
        LE_ADDR, LE_REFL, LE_SUC, LT_0, MAX, MEMBER_NOT_EMPTY, NOT_SUC,
        PROB_CARRIER_NONEMPTY, PROB_POSITIVE, REALLIM_SEQUENTIALLY, .. } := D.core1
  let { REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NUM, REAL_LET_TRANS, REAL_LE_ANTISYM,
        REAL_LE_INF, REAL_LE_INF_SUBSET, REAL_LE_INV2, REAL_LE_INV_EQ, REAL_LE_LMUL,
        REAL_LE_REFL, REAL_LE_SUP, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_ADDR,
        REAL_LT_DIV, REAL_LT_MUL, REAL_MUL_AC, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_LINV, REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_POS,
        REAL_SUP_BOUNDS, REAL_SUP_LE, REAL_SUP_LE_SUBSET, RIGHT_IMP_FORALL_THM, SUBSET,
        SUB_0, SUM_ABS_NUMSEG, SUM_CONST_NUMSEG, SUM_LE_NUMSEG, SUP_APPROACH,
        real_liminf, real_limsup, .. } := D.core2
  let { MEASURE_PRESERVING_CARRIER, MEASURE_PRESERVING_ITER, REAL_LE_EPSILON,
        invariant_event, .. } := BErgodic01
  let { ARCHIMEDEAN_INV_BOUND, AVG_GT_IMP_SUM_POS, AVG_LT_IMP_SUM_POS, AVG_SHIFT_DIFF,
        ERGODIC_AVG_BOUNDED, ERGODIC_OSCILLATION_MEASURABLE, INF_PERTURB_BOUND,
        INF_SUBSET_LE, MEL_INVARIANT_SET, REAL_LIMINF_LT_EXISTS_BOUNDED,
        REAL_LIMSUP_GT_EXISTS_BOUNDED, SUP_PERTURB_BOUND, SUP_SUBSET_GE, .. } := BErgodic02
  -- @@SCOPE END

  let REAL_LIMSUP_LE_SUP' ← prove
    r"!s lb ub N. (!n. lb <= s n) /\ (!n. s n <= ub)
  ==> real_limsup s <= sup {(s:num->real) k | k >= N}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [real_limsup] THEN MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [EXISTS_TAC (← q r"lb:real") THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC) THEN MP_TAC (← ISPECL [(← q r"{(s:num->real) k | k >= m}"), (← q r"lb:real"), (← q r"ub:real")] REAL_SUP_BOUNDS) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MESON_TAC [GE, LE_REFL], REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []], SIMP_TAC []], REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"N:num") THEN REFL_TAC])

  let REAL_LIMINF_LE_PERTURB ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"p <= q /\ q - u <= r /\ r <= w /\ u <= v /\ v < z
      ==> p <= w + z")
    prove
      r"!s t lb ub c.
    (!n. lb <= s n) /\ (!n. s n <= ub) /\
    (!n. lb <= t n) /\ (!n. t n <= ub) /\
    (!n. abs(s n - t n) <= c * inv(&(SUC n))) /\ &0 <= c
    ==> real_liminf t <= real_liminf s"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_EPSILON THEN X_GEN_TAC (← q r"eps:real") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"c:real"), (← q r"eps:real")] ARCHIMEDEAN_INV_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN REWRITE_TAC [real_liminf] THEN MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"inf {(t:num->real) k | k >= 0}") THEN EXISTS_TAC (← q r"0") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"x:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") SUBST1_TAC) THEN MP_TAC (← INST [((← q r"inf {(t:num->real) k | k >= N + N0}"), (← q r"q:real")), ((← q r"inf {(s:num->real) k | k >= N + N0}"), (← q r"r:real")), ((← q r"c * inv(&(SUC(N + N0)))"), (← q r"u:real")), ((← q r"c * inv(&(SUC N0))"), (← q r"v:real")), ((← q r"inf {(t:num->real) k | k >= N}"), (← q r"p:real")), ((← q r"sup {inf {(s:num->real) k | k >= n} | n | T}"), (← q r"w:real")), ((← q r"eps:real"), (← q r"z:real"))] r1) THEN ANTS_TAC THENL [ALL_TAC, MESON_TAC []] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INF_SUBSET_LE THEN EXISTS_TAC (← q r"lb:real") THEN EXISTS_TAC (← q r"ub:real") THEN ASM_REWRITE_TAC [LE_ADD], MATCH_MP_TAC (← REWRITE_RULE [RIGHT_IMP_FORALL_THM, IMP_IMP] INF_PERTURB_BOUND) THEN EXISTS_TAC (← q r"lb:real") THEN EXISTS_TAC (← q r"ub:real") THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"inf {(s:num->real) k | k >= N + N0} IN
       {inf {s k | k >= n} | n | T}") ASSUME_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"N + N0:num") THEN REFL_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"{inf {(s:num->real) k | k >= n} | n | T}"), (← q r"inf {(s:num->real) k | k >= N + N0}")] ELEMENT_LE_SUP) THEN ANTS_TAC THENL [CONJ_TAC THENL [EXISTS_TAC (← q r"ub:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC) THEN MP_TAC (← ISPECL [(← q r"{(s:num->real) k | k >= m}"), (← q r"(s:num->real) m")] INF_LE_ELEMENT) THEN ANTS_TAC THENL [CONJ_TAC THENL [EXISTS_TAC (← q r"lb:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [GE, LE_REFL]], ASM_MESON_TAC [REAL_LE_TRANS]], ASM_REWRITE_TAC []], REWRITE_TAC []], MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE, LT_0] THEN REWRITE_TAC [LE_SUC, LE_ADDR], ASM_REWRITE_TAC []])

  let REAL_LIMINF_PERTURB_NULL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs(a - b) <= c ==> abs(b - a) <= c")
    let r2 ← REAL_ARITH (← q r"a <= b /\ b <= a ==> a = b")
    prove
      r"!s t lb ub c.
    (!n. lb <= s n) /\ (!n. s n <= ub) /\
    (!n. lb <= t n) /\ (!n. t n <= ub) /\
    (!n. abs(s n - t n) <= c * inv(&(SUC n))) /\ &0 <= c
    ==> real_liminf s = real_liminf t"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LIMINF_LE_PERTURB THEN MAP_EVERY EXISTS_TAC [(← q r"lb:real"), (← q r"ub:real"), (← q r"c:real")] THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LIMINF_LE_PERTURB THEN MAP_EVERY EXISTS_TAC [(← q r"lb:real"), (← q r"ub:real"), (← q r"c:real")] THEN ASM_REWRITE_TAC []])

  let REAL_LIMSUP_LE_PERTURB ← prove
    r"!s t lb ub c.
  (!n. lb <= s n) /\ (!n. s n <= ub) /\
  (!n. lb <= t n) /\ (!n. t n <= ub) /\
  (!n. abs(s n - t n) <= c * inv(&(SUC n))) /\ &0 <= c
  ==> real_limsup s <= real_limsup t"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_EPSILON THEN X_GEN_TAC (← q r"eps:real") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"c:real"), (← q r"eps / &2")] ARCHIMEDEAN_INV_BOUND) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN SUBGOAL_THEN (← q r"!m. lb <= sup {(t:num->real) k | k >= m}") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"{(t:num->real) k | k >= m}"), (← q r"lb:real"), (← q r"ub:real")] REAL_SUP_BOUNDS) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MESON_TAC [GE, LE_REFL], REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"?N1:num. sup {(t:num->real) k | k >= N1} < real_limsup t + eps / &2") (X_CHOOSE_TAC (← q r"N1:num")) THENL [REWRITE_TAC [real_limsup] THEN MP_TAC (← ISPECL [(← q r"{sup {(t:num->real) k | k >= n} | n IN (:num)}"), (← q r"inf {sup {(t:num->real) k | k >= n} | n IN (:num)} + eps / &2")] INF_APPROACH) THEN ANTS_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_UNIV] THEN REPEAT CONJ_TAC THENL [MESON_TAC [], EXISTS_TAC (← q r"lb:real") THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC) THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_LT_ADDR] THEN ASM_REAL_ARITH_TAC], REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"y:real") MP_TAC) THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q r"m:num")) ASSUME_TAC) THEN EXISTS_TAC (← q r"m:num") THEN ASM_MESON_TAC []], ALL_TAC] THEN ABBREV_TAC (← q r"N = N0 + N1:num") THEN MP_TAC (← ISPECL [(← q r"s:num->real"), (← q r"lb:real"), (← q r"ub:real"), (← q r"N:num")] REAL_LIMSUP_LE_SUP') THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"s:num->real"), (← q r"t:num->real"), (← q r"lb:real"), (← q r"ub:real"), (← q r"c:real"), (← q r"N:num")] SUP_PERTURB_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"t:num->real"), (← q r"lb:real"), (← q r"ub:real"), (← q r"N1:num"), (← q r"N:num")] SUP_SUBSET_GE) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [EXPAND_TAC "N" THEN ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"c * inv(&(SUC N)) <= c * inv(&(SUC N0))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE, LT_0, LE_SUC] THEN EXPAND_TAC "N" THEN ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"ls = real_limsup (s:num->real)") THEN ABBREV_TAC (← q r"lt = real_limsup (t:num->real)") THEN ABBREV_TAC (← q r"ss = sup {(s:num->real) k | k >= N}") THEN ABBREV_TAC (← q r"st = sup {(t:num->real) k | k >= N}") THEN ABBREV_TAC (← q r"st1 = sup {(t:num->real) k | k >= N1}") THEN ABBREV_TAC (← q r"d = c * inv(&(SUC N))") THEN ABBREV_TAC (← q r"d0 = c * inv(&(SUC N0))") THEN ASM_REAL_ARITH_TAC)

  let REAL_LIMSUP_PERTURB_NULL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs(a - b) <= c ==> abs(b - a) <= c")
    let r2 ← REAL_ARITH (← q r"a <= b /\ b <= a ==> a = b")
    prove
      r"!s t lb ub c.
    (!n. lb <= s n) /\ (!n. s n <= ub) /\
    (!n. lb <= t n) /\ (!n. t n <= ub) /\
    (!n. abs(s n - t n) <= c * inv(&(SUC n))) /\ &0 <= c
    ==> real_limsup s = real_limsup t"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LIMSUP_LE_PERTURB THEN MAP_EVERY EXISTS_TAC [(← q r"lb:real"), (← q r"ub:real"), (← q r"c:real")] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LIMSUP_LE_PERTURB THEN MAP_EVERY EXISTS_TAC [(← q r"lb:real"), (← q r"ub:real"), (← q r"c:real")] THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC []])

  let ERGODIC_AVG_DIFF_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs a <= C /\ abs b <= C ==> abs(a - b) <= &2 * C")
    prove
      r"!p:A prob_space tt f C x n. measure_preserving p tt /\
    (!x. x IN prob_carrier p ==> abs(f x) <= C) /\ &0 <= C /\
    x IN prob_carrier p
    ==> abs(inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt (tt x))) -
            inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) <=
        (&2 * C) * inv(&(SUC n))"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"f:A->real"), (← q r"tt:A->A"), (← q r"x:A"), (← q r"n:num")] AVG_SHIFT_DIFF) THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC n)) * (&2 * C)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN SIMP_TAC [REAL_LE_INV_EQ, REAL_POS] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"ITER (SUC n) (tt:A->A) x IN prob_carrier p") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"SUC n") (← MATCH_MP MEASURE_PRESERVING_ITER (← ASSUME (← q r"measure_preserving (p:A prob_space) tt")))) THEN DISCH_THEN (MP_TAC o (MATCH_MP MEASURE_PRESERVING_CARRIER)) THEN ASM SET_TAC [], ASM_SIMP_TAC []], ASM_SIMP_TAC []], REWRITE_TAC [REAL_MUL_AC] THEN REAL_ARITH_TAC])

  let ERGODIC_LIMSUP_SHIFT ← prove
    r"!p:A prob_space tt f C. measure_preserving p tt /\
  (!x. x IN prob_carrier p ==> abs(f x) <= C) /\ &0 <= C
  ==> !x. x IN prob_carrier p ==>
    real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt (tt x)))) =
    real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"\n:num. inv(&(SUC n)) * sum(0..n)
     (\k. (f:A->real)(ITER k (tt:A->A) (tt (x:A))))"), (← q r"\n:num. inv(&(SUC n)) * sum(0..n)
     (\k. (f:A->real)(ITER k (tt:A->A) (x:A)))"), (← q r"--C:real"), (← q r"C:real"), (← q r"&2 * C")] REAL_LIMSUP_LE_PERTURB) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"tt (x:A):A")] ERGODIC_AVG_BOUNDED) THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"tt (x:A):A")] ERGODIC_AVG_BOUNDED) THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"x:A"), (← q r"n:num")] ERGODIC_AVG_DIFF_BOUND) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC], MP_TAC (← ISPECL [(← q r"\n:num. inv(&(SUC n)) * sum(0..n)
     (\k. (f:A->real)(ITER k (tt:A->A) (x:A)))"), (← q r"\n:num. inv(&(SUC n)) * sum(0..n)
     (\k. (f:A->real)(ITER k (tt:A->A) (tt (x:A))))"), (← q r"--C:real"), (← q r"C:real"), (← q r"&2 * C")] REAL_LIMSUP_LE_PERTURB) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"tt (x:A):A")] ERGODIC_AVG_BOUNDED) THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"tt (x:A):A")] ERGODIC_AVG_BOUNDED) THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"x:A"), (← q r"n:num")] ERGODIC_AVG_DIFF_BOUND) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]])

  let ERGODIC_LIMINF_SHIFT ← prove
    r"!p:A prob_space tt f C. measure_preserving p tt /\
  (!x. x IN prob_carrier p ==> abs(f x) <= C) /\ &0 <= C
  ==> !x. x IN prob_carrier p ==>
    real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt (tt x)))) =
    real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"\n:num. inv(&(SUC n)) * sum(0..n)
     (\k. (f:A->real)(ITER k (tt:A->A) (x:A)))"), (← q r"\n:num. inv(&(SUC n)) * sum(0..n)
     (\k. (f:A->real)(ITER k (tt:A->A) (tt (x:A))))"), (← q r"--C:real"), (← q r"C:real"), (← q r"&2 * C")] REAL_LIMINF_LE_PERTURB) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"tt (x:A):A")] ERGODIC_AVG_BOUNDED) THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"tt (x:A):A")] ERGODIC_AVG_BOUNDED) THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"x:A"), (← q r"n:num")] ERGODIC_AVG_DIFF_BOUND) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC], MP_TAC (← ISPECL [(← q r"\n:num. inv(&(SUC n)) * sum(0..n)
     (\k. (f:A->real)(ITER k (tt:A->A) (tt (x:A))))"), (← q r"\n:num. inv(&(SUC n)) * sum(0..n)
     (\k. (f:A->real)(ITER k (tt:A->A) (x:A)))"), (← q r"--C:real"), (← q r"C:real"), (← q r"&2 * C")] REAL_LIMINF_LE_PERTURB) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"tt (x:A):A")] ERGODIC_AVG_BOUNDED) THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"tt (x:A):A")] ERGODIC_AVG_BOUNDED) THEN ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"x:A"), (← q r"n:num")] ERGODIC_AVG_DIFF_BOUND) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]])

  let ERGODIC_OSCILLATION_INVARIANT ← prove
    r"!p:A prob_space tt f C a b.
  measure_preserving p tt /\ integrable p f /\
  (!x. x IN prob_carrier p ==> abs(f x) <= C) /\ a < b
  ==> invariant_event p tt {x | x IN prob_carrier p /\
    real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) < a /\
    real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) > b}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 <= C") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"p:A prob_space") PROB_CARRIER_NONEMPTY) THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"z:A")) THEN SUBGOAL_THEN (← q r"abs((f:A->real) z) <= C") MP_TAC THENL [ASM_SIMP_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN REWRITE_TAC [invariant_event] THEN CONJ_TAC THENL [MATCH_MP_TAC ERGODIC_OSCILLATION_MEASURABLE THEN EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real")] ERGODIC_LIMSUP_SHIFT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real")] ERGODIC_LIMINF_SHIFT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_SIMP_TAC [MEASURE_PRESERVING_CARRIER], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real")] ERGODIC_LIMSUP_SHIFT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real")] ERGODIC_LIMINF_SHIFT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC []])

  let ERGODIC_OSCILLATION_NULL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x * y < &0 <=> &0 < (--x) * y")
    let r2 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space tt f a b C.
      measure_preserving p tt /\ integrable p f /\ a < b /\
      (!x. x IN prob_carrier p ==> abs(f x) <= C)
      ==> prob p {x | x IN prob_carrier p /\
                      real_liminf (\n. inv(&(SUC n)) *
                        sum(0..n) (\k. f(ITER k tt x))) < a /\
                      real_limsup (\n. inv(&(SUC n)) *
                        sum(0..n) (\k. f(ITER k tt x))) > b} = &0"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"O_ab = {x:A | x IN prob_carrier p /\
      real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) < a /\
      real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) > b}") THEN SUBGOAL_THEN (← q r"(O_ab:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "O_ab" THEN MATCH_MP_TAC ERGODIC_OSCILLATION_MEASURABLE THEN EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"invariant_event (p:A prob_space) (tt:A->A) (O_ab:A->bool)") ASSUME_TAC THENL [EXPAND_TAC "O_ab" THEN MATCH_MP_TAC ERGODIC_OSCILLATION_INVARIANT THEN EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A n. x IN prob_carrier p ==>
      abs(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) <= C") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!k:num. ITER k (tt:A->A) x IN prob_carrier p") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← SPEC (← q r"k:num") (← MATCH_MP MEASURE_PRESERVING_ITER (← ASSUME (← q r"measure_preserving (p:A prob_space) tt")))) THEN DISCH_THEN (MP_TAC o (MATCH_MP MEASURE_PRESERVING_CARRIER)) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. abs((f:A->real)(ITER k tt x)) <= C") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(sum(0..n) (\k. (f:A->real)(ITER k tt x))) <= &(SUC n) * C") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k:num. C:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k. abs((f:A->real)(ITER k tt x)))") THEN CONJ_TAC THENL [REWRITE_TAC [SUM_ABS_NUMSEG], MATCH_MP_TAC SUM_LE_NUMSEG THEN ASM_REWRITE_TAC []], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0, ADD1] THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC n)) * (&(SUC n) * C)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_INV_EQ, REAL_POS], ASM_REWRITE_TAC []], ASM_SIMP_TAC [REAL_MUL_ASSOC, REAL_MUL_LINV, REAL_MUL_LID, REAL_LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN O_ab ==>
      ?n. sum(0..n) (\k. ((f:A->real)(ITER k tt x) - b)) > &0") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN EXPAND_TAC "O_ab" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!n. --(C:real) <= inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"x:A"), (← q r"n:num")])) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) <= C") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"x:A"), (← q r"n:num")])) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))"), (← q r"b:real"), (← q r"--C:real"), (← q r"C:real")] REAL_LIMSUP_GT_EXISTS_BOUNDED) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"m:num")) THEN EXISTS_TAC (← q r"m:num") THEN MATCH_MP_TAC (← SPEC_ALL AVG_GT_IMP_SUM_POS) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN O_ab ==>
      ?n. sum(0..n) (\k. (a - (f:A->real)(ITER k tt x))) > &0") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN EXPAND_TAC "O_ab" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!n. --(C:real) <= inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"x:A"), (← q r"n:num")])) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) <= C") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"x:A"), (← q r"n:num")])) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))"), (← q r"a:real"), (← q r"--C:real"), (← q r"C:real")] REAL_LIMINF_LT_EXISTS_BOUNDED) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"m:num")) THEN EXISTS_TAC (← q r"m:num") THEN MATCH_MP_TAC (← SPEC_ALL AVG_LT_IMP_SUM_POS) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. (f:A->real) x - b)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. a - (f:A->real) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space) (\x. ((f:A->real) x - b) * indicator_fn O_ab x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. (f:A->real) x - b"), (← q r"O_ab:A->bool")] MEL_INVARIANT_SET) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN EXISTS_TAC (← q r"n:num") THEN BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space) (\x. (a - (f:A->real) x) * indicator_fn O_ab x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. a - (f:A->real) x"), (← q r"O_ab:A->bool")] MEL_INVARIANT_SET) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN EXISTS_TAC (← q r"n:num") THEN BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((f:A->real) x - b) * indicator_fn O_ab x) +
      expectation p (\x. (a - f x) * indicator_fn O_ab x) =
      (a - b) * prob p O_ab") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((f:A->real) x - b) * indicator_fn (O_ab:A->bool) x) +
      expectation p (\x. (a - f x) * indicator_fn O_ab x) =
      expectation p (\x. ((f x - b) * indicator_fn O_ab x + (a - f x) * indicator_fn O_ab x))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x - b) * indicator_fn (O_ab:A->bool) x +
       (a - f x) * indicator_fn O_ab x) = (\x. (a - b) * indicator_fn O_ab x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"a - b:real"), (← q r"indicator_fn (O_ab:A->bool)")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(a - b) * prob (p:A prob_space) O_ab >= &0") ASSUME_TAC THENL [UNDISCH_TAC (← q r"&0 <= expectation (p:A prob_space) (\x. ((f:A->real) x - b) * indicator_fn O_ab x)") THEN UNDISCH_TAC (← q r"&0 <= expectation (p:A prob_space) (\x. (a - (f:A->real) x) * indicator_fn O_ab x)") THEN ASM_REAL_ARITH_TAC, SUBGOAL_THEN (← q r"&0 <= prob (p:A prob_space) O_ab") ASSUME_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ASM_CASES_TAC (← q r"prob (p:A prob_space) O_ab = &0") THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < prob (p:A prob_space) O_ab") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(a - b) * prob (p:A prob_space) O_ab < &0") MP_TAC THENL [REWRITE_TAC [r1] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]]]])

  let BOUNDED_LIMSUP_LIMINF_CONVERGE ← prove
    r"!s:num->real C.
    (!n. abs(s n) <= C) /\ real_limsup s = real_liminf s
    ==> (s ---> real_limsup s) sequentially"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN ABBREV_TAC (← q r"L = real_limsup s") THEN SUBGOAL_THEN (← q r"!n:num. (s:num->real) n <= sup {s k | k >= n}") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC ELEMENT_LE_SUP THEN CONJ_TAC THENL [EXISTS_TAC (← q r"C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC, REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"n:num") THEN REWRITE_TAC [LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. inf {(s:num->real) k | k >= n} <= s n") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [EXISTS_TAC (← q r"--C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC, REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"n:num") THEN REWRITE_TAC [LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m n:num. m <= n ==> sup {(s:num->real) k | k >= n} <= sup {s k | k >= m}") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUP_LE_SUBSET THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"(s:num->real) n") THEN EXISTS_TAC (← q r"n:num") THEN REWRITE_TAC [LE_REFL], CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, EXISTS_TAC (← q r"C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m n:num. m <= n ==> inf {(s:num->real) k | k >= m} <= inf {s k | k >= n}") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_INF_SUBSET THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"(s:num->real) n") THEN EXISTS_TAC (← q r"n:num") THEN REWRITE_TAC [LE_REFL], CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, EXISTS_TAC (← q r"--C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"?N1:num. sup {(s:num->real) k | k >= N1} < L + e") STRIP_ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"{sup {(s:num->real) k | k >= n} | n IN (:num)}"), (← q r"L + e:real")] INF_APPROACH) THEN SUBGOAL_THEN (← q r"inf {sup {(s:num->real) k | k >= n} | n IN (:num)} = L") (fun th => REWRITE_TAC [th]) THENL [EXPAND_TAC "L" THEN REWRITE_TAC [real_limsup], ALL_TAC] THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"sup {(s:num->real) k | k >= 0}") THEN EXISTS_TAC (← q r"0") THEN REFL_TAC, CONJ_TAC THENL [EXISTS_TAC (← q r"--C:real") THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"x:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:num") SUBST1_TAC) THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(s:num->real) p") THEN CONJ_TAC THENL [MP_TAC (← SPEC (← q r"p:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC, MATCH_MP_TAC ELEMENT_LE_SUP THEN CONJ_TAC THENL [EXISTS_TAC (← q r"C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC, REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"p:num") THEN REWRITE_TAC [LE_REFL]]], ASM_REAL_ARITH_TAC]], REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"?N2:num. L - e < inf {(s:num->real) k | k >= N2}") STRIP_ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"{inf {(s:num->real) k | k >= n} | n IN (:num)}"), (← q r"L - e:real")] SUP_APPROACH) THEN SUBGOAL_THEN (← q r"sup {inf {(s:num->real) k | k >= n} | n IN (:num)} = L") (fun th => REWRITE_TAC [th]) THENL [UNDISCH_TAC (← q r"L = real_liminf s") THEN REWRITE_TAC [real_liminf] THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← SYM th)])), ALL_TAC] THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"inf {(s:num->real) k | k >= 0}") THEN EXISTS_TAC (← q r"0") THEN REFL_TAC, CONJ_TAC THENL [EXISTS_TAC (← q r"C:real") THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"x:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:num") SUBST1_TAC) THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(s:num->real) p") THEN CONJ_TAC THENL [MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [EXISTS_TAC (← q r"--C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC, REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"p:num") THEN REWRITE_TAC [LE_REFL]], MP_TAC (← SPEC (← q r"p:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC], ASM_REAL_ARITH_TAC]], REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN MESON_TAC []], ALL_TAC] THEN EXISTS_TAC (← q r"MAX N1 N2") THEN X_GEN_TAC (← q r"q:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"N1 <= q /\ N2 <= (q:num)") STRIP_ASSUME_TAC THENL [POP_ASSUM MP_TAC THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sup {(s:num->real) k | k >= q} <= sup {s k | k >= N1}") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"N1:num"), (← q r"q:num")] (← ASSUME (← q r"!m n:num. m <= n ==> sup {(s:num->real) k | k >= n} <= sup {s k | k >= m}"))) THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"inf {(s:num->real) k | k >= N2} <= inf {s k | k >= q}") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"N2:num"), (← q r"q:num")] (← ASSUME (← q r"!m n:num. m <= n ==> inf {(s:num->real) k | k >= m} <= inf {s k | k >= n}"))) THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"L - e < (s:num->real) q") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"inf {(s:num->real) k | k >= q}") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"inf {(s:num->real) k | k >= N2}") THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(s:num->real) q < L + e") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"sup {(s:num->real) k | k >= N1}") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sup {(s:num->real) k | k >= q}") THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let REAL_LIMINF_LE_LIMSUP_ABS ← prove
    r"!s:num->real C. (!n. abs(s n) <= C)
   ==> real_liminf s <= real_limsup s"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [real_limsup, real_liminf] THEN MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"x:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC) THEN MATCH_MP_TAC REAL_LE_INF THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:num") SUBST1_TAC) THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(s:num->real)(MAX m p)") THEN CONJ_TAC THENL [MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [EXISTS_TAC (← q r"--C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC, REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"MAX m p") THEN REWRITE_TAC [MAX] THEN ARITH_TAC], MP_TAC (← ISPECL [(← q r"{(s:num->real) k | k >= p}"), (← q r"(s:num->real)(MAX m p)"), (← q r"C:real"), (← q r"(s:num->real)(MAX m p)")] REAL_LE_SUP) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"MAX m p") THEN REWRITE_TAC [MAX] THEN ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"k:num") (← ASSUME (← q r"!n. abs((s:num->real) n) <= C"))) THEN REAL_ARITH_TAC, REAL_ARITH_TAC]])

  -- @@RETURN BEGIN
  return { REAL_LIMSUP_LE_SUP', REAL_LIMINF_LE_PERTURB, REAL_LIMINF_PERTURB_NULL,
           REAL_LIMSUP_LE_PERTURB, REAL_LIMSUP_PERTURB_NULL, ERGODIC_AVG_DIFF_BOUND,
           ERGODIC_LIMSUP_SHIFT, ERGODIC_LIMINF_SHIFT, ERGODIC_OSCILLATION_INVARIANT,
           ERGODIC_OSCILLATION_NULL, BOUNDED_LIMSUP_LIMINF_CONVERGE,
           REAL_LIMINF_LE_LIMSUP_ABS }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- ergodic.ml phrases from line 2227 to 2667                              -/
/- ---------------------------------------------------------------------- -/

structure Ergodic04 where
  -- @@FIELDS
  BIRKHOFF_ERGODIC_THEOREM_BOUNDED : thm
  WIENER_MAXIMAL_INEQUALITY : thm
  ERGODIC_TRUNCATION_INTEGRABLE : thm
  ERGODIC_TRUNCATION_ABS_BOUND : thm
  ERGODIC_TRUNCATION_POINTWISE : thm
  ERGODIC_TRUNCATION_L1 : thm
  AVG_GT_IMP_MAXSUM_POS : thm
  BIRKHOFF_OSCILLATION_CONTAINMENT : thm
  NOT_CONVERGENT_OSCILLATION : thm
  BIRKHOFF_ERGODIC_THEOREM : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupErgodic04 [HolBase] (D : ErgodicDeps) (BErgodic01 : Ergodic01) (BErgodic02 : Ergodic02) (BErgodic03 : Ergodic03) :
    ExceptT String IO Ergodic04 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_FIELD, REAL_RAT_REDUCE_CONV, SET_TAC, TAUT, .. } := D
  let { ADD1, BETA_THM, CONVERGENT_EQ_CAUCHY, COUNTABLE_AS_IMAGE, COUNTABLE_CROSS,
        COUNTABLE_IMAGE, COUNTABLE_RATIONAL, COUNTABLE_SUBSET, CROSS, DE_MORGAN_THM,
        DIST_LIFT, DOMINATED_CONVERGENCE, ETA_AX, EXISTS_IN_GSPEC, EXISTS_IN_IMAGE,
        EXISTS_PAIR_THM, EXPECTATION_CMUL, EXPECTATION_CONST, EXPECTATION_INDICATOR,
        EXPECTATION_MONO, EXPECTATION_POS, EXPECTATION_SUB, EXTENSION, FORALL_IN_IMAGE,
        FORALL_PAIR_THM, FST, FUN_EQ_THM, GE, IMAGE_EQ_EMPTY, IN, INTEGRABLE_ABS,
        INTEGRABLE_CMUL, INTEGRABLE_CONST, INTEGRABLE_INDICATOR, INTEGRABLE_MAX,
        INTEGRABLE_MIN, INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_SUB, IN_ELIM_THM,
        IN_IMAGE, IN_INTERS, IN_UNION, IN_UNIONS, IN_UNIV, LE_REFL, LIFT_DROP,
        LIM_SEQUENTIALLY, LT_0, MEMBER_NOT_EMPTY, NOT_EXISTS_THM, NOT_FORALL_THM,
        NOT_IMP, NOT_SUC, NULL_EVENT_COUNTABLE_UNION, NUM_COUNTABLE, PAIR_EQ,
        PROB_COUNTABLE_INTERS_IN_EVENTS, PROB_COUNTABLE_UNION_IN_EVENTS,
        PROB_INDEXED_UNION_IN_EVENTS, PROB_MONO, PROB_POSITIVE, PROB_SUBADDITIVE,
        PROB_UNION_IN_EVENTS, RATIONAL_BETWEEN, RATIONAL_CLOSED, REALLIM_ABS,
        REALLIM_SEQUENTIALLY, .. } := D.core1
  let { REAL_ABS_ABS, REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NUM, REAL_ABS_POS,
        REAL_ADD_LDISTRIB, REAL_ADD_LID, REAL_ARCH_INV, REAL_ARCH_SIMPLE, REAL_INV_INV,
        REAL_LET_TRANS, REAL_LE_INV2, REAL_LE_INV_EQ, REAL_LE_LMUL, REAL_LE_RDIV_EQ,
        REAL_LE_REFL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE,
        REAL_LT_INV_EQ, REAL_LT_LMUL, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LINV,
        REAL_MUL_RID, REAL_MUL_RINV, REAL_MUL_RZERO, REAL_NOT_LT, REAL_OF_NUM_EQ,
        REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_POS, SKOLEM_THM, SND,
        SUBSET, SUB_0, SUM_ABS_NUMSEG, SUM_ADD_NUMSEG, SUM_CONST_NUMSEG, SUM_EQ_NUMSEG,
        SUM_LE_NUMSEG, SUM_SUB_NUMSEG, UNIV_NOT_EMPTY, almost_surely, cauchy,
        indicator_fn, null_event, real_div, real_gt, .. } := D.core2
  let { MEASURE_PRESERVING_CARRIER, MEASURE_PRESERVING_ITER, REAL_LE_EPSILON, .. } := BErgodic01
  let { ERGODIC_MAXSUM_GE_SUM, ERGODIC_MAXSUM_POS_EVENT,
        ERGODIC_OSCILLATION_MEASURABLE, MAXIMAL_ERGODIC_INFINITE, .. } := BErgodic02
  let { BOUNDED_LIMSUP_LIMINF_CONVERGE, ERGODIC_OSCILLATION_NULL,
        REAL_LIMINF_LE_LIMSUP_ABS, .. } := BErgodic03
  -- @@SCOPE END

  let BIRKHOFF_ERGODIC_THEOREM_BOUNDED ← prove
    r"!p:A prob_space tt f C.
    measure_preserving p tt /\ integrable p f /\
    (!x. x IN prob_carrier p ==> abs(f x) <= C)
    ==> almost_surely p
          {x | ?L. ((\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)))
                    ---> L) sequentially}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
     ~(x IN {x | ?L. ((\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) ---> L) sequentially})} =
   {x | x IN prob_carrier p /\
     ~(?L. ((\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) ---> L) sequentially)}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"COUNTABLE {(a:real,b:real) | rational a /\ rational b /\ a < b} /\
    ~({(a:real,b:real) | rational a /\ rational b /\ a < b} = {})") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC (← q r"rational CROSS (rational:real->bool)") THEN SIMP_TAC [COUNTABLE_CROSS, COUNTABLE_RATIONAL] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, CROSS, FORALL_PAIR_THM, IN] THEN MESON_TAC [], REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, EXISTS_PAIR_THM] THEN MAP_EVERY EXISTS_TAC [(← q r"&0"), (← q r"&1"), (← q r"&0"), (← q r"&1")] THEN REWRITE_TAC [PAIR_EQ, RATIONAL_CLOSED] THEN CONV_TAC REAL_RAT_REDUCE_CONV], ALL_TAC] THEN SUBGOAL_THEN (← q r"?g:num->real#real.
    {(a,b) | rational a /\ rational b /\ a < b} = IMAGE g (:num)") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC COUNTABLE_AS_IMAGE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. rational(FST((g:num->real#real) n)) /\
    rational(SND(g n)) /\ FST(g n) < SND(g n)") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(g:num->real#real) n IN
     {(a,b) | rational a /\ rational b /\ a < b}") MP_TAC THENL [UNDISCH_TAC (← q r"{a:real,b | rational a /\ rational b /\ a < b} =
      IMAGE (g:num->real#real) (:num)") THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN SPEC_TAC ((← q r"(g:num->real#real) n"), (← q r"p':real#real")) THEN REWRITE_TAC [FORALL_PAIR_THM, IN_ELIM_THM, FST, SND, PAIR_EQ] THEN MESON_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"UNIONS {(\n. {x:A | x IN prob_carrier p /\
    real_liminf (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) < FST((g:num->real#real) n) /\
    real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. f(ITER k tt x))) > SND(g n)}) n | n IN (:num)}") THEN REWRITE_TAC [BETA_THM] THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN GEN_TAC THEN REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MATCH_MP_TAC ERGODIC_OSCILLATION_MEASURABLE THEN EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"FST((g:num->real#real) n)"), (← q r"SND((g:num->real#real) n)"), (← q r"C:real")] ERGODIC_OSCILLATION_NULL) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [ASM_MESON_TAC [], REWRITE_TAC []]], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIONS, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ABBREV_TAC (← q r"s = (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x)))") THEN SUBGOAL_THEN (← q r"!n:num. abs((s:num->real) n) <= C") ASSUME_TAC THENL [EXPAND_TAC "s" THEN REWRITE_TAC [] THEN GEN_TAC THEN SUBGOAL_THEN (← q r"!k:num. ITER k (tt:A->A) x IN prob_carrier p") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← SPEC (← q r"k:num") (← MATCH_MP MEASURE_PRESERVING_ITER (← ASSUME (← q r"measure_preserving (p:A prob_space) tt")))) THEN DISCH_THEN (MP_TAC o (MATCH_MP MEASURE_PRESERVING_CARRIER)) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. abs((f:A->real)(ITER k tt x)) <= C") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(sum(0..n) (\k. (f:A->real)(ITER k tt x))) <= &(SUC n) * C") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k:num. C:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k. abs((f:A->real)(ITER k tt x)))") THEN CONJ_TAC THENL [REWRITE_TAC [SUM_ABS_NUMSEG], MATCH_MP_TAC SUM_LE_NUMSEG THEN ASM_REWRITE_TAC []], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0, ADD1] THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC n)) * (&(SUC n) * C)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_INV_EQ, REAL_POS], ASM_REWRITE_TAC []], ASM_SIMP_TAC [REAL_MUL_ASSOC, REAL_MUL_LINV, REAL_MUL_LID, REAL_LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(real_limsup s = real_liminf s)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"~(?L:real. (s ---> L) sequentially)") THEN REWRITE_TAC [] THEN EXISTS_TAC (← q r"real_limsup s") THEN MATCH_MP_TAC BOUNDED_LIMSUP_LIMINF_CONVERGE THEN EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_liminf s < real_limsup s") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"s:num->real"), (← q r"C:real")] REAL_LIMINF_LE_LIMSUP_ABS) THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"real_liminf s"), (← q r"real_limsup s")] RATIONAL_BETWEEN) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q1:real") STRIP_ASSUME_TAC) THEN MP_TAC (← SPECL [(← q r"q1:real"), (← q r"real_limsup s")] RATIONAL_BETWEEN) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q2:real") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"?nn:num. (g:num->real#real) nn = (q1,q2)") STRIP_ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(q1:real,q2:real) IN IMAGE (g:num->real#real) (:num)") MP_TAC THENL [UNDISCH_TAC (← q r"{a,b | rational a /\ rational b /\ a < b} = IMAGE (g:num->real#real) (:num)") THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC [IN_ELIM_THM, PAIR_EQ] THEN MAP_EVERY EXISTS_TAC [(← q r"q1:real"), (← q r"q2:real")] THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN MESON_TAC []], ALL_TAC] THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
    real_liminf (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) < FST((g:num->real#real) nn) /\
    real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. f(ITER k tt x))) > SND(g nn)}") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"nn:num") THEN REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [FST, SND] THEN REWRITE_TAC [real_gt] THEN ASM_REWRITE_TAC [])

  let WIENER_MAXIMAL_INEQUALITY ← prove
    r"!p:A prob_space tt (f:A->real) lam.
    measure_preserving p tt /\ integrable p f /\
    (!x. x IN prob_carrier p ==> &0 <= f x) /\ &0 < lam
    ==> prob p {x | x IN prob_carrier p /\
          (?n. ergodic_maxsum (\x. f x - lam) tt n x > &0)}
        <= inv(lam) * expectation p f"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. (f:A->real) x - lam)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\
    (?n. ergodic_maxsum (\x. (f:A->real) x - lam) tt n x > &0)}") THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "A" THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
     (?n. ergodic_maxsum (\x. (f:A->real) x - lam) tt n x > &0)} =
     UNIONS {({x:A | x IN prob_carrier p /\
       ergodic_maxsum (\x. f x - lam) tt n x > &0}) | n IN (:num)}") SUBST1_TAC THENL [SET_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC ERGODIC_MAXSUM_POS_EVENT THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space)
    (\x. ((f:A->real) x - lam) * indicator_fn A x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. (f:A->real) x - lam")] MAXIMAL_ERGODIC_INFINITE) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
     (?n. ergodic_maxsum (\x. (f:A->real) x - lam) tt n x > &0)} = A") (fun th => REWRITE_TAC [th]) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"lam * prob (p:A prob_space) A <= expectation p (f:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
     (\x. (f:A->real) x * indicator_fn A x)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space)
      (\x. ((f:A->real) x - lam) * indicator_fn A x) =
      expectation p (\x. f x * indicator_fn A x) - lam * prob p A") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x - lam) * indicator_fn (A:A->bool) x) =
       (\x. f x * indicator_fn A x - lam * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
       (\x. (f:A->real) x * indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
       (\x. lam * indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"lam:real"), (← q r"indicator_fn (A:A->bool)")] INTEGRABLE_CMUL) THEN ASM_SIMP_TAC [INTEGRABLE_INDICATOR, ETA_AX], ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_SUB] THEN AP_TERM_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"lam:real"), (← q r"indicator_fn (A:A->bool)")] EXPECTATION_CMUL) THEN ASM_SIMP_TAC [INTEGRABLE_INDICATOR, ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC [], ASM_REAL_ARITH_TAC], MATCH_MP_TAC EXPECTATION_MONO THEN ASM_SIMP_TAC [INTEGRABLE_MUL_INDICATOR_FN] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID, REAL_LE_REFL], REWRITE_TAC [REAL_MUL_RZERO] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= prob (p:A prob_space) A") ASSUME_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space) (f:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [(← GSYM REAL_LE_RDIV_EQ)] THEN SUBGOAL_THEN (← q r"inv lam * expectation (p:A prob_space) (f:A->real) =
    expectation p f / lam") SUBST1_TAC THENL [REWRITE_TAC [real_div], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC)

  let ERGODIC_TRUNCATION_INTEGRABLE ← prove
    r"!p:A prob_space (f:A->real) M.
    integrable p f ==> integrable p (\x. max (-- &M) (min (&M) (f x)))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. max (-- &M) (min (&M) ((f:A->real) x))) =
    (\x. max ((\x. -- &M) x) (min ((\x. &M) x) (f x)))") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_MAX THEN CONJ_TAC THENL [REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_MIN THEN ASM_REWRITE_TAC [INTEGRABLE_CONST])

  let ERGODIC_TRUNCATION_ABS_BOUND ← prove
    r"!f:A->real x M. abs(f x - max (-- &M) (min (&M) (f x))) <= abs(f x)"
    (REPEAT GEN_TAC THEN REAL_ARITH_TAC)

  let ERGODIC_TRUNCATION_POINTWISE ← prove
    r"!f:A->real x. ((\M. f x - max(-- &M) (min (&M) (f x))) ---> &0) sequentially"
    (REPEAT GEN_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"abs((f:A->real) x)") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"M:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs((f:A->real) x) <= &M") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N:real") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE], ALL_TAC] THEN SUBGOAL_THEN (← q r"max (-- &M) (min (&M) ((f:A->real) x)) = f x") SUBST1_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let ERGODIC_TRUNCATION_L1 ← prove
    r"!p:A prob_space (f:A->real).
    integrable p f
    ==> ((\M. expectation p (\x. abs(f x - max (-- &M) (min (&M) (f x)))))
         ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\M (x:A). abs((f:A->real) x - max (-- &M) (min (&M) (f x)))"), (← q r"\x:A. &0:real"), (← q r"\x:A. abs((f:A->real) x)")] DOMINATED_CONVERGENCE) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_ABS] THEN REWRITE_TAC [ERGODIC_TRUNCATION_ABS_BOUND], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\M:num. (f:A->real) x - max(-- &M) (min (&M) (f x))"), (← q r"&0")] REALLIM_ABS) THEN REWRITE_TAC [REAL_ABS_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [ERGODIC_TRUNCATION_POINTWISE]], DISCH_THEN (MP_TAC o CONJUNCT2) THEN BETA_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x:A. &0) = &0") SUBST1_TAC THENL [REWRITE_TAC [EXPECTATION_CONST, REAL_MUL_RZERO], REWRITE_TAC []]])

  let AVG_GT_IMP_MAXSUM_POS ← prove
    r"!f:A->real tt x q lam.
    inv(&(SUC q)) * sum(0..q) (\j. abs(f(ITER j tt x))) > lam /\ &0 < lam
    ==> ergodic_maxsum (\y. abs(f y) - lam) tt q x > &0"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < &(SUC q)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC q) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&(SUC q) * lam < sum(0..q) (\j. abs((f:A->real)(ITER j tt x)))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"lam < inv(&(SUC q)) * sum(0..q) (\j. abs((f:A->real)(ITER j tt x)))") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"&(SUC q)"), (← q r"lam:real"), (← q r"inv(&(SUC q)) * sum(0..q) (\j. abs((f:A->real)(ITER j tt x)))")] REAL_LT_LMUL) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&(SUC q) * (inv(&(SUC q)) * sum(0..q) (\j. abs((f:A->real)(ITER j tt x)))) =
     sum(0..q) (\j. abs(f(ITER j tt x)))") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_ASSOC] THEN ASM_SIMP_TAC [REAL_MUL_RINV, REAL_MUL_LID], SIMP_TAC []], ALL_TAC] THEN REWRITE_TAC [real_gt] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"sum(0..q) (\j. (\y:A. abs((f:A->real) y) - lam)(ITER j tt x))") THEN CONJ_TAC THENL [REWRITE_TAC [] THEN REWRITE_TAC [SUM_SUB_NUMSEG, SUM_CONST_NUMSEG, SUB_0] THEN UNDISCH_TAC (← q r"&(SUC q) * lam < sum (0..q) (\j. abs ((f:A->real) (ITER j tt x)))") THEN REWRITE_TAC [ADD1] THEN REAL_ARITH_TAC, REWRITE_TAC [ERGODIC_MAXSUM_GE_SUM]])

  let BIRKHOFF_OSCILLATION_CONTAINMENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a < e /\ b < e /\ c <= e /\ d <= e ==> a + b + c + d <= e + e + e + e")
    let r2 ← REAL_FIELD (← q r"~(k = &0) ==> inv(k) = inv(&4 * k) + inv(&4 * k) + inv(&4 * k) + inv(&4 * k)")
    let r3 ← TAUT (← q r"(~p /\ ~q ==> F) ==> p \/ q")
    prove
      r"!p:A prob_space tt (f:A->real) M k.
      measure_preserving p tt /\ integrable p f /\ ~(k = 0)
      ==> {x | x IN prob_carrier p /\
               (!N. ?m n. N <= m /\ N <= n /\
                 abs(inv(&(SUC m)) * sum(0..m) (\j. f(ITER j tt x)) -
                     inv(&(SUC n)) * sum(0..n) (\j. f(ITER j tt x))) > inv(&k))}
          SUBSET
          {x | x IN prob_carrier p /\
               ~(?L. ((\n. inv(&(SUC n)) * sum(0..n)
                 (\j. max (-- &M) (min (&M) (f(ITER j tt x))))) ---> L) sequentially)}
          UNION
          {x | x IN prob_carrier p /\
               (?n. ergodic_maxsum
                 (\x. abs(f x - max (-- &M) (min (&M) (f x))) - inv(&(4 * k)))
                 tt n x > &0)}"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [SUBSET, IN_UNION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"?L. ((\n. inv(&(SUC n)) * sum(0..n)
      (\j. max (-- &(M:num)) (min (&M) ((f:A->real)(ITER j tt x))))) ---> L) sequentially") THENL [DISJ2_TAC THEN FIRST_X_ASSUM (X_CHOOSE_TAC (← q r"L:real")) THEN UNDISCH_TAC (← q r"((\n. inv (&(SUC n)) *
       sum (0..n) (\j. max (-- &(M:num)) (min (&M) ((f:A->real) (ITER j tt x))))) ---> L)
       sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"inv(&(4 * k))"))) THEN ANTS_TAC THENL [REWRITE_TAC [REAL_LT_INV_EQ, REAL_OF_NUM_LT] THEN UNDISCH_TAC (← q r"~(k = 0)") THEN ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN UNDISCH_TAC (← q r"!N. ?m n. N <= m /\ N <= n /\
       abs(inv(&(SUC m)) * sum(0..m) (\j. (f:A->real)(ITER j tt x)) -
           inv(&(SUC n)) * sum(0..n) (\j. f(ITER j tt x))) > inv(&k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N0:num"))) THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"abs(inv(&(SUC m)) * sum(0..m) (\j. max (-- &(M:num)) (min (&M) ((f:A->real)(ITER j tt x)))) - L) < inv(&(4 * k))") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(inv(&(SUC n)) * sum(0..n) (\j. max (-- &(M:num)) (min (&M) ((f:A->real)(ITER j tt x)))) - L) < inv(&(4 * k))") ASSUME_TAC THENL [UNDISCH_TAC (← q r"!n. N0 <= n ==> abs(inv(&(SUC n)) * sum(0..n) (\j. max (-- &(M:num)) (min (&M) ((f:A->real)(ITER j tt x)))) - L) < inv(&(4 * k))") THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC m)) * sum(0..m) (\j. abs((f:A->real)(ITER j tt x) - max (-- &(M:num))(min (&M)(f(ITER j tt x))))) > inv(&(4 * k)) \/
       inv(&(SUC n)) * sum(0..n) (\j. abs((f:A->real)(ITER j tt x) - max (-- &M)(min (&M)(f(ITER j tt x))))) > inv(&(4 * k))") MP_TAC THENL [MATCH_MP_TAC r3 THEN REWRITE_TAC [real_gt, REAL_NOT_LT] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"abs(inv(&(SUC m)) * sum(0..m) (\j. (f:A->real)(ITER j tt x) - max (-- &(M:num))(min (&M)(f(ITER j tt x))))) <= inv(&(4 * k))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC m)) * sum(0..m) (\j. abs((f:A->real)(ITER j tt x) - max (-- &M)(min (&M)(f(ITER j tt x)))))") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_LE_INV_EQ, REAL_POS] THEN REWRITE_TAC [SUM_ABS_NUMSEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(inv(&(SUC n)) * sum(0..n) (\j. (f:A->real)(ITER j tt x) - max (-- &(M:num))(min (&M)(f(ITER j tt x))))) <= inv(&(4 * k))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC n)) * sum(0..n) (\j. abs((f:A->real)(ITER j tt x) - max (-- &M)(min (&M)(f(ITER j tt x)))))") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_LE_INV_EQ, REAL_POS] THEN REWRITE_TAC [SUM_ABS_NUMSEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"!q. inv(&(SUC q)) * sum(0..q) (\j. (f:A->real)(ITER j tt x)) =
        inv(&(SUC q)) * sum(0..q) (\j. max (-- &(M:num))(min (&M)(f(ITER j tt x)))) +
        inv(&(SUC q)) * sum(0..q) (\j. f(ITER j tt x) - max (-- &M)(min (&M)(f(ITER j tt x))))") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_ADD_LDISTRIB), (← GSYM SUM_ADD_NUMSEG)] THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"abs(inv(&(SUC m)) * sum(0..m) (\j. (f:A->real)(ITER j tt x)) -
        inv(&(SUC n)) * sum(0..n) (\j. f(ITER j tt x))) > inv(&k)") THEN REWRITE_TAC [real_gt, REAL_NOT_LT] THEN FIRST_X_ASSUM (fun th => PURE_REWRITE_TAC [th]) THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(inv(&(SUC m)) * sum(0..m) (\j. max (-- &(M:num))(min (&M)((f:A->real)(ITER j tt x)))) - L) +
        abs(L - inv(&(SUC n)) * sum(0..n) (\j. max (-- &M)(min (&M)(f(ITER j tt x))))) +
        abs(inv(&(SUC m)) * sum(0..m) (\j. f(ITER j tt x) - max (-- &M)(min (&M)(f(ITER j tt x))))) +
        abs(inv(&(SUC n)) * sum(0..n) (\j. f(ITER j tt x) - max (-- &M)(min (&M)(f(ITER j tt x)))))") THEN CONJ_TAC THENL [REAL_ARITH_TAC, SUBGOAL_THEN (← q r"~(&k = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&k) = inv(&(4*k)) + inv(&(4*k)) + inv(&(4*k)) + inv(&(4*k))") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_OF_NUM_MUL)] THEN MATCH_MP_TAC r2 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"abs(inv(&(SUC n)) * sum(0..n) (\j. max (-- &M) (min (&M) ((f:A->real)(ITER j tt x)))) - L) < inv(&(4*k))") THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(&(4 * k))") ASSUME_TAC THENL [REWRITE_TAC [REAL_LT_INV_EQ, REAL_OF_NUM_LT] THEN UNDISCH_TAC (← q r"~(k = 0)") THEN ARITH_TAC, ALL_TAC] THEN STRIP_TAC THENL [EXISTS_TAC (← q r"m:num") THEN MATCH_MP_TAC (← REWRITE_RULE [] (← ISPEC (← q r"\x:A. (f:A->real) x - max (-- &(M:num))(min (&M)(f x))") AVG_GT_IMP_MAXSUM_POS)) THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"n:num") THEN MATCH_MP_TAC (← REWRITE_RULE [] (← ISPEC (← q r"\x:A. (f:A->real) x - max (-- &(M:num))(min (&M)(f x))") AVG_GT_IMP_MAXSUM_POS)) THEN ASM_REWRITE_TAC []], DISJ1_TAC THEN ASM_REWRITE_TAC []])

  let NOT_CONVERGENT_OSCILLATION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"(a <=> b) ==> (a ==> b)")
    let r2 ← TAUT (← q r"(~q ==> ~p) ==> (p ==> q)")
    prove
      r"!s:num->real. ~(?L. (s ---> L) sequentially)
      ==> ?k. !N. ?m n. N <= m /\ N <= n /\ abs(s m - s n) > inv(&(SUC k))"
      (GEN_TAC THEN MATCH_MP_TAC r2 THEN REWRITE_TAC [NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IMP] THEN REWRITE_TAC [REAL_NOT_LT, real_gt, DE_MORGAN_THM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(cauchy:((num->real^1)->bool)) (\n. lift(s n))") MP_TAC THENL [REWRITE_TAC [cauchy, GE, DIST_LIFT] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"e:real") REAL_ARCH_INV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") STRIP_ASSUME_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC k))") THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m:num"), (← q r"n:num")])) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(&k)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN UNDISCH_TAC (← q r"~(k = 0)") THEN ARITH_TAC], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?l:real^1. ((\n. lift(s n)) --> l) sequentially") MP_TAC THENL [REWRITE_TAC [CONVERGENT_EQ_CAUCHY] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"l:real^1")) THEN EXISTS_TAC (← q r"drop l") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN UNDISCH_TAC (← q r"((\n. lift((s:num->real) n)) --> l:real^1) sequentially") THEN REWRITE_TAC [LIM_SEQUENTIALLY] THEN MATCH_MP_TAC r1 THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN GEN_REWRITE_TAC (LAND_CONV o (LAND_CONV o (RAND_CONV o RAND_CONV))) [(← GSYM LIFT_DROP)] THEN REWRITE_TAC [DIST_LIFT])

  let BIRKHOFF_ERGODIC_THEOREM ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(c = &0) ==> e = c * (e / c)")
    let r2 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space tt f.
      measure_preserving p tt /\ integrable p f
      ==> almost_surely p
            {x | ?L. ((\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)))
                      ---> L) sequentially}"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"!M:num. ?NM:A->bool. null_event (p:A prob_space) NM /\
      {x:A | x IN prob_carrier p /\
        ~(?L. ((\n. inv(&(SUC n)) * sum(0..n)
          (\k. max (-- &M) (min (&M) ((f:A->real)(ITER k tt x))))) ---> L) sequentially)}
      SUBSET NM") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"&M:real")] BIRKHOFF_ERGODIC_THEOREM_BOUNDED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN REAL_ARITH_TAC], REWRITE_TAC [almost_surely] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:A->bool") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"N:A->bool") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET])) THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!M k. prob (p:A prob_space)
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
          inv(&(SUC k))) tt n x > &0)}
      <= &(SUC k) * expectation p (\x. abs(f x - max (-- &M) (min (&M) (f x))))") ASSUME_TAC THENL [REPEAT GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. abs((f:A->real) x - max (-- &M) (min (&M) (f x)))"), (← q r"inv(&(SUC k))")] WIENER_MAXIMAL_INEQUALITY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_POS], REWRITE_TAC [REAL_LT_INV_EQ, REAL_OF_NUM_LT, LT_0]], REWRITE_TAC [REAL_INV_INV]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"f:A->real")] ERGODIC_TRUNCATION_L1) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SKOLEM_THM])) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"NM:num->A->bool")) THEN REWRITE_TAC [IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"!M:num k:num. integrable (p:A prob_space)
      (\x:A. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) - inv(&(4 * SUC k)))") ASSUME_TAC THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [INTEGRABLE_CONST] THEN MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!M:num k:num.
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
          inv(&(4 * SUC k))) tt n x > &0)} IN prob_events (p:A prob_space)") ASSUME_TAC THENL [REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
       (?n:num. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
         inv(&(4 * SUC k))) tt n x > &0)} =
       UNIONS (IMAGE (\n:num. {x:A | x IN prob_carrier p /\
         ergodic_maxsum (\x. abs(f x - max (-- &M) (min (&M) (f x))) -
           inv(&(4 * SUC k))) tt n x > &0}) (:num))") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN MATCH_MP_TAC ERGODIC_MAXSUM_POS_EVENT THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!M:num k:num. prob (p:A prob_space)
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
          inv(&(4 * SUC k))) tt n x > &0)}
      <= &(4 * SUC k) * expectation p (\x. abs(f x - max (-- &M) (min (&M) (f x))))") ASSUME_TAC THENL [REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"4 * SUC k = SUC(4 * k + 3)") SUBST1_TAC THENL [ARITH_TAC, ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!M:num k:num. (NM:num->A->bool) M UNION
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
          inv(&(4 * SUC k))) tt n x > &0)} IN prob_events (p:A prob_space)") ASSUME_TAC THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [null_event], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. null_event (p:A prob_space)
      (INTERS (IMAGE (\M:num. (NM:num->A->bool) M UNION
        {x:A | x IN prob_carrier p /\
          (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
            inv(&(4 * SUC k))) tt n x > &0)}) (:num)))") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [null_event] THEN SUBGOAL_THEN (← q r"INTERS (IMAGE (\M:num. (NM:num->A->bool) M UNION
       {x:A | x IN prob_carrier p /\
         (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
           inv(&(4 * SUC k))) tt n x > &0)}) (:num)) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN REWRITE_TAC [IMAGE_EQ_EMPTY, UNIV_NOT_EMPTY] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_EPSILON THEN REWRITE_TAC [REAL_ADD_LID] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"((\M. expectation (p:A prob_space) (\x. abs ((f:A->real) x - max (-- &M) (min (&M) (f x))))) ---> &0) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &(4 * SUC k)"))) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M0:num") (MP_TAC o (SPEC (← q r"M0:num")))) THEN REWRITE_TAC [LE_REFL] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space)
       ((NM:num->A->bool) M0 UNION
        {x:A | x IN prob_carrier p /\
          (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M0) (min (&M0) (f x))) -
            inv(&(4 * SUC k))) tt n x > &0)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUBSET, IN_INTERS, FORALL_IN_IMAGE, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) ((NM:num->A->bool) M0) +
       prob p {x:A | x IN prob_carrier p /\
         (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M0) (min (&M0) (f x))) -
           inv(&(4 * SUC k))) tt n x > &0)}") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_SUBADDITIVE THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [null_event], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((NM:num->A->bool) M0) = &0") SUBST1_TAC THENL [ASM_MESON_TAC [null_event], ALL_TAC] THEN REWRITE_TAC [REAL_ADD_LID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(4 * SUC k) * expectation (p:A prob_space) (\x. abs((f:A->real) x - max (-- &M0) (min (&M0) (f x))))") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN SUBGOAL_THEN (← q r"e = &(4 * SUC k) * (e / &(4 * SUC k))") SUBST1_TAC THENL [MATCH_MP_TAC r1 THEN REWRITE_TAC [REAL_OF_NUM_EQ] THEN ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space) (\x. abs((f:A->real) x - max (-- &M0) (min (&M0) (f x))))") ASSUME_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_POS]], ALL_TAC] THEN UNDISCH_TAC (← q r"abs(expectation (p:A prob_space) (\x. abs((f:A->real) x - max (-- &M0) (min (&M0) (f x)))) - &0) < e / &(4 * SUC k)") THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN EXISTS_TAC (← q r"UNIONS {INTERS (IMAGE (\M:num. (NM:num->A->bool) M UNION
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
          inv(&(4 * SUC k))) tt n x > &0)}) (:num)) | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIONS, EXISTS_IN_GSPEC, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN MP_TAC (← SPEC (← q r"\n:num. inv(&(SUC n)) * sum(0..n) (\j. (f:A->real)(ITER j tt x))") NOT_CONVERGENT_OSCILLATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"k:num")) THEN EXISTS_TAC (← q r"k:num") THEN REWRITE_TAC [IN_INTERS, FORALL_IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"M:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"M:num"), (← q r"SUC k")] BIRKHOFF_OSCILLATION_CONTAINMENT) THEN ASM_REWRITE_TAC [NOT_SUC] THEN REWRITE_TAC [SUBSET, IN_UNION, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN STRIP_TAC THENL [REWRITE_TAC [IN_UNION] THEN DISJ1_TAC THEN UNDISCH_TAC (← q r"!M:num. null_event (p:A prob_space) ((NM:num->A->bool) M) /\
       {x:A | x IN prob_carrier p /\
         ~(?L. ((\n. inv(&(SUC n)) * sum(0..n)
           (\k. max (-- &M) (min (&M) ((f:A->real) (ITER k tt x))))) ---> L) sequentially)} SUBSET NM M") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"M:num"))) THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_UNION, IN_ELIM_THM] THEN DISJ2_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []])

  -- @@RETURN BEGIN
  return { BIRKHOFF_ERGODIC_THEOREM_BOUNDED, WIENER_MAXIMAL_INEQUALITY,
           ERGODIC_TRUNCATION_INTEGRABLE, ERGODIC_TRUNCATION_ABS_BOUND,
           ERGODIC_TRUNCATION_POINTWISE, ERGODIC_TRUNCATION_L1, AVG_GT_IMP_MAXSUM_POS,
           BIRKHOFF_OSCILLATION_CONTAINMENT, NOT_CONVERGENT_OSCILLATION,
           BIRKHOFF_ERGODIC_THEOREM }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- ergodic.ml phrases from line 2875 to 3293                              -/
/- ---------------------------------------------------------------------- -/

structure Ergodic05 where
  -- @@FIELDS
  BIRKHOFF_LIMIT_INVARIANT : thm
  ERGODIC_LIMSUP_NULL : thm
  REAL_LIMSUP_NEG : thm
  ERGODIC_LIMINF_NULL : thm
  BIRKHOFF_ERGODIC_BOUNDED : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupErgodic05 [HolBase] (D : ErgodicDeps) (BErgodic01 : Ergodic01) (BErgodic02 : Ergodic02) (BErgodic03 : Ergodic03) :
    ExceptT String IO Ergodic05 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, SET_TAC, TAUT, .. } := D
  let { ARITH, BETA_THM, DE_MORGAN_THM, ELEMENT_LE_SUP, ETA_AX, EXPECTATION_ABS_BOUND,
        EXPECTATION_ADD, EXPECTATION_CARRIER_INDICATOR, EXPECTATION_CMUL,
        EXPECTATION_CONST, EXPECTATION_INDICATOR, EXPECTATION_MONO, EXPECTATION_NEG,
        EXPECTATION_SUB, EXTENSION, FUN_EQ_THM, GE, IMP_IMP, INF_LE_ELEMENT,
        INF_UNIQUE, INTEGRABLE_ABS, INTEGRABLE_CMUL, INTEGRABLE_CONST,
        INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_INDICATOR,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_NEG, INTEGRABLE_SUB, IN_DIFF,
        IN_ELIM_THM, IN_UNION, IN_UNIONS, IN_UNIV, LE_REFL, LT_0, MEMBER_NOT_EMPTY,
        NOT_EXISTS_THM, NOT_SUC, NULL_EVENT_COUNTABLE_UNION, NULL_EVENT_UNION,
        PROB_CARRIER_IN_EVENTS, PROB_CARRIER_NONEMPTY, PROB_COMPL,
        PROB_SPACE_SIGMA_ALGEBRA, RANDOM_VARIABLE_CONST, RANDOM_VARIABLE_NEG,
        RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED, REALLIM_SEQUENTIALLY, .. } := D.core1
  let { REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NEG, REAL_ABS_NUM, REAL_ABS_POS,
        REAL_ARCH_INV, REAL_INV_MUL, REAL_LET_TRANS, REAL_LE_ANTISYM, REAL_LE_INF,
        REAL_LE_INV2, REAL_LE_INV_EQ, REAL_LE_NEG2, REAL_LE_REFL, REAL_LE_TRANS,
        REAL_LT_DIV, REAL_LT_INV_EQ, REAL_LT_MUL, REAL_LT_MUL2, REAL_LT_NEG2,
        REAL_MUL_ASSOC, REAL_MUL_LINV, REAL_MUL_RID, REAL_MUL_RNEG, REAL_MUL_RZERO,
        REAL_NEG_NEG, REAL_NOT_LE, REAL_NOT_LT, REAL_OF_NUM_EQ, REAL_OF_NUM_LE,
        REAL_OF_NUM_LT, REAL_OF_NUM_SUC, REAL_POS, REAL_SUP_LE, RV_LE_EVENT,
        SIGMA_ALGEBRA_COMPL, SIGMA_ALGEBRA_DIFF, SUBSET, SUM_NEG, SUP_UNIQUE,
        almost_surely, indicator_fn, null_event, prob_carrier, real_div, real_gt,
        real_liminf, real_limsup, .. } := D.core2
  let { ERGODIC_AVG_INTEGRABLE, MEASURE_PRESERVING_CARRIER, ergodic, invariant_event, .. } := BErgodic01
  let { AVG_GT_IMP_SUM_POS, ERGODIC_AVG_BOUNDED, ERGODIC_SUM_SHIFT, MEL_INVARIANT_SET,
        REAL_LIMSUP_GT_EXISTS_BOUNDED, .. } := BErgodic02
  let { BOUNDED_LIMSUP_LIMINF_CONVERGE, ERGODIC_LIMSUP_SHIFT,
        REAL_LIMINF_LE_LIMSUP_ABS, .. } := BErgodic03
  -- @@SCOPE END

  let BIRKHOFF_LIMIT_INVARIANT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(a = &0) /\ ~(b = &0) /\ b = a + &1
     ==> inv(a) * (S - fx) - L = (inv(b) * S - L) + inv(a) * (inv(b) * S - fx)")
    prove
      r"!p:A prob_space tt f x L.
      measure_preserving p tt /\ integrable p f /\
      x IN prob_carrier p /\
      ((\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) ---> L)
        sequentially
      ==> ((\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt (tt x)))) ---> L)
            sequentially"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"((\n. inv (&(SUC n)) * sum (0..n) (\k. (f:A->real) (ITER k tt x))) ---> L) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_TAC THEN FIRST_ASSUM (MP_TAC o (SPEC (← q r"e / &2"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN FIRST_ASSUM (MP_TAC o (SPEC (← q r"&1"))) THEN ANTS_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N3:num")) THEN ABBREV_TAC (← q r"C = abs(L) + abs((f:A->real) x) + &1") THEN SUBGOAL_THEN (← q r"&0 < C") ASSUME_TAC THENL [EXPAND_TAC "C" THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"e / (&2 * C)") REAL_ARCH_INV) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_LT_MUL, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N2:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"MAX N1 (MAX N2 N3)") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"N1 <= n /\ N2 <= n /\ N3 <= (n:num)") STRIP_ASSUME_TAC THENL [POP_ASSUM MP_TAC THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum(0..n) (\k. (f:A->real)(ITER k tt (tt x))) =
      sum(0..SUC n) (\k. f(ITER k tt x)) - f x") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"f:A->real"), (← q r"tt:A->A"), (← q r"n:num"), (← q r"x:A")] ERGODIC_SUM_SHIFT) THEN REAL_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"a = inv(&(SUC(SUC n))) * sum(0..SUC n) (\k. (f:A->real)(ITER k tt x))") THEN SUBGOAL_THEN (← q r"abs(a - L) < e / &2") ASSUME_TAC THENL [EXPAND_TAC "a" THEN UNDISCH_TAC (← q r"!n. N1 <= n ==> abs(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - L) < e / &2") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(a - L) < &1") ASSUME_TAC THENL [EXPAND_TAC "a" THEN UNDISCH_TAC (← q r"!n. N3 <= n ==> abs(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - L) < &1") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(a - (f:A->real) x) < C") ASSUME_TAC THENL [UNDISCH_TAC (← q r"abs(a - L) < &1") THEN UNDISCH_TAC (← q r"abs L + abs((f:A->real) x) + &1 = C") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC n)) < e / (&2 * C)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(&N2)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN UNDISCH_TAC (← q r"~(N2 = 0)") THEN UNDISCH_TAC (← q r"N2 <= (n:num)") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC n) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&(SUC(SUC n)) = &0)") ASSUME_TAC THENL [REWRITE_TAC [REAL_OF_NUM_EQ, NOT_SUC], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC n)) * (sum(0..SUC n) (\k. (f:A->real)(ITER k tt x)) - f x) - L =
      (a - L) + inv(&(SUC n)) * (a - f x)") SUBST1_TAC THENL [EXPAND_TAC "a" THEN ABBREV_TAC (← q r"S = sum(0..SUC n) (\k. (f:A->real)(ITER k tt x))") THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(inv(&(SUC n)) * (a - (f:A->real) x)) < e / &2") ASSUME_TAC THENL [REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN SUBGOAL_THEN (← q r"e / &2 = e / (&2 * C) * C") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_INV_MUL, (← GSYM REAL_MUL_ASSOC)] THEN SUBGOAL_THEN (← q r"inv(C) * C = &1") SUBST1_TAC THENL [MATCH_MP_TAC REAL_MUL_LINV THEN UNDISCH_TAC (← q r"&0 < C") THEN REAL_ARITH_TAC, REAL_ARITH_TAC], MATCH_MP_TAC REAL_LT_MUL2 THEN REWRITE_TAC [REAL_LE_INV_EQ, REAL_POS, REAL_ABS_POS] THEN UNDISCH_TAC (← q r"inv(&(SUC n)) < e / (&2 * C)") THEN UNDISCH_TAC (← q r"abs(a - (f:A->real) x) < C") THEN REAL_ARITH_TAC], ALL_TAC] THEN UNDISCH_TAC (← q r"abs(a - L) < e / &2") THEN UNDISCH_TAC (← q r"abs(inv(&(SUC n)) * (a - (f:A->real) x)) < e / &2") THEN REAL_ARITH_TAC)

  let ERGODIC_LIMSUP_NULL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs x <= &0 ==> x = &0")
    let r2 ← REAL_ARITH (← q r"abs(f) <= C ==> abs(f - c) <= C + abs c")
    prove
      r"!p:A prob_space tt f C c.
      ergodic p tt /\ integrable p f /\
      (!x. x IN prob_carrier p ==> abs(f x) <= C) /\
      c > expectation p f
      ==> prob p {x | x IN prob_carrier p /\
        real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) > c} = &0"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (tt:A->A)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ergodic (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [ergodic] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= C") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"p:A prob_space") PROB_CARRIER_NONEMPTY) THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"z:A")) THEN SUBGOAL_THEN (← q r"abs((f:A->real) z) <= C") MP_TAC THENL [ASM_SIMP_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\
      real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) > c}") THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "A" THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
       real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))) > c} =
       prob_carrier p DIFF {x | x IN prob_carrier p /\
         real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) <= c}") (fun th => REWRITE_TAC [th]) THENL [SET_TAC [real_gt, REAL_NOT_LE], ALL_TAC] THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] SIGMA_ALGEBRA_DIFF) THEN CONJ_TAC THENL [REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [PROB_CARRIER_IN_EVENTS], ALL_TAC] THEN MATCH_MP_TAC RV_LE_EVENT THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"p:A prob_space"), (← q r"\n (x:A). inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))"), (← q r"\x:A. C:real")] RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED)) THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE THEN ASM_REWRITE_TAC [], CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"invariant_event (p:A prob_space) (tt:A->A) (A:A->bool)") ASSUME_TAC THENL [EXPAND_TAC "A" THEN REWRITE_TAC [invariant_event] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real")] ERGODIC_LIMSUP_SHIFT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [MEASURE_PRESERVING_CARRIER], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real")] ERGODIC_LIMSUP_SHIFT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) A = &0 \/ prob p A = &1") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ergodic (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [ergodic] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space) (\x. ((f:A->real) x - c) * indicator_fn A x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. (f:A->real) x - c"), (← q r"A:A->bool")] MEL_INVARIANT_SET) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN MP_TAC (← SPECL [(← q r"\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))"), (← q r"c:real"), (← q r"--C:real"), (← q r"C:real")] REAL_LIMSUP_GT_EXISTS_BOUNDED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THEN GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"m:num")) THEN EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [] THEN MATCH_MP_TAC AVG_GT_IMP_SUM_POS THEN FIRST_X_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← BETA_RULE th)])), REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (prob_carrier p DIFF A) = &0") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"A:A->bool")] PROB_COMPL) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) DIFF A IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] SIGMA_ALGEBRA_DIFF) THEN REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA, PROB_CARRIER_IN_EVENTS] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((f:A->real) x - c) * indicator_fn A x) +
      expectation p (\x. (f x - c) * indicator_fn (prob_carrier p DIFF A) x) =
      expectation p f - c") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((f:A->real) x - c) * indicator_fn (A:A->bool) x) +
      expectation p (\x. (f x - c) * indicator_fn (prob_carrier p DIFF A) x) =
      expectation p (\x. (f x - c) * indicator_fn A x + (f x - c) * indicator_fn (prob_carrier p DIFF A) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x - c) * indicator_fn (A:A->bool) x +
       (f x - c) * indicator_fn (prob_carrier p DIFF A) x) =
       (\x. (f x - c) * indicator_fn (prob_carrier p) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, indicator_fn, IN_DIFF] THEN X_GEN_TAC (← q r"y:A") THEN SUBGOAL_THEN (← q r"(A:A->bool) SUBSET prob_carrier p") ASSUME_TAC THENL [EXPAND_TAC "A" THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_CASES_TAC (← q r"(y:A) IN A") THEN ASM_CASES_TAC (← q r"(y:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN TRY (UNDISCH_TAC (← q r"(A:A->bool) SUBSET prob_carrier p") THEN REWRITE_TAC [SUBSET] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:A"))) THEN ASM_REWRITE_TAC []) THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. (f:A->real) x - c")] EXPECTATION_CARRIER_INDICATOR)) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← SPECL [(← q r"p:A prob_space"), (← q r"f:A->real"), (← q r"\x:A. c:real")] EXPECTATION_SUB)) THEN ASM_REWRITE_TAC [INTEGRABLE_CONST] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"c:real")] EXPECTATION_CONST) THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(expectation (p:A prob_space) (\x. ((f:A->real) x - c) *
      indicator_fn (prob_carrier p DIFF A) x)) <= (C + abs c) * prob p (prob_carrier p DIFF A)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x. abs(((f:A->real) x - c) * indicator_fn (prob_carrier p DIFF A) x))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_ABS_BOUND THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x:A. (C + abs c) * indicator_fn (prob_carrier p DIFF A) x)") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_MUL, indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_ABS_NUM, REAL_MUL_RID] THEN MATCH_MP_TAC r2 THEN ASM_SIMP_TAC [], REWRITE_TAC [REAL_ABS_NUM, REAL_MUL_RZERO, REAL_LE_REFL]], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"C + abs c"), (← q r"indicator_fn (prob_carrier (p:A prob_space) DIFF A)")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"prob_carrier (p:A prob_space) DIFF A")] EXPECTATION_INDICATOR) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [REAL_LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((f:A->real) x - c) * indicator_fn (prob_carrier p DIFF A) x) = &0") ASSUME_TAC THENL [MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(C + abs c) * prob (p:A prob_space) (prob_carrier p DIFF A)") THEN ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((f:A->real) x - c) * indicator_fn A x) = expectation p f - c") ASSUME_TAC THENL [UNDISCH_TAC (← q r"expectation (p:A prob_space) (\x. ((f:A->real) x - c) * indicator_fn A x) +
      expectation p (\x. (f x - c) * indicator_fn (prob_carrier p DIFF A) x) =
      expectation p f - c") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"&0 <= expectation (p:A prob_space) (\x. ((f:A->real) x - c) * indicator_fn A x)") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"c > expectation (p:A prob_space) (f:A->real)") THEN REAL_ARITH_TAC)

  let REAL_LIMSUP_NEG ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"!a c. c <= --a ==> a <= --c")
    let r2 ← REAL_ARITH (← q r"c <= --a <=> a <= --c")
    let r3 ← REAL_ARITH (← q r"!a c. --c <= a ==> --a <= c")
    prove
      r"!(f:num->real) C. (!n. abs(f n) <= C)
     ==> real_limsup (\n. --(f n)) = --(real_liminf f)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [real_limsup, real_liminf] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"!m:num. sup {--((f:num->real) k) | k >= m} = --(inf {f k | k >= m})") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SUP_UNIQUE THEN X_GEN_TAC (← q r"c:real") THEN EQ_TAC THENL [DISCH_TAC THEN SUBGOAL_THEN (← q r"--c <= inf {(f:num->real) k | k >= m}") MP_TAC THENL [MATCH_MP_TAC REAL_LE_INF THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"(f:num->real) m") THEN EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [GE, LE_REFL], ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"--((f:num->real) j)"))) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"j:num") THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN MESON_TAC [r3], DISCH_TAC THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"inf {(f:num->real) k | k >= m} <= f j") MP_TAC THENL [MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [EXISTS_TAC (← q r"--C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:num") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"p:num"))) THEN REAL_ARITH_TAC, REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"j:num") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"--inf {(f:num->real) k | k >= m}") THEN ASM_REWRITE_TAC [REAL_LE_NEG2]], ALL_TAC] THEN SUBGOAL_THEN (← q r"{sup {--((f:num->real) k) | k >= n} | n IN (:num)} =
       {--(inf {f k | k >= n}) | n IN (:num)}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIV] THEN GEN_TAC THEN EQ_TAC THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC) THEN EXISTS_TAC (← q r"m:num") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INF_UNIQUE THEN X_GEN_TAC (← q r"c:real") THEN EQ_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN DISCH_TAC THEN ONCE_REWRITE_TAC [r2] THEN MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"inf {(f:num->real) k | k >= 0}") THEN EXISTS_TAC (← q r"0") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:num") SUBST1_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"--(inf {(f:num->real) k | k >= p})"))) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"p:num") THEN REFL_TAC, MESON_TAC [r1]], DISCH_TAC THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"y:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:num") SUBST1_TAC) THEN SUBGOAL_THEN (← q r"inf {(f:num->real) k | k >= p} <=
       sup {inf {f k | k >= n} | n IN (:num)}") MP_TAC THENL [MATCH_MP_TAC ELEMENT_LE_SUP THEN CONJ_TAC THENL [EXISTS_TAC (← q r"C:real") THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q:num") SUBST1_TAC) THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(f:num->real) q") THEN CONJ_TAC THENL [MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [EXISTS_TAC (← q r"--C:real") THEN REWRITE_TAC [IN_ELIM_THM, GE] THEN X_GEN_TAC (← q r"w:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"r:num") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"r:num") (← ASSUME (← q r"!n. abs((f:num->real) n) <= C"))) THEN REAL_ARITH_TAC, REWRITE_TAC [IN_ELIM_THM, GE] THEN EXISTS_TAC (← q r"q:num") THEN REWRITE_TAC [LE_REFL]], MP_TAC (← SPEC (← q r"q:num") (← ASSUME (← q r"!n. abs((f:num->real) n) <= C"))) THEN REAL_ARITH_TAC], REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"p:num") THEN REFL_TAC], ALL_TAC] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"--sup {inf {(f:num->real) k | k >= n} | n IN (:num)}") THEN ASM_REWRITE_TAC [REAL_LE_NEG2]])

  let ERGODIC_LIMINF_NULL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a = b ==> a = &0 ==> b = &0")
    prove
      r"!p:A prob_space tt f C c.
      ergodic p tt /\ integrable p f /\
      (!x. x IN prob_carrier p ==> abs(f x) <= C) /\
      c < expectation p f
      ==> prob p {x | x IN prob_carrier p /\
        real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))) < c} = &0"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {x | x IN prob_carrier p /\
      real_limsup (\n. inv(&(SUC n)) * sum(0..n) (\k. --((f:A->real)(ITER k tt x)))) > --c} = &0") MP_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. --((f:A->real) x)"), (← q r"C:real"), (← q r"--c:real")] ERGODIC_LIMSUP_NULL) THEN REWRITE_TAC [REAL_ABS_NEG] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_NEG THEN ASM_REWRITE_TAC [], REWRITE_TAC [real_gt] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x:A. --((f:A->real) x)) =
        --(expectation p f)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_NEG THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], ASM_REAL_ARITH_TAC]], ALL_TAC] THEN MATCH_MP_TAC r1 THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\n. inv(&(SUC n)) * sum(0..n) (\k. --((f:A->real)(ITER k tt x)))) =
      (\n. --(inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))))") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_MUL_RNEG), (← GSYM SUM_NEG), REAL_NEG_NEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_limsup (\n. --(inv(&(SUC n)) * sum(0..n)
      (\k. (f:A->real)(ITER k tt x)))) =
      --(real_liminf (\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x))))") (fun th => REWRITE_TAC [th]) THENL [MP_TAC (← ISPECL [(← q r"\n:num. inv(&(SUC n)) * sum(0..n)
        (\k. (f:A->real)(ITER k tt x))"), (← q r"C:real")] REAL_LIMSUP_NEG) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"nn:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ANTS_TAC THENL [CONJ_TAC THENL [UNDISCH_TAC (← q r"ergodic (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [ergodic] THEN MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [], SIMP_TAC []], ALL_TAC] THEN REWRITE_TAC [real_gt, REAL_LT_NEG2])

  let BIRKHOFF_ERGODIC_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r3 ← TAUT (← q r"(~a /\ ~b ==> F) ==> a \/ b")
    let r4 ← REAL_ARITH (← q r"&0 < i ==> e - i < e")
    let r5 ← REAL_ARITH (← q r"&0 < i ==> e < e + i")
    prove
      r"!p:A prob_space tt f C.
      ergodic p tt /\ integrable p f /\
      (!x. x IN prob_carrier p ==> abs(f x) <= C)
      ==> almost_surely p
            {x | ((\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)))
                  ---> expectation p f) sequentially}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (tt:A->A)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ergodic (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [ergodic] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= C") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"p:A prob_space") PROB_CARRIER_NONEMPTY) THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"z:A")) THEN SUBGOAL_THEN (← q r"abs((f:A->real) z) <= C") MP_TAC THENL [ASM_SIMP_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN ABBREV_TAC (← q r"E = expectation (p:A prob_space) (f:A->real)") THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space)
      (\x. real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))))") ASSUME_TAC THENL [MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"p:A prob_space"), (← q r"\n (x:A). inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))"), (← q r"\x:A. C:real")] RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED)) THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE THEN ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST], REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"m:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!c. {x:A | x IN prob_carrier p /\
      real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) > c}
      IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [real_gt] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
       c < real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x)))} =
       prob_carrier p DIFF {x | x IN prob_carrier p /\
         real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. f(ITER k tt x))) <= c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN MESON_TAC [REAL_NOT_LE], ALL_TAC] THEN REWRITE_TAC [prob_carrier] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x)))"), (← q r"c:real")] RV_LE_EVENT) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [(← GSYM prob_carrier)], ALL_TAC] THEN SUBGOAL_THEN (← q r"!c. {x:A | x IN prob_carrier p /\
      real_liminf (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) < c}
      IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
       real_liminf (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) < c} =
       {x | x IN prob_carrier p /\
         real_limsup (\m. --(inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x)))) > --c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"real_liminf (\m. inv(&(SUC m)) * sum(0..m)
        (\k. (f:A->real)(ITER k tt x))) =
        --(real_limsup (\m. --(inv(&(SUC m)) * sum(0..m)
          (\k. f(ITER k tt x)))))") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"\m:num. inv(&(SUC m)) * sum(0..m)
         (\k. (f:A->real)(ITER k tt x))"), (← q r"C:real")] REAL_LIMSUP_NEG) THEN ANTS_TAC THENL [GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN MESON_TAC [REAL_NEG_NEG], ALL_TAC] THEN REWRITE_TAC [real_gt] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [real_gt] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
       --c < real_limsup (\m. --(inv(&(SUC m)) * sum(0..m)
         (\k. (f:A->real)(ITER k tt x))))} =
       prob_carrier p DIFF {x | x IN prob_carrier p /\
         real_limsup (\m. --(inv(&(SUC m)) * sum(0..m)
           (\k. (f:A->real)(ITER k tt x)))) <= --c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN MESON_TAC [REAL_NOT_LE], ALL_TAC] THEN REWRITE_TAC [prob_carrier] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. real_limsup (\m. --(inv(&(SUC m)) * sum(0..m)
         (\k. (f:A->real)(ITER k tt x))))"), (← q r"--c:real")] RV_LE_EVENT) THEN ANTS_TAC THENL [MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"p:A prob_space"), (← q r"\n (x:A). --(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)))"), (← q r"\x:A. C:real")] RANDOM_VARIABLE_REAL_LIMSUP_DOMINATED)) THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_NEG THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE THEN ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST], REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_NEG] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"m:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [(← GSYM prob_carrier)], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. null_event (p:A prob_space) {x | x IN prob_carrier p /\
      real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) >
        E + inv(&(SUC n))}") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [null_event] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "E" THEN MATCH_MP_TAC ERGODIC_LIMSUP_NULL THEN EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [real_gt] THEN MATCH_MP_TAC r5 THEN REWRITE_TAC [REAL_LT_INV_EQ, REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. null_event (p:A prob_space) {x | x IN prob_carrier p /\
      real_liminf (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) <
        E - inv(&(SUC n))}") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [null_event] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "E" THEN MATCH_MP_TAC ERGODIC_LIMINF_NULL THEN EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r4 THEN REWRITE_TAC [REAL_LT_INV_EQ, REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"UNIONS {(\n. {x:A | x IN prob_carrier p /\
      real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) >
        E + inv(&(SUC n))}) n | n IN (:num)}
      UNION
      UNIONS {(\n. {x:A | x IN prob_carrier p /\
      real_liminf (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) <
        E - inv(&(SUC n))}) n | n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_UNION THEN CONJ_TAC THEN MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN GEN_TAC THEN REWRITE_TAC [BETA_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNION, IN_UNIONS, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [NOT_EXISTS_THM, DE_MORGAN_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!m. abs(inv(&(SUC m)) * sum(0..m)
      (\k. (f:A->real)(ITER k tt x))) <= C") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"C:real"), (← q r"m:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"s = (\m. inv(&(SUC m)) * sum(0..m)
      (\k. (f:A->real)(ITER k tt x)))") THEN SUBGOAL_THEN (← q r"real_limsup s > E \/ real_liminf (s:num->real) < E") ASSUME_TAC THENL [MATCH_MP_TAC r3 THEN REWRITE_TAC [real_gt, REAL_NOT_LT] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"real_limsup s = real_liminf (s:num->real)") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"real_limsup (s:num->real) <= E") THEN UNDISCH_TAC (← q r"E <= real_liminf (s:num->real)") THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LIMINF_LE_LIMSUP_ABS THEN EXISTS_TAC (← q r"C:real") THEN EXPAND_TAC "s" THEN REWRITE_TAC [] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"real_limsup (s:num->real) = E") ASSUME_TAC THENL [UNDISCH_TAC (← q r"real_limsup (s:num->real) <= E") THEN UNDISCH_TAC (← q r"E <= real_liminf (s:num->real)") THEN UNDISCH_TAC (← q r"real_limsup s = real_liminf (s:num->real)") THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"s:num->real"), (← q r"C:real")] BOUNDED_LIMSUP_LIMINF_CONVERGE) THEN ANTS_TAC THENL [CONJ_TAC THENL [EXPAND_TAC "s" THEN REWRITE_TAC [] THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN UNDISCH_TAC (← q r"real_limsup (s:num->real) = E") THEN DISCH_THEN SUBST1_TAC THEN UNDISCH_TAC (← q r"~((s:num->real) ---> E) sequentially") THEN REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM DISJ_CASES_TAC THENL [DISJ1_TAC THEN UNDISCH_TAC (← q r"real_limsup (s:num->real) > E") THEN REWRITE_TAC [real_gt] THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"real_limsup s - E:real") REAL_ARCH_INV) THEN DISCH_THEN (fun z2 => tactic_of do pure (MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE z2)))))))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"E < real_limsup (s:num->real)") THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
       real_limsup (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) >
         E + inv(&(SUC k))}") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"k:num") THEN REWRITE_TAC [BETA_THM, real_gt], ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM, real_gt] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC k)) <= inv(&k:real)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN UNDISCH_TAC (← q r"~(k = 0)") THEN ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"inv(&k) < real_limsup (s:num->real) - E") THEN EXPAND_TAC "s" THEN REAL_ARITH_TAC, DISJ2_TAC THEN UNDISCH_TAC (← q r"real_liminf (s:num->real) < E") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"E - real_liminf (s:num->real)") REAL_ARCH_INV) THEN DISCH_THEN (fun z1 => tactic_of do pure (MP_TAC (← (do pure (Prod.fst (← (do pure (← EQ_IMP_RULE z1)))))))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"real_liminf (s:num->real) < E") THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
       real_liminf (\m. inv(&(SUC m)) * sum(0..m) (\k. (f:A->real)(ITER k tt x))) <
         E - inv(&(SUC k))}") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"k:num") THEN REWRITE_TAC [BETA_THM], ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC k)) <= inv(&k:real)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN UNDISCH_TAC (← q r"~(k = 0)") THEN ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"inv(&k) < E - real_liminf (s:num->real)") THEN EXPAND_TAC "s" THEN REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { BIRKHOFF_LIMIT_INVARIANT, ERGODIC_LIMSUP_NULL, REAL_LIMSUP_NEG,
           ERGODIC_LIMINF_NULL, BIRKHOFF_ERGODIC_BOUNDED }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- ergodic.ml phrases from line 3522 to 3917                              -/
/- ---------------------------------------------------------------------- -/

structure Ergodic06 where
  -- @@FIELDS
  BIRKHOFF_ERGODIC : thm
  BIRKHOFF_ERGODIC_BOUNDED_L1 : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupErgodic06 [HolBase] (D : ErgodicDeps) (BErgodic01 : Ergodic01) (BErgodic02 : Ergodic02) (BErgodic04 : Ergodic04) (BErgodic05 : Ergodic05) :
    ExceptT String IO Ergodic06 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_FIELD, .. } := D
  let { ADD1, ADD_SYM, CONTRAPOS_THM, COUNTABLE_IMAGE, DOMINATED_CONVERGENCE_AE,
        EXISTS_IN_GSPEC, EXISTS_IN_IMAGE, EXPECTATION_ABS_BOUND, EXPECTATION_CONST,
        EXPECTATION_POS, EXPECTATION_SUB, EXTENSION, FINITE_NUMSEG, FORALL_IN_IMAGE,
        GE, IMAGE_EQ_EMPTY, INTEGRABLE_ABS, INTEGRABLE_CMUL, INTEGRABLE_CONST,
        INTEGRABLE_SUB, INTEGRABLE_SUM, IN_ELIM_THM, IN_INTERS, IN_UNION, IN_UNIONS,
        IN_UNIV, LE_ADD, LE_REFL, LT_0, MONO_EXISTS, NOT_SUC,
        NULL_EVENT_COUNTABLE_UNION, NULL_EVENT_UNION, NUM_COUNTABLE,
        PROB_COUNTABLE_INTERS_IN_EVENTS, PROB_COUNTABLE_UNION_IN_EVENTS, PROB_MONO,
        PROB_POSITIVE, PROB_SUBADDITIVE, PROB_UNION_IN_EVENTS, RANDOM_VARIABLE_CONST,
        REALLIM_SEQUENTIALLY, .. } := D.core1
  let { REALLIM_SUB, REAL_ABS_ABS, REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_NZ, REAL_ABS_POS, REAL_ABS_SUB, REAL_ADD_LID, REAL_ARCH_INV,
        REAL_INV_INV, REAL_INV_MUL, REAL_LET_TRANS, REAL_LE_INV, REAL_LE_INV2,
        REAL_LE_LMUL, REAL_LE_REFL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_DIV,
        REAL_LT_IMP_LE, REAL_LT_INV2, REAL_LT_INV_EQ, REAL_LT_LMUL, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LINV, REAL_MUL_RINV, REAL_MUL_RZERO, REAL_OF_NUM_ADD,
        REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_MUL,
        REAL_OF_NUM_SUC, REAL_SUB_LDISTRIB, SKOLEM_THM, SUBSET, SUBSET_TRANS, SUB_0,
        SUM_ABS_LE, SUM_ABS_NUMSEG, SUM_CONST_NUMSEG, SUM_SUB_NUMSEG, UNIV_NOT_EMPTY,
        almost_surely, null_event, real_ge, real_gt, .. } := D.core2
  let { EXPECTATION_ITER_COMP_PRESERVED, MEASURE_PRESERVING_CARRIER,
        MEASURE_PRESERVING_ITER, REAL_LE_EPSILON, ergodic, .. } := BErgodic01
  let { ERGODIC_MAXSUM_GE_SUM, ERGODIC_MAXSUM_POS_EVENT, .. } := BErgodic02
  let { BIRKHOFF_ERGODIC_THEOREM, ERGODIC_TRUNCATION_INTEGRABLE, ERGODIC_TRUNCATION_L1,
        WIENER_MAXIMAL_INEQUALITY, .. } := BErgodic04
  let { BIRKHOFF_ERGODIC_BOUNDED, .. } := BErgodic05
  -- @@SCOPE END

  let BIRKHOFF_ERGODIC ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"~(2 = 0)")
    let r2 ← REAL_ARITH (← q r"i2 * is + i2 * is = (&2 * i2) * is")
    let r3 ← REAL_FIELD (← q r"~(c = &0) ==> e = c * (e / c)")
    let r4 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space tt f.
      ergodic p tt /\ integrable p f
      ==> almost_surely p
            {x | ((\n. inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)))
                  ---> expectation p f) sequentially}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (tt:A->A)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ergodic (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [ergodic] THEN MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [almost_surely] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real")] BIRKHOFF_ERGODIC_THEOREM) THEN ASM_REWRITE_TAC [almost_surely] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N_f:A->bool") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"!M:num. ?NM:A->bool. null_event (p:A prob_space) NM /\
      {x:A | x IN prob_carrier p /\
        ~(((\n. inv(&(SUC n)) * sum(0..n)
          (\k. max (-- &M) (min (&M) ((f:A->real)(ITER k tt x))))) --->
          expectation p (\y. max (-- &M) (min (&M) (f y)))) sequentially)}
      SUBSET NM") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"&M:real")] BIRKHOFF_ERGODIC_BOUNDED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN REAL_ARITH_TAC], REWRITE_TAC [almost_surely] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:A->bool") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"N:A->bool") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET])) THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SKOLEM_THM])) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"NM:num->A->bool")) THEN SUBGOAL_THEN (← q r"!M:num k:num. prob (p:A prob_space)
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
          inv(&(SUC k))) tt n x > &0)}
      <= &(SUC k) * expectation p (\x. abs(f x - max (-- &M) (min (&M) (f x))))") ASSUME_TAC THENL [REPEAT GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. abs((f:A->real) x - max (-- &M) (min (&M) (f x)))"), (← q r"inv(&(SUC k))")] WIENER_MAXIMAL_INEQUALITY) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_POS], REWRITE_TAC [REAL_LT_INV_EQ, REAL_OF_NUM_LT, LT_0]], REWRITE_TAC [REAL_INV_INV]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!M:num k:num.
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
          inv(&(SUC k))) tt n x > &0)} IN prob_events (p:A prob_space)") ASSUME_TAC THENL [REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
       (?n:num. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
         inv(&(SUC k))) tt n x > &0)} =
       UNIONS (IMAGE (\n:num. {x:A | x IN prob_carrier p /\
         ergodic_maxsum (\x. abs(f x - max (-- &M) (min (&M) (f x))) -
           inv(&(SUC k))) tt n x > &0}) (:num))") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"nn:num") THEN MATCH_MP_TAC ERGODIC_MAXSUM_POS_EVENT THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [INTEGRABLE_CONST] THEN MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!M:num k:num. (NM:num->A->bool) M UNION
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))) -
          inv(&(SUC k))) tt n x > &0)} IN prob_events (p:A prob_space)") ASSUME_TAC THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN FIRST_ASSUM (MP_TAC o (CONJUNCT1 o (SPEC (← q r"M:num")))) THEN REWRITE_TAC [null_event] THEN MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"f:A->real")] ERGODIC_TRUNCATION_L1) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!k:num. ?N0:num. !M. M >= N0 ==>
      abs(expectation (p:A prob_space)
        (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x)))) - &0) <
        inv(&(2 * SUC k))") ASSUME_TAC THENL [GEN_TAC THEN UNDISCH_TAC (← q r"((\M. expectation (p:A prob_space)
       (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))))) ---> &0) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"inv(&(2 * SUC k))"))) THEN REWRITE_TAC [REAL_LT_INV_EQ, REAL_OF_NUM_LT] THEN ANTS_TAC THENL [ARITH_TAC, DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN EXISTS_TAC (← q r"N0:num") THEN REWRITE_TAC [GE] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SKOLEM_THM])) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M0:num->num")) THEN SUBGOAL_THEN (← q r"!k:num. null_event (p:A prob_space)
      (INTERS (IMAGE (\j:num. (NM:num->A->bool) (j + M0 k) UNION
        {x:A | x IN prob_carrier p /\
          (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &(j + M0 k))
            (min (&(j + M0 k)) (f x))) - inv(&(2 * SUC k))) tt n x > &0)})
        (:num)))") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [null_event] THEN SUBGOAL_THEN (← q r"INTERS (IMAGE (\j:num. (NM:num->A->bool) (j + M0 k) UNION
       {x:A | x IN prob_carrier p /\
         (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &(j + M0 k))
           (min (&(j + M0 k)) (f x))) - inv(&(2 * SUC k))) tt n x > &0)})
       (:num)) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN REWRITE_TAC [IMAGE_EQ_EMPTY, UNIV_NOT_EMPTY] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN SUBGOAL_THEN (← q r"2 * SUC k = SUC(2 * k + 1)") SUBST1_TAC THENL [ARITH_TAC, ASM_REWRITE_TAC []], MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r4 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_EPSILON THEN REWRITE_TAC [REAL_ADD_LID] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"((\M. expectation (p:A prob_space)
       (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))))) ---> &0) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &(2 * SUC k)"))) THEN ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M1:num") (MP_TAC o (SPEC (← q r"M1 + M0 (k:num):num")))) THEN REWRITE_TAC [GE, LE_ADD] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space)
       ((NM:num->A->bool) (M1 + M0 (k:num)) UNION
        {x:A | x IN prob_carrier p /\
          (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &(M1 + M0 k))
            (min (&(M1 + M0 k)) (f x))) - inv(&(2 * SUC k))) tt n x > &0)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"2 * SUC k = SUC(2 * k + 1)") SUBST1_TAC THENL [ARITH_TAC, ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_INTERS, FORALL_IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"M1:num"))) THEN REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) ((NM:num->A->bool) (M1 + M0 (k:num))) +
       prob p {x:A | x IN prob_carrier p /\
         (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &(M1 + M0 k))
           (min (&(M1 + M0 k)) (f x))) - inv(&(2 * SUC k))) tt n x > &0)}") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_SUBADDITIVE THEN CONJ_TAC THENL [FIRST_ASSUM (MP_TAC o (CONJUNCT1 o (SPEC (← q r"M1 + M0 (k:num):num")))) THEN REWRITE_TAC [null_event] THEN MESON_TAC [], SUBGOAL_THEN (← q r"2 * SUC k = SUC(2 * k + 1)") SUBST1_TAC THENL [ARITH_TAC, ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((NM:num->A->bool) (M1 + M0 (k:num))) = &0") SUBST1_TAC THENL [FIRST_ASSUM (MP_TAC o (CONJUNCT1 o (SPEC (← q r"M1 + M0 (k:num):num")))) THEN REWRITE_TAC [null_event] THEN MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_ADD_LID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(2 * SUC k) * expectation (p:A prob_space)
       (\x. abs((f:A->real) x - max (-- &(M1 + M0 k)) (min (&(M1 + M0 k)) (f x))))") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"2 * SUC k = SUC(2 * k + 1)") SUBST1_TAC THENL [ARITH_TAC, ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN SUBGOAL_THEN (← q r"e = &(2 * SUC k) * (e / &(2 * SUC k))") SUBST1_TAC THENL [MATCH_MP_TAC r3 THEN REWRITE_TAC [REAL_OF_NUM_EQ] THEN ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space)
       (\x. abs((f:A->real) x - max (-- &(M1 + (M0:num->num) k)) (min (&(M1 + M0 k)) (f x))))") ASSUME_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_POS]], ALL_TAC] THEN UNDISCH_TAC (← q r"abs(expectation (p:A prob_space)
       (\x. abs((f:A->real) x - max (-- &(M1 + M0 k)) (min (&(M1 + M0 k)) (f x)))) - &0) <
       e / &(2 * SUC k)") THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN EXISTS_TAC (← q r"(N_f:A->bool) UNION UNIONS {INTERS (IMAGE (\j:num.
      (NM:num->A->bool) (j + M0 k) UNION
      {x:A | x IN prob_carrier p /\
        (?n. ergodic_maxsum (\x. abs((f:A->real) x - max (-- &(j + M0 k))
          (min (&(j + M0 k)) (f x))) - inv(&(2 * SUC k))) tt n x > &0)})
      (:num)) | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_UNION THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNION, IN_UNIONS, EXISTS_IN_GSPEC, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"?L:real. ((\n. inv(&(SUC n)) * sum(0..n)
      (\k. (f:A->real)(ITER k tt x))) ---> L) sequentially") THENL [ALL_TAC, DISJ1_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [SUBSET])) THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []] THEN FIRST_X_ASSUM (X_CHOOSE_TAC (← q r"L:real")) THEN ASM_CASES_TAC (← q r"L = expectation (p:A prob_space) (f:A->real)") THENL [UNDISCH_TAC (← q r"((\n. inv (&(SUC n)) * sum (0..n)
      (\k. (f:A->real) (ITER k tt x))) ---> L) sequentially") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISJ2_TAC THEN SUBGOAL_THEN (← q r"&0 < abs(L - expectation (p:A prob_space) (f:A->real))") ASSUME_TAC THENL [REWRITE_TAC [REAL_ABS_NZ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"abs(L - expectation (p:A prob_space) (f:A->real))") REAL_ARCH_INV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"K:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"K:num") THEN REWRITE_TAC [IN_INTERS, FORALL_IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"j:num") THEN ABBREV_TAC (← q r"M = (j:num) + (M0:num->num) (K:num)") THEN ASM_CASES_TAC (← q r"((\n. inv(&(SUC n)) * sum(0..n)
      (\k. max (-- &M) (min (&M) ((f:A->real)(ITER k tt x))))) --->
      expectation p (\y. max (-- &M) (min (&M) (f y)))) sequentially") THENL [ALL_TAC, REWRITE_TAC [IN_UNION] THEN DISJ1_TAC THEN FIRST_ASSUM (MP_TAC o (CONJUNCT2 o (SPEC (← q r"M:num")))) THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []] THEN REWRITE_TAC [IN_UNION, IN_ELIM_THM] THEN DISJ2_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"abs(expectation (p:A prob_space)
      (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x)))) - &0) <
      inv(&(2 * SUC K))") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"K:num"), (← q r"M:num")])) THEN EXPAND_TAC "M" THEN REWRITE_TAC [GE, (← ONCE_REWRITE_RULE [ADD_SYM] LE_ADD)], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(expectation (p:A prob_space) (\y. max (-- &M) (min (&M) ((f:A->real) y))) -
      expectation p f) < inv(&(2 * SUC K))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x))))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(expectation (p:A prob_space)
        (\x. (f:A->real) x - max (-- &M) (min (&M) (f x))))") THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"f:A->real"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))")] EXPECTATION_SUB) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [REAL_ABS_SUB, REAL_LE_REFL], MATCH_MP_TAC EXPECTATION_ABS_BOUND THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC []], UNDISCH_TAC (← q r"abs(expectation (p:A prob_space)
        (\x. abs((f:A->real) x - max (-- &M) (min (&M) (f x)))) - &0) <
        inv(&(2 * SUC K))") THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(2 * SUC K)) < abs(L - expectation (p:A prob_space)
      (\y. max (-- &M) (min (&M) ((f:A->real) y))))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"inv(&(2 * SUC K)) + inv(&(2 * SUC K)) <= inv(&(K:num))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"inv(&(2 * SUC K)) + inv(&(2 * SUC K)) = inv(&(SUC K))") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM REAL_OF_NUM_MUL), REAL_INV_MUL] THEN REWRITE_TAC [r2] THEN SIMP_TAC [REAL_MUL_RINV, REAL_OF_NUM_EQ, r1] THEN REWRITE_TAC [REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN UNDISCH_TAC (← q r"~(K = 0)") THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(L - expectation (p:A prob_space) (f:A->real)) <=
       abs(L - expectation p (\y:A. max (-- &M) (min (&M) ((f:A->real) y)))) +
       abs(expectation p (\y. max (-- &M) (min (&M) (f y))) - expectation p f)") ASSUME_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(2 * SUC K)) < inv(&(K:num))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV2 THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN UNDISCH_TAC (← q r"~(K = 0)") THEN ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) -
      inv(&(SUC n)) * sum(0..n) (\k. max (-- &M) (min (&M) (f(ITER k tt x))))) --->
      L - expectation (p:A prob_space) (\y. max (-- &M) (min (&M) (f y)))) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?n0:num. abs(inv(&(SUC n0)) * sum(0..n0) (\k. (f:A->real)(ITER k tt x)) -
      inv(&(SUC n0)) * sum(0..n0) (\k. max (-- &M) (min (&M) (f(ITER k tt x))))) >
      inv(&(2 * SUC K))") ASSUME_TAC THENL [UNDISCH_TAC (← q r"((\n. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) -
      inv(&(SUC n)) * sum(0..n) (\k. max (-- &M) (min (&M) (f(ITER k tt x))))) --->
      L - expectation (p:A prob_space) (\y. max (-- &M) (min (&M) ((f:A->real) y)))) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"abs(L - expectation (p:A prob_space)
       (\y. max (-- &M) (min (&M) ((f:A->real) y)))) - inv(&(2 * SUC K))"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n0:num")) THEN EXISTS_TAC (← q r"n0:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n0:num"))) THEN REWRITE_TAC [LE_REFL] THEN REWRITE_TAC [real_gt] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (X_CHOOSE_TAC (← q r"n0:num")) THEN EXISTS_TAC (← q r"n0:num") THEN REWRITE_TAC [real_gt] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"sum(0..n0) (\k. (\x. abs((f:A->real) x -
      max (-- &M) (min (&M) (f x))) - inv(&(2 * SUC K))) (ITER k tt x))") THEN CONJ_TAC THENL [ALL_TAC, REWRITE_TAC [ERGODIC_MAXSUM_GE_SUM]] THEN REWRITE_TAC [] THEN REWRITE_TAC [SUM_SUB_NUMSEG, SUM_CONST_NUMSEG, SUB_0] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD), ADD1] THEN SUBGOAL_THEN (← q r"(&n0 + &1) * inv(&(2 * SUC K)) <
      sum(0..n0) (\k. abs((f:A->real)(ITER k tt x) -
        max (-- &M) (min (&M) (f(ITER k tt x)))))") MP_TAC THENL [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"abs(sum(0..n0) (\k. (f:A->real)(ITER k tt x) -
       max (-- &M) (min (&M) (f(ITER k tt x)))))") THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"abs
         (inv (&(SUC n0)) * sum (0..n0) (\k. (f:A->real) (ITER k tt x)) -
          inv (&(SUC n0)) *
          sum (0..n0) (\k. max (-- &M) (min (&M) (f (ITER k tt x))))) >
         inv (&(2 * SUC K))") THEN REWRITE_TAC [real_gt, (← GSYM REAL_SUB_LDISTRIB), (← GSYM SUM_SUB_NUMSEG)] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&(SUC n0) * inv(&(2 * SUC K)) < &(SUC n0) *
        (inv(&(SUC n0)) * abs(sum(0..n0) (\k. (f:A->real)(ITER k tt x) -
          max (-- &M) (min (&M) (f(ITER k tt x))))))") MP_TAC THENL [MATCH_MP_TAC REAL_LT_LMUL THEN REWRITE_TAC [REAL_OF_NUM_LT, LT_0] THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_ASSOC] THEN SIMP_TAC [REAL_MUL_RINV, REAL_OF_NUM_EQ, NOT_SUC] THEN REWRITE_TAC [REAL_MUL_LID, (← GSYM REAL_OF_NUM_SUC)]], REWRITE_TAC [real_ge, SUM_ABS_NUMSEG]], SUBGOAL_THEN (← q r"&(2 * SUC K) = &(2 * (K + 1))") (fun th => REWRITE_TAC [th] THEN REAL_ARITH_TAC) THEN REWRITE_TAC [ADD1]])

  let BIRKHOFF_ERGODIC_BOUNDED_L1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= B ==> abs(&0) <= B + abs(e)")
    let r2 ← REAL_ARITH (← q r"~(&n + &1 = &0)")
    let r3 ← REAL_ARITH (← q r"abs a <= B ==> abs(a - b) <= B + abs b")
    prove
      r"!p:A prob_space tt f B.
      ergodic p tt /\ integrable p f /\
      (!x. x IN prob_carrier p ==> abs(f x) <= B)
      ==> ((\n. expectation p (\x. abs(inv(&(SUC n)) *
              sum(0..n) (\k. f(ITER k tt x)) - expectation p f))) ---> &0)
           sequentially"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (tt:A->A)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ergodic (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [ergodic] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. integrable (p:A prob_space) (\x. (f:A->real)(ITER k tt x))") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n (x:A). abs(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - expectation p f)"), (← q r"\x:A. &0"), (← q r"\x:A. B + abs(expectation (p:A prob_space) (f:A->real))")] DOMINATED_CONVERGENCE_AE) THEN REWRITE_TAC [EXPECTATION_CONST, REAL_MUL_RZERO] THEN ANTS_TAC THENL [ALL_TAC, MESON_TAC []] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], REWRITE_TAC [INTEGRABLE_CONST], GEN_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_ABS] THEN MATCH_MP_TAC r3 THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN SUBGOAL_THEN (← q r"!k:num. ITER k (tt:A->A) x IN prob_carrier p") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (ITER k (tt:A->A))") MP_TAC THENL [MATCH_MP_TAC MEASURE_PRESERVING_ITER THEN ASM_REWRITE_TAC [], DISCH_THEN (MP_TAC o (MATCH_MP MEASURE_PRESERVING_CARRIER)) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC n)) * sum(0..n) (\k:num. B)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN REAL_ARITH_TAC, MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC [FINITE_NUMSEG] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN ASM_SIMP_TAC []], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD), ADD1] THEN SUBGOAL_THEN (← q r"inv(&n + &1) * ((&n + &1) * B) = B") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN SIMP_TAC [REAL_MUL_LINV, r2, REAL_MUL_LID]], REWRITE_TAC [RANDOM_VARIABLE_CONST], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs((f:A->real) x)") THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_SIMP_TAC [], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real")] BIRKHOFF_ERGODIC) THEN ASM_REWRITE_TAC [almost_surely] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:A->bool") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"N:A->bool") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
       ~(x IN {x | ((\n. inv (&(SUC n)) * sum (0..n)
         (\k. (f:A->real) (ITER k tt x))) ---> expectation p f)
         sequentially})}") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"~((\n.
       abs(inv (&(SUC n)) * sum (0..n) (\k. (f:A->real) (ITER k tt x)) -
         expectation p f)) ---> &0) sequentially") THEN REWRITE_TAC [CONTRAPOS_THM, REALLIM_SEQUENTIALLY] THEN DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"NN:num") THEN DISCH_TAC THEN X_GEN_TAC (← q r"nn:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"nn:num"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { BIRKHOFF_ERGODIC, BIRKHOFF_ERGODIC_BOUNDED_L1 }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- ergodic.ml phrases from line 4009 to 4676                              -/
/- ---------------------------------------------------------------------- -/

structure Ergodic07 where
  -- @@FIELDS
  BIRKHOFF_ERGODIC_L1 : thm
  IID_SLLN_VIA_BIRKHOFF : thm
  IID_SLLN_L1_VIA_BIRKHOFF : thm
  INTEGRABLE_BOUNDED_POW2 : thm
  MEAN_ERGODIC_BOUNDED : thm
  SUM_SQUARE_CAUCHY_SCHWARZ : thm
  ERGODIC_AVG_VARIANCE_BOUND : thm
  TRUNCATION_L2_CONVERGENCE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupErgodic07 [HolBase] (D : ErgodicDeps) (BErgodic01 : Ergodic01) (BErgodic02 : Ergodic02) (BErgodic04 : Ergodic04) (BErgodic06 : Ergodic06) :
    ExceptT String IO Ergodic07 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC,
        REAL_RAT_REDUCE_CONV, .. } := D
  let { ADD1, ALMOST_SURELY_SUBSET, ARITH, DOMINATED_CONVERGENCE,
        EVENTUALLY_SEQUENTIALLY, EXPECTATION_ABS_BOUND, EXPECTATION_ADD,
        EXPECTATION_CMUL, EXPECTATION_CONST, EXPECTATION_EXT, EXPECTATION_MONO,
        EXPECTATION_POS, EXPECTATION_SUB, FUN_EQ_THM, INTEGRABLE_ABS, INTEGRABLE_ADD,
        INTEGRABLE_CMUL, INTEGRABLE_CONST, INTEGRABLE_DOMINATED,
        INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_SUB, INTEGRABLE_SUM, IN_ELIM_THM,
        IN_NUMSEG, ITER, LE_0, NOT_SUC, RANDOM_VARIABLE_CONST, RANDOM_VARIABLE_POW,
        RANDOM_VARIABLE_SUB, REALLIM_NULL_COMPARISON, REALLIM_NULL_LMUL, REALLIM_POW,
        REALLIM_SEQUENTIALLY, .. } := D.core1
  let { REAL_ABS_ABS, REAL_ABS_INV, REAL_ABS_LE, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ABS_POW, REAL_ADD_LDISTRIB, REAL_LET_TRANS, REAL_LE_INV,
        REAL_LE_LMUL, REAL_LE_MUL2, REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LE_SQUARE, REAL_LE_TRANS, REAL_LT_DIV, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_LINV, REAL_MUL_RZERO, REAL_NEG_NEG, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ,
        REAL_OF_NUM_LT, REAL_OF_NUM_SUC, REAL_POS, REAL_POW2_ABS, REAL_POW_2,
        REAL_POW_LE2, REAL_POW_MUL, REAL_SUB_LDISTRIB, REAL_SUB_RZERO, SUB_0,
        SUM_ABS_NUMSEG, SUM_ADD_NUMSEG, SUM_CLAUSES_NUMSEG, SUM_CONST_NUMSEG, SUM_EQ,
        SUM_LMUL, SUM_NEG, SUM_POS_LE_NUMSEG, SUM_RMUL, SUM_SING_NUMSEG,
        SUM_SUB_NUMSEG, real_sub, .. } := D.core2
  let { ERGODIC_AVG_EXPECTATION, ERGODIC_AVG_INTEGRABLE,
        EXPECTATION_ITER_COMP_PRESERVED, ergodic, .. } := BErgodic01
  let { ERGODIC_AVG_BOUNDED, .. } := BErgodic02
  let { ERGODIC_TRUNCATION_ABS_BOUND, ERGODIC_TRUNCATION_INTEGRABLE,
        ERGODIC_TRUNCATION_L1, ERGODIC_TRUNCATION_POINTWISE, .. } := BErgodic04
  let { BIRKHOFF_ERGODIC, BIRKHOFF_ERGODIC_BOUNDED_L1, .. } := BErgodic06
  -- @@SCOPE END

  let BIRKHOFF_ERGODIC_L1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs x < e ==> x < e")
    let r2 ← REAL_ARITH (← q r"abs x < e ==> x < e")
    let r3 ← REAL_ARITH (← q r"abs x < e ==> x < e")
    let r4 ← ARITH_RULE (← q r"SUC 0 = 1")
    let r5 ← REAL_ARITH (← q r"a < e / &3 /\ b < e / &3 /\ c < e / &3 /\ &0 < e
     ==> a + b + c < e")
    let r6 ← REAL_ARITH (← q r"a = b + c + d ==> abs a <= abs b + abs c + abs d")
    let r7 ← REAL_ARITH (← q r"&0 <= x /\ x < e ==> abs x < e")
    prove
      r"!p:A prob_space tt f.
      ergodic p tt /\ integrable p f
      ==> ((\n. expectation p (\x. abs(inv(&(SUC n)) *
              sum(0..n) (\k. f(ITER k tt x)) - expectation p f))) ---> &0)
           sequentially"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (tt:A->A)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ergodic (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [ergodic] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. integrable (p:A prob_space) (\x. (f:A->real)(ITER k tt x))") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN REWRITE_TAC [REAL_SUB_RZERO] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"f:A->real")] ERGODIC_TRUNCATION_L1) THEN ASM_REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M0:num") (LABEL_TAC "TRUNC")) THEN ABBREV_TAC (← q r"M = SUC M0") THEN SUBGOAL_THEN (← q r"abs(expectation (p:A prob_space)
      (\x:A. abs((f:A->real) x - max (-- &M) (min (&M) (f x))))) < e / &3") (LABEL_TAC "TRUNC_BOUND") THENL [REMOVE_THEN "TRUNC" MATCH_MP_TAC THEN EXPAND_TAC "M" THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
      (\x:A. max (-- &M) (min (&M) ((f:A->real) x)))") (LABEL_TAC "INT_FM") THENL [MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"&M")] BIRKHOFF_ERGODIC_BOUNDED_L1) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY, REAL_SUB_RZERO] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") (LABEL_TAC "BOUNDED_CONV")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN MATCH_MP_TAC r7 THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x:A.
      abs(inv(&(SUC n)) * sum(0..n)
        (\k. (f:A->real)(ITER k tt x) - max (-- &M) (min (&M) (f(ITER k tt x))))) +
      abs(inv(&(SUC n)) * sum(0..n)
        (\k. max (-- &M) (min (&M) ((f:A->real)(ITER k tt x)))) -
        expectation p (\y. max (-- &M) (min (&M) (f y)))) +
      abs(expectation p (\y:A. max (-- &M) (min (&M) ((f:A->real) y))) -
          expectation p f))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], REWRITE_TAC [INTEGRABLE_CONST]]], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC r6 THEN REWRITE_TAC [SUM_SUB_NUMSEG, REAL_SUB_LDISTRIB] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x:A.
        abs(inv(&(SUC n)) * sum(0..n)
          (\k. (f:A->real)(ITER k tt x) - max (-- &M) (min (&M) (f(ITER k tt x))))) +
        abs(inv(&(SUC n)) * sum(0..n)
          (\k. max (-- &M) (min (&M) (f(ITER k tt x)))) -
          expectation p (\y. max (-- &M) (min (&M) (f y)))) +
        abs(expectation p (\y. max (-- &M) (min (&M) (f y))) - expectation p f)) =
      expectation p (\x. abs(inv(&(SUC n)) * sum(0..n)
        (\k. f(ITER k tt x) - max (-- &M) (min (&M) (f(ITER k tt x)))))) +
      expectation p (\x. abs(inv(&(SUC n)) * sum(0..n)
        (\k. max (-- &M) (min (&M) (f(ITER k tt x)))) -
        expectation p (\y. max (-- &M) (min (&M) (f y))))) +
      abs(expectation p (\y. max (-- &M) (min (&M) (f y))) - expectation p f)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. abs(inv(&(SUC n)) * sum(0..n)
         (\k. (f:A->real)(ITER k tt x) - max (-- &M) (min (&M) (f(ITER k tt x)))))"), (← q r"\x:A. abs(inv(&(SUC n)) * sum(0..n)
         (\k. max (-- &M) (min (&M) ((f:A->real)(ITER k tt x)))) -
         expectation p (\y. max (-- &M) (min (&M) (f y)))) +
       abs(expectation (p:A prob_space) (\y. max (-- &M) (min (&M) ((f:A->real) y))) -
           expectation p f)")] EXPECTATION_ADD) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], REWRITE_TAC [INTEGRABLE_CONST]]], ALL_TAC] THEN REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. abs(inv(&(SUC n)) * sum(0..n)
         (\k. max (-- &M) (min (&M) ((f:A->real)(ITER k tt x)))) -
         expectation p (\y. max (-- &M) (min (&M) (f y))))"), (← q r"\x:A. abs(expectation (p:A prob_space)
         (\y. max (-- &M) (min (&M) ((f:A->real) y))) - expectation p f)")] EXPECTATION_ADD) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], REWRITE_TAC [INTEGRABLE_CONST]], ALL_TAC] THEN REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [EXPECTATION_CONST], ALL_TAC] THEN MATCH_MP_TAC r5 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x:A. abs((f:A->real) x - max (-- &M) (min (&M) (f x))))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x:A.
        inv(&(SUC n)) * sum(0..n)
          (\k. abs((f:A->real)(ITER k tt x) -
            max (-- &M) (min (&M) (f(ITER k tt x))))))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC []], CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC []], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN REAL_ARITH_TAC, REWRITE_TAC [SUM_ABS_NUMSEG]]]], SUBGOAL_THEN (← q r"!m. expectation (p:A prob_space) (\x:A. sum(0..m)
           (\k. abs((f:A->real)(ITER k tt x) -
             max (-- &M) (min (&M) (f(ITER k tt x)))))) =
           &(SUC m) * expectation p (\x. abs(f x - max (-- &M) (min (&M) (f x))))") ASSUME_TAC THENL [INDUCT_TAC THENL [REWRITE_TAC [SUM_SING_NUMSEG, ITER, r4, REAL_MUL_LID], REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sum(0..m) (\k. abs((f:A->real)(ITER k tt x) -
             max (-- &M) (min (&M) (f(ITER k tt x)))))"), (← q r"\x:A. abs((f:A->real)(ITER (SUC m) tt x) -
             max (-- &M) (min (&M) (f(ITER (SUC m) tt x))))")] EXPECTATION_ADD) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"SUC m")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. abs((f:A->real) x - max (-- &M) (min (&M) (f x)))"), (← q r"SUC m")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC n))"), (← q r"\x:A. sum(0..n) (\k. abs((f:A->real)(ITER k tt x) -
           max (-- &M) (min (&M) (f(ITER k tt x)))))")] EXPECTATION_CMUL) THEN (ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"k:num")] EXPECTATION_ITER_COMP_PRESERVED) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC]) THEN REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN SIMP_TAC [REAL_MUL_LINV, REAL_OF_NUM_EQ, NOT_SUC, REAL_MUL_LID, REAL_LE_REFL]], MATCH_MP_TAC r3 THEN ASM_REWRITE_TAC []], CONJ_TAC THENL [MATCH_MP_TAC r2 THEN REMOVE_THEN "BOUNDED_CONV" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], CONJ_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
         (\x:A. abs((f:A->real) x - max (-- &M) (min (&M) (f x))))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(expectation (p:A prob_space)
          (\x:A. max (-- &M) (min (&M) ((f:A->real) x)) - f x))") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space)
           (\y:A. max (-- &M) (min (&M) ((f:A->real) y))) - expectation p f =
           expectation p (\x. max (-- &M) (min (&M) (f x)) - f x)") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM EXPECTATION_SUB) THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_LE_REFL]], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
           (\x:A. abs(max (-- &M) (min (&M) ((f:A->real) x)) - f x))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_ABS_BOUND THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC]]]], MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC []], ASM_REWRITE_TAC []]]])

  let IID_SLLN_VIA_BIRKHOFF ← prove
    r"!p:A prob_space tt (X:num->A->real) mu.
    ergodic p tt /\
    integrable p (X 0) /\
    (!n x. x IN prob_carrier p ==> X n x = X 0 (ITER n tt x)) /\
    expectation p (X 0) = mu
    ==> almost_surely p
          {x | ((\n. inv(&(SUC n)) * sum(0..n) (\i. X i x)) ---> mu)
               sequentially}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ((\n. inv(&(SUC n)) * sum(0..n)
    (\k. (X:num->A->real) 0 (ITER k tt x))) ---> mu) sequentially}") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"mu = expectation (p:A prob_space) ((X:num->A->real) 0)") SUBST1_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC BIRKHOFF_ERGODIC THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!n. sum(0..n) (\i. (X:num->A->real) i (x:A)) =
     sum(0..n) (\k. X 0 (ITER k (tt:A->A) x))") (fun th => REWRITE_TAC [th]) THEN GEN_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_NUMSEG] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"k:num"), (← q r"x:A")])) THEN ASM_REWRITE_TAC [] THEN MESON_TAC []])

  let IID_SLLN_L1_VIA_BIRKHOFF ← prove
    r"!p:A prob_space tt (X:num->A->real) mu.
    ergodic p tt /\
    integrable p (X 0) /\
    (!n x. x IN prob_carrier p ==> X n x = X 0 (ITER n tt x)) /\
    expectation p (X 0) = mu
    ==> ((\n. expectation p (\x. abs(inv(&(SUC n)) *
            sum(0..n) (\i. X i x) - mu))) ---> &0)
         sequentially"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!n. expectation (p:A prob_space) (\x. abs(inv(&(SUC n)) *
       sum(0..n) (\i. (X:num->A->real) i x) - mu)) =
     expectation p (\x. abs(inv(&(SUC n)) *
       sum(0..n) (\k. X 0 (ITER k (tt:A->A) x)) - mu))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_NUMSEG] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"k:num"), (← q r"x:A")])) THEN ASM_REWRITE_TAC [] THEN SIMP_TAC [], SUBGOAL_THEN (← q r"mu = expectation (p:A prob_space) ((X:num->A->real) 0)") SUBST1_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC BIRKHOFF_ERGODIC_L1 THEN ASM_REWRITE_TAC []])

  let INTEGRABLE_BOUNDED_POW2 ← prove
    r"!p:A prob_space (g:A->real) C.
    integrable p g /\ (!x. x IN prob_carrier p ==> abs(g x) <= C)
    ==> integrable p (\x. g x pow 2)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. abs((C:real) * C)") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_POW_2, REAL_ABS_MUL] THEN REWRITE_TAC [REAL_ABS_ABS] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"C:real") THEN ASM_SIMP_TAC [REAL_ABS_LE]])

  let MEAN_ERGODIC_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs a * abs a <= c * abs a ==> a * a <= c * abs a")
    let r2 ← REAL_ARITH (← q r"&0 <= a /\ a <= b ==> abs a <= b")
    let r3 ← REAL_ARITH (← q r"abs a <= M /\ abs b <= M ==> abs(a - b) <= &2 * M")
    prove
      r"!p:A prob_space tt f M.
      ergodic p tt /\
      integrable p f /\
      (!x. x IN prob_carrier p ==> abs(f x) <= M)
      ==> ((\n. expectation p (\x. (inv(&(SUC n)) *
              sum(0..n) (\k. f(ITER k tt x)) - expectation p f) pow 2)) ---> &0)
           sequentially"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"mu = expectation (p:A prob_space) (f:A->real)") THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (tt:A->A)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"ergodic (p:A prob_space) (tt:A->A)") THEN REWRITE_TAC [ergodic] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n x. x IN prob_carrier (p:A prob_space)
      ==> abs(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu)
          <= &2 * M") (LABEL_TAC "AVG_BOUND") THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC r3 THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"M:real"), (← q r"n:num"), (← q r"x:A")] ERGODIC_AVG_BOUNDED) THEN ASM_REWRITE_TAC [], EXPAND_TAC "mu" THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x:A. abs((f:A->real) x))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_ABS_BOUND THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x:A. M:real)") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN ASM_REWRITE_TAC [INTEGRABLE_CONST] THEN MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], REWRITE_TAC [EXPECTATION_CONST] THEN REAL_ARITH_TAC]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space)
      (\x:A. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu)") (LABEL_TAC "INT_DIFF") THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [INTEGRABLE_CONST] THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space)
      (\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu) pow 2)") (LABEL_TAC "INT_SQ") THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_BOUNDED_POW2 THEN EXISTS_TAC (← q r"&2 * M") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN ASM_SIMP_TAC []], ALL_TAC] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\n:num. (&2 * M) * expectation (p:A prob_space)
      (\x:A. abs(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu))") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_LE_POW_2]], SUBGOAL_THEN (← q r"(&2 * M) * expectation (p:A prob_space)
        (\x:A. abs(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu)) =
        expectation p (\x. (&2 * M) * abs(inv(&(SUC n)) * sum(0..n)
          (\k. f(ITER k tt x)) - mu))") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM EXPECTATION_CMUL) THEN MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_SIMP_TAC []]]], SUBGOAL_THEN (← q r"(\n:num. (&2 * M) * expectation (p:A prob_space)
         (\x:A. abs(inv(&(SUC n)) * sum(0..n)
           (\k. (f:A->real)(ITER k tt x)) - mu))) =
        (\n. (&2 * M) * (\n. expectation p
         (\x. abs(inv(&(SUC n)) * sum(0..n)
           (\k. f(ITER k tt x)) - mu))) n)") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REALLIM_NULL_LMUL THEN EXPAND_TAC "mu" THEN MATCH_MP_TAC BIRKHOFF_ERGODIC_L1 THEN ASM_REWRITE_TAC []])

  let SUM_SQUARE_CAUCHY_SCHWARZ ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(a - b) * (a - b) = a * a - &2 * b * a + b * b")
    let r2 ← REAL_ARITH (← q r"S pow 2 <= (&n + &1) * Q /\
      &0 <= Q - &2 * a * S + (&n + &1) * a pow 2
      ==> (S + a) pow 2 <= ((&n + &1) + &1) * (Q + a pow 2)")
    let r3 ← ARITH_RULE (← q r"SUC 0 = 1")
    prove
      r"!f:num->real n. (sum(0..n) f) pow 2 <= &(SUC n) * sum(0..n) (\i. f i pow 2)"
      (GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [SUM_SING_NUMSEG] THEN BETA_TAC THEN REWRITE_TAC [r3, REAL_MUL_LID, REAL_LE_REFL], REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN BETA_TAC THEN ABBREV_TAC (← q r"S = sum(0..n) (f:num->real)") THEN ABBREV_TAC (← q r"Q = sum(0..n) (\i. (f:num->real) i pow 2)") THEN ABBREV_TAC (← q r"a = (f:num->real)(SUC n)") THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [ASM_REWRITE_TAC [REAL_OF_NUM_SUC], EXPAND_TAC "Q" THEN EXPAND_TAC "S" THEN EXPAND_TAC "a" THEN SUBGOAL_THEN (← q r"sum(0..n) (\i. (f:num->real) i pow 2) -
        &2 * f(SUC n) * sum(0..n) f + (&n + &1) * f(SUC n) pow 2 =
        sum(0..n) (\i. (f i - f(SUC n)) pow 2)") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN REWRITE_TAC [r1] THEN REWRITE_TAC [SUM_ADD_NUMSEG, SUM_SUB_NUMSEG, SUM_LMUL, SUM_RMUL] THEN REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0] THEN REWRITE_TAC [REAL_OF_NUM_ADD] THEN REAL_ARITH_TAC, MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_LE_POW_2]]]])

  let ERGODIC_AVG_VARIANCE_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= m * m ==> a - m * m <= a")
    let r2 ← REAL_ARITH (← q r"&0 <= a /\ a <= b ==> abs a <= abs b")
    let r3 ← REAL_ARITH (← q r"(a - b) * (a - b) = a * a - &2 * b * a + b * b")
    prove
      r"!p:A prob_space tt f.
      measure_preserving p tt /\ integrable p f /\ integrable p (\x. f x pow 2)
      ==> !n. expectation p
        (\x. (inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) - expectation p f) pow 2)
        <= expectation p (\x. f x pow 2)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"mu = expectation (p:A prob_space) (f:A->real)") THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. ((f:A->real) x - mu) pow 2)") (LABEL_TAC "INT_SQ") THENL [REWRITE_TAC [REAL_POW_2, r3] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [(← GSYM REAL_POW_2)], MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC []], REWRITE_TAC [INTEGRABLE_CONST]], ALL_TAC] THEN X_GEN_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
      (\x:A. inv(&(SUC n)) * sum(0..n)
        (\k. ((f:A->real)(ITER k tt x) - mu) pow 2))") (LABEL_TAC "INT_AVG") THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. ((f:A->real) x - mu) pow 2"), (← q r"n:num")] ERGODIC_AVG_INTEGRABLE) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A.
      (inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu) pow 2 <=
      inv(&(SUC n)) * sum(0..n) (\k. (f(ITER k tt x) - mu) pow 2)") (LABEL_TAC "PW_BOUND") THENL [X_GEN_TAC (← q r"x:A") THEN MP_TAC (← ISPECL [(← q r"\k. (f:A->real)(ITER k (tt:A->A) x) - mu"), (← q r"n:num")] SUM_SQUARE_CAUCHY_SCHWARZ) THEN BETA_TAC THEN ABBREV_TAC (← q r"S = sum(0..n) (\k. (f:A->real)(ITER k (tt:A->A) x) - mu)") THEN ABBREV_TAC (← q r"Q = sum(0..n) (\k. ((f:A->real)(ITER k (tt:A->A) x) - mu) pow 2)") THEN SUBGOAL_THEN (← q r"sum(0..n) (\k. (f:A->real)(ITER k (tt:A->A) x)) = S + &(SUC n) * mu") SUBST1_TAC THENL [EXPAND_TAC "S" THEN ONCE_REWRITE_TAC [real_sub] THEN REWRITE_TAC [SUM_ADD_NUMSEG, SUM_CONST_NUMSEG, SUB_0, (← GSYM ADD1), SUM_NEG, REAL_NEG_NEG] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC n)) * (S + &(SUC n) * mu) - mu = inv(&(SUC n)) * S") SUBST1_TAC THENL [REWRITE_TAC [REAL_ADD_LDISTRIB, REAL_MUL_ASSOC] THEN SIMP_TAC [REAL_MUL_LINV, REAL_OF_NUM_EQ, NOT_SUC, REAL_MUL_LID] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN REWRITE_TAC [REAL_POW_MUL, REAL_POW_2] THEN REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC [REAL_POS], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC n)) * &(SUC n) * Q") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC [REAL_POS], ASM_REWRITE_TAC [(← GSYM REAL_POW_2)]], REWRITE_TAC [REAL_MUL_ASSOC] THEN SIMP_TAC [REAL_MUL_LINV, REAL_OF_NUM_EQ, NOT_SUC, REAL_MUL_LID, REAL_LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
      (\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu) pow 2)") (LABEL_TAC "INT_LHS") THENL [MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. inv(&(SUC n)) * sum(0..n)
       (\k. ((f:A->real)(ITER k tt x) - mu) pow 2)") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"n:num")] ERGODIC_AVG_INTEGRABLE) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_POW_2], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN REWRITE_TAC []]], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x:A. ((f:A->real) x - mu) pow 2)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x:A. inv(&(SUC n)) * sum(0..n)
         (\k. ((f:A->real)(ITER k tt x) - mu) pow 2))") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu) pow 2"), (← q r"\x:A. inv(&(SUC n)) * sum(0..n) (\k. ((f:A->real)(ITER k tt x) - mu) pow 2)")] EXPECTATION_MONO) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [], SIMP_TAC []], SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x:A. inv(&(SUC n)) * sum(0..n)
          (\k. ((f:A->real)(ITER k tt x) - mu) pow 2)) =
        expectation p (\x. (f x - mu) pow 2)") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. ((f:A->real) x - mu) pow 2"), (← q r"n:num")] ERGODIC_AVG_EXPECTATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th])], SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x:A. ((f:A->real) x - mu) pow 2) =
       expectation p (\x. f x pow 2) - mu pow 2") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x - mu) pow 2) =
       (\x. f x pow 2 + ((-- &2 * mu) * f x + mu pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_POW_2] THEN REAL_ARITH_TAC, ASM_SIMP_TAC [EXPECTATION_ADD, INTEGRABLE_ADD, INTEGRABLE_CMUL, INTEGRABLE_CONST, (← GSYM REAL_POW_2)] THEN ASM_SIMP_TAC [EXPECTATION_ADD, INTEGRABLE_CMUL, INTEGRABLE_CONST] THEN ASM_SIMP_TAC [EXPECTATION_CMUL, EXPECTATION_CONST] THEN EXPAND_TAC "mu" THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC], REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC r1 THEN REWRITE_TAC [REAL_LE_SQUARE]]])

  let TRUNCATION_L2_CONVERGENCE ← prove
    r"!p:A prob_space (f:A->real).
     integrable p f /\ integrable p (\x. f x pow 2)
     ==> ((\M. expectation p (\x. (f x - max (-- &M) (min (&M) (f x))) pow 2))
          ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\M (x:A). ((f:A->real) x - max (-- &M) (min (&M) (f x))) pow 2"), (← q r"\x:A. &0:real"), (← q r"\x:A. (f:A->real) x pow 2")] DOMINATED_CONVERGENCE) THEN ANTS_TAC THENL [BETA_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. (f:A->real) x pow 2") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(f:A->real) x pow 2 = abs(f x) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW2_ABS], ALL_TAC] THEN REWRITE_TAC [REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC [REAL_ABS_POS, REAL_ABS_ABS, ERGODIC_TRUNCATION_ABS_BOUND]], ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(f:A->real) x pow 2 = abs(f x) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW2_ABS], ALL_TAC] THEN REWRITE_TAC [REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC [REAL_ABS_POS, REAL_ABS_ABS, ERGODIC_TRUNCATION_ABS_BOUND], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 = &0 pow 2") SUBST1_TAC THENL [CONV_TAC REAL_RAT_REDUCE_CONV, ALL_TAC] THEN MATCH_MP_TAC REALLIM_POW THEN REWRITE_TAC [ERGODIC_TRUNCATION_POINTWISE]], DISCH_THEN (MP_TAC o CONJUNCT2) THEN BETA_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x:A. &0) = &0") (fun th => REWRITE_TAC [th, INTEGRABLE_CONST]) THEN REWRITE_TAC [EXPECTATION_CONST, REAL_MUL_RZERO]])

  -- @@RETURN BEGIN
  return { BIRKHOFF_ERGODIC_L1, IID_SLLN_VIA_BIRKHOFF, IID_SLLN_L1_VIA_BIRKHOFF,
           INTEGRABLE_BOUNDED_POW2, MEAN_ERGODIC_BOUNDED, SUM_SQUARE_CAUCHY_SCHWARZ,
           ERGODIC_AVG_VARIANCE_BOUND, TRUNCATION_L2_CONVERGENCE }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- ergodic.ml phrases from line 4721 to 4814                              -/
/- ---------------------------------------------------------------------- -/

structure Ergodic08 where
  -- @@FIELDS
  ERGODIC_AVG_INTEGRABLE_POW2 : thm
  SQ_SUM_BOUND : thm
  MEAN_ERGODIC_THEOREM : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupErgodic08 [HolBase] (D : ErgodicDeps) (BErgodic01 : Ergodic01) (BErgodic04 : Ergodic04) (BErgodic07 : Ergodic07) :
    ExceptT String IO Ergodic08 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, .. } := D
  let { ADD1, ARITH, EXPECTATION_ADD, EXPECTATION_CMUL, EXPECTATION_MONO,
        EXPECTATION_POS, FUN_EQ_THM, INTEGRABLE_ADD, INTEGRABLE_CMUL, INTEGRABLE_CONST,
        INTEGRABLE_DOMINATED, INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_SUB, LE_REFL,
        NOT_SUC, RANDOM_VARIABLE_POW, REALLIM_SEQUENTIALLY, .. } := D.core1
  let { REAL_ABS_ABS, REAL_ABS_POS, REAL_ABS_POW, REAL_ADD_LDISTRIB, REAL_LET_TRANS,
        REAL_LE_INV, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_POW_2, REAL_LE_REFL,
        REAL_LE_SQUARE, REAL_LE_TRANS, REAL_LT_DIV, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_LINV, REAL_MUL_RID, REAL_OF_NUM_EQ, REAL_OF_NUM_LT, REAL_POS,
        REAL_POW2_ABS, REAL_POW_2, REAL_POW_LE2, REAL_POW_MUL, REAL_SUB_LDISTRIB,
        REAL_SUB_RZERO, SUB_0, SUM_ADD_NUMSEG, SUM_CONST_NUMSEG, SUM_POS_LE_NUMSEG,
        SUM_SUB_NUMSEG, .. } := D.core2
  let { ERGODIC_AVG_INTEGRABLE, ergodic, .. } := BErgodic01
  let { ERGODIC_TRUNCATION_ABS_BOUND, ERGODIC_TRUNCATION_INTEGRABLE, .. } := BErgodic04
  let { ERGODIC_AVG_VARIANCE_BOUND, INTEGRABLE_BOUNDED_POW2, MEAN_ERGODIC_BOUNDED,
        SUM_SQUARE_CAUCHY_SCHWARZ, TRUNCATION_L2_CONVERGENCE, .. } := BErgodic07
  -- @@SCOPE END

  let ERGODIC_AVG_INTEGRABLE_POW2 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"~(n + 1 = 0)")
    let r2 ← REAL_ARITH (← q r"&0 <= b /\ a <= b ==> a <= abs b")
    prove
      r"!p:A prob_space (tt:A->A) (f:A->real) n.
       measure_preserving p tt /\
       integrable p f /\ integrable p (\x. f x pow 2)
       ==> integrable p
         (\x. (inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) -
               expectation p f) pow 2)"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"mu = expectation (p:A prob_space) (f:A->real)") THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
      (\x:A. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"f:A->real"), (← q r"n:num")] ERGODIC_AVG_INTEGRABLE) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
      (\x:A. inv(&(SUC n)) * sum(0..n) (\k. ((f:A->real)(ITER k tt x) - mu) pow 2))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. ((f:A->real) x - mu) pow 2"), (← q r"n:num")] ERGODIC_AVG_INTEGRABLE) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x - mu) pow 2) =
       (\x. f x pow 2 + ((-- &2 * mu) * f x + mu pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_POW_2] THEN REAL_ARITH_TAC, ASM_SIMP_TAC [INTEGRABLE_ADD, INTEGRABLE_CMUL, INTEGRABLE_CONST]], SIMP_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu) pow 2"), (← q r"\x:A. inv(&(SUC n)) * sum(0..n) (\k. ((f:A->real)(ITER k tt x) - mu) pow 2)")] INTEGRABLE_DOMINATED) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x))"), (← q r"(\x:A. mu):A->real")] INTEGRABLE_SUB) THEN ASM_REWRITE_TAC [INTEGRABLE_CONST] THEN BETA_TAC THEN SIMP_TAC [], CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_POW] THEN SUBGOAL_THEN (← q r"abs(inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) -
        mu) pow 2 =
        (inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) - mu) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW2_ABS], ALL_TAC] THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC [REAL_POS], MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_LE_POW_2]], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) -
        mu = inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x) - mu)") SUBST1_TAC THENL [REWRITE_TAC [SUM_SUB_NUMSEG] THEN REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0, ADD1] THEN REWRITE_TAC [REAL_SUB_LDISTRIB] THEN ONCE_REWRITE_TAC [REAL_MUL_ASSOC] THEN SIMP_TAC [REAL_MUL_LINV, REAL_OF_NUM_EQ, r1] THEN REWRITE_TAC [REAL_MUL_LID], ALL_TAC] THEN REWRITE_TAC [REAL_POW_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC n)) pow 2 *
        (&(SUC n) * sum(0..n) (\k. ((f:A->real)(ITER k tt x) - mu) pow 2))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_POW_2], MP_TAC (← ISPECL [(← q r"\k. (f:A->real)(ITER k (tt:A->A) x) - mu"), (← q r"n:num")] SUM_SQUARE_CAUCHY_SCHWARZ) THEN SIMP_TAC []], ONCE_REWRITE_TAC [REAL_MUL_ASSOC] THEN SUBGOAL_THEN (← q r"inv(&(SUC n)) pow 2 * &(SUC n) = inv(&(SUC n))") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)] THEN SIMP_TAC [REAL_MUL_LINV, REAL_OF_NUM_EQ, NOT_SUC, REAL_MUL_RID], REWRITE_TAC [REAL_LE_REFL]]]], SIMP_TAC []])

  let SQ_SUM_BOUND ← prove
    r"!a b. (a + b) pow 2 <= &2 * a pow 2 + &2 * b pow 2"
    (REPEAT GEN_TAC THEN REWRITE_TAC [REAL_POW_2] THEN MP_TAC (← SPEC (← q r"a - b:real") REAL_LE_SQUARE) THEN REAL_ARITH_TAC)

  let MEAN_ERGODIC_THEOREM ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a < e / &4 /\ b < e / &4 ==> &2 * a + &2 * b < e")
    let r2 ← REAL_ARITH (← q r"&0 <= a /\ a < e ==> abs a < e")
    prove
      r"!p:A prob_space (tt:A->A) (f:A->real).
       ergodic p tt /\ integrable p f /\ integrable p (\x. f x pow 2)
       ==> ((\n. expectation p
         (\x. (inv(&(SUC n)) * sum(0..n) (\k. f(ITER k tt x)) -
               expectation p f) pow 2)) ---> &0) sequentially"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"measure_preserving (p:A prob_space) (tt:A->A)") ASSUME_TAC THENL [ASM_MESON_TAC [ergodic], ALL_TAC] THEN ABBREV_TAC (← q r"mu = expectation (p:A prob_space) (f:A->real)") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"f:A->real")] TRUNCATION_L2_CONVERGENCE) THEN ASM_REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &4"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:num")) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"\x:A. max (-- &M) (min (&M) ((f:A->real) x))"), (← q r"&M")] MEAN_ERGODIC_BOUNDED) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY, REAL_SUB_RZERO] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &4"))) THEN ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [REAL_SUB_RZERO] THEN ABBREV_TAC (← q r"g = \x:A. max (-- &M) (min (&M) ((f:A->real) x))") THEN ABBREV_TAC (← q r"h = \x:A. (f:A->real) x - (g:A->real) x") THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (g:A->real)") ASSUME_TAC THENL [EXPAND_TAC "g" THEN MATCH_MP_TAC ERGODIC_TRUNCATION_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. (g:A->real) x pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED_POW2 THEN EXISTS_TAC (← q r"&M") THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN EXPAND_TAC "g" THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (h:A->real)") ASSUME_TAC THENL [EXPAND_TAC "h" THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. (h:A->real) x pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. (f:A->real) x pow 2") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(f:A->real) x pow 2 = abs(f x) pow 2") SUBST1_TAC THENL [REWRITE_TAC [REAL_POW2_ABS], ALL_TAC] THEN REWRITE_TAC [REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC [REAL_ABS_POS, REAL_ABS_ABS] THEN EXPAND_TAC "h" THEN EXPAND_TAC "g" THEN REWRITE_TAC [ERGODIC_TRUNCATION_ABS_BOUND]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (h:A->real)(ITER k tt x)) -
                expectation p h) pow 2) < e / &4") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x:A. (h:A->real) x pow 2)") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tt:A->A"), (← q r"h:A->real")] ERGODIC_AVG_VARIANCE_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [], SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x:A. (h:A->real) x pow 2) =
        expectation p (\x. ((f:A->real) x - max (-- &M) (min (&M) (f x))) pow 2)") SUBST1_TAC THENL [AP_TERM_TAC THEN EXPAND_TAC "h" THEN EXPAND_TAC "g" THEN REWRITE_TAC [], SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space)
         (\x:A. ((f:A->real) x - max (-- &M) (min (&M) (f x))) pow 2)") MP_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"integrable (p:A prob_space) (\x:A. (h:A->real) x pow 2)") THEN SUBGOAL_THEN (← q r"(\x:A. (h:A->real) x pow 2) =
           (\x. ((f:A->real) x - max (-- &M) (min (&M) (f x))) pow 2)") SUBST1_TAC THENL [EXPAND_TAC "h" THEN EXPAND_TAC "g" THEN REWRITE_TAC [], SIMP_TAC []], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_LE_POW_2]], FIRST_X_ASSUM (fun th => tactic_of do pure ((← do if ← (do let z4 ← (do let z5 ← (pure th); pure (concl z5)); let z3 ← (q r"N:num"); pure (free_in z3 z4)) then throw "" else pure (MP_TAC (← SPEC (← q r"M:num") th))))) THEN REWRITE_TAC [LE_REFL] THEN REAL_ARITH_TAC]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (g:A->real)(ITER k tt x)) -
                expectation p g) pow 2) < e / &4") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space)
        (\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (g:A->real)(ITER k tt x)) -
                expectation p g) pow 2)") MP_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE_POW2 THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_LE_POW_2]], SUBGOAL_THEN (← q r"abs(expectation (p:A prob_space)
        (\x:A. (inv(&(SUC n)) *
          sum(0..n) (\k. max (-- &M) (min (&M) ((f:A->real)(ITER k tt x)))) -
          expectation p g) pow 2)) < e / &4") MP_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. (inv(&(SUC n)) *
         sum(0..n) (\k. max (-- &M) (min (&M) ((f:A->real)(ITER k tt x)))) -
         expectation p g) pow 2) =
         (\x. (inv(&(SUC n)) * sum(0..n) (\k. (g:A->real)(ITER k tt x)) -
               expectation p g) pow 2)") SUBST1_TAC THENL [EXPAND_TAC "g" THEN REWRITE_TAC [], REAL_ARITH_TAC]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space)
      (\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu) pow 2)") MP_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [EXPAND_TAC "mu" THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE_POW2 THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_LE_POW_2]], DISCH_TAC] THEN MATCH_MP_TAC r2 THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
      (\x:A. &2 * (inv(&(SUC n)) * sum(0..n) (\k. (h:A->real)(ITER k tt x)) -
              expectation p h) pow 2 +
        &2 * (inv(&(SUC n)) * sum(0..n) (\k. (g:A->real)(ITER k tt x)) -
              expectation p g) pow 2)") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [EXPAND_TAC "mu" THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE_POW2 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE_POW2 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"inv(&(SUC n)) * sum(0..n) (\k. (f:A->real)(ITER k tt x)) - mu =
       (inv(&(SUC n)) * sum(0..n) (\k. (h:A->real)(ITER k tt x)) - expectation p h) +
       (inv(&(SUC n)) * sum(0..n) (\k. (g:A->real)(ITER k tt x)) - expectation p g)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"!k. (f:A->real)(ITER k (tt:A->A) x) =
       (h:A->real)(ITER k tt x) + (g:A->real)(ITER k tt x)") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN EXPAND_TAC "h" THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [SUM_ADD_NUMSEG, REAL_ADD_LDISTRIB] THEN SUBGOAL_THEN (← q r"mu = expectation (p:A prob_space) (h:A->real) +
        expectation p (g:A->real)") SUBST1_TAC THENL [EXPAND_TAC "mu" THEN SUBGOAL_THEN (← q r"(f:A->real) = (\x:A. h x + g x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN EXPAND_TAC "h" THEN REAL_ARITH_TAC, ASM_SIMP_TAC [EXPECTATION_ADD]], REAL_ARITH_TAC], REWRITE_TAC [SQ_SUM_BOUND]], SUBGOAL_THEN (← q r"integrable (p:A prob_space)
       (\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (h:A->real)(ITER k tt x)) -
               expectation p h) pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE_POW2 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
       (\x:A. (inv(&(SUC n)) * sum(0..n) (\k. (g:A->real)(ITER k tt x)) -
               expectation p g) pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC ERGODIC_AVG_INTEGRABLE_POW2 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_ADD, INTEGRABLE_CMUL, EXPECTATION_CMUL] THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { ERGODIC_AVG_INTEGRABLE_POW2, SQ_SUM_BOUND, MEAN_ERGODIC_THEOREM }
  -- @@RETURN END

end HolProbability.Ergodic

/- ========================================================================= -/
/- Martingales: filtrations, stopping times, optional stopping, Doob.      -/
/- ========================================================================= -/
/- File: HolProbability/Martingales.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Probability/martingales.ml` (18bf208), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/prob/ml2lean.py (disclosed; the user agreed to a converter for Probability/,
  2026-12-20) and checked against the .ml (quotations and tokens) and by
  tools/probmartingalesdiff; the rest is by hand.  Its `needs` closure is
  100/inclusion_exclusion.ml, Library/wo.ml, Library/card.ml, Library/binomial.ml, Library/frag.ml, Library/prime.ml, Library/grouptheory.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Library/iter.ml, Multivariate/metric.ml, Multivariate/homology.ml, Library/matroids.ml, Multivariate/vectors.ml, Library/permutations.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Probability/measure.ml, Probability/random_variables.ml, Probability/independence.ml, Probability/expectation.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionProbability.Martingales fills them).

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
import HolProbability.Independence
import HolProbability.Expectation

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

namespace HolProbability.Martingales

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES COUNTABLE_IMAGE DISJOINT EQ_IMP ETA_AX EXPECTATION_ADD
   EXPECTATION_EXT EXPECTATION_SIMPLE_AGREE EXPECTATION_SUB EXTENSION
   FINITE_NUMSEG FINITE_SING FINITE_SUBSET FUN_EQ_THM GT IMP_IMP INTEGRABLE_ABS
   INTEGRABLE_ADD INTEGRABLE_DOMINATED INTEGRABLE_MUL_INDICATOR_FN
   INTEGRABLE_SIMPLE INTEGRABLE_SUB IN_DIFF IN_ELIM_THM IN_INTER IN_NUMSEG
   IN_UNION IN_UNIV LE LE_0 LE_ADD LE_CASES LE_REFL MIN NN_EXPECTATION_EXT
   NOT_IN_EMPTY NOT_LE NUM_COUNTABLE OPEN_HALFLINE_AS_UNION PROB_ADDITIVE
   PROB_CARRIER_IN_EVENTS PROB_DIFF_IN_EVENTS PROB_INTER_IN_EVENTS PROB_SPACE
   PROB_UNION_IN_EVENTS REAL_ADD_LDISTRIB REAL_ADD_RID REAL_LE_ANTISYM
   REAL_LE_REFL REAL_LE_TRANS REAL_LT_IMP_LE REAL_MUL_RID REAL_MUL_RZERO
   REAL_NOT_LE REAL_OF_NUM_ADD REAL_OF_NUM_SUC REAL_SUB_LE REAL_SUB_REFL
   RIGHT_FORALL_IMP_THM RIGHT_IMP_FORALL_THM RV_PREIMAGE_GE
   SIGMA_ALGEBRA_CARRIER SIGMA_ALGEBRA_COMPL SIGMA_ALGEBRA_DIFF
   SIGMA_ALGEBRA_EMPTY SIGMA_ALGEBRA_INTER SIGMA_ALGEBRA_UNION
   SIGMA_ALGEBRA_UNION_COUNTABLE SIMPLE_EXPECTATION_ADD SIMPLE_EXPECTATION_CMUL
   SIMPLE_EXPECTATION_EXT SIMPLE_EXPECTATION_INDICATOR SIMPLE_EXPECTATION_MONO
   SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER SIMPLE_EXPECTATION_SUB
   SIMPLE_EXPECTATION_SUM_NUMSEG SIMPLE_IMAGE SIMPLE_RV_ADD SIMPLE_RV_CONST
   SIMPLE_RV_INDICATOR SIMPLE_RV_MUL SIMPLE_RV_SUB SUBSET SUB_0 SUM_CONST_NUMSEG
   SUM_EQ SUM_EQ_0 SUM_LMUL SUM_UNION expectation indicator_fn num_CASES
   random_variable real_ge real_max sigma_algebra simple_rv : thm)
  deriving Inhabited

/-- What martingales.ml uses from Session besides theorems. -/
structure MartingalesDeps where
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
  ETA_CONV : ioconv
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
/- martingales.ml phrases from line 21 to 628                             -/
/- ---------------------------------------------------------------------- -/

structure Martingales01 where
  -- @@FIELDS
  sub_sigma_algebra : thm
  SUB_SIGMA_ALGEBRA_CARRIER_IN : thm
  SUB_SIGMA_ALGEBRA_IN_EVENTS : thm
  measurable_wrt : thm
  MEASURABLE_WRT_IMP_RV : thm
  MEASURABLE_WRT_EVENTS : thm
  MEASURABLE_WRT_CONST : thm
  simple_rv_wrt : thm
  SIMPLE_RV_WRT_IMP_SIMPLE_RV : thm
  SUB_SIGMA_ALGEBRA_INTER : thm
  SUB_SIGMA_ALGEBRA_UNION : thm
  SUB_SIGMA_ALGEBRA_DIFF : thm
  SUB_SIGMA_ALGEBRA_COMPL : thm
  filtration : thm
  adapted : thm
  simple_adapted : thm
  natural_filtration : thm
  simple_martingale : thm
  simple_submartingale : thm
  simple_supermartingale : thm
  SIMPLE_MARTINGALE_IMP_SUBMARTINGALE : thm
  SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE : thm
  SIMPLE_MARTINGALE_SUB_SUPER : thm
  FILTRATION_MONO : thm
  SIMPLE_MARTINGALE_CONST : thm
  stopping_time : thm
  bounded_stopping_time : thm
  SIMPLE_MARTINGALE_EXPECTATION_CONST : thm
  SIMPLE_SUBMARTINGALE_EXPECTATION_MONO : thm
  SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO : thm
  SIMPLE_SUBMARTINGALE_EXPECTATION_INCREASING : thm
  SIMPLE_SUPERMARTINGALE_EXPECTATION_DECREASING : thm
  SIMPLE_MARTINGALE_COND_EXP : thm
  martingale_transform : thm
  predictable : thm
  stopped_process : thm
  STOPPING_TIME_INDICATOR_PREDICTABLE : thm
  STOPPED_PROCESS_ZERO : thm
  STOPPED_PROCESS_INCREMENT : thm
  SIMPLE_RV_STOPPING_TIME_INDICATOR : thm
  SIMPLE_RV_EXT : thm
  SIMPLE_RV_STOPPED_PROCESS : thm
  SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED : thm
  SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingales01 [HolBase] (D : MartingalesDeps) :
    ExceptT String IO Martingales01 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, SET_TAC, new_definition, .. } := D
  let { ADD_CLAUSES, EQ_IMP, ETA_AX, EXTENSION, FINITE_SING, FINITE_SUBSET, FUN_EQ_THM,
        GT, IN_ELIM_THM, LE_0, MIN, NOT_IN_EMPTY, NOT_LE, REAL_LE_ANTISYM,
        REAL_LE_REFL, REAL_LE_TRANS, REAL_SUB_LE, REAL_SUB_REFL, SIGMA_ALGEBRA_CARRIER,
        SIGMA_ALGEBRA_COMPL, SIGMA_ALGEBRA_DIFF, SIGMA_ALGEBRA_EMPTY,
        SIGMA_ALGEBRA_INTER, SIGMA_ALGEBRA_UNION, SIMPLE_EXPECTATION_ADD,
        SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER,
        SIMPLE_EXPECTATION_SUB, SIMPLE_RV_ADD, SIMPLE_RV_CONST, SIMPLE_RV_INDICATOR,
        SIMPLE_RV_MUL, SIMPLE_RV_SUB, indicator_fn, random_variable, simple_rv, .. } := D.core1
  -- @@SCOPE END

  let sub_sigma_algebra ← new_definition
    r"sub_sigma_algebra (p:A prob_space) (G:(A->bool)->bool) <=>
   sigma_algebra G /\
   G SUBSET prob_events p /\
   UNIONS G = prob_carrier p"

  let SUB_SIGMA_ALGEBRA_CARRIER_IN ← prove
    r"!p:A prob_space G.
     sub_sigma_algebra p G ==> prob_carrier p IN G"
    (MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_CARRIER])

  let SUB_SIGMA_ALGEBRA_IN_EVENTS ← prove
    r"!p:A prob_space G a.
     sub_sigma_algebra p G /\ a IN G ==> a IN prob_events p"
    (REWRITE_TAC [sub_sigma_algebra] THEN SET_TAC [])

  let measurable_wrt ← new_definition
    r"measurable_wrt (p:A prob_space) (G:(A->bool)->bool) (X:A->real) <=>
   !v. {x | x IN prob_carrier p /\ X x <= v} IN G"

  let MEASURABLE_WRT_IMP_RV ← prove
    r"!p:A prob_space G X.
     sub_sigma_algebra p G /\ measurable_wrt p G X
     ==> random_variable p X"
    (REWRITE_TAC [measurable_wrt, random_variable, sub_sigma_algebra] THEN SET_TAC [])

  let MEASURABLE_WRT_EVENTS ← prove
    r"!p:A prob_space X.
     measurable_wrt p (prob_events p) X <=> random_variable p X"
    (REWRITE_TAC [measurable_wrt, random_variable])

  let MEASURABLE_WRT_CONST ← prove
    r"!p:A prob_space G c.
     sub_sigma_algebra p G ==> measurable_wrt p G (\x. c)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN ASM_CASES_TAC (← q r"c <= v") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ c <= v} = prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN ASM_MESON_TAC [], ASM_MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_CARRIER]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ c <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN ASM_REAL_ARITH_TAC, ASM_MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_EMPTY]]])

  let simple_rv_wrt ← new_definition
    r"simple_rv_wrt (p:A prob_space) (G:(A->bool)->bool) (X:A->real) <=>
   measurable_wrt p G X /\
   FINITE {X x | x IN prob_carrier p}"

  let SIMPLE_RV_WRT_IMP_SIMPLE_RV ← prove
    r"!p:A prob_space G X.
     sub_sigma_algebra p G /\ simple_rv_wrt p G X ==> simple_rv p X"
    (REWRITE_TAC [simple_rv_wrt, simple_rv] THEN MESON_TAC [MEASURABLE_WRT_IMP_RV])

  let SUB_SIGMA_ALGEBRA_INTER ← prove
    r"!p:A prob_space G a b.
     sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a INTER b IN G"
    (MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_INTER])

  let SUB_SIGMA_ALGEBRA_UNION ← prove
    r"!p:A prob_space G a b.
     sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a UNION b IN G"
    (MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_UNION])

  let SUB_SIGMA_ALGEBRA_DIFF ← prove
    r"!p:A prob_space G a b.
     sub_sigma_algebra p G /\ a IN G /\ b IN G ==> a DIFF b IN G"
    (MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_DIFF])

  let SUB_SIGMA_ALGEBRA_COMPL ← prove
    r"!p:A prob_space G a.
     sub_sigma_algebra p G /\ a IN G ==> (prob_carrier p DIFF a) IN G"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) = UNIONS G") SUBST1_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN ASM_MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_COMPL])

  let filtration ← new_definition
    r"filtration (p:A prob_space) (FF:num->(A->bool)->bool) <=>
   (!n. sub_sigma_algebra p (FF n)) /\
   (!m n. m <= n ==> FF m SUBSET FF n)"

  let adapted ← new_definition
    r"adapted (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   !n. measurable_wrt p (FF n) (X n)"

  let simple_adapted ← new_definition
    r"simple_adapted (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   adapted p FF X /\
   (!n. FINITE {X n x | x IN prob_carrier p})"

  let natural_filtration ← new_definition
    r"natural_filtration (p:A prob_space) (X:num->A->real) (n:num) =
   sigma_generated (prob_carrier p)
     (UNIONS (IMAGE (\k. {{x | x IN prob_carrier p /\ X k x <= v} | v IN (:real)}) (0..n)))"

  let simple_martingale ← new_definition
    r"simple_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   simple_adapted p FF X /\
   (!n. simple_rv p (X n)) /\
   (!n a. a IN FF n
     ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
         simple_expectation p (\x. X n x * indicator_fn a x))"

  let simple_submartingale ← new_definition
    r"simple_submartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   simple_adapted p FF X /\
   (!n. simple_rv p (X n)) /\
   (!n a. a IN FF n
     ==> simple_expectation p (\x. X n x * indicator_fn a x) <=
         simple_expectation p (\x. X (SUC n) x * indicator_fn a x))"

  let simple_supermartingale ← new_definition
    r"simple_supermartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   simple_adapted p FF X /\
   (!n. simple_rv p (X n)) /\
   (!n a. a IN FF n
     ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) <=
         simple_expectation p (\x. X n x * indicator_fn a x))"

  let SIMPLE_MARTINGALE_IMP_SUBMARTINGALE ← prove
    r"!p:A prob_space FF X.
     simple_martingale p FF X ==> simple_submartingale p FF X"
    (REWRITE_TAC [simple_martingale, simple_submartingale] THEN MESON_TAC [REAL_LE_REFL])

  let SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE ← prove
    r"!p:A prob_space FF X.
     simple_martingale p FF X ==> simple_supermartingale p FF X"
    (REWRITE_TAC [simple_martingale, simple_supermartingale] THEN MESON_TAC [REAL_LE_REFL])

  let SIMPLE_MARTINGALE_SUB_SUPER ← prove
    r"!p:A prob_space FF X.
     simple_martingale p FF X <=>
     simple_submartingale p FF X /\ simple_supermartingale p FF X"
    (REPEAT GEN_TAC THEN EQ_TAC THENL [MESON_TAC [SIMPLE_MARTINGALE_IMP_SUBMARTINGALE, SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE], REWRITE_TAC [simple_submartingale, simple_supermartingale, simple_martingale] THEN MESON_TAC [REAL_LE_ANTISYM]])

  let FILTRATION_MONO ← prove
    r"!p:A prob_space FF m n.
     filtration p FF /\ m <= n ==> FF m SUBSET FF n"
    (SIMP_TAC [filtration])

  let SIMPLE_MARTINGALE_CONST ← prove
    r"!p:A prob_space FF c.
     filtration p FF
     ==> simple_martingale p FF (\n x. c)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_martingale] THEN TRY BETA_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [simple_adapted, adapted] THEN TRY BETA_TAC THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_MESON_TAC [filtration], SUBGOAL_THEN (← q r"{(c:real) | x | x IN prob_carrier (p:A prob_space)} SUBSET {c}") (fun th => MESON_TAC [th, FINITE_SUBSET, FINITE_SING]) THEN SET_TAC []], REWRITE_TAC [SIMPLE_RV_CONST]])

  let stopping_time ← new_definition
    r"stopping_time (p:A prob_space) (FF:num->(A->bool)->bool) (tau:A->num) <=>
   !n. {x | x IN prob_carrier p /\ tau x <= n} IN FF n"

  let bounded_stopping_time ← new_definition
    r"bounded_stopping_time (p:A prob_space) (FF:num->(A->bool)->bool) (tau:A->num) (N:num) <=>
   stopping_time p FF tau /\
   (!x. x IN prob_carrier p ==> tau x <= N)"

  let SIMPLE_MARTINGALE_EXPECTATION_CONST ← prove
    r"!p:A prob_space FF X.
     simple_martingale p FF X
     ==> !n. simple_expectation p (X n) = simple_expectation p (X 0)"
    (REWRITE_TAC [simple_martingale] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"simple_expectation p ((X:num->A->real) (SUC n)) =
     simple_expectation p (X n)") (fun th => ASM_REWRITE_TAC [th]) THEN ONCE_REWRITE_TAC [(← GSYM SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER)] THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) IN FF (n:num)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, SUB_SIGMA_ALGEBRA_CARRIER_IN], ALL_TAC] THEN ASM_SIMP_TAC [])

  let SIMPLE_SUBMARTINGALE_EXPECTATION_MONO ← prove
    r"!p:A prob_space FF X.
     simple_submartingale p FF X
     ==> !n. simple_expectation p (X n) <= simple_expectation p (X (SUC n))"
    (REWRITE_TAC [simple_submartingale] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC [(← GSYM SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER)] THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) IN FF (n:num)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, SUB_SIGMA_ALGEBRA_CARRIER_IN], ALL_TAC] THEN ASM_SIMP_TAC [])

  let SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO ← prove
    r"!p:A prob_space FF X.
     simple_supermartingale p FF X
     ==> !n. simple_expectation p (X (SUC n)) <= simple_expectation p (X n)"
    (REWRITE_TAC [simple_supermartingale] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN ONCE_REWRITE_TAC [(← GSYM SIMPLE_EXPECTATION_MUL_INDICATOR_CARRIER)] THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) IN FF (n:num)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, SUB_SIGMA_ALGEBRA_CARRIER_IN], ALL_TAC] THEN ASM_SIMP_TAC [])

  let SIMPLE_SUBMARTINGALE_EXPECTATION_INCREASING ← prove
    r"!p:A prob_space FF X.
     simple_submartingale p FF X
     ==> !m n. m <= n ==> simple_expectation p (X m) <= simple_expectation p (X n)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?k. n = m + k:num") CHOOSE_TAC THENL [EXISTS_TAC (← q r"n - m:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SPEC_TAC ((← q r"k:num"), (← q r"j:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES] THEN REAL_ARITH_TAC, REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation p ((X:num->A->real) (m + j))") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← SPEC (← q r"m + j:num") (← MATCH_MP SIMPLE_SUBMARTINGALE_EXPECTATION_MONO (← ASSUME (← q r"simple_submartingale (p:A prob_space) FF (X:num->A->real)")))) THEN SIMP_TAC []]])

  let SIMPLE_SUPERMARTINGALE_EXPECTATION_DECREASING ← prove
    r"!p:A prob_space FF X.
     simple_supermartingale p FF X
     ==> !m n. m <= n ==> simple_expectation p (X n) <= simple_expectation p (X m)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?k. n = m + k:num") CHOOSE_TAC THENL [EXISTS_TAC (← q r"n - m:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SPEC_TAC ((← q r"k:num"), (← q r"j:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES] THEN REAL_ARITH_TAC, REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation p ((X:num->A->real) (m + j))") THEN CONJ_TAC THENL [MP_TAC (← SPEC (← q r"m + j:num") (← MATCH_MP SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO (← ASSUME (← q r"simple_supermartingale (p:A prob_space) FF (X:num->A->real)")))) THEN SIMP_TAC [], ASM_REWRITE_TAC []]])

  let SIMPLE_MARTINGALE_COND_EXP ← prove
    r"!p:A prob_space FF X.
     simple_martingale p FF X
     ==> !n a. a IN FF n
         ==> simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
             simple_expectation p (\x. X n x * indicator_fn a x)"
    (REWRITE_TAC [simple_martingale] THEN MESON_TAC [])

  let martingale_transform ← new_definition
    r"martingale_transform (H:num->A->real) (X:num->A->real) (n:num) (x:A) =
   sum(0..n-1) (\i. H i x * (X (i + 1) x - X i x))"

  let predictable ← new_definition
    r"predictable (p:A prob_space) (FF:num->(A->bool)->bool) (H:num->A->real) <=>
   simple_rv_wrt p (FF 0) (H 0) /\
   (!n. simple_rv_wrt p (FF n) (H (SUC n)))"

  let stopped_process ← new_definition
    r"stopped_process (X:num->A->real) (tau:A->num) (n:num) (x:A) =
   X (MIN n (tau x)) x"

  let STOPPING_TIME_INDICATOR_PREDICTABLE ← prove
    r"!p:A prob_space FF tau.
     stopping_time p FF tau /\ filtration p FF
     ==> !n. {x | x IN prob_carrier p /\ tau x > n} IN FF n"
    (REWRITE_TAC [stopping_time, filtration] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) DIFF
     {x | x IN prob_carrier p /\ (tau:A->num) x <= n} IN
     (FF:num->(A->bool)->bool) n") MP_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [], MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC [NOT_LE, GT]])

  let STOPPED_PROCESS_ZERO ← prove
    r"!X:num->A->real tau x. stopped_process X tau 0 x = X 0 x"
    (REWRITE_TAC [stopped_process, MIN, LE_0])

  let STOPPED_PROCESS_INCREMENT ← prove
    r"!X:num->A->real tau n x.
     stopped_process X tau (SUC n) x - stopped_process X tau n x =
     if tau x > n then X (SUC n) x - X n x else &0"
    (REPEAT GEN_TAC THEN REWRITE_TAC [stopped_process] THEN ASM_CASES_TAC (← q r"(tau:A->num) x > n") THENL [ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"MIN (SUC n) ((tau:A->num) x) = SUC n") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"MIN n ((tau:A->num) x) = n") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, ALL_TAC] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"MIN (SUC n) ((tau:A->num) x) = (tau:A->num) x") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"MIN n ((tau:A->num) x) = (tau:A->num) x") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, ALL_TAC] THEN REAL_ARITH_TAC])

  let SIMPLE_RV_STOPPING_TIME_INDICATOR ← prove
    r"!p:A prob_space FF tau.
     stopping_time p FF tau /\ filtration p FF
     ==> !n. simple_rv p
              (indicator_fn {x | x IN prob_carrier p /\ tau x > n})"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN SUBGOAL_THEN (← q r"{x | x IN prob_carrier (p:A prob_space) /\ (tau:A->num) x > n} IN
     prob_events p") (fun th => REWRITE_TAC [th]) THEN SUBGOAL_THEN (← q r"{x | x IN prob_carrier (p:A prob_space) /\ (tau:A->num) x > n} IN
     (FF:num->(A->bool)->bool) n") MP_TAC THENL [ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE], DISCH_TAC THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") MP_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN REWRITE_TAC [sub_sigma_algebra] THEN ASM SET_TAC []])

  let SIMPLE_RV_EXT ← prove
    r"!p:A prob_space f g.
     (!x. x IN prob_carrier p ==> f x = g x) /\ simple_rv p g
     ==> simple_rv p f"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_rv, random_variable] THEN STRIP_TAC THEN CONJ_TAC THENL [X_GEN_TAC (← q r"a:real") THEN SUBGOAL_THEN (← q r"{x | x IN prob_carrier (p:A prob_space) /\ (f:A->real) x <= a} =
     {x | x IN prob_carrier p /\ (g:A->real) x <= a}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN ASM_MESON_TAC [], ASM_REWRITE_TAC []], SUBGOAL_THEN (← q r"{(f:A->real) x | x IN prob_carrier (p:A prob_space)} =
     {(g:A->real) x | x IN prob_carrier p}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN ASM_MESON_TAC [], ASM_REWRITE_TAC []]])

  let SIMPLE_RV_STOPPED_PROCESS ← prove
    r"!p:A prob_space FF X tau.
     (!n. simple_rv p (X n)) /\ stopping_time p FF tau /\ filtration p FF
     ==> !n. simple_rv p (stopped_process X tau n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"stopped_process (X:num->A->real) (tau:A->num) 0 = X 0") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_EXT THEN EXISTS_TAC (← q r"\x:A. stopped_process (X:num->A->real) (tau:A->num) n x +
     ((X (SUC n) x - X n x) *
      indicator_fn {y | y IN prob_carrier (p:A prob_space) /\ tau y > n} x)") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC SIMPLE_RV_ADD THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]]]]])

  let SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED ← prove
    r"!p:A prob_space FF X tau N.
     simple_martingale p FF X /\ bounded_stopping_time p FF tau N
     ==> !n. simple_expectation p (stopped_process X tau n) =
             simple_expectation p (X 0)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n a. a IN (FF:num->(A->bool)->bool) n
     ==> simple_expectation (p:A prob_space)
           (\x. (X:num->A->real) (SUC n) x * indicator_fn a x) =
         simple_expectation p (\x. X n x * indicator_fn a x)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN INDUCT_TAC THENL [AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"{x | x IN prob_carrier (p:A prob_space) /\ (tau:A->num) x > n} IN
      (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x. (X:num->A->real) (SUC n) x *
            indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x) =
      simple_expectation p
       (\x. X n x * indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. (X (SUC n) x - X n x) *
        indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x) = &0") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. ((X:num->A->real) (SUC n) x - X n x) *
           indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x) =
       simple_expectation p
        (\x. X (SUC n) x *
           indicator_fn {y | y IN prob_carrier p /\ tau y > n} x -
           X n x * indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN SPEC_TAC ((← q r"indicator_fn {y | y IN prob_carrier (p:A prob_space) /\
       (tau:A->num) y > n} (x:A)"), (← q r"c:real")) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x. (X:num->A->real) (SUC n) x *
           indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x. (X:num->A->real) n x *
           indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. (X:num->A->real) (SUC n) x *
           indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x -
           X n x * indicator_fn {y | y IN prob_carrier p /\ tau y > n} x) =
       simple_expectation p
        (\x. X (SUC n) x *
           indicator_fn {y | y IN prob_carrier p /\ tau y > n} x) -
       simple_expectation p
        (\x. X n x *
           indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [REAL_SUB_REFL], SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
       simple_expectation p (stopped_process X tau n) +
       simple_expectation p (\x. (X (SUC n) x - X n x) *
         indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
         (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
        simple_expectation p (\x. stopped_process X tau n x +
          (X (SUC n) x - X n x) *
          indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"stopped_process (X:num->A->real) (tau:A->num) n"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) *
         indicator_fn {y | y IN prob_carrier (p:A prob_space) /\
           (tau:A->num) y > n} x")] SIMPLE_EXPECTATION_ADD)) THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC [SIMPLE_RV_STOPPED_PROCESS], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]]], SIMP_TAC []], ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC]]])

  let SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= c ==> a <= a + c")
    prove
      r"!p:A prob_space FF X tau N.
       simple_submartingale p FF X /\ bounded_stopping_time p FF tau N
       ==> !n. simple_expectation p (X 0) <=
               simple_expectation p (stopped_process X tau n)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (stopped_process (X:num->A->real) (tau:A->num) 0) =
       simple_expectation p (X 0)") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
       (stopped_process (X:num->A->real) (tau:A->num) n)") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
          (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
         simple_expectation p (stopped_process X tau n) +
         simple_expectation p (\x. (X (SUC n) x - X n x) *
           indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
          simple_expectation p (\x. stopped_process X tau n x +
            (X (SUC n) x - X n x) *
            indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"stopped_process (X:num->A->real) (tau:A->num) n"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) *
           indicator_fn {y | y IN prob_carrier (p:A prob_space) /\
             (tau:A->num) y > n} x")] SIMPLE_EXPECTATION_ADD)) THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC [SIMPLE_RV_STOPPED_PROCESS], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]]], SIMP_TAC []], MATCH_MP_TAC r1 THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. ((X:num->A->real) (SUC n) x - X n x) *
              indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x) =
          simple_expectation p
           (\x. X (SUC n) x *
              indicator_fn {y | y IN prob_carrier p /\ tau y > n} x -
              X n x * indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN SPEC_TAC ((← q r"indicator_fn {y | y IN prob_carrier (p:A prob_space) /\
          (tau:A->num) y > n} (x:A)"), (← q r"c:real")) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
         (\x. (X:num->A->real) (SUC n) x *
              indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
         (\x. (X:num->A->real) n x *
              indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. (X:num->A->real) (SUC n) x *
              indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x -
              X n x * indicator_fn {y | y IN prob_carrier p /\ tau y > n} x) =
          simple_expectation p
           (\x. X (SUC n) x *
              indicator_fn {y | y IN prob_carrier p /\ tau y > n} x) -
          simple_expectation p
           (\x. X n x *
              indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_SUB_LE] THEN SUBGOAL_THEN (← q r"{x | x IN prob_carrier (p:A prob_space) /\ (tau:A->num) x > n} IN
          (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n' (a:A->bool). a IN (FF:num->(A->bool)->bool) n' ==>
          simple_expectation (p:A prob_space)
            (\x. (X:num->A->real) n' x * indicator_fn a x) <=
          simple_expectation p (\x. X (SUC n') x * indicator_fn a x)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]]])

  -- @@RETURN BEGIN
  return { sub_sigma_algebra, SUB_SIGMA_ALGEBRA_CARRIER_IN, SUB_SIGMA_ALGEBRA_IN_EVENTS,
           measurable_wrt, MEASURABLE_WRT_IMP_RV, MEASURABLE_WRT_EVENTS,
           MEASURABLE_WRT_CONST, simple_rv_wrt, SIMPLE_RV_WRT_IMP_SIMPLE_RV,
           SUB_SIGMA_ALGEBRA_INTER, SUB_SIGMA_ALGEBRA_UNION, SUB_SIGMA_ALGEBRA_DIFF,
           SUB_SIGMA_ALGEBRA_COMPL, filtration, adapted, simple_adapted,
           natural_filtration, simple_martingale, simple_submartingale,
           simple_supermartingale, SIMPLE_MARTINGALE_IMP_SUBMARTINGALE,
           SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE, SIMPLE_MARTINGALE_SUB_SUPER,
           FILTRATION_MONO, SIMPLE_MARTINGALE_CONST, stopping_time,
           bounded_stopping_time, SIMPLE_MARTINGALE_EXPECTATION_CONST,
           SIMPLE_SUBMARTINGALE_EXPECTATION_MONO,
           SIMPLE_SUPERMARTINGALE_EXPECTATION_MONO,
           SIMPLE_SUBMARTINGALE_EXPECTATION_INCREASING,
           SIMPLE_SUPERMARTINGALE_EXPECTATION_DECREASING, SIMPLE_MARTINGALE_COND_EXP,
           martingale_transform, predictable, stopped_process,
           STOPPING_TIME_INDICATOR_PREDICTABLE, STOPPED_PROCESS_ZERO,
           STOPPED_PROCESS_INCREMENT, SIMPLE_RV_STOPPING_TIME_INDICATOR, SIMPLE_RV_EXT,
           SIMPLE_RV_STOPPED_PROCESS, SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED,
           SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingales.ml phrases from line 761 to 1480                           -/
/- ---------------------------------------------------------------------- -/

structure Martingales02 where
  -- @@FIELDS
  SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE : thm
  MEASURABLE_WRT_MONO : thm
  MEASURABLE_WRT_IF : thm
  INDICATOR_FN_INTER : thm
  MEASURABLE_WRT_EQ_ON_CARRIER : thm
  STOPPED_PROCESS_MEASURABLE_WRT : thm
  SIMPLE_ADAPTED_STOPPED_PROCESS : thm
  SIMPLE_SUBMARTINGALE_STOPPED_PROCESS : thm
  SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS : thm
  SIMPLE_MARTINGALE_STOPPED_PROCESS : thm
  SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING : thm
  running_max : thm
  REAL_MAX_GE : thm
  MEASURABLE_WRT_GE : thm
  RUNNING_MAX_EXCEEDS_IN_FILTRATION : thm
  INDICATOR_FN_DISJOINT_UNION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingales02 [HolBase] (D : MartingalesDeps) (BMartingales01 : Martingales01) :
    ExceptT String IO Martingales02 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ETA_CONV, INDUCT_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, SET_TAC, define, .. } := D
  let { ADD_CLAUSES, COUNTABLE_IMAGE, DISJOINT, EQ_IMP, ETA_AX, EXTENSION, FUN_EQ_THM,
        IN_DIFF, IN_ELIM_THM, IN_INTER, IN_UNION, IN_UNIV, LE, LE_REFL, MIN,
        NOT_IN_EMPTY, NUM_COUNTABLE, OPEN_HALFLINE_AS_UNION, REAL_LE_REFL,
        REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_NOT_LE, REAL_SUB_LE, SIGMA_ALGEBRA_COMPL,
        SIGMA_ALGEBRA_UNION, SIGMA_ALGEBRA_UNION_COUNTABLE, SIMPLE_EXPECTATION_ADD,
        SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_SUB, SIMPLE_IMAGE,
        SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL, SIMPLE_RV_SUB, SUBSET, indicator_fn,
        real_ge, real_max, simple_rv, .. } := D.core1
  let { MEASURABLE_WRT_IMP_RV, SIMPLE_MARTINGALE_IMP_SUBMARTINGALE,
        SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE, SIMPLE_MARTINGALE_SUB_SUPER,
        SIMPLE_RV_STOPPED_PROCESS, SIMPLE_RV_STOPPING_TIME_INDICATOR,
        STOPPED_PROCESS_INCREMENT, STOPPED_PROCESS_ZERO,
        STOPPING_TIME_INDICATOR_PREDICTABLE, SUB_SIGMA_ALGEBRA_COMPL,
        SUB_SIGMA_ALGEBRA_INTER, SUB_SIGMA_ALGEBRA_IN_EVENTS, SUB_SIGMA_ALGEBRA_UNION,
        adapted, bounded_stopping_time, filtration, measurable_wrt, simple_adapted,
        simple_submartingale, simple_supermartingale, stopped_process,
        sub_sigma_algebra, .. } := BMartingales01
  -- @@SCOPE END

  let SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a - b <= &0 <=> a <= b")
    let r2 ← REAL_ARITH (← q r"c <= &0 ==> a + c <= a")
    prove
      r"!p:A prob_space FF X tau N.
       simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N
       ==> !n. simple_expectation p (stopped_process X tau n) <=
               simple_expectation p (X 0)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_supermartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_supermartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (stopped_process (X:num->A->real) (tau:A->num) 0) =
       simple_expectation p (X 0)") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
       (stopped_process (X:num->A->real) (tau:A->num) n)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
          (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
         simple_expectation p (stopped_process X tau n) +
         simple_expectation p (\x. (X (SUC n) x - X n x) *
           indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
          simple_expectation p (\x. stopped_process X tau n x +
            (X (SUC n) x - X n x) *
            indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"stopped_process (X:num->A->real) (tau:A->num) n"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) *
           indicator_fn {y | y IN prob_carrier (p:A prob_space) /\
             (tau:A->num) y > n} x")] SIMPLE_EXPECTATION_ADD)) THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC [SIMPLE_RV_STOPPED_PROCESS], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]]], SIMP_TAC []], MATCH_MP_TAC r2 THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. ((X:num->A->real) (SUC n) x - X n x) *
              indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x) =
          simple_expectation p
           (\x. X (SUC n) x *
              indicator_fn {y | y IN prob_carrier p /\ tau y > n} x -
              X n x * indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN SPEC_TAC ((← q r"indicator_fn {y | y IN prob_carrier (p:A prob_space) /\
          (tau:A->num) y > n} (x:A)"), (← q r"c:real")) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
         (\x. (X:num->A->real) (SUC n) x *
              indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
         (\x. (X:num->A->real) n x *
              indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [SIMPLE_RV_STOPPING_TIME_INDICATOR]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. (X:num->A->real) (SUC n) x *
              indicator_fn {y | y IN prob_carrier p /\ (tau:A->num) y > n} x -
              X n x * indicator_fn {y | y IN prob_carrier p /\ tau y > n} x) =
          simple_expectation p
           (\x. X (SUC n) x *
              indicator_fn {y | y IN prob_carrier p /\ tau y > n} x) -
          simple_expectation p
           (\x. X n x *
              indicator_fn {y | y IN prob_carrier p /\ tau y > n} x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [r1] THEN SUBGOAL_THEN (← q r"{x | x IN prob_carrier (p:A prob_space) /\ (tau:A->num) x > n} IN
          (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n' (a:A->bool). a IN (FF:num->(A->bool)->bool) n' ==>
          simple_expectation (p:A prob_space)
            (\x. (X:num->A->real) (SUC n') x * indicator_fn a x) <=
          simple_expectation p (\x. X n' x * indicator_fn a x)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_supermartingale], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ASM_REWRITE_TAC []]])

  let MEASURABLE_WRT_MONO ← prove
    r"!p:A prob_space G1 G2 X.
     measurable_wrt p G1 X /\ G1 SUBSET G2
     ==> measurable_wrt p G2 X"
    (REWRITE_TAC [measurable_wrt] THEN SET_TAC [])

  let MEASURABLE_WRT_IF ← prove
    r"!p:A prob_space G (s:A->bool) f g.
     sub_sigma_algebra p G /\ s IN G /\
     measurable_wrt p G f /\ measurable_wrt p G g
     ==> measurable_wrt p G (\x. if x IN s then f x else g x)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN TRY BETA_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (if x IN s then f x else g x) <= v} =
     (s INTER {x | x IN prob_carrier p /\ (f:A->real) x <= v}) UNION
     ((prob_carrier p DIFF s) INTER
      {x | x IN prob_carrier p /\ (g:A->real) x <= v})") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_INTER, IN_DIFF, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN s") THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_UNION THEN EXISTS_TAC (← q r"p:A prob_space") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_INTER THEN EXISTS_TAC (← q r"p:A prob_space") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [measurable_wrt], MATCH_MP_TAC SUB_SIGMA_ALGEBRA_INTER THEN EXISTS_TAC (← q r"p:A prob_space") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [measurable_wrt]]])

  let INDICATOR_FN_INTER ← prove
    r"!a b (x:A). indicator_fn (a INTER b) x =
                indicator_fn a x * indicator_fn b x"
    (REPEAT GEN_TAC THEN REWRITE_TAC [indicator_fn, IN_INTER] THEN ASM_CASES_TAC (← q r"(x:A) IN a") THEN ASM_CASES_TAC (← q r"(x:A) IN b") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let MEASURABLE_WRT_EQ_ON_CARRIER ← prove
    r"!p:A prob_space G f g.
     measurable_wrt p G g /\
     (!x. x IN prob_carrier p ==> f x = g x)
     ==> measurable_wrt p G f"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x <= v} =
     {x | x IN prob_carrier p /\ (g:A->real) x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN ASM_MESON_TAC [measurable_wrt])

  let STOPPED_PROCESS_MEASURABLE_WRT ← prove
    r"!p:A prob_space FF X tau.
     adapted p FF X /\ stopping_time p FF tau /\ filtration p FF
     ==> !n. measurable_wrt p (FF n) (stopped_process X tau n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"stopped_process (X:num->A->real) (tau:A->num) 0 = X 0") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], ALL_TAC] THEN ASM_MESON_TAC [adapted], MATCH_MP_TAC MEASURABLE_WRT_EQ_ON_CARRIER THEN EXISTS_TAC (← q r"\x:A. if x IN {y | y IN prob_carrier p /\ (tau:A->num) y > n}
     then (X:num->A->real) (SUC n) x
     else stopped_process X tau n x") THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IF THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) (FF (SUC n):(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ (tau:A->num) y > n} IN
        (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE], ALL_TAC] THEN UNDISCH_TAC (← q r"{y:A | y IN prob_carrier p /\ (tau:A->num) y > n} IN
        (FF:num->(A->bool)->bool) n") THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") MP_TAC THENL [SUBGOAL_THEN (← q r"n <= SUC n") MP_TAC THENL [ARITH_TAC, ASM_MESON_TAC [filtration]], ALL_TAC] THEN REWRITE_TAC [SUBSET] THEN MESON_TAC [], CONV_TAC (RAND_CONV ETA_CONV) THEN UNDISCH_TAC (← q r"adapted (p:A prob_space) (FF:num->(A->bool)->bool)
        (X:num->A->real)") THEN REWRITE_TAC [adapted] THEN DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"SUC n"))), CONV_TAC (RAND_CONV ETA_CONV) THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") THEN REWRITE_TAC [filtration] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n:num"), (← q r"SUC n")])) THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [stopped_process, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"(tau:A->num) x > n") THEN ASM_REWRITE_TAC [] THENL [SUBGOAL_THEN (← q r"MIN (SUC n) ((tau:A->num) x) = SUC n") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, REFL_TAC], SUBGOAL_THEN (← q r"MIN (SUC n) ((tau:A->num) x) = MIN n (tau x)") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, REFL_TAC]]]])

  let SIMPLE_ADAPTED_STOPPED_PROCESS ← prove
    r"!p:A prob_space FF X tau.
     simple_adapted p FF X /\ stopping_time p FF tau /\ filtration p FF
     ==> simple_adapted p FF (stopped_process X tau)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [simple_rv] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ASM_MESON_TAC [simple_adapted, adapted]], ASM_MESON_TAC [simple_adapted]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space)
    (stopped_process (X:num->A->real) (tau:A->num) n)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_STOPPED_PROCESS THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [simple_adapted] THEN CONJ_TAC THENL [REWRITE_TAC [adapted] THEN MATCH_MP_TAC STOPPED_PROCESS_MEASURABLE_WRT THEN CONJ_TAC THENL [ASM_MESON_TAC [simple_adapted, adapted], ALL_TAC] THEN ASM_REWRITE_TAC [], GEN_TAC THEN UNDISCH_TAC (← q r"!n. simple_rv (p:A prob_space)
     (stopped_process (X:num->A->real) (tau:A->num) n)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [simple_rv] THEN MESON_TAC []])

  let SIMPLE_SUBMARTINGALE_STOPPED_PROCESS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= c ==> a <= a + c")
    prove
      r"!p:A prob_space FF X tau N.
       simple_submartingale p FF X /\ bounded_stopping_time p FF tau N
       ==> simple_submartingale p FF (stopped_process X tau)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_adapted (p:A prob_space) FF
      (stopped_process (X:num->A->real) (tau:A->num))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_ADAPTED_STOPPED_PROCESS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space)
      (stopped_process (X:num->A->real) (tau:A->num) n)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_STOPPED_PROCESS THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [simple_submartingale] THEN ASM_REWRITE_TAC [] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ (tau:A->num) y > n} IN
       (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space)
      ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN ABBREV_TAC (← q r"B = (a:A->bool) INTER
      {y | y IN prob_carrier (p:A prob_space) /\ (tau:A->num) y > n}") THEN SUBGOAL_THEN (← q r"(B:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [EXPAND_TAC "B" THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_INTER THEN EXISTS_TAC (← q r"p:A prob_space") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. stopped_process (X:num->A->real) (tau:A->num) (SUC n) x *
             indicator_fn (a:A->bool) x) =
       simple_expectation p
        (\x. stopped_process X tau n x * indicator_fn a x) +
       simple_expectation p
        (\x. (X (SUC n) x - X n x) * indicator_fn B x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
         (\x. stopped_process (X:num->A->real) (tau:A->num) (SUC n) x *
              indicator_fn (a:A->bool) x) =
        simple_expectation p
         (\x. stopped_process X tau n x * indicator_fn a x +
              (X (SUC n) x - X n x) * indicator_fn (B:A->bool) x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN EXPAND_TAC "B" THEN REWRITE_TAC [indicator_fn, IN_INTER, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. stopped_process (X:num->A->real) (tau:A->num) n x *
              indicator_fn (a:A->bool) x"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) *
              indicator_fn (B:A->bool) x")] SIMPLE_EXPECTATION_ADD)) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []]], SIMP_TAC []], ALL_TAC] THEN MATCH_MP_TAC r1 THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. ((X:num->A->real) (SUC n) x - X n x) *
             indicator_fn (B:A->bool) x) =
       simple_expectation p (\x. X (SUC n) x * indicator_fn B x -
                                  X n x * indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN SPEC_TAC ((← q r"indicator_fn (B:A->bool) (x:A)"), (← q r"c:real")) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x. (X:num->A->real) n x * indicator_fn (B:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x -
             X n x * indicator_fn B x) =
       simple_expectation p (\x. X (SUC n) x * indicator_fn B x) -
       simple_expectation p (\x. X n x * indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_SUB_LE] THEN SUBGOAL_THEN (← q r"!n' (s:A->bool). s IN (FF:num->(A->bool)->bool) n' ==>
       simple_expectation (p:A prob_space)
         (\x. (X:num->A->real) n' x * indicator_fn s x) <=
       simple_expectation p (\x. X (SUC n') x * indicator_fn s x)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

  let SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a - b <= &0 <=> a <= b")
    let r2 ← REAL_ARITH (← q r"c <= &0 ==> a + c <= a")
    prove
      r"!p:A prob_space FF X tau N.
       simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N
       ==> simple_supermartingale p FF (stopped_process X tau)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_supermartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_supermartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_supermartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_adapted (p:A prob_space) FF
      (stopped_process (X:num->A->real) (tau:A->num))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_ADAPTED_STOPPED_PROCESS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space)
      (stopped_process (X:num->A->real) (tau:A->num) n)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_STOPPED_PROCESS THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [simple_supermartingale] THEN ASM_REWRITE_TAC [] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ (tau:A->num) y > n} IN
       (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [ASM_SIMP_TAC [STOPPING_TIME_INDICATOR_PREDICTABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space)
      ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN ABBREV_TAC (← q r"B = (a:A->bool) INTER
      {y | y IN prob_carrier (p:A prob_space) /\ (tau:A->num) y > n}") THEN SUBGOAL_THEN (← q r"(B:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [EXPAND_TAC "B" THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_INTER THEN EXISTS_TAC (← q r"p:A prob_space") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. stopped_process (X:num->A->real) (tau:A->num) (SUC n) x *
             indicator_fn (a:A->bool) x) =
       simple_expectation p
        (\x. stopped_process X tau n x * indicator_fn a x) +
       simple_expectation p
        (\x. (X (SUC n) x - X n x) * indicator_fn B x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
         (\x. stopped_process (X:num->A->real) (tau:A->num) (SUC n) x *
              indicator_fn (a:A->bool) x) =
        simple_expectation p
         (\x. stopped_process X tau n x * indicator_fn a x +
              (X (SUC n) x - X n x) * indicator_fn (B:A->bool) x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN EXPAND_TAC "B" THEN REWRITE_TAC [indicator_fn, IN_INTER, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. stopped_process (X:num->A->real) (tau:A->num) n x *
              indicator_fn (a:A->bool) x"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) *
              indicator_fn (B:A->bool) x")] SIMPLE_EXPECTATION_ADD)) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []]], SIMP_TAC []], ALL_TAC] THEN MATCH_MP_TAC r2 THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. ((X:num->A->real) (SUC n) x - X n x) *
             indicator_fn (B:A->bool) x) =
       simple_expectation p (\x. X (SUC n) x * indicator_fn B x -
                                  X n x * indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN SPEC_TAC ((← q r"indicator_fn (B:A->bool) (x:A)"), (← q r"c:real")) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x. (X:num->A->real) n x * indicator_fn (B:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
        (\x. (X:num->A->real) (SUC n) x * indicator_fn (B:A->bool) x -
             X n x * indicator_fn B x) =
       simple_expectation p (\x. X (SUC n) x * indicator_fn B x) -
       simple_expectation p (\x. X n x * indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [r1] THEN SUBGOAL_THEN (← q r"!n' (s:A->bool). s IN (FF:num->(A->bool)->bool) n' ==>
       simple_expectation (p:A prob_space)
         (\x. (X:num->A->real) (SUC n') x * indicator_fn s x) <=
       simple_expectation p (\x. X n' x * indicator_fn s x)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_supermartingale], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

  let SIMPLE_MARTINGALE_STOPPED_PROCESS ← prove
    r"!p:A prob_space FF X tau N.
     simple_martingale p FF X /\ bounded_stopping_time p FF tau N
     ==> simple_martingale p FF (stopped_process X tau)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [SIMPLE_MARTINGALE_SUB_SUPER] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_SUBMARTINGALE_STOPPED_PROCESS THEN EXISTS_TAC (← q r"N:num") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SIMPLE_MARTINGALE_IMP_SUBMARTINGALE], MATCH_MP_TAC SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS THEN EXISTS_TAC (← q r"N:num") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SIMPLE_MARTINGALE_IMP_SUPERMARTINGALE]])

  let SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING ← prove
    r"!p:A prob_space FF X m n a.
     simple_submartingale p FF X /\ a IN FF m /\ m <= n
     ==> simple_expectation p (\x. X m x * indicator_fn a x) <=
         simple_expectation p (\x. X n x * indicator_fn a x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?k. n = m + k:num") CHOOSE_TAC THENL [EXISTS_TAC (← q r"n - m:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SPEC_TAC ((← q r"k:num"), (← q r"j:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES] THEN REAL_ARITH_TAC, REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
     (\x. (X:num->A->real) (m + j) x * indicator_fn (a:A->bool) x)") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(a:A->bool) IN (FF:num->(A->bool)->bool) (m + j)") (fun th => MP_TAC th) THENL [SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) m SUBSET FF (m + j)") MP_TAC THENL [UNDISCH_TAC (← q r"simple_submartingale (p:A prob_space) FF (X:num->A->real)") THEN REWRITE_TAC [simple_submartingale, filtration] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"m:num"), (← q r"m + j:num")])) THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"(a:A->bool) IN (FF:num->(A->bool)->bool) m") THEN REWRITE_TAC [SUBSET] THEN MESON_TAC [], ALL_TAC] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"simple_submartingale (p:A prob_space) FF (X:num->A->real)") THEN REWRITE_TAC [simple_submartingale] THEN DISCH_THEN (fun z1 => tactic_of do pure (MP_TAC (← (do let z2 ← (pure (CONJUNCTS z1)); liftExcept (last z2))))) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"m + j:num"), (← q r"a:A->bool")])) THEN ASM_REWRITE_TAC []]])

  let running_max ← define
    r"(running_max (X:num->A->real) 0 x = X 0 x) /\
   (running_max X (SUC n) x = real_max (running_max X n x) (X (SUC n) x))"

  let REAL_MAX_GE ← prove
    r"!a b c:real. real_max a b >= c <=> a >= c \/ b >= c"
    (REPEAT GEN_TAC THEN REWRITE_TAC [real_max, real_ge] THEN COND_CASES_TAC THEN ASM_MESON_TAC [REAL_LE_TRANS, REAL_NOT_LE, REAL_LT_IMP_LE])

  let MEASURABLE_WRT_GE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"!x c:real. x >= c <=> ~(x < c)")
    prove
      r"!p:A prob_space G X c.
       sub_sigma_algebra p G /\ measurable_wrt p G X
       ==> {x | x IN prob_carrier p /\ X x >= c} IN G"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x >= c} =
       UNIONS G DIFF {x | x IN prob_carrier p /\ X x < c}") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"UNIONS (G:(A->bool)->bool) = prob_carrier p") SUBST1_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SET_TAC [r1], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN CONJ_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [(← ISPECL [(← q r"X:A->real"), (← q r"c:real"), (← q r"prob_carrier (p:A prob_space)")] OPEN_HALFLINE_AS_UNION)] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE THEN CONJ_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G X") THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"c - inv(&n + &1)"))) THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM], REWRITE_TAC [SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]])

  let RUNNING_MAX_EXCEEDS_IN_FILTRATION ← prove
    r"!p:A prob_space FF X c n.
     filtration p FF /\ adapted p FF X
     ==> {x | x IN prob_carrier p /\ running_max X n x >= c} IN FF n"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [running_max] THEN MATCH_MP_TAC MEASURABLE_WRT_GE THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], REWRITE_TAC [ETA_AX] THEN UNDISCH_TAC (← q r"adapted (p:A prob_space) FF X") THEN REWRITE_TAC [adapted] THEN DISCH_THEN (fun th => REWRITE_TAC [th])], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ running_max X (SUC n) x >= c} =
      {x | x IN prob_carrier p /\ running_max X n x >= c} UNION
      {x | x IN prob_carrier p /\ X (SUC n) x >= c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, running_max, REAL_MAX_GE] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") MP_TAC THENL [ASM_MESON_TAC [filtration, LE, LE_REFL], ALL_TAC] THEN ASM SET_TAC [], MATCH_MP_TAC MEASURABLE_WRT_GE THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], REWRITE_TAC [ETA_AX] THEN UNDISCH_TAC (← q r"adapted (p:A prob_space) FF X") THEN REWRITE_TAC [adapted] THEN DISCH_THEN (fun th => REWRITE_TAC [th])]]])

  let INDICATOR_FN_DISJOINT_UNION ← prove
    r"!a b (x:A). DISJOINT a b
     ==> indicator_fn (a UNION b) x = indicator_fn a x + indicator_fn b x"
    (REPEAT GEN_TAC THEN REWRITE_TAC [DISJOINT, indicator_fn, IN_UNION, IN_INTER, EXTENSION, NOT_IN_EMPTY] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN a") THEN ASM_CASES_TAC (← q r"(x:A) IN b") THEN ASM_REWRITE_TAC [] THEN TRY REAL_ARITH_TAC THEN ASM_MESON_TAC [])

  -- @@RETURN BEGIN
  return { SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE, MEASURABLE_WRT_MONO,
           MEASURABLE_WRT_IF, INDICATOR_FN_INTER, MEASURABLE_WRT_EQ_ON_CARRIER,
           STOPPED_PROCESS_MEASURABLE_WRT, SIMPLE_ADAPTED_STOPPED_PROCESS,
           SIMPLE_SUBMARTINGALE_STOPPED_PROCESS, SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS,
           SIMPLE_MARTINGALE_STOPPED_PROCESS, SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING,
           running_max, REAL_MAX_GE, MEASURABLE_WRT_GE,
           RUNNING_MAX_EXCEEDS_IN_FILTRATION, INDICATOR_FN_DISJOINT_UNION }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingales.ml phrases from line 1494 to 2229                          -/
/- ---------------------------------------------------------------------- -/

structure Martingales03 where
  -- @@FIELDS
  SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG : thm
  DOOB_MAXIMAL_INEQUALITY : thm
  SIMPLE_DOOB_OPTIONAL_STOPPING : thm
  DOOB_MAXIMAL_INEQUALITY_GENERAL : thm
  STOPPING_TIME_GT_IN_FF : thm
  SIMPLE_RV_EQ_ON_CARRIER : thm
  SUM_RANDOM_INDEX : thm
  STOPPING_TIME_GE_EVENT : thm
  STOPPING_TIME_SUC_GE_IN_FF : thm
  WALD_TERM_EXPECTATION : thm
  INDICATOR_SUM_STOPPING_TIME : thm
  WALD_EQUATION : thm
  decreasing_filtration : thm
  simple_backward_martingale : thm
  martingale : thm
  submartingale : thm
  supermartingale : thm
  backward_martingale : thm
  EXPECTATION_CARRIER_INDICATOR : thm
  SIMPLE_IMP_MARTINGALE : thm
  SIMPLE_IMP_SUBMARTINGALE : thm
  SIMPLE_IMP_SUPERMARTINGALE : thm
  SIMPLE_IMP_BACKWARD_MARTINGALE : thm
  MARTINGALE_IMP_SUBMARTINGALE : thm
  MARTINGALE_IMP_SUPERMARTINGALE : thm
  MARTINGALE_SUB_SUPER : thm
  SUBMARTINGALE_EXPECTATION_MONO : thm
  SUBMARTINGALE_EXPECTATION_INCREASING : thm
  SUPERMARTINGALE_EXPECTATION_MONO : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingales03 [HolBase] (D : MartingalesDeps) (BMartingales01 : Martingales01) (BMartingales02 : Martingales02) :
    ExceptT String IO Martingales03 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH_TAC, SET_TAC, TAUT, new_definition, .. } := D
  let { ADD_CLAUSES, DISJOINT, ETA_AX, EXPECTATION_SIMPLE_AGREE, EXTENSION,
        FINITE_NUMSEG, GT, INTEGRABLE_SIMPLE, IN_DIFF, IN_ELIM_THM, IN_INTER,
        IN_NUMSEG, IN_UNION, LE_0, NN_EXPECTATION_EXT, NOT_IN_EMPTY, NOT_LE,
        PROB_ADDITIVE, PROB_CARRIER_IN_EVENTS, PROB_DIFF_IN_EVENTS, PROB_SPACE,
        REAL_ADD_LDISTRIB, REAL_ADD_RID, REAL_LE_ANTISYM, REAL_LE_REFL, REAL_LE_TRANS,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_OF_NUM_ADD, REAL_OF_NUM_SUC,
        RIGHT_FORALL_IMP_THM, RV_PREIMAGE_GE, SIMPLE_EXPECTATION_ADD,
        SIMPLE_EXPECTATION_CMUL, SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_INDICATOR,
        SIMPLE_EXPECTATION_MONO, SIMPLE_EXPECTATION_SUM_NUMSEG, SIMPLE_RV_CONST,
        SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL, SUBSET, SUB_0, SUM_CONST_NUMSEG, SUM_EQ,
        SUM_EQ_0, SUM_LMUL, SUM_UNION, expectation, indicator_fn, num_CASES,
        random_variable, real_ge, sigma_algebra, simple_rv, .. } := D.core1
  let { SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED, SIMPLE_RV_STOPPED_PROCESS,
        SUB_SIGMA_ALGEBRA_IN_EVENTS, bounded_stopping_time, filtration, simple_adapted,
        simple_martingale, simple_submartingale, simple_supermartingale, stopping_time,
        sub_sigma_algebra, .. } := BMartingales01
  let { INDICATOR_FN_DISJOINT_UNION, REAL_MAX_GE, RUNNING_MAX_EXCEEDS_IN_FILTRATION,
        SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING, running_max, .. } := BMartingales02
  -- @@SCOPE END

  let SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"n <= SUC n")
    prove
      r"!p:A prob_space FF X c n.
       simple_submartingale p FF X /\ &0 < c /\
       (!m x. x IN prob_carrier p ==> &0 <= X m x)
       ==> c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c} <=
           simple_expectation p
             (\x. X n x * indicator_fn
                    {y | y IN prob_carrier p /\ running_max X n y >= c} x)"
      (REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF X") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN INDUCT_TAC THENL [REWRITE_TAC [running_max] THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ X 0 y >= c} IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC RV_PREIMAGE_GE THEN REWRITE_TAC [ETA_AX] THEN FIRST_ASSUM (fun th => tactic_of do pure (ACCEPT_TAC (← CONJUNCT1 (← REWRITE_RULE [simple_rv] (← SPEC (← q r"0") th))))), ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
       (\x. c * indicator_fn {y | y IN prob_carrier p /\ X 0 y >= c} x)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. c * indicator_fn {y | y IN prob_carrier p /\ X 0 y >= c} x) =
         c * prob p {y | y IN prob_carrier p /\ X 0 y >= c}") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
            (\x. c * indicator_fn {y | y IN prob_carrier p /\ X 0 y >= c} x) =
          c * simple_expectation p
                (indicator_fn {y | y IN prob_carrier p /\ X 0 y >= c})") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_CMUL THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN AP_TERM_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_LE_REFL], MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], ABBREV_TAC (← q r"A_n = {x:A | x IN prob_carrier p /\ running_max X n x >= c}") THEN ABBREV_TAC (← q r"B = {x:A | x IN prob_carrier p /\ X (SUC n) x >= c} DIFF A_n") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ running_max X (SUC n) x >= c} =
        A_n UNION B") SUBST1_TAC THENL [EXPAND_TAC "B" THEN EXPAND_TAC "A_n" THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [IN_UNION, IN_DIFF, IN_ELIM_THM, running_max, REAL_MAX_GE] THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"running_max (X:num->A->real) n z >= c") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT (A_n:A->bool) B") ASSUME_TAC THENL [EXPAND_TAC "B" THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A_n:A->bool) IN FF (n:num)") ASSUME_TAC THENL [EXPAND_TAC "A_n" THEN MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A_n:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(B:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "B" THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RV_PREIMAGE_GE THEN REWRITE_TAC [ETA_AX] THEN FIRST_ASSUM (fun th => tactic_of do pure (ACCEPT_TAC (← CONJUNCT1 (← REWRITE_RULE [simple_rv] (← SPEC (← q r"SUC n") th))))), ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (A_n UNION B) = prob p A_n + prob p B") SUBST1_TAC THENL [MATCH_MP_TAC PROB_ADDITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
          (\x. X (SUC n) x * indicator_fn (A_n UNION B) x) =
        simple_expectation p (\x. X (SUC n) x * indicator_fn A_n x) +
        simple_expectation p (\x. X (SUC n) x * indicator_fn B x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. X (SUC n) x * indicator_fn (A_n UNION B) x) =
         simple_expectation p
           (\x. X (SUC n) x * indicator_fn A_n x +
                X (SUC n) x * indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [(← GSYM REAL_ADD_LDISTRIB)] THEN AP_TERM_TAC THEN MATCH_MP_TAC INDICATOR_FN_DISJOINT_UNION THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_EXPECTATION_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []]]], ALL_TAC] THEN REWRITE_TAC [REAL_ADD_LDISTRIB] THEN SUBGOAL_THEN (← q r"c * prob (p:A prob_space) (A_n:A->bool) <=
        simple_expectation p (\x. (X:num->A->real) (SUC n) x * indicator_fn A_n x)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. (X:num->A->real) n x * indicator_fn A_n x) <=
         simple_expectation p
           (\x. X (SUC n) x * indicator_fn A_n x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool)") THEN ASM_REWRITE_TAC [r1], ALL_TAC] THEN SUBGOAL_THEN (← q r"c * prob (p:A prob_space) A_n <=
         simple_expectation p (\x. (X:num->A->real) n x * indicator_fn A_n x)") ASSUME_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"c * prob (p:A prob_space) (B:A->bool) <=
        simple_expectation p (\x. (X:num->A->real) (SUC n) x * indicator_fn B x)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
        (\x. c * indicator_fn B x)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
            (\x. c * indicator_fn B x) = c * prob p B") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. c * indicator_fn B x) =
           c * simple_expectation p (indicator_fn B)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_CMUL THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN AP_TERM_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_LE_REFL], MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [] THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"(y:A) IN B") THEN EXPAND_TAC "B" THEN REWRITE_TAC [IN_DIFF, IN_ELIM_THM] THEN REWRITE_TAC [real_ge] THEN REAL_ARITH_TAC, REAL_ARITH_TAC]], ALL_TAC] THEN ASM_REAL_ARITH_TAC])

  let DOOB_MAXIMAL_INEQUALITY ← prove
    r"!p:A prob_space FF X c n.
     simple_submartingale p FF X /\ &0 < c /\
     (!m x. x IN prob_carrier p ==> &0 <= X m x)
     ==> c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c}
         <= simple_expectation p (X n)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x. X n x * indicator_fn
           {y | y IN prob_carrier p /\ running_max X n y >= c} x)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool)") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ running_max X n y >= c} IN
        (FF:num->(A->bool)->bool) n") MP_TAC THENL [MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION THEN ASM_MESON_TAC [simple_submartingale, simple_adapted], ASM_MESON_TAC [simple_submartingale, simple_adapted, filtration, sub_sigma_algebra, SUBSET]]], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO] THENL [REWRITE_TAC [REAL_LE_REFL], FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"y:A")])) THEN ASM_REWRITE_TAC []]])

  let SIMPLE_DOOB_OPTIONAL_STOPPING ← prove
    r"!p:A prob_space FF X tau N.
    simple_martingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (stopped_process X tau n) = expectation p (X 0)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"tau:A->num"), (← q r"N:num")] SIMPLE_DOOB_OPTIONAL_STOPPING_BOUNDED) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (stopped_process X tau n) /\
                simple_rv p (X 0)") STRIP_ASSUME_TAC THENL [CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"tau:A->num")] SIMPLE_RV_STOPPED_PROCESS) THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC [simple_martingale], ALL_TAC] THEN CONJ_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN ASM_MESON_TAC [simple_martingale], SIMP_TAC []], ASM_MESON_TAC [simple_martingale]], ALL_TAC] THEN ASM_SIMP_TAC [(← GSYM EXPECTATION_SIMPLE_AGREE)])

  let DOOB_MAXIMAL_INEQUALITY_GENERAL ← prove
    r"!p:A prob_space FF X c n.
    simple_submartingale p FF X /\
    &0 < c /\
    (!m x. x IN prob_carrier p ==> &0 <= X m x)
    ==> c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c} <=
        expectation p (X n)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) ((X:num->A->real) n) =
                simple_expectation p (X n)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN ASM_MESON_TAC [simple_submartingale], MATCH_MP_TAC DOOB_MAXIMAL_INEQUALITY THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC []])

  let STOPPING_TIME_GT_IN_FF ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"a = b ==> a ==> b")
    prove
      r"!p:A prob_space FF (tau:A->num) n.
       filtration p FF /\ stopping_time p FF tau
       ==> {x | x IN prob_carrier p /\ tau x > n} IN FF n"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (tau:A->num) x <= n} IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [ASM_MESON_TAC [stopping_time], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS ((FF:num->(A->bool)->bool) n) DIFF {x:A | x IN prob_carrier p /\ (tau:A->num) x <= n} IN FF n") MP_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS ((FF:num->(A->bool)->bool) n) = prob_carrier (p:A prob_space)") SUBST1_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN MATCH_MP_TAC r1 THEN AP_THM_TAC THEN AP_TERM_TAC THEN SET_TAC [NOT_LE, GT])

  let SIMPLE_RV_EQ_ON_CARRIER ← prove
    r"!p:A prob_space f g.
     simple_rv p g /\ (!x. x IN prob_carrier p ==> f x = g x)
     ==> simple_rv p f"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_rv] THEN CONJ_TAC THENL [REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x <= v} = {x | x IN prob_carrier p /\ g x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ASM_MESON_TAC [simple_rv, random_variable]], SUBGOAL_THEN (← q r"{f x:real | x:A IN prob_carrier p} = {g x | x IN prob_carrier p}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN EXISTS_TAC (← q r"x':A") THEN ASM_MESON_TAC [], ASM_MESON_TAC [simple_rv]]])

  let SUM_RANDOM_INDEX ← prove
    r"!f (tau:B->num) M (x:B).
     tau x <= M
     ==> sum(0..tau x) (\i. f i) =
         sum(0..M) (\i. f i * (if i <= tau x then &1 else &0))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"0..M = (0..(tau (x:B))) UNION (((tau x) + 1)..M)") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_NUMSEG] THEN X_GEN_TAC (← q r"i:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT (0..tau (x:B)) ((tau x + 1)..M)") ASSUME_TAC THENL [REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, IN_NUMSEG, NOT_IN_EMPTY] THEN X_GEN_TAC (← q r"i:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [SUM_UNION, FINITE_NUMSEG] THEN SUBGOAL_THEN (← q r"sum (0..tau (x:B)) (\i. f i * (if i <= tau x then &1 else &0)) = sum (0..tau x) (\i. f i)") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"x':num <= tau (x:B)") (fun th => REWRITE_TAC [th, REAL_MUL_RID]) THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum ((tau (x:B) + 1)..M) (\i. f i * (if i <= tau x then &1 else &0)) = &0") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"~(x':num <= tau (x:B))") (fun th => REWRITE_TAC [th, REAL_MUL_RZERO]) THEN ASM_ARITH_TAC, REAL_ARITH_TAC])

  let STOPPING_TIME_GE_EVENT ← prove
    r"!p:A prob_space FF (tau:A->num) i.
     filtration p FF /\ stopping_time p FF tau
     ==> {x | x IN prob_carrier p /\ i <= tau x} IN prob_events p"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ 0 <= tau x} = prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, LE_0], ALL_TAC] THEN REWRITE_TAC [PROB_CARRIER_IN_EVENTS], STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ SUC i <= tau x} = {x | x IN prob_carrier p /\ tau x > i}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [GT] THEN ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"tau:A->num"), (← q r"i:num")] STOPPING_TIME_GT_IN_FF) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET]])

  let STOPPING_TIME_SUC_GE_IN_FF ← prove
    r"!p:A prob_space FF (tau:A->num) n.
     filtration p FF /\ stopping_time p FF tau
     ==> {x | x IN prob_carrier p /\ SUC n <= tau x} IN FF n"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ SUC n <= tau x} = {x | x IN prob_carrier p /\ tau x > n}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [GT] THEN ARITH_TAC, MATCH_MP_TAC STOPPING_TIME_GT_IN_FF THEN ASM_REWRITE_TAC []])

  let WALD_TERM_EXPECTATION ← prove
    r"!p:A prob_space FF (X:num->A->real) (tau:A->num) (M:num) (mu:real) i.
     filtration p FF /\
     (!n. n <= M ==> simple_rv p (X n)) /\
     (!n. n <= M ==> simple_expectation p (X n) = mu) /\
     (!n. n <= M ==> !a. a IN FF n ==>
       simple_expectation p (\x. X (SUC n) x * indicator_fn a x) = mu * prob p a) /\
     bounded_stopping_time p FF tau M /\
     i <= M
     ==> simple_expectation p
           (\x. X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) =
         mu * prob p {y | y IN prob_carrier p /\ i <= tau y}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN ASM_CASES_TAC (← q r"?n. i = SUC n") THENL [FIRST_X_ASSUM (X_CHOOSE_TAC (← q r"n:num")) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"n:num <= M") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(i:num) <= M") THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ SUC n <= (tau:A->num) y} IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [MATCH_MP_TAC STOPPING_TIME_SUC_GE_IN_FF THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_MESON_TAC [], SUBGOAL_THEN (← q r"i = 0") SUBST_ALL_TAC THENL [ASM_MESON_TAC [num_CASES], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
     (X:num->A->real) 0 x * indicator_fn {y | y IN prob_carrier p /\ 0 <= (tau:A->num) y} x = X 0 x") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM, LE_0] THEN ASM_REWRITE_TAC [REAL_MUL_RID], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. (X:num->A->real) 0 x *
     indicator_fn {y | y IN prob_carrier p /\ 0 <= tau y} x) = simple_expectation p (X 0)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN ASM_SIMP_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) {y | y IN prob_carrier p /\ 0 <= (tau:A->num) y} = &1") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\ 0 <= (tau:A->num) y} = prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, LE_0], ALL_TAC] THEN REWRITE_TAC [PROB_SPACE], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_RID, ETA_AX] THEN ASM_MESON_TAC [LE_0]])

  let INDICATOR_SUM_STOPPING_TIME ← prove
    r"!p:A prob_space (tau:A->num) M x.
     x IN prob_carrier p /\ tau x <= M
     ==> sum(0..M) (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x) = &(SUC(tau x))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"0..M = (0..tau (x:A)) UNION ((tau x + 1)..M)") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_NUMSEG] THEN X_GEN_TAC (← q r"i:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT (0..tau (x:A)) ((tau x + 1)..M)") ASSUME_TAC THENL [REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, IN_NUMSEG, NOT_IN_EMPTY] THEN X_GEN_TAC (← q r"i:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [SUM_UNION, FINITE_NUMSEG] THEN SUBGOAL_THEN (← q r"sum (0..tau (x:A)) (\i. indicator_fn {y:A | y IN prob_carrier p /\ i <= (tau:A->num) y} x) = sum (0..tau x) (\i. &1)") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THENL [ALL_TAC, ASM_MESON_TAC []] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum ((tau (x:A) + 1)..M) (\i. indicator_fn {y:A | y IN prob_carrier p /\ i <= (tau:A->num) y} x) = &0") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o CONJUNCT2) THEN ASM_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ADD_RID, SUM_CONST_NUMSEG, SUB_0] THEN REWRITE_TAC [REAL_MUL_RID, (← GSYM REAL_OF_NUM_SUC)] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD)] THEN REAL_ARITH_TAC)

  let WALD_EQUATION ← prove
    r"!p:A prob_space FF (X:num->A->real) (tau:A->num) (M:num) (mu:real).
     filtration p FF /\
     (!n. n <= M ==> simple_rv p (X n)) /\
     (!n. n <= M ==> simple_expectation p (X n) = mu) /\
     (!n. n <= M ==> !a. a IN FF n ==>
       simple_expectation p (\x. X (SUC n) x * indicator_fn a x) =
       mu * prob p a) /\
     bounded_stopping_time p FF tau M
     ==> simple_expectation p (\x. sum(0..tau x) (\i. X i x)) =
         mu * simple_expectation p (\x. &(SUC(tau x)))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num) /\ (!x. x IN prob_carrier p ==> tau x <= M)") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"bounded_stopping_time (p:A prob_space) FF (tau:A->num) M") THEN REWRITE_TAC [bounded_stopping_time], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. {y:A | y IN prob_carrier p /\ i <= (tau:A->num) y} IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"tau:A->num"), (← q r"i:num")] STOPPING_TIME_GE_EVENT) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. i <= M ==> simple_rv (p:A prob_space) (\x. (X:num->A->real) i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x)") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) i"), (← q r"indicator_fn {y:A | y IN prob_carrier p /\ i <= (tau:A->num) y}")] SIMPLE_RV_MUL) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
    sum(0..tau x) (\i. (X:num->A->real) i x) =
    sum(0..M) (\i. X i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x)") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(tau:A->num) x <= M") ASSUME_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\i. (X:num->A->real) i x"), (← q r"tau:A->num"), (← q r"M:num"), (← q r"x:A")] SUM_RANDOM_INDEX) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. sum(0..tau x) (\i. (X:num->A->real) i x)) =
    simple_expectation p (\x. sum(0..M) (\i. X i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. sum(0..M) (\i. (X:num->A->real) i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x)) =
    sum(0..M) (\i. simple_expectation p (\x. X i x * indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\i (x:A). (X:num->A->real) i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x"), (← q r"M:num")] SIMPLE_EXPECTATION_SUM_NUMSEG) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. i <= M ==> simple_expectation (p:A prob_space)
    (\x. (X:num->A->real) i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x) =
    mu * prob p {y | y IN prob_carrier p /\ i <= tau y}") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"tau:A->num"), (← q r"M:num"), (← q r"mu:real"), (← q r"i:num")] WALD_TERM_EXPECTATION) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum(0..M) (\i. simple_expectation (p:A prob_space) (\x. (X:num->A->real) i x * indicator_fn {y | y IN prob_carrier p /\ i <= (tau:A->num) y} x)) =
    sum(0..M) (\i. mu * prob p {y | y IN prob_carrier p /\ i <= tau y})") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN REWRITE_TAC [SUM_LMUL] THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"sum(0..M) (\i. prob (p:A prob_space) {y | y IN prob_carrier p /\ i <= (tau:A->num) y}) =
    sum(0..M) (\i. simple_expectation p (indicator_fn {y | y IN prob_carrier p /\ i <= tau y}))") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. &(SUC((tau:A->num) x))) =
    simple_expectation p (\x. sum(0..M) (\i. indicator_fn {y | y IN prob_carrier p /\ i <= tau y} x))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"tau:A->num"), (← q r"M:num"), (← q r"x:A")] INDICATOR_SUM_STOPPING_TIME) THEN ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\i (x:A). indicator_fn {y:A | y IN prob_carrier p /\ i <= (tau:A->num) y} x"), (← q r"M:num")] SIMPLE_EXPECTATION_SUM_NUMSEG) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_RV_EQ_ON_CARRIER THEN EXISTS_TAC (← q r"indicator_fn {y:A | y IN prob_carrier p /\ i <= (tau:A->num) y}") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [ETA_AX])

  let decreasing_filtration ← new_definition
    r"decreasing_filtration (p:A prob_space) (FF:num->(A->bool)->bool) <=>
   (!n. sub_sigma_algebra p (FF n)) /\
   (!m n. m <= n ==> FF n SUBSET FF m)"

  let simple_backward_martingale ← new_definition
    r"simple_backward_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   decreasing_filtration p FF /\
   simple_adapted p FF X /\
   (!n. simple_rv p (X n)) /\
   (!n a. a IN FF (SUC n) ==>
     simple_expectation p (\x. X n x * indicator_fn a x) =
     simple_expectation p (\x. X (SUC n) x * indicator_fn a x))"

  let martingale ← new_definition
    r"martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   adapted p FF X /\
   (!n. integrable p (X n)) /\
   (!n a. a IN FF n
     ==> expectation p (\x. X (SUC n) x * indicator_fn a x) =
         expectation p (\x. X n x * indicator_fn a x))"

  let submartingale ← new_definition
    r"submartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   adapted p FF X /\
   (!n. integrable p (X n)) /\
   (!n a. a IN FF n
     ==> expectation p (\x. X n x * indicator_fn a x) <=
         expectation p (\x. X (SUC n) x * indicator_fn a x))"

  let supermartingale ← new_definition
    r"supermartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   filtration p FF /\
   adapted p FF X /\
   (!n. integrable p (X n)) /\
   (!n a. a IN FF n
     ==> expectation p (\x. X (SUC n) x * indicator_fn a x) <=
         expectation p (\x. X n x * indicator_fn a x))"

  let backward_martingale ← new_definition
    r"backward_martingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) <=>
   decreasing_filtration p FF /\
   adapted p FF X /\
   (!n. integrable p (X n)) /\
   (!n a. a IN FF (SUC n) ==>
     expectation p (\x. X n x * indicator_fn a x) =
     expectation p (\x. X (SUC n) x * indicator_fn a x))"

  let EXPECTATION_CARRIER_INDICATOR ← prove
    r"!p:A prob_space f. integrable p f
   ==> expectation p (\x. f x * indicator_fn (prob_carrier p) x) =
       expectation p f"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [expectation] THEN SUBGOAL_THEN (← q r"nn_expectation (p:A prob_space)
    (\x. max (f x * indicator_fn (prob_carrier p) x) (&0)) =
    nn_expectation p (\x. max (f x) (&0))") SUBST1_TAC THENL [MATCH_MP_TAC NN_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [REAL_MUL_RID], ALL_TAC] THEN SUBGOAL_THEN (← q r"nn_expectation (p:A prob_space)
    (\x. max (--(f x * indicator_fn (prob_carrier p) x)) (&0)) =
    nn_expectation p (\x. max (--f x) (&0))") SUBST1_TAC THENL [MATCH_MP_TAC NN_EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [REAL_MUL_RID], REWRITE_TAC []])

  let SIMPLE_IMP_MARTINGALE ← prove
    r"!p:A prob_space FF X. simple_martingale p FF X ==> martingale p FF X"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_martingale, martingale, simple_adapted] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (\x. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x) /\
    simple_rv p (\x. X n x * indicator_fn a x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], ASM_SIMP_TAC [EXPECTATION_SIMPLE_AGREE]])

  let SIMPLE_IMP_SUBMARTINGALE ← prove
    r"!p:A prob_space FF X. simple_submartingale p FF X ==> submartingale p FF X"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_submartingale, submartingale, simple_adapted] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (\x. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x) /\
    simple_rv p (\x. X n x * indicator_fn a x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], ASM_SIMP_TAC [EXPECTATION_SIMPLE_AGREE]])

  let SIMPLE_IMP_SUPERMARTINGALE ← prove
    r"!p:A prob_space FF X. simple_supermartingale p FF X ==> supermartingale p FF X"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_supermartingale, supermartingale, simple_adapted] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (\x. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x) /\
    simple_rv p (\x. X n x * indicator_fn a x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], ASM_SIMP_TAC [EXPECTATION_SIMPLE_AGREE]])

  let SIMPLE_IMP_BACKWARD_MARTINGALE ← prove
    r"!p:A prob_space FF X.
     simple_backward_martingale p FF X ==> backward_martingale p FF X"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_backward_martingale, backward_martingale, simple_adapted] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) (SUC n)") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"decreasing_filtration (p:A prob_space) FF") THEN REWRITE_TAC [decreasing_filtration] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (\x. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x) /\
    simple_rv p (\x. X n x * indicator_fn a x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], ASM_SIMP_TAC [EXPECTATION_SIMPLE_AGREE]])

  let MARTINGALE_IMP_SUBMARTINGALE ← prove
    r"!p:A prob_space FF X.
     martingale p FF X ==> submartingale p FF X"
    (REWRITE_TAC [martingale, submartingale] THEN MESON_TAC [REAL_LE_REFL])

  let MARTINGALE_IMP_SUPERMARTINGALE ← prove
    r"!p:A prob_space FF X.
     martingale p FF X ==> supermartingale p FF X"
    (REWRITE_TAC [martingale, supermartingale] THEN MESON_TAC [REAL_LE_REFL])

  let MARTINGALE_SUB_SUPER ← prove
    r"!p:A prob_space FF X.
     martingale p FF X <=>
     submartingale p FF X /\ supermartingale p FF X"
    (REWRITE_TAC [martingale, submartingale, supermartingale] THEN MESON_TAC [REAL_LE_ANTISYM, REAL_LE_REFL])

  let SUBMARTINGALE_EXPECTATION_MONO ← prove
    r"!p:A prob_space FF X. submartingale p FF X
     ==> !n. expectation p (X n) <= expectation p (X (SUC n))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [submartingale] THEN STRIP_TAC THEN GEN_TAC THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) IN FF (n:num)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration, sub_sigma_algebra, sigma_algebra] THEN MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"prob_carrier (p:A prob_space)")])) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
    (\x. (X:num->A->real) n x * indicator_fn (prob_carrier p) x) =
    expectation p (X n)") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC EXPECTATION_CARRIER_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
    (\x. (X:num->A->real) (SUC n) x * indicator_fn (prob_carrier p) x) =
    expectation p (X (SUC n))") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC EXPECTATION_CARRIER_INDICATOR THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC])

  let SUBMARTINGALE_EXPECTATION_INCREASING ← prove
    r"!p:A prob_space FF X. submartingale p FF X
     ==> !m n. m <= n ==> expectation p (X m) <= expectation p (X n)"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP SUBMARTINGALE_EXPECTATION_MONO)) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC) THENL [EXISTS_TAC (← q r"n - m:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"m:num <= m + k") THEN DISCH_THEN (fun (_ : thm) => ALL_TAC) THEN SPEC_TAC ((← q r"k:num"), (← q r"k:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES, REAL_LE_REFL], REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) ((X:num->A->real) (m + k))") THEN ASM_MESON_TAC []])

  let SUPERMARTINGALE_EXPECTATION_MONO ← prove
    r"!p:A prob_space FF X. supermartingale p FF X
     ==> !n. expectation p (X (SUC n)) <= expectation p (X n)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [supermartingale] THEN STRIP_TAC THEN GEN_TAC THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) IN FF (n:num)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration, sub_sigma_algebra, sigma_algebra] THEN MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"prob_carrier (p:A prob_space)")])) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
    (\x. (X:num->A->real) n x * indicator_fn (prob_carrier p) x) =
    expectation p (X n)") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC EXPECTATION_CARRIER_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
    (\x. (X:num->A->real) (SUC n) x * indicator_fn (prob_carrier p) x) =
    expectation p (X (SUC n))") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC EXPECTATION_CARRIER_INDICATOR THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { SIMPLE_DOOB_MAXIMAL_INEQUALITY_STRONG, DOOB_MAXIMAL_INEQUALITY,
           SIMPLE_DOOB_OPTIONAL_STOPPING, DOOB_MAXIMAL_INEQUALITY_GENERAL,
           STOPPING_TIME_GT_IN_FF, SIMPLE_RV_EQ_ON_CARRIER, SUM_RANDOM_INDEX,
           STOPPING_TIME_GE_EVENT, STOPPING_TIME_SUC_GE_IN_FF, WALD_TERM_EXPECTATION,
           INDICATOR_SUM_STOPPING_TIME, WALD_EQUATION, decreasing_filtration,
           simple_backward_martingale, martingale, submartingale, supermartingale,
           backward_martingale, EXPECTATION_CARRIER_INDICATOR, SIMPLE_IMP_MARTINGALE,
           SIMPLE_IMP_SUBMARTINGALE, SIMPLE_IMP_SUPERMARTINGALE,
           SIMPLE_IMP_BACKWARD_MARTINGALE, MARTINGALE_IMP_SUBMARTINGALE,
           MARTINGALE_IMP_SUPERMARTINGALE, MARTINGALE_SUB_SUPER,
           SUBMARTINGALE_EXPECTATION_MONO, SUBMARTINGALE_EXPECTATION_INCREASING,
           SUPERMARTINGALE_EXPECTATION_MONO }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingales.ml phrases from line 2251 to 2717                          -/
/- ---------------------------------------------------------------------- -/

structure Martingales04 where
  -- @@FIELDS
  SUPERMARTINGALE_EXPECTATION_DECREASING : thm
  MARTINGALE_EXPECTATION_CONST : thm
  MARTINGALE_CONST : thm
  RANDOM_VARIABLE_STOPPED_PROCESS : thm
  INTEGRABLE_STOPPED_PROCESS : thm
  DOOB_OPTIONAL_STOPPING : thm
  SUBMARTINGALE_OPTIONAL_STOPPING_GE : thm
  SUPERMARTINGALE_OPTIONAL_STOPPING_LE : thm
  SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE_GENERAL : thm
  SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE_GENERAL : thm
  MARTINGALE_TOWER : thm
  SUBMARTINGALE_TOWER : thm
  SUPERMARTINGALE_TOWER : thm
  MARTINGALE_TOWER_EQ : thm
  MARTINGALE_CHARACTERIZATION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingales04 [HolBase] (D : MartingalesDeps) (BMartingales01 : Martingales01) (BMartingales03 : Martingales03) :
    ExceptT String IO Martingales04 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, REAL_ARITH_TAC,
        SET_TAC, .. } := D
  let { ADD_CLAUSES, ETA_AX, EXPECTATION_ADD, EXPECTATION_EXT, EXPECTATION_SUB,
        EXTENSION, FUN_EQ_THM, IMP_IMP, INTEGRABLE_ABS, INTEGRABLE_ADD,
        INTEGRABLE_DOMINATED, INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_SUB, IN_ELIM_THM,
        IN_INTER, IN_UNION, LE, LE_0, LE_ADD, LE_CASES, LE_REFL, MIN,
        PROB_INTER_IN_EVENTS, PROB_UNION_IN_EVENTS, REAL_LE_ANTISYM, REAL_LE_REFL,
        REAL_LE_TRANS, RIGHT_IMP_FORALL_THM, SUBSET, indicator_fn, random_variable, .. } := D.core1
  let { SIMPLE_MARTINGALE_CONST, STOPPED_PROCESS_INCREMENT, STOPPED_PROCESS_ZERO,
        adapted, bounded_stopping_time, filtration, measurable_wrt, stopped_process,
        stopping_time, sub_sigma_algebra, .. } := BMartingales01
  let { MARTINGALE_IMP_SUBMARTINGALE, MARTINGALE_IMP_SUPERMARTINGALE,
        SIMPLE_IMP_MARTINGALE, SIMPLE_IMP_SUBMARTINGALE, SIMPLE_IMP_SUPERMARTINGALE,
        STOPPING_TIME_GT_IN_FF, SUBMARTINGALE_EXPECTATION_INCREASING,
        SUPERMARTINGALE_EXPECTATION_MONO, martingale, submartingale, supermartingale, .. } := BMartingales03
  -- @@SCOPE END

  let SUPERMARTINGALE_EXPECTATION_DECREASING ← prove
    r"!p:A prob_space FF X. supermartingale p FF X
     ==> !m n. m <= n ==> expectation p (X n) <= expectation p (X m)"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP SUPERMARTINGALE_EXPECTATION_MONO)) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC) THENL [EXISTS_TAC (← q r"n - m:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"m:num <= m + k") THEN DISCH_THEN (fun (_ : thm) => ALL_TAC) THEN SPEC_TAC ((← q r"k:num"), (← q r"k:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES, REAL_LE_REFL], REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) ((X:num->A->real) (m + k))") THEN ASM_MESON_TAC []])

  let MARTINGALE_EXPECTATION_CONST ← prove
    r"!p:A prob_space FF X. martingale p FF X
     ==> !m n. expectation p (X m) = expectation p (X n)"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP MARTINGALE_IMP_SUBMARTINGALE)) THEN DISCH_THEN (MP_TAC o (MATCH_MP SUBMARTINGALE_EXPECTATION_INCREASING)) THEN FIRST_ASSUM (MP_TAC o (MATCH_MP MARTINGALE_IMP_SUPERMARTINGALE)) THEN DISCH_THEN (MP_TAC o (MATCH_MP SUPERMARTINGALE_EXPECTATION_DECREASING)) THEN DISCH_TAC THEN DISCH_TAC THEN DISJ_CASES_TAC (← SPECL [(← q r"m:num"), (← q r"n:num")] LE_CASES) THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN ASM_MESON_TAC [])

  let MARTINGALE_CONST ← prove
    r"!p:A prob_space FF c. filtration p FF
     ==> martingale p FF (\n x. c)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_IMP_MARTINGALE THEN ASM_SIMP_TAC [SIMPLE_MARTINGALE_CONST])

  let RANDOM_VARIABLE_STOPPED_PROCESS ← prove
    r"!p:A prob_space FF X tau n.
    adapted p FF X /\ filtration p FF /\ stopping_time p FF tau
    ==> random_variable p (stopped_process X tau n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [random_variable, stopped_process, MIN, LE_0] THEN GEN_TAC THEN UNDISCH_TAC (← q r"adapted (p:A prob_space) FF (X:num->A->real)") THEN REWRITE_TAC [adapted, measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"0"))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"a:real"))) THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration, sub_sigma_algebra] THEN SET_TAC [], REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ stopped_process (X:num->A->real) (tau:A->num) (SUC n) x <= v} =
      ({x | x IN prob_carrier p /\ tau x > n} INTER
       {x | x IN prob_carrier p /\ X (SUC n) x <= v}) UNION
      ({x | x IN prob_carrier p /\ tau x <= n} INTER
       {x | x IN prob_carrier p /\ stopped_process X tau n x <= v})") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_INTER, IN_UNION] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [stopped_process] THEN ASM_CASES_TAC (← q r"(tau:A->num) x > n") THENL [ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"MIN (SUC n) ((tau:A->num) x) = SUC n") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, ASM_ARITH_TAC], ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"MIN (SUC n) ((tau:A->num) x) = tau x") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"MIN n ((tau:A->num) x) = tau x") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, ASM_ARITH_TAC]], ALL_TAC] THEN MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN CONJ_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"tau:A->num"), (← q r"n:num")] STOPPING_TIME_GT_IN_FF) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], UNDISCH_TAC (← q r"adapted (p:A prob_space) FF (X:num->A->real)") THEN REWRITE_TAC [adapted, measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration, sub_sigma_algebra] THEN SET_TAC [], UNDISCH_TAC (← q r"stopping_time (p:A prob_space) FF tau") THEN REWRITE_TAC [stopping_time] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration, sub_sigma_algebra] THEN SET_TAC [], UNDISCH_TAC (← q r"random_variable (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)") THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN REWRITE_TAC []]])

  let INTEGRABLE_STOPPED_PROCESS ← prove
    r"!p:A prob_space FF X tau N n.
    adapted p FF X /\ filtration p FF /\
    bounded_stopping_time p FF tau N /\
    (!k. integrable p (X k))
    ==> integrable p (stopped_process X tau n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"stopped_process (X:num->A->real) (tau:A->num) 0 = X 0") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. abs((X:num->A->real) (SUC n) x) + abs(stopped_process X (tau:A->num) n x)") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_STOPPED_PROCESS THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_ABS THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [stopped_process] THEN ASM_CASES_TAC (← q r"(tau:A->num) x > n") THENL [SUBGOAL_THEN (← q r"MIN (SUC n) ((tau:A->num) x) = SUC n") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, REAL_ARITH_TAC], SUBGOAL_THEN (← q r"MIN (SUC n) ((tau:A->num) x) = tau x") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"MIN n ((tau:A->num) x) = tau x") SUBST1_TAC THENL [REWRITE_TAC [MIN] THEN ASM_ARITH_TAC, REAL_ARITH_TAC]]]])

  let DOOB_OPTIONAL_STOPPING ← prove
    r"!p:A prob_space FF X tau N.
    martingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (stopped_process X tau n) = expectation p (X 0)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable (p:A prob_space) ((X:num->A->real) k)") ASSUME_TAC THENL [ASM_MESON_TAC [martingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n a. a IN (FF:num->(A->bool)->bool) n
    ==> expectation (p:A prob_space) (\x. (X:num->A->real) (SUC n) x * indicator_fn a x) =
        expectation p (\x. X n x * indicator_fn a x)") ASSUME_TAC THENL [ASM_MESON_TAC [martingale], ALL_TAC] THEN INDUCT_TAC THENL [AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\ (tau:A->num) x > n}") THEN SUBGOAL_THEN (← q r"(A:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [EXPAND_TAC "A" THEN ASM_SIMP_TAC [STOPPING_TIME_GT_IN_FF], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_STOPPED_PROCESS THEN MAP_EVERY EXISTS_TAC [(← q r"FF:num->(A->bool)->bool"), (← q r"N:num")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
      expectation p (\x. stopped_process X tau n x + ((X (SUC n) x - X n x) * indicator_fn (A:A->bool) x))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN EXPAND_TAC "A" THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"stopped_process (X:num->A->real) (tau:A->num) n"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x")] EXPECTATION_ADD)) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) = &0") (fun th => REWRITE_TAC [th] THEN REAL_ARITH_TAC) THEN SUBGOAL_THEN (← q r"(\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =
      (\x. X (SUC n) x * indicator_fn A x - X n x * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. (X:num->A->real) (SUC n) x * indicator_fn (A:A->bool) x) /\
                 integrable p (\x. X n x * indicator_fn A x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_SUB] THEN REAL_ARITH_TAC])

  let SUBMARTINGALE_OPTIONAL_STOPPING_GE ← prove
    r"!p:A prob_space FF X tau N.
    submartingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (X 0) <= expectation p (stopped_process X tau n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable (p:A prob_space) ((X:num->A->real) k)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n a. a IN (FF:num->(A->bool)->bool) n
    ==> expectation (p:A prob_space) (\x. (X:num->A->real) n x * indicator_fn a x) <=
        expectation p (\x. X (SUC n) x * indicator_fn a x)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"stopped_process (X:num->A->real) (tau:A->num) 0 = X 0") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], REAL_ARITH_TAC], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)") THEN ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\ (tau:A->num) x > n}") THEN SUBGOAL_THEN (← q r"(A:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [EXPAND_TAC "A" THEN ASM_SIMP_TAC [STOPPING_TIME_GT_IN_FF], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_STOPPED_PROCESS THEN MAP_EVERY EXISTS_TAC [(← q r"FF:num->(A->bool)->bool"), (← q r"N:num")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
      expectation p (\x. stopped_process X tau n x + ((X (SUC n) x - X n x) * indicator_fn (A:A->bool) x))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN EXPAND_TAC "A" THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"stopped_process (X:num->A->real) (tau:A->num) n"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x")] EXPECTATION_ADD)) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"A:A->bool")])) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. (X:num->A->real) (SUC n) x * indicator_fn (A:A->bool) x) /\
                 integrable p (\x. X n x * indicator_fn A x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =
      expectation p (\x. X (SUC n) x * indicator_fn A x) -
      expectation p (\x. X n x * indicator_fn A x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =
       (\x. X (SUC n) x * indicator_fn A x - X n x * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_SUB], ASM_REAL_ARITH_TAC]])

  let SUPERMARTINGALE_OPTIONAL_STOPPING_LE ← prove
    r"!p:A prob_space FF X tau N.
    supermartingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (stopped_process X tau n) <= expectation p (X 0)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [supermartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [supermartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable (p:A prob_space) ((X:num->A->real) k)") ASSUME_TAC THENL [ASM_MESON_TAC [supermartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"stopping_time (p:A prob_space) FF (tau:A->num)") ASSUME_TAC THENL [ASM_MESON_TAC [bounded_stopping_time], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n a. a IN (FF:num->(A->bool)->bool) n
    ==> expectation (p:A prob_space) (\x. (X:num->A->real) (SUC n) x * indicator_fn a x) <=
        expectation p (\x. X n x * indicator_fn a x)") ASSUME_TAC THENL [ASM_MESON_TAC [supermartingale], ALL_TAC] THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"stopped_process (X:num->A->real) (tau:A->num) 0 = X 0") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_ZERO], REAL_ARITH_TAC], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)") THEN ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\ (tau:A->num) x > n}") THEN SUBGOAL_THEN (← q r"(A:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [EXPAND_TAC "A" THEN ASM_SIMP_TAC [STOPPING_TIME_GT_IN_FF], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) n)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_STOPPED_PROCESS THEN MAP_EVERY EXISTS_TAC [(← q r"FF:num->(A->bool)->bool"), (← q r"N:num")] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (stopped_process (X:num->A->real) (tau:A->num) (SUC n)) =
      expectation p (\x. stopped_process X tau n x + ((X (SUC n) x - X n x) * indicator_fn (A:A->bool) x))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real)"), (← q r"(tau:A->num)"), (← q r"n:num"), (← q r"x:A")] STOPPED_PROCESS_INCREMENT) THEN EXPAND_TAC "A" THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"stopped_process (X:num->A->real) (tau:A->num) n"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x")] EXPECTATION_ADD)) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"A:A->bool")])) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. (X:num->A->real) (SUC n) x * indicator_fn (A:A->bool) x) /\
                 integrable p (\x. X n x * indicator_fn A x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =
      expectation p (\x. X (SUC n) x * indicator_fn A x) -
      expectation p (\x. X n x * indicator_fn A x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. ((X:num->A->real) (SUC n) x - X n x) * indicator_fn (A:A->bool) x) =
       (\x. X (SUC n) x * indicator_fn A x - X n x * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_SUB], ASM_REAL_ARITH_TAC]])

  let SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE_GENERAL ← prove
    r"!p:A prob_space FF X tau N.
    simple_submartingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (X 0) <= expectation p (stopped_process X tau n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN MATCH_MP_TAC (← REWRITE_RULE [RIGHT_IMP_FORALL_THM, IMP_IMP] SUBMARTINGALE_OPTIONAL_STOPPING_GE) THEN MAP_EVERY EXISTS_TAC [(← q r"FF:num->(A->bool)->bool"), (← q r"N:num")] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_IMP_SUBMARTINGALE THEN ASM_REWRITE_TAC [])

  let SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE_GENERAL ← prove
    r"!p:A prob_space FF X tau N.
    simple_supermartingale p FF X /\ bounded_stopping_time p FF tau N
    ==> !n. expectation p (stopped_process X tau n) <= expectation p (X 0)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN MATCH_MP_TAC (← REWRITE_RULE [RIGHT_IMP_FORALL_THM, IMP_IMP] SUPERMARTINGALE_OPTIONAL_STOPPING_LE) THEN MAP_EVERY EXISTS_TAC [(← q r"FF:num->(A->bool)->bool"), (← q r"N:num")] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_IMP_SUPERMARTINGALE THEN ASM_REWRITE_TAC [])

  let MARTINGALE_TOWER ← prove
    r"!p:A prob_space FF X. martingale p FF X
    ==> !m n a. m <= n /\ a IN FF m
      ==> expectation p (\x. X n x * indicator_fn a x) =
          expectation p (\x. X m x * indicator_fn a x)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [martingale] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC) THENL [EXISTS_TAC (← q r"n - m:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"m:num <= m + k") THEN DISCH_THEN (fun (_ : thm) => ALL_TAC) THEN SPEC_TAC ((← q r"k:num"), (← q r"k:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES], REWRITE_TAC [ADD_CLAUSES] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN (FF:num->(A->bool)->bool) (m + k)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(a:A->bool) IN (FF:num->(A->bool)->bool) m") THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"m:num"), (← q r"m + k:num")])) THEN REWRITE_TAC [LE_ADD] THEN SET_TAC [], ASM_MESON_TAC []]])

  let SUBMARTINGALE_TOWER ← prove
    r"!p:A prob_space FF X. submartingale p FF X
    ==> !m n a. m <= n /\ a IN FF m
      ==> expectation p (\x. X m x * indicator_fn a x) <=
          expectation p (\x. X n x * indicator_fn a x)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [submartingale] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC) THENL [EXISTS_TAC (← q r"n - m:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"m:num <= m + k") THEN DISCH_THEN (fun (_ : thm) => ALL_TAC) THEN SPEC_TAC ((← q r"k:num"), (← q r"k:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES, REAL_LE_REFL], REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x. (X:num->A->real) (m + k) x * indicator_fn (a:A->bool) x)") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN (FF:num->(A->bool)->bool) (m + k)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(a:A->bool) IN (FF:num->(A->bool)->bool) m") THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"m:num"), (← q r"m + k:num")])) THEN REWRITE_TAC [LE_ADD] THEN SET_TAC [], ASM_MESON_TAC []]])

  let SUPERMARTINGALE_TOWER ← prove
    r"!p:A prob_space FF X. supermartingale p FF X
    ==> !m n a. m <= n /\ a IN FF m
      ==> expectation p (\x. X n x * indicator_fn a x) <=
          expectation p (\x. X m x * indicator_fn a x)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [supermartingale] THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?k. n = m + k:num") (CHOOSE_THEN SUBST_ALL_TAC) THENL [EXISTS_TAC (← q r"n - m:num") THEN ASM_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"m:num <= m + k") THEN DISCH_THEN (fun (_ : thm) => ALL_TAC) THEN SPEC_TAC ((← q r"k:num"), (← q r"k:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [ADD_CLAUSES, REAL_LE_REFL], REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x. (X:num->A->real) (m + k) x * indicator_fn (a:A->bool) x)") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN (FF:num->(A->bool)->bool) (m + k)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(a:A->bool) IN (FF:num->(A->bool)->bool) m") THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"m:num"), (← q r"m + k:num")])) THEN REWRITE_TAC [LE_ADD] THEN SET_TAC [], ASM_MESON_TAC []]])

  let MARTINGALE_TOWER_EQ ← prove
    r"!p:A prob_space FF X. martingale p FF X
    ==> !m n a. a IN FF (MIN m n)
      ==> expectation p (\x. X n x * indicator_fn a x) =
          expectation p (\x. X m x * indicator_fn a x)"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP MARTINGALE_TOWER)) THEN DISCH_TAC THEN DISJ_CASES_TAC (← SPECL [(← q r"m:num"), (← q r"n:num")] LE_CASES) THENL [SUBGOAL_THEN (← q r"MIN m n = m") SUBST_ALL_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m:num"), (← q r"n:num"), (← q r"a:A->bool")])) THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"MIN m n = n") SUBST_ALL_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"m:num"), (← q r"a:A->bool")])) THEN ASM_REWRITE_TAC []])

  let MARTINGALE_CHARACTERIZATION ← prove
    r"!p:A prob_space FF X.
    martingale p FF X <=>
    filtration p FF /\ adapted p FF X /\ (!n. integrable p (X n)) /\
    (!m n a. m <= n /\ a IN FF m
      ==> expectation p (\x. X n x * indicator_fn a x) =
          expectation p (\x. X m x * indicator_fn a x))"
    (REPEAT GEN_TAC THEN EQ_TAC THENL [DISCH_TAC THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (REWRITE_RULE [martingale])) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MARTINGALE_TOWER THEN ASM_REWRITE_TAC [], REWRITE_TAC [martingale] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"SUC n"), (← q r"a:A->bool")])) THEN ASM_REWRITE_TAC [LE, LE_REFL]])

  -- @@RETURN BEGIN
  return { SUPERMARTINGALE_EXPECTATION_DECREASING, MARTINGALE_EXPECTATION_CONST,
           MARTINGALE_CONST, RANDOM_VARIABLE_STOPPED_PROCESS, INTEGRABLE_STOPPED_PROCESS,
           DOOB_OPTIONAL_STOPPING, SUBMARTINGALE_OPTIONAL_STOPPING_GE,
           SUPERMARTINGALE_OPTIONAL_STOPPING_LE,
           SIMPLE_SUBMARTINGALE_OPTIONAL_STOPPING_GE_GENERAL,
           SIMPLE_SUPERMARTINGALE_OPTIONAL_STOPPING_LE_GENERAL, MARTINGALE_TOWER,
           SUBMARTINGALE_TOWER, SUPERMARTINGALE_TOWER, MARTINGALE_TOWER_EQ,
           MARTINGALE_CHARACTERIZATION }
  -- @@RETURN END

end HolProbability.Martingales

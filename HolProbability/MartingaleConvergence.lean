/- ========================================================================= -/
/- Martingale convergence, conditional expectation, Doob decomposition.    -/
/- ========================================================================= -/
/- File: HolProbability/MartingaleConvergence.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Probability/martingale_convergence.ml` (18bf208), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/prob/ml2lean.py (disclosed; the user agreed to a converter for Probability/,
  2026-12-20) and checked against the .ml (quotations and tokens) and by
  tools/probmartingaleconvergencediff; the rest is by hand.  Its `needs` closure is
  100/inclusion_exclusion.ml, Library/wo.ml, Library/card.ml, Library/binomial.ml, Library/frag.ml, Library/prime.ml, Library/grouptheory.ml, Library/products.ml, Library/floor.ml, Multivariate/misc.ml, Library/iter.ml, Multivariate/metric.ml, Multivariate/homology.ml, Library/matroids.ml, Multivariate/vectors.ml, Library/permutations.ml, Multivariate/determinants.ml, Multivariate/topology.ml, Multivariate/convex.ml, Multivariate/paths.ml, Multivariate/polytope.ml, Multivariate/degree.ml, Multivariate/derivatives.ml, Multivariate/integration.ml, Multivariate/measure.ml, Multivariate/complex_algebra.ml, Multivariate/complexes.ml, Multivariate/canal.ml, Multivariate/transcendentals.ml, Multivariate/realanalysis.ml, Probability/measure.ml, Probability/random_variables.ml, Probability/independence.ml, Probability/expectation.ml, Probability/martingales.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionProbability.MartingaleConvergence fills them).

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
import HolProbability.Martingales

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

namespace HolProbability.MartingaleConvergence

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ABSOLUTELY_CONTINUOUS_FROM_INTEGRAL ADD1 ADD_0 ADD_CLAUSES
   ALMOST_SURELY_CARRIER ALMOST_SURELY_COUNTABLE_INTER ALMOST_SURELY_INTER
   ALMOST_SURELY_SUBSET ARITH ARITH_EQ BETA_THM BOUNDED_NN_EXPECTATION_GE_SIMPLE
   COND_CLAUSES COND_ID CONTRAPOS_THM CONVERGENT_REAL_BOUNDED_MONOTONE
   COUNTABLE_AS_IMAGE COUNTABLE_EMPTY COUNTABLE_IMAGE COUNTABLE_RATIONAL
   COUNTABLE_SUBSET DE_MORGAN_THM DISJOINT DOMINATED_CONVERGENCE
   DOMINATED_CONVERGENCE_AE DOMINATED_IMP_UI DOOB_MAXIMAL_INEQUALITY
   DOOB_OPTIONAL_STOPPING ELEMENT_LE_SUP EMPTY_SUBSET EQ_IMP EQ_SYM_EQ EQ_TRANS
   ETA_AX EVENTUALLY_SEQUENTIALLY EVENTUALLY_TRUE EXISTS_IN_IMAGE
   EXPECTATION_ABS_BOUND EXPECTATION_ABS_LE EXPECTATION_ADD EXPECTATION_CMUL
   EXPECTATION_CONST EXPECTATION_EXT EXPECTATION_INDICATOR EXPECTATION_MONO
   EXPECTATION_NEG_INTEGRABLE EXPECTATION_POS EXPECTATION_SIMPLE_AGREE
   EXPECTATION_SUB EXPECTATION_TAIL_POS EXTENSION FATOU_EVENTS_LIMINF
   FILTRATION_MONO FINITE_IMAGE FINITE_INDUCT_STRONG FINITE_INTSEG FINITE_NUMSEG
   FINITE_SUBSET FLOOR FORALL_IN_GSPEC FORALL_IN_IMAGE FROM_INTER_NUMSEG FST
   FUN_EQ_THM GE HAS_LIMINF_SEQUENTIALLY HAS_LIMSUP_SEQUENTIALLY IMAGE_EQ_EMPTY
   IMP_CONJ IMP_IMP IN INDICATOR_FN_DISJOINT_UNION INDICATOR_FN_INTER INF
   INF_APPROACH INF_LE_ELEMENT INTEGRABLE_ABS INTEGRABLE_ADD INTEGRABLE_BOUNDED
   INTEGRABLE_CMUL INTEGRABLE_CMUL_ALT INTEGRABLE_CONST INTEGRABLE_DOMINATED
   INTEGRABLE_IMP_RANDOM_VARIABLE INTEGRABLE_INDICATOR INTEGRABLE_MAX
   INTEGRABLE_MAX_SUB_CONST INTEGRABLE_MIN INTEGRABLE_MUL_INDICATOR_FN
   INTEGRABLE_NEG INTEGRABLE_NEG_PART INTEGRABLE_POINTWISE_LIMIT_UI
   INTEGRABLE_POS_PART INTEGRABLE_SIMPLE INTEGRABLE_SUB INTEGRABLE_SUM
   INTEGRABLE_TAIL_VANISHES INTERS_IMAGE IN_DELETE IN_DIFF IN_ELIM_THM IN_FROM
   IN_IMAGE IN_INSERT IN_INTER IN_INTERS IN_NUMSEG IN_REAL_INTERVAL IN_SING
   IN_UNION IN_UNIONS IN_UNIV IS_REALINTERVAL_UNIV KRONECKER_LEMMA LE
   LEFT_IMP_EXISTS_THM LE_0 LE_ADD LE_REFL LE_TRANS LIMINF_EXISTS : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (LIMSUP_EVENTS_ALT LIMSUP_EXISTS LT LT_0 MARKOV_INEQUALITY_SIMPLE
   MARTINGALE_IMP_SUBMARTINGALE MARTINGALE_TOWER MAX_ABS_SUB_TRIANGLE
   MEASURABLE_WRT_CONST MEASURABLE_WRT_EQ_ON_CARRIER MEASURABLE_WRT_EVENTS
   MEASURABLE_WRT_GE MEASURABLE_WRT_IMP_RV MEASURABLE_WRT_MONO MEMBER_NOT_EMPTY
   MIN MONO_EXISTS MONO_FORALL MONO_IMP MULT_CLAUSES
   NN_EXPECTATION_LE_FROM_SIMPLE NN_EXPECTATION_MONO
   NONNEG_SIMPLE_FN_APPROX_CONVERGES NONNEG_SIMPLE_FN_APPROX_LE
   NONNEG_SIMPLE_FN_APPROX_MONO NONNEG_SIMPLE_FN_APPROX_NONNEG
   NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV NOT_EXISTS_THM NOT_FORALL_THM NOT_IMP
   NOT_IN_EMPTY NOT_LE NULL_EVENT_COUNTABLE_UNION NULL_EVENT_EMPTY
   NULL_EVENT_UNION NUMPAIR_DEST NUM_COUNTABLE OPEN_HALFLINE_AS_UNION
   PROB_ADDITIVE PROB_CARRIER_IN_EVENTS PROB_CARRIER_NONEMPTY
   PROB_COMPL_IN_EVENTS PROB_CONTINUITY_FROM_BELOW
   PROB_COUNTABLE_INTERS_IN_EVENTS PROB_COUNTABLE_UNION_IN_EVENTS
   PROB_COUNTABLY_ADDITIVE PROB_DIFF_IN_EVENTS PROB_EMPTY PROB_EMPTY_IN_EVENTS
   PROB_EVENT_SUBSET PROB_INDEXED_INTER_IN_EVENTS PROB_INDEXED_UNION_IN_EVENTS
   PROB_INTER_IN_EVENTS PROB_MONO PROB_POSITIVE PROB_SPACE
   PROB_SPACE_SIGMA_ALGEBRA PROB_UNION_IN_EVENTS RADON_NIKODYM
   RANDOM_VARIABLE_ABS RANDOM_VARIABLE_ADD RANDOM_VARIABLE_CMUL
   RANDOM_VARIABLE_CONST RANDOM_VARIABLE_INF_SEQ RANDOM_VARIABLE_LEVEL_SET
   RANDOM_VARIABLE_MAX RANDOM_VARIABLE_MIN RANDOM_VARIABLE_MUL
   RANDOM_VARIABLE_NEG RANDOM_VARIABLE_POINTWISE_LIMIT RANDOM_VARIABLE_POW
   RANDOM_VARIABLE_SQUARE RANDOM_VARIABLE_SUB RANDOM_VARIABLE_SUM
   RATIONAL_APPROXIMATION RATIONAL_BETWEEN RATIONAL_NEG RATIONAL_NUM REALLIM_ABS
   REALLIM_ADD REALLIM_CONST REALLIM_EVENTUALLY REALLIM_LBOUND REALLIM_LE
   REALLIM_LMUL REALLIM_MIN REALLIM_MUL REALLIM_NEG REALLIM_NULL
   REALLIM_NULL_ABS REALLIM_NULL_COMPARISON REALLIM_POWN
   REALLIM_REAL_CONTINUOUS_FUNCTION REALLIM_SEQUENTIALLY REALLIM_SUB
   REALLIM_TRANSFORM_EVENTUALLY REALLIM_UBOUND REALLIM_UNIQUE REAL_ABS_1
   REAL_ABS_ABS REAL_ABS_BOUNDS REAL_ABS_DIV REAL_ABS_INV REAL_ABS_MUL
   REAL_ABS_NEG REAL_ABS_NUM REAL_ABS_POS REAL_ABS_POW REAL_ADD_ASSOC
   REAL_ADD_LDISTRIB REAL_ADD_LID REAL_ADD_RDISTRIB REAL_ADD_RID REAL_ARCH
   REAL_ARCH_INV REAL_ARCH_LT REAL_ARCH_POW2 REAL_ARCH_SIMPLE REAL_BOUNDED_POS
   REAL_CONTINUOUS_ABS REAL_CONTINUOUS_AT_ID : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms3 where
  (REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT REAL_CONVERGENT_IMP_BOUNDED
   REAL_CONVEX_ON_CONTINUOUS REAL_CONVEX_ON_EXP REAL_CONVEX_ON_LEFT_SECANT_MUL
   REAL_CONVEX_ON_SECOND_DERIVATIVE REAL_DIV_1 REAL_DIV_RMUL REAL_FLOOR_LE
   REAL_HALF REAL_INV_1 REAL_INV_INV REAL_INV_LE_1 REAL_INV_MUL REAL_INV_POW
   REAL_LET_TRANS REAL_LE_ADD REAL_LE_ADD2 REAL_LE_ANTISYM REAL_LE_DIV
   REAL_LE_FLOOR REAL_LE_INV REAL_LE_INV2 REAL_LE_INV_EQ REAL_LE_LDIV_EQ
   REAL_LE_LINV REAL_LE_LMUL REAL_LE_LMUL_EQ REAL_LE_MUL REAL_LE_MUL2
   REAL_LE_NEG2 REAL_LE_POW_2 REAL_LE_RADD REAL_LE_RDIV_EQ REAL_LE_REFL
   REAL_LE_RMUL REAL_LE_RSQRT REAL_LE_SQUARE REAL_LE_TRANS REAL_LIMINF_UBOUND
   REAL_LTE_TRANS REAL_LT_01 REAL_LT_IMP_LE REAL_LT_INV REAL_LT_INV_EQ
   REAL_LT_LDIV_EQ REAL_LT_LE REAL_LT_LMUL REAL_LT_MUL REAL_LT_RDIV_EQ
   REAL_LT_RMUL REAL_LT_TRANS REAL_MAX_GE REAL_MAX_LE REAL_MUL_AC REAL_MUL_ASSOC
   REAL_MUL_LID REAL_MUL_LINV REAL_MUL_LNEG REAL_MUL_LZERO REAL_MUL_RID
   REAL_MUL_RINV REAL_MUL_RZERO REAL_MUL_SYM REAL_NEG_0 REAL_NEG_NEG REAL_NOT_LE
   REAL_NOT_LT REAL_OF_NUM_ADD REAL_OF_NUM_EQ REAL_OF_NUM_LE REAL_OF_NUM_LT
   REAL_OF_NUM_MUL REAL_OF_NUM_SUB REAL_OF_NUM_SUC REAL_OPEN_UNIV REAL_POS
   REAL_POW2_ABS REAL_POW_1 REAL_POW_1_LE REAL_POW_2 REAL_POW_DIV REAL_POW_INV
   REAL_POW_LE REAL_POW_LE2 REAL_POW_LE_1 REAL_POW_LT REAL_POW_MUL REAL_POW_NEG
   REAL_POW_NZ REAL_RSQRT_LE REAL_SEGMENT_INTERVAL REAL_SUB_LDISTRIB REAL_SUB_LE
   REAL_SUB_REFL REAL_SUB_RZERO REAL_SUMMABLE_COMPARISON REAL_SUP_LE
   REAL_SUP_LE_SUBSET REAL_SUP_UNIQUE RIGHT_FORALL_IMP_THM RIGHT_IMP_FORALL_THM
   RUNNING_MAX_EXCEEDS_IN_FILTRATION RV_LEVEL_GE_IN_EVENTS RV_PREIMAGE_GE
   SET_INTEGRAL_ZERO_ON_NULL SIGMA_ALGEBRA_CARRIER SIGMA_ALGEBRA_COMPL
   SIGMA_ALGEBRA_DIFF SIGMA_ALGEBRA_EMPTY SIGMA_ALGEBRA_INTER
   SIGMA_ALGEBRA_INTERS_COUNTABLE SIGMA_ALGEBRA_INTERS_FINITE
   SIGMA_ALGEBRA_SUBSET SIGMA_ALGEBRA_UNION SIGMA_ALGEBRA_UNIONS_FINITE
   SIGMA_ALGEBRA_UNION_COUNTABLE SIMPLE_EXPECTATION_ABS_LE
   SIMPLE_EXPECTATION_ADD SIMPLE_EXPECTATION_CMUL SIMPLE_EXPECTATION_CONST : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms4 where
  (SIMPLE_EXPECTATION_EXT SIMPLE_EXPECTATION_INDICATOR SIMPLE_EXPECTATION_MONO
   SIMPLE_EXPECTATION_POS SIMPLE_EXPECTATION_SUB SIMPLE_EXPECTATION_SUM_FINITE
   SIMPLE_IMAGE SIMPLE_MCT_NN_EXPECTATION SIMPLE_RV_ABS SIMPLE_RV_ADD
   SIMPLE_RV_BOUNDED SIMPLE_RV_CMUL SIMPLE_RV_CONST SIMPLE_RV_EXT
   SIMPLE_RV_GE_EVENT SIMPLE_RV_INDICATOR SIMPLE_RV_MUL SIMPLE_RV_NEG
   SIMPLE_RV_SQUARE SIMPLE_RV_SUB SIMPLE_RV_WRT_IMP_SIMPLE_RV
   SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING SKOLEM_THM SND
   SUBMARTINGALE_OPTIONAL_STOPPING_GE SUBSET SUBSET_ANTISYM SUBSET_REFL
   SUBSET_TRANS SUBSET_UNIV SUB_0 SUB_SIGMA_ALGEBRA_CARRIER_IN
   SUB_SIGMA_ALGEBRA_COMPL SUB_SIGMA_ALGEBRA_DIFF SUB_SIGMA_ALGEBRA_INTER
   SUB_SIGMA_ALGEBRA_IN_EVENTS SUB_SIGMA_ALGEBRA_UNION SUM_ABS_LE SUM_ABS_NUMSEG
   SUM_ADD_SPLIT SUM_CLAUSES SUM_CLAUSES_LEFT SUM_CLAUSES_NUMSEG
   SUM_CONST_NUMSEG SUM_DELETE SUM_DELTA SUM_EQ SUM_EQ_0 SUM_EQ_0_NUMSEG
   SUM_EQ_NUMSEG SUM_LE_NUMSEG SUM_LMUL SUM_NEG SUM_OFFSET SUM_POS_LE_NUMSEG
   SUM_RMUL SUM_SING_NUMSEG SUM_SUBSET_SIMPLE SUM_SUB_NUMSEG SUM_UNION
   SUPERMARTINGALE_OPTIONAL_STOPPING_LE SUP_FINITE TRANSITIVE_STEPWISE_LE
   TRIVIAL_LIMIT_SEQUENTIALLY UI_IMP_L1_BOUNDED UI_POINTWISE_L1 UNIONS_0
   UNIONS_IMAGE UNIONS_INSERT UNION_SUBSET VARIANCE_ALT absolutely_continuous
   adapted almost_surely backward_martingale bounded_stopping_time
   decreasing_filtration expectation filtration indicator_fn integrable
   liminf_events martingale measurable_wrt nonneg_simple_fn_approx null_event
   num_CASES num_WF num_WOP prob prob_carrier prob_events prob_space_tybij
   random_variable real_abs real_bounded real_div real_ge real_gt real_max
   real_min real_pow real_sub real_summable real_sums reallim running_max
   sigma_algebra signed_measure simple_adapted simple_backward_martingale
   simple_expectation simple_rv simple_rv_wrt simple_submartingale
   stopped_process stopping_time sub_sigma_algebra submartingale supermartingale
   uniformly_integrable : thm)
  deriving Inhabited

/-- What martingale_convergence.ml uses from Session besides theorems. -/
structure MartingaleConvergenceDeps where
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
  CONTR_TAC : thm → tactic  -- tactics.ml; not in HolMath/Base.lean
  REAL_RING : term → ExceptT String IO thm
  REAL_DIFF_TAC : tactic
  core1 : CoreThms1
  core2 : CoreThms2
  core3 : CoreThms3
  core4 : CoreThms4

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 18 to 715                  -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence01 where
  -- @@FIELDS
  pos_part : thm
  POS_PART_POS : thm
  POS_PART_NONNEG : thm
  POS_PART_NEG : thm
  POS_PART_LE_IFF : thm
  upcrossing_phase : thm
  upcrossing_count : thm
  downcrossing_phase : thm
  downcrossing_count : thm
  num_upcrossings : thm
  UPCROSSING_COUNT_MONO : thm
  UPCROSSING_COUNT_INCREASING : thm
  UPCROSSING_PHASE_BINARY : thm
  UPCROSSING_PHASE_SUC_1 : thm
  UPCROSSING_PHASE_SUC_0 : thm
  upcrossing_bet : thm
  bet_gain : thm
  UPCROSSING_BOUND_INVARIANT : thm
  UPCROSSING_BOUND : thm
  not_bet_gain : thm
  BET_GAIN_DECOMPOSITION : thm
  UPCROSSING_PHASE_SHIFT : thm
  UPCROSSING_COUNT_SHIFT : thm
  UPCROSSING_INEQUALITY_POINTWISE : thm
  SIMPLE_RV_POS_PART : thm
  SIMPLE_RV_POS_PART_SUB : thm
  SIMPLE_SUBMARTINGALE_SUB_CONST_STEP : thm
  POS_PART_INDICATOR_FORM : thm
  SIMPLE_SUBMARTINGALE_POS_PART_STEP : thm
  MEASURABLE_WRT_LT : thm
  UPCROSSING_PHASE_SET_IN_FILTRATION : thm
  SIMPLE_RV_NOT_BET_INDICATOR : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence01 [HolBase] (D : MartingaleConvergenceDeps) :
    ExceptT String IO MartingaleConvergence01 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, define, new_definition, .. } := D
  let { ADD_CLAUSES, ARITH_EQ, COND_CLAUSES, ETA_AX, EXTENSION, FUN_EQ_THM, IN_DIFF,
        IN_ELIM_THM, IN_INTER, IN_UNION, LE_REFL, .. } := D.core1
  let { MEASURABLE_WRT_GE, REAL_ADD_LID, REAL_ADD_RID, .. } := D.core2
  let { REAL_LE_MUL, REAL_LE_TRANS, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LZERO,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_NOT_LE, REAL_NOT_LT, REAL_OF_NUM_ADD,
        REAL_SUB_RZERO, SIGMA_ALGEBRA_COMPL, SIGMA_ALGEBRA_INTER, SIGMA_ALGEBRA_UNION, .. } := D.core3
  let { SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_MONO, SIMPLE_EXPECTATION_SUB,
        SIMPLE_RV_ABS, SIMPLE_RV_ADD, SIMPLE_RV_CMUL, SIMPLE_RV_CONST, SIMPLE_RV_EXT,
        SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL, SIMPLE_RV_SUB, SUBSET,
        TRANSITIVE_STEPWISE_LE, adapted, filtration, indicator_fn, measurable_wrt,
        real_ge, simple_adapted, simple_submartingale, sub_sigma_algebra, .. } := D.core4
  -- @@SCOPE END

  let pos_part ← new_definition
    r"pos_part (x:real) = real_max x (&0)"

  let POS_PART_POS ← prove
    r"!x. &0 <= pos_part x"
    (REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC)

  let POS_PART_NONNEG ← prove
    r"!x. &0 <= x ==> pos_part x = x"
    (REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC)

  let POS_PART_NEG ← prove
    r"!x. x <= &0 ==> pos_part x = &0"
    (REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC)

  let POS_PART_LE_IFF ← prove
    r"!x y. pos_part x <= y <=> x <= y /\ &0 <= y"
    (REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC)

  let upcrossing_phase ← define
    r"(upcrossing_phase (f:num->real) a b 0 = (if f 0 <= a then 1 else 0)) /\
   (upcrossing_phase f a b (SUC k) =
      if upcrossing_phase f a b k = 0 then
        (if f (SUC k) <= a then 1 else 0)
      else
        (if f (SUC k) >= b then 0 else 1))"

  let upcrossing_count ← define
    r"(upcrossing_count (f:num->real) a b 0 = 0) /\
   (upcrossing_count f a b (SUC k) =
      upcrossing_count f a b k +
      (if upcrossing_phase f a b k = 1 /\ f (SUC k) >= b then 1 else 0))"

  let downcrossing_phase ← define
    r"(downcrossing_phase (f:num->real) a b 0 = (if f 0 >= b then 1 else 0)) /\
   (downcrossing_phase f a b (SUC k) =
      if downcrossing_phase f a b k = 0 then
        (if f (SUC k) >= b then 1 else 0)
      else
        (if f (SUC k) <= a then 0 else 1))"

  let downcrossing_count ← define
    r"(downcrossing_count (f:num->real) a b 0 = 0) /\
   (downcrossing_count f a b (SUC k) =
      downcrossing_count f a b k +
      (if downcrossing_phase f a b k = 1 /\ f (SUC k) <= a then 1 else 0))"

  let num_upcrossings ← new_definition
    r"num_upcrossings (X:num->A->real) a b n (x:A) =
   upcrossing_count (\k. X k x) a b n"

  let UPCROSSING_COUNT_MONO ← prove
    r"!f a b n. upcrossing_count f a b n <= upcrossing_count f a b (SUC n)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [upcrossing_count] THEN ARITH_TAC)

  let UPCROSSING_COUNT_INCREASING ← prove
    r"!f a b m n. m <= n ==> upcrossing_count f a b m <= upcrossing_count f a b n"
    (REPEAT GEN_TAC THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN SPEC_TAC ((← q r"m:num"), (← q r"m:num")) THEN MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN REWRITE_TAC [LE_REFL] THEN CONJ_TAC THENL [ARITH_TAC, GEN_TAC THEN REWRITE_TAC [upcrossing_count] THEN ARITH_TAC])

  let UPCROSSING_PHASE_BINARY ← prove
    r"!f a b n. upcrossing_phase f a b n = 0 \/ upcrossing_phase f a b n = 1"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC [upcrossing_phase] THEN REPEAT COND_CASES_TAC THEN REWRITE_TAC [] THEN ARITH_TAC)

  let UPCROSSING_PHASE_SUC_1 ← prove
    r"!f:num->real a b n.
     upcrossing_phase f a b (SUC n) = 1 <=>
     (upcrossing_phase f a b n = 0 /\ f (SUC n) <= a) \/
     (upcrossing_phase f a b n = 1 /\ f (SUC n) < b)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [upcrossing_phase] THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] UPCROSSING_PHASE_BINARY) THEN DISCH_THEN (DISJ_CASES_THEN SUBST_ALL_TAC) THENL [REWRITE_TAC [ARITH_EQ] THEN REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [ARITH_EQ], REWRITE_TAC [ARITH_EQ] THEN REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [ARITH_EQ] THEN ASM_MESON_TAC [real_ge, REAL_NOT_LE, REAL_NOT_LT]])

  let UPCROSSING_PHASE_SUC_0 ← prove
    r"!f:num->real a b n.
     upcrossing_phase f a b (SUC n) = 0 <=>
     (upcrossing_phase f a b n = 0 /\ ~(f (SUC n) <= a)) \/
     (upcrossing_phase f a b n = 1 /\ f (SUC n) >= b)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [upcrossing_phase] THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] UPCROSSING_PHASE_BINARY) THEN DISCH_THEN (DISJ_CASES_THEN SUBST_ALL_TAC) THENL [REWRITE_TAC [ARITH_EQ] THEN REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [ARITH_EQ], REWRITE_TAC [ARITH_EQ] THEN REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [ARITH_EQ]])

  let upcrossing_bet ← new_definition
    r"upcrossing_bet (X:num->A->real) a b k (x:A) =
   if upcrossing_phase (\n. X n x) a b k = 1 then &1 else &0"

  let bet_gain ← define
    r"(bet_gain (f:num->real) a b 0 = &0) /\
   (bet_gain f a b (SUC n) = bet_gain f a b n +
    (if upcrossing_phase f a b n = 1 then &1 else &0) * (f (SUC n) - f n))"

  let UPCROSSING_BOUND_INVARIANT ← prove
    r"!f:num->real b n.
    &0 < b /\ (!k. &0 <= f k)
    ==> b * &(upcrossing_count f (&0) b n) <=
        bet_gain f (&0) b n -
        f n * (if upcrossing_phase f (&0) b n = 1 then &1 else &0)"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_count, bet_gain] THEN STRIP_TAC THEN REWRITE_TAC [REAL_MUL_RZERO] THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"(&0):real"), (← q r"b:real"), (← q r"0")] UPCROSSING_PHASE_BINARY) THEN DISCH_THEN DISJ_CASES_TAC THENL [ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN SUBGOAL_THEN (← q r"(f:num->real) 0 = &0") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(f:num->real) 0 <= &0") MP_TAC THENL [UNDISCH_TAC (← q r"upcrossing_phase f (&0) b 0 = 1") THEN REWRITE_TAC [upcrossing_phase] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN REAL_ARITH_TAC], REAL_ARITH_TAC]], STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_imp z2))))) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"(&0):real"), (← q r"b:real"), (← q r"n:num")] UPCROSSING_PHASE_BINARY) THEN DISCH_THEN DISJ_CASES_TAC THENL [REWRITE_TAC [upcrossing_count, bet_gain] THEN ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_ADD_RID, REAL_ADD_LID, REAL_SUB_RZERO, ADD_CLAUSES] THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"(&0):real"), (← q r"b:real"), (← q r"SUC n")] UPCROSSING_PHASE_BINARY) THEN DISCH_THEN DISJ_CASES_TAC THENL [ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_SUB_RZERO] THEN ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN SUBGOAL_THEN (← q r"(f:num->real) (SUC n) = &0") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(f:num->real) (SUC n) <= &0") MP_TAC THENL [UNDISCH_TAC (← q r"upcrossing_phase f (&0) b (SUC n) = 1") THEN REWRITE_TAC [upcrossing_phase] THEN ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"SUC n"))) THEN REAL_ARITH_TAC], REWRITE_TAC [REAL_MUL_LZERO, REAL_SUB_RZERO] THEN ASM_REAL_ARITH_TAC]], REWRITE_TAC [upcrossing_count, bet_gain] THEN ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN REWRITE_TAC [REAL_MUL_LID] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"(f:num->real) (SUC n) >= b") THENL [ASM_REWRITE_TAC [COND_CLAUSES] THEN SUBGOAL_THEN (← q r"upcrossing_phase f (&0) b (SUC n) = 0") ASSUME_TAC THENL [REWRITE_TAC [upcrossing_phase] THEN ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES], ALL_TAC] THEN ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_SUB_RZERO] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD)] THEN ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC [COND_CLAUSES] THEN SUBGOAL_THEN (← q r"upcrossing_phase f (&0) b (SUC n) = 1") ASSUME_TAC THENL [REWRITE_TAC [upcrossing_phase] THEN ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES], ALL_TAC] THEN ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN REWRITE_TAC [REAL_MUL_LID, ADD_CLAUSES] THEN ASM_REAL_ARITH_TAC]]])

  let UPCROSSING_BOUND ← prove
    r"!f:num->real b n.
    &0 < b /\ (!k. &0 <= f k)
    ==> b * &(upcrossing_count f (&0) b n) <= bet_gain f (&0) b n"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"b:real"), (← q r"n:num")] UPCROSSING_BOUND_INVARIANT) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&0 <= f n * (if upcrossing_phase f (&0) b n = 1
                              then &1 else &0)") MP_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, REAL_ARITH_TAC])

  let not_bet_gain ← define
    r"(not_bet_gain (f:num->real) a b 0 = &0) /\
   (not_bet_gain f a b (SUC n) = not_bet_gain f a b n +
    (if upcrossing_phase f a b n = 0 then &1 else &0) * (f (SUC n) - f n))"

  let BET_GAIN_DECOMPOSITION ← prove
    r"!f:num->real a b n.
    bet_gain f a b n + not_bet_gain f a b n = f n - f 0"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [bet_gain, not_bet_gain] THEN REAL_ARITH_TAC, REWRITE_TAC [bet_gain, not_bet_gain] THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] UPCROSSING_PHASE_BINARY) THEN DISCH_THEN DISJ_CASES_TAC THENL [ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC [ARITH_EQ, COND_CLAUSES] THEN REWRITE_TAC [REAL_MUL_LID, REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC]])

  let UPCROSSING_PHASE_SHIFT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a < b ==> (real_max (x - a) (&0) >= b - a <=> x >= b)")
    let r2 ← REAL_ARITH (← q r"real_max (x - a) (&0) <= &0 <=> x <= a")
    let r3 ← REAL_ARITH (← q r"real_max (x - a) (&0) <= &0 <=> x <= a")
    prove
      r"!f:num->real a b n. a < b ==>
      upcrossing_phase f a b n =
      upcrossing_phase (\k. pos_part (f k - a)) (&0) (b - a) n"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_phase, pos_part] THEN REWRITE_TAC [r3], REWRITE_TAC [upcrossing_phase] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [pos_part] THEN ASM_SIMP_TAC [r2, r1]])

  let UPCROSSING_COUNT_SHIFT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a < b ==> (real_max (x - a) (&0) >= b - a <=> x >= b)")
    prove
      r"!f:num->real a b n. a < b ==>
      upcrossing_count f a b n =
      upcrossing_count (\k. pos_part (f k - a)) (&0) (b - a) n"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_count], REWRITE_TAC [upcrossing_count] THEN ASM_REWRITE_TAC [] THEN AP_TERM_TAC THEN FIRST_ASSUM (fun th => tactic_of do pure (REWRITE_TAC [(← MATCH_MP UPCROSSING_PHASE_SHIFT th)])) THEN REWRITE_TAC [pos_part] THEN ASM_SIMP_TAC [r1]])

  let UPCROSSING_INEQUALITY_POINTWISE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a < b ==> &0 < b - a")
    prove
      r"!f:num->real a b n. a < b ==>
      (b - a) * &(upcrossing_count f a b n) <=
      bet_gain (\k. pos_part (f k - a)) (&0) (b - a) n"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"upcrossing_count (f:num->real) a b n =
      upcrossing_count (\k. pos_part (f k - a)) (&0) (b - a) n") SUBST1_TAC THENL [ASM_SIMP_TAC [UPCROSSING_COUNT_SHIFT], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"\k. pos_part((f:num->real) k - a)"), (← q r"b - a:real"), (← q r"n:num")] UPCROSSING_BOUND) THEN REWRITE_TAC [POS_PART_POS] THEN ASM_SIMP_TAC [r1])

  let SIMPLE_RV_POS_PART ← prove
    r"!p:A prob_space X.
     simple_rv p X ==> simple_rv p (\x. pos_part (X x))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. pos_part ((X:A->real) x)) =
                (\x. inv(&2) * (X x + abs(X x)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, pos_part] THEN REAL_ARITH_TAC, MATCH_MP_TAC SIMPLE_RV_CMUL THEN MATCH_MP_TAC SIMPLE_RV_ADD THEN ASM_SIMP_TAC [SIMPLE_RV_ABS]])

  let SIMPLE_RV_POS_PART_SUB ← prove
    r"!p:A prob_space X a.
     simple_rv p X ==> simple_rv p (\x. pos_part (X x - a))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_RV_POS_PART THEN MATCH_MP_TAC SIMPLE_RV_SUB THEN ASM_SIMP_TAC [SIMPLE_RV_CONST])

  let SIMPLE_SUBMARTINGALE_SUB_CONST_STEP ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) (c:real).
     simple_submartingale p FF X ==>
     !(n:num) (s:A->bool). s IN FF n ==>
       simple_expectation p (\x. (X n x - c) * indicator_fn s x) <=
       simple_expectation p (\x. (X (SUC n) x - c) * indicator_fn s x)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!k. simple_rv (p:A prob_space) ((X:num->A->real) k)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"(s:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x. ((X:num->A->real) n x - c) * indicator_fn (s:A->bool) x) =
     simple_expectation p
       (\x. X n x * indicator_fn s x - c * indicator_fn s x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x. ((X:num->A->real) (SUC n) x - c) * indicator_fn (s:A->bool) x) =
     simple_expectation p
       (\x. X (SUC n) x * indicator_fn s x - c * indicator_fn s x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x. (X:num->A->real) n x *
    indicator_fn (s:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x. (X:num->A->real) (SUC n) x *
    indicator_fn (s:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (\x. c * indicator_fn (s:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_CMUL THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x. (X:num->A->real) n x * indicator_fn (s:A->bool) x -
            c * indicator_fn s x) =
     simple_expectation p (\x. X n x * indicator_fn s x) -
     simple_expectation p (\x. c * indicator_fn s x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x. (X:num->A->real) (SUC n) x * indicator_fn (s:A->bool) x -
            c * indicator_fn s x) =
     simple_expectation p (\x. X (SUC n) x * indicator_fn s x) -
     simple_expectation p (\x. c * indicator_fn s x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
    (\x. (X:num->A->real) n x * indicator_fn (s:A->bool) x) <=
    simple_expectation p (\x. X (SUC n) x * indicator_fn s x)") MP_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN REAL_ARITH_TAC)

  let POS_PART_INDICATOR_FORM ← prove
    r"!y a. pos_part(y - a) = (y - a) * (if a <= y then &1 else &0)"
    (REPEAT GEN_TAC THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN MATCH_MP_TAC POS_PART_NONNEG THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_RZERO] THEN MATCH_MP_TAC POS_PART_NEG THEN ASM_REAL_ARITH_TAC])

  let SIMPLE_SUBMARTINGALE_POS_PART_STEP ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) (a:real).
     simple_submartingale p FF X ==>
     !(n:num) (s:A->bool). s IN FF n ==>
       simple_expectation p (\x. pos_part (X n x - a) * indicator_fn s x) <=
       simple_expectation p (\x. pos_part (X (SUC n) x - a) * indicator_fn s x)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!k. simple_rv (p:A prob_space) ((X:num->A->real) k)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_algebra ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"(s:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) n) (X n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted, adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:num->A->real) n x >= a} IN
     (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_GE THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(s:A->bool) INTER
     {x:A | x IN prob_carrier p /\ (X:num->A->real) n x >= a} IN
     (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(s:A->bool) INTER
     {x:A | x IN prob_carrier p /\ (X:num->A->real) n x >= a} IN
     prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (indicator_fn ((s:A->bool) INTER
     {x:A | x IN prob_carrier p /\ (X:num->A->real) n x >= a}))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (indicator_fn (s:A->bool))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"s_plus = (s:A->bool) INTER
    {x:A | x IN prob_carrier p /\ (X:num->A->real) n x >= a}") THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x. pos_part ((X:num->A->real) n x - a) * indicator_fn s x) =
     simple_expectation p
       (\x. (X n x - a) * indicator_fn (s_plus:A->bool) x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [POS_PART_INDICATOR_FORM, (← GSYM REAL_MUL_ASSOC)] THEN AP_TERM_TAC THEN EXPAND_TAC "s_plus" THEN REWRITE_TAC [indicator_fn, IN_INTER, IN_ELIM_THM, real_ge] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_MUL_LID, REAL_MUL_LZERO], ALL_TAC] THEN SUBGOAL_THEN (← q r"(s_plus:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [EXPAND_TAC "s_plus" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(s_plus:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (indicator_fn (s_plus:A->bool))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x. ((X:num->A->real) (SUC n) x - a) *
         indicator_fn (s_plus:A->bool) x)") THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"a:real"), (← q r"n:num"), (← q r"s_plus:A->bool")] (← MATCH_MP SIMPLE_SUBMARTINGALE_SUB_CONST_STEP (← ASSUME (← q r"simple_submartingale (p:A prob_space)
         (FF:num->(A->bool)->bool) (X:num->A->real)")))) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST], ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_POS_PART_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "s_plus" THEN REWRITE_TAC [indicator_fn, IN_INTER, IN_ELIM_THM, real_ge] THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"(x:A) IN s") THENL [ASM_REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO] THEN ASM_CASES_TAC (← q r"a <= (X:num->A->real) n x") THEN ASM_REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO] THEN REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO] THEN REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC]])

  let MEASURABLE_WRT_LT ← prove
    r"!p:A prob_space G (X:A->real) b.
     sub_sigma_algebra p G /\ measurable_wrt p G X
     ==> {x | x IN prob_carrier p /\ X x < b} IN G"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS (G:(A->bool)->bool) = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ X x < b} =
     UNIONS G DIFF {x | x IN prob_carrier p /\ X x >= b}") SUBST1_TAC THENL [ASM_REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM, real_ge] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier (p:A prob_space)") THEN ASM_REWRITE_TAC [REAL_NOT_LE], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_GE THEN ASM_REWRITE_TAC [])

  let UPCROSSING_PHASE_SET_IN_FILTRATION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"n <= SUC n")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b.
       filtration p FF /\ adapted p FF X ==>
       !n. {x | x IN prob_carrier p /\
                upcrossing_phase (\k. X k x) a b n = 1} IN FF n /\
           {x | x IN prob_carrier p /\
                upcrossing_phase (\k. X k x) a b n = 0} IN FF n"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_phase] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
                (if (X:num->A->real) 0 x <= a then 1 else 0) = 1} =
         {x | x IN prob_carrier p /\ X 0 x <= a}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ALL_TAC] THEN MP_TAC (← REWRITE_RULE [adapted] (← ASSUME (← q r"adapted (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)"))) THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"0"))) THEN DISCH_THEN MATCH_ACCEPT_TAC, SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space)
        ((FF:num->(A->bool)->bool) 0)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_algebra ((FF:num->(A->bool)->bool) 0)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
                (if (X:num->A->real) 0 x <= a then 1 else 0) = 0} =
         UNIONS ((FF:num->(A->bool)->bool) 0) DIFF
           {x | x IN prob_carrier p /\ X 0 x <= a}") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"UNIONS ((FF:num->(A->bool)->bool) 0) =
         prob_carrier (p:A prob_space)") SUBST1_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier (p:A prob_space)") THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MP_TAC (← REWRITE_RULE [adapted] (← ASSUME (← q r"adapted (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)"))) THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"0"))) THEN DISCH_THEN MATCH_ACCEPT_TAC], FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space)
       ((FF:num->(A->bool)->bool) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_algebra ((FF:num->(A->bool)->bool) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, r1], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
               upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1} IN
        FF (SUC n)") ASSUME_TAC THENL [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
               upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0} IN
        FF (SUC n)") ASSUME_TAC THENL [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space)
       ((FF:num->(A->bool)->bool) (SUC n)) ((X:num->A->real) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:num->A->real) (SUC n) x <= a} IN
        FF (SUC n)") ASSUME_TAC THENL [MP_TAC (← REWRITE_RULE [measurable_wrt] (← ASSUME (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) (SUC n))
                ((X:num->A->real) (SUC n))"))) THEN DISCH_THEN MATCH_ACCEPT_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:num->A->real) (SUC n) x >= b} IN
        FF (SUC n)") ASSUME_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_GE THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:num->A->real) (SUC n) x < b} IN
        FF (SUC n)") ASSUME_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_LT THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ ~((X:num->A->real) (SUC n) x <= a)} IN
        FF (SUC n)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ ~((X:num->A->real) (SUC n) x <= a)} =
         UNIONS ((FF:num->(A->bool)->bool) (SUC n)) DIFF
           {x | x IN prob_carrier p /\ X (SUC n) x <= a}") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"UNIONS ((FF:num->(A->bool)->bool) (SUC n)) =
         prob_carrier (p:A prob_space)") SUBST1_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier (p:A prob_space)") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
                upcrossing_phase (\k. (X:num->A->real) k x) a b (SUC n) = 1} =
         ({x | x IN prob_carrier p /\
               upcrossing_phase (\k. X k x) a b n = 0} INTER
          {x | x IN prob_carrier p /\ X (SUC n) x <= a}) UNION
         ({x | x IN prob_carrier p /\
               upcrossing_phase (\k. X k x) a b n = 1} INTER
          {x | x IN prob_carrier p /\ X (SUC n) x < b})") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_UNION, IN_ELIM_THM, UPCROSSING_PHASE_SUC_1] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
                upcrossing_phase (\k. (X:num->A->real) k x) a b (SUC n) = 0} =
         ({x | x IN prob_carrier p /\
               upcrossing_phase (\k. X k x) a b n = 0} INTER
          {x | x IN prob_carrier p /\ ~((X:num->A->real) (SUC n) x <= a)}) UNION
         ({x | x IN prob_carrier p /\
               upcrossing_phase (\k. X k x) a b n = 1} INTER
          {x | x IN prob_carrier p /\ X (SUC n) x >= b})") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_UNION, IN_ELIM_THM, UPCROSSING_PHASE_SUC_0] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC []]])

  let SIMPLE_RV_NOT_BET_INDICATOR ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n.
     filtration p FF /\ adapted p FF X
     ==> simple_rv p
           (\x. if upcrossing_phase (\k. X k x) a b n = 0 then &1 else &0)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_RV_EXT THEN EXISTS_TAC (← q r"indicator_fn
    {x:A | x IN prob_carrier p /\
           upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0}") THEN CONJ_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] UPCROSSING_PHASE_SET_IN_FILTRATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN STRIP_TAC THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET]])

  -- @@RETURN BEGIN
  return { pos_part, POS_PART_POS, POS_PART_NONNEG, POS_PART_NEG, POS_PART_LE_IFF,
           upcrossing_phase, upcrossing_count, downcrossing_phase, downcrossing_count,
           num_upcrossings, UPCROSSING_COUNT_MONO, UPCROSSING_COUNT_INCREASING,
           UPCROSSING_PHASE_BINARY, UPCROSSING_PHASE_SUC_1, UPCROSSING_PHASE_SUC_0,
           upcrossing_bet, bet_gain, UPCROSSING_BOUND_INVARIANT, UPCROSSING_BOUND,
           not_bet_gain, BET_GAIN_DECOMPOSITION, UPCROSSING_PHASE_SHIFT,
           UPCROSSING_COUNT_SHIFT, UPCROSSING_INEQUALITY_POINTWISE, SIMPLE_RV_POS_PART,
           SIMPLE_RV_POS_PART_SUB, SIMPLE_SUBMARTINGALE_SUB_CONST_STEP,
           POS_PART_INDICATOR_FORM, SIMPLE_SUBMARTINGALE_POS_PART_STEP,
           MEASURABLE_WRT_LT, UPCROSSING_PHASE_SET_IN_FILTRATION,
           SIMPLE_RV_NOT_BET_INDICATOR }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 739 to 1403                -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence02 where
  -- @@FIELDS
  NOT_BET_GAIN_POS_PART_NONNEG : thm
  SIMPLE_RV_AGREE : thm
  REAL_OF_NUM_COND_01 : thm
  SIMPLE_RV_NUM_UPCROSSINGS : thm
  UPCROSSING_POINTWISE_SUM_BOUND : thm
  SIMPLE_DOOB_UPCROSSING_INEQUALITY : thm
  POS_PART_BOUND : thm
  SIMPLE_UPCROSSING_EXPECTATION_BOUND : thm
  NUM_UPCROSSINGS_MONO : thm
  SIMPLE_NUM_UPCROSSINGS_GE_EVENT : thm
  SIMPLE_UPCROSSING_PROB_BOUND : thm
  PROB_UNIONS_INCREASING_BOUND : thm
  SIMPLE_INFINITE_UPCROSSINGS_NULL : thm
  REAL_EQ_0_FROM_INV_BOUND : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence02 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) :
    ExceptT String IO MartingaleConvergence02 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        MESON_TAC, REAL_ARITH_TAC, .. } := D
  let { ETA_AX, EVENTUALLY_SEQUENTIALLY, EXTENSION, FUN_EQ_THM, IN_ELIM_THM, IN_INTER,
        LE_TRANS, .. } := D.core1
  let { MARKOV_INEQUALITY_SIMPLE, PROB_CONTINUITY_FROM_BELOW, PROB_INTER_IN_EVENTS,
        REALLIM_UBOUND, REAL_ARCH, .. } := D.core2
  let { REAL_DIV_1, REAL_INV_MUL, REAL_LE_ADD, REAL_LE_INV, REAL_LE_RDIV_EQ,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_MUL_ASSOC,
        REAL_MUL_LZERO, REAL_MUL_SYM, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_LT,
        REAL_POS, REAL_SUB_LE, RV_PREIMAGE_GE, SIMPLE_EXPECTATION_ADD,
        SIMPLE_EXPECTATION_CMUL, SIMPLE_EXPECTATION_CONST, .. } := D.core3
  let { SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_MONO, SIMPLE_EXPECTATION_POS,
        SIMPLE_EXPECTATION_SUB, SIMPLE_RV_ADD, SIMPLE_RV_CMUL, SIMPLE_RV_CONST,
        SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL, SIMPLE_RV_SUB, SUBSET,
        TRIVIAL_LIMIT_SEQUENTIALLY, adapted, filtration, indicator_fn, random_variable,
        real_div, real_ge, real_max, simple_adapted, simple_rv, simple_submartingale,
        sub_sigma_algebra, .. } := D.core4
  let { BET_GAIN_DECOMPOSITION, SIMPLE_RV_NOT_BET_INDICATOR, SIMPLE_RV_POS_PART_SUB,
        SIMPLE_SUBMARTINGALE_POS_PART_STEP, UPCROSSING_COUNT_INCREASING,
        UPCROSSING_INEQUALITY_POINTWISE, UPCROSSING_PHASE_SET_IN_FILTRATION,
        UPCROSSING_PHASE_SHIFT, not_bet_gain, num_upcrossings, pos_part,
        upcrossing_count, .. } := BMartingaleConvergence01
  -- @@SCOPE END

  let NOT_BET_GAIN_POS_PART_NONNEG ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b.
     simple_submartingale p FF X /\ a < b ==>
     !n. simple_rv p
           (\x. not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n) /\
         &0 <= simple_expectation p
           (\x. not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) (FF:num->(A->bool)->bool)
    (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted, adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. simple_rv (p:A prob_space) ((X:num->A->real) k)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. not_bet_gain (\k. pos_part((X:num->A->real) k x - a))
     (&0) (b - a) 0) = (\x. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, not_bet_gain], ALL_TAC] THEN REWRITE_TAC [SIMPLE_RV_CONST] THEN SIMP_TAC [SIMPLE_EXPECTATION_CONST, REAL_LE_REFL], FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(\x:A. not_bet_gain (\k. pos_part((X:num->A->real) k x - a))
       (&0) (b - a) (SUC n)) =
      (\x. not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n +
           (if upcrossing_phase (\k. pos_part(X k x - a)) (&0) (b - a) n = 0
            then &1 else &0) *
           (pos_part(X (SUC n) x - a) - pos_part(X n x - a)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, not_bet_gain], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. upcrossing_phase (\k. pos_part((X:num->A->real) k x - a))
       (&0) (b - a) n = upcrossing_phase (\k. X k x) a b n") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC UPCROSSING_PHASE_SHIFT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
     (\x:A. (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
             then &1 else &0) *
            (pos_part(X (SUC n) x - a) - pos_part(X n x - a)))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x:A. pos_part((X:num->A->real) (SUC n) x - a))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC n)"), (← q r"a:real")] SIMPLE_RV_POS_PART_SUB) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE [])), ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x:A. pos_part((X:num->A->real) n x - a))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"a:real")] SIMPLE_RV_POS_PART_SUB) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE [])), ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x:A. pos_part((X:num->A->real) (SUC n) x - a) -
             pos_part(X n x - a))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. pos_part((X:num->A->real) (SUC n) x - a)"), (← q r"\x:A. pos_part((X:num->A->real) n x - a)")] SIMPLE_RV_SUB) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE []))], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
      (\x:A. if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
             then &1 else &0)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_NOT_BET_INDICATOR THEN ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
               then &1 else &0"), (← q r"\x:A. pos_part((X:num->A->real) (SUC n) x - a) -
              pos_part(X n x - a)")] SIMPLE_RV_MUL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE []))], ALL_TAC] THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. not_bet_gain (\k. pos_part((X:num->A->real) k x - a))
              (&0) (b - a) n"), (← q r"\x:A. (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
               then &1 else &0) *
              (pos_part(X (SUC n) x - a) - pos_part(X n x - a))")] SIMPLE_RV_ADD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE []))], SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. not_bet_gain (\k. pos_part((X:num->A->real) k x - a))
              (&0) (b - a) n +
              (if upcrossing_phase (\k. X k x) a b n = 0 then &1 else &0) *
              (pos_part(X (SUC n) x - a) - pos_part(X n x - a))) =
       simple_expectation p
         (\x. not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n) +
       simple_expectation p
         (\x. (if upcrossing_phase (\k. X k x) a b n = 0 then &1 else &0) *
              (pos_part(X (SUC n) x - a) - pos_part(X n x - a)))") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. not_bet_gain (\k. pos_part((X:num->A->real) k x - a))
               (&0) (b - a) n"), (← q r"\x:A. (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
                then &1 else &0) *
               (pos_part(X (SUC n) x - a) - pos_part(X n x - a))")] SIMPLE_EXPECTATION_ADD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE []))], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0} IN
       (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] UPCROSSING_PHASE_SET_IN_FILTRATION) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
               then &1 else &0) *
              (pos_part(X (SUC n) x - a) - pos_part(X n x - a))) =
       simple_expectation p
         (\x. pos_part(X (SUC n) x - a) *
              indicator_fn
                {y:A | y IN prob_carrier p /\
                       upcrossing_phase (\k. X k y) a b n = 0} x) -
       simple_expectation p
         (\x. pos_part(X n x - a) *
              indicator_fn
                {y:A | y IN prob_carrier p /\
                       upcrossing_phase (\k. X k y) a b n = 0} x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
         (\x:A. pos_part((X:num->A->real) (SUC n) x - a) *
                indicator_fn
                  {y | y IN prob_carrier p /\
                       upcrossing_phase (\k. X k y) a b n = 0} x)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. pos_part((X:num->A->real) (SUC n) x - a)"), (← q r"\x:A. indicator_fn
           {y:A | y IN prob_carrier p /\
                  upcrossing_phase (\k. (X:num->A->real) k y) a b n = 0} x")] SIMPLE_RV_MUL) THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC n)"), (← q r"a:real")] SIMPLE_RV_POS_PART_SUB) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE [])), REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET]], DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE []))], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
         (\x:A. pos_part((X:num->A->real) n x - a) *
                indicator_fn
                  {y | y IN prob_carrier p /\
                       upcrossing_phase (\k. X k y) a b n = 0} x)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. pos_part((X:num->A->real) n x - a)"), (← q r"\x:A. indicator_fn
           {y:A | y IN prob_carrier p /\
                  upcrossing_phase (\k. (X:num->A->real) k y) a b n = 0} x")] SIMPLE_RV_MUL) THEN ANTS_TAC THENL [CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"a:real")] SIMPLE_RV_POS_PART_SUB) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE [])), REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET]], DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE []))], ALL_TAC] THEN CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
         (\x:A. pos_part((X:num->A->real) (SUC n) x - a) *
                indicator_fn
                  {y | y IN prob_carrier p /\
                       upcrossing_phase (\k. X k y) a b n = 0} x) -
        simple_expectation p
         (\x. pos_part(X n x - a) *
              indicator_fn
                {y | y IN prob_carrier p /\
                     upcrossing_phase (\k. X k y) a b n = 0} x) =
        simple_expectation p
         (\x. pos_part(X (SUC n) x - a) *
              indicator_fn
                {y | y IN prob_carrier p /\
                     upcrossing_phase (\k. X k y) a b n = 0} x -
              pos_part(X n x - a) *
              indicator_fn
                {y | y IN prob_carrier p /\
                     upcrossing_phase (\k. X k y) a b n = 0} x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. pos_part((X:num->A->real) (SUC n) x - a) *
                indicator_fn
                  {y:A | y IN prob_carrier p /\
                         upcrossing_phase (\k. X k y) a b n = 0} x"), (← q r"\x:A. pos_part((X:num->A->real) n x - a) *
                indicator_fn
                  {y:A | y IN prob_carrier p /\
                         upcrossing_phase (\k. X k y) a b n = 0} x")] SIMPLE_EXPECTATION_SUB) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (REWRITE_RULE []))], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_SUB_LE] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real")] SIMPLE_SUBMARTINGALE_POS_PART_STEP) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n:num"), (← q r"{x:A | x IN prob_carrier p /\
               upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0}")])) THEN ASM_REWRITE_TAC []]])

  let SIMPLE_RV_AGREE ← prove
    r"!p:A prob_space (X:A->real) (Y:A->real).
     simple_rv p X /\ (!x. x IN prob_carrier p ==> X x = Y x)
     ==> simple_rv p Y"
    (REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [simple_rv])) ASSUME_TAC) THEN REWRITE_TAC [simple_rv] THEN CONJ_TAC THENL [REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (Y:A->real) x <= v} =
      {x | x IN prob_carrier p /\ (X:A->real) x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"x:A IN prob_carrier p") THEN ASM_SIMP_TAC [], ASM_MESON_TAC [random_variable]], SUBGOAL_THEN (← q r"{(Y:A->real) x | x IN prob_carrier (p:A prob_space)} =
      {X x | x IN prob_carrier p}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN EXISTS_TAC (← q r"x':A") THEN ASM_MESON_TAC [], ASM_REWRITE_TAC []]])

  let REAL_OF_NUM_COND_01 ← prove
    r"!P. &(if P then 1 else 0) = if P then &1 else &0"
    (GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [])

  let SIMPLE_RV_NUM_UPCROSSINGS ← prove
    r"!p:A prob_space FF (X:num->A->real) a b.
     filtration p FF /\ adapted p FF X /\ (!n. simple_rv p (X n))
     ==> !n. simple_rv p (\x. &(num_upcrossings X a b n x))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL [MATCH_MP_TAC SIMPLE_RV_AGREE THEN EXISTS_TAC (← q r"(\x:A. &0)") THEN REWRITE_TAC [SIMPLE_RV_CONST] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [num_upcrossings, upcrossing_count], ABBREV_TAC (← q r"S = {x:A | x IN prob_carrier p /\
                  upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
                  X (SUC n) x >= b}") THEN SUBGOAL_THEN (← q r"(S:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "S" THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
              X (SUC n) x >= b} =
       {x | x IN prob_carrier p /\
            upcrossing_phase (\k. X k x) a b n = 1} INTER
       {x | x IN prob_carrier p /\ X (SUC n) x >= b}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] UPCROSSING_PHASE_SET_IN_FILTRATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN STRIP_TAC THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC n)"), (← q r"b:real")] RV_PREIMAGE_GE) THEN ANTS_TAC THENL [ASM_MESON_TAC [simple_rv], SIMP_TAC []]], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_RV_AGREE THEN EXISTS_TAC (← q r"\x:A. &(num_upcrossings (X:num->A->real) a b n x) +
                      indicator_fn (S:A->bool) x") THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. &(num_upcrossings (X:num->A->real) a b n x)"), (← q r"indicator_fn (S:A->bool)")] SIMPLE_RV_ADD) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [SIMPLE_RV_INDICATOR], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [num_upcrossings, upcrossing_count, (← GSYM REAL_OF_NUM_ADD), REAL_OF_NUM_COND_01] THEN AP_TERM_TAC THEN EXPAND_TAC "S" THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC []]])

  let UPCROSSING_POINTWISE_SUM_BOUND ← prove
    r"!X:num->A->real a b n x.
     a < b ==>
     (b - a) * &(num_upcrossings X a b n x) +
     not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n +
     pos_part(X 0 x - a)
     <= pos_part(X n x - a)"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"\k:num. (X:num->A->real) k x"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] UPCROSSING_INEQUALITY_POINTWISE) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"\k:num. pos_part((X:num->A->real) k x - a)"), (← q r"&0"), (← q r"b - a:real"), (← q r"n:num")] BET_GAIN_DECOMPOSITION) THEN REWRITE_TAC [num_upcrossings] THEN REAL_ARITH_TAC)

  let SIMPLE_DOOB_UPCROSSING_INEQUALITY ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n.
     simple_submartingale p FF X /\ a < b ==>
     (b - a) * simple_expectation p (\x. &(num_upcrossings X a b n x))
     <= simple_expectation p (\x. pos_part(X n x - a))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. &(num_upcrossings (X:num->A->real) a b n x))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] SIMPLE_RV_NUM_UPCROSSINGS) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"n:num")))], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. pos_part((X:num->A->real) n x - a))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_POS_PART_SUB THEN REWRITE_TAC [ETA_AX] THEN FIRST_ASSUM (ACCEPT_TAC o (SPEC (← q r"n:num"))), ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. pos_part((X:num->A->real) 0 x - a))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_POS_PART_SUB THEN REWRITE_TAC [ETA_AX] THEN FIRST_ASSUM (ACCEPT_TAC o (SPEC (← q r"0"))), ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. not_bet_gain (\k. pos_part((X:num->A->real) k x - a))
                         (&0) (b - a) n) /\
     &0 <= simple_expectation p
       (\x. not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n)") STRIP_ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] NOT_BET_GAIN_POS_PART_NONNEG) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN FIRST_ASSUM ACCEPT_TAC, DISCH_THEN (fun th => tactic_of do pure (ACCEPT_TAC (← SPEC (← q r"n:num") th)))], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= simple_expectation (p:A prob_space)
       (\x:A. pos_part((X:num->A->real) 0 x - a))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_POS THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
      (\x:A. (b - a) * &(num_upcrossings (X:num->A->real) a b n x) +
       not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n +
       pos_part(X 0 x - a))
     <= simple_expectation p (\x. pos_part(X n x - a))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [ASM_SIMP_TAC [SIMPLE_RV_ADD, SIMPLE_RV_CMUL], ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num"), (← q r"x:A")] UPCROSSING_POINTWISE_SUM_BOUND) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
      (\x:A. (b - a) * &(num_upcrossings (X:num->A->real) a b n x) +
       not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n +
       pos_part(X 0 x - a)) =
     (b - a) * simple_expectation p (\x. &(num_upcrossings X a b n x)) +
     simple_expectation p
       (\x. not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n) +
     simple_expectation p (\x. pos_part(X 0 x - a))") ASSUME_TAC THENL [ASM_SIMP_TAC [SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CMUL, SIMPLE_RV_ADD, SIMPLE_RV_CMUL], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let POS_PART_BOUND ← prove
    r"!x a M. abs(x) <= M ==> pos_part(x - a) <= M + abs(a)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [pos_part, real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC)

  let SIMPLE_UPCROSSING_EXPECTATION_BOUND ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n M.
     simple_submartingale p FF X /\ a < b /\
     (!m x. x IN prob_carrier p ==> abs(X m x) <= M)
     ==> (b - a) * simple_expectation p (\x. &(num_upcrossings X a b n x))
         <= M + abs(a)"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] SIMPLE_DOOB_UPCROSSING_INEQUALITY) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. pos_part((X:num->A->real) n x - a))
     <= M + abs(a)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. pos_part((X:num->A->real) n x - a)"), (← q r"\x:A. M + abs(a:real)")] SIMPLE_EXPECTATION_MONO) THEN REWRITE_TAC [SIMPLE_EXPECTATION_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_POS_PART_SUB THEN REWRITE_TAC [ETA_AX] THEN FIRST_ASSUM (ACCEPT_TAC o (SPEC (← q r"n:num"))), REWRITE_TAC [SIMPLE_RV_CONST], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC POS_PART_BOUND THEN ASM_SIMP_TAC []], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let NUM_UPCROSSINGS_MONO ← prove
    r"!X:num->A->real a b m n x.
     m <= n ==> num_upcrossings X a b m x <= num_upcrossings X a b n x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [num_upcrossings] THEN MATCH_MP_TAC UPCROSSING_COUNT_INCREASING THEN ASM_REWRITE_TAC [])

  let SIMPLE_NUM_UPCROSSINGS_GE_EVENT ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n k.
     filtration p FF /\ adapted p FF X /\ (!m. simple_rv p (X m))
     ==> {x | x IN prob_carrier p /\
              &(num_upcrossings X a b n x) >= &k}
         IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. &(num_upcrossings (X:num->A->real) a b n x))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] SIMPLE_RV_NUM_UPCROSSINGS) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"n:num")))], ALL_TAC] THEN MATCH_MP_TAC RV_PREIMAGE_GE THEN ASM_MESON_TAC [simple_rv])

  let SIMPLE_UPCROSSING_PROB_BOUND ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n M k.
     simple_submartingale p FF X /\ a < b /\
     (!m x. x IN prob_carrier p ==> abs(X m x) <= M) /\
     0 < k
     ==> prob p {x | x IN prob_carrier p /\
                     &(num_upcrossings X a b n x) >= &k}
         <= (M + abs(a)) / ((b - a) * &k)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. &(num_upcrossings (X:num->A->real) a b n x))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] SIMPLE_RV_NUM_UPCROSSINGS) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"n:num")))], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &k") ASSUME_TAC THENL [ASM_REWRITE_TAC [REAL_OF_NUM_LT], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p {x | x IN prob_carrier (p:A prob_space) /\
     &(num_upcrossings (X:num->A->real) a b n x) >= &k}
     <= simple_expectation p (\x. &(num_upcrossings X a b n x)) / &k") ASSUME_TAC THENL [MATCH_MP_TAC MARKOV_INEQUALITY_SIMPLE THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_POS], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < b - a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(b - a) * simple_expectation (p:A prob_space)
       (\x:A. &(num_upcrossings (X:num->A->real) a b n x)) <= M + abs(a:real)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num"), (← q r"M:real")] SIMPLE_UPCROSSING_EXPECTATION_BOUND) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. &(num_upcrossings (X:num->A->real) a b n x))
     <= (M + abs(a:real)) / (b - a)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. &(num_upcrossings (X:num->A->real) a b n x)) / &k
     <= (M + abs(a:real)) / ((b - a) * &k)") ASSUME_TAC THENL [REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REWRITE_TAC [(← GSYM real_div)], MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ASM_MESON_TAC [REAL_LE_TRANS])

  let PROB_UNIONS_INCREASING_BOUND ← prove
    r"!p:A prob_space (A:num->A->bool) c.
     (!n. A n IN prob_events p) /\
     (!n. A n SUBSET A (SUC n)) /\
     (!n. prob p (A n) <= c)
     ==> prob p (UNIONS {A n | n IN (:num)}) <= c"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"A:num->A->bool")] PROB_CONTINUITY_FROM_BELOW) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UBOUND) THEN EXISTS_TAC (← q r"\n. prob (p:A prob_space) ((A:num->A->bool) n)") THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN ASM_SIMP_TAC [])

  let SIMPLE_INFINITE_UPCROSSINGS_NULL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"nn <= SUC nn")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b M.
       simple_submartingale p FF X /\ a < b /\
       (!m x. x IN prob_carrier p ==> abs(X m x) <= M)
       ==> !k. 0 < k ==>
           prob p (UNIONS {
             {x | x IN prob_carrier p /\ &(num_upcrossings X a b n x) >= &k}
           | n IN (:num)}) <= (M + abs(a)) / ((b - a) * &k)"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_UNIONS_INCREASING_BOUND THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"nn:num") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, real_ge, REAL_OF_NUM_LE] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NUM_UPCROSSINGS_MONO, LE_TRANS, r1], X_GEN_TAC (← q r"m:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"m:num"), (← q r"M:real"), (← q r"k:num")] SIMPLE_UPCROSSING_PROB_BOUND) THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let REAL_EQ_0_FROM_INV_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"~(n = 0) ==> 0 < n")
    let r2 ← ARITH_RULE (← q r"SUC 0 = 1")
    prove
      r"!x c. &0 <= x /\ (!k. x <= c / &(SUC k)) ==> x = &0"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"x = &0") THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < x") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"x:real") REAL_ARCH) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"c:real"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") ASSUME_TAC) THEN SUBGOAL_THEN (← q r"~(n = 0)") ASSUME_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"c < &n * x") THEN ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN UNDISCH_TAC (← q r"!k:num. x <= c / &(SUC k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"0"))) THEN REWRITE_TAC [r2, REAL_DIV_1] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"!k:num. x <= c / &(SUC k)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n - 1"))) THEN SUBGOAL_THEN (← q r"SUC(n - 1) = n") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"c < &n * x") THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_OF_NUM_LT, r1] THEN REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { NOT_BET_GAIN_POS_PART_NONNEG, SIMPLE_RV_AGREE, REAL_OF_NUM_COND_01,
           SIMPLE_RV_NUM_UPCROSSINGS, UPCROSSING_POINTWISE_SUM_BOUND,
           SIMPLE_DOOB_UPCROSSING_INEQUALITY, POS_PART_BOUND,
           SIMPLE_UPCROSSING_EXPECTATION_BOUND, NUM_UPCROSSINGS_MONO,
           SIMPLE_NUM_UPCROSSINGS_GE_EVENT, SIMPLE_UPCROSSING_PROB_BOUND,
           PROB_UNIONS_INCREASING_BOUND, SIMPLE_INFINITE_UPCROSSINGS_NULL,
           REAL_EQ_0_FROM_INV_BOUND }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 1431 to 2138               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence03 where
  -- @@FIELDS
  SIMPLE_FINITE_UPCROSSINGS_AS : thm
  UPCROSSING_PHASE_BELOW : thm
  UPCROSSING_PHASE_TRANSITION_1 : thm
  UPCROSSING_COUNT_AT_TRANSITION : thm
  UPCROSSING_COUNT_PHASE1_INCREMENT : thm
  UPCROSSING_COUNT_INCREMENT : thm
  UPCROSSING_COUNT_ITERATE : thm
  BOUNDED_NOT_CONVERGENT_IMP_OSCILLATION : thm
  BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT : thm
  RATIONAL_ENUMERATION : thm
  ALMOST_SURELY_UNIV : thm
  SIMPLE_MARTINGALE_CONVERGENCE_BOUNDED : thm
  sigma_atom : thm
  SIGMA_ATOM_CONTAINS : thm
  SIGMA_ATOM_SUBSET : thm
  SIGMA_ATOM_SUBSET_CARRIER : thm
  SIGMA_ATOM_IN_G : thm
  SIGMA_ATOM_SAME : thm
  SIGMA_ATOM_EQUAL_OR_DISJOINT : thm
  FINITE_SIGMA_ATOMS : thm
  G_SET_UNION_OF_ATOMS : thm
  simple_cond_exp : thm
  SIMPLE_COND_EXP_CONSTANT_ON_ATOM : thm
  SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB : thm
  SIMPLE_COND_EXP_RANGE_FINITE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence03 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence02 : MartingaleConvergence02) :
    ExceptT String IO MartingaleConvergence03 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, TAUT,
        new_definition, .. } := D
  let { ADD_CLAUSES, ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_SUBSET,
        COUNTABLE_AS_IMAGE, COUNTABLE_RATIONAL, DE_MORGAN_THM, DISJOINT,
        EVENTUALLY_SEQUENTIALLY, EXISTS_IN_IMAGE, EXTENSION, FINITE_IMAGE,
        FINITE_SUBSET, HAS_LIMINF_SEQUENTIALLY, HAS_LIMSUP_SEQUENTIALLY, IMP_IMP, IN,
        IN_DIFF, IN_ELIM_THM, IN_IMAGE, IN_INTER, IN_INTERS, IN_UNIONS, IN_UNIV,
        LEFT_IMP_EXISTS_THM, LE_0, LE_REFL, LE_TRANS, LIMINF_EXISTS, .. } := D.core1
  let { LIMSUP_EXISTS, LT_0, MEMBER_NOT_EMPTY, NOT_EXISTS_THM, NOT_FORALL_THM,
        NOT_IN_EMPTY, NOT_LE, NULL_EVENT_EMPTY, NUMPAIR_DEST,
        PROB_INDEXED_INTER_IN_EVENTS, PROB_INDEXED_UNION_IN_EVENTS,
        PROB_INTER_IN_EVENTS, PROB_MONO, PROB_POSITIVE, RANDOM_VARIABLE_LEVEL_SET,
        RATIONAL_BETWEEN, RATIONAL_NUM, REALLIM_SEQUENTIALLY, REAL_ABS_POS, .. } := D.core2
  let { REAL_INV_MUL, REAL_LE_REFL, REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LT_LE,
        REAL_MUL_ASSOC, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_NOT_LT,
        REAL_OF_NUM_LE, SIGMA_ALGEBRA_CARRIER, SIGMA_ALGEBRA_COMPL,
        SIGMA_ALGEBRA_INTERS_FINITE, .. } := D.core3
  let { SIMPLE_IMAGE, SUBSET, SUM_EQ_0, TRIVIAL_LIMIT_SEQUENTIALLY, almost_surely,
        indicator_fn, null_event, real_div, real_ge, simple_adapted,
        simple_expectation, simple_rv, simple_submartingale, sub_sigma_algebra, .. } := D.core4
  let { UPCROSSING_COUNT_INCREASING, UPCROSSING_COUNT_MONO, UPCROSSING_PHASE_BINARY,
        num_upcrossings, upcrossing_count, upcrossing_phase, .. } := BMartingaleConvergence01
  let { REAL_EQ_0_FROM_INV_BOUND, SIMPLE_INFINITE_UPCROSSINGS_NULL,
        SIMPLE_NUM_UPCROSSINGS_GE_EVENT, .. } := BMartingaleConvergence02
  -- @@SCOPE END

  let SIMPLE_FINITE_UPCROSSINGS_AS ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b M.
     simple_submartingale p FF X /\ a < b /\
     (!m x. x IN prob_carrier p ==> abs(X m x) <= M)
     ==> almost_surely p
           {x | ?B:num. !n. num_upcrossings X a b n x <= B}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
       {x:A | x IN prob_carrier p /\
              &(num_upcrossings (X:num->A->real) a b n x) >= &(SUC k)}
     | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"(M + abs(a:real)) / (b - a)") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
       {x:A | x IN prob_carrier p /\
              &(num_upcrossings (X:num->A->real) a b n x) >= &(SUC j)}
       | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], SET_TAC []], SUBGOAL_THEN (← q r"(M + abs(a:real)) / (b - a) / &(SUC j) =
                     (M + abs a) / ((b - a) * &(SUC j))") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_ASSOC], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"M:real")] SIMPLE_INFINITE_UPCROSSINGS_NULL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC j"))) THEN REWRITE_TAC [LT_0]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS] THEN REWRITE_TAC [EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM, real_ge, REAL_OF_NUM_LE] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"k:num"))) THEN REWRITE_TAC [NOT_FORALL_THM, NOT_LE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") ASSUME_TAC) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC])

  let UPCROSSING_PHASE_BELOW ← prove
    r"!f:num->real a b m. a < b /\ f m <= a
     ==> upcrossing_phase f a b m = 1"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_phase] THEN STRIP_TAC THEN COND_CASES_TAC THENL [REFL_TAC, ASM_MESON_TAC []], REWRITE_TAC [upcrossing_phase] THEN STRIP_TAC THEN COND_CASES_TAC THENL [COND_CASES_TAC THENL [REFL_TAC, ASM_MESON_TAC []], COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC, REFL_TAC]]])

  let UPCROSSING_PHASE_TRANSITION_1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"1 = 1")
    let r2 ← ARITH_RULE (← q r"~(0 = 1)")
    let r3 ← ARITH_RULE (← q r"~(1 = 0)")
    prove
      r"!f:num->real a b m.
       upcrossing_phase f a b m = 1
       ==> (upcrossing_phase f a b (SUC m) = 0 <=> f (SUC m) >= b)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [upcrossing_phase] THEN ASM_REWRITE_TAC [r3] THEN COND_CASES_TAC THEN SIMP_TAC [r2, r1])

  let UPCROSSING_COUNT_AT_TRANSITION ← prove
    r"!f:num->real a b m.
     upcrossing_phase f a b m = 1 /\ f (SUC m) >= b
     ==> upcrossing_count f a b (SUC m) = upcrossing_count f a b m + 1"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [upcrossing_count] THEN ASM_REWRITE_TAC [] THEN ARITH_TAC)

  let UPCROSSING_COUNT_PHASE1_INCREMENT ← prove
    r"!f:num->real a b d m.
     upcrossing_phase f a b m = 1 /\ f (m + SUC d) >= b
     ==> upcrossing_count f a b m + 1 <= upcrossing_count f a b (m + SUC d)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [X_GEN_TAC (← q r"m:num") THEN REWRITE_TAC [ADD_CLAUSES] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"m:num")] UPCROSSING_COUNT_AT_TRANSITION) THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, X_GEN_TAC (← q r"m:num") THEN REWRITE_TAC [ADD_CLAUSES] THEN STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"SUC m")] UPCROSSING_PHASE_BINARY) THEN STRIP_TAC THENL [SUBGOAL_THEN (← q r"(f:num->real) (SUC m) >= b") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"m:num")] UPCROSSING_PHASE_TRANSITION_1) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"upcrossing_count f a b (SUC m) =
                   upcrossing_count (f:num->real) a b m + 1") (fun th => tactic_of do pure (SUBST1_TAC (← SYM th))) THENL [MATCH_MP_TAC UPCROSSING_COUNT_AT_TRANSITION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC UPCROSSING_COUNT_INCREASING THEN ARITH_TAC, MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"upcrossing_count (f:num->real) a b (SUC m) + 1") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"m:num")] UPCROSSING_COUNT_MONO) THEN ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"SUC m"))) THEN REWRITE_TAC [ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []]]])

  let UPCROSSING_COUNT_INCREMENT ← prove
    r"!f:num->real a b m1 m2.
     a < b /\ f m1 <= a /\ f m2 >= b /\ m1 < m2
     ==> upcrossing_count f a b m1 + 1 <= upcrossing_count f a b m2"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"upcrossing_phase (f:num->real) a b m1 = 1") ASSUME_TAC THENL [MATCH_MP_TAC UPCROSSING_PHASE_BELOW THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?d. m2 = m1 + SUC d") (X_CHOOSE_THEN (← q r"d:num") SUBST_ALL_TAC) THENL [EXISTS_TAC (← q r"m2 - m1 - 1") THEN ASM_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC UPCROSSING_COUNT_PHASE1_INCREMENT THEN ASM_REWRITE_TAC [])

  let UPCROSSING_COUNT_ITERATE ← prove
    r"!f:num->real a b B.
     a < b /\
     (!N. ?m. N <= m /\ f m <= a) /\
     (!N. ?m. N <= m /\ f m >= b)
     ==> ?n. B <= upcrossing_count f a b n"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"0") THEN REWRITE_TAC [LE_0], DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Hlow") (LABEL_TAC "Hhigh"))) THEN SUBGOAL_THEN (← q r"?n0. B <= upcrossing_count (f:num->real) a b n0") (X_CHOOSE_THEN (← q r"n0:num") ASSUME_TAC) THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN USE_THEN "Hlow" (MP_TAC o (SPEC (← q r"N:num"))) THEN MESON_TAC [], GEN_TAC THEN USE_THEN "Hhigh" (MP_TAC o (SPEC (← q r"N:num"))) THEN MESON_TAC []], ALL_TAC] THEN USE_THEN "Hlow" (MP_TAC o (SPEC (← q r"SUC n0"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m1:num") STRIP_ASSUME_TAC) THEN USE_THEN "Hhigh" (MP_TAC o (SPEC (← q r"SUC m1"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"m2:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"m2:num") THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"upcrossing_count (f:num->real) a b m1 + 1") THEN CONJ_TAC THENL [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"upcrossing_count (f:num->real) a b n0 + 1") THEN CONJ_TAC THENL [ASM_ARITH_TAC, SUBGOAL_THEN (← q r"upcrossing_count (f:num->real) a b n0 <=
                    upcrossing_count f a b m1") MP_TAC THENL [MATCH_MP_TAC UPCROSSING_COUNT_INCREASING THEN ASM_ARITH_TAC, ARITH_TAC]], MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] UPCROSSING_COUNT_INCREMENT) THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC]])

  let BOUNDED_NOT_CONVERGENT_IMP_OSCILLATION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < e /\ f <= L + e / &2 /\ L - e / &2 <= f
       ==> abs(f - L) < e")
    let r5 ← REAL_ARITH (← q r"abs(f:real) <= M ==> --M <= f")
    let r6 ← REAL_ARITH (← q r"abs(f:real) <= M ==> f <= M")
    prove
      r"!(f:num->real) (M:real).
       &0 <= M /\ (!n. abs(f n) <= M) /\
       ~(?L. !e. &0 < e ==> ?N. !n. N <= n ==> abs(f n - L) < e)
       ==> ?a b. a < b /\
                 (!N. ?n. N <= n /\ f n <= a) /\
                 (!N. ?n. N <= n /\ f n >= b)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?L:real. ((f:num->real) has_limsup L) sequentially") (X_CHOOSE_THEN (← q r"L:real") (LABEL_TAC "Hsup")) THENL [REWRITE_TAC [LIMSUP_EXISTS, TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"M:real") THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC r6 THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"--M - &1") THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY, NOT_EXISTS_THM] THEN X_GEN_TAC (← q r"N:num") THEN REWRITE_TAC [NOT_FORALL_THM] THEN EXISTS_TAC (← q r"N:num") THEN REWRITE_TAC [LE_REFL] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"?l:real. ((f:num->real) has_liminf l) sequentially") (X_CHOOSE_THEN (← q r"l:real") (LABEL_TAC "Hinf")) THENL [REWRITE_TAC [LIMINF_EXISTS, TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"--M:real") THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC r5 THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"M + &1") THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY, NOT_EXISTS_THM] THEN X_GEN_TAC (← q r"N:num") THEN REWRITE_TAC [NOT_FORALL_THM] THEN EXISTS_TAC (← q r"N:num") THEN REWRITE_TAC [LE_REFL] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"l < (L:real)") ASSUME_TAC THENL [REWRITE_TAC [REAL_LT_LE] THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN USE_THEN "Hsup" (MP_TAC o (REWRITE_RULE [HAS_LIMSUP_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(&2 * L + l) / &3"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N1:num") (LABEL_TAC "Hubound")) THEN USE_THEN "Hinf" (MP_TAC o (REWRITE_RULE [HAS_LIMINF_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(L + &2 * l) / &3"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N2:num") (LABEL_TAC "Hlbound")) THEN SUBGOAL_THEN (← q r"(f:num->real) (N1 + N2) <= (&2 * L + l) / &3") ASSUME_TAC THENL [USE_THEN "Hubound" MATCH_MP_TAC THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(L + &2 * l) / &3 <= (f:num->real) (N1 + N2)") ASSUME_TAC THENL [USE_THEN "Hlbound" MATCH_MP_TAC THEN ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z2 => (do let z3 ← (do let z4 ← (pure z2); pure (concl z4)); pure (is_neg z3))))) THEN REWRITE_TAC [] THEN EXISTS_TAC (← q r"L:real") THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN USE_THEN "Hsup" (MP_TAC o (REWRITE_RULE [HAS_LIMSUP_SEQUENTIALLY])) THEN DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o (SPEC (← q r"L + e / &2"))) (fun (_ : thm) => ALL_TAC)) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N1:num") ASSUME_TAC) THEN USE_THEN "Hinf" (MP_TAC o (REWRITE_RULE [HAS_LIMINF_SEQUENTIALLY])) THEN DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o (SPEC (← q r"L - e / &2"))) (fun (_ : thm) => ALL_TAC)) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N2:num") ASSUME_TAC) THEN EXISTS_TAC (← q r"N1 + N2:num") THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]], ALL_TAC] THEN EXISTS_TAC (← q r"(&2 * l + L) / &3") THEN EXISTS_TAC (← q r"(l + &2 * L) / &3") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"N:num") THEN USE_THEN "Hinf" (MP_TAC o (REWRITE_RULE [HAS_LIMINF_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(&2 * l + L) / &3"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC [real_ge] THEN MESON_TAC [REAL_LT_IMP_LE], X_GEN_TAC (← q r"N:num") THEN USE_THEN "Hsup" (MP_TAC o (REWRITE_RULE [HAS_LIMSUP_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(l + &2 * L) / &3"))) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC [real_ge] THEN MESON_TAC [REAL_LT_IMP_LE]])

  let BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"(~p ==> F) ==> p")
    prove
      r"!(f:num->real) M.
       (!n. abs(f n) <= M) /\
       (!a b. rational a /\ rational b /\ a < b
              ==> ?B. !n. upcrossing_count f a b n <= B)
       ==> ?L. (f ---> L) sequentially"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r1 THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"M:real")] BOUNDED_NOT_CONVERGENT_IMP_OSCILLATION) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs((f:num->real) 0)") THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [(← GSYM REALLIM_SEQUENTIALLY)], ALL_TAC] THEN REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "Hlow") (LABEL_TAC "Hhigh"))) THEN MP_TAC (← ISPECL [(← q r"a:real"), (← q r"(a + b) / &2")] RATIONAL_BETWEEN) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q1:real") STRIP_ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"(a + b) / &2"), (← q r"b:real")] RATIONAL_BETWEEN) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"q2:real") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"!N. ?n. N <= n /\ (f:num->real) n <= q1") ASSUME_TAC THENL [X_GEN_TAC (← q r"N:num") THEN USE_THEN "Hlow" (MP_TAC o (SPEC (← q r"N:num"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!N. ?n. N <= n /\ (f:num->real) n >= q2") ASSUME_TAC THENL [X_GEN_TAC (← q r"N:num") THEN USE_THEN "Hhigh" (MP_TAC o (SPEC (← q r"N:num"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [real_ge] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"q1:real"), (← q r"q2:real")])) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"B:num") ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"q1:real"), (← q r"q2:real"), (← q r"SUC B")] UPCROSSING_COUNT_ITERATE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") MP_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ARITH_TAC)

  let RATIONAL_ENUMERATION ← prove
    r"?g:num->real. rational = IMAGE g (:num)"
    (MATCH_MP_TAC COUNTABLE_AS_IMAGE THEN REWRITE_TAC [COUNTABLE_RATIONAL] THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN EXISTS_TAC (← q r"&0") THEN REWRITE_TAC [IN, RATIONAL_NUM])

  let ALMOST_SURELY_UNIV ← prove
    r"!p:A prob_space. almost_surely p (:A)"
    (GEN_TAC THEN REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"{}:A->bool") THEN REWRITE_TAC [NULL_EVENT_EMPTY] THEN SET_TAC [])

  let SIMPLE_MARTINGALE_CONVERGENCE_BOUNDED ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) M.
     simple_submartingale p FF X /\
     (!m x. x IN prob_carrier p ==> abs(X m x) <= M)
     ==> almost_surely p
           {x | ?L. ((\n. X n x) ---> L) sequentially}"
    (REPEAT STRIP_TAC THEN MP_TAC RATIONAL_ENUMERATION THEN DISCH_THEN (X_CHOOSE_TAC (← q r"g:num->real")) THEN SUBGOAL_THEN (← q r"!k. almost_surely (p:A prob_space)
       {x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_upcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN ASM_CASES_TAC (← q r"(g:num->real)(NUMFST k) < g(NUMSND k)") THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?B. !n. num_upcrossings (X:num->A->real)
                  ((g:num->real)(NUMFST k)) (g(NUMSND k)) n x <= B}") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_FINITE_UPCROSSINGS_AS THEN MAP_EVERY EXISTS_TAC [(← q r"FF:num->(A->bool)->bool"), (← q r"M:real")] THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []], SUBGOAL_THEN (← q r"{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_upcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)} = (:A)") (fun th => REWRITE_TAC [th, ALMOST_SURELY_UNIV]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIV] THEN ASM_MESON_TAC []], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_upcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}
             | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTERS] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!k. (g:num->real)(NUMFST k) < g(NUMSND k)
          ==> ?B. !n. num_upcrossings (X:num->A->real)
                        (g(NUMFST k)) (g(NUMSND k)) n x <= B") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{x:A | (g:num->real)(NUMFST (k:num)) < g(NUMSND k) ==>
              (?B. !n. num_upcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}"))) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"k:num") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\n:num. (X:num->A->real) n x"), (← q r"M:real")] BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?i:num. (g:num->real) i = a") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"a:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?j:num. (g:num->real) j = b") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"b:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"NUMPAIR i j"))) THEN REWRITE_TAC [NUMPAIR_DEST] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:num")) THEN EXISTS_TAC (← q r"B:num") THEN X_GEN_TAC (← q r"n:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [num_upcrossings], ALL_TAC] THEN REWRITE_TAC []])

  let sigma_atom ← new_definition
    r"sigma_atom (G:(A->bool)->bool) (x:A) =
   INTERS {b | b IN G /\ x IN b}"

  let SIGMA_ATOM_CONTAINS ← prove
    r"!(G:(A->bool)->bool) (x:A). x IN UNIONS G ==> x IN sigma_atom G x"
    (REWRITE_TAC [sigma_atom, IN_INTERS, IN_ELIM_THM] THEN MESON_TAC [])

  let SIGMA_ATOM_SUBSET ← prove
    r"!(G:(A->bool)->bool) (x:A) (b:A->bool).
     b IN G /\ x IN b ==> sigma_atom G x SUBSET b"
    (REWRITE_TAC [sigma_atom, SUBSET, IN_INTERS, IN_ELIM_THM] THEN MESON_TAC [])

  let SIGMA_ATOM_SUBSET_CARRIER ← prove
    r"!(G:(A->bool)->bool) (x:A).
     sigma_algebra G /\ x IN UNIONS G
     ==> sigma_atom G x SUBSET UNIONS G"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN ASM_MESON_TAC [SIGMA_ALGEBRA_CARRIER])

  let SIGMA_ATOM_IN_G ← prove
    r"!(G:(A->bool)->bool) (x:A).
     sigma_algebra G /\ FINITE G /\ x IN UNIONS G
     ==> sigma_atom G x IN G"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [sigma_atom] THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTERS_FINITE THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC [], MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC [], REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"UNIONS G:A->bool") THEN ASM_MESON_TAC [SIGMA_ALGEBRA_CARRIER]])

  let SIGMA_ATOM_SAME ← prove
    r"!(G:(A->bool)->bool) (x:A) (y:A).
     sigma_algebra G /\ x IN UNIONS G /\ y IN sigma_atom G x
     ==> sigma_atom G y = sigma_atom G x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [sigma_atom, EXTENSION, IN_INTERS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [DISCH_TAC THEN X_GEN_TAC (← q r"b:A->bool") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"b:A->bool"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(y:A) IN sigma_atom G x") THEN REWRITE_TAC [sigma_atom, IN_INTERS, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"b:A->bool"))) THEN ASM_REWRITE_TAC [], SIMP_TAC []], DISCH_TAC THEN X_GEN_TAC (← q r"b:A->bool") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN b") ASSUME_TAC THENL [ASM_CASES_TAC (← q r"(x:A) IN b") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"sigma_atom G (x:A) SUBSET (UNIONS G DIFF b)") MP_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN ASM_REWRITE_TAC [IN_DIFF] THEN ASM_MESON_TAC [SIGMA_ALGEBRA_COMPL], REWRITE_TAC [SUBSET, IN_DIFF] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:A"))) THEN ASM_REWRITE_TAC []], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"b:A->bool"))) THEN ASM_REWRITE_TAC []]])

  let SIGMA_ATOM_EQUAL_OR_DISJOINT ← prove
    r"!(G:(A->bool)->bool) (x:A) (y:A).
     sigma_algebra G /\ FINITE G /\ x IN UNIONS G /\ y IN UNIONS G
     ==> sigma_atom G x = sigma_atom G y \/
         DISJOINT (sigma_atom G x) (sigma_atom G y)"
    (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"DISJOINT (sigma_atom G (x:A)) (sigma_atom G y)") THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISJ1_TAC THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, NOT_FORALL_THM, DE_MORGAN_THM])) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"z:A")) THEN SUBGOAL_THEN (← q r"sigma_atom G (z:A) = sigma_atom G x") (SUBST1_TAC o GSYM) THENL [MATCH_MP_TAC SIGMA_ATOM_SAME THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ATOM_SAME THEN ASM_MESON_TAC [])

  let FINITE_SIGMA_ATOMS ← prove
    r"!(G:(A->bool)->bool).
     sigma_algebra G /\ FINITE G
     ==> FINITE {sigma_atom G (x:A) | x | x IN UNIONS G}"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [SIGMA_ATOM_IN_G])

  let G_SET_UNION_OF_ATOMS ← prove
    r"!(G:(A->bool)->bool) (s:A->bool).
     sigma_algebra G /\ s IN G
     ==> s = UNIONS {sigma_atom G (x:A) | x | x IN s}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [EXTENSION, IN_UNIONS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [DISCH_TAC THEN EXISTS_TAC (← q r"sigma_atom G (z:A)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN REWRITE_TAC [IN_UNIONS] THEN EXISTS_TAC (← q r"s:A->bool") THEN ASM_REWRITE_TAC []], DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) ASSUME_TAC)) THEN SUBGOAL_THEN (← q r"sigma_atom G (w:A) SUBSET s") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_MESON_TAC [SUBSET]])

  let simple_cond_exp ← new_definition
    r"simple_cond_exp (p:A prob_space) (G:(A->bool)->bool) (X:A->real) (x:A) =
   if prob p (sigma_atom G x) = &0 then &0
   else simple_expectation p (\y. X y * indicator_fn (sigma_atom G x) y) /
        prob p (sigma_atom G x)"

  let SIMPLE_COND_EXP_CONSTANT_ON_ATOM ← prove
    r"!p:A prob_space G (X:A->real) (x:A) (y:A).
     sigma_algebra G /\ x IN UNIONS G /\ y IN sigma_atom G x
     ==> simple_cond_exp p G X y = simple_cond_exp p G X x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_cond_exp] THEN SUBGOAL_THEN (← q r"sigma_atom G (y:A) = sigma_atom G (x:A)") (fun th => REWRITE_TAC [th]) THEN MATCH_MP_TAC SIGMA_ATOM_SAME THEN ASM_REWRITE_TAC [])

  let SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space (X:A->real) (S:A->bool).
       simple_rv p X /\ S IN prob_events p /\ prob p S = &0
       ==> simple_expectation p (\x. X x * indicator_fn S x) = &0"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_expectation] THEN MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [IN_ELIM_THM, IN_IMAGE] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"v = &0") THEN ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN SUBGOAL_THEN (← q r"prob p {x:A | x IN prob_carrier p /\
        (X:A->real) x * indicator_fn S x = v} = &0") (fun th => REWRITE_TAC [th, REAL_MUL_RZERO]) THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x *
        indicator_fn (S:A->bool) x = v} =
       {x | x IN prob_carrier p /\ X x = v} INTER S") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN X_GEN_TAC (← q r"w:A") THEN EQ_TAC THENL [STRIP_TAC THEN SUBGOAL_THEN (← q r"(w:A) IN S") ASSUME_TAC THENL [ASM_CASES_TAC (← q r"(w:A) IN S") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(X:A->real) w * indicator_fn (S:A->bool) w = v") THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [REAL_MUL_RZERO] THEN ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(X:A->real) w * indicator_fn (S:A->bool) w = v") THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [REAL_MUL_RID], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [REAL_MUL_RID]], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v} INTER S
       IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_LEVEL_SET THEN ASM_MESON_TAC [simple_rv], ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob p (S:A->bool)") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SET_TAC [], ASM_REWRITE_TAC [REAL_LE_REFL]])

  let SIMPLE_COND_EXP_RANGE_FINITE ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G
     ==> FINITE {simple_cond_exp p G X x | x | x IN prob_carrier p}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\(a:A->bool).
    if prob (p:A prob_space) a = &0 then &0
    else simple_expectation p (\y. (X:A->real) y * indicator_fn a y) /
         prob p a) {sigma_atom G (x:A) | x | x IN UNIONS G}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SIGMA_ATOMS THEN ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"v:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"sigma_atom G (w:A)") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [simple_cond_exp], ALL_TAC] THEN EXISTS_TAC (← q r"w:A") THEN ASM_MESON_TAC [])

  -- @@RETURN BEGIN
  return { SIMPLE_FINITE_UPCROSSINGS_AS, UPCROSSING_PHASE_BELOW,
           UPCROSSING_PHASE_TRANSITION_1, UPCROSSING_COUNT_AT_TRANSITION,
           UPCROSSING_COUNT_PHASE1_INCREMENT, UPCROSSING_COUNT_INCREMENT,
           UPCROSSING_COUNT_ITERATE, BOUNDED_NOT_CONVERGENT_IMP_OSCILLATION,
           BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT, RATIONAL_ENUMERATION,
           ALMOST_SURELY_UNIV, SIMPLE_MARTINGALE_CONVERGENCE_BOUNDED, sigma_atom,
           SIGMA_ATOM_CONTAINS, SIGMA_ATOM_SUBSET, SIGMA_ATOM_SUBSET_CARRIER,
           SIGMA_ATOM_IN_G, SIGMA_ATOM_SAME, SIGMA_ATOM_EQUAL_OR_DISJOINT,
           FINITE_SIGMA_ATOMS, G_SET_UNION_OF_ATOMS, simple_cond_exp,
           SIMPLE_COND_EXP_CONSTANT_ON_ATOM, SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB,
           SIMPLE_COND_EXP_RANGE_FINITE }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 2162 to 2753               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence04 where
  -- @@FIELDS
  SIMPLE_COND_EXP_MEASURABLE_WRT_G : thm
  SIMPLE_COND_EXP_ATOM_COND : thm
  SIMPLE_COND_EXP_CONDITIONING : thm
  SIMPLE_COND_EXP_EXISTS : thm
  SIMPLE_COND_EXP_PROPERTY : thm
  SIMPLE_COND_EXP_SIMPLE_RV_WRT : thm
  SIMPLE_COND_EXP_SIMPLE_RV : thm
  MEASURABLE_WRT_CONSTANT_ON_ATOM : thm
  cond_exp : thm
  COND_EXP_CONSTANT_ON_ATOM : thm
  COND_EXP_RANGE_FINITE : thm
  COND_EXP_MEASURABLE_WRT : thm
  COND_EXP_SIMPLE_RV : thm
  COND_EXP_INTEGRABLE : thm
  EXPECTATION_MUL_INDICATOR_ZERO_PROB : thm
  COND_EXP_ATOM_COND : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence04 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence03 : MartingaleConvergence03) :
    ExceptT String IO MartingaleConvergence04 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, new_definition, .. } := D
  let { DISJOINT, ETA_AX, EXPECTATION_CMUL, EXPECTATION_EXT, EXPECTATION_INDICATOR,
        EXPECTATION_SIMPLE_AGREE, EXTENSION, FINITE_IMAGE, FINITE_SUBSET,
        INTEGRABLE_INDICATOR, INTEGRABLE_SIMPLE, IN_DELETE, IN_ELIM_THM, IN_IMAGE,
        IN_INTER, IN_UNIONS, .. } := D.core1
  let { MEASURABLE_WRT_IMP_RV, NOT_IN_EMPTY, PROB_EVENT_SUBSET, REAL_ADD_RID, .. } := D.core2
  let { REAL_DIV_RMUL, REAL_LE_ANTISYM, REAL_LE_REFL, REAL_MUL_RID, REAL_MUL_RZERO,
        SET_INTEGRAL_ZERO_ON_NULL, SIGMA_ALGEBRA_UNIONS_FINITE,
        SIMPLE_EXPECTATION_CMUL, .. } := D.core3
  let { SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_INDICATOR,
        SIMPLE_EXPECTATION_SUM_FINITE, SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL,
        SIMPLE_RV_WRT_IMP_SIMPLE_RV, SUBSET, SUM_DELETE, SUM_EQ, SUM_EQ_0,
        indicator_fn, measurable_wrt, simple_rv, simple_rv_wrt, sub_sigma_algebra, .. } := D.core4
  let { FINITE_SIGMA_ATOMS, G_SET_UNION_OF_ATOMS, SIGMA_ATOM_CONTAINS,
        SIGMA_ATOM_EQUAL_OR_DISJOINT, SIGMA_ATOM_IN_G, SIGMA_ATOM_SAME,
        SIGMA_ATOM_SUBSET, SIGMA_ATOM_SUBSET_CARRIER, SIMPLE_COND_EXP_CONSTANT_ON_ATOM,
        SIMPLE_COND_EXP_RANGE_FINITE, SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB,
        simple_cond_exp, .. } := BMartingaleConvergence03
  -- @@SCOPE END

  let SIMPLE_COND_EXP_MEASURABLE_WRT_G ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G
     ==> measurable_wrt p G (simple_cond_exp p G X)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ simple_cond_exp p G (X:A->real) x <= v} =
     UNIONS {sigma_atom G (x:A) | x |
       x IN prob_carrier p /\ simple_cond_exp p G X x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNIONS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"sigma_atom G (z:A)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC []], DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) ASSUME_TAC)) THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"sigma_atom G (w:A) SUBSET UNIONS G") MP_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_SUBSET_CARRIER THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ASM_MESON_TAC [SUBSET]], SUBGOAL_THEN (← q r"simple_cond_exp p G (X:A->real) z =
                   simple_cond_exp p G X w") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_COND_EXP_CONSTANT_ON_ATOM THEN ASM_MESON_TAC [], ASM_REWRITE_TAC []]]], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNIONS_FINITE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"t:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{sigma_atom G (x:A) | x | x IN UNIONS G}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_SIGMA_ATOMS THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_MESON_TAC []]])

  let SIMPLE_COND_EXP_ATOM_COND ← prove
    r"!p:A prob_space G (X:A->real) (x:A).
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p X /\
     x IN prob_carrier p
     ==> simple_expectation p
           (\y. simple_cond_exp p G X y *
                indicator_fn (sigma_atom G x) y) =
         simple_expectation p
           (\y. X y * indicator_fn (sigma_atom G x) y)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN UNIONS G") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom G (x:A) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SIGMA_ATOM_IN_G, sub_sigma_algebra, SUBSET], ALL_TAC] THEN ASM_CASES_TAC (← q r"prob p (sigma_atom G (x:A)) = &0") THENL [SUBGOAL_THEN (← q r"measurable_wrt p G (simple_cond_exp p G (X:A->real))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real")] SIMPLE_COND_EXP_MEASURABLE_WRT_G) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (simple_cond_exp p G (X:A->real))") ASSUME_TAC THENL [REWRITE_TAC [simple_rv] THEN CONJ_TAC THENL [ASM_MESON_TAC [MEASURABLE_WRT_IMP_RV], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real")] SIMPLE_COND_EXP_RANGE_FINITE) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"simple_cond_exp p G (X:A->real)"), (← q r"sigma_atom G (x:A)")] SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"sigma_atom G (x:A)")] SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [], ABBREV_TAC (← q r"c = simple_cond_exp p G (X:A->real) x") THEN SUBGOAL_THEN (← q r"simple_expectation p
       (\y. simple_cond_exp p G (X:A->real) y *
            indicator_fn (sigma_atom G x) y) =
      c * prob p (sigma_atom G x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation p
        (\y. simple_cond_exp p G (X:A->real) y *
             indicator_fn (sigma_atom G x) y) =
       simple_expectation p (\y. c * indicator_fn (sigma_atom G x) y)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\y:A. simple_cond_exp p G (X:A->real) y *
               indicator_fn (sigma_atom G (x:A)) y"), (← q r"\y:A. c * indicator_fn (sigma_atom G (x:A)) y")] SIMPLE_EXPECTATION_EXT) THEN ANTS_TAC THENL [X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RZERO] THEN AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "c" THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"x:A"), (← q r"z:A")] SIMPLE_COND_EXP_CONSTANT_ON_ATOM) THEN ASM_REWRITE_TAC [], BETA_TAC THEN SIMP_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"indicator_fn (sigma_atom G (x:A))"), (← q r"c:real")] SIMPLE_EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN AP_TERM_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "c" THEN REWRITE_TAC [simple_cond_exp] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REWRITE_TAC []])

  let SIMPLE_COND_EXP_CONDITIONING ← prove
    r"!p:A prob_space G (X:A->real) (a:A->bool).
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p X /\ a IN G
     ==> simple_expectation p
           (\x. simple_cond_exp p G X x * indicator_fn a x) =
         simple_expectation p (\x. X x * indicator_fn a x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:A->bool) = UNIONS {sigma_atom G (x:A) | x | x IN a}") (LABEL_TAC "a_eq") THENL [MATCH_MP_TAC G_SET_UNION_OF_ATOMS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!z:A. z IN prob_carrier p
           ==> (z IN a <=> sigma_atom G z SUBSET a)") (LABEL_TAC "atom_iff") THENL [X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN EQ_TAC THENL [DISCH_TAC THEN MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN ASM_REWRITE_TAC [], DISCH_TAC THEN SUBGOAL_THEN (← q r"(z:A) IN sigma_atom G z") MP_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC [], ASM SET_TAC []]], ALL_TAC] THEN ABBREV_TAC (← q r"atoms = {sigma_atom G (x:A) | x | x IN prob_carrier (p:A prob_space)}") THEN ABBREV_TAC (← q r"atoms_a = {(A:A->bool) | A IN atoms /\ A SUBSET a}") THEN SUBGOAL_THEN (← q r"FINITE (atoms:((A->bool)->bool))") ASSUME_TAC THENL [EXPAND_TAC "atoms" THEN ASM_MESON_TAC [FINITE_SIGMA_ATOMS, sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (atoms_a:((A->bool)->bool))") ASSUME_TAC THENL [EXPAND_TAC "atoms_a" THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"atoms:((A->bool)->bool)") THEN ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!A1 A2:A->bool. A1 IN atoms_a /\ A2 IN atoms_a /\ ~(A1 = A2)
                      ==> DISJOINT A1 A2") (LABEL_TAC "pd") THENL [EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_MESON_TAC [SIGMA_ATOM_EQUAL_OR_DISJOINT], ALL_TAC] THEN SUBGOAL_THEN (← q r"!A:A->bool. A IN atoms_a ==> A IN prob_events p") (LABEL_TAC "ev") THENL [EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SIGMA_ATOM_IN_G, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:A->bool) = UNIONS atoms_a") (LABEL_TAC "a_union") THENL [REWRITE_TAC [EXTENSION, IN_UNIONS] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [DISCH_TAC THEN EXISTS_TAC (← q r"sigma_atom G (z:A)") THEN CONJ_TAC THENL [EXPAND_TAC "atoms_a" THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"z:A") THEN ASM_MESON_TAC [PROB_EVENT_SUBSET, sub_sigma_algebra, SUBSET], USE_THEN "atom_iff" (MP_TAC o (SPEC (← q r"z:A"))) THEN ANTS_TAC THENL [ASM_MESON_TAC [PROB_EVENT_SUBSET, sub_sigma_algebra, SUBSET], ALL_TAC] THEN ASM_MESON_TAC []], MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC [PROB_EVENT_SUBSET, sub_sigma_algebra, SUBSET]], DISCH_THEN (X_CHOOSE_THEN (← q r"B:A->bool") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(B:A->bool) SUBSET a") MP_TAC THENL [UNDISCH_TAC (← q r"(B:A->bool) IN atoms_a") THEN EXPAND_TAC "atoms_a" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], ASM SET_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!z:A B:A->bool. z IN prob_carrier p /\ z IN a /\
     B IN atoms_a /\ ~(B = sigma_atom G z)
     ==> ~(z IN B)") (LABEL_TAC "not_in_other") THENL [REPEAT STRIP_TAC THEN REMOVE_THEN "pd" (MP_TAC o (SPECL [(← q r"sigma_atom G (z:A)"), (← q r"B:A->bool")])) THEN SUBGOAL_THEN (← q r"sigma_atom G (z:A) IN atoms_a") ASSUME_TAC THENL [EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"z:A"))) THEN SUBGOAL_THEN (← q r"(z:A) IN sigma_atom G z") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!f:A->real z. z IN prob_carrier p
     ==> f z * indicator_fn a z =
         sum atoms_a (\A. f z * indicator_fn A z)") (LABEL_TAC "decomp") THENL [REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"(z:A) IN a") THENL [SUBGOAL_THEN (← q r"sigma_atom G (z:A) IN atoms_a") ASSUME_TAC THENL [EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(z:A) IN sigma_atom G z") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum atoms_a (\A. (f:A->real) z * indicator_fn A z) =
       f z * indicator_fn (sigma_atom G z) z +
       sum (atoms_a DELETE sigma_atom G (z:A)) (\A. f z * indicator_fn A z)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"\(A:A->bool). (f:A->real) z * indicator_fn A z"), (← q r"atoms_a:((A->bool)->bool)"), (← q r"sigma_atom G (z:A)")] SUM_DELETE) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"sum (atoms_a DELETE sigma_atom G (z:A))
           (\A. (f:A->real) z * if z IN A then &1 else &0) = &0") (fun th => REWRITE_TAC [th, REAL_ADD_RID]) THEN MATCH_MP_TAC SUM_EQ_0 THEN REWRITE_TAC [IN_DELETE] THEN X_GEN_TAC (← q r"B:A->bool") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"~((z:A) IN B)") (fun th => REWRITE_TAC [th, REAL_MUL_RZERO]) THEN USE_THEN "not_in_other" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [REAL_MUL_RZERO] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC (← q r"B:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~((z:A) IN B)") (fun th => REWRITE_TAC [indicator_fn, th, REAL_MUL_RZERO]) THEN UNDISCH_TAC (← q r"~((z:A) IN a)") THEN SUBGOAL_THEN (← q r"(B:A->bool) SUBSET a") MP_TAC THENL [UNDISCH_TAC (← q r"(B:A->bool) IN atoms_a") THEN EXPAND_TAC "atoms_a" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], SET_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x. simple_cond_exp p G (X:A->real) x *
       indicator_fn a x) =
     sum atoms_a (\A. simple_expectation p
       (\x. simple_cond_exp p G X x * indicator_fn A x))") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation p (\x. simple_cond_exp p G (X:A->real) x *
        indicator_fn a x) =
      simple_expectation p
        (\x. sum atoms_a (\A. simple_cond_exp p G X x * indicator_fn A x))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN REMOVE_THEN "decomp" (MP_TAC o (SPECL [(← q r"simple_cond_exp p G (X:A->real)"), (← q r"z:A")])) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\(A:A->bool) (x:A). simple_cond_exp p G (X:A->real) x *
         indicator_fn A x"), (← q r"atoms_a:(A->bool)->bool")] SIMPLE_EXPECTATION_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"B:A->bool") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ALL_TAC, MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_MESON_TAC []] THEN REWRITE_TAC [simple_rv] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_COND_EXP_MEASURABLE_WRT_G THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_COND_EXP_RANGE_FINITE THEN ASM_REWRITE_TAC []], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation p (\x. (X:A->real) x * indicator_fn a x) =
     sum atoms_a (\A. simple_expectation p (\x. X x * indicator_fn A x))") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation p (\x. (X:A->real) x * indicator_fn a x) =
      simple_expectation p
        (\x. sum atoms_a (\A. X x * indicator_fn A x))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN REMOVE_THEN "decomp" (MP_TAC o (SPECL [(← q r"X:A->real"), (← q r"z:A")])) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\(A:A->bool) (x:A). (X:A->real) x * indicator_fn A x"), (← q r"atoms_a:(A->bool)->bool")] SIMPLE_EXPECTATION_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"B:A->bool") THEN DISCH_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_MESON_TAC [simple_rv], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_MESON_TAC []], SIMP_TAC []], ALL_TAC] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"B:A->bool") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"?w:A. w IN prob_carrier p /\ sigma_atom G w = B") (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) THENL [UNDISCH_TAC (← q r"(B:A->bool) IN atoms_a") THEN EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"B = sigma_atom G (w:A):A->bool") SUBST1_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_COND_EXP_ATOM_COND THEN ASM_REWRITE_TAC [])

  let SIMPLE_COND_EXP_EXISTS ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p X
     ==> simple_rv_wrt p G (simple_cond_exp p G X) /\
         (!a. a IN G ==>
           simple_expectation p (\x. simple_cond_exp p G X x * indicator_fn a x) =
           simple_expectation p (\x. X x * indicator_fn a x))"
    (REPEAT STRIP_TAC THENL [REWRITE_TAC [simple_rv_wrt] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_COND_EXP_MEASURABLE_WRT_G THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_COND_EXP_RANGE_FINITE THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC []])

  let SIMPLE_COND_EXP_PROPERTY ← prove
    r"!p:A prob_space G (X:A->real) a.
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p X /\ a IN G
     ==> simple_expectation p (\x. simple_cond_exp p G X x * indicator_fn a x) =
         simple_expectation p (\x. X x * indicator_fn a x)"
    (MESON_TAC [SIMPLE_COND_EXP_EXISTS])

  let SIMPLE_COND_EXP_SIMPLE_RV_WRT ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p X
     ==> simple_rv_wrt p G (simple_cond_exp p G X)"
    (MESON_TAC [SIMPLE_COND_EXP_EXISTS])

  let SIMPLE_COND_EXP_SIMPLE_RV ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p X
     ==> simple_rv p (simple_cond_exp p G X)"
    (MESON_TAC [SIMPLE_COND_EXP_SIMPLE_RV_WRT, SIMPLE_RV_WRT_IMP_SIMPLE_RV])

  let MEASURABLE_WRT_CONSTANT_ON_ATOM ← prove
    r"!p:A prob_space G (X:A->real) x y.
     sub_sigma_algebra p G /\ measurable_wrt p G X /\
     x IN prob_carrier p /\ y IN sigma_atom G x
     ==> X y = X x"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN UNIONS G") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"sigma_atom G (x:A) SUBSET
     {z | z IN prob_carrier p /\ (X:A->real) z <= X x}") MP_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN CONJ_TAC THENL [FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [measurable_wrt])) THEN DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"(X:A->real) x"))), REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [REAL_LE_REFL]], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"y:A"))) THEN ASM_REWRITE_TAC [] THEN SIMP_TAC []], SUBGOAL_THEN (← q r"sigma_atom G (y:A) = sigma_atom G (x:A)") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_SAME THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(y:A) IN prob_carrier p") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"G:(A->bool)->bool"), (← q r"x:A")] SIGMA_ATOM_SUBSET_CARRIER) THEN ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN sigma_atom G y") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom G (y:A) SUBSET
     {z | z IN prob_carrier p /\ (X:A->real) z <= X y}") MP_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN CONJ_TAC THENL [FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [measurable_wrt])) THEN DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"(X:A->real) y"))), REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [REAL_LE_REFL]], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN SIMP_TAC []]])

  let cond_exp ← new_definition
    r"cond_exp (p:A prob_space) (G:(A->bool)->bool) (X:A->real) (x:A) =
   if prob p (sigma_atom G x) = &0 then &0
   else expectation p (\y. X y * indicator_fn (sigma_atom G x) y) /
        prob p (sigma_atom G x)"

  let COND_EXP_CONSTANT_ON_ATOM ← prove
    r"!p:A prob_space G (X:A->real) (x:A) (y:A).
     sigma_algebra G /\ x IN UNIONS G /\ y IN sigma_atom G x
     ==> cond_exp p G X y = cond_exp p G X x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_exp] THEN SUBGOAL_THEN (← q r"sigma_atom G (y:A) = sigma_atom G (x:A)") (fun th => REWRITE_TAC [th]) THEN MATCH_MP_TAC SIGMA_ATOM_SAME THEN ASM_REWRITE_TAC [])

  let COND_EXP_RANGE_FINITE ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G
     ==> FINITE {cond_exp p G X x | x | x IN prob_carrier p}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\(a:A->bool).
    if prob (p:A prob_space) a = &0 then &0
    else expectation p (\y. (X:A->real) y * indicator_fn a y) /
         prob p a) {sigma_atom G (x:A) | x | x IN UNIONS G}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_SIGMA_ATOMS THEN ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"v:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"sigma_atom G (w:A)") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [cond_exp], ALL_TAC] THEN EXISTS_TAC (← q r"w:A") THEN ASM_MESON_TAC [])

  let COND_EXP_MEASURABLE_WRT ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G
     ==> measurable_wrt p G (cond_exp p G X)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ cond_exp p G (X:A->real) x <= v} =
     UNIONS {sigma_atom G (x:A) | x |
       x IN prob_carrier p /\ cond_exp p G X x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNIONS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"sigma_atom G (z:A)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC []], DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") (CONJUNCTS_THEN2 (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) ASSUME_TAC)) THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"sigma_atom G (w:A) SUBSET UNIONS G") MP_TAC THENL [MATCH_MP_TAC SIGMA_ATOM_SUBSET_CARRIER THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ASM_MESON_TAC [SUBSET]], SUBGOAL_THEN (← q r"cond_exp p G (X:A->real) z =
                   cond_exp p G X w") SUBST1_TAC THENL [MATCH_MP_TAC COND_EXP_CONSTANT_ON_ATOM THEN ASM_MESON_TAC [], ASM_REWRITE_TAC []]]], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNIONS_FINITE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"t:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{sigma_atom G (x:A) | x | x IN UNIONS G}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_SIGMA_ATOMS THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN ASM_MESON_TAC []]])

  let COND_EXP_SIMPLE_RV ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G
     ==> simple_rv p (cond_exp p G X)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_rv] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COND_EXP_RANGE_FINITE THEN ASM_REWRITE_TAC []])

  let COND_EXP_INTEGRABLE ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G
     ==> integrable p (cond_exp p G X)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_SIMPLE THEN MATCH_MP_TAC COND_EXP_SIMPLE_RV THEN ASM_REWRITE_TAC [])

  let EXPECTATION_MUL_INDICATOR_ZERO_PROB ← prove
    r"!p:A prob_space (X:A->real) (S:A->bool).
     integrable p X /\ S IN prob_events p /\ prob p S = &0
     ==> expectation p (\x. X x * indicator_fn S x) = &0"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SET_INTEGRAL_ZERO_ON_NULL THEN ASM_REWRITE_TAC [])

  let COND_EXP_ATOM_COND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a = &0 /\ b = &0 ==> a = b")
    prove
      r"!p:A prob_space G (X:A->real) (x:A).
       sub_sigma_algebra p G /\ FINITE G /\ integrable p X /\
       x IN prob_carrier p
       ==> expectation p
             (\y. cond_exp p G X y *
                  indicator_fn (sigma_atom G x) y) =
           expectation p
             (\y. X y * indicator_fn (sigma_atom G x) y)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN UNIONS G") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom G (x:A) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SIGMA_ATOM_IN_G, sub_sigma_algebra, SUBSET], ALL_TAC] THEN ASM_CASES_TAC (← q r"prob p (sigma_atom G (x:A)) = &0") THENL [SUBGOAL_THEN (← q r"simple_rv p (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC COND_EXP_SIMPLE_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"expectation p (\y:A. cond_exp p G (X:A->real) y *
        indicator_fn (sigma_atom G x) y) =
        simple_expectation p (\y. cond_exp p G X y *
          indicator_fn (sigma_atom G x) y)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [ETA_AX], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_EXPECTATION_MUL_INDICATOR_ZERO_PROB THEN ASM_REWRITE_TAC [ETA_AX]], MATCH_MP_TAC EXPECTATION_MUL_INDICATOR_ZERO_PROB THEN ASM_REWRITE_TAC []], ABBREV_TAC (← q r"c = cond_exp p G (X:A->real) x") THEN SUBGOAL_THEN (← q r"expectation p (\y:A. cond_exp p G (X:A->real) y *
         indicator_fn (sigma_atom G x) y) =
        c * prob p (sigma_atom G x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"expectation p (\y:A. cond_exp p G (X:A->real) y *
          indicator_fn (sigma_atom G x) y) =
         expectation p (\y. c * indicator_fn (sigma_atom G x) y)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RZERO] THEN AP_THM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "c" THEN MATCH_MP_TAC COND_EXP_CONSTANT_ON_ATOM THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (sigma_atom G (x:A))")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN AP_TERM_TAC THEN MATCH_MP_TAC EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "c" THEN REWRITE_TAC [cond_exp] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { SIMPLE_COND_EXP_MEASURABLE_WRT_G, SIMPLE_COND_EXP_ATOM_COND,
           SIMPLE_COND_EXP_CONDITIONING, SIMPLE_COND_EXP_EXISTS,
           SIMPLE_COND_EXP_PROPERTY, SIMPLE_COND_EXP_SIMPLE_RV_WRT,
           SIMPLE_COND_EXP_SIMPLE_RV, MEASURABLE_WRT_CONSTANT_ON_ATOM, cond_exp,
           COND_EXP_CONSTANT_ON_ATOM, COND_EXP_RANGE_FINITE, COND_EXP_MEASURABLE_WRT,
           COND_EXP_SIMPLE_RV, COND_EXP_INTEGRABLE, EXPECTATION_MUL_INDICATOR_ZERO_PROB,
           COND_EXP_ATOM_COND }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 2823 to 3491               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence05 where
  -- @@FIELDS
  COND_EXP_CONDITIONING : thm
  COND_EXP_TOWER : thm
  COND_EXP_AGREES_SIMPLE : thm
  COND_EXP_TAKE_OUT : thm
  DOOB_MARTINGALE : thm
  POS_PART_SUB_LE_ABS : thm
  SIMPLE_UPCROSSING_EXPECTATION_BOUND_L1 : thm
  SIMPLE_UPCROSSING_PROB_BOUND_L1 : thm
  SIMPLE_INFINITE_UPCROSSINGS_NULL_L1 : thm
  SIMPLE_FINITE_UPCROSSINGS_AS_L1 : thm
  SIMPLE_SUBMARTINGALE_POS_PART : thm
  SIMPLE_DOOB_MAXIMAL_POS_PART : thm
  FINITE_PREFIX_LOWER_BOUND : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence05 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence02 : MartingaleConvergence02) (BMartingaleConvergence03 : MartingaleConvergence03) (BMartingaleConvergence04 : MartingaleConvergence04) :
    ExceptT String IO MartingaleConvergence05 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, TAUT, .. } := D
  let { DISJOINT, DOOB_MAXIMAL_INEQUALITY, ETA_AX, EXISTS_IN_IMAGE, EXPECTATION_ADD,
        EXPECTATION_CMUL, EXPECTATION_EXT, EXPECTATION_SIMPLE_AGREE, EXTENSION,
        FINITE_IMAGE, FINITE_INDUCT_STRONG, FINITE_SUBSET, FUN_EQ_THM, IMP_CONJ,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_SIMPLE, IN_ELIM_THM, IN_IMAGE,
        IN_INTER, IN_INTERS, IN_UNION, IN_UNIONS, IN_UNIV, LE_REFL, LE_TRANS, .. } := D.core1
  let { LT, LT_0, MARKOV_INEQUALITY_SIMPLE, NOT_EXISTS_THM, NOT_FORALL_THM,
        NOT_IN_EMPTY, NOT_LE, PROB_EMPTY, PROB_EMPTY_IN_EVENTS, PROB_EVENT_SUBSET,
        PROB_INDEXED_INTER_IN_EVENTS, PROB_INDEXED_UNION_IN_EVENTS, PROB_MONO,
        PROB_POSITIVE, .. } := D.core2
  let { REAL_INV_MUL, REAL_LE_INV, REAL_LE_RDIV_EQ, REAL_LE_RMUL, REAL_LE_TRANS,
        REAL_LT_IMP_LE, REAL_MUL_ASSOC, REAL_MUL_RID, REAL_MUL_SYM, REAL_OF_NUM_LE,
        REAL_OF_NUM_LT, REAL_POS, REAL_SUB_RZERO, SET_INTEGRAL_ZERO_ON_NULL,
        SIGMA_ALGEBRA_CARRIER, SIGMA_ALGEBRA_EMPTY, SIGMA_ALGEBRA_UNIONS_FINITE,
        SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CONST, .. } := D.core3
  let { SIMPLE_EXPECTATION_MONO, SIMPLE_IMAGE, SIMPLE_RV_ABS, SIMPLE_RV_ADD,
        SIMPLE_RV_CONST, SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL, SUBSET, SUBSET_REFL,
        UNIONS_0, UNIONS_INSERT, adapted, almost_surely, filtration, indicator_fn,
        martingale, measurable_wrt, null_event, real_div, real_ge, real_max,
        simple_adapted, simple_submartingale, sub_sigma_algebra, .. } := D.core4
  let { SIMPLE_RV_POS_PART, SIMPLE_RV_POS_PART_SUB, SIMPLE_SUBMARTINGALE_POS_PART_STEP,
        pos_part, .. } := BMartingaleConvergence01
  let { NUM_UPCROSSINGS_MONO, PROB_UNIONS_INCREASING_BOUND, REAL_EQ_0_FROM_INV_BOUND,
        SIMPLE_DOOB_UPCROSSING_INEQUALITY, SIMPLE_NUM_UPCROSSINGS_GE_EVENT,
        SIMPLE_RV_NUM_UPCROSSINGS, .. } := BMartingaleConvergence02
  let { FINITE_SIGMA_ATOMS, SIGMA_ATOM_CONTAINS, SIGMA_ATOM_EQUAL_OR_DISJOINT,
        SIGMA_ATOM_IN_G, SIGMA_ATOM_SUBSET, simple_cond_exp, .. } := BMartingaleConvergence03
  let { COND_EXP_ATOM_COND, COND_EXP_INTEGRABLE, COND_EXP_MEASURABLE_WRT,
        COND_EXP_SIMPLE_RV, MEASURABLE_WRT_CONSTANT_ON_ATOM, cond_exp, .. } := BMartingaleConvergence04
  -- @@SCOPE END

  let COND_EXP_CONDITIONING ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"~(p /\ q) <=> p ==> ~q")
    let r2 ← TAUT (← q r"~(p /\ q) <=> p ==> ~q")
    let r3 ← REAL_ARITH (← q r"a = &0 /\ b = &0 ==> a = b")
    prove
      r"!p:A prob_space G (X:A->real) (a:A->bool).
       sub_sigma_algebra p G /\ FINITE G /\ integrable p X /\ a IN G
       ==> expectation p
             (\x. cond_exp p G X x * indicator_fn a x) =
           expectation p (\x. X x * indicator_fn a x)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC COND_EXP_SIMPLE_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN ABBREV_TAC (← q r"atoms = {sigma_atom G (x:A) | x | x IN prob_carrier (p:A prob_space)}") THEN ABBREV_TAC (← q r"atoms_a = {(A:A->bool) | A IN atoms /\ A SUBSET a}") THEN SUBGOAL_THEN (← q r"FINITE (atoms:((A->bool)->bool))") ASSUME_TAC THENL [EXPAND_TAC "atoms" THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) = UNIONS G") SUBST1_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC FINITE_SIGMA_ATOMS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"FINITE (atoms_a:((A->bool)->bool))") ASSUME_TAC THENL [EXPAND_TAC "atoms_a" THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"atoms:((A->bool)->bool)") THEN ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!A1 A2:A->bool. A1 IN atoms_a /\ A2 IN atoms_a /\ ~(A1 = A2)
                        ==> DISJOINT A1 A2") (LABEL_TAC "pd") THENL [EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_MESON_TAC [SIGMA_ATOM_EQUAL_OR_DISJOINT], ALL_TAC] THEN SUBGOAL_THEN (← q r"!A:A->bool. A IN atoms_a ==> A IN prob_events p") (LABEL_TAC "ev") THENL [EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SIGMA_ATOM_IN_G, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"!A:A->bool. A IN atoms_a ==> A IN G") (LABEL_TAC "in_G") THENL [EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIGMA_ATOM_IN_G THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!B:A->bool. B IN atoms_a
       ==> ?w:A. w IN prob_carrier p /\ sigma_atom G w = B") (LABEL_TAC "is_atom") THENL [EXPAND_TAC "atoms_a" THEN EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:A->bool) = UNIONS atoms_a") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNIONS] THEN X_GEN_TAC (← q r"z:A") THEN EQ_TAC THENL [DISCH_TAC THEN EXISTS_TAC (← q r"sigma_atom G (z:A)") THEN CONJ_TAC THENL [EXPAND_TAC "atoms_a" THEN REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL [EXPAND_TAC "atoms" THEN REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"z:A") THEN ASM_MESON_TAC [PROB_EVENT_SUBSET, sub_sigma_algebra, SUBSET], MATCH_MP_TAC SIGMA_ATOM_SUBSET THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIGMA_ATOM_CONTAINS THEN ASM_MESON_TAC [PROB_EVENT_SUBSET, sub_sigma_algebra, SUBSET]], DISCH_THEN (X_CHOOSE_THEN (← q r"B:A->bool") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"(B:A->bool) SUBSET a") MP_TAC THENL [UNDISCH_TAC (← q r"(B:A->bool) IN atoms_a") THEN EXPAND_TAC "atoms_a" THEN REWRITE_TAC [IN_ELIM_THM] THEN MESON_TAC [], ASM SET_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!S:(A->bool)->bool. FINITE S /\ S SUBSET atoms_a
       ==> expectation p (\x. cond_exp p G (X:A->real) x *
             indicator_fn (UNIONS S) x) =
           expectation p (\x. X x * indicator_fn (UNIONS S) x)") (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"atoms_a:((A->bool)->bool)") th) THEN ASM_REWRITE_TAC [SUBSET_REFL])) THEN REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL [DISCH_TAC THEN REWRITE_TAC [UNIONS_0] THEN MATCH_MP_TAC r3 THEN CONJ_TAC THENL [MATCH_MP_TAC SET_INTEGRAL_ZERO_ON_NULL THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SIMPLE THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC COND_EXP_SIMPLE_RV THEN ASM_REWRITE_TAC [], REWRITE_TAC [PROB_EMPTY_IN_EVENTS, PROB_EMPTY]], MATCH_MP_TAC SET_INTEGRAL_ZERO_ON_NULL THEN ASM_REWRITE_TAC [PROB_EMPTY_IN_EVENTS, PROB_EMPTY]], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"B:A->bool"), (← q r"S':(A->bool)->bool")] THEN STRIP_TAC THEN DISCH_TAC THEN REWRITE_TAC [UNIONS_INSERT] THEN SUBGOAL_THEN (← q r"(B:A->bool) IN atoms_a") ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(S':(A->bool)->bool) SUBSET atoms_a") ASSUME_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(B:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS S' IN prob_events (p:A prob_space)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"UNIONS S' IN (G:(A->bool)->bool)") MP_TAC THENL [MATCH_MP_TAC SIGMA_ALGEBRA_UNIONS_FINITE THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUBSET] THEN X_GEN_TAC (← q r"C:A->bool") THEN DISCH_TAC THEN USE_THEN "in_G" MATCH_MP_TAC THEN ASM SET_TAC [], ASM_MESON_TAC [sub_sigma_algebra, SUBSET]], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT B (UNIONS S':A->bool)") ASSUME_TAC THENL [REWRITE_TAC [DISJOINT, EXTENSION, NOT_IN_EMPTY, IN_INTER, IN_UNIONS] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [r2] THEN DISCH_TAC THEN REWRITE_TAC [NOT_EXISTS_THM, r1] THEN X_GEN_TAC (← q r"C:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"DISJOINT (B:A->bool) C") MP_TAC THENL [USE_THEN "pd" MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [SUBSET], ASM_MESON_TAC []], REWRITE_TAC [DISJOINT, EXTENSION, NOT_IN_EMPTY, IN_INTER] THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x. cond_exp p G (X:A->real) x *
         indicator_fn (UNIONS S') x) =
       expectation p (\x. X x * indicator_fn (UNIONS S') x)") (LABEL_TAC "ih_eq") THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN USE_THEN "is_atom" (MP_TAC o (SPEC (← q r"B:A->bool"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"w:A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"expectation p (\x. cond_exp p G (X:A->real) x *
         indicator_fn B x) =
       expectation p (\x. X x * indicator_fn B x)") (LABEL_TAC "atom_eq") THENL [SUBGOAL_THEN (← q r"B = sigma_atom G (w:A):A->bool") SUBST1_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC COND_EXP_ATOM_COND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!f:A->real. integrable p f ==>
      expectation p (\x. f x * indicator_fn (B UNION UNIONS S') x) =
      expectation p (\x. f x * indicator_fn B x) +
      expectation p (\x. f x * indicator_fn (UNIONS S':A->bool) x)") (LABEL_TAC "decomp") THENL [X_GEN_TAC (← q r"f:A->real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:A. f x * indicator_fn (B UNION UNIONS S') x) =
        (\x. f x * indicator_fn B x +
             f x * indicator_fn (UNIONS S':A->bool) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [indicator_fn, IN_UNION] THEN UNDISCH_TAC (← q r"DISJOINT B (UNIONS S':A->bool)") THEN REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"z:A"))) THEN MAP_EVERY ASM_CASES_TAC [(← q r"(z:A) IN B"), (← q r"(z:A) IN UNIONS S'")] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN USE_THEN "decomp" (MP_TAC o (SPEC (← q r"cond_exp p G (X:A->real)"))) THEN ANTS_TAC THENL [MATCH_MP_TAC COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN USE_THEN "decomp" (MP_TAC o (SPEC (← q r"X:A->real"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN REMOVE_THEN "atom_eq" SUBST1_TAC THEN REMOVE_THEN "ih_eq" SUBST1_TAC THEN REFL_TAC)

  let COND_EXP_TOWER ← prove
    r"!p:A prob_space G (X:A->real).
     sub_sigma_algebra p G /\ FINITE G /\ integrable p X
     ==> expectation p (cond_exp p G X) = expectation p X"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (cond_exp p G (X:A->real)) =
     expectation p (\x. cond_exp p G X x * indicator_fn (UNIONS G) x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID], ALL_TAC] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (X:A->real) =
     expectation p (\x. X x * indicator_fn (UNIONS G) x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"z:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID], ALL_TAC] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SIGMA_ALGEBRA_CARRIER])

  let COND_EXP_AGREES_SIMPLE ← prove
    r"!p:A prob_space G (X:A->real) x.
     sub_sigma_algebra p G /\ FINITE G /\ simple_rv p X /\
     x IN prob_carrier p
     ==> cond_exp p G X x = simple_cond_exp p G X x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [cond_exp, simple_cond_exp] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"UNIONS G = prob_carrier (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom G (x:A) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SIGMA_ATOM_IN_G, sub_sigma_algebra, SUBSET], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []])

  let COND_EXP_TAKE_OUT ← prove
    r"!p:A prob_space G (X:A->real) Y.
     sub_sigma_algebra p G /\ FINITE G /\
     integrable p X /\ integrable p (\x. Y x * X x) /\
     measurable_wrt p G Y
     ==> !x. x IN prob_carrier p /\ ~(prob p (sigma_atom G x) = &0)
         ==> cond_exp p G (\w. Y w * X w) x = Y x * cond_exp p G X x"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN REWRITE_TAC [cond_exp] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"expectation p (\y:A. ((Y:A->real) y * X y) * indicator_fn (sigma_atom G x) y) =
     Y x * expectation p (\y. X y * indicator_fn (sigma_atom G x) y)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\y:A. ((Y:A->real) y * (X:A->real) y) * indicator_fn (sigma_atom G x) y) =
      (\y. (Y:A->real) x * (X y * indicator_fn (sigma_atom G x) y))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"y:A") THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [SUBGOAL_THEN (← q r"(Y:A->real) y = Y x") SUBST1_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONSTANT_ON_ATOM THEN ASM_MESON_TAC [], REAL_ARITH_TAC], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_atom G (x:A) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SIGMA_ATOM_IN_G, sub_sigma_algebra, SUBSET], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(Y:A->real) x"), (← q r"\y:A. (X:A->real) y * indicator_fn (sigma_atom G x) y")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], BETA_TAC THEN REWRITE_TAC [REAL_MUL_ASSOC]], REWRITE_TAC [real_div, REAL_MUL_ASSOC]])

  let DOOB_MARTINGALE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"n <= SUC n")
    prove
      r"!p:A prob_space FF (X:A->real).
       filtration p FF /\ (!n. FINITE (FF n)) /\ integrable p X
       ==> martingale p FF (\n. cond_exp p (FF n) X)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [martingale] THEN SUBGOAL_THEN (← q r"!n. sub_sigma_algebra p ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [adapted] THEN GEN_TAC THEN BETA_TAC THEN MATCH_MP_TAC COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], GEN_TAC THEN BETA_TAC THEN MATCH_MP_TAC COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"expectation p (\x:A. cond_exp p (FF (SUC n)) (X:A->real) x *
          indicator_fn a x) =
        expectation p (\x. X x * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n:num"), (← q r"SUC n")])) THEN REWRITE_TAC [LE_REFL, r1] THEN ASM SET_TAC [], ALL_TAC] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC []])

  let POS_PART_SUB_LE_ABS ← prove
    r"!x a. pos_part(x - a) <= abs(x) + abs(a)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [pos_part, real_max] THEN COND_CASES_TAC THEN REAL_ARITH_TAC)

  let SIMPLE_UPCROSSING_EXPECTATION_BOUND_L1 ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n C.
     simple_submartingale p FF X /\ a < b /\
     (!n. simple_expectation p (\x. abs(X n x)) <= C)
     ==> (b - a) * simple_expectation p (\x. &(num_upcrossings X a b n x))
         <= C + abs(a)"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] SIMPLE_DOOB_UPCROSSING_INEQUALITY) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x:A. pos_part((X:num->A->real) n x - a))") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x:A. abs((X:num->A->real) n x) + abs(a))") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_POS_PART_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [SIMPLE_RV_CONST]], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [POS_PART_SUB_LE_ABS]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
    (\x:A. abs((X:num->A->real) n x) + abs(a)) =
    simple_expectation p (\x. abs(X n x)) + abs(a)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. abs((X:num->A->real) n x)"), (← q r"\x:A. abs(a:real)")] SIMPLE_EXPECTATION_ADD) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [SIMPLE_RV_CONST]], REWRITE_TAC [SIMPLE_EXPECTATION_CONST] THEN DISCH_THEN (fun th => REWRITE_TAC [th])], UNDISCH_TAC (← q r"!n. simple_expectation (p:A prob_space)
     (\x:A. abs((X:num->A->real) n x)) <= C") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REAL_ARITH_TAC])

  let SIMPLE_UPCROSSING_PROB_BOUND_L1 ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n C k.
     simple_submartingale p FF X /\ a < b /\
     (!n. simple_expectation p (\x. abs(X n x)) <= C) /\
     0 < k
     ==> prob p {x | x IN prob_carrier p /\
                     &(num_upcrossings X a b n x) >= &k}
         <= (C + abs(a)) / ((b - a) * &k)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv p (\x:A. &(num_upcrossings (X:num->A->real) a b n x))") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] SIMPLE_RV_NUM_UPCROSSINGS) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THEN ASM_REWRITE_TAC [], DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"n:num")))], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &k") ASSUME_TAC THENL [ASM_REWRITE_TAC [REAL_OF_NUM_LT], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p {x | x IN prob_carrier (p:A prob_space) /\
     &(num_upcrossings (X:num->A->real) a b n x) >= &k}
     <= simple_expectation p (\x. &(num_upcrossings X a b n x)) / &k") ASSUME_TAC THENL [MATCH_MP_TAC MARKOV_INEQUALITY_SIMPLE THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_POS], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < b - a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(b - a) * simple_expectation (p:A prob_space)
       (\x:A. &(num_upcrossings (X:num->A->real) a b n x)) <= C + abs(a:real)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num"), (← q r"C:real")] SIMPLE_UPCROSSING_EXPECTATION_BOUND_L1) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. &(num_upcrossings (X:num->A->real) a b n x))
     <= (C + abs(a:real)) / (b - a)") ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
       (\x:A. &(num_upcrossings (X:num->A->real) a b n x)) / &k
     <= (C + abs(a:real)) / ((b - a) * &k)") ASSUME_TAC THENL [REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REWRITE_TAC [(← GSYM real_div)], MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ASM_MESON_TAC [REAL_LE_TRANS])

  let SIMPLE_INFINITE_UPCROSSINGS_NULL_L1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"nn <= SUC nn")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b C.
       simple_submartingale p FF X /\ a < b /\
       (!n. simple_expectation p (\x. abs(X n x)) <= C)
       ==> !k. 0 < k ==>
           prob p (UNIONS {
             {x | x IN prob_carrier p /\ &(num_upcrossings X a b n x) >= &k}
           | n IN (:num)}) <= (C + abs(a)) / ((b - a) * &k)"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_UNIONS_INCREASING_BOUND THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"nn:num") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, real_ge, REAL_OF_NUM_LE] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NUM_UPCROSSINGS_MONO, LE_TRANS, r1], X_GEN_TAC (← q r"m:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"m:num"), (← q r"C:real"), (← q r"k:num")] SIMPLE_UPCROSSING_PROB_BOUND_L1) THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let SIMPLE_FINITE_UPCROSSINGS_AS_L1 ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b C.
     simple_submartingale p FF X /\ a < b /\
     (!n. simple_expectation p (\x. abs(X n x)) <= C)
     ==> almost_surely p
           {x | ?B:num. !n. num_upcrossings X a b n x <= B}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
       {x:A | x IN prob_carrier p /\
              &(num_upcrossings (X:num->A->real) a b n x) >= &(SUC k)}
     | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"(C + abs(a:real)) / (b - a)") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
       {x:A | x IN prob_carrier p /\
              &(num_upcrossings (X:num->A->real) a b n x) >= &(SUC j)}
       | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], SET_TAC []], SUBGOAL_THEN (← q r"(C + abs(a:real)) / (b - a) / &(SUC j) =
                     (C + abs a) / ((b - a) * &(SUC j))") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_ASSOC], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"C:real")] SIMPLE_INFINITE_UPCROSSINGS_NULL_L1) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC j"))) THEN REWRITE_TAC [LT_0]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS] THEN REWRITE_TAC [EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM, real_ge, REAL_OF_NUM_LE] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"k:num"))) THEN REWRITE_TAC [NOT_FORALL_THM, NOT_LE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") ASSUME_TAC) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC])

  let SIMPLE_SUBMARTINGALE_POS_PART ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real).
     simple_submartingale p FF X
     ==> simple_submartingale p FF (\n x. pos_part(X n x))"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN REWRITE_TAC [simple_submartingale] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [simple_adapted] THEN CONJ_TAC THENL [REWRITE_TAC [adapted] THEN GEN_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [pos_part] THEN ASM_CASES_TAC (← q r"v < &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ real_max ((X:num->A->real) n x) (&0) <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (fun (_ : thm) => ALL_TAC) MP_TAC) THEN REWRITE_TAC [real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC SIGMA_ALGEBRA_EMPTY THEN ASM_MESON_TAC [filtration, sub_sigma_algebra]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ real_max ((X:num->A->real) n x) (&0) <= v} =
                   {x | x IN prob_carrier p /\ X n x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THENL [POP_ASSUM MP_TAC THEN REWRITE_TAC [real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC], FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [simple_adapted])) THEN REWRITE_TAC [adapted, measurable_wrt] THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN REWRITE_TAC []]], GEN_TAC THEN SUBGOAL_THEN (← q r"{pos_part ((X:num->A->real) n x) | x IN prob_carrier (p:A prob_space)} =
                  IMAGE (\y. pos_part y) {X n x | x IN prob_carrier p}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"xx:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(X:num->A->real) n xx") THEN ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"xx:A") THEN ASM_REWRITE_TAC [], DISCH_THEN (X_CHOOSE_THEN (← q r"y:real") (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"xx:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"xx:A") THEN ASM_REWRITE_TAC []], MATCH_MP_TAC FINITE_IMAGE THEN FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [simple_adapted])) THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"n:num")))]], GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_POS_PART THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"&0")] SIMPLE_SUBMARTINGALE_POS_PART_STEP) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n:num"), (← q r"a:A->bool")])) THEN ASM_REWRITE_TAC [REAL_SUB_RZERO]])

  let SIMPLE_DOOB_MAXIMAL_POS_PART ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c n C.
     simple_submartingale p FF X /\ &0 < c /\
     (!n. simple_expectation p (\x. abs(X n x)) <= C)
     ==> c * prob p {x | x IN prob_carrier p /\
                         running_max (\m x. pos_part(X m x)) n x >= c}
         <= C"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"(\n x. pos_part((X:num->A->real) n x)):num->A->real"), (← q r"c:real"), (← q r"n:num")] DOOB_MAXIMAL_INEQUALITY) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"c * prob (p:A prob_space)
    {x:A | x IN prob_carrier p /\
           running_max (\n x. pos_part ((X:num->A->real) n x)) n x >= c} <=
    simple_expectation p ((\n x. pos_part (X n x)) n)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_SUBMARTINGALE_POS_PART THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [pos_part, real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space) ((\n x. pos_part ((X:num->A->real) n x)) n)") THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space) (\x:A. abs((X:num->A->real) n x))") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_POS_PART THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [pos_part, real_max] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ASM_REWRITE_TAC []])

  let FINITE_PREFIX_LOWER_BOUND ← prove
    r"!f:num->real. !N. ?L. !n. n < N ==> f n >= L"
    (GEN_TAC THEN INDUCT_TAC THENL [EXISTS_TAC (← q r"&0") THEN ARITH_TAC, FIRST_X_ASSUM (X_CHOOSE_TAC (← q r"L:real")) THEN EXISTS_TAC (← q r"min L ((f:num->real) N)") THEN X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [LT] THEN DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL [REAL_ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC]])

  -- @@RETURN BEGIN
  return { COND_EXP_CONDITIONING, COND_EXP_TOWER, COND_EXP_AGREES_SIMPLE,
           COND_EXP_TAKE_OUT, DOOB_MARTINGALE, POS_PART_SUB_LE_ABS,
           SIMPLE_UPCROSSING_EXPECTATION_BOUND_L1, SIMPLE_UPCROSSING_PROB_BOUND_L1,
           SIMPLE_INFINITE_UPCROSSINGS_NULL_L1, SIMPLE_FINITE_UPCROSSINGS_AS_L1,
           SIMPLE_SUBMARTINGALE_POS_PART, SIMPLE_DOOB_MAXIMAL_POS_PART,
           FINITE_PREFIX_LOWER_BOUND }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 3504 to 3763               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence06 where
  -- @@FIELDS
  FINITE_UPCROSSINGS_CONVERGENT_OR_MINUS_INF : thm
  SIMPLE_RUNNING_MAX_POS_PART_EVENT : thm
  RUNNING_MAX_MONO_SUC : thm
  RUNNING_MAX_GE : thm
  SIMPLE_RV_LE_EVENT : thm
  INTERS_UNIONS_IN_EVENTS : thm
  SIMPLE_RUNNING_MAX_NEG_PART_EVENT : thm
  SIMPLE_EXPECTATION_PARTITION : thm
  SIMPLE_SUBMARTINGALE_NEG_PART_MAXIMAL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence06 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence03 : MartingaleConvergence03) (BMartingaleConvergence05 : MartingaleConvergence05) :
    ExceptT String IO MartingaleConvergence06 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, TAUT, .. } := D
  let { DISJOINT, ETA_AX, EXTENSION, INDICATOR_FN_DISJOINT_UNION, IN_DIFF, IN_ELIM_THM,
        IN_INTER, IN_UNION, LE, LE_REFL, .. } := D.core1
  let { NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IMP, NOT_LE, PROB_ADDITIVE,
        PROB_CARRIER_IN_EVENTS, PROB_DIFF_IN_EVENTS, PROB_INDEXED_INTER_IN_EVENTS,
        PROB_INDEXED_UNION_IN_EVENTS, PROB_INTER_IN_EVENTS, PROB_UNION_IN_EVENTS,
        RATIONAL_NEG, RATIONAL_NUM, REAL_ABS_BOUNDS, REAL_ABS_POS, REAL_ADD_LDISTRIB, .. } := D.core2
  let { REAL_LE_REFL, REAL_LE_TRANS, REAL_MAX_GE, REAL_MUL_LNEG, REAL_MUL_RID,
        REAL_MUL_RZERO, REAL_OF_NUM_LT, RIGHT_FORALL_IMP_THM,
        RUNNING_MAX_EXCEEDS_IN_FILTRATION, SIGMA_ALGEBRA_COMPL, SIGMA_ALGEBRA_UNION,
        SIMPLE_EXPECTATION_ABS_LE, SIMPLE_EXPECTATION_ADD, SIMPLE_EXPECTATION_CMUL, .. } := D.core3
  let { SIMPLE_EXPECTATION_EXT, SIMPLE_EXPECTATION_INDICATOR, SIMPLE_EXPECTATION_MONO,
        SIMPLE_RV_ABS, SIMPLE_RV_CONST, SIMPLE_RV_INDICATOR, SIMPLE_RV_MUL,
        SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING, SUBSET, adapted, filtration,
        indicator_fn, measurable_wrt, random_variable, real_ge, running_max,
        simple_adapted, simple_rv, simple_submartingale, sub_sigma_algebra, .. } := D.core4
  let { BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT, UPCROSSING_COUNT_ITERATE, .. } := BMartingaleConvergence03
  let { FINITE_PREFIX_LOWER_BOUND, SIMPLE_SUBMARTINGALE_POS_PART, .. } := BMartingaleConvergence05
  -- @@SCOPE END

  let FINITE_UPCROSSINGS_CONVERGENT_OR_MINUS_INF ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"~(y <= --x) ==> --x <= y")
    let r2 ← TAUT (← q r"~(a /\ b) <=> a ==> ~b")
    let r3 ← REAL_ARITH (← q r"--a < --b <=> b < a")
    let r4 ← REAL_ARITH (← q r"--a < --b <=> b < a")
    prove
      r"!f M. (!n. (f:num->real) n <= M) /\
       (!a b. rational a /\ rational b /\ a < b
              ==> ?B. !n. upcrossing_count f a b n <= B)
       ==> (?L. (f ---> L) sequentially) \/
           (!K:num. ?N. !n. N <= n ==> f n <= --(&K))"
      (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"!K:num. ?N:num. !n. N <= n ==> (f:num->real) n <= --(&K)") THENL [ASM_REWRITE_TAC [], DISJ1_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_FORALL_THM])) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"K0:num")) THEN POP_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM])) THEN REWRITE_TAC [NOT_FORALL_THM, NOT_IMP] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!N:num. ?n. N <= n /\ (f:num->real) n >= --(&K0)") ASSUME_TAC THENL [X_GEN_TAC (← q r"N:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [real_ge] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(!N:num. ?n. N <= n /\ (f:num->real) n <= --(&(K0 + 1)))") MP_TAC THENL [DISCH_TAC THEN UNDISCH_TAC (← q r"!a b. rational a /\ rational b /\ a < b
        ==> (?B. !n. upcrossing_count (f:num->real) a b n <= B)") THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"--(&(K0 + 1))"), (← q r"--(&K0):real")])) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [MATCH_MP_TAC RATIONAL_NEG THEN REWRITE_TAC [RATIONAL_NUM], MATCH_MP_TAC RATIONAL_NEG THEN REWRITE_TAC [RATIONAL_NUM], REWRITE_TAC [r4, REAL_OF_NUM_LT] THEN ARITH_TAC], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:num")) THEN MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"--(&(K0 + 1))"), (← q r"--(&K0):real"), (← q r"SUC B")] UPCROSSING_COUNT_ITERATE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [r3, REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") MP_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"nn:num"))) THEN ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [NOT_FORALL_THM, NOT_EXISTS_THM, r2] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"N0:num")] FINITE_PREFIX_LOWER_BOUND) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"L:real")) THEN SUBGOAL_THEN (← q r"!n:num. abs((f:num->real) n) <= max (abs M) (max (&(K0 + 1)) (abs L))") ASSUME_TAC THENL [X_GEN_TAC (← q r"nn:num") THEN ASM_CASES_TAC (← q r"N0:num <= nn") THENL [REWRITE_TAC [REAL_ABS_BOUNDS] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"--(&(K0 + 1))") THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC r1 THEN UNDISCH_TAC (← q r"!n. N0 <= n ==> ~((f:num->real) n <= --(&(K0 + 1)))") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"nn:num"))) THEN ASM_REWRITE_TAC []], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"M:real") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"nn < N0:num") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM NOT_LE)] THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_ABS_BOUNDS] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"L:real") THEN CONJ_TAC THENL [REAL_ARITH_TAC, UNDISCH_TAC (← q r"!n. n < N0 ==> (f:num->real) n >= L") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"nn:num"))) THEN ASM_REWRITE_TAC [real_ge] THEN REAL_ARITH_TAC], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"M:real") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC]]], ALL_TAC] THEN MATCH_MP_TAC (← ISPECL [(← q r"f:num->real"), (← q r"max (abs M) (max (&(K0 + 1)) (abs (L:real)))")] BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT) THEN ASM_REWRITE_TAC []])

  let SIMPLE_RUNNING_MAX_POS_PART_EVENT ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c n.
     simple_submartingale p FF X
     ==> {x | x IN prob_carrier p /\
              running_max (\m x. pos_part(X m x)) n x >= c}
         IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (\m x. pos_part((X:num->A->real) m x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real")] SIMPLE_SUBMARTINGALE_POS_PART) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← REWRITE_RULE [simple_submartingale] th))) THEN DISCH_THEN (MP_TAC o (CONJUNCT1 o CONJUNCT2)) THEN REWRITE_TAC [simple_adapted] THEN DISCH_THEN (ACCEPT_TAC o CONJUNCT1), ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"(\m x. pos_part((X:num->A->real) m x)):num->A->real"), (← q r"c:real"), (← q r"n:num")] RUNNING_MAX_EXCEEDS_IN_FILTRATION) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN DISCH_THEN (MP_TAC o ((SPEC (← q r"n:num")) o CONJUNCT1)) THEN REWRITE_TAC [sub_sigma_algebra] THEN DISCH_THEN (MP_TAC o (CONJUNCT1 o CONJUNCT2)) THEN REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

  let RUNNING_MAX_MONO_SUC ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a <= max a b")
    prove
      r"!X:num->A->real. !n x.
       running_max X n x <= running_max X (SUC n) x"
      (REPEAT GEN_TAC THEN REWRITE_TAC [running_max] THEN REWRITE_TAC [r1])

  let RUNNING_MAX_GE ← prove
    r"!X:num->A->real. !n m x. m <= n ==> X m x <= running_max X n x"
    (GEN_TAC THEN INDUCT_TAC THENL [REPEAT GEN_TAC THEN REWRITE_TAC [(← CONJUNCT1 LE), running_max] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"m:num") THEN GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"m = SUC n") THENL [ASM_REWRITE_TAC [running_max] THEN REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"running_max (X:num->A->real) n x") THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REWRITE_TAC [running_max] THEN REAL_ARITH_TAC]]])

  let SIMPLE_RV_LE_EVENT ← prove
    r"!p:A prob_space (X:A->real) v.
     simple_rv p X
     ==> {x | x IN prob_carrier p /\ X x <= v} IN prob_events p"
    (REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [simple_rv])) THEN DISCH_THEN (MP_TAC o CONJUNCT1) THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN REWRITE_TAC [])

  let INTERS_UNIONS_IN_EVENTS ← prove
    r"!p (A:num->num->(A->bool)).
    (!k:num n:num. A k n IN prob_events p)
    ==> INTERS {UNIONS {A k n | n IN (:num)} | k IN (:num)}
        IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN ASM_REWRITE_TAC [])

  let SIMPLE_RUNNING_MAX_NEG_PART_EVENT ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c n.
     simple_submartingale p FF X
     ==> {x | x IN prob_carrier p /\
              running_max (\m x. max (--X m x) (&0)) n x >= c}
         IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [running_max] THEN ASM_CASES_TAC (← q r"c <= &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ max (--((X:num->A->real) 0 x)) (&0) >= c} =
       prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [SIMP_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&0") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], REWRITE_TAC [PROB_CARRIER_IN_EVENTS]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ max (--((X:num->A->real) 0 x)) (&0) >= c} =
       {x | x IN prob_carrier p /\ X 0 x <= --c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"~(c <= &0)") THEN REAL_ARITH_TAC, MATCH_MP_TAC SIMPLE_RV_LE_EVENT THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_submartingale]]], REWRITE_TAC [running_max] THEN ASM_CASES_TAC (← q r"c <= &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              max (running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x)
                  (max (--X (SUC n) x) (&0)) >= c} =
       prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [SIMP_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&0") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], REWRITE_TAC [PROB_CARRIER_IN_EVENTS]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              max (running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x)
                  (max (--X (SUC n) x) (&0)) >= c} =
       {x | x IN prob_carrier p /\
            running_max (\m x. max (--X m x) (&0)) n x >= c} UNION
       {x | x IN prob_carrier p /\ X (SUC n) x <= --c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, REAL_MAX_GE] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN EQ_TAC THENL [DISCH_THEN DISJ_CASES_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISJ2_TAC THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"~(c <= &0)") THEN REAL_ARITH_TAC, DISCH_THEN DISJ_CASES_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISJ2_TAC THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"~(c <= &0)") THEN REAL_ARITH_TAC], MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_LE_EVENT THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [simple_submartingale]]]]])

  let SIMPLE_EXPECTATION_PARTITION ← prove
    r"!p:A prob_space (X:A->real) (a:A->bool).
     simple_rv p X /\ a IN prob_events p
     ==> simple_expectation p X =
         simple_expectation p (\x. X x * indicator_fn a x) +
         simple_expectation p (\x. X x * indicator_fn (prob_carrier p DIFF a) x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (X:A->real) =
     simple_expectation p (\x. X x * indicator_fn a x +
                                X x * indicator_fn (prob_carrier p DIFF a) x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn, IN_DIFF] THEN ASM_CASES_TAC (← q r"(y:A) IN a") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC SIMPLE_EXPECTATION_ADD THEN CONJ_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [PROB_CARRIER_IN_EVENTS]])

  let SIMPLE_SUBMARTINGALE_NEG_PART_MAXIMAL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"m <= SUC m")
    prove
      r"!p:A prob_space FF X c (n:num) C.
       simple_submartingale p FF X /\ &0 < c /\
       (!n. simple_expectation p (\x. abs(X n x)) <= C)
       ==> c * prob p {x | x IN prob_carrier p /\
                           running_max (\m x. max (--(X m x)) (&0)) n x >= c}
           <= &2 * C"
      (REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF X") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. {x:A | x IN prob_carrier p /\
                 running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x >= c}
           IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [INDUCT_TAC THENL [REWRITE_TAC [running_max] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ max (--((X:num->A->real) 0 x)) (&0) >= c} =
         {x | x IN prob_carrier p /\ X 0 x <= --c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC, FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [adapted])) THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"0"))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"--c:real"))) THEN REWRITE_TAC []], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
                running_max (\m x. max (--((X:num->A->real) m x)) (&0)) (SUC n) x >= c} =
         {x | x IN prob_carrier p /\
              running_max (\m x. max (--X m x) (&0)) n x >= c} UNION
         {x | x IN prob_carrier p /\ X (SUC n) x <= --c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNION, IN_ELIM_THM, running_max, REAL_MAX_GE] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN EQ_TAC THENL [DISCH_THEN DISJ_CASES_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISJ2_TAC THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC, DISCH_THEN DISJ_CASES_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISJ2_TAC THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC], MATCH_MP_TAC SIGMA_ALGEBRA_UNION THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") MP_TAC THENL [ASM_MESON_TAC [filtration, LE, LE_REFL], ALL_TAC] THEN ASM SET_TAC [], FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [adapted])) THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"--c:real"))) THEN REWRITE_TAC []]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. {x:A | x IN prob_carrier p /\
                 running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x >= c}
           IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN ABBREV_TAC (← q r"A = \n. {x:A | x IN prob_carrier p /\
                      running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x >= c}") THEN ABBREV_TAC (← q r"B = \n. prob_carrier (p:A prob_space) DIFF (A:num->(A->bool)) n") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x >= c} =
       (A:num->(A->bool)) n") SUBST1_TAC THENL [EXPAND_TAC "A" THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. (B:num->(A->bool)) m IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "B" THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [PROB_CARRIER_IN_EVENTS] THEN EXPAND_TAC "A" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. (A:num->(A->bool)) m IN (FF:num->(A->bool)->bool) m") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "A" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. (A:num->(A->bool)) m IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "A" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. simple_rv (p:A prob_space)
             (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. simple_expectation (p:A prob_space)
             (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) <= C") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
          (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) <=
        simple_expectation p (\x. abs(X m x))") MP_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO] THENL [REAL_ARITH_TAC, REWRITE_TAC [REAL_ABS_POS]], MP_TAC (← SPEC (← q r"m:num") (← ASSUME (← q r"!n. simple_expectation (p:A prob_space) (\x. abs ((X:num->A->real) n x)) <= C"))) THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. simple_expectation (p:A prob_space)
             (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x)
           >= --C + c * prob p ((A:num->(A->bool)) m)") ASSUME_TAC THENL [INDUCT_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) 0"), (← q r"(A:num->(A->bool)) 0")] SIMPLE_EXPECTATION_PARTITION) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) DIFF (A:num->(A->bool)) 0 = B 0") SUBST1_TAC THENL [EXPAND_TAC "B" THEN REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. (X:num->A->real) 0 x * indicator_fn ((A:num->(A->bool)) 0) x)
         <= --c * prob p (A 0)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x. --c * indicator_fn ((A:num->(A->bool)) 0) x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN REWRITE_TAC [SIMPLE_RV_CONST] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"--c * prob (p:A prob_space) ((A:num->(A->bool)) 0) =
          simple_expectation p (\x. --c * indicator_fn (A 0) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. --c * indicator_fn ((A:num->(A->bool)) 0) x) =
           --c * simple_expectation p (indicator_fn (A 0))") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_CMUL THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], AP_TERM_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO, REAL_LE_REFL] THEN UNDISCH_TAC (← q r"(y:A) IN (A:num->(A->bool)) 0") THEN EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM, running_max] THEN STRIP_TAC THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) ((X:num->A->real) 0) >= --C") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) 0")] SIMPLE_EXPECTATION_ABS_LE) THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPEC (← q r"0") (← ASSUME (← q r"!n. simple_expectation (p:A prob_space)
         (\x. abs((X:num->A->real) n x)) <= C"))) THEN REAL_ARITH_TAC, ALL_TAC] THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, ABBREV_TAC (← q r"D = (B:num->(A->bool)) m INTER
             {x:A | x IN prob_carrier p /\ (X:num->A->real) (SUC m) x <= --c}") THEN SUBGOAL_THEN (← q r"(B:num->(A->bool)) (SUC m) = B m DIFF D") ASSUME_TAC THENL [EXPAND_TAC "D" THEN EXPAND_TAC "B" THEN EXPAND_TAC "A" THEN REWRITE_TAC [EXTENSION, IN_DIFF, IN_INTER, IN_ELIM_THM, running_max, REAL_MAX_GE] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"D:A->bool IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "D" THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_LE_EVENT THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT ((A:num->(A->bool)) m) D") ASSUME_TAC THENL [EXPAND_TAC "D" THEN EXPAND_TAC "B" THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:num->(A->bool)) (SUC m) = A m UNION D") ASSUME_TAC THENL [EXPAND_TAC "D" THEN EXPAND_TAC "B" THEN EXPAND_TAC "A" THEN REWRITE_TAC [EXTENSION, IN_UNION, IN_INTER, IN_DIFF, IN_ELIM_THM, running_max, REAL_MAX_GE] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((A:num->(A->bool)) (SUC m)) =
         prob p (A m) + prob p D") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_ADDITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(B:num->(A->bool)) m IN (FF:num->(A->bool)->bool) m") ASSUME_TAC THENL [EXPAND_TAC "B" THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) DIFF (A:num->(A->bool)) m =
                      UNIONS ((FF:num->(A->bool)->bool) m) DIFF A m") SUBST1_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC [filtration, sub_sigma_algebra], MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_MESON_TAC [filtration, sub_sigma_algebra]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) <=
         simple_expectation p
           (\x. X (SUC m) x * indicator_fn (B m) x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"m:num"), (← q r"SUC m"), (← q r"(B:num->(A->bool)) m")] SIMPLE_SUBMARTINGALE_LOCALIZED_INCREASING) THEN ASM_REWRITE_TAC [r1], ALL_TAC] THEN SUBGOAL_THEN (← q r"(B:num->(A->bool)) m = B (SUC m) UNION D") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN EXPAND_TAC "D" THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT ((B:num->(A->bool)) (SUC m)) D") ASSUME_TAC THENL [REWRITE_TAC [DISJOINT] THEN UNDISCH_TAC (← q r"(B:num->(A->bool)) (SUC m) = B m DIFF D") THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. (X:num->A->real) (SUC m) x * indicator_fn ((B:num->(A->bool)) m) x) =
         simple_expectation p
           (\x. X (SUC m) x * indicator_fn (B (SUC m)) x) +
         simple_expectation p
           (\x. X (SUC m) x * indicator_fn D x)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
            (\x. (X:num->A->real) (SUC m) x * indicator_fn ((B:num->(A->bool)) m) x) =
          simple_expectation p
            (\x. X (SUC m) x * indicator_fn (B (SUC m)) x +
                 X (SUC m) x * indicator_fn D x)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [(← GSYM REAL_ADD_LDISTRIB)] THEN AP_TERM_TAC THEN UNDISCH_TAC (← q r"(B:num->(A->bool)) m = B (SUC m) UNION D") THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC INDICATOR_FN_DISJOINT_UNION THEN FIRST_ASSUM ACCEPT_TAC, MATCH_MP_TAC SIMPLE_EXPECTATION_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space)
           (\x. (X:num->A->real) (SUC m) x * indicator_fn D x) <=
         --c * prob p D") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"--c * prob (p:A prob_space) D =
          simple_expectation p (\x. --c * indicator_fn D x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x. --c * indicator_fn D x) =
           --c * simple_expectation p (indicator_fn D)") SUBST1_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_CMUL THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], AP_TERM_TAC THEN MATCH_MP_TAC SIMPLE_EXPECTATION_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST], MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO, REAL_LE_REFL] THEN UNDISCH_TAC (← q r"(y:A) IN D") THEN EXPAND_TAC "D" THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM (fun (_ : thm) => ALL_TAC) THEN POP_ASSUM (fun (_ : thm) => ALL_TAC) THEN POP_ASSUM MP_TAC THEN POP_ASSUM (fun (_ : thm) => ALL_TAC) THEN POP_ASSUM (fun th => REWRITE_TAC [th, REAL_ADD_LDISTRIB, REAL_MUL_LNEG]) THEN UNDISCH_TAC (← q r"simple_expectation (p:A prob_space)
           (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) >=
         --C + c * prob p ((A:num->(A->bool)) m)") THEN REAL_ARITH_TAC], ALL_TAC] THEN MP_TAC (← SPEC (← q r"n:num") (← ASSUME (← q r"!m. simple_expectation (p:A prob_space)
                 (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) >=
               --C + c * prob p ((A:num->(A->bool)) m)"))) THEN MP_TAC (← SPEC (← q r"n:num") (← ASSUME (← q r"!m. simple_expectation (p:A prob_space)
                 (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) <= C"))) THEN REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { FINITE_UPCROSSINGS_CONVERGENT_OR_MINUS_INF, SIMPLE_RUNNING_MAX_POS_PART_EVENT,
           RUNNING_MAX_MONO_SUC, RUNNING_MAX_GE, SIMPLE_RV_LE_EVENT,
           INTERS_UNIONS_IN_EVENTS, SIMPLE_RUNNING_MAX_NEG_PART_EVENT,
           SIMPLE_EXPECTATION_PARTITION, SIMPLE_SUBMARTINGALE_NEG_PART_MAXIMAL }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 4110 to 4822               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence07 where
  -- @@FIELDS
  SIMPLE_MARTINGALE_CONVERGENCE_L1_BOUNDED : thm
  SIMPLE_UI_SUBMARTINGALE_CONVERGENCE_AS : thm
  SIMPLE_EXPECTATION_NULL_EVENT : thm
  UP_PHASE_WHEN_LE_A : thm
  UP_PHASE_1_NOT_GE_B : thm
  DC_PHASE_STAYS_1 : thm
  DC_RESTART : thm
  DC_CONTINUATION : thm
  DC_PHASE_SHIFT : thm
  UP_PHASE_01 : thm
  UC_PREFIX : thm
  UC_INCREMENT_PHASE_CHANGE : thm
  UC_COMPLETES : thm
  DC_LE_REV_UC_CASE_LT : thm
  DC_LE_REV_UC_CASE_GE : thm
  DC_LE_REV_UC : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence07 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence02 : MartingaleConvergence02) (BMartingaleConvergence03 : MartingaleConvergence03) (BMartingaleConvergence05 : MartingaleConvergence05) (BMartingaleConvergence06 : MartingaleConvergence06) :
    ExceptT String IO MartingaleConvergence07 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        CONTR_TAC, INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, TAUT, .. } := D
  let { ADD_0, ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER,
        ALMOST_SURELY_SUBSET, BETA_THM, ETA_AX, EXISTS_IN_IMAGE,
        EXPECTATION_SIMPLE_AGREE, EXTENSION, FORALL_IN_IMAGE, IMP_IMP, IN, IN_ELIM_THM,
        IN_IMAGE, IN_INTER, IN_INTERS, IN_UNIONS, IN_UNIV, LE_REFL, LE_TRANS, .. } := D.core1
  let { LT_0, NOT_EXISTS_THM, NOT_FORALL_THM, NUMPAIR_DEST,
        PROB_INDEXED_UNION_IN_EVENTS, PROB_MONO, PROB_POSITIVE, REAL_ABS_1,
        REAL_ABS_MUL, REAL_ABS_NUM, .. } := D.core2
  let { REAL_LE_RDIV_EQ, REAL_LE_REFL, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_IMP_LE,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_MUL_SYM, REAL_NOT_LE, REAL_NOT_LT,
        REAL_OF_NUM_LT, SIMPLE_EXPECTATION_ABS_LE, SIMPLE_EXPECTATION_CMUL, .. } := D.core3
  let { SIMPLE_EXPECTATION_INDICATOR, SIMPLE_EXPECTATION_MONO, SIMPLE_IMAGE,
        SIMPLE_RV_ABS, SIMPLE_RV_BOUNDED, SIMPLE_RV_CONST, SIMPLE_RV_INDICATOR,
        SIMPLE_RV_MUL, SUBSET, SUB_0, UI_IMP_L1_BOUNDED, almost_surely, indicator_fn,
        null_event, num_WF, num_WOP, real_ge, real_gt, real_max, simple_adapted,
        simple_submartingale, .. } := D.core4
  let { UPCROSSING_COUNT_INCREASING, downcrossing_count, downcrossing_phase,
        num_upcrossings, pos_part, upcrossing_count, upcrossing_phase, .. } := BMartingaleConvergence01
  let { PROB_UNIONS_INCREASING_BOUND, REAL_EQ_0_FROM_INV_BOUND, .. } := BMartingaleConvergence02
  let { ALMOST_SURELY_UNIV, RATIONAL_ENUMERATION, .. } := BMartingaleConvergence03
  let { SIMPLE_DOOB_MAXIMAL_POS_PART, SIMPLE_FINITE_UPCROSSINGS_AS_L1, .. } := BMartingaleConvergence05
  let { FINITE_UPCROSSINGS_CONVERGENT_OR_MINUS_INF, INTERS_UNIONS_IN_EVENTS,
        RUNNING_MAX_GE, RUNNING_MAX_MONO_SUC, SIMPLE_RUNNING_MAX_NEG_PART_EVENT,
        SIMPLE_RUNNING_MAX_POS_PART_EVENT, SIMPLE_RV_LE_EVENT,
        SIMPLE_SUBMARTINGALE_NEG_PART_MAXIMAL, .. } := BMartingaleConvergence06
  -- @@SCOPE END

  let SIMPLE_MARTINGALE_CONVERGENCE_L1_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"~(a /\ b) <=> a ==> ~b")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) C.
       simple_submartingale p FF X /\
       (!n. simple_expectation p (\x. abs(X n x)) <= C)
       ==> almost_surely p
             {x | ?L. ((\n. X n x) ---> L) sequentially}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [simple_submartingale, simple_adapted], ALL_TAC] THEN MP_TAC RATIONAL_ENUMERATION THEN DISCH_THEN (X_CHOOSE_TAC (← q r"g:num->real")) THEN SUBGOAL_THEN (← q r"!k. almost_surely (p:A prob_space)
         {x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
                (?B. !n. num_upcrossings (X:num->A->real)
                           (g(NUMFST k)) (g(NUMSND k)) n x <= B)}") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN ASM_CASES_TAC (← q r"(g:num->real)(NUMFST k) < g(NUMSND k)") THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?B. !n. num_upcrossings (X:num->A->real)
                    ((g:num->real)(NUMFST k)) (g(NUMSND k)) n x <= B}") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_FINITE_UPCROSSINGS_AS_L1 THEN MAP_EVERY EXISTS_TAC [(← q r"FF:num->(A->bool)->bool"), (← q r"C:real")] THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []], SUBGOAL_THEN (← q r"{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
                (?B. !n. num_upcrossings (X:num->A->real)
                           (g(NUMFST k)) (g(NUMSND k)) n x <= B)} = (:A)") (fun th => REWRITE_TAC [th, ALMOST_SURELY_UNIV]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIV] THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely (p:A prob_space)
         (INTERS {{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
                (?B. !n. num_upcrossings (X:num->A->real)
                           (g(NUMFST k)) (g(NUMSND k)) n x <= B)}
               | k IN (:num)})") ASSUME_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely (p:A prob_space)
         {x:A | ?M. !n. pos_part((X:num->A->real) n x) <= M}") ASSUME_TAC THENL [REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
       {x:A | x IN prob_carrier p /\
              running_max (\m x. pos_part ((X:num->A->real) m x)) n x
              >= &(SUC k)}
     | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
            running_max (\m x. pos_part ((X:num->A->real) m x)) n x
            >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"C:real") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
             running_max (\m x. pos_part ((X:num->A->real) m x)) n x
             >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
          {x:A | x IN prob_carrier p /\
                 running_max (\m x. pos_part ((X:num->A->real) m x)) n x
                 >= &(SUC j)} | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
               running_max (\m x. pos_part ((X:num->A->real) m x)) n x
               >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_INTERS, SIMPLE_IMAGE, FORALL_IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN DISCH_THEN (MP_TAC o (SPEC (← q r"j:num"))) THEN REWRITE_TAC []], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | x IN prob_carrier p /\
             running_max (\m x. pos_part ((X:num->A->real) m x)) n x
             >= &(SUC j)}"), (← q r"C / &(SUC j)")] PROB_UNIONS_INCREASING_BOUND) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], GEN_TAC THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"running_max (\m x. pos_part ((X:num->A->real) m x))
                        n (x:A)") THEN REWRITE_TAC [RUNNING_MAX_MONO_SUC] THEN FIRST_X_ASSUM (ACCEPT_TAC o (REWRITE_RULE [real_ge])), X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"&(SUC j)"), (← q r"nn:num"), (← q r"C:real")] SIMPLE_DOOB_MAXIMAL_POS_PART) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_OF_NUM_LT, LT_0] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM]))) THEN REWRITE_TAC [NOT_FORALL_THM, REAL_NOT_LE] THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"&(SUC k)"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"nn:num")) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"(\m x. pos_part ((X:num->A->real) m x)) nn x") THEN CONJ_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC RUNNING_MAX_GE THEN REWRITE_TAC [LE_REFL]], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely (p:A prob_space)
         {x:A | ?K:num. !N:num. ?n. N <= n /\
                (X:num->A->real) n x > --(&K)}") ASSUME_TAC THENL [REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"INTERS
       {UNIONS {{x:A | x IN prob_carrier p /\
                       (X:num->A->real) n x <= --(&(SUC k))}
                | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
            (X:num->A->real) n x <= --(&(SUC k))}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_LE_EVENT THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"&2 * C") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
             (X:num->A->real) n x <= --(&(SUC k))}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_LE_EVENT THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
             {x:A | x IN prob_carrier p /\
                    running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x
                    >= &(SUC k)}
             | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
               (X:num->A->real) n x <= --(&(SUC k))}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SIMPLE_RV_LE_EVENT THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_INTERS, SIMPLE_IMAGE, FORALL_IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"k:num"))) THEN REWRITE_TAC [IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(\m x. max (--((X:num->A->real) m x)) (&0)) nn (x:A)") THEN CONJ_TAC THENL [BETA_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"--((X:num->A->real) nn x)") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], MATCH_MP_TAC RUNNING_MAX_GE THEN REWRITE_TAC [LE_REFL]]], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | x IN prob_carrier p /\
             running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x
             >= &(SUC k)}"), (← q r"(&2 * C) / &(SUC k)")] PROB_UNIONS_INCREASING_BOUND) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], GEN_TAC THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"running_max (\m x. max (--((X:num->A->real) m x)) (&0))
                        n (x:A)") THEN REWRITE_TAC [RUNNING_MAX_MONO_SUC] THEN FIRST_X_ASSUM (ACCEPT_TAC o (REWRITE_RULE [real_ge])), X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"&(SUC k)"), (← q r"nn:num"), (← q r"C:real")] SIMPLE_SUBMARTINGALE_NEG_PART_MAXIMAL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_OF_NUM_LT, LT_0] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM]))) THEN REWRITE_TAC [NOT_FORALL_THM, NOT_EXISTS_THM, r1, real_gt, REAL_NOT_LT] THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"SUC k"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N0:num") (MP_TAC o (SPEC (← q r"N0:num")))) THEN REWRITE_TAC [LE_REFL] THEN DISCH_TAC THEN EXISTS_TAC (← q r"N0:num") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"(INTERS {{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
                (?B. !n. num_upcrossings (X:num->A->real)
                           (g(NUMFST k)) (g(NUMSND k)) n x <= B)}
               | k IN (:num)}) INTER
       {x:A | ?M. !n. pos_part((X:num->A->real) n x) <= M} INTER
       {x:A | ?K:num. !N:num. ?n. N <= n /\ X n x > --(&K)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC []], REWRITE_TAC [IN_ELIM_THM, IN_INTER, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q r"M0:real")) (X_CHOOSE_TAC (← q r"K0:num")))) THEN SUBGOAL_THEN (← q r"!k. (g:num->real)(NUMFST k) < g(NUMSND k)
            ==> ?B. !n. num_upcrossings (X:num->A->real)
                          (g(NUMFST k)) (g(NUMSND k)) n x <= B") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{x:A | (g:num->real)(NUMFST (k:num)) < g(NUMSND k) ==>
                (?B. !n. num_upcrossings (X:num->A->real)
                           (g(NUMFST k)) (g(NUMSND k)) n x <= B)}"))) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"k:num") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. (X:num->A->real) n x <= M0") ASSUME_TAC THENL [X_GEN_TAC (← q r"nn:num") THEN UNDISCH_TAC (← q r"!n:num. pos_part ((X:num->A->real) n x) <= M0") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"nn:num"))) THEN REWRITE_TAC [pos_part, real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\n:num. (X:num->A->real) n x"), (← q r"M0:real")] FINITE_UPCROSSINGS_CONVERGENT_OR_MINUS_INF) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?i:num. (g:num->real) i = a") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"a:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?j:num. (g:num->real) j = b") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"b:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"!k:num. (g:num->real)(NUMFST k) < g(NUMSND k)
                   ==> (?B. !n. num_upcrossings (X:num->A->real)
                                  (g(NUMFST k)) (g(NUMSND k)) n x <= B)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"NUMPAIR (i:num) (j:num)"))) THEN REWRITE_TAC [NUMPAIR_DEST] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:num")) THEN EXISTS_TAC (← q r"B:num") THEN X_GEN_TAC (← q r"n:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [num_upcrossings], ALL_TAC] THEN DISCH_THEN (DISJ_CASES_THEN2 ACCEPT_TAC MP_TAC) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"F") CONTR_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"K0:num"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N0:num") ASSUME_TAC) THEN UNDISCH_TAC (← q r"!N:num. ?n:num. N <= n /\ (X:num->A->real) n x > --(&K0)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N0:num"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n0:num") STRIP_ASSUME_TAC) THEN UNDISCH_TAC (← q r"!n:num. N0 <= n ==> (X:num->A->real) n x <= --(&K0)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n0:num"))) THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(X:num->A->real) n0 x > --(&K0)") THEN REWRITE_TAC [real_gt] THEN REAL_ARITH_TAC])

  let SIMPLE_UI_SUBMARTINGALE_CONVERGENCE_AS ← prove
    r"!p:A prob_space FF X.
    uniformly_integrable p X /\ simple_submartingale p FF X
    ==> almost_surely p {x | ?L. ((\n. X n x) ---> L) sequentially}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP UI_IMP_L1_BOUNDED)) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"C:real")) THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"C:real")] SIMPLE_MARTINGALE_CONVERGENCE_L1_BOUNDED) THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_submartingale (p:A prob_space) FF (X:num->A->real)") THEN SIMP_TAC [simple_submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_expectation (p:A prob_space) (\x:A. abs((X:num->A->real) n x)) =
                expectation p (\x. abs(X n x))") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXPECTATION_SIMPLE_AGREE THEN MATCH_MP_TAC SIMPLE_RV_ABS THEN ASM_REWRITE_TAC [ETA_AX], ASM_REWRITE_TAC []])

  let SIMPLE_EXPECTATION_NULL_EVENT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs(x) <= &0 ==> x = &0")
    prove
      r"!p:A prob_space f a.
      simple_rv p f /\ a IN prob_events p /\ prob p a = &0
      ==> simple_expectation p (\x. f x * indicator_fn a x) = &0"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. (f:A->real) x * indicator_fn a x)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (\x:A. abs((f:A->real) x))") (fun th => tactic_of do pure (MP_TAC (← MATCH_MP SIMPLE_RV_BOUNDED th))) THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN REWRITE_TAC [BETA_THM] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:real")) THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
      (\x:A. abs((f:A->real) x * indicator_fn a x))") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_ABS_LE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
      (\x:A. M * indicator_fn (a:A->bool) x)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_MUL THEN CONJ_TAC THENL [REWRITE_TAC [SIMPLE_RV_CONST], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, REAL_ABS_MUL] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_ABS_1, REAL_MUL_RID] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [BETA_THM], REWRITE_TAC [REAL_ABS_NUM, REAL_MUL_RZERO] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space) (indicator_fn (a:A->bool))") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_CMUL, ETA_AX] THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_INDICATOR] THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL])

  let UP_PHASE_WHEN_LE_A ← prove
    r"!g:num->real a b m. g m <= a /\ a < b ==> upcrossing_phase g a b m = 1"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_phase] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [upcrossing_phase] THEN STRIP_TAC THEN COND_CASES_TAC THENL [ASM_REWRITE_TAC [], COND_CASES_TAC THENL [SUBGOAL_THEN (← q r"F") (fun th => REWRITE_TAC [th]) THEN ASM_REAL_ARITH_TAC, REWRITE_TAC []]]])

  let UP_PHASE_1_NOT_GE_B ← prove
    r"!g:num->real a b n. a < b ==> ~(upcrossing_phase g a b n = 1 /\ g n >= b)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_phase] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN TRY ARITH_TAC THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [upcrossing_phase] THEN REPEAT COND_CASES_TAC THEN REWRITE_TAC [] THEN TRY ARITH_TAC THEN ASM_REAL_ARITH_TAC])

  let DC_PHASE_STAYS_1 ← prove
    r"!f:num->real a b k. downcrossing_phase f a b 0 = 1 /\
   (!j. j <= k ==> f j > a) ==>
   downcrossing_phase f a b k = 1 /\ downcrossing_count f a b k = 0"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [downcrossing_phase, downcrossing_count] THEN MESON_TAC [], STRIP_TAC THEN SUBGOAL_THEN (← q r"downcrossing_phase f a b k = 1 /\ downcrossing_count f a b k = 0") STRIP_ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REWRITE_TAC [downcrossing_phase, downcrossing_count] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"~((f:num->real)(SUC k) <= a)") (fun th => REWRITE_TAC [th]) THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"SUC k"))) THEN REWRITE_TAC [LE_REFL] THEN REAL_ARITH_TAC, ARITH_TAC]]])

  let DC_RESTART ← prove
    r"!f:num->real a b u. downcrossing_phase f a b 0 = 1 /\
   (!j. j < u ==> f j > a) /\ 1 <= u /\ f u <= a ==>
   downcrossing_phase f a b u = 0 /\ downcrossing_count f a b u = 1"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?v. u = SUC v") (CHOOSE_THEN SUBST_ALL_TAC) THENL [EXISTS_TAC (← q r"u - 1") THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"downcrossing_phase f a b v = 1 /\ downcrossing_count f a b v = 0") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC DC_PHASE_STAYS_1 THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REWRITE_TAC [downcrossing_phase, downcrossing_count] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(f:num->real)(SUC v) <= a") (fun th => REWRITE_TAC [th]) THENL [ASM_REWRITE_TAC [], ARITH_TAC]])

  let DC_CONTINUATION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"SUC(u + SUC k) = u + SUC(SUC k)")
    let r2 ← ARITH_RULE (← q r"u + SUC(SUC k) = SUC(u + SUC k)")
    let r3 ← ARITH_RULE (← q r"u + SUC 0 = SUC u")
    prove
      r"!k f:num->real a b u. downcrossing_phase f a b u = 0 /\ ~(f u >= b) ==>
     downcrossing_phase f a b (u + SUC k) =
       downcrossing_phase (\n. f(u + n)) a b (SUC k) /\
     downcrossing_count f a b (u + SUC k) =
       downcrossing_count f a b u + downcrossing_count (\n. f(u + n)) a b (SUC k)"
      (INDUCT_TAC THENL [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [r3] THEN ONCE_REWRITE_TAC [downcrossing_phase] THEN ONCE_REWRITE_TAC [downcrossing_count] THEN ONCE_REWRITE_TAC [downcrossing_phase, downcrossing_count] THEN REWRITE_TAC [BETA_THM, ADD_0] THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"u:num")])) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN REWRITE_TAC [r2] THEN ONCE_REWRITE_TAC [downcrossing_phase] THEN ONCE_REWRITE_TAC [downcrossing_count] THEN REWRITE_TAC [BETA_THM] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [r1] THEN ARITH_TAC])

  let DC_PHASE_SHIFT ← prove
    r"!f:num->real a b k. downcrossing_phase f a b 0 = 0 ==>
   downcrossing_phase f a b (SUC k) = downcrossing_phase (\n. f(SUC n)) a b k /\
   downcrossing_count f a b (SUC k) = downcrossing_count (\n. f(SUC n)) a b k"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [DISCH_TAC THEN ONCE_REWRITE_TAC [downcrossing_phase] THEN ONCE_REWRITE_TAC [downcrossing_count] THEN REWRITE_TAC [BETA_THM, downcrossing_count] THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_imp z2))))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ONCE_REWRITE_TAC [downcrossing_phase] THEN ONCE_REWRITE_TAC [downcrossing_count] THEN REWRITE_TAC [BETA_THM] THEN ASM_REWRITE_TAC [] THEN ARITH_TAC])

  let UP_PHASE_01 ← prove
    r"!g:num->real a b n. upcrossing_phase g a b n = 0 \/ upcrossing_phase g a b n = 1"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_phase] THEN COND_CASES_TAC THEN REWRITE_TAC [], ONCE_REWRITE_TAC [upcrossing_phase] THEN FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT (COND_CASES_TAC THEN REWRITE_TAC [])])

  let UC_PREFIX ← prove
    r"!n f g:num->real a b. (!k. k <= n ==> f k = g k) ==>
    upcrossing_phase f a b n = upcrossing_phase g a b n /\
    upcrossing_count f a b n = upcrossing_count g a b n"
    (INDUCT_TAC THENL [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [upcrossing_phase, upcrossing_count] THEN SUBGOAL_THEN (← q r"(f:num->real) 0 = g 0") (fun th => REWRITE_TAC [th]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC, REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"f:num->real"), (← q r"g:num->real"), (← q r"a:real"), (← q r"b:real")])) THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, STRIP_TAC] THEN ONCE_REWRITE_TAC [upcrossing_phase] THEN ONCE_REWRITE_TAC [upcrossing_count] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(f:num->real)(SUC n) = g(SUC n)") (fun th => REWRITE_TAC [th]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC])

  let UC_INCREMENT_PHASE_CHANGE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"~(1 = 0)")
    prove
      r"!n g:num->real a b m. upcrossing_phase g a b m = 1 /\
     upcrossing_phase g a b n = 0 /\ m < n ==>
     upcrossing_count g a b n >= upcrossing_count g a b m + 1"
      (INDUCT_TAC THENL [ARITH_TAC, ALL_TAC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [upcrossing_count] THEN MP_TAC (← SPECL [(← q r"g:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] UP_PHASE_01) THEN STRIP_TAC THENL [ASM_CASES_TAC (← q r"m < n:num") THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"g:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"m:num")])) THEN ASM_REWRITE_TAC [] THEN ARITH_TAC, SUBGOAL_THEN (← q r"m = n:num") (fun th => tactic_of do pure (ASM_MESON_TAC [th, (← ARITH_RULE (← q r"~(1 = 0)"))])) THEN ASM_ARITH_TAC], SUBGOAL_THEN (← q r"(g:num->real)(SUC n) >= b") ASSUME_TAC THENL [UNDISCH_TAC (← q r"upcrossing_phase g a b (SUC n) = 0") THEN ONCE_REWRITE_TAC [upcrossing_phase] THEN ASM_REWRITE_TAC [r1] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN ARITH_TAC, ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"upcrossing_count g a b m <= upcrossing_count g a b n") MP_TAC THENL [MATCH_MP_TAC UPCROSSING_COUNT_INCREASING THEN ASM_ARITH_TAC, ARITH_TAC]]])

  let UC_COMPLETES ← prove
    r"!g:num->real a b m n.
   g m <= a /\ g n >= b /\ a < b /\ m < n
   ==> upcrossing_count g a b n >= upcrossing_count g a b m + 1"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"upcrossing_phase g a b m = 1") ASSUME_TAC THENL [MATCH_MP_TAC UP_PHASE_WHEN_LE_A THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"g:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] UP_PHASE_01) THEN STRIP_TAC THENL [MP_TAC (← SPECL [(← q r"n:num"), (← q r"g:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"m:num")] UC_INCREMENT_PHASE_CHANGE) THEN ASM_REWRITE_TAC [], MP_TAC (← SPECL [(← q r"g:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] UP_PHASE_1_NOT_GE_B) THEN ASM_REWRITE_TAC []])

  let DC_LE_REV_UC_CASE_LT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"a <= b ==> a + 1 <= b + 1")
    prove
      r"!N f:num->real a b.
      (!m. m < N ==> !f a b. a < b ==> downcrossing_count f a b m <=
        upcrossing_count (\k. f (m - k)) a b m + 1) ==>
      a < b ==> ~(N = 0) ==> ~(f 0 >= b) ==>
      downcrossing_count f a b N <= upcrossing_count (\k. f(N - k)) a b N + 1"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"downcrossing_phase (f:num->real) a b 0 = 0") ASSUME_TAC THENL [REWRITE_TAC [downcrossing_phase] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?M. N = SUC M") (CHOOSE_THEN SUBST_ALL_TAC) THENL [EXISTS_TAC (← q r"N - 1") THEN ASM_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"M:num")] DC_PHASE_SHIFT) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"M:num"))) THEN ANTS_TAC THENL [ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"\n. (f:num->real)(SUC n)"), (← q r"a:real"), (← q r"b:real")])) THEN ASM_REWRITE_TAC [BETA_THM] THEN DISCH_TAC THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"upcrossing_count (\k. (f:num->real)(SUC(M - k))) a b M + 1") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"!k:num. k <= M ==> SUC(M - k) = SUC M - k") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r1 THEN MP_TAC (← SPECL [(← q r"M:num"), (← q r"\k. (f:num->real)(SUC(M - k))"), (← q r"\k. (f:num->real)(SUC M - k)"), (← q r"a:real"), (← q r"b:real")] UC_PREFIX) THEN REWRITE_TAC [BETA_THM] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC, STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC UPCROSSING_COUNT_INCREASING THEN ARITH_TAC])

  let DC_LE_REV_UC_CASE_GE ← prove
    r"!N f:num->real a b.
    (!m. m < N ==> !f a b. a < b ==> downcrossing_count f a b m <=
      upcrossing_count (\k. f (m - k)) a b m + 1) ==>
    a < b ==> ~(N = 0) ==> f 0 >= b ==>
    downcrossing_count f a b N <= upcrossing_count (\k. f(N - k)) a b N + 1"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"downcrossing_phase (f:num->real) a b 0 = 1") ASSUME_TAC THENL [REWRITE_TAC [downcrossing_phase] THEN UNDISCH_TAC (← q r"(f:num->real) 0 >= b") THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_CASES_TAC (← q r"?u:num. 1 <= u /\ u <= N /\ (f:num->real) u <= a") THENL [SUBGOAL_THEN (← q r"?u:num. (1 <= u /\ u <= N /\ (f:num->real) u <= a) /\
               (!j:num. j < u ==> ~(1 <= j /\ j <= N /\ f j <= a))") MP_TAC THENL [REWRITE_TAC [(← GSYM num_WOP)] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!j:num. j < u ==> (f:num->real) j > a") ASSUME_TAC THENL [X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"j:num"))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"j = 0") THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_gt] THEN UNDISCH_TAC (← q r"(f:num->real) 0 >= b") THEN UNDISCH_TAC (← q r"a < b") THEN REWRITE_TAC [real_ge] THEN REAL_ARITH_TAC, REWRITE_TAC [real_gt] THEN SUBGOAL_THEN (← q r"~((f:num->real) j <= a)") (fun th => MESON_TAC [th, REAL_NOT_LE]) THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z1 => (do let z2 ← (do let z3 ← (pure z1); pure (concl z3)); pure (is_neg z2))))) THEN ASM_ARITH_TAC], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"u:num")] DC_RESTART) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN ASM_CASES_TAC (← q r"u = N:num") THENL [SUBGOAL_THEN (← q r"downcrossing_count (f:num->real) a b N = 1") SUBST1_TAC THENL [ASM_MESON_TAC [], ARITH_TAC], SUBGOAL_THEN (← q r"u < N:num") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~((f:num->real) u >= b)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"(f:num->real) u <= a") THEN UNDISCH_TAC (← q r"a < b") THEN REWRITE_TAC [real_ge] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"N - u - 1"), (← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"u:num")] DC_CONTINUATION) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"u + SUC(N - u - 1) = N") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"SUC(N - u - 1) = N - u") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"downcrossing_count (\n. (f:num->real)(u + n)) a b (N - u) <=
         upcrossing_count (\k. f(u + (N - u) - k)) a b (N - u) + 1") MP_TAC THENL [UNDISCH_TAC (← q r"!m:num. m < N ==> (!f:num->real. !a b. a < b ==>
          downcrossing_count f a b m <= upcrossing_count (\k. f(m - k)) a b m + 1)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N - u:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"\n. (f:num->real)(u + n)"), (← q r"a:real"), (← q r"b:real")])) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [BETA_THM], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"upcrossing_count (\k. (f:num->real)(u + (N - u) - k)) a b (N - u) =
         upcrossing_count (\k. f(N - k)) a b (N - u)") SUBST_ALL_TAC THENL [MP_TAC (← REWRITE_RULE [BETA_THM] (← INST [((← q r"N - u:num"), (← q r"n:num"))] (← SPECL [(← q r"\k:num. (f:num->real)(u + n - k)"), (← q r"\k:num. (f:num->real)(N - k)"), (← q r"a:real"), (← q r"b:real")] (← SPEC (← q r"n:num") UC_PREFIX)))) THEN ANTS_TAC THENL [X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC, SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"upcrossing_count (\k. (f:num->real)(N - k)) a b N >=
                    upcrossing_count (\k. f(N - k)) a b (N - u) + 1") MP_TAC THENL [MATCH_MP_TAC UC_COMPLETES THEN REWRITE_TAC [BETA_THM] THEN SUBGOAL_THEN (← q r"N - (N - u:num) = u") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"N - N:num = 0") (fun th => REWRITE_TAC [th]) THENL [ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ASM_ARITH_TAC]], SUBGOAL_THEN (← q r"!j:num. j <= N ==> (f:num->real) j > a") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"j = 0") THENL [ASM_REWRITE_TAC [real_gt] THEN UNDISCH_TAC (← q r"(f:num->real) 0 >= b") THEN UNDISCH_TAC (← q r"a < b") THEN REWRITE_TAC [real_ge] THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"~((f:num->real) j <= a)") (fun th => REWRITE_TAC [real_gt] THEN MESON_TAC [th, REAL_NOT_LE]) THEN UNDISCH_TAC (← q r"~(?u:num. 1 <= u /\ u <= N /\ (f:num->real) u <= a)") THEN REWRITE_TAC [NOT_EXISTS_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"j:num"))) THEN ASM_ARITH_TAC], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"f:num->real"), (← q r"a:real"), (← q r"b:real"), (← q r"N:num")] DC_PHASE_STAYS_1) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ARITH_TAC]])

  let DC_LE_REV_UC ← prove
    r"!N (f:num->real) a b. a < b ==>
    downcrossing_count f a b N <= upcrossing_count (\k. f(N - k)) a b N + 1"
    (MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"N = 0") THENL [ASM_REWRITE_TAC [downcrossing_count, SUB_0] THEN ARITH_TAC, ALL_TAC] THEN ASM_CASES_TAC (← q r"(f:num->real) 0 >= b") THENL [MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] DC_LE_REV_UC_CASE_GE) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] DC_LE_REV_UC_CASE_LT) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC []])

  -- @@RETURN BEGIN
  return { SIMPLE_MARTINGALE_CONVERGENCE_L1_BOUNDED,
           SIMPLE_UI_SUBMARTINGALE_CONVERGENCE_AS, SIMPLE_EXPECTATION_NULL_EVENT,
           UP_PHASE_WHEN_LE_A, UP_PHASE_1_NOT_GE_B, DC_PHASE_STAYS_1, DC_RESTART,
           DC_CONTINUATION, DC_PHASE_SHIFT, UP_PHASE_01, UC_PREFIX,
           UC_INCREMENT_PHASE_CHANGE, UC_COMPLETES, DC_LE_REV_UC_CASE_LT,
           DC_LE_REV_UC_CASE_GE, DC_LE_REV_UC }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 4839 to 5529               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence08 where
  -- @@FIELDS
  SIMPLE_REVERSED_IS_SUBMARTINGALE : thm
  num_downcrossings : thm
  DOWNCROSSING_PHASE_EQ_NEG : thm
  DOWNCROSSING_COUNT_EQ_NEG : thm
  NUM_DOWNCROSSINGS_MONO : thm
  SUB_SIGMA_ALGEBRA_SELF : thm
  SIMPLE_RV_NUM_DOWNCROSSINGS : thm
  SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT : thm
  BACKWARD_DOWNCROSSING_EXPECTATION_BOUND : thm
  DOWNCROSSING_PROB_BOUND : thm
  INFINITE_DOWNCROSSINGS_NULL : thm
  FINITE_DOWNCROSSINGS_AS : thm
  BOUNDED_FINITE_DOWNCROSSINGS_IMP_CONVERGENT : thm
  SIMPLE_BACKWARD_MARTINGALE_CONVERGENCE_BOUNDED : thm
  REVERSED_IS_SUBMARTINGALE : thm
  FILTRATION_CONST_EVENTS : thm
  ADAPTED_NEG_BACKWARD : thm
  SUB_SIGMA_ALGEBRA_PRED : thm
  restrict_prob_space : thm
  RESTRICT_PROB_SPACE_OPS : thm
  RESTRICT_PROB_SPACE_EVENTS : thm
  RESTRICT_PROB_SPACE_PROB : thm
  RESTRICT_PROB_SPACE_CARRIER : thm
  SIMPLE_EXPECTATION_RESTRICT : thm
  IN_SUBSET_TRANSFER : thm
  SUB_SIGMA_ALGEBRA_SUBSET : thm
  SIMPLE_RV_RESTRICT_FORWARD : thm
  RANDOM_VARIABLE_RESTRICT_FORWARD : thm
  NONNEG_SIMPLE_FN_APPROX_RESTRICT : thm
  NN_EXPECTATION_RESTRICT_BOUNDED : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence08 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence02 : MartingaleConvergence02) (BMartingaleConvergence03 : MartingaleConvergence03) (BMartingaleConvergence07 : MartingaleConvergence07) :
    ExceptT String IO MartingaleConvergence08 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        MESON, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, new_definition, .. } := D
  let { ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_SUBSET, BETA_THM,
        BOUNDED_NN_EXPECTATION_GE_SIMPLE, ETA_AX, EVENTUALLY_SEQUENTIALLY,
        EXISTS_IN_IMAGE, EXTENSION, FST, FUN_EQ_THM, IMP_IMP, IN, IN_ELIM_THM,
        IN_IMAGE, IN_INTERS, IN_UNIONS, IN_UNIV, LE_TRANS, .. } := D.core1
  let { LT_0, MARKOV_INEQUALITY_SIMPLE, NN_EXPECTATION_LE_FROM_SIMPLE,
        NONNEG_SIMPLE_FN_APPROX_CONVERGES, NONNEG_SIMPLE_FN_APPROX_LE,
        NONNEG_SIMPLE_FN_APPROX_MONO, NONNEG_SIMPLE_FN_APPROX_NONNEG,
        NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV, NOT_EXISTS_THM, NOT_FORALL_THM, NOT_LE,
        NUMPAIR_DEST, PROB_COUNTABLY_ADDITIVE, PROB_EMPTY,
        PROB_INDEXED_INTER_IN_EVENTS, PROB_INDEXED_UNION_IN_EVENTS, PROB_MONO,
        PROB_POSITIVE, PROB_SPACE, PROB_SPACE_SIGMA_ALGEBRA, RATIONAL_NEG, REALLIM_NEG,
        REALLIM_UBOUND, REAL_ABS_NEG, REAL_ADD_RDISTRIB, .. } := D.core2
  let { REAL_INV_MUL, REAL_LE_INV, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_RDIV_EQ,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_MUL_ASSOC, REAL_MUL_RID,
        REAL_MUL_SYM, REAL_NEG_NEG, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_LT,
        REAL_POS, RV_LEVEL_GE_IN_EVENTS, SIMPLE_EXPECTATION_ADD,
        SIMPLE_EXPECTATION_CONST, .. } := D.core3
  let { SIMPLE_EXPECTATION_MONO, SIMPLE_IMAGE, SIMPLE_MCT_NN_EXPECTATION,
        SIMPLE_RV_ADD, SIMPLE_RV_CONST, SIMPLE_RV_GE_EVENT, SIMPLE_RV_NEG, SND, SUBSET,
        SUBSET_REFL, TRIVIAL_LIMIT_SEQUENTIALLY, adapted, almost_surely,
        backward_martingale, decreasing_filtration, filtration, measurable_wrt,
        nonneg_simple_fn_approx, null_event, prob, prob_carrier, prob_events,
        prob_space_tybij, random_variable, real_div, real_ge, simple_adapted,
        simple_backward_martingale, simple_expectation, simple_rv,
        simple_submartingale, sub_sigma_algebra, submartingale, .. } := D.core4
  let { UPCROSSING_COUNT_INCREASING, downcrossing_count, downcrossing_phase,
        num_upcrossings, upcrossing_count, upcrossing_phase, .. } := BMartingaleConvergence01
  let { PROB_UNIONS_INCREASING_BOUND, REAL_EQ_0_FROM_INV_BOUND,
        SIMPLE_RV_NUM_UPCROSSINGS, SIMPLE_UPCROSSING_EXPECTATION_BOUND, .. } := BMartingaleConvergence02
  let { ALMOST_SURELY_UNIV, BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT,
        RATIONAL_ENUMERATION, .. } := BMartingaleConvergence03
  let { DC_LE_REV_UC, .. } := BMartingaleConvergence07
  -- @@SCOPE END

  let SIMPLE_REVERSED_IS_SUBMARTINGALE ← prove
    r"!p FF (X:num->A->real) N. simple_backward_martingale p FF X
    ==> simple_submartingale p (\k. FF(N - k)) (\k. X(N - k))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_backward_martingale, simple_submartingale] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [filtration] THEN CONJ_TAC THENL [GEN_TAC THEN UNDISCH_TAC (← q r"decreasing_filtration (p:A prob_space) FF") THEN REWRITE_TAC [decreasing_filtration] THEN MESON_TAC [], REPEAT STRIP_TAC THEN UNDISCH_TAC (← q r"decreasing_filtration (p:A prob_space) FF") THEN REWRITE_TAC [decreasing_filtration] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], REWRITE_TAC [simple_adapted, adapted] THEN CONJ_TAC THENL [GEN_TAC THEN UNDISCH_TAC (← q r"simple_adapted (p:A prob_space) FF X") THEN REWRITE_TAC [simple_adapted, adapted] THEN MESON_TAC [], GEN_TAC THEN UNDISCH_TAC (← q r"simple_adapted (p:A prob_space) FF X") THEN REWRITE_TAC [simple_adapted] THEN MESON_TAC []], ASM_MESON_TAC [], X_GEN_TAC (← q r"k:num") THEN X_GEN_TAC (← q r"a:A->bool") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"k < N:num") THENL [SUBGOAL_THEN (← q r"simple_expectation p (\x. (X:num->A->real)(N - k) x * indicator_fn a x) =
         simple_expectation p (\x. X(N - SUC k) x * indicator_fn a x)") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN SUBGOAL_THEN (← q r"N - k = SUC(N - SUC k)") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"!n (a:A->bool). a IN FF (SUC n) ==>
        simple_expectation p (\x. (X:num->A->real) n x * indicator_fn a x) =
        simple_expectation p (\x. X (SUC n) x * indicator_fn a x)") THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"N - SUC k"), (← q r"a:A->bool")])) THEN SUBGOAL_THEN (← q r"SUC(N - SUC k) = N - k") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, UNDISCH_TAC (← q r"(a:A->bool) IN FF(N - k:num)") THEN SIMP_TAC [] THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"N - k = 0 /\ N - SUC k = 0") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN ASM_ARITH_TAC]])

  let num_downcrossings ← new_definition
    r"num_downcrossings (X:num->A->real) a b n x =
   downcrossing_count (\k. X k x) a b n"

  let DOWNCROSSING_PHASE_EQ_NEG ← prove
    r"!f a b n. downcrossing_phase f a b n =
             upcrossing_phase (\k. --(f k)) (--b) (--a) n"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [downcrossing_phase, upcrossing_phase] THEN REAL_ARITH_TAC, ASM_REWRITE_TAC [downcrossing_phase, upcrossing_phase] THEN COND_CASES_TAC THEN REAL_ARITH_TAC])

  let DOWNCROSSING_COUNT_EQ_NEG ← prove
    r"!f a b n. downcrossing_count f a b n =
             upcrossing_count (\k. --(f k)) (--b) (--a) n"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [downcrossing_count, upcrossing_count, DOWNCROSSING_PHASE_EQ_NEG], ASM_REWRITE_TAC [downcrossing_count, upcrossing_count, DOWNCROSSING_PHASE_EQ_NEG] THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"(f:num->real)(SUC n) <= a <=> --(f(SUC n)) >= --a") (fun th => REWRITE_TAC [th]) THEN REAL_ARITH_TAC])

  let NUM_DOWNCROSSINGS_MONO ← prove
    r"!X a b (m:num) n (x:A). m <= n ==>
    num_downcrossings X a b m x <= num_downcrossings X a b n x"
    (REPEAT GEN_TAC THEN REWRITE_TAC [num_downcrossings, DOWNCROSSING_COUNT_EQ_NEG] THEN MATCH_ACCEPT_TAC UPCROSSING_COUNT_INCREASING)

  let SUB_SIGMA_ALGEBRA_SELF ← prove
    r"!p:A prob_space. sub_sigma_algebra p (prob_events p)"
    (GEN_TAC THEN REWRITE_TAC [sub_sigma_algebra, SUBSET_REFL] THEN REWRITE_TAC [prob_carrier, PROB_SPACE_SIGMA_ALGEBRA])

  let SIMPLE_RV_NUM_DOWNCROSSINGS ← prove
    r"!(p:A prob_space) (X:num->A->real) a b n.
    (!n. simple_rv p (X n))
    ==> simple_rv p (\x. &(num_downcrossings X a b n x))"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [num_downcrossings, DOWNCROSSING_COUNT_EQ_NEG] THEN SUBGOAL_THEN (← q r"(\x:A. &(upcrossing_count (\k. --((X:num->A->real) k x)) (--b) (--a) n)) =
     (\x. &(num_upcrossings (\k. \x. --(X k x)) (--b) (--a) n x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, num_upcrossings], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. prob_events (p:A prob_space)"), (← q r"\k:num. \x:A. --((X:num->A->real) k x)"), (← q r"--b:real"), (← q r"--a:real")] SIMPLE_RV_NUM_UPCROSSINGS) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [filtration, SUB_SIGMA_ALGEBRA_SELF, SUBSET_REFL], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [adapted] THEN X_GEN_TAC (← q r"m:num") THEN MP_TAC (← MATCH_MP SIMPLE_RV_NEG (← SPEC (← q r"m:num") (← ASSUME (← q r"!n. simple_rv (p:A prob_space) ((X:num->A->real) n)")))) THEN REWRITE_TAC [simple_rv, random_variable, measurable_wrt] THEN MESON_TAC [], GEN_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC SIMPLE_RV_NEG THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC []])

  let SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT ← prove
    r"!(p:A prob_space) (X:num->A->real) a b n k.
    (!m. simple_rv p (X m))
    ==> {x | x IN prob_carrier p /\ &(num_downcrossings X a b n x) >= &k}
        IN prob_events p"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC SIMPLE_RV_GE_EVENT THEN MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] SIMPLE_RV_NUM_DOWNCROSSINGS) THEN ASM_REWRITE_TAC [])

  let BACKWARD_DOWNCROSSING_EXPECTATION_BOUND ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) a b N M.
    simple_backward_martingale p FF X /\ a < b /\
    (!m x. x IN prob_carrier p ==> abs(X m x) <= M)
    ==> (b - a) * simple_expectation p (\x. &(num_downcrossings X a b N x))
        <= M + abs a + (b - a)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
      &(num_downcrossings (X:num->A->real) a b N x) <=
      &(num_upcrossings (\k. X(N - k)) a b N x) + &1") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [num_downcrossings, num_upcrossings] THEN REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LE] THEN MATCH_MP_TAC DC_LE_REV_UC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"N:num")] SIMPLE_REVERSED_IS_SUBMARTINGALE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. (FF:num->(A->bool)->bool)(N - k)"), (← q r"\k:num. (X:num->A->real)(N - k)"), (← q r"a:real"), (← q r"b:real"), (← q r"N:num"), (← q r"M:real")] SIMPLE_UPCROSSING_EXPECTATION_BOUND) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (\x. &(num_downcrossings (X:num->A->real) a b N x))") ASSUME_TAC THENL [MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] SIMPLE_RV_NUM_DOWNCROSSINGS) THEN UNDISCH_TAC (← q r"simple_backward_martingale (p:A prob_space) FF X") THEN REWRITE_TAC [simple_backward_martingale] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (\x. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. (FF:num->(A->bool)->bool)(N - k)"), (← q r"\k:num. (X:num->A->real)(N - k)"), (← q r"a:real"), (← q r"b:real")] SIMPLE_RV_NUM_UPCROSSINGS) THEN REWRITE_TAC [BETA_THM] THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"simple_submartingale (p:A prob_space) (\k. FF (N - k)) (\k. X (N - k))") THEN REWRITE_TAC [simple_submartingale, simple_adapted] THEN MESON_TAC [], DISCH_THEN (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"simple_rv (p:A prob_space)
    (\x. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x) + &1)") ASSUME_TAC THENL [MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] SIMPLE_RV_ADD) THEN ASM_REWRITE_TAC [SIMPLE_RV_CONST], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(b - a) * (simple_expectation (p:A prob_space)
    (\x. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x)) + &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
      (\x. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x) + &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_EXPECTATION_MONO THEN ASM_REWRITE_TAC [], MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x)"), (← q r"\x:A. &1")] SIMPLE_EXPECTATION_ADD)) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [SIMPLE_RV_CONST], ALL_TAC] THEN DISCH_THEN (fun th => REWRITE_TAC [th, SIMPLE_EXPECTATION_CONST]) THEN REAL_ARITH_TAC], REWRITE_TAC [REAL_ADD_RDISTRIB, REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC])

  let DOWNCROSSING_PROB_BOUND ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)
    a b n M (k:num).
    simple_backward_martingale p FF X /\ a < b /\
    (!m x. x IN prob_carrier p ==> abs(X m x) <= M) /\ 0 < k
    ==> prob p {x | x IN prob_carrier p /\
          &(num_downcrossings X a b n x) >= &k}
        <= (M + abs a + (b - a)) / ((b - a) * &k)"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"simple_expectation (p:A prob_space)
    (\x. &(num_downcrossings (X:num->A->real) a b n x)) / &k") THEN CONJ_TAC THENL [MATCH_MP_TAC MARKOV_INEQUALITY_SIMPLE THEN CONJ_TAC THENL [MATCH_MP_TAC (← REWRITE_RULE [IMP_IMP] SIMPLE_RV_NUM_DOWNCROSSINGS) THEN UNDISCH_TAC (← q r"simple_backward_martingale (p:A prob_space) FF X") THEN REWRITE_TAC [simple_backward_martingale] THEN MESON_TAC [], CONJ_TAC THENL [REWRITE_TAC [num_downcrossings] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_POS], ASM_REWRITE_TAC [REAL_OF_NUM_LT]]], REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC, MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC [REAL_POS]] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num"), (← q r"M:real")] BACKWARD_DOWNCROSSING_EXPECTATION_BOUND) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < b - a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [(← GSYM real_div), (← GSYM REAL_LE_LDIV_EQ)] THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []])

  let INFINITE_DOWNCROSSINGS_NULL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"nn <= SUC nn")
    prove
      r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) a b M.
      simple_backward_martingale p FF X /\ a < b /\
      (!m x. x IN prob_carrier p ==> abs(X m x) <= M)
      ==> !k. 0 < k ==>
        prob p (UNIONS {
          {x | x IN prob_carrier p /\ &(num_downcrossings X a b n x) >= &k}
        | n IN (:num)}) <= (M + abs a + (b - a)) / ((b - a) * &k)"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_UNIONS_INCREASING_BOUND THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_backward_martingale (p:A prob_space) FF X") THEN REWRITE_TAC [simple_backward_martingale] THEN MESON_TAC [], ALL_TAC] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"nn:num") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, real_ge, REAL_OF_NUM_LE] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NUM_DOWNCROSSINGS_MONO, LE_TRANS, r1], X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"nn:num"), (← q r"M:real"), (← q r"k:num")] DOWNCROSSING_PROB_BOUND) THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let FINITE_DOWNCROSSINGS_AS ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) a b M.
    simple_backward_martingale p FF X /\ a < b /\
    (!m x. x IN prob_carrier p ==> abs(X m x) <= M)
    ==> almost_surely p
          {x | ?B:num. !n. num_downcrossings X a b n x <= B}"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"!m:num. simple_rv (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"simple_backward_martingale (p:A prob_space) FF X") THEN REWRITE_TAC [simple_backward_martingale] THEN MESON_TAC [], ALL_TAC] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
       {x:A | x IN prob_carrier p /\
              &(num_downcrossings (X:num->A->real) a b n x) >= &(SUC k)}
     | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"(M + abs(a:real) + (b - a)) / (b - a)") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
       {x:A | x IN prob_carrier p /\
              &(num_downcrossings (X:num->A->real) a b n x) >= &(SUC j)}
       | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT THEN ASM_REWRITE_TAC [], SET_TAC []], SUBGOAL_THEN (← q r"(M + abs(a:real) + (b - a)) / (b - a) / &(SUC j) =
                     (M + abs a + (b - a)) / ((b - a) * &(SUC j))") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_ASSOC], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"M:real")] INFINITE_DOWNCROSSINGS_NULL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC j"))) THEN REWRITE_TAC [LT_0]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS] THEN REWRITE_TAC [EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM, real_ge, REAL_OF_NUM_LE] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"k:num"))) THEN REWRITE_TAC [NOT_FORALL_THM, NOT_LE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") ASSUME_TAC) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC])

  let BOUNDED_FINITE_DOWNCROSSINGS_IMP_CONVERGENT ← prove
    r"!f M. (!n. abs(f n) <= M) /\
         (!a b. rational a /\ rational b /\ a < b
                ==> ?B. !n. downcrossing_count f a b n <= B)
         ==> ?L. (f ---> L) sequentially"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"\n:num. --(f n:real)"), (← q r"M:real")] BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN REWRITE_TAC [REAL_ABS_NEG] THEN ASM_REWRITE_TAC [], MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"--b:real"), (← q r"--a:real")])) THEN ANTS_TAC THENL [ASM_SIMP_TAC [RATIONAL_NEG] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [DOWNCROSSING_COUNT_EQ_NEG, REAL_NEG_NEG]]], DISCH_THEN (X_CHOOSE_TAC (← q r"L:real")) THEN EXISTS_TAC (← q r"--L:real") THEN MP_TAC (← CONV_RULE (DEPTH_CONV BETA_CONV) (← ISPECL [(← q r"sequentially"), (← q r"\n:num. --(f n:real)"), (← q r"L:real")] REALLIM_NEG)) THEN ASM_REWRITE_TAC [REAL_NEG_NEG, ETA_AX]])

  let SIMPLE_BACKWARD_MARTINGALE_CONVERGENCE_BOUNDED ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) M.
    simple_backward_martingale p FF X /\
    (!m x. x IN prob_carrier p ==> abs(X m x) <= M)
    ==> almost_surely p
          {x | ?L. ((\n. X n x) ---> L) sequentially}"
    (REPEAT STRIP_TAC THEN MP_TAC RATIONAL_ENUMERATION THEN DISCH_THEN (X_CHOOSE_TAC (← q r"g:num->real")) THEN SUBGOAL_THEN (← q r"!k. almost_surely (p:A prob_space)
       {x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_downcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN ASM_CASES_TAC (← q r"(g:num->real)(NUMFST k) < g(NUMSND k)") THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?B. !n. num_downcrossings (X:num->A->real)
                  ((g:num->real)(NUMFST k)) (g(NUMSND k)) n x <= B}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_DOWNCROSSINGS_AS THEN MAP_EVERY EXISTS_TAC [(← q r"FF:num->(A->bool)->bool"), (← q r"M:real")] THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []], SUBGOAL_THEN (← q r"{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_downcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)} = (:A)") (fun th => REWRITE_TAC [th, ALMOST_SURELY_UNIV]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIV] THEN ASM_MESON_TAC []], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_downcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}
             | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTERS] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!k. (g:num->real)(NUMFST k) < g(NUMSND k)
          ==> ?B. !n. num_downcrossings (X:num->A->real)
                        (g(NUMFST k)) (g(NUMSND k)) n x <= B") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{x:A | (g:num->real)(NUMFST (k:num)) < g(NUMSND k) ==>
              (?B. !n. num_downcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}"))) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"k:num") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\n:num. (X:num->A->real) n x"), (← q r"M:real")] BOUNDED_FINITE_DOWNCROSSINGS_IMP_CONVERGENT) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?i:num. (g:num->real) i = a") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"a:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?j:num. (g:num->real) j = b") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"b:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"NUMPAIR i j"))) THEN REWRITE_TAC [NUMPAIR_DEST] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:num")) THEN EXISTS_TAC (← q r"B:num") THEN X_GEN_TAC (← q r"n:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [num_downcrossings], ALL_TAC] THEN REWRITE_TAC []])

  let REVERSED_IS_SUBMARTINGALE ← prove
    r"!p FF (X:num->A->real) N. backward_martingale p FF X
    ==> submartingale p (\k. FF(N - k)) (\k. X(N - k))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [backward_martingale, submartingale] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [filtration] THEN CONJ_TAC THENL [GEN_TAC THEN UNDISCH_TAC (← q r"decreasing_filtration (p:A prob_space) FF") THEN REWRITE_TAC [decreasing_filtration] THEN MESON_TAC [], REPEAT STRIP_TAC THEN UNDISCH_TAC (← q r"decreasing_filtration (p:A prob_space) FF") THEN REWRITE_TAC [decreasing_filtration] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], REWRITE_TAC [adapted] THEN GEN_TAC THEN UNDISCH_TAC (← q r"adapted (p:A prob_space) FF X") THEN REWRITE_TAC [adapted] THEN MESON_TAC [], ASM_MESON_TAC [], X_GEN_TAC (← q r"k:num") THEN X_GEN_TAC (← q r"a:A->bool") THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"k < N:num") THENL [SUBGOAL_THEN (← q r"N - k = SUC(N - SUC k)") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x. (X:num->A->real)(N - k) x * indicator_fn a x) =
         expectation p (\x. X(N - SUC k) x * indicator_fn a x)") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"N - SUC k"), (← q r"a:A->bool")])) THEN SUBGOAL_THEN (← q r"SUC(N - SUC k) = N - k") (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ASM_SIMP_TAC [] THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"N - k = 0 /\ N - SUC k = 0") (fun th => REWRITE_TAC [th, REAL_LE_REFL]) THEN ASM_ARITH_TAC]])

  let FILTRATION_CONST_EVENTS ← prove
    r"!p:A prob_space. filtration p (\n:num. prob_events p)"
    (REWRITE_TAC [filtration, SUB_SIGMA_ALGEBRA_SELF, SUBSET_REFL])

  let ADAPTED_NEG_BACKWARD ← prove
    r"!p:A prob_space FF (X:num->A->real).
    backward_martingale p FF X
    ==> adapted p (\n:num. prob_events p) (\n. \x. --(X n x))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [backward_martingale] THEN STRIP_TAC THEN REWRITE_TAC [adapted, measurable_wrt] THEN X_GEN_TAC (← q r"n:num") THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ --((X:num->A->real) n x) <= v} =
    {x | x IN prob_carrier p /\ X n x >= --v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, real_ge] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC RV_LEVEL_GE_IN_EVENTS THEN REWRITE_TAC [random_variable] THEN GEN_TAC THEN UNDISCH_TAC (← q r"adapted (p:A prob_space) FF X") THEN REWRITE_TAC [adapted, measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"a:real"))) THEN UNDISCH_TAC (← q r"decreasing_filtration (p:A prob_space) FF") THEN REWRITE_TAC [decreasing_filtration, sub_sigma_algebra, SUBSET] THEN MESON_TAC [])

  let SUB_SIGMA_ALGEBRA_PRED ← prove
    r"!p:A prob_space G. sub_sigma_algebra p G ==>
    sigma_algebra G /\
    (!a. a IN G ==> &0 <= prob p a) /\
    prob p (UNIONS G) = &1 /\
    prob p {} = &0 /\
    (!A. (!n. A n IN G) /\ (!i j. ~(i = j) ==> DISJOINT (A i) (A j))
         ==> ((\n. prob p (A n)) real_sums
              prob p (UNIONS {A n | n IN (:num)})) (from 0))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [sub_sigma_algebra] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC PROB_POSITIVE THEN ASM SET_TAC [], ASM_REWRITE_TAC [(← GSYM prob_carrier), PROB_SPACE], REWRITE_TAC [PROB_EMPTY], REPEAT STRIP_TAC THEN MATCH_MP_TAC PROB_COUNTABLY_ADDITIVE THEN CONJ_TAC THENL [GEN_TAC THEN ASM SET_TAC [], ASM_REWRITE_TAC []]])

  let restrict_prob_space ← new_definition
    r"restrict_prob_space (p:A prob_space) (G:(A->bool)->bool) =
   prob_space(G:(A->bool)->bool, prob p)"

  let RESTRICT_PROB_SPACE_OPS ← prove
    r"!p:A prob_space G. sub_sigma_algebra p G ==>
    prob_space_operations (restrict_prob_space p G) = (G, prob p)"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [restrict_prob_space] THEN MP_TAC (← ISPEC (← q r"(G:(A->bool)->bool, prob (p:A prob_space))") (← CONJUNCT2 prob_space_tybij)) THEN REWRITE_TAC [FST, SND] THEN DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_PRED THEN ASM_REWRITE_TAC [])

  let RESTRICT_PROB_SPACE_EVENTS ← prove
    r"!p:A prob_space G. sub_sigma_algebra p G ==>
    prob_events (restrict_prob_space p G) = G"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [prob_events] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_OPS, FST])

  let RESTRICT_PROB_SPACE_PROB ← prove
    r"!p:A prob_space G. sub_sigma_algebra p G ==>
    prob (restrict_prob_space p G) = prob p"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [prob] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_OPS, SND] THEN REWRITE_TAC [(← GSYM prob)])

  let RESTRICT_PROB_SPACE_CARRIER ← prove
    r"!p:A prob_space G. sub_sigma_algebra p G ==>
    prob_carrier (restrict_prob_space p G) = prob_carrier p"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [prob_carrier] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_EVENTS] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [sub_sigma_algebra])) THEN REWRITE_TAC [prob_carrier] THEN SIMP_TAC [])

  let SIMPLE_EXPECTATION_RESTRICT ← prove
    r"!p:A prob_space G (g:A->real). sub_sigma_algebra p G ==>
    simple_expectation (restrict_prob_space p G) g = simple_expectation p g"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_expectation] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER, RESTRICT_PROB_SPACE_PROB])

  let IN_SUBSET_TRANSFER ← do
    -- every quotation and rule built with the tactics, in OCaml's order
    let q1 ← q r"!s:A->bool G H. s IN G /\ G SUBSET H ==> s IN H"
    MESON [SUBSET] q1

  let SUB_SIGMA_ALGEBRA_SUBSET ← prove
    r"!p:A prob_space G. sub_sigma_algebra p G ==>
    G SUBSET prob_events p"
    (REWRITE_TAC [sub_sigma_algebra] THEN MESON_TAC [])

  let SIMPLE_RV_RESTRICT_FORWARD ← prove
    r"!p:A prob_space G (g:A->real).
    sub_sigma_algebra p G /\ simple_rv (restrict_prob_space p G) g
    ==> simple_rv p g"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_rv, random_variable] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"prob_carrier (restrict_prob_space (p:A prob_space) G) =
                prob_carrier p") ASSUME_TAC THENL [ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob_events (restrict_prob_space (p:A prob_space) G) = G") ASSUME_TAC THENL [ASM_SIMP_TAC [RESTRICT_PROB_SPACE_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"(G:(A->bool)->bool) SUBSET prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_SUBSET THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC IN_SUBSET_TRANSFER THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"a:real"))) THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], SUBGOAL_THEN (← q r"{(g:A->real) x | x IN prob_carrier p} =
                 {g x | x IN prob_carrier (restrict_prob_space (p:A prob_space) G)}") (fun th => REWRITE_TAC [th]) THENL [ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER], ASM_REWRITE_TAC []]])

  let RANDOM_VARIABLE_RESTRICT_FORWARD ← prove
    r"!p:A prob_space G (f:A->real).
    sub_sigma_algebra p G /\ random_variable (restrict_prob_space p G) f
    ==> random_variable p f"
    (REPEAT GEN_TAC THEN REWRITE_TAC [random_variable] THEN STRIP_TAC THEN GEN_TAC THEN SUBGOAL_THEN (← q r"prob_carrier (restrict_prob_space (p:A prob_space) G) =
                prob_carrier p") ASSUME_TAC THENL [ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob_events (restrict_prob_space (p:A prob_space) G) = G") ASSUME_TAC THENL [ASM_SIMP_TAC [RESTRICT_PROB_SPACE_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"(G:(A->bool)->bool) SUBSET prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_SUBSET THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC IN_SUBSET_TRANSFER THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"a:real"))) THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []])

  let NONNEG_SIMPLE_FN_APPROX_RESTRICT ← prove
    r"!p:A prob_space G f n x. sub_sigma_algebra p G ==>
    nonneg_simple_fn_approx (restrict_prob_space p G) f n x =
    nonneg_simple_fn_approx p f n x"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [nonneg_simple_fn_approx] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER])

  let NN_EXPECTATION_RESTRICT_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"n <= SUC n")
    let r2 ← REAL_ARITH (← q r"a <= b /\ b <= a ==> a = b")
    prove
      r"!p:A prob_space G (f:A->real) M.
      sub_sigma_algebra p G /\
      random_variable (restrict_prob_space p G) f /\
      (!x. x IN prob_carrier p ==> &0 <= f x) /\
      (!x. x IN prob_carrier p ==> f x <= M) /\
      &0 <= M
      ==> nn_expectation (restrict_prob_space p G) f = nn_expectation p f"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC NN_EXPECTATION_LE_FROM_SIMPLE THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER] THEN X_GEN_TAC (← q r"h:A->real") THEN STRIP_TAC THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_RESTRICT] THEN MATCH_MP_TAC BOUNDED_NN_EXPECTATION_GE_SIMPLE THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_RV_RESTRICT_FORWARD THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER] THEN EXISTS_TAC (← q r"M:real") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UBOUND) THEN EXISTS_TAC (← q r"\n. simple_expectation p
              (nonneg_simple_fn_approx p (f:A->real) n)") THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL [MATCH_MP_TAC SIMPLE_MCT_NN_EXPECTATION THEN SUBGOAL_THEN (← q r"random_variable p (f:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_RESTRICT_FORWARD THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV THEN ASM_REWRITE_TAC [], GEN_TAC THEN REWRITE_TAC [NONNEG_SIMPLE_FN_APPROX_NONNEG], REPEAT STRIP_TAC THEN MATCH_MP_TAC NONNEG_SIMPLE_FN_APPROX_MONO THEN ASM_SIMP_TAC [r1], ASM_SIMP_TAC [NONNEG_SIMPLE_FN_APPROX_CONVERGES], EXISTS_TAC (← q r"M:real") THEN ASM_REWRITE_TAC []], REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN ASM_SIMP_TAC [(← GSYM SIMPLE_EXPECTATION_RESTRICT)] THEN SUBGOAL_THEN (← q r"nonneg_simple_fn_approx p (f:A->real) n =
         nonneg_simple_fn_approx (restrict_prob_space p G) f n") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC (← GSYM NONNEG_SIMPLE_FN_APPROX_RESTRICT) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC BOUNDED_NN_EXPECTATION_GE_SIMPLE THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC NONNEG_SIMPLE_FN_APPROX_SIMPLE_RV THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER], REWRITE_TAC [NONNEG_SIMPLE_FN_APPROX_NONNEG], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NONNEG_SIMPLE_FN_APPROX_LE THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER], EXISTS_TAC (← q r"M:real") THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER]]]])

  -- @@RETURN BEGIN
  return { SIMPLE_REVERSED_IS_SUBMARTINGALE, num_downcrossings,
           DOWNCROSSING_PHASE_EQ_NEG, DOWNCROSSING_COUNT_EQ_NEG, NUM_DOWNCROSSINGS_MONO,
           SUB_SIGMA_ALGEBRA_SELF, SIMPLE_RV_NUM_DOWNCROSSINGS,
           SIMPLE_NUM_DOWNCROSSINGS_GE_EVENT, BACKWARD_DOWNCROSSING_EXPECTATION_BOUND,
           DOWNCROSSING_PROB_BOUND, INFINITE_DOWNCROSSINGS_NULL, FINITE_DOWNCROSSINGS_AS,
           BOUNDED_FINITE_DOWNCROSSINGS_IMP_CONVERGENT,
           SIMPLE_BACKWARD_MARTINGALE_CONVERGENCE_BOUNDED, REVERSED_IS_SUBMARTINGALE,
           FILTRATION_CONST_EVENTS, ADAPTED_NEG_BACKWARD, SUB_SIGMA_ALGEBRA_PRED,
           restrict_prob_space, RESTRICT_PROB_SPACE_OPS, RESTRICT_PROB_SPACE_EVENTS,
           RESTRICT_PROB_SPACE_PROB, RESTRICT_PROB_SPACE_CARRIER,
           SIMPLE_EXPECTATION_RESTRICT, IN_SUBSET_TRANSFER, SUB_SIGMA_ALGEBRA_SUBSET,
           SIMPLE_RV_RESTRICT_FORWARD, RANDOM_VARIABLE_RESTRICT_FORWARD,
           NONNEG_SIMPLE_FN_APPROX_RESTRICT, NN_EXPECTATION_RESTRICT_BOUNDED }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 5593 to 6267               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence09 where
  -- @@FIELDS
  INTEGRABLE_RESTRICT_IMP : thm
  NN_EXPECTATION_RESTRICT : thm
  EXPECTATION_RESTRICT : thm
  gen_cond_exp : thm
  ABSOLUTELY_CONTINUOUS_RESTRICT : thm
  GEN_COND_EXP_EXISTS : thm
  GEN_COND_EXP_CONDITIONING : thm
  GEN_COND_EXP_MEASURABLE_WRT : thm
  GEN_COND_EXP_INTEGRABLE : thm
  GEN_COND_EXP_TOWER : thm
  GEN_DOOB_MARTINGALE : thm
  MEASURABLE_WRT_STRICT_LT : thm
  MEASURABLE_WRT_LEVEL_SET : thm
  SIMPLE_RV_ABS_BOUNDED : thm
  SIMPLE_RV_SUM_INDICATOR : thm
  INTEGRABLE_SUM_FINITE : thm
  EXPECTATION_SUM_FINITE : thm
  TO_POINTWISE : thm
  EXP_SIMPLE_MUL_DECOMP : thm
  MEASURABLE_WRT_NEG : thm
  MEASURABLE_WRT_CMUL : thm
  NONNEG_RATIONALS_DENSE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence09 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence08 : MartingaleConvergence08) :
    ExceptT String IO MartingaleConvergence09 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_RING, SET_TAC, TAUT, new_definition, .. } := D
  let { ABSOLUTELY_CONTINUOUS_FROM_INTEGRAL, BOUNDED_NN_EXPECTATION_GE_SIMPLE,
        COUNTABLE_IMAGE, EQ_IMP, EQ_TRANS, EXPECTATION_ADD, EXPECTATION_CMUL,
        EXPECTATION_CONST, EXPECTATION_EXT, EXTENSION, FINITE_IMAGE,
        FINITE_INDUCT_STRONG, FUN_EQ_THM, IMP_CONJ, INDICATOR_FN_INTER, INTEGRABLE_ADD,
        INTEGRABLE_CMUL_ALT, INTEGRABLE_CONST, INTEGRABLE_IMP_RANDOM_VARIABLE,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_NEG_PART, INTEGRABLE_POS_PART, IN_DIFF,
        IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_UNIV, .. } := D.core1
  let { MEASURABLE_WRT_CONST, MEMBER_NOT_EMPTY, NN_EXPECTATION_LE_FROM_SIMPLE,
        NN_EXPECTATION_MONO, NUM_COUNTABLE, OPEN_HALFLINE_AS_UNION,
        PROB_CARRIER_NONEMPTY, PROB_INTER_IN_EVENTS, RADON_NIKODYM,
        RANDOM_VARIABLE_ABS, RANDOM_VARIABLE_CONST, RANDOM_VARIABLE_LEVEL_SET,
        RANDOM_VARIABLE_MAX, RANDOM_VARIABLE_MIN, RANDOM_VARIABLE_NEG,
        REAL_ADD_RDISTRIB, REAL_ARCH, REAL_ARCH_INV, .. } := D.core2
  let { REAL_LET_TRANS, REAL_LE_RDIV_EQ, REAL_LE_TRANS, REAL_MUL_LID, REAL_MUL_LNEG,
        REAL_MUL_LZERO, REAL_MUL_SYM, REAL_NEG_NEG, REAL_NOT_LT, REAL_OF_NUM_SUC,
        SIGMA_ALGEBRA_UNION_COUNTABLE, .. } := D.core3
  let { SIMPLE_IMAGE, SIMPLE_RV_BOUNDED, SUBSET, SUB_SIGMA_ALGEBRA_COMPL,
        SUB_SIGMA_ALGEBRA_DIFF, SUM_CLAUSES, SUM_DELTA, SUM_EQ, SUM_RMUL, SUP_FINITE,
        absolutely_continuous, adapted, expectation, filtration, indicator_fn,
        integrable, martingale, measurable_wrt, num_CASES, num_WOP, random_variable,
        sigma_algebra, signed_measure, simple_rv, sub_sigma_algebra, .. } := D.core4
  let { NN_EXPECTATION_RESTRICT_BOUNDED, RANDOM_VARIABLE_RESTRICT_FORWARD,
        RESTRICT_PROB_SPACE_CARRIER, RESTRICT_PROB_SPACE_EVENTS,
        RESTRICT_PROB_SPACE_PROB, SIMPLE_EXPECTATION_RESTRICT,
        SIMPLE_RV_RESTRICT_FORWARD, SUB_SIGMA_ALGEBRA_SUBSET, .. } := BMartingaleConvergence08
  -- @@SCOPE END

  let INTEGRABLE_RESTRICT_IMP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= max x (&0)")
    prove
      r"!p:A prob_space G (f:A->real).
      sub_sigma_algebra p G /\
      integrable (restrict_prob_space p G) f
      ==> integrable p f"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [integrable] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_RESTRICT_FORWARD THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [integrable])) THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER, SIMPLE_EXPECTATION_RESTRICT] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:real")) THEN EXISTS_TAC (← q r"B:real") THEN X_GEN_TAC (← q r"g:A->real") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?Bg. !x:A. x IN prob_carrier p ==> (g:A->real) x <= Bg") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_BOUNDED THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"nn_expectation (restrict_prob_space (p:A prob_space) G)
      (\x:A. min (abs ((f:A->real) x)) (max (Bg:real) (&0)))") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"nn_expectation (restrict_prob_space (p:A prob_space) G)
         (\x:A. min (abs ((f:A->real) x)) (max Bg (&0))) =
        nn_expectation p (\x. min (abs (f x)) (max Bg (&0)))") SUBST1_TAC THENL [MATCH_MP_TAC NN_EXPECTATION_RESTRICT_BOUNDED THEN EXISTS_TAC (← q r"max Bg (&0)") THEN ASM_REWRITE_TAC [r1] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_ABS THEN ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST]], GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC BOUNDED_NN_EXPECTATION_GE_SIMPLE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(g:A->real) y <= abs((f:A->real) y)") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(g:A->real) y <= Bg") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REAL_ARITH_TAC, EXISTS_TAC (← q r"max Bg (&0)") THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], MATCH_MP_TAC (← ISPEC (← q r"restrict_prob_space (p:A prob_space) G") NN_EXPECTATION_LE_FROM_SIMPLE) THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER] THEN CONJ_TAC THENL [GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"h:A->real") THEN STRIP_TAC THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_RESTRICT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(h:A->real) y <= min (abs((f:A->real) y)) (max Bg (&0))") MP_TAC THENL [ASM_MESON_TAC [], REAL_ARITH_TAC]]])

  let NN_EXPECTATION_RESTRICT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= max x (&0)")
    let r2 ← REAL_ARITH (← q r"a <= b /\ b <= a ==> a = b")
    prove
      r"!p:A prob_space G (f:A->real).
      sub_sigma_algebra p G /\
      random_variable (restrict_prob_space p G) f /\
      (!x. x IN prob_carrier p ==> &0 <= f x) /\
      integrable (restrict_prob_space p G) f
      ==> nn_expectation (restrict_prob_space p G) f = nn_expectation p f"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (f:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_RESTRICT_IMP THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC (← ISPEC (← q r"restrict_prob_space (p:A prob_space) G") NN_EXPECTATION_LE_FROM_SIMPLE) THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER] THEN X_GEN_TAC (← q r"h:A->real") THEN STRIP_TAC THEN ASM_SIMP_TAC [SIMPLE_EXPECTATION_RESTRICT] THEN SUBGOAL_THEN (← q r"simple_rv p (h:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_RESTRICT_FORWARD THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?K. !x:A. x IN prob_carrier p ==> (h:A->real) x <= K") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_BOUNDED THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"nn_expectation (p:A prob_space)
       (\x:A. min ((f:A->real) x) (max K (&0)))") THEN CONJ_TAC THENL [MATCH_MP_TAC BOUNDED_NN_EXPECTATION_GE_SIMPLE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(h:A->real) y <= (f:A->real) y") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(h:A->real) y <= K") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REAL_ARITH_TAC, EXISTS_TAC (← q r"max K (&0)") THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], MATCH_MP_TAC NN_EXPECTATION_MONO THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 <= (f:A->real) y") ASSUME_TAC THENL [ASM_MESON_TAC [], ASM_REAL_ARITH_TAC], X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REAL_ARITH_TAC]], MATCH_MP_TAC NN_EXPECTATION_LE_FROM_SIMPLE THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"h:A->real") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?K. !x:A. x IN prob_carrier p ==> (h:A->real) x <= K") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC SIMPLE_RV_BOUNDED THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"nn_expectation (p:A prob_space)
       (\x:A. min ((f:A->real) x) (max K (&0)))") THEN CONJ_TAC THENL [MATCH_MP_TAC BOUNDED_NN_EXPECTATION_GE_SIMPLE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(h:A->real) y <= (f:A->real) y") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(h:A->real) y <= K") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REAL_ARITH_TAC, EXISTS_TAC (← q r"max K (&0)") THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"nn_expectation (p:A prob_space) (\x:A. min ((f:A->real) x) (max K (&0))) =
         nn_expectation (restrict_prob_space p G) (\x. min (f x) (max K (&0)))") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM NN_EXPECTATION_RESTRICT_BOUNDED) THEN EXISTS_TAC (← q r"max K (&0)") THEN ASM_REWRITE_TAC [r1] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST]], X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 <= (f:A->real) y") ASSUME_TAC THENL [ASM_MESON_TAC [], ASM_REAL_ARITH_TAC], X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], MATCH_MP_TAC (← ISPEC (← q r"restrict_prob_space (p:A prob_space) G") NN_EXPECTATION_MONO) THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER] THEN REPEAT CONJ_TAC THENL [X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 <= (f:A->real) y") ASSUME_TAC THENL [ASM_MESON_TAC [], ASM_REAL_ARITH_TAC], X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REAL_ARITH_TAC]]]])

  let EXPECTATION_RESTRICT ← prove
    r"!p:A prob_space G (f:A->real).
    sub_sigma_algebra p G /\
    integrable (restrict_prob_space p G) f
    ==> expectation (restrict_prob_space p G) f = expectation p f"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [expectation] THEN SUBGOAL_THEN (← q r"random_variable (restrict_prob_space (p:A prob_space) G) (f:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"nn_expectation (restrict_prob_space (p:A prob_space) G)
       (\x:A. max ((f:A->real) x) (&0)) =
     nn_expectation p (\x. max (f x) (&0))") SUBST1_TAC THENL [MATCH_MP_TAC NN_EXPECTATION_RESTRICT THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER] THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC INTEGRABLE_POS_PART THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"nn_expectation (restrict_prob_space (p:A prob_space) G)
       (\x:A. max (--((f:A->real) x)) (&0)) =
     nn_expectation p (\x. max (--f x) (&0))") SUBST1_TAC THENL [MATCH_MP_TAC NN_EXPECTATION_RESTRICT THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_NEG THEN ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER] THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC INTEGRABLE_NEG_PART THEN ASM_REWRITE_TAC []], REWRITE_TAC []])

  let gen_cond_exp ← new_definition
    r"gen_cond_exp (p:A prob_space) (G:(A->bool)->bool) (X:A->real) =
   @f. measurable_wrt p G f /\ integrable p f /\
       (!A. A IN G ==>
         expectation p (\x. f x * indicator_fn A x) =
         expectation p (\x. X x * indicator_fn A x))"

  let ABSOLUTELY_CONTINUOUS_RESTRICT ← prove
    r"!p:A prob_space G mu.
    sub_sigma_algebra p G /\ absolutely_continuous p mu
    ==> absolutely_continuous (restrict_prob_space p G) mu"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [absolutely_continuous] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_EVENTS, RESTRICT_PROB_SPACE_PROB] THEN CONJ_TAC THENL [REWRITE_TAC [signed_measure] THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_EVENTS] THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [absolutely_continuous])) THEN DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (fun (_ : thm) => ALL_TAC)) THEN REWRITE_TAC [signed_measure] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"A:num->A->bool") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"A:num->A->bool"))) THEN SUBGOAL_THEN (← q r"(G:(A->bool)->bool) SUBSET prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_SUBSET THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_MESON_TAC [SUBSET], ASM_REWRITE_TAC []], REWRITE_TAC []], FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [absolutely_continuous])) THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(G:(A->bool)->bool) SUBSET prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_SUBSET THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [SUBSET]]])

  let GEN_COND_EXP_EXISTS ← prove
    r"!p:A prob_space G (X:A->real).
    sub_sigma_algebra p G /\ integrable p X
    ==> ?f. measurable_wrt p G f /\ integrable p f /\
            (!A. A IN G ==>
              expectation p (\x. f x * indicator_fn A x) =
              expectation p (\x. X x * indicator_fn A x))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"absolutely_continuous (restrict_prob_space (p:A prob_space) G)
      (\A. expectation p (\x. (X:A->real) x * indicator_fn A x))") ASSUME_TAC THENL [MATCH_MP_TAC ABSOLUTELY_CONTINUOUS_RESTRICT THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ABSOLUTELY_CONTINUOUS_FROM_INTEGRAL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"restrict_prob_space (p:A prob_space) G"), (← q r"\A. expectation (p:A prob_space) (\x. (X:A->real) x * indicator_fn A x)")] RADON_NIKODYM) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"f:A->real") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"f:A->real") THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_EVENTS] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [measurable_wrt] THEN GEN_TAC THEN SUBGOAL_THEN (← q r"random_variable (restrict_prob_space (p:A prob_space) G) (f:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [random_variable])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_CARRIER, RESTRICT_PROB_SPACE_EVENTS], MATCH_MP_TAC INTEGRABLE_RESTRICT_IMP THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"A:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. (f:A->real) x * indicator_fn A x) =
      expectation (restrict_prob_space p G) (\x. f x * indicator_fn A x)") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM EXPECTATION_RESTRICT) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC (← ISPEC (← q r"restrict_prob_space (p:A prob_space) G") INTEGRABLE_MUL_INDICATOR_FN) THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_EVENTS], FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [RESTRICT_PROB_SPACE_EVENTS]]])

  let GEN_COND_EXP_CONDITIONING ← prove
    r"!p:A prob_space G (X:A->real) (A:A->bool).
    sub_sigma_algebra p G /\ integrable p X /\ A IN G
    ==> expectation p (\x. gen_cond_exp p G X x * indicator_fn A x) =
        expectation p (\x. X x * indicator_fn A x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?f:A->real. measurable_wrt p G f /\ integrable p f /\
       (!A. A IN G ==>
         expectation p (\x. f x * indicator_fn A x) =
         expectation p (\x. (X:A->real) x * indicator_fn A x))") MP_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_EXISTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← REWRITE_RULE [(← GSYM gen_cond_exp)] (← SELECT_RULE th)))) THEN STRIP_TAC THEN ASM_SIMP_TAC [])

  let GEN_COND_EXP_MEASURABLE_WRT ← prove
    r"!p:A prob_space G (X:A->real).
    sub_sigma_algebra p G /\ integrable p X
    ==> measurable_wrt p G (gen_cond_exp p G X)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?f:A->real. measurable_wrt p G f /\ integrable p f /\
       (!A. A IN G ==>
         expectation p (\x. f x * indicator_fn A x) =
         expectation p (\x. (X:A->real) x * indicator_fn A x))") MP_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_EXISTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← REWRITE_RULE [(← GSYM gen_cond_exp)] (← SELECT_RULE th)))) THEN SIMP_TAC [])

  let GEN_COND_EXP_INTEGRABLE ← prove
    r"!p:A prob_space G (X:A->real).
    sub_sigma_algebra p G /\ integrable p X
    ==> integrable p (gen_cond_exp p G X)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?f:A->real. measurable_wrt p G f /\ integrable p f /\
       (!A. A IN G ==>
         expectation p (\x. f x * indicator_fn A x) =
         expectation p (\x. (X:A->real) x * indicator_fn A x))") MP_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_EXISTS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← REWRITE_RULE [(← GSYM gen_cond_exp)] (← SELECT_RULE th)))) THEN SIMP_TAC [])

  let GEN_COND_EXP_TOWER ← prove
    r"!p:A prob_space G (X:A->real).
    sub_sigma_algebra p G /\ integrable p X
    ==> expectation p (gen_cond_exp p G X) = expectation p X"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) IN G") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") MP_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [sigma_algebra] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"UNIONS (G:(A->bool)->bool) = prob_carrier (p:A prob_space)") MP_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN DISCH_THEN (SUBST1_TAC o GSYM) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (gen_cond_exp p G X) =
     expectation p (\x. gen_cond_exp p G X x *
       indicator_fn (prob_carrier p) x)") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM EXPECTATION_EXT) THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (X:A->real) =
     expectation p (\x. X x * indicator_fn (prob_carrier p) x)") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM EXPECTATION_EXT) THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [])

  let GEN_DOOB_MARTINGALE ← prove
    r"!p:A prob_space FF (X:A->real).
    filtration p FF /\ integrable p X
    ==> martingale p FF (\n. gen_cond_exp p (FF n) X)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [martingale, adapted] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN MESON_TAC [], GEN_TAC THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN MESON_TAC [], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p (FF (SUC n)) (X:A->real) x *
        indicator_fn a x) =
      expectation p (\x. X x * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN MESON_TAC [], UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC, ASM_MESON_TAC [SUBSET]]], CONV_TAC SYM_CONV THEN MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN MESON_TAC []]])

  let MEASURABLE_WRT_STRICT_LT ← prove
    r"!p:A prob_space G (X:A->real) v.
     sub_sigma_algebra p G /\ measurable_wrt p G X
     ==> {x | x IN prob_carrier p /\ X x < v} IN G"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← ISPECL [(← q r"X:A->real"), (← q r"v:real"), (← q r"prob_carrier (p:A prob_space)")] OPEN_HALFLINE_AS_UNION)] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE THEN CONJ_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G X") THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v - inv(&n + &1)"))) THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM], REWRITE_TAC [SIMPLE_IMAGE] THEN MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]])

  let MEASURABLE_WRT_LEVEL_SET ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"!x v:real. x = v <=> x <= v /\ ~(x < v)")
    prove
      r"!p:A prob_space G (X:A->real) v.
       sub_sigma_algebra p G /\ measurable_wrt p G X
       ==> {x | x IN prob_carrier p /\ X x = v} IN G"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:A->real) x = v} =
       {x | x IN prob_carrier p /\ X x <= v} DIFF
       {x | x IN prob_carrier p /\ X x < v}") SUBST1_TAC THENL [SET_TAC [r1], ALL_TAC] THEN MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") SUB_SIGMA_ALGEBRA_DIFF) THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [measurable_wrt], MATCH_MP_TAC MEASURABLE_WRT_STRICT_LT THEN ASM_REWRITE_TAC []])

  let SIMPLE_RV_ABS_BOUNDED ← prove
    r"!p:A prob_space f. simple_rv p f ==>
   ?M. !x. x IN prob_carrier p ==> abs(f x) <= M"
    (REPEAT GEN_TAC THEN REWRITE_TAC [simple_rv] THEN STRIP_TAC THEN MP_TAC (← ISPEC (← q r"p:A prob_space") PROB_CARRIER_NONEMPTY) THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"z:A") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"FINITE {abs((f:A->real) x) | x IN prob_carrier (p:A prob_space)}") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"{abs((f:A->real) x) | x IN prob_carrier (p:A prob_space)} =
    IMAGE abs {f x | x IN prob_carrier p}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN MESON_TAC [], MATCH_MP_TAC FINITE_IMAGE THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"~({abs((f:A->real) x) | x IN prob_carrier (p:A prob_space)} = {})") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"abs((f:A->real) z)") THEN EXISTS_TAC (← q r"z:A") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPEC (← q r"{abs((f:A->real) x) | x IN prob_carrier (p:A prob_space)}") SUP_FINITE) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN EXISTS_TAC (← q r"sup {abs((f:A->real) x) | x IN prob_carrier (p:A prob_space)}") THEN X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"w:A") THEN ASM_REWRITE_TAC [])

  let SIMPLE_RV_SUM_INDICATOR ← prove
    r"!p:A prob_space (X:A->real) x. simple_rv p X /\ x IN prob_carrier p
   ==> X x = sum (IMAGE X (prob_carrier p))
                 (\u. u * indicator_fn {z | z IN prob_carrier p /\ X z = u} x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"FINITE (IMAGE (X:A->real) (prob_carrier p))") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM SIMPLE_IMAGE)] THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"(X:A->real) x IN IMAGE X (prob_carrier p)") ASSUME_TAC THENL [REWRITE_TAC [IN_IMAGE] THEN EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (← q r"sum (IMAGE (X:A->real) (prob_carrier p))
                  (\u. if u = X x then X x else &0)") THEN CONJ_TAC THENL [CONV_TAC SYM_CONV THEN REWRITE_TAC [SUM_DELTA] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"(X:A->real) x = u") THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"~(u = (X:A->real) x)") (fun th => REWRITE_TAC [th]) THENL [ASM_MESON_TAC [], ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC]]])

  let INTEGRABLE_SUM_FINITE ← prove
    r"!p:A prob_space (f:B->A->real) s.
     FINITE s /\ (!i. i IN s ==> integrable p (f i))
     ==> integrable p (\x. sum s (\i. f i x))"
    (GEN_TAC THEN GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL [REWRITE_TAC [SUM_CLAUSES, INTEGRABLE_CONST], MAP_EVERY X_GEN_TAC [(← q r"a:B"), (← q r"t:B->bool")] THEN STRIP_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC [SUM_CLAUSES] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(f:B->A->real) a"), (← q r"\x:A. sum t (\i. (f:B->A->real) i x)")] INTEGRABLE_ADD) THEN ASM_SIMP_TAC [IN_INSERT] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [IN_INSERT]])

  let EXPECTATION_SUM_FINITE ← prove
    r"!p:A prob_space (f:B->A->real) s.
     FINITE s /\ (!i. i IN s ==> integrable p (f i))
     ==> expectation p (\x. sum s (\i. f i x)) =
         sum s (\i. expectation p (f i))"
    (GEN_TAC THEN GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL [REWRITE_TAC [SUM_CLAUSES, EXPECTATION_CONST], MAP_EVERY X_GEN_TAC [(← q r"a:B"), (← q r"t:B->bool")] THEN STRIP_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC [SUM_CLAUSES] THEN SUBGOAL_THEN (← q r"integrable p ((f:B->A->real) a)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [IN_INSERT], ALL_TAC] THEN SUBGOAL_THEN (← q r"!i. i IN (t:B->bool) ==> integrable p ((f:B->A->real) i)") ASSUME_TAC THENL [ASM_SIMP_TAC [IN_INSERT], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. sum t (\i. (f:B->A->real) i x))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUM_FINITE THEN ASM_SIMP_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(f:B->A->real) a"), (← q r"\x:A. sum t (\i. (f:B->A->real) i x)")] EXPECTATION_ADD) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC []])

  let TO_POINTWISE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_RING (← q r"!u zx iy ia:real. u * zx * iy * ia = (u * iy) * (zx * ia)")
    prove
      r"!p:A prob_space Y Z A' x.
       simple_rv p Y /\ x IN prob_carrier p
       ==> (Y x * Z x) * indicator_fn A' x =
           sum (IMAGE Y (prob_carrier p))
             (\u. u * Z x * indicator_fn
                    ({z | z IN prob_carrier p /\ Y z = u} INTER A') x)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [INDICATOR_FN_INTER] THEN REWRITE_TAC [r1] THEN REWRITE_TAC [SUM_RMUL] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"x:A")] SIMPLE_RV_SUM_INDICATOR) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN CONV_TAC REAL_RING)

  let EXP_SIMPLE_MUL_DECOMP ← prove
    r"!p:A prob_space Y Z A'.
     simple_rv p Y /\ integrable p Z /\
     A' IN prob_events p /\ integrable p (\w. Y w * Z w)
     ==> expectation p (\x. (Y x * Z x) * indicator_fn A' x) =
         sum (IMAGE Y (prob_carrier p))
             (\u. u * expectation p
                    (\x. Z x * indicator_fn
                           ({z | z IN prob_carrier p /\ Y z = u} INTER A') x))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"FINITE (IMAGE (Y:A->real) (prob_carrier p))") ASSUME_TAC THENL [ASM_MESON_TAC [simple_rv, SIMPLE_IMAGE], ALL_TAC] THEN SUBGOAL_THEN (← q r"!u. {z:A | z IN prob_carrier p /\ (Y:A->real) z = u} INTER A' IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RANDOM_VARIABLE_LEVEL_SET THEN ASM_MESON_TAC [simple_rv], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x. ((Y:A->real) x * Z x) * indicator_fn (A':A->bool) x) =
     expectation p (\x. sum (IMAGE Y (prob_carrier p))
        (\u. u * (Z x * indicator_fn
               ({z | z IN prob_carrier p /\ Y z = u} INTER A') x)))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"Z:A->real"), (← q r"A':A->bool"), (← q r"x:A")] TO_POINTWISE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\u:real. \x:A. u * (Z x * indicator_fn
        ({z | z IN prob_carrier p /\ (Y:A->real) z = u} INTER A') x)"), (← q r"IMAGE (Y:A->real) (prob_carrier p)")] EXPECTATION_SUM_FINITE) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL_ALT THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_SIMP_TAC [], DISCH_THEN SUBST1_TAC] THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC EXPECTATION_CMUL THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_SIMP_TAC [])

  let MEASURABLE_WRT_NEG ← prove
    r"!p:A prob_space G (f:A->real).
     sub_sigma_algebra p G /\ measurable_wrt p G f
     ==> measurable_wrt p G (\x. --f x)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ --f x <= v} =
     prob_carrier p DIFF {x | x IN prob_carrier p /\ f x < --v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"w:A") THEN ASM_CASES_TAC (← q r"(w:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_STRICT_LT THEN ASM_REWRITE_TAC []])

  let MEASURABLE_WRT_CMUL ← prove
    r"!p:A prob_space G (f:A->real) c.
     sub_sigma_algebra p G /\ measurable_wrt p G f
     ==> measurable_wrt p G (\x. c * f x)"
    (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"c = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_CASES_TAC (← q r"c > &0") THENL [REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ c * f x <= v} =
      {x | x IN prob_carrier p /\ f x <= v / c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"w:A") THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"&0 < c") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"(f:A->real) w"), (← q r"v:real"), (← q r"c:real")] REAL_LE_RDIV_EQ) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [REAL_MUL_SYM], UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G f") THEN REWRITE_TAC [measurable_wrt] THEN MESON_TAC []], SUBGOAL_THEN (← q r"c < &0") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. c * (f:A->real) x = --(--c * f x)") (fun th => REWRITE_TAC [FUN_EQ_THM, th]) THENL [GEN_TAC THEN REWRITE_TAC [REAL_MUL_LNEG, REAL_NEG_NEG], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_NEG THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"&0 < --c") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ --c * f x <= v} =
      {x | x IN prob_carrier p /\ f x <= v / --c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"w:A") THEN AP_TERM_TAC THEN MP_TAC (← SPECL [(← q r"(f:A->real) w"), (← q r"v:real"), (← q r"--c:real")] REAL_LE_RDIV_EQ) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [REAL_MUL_SYM], UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G f") THEN REWRITE_TAC [measurable_wrt] THEN MESON_TAC []]])

  let NONNEG_RATIONALS_DENSE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← TAUT (← q r"a /\ (b ==> c) ==> (a <=> b) ==> c")
    prove
      r"!a b. &0 <= a /\ a < b
           ==> ?n m. a < &n * inv(&(SUC m)) /\ &n * inv(&(SUC m)) < b"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < b - a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"b - a:real") REAL_ARCH_INV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"K:num") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"?m0. K = SUC m0") (X_CHOOSE_TAC (← q r"m0:num")) THENL [ASM_MESON_TAC [num_CASES], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(&(SUC m0))") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC m0)) < b - a") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?n0. a < &n0 * inv(&(SUC m0)) /\
            !k. k < n0 ==> &k * inv(&(SUC m0)) <= a") STRIP_ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"\n. a < &n * inv(&(SUC m0))") num_WOP) THEN REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MP_TAC (← SPEC (← q r"inv(&(SUC m0))") REAL_ARCH) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?p. n0 = SUC p") (X_CHOOSE_TAC (← q r"p:num")) THENL [DISJ_CASES_TAC (← SPEC (← q r"n0:num") num_CASES) THENL [UNDISCH_TAC (← q r"a < &n0 * inv(&(SUC m0))") THEN ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC, ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"&p * inv(&(SUC m0)) <= a") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"p:num"))) THEN UNDISCH_TAC (← q r"n0 = SUC p") THEN ARITH_TAC, ALL_TAC] THEN MAP_EVERY EXISTS_TAC [(← q r"n0:num"), (← q r"m0:num")] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"a + inv(&(SUC m0))") THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC), REAL_ADD_RDISTRIB, REAL_MUL_LID] THEN REWRITE_TAC [REAL_OF_NUM_SUC] THEN ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { INTEGRABLE_RESTRICT_IMP, NN_EXPECTATION_RESTRICT, EXPECTATION_RESTRICT,
           gen_cond_exp, ABSOLUTELY_CONTINUOUS_RESTRICT, GEN_COND_EXP_EXISTS,
           GEN_COND_EXP_CONDITIONING, GEN_COND_EXP_MEASURABLE_WRT,
           GEN_COND_EXP_INTEGRABLE, GEN_COND_EXP_TOWER, GEN_DOOB_MARTINGALE,
           MEASURABLE_WRT_STRICT_LT, MEASURABLE_WRT_LEVEL_SET, SIMPLE_RV_ABS_BOUNDED,
           SIMPLE_RV_SUM_INDICATOR, INTEGRABLE_SUM_FINITE, EXPECTATION_SUM_FINITE,
           TO_POINTWISE, EXP_SIMPLE_MUL_DECOMP, MEASURABLE_WRT_NEG, MEASURABLE_WRT_CMUL,
           NONNEG_RATIONALS_DENSE }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 6319 to 6868               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence10 where
  -- @@FIELDS
  MEASURABLE_WRT_DIFF_LT : thm
  MEASURABLE_WRT_SUB : thm
  MEASURABLE_WRT_ADD : thm
  NONNEG_MEASURABLE_WRT_ZERO_INTEGRALS_AE_ZERO : thm
  EXPECTATION_NONNEG_ZERO_AE_ZERO : thm
  GEN_COND_EXP_AE_UNIQUE : thm
  RADON_NIKODYM_UNIQUE : thm
  GEN_COND_EXP_NONNEG : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence10 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence08 : MartingaleConvergence08) (BMartingaleConvergence09 : MartingaleConvergence09) :
    ExceptT String IO MartingaleConvergence10 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, .. } := D
  let { COUNTABLE_IMAGE, ETA_AX, EXPECTATION_CMUL, EXPECTATION_INDICATOR,
        EXPECTATION_MONO, EXPECTATION_POS, EXPECTATION_SUB, EXTENSION, FORALL_IN_IMAGE,
        FUN_EQ_THM, INTEGRABLE_ADD, INTEGRABLE_CMUL_ALT,
        INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_INDICATOR,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_NEG, IN_DIFF, IN_ELIM_THM, IN_IMAGE,
        IN_INTER, IN_UNION, IN_UNIONS, IN_UNIV, .. } := D.core1
  let { LT_0, MEASURABLE_WRT_EVENTS, NULL_EVENT_COUNTABLE_UNION, NULL_EVENT_UNION,
        NUMPAIR_DEST, NUM_COUNTABLE, PROB_POSITIVE, REAL_ARCH_INV, .. } := D.core2
  let { REAL_LE_ANTISYM, REAL_LE_LMUL_EQ, REAL_LE_MUL, REAL_LE_REFL, REAL_LE_TRANS,
        REAL_LT_IMP_LE, REAL_LT_INV, REAL_LT_LE, REAL_MUL_LZERO, REAL_MUL_RID,
        REAL_MUL_RZERO, REAL_NEG_NEG, REAL_OF_NUM_LT, SIGMA_ALGEBRA_UNION_COUNTABLE, .. } := D.core3
  let { SUBSET, SUBSET_ANTISYM, SUB_SIGMA_ALGEBRA_COMPL, SUB_SIGMA_ALGEBRA_INTER,
        SUB_SIGMA_ALGEBRA_UNION, UNION_SUBSET, almost_surely, indicator_fn,
        measurable_wrt, null_event, real_ge, real_sub, sub_sigma_algebra, .. } := D.core4
  let { SUB_SIGMA_ALGEBRA_SELF, .. } := BMartingaleConvergence08
  let { GEN_COND_EXP_CONDITIONING, GEN_COND_EXP_INTEGRABLE,
        GEN_COND_EXP_MEASURABLE_WRT, MEASURABLE_WRT_NEG, MEASURABLE_WRT_STRICT_LT,
        NONNEG_RATIONALS_DENSE, .. } := BMartingaleConvergence09
  -- @@SCOPE END

  let MEASURABLE_WRT_DIFF_LT ← prove
    r"!p:A prob_space G (f:A->real) (g:A->real) c.
     sub_sigma_algebra p G /\ measurable_wrt p G f /\ measurable_wrt p G g
     ==> {x | x IN prob_carrier p /\ f x - g x < c} IN G"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!q. {x:A | x IN prob_carrier p /\ f x < q} INTER
         {x | x IN prob_carrier p /\ g x > q - c} IN G") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool")] SUB_SIGMA_ALGEBRA_INTER) THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_STRICT_LT THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ g x > q - c} =
       prob_carrier p DIFF {x | x IN prob_carrier p /\ g x <= q - c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"w:A") THEN ASM_CASES_TAC (← q r"(w:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G g") THEN REWRITE_TAC [measurable_wrt] THEN MESON_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN ABBREV_TAC (← q r"S_all =
     UNIONS (IMAGE (\i.
       {x:A | x IN prob_carrier p /\
              f x < &(NUMFST i) * inv(&(SUC(NUMSND i)))} INTER
       {x | x IN prob_carrier p /\
            g x > &(NUMFST i) * inv(&(SUC(NUMSND i))) - c})
     (:num))
     UNION
     UNIONS (IMAGE (\i.
       {x:A | x IN prob_carrier p /\
              f x < --(&(NUMFST i) * inv(&(SUC(NUMSND i))))} INTER
       {x | x IN prob_carrier p /\
            g x > --(&(NUMFST i) * inv(&(SUC(NUMSND i)))) - c})
     (:num))") THEN SUBGOAL_THEN (← q r"S_all:A->bool IN G") ASSUME_TAC THENL [EXPAND_TAC "S_all" THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool")] SUB_SIGMA_ALGEBRA_UNION) THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x - g x < c} = S_all") (fun th => ASM_REWRITE_TAC [th]) THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL [EXPAND_TAC "S_all" THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNION, IN_UNIONS, IN_IMAGE, IN_UNIV, IN_INTER] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"(g:A->real) w + c > &0") THENL [ASM_CASES_TAC (← q r"&0 <= (f:A->real) w") THENL [MP_TAC (← SPECL [(← q r"(f:A->real) w"), (← q r"(g:A->real) w + c")] NONNEG_RATIONALS_DENSE) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC)) THEN DISJ1_TAC THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
       f x < &(NUMFST(NUMPAIR n m)) * inv(&(SUC(NUMSND(NUMPAIR n m))))}
       INTER
       {x | x IN prob_carrier p /\
       g x > &(NUMFST(NUMPAIR n m)) *
             inv(&(SUC(NUMSND(NUMPAIR n m)))) - c}") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"NUMPAIR n m") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [NUMPAIR_DEST, IN_INTER, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, DISJ1_TAC THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
       f x < &(NUMFST(NUMPAIR 0 0)) *
             inv(&(SUC(NUMSND(NUMPAIR 0 0))))} INTER
       {x | x IN prob_carrier p /\
       g x > &(NUMFST(NUMPAIR 0 0)) *
             inv(&(SUC(NUMSND(NUMPAIR 0 0)))) - c}") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"NUMPAIR 0 0") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [NUMPAIR_DEST, IN_INTER, IN_ELIM_THM] THEN ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC], MP_TAC (← SPECL [(← q r"--((g:A->real) w + c)"), (← q r"--((f:A->real) w)")] NONNEG_RATIONALS_DENSE) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC)) THEN DISJ2_TAC THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
      f x < --(&(NUMFST(NUMPAIR n m)) *
              inv(&(SUC(NUMSND(NUMPAIR n m)))))} INTER
      {x | x IN prob_carrier p /\
      g x > --(&(NUMFST(NUMPAIR n m)) *
              inv(&(SUC(NUMSND(NUMPAIR n m))))) - c}") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"NUMPAIR n m") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [NUMPAIR_DEST, IN_INTER, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], EXPAND_TAC "S_all" THEN REWRITE_TAC [UNION_SUBSET] THEN CONJ_TAC THEN REWRITE_TAC [SUBSET, IN_UNIONS, IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN UNDISCH_TAC (← q r"(w:A) IN t") THEN ASM_REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC])

  let MEASURABLE_WRT_SUB ← prove
    r"!p:A prob_space G (f:A->real) (g:A->real).
     sub_sigma_algebra p G /\ measurable_wrt p G f /\ measurable_wrt p G g
     ==> measurable_wrt p G (\x. f x - g x)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x - g x <= v} =
     prob_carrier p DIFF {x | x IN prob_carrier p /\ g x - f x < --v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"w:A") THEN ASM_CASES_TAC (← q r"(w:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_DIFF_LT THEN ASM_REWRITE_TAC []])

  let MEASURABLE_WRT_ADD ← prove
    r"!p:A prob_space G (f:A->real) (g:A->real).
     sub_sigma_algebra p G /\ measurable_wrt p G f /\ measurable_wrt p G g
     ==> measurable_wrt p G (\x. f x + g x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. (f:A->real) x + g x) = (\x. f x - --(g x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_sub, REAL_NEG_NEG], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_NEG THEN ASM_REWRITE_TAC [])

  let NONNEG_MEASURABLE_WRT_ZERO_INTEGRALS_AE_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space G (f:A->real).
      sub_sigma_algebra p G /\ integrable p f /\
      measurable_wrt p G f /\
      (!x. x IN prob_carrier p ==> &0 <= f x) /\
      (!A. A IN G ==> expectation p (\x. f x * indicator_fn A x) = &0)
      ==> almost_surely p {x | f x = &0}"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ ~(x IN {x | f x = &0})} =
       {x | x IN prob_carrier p /\ ~(f x = &0)}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM], ALL_TAC] THEN ABBREV_TAC (← q r"A_k = \k:num. {x:A | x IN prob_carrier p /\
                             f x >= inv(&(SUC k))}") THEN EXISTS_TAC (← q r"UNIONS {(A_k:num->A->bool) n | n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN X_GEN_TAC (← q r"k:num") THEN SUBGOAL_THEN (← q r"(A_k:num->A->bool) k IN G") ASSUME_TAC THENL [EXPAND_TAC "A_k" THEN BETA_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x >= inv(&(SUC k))} =
         prob_carrier p DIFF {x | x IN prob_carrier p /\ f x < inv(&(SUC k))}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"w:A") THEN ASM_CASES_TAC (← q r"(w:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_STRICT_LT THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A_k:num->A->bool) k IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN REWRITE_TAC [null_event] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(&(SUC k))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((A_k:num->A->bool) k) <= &0 <=>
        inv(&(SUC k)) * prob p (A_k k) <= inv(&(SUC k)) * &0") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_LE_LMUL_EQ THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RZERO]] THEN SUBGOAL_THEN (← q r"inv(&(SUC k)) * prob (p:A prob_space) ((A_k:num->A->bool) k) <=
        expectation p (\x. (f:A->real) x * indicator_fn (A_k k) x)") MP_TAC THENL [SUBGOAL_THEN (← q r"inv(&(SUC k)) * prob (p:A prob_space) ((A_k:num->A->bool) k) =
         expectation p (\x:A. inv(&(SUC k)) * indicator_fn (A_k k) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn ((A_k:num->A->bool) k):A->real")] EXPECTATION_CMUL) THEN BETA_TAC THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC [EXPECTATION_INDICATOR]], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN BETA_TAC THEN REPEAT CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn ((A_k:num->A->bool) k):A->real")] INTEGRABLE_CMUL_ALT) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"(w:A) IN (A_k:num->A->bool) k") MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "A_k" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM, real_ge] THEN MESON_TAC [], REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL]]], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(A_k:num->A->bool) k"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIONS] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < (f:A->real) w") MP_TAC THENL [ASM_MESON_TAC [REAL_LT_LE], ALL_TAC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(A_k:num->A->bool) (j - 1)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"j - 1") THEN REWRITE_TAC [IN_UNIV], ALL_TAC] THEN EXPAND_TAC "A_k" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM, real_ge] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC (j - 1) = j") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(j = 0)") THEN ARITH_TAC, MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []]])

  let EXPECTATION_NONNEG_ZERO_AE_ZERO ← prove
    r"!p:A prob_space f.
     integrable p f /\
     (!x. x IN prob_carrier p ==> &0 <= f x) /\
     expectation p f = &0
     ==> almost_surely p {x | f x = &0}"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"prob_events (p:A prob_space)"), (← q r"f:A->real")] NONNEG_MEASURABLE_WRT_ZERO_INTEGRALS_AE_ZERO) THEN ASM_REWRITE_TAC [SUB_SIGMA_ALGEBRA_SELF] THEN ANTS_TAC THENL [ALL_TAC, DISCH_THEN ACCEPT_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [MEASURABLE_WRT_EVENTS] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"A:A->bool") THEN DISCH_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) f") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN ASM_SIMP_TAC [INTEGRABLE_MUL_INDICATOR_FN] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO] THEN ASM_SIMP_TAC [REAL_LE_REFL], ASM_REWRITE_TAC [REAL_LE_REFL]], MATCH_MP_TAC EXPECTATION_POS THEN ASM_SIMP_TAC [INTEGRABLE_MUL_INDICATOR_FN] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO, REAL_LE_REFL] THEN ASM_SIMP_TAC []])

  let GEN_COND_EXP_AE_UNIQUE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    let r2 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space G (f:A->real) (g:A->real).
      sub_sigma_algebra p G /\
      measurable_wrt p G f /\ integrable p f /\
      measurable_wrt p G g /\ integrable p g /\
      (!A. A IN G ==>
        expectation p (\x. f x * indicator_fn A x) =
        expectation p (\x. g x * indicator_fn A x))
      ==> almost_surely p {x | f x = g x}"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ ~(x IN {x | (f:A->real) x = g x})} =
       {x | x IN prob_carrier p /\ ~(f x = g x)}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM], ALL_TAC] THEN ABBREV_TAC (← q r"A_n = \n:num. {x:A | x IN prob_carrier p /\
                             (f:A->real) x - g x >= inv(&(SUC n))}") THEN ABBREV_TAC (← q r"B_n = \n:num. {x:A | x IN prob_carrier p /\
                             (g:A->real) x - f x >= inv(&(SUC n))}") THEN EXISTS_TAC (← q r"UNIONS {(A_n:num->A->bool) n | n IN (:num)} UNION
                UNIONS {(B_n:num->A->bool) n | n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_UNION THEN CONJ_TAC THEN MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN X_GEN_TAC (← q r"k:num") THEN (SUBGOAL_THEN (← q r"(&0 < inv(&(SUC k)))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC]) THENL [SUBGOAL_THEN (← q r"(A_n:num->A->bool) k IN G") ASSUME_TAC THENL [EXPAND_TAC "A_n" THEN BETA_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x - g x >= inv(&(SUC k))} =
          prob_carrier p DIFF
            {x | x IN prob_carrier p /\ f x - g x < inv(&(SUC k))}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"w:A") THEN ASM_CASES_TAC (← q r"(w:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_DIFF_LT THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A_n:num->A->bool) k IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN REWRITE_TAC [null_event] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((A_n:num->A->bool) k) <= &0 <=>
         inv(&(SUC k)) * prob p (A_n k) <= inv(&(SUC k)) * &0") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_LE_LMUL_EQ THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RZERO]] THEN SUBGOAL_THEN (← q r"inv(&(SUC k)) * prob (p:A prob_space) ((A_n:num->A->bool) k) <=
         expectation p (\x. ((f:A->real) x - g x) *
                            indicator_fn (A_n k) x)") MP_TAC THENL [SUBGOAL_THEN (← q r"inv(&(SUC k)) * prob (p:A prob_space) ((A_n:num->A->bool) k) =
          expectation p (\x:A. inv(&(SUC k)) * indicator_fn (A_n k) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn ((A_n:num->A->bool) k):A->real")] EXPECTATION_CMUL) THEN BETA_TAC THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC [EXPECTATION_INDICATOR]], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN BETA_TAC THEN REPEAT CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn ((A_n:num->A->bool) k):A->real")] INTEGRABLE_CMUL_ALT) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x - g x) *
                  indicator_fn ((A_n:num->A->bool) k) x) =
           (\x. f x * indicator_fn (A_n k) x +
                --(g x * indicator_fn (A_n k) x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_NEG THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"(w:A) IN (A_n:num->A->bool) k") MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "A_n" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM, real_ge] THEN MESON_TAC [], REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x - g x) *
                indicator_fn ((A_n:num->A->bool) k) x) =
         (\x. f x * indicator_fn (A_n k) x -
              g x * indicator_fn (A_n k) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. (f:A->real) x * indicator_fn ((A_n:num->A->bool) k) x"), (← q r"\x:A. (g:A->real) x * indicator_fn ((A_n:num->A->bool) k) x")] EXPECTATION_SUB) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(A_n:num->A->bool) k"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"(B_n:num->A->bool) k IN G") ASSUME_TAC THENL [EXPAND_TAC "B_n" THEN BETA_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ g x - f x >= inv(&(SUC k))} =
          prob_carrier p DIFF
            {x | x IN prob_carrier p /\ g x - f x < inv(&(SUC k))}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"w:A") THEN ASM_CASES_TAC (← q r"(w:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_DIFF_LT THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(B_n:num->A->bool) k IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN REWRITE_TAC [null_event] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((B_n:num->A->bool) k) <= &0 <=>
         inv(&(SUC k)) * prob p (B_n k) <= inv(&(SUC k)) * &0") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_LE_LMUL_EQ THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RZERO]] THEN SUBGOAL_THEN (← q r"inv(&(SUC k)) * prob (p:A prob_space) ((B_n:num->A->bool) k) <=
         expectation p (\x. ((g:A->real) x - f x) *
                            indicator_fn (B_n k) x)") MP_TAC THENL [SUBGOAL_THEN (← q r"inv(&(SUC k)) * prob (p:A prob_space) ((B_n:num->A->bool) k) =
          expectation p (\x:A. inv(&(SUC k)) * indicator_fn (B_n k) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn ((B_n:num->A->bool) k):A->real")] EXPECTATION_CMUL) THEN BETA_TAC THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC [EXPECTATION_INDICATOR]], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN BETA_TAC THEN REPEAT CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn ((B_n:num->A->bool) k):A->real")] INTEGRABLE_CMUL_ALT) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. ((g:A->real) x - f x) *
                  indicator_fn ((B_n:num->A->bool) k) x) =
           (\x. g x * indicator_fn (B_n k) x +
                --(f x * indicator_fn (B_n k) x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_NEG THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"(w:A) IN (B_n:num->A->bool) k") MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "B_n" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM, real_ge] THEN MESON_TAC [], REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((g:A->real) x - f x) *
                indicator_fn ((B_n:num->A->bool) k) x) =
         (\x. g x * indicator_fn (B_n k) x -
              f x * indicator_fn (B_n k) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. (g:A->real) x * indicator_fn ((B_n:num->A->bool) k) x"), (← q r"\x:A. (f:A->real) x * indicator_fn ((B_n:num->A->bool) k) x")] EXPECTATION_SUB) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(B_n:num->A->bool) k"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNION, IN_UNIONS] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(f:A->real) w > g w \/ (g:A->real) w > f w") MP_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, DISCH_THEN DISJ_CASES_TAC] THENL [DISJ1_TAC THEN SUBGOAL_THEN (← q r"&0 < (f:A->real) w - g w") MP_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(A_n:num->A->bool) (j - 1)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"j - 1") THEN REWRITE_TAC [IN_UNIV], ALL_TAC] THEN EXPAND_TAC "A_n" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM, real_ge] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC (j - 1) = j") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(j = 0)") THEN ARITH_TAC, MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []], DISJ2_TAC THEN SUBGOAL_THEN (← q r"&0 < (g:A->real) w - f w") MP_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(B_n:num->A->bool) (j - 1)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"j - 1") THEN REWRITE_TAC [IN_UNIV], ALL_TAC] THEN EXPAND_TAC "B_n" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM, real_ge] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC (j - 1) = j") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(j = 0)") THEN ARITH_TAC, MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []]]])

  let RADON_NIKODYM_UNIQUE ← prove
    r"!p:A prob_space f g mu.
    integrable p f /\ integrable p g /\
    (!A. A IN prob_events p
         ==> expectation p (\x. f x * indicator_fn A x) = mu A) /\
    (!A. A IN prob_events p
         ==> expectation p (\x. g x * indicator_fn A x) = mu A)
    ==> almost_surely p {x | f x = g x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"prob_events(p:A prob_space)") THEN REWRITE_TAC [SUB_SIGMA_ALGEBRA_SELF] THEN ASM_REWRITE_TAC [MEASURABLE_WRT_EVENTS] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC []]])

  let GEN_COND_EXP_NONNEG ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space G (X:A->real).
      sub_sigma_algebra p G /\ integrable p X /\
      (!x. x IN prob_carrier p ==> &0 <= X x)
      ==> almost_surely p {x | &0 <= gen_cond_exp p G X x}"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              ~(x IN {x | &0 <= gen_cond_exp p G (X:A->real) x})} =
       {x | x IN prob_carrier p /\ gen_cond_exp p G X x < &0}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"A_k = \k:num. {x:A | x IN prob_carrier p /\
                             gen_cond_exp p G (X:A->real) x <
                             --inv(&(SUC k))}") THEN EXISTS_TAC (← q r"UNIONS {(A_k:num->A->bool) k | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN X_GEN_TAC (← q r"k:num") THEN SUBGOAL_THEN (← q r"(A_k:num->A->bool) k IN G") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(A_k:num->A->bool) k =
         {x:A | x IN prob_carrier p /\
                gen_cond_exp p G (X:A->real) x < --inv(&(SUC k))}") SUBST1_TAC THENL [EXPAND_TAC "A_k" THEN BETA_TAC THEN REFL_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"--inv(&(SUC k))")] MEASURABLE_WRT_STRICT_LT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A_k:num->A->bool) k IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN REWRITE_TAC [null_event] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(&(SUC k))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p G (X:A->real) x *
                             indicator_fn ((A_k:num->A->bool) k) x) =
        expectation p (\x. X x * indicator_fn (A_k k) x)") ASSUME_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= expectation p (\x:A. (X:A->real) x *
                                    indicator_fn ((A_k:num->A->bool) k) x)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:A->real) x * indicator_fn ((A_k:num->A->bool) k) x")] EXPECTATION_POS) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_SIMP_TAC [], REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p G (X:A->real) x *
                             indicator_fn ((A_k:num->A->bool) k) x) <=
        --(inv(&(SUC k))) * prob p ((A_k:num->A->bool) k)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"--(inv(&(SUC k))) * prob (p:A prob_space) ((A_k:num->A->bool) k) =
         expectation p (\x:A. --inv(&(SUC k)) * indicator_fn (A_k k) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"--inv(&(SUC k))"), (← q r"indicator_fn ((A_k:num->A->bool) k):A->real")] EXPECTATION_CMUL) THEN BETA_TAC THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [EXPECTATION_INDICATOR] THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN BETA_TAC THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real")] GEN_COND_EXP_INTEGRABLE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ASM_REWRITE_TAC [ETA_AX]], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"--inv(&(SUC k))"), (← q r"indicator_fn ((A_k:num->A->bool) k):A->real")] INTEGRABLE_CMUL_ALT) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"(w:A) IN (A_k:num->A->bool) k") MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "A_k" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((A_k:num->A->bool) k) <= &0 <=>
                    inv(&(SUC k)) * prob p (A_k k) <= inv(&(SUC k)) * &0") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_LE_LMUL_EQ THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RZERO] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"--(expectation p (\x:A. gen_cond_exp p G (X:A->real) x *
                      indicator_fn ((A_k:num->A->bool) k) x))") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIONS] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < --(gen_cond_exp p G (X:A->real) w)") MP_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(A_k:num->A->bool) (j - 1)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"j - 1") THEN REWRITE_TAC [IN_UNIV], ALL_TAC] THEN EXPAND_TAC "A_k" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC (j - 1) = j") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(j = 0)") THEN ARITH_TAC, UNDISCH_TAC (← q r"inv (&j) < --(gen_cond_exp p G (X:A->real) w)") THEN REAL_ARITH_TAC]])

  -- @@RETURN BEGIN
  return { MEASURABLE_WRT_DIFF_LT, MEASURABLE_WRT_SUB, MEASURABLE_WRT_ADD,
           NONNEG_MEASURABLE_WRT_ZERO_INTEGRALS_AE_ZERO, EXPECTATION_NONNEG_ZERO_AE_ZERO,
           GEN_COND_EXP_AE_UNIQUE, RADON_NIKODYM_UNIQUE, GEN_COND_EXP_NONNEG }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 6998 to 7660               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence11 where
  -- @@FIELDS
  GEN_COND_EXP_CMUL : thm
  GEN_COND_EXP_ADD : thm
  GEN_COND_EXP_SUB : thm
  GEN_COND_EXP_MONOTONE : thm
  GEN_COND_EXP_SEQ_MONO_AE : thm
  INTEGRAL_GAP_TENDS_0 : thm
  MEASURABLE_WRT_REALLIM : thm
  DECR_INTEGRAL_TENDS_0 : thm
  DECR_INTEGRAL_TENDS_0_AE : thm
  EXPECTATION_MUL_INDICATOR_CONULL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence11 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence04 : MartingaleConvergence04) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) :
    ExceptT String IO MartingaleConvergence11 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, .. } := D
  let { ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER, ALMOST_SURELY_SUBSET,
        COUNTABLE_IMAGE, COUNTABLE_SUBSET, DOMINATED_CONVERGENCE,
        DOMINATED_CONVERGENCE_AE, ETA_AX, EXPECTATION_ADD, EXPECTATION_CMUL,
        EXPECTATION_CONST, EXPECTATION_EXT, EXPECTATION_INDICATOR, EXPECTATION_MONO,
        EXPECTATION_SUB, EXTENSION, FORALL_IN_GSPEC, FORALL_IN_IMAGE, FUN_EQ_THM, GE,
        IMAGE_EQ_EMPTY, INTEGRABLE_ADD, INTEGRABLE_CMUL, INTEGRABLE_CMUL_ALT,
        INTEGRABLE_INDICATOR, INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_SUB,
        INTERS_IMAGE, IN_DIFF, IN_ELIM_THM, IN_INTER, IN_INTERS, IN_UNION, IN_UNIONS,
        IN_UNIV, LE_ADD, LE_REFL, .. } := D.core1
  let { LT_0, MEMBER_NOT_EMPTY, NULL_EVENT_COUNTABLE_UNION, NULL_EVENT_UNION,
        NUM_COUNTABLE, PROB_COMPL_IN_EVENTS, PROB_POSITIVE, RANDOM_VARIABLE_CONST,
        REALLIM_CONST, REALLIM_MUL, REALLIM_SEQUENTIALLY, REALLIM_SUB, REAL_ABS_NUM,
        REAL_ADD_LID, REAL_ADD_RID, REAL_ARCH_INV, REAL_ARCH_SIMPLE, .. } := D.core2
  let { REAL_INV_INV, REAL_LE_INV2, REAL_LE_LMUL_EQ, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LT_INV, REAL_LT_INV_EQ, REAL_MUL_LZERO,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_NOT_LE, REAL_NOT_LT, REAL_OF_NUM_LE,
        REAL_OF_NUM_LT, REAL_SUB_REFL, SIGMA_ALGEBRA_INTERS_COUNTABLE,
        SIGMA_ALGEBRA_UNION_COUNTABLE, .. } := D.core3
  let { SUBSET, SUBSET_UNIV, UNIONS_IMAGE, almost_surely, indicator_fn, measurable_wrt,
        null_event, real_abs, sub_sigma_algebra, .. } := D.core4
  let { EXPECTATION_MUL_INDICATOR_ZERO_PROB, .. } := BMartingaleConvergence04
  let { GEN_COND_EXP_CONDITIONING, GEN_COND_EXP_INTEGRABLE,
        GEN_COND_EXP_MEASURABLE_WRT, MEASURABLE_WRT_CMUL, MEASURABLE_WRT_STRICT_LT, .. } := BMartingaleConvergence09
  let { GEN_COND_EXP_AE_UNIQUE, MEASURABLE_WRT_ADD, MEASURABLE_WRT_DIFF_LT, .. } := BMartingaleConvergence10
  -- @@SCOPE END

  let GEN_COND_EXP_CMUL ← prove
    r"!p:A prob_space G (X:A->real) c.
    sub_sigma_algebra p G /\ integrable p X
    ==> almost_surely p
      {x | gen_cond_exp p G (\w. c * X w) x = c * gen_cond_exp p G X x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. c * (X:A->real) w)")] GEN_COND_EXP_MEASURABLE_WRT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. c * (X:A->real) w)")] GEN_COND_EXP_INTEGRABLE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"c:real")] MEASURABLE_WRT_CMUL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real")] GEN_COND_EXP_MEASURABLE_WRT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], SIMP_TAC []], REWRITE_TAC []], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"gen_cond_exp p G (X:A->real)")] INTEGRABLE_CMUL) THEN ANTS_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real")] GEN_COND_EXP_INTEGRABLE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], SIMP_TAC []], REWRITE_TAC []], X_GEN_TAC (← q r"A:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p G
        (\w. c * (X:A->real) w) x * indicator_fn A x) =
      expectation p (\x. (c * X x) * indicator_fn A x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. (c * (X:A->real) x) * indicator_fn (A:A->bool) x) =
      (\x. c * (X x * indicator_fn A x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. (c * gen_cond_exp p G (X:A->real) x) *
        indicator_fn (A:A->bool) x) =
      (\x. c * (gen_cond_exp p G X x * indicator_fn A x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. c * (X:A->real) x * indicator_fn (A:A->bool) x) =
      c * expectation p (\x. X x * indicator_fn A x)") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"\x:A. (X:A->real) x * indicator_fn (A:A->bool) x")] EXPECTATION_CMUL) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. c * gen_cond_exp p G (X:A->real) x *
        indicator_fn (A:A->bool) x) =
      c * expectation p (\x. gen_cond_exp p G X x * indicator_fn A x)") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"\x:A. gen_cond_exp p G (X:A->real) x *
       indicator_fn (A:A->bool) x")] EXPECTATION_CMUL) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real")] GEN_COND_EXP_INTEGRABLE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], ALL_TAC] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC []])

  let GEN_COND_EXP_ADD ← prove
    r"!p:A prob_space G (X:A->real) (Y:A->real).
    sub_sigma_algebra p G /\ integrable p X /\ integrable p Y
    ==> almost_surely p
      {x | gen_cond_exp p G (\w. X w + Y w) x =
           gen_cond_exp p G X x + gen_cond_exp p G Y x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. (X:A->real) w + (Y:A->real) w)")] GEN_COND_EXP_MEASURABLE_WRT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. (X:A->real) w + (Y:A->real) w)")] GEN_COND_EXP_INTEGRABLE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"gen_cond_exp p G (Y:A->real)")] MEASURABLE_WRT_ADD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool")] GEN_COND_EXP_MEASURABLE_WRT) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC []], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"gen_cond_exp p G (Y:A->real)")] INTEGRABLE_ADD) THEN ANTS_TAC THENL [CONJ_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool")] GEN_COND_EXP_INTEGRABLE) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC []], X_GEN_TAC (← q r"A:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p G
        (\w. (X:A->real) w + (Y:A->real) w) x *
        indicator_fn (A:A->bool) x) =
      expectation p (\x. (X x + Y x) * indicator_fn A x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((X:A->real) x + (Y:A->real) x) *
        indicator_fn (A:A->bool) x) =
      (\x. X x * indicator_fn A x + Y x * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. (gen_cond_exp p G (X:A->real) x +
        gen_cond_exp p G (Y:A->real) x) *
        indicator_fn (A:A->bool) x) =
      (\x. gen_cond_exp p G X x * indicator_fn A x +
           gen_cond_exp p G Y x * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (X:A->real) x *
        indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (Y:A->real) x *
        indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. gen_cond_exp p G (X:A->real) x *
        indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real")] GEN_COND_EXP_INTEGRABLE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. gen_cond_exp p G (Y:A->real) x *
        indicator_fn (A:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"Y:A->real")] GEN_COND_EXP_INTEGRABLE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_ADD] THEN BINOP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC []])

  let GEN_COND_EXP_SUB ← prove
    r"!p:A prob_space G (X:A->real) (Y:A->real).
    sub_sigma_algebra p G /\ integrable p X /\ integrable p Y
    ==> almost_surely p
      {x | gen_cond_exp p G (\w. X w - Y w) x =
           gen_cond_exp p G X x - gen_cond_exp p G Y x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(\w:A. (X:A->real) w - (Y:A->real) w) = (\w. X w + (-- &1) * Y w)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"Y:A->real"), (← q r"-- &1")] GEN_COND_EXP_CMUL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"(\w:A. (-- &1) * (Y:A->real) w)")] GEN_COND_EXP_ADD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REWRITE_TAC [almost_surely] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n1:A->bool") STRIP_ASSUME_TAC) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n2:A->bool") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"n1 UNION n2:A->bool") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_UNION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNION] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"gen_cond_exp p G (\w:A. -- &1 * (Y:A->real) w) w =
     -- &1 * gen_cond_exp p G Y w") THENL [DISJ1_TAC THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\
     ~(x IN {x | gen_cond_exp p G (\w. (X:A->real) w + -- &1 * Y w) x =
                  gen_cond_exp p G X x +
                  gen_cond_exp p G (\w. -- &1 * Y w) x})} SUBSET n1") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"~(gen_cond_exp p G (\w:A. (X:A->real) w + -- &1 * Y w) w =
     gen_cond_exp p G X w - gen_cond_exp p G Y w)") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, DISJ2_TAC THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\
     ~(x IN {x | gen_cond_exp p G (\w. -- &1 * (Y:A->real) w) x =
                  -- &1 * gen_cond_exp p G Y x})} SUBSET n2") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let GEN_COND_EXP_MONOTONE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a <= b ==> a - b <= &0")
    let r2 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space G (X:A->real) (Y:A->real).
      sub_sigma_algebra p G /\ integrable p X /\ integrable p Y /\
      (!x. x IN prob_carrier p ==> X x <= Y x)
      ==> almost_surely p {x | gen_cond_exp p G X x <= gen_cond_exp p G Y x}"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
        ~(x IN {x | gen_cond_exp p G (X:A->real) x <=
                     gen_cond_exp p G (Y:A->real) x})} =
       {x | x IN prob_carrier p /\
        gen_cond_exp p G Y x < gen_cond_exp p G X x}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN ABBREV_TAC (← q r"A_k = \k:num. {x:A | x IN prob_carrier p /\
                             gen_cond_exp p G (Y:A->real) x -
                             gen_cond_exp p G (X:A->real) x <
                             --inv(&(SUC k))}") THEN EXISTS_TAC (← q r"UNIONS {(A_k:num->A->bool) k | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN X_GEN_TAC (← q r"k:num") THEN SUBGOAL_THEN (← q r"(A_k:num->A->bool) k IN G") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(A_k:num->A->bool) k =
         {x:A | x IN prob_carrier p /\
                gen_cond_exp p G (Y:A->real) x -
                gen_cond_exp p G (X:A->real) x < --inv(&(SUC k))}") SUBST1_TAC THENL [EXPAND_TAC "A_k" THEN BETA_TAC THEN REFL_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"gen_cond_exp p G (Y:A->real)"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"--inv(&(SUC k))")] MEASURABLE_WRT_DIFF_LT) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A_k:num->A->bool) k IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN REWRITE_TAC [null_event] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(&(SUC k))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((A_k:num->A->bool) k) <= &0 <=>
        inv(&(SUC k)) * prob p (A_k k) <= inv(&(SUC k)) * &0") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_LE_LMUL_EQ THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RZERO]] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation p (\x:A.
       (gen_cond_exp p G (X:A->real) x -
        gen_cond_exp p G (Y:A->real) x) *
       indicator_fn ((A_k:num->A->bool) k) x)") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"inv(&(SUC k)) * prob (p:A prob_space) ((A_k:num->A->bool) k) =
         expectation p (\x:A. inv(&(SUC k)) * indicator_fn (A_k k) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn ((A_k:num->A->bool) k):A->real")] EXPECTATION_CMUL) THEN BETA_TAC THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC [EXPECTATION_INDICATOR]], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN BETA_TAC THEN REPEAT CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn ((A_k:num->A->bool) k):A->real")] INTEGRABLE_CMUL_ALT) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (X:A->real) x -
                 gen_cond_exp p G (Y:A->real) x) =
          (\x. (\x. gen_cond_exp p G X x) x -
               (\x. gen_cond_exp p G Y x) x)") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"(w:A) IN (A_k:num->A->bool) k") MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "A_k" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL]]], SUBGOAL_THEN (← q r"(\x:A. (gen_cond_exp p G (X:A->real) x -
                 gen_cond_exp p G (Y:A->real) x) *
                indicator_fn ((A_k:num->A->bool) k) x) =
         (\x. gen_cond_exp p G X x * indicator_fn (A_k k) x -
              gen_cond_exp p G Y x * indicator_fn (A_k k) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. gen_cond_exp p G (X:A->real) x *
          indicator_fn ((A_k:num->A->bool) k) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. gen_cond_exp p G (Y:A->real) x *
          indicator_fn ((A_k:num->A->bool) k) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_SUB] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p G (X:A->real) x *
          indicator_fn ((A_k:num->A->bool) k) x) =
         expectation p (\x. X x * indicator_fn (A_k k) x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p G (Y:A->real) x *
          indicator_fn ((A_k:num->A->bool) k) x) =
         expectation p (\x. Y x * indicator_fn (A_k k) x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (X:A->real) x *
          indicator_fn ((A_k:num->A->bool) k) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (Y:A->real) x *
          indicator_fn ((A_k:num->A->bool) k) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC EXPECTATION_MONO THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_SIMP_TAC [], REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIONS] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < gen_cond_exp p G (X:A->real) w -
             gen_cond_exp p G (Y:A->real) w") MP_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(A_k:num->A->bool) (j - 1)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"j - 1") THEN REWRITE_TAC [IN_UNIV], ALL_TAC] THEN EXPAND_TAC "A_k" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC (j - 1) = j") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(j = 0)") THEN ARITH_TAC, UNDISCH_TAC (← q r"inv (&j) < gen_cond_exp p G (X:A->real) w -
                     gen_cond_exp p G (Y:A->real) w") THEN REAL_ARITH_TAC]])

  let GEN_COND_EXP_SEQ_MONO_AE ← prove
    r"!p:A prob_space G X L.
     sub_sigma_algebra p G /\ (!n. integrable p (X n)) /\ integrable p L /\
     (!n x. x IN prob_carrier p ==> X n x <= X (SUC n) x) /\
     (!n x. x IN prob_carrier p ==> X n x <= L x)
     ==> almost_surely p
           {x | (!n. gen_cond_exp p G (X n) x <= gen_cond_exp p G (X (SUC n)) x) /\
                (!n. gen_cond_exp p G (X n) x <= gen_cond_exp p G L x)}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!n. almost_surely p
       {x:A | gen_cond_exp p G ((X:num->A->real) n) x <= gen_cond_exp p G (X (SUC n)) x /\
              gen_cond_exp p G (X n) x <= gen_cond_exp p G (L:A->real) x}") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(X:num->A->real) n"), (← q r"(X:num->A->real) (SUC n)")] GEN_COND_EXP_MONOTONE) THEN ASM_SIMP_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(X:num->A->real) n"), (← q r"L:A->real")] GEN_COND_EXP_MONOTONE) THEN ASM_SIMP_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | gen_cond_exp p G ((X:num->A->real) n) x <= gen_cond_exp p G (X (SUC n)) x} INTER
               {x:A | gen_cond_exp p G ((X:num->A->real) n) x <= gen_cond_exp p G (L:A->real) x}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {{x:A | gen_cond_exp p G ((X:num->A->real) n) x <= gen_cond_exp p G (X (SUC n)) x /\
                    gen_cond_exp p G (X n) x <= gen_cond_exp p G (L:A->real) x} | n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_INTERS, FORALL_IN_GSPEC, IN_UNIV, IN_ELIM_THM] THEN MESON_TAC []])

  let INTEGRAL_GAP_TENDS_0 ← prove
    r"!p:A prob_space X L A.
     (!n. integrable p (X n)) /\ integrable p L /\ A IN prob_events p /\
     (!n x. x IN prob_carrier p ==> &0 <= X n x) /\
     (!n x. x IN prob_carrier p ==> X n x <= X (SUC n) x) /\
     (!n x. x IN prob_carrier p ==> X n x <= L x) /\
     (!x. x IN prob_carrier p ==> ((\n. X n x) ---> L x) sequentially)
     ==> ((\n. expectation p (\x. (L x - X n x) * indicator_fn A x)) ---> &0)
         sequentially"
    (REPEAT STRIP_TAC THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. \x:A. (L x - (X:num->A->real) n x) * indicator_fn A x"), (← q r"\x:A. &0"), (← q r"\x:A. (L x - (X:num->A->real) 0 x) * indicator_fn A x")] DOMINATED_CONVERGENCE)) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_RID, REAL_ABS_NUM, REAL_LE_REFL] THEN SUBGOAL_THEN (← q r"(X:num->A->real) 0 x <= X n x /\ X n x <= L x") MP_TAC THENL [CONJ_TAC THENL [SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [REAL_LE_REFL], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(X:num->A->real) n x") THEN ASM_SIMP_TAC []], ASM_SIMP_TAC []], REAL_ARITH_TAC], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\n. (L x - (X:num->A->real) n x) * indicator_fn A x) --->
                   (L x - L x) * indicator_fn A x) sequentially") MP_TAC THENL [MATCH_MP_TAC REALLIM_MUL THEN REWRITE_TAC [REALLIM_CONST] THEN MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC [REALLIM_CONST] THEN ASM_SIMP_TAC [], REWRITE_TAC [REAL_SUB_REFL, REAL_MUL_LZERO]]], REWRITE_TAC [EXPECTATION_CONST] THEN SIMP_TAC []])

  let MEASURABLE_WRT_REALLIM ← prove
    r"!p:A prob_space G Y Y_seq.
     sub_sigma_algebra p G /\
     (!n. measurable_wrt p G (Y_seq n)) /\
     (!x. x IN prob_carrier p ==> ((\n. Y_seq n x) ---> Y x) sequentially)
     ==> measurable_wrt p G Y"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"a:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ Y x <= a} =
     INTERS (IMAGE (\m. UNIONS (IMAGE (\N.
       INTERS (IMAGE (\n. {x | x IN prob_carrier p /\
         Y_seq n x < a + inv(&(SUC m))}) {n | n >= N})) (:num))) (:num))") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, INTERS_IMAGE, UNIONS_IMAGE, IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN X_GEN_TAC (← q r"m:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"inv(&(SUC m))"))) THEN REWRITE_TAC [REAL_LT_INV_EQ, REAL_OF_NUM_LT, LT_0] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") ASSUME_TAC) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"nn:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs(Y_seq (nn:num) (x:A) - Y x) < inv(&(SUC m))") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC (← q r"nn >= N:num") THEN ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC, DISCH_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN prob_carrier p") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") ASSUME_TAC) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC [GE, LE_REFL] THEN STRIP_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN ABBREV_TAC (← q r"eps = (Y (x:A) - a) / &2") THEN SUBGOAL_THEN (← q r"&0 < eps") ASSUME_TAC THENL [EXPAND_TAC "eps" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"inv(eps:real)") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"mm:num")) THEN SUBGOAL_THEN (← q r"((\n. Y_seq n (x:A)) ---> Y x) sequentially") MP_TAC THENL [FIRST_X_ASSUM (MATCH_MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"eps:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N2:num") ASSUME_TAC) THEN FIRST_X_ASSUM (fun th => tactic_of do pure (MP_TAC (← SPEC (← q r"mm:num") th) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N1:num") ASSUME_TAC))) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N1 + N2:num"))) THEN REWRITE_TAC [GE, LE_ADD] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N1 + N2:num"))) THEN ANTS_TAC THENL [ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"inv(&(SUC mm)) <= eps") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(inv(eps:real))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC [REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&mm") THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE] THEN ARITH_TAC, REWRITE_TAC [REAL_INV_INV, REAL_LE_REFL]], ASM_REAL_ARITH_TAC]], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTERS_COUNTABLE THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"m:num") THEN BETA_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION_COUNTABLE THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"N:num") THEN BETA_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTERS_COUNTABLE THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_STRICT_LT THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_IMAGE THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC (← q r"(:num)") THEN REWRITE_TAC [NUM_COUNTABLE, SUBSET_UNIV], REWRITE_TAC [IMAGE_EQ_EMPTY] THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN EXISTS_TAC (← q r"N:num") THEN REWRITE_TAC [IN_ELIM_THM, GE, LE_REFL]], MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE]], MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [IMAGE_EQ_EMPTY] THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_UNIV] THEN EXISTS_TAC (← q r"0") THEN REWRITE_TAC []])

  let DECR_INTEGRAL_TENDS_0 ← prove
    r"!p:A prob_space D.
     (!n. integrable p (D n)) /\
     (!n x. x IN prob_carrier p ==> &0 <= D n x) /\
     (!n x. x IN prob_carrier p ==> D (SUC n) x <= D n x) /\
     (!x. x IN prob_carrier p ==> ((\n. D n x) ---> &0) sequentially)
     ==> ((\n. expectation p (D n)) ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!n x:A. x IN prob_carrier p ==> D n x <= D 0 x") ASSUME_TAC THENL [INDUCT_TAC THENL [REWRITE_TAC [REAL_LE_REFL], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(D:num->A->real) n x") THEN ASM_SIMP_TAC []], ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"D:num->A->real"), (← q r"\x:A. &0"), (← q r"(D:num->A->real) 0")] DOMINATED_CONVERGENCE)) THEN REWRITE_TAC [EXPECTATION_CONST] THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN REWRITE_TAC [real_abs] THEN COND_CASES_TAC THEN ASM_SIMP_TAC [] THEN ASM_MESON_TAC [REAL_LE_TRANS, REAL_NOT_LE, REAL_LT_IMP_LE], SIMP_TAC []])

  let DECR_INTEGRAL_TENDS_0_AE ← prove
    r"!p:A prob_space D.
     (!n. integrable p (D n)) /\
     (!n x. x IN prob_carrier p ==> &0 <= D n x) /\
     (!n x. x IN prob_carrier p ==> D (SUC n) x <= D n x) /\
     almost_surely p {x | ((\n. D n x) ---> &0) sequentially}
     ==> ((\n. expectation p (D n)) ---> &0) sequentially"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!n x:A. x IN prob_carrier p ==> D n x <= D 0 x") ASSUME_TAC THENL [INDUCT_TAC THENL [REWRITE_TAC [REAL_LE_REFL], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(D:num->A->real) n x") THEN ASM_SIMP_TAC []], ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"D:num->A->real"), (← q r"\x:A. &0"), (← q r"(D:num->A->real) 0")] DOMINATED_CONVERGENCE_AE)) THEN REWRITE_TAC [EXPECTATION_CONST] THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN REWRITE_TAC [real_abs] THEN COND_CASES_TAC THEN ASM_SIMP_TAC [] THEN ASM_MESON_TAC [REAL_LE_TRANS, REAL_NOT_LE, REAL_LT_IMP_LE], REWRITE_TAC [RANDOM_VARIABLE_CONST], REWRITE_TAC [REAL_ABS_NUM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC []], SIMP_TAC []])

  let EXPECTATION_MUL_INDICATOR_CONULL ← prove
    r"!p:A prob_space f S.
     integrable p f /\ S IN prob_events p /\
     prob p (prob_carrier p DIFF S) = &0
     ==> expectation p (\x. f x * indicator_fn S x) = expectation p f"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"prob_carrier p DIFF (S:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"f:A->real"), (← q r"prob_carrier p DIFF (S:A->bool)")] EXPECTATION_MUL_INDICATOR_ZERO_PROB) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. f x * indicator_fn (S:A->bool) x"), (← q r"\x:A. f x * indicator_fn (prob_carrier p DIFF (S:A->bool)) x")] EXPECTATION_ADD) THEN ASM_SIMP_TAC [INTEGRABLE_MUL_INDICATOR_FN, REAL_ADD_RID] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. f x * indicator_fn (S:A->bool) x +
                         f x * indicator_fn (prob_carrier p DIFF S) x) =
    expectation p f") (fun th => REWRITE_TAC [th]) THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_DIFF] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_RID, REAL_ADD_RID, REAL_ADD_LID], MESON_TAC []])

  -- @@RETURN BEGIN
  return { GEN_COND_EXP_CMUL, GEN_COND_EXP_ADD, GEN_COND_EXP_SUB, GEN_COND_EXP_MONOTONE,
           GEN_COND_EXP_SEQ_MONO_AE, INTEGRAL_GAP_TENDS_0, MEASURABLE_WRT_REALLIM,
           DECR_INTEGRAL_TENDS_0, DECR_INTEGRAL_TENDS_0_AE,
           EXPECTATION_MUL_INDICATOR_CONULL }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 7689 to 8161               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence12 where
  -- @@FIELDS
  GEN_COND_EXP_DECR_TENDS_0 : thm
  GEN_COND_EXP_MCT : thm
  GEN_COND_EXP_ABS_BOUND : thm
  SUP_SEQ_VIA_INF : thm
  RANDOM_VARIABLE_SUP_SEQ_FN : thm
  SUP_TAIL_TENDS_0 : thm
  GEN_COND_EXP_DCT : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence12 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence11 : MartingaleConvergence11) :
    ExceptT String IO MartingaleConvergence12 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, SET_TAC, .. } := D
  let { ALMOST_SURELY_CARRIER, ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER,
        ALMOST_SURELY_SUBSET, CONVERGENT_REAL_BOUNDED_MONOTONE, DOMINATED_CONVERGENCE,
        DOMINATED_IMP_UI, ELEMENT_LE_SUP, ETA_AX, EVENTUALLY_SEQUENTIALLY,
        FORALL_IN_GSPEC, FORALL_IN_IMAGE, FUN_EQ_THM, GE, INF_APPROACH, INF_LE_ELEMENT,
        INTEGRABLE_CMUL, INTEGRABLE_DOMINATED, INTEGRABLE_IMP_RANDOM_VARIABLE,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_NEG, INTEGRABLE_POINTWISE_LIMIT_UI,
        INTEGRABLE_SUB, IN_DIFF, IN_ELIM_THM, IN_INTER, IN_INTERS, IN_UNION, IN_UNIV,
        LE_REFL, .. } := D.core1
  let { MEASURABLE_WRT_EQ_ON_CARRIER, MEASURABLE_WRT_EVENTS, MEMBER_NOT_EMPTY,
        NULL_EVENT_UNION, PROB_CARRIER_IN_EVENTS, PROB_DIFF_IN_EVENTS,
        PROB_SPACE_SIGMA_ALGEBRA, RANDOM_VARIABLE_ABS, RANDOM_VARIABLE_CMUL,
        RANDOM_VARIABLE_INF_SEQ, RANDOM_VARIABLE_POINTWISE_LIMIT, RANDOM_VARIABLE_SUB,
        REALLIM_CONST, REALLIM_LBOUND, REALLIM_NULL, REALLIM_NULL_ABS,
        REALLIM_NULL_COMPARISON, REALLIM_SEQUENTIALLY, REALLIM_SUB, REALLIM_UNIQUE,
        REAL_ABS_ABS, REAL_ABS_POS, REAL_BOUNDED_POS, .. } := D.core2
  let { REAL_HALF, REAL_LET_TRANS, REAL_LE_REFL, REAL_LE_TRANS, REAL_LT_IMP_LE,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_SUB_LE, REAL_SUB_REFL, REAL_SUB_RZERO,
        REAL_SUP_LE, REAL_SUP_LE_SUBSET, REAL_SUP_UNIQUE, SIGMA_ALGEBRA_SUBSET, .. } := D.core3
  let { SUBSET, TRIVIAL_LIMIT_SEQUENTIALLY, almost_surely, indicator_fn, null_event,
        prob_carrier, real_abs, reallim, .. } := D.core4
  let { GEN_COND_EXP_INTEGRABLE, GEN_COND_EXP_TOWER, .. } := BMartingaleConvergence09
  let { EXPECTATION_NONNEG_ZERO_AE_ZERO, GEN_COND_EXP_NONNEG, .. } := BMartingaleConvergence10
  let { DECR_INTEGRAL_TENDS_0_AE, EXPECTATION_MUL_INDICATOR_CONULL, GEN_COND_EXP_CMUL,
        GEN_COND_EXP_MONOTONE, GEN_COND_EXP_SUB, .. } := BMartingaleConvergence11
  -- @@SCOPE END

  let GEN_COND_EXP_DECR_TENDS_0 ← prove
    r"!p:A prob_space G D.
     sub_sigma_algebra p G /\
     (!n. integrable p (D n)) /\
     (!n x. x IN prob_carrier p ==> &0 <= D n x) /\
     (!n x. x IN prob_carrier p ==> D (SUC n) x <= D n x) /\
     almost_surely p {x | ((\n. D n x) ---> &0) sequentially}
     ==> almost_surely p
           {x | ((\n. gen_cond_exp p G (D n) x) ---> &0) sequentially}"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"g = \n:num. \x:A. gen_cond_exp p G ((D:num->A->real) n) x") THEN SUBGOAL_THEN (← q r"!n:num. integrable p ((g:num->A->real) n)") ASSUME_TAC THENL [EXPAND_TAC "g" THEN GEN_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
       {x:A | (!n. &0 <= (g:num->A->real) n x) /\
              (!n. g (SUC n) x <= g n x)}") ASSUME_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {{x:A | &0 <= (g:num->A->real) n x /\ g (SUC n) x <= g n x} |
             n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | &0 <= (g:num->A->real) n x} INTER {x:A | g (SUC n) x <= g n x}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THENL [EXPAND_TAC "g" THEN MATCH_MP_TAC GEN_COND_EXP_NONNEG THEN ASM_SIMP_TAC [], EXPAND_TAC "g" THEN MATCH_MP_TAC GEN_COND_EXP_MONOTONE THEN ASM_SIMP_TAC []], REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN MESON_TAC []], REWRITE_TAC [IN_INTERS, FORALL_IN_GSPEC, IN_UNIV, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [almost_surely])) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N0:A->bool") STRIP_ASSUME_TAC) THEN ABBREV_TAC (← q r"good = prob_carrier p DIFF (N0:A->bool)") THEN SUBGOAL_THEN (← q r"(good:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "good" THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [PROB_CARRIER_IN_EVENTS] THEN ASM_MESON_TAC [null_event], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob p (prob_carrier p DIFF (good:A->bool)) = &0") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"prob_carrier p DIFF (good:A->bool) = N0") SUBST1_TAC THENL [EXPAND_TAC "good" THEN SUBGOAL_THEN (← q r"(N0:A->bool) SUBSET prob_carrier p") MP_TAC THENL [ASM_MESON_TAC [null_event, SIGMA_ALGEBRA_SUBSET, prob_carrier, PROB_SPACE_SIGMA_ALGEBRA], ALL_TAC] THEN SET_TAC [], ASM_MESON_TAC [null_event]], ALL_TAC] THEN ABBREV_TAC (← q r"gc = \n:num. \x:A. (g:num->A->real) n x * indicator_fn good x") THEN SUBGOAL_THEN (← q r"!n:num. integrable p ((gc:num->A->real) n)") ASSUME_TAC THENL [EXPAND_TAC "gc" THEN GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN good
       ==> (!n. &0 <= (g:num->A->real) n x) /\ (!n. g (SUC n) x <= g n x)") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN EXPAND_TAC "good" THEN REWRITE_TAC [IN_DIFF] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\
     ~(x IN {x | (!n. &0 <= (g:num->A->real) n x) /\
                 (!n. g (SUC n) x <= g n x)})} SUBSET N0") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n x:A. x IN prob_carrier p ==> &0 <= (gc:num->A->real) n x") ASSUME_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN EXPAND_TAC "gc" THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_RID, REAL_LE_REFL] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n x:A. x IN prob_carrier p ==> (gc:num->A->real) (SUC n) x <= gc n x") ASSUME_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN EXPAND_TAC "gc" THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RZERO, REAL_MUL_RID, REAL_LE_REFL] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n x:A. x IN prob_carrier p ==> (gc:num->A->real) n x <= gc 0 x") ASSUME_TAC THENL [INDUCT_TAC THENL [REWRITE_TAC [REAL_LE_REFL], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(gc:num->A->real) n x") THEN ASM_SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p
       ==> ?l. ((\n. (gc:num->A->real) n x) ---> l) sequentially") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC CONVERGENT_REAL_BOUNDED_MONOTONE THEN CONJ_TAC THENL [REWRITE_TAC [REAL_BOUNDED_POS] THEN EXISTS_TAC (← q r"abs((gc:num->A->real) 0 x) + &1") THEN CONJ_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [FORALL_IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"m:num") THEN SUBGOAL_THEN (← q r"&0 <= (gc:num->A->real) m x /\ gc m x <= gc 0 x") (fun th => MP_TAC th THEN REAL_ARITH_TAC) THEN ASM_SIMP_TAC []], DISJ2_TAC THEN GEN_TAC THEN ASM_SIMP_TAC []], ALL_TAC] THEN ABBREV_TAC (← q r"W = \x:A. reallim sequentially (\n. (gc:num->A->real) n x)") THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p
       ==> ((\n. (gc:num->A->real) n x) ---> (W:A->real) x) sequentially") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "W" THEN BETA_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← SELECT_RULE th))) THEN REWRITE_TAC [(← GSYM reallim)], ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable p (W:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POINTWISE_LIMIT THEN EXISTS_TAC (← q r"gc:num->A->real") THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==> &0 <= (W:A->real) x") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n. (gc:num->A->real) n x"), (← q r"(W:A->real) x"), (← q r"&0")] REALLIM_LBOUND) THEN ASM_SIMP_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (W:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_POINTWISE_LIMIT_UI THEN EXISTS_TAC (← q r"gc:num->A->real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC DOMINATED_IMP_UI THEN EXISTS_TAC (← q r"(gc:num->A->real) 0") THEN ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 <= (gc:num->A->real) n x /\ gc n x <= gc 0 x") (fun th => MP_TAC th THEN REAL_ARITH_TAC) THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (W:A->real) = &0") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"((\n. expectation p ((gc:num->A->real) n)) ---> expectation p (W:A->real))
      sequentially") MP_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"gc:num->A->real"), (← q r"W:A->real"), (← q r"(gc:num->A->real) 0")] DOMINATED_CONVERGENCE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 <= (gc:num->A->real) n x /\ gc n x <= gc 0 x") (fun th => MP_TAC th THEN REAL_ARITH_TAC) THEN ASM_SIMP_TAC [], SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. expectation p ((gc:num->A->real) n) = expectation p ((D:num->A->real) n)") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "gc" THEN SUBGOAL_THEN (← q r"expectation p (\x:A. (g:num->A->real) n x * indicator_fn good x) =
       expectation p ((g:num->A->real) n)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_MUL_INDICATOR_CONULL THEN ASM_REWRITE_TAC [ETA_AX], EXPAND_TAC "g" THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_TOWER THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n. expectation p ((D:num->A->real) n)"), (← q r"expectation p (W:A->real)"), (← q r"&0")] REALLIM_UNIQUE) THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN MATCH_MP_TAC DECR_INTEGRAL_TENDS_0_AE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p {x:A | (W:A->real) x = &0}") ASSUME_TAC THENL [MATCH_MP_TAC EXPECTATION_NONNEG_ZERO_AE_ZERO THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"good INTER {x:A | (W:A->real) x = &0}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"N0:A->bool") THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "good" THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_DIFF] THEN MESON_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!n. (gc:num->A->real) n x = gen_cond_exp p G ((D:num->A->real) n) x") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "gc" THEN BETA_TAC THEN SUBGOAL_THEN (← q r"indicator_fn (good:A->bool) x = &1") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RID] THEN EXPAND_TAC "g" THEN REWRITE_TAC []], ALL_TAC] THEN UNDISCH_TAC (← q r"!x:A. x IN prob_carrier p
        ==> ((\n. (gc:num->A->real) n x) ---> (W:A->real) x) sequentially") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC []])

  let GEN_COND_EXP_MCT ← prove
    r"!p:A prob_space G X L.
     sub_sigma_algebra p G /\
     (!n. integrable p (X n)) /\ integrable p L /\
     (!n x. x IN prob_carrier p ==> X n x <= X (SUC n) x) /\
     (!n x. x IN prob_carrier p ==> X n x <= L x) /\
     (!x. x IN prob_carrier p ==> ((\n. X n x) ---> L x) sequentially)
     ==> almost_surely p
           {x | ((\n. gen_cond_exp p G (X n) x) ---> gen_cond_exp p G L x)
                sequentially}"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"D = \n:num. \x:A. L x - (X:num->A->real) n x") THEN SUBGOAL_THEN (← q r"!n:num. integrable p ((D:num->A->real) n)") ASSUME_TAC THENL [EXPAND_TAC "D" THEN GEN_TAC THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
       {x:A | ((\n. gen_cond_exp p G ((D:num->A->real) n) x) ---> &0)
              sequentially}") ASSUME_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_DECR_TENDS_0 THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN EXPAND_TAC "D" THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(X:num->A->real) n x <= L x") MP_TAC THENL [ASM_SIMP_TAC [], REAL_ARITH_TAC], MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN EXPAND_TAC "D" THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(X:num->A->real) n x <= X (SUC n) x") MP_TAC THENL [ASM_SIMP_TAC [], REAL_ARITH_TAC], MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"prob_carrier (p:A prob_space)") THEN REWRITE_TAC [ALMOST_SURELY_CARRIER] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN EXPAND_TAC "D" THEN SUBGOAL_THEN (← q r"((\n. L x - (X:num->A->real) n x) ---> L x - L x) sequentially") MP_TAC THENL [MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC [REALLIM_CONST] THEN ASM_SIMP_TAC [], REWRITE_TAC [REAL_SUB_REFL]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
       {x:A | !n. gen_cond_exp p G ((D:num->A->real) n) x =
                  gen_cond_exp p G L x - gen_cond_exp p G (X n) x}") ASSUME_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {{x:A | gen_cond_exp p G ((D:num->A->real) n) x =
                     gen_cond_exp p G L x - gen_cond_exp p G (X n) x} |
              n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN X_GEN_TAC (← q r"n:num") THEN SUBGOAL_THEN (← q r"(\w:A. L w - (X:num->A->real) n w) = (D:num->A->real) n") ASSUME_TAC THENL [EXPAND_TAC "D" THEN REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"L:A->real"), (← q r"(X:num->A->real) n")] GEN_COND_EXP_SUB) THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_INTERS, FORALL_IN_GSPEC, IN_UNIV, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ((\n. gen_cond_exp p G ((D:num->A->real) n) x) ---> &0)
            sequentially} INTER
     {x:A | !n. gen_cond_exp p G ((D:num->A->real) n) x =
                gen_cond_exp p G L x - gen_cond_exp p G (X n) x}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(\n. gen_cond_exp p G ((X:num->A->real) n) x) =
      (\n. gen_cond_exp p G L x - gen_cond_exp p G ((D:num->A->real) n) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. gen_cond_exp p G L x - gen_cond_exp p G ((D:num->A->real) n) x)
       ---> gen_cond_exp p G L x - &0) sequentially") MP_TAC THENL [MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC [REALLIM_CONST] THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_SUB_RZERO]]])

  let GEN_COND_EXP_ABS_BOUND ← prove
    r"!p:A prob_space G (X:A->real).
    sub_sigma_algebra p G /\ integrable p X /\
    integrable p (\x. abs(X x))
    ==> almost_surely p
      {x | abs(gen_cond_exp p G X x) <=
           gen_cond_exp p G (\w. abs(X w)) x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"(\w:A. abs((X:A->real) w))")] GEN_COND_EXP_MONOTONE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. --((X:A->real) w))"), (← q r"(\w:A. abs((X:A->real) w))")] GEN_COND_EXP_MONOTONE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_NEG THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"-- &1")] GEN_COND_EXP_CMUL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [almost_surely] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n1:A->bool") STRIP_ASSUME_TAC) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n2:A->bool") STRIP_ASSUME_TAC) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n3:A->bool") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"n1 UNION n2 UNION n3:A->bool") THEN CONJ_TAC THENL [REPEAT (MATCH_MP_TAC NULL_EVENT_UNION THEN CONJ_TAC) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNION] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"gen_cond_exp p G (\w:A. -- &1 * (X:A->real) w) w =
     -- &1 * gen_cond_exp p G X w") THENL [ASM_CASES_TAC (← q r"gen_cond_exp p G (\w:A. --(X:A->real) w) w <=
      gen_cond_exp p G (\w. abs(X w)) w") THENL [ASM_CASES_TAC (← q r"gen_cond_exp p G (X:A->real) w <=
       gen_cond_exp p G (\w:A. abs(X w)) w") THENL [UNDISCH_TAC (← q r"~(abs (gen_cond_exp p G (X:A->real) w) <=
          gen_cond_exp p G (\w. abs (X w)) w)") THEN REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"gen_cond_exp p G (\w:A. --(X:A->real) w) w =
                   --gen_cond_exp p G X w") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\w:A. --(X:A->real) w) = (\w. -- &1 * X w)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_REAL_ARITH_TAC, DISJ2_TAC THEN DISJ2_TAC THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\
       ~(x IN {x | gen_cond_exp p G (X:A->real) x <=
                    gen_cond_exp p G (\w. abs(X w)) x})} SUBSET n3") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []], DISJ2_TAC THEN DISJ1_TAC THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\
      ~(x IN {x | gen_cond_exp p G (\w. --(X:A->real) w) x <=
                   gen_cond_exp p G (\w. abs(X w)) x})} SUBSET n2") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []], DISJ1_TAC THEN UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\
     ~(x IN {x | gen_cond_exp p G (\w. -- &1 * (X:A->real) w) x =
                  -- &1 * gen_cond_exp p G X x})} SUBSET n1") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let SUP_SEQ_VIA_INF ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"i < B - c <=> c < B - i")
    let r2 ← REAL_ARITH (← q r"i <= B - X ==> X <= B - i")
    prove
      r"!X:num->real B N.
       (!k. k >= N ==> &0 <= X k /\ X k <= B)
       ==> sup {X k | k >= N} = B - inf {B - X k | k >= N}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"~({B - (X:num->real) k | k >= N} = {})") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MAP_EVERY EXISTS_TAC [(← q r"B - (X:num->real) N"), (← q r"N:num")] THEN REWRITE_TAC [GE, LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"?b. !y. y IN {B - (X:num->real) k | k >= N} ==> b <= y") ASSUME_TAC THENL [EXISTS_TAC (← q r"&0") THEN REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC [REAL_SUB_LE], ALL_TAC] THEN MATCH_MP_TAC REAL_SUP_UNIQUE THEN CONJ_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC INF_LE_ELEMENT THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN MAP_EVERY EXISTS_TAC [(← q r"k:num")] THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"c:real") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"{B - (X:num->real) k | k >= N}"), (← q r"B - c:real")] INF_APPROACH) THEN ASM_REWRITE_TAC [r1] THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"y:real") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(X:num->real) k") THEN CONJ_TAC THENL [MAP_EVERY EXISTS_TAC [(← q r"k:num")] THEN ASM_REWRITE_TAC [], ASM_REAL_ARITH_TAC]])

  let RANDOM_VARIABLE_SUP_SEQ_FN ← prove
    r"!p:A prob_space (X:num->A->real) N g.
     (!n. random_variable p (X n)) /\ random_variable p g /\
     (!n x. x IN prob_carrier p ==> &0 <= X n x) /\
     (!n x. x IN prob_carrier p ==> X n x <= g x)
     ==> random_variable p (\x. sup {X k x | k >= N})"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM MEASURABLE_WRT_EVENTS)] THEN MATCH_MP_TAC MEASURABLE_WRT_EQ_ON_CARRIER THEN EXISTS_TAC (← q r"\x:A. g x - inf {g x - (X:num->A->real) k x | k >= N}") THEN CONJ_TAC THENL [REWRITE_TAC [MEASURABLE_WRT_EVENTS] THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. \x:A. g x - (X:num->A->real) k x"), (← q r"N:num")] RANDOM_VARIABLE_INF_SEQ) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\x:A. (X:num->A->real) n x) = X n") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM], ASM_REWRITE_TAC []], MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN REWRITE_TAC [REAL_SUB_LE] THEN ASM_SIMP_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC SUP_SEQ_VIA_INF THEN GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC []])

  let SUP_TAIL_TENDS_0 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> abs x < e ==> x < e")
    let r2 ← REAL_ARITH (← q r"abs(x - &0) = abs x")
    let r3 ← REAL_ARITH (← q r"abs(s - &0) = abs s")
    prove
      r"!a:num->real C.
       (!k. &0 <= a k) /\ (!k. a k <= C) /\ ((\k. a k) ---> &0) sequentially
       ==> ((\m. sup {a k | k >= m}) ---> &0) sequentially"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"((\k. (a:num->real) k) ---> &0) sequentially") THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &2"))) THEN ASM_REWRITE_TAC [REAL_HALF] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M:num") (LABEL_TAC "conv")) THEN EXISTS_TAC (← q r"M:num") THEN X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN REWRITE_TAC [r3] THEN SUBGOAL_THEN (← q r"&0 <= sup {(a:num->real) k | k >= m}") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(a:num->real) m") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ELEMENT_LE_SUP THEN CONJ_TAC THENL [EXISTS_TAC (← q r"C:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [GE, LE_REFL]], ALL_TAC] THEN ASM_SIMP_TAC [real_abs] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"e / &2") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"(a:num->real) m") THEN EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [GE, LE_REFL], REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN REMOVE_THEN "conv" (MP_TAC o (SPEC (← q r"k:num"))) THEN ANTS_TAC THENL [UNDISCH_TAC (← q r"k:num >= m") THEN UNDISCH_TAC (← q r"M:num <= m") THEN ARITH_TAC, REWRITE_TAC [r2] THEN MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC []]], ASM_REAL_ARITH_TAC])

  let GEN_COND_EXP_DCT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= w /\ w <= t ==> abs w <= abs t")
    let r2 ← REAL_ARITH (← q r"&0 <= a ==> a <= t ==> a <= abs t")
    prove
      r"!p:A prob_space G X Z Y.
       sub_sigma_algebra p G /\
       (!n. integrable p (X n)) /\ integrable p Z /\ integrable p Y /\
       (!n x. x IN prob_carrier p ==> abs(X n x) <= Y x) /\
       (!x. x IN prob_carrier p ==> abs(Z x) <= Y x) /\
       almost_surely p {x | ((\n. X n x) ---> Z x) sequentially}
       ==> almost_surely p
             {x | ((\n. gen_cond_exp p G (X n) x) ---> gen_cond_exp p G Z x)
                  sequentially}"
      (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"W = \m:num. \x:A. sup {abs((X:num->A->real) k x - Z x) | k >= m}") THEN SUBGOAL_THEN (← q r"!k:num. random_variable p (\x:A. abs((X:num->A->real) k x - Z x))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_ABS THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k x:A. x IN prob_carrier p ==> abs((X:num->A->real) k x - Z x) <= &2 * Y x") ASSUME_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"k:num"), (← q r"x:A")] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"abs((X:num->A->real) k x) <= Y x /\ abs(Z x) <= Y x") MP_TAC THENL [ASM_SIMP_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. integrable p (\x:A. (X:num->A->real) n x - Z x)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. integrable p (\x:A. abs((X:num->A->real) n x - Z x))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. &2 * Y x") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [ETA_AX], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_ABS] THEN SUBGOAL_THEN (← q r"abs((X:num->A->real) n x - Z x) <= &2 * Y x") MP_TAC THENL [ASM_SIMP_TAC [], MATCH_MP_TAC r2 THEN REWRITE_TAC [REAL_ABS_POS]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m:num. random_variable p ((W:num->A->real) m)") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "W" THEN BETA_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. \x:A. abs((X:num->A->real) k x - Z x)"), (← q r"m:num"), (← q r"\x:A. &2 * Y x")] RANDOM_VARIABLE_SUP_SEQ_FN) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [ETA_AX], REWRITE_TAC [REAL_ABS_POS]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m x:A. x IN prob_carrier p
         ==> &0 <= (W:num->A->real) m x /\ W m x <= &2 * Y x") ASSUME_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"m:num"), (← q r"x:A")] THEN DISCH_TAC THEN EXPAND_TAC "W" THEN BETA_TAC THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs((X:num->A->real) m x - Z x)") THEN REWRITE_TAC [REAL_ABS_POS] THEN MATCH_MP_TAC ELEMENT_LE_SUP THEN CONJ_TAC THENL [EXISTS_TAC (← q r"&2 * (Y:A->real) x") THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [GE, LE_REFL]], MATCH_MP_TAC REAL_SUP_LE THEN CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"abs((X:num->A->real) m x - Z x)") THEN EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [GE, LE_REFL], REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m:num. integrable p ((W:num->A->real) m)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. &2 * Y x") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [ETA_AX], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r1 THEN ASM_SIMP_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m n x:A. n >= m /\ x IN prob_carrier p
         ==> abs((X:num->A->real) n x - Z x) <= (W:num->A->real) m x") ASSUME_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"m:num"), (← q r"n:num"), (← q r"x:A")] THEN STRIP_TAC THEN EXPAND_TAC "W" THEN BETA_TAC THEN MATCH_MP_TAC ELEMENT_LE_SUP THEN CONJ_TAC THENL [EXISTS_TAC (← q r"&2 * (Y:A->real) x") THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p {x:A | ((\m. (W:num->A->real) m x) ---> &0) sequentially}") ASSUME_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ((\n. (X:num->A->real) n x) ---> Z x) sequentially}") THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN EXPAND_TAC "W" THEN BETA_TAC THEN MP_TAC (← ISPECL [(← q r"\k:num. abs((X:num->A->real) k x - Z x)"), (← q r"&2 * (Y:A->real) x")] SUP_TAIL_TENDS_0) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_POS], GEN_TAC THEN ASM_SIMP_TAC [], REWRITE_TAC [REALLIM_NULL_ABS] THEN ONCE_REWRITE_TAC [(← GSYM REALLIM_NULL)] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
         {x:A | ((\m. gen_cond_exp p G ((W:num->A->real) m) x) ---> &0)
                sequentially}") ASSUME_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_DECR_TENDS_0 THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"m:num"), (← q r"x:A")] THEN DISCH_TAC THEN ASM_SIMP_TAC [], MAP_EVERY X_GEN_TAC [(← q r"m:num"), (← q r"x:A")] THEN DISCH_TAC THEN EXPAND_TAC "W" THEN BETA_TAC THEN MATCH_MP_TAC REAL_SUP_LE_SUBSET THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"abs((X:num->A->real) (SUC m) x - Z x)") THEN EXISTS_TAC (← q r"SUC m") THEN REWRITE_TAC [GE, LE_REFL], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"j:num") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"j:num >= SUC m") THEN ARITH_TAC, EXISTS_TAC (← q r"&2 * (Y:A->real) x") THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"z:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. almost_surely p
          {x:A | gen_cond_exp p G (\w. (X:num->A->real) n w - Z w) x =
                 gen_cond_exp p G (X n) x - gen_cond_exp p G Z x}") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(X:num->A->real) n"), (← q r"Z:A->real")] GEN_COND_EXP_SUB) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. almost_surely p
          {x:A | abs(gen_cond_exp p G (\w. (X:num->A->real) n w - Z w) x)
                 <= gen_cond_exp p G (\w. abs((X:num->A->real) n w - Z w)) x}") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"\w:A. (X:num->A->real) n w - Z w")] GEN_COND_EXP_ABS_BOUND) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. almost_surely p
          {x:A | gen_cond_exp p G (\w. abs((X:num->A->real) n w - Z w)) x
                 <= gen_cond_exp p G ((W:num->A->real) n) x}") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"\w:A. abs((X:num->A->real) n w - Z w)"), (← q r"(W:num->A->real) n")] GEN_COND_EXP_MONOTONE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN ASM_SIMP_TAC [GE, LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
         {x:A | !n. gen_cond_exp p G (\w. (X:num->A->real) n w - Z w) x =
                    gen_cond_exp p G (X n) x - gen_cond_exp p G Z x}") ASSUME_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {{x:A | gen_cond_exp p G (\w. (X:num->A->real) n w - Z w) x =
                       gen_cond_exp p G (X n) x - gen_cond_exp p G Z x} | n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_INTERS, FORALL_IN_GSPEC, IN_UNIV, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
         {x:A | !n. abs(gen_cond_exp p G (\w. (X:num->A->real) n w - Z w) x)
                    <= gen_cond_exp p G (\w. abs((X:num->A->real) n w - Z w)) x}") ASSUME_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {{x:A | abs(gen_cond_exp p G (\w. (X:num->A->real) n w - Z w) x)
                       <= gen_cond_exp p G (\w. abs((X:num->A->real) n w - Z w)) x} |
                n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_INTERS, FORALL_IN_GSPEC, IN_UNIV, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
         {x:A | !n. gen_cond_exp p G (\w. abs((X:num->A->real) n w - Z w)) x
                    <= gen_cond_exp p G ((W:num->A->real) n) x}") ASSUME_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {{x:A | gen_cond_exp p G (\w. abs((X:num->A->real) n w - Z w)) x
                       <= gen_cond_exp p G ((W:num->A->real) n) x} | n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_SIMP_TAC [], REWRITE_TAC [IN_INTERS, FORALL_IN_GSPEC, IN_UNIV, IN_ELIM_THM] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
         {x:A | !n. abs(gen_cond_exp p G ((X:num->A->real) n) x -
                        gen_cond_exp p G Z x)
                    <= gen_cond_exp p G ((W:num->A->real) n) x}") ASSUME_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | !n. gen_cond_exp p G (\w. (X:num->A->real) n w - Z w) x =
                   gen_cond_exp p G (X n) x - gen_cond_exp p G Z x} INTER
        {x:A | !n. abs(gen_cond_exp p G (\w. (X:num->A->real) n w - Z w) x)
                   <= gen_cond_exp p G (\w. abs((X:num->A->real) n w - Z w)) x} INTER
        {x:A | !n. gen_cond_exp p G (\w. abs((X:num->A->real) n w - Z w)) x
                   <= gen_cond_exp p G ((W:num->A->real) n) x}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THEN ASM_REWRITE_TAC []], REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"n:num") THEN REPEAT (FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num")))) THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | !n. abs(gen_cond_exp p G ((X:num->A->real) n) x -
                      gen_cond_exp p G Z x)
                  <= gen_cond_exp p G ((W:num->A->real) n) x} INTER
       {x:A | ((\m. gen_cond_exp p G ((W:num->A->real) m) x) ---> &0)
              sequentially}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN STRIP_TAC THEN ONCE_REWRITE_TAC [REALLIM_NULL] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\n. gen_cond_exp p G ((W:num->A->real) n) x") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { GEN_COND_EXP_DECR_TENDS_0, GEN_COND_EXP_MCT, GEN_COND_EXP_ABS_BOUND,
           SUP_SEQ_VIA_INF, RANDOM_VARIABLE_SUP_SEQ_FN, SUP_TAIL_TENDS_0,
           GEN_COND_EXP_DCT }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 8404 to 8889               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence13 where
  -- @@FIELDS
  GEN_COND_EXP_SELF : thm
  GEN_COND_EXP_CONST : thm
  GEN_COND_EXP_ITERATED : thm
  MEASURABLE_WRT_INDICATOR : thm
  MEASURABLE_WRT_SUM : thm
  MEASURABLE_WRT_MUL_INDICATOR : thm
  GEN_COND_EXP_TAKE_OUT_INDICATOR : thm
  RV_LE_EVENT : thm
  SUBMARTINGALE_MULTI_STEP : thm
  SUBMARTINGALE_POS_PART : thm
  INTEGRABLE_CARRIER_AGREE : thm
  SUBMARTINGALE_SUB_CONST : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence13 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) :
    ExceptT String IO MartingaleConvergence13 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, .. } := D
  let { ETA_AX, EXPECTATION_CMUL, EXPECTATION_EXT, EXPECTATION_INDICATOR,
        EXPECTATION_MONO, EXPECTATION_SUB, EXTENSION, FUN_EQ_THM, INTEGRABLE_CMUL,
        INTEGRABLE_CONST, INTEGRABLE_INDICATOR, INTEGRABLE_MUL_INDICATOR_FN,
        INTEGRABLE_POS_PART, INTEGRABLE_SUB, IN_DIFF, IN_ELIM_THM, IN_INTER, IN_UNION,
        LE, LE_0, .. } := D.core1
  let { MEASURABLE_WRT_CONST, MEASURABLE_WRT_GE, NOT_IN_EMPTY, .. } := D.core2
  let { REAL_LE_TRANS, REAL_MUL_LID, REAL_MUL_LZERO, SIGMA_ALGEBRA_EMPTY,
        SIGMA_ALGEBRA_INTER, SIGMA_ALGEBRA_UNION, .. } := D.core3
  let { SUBSET, SUB_SIGMA_ALGEBRA_COMPL, SUB_SIGMA_ALGEBRA_IN_EVENTS,
        SUM_CLAUSES_NUMSEG, adapted, filtration, indicator_fn, integrable,
        measurable_wrt, random_variable, real_max, sigma_algebra, sub_sigma_algebra,
        submartingale, .. } := D.core4
  let { pos_part, .. } := BMartingaleConvergence01
  let { GEN_COND_EXP_CONDITIONING, GEN_COND_EXP_INTEGRABLE,
        GEN_COND_EXP_MEASURABLE_WRT, .. } := BMartingaleConvergence09
  let { GEN_COND_EXP_AE_UNIQUE, MEASURABLE_WRT_ADD, .. } := BMartingaleConvergence10
  -- @@SCOPE END

  let GEN_COND_EXP_SELF ← prove
    r"!p:A prob_space G (X:A->real).
    sub_sigma_algebra p G /\ integrable p X /\ measurable_wrt p G X
    ==> almost_surely p {x | gen_cond_exp p G X x = X x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (X:A->real) x) = gen_cond_exp p G X") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (X:A->real) x) = gen_cond_exp p G X") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC []])

  let GEN_COND_EXP_CONST ← prove
    r"!p:A prob_space G (c:real).
    sub_sigma_algebra p G
    ==> almost_surely p {x | gen_cond_exp p G (\w. c) x = c}"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC GEN_COND_EXP_SELF THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [REWRITE_TAC [INTEGRABLE_CONST], MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC []])

  let GEN_COND_EXP_ITERATED ← prove
    r"!p:A prob_space G H (X:A->real).
    sub_sigma_algebra p G /\ sub_sigma_algebra p H /\
    G SUBSET H /\ integrable p X
    ==> almost_surely p
      {x | gen_cond_exp p G (gen_cond_exp p H X) x =
           gen_cond_exp p G X x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (gen_cond_exp p H (X:A->real)) x) =
      gen_cond_exp p G (gen_cond_exp p H X)") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (gen_cond_exp p H (X:A->real)) x) =
      gen_cond_exp p G (gen_cond_exp p H X)") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (X:A->real) x) = gen_cond_exp p G X") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (X:A->real) x) = gen_cond_exp p G X") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p G
        (gen_cond_exp p H (X:A->real)) x *
        indicator_fn (A:A->bool) x) =
      expectation p (\x. gen_cond_exp p H X x * indicator_fn A x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN H") ASSUME_TAC THENL [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p H (X:A->real) x *
        indicator_fn (A:A->bool) x) =
      expectation p (\x. X x * indicator_fn A x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC []])

  let MEASURABLE_WRT_INDICATOR ← prove
    r"!p:A prob_space G (a:A->bool).
    sub_sigma_algebra p G /\ a IN G
    ==> measurable_wrt p G (indicator_fn a)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt, indicator_fn] THEN X_GEN_TAC (← q r"v:real") THEN ASM_CASES_TAC (← q r"v < &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (if x IN a then &1 else &0) <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, UNDISCH_TAC (← q r"sub_sigma_algebra (p:A prob_space) G") THEN REWRITE_TAC [sub_sigma_algebra] THEN STRIP_TAC THEN MATCH_MP_TAC SIGMA_ALGEBRA_EMPTY THEN ASM_REWRITE_TAC []], ASM_CASES_TAC (← q r"&1 <= v") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (if x IN a then &1 else &0) <= v} =
       prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [SIMP_TAC [], ALL_TAC] THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, UNDISCH_TAC (← q r"sub_sigma_algebra (p:A prob_space) G") THEN REWRITE_TAC [sub_sigma_algebra, sigma_algebra] THEN MESON_TAC []], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (if x IN a then &1 else &0) <= v} =
       prob_carrier (p:A prob_space) DIFF a") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"(if (x:A) IN a then &1 else &0) <= v") THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) = UNIONS G") SUBST1_TAC THENL [UNDISCH_TAC (← q r"sub_sigma_algebra (p:A prob_space) G") THEN REWRITE_TAC [sub_sigma_algebra] THEN MESON_TAC [], UNDISCH_TAC (← q r"sub_sigma_algebra (p:A prob_space) G") THEN REWRITE_TAC [sub_sigma_algebra, sigma_algebra] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]]]])

  let MEASURABLE_WRT_SUM ← prove
    r"!p:A prob_space G (f:num->A->real) n.
    sub_sigma_algebra p G /\ (!k. k <= n ==> measurable_wrt p G (f k))
    ==> measurable_wrt p G (\x. sum(0..n) (\k. f k x))"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(0..0) (\k. (f:num->A->real) k x)) = f 0") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, SUM_CLAUSES_NUMSEG], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC, STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. sum(0..SUC n) (\k. (f:num->A->real) k x)) =
      (\x. sum(0..n) (\k. f k x) + f (SUC n) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, SUM_CLAUSES_NUMSEG, LE_0], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, SUBGOAL_THEN (← q r"(\x:A. (f:num->A->real) (SUC n) x) = f(SUC n)") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]])

  let MEASURABLE_WRT_MUL_INDICATOR ← prove
    r"!p:A prob_space G (a:A->bool) (f:A->real).
    sub_sigma_algebra p G /\ a IN G /\ measurable_wrt p G f
    ==> measurable_wrt p G (\x. indicator_fn a x * f x)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt, indicator_fn] THEN X_GEN_TAC (← q r"v:real") THEN ASM_CASES_TAC (← q r"v < &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (if x IN a then &1 else &0) * f x <= v} =
      a INTER {x | x IN prob_carrier p /\ (f:A->real) x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_INTER] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(if (x:A) IN a then &1 else &0) * (f:A->real) x <= v") THEN ASM_CASES_TAC (← q r"(x:A) IN a") THEN ASM_REWRITE_TAC [] THENL [REWRITE_TAC [REAL_MUL_LID], REWRITE_TAC [REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REWRITE_TAC [REAL_MUL_LID]], SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G (f:A->real)") THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN REWRITE_TAC []], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (if x IN a then &1 else &0) * f x <= v} =
      (prob_carrier p DIFF a) UNION
      (a INTER {x | x IN prob_carrier p /\ (f:A->real) x <= v})") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNION, IN_DIFF, IN_INTER] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN a") THENL [DISJ2_TAC THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"(if (x:A) IN a then &1 else &0) * (f:A->real) x <= v") THEN ASM_REWRITE_TAC [REAL_MUL_LID], DISJ1_TAC THEN ASM_REWRITE_TAC []], DISCH_THEN (DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL [ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC [REAL_MUL_LID]]], SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_UNION THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_COMPL THEN ASM_REWRITE_TAC [], MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G (f:A->real)") THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN REWRITE_TAC []]]])

  let GEN_COND_EXP_TAKE_OUT_INDICATOR ← prove
    r"!p:A prob_space G (a:A->bool) (X:A->real).
    sub_sigma_algebra p G /\ a IN G /\ integrable p X
    ==> almost_surely p
      {x | gen_cond_exp p G (\w. indicator_fn a w * X w) x =
           indicator_fn a x * gen_cond_exp p G X x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\w:A. indicator_fn a w * (X:A->real) w)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\w:A. indicator_fn a w * (X:A->real) w) =
                  (\w. X w * indicator_fn a w)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC []], ALL_TAC] THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (\w. indicator_fn a w * (X:A->real) w) x) =
      gen_cond_exp p G (\w. indicator_fn a w * X w)") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (\w. indicator_fn a w * (X:A->real) w) x) =
      gen_cond_exp p G (\w. indicator_fn a w * X w)") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_MUL_INDICATOR THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (X:A->real) x) = gen_cond_exp p G X") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. indicator_fn a x * gen_cond_exp p G (X:A->real) x) =
      (\x. gen_cond_exp p G X x * indicator_fn a x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\x:A. gen_cond_exp p G (X:A->real) x) = gen_cond_exp p G X") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"B:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation p
       (\x:A. gen_cond_exp p G (\w. indicator_fn a w * (X:A->real) w) x *
              indicator_fn B x) =
      expectation p (\x. (indicator_fn a x * X x) * indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. (indicator_fn a x * (X:A->real) x) * indicator_fn B x) =
      (\x. X x * indicator_fn (a INTER B) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, indicator_fn, IN_INTER] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN a") THEN ASM_CASES_TAC (← q r"(x:A) IN B") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. (indicator_fn a x * gen_cond_exp p G (X:A->real) x) *
             indicator_fn B x) =
      (\x. gen_cond_exp p G X x * indicator_fn (a INTER B) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, indicator_fn, IN_INTER] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN a") THEN ASM_CASES_TAC (← q r"(x:A) IN B") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC []])

  let RV_LE_EVENT ← prove
    r"!p:A prob_space (X:A->real) v.
     random_variable p X
     ==> {x | x IN prob_carrier p /\ X x <= v} IN prob_events p"
    (REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [random_variable])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN REWRITE_TAC [])

  let SUBMARTINGALE_MULTI_STEP ← prove
    r"!p:A prob_space FF (X:num->A->real) m n A.
     submartingale p FF X /\ m <= n /\ A IN FF m
     ==> expectation p (\x. X m x * indicator_fn A x) <=
         expectation p (\x. X n x * indicator_fn A x)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [GEN_TAC THEN REWRITE_TAC [LE] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN REAL_ARITH_TAC, GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN REWRITE_TAC [LE] THEN DISCH_THEN (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
      (\x. (X:num->A->real) n x * indicator_fn A x)") THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(A:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, submartingale, SUBSET], ASM_MESON_TAC [submartingale]]]]])

  let SUBMARTINGALE_POS_PART ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real).
     submartingale p FF X
     ==> submartingale p FF (\n x. pos_part(X n x))"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN REWRITE_TAC [submartingale] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [adapted, measurable_wrt] THEN X_GEN_TAC (← q r"nn:num") THEN X_GEN_TAC (← q r"v:real") THEN REWRITE_TAC [pos_part] THEN ASM_CASES_TAC (← q r"v < &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ real_max ((X:num->A->real) nn x) (&0) <= v} =
       {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (fun (_ : thm) => ALL_TAC) MP_TAC) THEN REWRITE_TAC [real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC SIGMA_ALGEBRA_EMPTY THEN ASM_MESON_TAC [filtration, sub_sigma_algebra]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ real_max ((X:num->A->real) nn x) (&0) <= v} =
       {x | x IN prob_carrier p /\ X nn x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [adapted])) THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"nn:num"))) THEN DISCH_THEN (ACCEPT_TAC o (SPEC (← q r"v:real")))]], GEN_TAC THEN REWRITE_TAC [pos_part] THEN MATCH_MP_TAC INTEGRABLE_POS_PART THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MAP_EVERY X_GEN_TAC [(← q r"nn:num"), (← q r"a:A->bool")] THEN DISCH_TAC THEN REWRITE_TAC [pos_part] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) nn)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) nn)
     ((X:num->A->real) nn)") ASSUME_TAC THENL [ASM_MESON_TAC [adapted], ALL_TAC] THEN SUBGOAL_THEN (← q r"sigma_algebra ((FF:num->(A->bool)->bool) nn)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN ABBREV_TAC (← q r"B = a INTER
     {x:A | x IN prob_carrier p /\ (X:num->A->real) nn x >= &0}") THEN SUBGOAL_THEN (← q r"(B:A->bool) IN (FF:num->(A->bool)->bool) nn") ASSUME_TAC THENL [EXPAND_TAC "B" THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_GE THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x. max ((X:num->A->real) nn x) (&0) * indicator_fn a x) =
      expectation p (\x. X nn x * indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN EXPAND_TAC "B" THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"(x:A) IN a") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_max] THEN REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
     (\x. (X:num->A->real) (SUC nn) x * indicator_fn B x)") THEN CONJ_TAC THENL [ASM_MESON_TAC [submartingale], MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [sub_sigma_algebra, SUBSET]], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_POS_PART THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [sub_sigma_algebra, SUBSET]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN EXPAND_TAC "B" THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"(x:A) IN a") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_max] THEN REPEAT COND_CASES_TAC THEN ASM_REAL_ARITH_TAC]]])

  let INTEGRABLE_CARRIER_AGREE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a = b ==> abs a <= abs b")
    prove
      r"!p:A prob_space f g.
       integrable p g /\
       (!x. x IN prob_carrier p ==> f x = g x)
       ==> integrable p f"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space) (f:A->real)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"random_variable (p:A prob_space) (g:A->real)") MP_TAC THENL [ASM_MESON_TAC [integrable], ALL_TAC] THEN REWRITE_TAC [random_variable] THEN DISCH_TAC THEN X_GEN_TAC (← q r"aa:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (f:A->real) x <= aa} =
        {x | x IN prob_carrier p /\ (g:A->real) x <= aa}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [integrable] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"?B. !h:A->real.
      simple_rv (p:A prob_space) h /\
      (!x. x IN prob_carrier p ==> &0 <= h x) /\
      (!x. x IN prob_carrier p ==> h x <= abs ((g:A->real) x))
      ==> simple_expectation p h <= B") MP_TAC THENL [ASM_MESON_TAC [integrable], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:real")) THEN EXISTS_TAC (← q r"B:real") THEN X_GEN_TAC (← q r"h:A->real") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"h:A->real"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs((f:A->real) y)") THEN CONJ_TAC THENL [ASM_SIMP_TAC [], ALL_TAC] THEN ASM_MESON_TAC [r1], REWRITE_TAC []])

  let SUBMARTINGALE_SUB_CONST ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a - d <= b - d <=> a <= b")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c.
       submartingale p FF X ==>
       submartingale p FF (\n x. X n x - c)"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN REWRITE_TAC [submartingale] THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [adapted, measurable_wrt] THEN REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ (X:num->A->real) n x - c <= v} =
        {x | x IN prob_carrier p /\ X n x <= v + c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN RULE_ASSUM_TAC (REWRITE_RULE [adapted, measurable_wrt]) THEN ASM_REWRITE_TAC [], GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX, INTEGRABLE_CONST], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
       (\x:A. (X:num->A->real) n x * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
       (\x:A. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (indicator_fn (a:A->bool))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
       (\x:A. c * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (a:A->bool)")] INTEGRABLE_CMUL) THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x:A. ((X:num->A->real) n x - c) * indicator_fn (a:A->bool) x) =
        expectation p (\x. X n x * indicator_fn a x) - c * prob p a") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space)
          (\x:A. ((X:num->A->real) n x - c) * indicator_fn (a:A->bool) x) =
         expectation p (\x. X n x * indicator_fn a x - c * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:num->A->real) n x * indicator_fn (a:A->bool) x"), (← q r"\x:A. c * indicator_fn (a:A->bool) x")] EXPECTATION_SUB) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (a:A->bool)")] EXPECTATION_CMUL) THEN ASM_REWRITE_TAC [ETA_AX] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_SIMP_TAC [EXPECTATION_INDICATOR], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x:A. ((X:num->A->real) (SUC n) x - c) * indicator_fn (a:A->bool) x) =
        expectation p (\x. X (SUC n) x * indicator_fn a x) - c * prob p a") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space)
          (\x:A. ((X:num->A->real) (SUC n) x - c) *
                 indicator_fn (a:A->bool) x) =
         expectation p
          (\x. X (SUC n) x * indicator_fn a x - c * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x"), (← q r"\x:A. c * indicator_fn (a:A->bool) x")] EXPECTATION_SUB) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (a:A->bool)")] EXPECTATION_CMUL) THEN ASM_REWRITE_TAC [ETA_AX] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_SIMP_TAC [EXPECTATION_INDICATOR], ALL_TAC] THEN REWRITE_TAC [r1] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [submartingale])) THEN STRIP_TAC THEN ASM_MESON_TAC []])

  -- @@RETURN BEGIN
  return { GEN_COND_EXP_SELF, GEN_COND_EXP_CONST, GEN_COND_EXP_ITERATED,
           MEASURABLE_WRT_INDICATOR, MEASURABLE_WRT_SUM, MEASURABLE_WRT_MUL_INDICATOR,
           GEN_COND_EXP_TAKE_OUT_INDICATOR, RV_LE_EVENT, SUBMARTINGALE_MULTI_STEP,
           SUBMARTINGALE_POS_PART, INTEGRABLE_CARRIER_AGREE, SUBMARTINGALE_SUB_CONST }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 8996 to 9543               -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence14 where
  -- @@FIELDS
  NOT_BET_GAIN_NONNEG_EXPECTATION : thm
  DOOB_UPCROSSING_INEQUALITY : thm
  NONNEG_SUBMARTINGALE_MAXIMAL : thm
  DOOB_MAXIMAL_POS_PART : thm
  ADAPTED_IMP_RV : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence14 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence02 : MartingaleConvergence02) (BMartingaleConvergence13 : MartingaleConvergence13) :
    ExceptT String IO MartingaleConvergence14 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC,
        REAL_ARITH_TAC, SET_TAC, .. } := D
  let { ETA_AX, EXPECTATION_ADD, EXPECTATION_CMUL, EXPECTATION_CONST, EXPECTATION_EXT,
        EXPECTATION_INDICATOR, EXPECTATION_MONO, EXPECTATION_POS, EXPECTATION_SUB,
        EXTENSION, FUN_EQ_THM, INDICATOR_FN_DISJOINT_UNION, INTEGRABLE_ABS,
        INTEGRABLE_ADD, INTEGRABLE_BOUNDED, INTEGRABLE_CMUL, INTEGRABLE_CONST,
        INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_INDICATOR,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_POS_PART, INTEGRABLE_SUB, IN_DIFF,
        IN_ELIM_THM, IN_INTER, IN_UNION, LE_0, .. } := D.core1
  let { PROB_ADDITIVE, PROB_DIFF_IN_EVENTS, PROB_INTER_IN_EVENTS, RANDOM_VARIABLE_ADD,
        RANDOM_VARIABLE_CONST, REAL_ABS_NUM, REAL_ADD_ASSOC, REAL_ADD_LDISTRIB, .. } := D.core2
  let { REAL_LE_ADD, REAL_LE_ADD2, REAL_LE_REFL, REAL_LE_TRANS, REAL_MAX_GE,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_SUB_LE,
        RUNNING_MAX_EXCEEDS_IN_FILTRATION, RV_PREIMAGE_GE, .. } := D.core3
  let { SUBSET, SUB_SIGMA_ALGEBRA_IN_EVENTS, adapted, filtration, indicator_fn,
        measurable_wrt, random_variable, real_ge, running_max, sub_sigma_algebra,
        submartingale, .. } := D.core4
  let { POS_PART_POS, UPCROSSING_PHASE_SET_IN_FILTRATION, UPCROSSING_PHASE_SHIFT,
        not_bet_gain, num_upcrossings, pos_part, upcrossing_count, .. } := BMartingaleConvergence01
  let { UPCROSSING_POINTWISE_SUM_BOUND, .. } := BMartingaleConvergence02
  let { INTEGRABLE_CARRIER_AGREE, SUBMARTINGALE_POS_PART, SUBMARTINGALE_SUB_CONST, .. } := BMartingaleConvergence13
  -- @@SCOPE END

  let NOT_BET_GAIN_NONNEG_EXPECTATION ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b.
     submartingale p FF X /\ a < b ==>
     !n. integrable p
           (\x. not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n) /\
         &0 <= expectation p
           (\x. not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN ABBREV_TAC (← q r"pp = \k (x:A). pos_part((X:num->A->real) k x - a)") THEN SUBGOAL_THEN (← q r"submartingale (p:A prob_space) FF (pp:num->A->real)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(pp:num->A->real) = (\n x. pos_part((X:num->A->real) n x - a))") SUBST1_TAC THENL [EXPAND_TAC "pp" THEN REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC SUBMARTINGALE_POS_PART THEN MATCH_MP_TAC SUBMARTINGALE_SUB_CONST THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space)
    (\x. (pp:num->A->real) n x)") ASSUME_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k (x:A). pos_part((X:num->A->real) k x - a) =
    (pp:num->A->real) k x") ASSUME_TAC THENL [EXPAND_TAC "pp" THEN REWRITE_TAC [], ALL_TAC] THEN INDUCT_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. not_bet_gain (\k. (pp:num->A->real) k x)
     (&0) (b - a) 0) = (\x. &0)") (fun th => ASM_REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM, not_bet_gain], ALL_TAC] THEN REWRITE_TAC [INTEGRABLE_CONST] THEN SIMP_TAC [EXPECTATION_CONST, REAL_LE_REFL], FIRST_X_ASSUM (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
       (\x:A. not_bet_gain (\k. (pp:num->A->real) k x) (&0) (b - a) n) /\
      &0 <= expectation (p:A prob_space)
        (\x:A. not_bet_gain (\k. (pp:num->A->real) k x) (&0) (b - a) n)") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"integrable (p:A prob_space)
       (\x:A. not_bet_gain (\k. pos_part ((X:num->A->real) k x - a))
         (&0) (b - a) n)") THEN UNDISCH_TAC (← q r"&0 <= expectation (p:A prob_space)
       (\x:A. not_bet_gain (\k. pos_part ((X:num->A->real) k x - a))
         (&0) (b - a) n)") THEN ASM_REWRITE_TAC [] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. not_bet_gain (\k. (pp:num->A->real) k x) (&0) (b - a) (SUC n)) =
      (\x. not_bet_gain (\k. pp k x) (&0) (b - a) n +
           (if upcrossing_phase (\k. pp k x) (&0) (b - a) n = 0
            then &1 else &0) *
           (pp (SUC n) x - pp n x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, not_bet_gain], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. upcrossing_phase (\k. (pp:num->A->real) k x) (&0) (b - a) n =
            upcrossing_phase (\k. (X:num->A->real) k x) a b n") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN CONV_TAC SYM_CONV THEN EXPAND_TAC "pp" THEN MATCH_MP_TAC UPCROSSING_PHASE_SHIFT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\
     upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0}") THEN SUBGOAL_THEN (← q r"(A:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [EXPAND_TAC "A" THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] UPCROSSING_PHASE_SET_IN_FILTRATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN STRIP_TAC THEN EXPAND_TAC "A" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
     (\x:A. (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
             then &1 else &0) *
            ((pp:num->A->real) (SUC n) x - pp n x))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_CARRIER_AGREE THEN EXISTS_TAC (← q r"\x:A. ((pp:num->A->real) (SUC n) x - pp n x) *
      indicator_fn (A:A->bool) x") THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THEN ASM_REWRITE_TAC [ETA_AX], X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
     (\x:A. not_bet_gain (\k. (pp:num->A->real) k x) (&0) (b - a) n +
            (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
             then &1 else &0) *
            (pp (SUC n) x - pp n x))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. not_bet_gain (\k. (pp:num->A->real) k x) (&0) (b - a) n"), (← q r"\x:A. (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
             then &1 else &0) *
            ((pp:num->A->real) (SUC n) x - pp n x)")] EXPECTATION_ADD) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
       (\x:A. (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
               then &1 else &0) *
              ((pp:num->A->real) (SUC n) x - pp n x)) =
      expectation p (\x. pp (SUC n) x * indicator_fn (A:A->bool) x) -
      expectation p (\x. pp n x * indicator_fn A x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x:A. (if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 0
                then &1 else &0) *
               ((pp:num->A->real) (SUC n) x - pp n x)) =
       expectation p
        (\x. (pp (SUC n) x - pp n x) * indicator_fn (A:A->bool) x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((pp:num->A->real) (SUC n) x - pp n x) *
              indicator_fn (A:A->bool) x) =
       (\x. pp (SUC n) x * indicator_fn A x - pp n x * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_SUB THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN REWRITE_TAC [REAL_SUB_LE] THEN MP_TAC (← REWRITE_RULE [submartingale] (← ASSUME (← q r"submartingale (p:A prob_space) FF (pp:num->A->real)"))) THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"A:A->bool")])) THEN ASM_REWRITE_TAC []])

  let DOOB_UPCROSSING_INEQUALITY ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n.
     submartingale p FF X /\ a < b ==>
     (b - a) * expectation p (\x. &(num_upcrossings X a b n x))
     <= expectation p (\x. pos_part(X n x - a))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. random_variable (p:A prob_space)
      (\x. &(num_upcrossings (X:num->A->real) a b m x))") ASSUME_TAC THENL [INDUCT_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. &(num_upcrossings (X:num->A->real) a b 0 x)) = (\x. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, num_upcrossings, upcrossing_count], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ABBREV_TAC (← q r"S = {x:A | x IN prob_carrier p /\
      upcrossing_phase (\k. (X:num->A->real) k x) a b m = 1 /\
      X (SUC m) x >= b}") THEN SUBGOAL_THEN (← q r"(S:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "S" THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
          upcrossing_phase (\k. (X:num->A->real) k x) a b m = 1 /\
          X (SUC m) x >= b} =
        {x | x IN prob_carrier p /\
             upcrossing_phase (\k. X k x) a b m = 1} INTER
        {x | x IN prob_carrier p /\ X (SUC m) x >= b}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] UPCROSSING_PHASE_SET_IN_FILTRATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"m:num"))) THEN STRIP_TAC THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC m)"), (← q r"b:real")] RV_PREIMAGE_GE) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], SIMP_TAC []]], ALL_TAC] THEN REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"c:real") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
         &(num_upcrossings (X:num->A->real) a b (SUC m) x) <= c} =
       {x | x IN prob_carrier p /\
         &(num_upcrossings X a b m x) + indicator_fn (S:A->bool) x <= c}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&(num_upcrossings (X:num->A->real) a b (SUC m) x) =
        &(num_upcrossings X a b m x) + indicator_fn (S:A->bool) x") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [num_upcrossings, upcrossing_count, (← GSYM REAL_OF_NUM_ADD)] THEN SUBGOAL_THEN (← q r"&(if upcrossing_phase (\k. (X:num->A->real) k x) a b m = 1 /\
              X (SUC m) x >= b then 1 else 0) =
        indicator_fn (S:A->bool) x") (fun th => REWRITE_TAC [th]) THEN EXPAND_TAC "S" THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. &(num_upcrossings (X:num->A->real) a b m x)"), (← q r"indicator_fn (S:A->bool)")] RANDOM_VARIABLE_ADD) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"c:real"))) THEN REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
      (\x. &(num_upcrossings (X:num->A->real) a b n x))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&n") THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_NUM, REAL_OF_NUM_LE, num_upcrossings] THEN SPEC_TAC ((← q r"n:num"), (← q r"k:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_count, LE_0], REWRITE_TAC [upcrossing_count] THEN COND_CASES_TAC THEN ASM_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable (p:A prob_space)
      (\x. pos_part((X:num->A->real) k x - a))") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [pos_part] THEN MATCH_MP_TAC INTEGRABLE_POS_PART THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [INTEGRABLE_CONST, ETA_AX], ALL_TAC] THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] NOT_BET_GAIN_NONNEG_EXPECTATION) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space)
    (\x:A. pos_part((X:num->A->real) 0 x - a))") ASSUME_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(b - a) * expectation (p:A prob_space)
      (\x. &(num_upcrossings (X:num->A->real) a b n x)) =
     expectation p (\x. (b - a) * &(num_upcrossings X a b n x))") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM EXPECTATION_CMUL) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"Eu = expectation (p:A prob_space)
    (\x. (b - a) * &(num_upcrossings (X:num->A->real) a b n x))") THEN ABBREV_TAC (← q r"En = expectation (p:A prob_space)
    (\x. not_bet_gain (\k. pos_part((X:num->A->real) k x - a))
      (&0) (b - a) n)") THEN ABBREV_TAC (← q r"E0 = expectation (p:A prob_space)
    (\x. pos_part((X:num->A->real) 0 x - a))") THEN SUBGOAL_THEN (← q r"Eu + En + E0 <= expectation (p:A prob_space)
    (\x. pos_part((X:num->A->real) n x - a))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"Eu + En = expectation (p:A prob_space)
     (\x:A. (b - a) * &(num_upcrossings (X:num->A->real) a b n x) +
       not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n)") ASSUME_TAC THENL [EXPAND_TAC "Eu" THEN EXPAND_TAC "En" THEN MATCH_MP_TAC (← GSYM EXPECTATION_ADD) THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"Eu + En + E0 = expectation (p:A prob_space)
     (\x:A. (b - a) * &(num_upcrossings (X:num->A->real) a b n x) +
       not_bet_gain (\k. pos_part(X k x - a)) (&0) (b - a) n +
       pos_part(X 0 x - a))") SUBST1_TAC THENL [ASM_REWRITE_TAC [REAL_ADD_ASSOC] THEN EXPAND_TAC "E0" THEN MATCH_MP_TAC (← GSYM EXPECTATION_ADD) THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ASM_REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [REPEAT (MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [] THEN CONJ_TAC) THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num"), (← q r"x:A")] UPCROSSING_POINTWISE_SUM_BOUND) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], ALL_TAC] THEN ASM_REAL_ARITH_TAC)

  let NONNEG_SUBMARTINGALE_MAXIMAL ← prove
    r"!p:A prob_space FF (X:num->A->real) c n.
     submartingale p FF X /\ &0 < c /\
     (!m x. x IN prob_carrier p ==> &0 <= X m x)
     ==> c * prob p {x | x IN prob_carrier p /\ running_max X n x >= c}
         <= expectation p (X n)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
    (\x. (X:num->A->real) n x * indicator_fn
      {y | y IN prob_carrier p /\ running_max X n y >= c} x)") THEN CONJ_TAC THENL [SPEC_TAC ((← q r"n:num"), (← q r"n:num")) THEN INDUCT_TAC THENL [REWRITE_TAC [running_max] THEN ABBREV_TAC (← q r"A0 = {y:A | y IN prob_carrier p /\
      (X:num->A->real) 0 y >= c}") THEN SUBGOAL_THEN (← q r"(A0:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [EXPAND_TAC "A0" THEN MATCH_MP_TAC RV_PREIMAGE_GE THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
      (\x:A. c * indicator_fn (A0:A->bool) x)") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (A0:A->bool)")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_SIMP_TAC [EXPECTATION_INDICATOR, REAL_LE_REFL]], MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (A0:A->bool)")] INTEGRABLE_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"(y:A) IN (A0:A->bool)") THEN EXPAND_TAC "A0" THEN REWRITE_TAC [IN_ELIM_THM, real_ge] THEN REAL_ARITH_TAC, REAL_ARITH_TAC]]], ABBREV_TAC (← q r"A_n = {x:A | x IN prob_carrier p /\
        running_max (X:num->A->real) n x >= c}") THEN ABBREV_TAC (← q r"B = {x:A | x IN prob_carrier p /\
        (X:num->A->real) (SUC n) x >= c} DIFF A_n") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
        running_max (X:num->A->real) (SUC n) x >= c} = A_n UNION B") SUBST1_TAC THENL [EXPAND_TAC "B" THEN EXPAND_TAC "A_n" THEN GEN_REWRITE_TAC id [EXTENSION] THEN X_GEN_TAC (← q r"z:A") THEN REWRITE_TAC [IN_UNION, IN_DIFF, IN_ELIM_THM, running_max, REAL_MAX_GE] THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN ASM_CASES_TAC (← q r"running_max (X:num->A->real) n z >= c") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT (A_n:A->bool) B") ASSUME_TAC THENL [EXPAND_TAC "B" THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A_n:A->bool) IN (FF:num->(A->bool)->bool) n") ASSUME_TAC THENL [EXPAND_TAC "A_n" THEN MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A_n:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(B:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [EXPAND_TAC "B" THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RV_PREIMAGE_GE THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) (A_n UNION B) = prob p A_n + prob p B") SUBST1_TAC THENL [MATCH_MP_TAC PROB_ADDITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x. (X:num->A->real) (SUC n) x *
          indicator_fn (A_n UNION B) x) =
       expectation p (\x. X (SUC n) x * indicator_fn A_n x) +
       expectation p (\x. X (SUC n) x * indicator_fn B x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. (X:num->A->real) (SUC n) x *
           indicator_fn (A_n UNION B) x) =
        expectation p
         (\x. X (SUC n) x * indicator_fn A_n x +
              X (SUC n) x * indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [(← GSYM REAL_ADD_LDISTRIB)] THEN AP_TERM_TAC THEN MATCH_MP_TAC INDICATOR_FN_DISJOINT_UNION THEN ASM_REWRITE_TAC [], MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX]], ALL_TAC] THEN REWRITE_TAC [REAL_ADD_LDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x. (X:num->A->real) n x * indicator_fn (A_n:A->bool) x)") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MP_TAC (← REWRITE_RULE [submartingale] (← ASSUME (← q r"submartingale (p:A prob_space) FF (X:num->A->real)"))) THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"A_n:A->bool")])) THEN ASM_REWRITE_TAC []], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x:A. c * indicator_fn (B:A->bool) x)") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (B:A->bool)")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_SIMP_TAC [EXPECTATION_INDICATOR, REAL_LE_REFL]], MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (B:A->bool)")] INTEGRABLE_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"(y:A) IN (B:A->bool)") THEN EXPAND_TAC "B" THEN REWRITE_TAC [IN_DIFF, IN_ELIM_THM, real_ge] THEN REAL_ARITH_TAC, REAL_ARITH_TAC]]]]], SUBGOAL_THEN (← q r"{y:A | y IN prob_carrier p /\
       running_max (X:num->A->real) n y >= c} IN prob_events p") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"c:real"), (← q r"n:num")] RUNNING_MAX_EXCEEDS_IN_FILTRATION) THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ASM_REWRITE_TAC [ETA_AX], X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO] THENL [REWRITE_TAC [REAL_LE_REFL], ASM_MESON_TAC []]]])

  let DOOB_MAXIMAL_POS_PART ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c n C.
     submartingale p FF X /\ &0 < c /\
     (!n. expectation p (\x. abs(X n x)) <= C)
     ==> c * prob p {x | x IN prob_carrier p /\
                         running_max (\m x. pos_part(X m x)) n x >= c}
         <= C"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"submartingale (p:A prob_space) FF
    (\m (x:A). pos_part((X:num->A->real) m x))") ASSUME_TAC THENL [MATCH_MP_TAC SUBMARTINGALE_POS_PART THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. integrable (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. integrable (p:A prob_space)
    ((\m (x:A). pos_part((X:num->A->real) m x)) m)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
    (\x:A. pos_part((X:num->A->real) n x))") THEN CONJ_TAC THENL [MATCH_MP_TAC NONNEG_SUBMARTINGALE_MAXIMAL THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN REWRITE_TAC [POS_PART_POS], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x:A. abs((X:num->A->real) n x))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN BETA_TAC THEN REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_ABS THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC], ASM_REWRITE_TAC []]])

  let ADAPTED_IMP_RV ← prove
    r"!p:A prob_space FF (X:num->A->real).
     filtration p FF /\ adapted p FF X
     ==> !n. random_variable p (X n)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [filtration, adapted, measurable_wrt] THEN STRIP_TAC THEN GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [sub_sigma_algebra, random_variable] THEN STRIP_TAC THEN DISCH_TAC THEN GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"a:real"))) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET prob_events (p:A prob_space)") MP_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [])

  -- @@RETURN BEGIN
  return { NOT_BET_GAIN_NONNEG_EXPECTATION, DOOB_UPCROSSING_INEQUALITY,
           NONNEG_SUBMARTINGALE_MAXIMAL, DOOB_MAXIMAL_POS_PART, ADAPTED_IMP_RV }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 9561 to 10213              -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence15 where
  -- @@FIELDS
  SUBMARTINGALE_NEG_PART_MAXIMAL : thm
  RUNNING_MAX_POS_PART_EVENT : thm
  RUNNING_MAX_NEG_PART_EVENT : thm
  UPCROSSING_EXPECTATION_BOUND_L1 : thm
  RV_NUM_UPCROSSINGS : thm
  NUM_UPCROSSINGS_GE_EVENT : thm
  UPCROSSING_COUNT_LE : thm
  INTEGRABLE_NUM_UPCROSSINGS : thm
  MARKOV_GE : thm
  NUM_DOWNCROSSINGS_GE_EVENT : thm
  RV_NUM_DOWNCROSSINGS : thm
  INTEGRABLE_NUM_DOWNCROSSINGS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence15 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence08 : MartingaleConvergence08) (BMartingaleConvergence13 : MartingaleConvergence13) (BMartingaleConvergence14 : MartingaleConvergence14) :
    ExceptT String IO MartingaleConvergence15 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        MESON_TAC, REAL_ARITH_TAC, SET_TAC, .. } := D
  let { COUNTABLE_EMPTY, DE_MORGAN_THM, DISJOINT, EMPTY_SUBSET, ETA_AX,
        EXPECTATION_ABS_LE, EXPECTATION_ADD, EXPECTATION_CMUL, EXPECTATION_CONST,
        EXPECTATION_EXT, EXPECTATION_INDICATOR, EXPECTATION_MONO, EXTENSION,
        FUN_EQ_THM, INDICATOR_FN_DISJOINT_UNION, INTEGRABLE_ABS, INTEGRABLE_ADD,
        INTEGRABLE_BOUNDED, INTEGRABLE_CMUL, INTEGRABLE_CONST, INTEGRABLE_INDICATOR,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_POS_PART, INTEGRABLE_SUB, IN_DIFF,
        IN_ELIM_THM, IN_INTER, IN_UNION, LE_REFL, .. } := D.core1
  let { MEASURABLE_WRT_GE, NOT_IN_EMPTY, PROB_ADDITIVE, PROB_CARRIER_IN_EVENTS,
        PROB_COMPL_IN_EVENTS, PROB_DIFF_IN_EVENTS, PROB_EMPTY_IN_EVENTS,
        PROB_INTER_IN_EVENTS, RANDOM_VARIABLE_ADD, RANDOM_VARIABLE_CONST, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ADD_LDISTRIB, .. } := D.core2
  let { REAL_LE_RADD, REAL_LE_TRANS, REAL_MAX_GE, REAL_MUL_RID, REAL_MUL_RZERO,
        REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_LE,
        RUNNING_MAX_EXCEEDS_IN_FILTRATION, RV_LEVEL_GE_IN_EVENTS, SIGMA_ALGEBRA_COMPL, .. } := D.core3
  let { SUBSET, SUB_SIGMA_ALGEBRA_IN_EVENTS, UNIONS_0, adapted, filtration,
        indicator_fn, measurable_wrt, random_variable, real_ge, running_max,
        sigma_algebra, sub_sigma_algebra, submartingale, .. } := D.core4
  let { UPCROSSING_PHASE_SET_IN_FILTRATION, num_upcrossings, pos_part,
        upcrossing_count, .. } := BMartingaleConvergence01
  let { ADAPTED_NEG_BACKWARD, DOWNCROSSING_COUNT_EQ_NEG, FILTRATION_CONST_EVENTS,
        num_downcrossings, .. } := BMartingaleConvergence08
  let { RV_LE_EVENT, SUBMARTINGALE_POS_PART, .. } := BMartingaleConvergence13
  let { ADAPTED_IMP_RV, DOOB_UPCROSSING_INEQUALITY, .. } := BMartingaleConvergence14
  -- @@SCOPE END

  let SUBMARTINGALE_NEG_PART_MAXIMAL ← prove
    r"!p:A prob_space FF X c (n:num) C.
     submartingale p FF X /\ &0 < c /\
     (!n. expectation p (\x. abs(X n x)) <= C)
     ==> c * prob p {x | x IN prob_carrier p /\
                         running_max (\m x. max (--(X m x)) (&0)) n x >= c}
         <= &2 * C"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF X") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF (\m x. max (--(X:num->A->real) m x) (&0))") ASSUME_TAC THENL [REWRITE_TAC [adapted, measurable_wrt] THEN REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"&0 <= v") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              max (--(X:num->A->real) n x) (&0) <= v} =
       {x | x IN prob_carrier p /\ X n x >= --v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"&0 <= v") THEN REAL_ARITH_TAC, MATCH_MP_TAC MEASURABLE_WRT_GE THEN CONJ_TAC THENL [ASM_MESON_TAC [submartingale, filtration], ALL_TAC] THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [submartingale, adapted]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              max (--(X:num->A->real) n x) (&0) <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (fun _ => ALL_TAC) MP_TAC) THEN UNDISCH_TAC (← q r"~(&0 <= v)") THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"sigma_algebra ((FF:num->(A->bool)->bool) n)") MP_TAC THENL [ASM_MESON_TAC [submartingale, filtration, sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [sigma_algebra] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{}:(A->bool)->bool"))) THEN REWRITE_TAC [EMPTY_SUBSET, COUNTABLE_EMPTY, UNIONS_0]]], ALL_TAC] THEN ABBREV_TAC (← q r"A = \n. {x:A | x IN prob_carrier p /\
                    running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x >= c}") THEN ABBREV_TAC (← q r"B = \n. prob_carrier (p:A prob_space) DIFF (A:num->(A->bool)) n") THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
            running_max (\m x. max (--((X:num->A->real) m x)) (&0)) n x >= c} =
     (A:num->(A->bool)) n") SUBST1_TAC THENL [EXPAND_TAC "A" THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. (A:num->(A->bool)) m IN (FF:num->(A->bool)->bool) m") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "A" THEN MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. (A:num->(A->bool)) m IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) m") THEN ASM_MESON_TAC [filtration, submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. (B:num->(A->bool)) m IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "B" THEN MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN ASM_REWRITE_TAC [PROB_CARRIER_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. (B:num->(A->bool)) m IN (FF:num->(A->bool)->bool) m") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "B" THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) DIFF (A:num->(A->bool)) m =
                  UNIONS ((FF:num->(A->bool)->bool) m) DIFF A m") SUBST1_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC [filtration, sub_sigma_algebra], MATCH_MP_TAC SIGMA_ALGEBRA_COMPL THEN ASM_MESON_TAC [filtration, sub_sigma_algebra]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. integrable (p:A prob_space)
    (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. expectation (p:A prob_space)
           (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) <= C") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) <=
      expectation p (\x. abs(X m x))") MP_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_MUL_RID, REAL_MUL_RZERO] THENL [REAL_ARITH_TAC, REWRITE_TAC [REAL_ABS_POS]], MP_TAC (← SPEC (← q r"m:num") (← ASSUME (← q r"!n. expectation (p:A prob_space)
      (\x. abs ((X:num->A->real) n x)) <= C"))) THEN REWRITE_TAC [ETA_AX] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m. expectation (p:A prob_space)
           (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x)
         >= --C + c * prob p ((A:num->(A->bool)) m)") ASSUME_TAC THENL [INDUCT_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space) ((X:num->A->real) 0) =
       expectation p (\x. X 0 x * indicator_fn ((B:num->(A->bool)) 0) x) +
       expectation p (\x. X 0 x * indicator_fn ((A:num->(A->bool)) 0) x)") ASSUME_TAC THENL [CONV_TAC SYM_CONV THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. (X:num->A->real) 0 x * indicator_fn ((B:num->(A->bool)) 0) x +
              X 0 x * indicator_fn ((A:num->(A->bool)) 0) x) =
        expectation p (\x. X 0 x * indicator_fn (B 0) x) +
        expectation p (\x. X 0 x * indicator_fn (A 0) x)") (fun th => tactic_of do pure (REWRITE_TAC [(← GSYM th)])) THENL [MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX]], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN EXPAND_TAC "B" THEN REWRITE_TAC [indicator_fn, IN_DIFF] THEN ASM_CASES_TAC (← q r"(y:A) IN ((A:num->(A->bool)) 0)") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. (X:num->A->real) 0 x * indicator_fn ((A:num->(A->bool)) 0) x)
       <= --c * prob p (A 0)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"--c * prob (p:A prob_space) ((A:num->(A->bool)) 0) =
        expectation p (\x. --c * indicator_fn (A 0) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"--c:real"), (← q r"indicator_fn ((A:num->(A->bool)) 0)")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_SIMP_TAC [EXPECTATION_INDICATOR] THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"--c:real"), (← q r"indicator_fn ((A:num->(A->bool)) 0)")] INTEGRABLE_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"(y:A) IN ((A:num->(A->bool)) 0)") THEN EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM, running_max, real_ge] THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) ((X:num->A->real) 0) >= --C") ASSUME_TAC THENL [REWRITE_TAC [real_ge] THEN SUBGOAL_THEN (← q r"abs(expectation (p:A prob_space) ((X:num->A->real) 0)) <= C") MP_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
        (\x:A. abs((X:num->A->real) 0 x))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_ABS_LE THEN ASM_REWRITE_TAC [ETA_AX], MP_TAC (← SPEC (← q r"0") (← ASSUME (← q r"!n. expectation (p:A prob_space)
         (\x. abs ((X:num->A->real) n x)) <= C"))) THEN REWRITE_TAC [ETA_AX]], REAL_ARITH_TAC], ALL_TAC] THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, ABBREV_TAC (← q r"D = (B:num->(A->bool)) m INTER
           {x:A | x IN prob_carrier p /\ (X:num->A->real) (SUC m) x <= --c}") THEN SUBGOAL_THEN (← q r"(B:num->(A->bool)) (SUC m) = B m DIFF D") ASSUME_TAC THENL [EXPAND_TAC "D" THEN EXPAND_TAC "B" THEN EXPAND_TAC "A" THEN REWRITE_TAC [EXTENSION, IN_DIFF, IN_INTER, IN_ELIM_THM, running_max, REAL_MAX_GE] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"D:A->bool IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "D" THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RV_LE_EVENT THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [ADAPTED_IMP_RV], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT ((A:num->(A->bool)) m) D") ASSUME_TAC THENL [EXPAND_TAC "D" THEN EXPAND_TAC "B" THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:num->(A->bool)) (SUC m) = A m UNION D") ASSUME_TAC THENL [EXPAND_TAC "D" THEN EXPAND_TAC "B" THEN EXPAND_TAC "A" THEN REWRITE_TAC [EXTENSION, IN_UNION, IN_INTER, IN_DIFF, IN_ELIM_THM, running_max, REAL_MAX_GE] THEN X_GEN_TAC (← q r"z:A") THEN ASM_CASES_TAC (← q r"(z:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"&0 < c") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space) ((A:num->(A->bool)) (SUC m)) =
       prob p (A m) + prob p D") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC PROB_ADDITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. (X:num->A->real) m x * indicator_fn ((B:num->(A->bool)) m) x) <=
       expectation p
         (\x. X (SUC m) x * indicator_fn (B m) x)") ASSUME_TAC THENL [MP_TAC (← ASSUME (← q r"submartingale (p:A prob_space) FF (X:num->A->real)")) THEN REWRITE_TAC [submartingale] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m:num"), (← q r"(B:num->(A->bool)) m")])) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(B:num->(A->bool)) m = B (SUC m) UNION D") ASSUME_TAC THENL [ASM_REWRITE_TAC [] THEN EXPAND_TAC "D" THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT ((B:num->(A->bool)) (SUC m)) D") ASSUME_TAC THENL [REWRITE_TAC [DISJOINT] THEN UNDISCH_TAC (← q r"(B:num->(A->bool)) (SUC m) = B m DIFF D") THEN SET_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. (X:num->A->real) (SUC m) x *
              indicator_fn ((B:num->(A->bool)) m) x) =
       expectation p
         (\x. X (SUC m) x * indicator_fn (B (SUC m)) x) +
       expectation p
         (\x. X (SUC m) x * indicator_fn D x)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space)
          (\x. (X:num->A->real) (SUC m) x *
               indicator_fn ((B:num->(A->bool)) m) x) =
        expectation p
          (\x. X (SUC m) x * indicator_fn (B (SUC m)) x +
               X (SUC m) x * indicator_fn D x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [(← GSYM REAL_ADD_LDISTRIB)] THEN AP_TERM_TAC THEN UNDISCH_TAC (← q r"(B:num->(A->bool)) m = B (SUC m) UNION D") THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC INDICATOR_FN_DISJOINT_UNION THEN FIRST_ASSUM ACCEPT_TAC, MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. (X:num->A->real) (SUC m) x * indicator_fn D x) <=
       --c * prob p D") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"--c * prob (p:A prob_space) D =
        expectation p (\x. --c * indicator_fn D x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"--c:real"), (← q r"indicator_fn (D:A->bool)")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_SIMP_TAC [EXPECTATION_INDICATOR] THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"--c:real"), (← q r"indicator_fn (D:A->bool)")] INTEGRABLE_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX]], ALL_TAC] THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN UNDISCH_TAC (← q r"(y:A) IN D") THEN EXPAND_TAC "D" THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN ABBREV_TAC (← q r"EB = expectation (p:A prob_space)
      (\x. (X:num->A->real) (SUC m) x *
           indicator_fn ((B:num->(A->bool)) (SUC m)) x)") THEN ABBREV_TAC (← q r"ED = expectation (p:A prob_space)
      (\x. (X:num->A->real) (SUC m) x * indicator_fn (D:A->bool) x)") THEN ABBREV_TAC (← q r"EBm = expectation (p:A prob_space)
      (\x. (X:num->A->real) (SUC m) x *
           indicator_fn ((B:num->(A->bool)) m) x)") THEN ABBREV_TAC (← q r"Em = expectation (p:A prob_space)
      (\x. (X:num->A->real) m x *
           indicator_fn ((B:num->(A->bool)) m) x)") THEN ABBREV_TAC (← q r"PA = prob (p:A prob_space) ((A:num->(A->bool)) m)") THEN ABBREV_TAC (← q r"PD = prob (p:A prob_space) (D:A->bool)") THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN MP_TAC (← SPEC (← q r"n:num") (← ASSUME (← q r"!m. expectation (p:A prob_space)
               (\x. (X:num->A->real) m x *
                    indicator_fn ((B:num->(A->bool)) m) x) >=
             --C + c * prob p ((A:num->(A->bool)) m)"))) THEN MP_TAC (← SPEC (← q r"n:num") (← ASSUME (← q r"!m. expectation (p:A prob_space)
               (\x. (X:num->A->real) m x *
                    indicator_fn ((B:num->(A->bool)) m) x) <= C"))) THEN REAL_ARITH_TAC)

  let RUNNING_MAX_POS_PART_EVENT ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c n.
     submartingale p FF X
     ==> {x | x IN prob_carrier p /\
              running_max (\m x. pos_part(X m x)) n x >= c}
         IN prob_events p"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"submartingale (p:A prob_space) FF
    (\n x. pos_part((X:num->A->real) n x))") ASSUME_TAC THENL [MATCH_MP_TAC SUBMARTINGALE_POS_PART THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration, submartingale], ALL_TAC] THEN MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION THEN ASM_MESON_TAC [submartingale])

  let RUNNING_MAX_NEG_PART_EVENT ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c n.
     submartingale p FF X
     ==> {x | x IN prob_carrier p /\
              running_max (\m x. max (--X m x) (&0)) n x >= c}
         IN prob_events p"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration, submartingale], ALL_TAC] THEN MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION THEN CONJ_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN REWRITE_TAC [adapted, measurable_wrt] THEN REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"&0 <= v") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              max (--(X:num->A->real) n x) (&0) <= v} =
       {x | x IN prob_carrier p /\ X n x >= --v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"&0 <= v") THEN REAL_ARITH_TAC, MATCH_MP_TAC MEASURABLE_WRT_GE THEN CONJ_TAC THENL [ASM_MESON_TAC [submartingale, filtration], ALL_TAC] THEN REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [submartingale, adapted]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              max (--(X:num->A->real) n x) (&0) <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (fun _ => ALL_TAC) MP_TAC) THEN UNDISCH_TAC (← q r"~(&0 <= v)") THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"sigma_algebra ((FF:num->(A->bool)->bool) n)") MP_TAC THENL [ASM_MESON_TAC [submartingale, filtration, sub_sigma_algebra], ALL_TAC] THEN REWRITE_TAC [sigma_algebra] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{}:(A->bool)->bool"))) THEN REWRITE_TAC [EMPTY_SUBSET, COUNTABLE_EMPTY, UNIONS_0]]])

  let UPCROSSING_EXPECTATION_BOUND_L1 ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n C.
     submartingale p FF X /\ a < b /\
     (!n. expectation p (\x. abs(X n x)) <= C)
     ==> (b - a) * expectation p (\x. &(num_upcrossings X a b n x))
         <= C + abs(a)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!m. integrable (p:A prob_space) ((X:num->A->real) m)") ASSUME_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [submartingale], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
    (\x:A. pos_part((X:num->A->real) n x - a))") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num")] DOOB_UPCROSSING_INEQUALITY) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
     (\x:A. abs((X:num->A->real) n x) + abs(a))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [pos_part] THEN MATCH_MP_TAC INTEGRABLE_POS_PART THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX, INTEGRABLE_CONST]], MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX, INTEGRABLE_CONST]], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"expectation (p:A prob_space)
      (\x:A. abs((X:num->A->real) n x) + abs(a))
      = expectation p (\x. abs(X n x)) + abs(a)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. abs((X:num->A->real) n x)"), (← q r"\x:A. abs(a:real)")] EXPECTATION_ADD) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], REWRITE_TAC [EXPECTATION_CONST]], REWRITE_TAC [REAL_LE_RADD] THEN ASM_REWRITE_TAC []]]])

  let RV_NUM_UPCROSSINGS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"0 = 0")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b.
       filtration p FF /\ adapted p FF X
       ==> !n. random_variable p (\x. &(num_upcrossings X a b n x))"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [num_upcrossings, upcrossing_count] THEN REWRITE_TAC [REAL_OF_NUM_EQ, r1] THEN REWRITE_TAC [RANDOM_VARIABLE_CONST], REWRITE_TAC [num_upcrossings, upcrossing_count] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD), (← GSYM num_upcrossings)] THEN MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ABBREV_TAC (← q r"S = {x:A | x IN prob_carrier p /\
        upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
        X (SUC n) x >= b}") THEN SUBGOAL_THEN (← q r"(S:A->bool) IN prob_events p") ASSUME_TAC THENL [EXPAND_TAC "S" THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
         upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
         X (SUC n) x >= b} =
         {x | x IN prob_carrier p /\ upcrossing_phase (\k. X k x) a b n = 1}
         INTER {x | x IN prob_carrier p /\ X (SUC n) x >= b}") SUBST1_TAC THENL [SET_TAC [], MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] UPCROSSING_PHASE_SET_IN_FILTRATION) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (fun _ => ALL_TAC)) THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o (SPEC (← q r"n:num"))) (fun _ => ALL_TAC)) THEN REWRITE_TAC [sub_sigma_algebra] THEN STRIP_TAC THEN FIRST_X_ASSUM (MATCH_MP_TAC o (REWRITE_RULE [SUBSET])) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC RV_LEVEL_GE_IN_EVENTS THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real")] ADAPTED_IMP_RV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN REWRITE_TAC [ETA_AX]]], REWRITE_TAC [random_variable] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"&1 <= a'") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
           &(if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
                X (SUC n) x >= b
             then 1 else 0) <= a'} = prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], REWRITE_TAC [PROB_CARRIER_IN_EVENTS]], ASM_CASES_TAC (← q r"a' < &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
            &(if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
                 X (SUC n) x >= b
              then 1 else 0) <= a'} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN GEN_TAC THEN REWRITE_TAC [DE_MORGAN_THM] THEN DISJ2_TAC THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [PROB_EMPTY_IN_EVENTS]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
             &(if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
                  X (SUC n) x >= b
               then 1 else 0) <= a'} = prob_carrier p DIFF S") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_DIFF] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN EXPAND_TAC "S" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN UNDISCH_TAC (← q r"&(if upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
             X (SUC n) x >= b then 1 else 0) <= a'") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"~(&1 <= a')") THEN REAL_ARITH_TAC, STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"~(upcrossing_phase (\k. (X:num->A->real) k x) a b n = 1 /\
             X (SUC n) x >= b)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"~((x:A) IN S)") THEN EXPAND_TAC "S" THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"~(a' < &0)") THEN REAL_ARITH_TAC]], MATCH_MP_TAC PROB_COMPL_IN_EVENTS THEN ASM_REWRITE_TAC []]]]]]])

  let NUM_UPCROSSINGS_GE_EVENT ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n k.
     filtration p FF /\ adapted p FF X
     ==> {x | x IN prob_carrier p /\
              &(num_upcrossings X a b n x) >= &k}
         IN prob_events p"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC RV_LEVEL_GE_IN_EVENTS THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] RV_NUM_UPCROSSINGS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [])

  let UPCROSSING_COUNT_LE ← prove
    r"!f a b n. upcrossing_count f a b n <= n"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [upcrossing_count, LE_REFL], REWRITE_TAC [upcrossing_count] THEN COND_CASES_TAC THEN ASM_ARITH_TAC])

  let INTEGRABLE_NUM_UPCROSSINGS ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b.
     filtration p FF /\ adapted p FF X
     ==> !n. integrable p (\x. &(num_upcrossings X a b n x))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&n") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] RV_NUM_UPCROSSINGS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [num_upcrossings, REAL_ABS_NUM] THEN REWRITE_TAC [REAL_OF_NUM_LE, UPCROSSING_COUNT_LE]])

  let MARKOV_GE ← prove
    r"!p:A prob_space f (c:real).
     integrable p f /\
     (!x. x IN prob_carrier p ==> &0 <= f x) /\
     &0 < c /\
     {x | x IN prob_carrier p /\ f x >= c} IN prob_events p
     ==> c * prob p {x | x IN prob_carrier p /\ f x >= c}
         <= expectation p f"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"A = {x:A | x IN prob_carrier p /\ (f:A->real) x >= c}") THEN SUBGOAL_THEN (← q r"c * prob (p:A prob_space) A =
    expectation p (\x:A. c * indicator_fn (A:A->bool) x)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"A:A->bool")] EXPECTATION_INDICATOR) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o GSYM) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (A:A->bool)")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC []] THEN MESON_TAC [], MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [SUBGOAL_THEN (← q r"integrable (p:A prob_space) (indicator_fn (A:A->bool))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"c:real"), (← q r"indicator_fn (A:A->bool)")] INTEGRABLE_CMUL) THEN ASM_REWRITE_TAC []], ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [POP_ASSUM MP_TAC THEN EXPAND_TAC "A" THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN REWRITE_TAC [REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_MUL_RZERO] THEN ASM_MESON_TAC []]]])

  let NUM_DOWNCROSSINGS_GE_EVENT ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) a b n k.
    backward_martingale p FF X
    ==> {x | x IN prob_carrier p /\ &(num_downcrossings X a b n x) >= &k}
        IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
    &(num_downcrossings (X:num->A->real) a b n x) >= &k} =
    {x | x IN prob_carrier p /\
    &(num_upcrossings (\m:num. \x:A. --((X:num->A->real) m x)) (--b) (--a) n x) >= &k}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, num_downcrossings, num_upcrossings, DOWNCROSSING_COUNT_EQ_NEG] THEN GEN_TAC THEN REWRITE_TAC [real_ge, REAL_OF_NUM_LE], MATCH_MP_TAC NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"\n:num. prob_events (p:A prob_space)") THEN CONJ_TAC THENL [REWRITE_TAC [FILTRATION_CONST_EVENTS], MATCH_MP_TAC ADAPTED_NEG_BACKWARD THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC []]])

  let RV_NUM_DOWNCROSSINGS ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) a b.
    backward_martingale p FF X
    ==> !n. random_variable p (\x. &(num_downcrossings X a b n x))"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. &(num_downcrossings (X:num->A->real) a b n x)) =
    (\x. &(num_upcrossings (\m. \x. --(X m x)) (--b) (--a) n x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, num_downcrossings, num_upcrossings, DOWNCROSSING_COUNT_EQ_NEG], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. prob_events (p:A prob_space)"), (← q r"\m:num. \x:A. --((X:num->A->real) m x)"), (← q r"--b:real"), (← q r"--a:real")] RV_NUM_UPCROSSINGS) THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [FILTRATION_CONST_EVENTS], MATCH_MP_TAC ADAPTED_NEG_BACKWARD THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC []], DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC []]])

  let INTEGRABLE_NUM_DOWNCROSSINGS ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) a b.
    backward_martingale p FF X
    ==> !n. integrable p (\x. &(num_downcrossings X a b n x))"
    (REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&n") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] RV_NUM_DOWNCROSSINGS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [num_downcrossings, DOWNCROSSING_COUNT_EQ_NEG, REAL_ABS_NUM] THEN REWRITE_TAC [REAL_OF_NUM_LE, UPCROSSING_COUNT_LE]])

  -- @@RETURN BEGIN
  return { SUBMARTINGALE_NEG_PART_MAXIMAL, RUNNING_MAX_POS_PART_EVENT,
           RUNNING_MAX_NEG_PART_EVENT, UPCROSSING_EXPECTATION_BOUND_L1,
           RV_NUM_UPCROSSINGS, NUM_UPCROSSINGS_GE_EVENT, UPCROSSING_COUNT_LE,
           INTEGRABLE_NUM_UPCROSSINGS, MARKOV_GE, NUM_DOWNCROSSINGS_GE_EVENT,
           RV_NUM_DOWNCROSSINGS, INTEGRABLE_NUM_DOWNCROSSINGS }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 10229 to 10822             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence16 where
  -- @@FIELDS
  BACKWARD_DOWNCROSSING_EXPECTATION_BOUND_L1 : thm
  BACKWARD_DOWNCROSSING_PROB_BOUND_L1 : thm
  FINITE_DOWNCROSSINGS_AS_L1_BACKWARD : thm
  RUNNING_MAX_BOUNDED : thm
  RUNNING_MAX_REV : thm
  BACKWARD_MARTINGALE_RV : thm
  BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT : thm
  BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT : thm
  BACKWARD_MAXIMAL_POS_PART : thm
  BACKWARD_NEG_PART_MAXIMAL : thm
  BACKWARD_MARTINGALE_ALMOST_SURELY_BOUNDED : thm
  BACKWARD_MARTINGALE_CONVERGENCE_L1_BOUNDED : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence16 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence02 : MartingaleConvergence02) (BMartingaleConvergence03 : MartingaleConvergence03) (BMartingaleConvergence06 : MartingaleConvergence06) (BMartingaleConvergence07 : MartingaleConvergence07) (BMartingaleConvergence08 : MartingaleConvergence08) (BMartingaleConvergence14 : MartingaleConvergence14) (BMartingaleConvergence15 : MartingaleConvergence15) :
    ExceptT String IO MartingaleConvergence16 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, MESON_TAC, REAL_ARITH_TAC, SET_TAC, .. } := D
  let { ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER, ALMOST_SURELY_SUBSET,
        DE_MORGAN_THM, ETA_AX, EXISTS_IN_IMAGE, EXPECTATION_ADD, EXPECTATION_CONST,
        EXPECTATION_MONO, EXTENSION, FORALL_IN_IMAGE, IN, INTEGRABLE_ADD,
        INTEGRABLE_CONST, IN_ELIM_THM, IN_IMAGE, IN_INTER, IN_INTERS, IN_UNIONS,
        IN_UNIV, LE_REFL, LE_TRANS, .. } := D.core1
  let { LT_0, NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IN_EMPTY, NOT_LE, NUMPAIR_DEST,
        PROB_EMPTY_IN_EVENTS, PROB_INDEXED_INTER_IN_EVENTS,
        PROB_INDEXED_UNION_IN_EVENTS, PROB_MONO, PROB_POSITIVE, REAL_ADD_RDISTRIB, .. } := D.core2
  let { REAL_INV_MUL, REAL_LE_ANTISYM, REAL_LE_LMUL, REAL_LE_RDIV_EQ, REAL_LE_REFL,
        REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_IMP_LE, REAL_LT_MUL, REAL_MUL_AC,
        REAL_MUL_ASSOC, REAL_MUL_RID, REAL_MUL_SYM, REAL_NOT_LE, REAL_OF_NUM_ADD,
        REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_POS, RUNNING_MAX_EXCEEDS_IN_FILTRATION,
        RV_LEVEL_GE_IN_EVENTS, .. } := D.core3
  let { SIMPLE_IMAGE, SUBSET, adapted, almost_surely, backward_martingale,
        decreasing_filtration, measurable_wrt, null_event, random_variable, real_div,
        real_ge, real_max, running_max, sub_sigma_algebra, submartingale, .. } := D.core4
  let { num_upcrossings, pos_part, .. } := BMartingaleConvergence01
  let { PROB_UNIONS_INCREASING_BOUND, REAL_EQ_0_FROM_INV_BOUND, .. } := BMartingaleConvergence02
  let { ALMOST_SURELY_UNIV, RATIONAL_ENUMERATION, .. } := BMartingaleConvergence03
  let { INTERS_UNIONS_IN_EVENTS, RUNNING_MAX_GE, RUNNING_MAX_MONO_SUC, .. } := BMartingaleConvergence06
  let { DC_LE_REV_UC, .. } := BMartingaleConvergence07
  let { BOUNDED_FINITE_DOWNCROSSINGS_IMP_CONVERGENT, FILTRATION_CONST_EVENTS,
        NUM_DOWNCROSSINGS_MONO, REVERSED_IS_SUBMARTINGALE, num_downcrossings, .. } := BMartingaleConvergence08
  let { DOOB_MAXIMAL_POS_PART, .. } := BMartingaleConvergence14
  let { INTEGRABLE_NUM_DOWNCROSSINGS, INTEGRABLE_NUM_UPCROSSINGS, MARKOV_GE,
        NUM_DOWNCROSSINGS_GE_EVENT, SUBMARTINGALE_NEG_PART_MAXIMAL,
        UPCROSSING_EXPECTATION_BOUND_L1, .. } := BMartingaleConvergence15
  -- @@SCOPE END

  let BACKWARD_DOWNCROSSING_EXPECTATION_BOUND_L1 ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) a b N C.
    backward_martingale p FF X /\ a < b /\
    (!n. expectation p (\x. abs(X n x)) <= C)
    ==> (b - a) * expectation p (\x. &(num_downcrossings X a b N x))
        <= C + abs a + (b - a)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"N:num")] REVERSED_IS_SUBMARTINGALE) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. (FF:num->(A->bool)->bool)(N - k)"), (← q r"\k:num. (X:num->A->real)(N - k)"), (← q r"a:real"), (← q r"b:real"), (← q r"N:num"), (← q r"C:real")] UPCROSSING_EXPECTATION_BOUND_L1) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
    (\x. &(num_downcrossings (X:num->A->real) a b N x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] INTEGRABLE_NUM_DOWNCROSSINGS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space)
    (\x. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. (FF:num->(A->bool)->bool)(N - k)"), (← q r"\k:num. (X:num->A->real)(N - k)"), (← q r"a:real"), (← q r"b:real")] INTEGRABLE_NUM_UPCROSSINGS) THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [submartingale])) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N:num"))) THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
      &(num_downcrossings (X:num->A->real) a b N x) <=
      &(num_upcrossings (\k. X(N - k)) a b N x) + &1") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [num_downcrossings, num_upcrossings] THEN REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LE] THEN MATCH_MP_TAC DC_LE_REV_UC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(b - a) * (expectation (p:A prob_space)
    (\x. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x)) + &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
      (\x. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x) + &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x) + &1) =
        expectation p (\x. &(num_upcrossings (\k. X(N - k)) a b N x)) + &1") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. &(num_upcrossings (\k. (X:num->A->real)(N - k)) a b N x)"), (← q r"\x:A. &1")] EXPECTATION_ADD) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [EXPECTATION_CONST], REAL_ARITH_TAC]], REWRITE_TAC [REAL_ADD_RDISTRIB, REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC])

  let BACKWARD_DOWNCROSSING_PROB_BOUND_L1 ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)
    a b n C (k:num).
    backward_martingale p FF X /\ a < b /\
    (!n. expectation p (\x. abs(X n x)) <= C) /\ 0 < k
    ==> prob p {x | x IN prob_carrier p /\
          &(num_downcrossings X a b n x) >= &k}
        <= (C + abs a + (b - a)) / ((b - a) * &k)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&k * prob (p:A prob_space)
    {x | x IN prob_carrier p /\
         &(num_downcrossings (X:num->A->real) a b n x) >= &k} <=
    expectation p (\x. &(num_downcrossings X a b n x))") ASSUME_TAC THENL [MATCH_MP_TAC MARKOV_GE THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] INTEGRABLE_NUM_DOWNCROSSINGS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [], REWRITE_TAC [num_downcrossings] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_POS], ASM_REWRITE_TAC [REAL_OF_NUM_LT], MATCH_MP_TAC NUM_DOWNCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num"), (← q r"C:real")] BACKWARD_DOWNCROSSING_EXPECTATION_BOUND_L1) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < b - a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &k") ASSUME_TAC THENL [ASM_REWRITE_TAC [REAL_OF_NUM_LT], ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_LT_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(b - a) * expectation (p:A prob_space)
    (\x. &(num_downcrossings (X:num->A->real) a b n x))") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"prob (p:A prob_space)
      {x | x IN prob_carrier p /\
           &(num_downcrossings (X:num->A->real) a b n x) >= &k} *
      ((b - a) * &k) = (b - a) * (&k * prob p
      {x | x IN prob_carrier p /\
           &(num_downcrossings X a b n x) >= &k})") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_AC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC []], ASM_REWRITE_TAC []])

  let FINITE_DOWNCROSSINGS_AS_L1_BACKWARD ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"nn <= SUC nn")
    prove
      r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) a b C.
      backward_martingale p FF X /\ a < b /\
      (!n. expectation p (\x. abs(X n x)) <= C)
      ==> almost_surely p
            {x | ?B:num. !n. num_downcrossings X a b n x <= B}"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
         {x:A | x IN prob_carrier p /\
                &(num_downcrossings (X:num->A->real) a b n x) >= &(SUC k)}
       | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC NUM_DOWNCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"(C + abs(a:real) + (b - a)) / (b - a)") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC NUM_DOWNCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
         {x:A | x IN prob_carrier p /\
                &(num_downcrossings (X:num->A->real) a b n x) >= &(SUC j)}
         | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC PROB_INDEXED_INTER_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC NUM_DOWNCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC NUM_DOWNCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], SET_TAC []], SUBGOAL_THEN (← q r"(C + abs(a:real) + (b - a)) / (b - a) / &(SUC j) =
                       (C + abs a + (b - a)) / ((b - a) * &(SUC j))") SUBST1_TAC THENL [REWRITE_TAC [real_div, REAL_INV_MUL, REAL_MUL_ASSOC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
          {x:A | x IN prob_carrier p /\
                 &(num_downcrossings (X:num->A->real) a b n x) >= &(SUC j)}
          | n IN (:num)})") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_REFL], ALL_TAC] THEN MATCH_MP_TAC PROB_UNIONS_INCREASING_BOUND THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC NUM_DOWNCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"nn:num") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, real_ge, REAL_OF_NUM_LE] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [NUM_DOWNCROSSINGS_MONO, LE_TRANS, r1], X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"nn:num"), (← q r"C:real"), (← q r"SUC j")] BACKWARD_DOWNCROSSING_PROB_BOUND_L1) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [LT_0]]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS] THEN REWRITE_TAC [EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM, real_ge, REAL_OF_NUM_LE] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"k:num"))) THEN REWRITE_TAC [NOT_FORALL_THM, NOT_LE] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") ASSUME_TAC) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC])

  let RUNNING_MAX_BOUNDED ← prove
    r"!(f:num->A->real) N x C.
     (!m. m <= N ==> f m x <= C) ==> running_max f N x <= C"
    (GEN_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL [REWRITE_TAC [running_max] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC, REWRITE_TAC [running_max, real_max] THEN COND_CASES_TAC THENL [FIRST_ASSUM MATCH_MP_TAC THEN ARITH_TAC, FIRST_X_ASSUM MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]])

  let RUNNING_MAX_REV ← prove
    r"!N (g:num->A->real) x.
     running_max (\m. g(N - m)) N x = running_max g N x"
    (REPEAT GEN_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"\m:num. (g:num->A->real)(N - m)"), (← q r"N:num"), (← q r"x:A"), (← q r"running_max (g:num->A->real) N x")] RUNNING_MAX_BOUNDED) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN MATCH_MP_TAC RUNNING_MAX_GE THEN ASM_ARITH_TAC, MP_TAC (← ISPECL [(← q r"g:num->A->real"), (← q r"N:num"), (← q r"x:A"), (← q r"running_max (\m:num. (g:num->A->real)(N - m)) N x")] RUNNING_MAX_BOUNDED) THEN DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(g:num->A->real) m x = (\m. g(N - m)) (N - m) x") SUBST1_TAC THENL [BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC, MATCH_MP_TAC RUNNING_MAX_GE THEN ASM_ARITH_TAC]])

  let BACKWARD_MARTINGALE_RV ← prove
    r"!p:A prob_space FF (X:num->A->real).
    backward_martingale p FF X ==> !n. random_variable p (X n)"
    (REPEAT GEN_TAC THEN REWRITE_TAC [backward_martingale] THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC [random_variable] THEN GEN_TAC THEN UNDISCH_TAC (← q r"adapted (p:A prob_space) FF X") THEN REWRITE_TAC [adapted, measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n:num"), (← q r"a:real")])) THEN UNDISCH_TAC (← q r"decreasing_filtration (p:A prob_space) FF") THEN REWRITE_TAC [decreasing_filtration, sub_sigma_algebra, SUBSET] THEN MESON_TAC [])

  let BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c N.
    backward_martingale p FF X
    ==> {x | x IN prob_carrier p /\
             running_max (\m x. pos_part(X m x)) N x >= c}
        IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
    running_max (\m x. pos_part((X:num->A->real) m x)) N x >= c}
    IN (\n:num. prob_events (p:A prob_space)) N") MP_TAC THENL [MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION THEN CONJ_TAC THENL [REWRITE_TAC [FILTRATION_CONST_EVENTS], ALL_TAC] THEN REWRITE_TAC [adapted, measurable_wrt] THEN X_GEN_TAC (← q r"n:num") THEN X_GEN_TAC (← q r"v:real") THEN ASM_CASES_TAC (← q r"v < &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
     pos_part((X:num->A->real) n x) <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN GEN_TAC THEN REWRITE_TAC [DE_MORGAN_THM] THEN DISJ2_TAC THEN REWRITE_TAC [pos_part] THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [PROB_EMPTY_IN_EVENTS]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
      pos_part((X:num->A->real) n x) <= v} =
      {x | x IN prob_carrier p /\ X n x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [pos_part] THEN ASM_REAL_ARITH_TAC, MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real")] BACKWARD_MARTINGALE_RV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [random_variable] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN REWRITE_TAC []]], REWRITE_TAC []])

  let BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c N.
    backward_martingale p FF X
    ==> {x | x IN prob_carrier p /\
             running_max (\m x. max (--(X m x)) (&0)) N x >= c}
        IN prob_events p"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
    running_max (\m x. max (--((X:num->A->real) m x)) (&0)) N x >= c}
    IN (\n:num. prob_events (p:A prob_space)) N") MP_TAC THENL [MATCH_MP_TAC RUNNING_MAX_EXCEEDS_IN_FILTRATION THEN CONJ_TAC THENL [REWRITE_TAC [FILTRATION_CONST_EVENTS], ALL_TAC] THEN REWRITE_TAC [adapted, measurable_wrt] THEN X_GEN_TAC (← q r"n:num") THEN X_GEN_TAC (← q r"v:real") THEN ASM_CASES_TAC (← q r"&0 <= v") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
      max (--((X:num->A->real) n x)) (&0) <= v} =
      {x | x IN prob_carrier p /\ X n x >= --v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"&0 <= v") THEN REAL_ARITH_TAC, MATCH_MP_TAC RV_LEVEL_GE_IN_EVENTS THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real")] BACKWARD_MARTINGALE_RV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN SIMP_TAC [ETA_AX]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
      max (--((X:num->A->real) n x)) (&0) <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (fun _ => ALL_TAC) MP_TAC) THEN UNDISCH_TAC (← q r"~(&0 <= v)") THEN REAL_ARITH_TAC, REWRITE_TAC [PROB_EMPTY_IN_EVENTS]]], REWRITE_TAC []])

  let BACKWARD_MAXIMAL_POS_PART ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c N C.
    backward_martingale p FF X /\ &0 < c /\
    (!n. expectation p (\x. abs(X n x)) <= C)
    ==> c * prob p {x | x IN prob_carrier p /\
                        running_max (\m x. pos_part(X m x)) N x >= c}
        <= C"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"submartingale (p:A prob_space)
    (\k. (FF:num->(A->bool)->bool)(N - k))
    (\k. (X:num->A->real)(N - k))") ASSUME_TAC THENL [MATCH_MP_TAC REVERSED_IS_SUBMARTINGALE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. (FF:num->(A->bool)->bool)(N-k)"), (← q r"\k:num. (X:num->A->real)(N-k)"), (← q r"c:real"), (← q r"N:num"), (← q r"C:real")] DOOB_MAXIMAL_POS_PART) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN GEN_TAC THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_MESON_TAC [], ALL_TAC] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!y:A. running_max (\m (x:A). pos_part((X:num->A->real) m x)) N y =
           running_max (\m (x:A). pos_part(X(N - m) x)) N y") (fun th => REWRITE_TAC [th] THEN FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN MP_TAC (← ISPECL [(← q r"N:num"), (← q r"\m (x:A). pos_part((X:num->A->real) m x)"), (← q r"y:A")] RUNNING_MAX_REV) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN (ACCEPT_TAC o GSYM))

  let BACKWARD_NEG_PART_MAXIMAL ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) c N C.
    backward_martingale p FF X /\ &0 < c /\
    (!n. expectation p (\x. abs(X n x)) <= C)
    ==> c * prob p {x | x IN prob_carrier p /\
                        running_max (\m x. max (--(X m x)) (&0)) N x >= c}
        <= &2 * C"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"submartingale (p:A prob_space)
    (\k. (FF:num->(A->bool)->bool)(N - k))
    (\k. (X:num->A->real)(N - k))") ASSUME_TAC THENL [MATCH_MP_TAC REVERSED_IS_SUBMARTINGALE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k:num. (FF:num->(A->bool)->bool)(N-k)"), (← q r"\k:num. (X:num->A->real)(N-k)"), (← q r"c:real"), (← q r"N:num"), (← q r"C:real")] SUBMARTINGALE_NEG_PART_MAXIMAL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN GEN_TAC THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN ASM_MESON_TAC [], ALL_TAC] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!y:A. running_max (\m (x:A). max (--((X:num->A->real) m x)) (&0)) N y =
           running_max (\m (x:A). max (--(X(N - m) x)) (&0)) N y") (fun th => REWRITE_TAC [th] THEN FIRST_ASSUM ACCEPT_TAC) THEN GEN_TAC THEN MP_TAC (← ISPECL [(← q r"N:num"), (← q r"\m (x:A). max (--((X:num->A->real) m x)) (&0)"), (← q r"y:A")] RUNNING_MAX_REV) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN (ACCEPT_TAC o GSYM))

  let BACKWARD_MARTINGALE_ALMOST_SURELY_BOUNDED ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) C.
    backward_martingale p FF X /\
    (!n. expectation p (\x. abs(X n x)) <= C)
    ==> almost_surely p {x | ?M. !n. abs(X n x) <= M}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?M. !n. pos_part((X:num->A->real) n x) <= M} INTER
     {x:A | ?M. !n. max (--(X:num->A->real) n x) (&0) <= M}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THENL [REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
      {x:A | x IN prob_carrier p /\
             running_max (\m x. pos_part ((X:num->A->real) m x)) n x
             >= &(SUC k)}
    | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
           running_max (\m x. pos_part ((X:num->A->real) m x)) n x
           >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"C:real") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
            running_max (\m x. pos_part ((X:num->A->real) m x)) n x
            >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
         {x:A | x IN prob_carrier p /\
                running_max (\m x. pos_part ((X:num->A->real) m x)) n x
                >= &(SUC j)} | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
              running_max (\m x. pos_part ((X:num->A->real) m x)) n x
              >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_INTERS, SIMPLE_IMAGE, FORALL_IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN DISCH_THEN (MP_TAC o (SPEC (← q r"j:num"))) THEN REWRITE_TAC []], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | x IN prob_carrier p /\
            running_max (\m x. pos_part ((X:num->A->real) m x)) n x
            >= &(SUC j)}"), (← q r"C / &(SUC j)")] PROB_UNIONS_INCREASING_BOUND) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], GEN_TAC THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"running_max (\m x. pos_part ((X:num->A->real) m x))
                       n (x:A)") THEN REWRITE_TAC [RUNNING_MAX_MONO_SUC] THEN FIRST_X_ASSUM (ACCEPT_TAC o (REWRITE_RULE [real_ge])), X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"&(SUC j)"), (← q r"nn:num"), (← q r"C:real")] BACKWARD_MAXIMAL_POS_PART) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_OF_NUM_LT, LT_0] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM]))) THEN REWRITE_TAC [NOT_FORALL_THM, REAL_NOT_LE] THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"&(SUC k)"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"nn:num")) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"(\m x. pos_part ((X:num->A->real) m x)) nn x") THEN CONJ_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC RUNNING_MAX_GE THEN REWRITE_TAC [LE_REFL]], REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
      {x:A | x IN prob_carrier p /\
             running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
             >= &(SUC k)}
    | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
           running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
           >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"&2 * C") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
            running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
            >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
         {x:A | x IN prob_carrier p /\
                running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
                >= &(SUC j)} | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
              running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
              >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_INTERS, SIMPLE_IMAGE, FORALL_IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN DISCH_THEN (MP_TAC o (SPEC (← q r"j:num"))) THEN REWRITE_TAC []], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | x IN prob_carrier p /\
            running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
            >= &(SUC j)}"), (← q r"(&2 * C) / &(SUC j)")] PROB_UNIONS_INCREASING_BOUND) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], GEN_TAC THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"running_max (\m x. max (--(X:num->A->real) m x) (&0))
                       n (x:A)") THEN REWRITE_TAC [RUNNING_MAX_MONO_SUC] THEN FIRST_X_ASSUM (ACCEPT_TAC o (REWRITE_RULE [real_ge])), X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"&(SUC j)"), (← q r"nn:num"), (← q r"C:real")] BACKWARD_NEG_PART_MAXIMAL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_OF_NUM_LT, LT_0] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM]))) THEN REWRITE_TAC [NOT_FORALL_THM, REAL_NOT_LE] THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"&(SUC k)"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"nn:num")) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"(\m x. max (--(X:num->A->real) m x) (&0)) nn x") THEN CONJ_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC RUNNING_MAX_GE THEN REWRITE_TAC [LE_REFL]]], REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q r"M1:real")) (X_CHOOSE_TAC (← q r"M2:real"))) THEN EXISTS_TAC (← q r"M1 + M2:real") THEN GEN_TAC THEN MP_TAC (← SPEC (← q r"n:num") (← ASSUME (← q r"!n. pos_part ((X:num->A->real) n x) <= M1"))) THEN MP_TAC (← SPEC (← q r"n:num") (← ASSUME (← q r"!n. max (--(X:num->A->real) n x) (&0) <= M2"))) THEN REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC])

  let BACKWARD_MARTINGALE_CONVERGENCE_L1_BOUNDED ← prove
    r"!(p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real) C.
    backward_martingale p FF X /\
    (!n. expectation p (\x. abs(X n x)) <= C)
    ==> almost_surely p
          {x | ?L. ((\n. X n x) ---> L) sequentially}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC RATIONAL_ENUMERATION THEN DISCH_THEN (X_CHOOSE_TAC (← q r"g:num->real")) THEN SUBGOAL_THEN (← q r"!k. almost_surely (p:A prob_space)
       {x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_downcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN ASM_CASES_TAC (← q r"(g:num->real)(NUMFST k) < g(NUMSND k)") THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?B. !n. num_downcrossings (X:num->A->real)
                  ((g:num->real)(NUMFST k)) (g(NUMSND k)) n x <= B}") THEN CONJ_TAC THENL [MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"(g:num->real)(NUMFST (k:num))"), (← q r"(g:num->real)(NUMSND (k:num))"), (← q r"C:real")] FINITE_DOWNCROSSINGS_AS_L1_BACKWARD) THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []], SUBGOAL_THEN (← q r"{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_downcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)} = (:A)") (fun th => REWRITE_TAC [th, ALMOST_SURELY_UNIV]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIV] THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely (p:A prob_space)
       {x:A | ?M. !n. abs((X:num->A->real) n x) <= M}") ASSUME_TAC THENL [MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"C:real")] BACKWARD_MARTINGALE_ALMOST_SURELY_BOUNDED) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?M. !n. abs((X:num->A->real) n x) <= M} INTER
     INTERS {{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_downcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}
             | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_REWRITE_TAC []], REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTERS] THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q r"M:real")) ASSUME_TAC) THEN SUBGOAL_THEN (← q r"!k. (g:num->real)(NUMFST k) < g(NUMSND k)
          ==> ?B. !n. num_downcrossings (X:num->A->real)
                        (g(NUMFST k)) (g(NUMSND k)) n x <= B") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{x:A | (g:num->real)(NUMFST (k:num)) < g(NUMSND k) ==>
              (?B. !n. num_downcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}"))) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"k:num") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\n:num. (X:num->A->real) n x"), (← q r"M:real")] BOUNDED_FINITE_DOWNCROSSINGS_IMP_CONVERGENT) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?i:num. (g:num->real) i = a") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"a:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?j:num. (g:num->real) j = b") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"b:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"NUMPAIR i j"))) THEN REWRITE_TAC [NUMPAIR_DEST] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:num")) THEN EXISTS_TAC (← q r"B:num") THEN X_GEN_TAC (← q r"n:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [num_downcrossings], REWRITE_TAC []]])

  -- @@RETURN BEGIN
  return { BACKWARD_DOWNCROSSING_EXPECTATION_BOUND_L1,
           BACKWARD_DOWNCROSSING_PROB_BOUND_L1, FINITE_DOWNCROSSINGS_AS_L1_BACKWARD,
           RUNNING_MAX_BOUNDED, RUNNING_MAX_REV, BACKWARD_MARTINGALE_RV,
           BACKWARD_SIMPLE_RUNNING_MAX_POS_PART_EVENT,
           BACKWARD_SIMPLE_RUNNING_MAX_NEG_PART_EVENT, BACKWARD_MAXIMAL_POS_PART,
           BACKWARD_NEG_PART_MAXIMAL, BACKWARD_MARTINGALE_ALMOST_SURELY_BOUNDED,
           BACKWARD_MARTINGALE_CONVERGENCE_L1_BOUNDED }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 10933 to 11599             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence17 where
  -- @@FIELDS
  UPCROSSING_PROB_BOUND_L1 : thm
  PROB_INCREASING_UNION_BOUND : thm
  INFINITE_UPCROSSINGS_NULL_L1 : thm
  REAL_LE_ZERO_FROM_BOUND : thm
  FINITE_UPCROSSINGS_AS_L1 : thm
  SUBMARTINGALE_ALMOST_SURELY_BOUNDED : thm
  SUBMARTINGALE_CONVERGENCE_L1_BOUNDED : thm
  UI_SUBMARTINGALE_CONVERGENCE_AS : thm
  UI_BACKWARD_MARTINGALE_CONVERGENCE_AS : thm
  MIN_LE_RIGHT : thm
  MIN_LE_IFF : thm
  STOPPING_TIME_MIN : thm
  STOPPED_PROCESS_TRUNCATION_AGREE : thm
  STOPPED_PROCESS_POINTWISE_LIMIT : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence17 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence02 : MartingaleConvergence02) (BMartingaleConvergence03 : MartingaleConvergence03) (BMartingaleConvergence06 : MartingaleConvergence06) (BMartingaleConvergence14 : MartingaleConvergence14) (BMartingaleConvergence15 : MartingaleConvergence15) (BMartingaleConvergence16 : MartingaleConvergence16) :
    ExceptT String IO MartingaleConvergence17 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, TAUT, .. } := D
  let { ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER, ALMOST_SURELY_SUBSET,
        COUNTABLE_IMAGE, COUNTABLE_SUBSET, EVENTUALLY_SEQUENTIALLY, EXISTS_IN_IMAGE,
        EXTENSION, FATOU_EVENTS_LIMINF, FORALL_IN_IMAGE, GE, IN, IN_ELIM_THM, IN_IMAGE,
        IN_INTER, IN_INTERS, IN_UNIONS, IN_UNIV, LE_REFL, .. } := D.core1
  let { LT_0, MEMBER_NOT_EMPTY, MIN, NOT_EXISTS_THM, NOT_FORALL_THM, NOT_LE,
        NUMPAIR_DEST, NUM_COUNTABLE, PROB_COUNTABLE_INTERS_IN_EVENTS,
        PROB_COUNTABLE_UNION_IN_EVENTS, PROB_INDEXED_UNION_IN_EVENTS, PROB_MONO,
        PROB_POSITIVE, REALLIM_EVENTUALLY, REAL_ARCH_LT, .. } := D.core2
  let { REAL_LE_LMUL, REAL_LE_RDIV_EQ, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LIMINF_UBOUND,
        REAL_LTE_TRANS, REAL_LT_IMP_LE, REAL_LT_LDIV_EQ, REAL_LT_MUL, REAL_MUL_AC,
        REAL_MUL_SYM, REAL_NOT_LE, REAL_NOT_LT, REAL_OF_NUM_LE, REAL_OF_NUM_LT,
        REAL_POS, .. } := D.core3
  let { SIMPLE_IMAGE, SUBSET, SUB_SIGMA_ALGEBRA_CARRIER_IN, UI_IMP_L1_BOUNDED,
        almost_surely, bounded_stopping_time, filtration, liminf_events, null_event,
        real_ge, stopped_process, stopping_time, submartingale, .. } := D.core4
  let { UPCROSSING_COUNT_INCREASING, num_upcrossings, pos_part, .. } := BMartingaleConvergence01
  let { PROB_UNIONS_INCREASING_BOUND, REAL_EQ_0_FROM_INV_BOUND, .. } := BMartingaleConvergence02
  let { ALMOST_SURELY_UNIV, BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT,
        RATIONAL_ENUMERATION, .. } := BMartingaleConvergence03
  let { INTERS_UNIONS_IN_EVENTS, RUNNING_MAX_GE, RUNNING_MAX_MONO_SUC, .. } := BMartingaleConvergence06
  let { DOOB_MAXIMAL_POS_PART, .. } := BMartingaleConvergence14
  let { INTEGRABLE_NUM_UPCROSSINGS, MARKOV_GE, NUM_UPCROSSINGS_GE_EVENT,
        RUNNING_MAX_NEG_PART_EVENT, RUNNING_MAX_POS_PART_EVENT,
        SUBMARTINGALE_NEG_PART_MAXIMAL, UPCROSSING_EXPECTATION_BOUND_L1, .. } := BMartingaleConvergence15
  let { BACKWARD_MARTINGALE_CONVERGENCE_L1_BOUNDED, .. } := BMartingaleConvergence16
  -- @@SCOPE END

  let UPCROSSING_PROB_BOUND_L1 ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b n C k.
     submartingale p FF X /\ a < b /\
     (!n. expectation p (\x. abs(X n x)) <= C) /\
     0 < k
     ==> prob p {x | x IN prob_carrier p /\
                     &(num_upcrossings X a b n x) >= &k}
         <= (C + abs(a)) / ((b - a) * &k)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF /\ adapted p FF X") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [submartingale])) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < (b - a) * &k") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, UNDISCH_TAC (← q r"0 < k") THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_LT)] THEN REAL_ARITH_TAC], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(b - a) * expectation (p:A prob_space)
    (\x:A. &(num_upcrossings (X:num->A->real) a b n x))") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"&0 < b - a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &k") ASSUME_TAC THENL [UNDISCH_TAC (← q r"0 < k") THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_LT)] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&k * prob (p:A prob_space) {x:A | x IN prob_carrier p /\
     &(num_upcrossings (X:num->A->real) a b n x) >= &k}
     <= expectation p (\x. &(num_upcrossings X a b n x))") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. &(num_upcrossings (X:num->A->real) a b n x)"), (← q r"&k")] MARKOV_GE) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real")] INTEGRABLE_NUM_UPCROSSINGS) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_POS], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num"), (← q r"k:num")] NUM_UPCROSSINGS_GE_EVENT) THEN ASM_REWRITE_TAC []], REWRITE_TAC []], ABBREV_TAC (← q r"PP = prob (p:A prob_space) {x:A | x IN prob_carrier p /\
      &(num_upcrossings (X:num->A->real) a b n x) >= &k}") THEN ABBREV_TAC (← q r"EE = expectation (p:A prob_space)
      (\x:A. &(num_upcrossings (X:num->A->real) a b n x))") THEN SUBGOAL_THEN (← q r"PP * (b - a) * &k = (b - a) * (&k * PP)") SUBST1_TAC THENL [REWRITE_TAC [REAL_MUL_AC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"n:num"), (← q r"C:real")] UPCROSSING_EXPECTATION_BOUND_L1) THEN ASM_REWRITE_TAC []])

  let PROB_INCREASING_UNION_BOUND ← prove
    r"!p:A prob_space (A:num->A->bool) c.
     (!n. A n IN prob_events p) /\
     (!m n. m <= n ==> A m SUBSET A n) /\
     (!n. prob p (A n) <= c)
     ==> prob p (UNIONS {A n | n IN (:num)}) <= c"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"real_liminf (\n. prob (p:A prob_space) ((A:num->A->bool) n))") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"UNIONS {(A:num->A->bool) n | n IN (:num)} = liminf_events A") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"!m. INTERS {(A:num->A->bool) n | n >= m} = A m") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [EXTENSION, IN_INTERS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [DISCH_THEN (MP_TAC o (SPEC (← q r"(A:num->A->bool) m"))) THEN REWRITE_TAC [IN_ELIM_THM] THEN ANTS_TAC THENL [EXISTS_TAC (← q r"m:num") THEN ARITH_TAC, REWRITE_TAC []], DISCH_TAC THEN X_GEN_TAC (← q r"t:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") (CONJUNCTS_THEN2 ASSUME_TAC (fun th => REWRITE_TAC [th]))) THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m:num"), (← q r"n:num")])) THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"n:num >= m") THEN REWRITE_TAC [GE] THEN STRIP_TAC THEN ASM SET_TAC []], REWRITE_TAC [liminf_events] THEN ASM_REWRITE_TAC []], MATCH_MP_TAC FATOU_EVENTS_LIMINF THEN ASM_REWRITE_TAC []], MATCH_MP_TAC REAL_LIMINF_UBOUND THEN EXISTS_TAC (← q r"&0") THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC []])

  let INFINITE_UPCROSSINGS_NULL_L1 ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b C.
     submartingale p FF X /\ a < b /\
     (!n. expectation p (\x. abs(X n x)) <= C)
     ==> !k. 0 < k ==>
         prob p (UNIONS {
           {x | x IN prob_carrier p /\ &(num_upcrossings X a b n x) >= &k}
         | n IN (:num)}) <= (C + abs(a)) / ((b - a) * &k)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC PROB_INCREASING_UNION_BOUND THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [submartingale])) THEN ASM_REWRITE_TAC [], REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [real_ge])) THEN DISCH_TAC THEN REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(num_upcrossings (X:num->A->real) a b m x)") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_OF_NUM_LE, num_upcrossings] THEN MATCH_MP_TAC UPCROSSING_COUNT_INCREASING THEN ASM_REWRITE_TAC [], GEN_TAC THEN MATCH_MP_TAC UPCROSSING_PROB_BOUND_L1 THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC []])

  let REAL_LE_ZERO_FROM_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"0 < SUC N")
    prove
      r"!x c d. &0 < d /\ (!k. 0 < k ==> x <= c / (d * &k)) ==> x <= &0"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"c / (d * x):real") REAL_ARCH_LT) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"SUC N"))) THEN REWRITE_TAC [r1] THEN REWRITE_TAC [REAL_NOT_LE] THEN SUBGOAL_THEN (← q r"&0 < d * &(SUC N)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < d * x") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"c / (d * x) < &N") THEN ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&N * (d * x)") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"&N * d * x = &N * (d * x) /\
       x * d * &(SUC N) = &(SUC N) * (d * x)") (fun th => REWRITE_TAC [th]) THENL [CONJ_TAC THEN REWRITE_TAC [REAL_MUL_AC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LE] THEN ARITH_TAC, MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_REWRITE_TAC []]])

  let FINITE_UPCROSSINGS_AS_L1 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    let r2 ← TAUT (← q r"c /\ (c ==> a /\ b) ==> (a /\ b) /\ c")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) a b C.
       submartingale p FF X /\ a < b /\
       (!n. expectation p (\x. abs(X n x)) <= C)
       ==> almost_surely p
             {x | ?B:num. !n. num_upcrossings X a b n x <= B}"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [almost_surely, null_event, IN_ELIM_THM, NOT_EXISTS_THM, NOT_FORALL_THM, NOT_LE] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
      {x:A | x IN prob_carrier p /\ &(num_upcrossings X a b n x) >= &k}
    | n IN (:num)} | k | 0 < k}") THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS, IN_UNIONS, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN X_GEN_TAC (← q r"t:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") (CONJUNCTS_THEN2 ASSUME_TAC (fun th => REWRITE_TAC [th]))) THEN REWRITE_TAC [IN_UNIONS, IN_ELIM_THM, IN_UNIV] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"n:num")) THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
       &(num_upcrossings X a b n x) >= &k}") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"n:num") THEN REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [real_ge, REAL_OF_NUM_LE] THEN ASM_ARITH_TAC], DISCH_TAC] THEN SUBGOAL_THEN (← q r"!k. 0 < k ==> UNIONS {{x:A | x IN prob_carrier p /\
      &(num_upcrossings X a b n x) >= &k} | n IN (:num)} IN prob_events p") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC PROB_COUNTABLE_UNION_IN_EVENTS THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC NUM_UPCROSSINGS_GE_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN FIRST_ASSUM (STRIP_ASSUME_TAC o (GEN_REWRITE_RULE id [submartingale])) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\n. {x:A | x IN prob_carrier p /\
        &(num_upcrossings X a b n x) >= &k}) (:num)") THEN CONJ_TAC THENL [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"nn:num") ASSUME_TAC) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN SUBGOAL_THEN (← q r"INTERS {UNIONS {{x:A | x IN prob_carrier p /\
      &(num_upcrossings X a b n x) >= &k} | n IN (:num)} | 0 < k}
      IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC PROB_COUNTABLE_INTERS_IN_EVENTS THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"kk:num") (CONJUNCTS_THEN2 ASSUME_TAC (fun th => REWRITE_TAC [th]))) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], MATCH_MP_TAC COUNTABLE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\k. UNIONS {{x:A | x IN prob_carrier p /\
        &(num_upcrossings X a b n x) >= &k} | n IN (:num)}) (:num)") THEN CONJ_TAC THENL [MATCH_MP_TAC COUNTABLE_IMAGE THEN REWRITE_TAC [NUM_COUNTABLE], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE, IN_UNIV] THEN X_GEN_TAC (← q r"s:A->bool") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"kk:num") (CONJUNCTS_THEN2 ASSUME_TAC (fun th => REWRITE_TAC [th]))) THEN EXISTS_TAC (← q r"kk:num") THEN REWRITE_TAC []], REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN EXISTS_TAC (← q r"UNIONS {{x:A | x IN prob_carrier p /\
        &(num_upcrossings X a b n x) >= &1} | n IN (:num)}") THEN EXISTS_TAC (← q r"1") THEN ARITH_TAC], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_ZERO_FROM_BOUND THEN MAP_EVERY EXISTS_TAC [(← q r"C + abs(a:real)"), (← q r"b - a:real")] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {{x:A | x IN prob_carrier p /\
       &(num_upcrossings X a b n x) >= &k} | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN ASM_SIMP_TAC [] THEN REWRITE_TAC [SUBSET, IN_INTERS, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"UNIONS {{x:A | x IN prob_carrier p /\
        &(num_upcrossings X a b n x) >= &k} | n IN (:num)}"))) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"k:num") THEN ASM_REWRITE_TAC [], REWRITE_TAC []], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"a:real"), (← q r"b:real"), (← q r"C:real")] INFINITE_UPCROSSINGS_NULL_L1) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"k:num"))) THEN ASM_REWRITE_TAC []]])

  let SUBMARTINGALE_ALMOST_SURELY_BOUNDED ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) C.
     submartingale p FF X /\
     (!n. expectation p (\x. abs(X n x)) <= C)
     ==> almost_surely p {x | ?M. !n. abs(X n x) <= M}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?M. !n. pos_part((X:num->A->real) n x) <= M} INTER
     {x:A | ?M. !n. max (--(X:num->A->real) n x) (&0) <= M}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THENL [REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
      {x:A | x IN prob_carrier p /\
             running_max (\m x. pos_part ((X:num->A->real) m x)) n x
             >= &(SUC k)}
    | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
           running_max (\m x. pos_part ((X:num->A->real) m x)) n x
           >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"C:real") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
            running_max (\m x. pos_part ((X:num->A->real) m x)) n x
            >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
         {x:A | x IN prob_carrier p /\
                running_max (\m x. pos_part ((X:num->A->real) m x)) n x
                >= &(SUC j)} | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
              running_max (\m x. pos_part ((X:num->A->real) m x)) n x
              >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_INTERS, SIMPLE_IMAGE, FORALL_IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN DISCH_THEN (MP_TAC o (SPEC (← q r"j:num"))) THEN REWRITE_TAC []], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | x IN prob_carrier p /\
            running_max (\m x. pos_part ((X:num->A->real) m x)) n x
            >= &(SUC j)}"), (← q r"C / &(SUC j)")] PROB_UNIONS_INCREASING_BOUND) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_POS_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], GEN_TAC THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"running_max (\m x. pos_part ((X:num->A->real) m x))
                       n (x:A)") THEN REWRITE_TAC [RUNNING_MAX_MONO_SUC] THEN FIRST_X_ASSUM (ACCEPT_TAC o (REWRITE_RULE [real_ge])), X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"&(SUC j)"), (← q r"nn:num"), (← q r"C:real")] DOOB_MAXIMAL_POS_PART) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_OF_NUM_LT, LT_0] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM]))) THEN REWRITE_TAC [NOT_FORALL_THM, REAL_NOT_LE] THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"&(SUC k)"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"nn:num")) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"(\m x. pos_part ((X:num->A->real) m x)) nn x") THEN CONJ_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC RUNNING_MAX_GE THEN REWRITE_TAC [LE_REFL]], REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"INTERS {UNIONS {
      {x:A | x IN prob_carrier p /\
             running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
             >= &(SUC k)}
    | n IN (:num)} | k IN (:num)}") THEN CONJ_TAC THENL [REWRITE_TAC [null_event] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
           running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
           >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_EQ_0_FROM_INV_BOUND THEN EXISTS_TAC (← q r"&2 * C") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
            running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
            >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"j:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"prob (p:A prob_space) (UNIONS {
         {x:A | x IN prob_carrier p /\
                running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
                >= &(SUC j)} | n IN (:num)})") THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k n. {x:A | x IN prob_carrier p /\
              running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
              >= &(SUC k)}")] INTERS_UNIONS_IN_EVENTS) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC PROB_INDEXED_UNION_IN_EVENTS THEN GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_INTERS, SIMPLE_IMAGE, FORALL_IN_IMAGE, IN_UNIV] THEN GEN_TAC THEN DISCH_THEN (MP_TAC o (SPEC (← q r"j:num"))) THEN REWRITE_TAC []], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | x IN prob_carrier p /\
            running_max (\m x. max (--(X:num->A->real) m x) (&0)) n x
            >= &(SUC j)}"), (← q r"(&2 * C) / &(SUC j)")] PROB_UNIONS_INCREASING_BOUND) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC RUNNING_MAX_NEG_PART_EVENT THEN EXISTS_TAC (← q r"FF:num->(A->bool)->bool") THEN ASM_REWRITE_TAC [], GEN_TAC THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"running_max (\m x. max (--(X:num->A->real) m x) (&0))
                       n (x:A)") THEN REWRITE_TAC [RUNNING_MAX_MONO_SUC] THEN FIRST_X_ASSUM (ACCEPT_TAC o (REWRITE_RULE [real_ge])), X_GEN_TAC (← q r"nn:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"&(SUC j)"), (← q r"nn:num"), (← q r"C:real")] SUBMARTINGALE_NEG_PART_MAXIMAL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ, REAL_OF_NUM_LT, LT_0] THEN GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN ASM_REWRITE_TAC []]]]], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (GEN_REWRITE_RULE id [NOT_EXISTS_THM]))) THEN REWRITE_TAC [NOT_FORALL_THM, REAL_NOT_LE] THEN DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC [SIMPLE_IMAGE, IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC) THEN REWRITE_TAC [IN_UNIONS, EXISTS_IN_IMAGE, IN_UNIV, IN_ELIM_THM] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"&(SUC k)"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"nn:num")) THEN EXISTS_TAC (← q r"nn:num") THEN ASM_REWRITE_TAC [real_ge] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"(\m x. max (--(X:num->A->real) m x) (&0)) nn x") THEN CONJ_TAC THENL [BETA_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC RUNNING_MAX_GE THEN REWRITE_TAC [LE_REFL]]], REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q r"M1:real")) (X_CHOOSE_TAC (← q r"M2:real"))) THEN EXISTS_TAC (← q r"M1 + M2:real") THEN GEN_TAC THEN MP_TAC (← SPEC (← q r"n:num") (← ASSUME (← q r"!n. pos_part ((X:num->A->real) n x) <= M1"))) THEN MP_TAC (← SPEC (← q r"n:num") (← ASSUME (← q r"!n. max (--(X:num->A->real) n x) (&0) <= M2"))) THEN REWRITE_TAC [pos_part] THEN REAL_ARITH_TAC])

  let SUBMARTINGALE_CONVERGENCE_L1_BOUNDED ← prove
    r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real) C.
     submartingale p FF X /\
     (!n. expectation p (\x. abs(X n x)) <= C)
     ==> almost_surely p
           {x | ?L. ((\n. X n x) ---> L) sequentially}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC RATIONAL_ENUMERATION THEN DISCH_THEN (X_CHOOSE_TAC (← q r"g:num->real")) THEN SUBGOAL_THEN (← q r"!k. almost_surely (p:A prob_space)
       {x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_upcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN ASM_CASES_TAC (← q r"(g:num->real)(NUMFST k) < g(NUMSND k)") THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?B. !n. num_upcrossings (X:num->A->real)
                  ((g:num->real)(NUMFST k)) (g(NUMSND k)) n x <= B}") THEN CONJ_TAC THENL [MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"(g:num->real)(NUMFST (k:num))"), (← q r"(g:num->real)(NUMSND (k:num))"), (← q r"C:real")] FINITE_UPCROSSINGS_AS_L1) THEN ASM_REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC []], SUBGOAL_THEN (← q r"{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_upcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)} = (:A)") (fun th => REWRITE_TAC [th, ALMOST_SURELY_UNIV]) THEN REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNIV] THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely (p:A prob_space)
       {x:A | ?M. !n. abs((X:num->A->real) n x) <= M}") ASSUME_TAC THENL [MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"C:real")] SUBMARTINGALE_ALMOST_SURELY_BOUNDED) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | ?M. !n. abs((X:num->A->real) n x) <= M} INTER
     INTERS {{x:A | (g:num->real)(NUMFST k) < g(NUMSND k) ==>
              (?B. !n. num_upcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}
             | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_REWRITE_TAC []], REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTERS] THEN DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q r"M:real")) ASSUME_TAC) THEN SUBGOAL_THEN (← q r"!k. (g:num->real)(NUMFST k) < g(NUMSND k)
          ==> ?B. !n. num_upcrossings (X:num->A->real)
                        (g(NUMFST k)) (g(NUMSND k)) n x <= B") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{x:A | (g:num->real)(NUMFST (k:num)) < g(NUMSND k) ==>
              (?B. !n. num_upcrossings (X:num->A->real)
                         (g(NUMFST k)) (g(NUMSND k)) n x <= B)}"))) THEN ANTS_TAC THENL [REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN EXISTS_TAC (← q r"k:num") THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\n:num. (X:num->A->real) n x"), (← q r"M:real")] BOUNDED_FINITE_UPCROSSINGS_IMP_CONVERGENT) THEN REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"a:real"), (← q r"b:real")] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"?i:num. (g:num->real) i = a") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"a:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?j:num. (g:num->real) j = b") STRIP_ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o ((SPEC (← q r"b:real")) o (GEN_REWRITE_RULE id [EXTENSION]))) THEN REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN ASM_REWRITE_TAC [IN] THEN MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"NUMPAIR i j"))) THEN REWRITE_TAC [NUMPAIR_DEST] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"B:num")) THEN EXISTS_TAC (← q r"B:num") THEN X_GEN_TAC (← q r"n:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [num_upcrossings], REWRITE_TAC []]])

  let UI_SUBMARTINGALE_CONVERGENCE_AS ← prove
    r"!p:A prob_space FF X.
    uniformly_integrable p X /\ submartingale p FF X
    ==> almost_surely p {x | ?L. ((\n. X n x) ---> L) sequentially}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP UI_IMP_L1_BOUNDED)) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"C:real")) THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"C:real")] SUBMARTINGALE_CONVERGENCE_L1_BOUNDED) THEN ASM_REWRITE_TAC [])

  let UI_BACKWARD_MARTINGALE_CONVERGENCE_AS ← prove
    r"!p:A prob_space FF X.
    uniformly_integrable p X /\ backward_martingale p FF X
    ==> almost_surely p {x | ?L. ((\n. X n x) ---> L) sequentially}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_ASSUM (MP_TAC o (MATCH_MP UI_IMP_L1_BOUNDED)) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"C:real")) THEN MATCH_MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"C:real")] BACKWARD_MARTINGALE_CONVERGENCE_L1_BOUNDED) THEN ASM_REWRITE_TAC [])

  let MIN_LE_RIGHT ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"MIN t N <= N ==> N <= n ==> MIN t N <= n")
    prove
      r"!t N n:num. N <= n ==> MIN t N <= n"
      (REPEAT GEN_TAC THEN MATCH_MP_TAC r1 THEN ARITH_TAC)

  let MIN_LE_IFF ← prove
    r"!t N n:num. ~(N <= n) ==> (MIN t N <= n <=> t <= n)"
    (REPEAT GEN_TAC THEN SIMP_TAC [MIN] THEN ARITH_TAC)

  let STOPPING_TIME_MIN ← prove
    r"!p FF (tau:A->num) N.
    stopping_time p FF tau /\ filtration p FF
    ==> bounded_stopping_time p FF (\x. MIN (tau x) N) N"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [bounded_stopping_time] THEN CONJ_TAC THENL [REWRITE_TAC [stopping_time] THEN X_GEN_TAC (← q r"n:num") THEN ASM_CASES_TAC (← q r"N:num <= n") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ MIN (tau x) N <= n} =
      prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN EQ_TAC THENL [SIMP_TAC [], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"N:num <= n") (fun th => SIMP_TAC [th, MIN_LE_RIGHT]) THEN ASM_REWRITE_TAC []], ASM_MESON_TAC [filtration, SUB_SIGMA_ALGEBRA_CARRIER_IN]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ MIN (tau x) N <= n} =
      {x | x IN prob_carrier p /\ tau x <= n}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"y:A") THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"~(N:num <= n)") (fun th => SIMP_TAC [th, MIN_LE_IFF]) THEN ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [stopping_time])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC []]], GEN_TAC THEN DISCH_TAC THEN ARITH_TAC])

  let STOPPED_PROCESS_TRUNCATION_AGREE ← prove
    r"!X (tau:A->num) N x.
    stopped_process X (\x. MIN (tau x) N) N x = stopped_process X tau N x"
    (REPEAT GEN_TAC THEN REWRITE_TAC [stopped_process] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC)

  let STOPPED_PROCESS_POINTWISE_LIMIT ← prove
    r"!X (tau:A->num) x.
    ((\n. stopped_process X tau n x) ---> X (tau x) x) sequentially"
    (REPEAT GEN_TAC THEN MATCH_MP_TAC REALLIM_EVENTUALLY THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"(tau:A->num) x") THEN REPEAT STRIP_TAC THEN REWRITE_TAC [stopped_process] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC)

  -- @@RETURN BEGIN
  return { UPCROSSING_PROB_BOUND_L1, PROB_INCREASING_UNION_BOUND,
           INFINITE_UPCROSSINGS_NULL_L1, REAL_LE_ZERO_FROM_BOUND,
           FINITE_UPCROSSINGS_AS_L1, SUBMARTINGALE_ALMOST_SURELY_BOUNDED,
           SUBMARTINGALE_CONVERGENCE_L1_BOUNDED, UI_SUBMARTINGALE_CONVERGENCE_AS,
           UI_BACKWARD_MARTINGALE_CONVERGENCE_AS, MIN_LE_RIGHT, MIN_LE_IFF,
           STOPPING_TIME_MIN, STOPPED_PROCESS_TRUNCATION_AGREE,
           STOPPED_PROCESS_POINTWISE_LIMIT }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 11609 to 12228             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence18 where
  -- @@FIELDS
  OPTIONAL_STOPPING_UI : thm
  SUBMARTINGALE_OPTIONAL_STOPPING_UI : thm
  SUPERMARTINGALE_OPTIONAL_STOPPING_UI : thm
  gen_predictable : thm
  gen_doob_compensator : thm
  SUBMARTINGALE_GEN_COND_EXP_GE : thm
  GEN_DOOB_COMPENSATOR_INTEGRABLE : thm
  GEN_DOOB_COMPENSATOR_MEASURABLE_WRT : thm
  GEN_DOOB_COMPENSATOR_GEN_PREDICTABLE : thm
  GEN_DOOB_COMPENSATOR_AE_INCREASING : thm
  GEN_DOOB_COMPENSATOR_MARTINGALE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence18 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence17 : MartingaleConvergence17) :
    ExceptT String IO MartingaleConvergence18 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, define, new_definition, .. } := D
  let { DOOB_OPTIONAL_STOPPING, ETA_AX, EVENTUALLY_TRUE, EXPECTATION_ABS_BOUND,
        EXPECTATION_ADD, EXPECTATION_CMUL, EXPECTATION_EXT, EXPECTATION_INDICATOR,
        EXPECTATION_MONO, EXPECTATION_SUB, EXTENSION, FILTRATION_MONO, FUN_EQ_THM,
        INTEGRABLE_ADD, INTEGRABLE_CMUL_ALT, INTEGRABLE_CONST, INTEGRABLE_INDICATOR,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_SUB, IN_ELIM_THM, IN_UNIONS, IN_UNIV,
        LE, LE_REFL, .. } := D.core1
  let { LT_0, MEASURABLE_WRT_CONST, MONO_EXISTS, MONO_FORALL, MONO_IMP,
        NULL_EVENT_COUNTABLE_UNION, PROB_POSITIVE, REALLIM_CONST, REALLIM_LE,
        REALLIM_SEQUENTIALLY, REALLIM_UNIQUE, REAL_ARCH_INV, .. } := D.core2
  let { REAL_LET_TRANS, REAL_LE_LMUL_EQ, REAL_LE_TRANS, REAL_LT_IMP_LE, REAL_LT_INV,
        REAL_MUL_RID, REAL_MUL_RZERO, REAL_OF_NUM_LT, .. } := D.core3
  let { SUBMARTINGALE_OPTIONAL_STOPPING_GE, SUBSET,
        SUPERMARTINGALE_OPTIONAL_STOPPING_LE, TRIVIAL_LIMIT_SEQUENTIALLY,
        UI_POINTWISE_L1, adapted, almost_surely, filtration, indicator_fn, martingale,
        measurable_wrt, null_event, sub_sigma_algebra, submartingale, supermartingale,
        uniformly_integrable, .. } := D.core4
  let { GEN_COND_EXP_CONDITIONING, GEN_COND_EXP_INTEGRABLE,
        GEN_COND_EXP_MEASURABLE_WRT, .. } := BMartingaleConvergence09
  let { MEASURABLE_WRT_ADD, MEASURABLE_WRT_DIFF_LT, MEASURABLE_WRT_SUB, .. } := BMartingaleConvergence10
  let { STOPPED_PROCESS_POINTWISE_LIMIT, STOPPED_PROCESS_TRUNCATION_AGREE,
        STOPPING_TIME_MIN, .. } := BMartingaleConvergence17
  -- @@SCOPE END

  let OPTIONAL_STOPPING_UI ← prove
    r"!p FF X (tau:A->num).
    martingale p FF X /\ stopping_time p FF tau /\
    uniformly_integrable p (\n. stopped_process X tau n)
    ==> integrable p (\x. X (tau x) x) /\
        expectation p (\x. X (tau x) x) = expectation p (X 0)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\x:A. X (tau x) x) /\
    ((\n. expectation p (\x. abs(stopped_process X tau n x - X (tau x) x)))
     ---> &0) sequentially") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC UI_POINTWISE_L1 THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\n x:A. stopped_process X tau n x) = (\n. stopped_process X tau n)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM, ETA_AX], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [STOPPED_PROCESS_POINTWISE_LIMIT], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. expectation p (stopped_process (X:num->A->real) tau n) =
        expectation p (X 0)") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:(A)prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"\x:A. MIN (tau x) n"), (← q r"n:num")] DOOB_OPTIONAL_STOPPING) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC STOPPING_TIME_MIN THEN ASM_MESON_TAC [martingale], DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN SUBGOAL_THEN (← q r"stopped_process X (\x:A. MIN (tau x) n) n = stopped_process X tau n") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_TRUNCATION_AGREE]], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_UNIQUE) THEN EXISTS_TAC (← q r"\n. expectation p (stopped_process (X:num->A->real) tau n)") THEN CONJ_TAC THENL [REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← MATCH_MP (← SPEC (← q r"e:real") th) (← ASSUME (← q r"&0 < e"))))) THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation p
       (\x:A. abs(stopped_process X tau n x - X (tau x) x))") THEN CONJ_TAC THENL [ALL_TAC, ASM_REAL_ARITH_TAC] THEN SUBGOAL_THEN (← q r"expectation p (stopped_process (X:num->A->real) tau n) -
      expectation p (\x. X (tau x) x) =
      expectation p (\x. stopped_process X tau n x - X (tau x) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:(A)prob_space"), (← q r"stopped_process (X:num->A->real) tau n"), (← q r"\x:A. (X:num->A->real) (tau x) x")] EXPECTATION_SUB) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [uniformly_integrable])) THEN SIMP_TAC [], REWRITE_TAC []], MATCH_MP_TAC EXPECTATION_ABS_BOUND THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [uniformly_integrable])) THEN SIMP_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [ETA_AX]], ASM_REWRITE_TAC [REALLIM_CONST]])

  let SUBMARTINGALE_OPTIONAL_STOPPING_UI ← prove
    r"!p FF X (tau:A->num).
    submartingale p FF X /\ stopping_time p FF tau /\
    uniformly_integrable p (\n. stopped_process X tau n)
    ==> integrable p (\x. X (tau x) x) /\
        expectation p (X 0) <= expectation p (\x. X (tau x) x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\x:A. X (tau x) x) /\
    ((\n. expectation p (\x. abs(stopped_process X tau n x - X (tau x) x)))
     ---> &0) sequentially") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC UI_POINTWISE_L1 THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\n x:A. stopped_process X tau n x) = (\n. stopped_process X tau n)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM, ETA_AX], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [STOPPED_PROCESS_POINTWISE_LIMIT], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. expectation p ((X:num->A->real) 0) <=
        expectation p (stopped_process X tau n)") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:(A)prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"\x:A. MIN (tau x) n"), (← q r"n:num")] SUBMARTINGALE_OPTIONAL_STOPPING_GE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC STOPPING_TIME_MIN THEN ASM_MESON_TAC [submartingale, martingale], DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN SUBGOAL_THEN (← q r"stopped_process X (\x:A. MIN (tau x) n) n = stopped_process X tau n") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_TRUNCATION_AGREE]], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_LE) THEN EXISTS_TAC (← q r"\n:num. expectation p ((X:num->A->real) 0)") THEN EXISTS_TAC (← q r"\n:num. expectation p (stopped_process (X:num->A->real) tau n)") THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, REALLIM_CONST] THEN CONJ_TAC THENL [REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← MATCH_MP (← SPEC (← q r"e:real") th) (← ASSUME (← q r"&0 < e"))))) THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation p
       (\x:A. abs(stopped_process X tau n x - X (tau x) x))") THEN CONJ_TAC THENL [ALL_TAC, ASM_REAL_ARITH_TAC] THEN SUBGOAL_THEN (← q r"expectation p (stopped_process (X:num->A->real) tau n) -
      expectation p (\x. X (tau x) x) =
      expectation p (\x. stopped_process X tau n x - X (tau x) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:(A)prob_space"), (← q r"stopped_process (X:num->A->real) tau n"), (← q r"\x:A. (X:num->A->real) (tau x) x")] EXPECTATION_SUB) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [uniformly_integrable])) THEN SIMP_TAC [], REWRITE_TAC []], MATCH_MP_TAC EXPECTATION_ABS_BOUND THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [uniformly_integrable])) THEN SIMP_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [ETA_AX]], ASM_REWRITE_TAC [EVENTUALLY_TRUE]])

  let SUPERMARTINGALE_OPTIONAL_STOPPING_UI ← prove
    r"!p FF X (tau:A->num).
    supermartingale p FF X /\ stopping_time p FF tau /\
    uniformly_integrable p (\n. stopped_process X tau n)
    ==> integrable p (\x. X (tau x) x) /\
        expectation p (\x. X (tau x) x) <= expectation p (X 0)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\x:A. X (tau x) x) /\
    ((\n. expectation p (\x. abs(stopped_process X tau n x - X (tau x) x)))
     ---> &0) sequentially") STRIP_ASSUME_TAC THENL [MATCH_MP_TAC UI_POINTWISE_L1 THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\n x:A. stopped_process X tau n x) = (\n. stopped_process X tau n)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM, ETA_AX], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [STOPPED_PROCESS_POINTWISE_LIMIT], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. expectation p (stopped_process (X:num->A->real) tau n) <=
        expectation p (X 0)") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:(A)prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real"), (← q r"\x:A. MIN (tau x) n"), (← q r"n:num")] SUPERMARTINGALE_OPTIONAL_STOPPING_LE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC STOPPING_TIME_MIN THEN ASM_MESON_TAC [supermartingale, martingale], DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN SUBGOAL_THEN (← q r"stopped_process X (\x:A. MIN (tau x) n) n = stopped_process X tau n") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [FUN_EQ_THM, STOPPED_PROCESS_TRUNCATION_AGREE]], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_LE) THEN EXISTS_TAC (← q r"\n:num. expectation p (stopped_process (X:num->A->real) tau n)") THEN EXISTS_TAC (← q r"\n:num. expectation p ((X:num->A->real) 0)") THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY, REALLIM_CONST] THEN CONJ_TAC THENL [REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← MATCH_MP (← SPEC (← q r"e:real") th) (← ASSUME (← q r"&0 < e"))))) THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation p
       (\x:A. abs(stopped_process X tau n x - X (tau x) x))") THEN CONJ_TAC THENL [ALL_TAC, ASM_REAL_ARITH_TAC] THEN SUBGOAL_THEN (← q r"expectation p (stopped_process (X:num->A->real) tau n) -
      expectation p (\x. X (tau x) x) =
      expectation p (\x. stopped_process X tau n x - X (tau x) x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← SPECL [(← q r"p:(A)prob_space"), (← q r"stopped_process (X:num->A->real) tau n"), (← q r"\x:A. (X:num->A->real) (tau x) x")] EXPECTATION_SUB) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [uniformly_integrable])) THEN SIMP_TAC [], REWRITE_TAC []], MATCH_MP_TAC EXPECTATION_ABS_BOUND THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [uniformly_integrable])) THEN SIMP_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [ETA_AX]], ASM_REWRITE_TAC [EVENTUALLY_TRUE]])

  let gen_predictable ← new_definition
    r"gen_predictable (p:A prob_space) (FF:num->(A->bool)->bool) (H:num->A->real) <=>
   measurable_wrt p (FF 0) (H 0) /\
   (!n. measurable_wrt p (FF n) (H (SUC n)))"

  let gen_doob_compensator ← define
    r"(gen_doob_compensator (p:A prob_space) (FF:num->(A->bool)->bool)
     (X:num->A->real) 0 (x:A) = &0) /\
   (gen_doob_compensator p FF X (SUC n) x =
     gen_doob_compensator p FF X n x +
     gen_cond_exp p (FF n) (X (SUC n)) x - X n x)"

  let SUBMARTINGALE_GEN_COND_EXP_GE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &0 ==> x = &0")
    prove
      r"!p:A prob_space FF (X:num->A->real) n.
      submartingale p FF X
      ==> almost_surely p
            {x | X n x <= gen_cond_exp p (FF n) (X (SUC n)) x}"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [almost_surely] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
              ~(x IN {x | (X:num->A->real) n x <=
                          gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) x})} =
       {x | x IN prob_carrier p /\
            gen_cond_exp p (FF n) (X (SUC n)) x - X n x < &0}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) ((X:num->A->real) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale, adapted], ALL_TAC] THEN ABBREV_TAC (← q r"A_k = \k:num. {x:A | x IN prob_carrier p /\
                             gen_cond_exp p ((FF:num->(A->bool)->bool) n)
                               ((X:num->A->real) (SUC n)) x - X n x <
                             --inv(&(SUC k))}") THEN EXISTS_TAC (← q r"UNIONS {(A_k:num->A->bool) k | k IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC NULL_EVENT_COUNTABLE_UNION THEN X_GEN_TAC (← q r"k:num") THEN SUBGOAL_THEN (← q r"(A_k:num->A->bool) k =
        {x:A | x IN prob_carrier p /\
               gen_cond_exp p ((FF:num->(A->bool)->bool) n)
                 ((X:num->A->real) (SUC n)) x - X n x < --inv(&(SUC k))}") SUBST1_TAC THENL [EXPAND_TAC "A_k" THEN BETA_TAC THEN REFL_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
               gen_cond_exp p ((FF:num->(A->bool)->bool) n)
                 ((X:num->A->real) (SUC n)) x - X n x < --inv (&(SUC k))} IN
        FF n") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"gen_cond_exp p ((FF:num->(A->bool)->bool) n)
                 ((X:num->A->real) (SUC n))"), (← q r"(X:num->A->real) n"), (← q r"--inv(&(SUC k))")] MEASURABLE_WRT_DIFF_LT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\
               gen_cond_exp p ((FF:num->(A->bool)->bool) n)
                 ((X:num->A->real) (SUC n)) x - X n x < --inv(&(SUC k))} IN
        prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN REWRITE_TAC [null_event] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC PROB_POSITIVE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < inv(&(SUC k))") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN REWRITE_TAC [REAL_OF_NUM_LT, LT_0], ALL_TAC] THEN SUBGOAL_THEN (← q r"prob (p:A prob_space)
         {x:A | x IN prob_carrier p /\
                gen_cond_exp p ((FF:num->(A->bool)->bool) n)
                  ((X:num->A->real) (SUC n)) x - X n x < --inv(&(SUC k))} <= &0 <=>
        inv(&(SUC k)) * prob p
         {x | x IN prob_carrier p /\
              gen_cond_exp p (FF n) (X (SUC n)) x - X n x < --inv(&(SUC k))} <=
        inv(&(SUC k)) * &0") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_LE_LMUL_EQ THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RZERO]] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. gen_cond_exp p ((FF:num->(A->bool)->bool) n)
          ((X:num->A->real) (SUC n)) x *
          indicator_fn
            {x | x IN prob_carrier p /\
                 gen_cond_exp p (FF n) (X (SUC n)) x - X n x < --inv(&(SUC k))} x) =
        expectation p (\x. X (SUC n) x *
          indicator_fn
            {x | x IN prob_carrier p /\
                 gen_cond_exp p (FF n) (X (SUC n)) x - X n x < --inv(&(SUC k))} x)") ASSUME_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. (X:num->A->real) n x *
          indicator_fn
            {x | x IN prob_carrier p /\
                 gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) x - X n x <
                 --inv(&(SUC k))} x) <=
        expectation p (\x. X (SUC n) x *
          indicator_fn
            {x | x IN prob_carrier p /\
                 gen_cond_exp p (FF n) (X (SUC n)) x - X n x < --inv(&(SUC k))} x)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"submartingale (p:A prob_space) (FF:num->(A->bool)->bool) (X:num->A->real)") THEN REWRITE_TAC [submartingale] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"B = {x:A | x IN prob_carrier p /\
       gen_cond_exp p ((FF:num->(A->bool)->bool) n)
         ((X:num->A->real) (SUC n)) x - X n x < --inv(&(SUC k))}") THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. (X:num->A->real) n x * indicator_fn (B:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. gen_cond_exp p ((FF:num->(A->bool)->bool) n)
       ((X:num->A->real) (SUC n)) x * indicator_fn (B:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&(SUC k)) * prob (p:A prob_space) (B:A->bool) =
        expectation p (\x:A. inv(&(SUC k)) * indicator_fn B x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn (B:A->bool):A->real")] EXPECTATION_CMUL) THEN BETA_TAC THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ASM_SIMP_TAC [EXPECTATION_INDICATOR]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x:A. (X:num->A->real) n x * indicator_fn (B:A->bool) x) -
        expectation p (\x. gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) x *
                            indicator_fn B x) =
        expectation p (\x. X n x * indicator_fn B x -
                            gen_cond_exp p (FF n) (X (SUC n)) x *
                            indicator_fn B x)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
         (\x:A. (X:num->A->real) n x * indicator_fn (B:A->bool) x -
                gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) x *
                indicator_fn B x)") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN BETA_TAC THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"inv(&(SUC k))"), (← q r"indicator_fn (B:A->bool):A->real")] INTEGRABLE_CMUL_ALT) THEN BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"(w:A) IN (B:A->bool)") MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "B" THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN UNDISCH_TAC (← q r"gen_cond_exp p ((FF:num->(A->bool)->bool) n)
          ((X:num->A->real) (SUC n)) (w:A) - X n w < --inv (&(SUC k))") THEN REAL_ARITH_TAC, REAL_ARITH_TAC]], SUBGOAL_THEN (← q r"expectation (p:A prob_space)
           (\x:A. (X:num->A->real) n x * indicator_fn (B:A->bool) x -
                  gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) x *
                  indicator_fn B x) =
         expectation p (\x. X n x * indicator_fn B x) -
         expectation p (\x. gen_cond_exp p (FF n) (X (SUC n)) x *
                              indicator_fn B x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"expectation (p:A prob_space)
        (\x:A. gen_cond_exp p ((FF:num->(A->bool)->bool) n)
          ((X:num->A->real) (SUC n)) x * indicator_fn (B:A->bool) x) =
        expectation p (\x. X (SUC n) x * indicator_fn B x)") THEN UNDISCH_TAC (← q r"expectation (p:A prob_space)
        (\x:A. (X:num->A->real) n x * indicator_fn (B:A->bool) x) <=
        expectation p (\x. X (SUC n) x * indicator_fn B x)") THEN REAL_ARITH_TAC], REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_UNIONS] THEN X_GEN_TAC (← q r"w:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < (X:num->A->real) n w -
       gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) w") MP_TAC THENL [POP_ASSUM MP_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"j:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"(A_k:num->A->bool) (j - 1)") THEN CONJ_TAC THENL [EXISTS_TAC (← q r"j - 1") THEN REWRITE_TAC [IN_UNIV], ALL_TAC] THEN EXPAND_TAC "A_k" THEN BETA_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"SUC (j - 1) = j") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(j = 0)") THEN ARITH_TAC, UNDISCH_TAC (← q r"inv (&j) < (X:num->A->real) n w -
        gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) w") THEN REAL_ARITH_TAC]])

  let GEN_DOOB_COMPENSATOR_INTEGRABLE ← prove
    r"!p:A prob_space FF (X:num->A->real) n.
    submartingale p FF X
    ==> integrable p (gen_doob_compensator p FF X n)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL [SUBGOAL_THEN (← q r"gen_doob_compensator (p:A prob_space) FF X 0 = (\x:A. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, gen_doob_compensator], ALL_TAC] THEN REWRITE_TAC [INTEGRABLE_CONST], SUBGOAL_THEN (← q r"integrable (p:A prob_space) (gen_doob_compensator p FF X n)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"gen_doob_compensator (p:A prob_space) FF X (SUC n) =
       (\x:A. gen_doob_compensator p FF X n x +
              gen_cond_exp p (FF n) (X (SUC n)) x - X n x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, gen_doob_compensator], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. gen_doob_compensator (p:A prob_space) FF X n x +
       gen_cond_exp p (FF n) (X (SUC n)) x - X n x) =
     (\x. (gen_doob_compensator p FF X n x + gen_cond_exp p (FF n) (X (SUC n)) x) - X n x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"gen_doob_compensator (p:A prob_space) FF X n"), (← q r"gen_cond_exp (p:A prob_space) (FF (n:num)) ((X:num->A->real) (SUC n))")] INTEGRABLE_ADD) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_MESON_TAC [submartingale, filtration], REWRITE_TAC [ETA_AX] THEN ASM_MESON_TAC [submartingale]]])

  let GEN_DOOB_COMPENSATOR_MEASURABLE_WRT ← prove
    r"!p:A prob_space FF (X:num->A->real) n.
    submartingale p FF X
    ==> measurable_wrt p (FF n) (gen_doob_compensator p FF X n)"
    (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL [SUBGOAL_THEN (← q r"gen_doob_compensator (p:A prob_space) FF X 0 = (\x:A. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, gen_doob_compensator], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_MESON_TAC [submartingale, filtration], SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF n) (gen_doob_compensator p FF X n)") ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") ASSUME_TAC THENL [MATCH_MP_TAC FILTRATION_MONO THEN EXISTS_TAC (← q r"p:A prob_space") THEN ASM_REWRITE_TAC [LE, LE_REFL], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF (SUC n)) (gen_doob_compensator p FF X n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) (FF n) (gen_doob_compensator p FF X n)") THEN UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") THEN REWRITE_TAC [measurable_wrt, SUBSET] THEN MESON_TAC [], ALL_TAC] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM ETA_AX)] THEN REWRITE_TAC [gen_doob_compensator] THEN SUBGOAL_THEN (← q r"(\x:A. gen_doob_compensator (p:A prob_space) FF X n x +
       gen_cond_exp p (FF n) (X (SUC n)) x - X n x) =
     (\x. (gen_doob_compensator p FF X n x + gen_cond_exp p (FF n) (X (SUC n)) x) - X n x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) ((X:num->A->real) (SUC n))") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF (SUC n)) (gen_cond_exp p (FF n) (X (SUC n)))") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) n)
       (gen_cond_exp p (FF n) ((X:num->A->real) (SUC n)))") MP_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") THEN REWRITE_TAC [measurable_wrt, SUBSET] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) (FF (SUC n)) ((X:num->A->real) n)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((X:num->A->real) n)") MP_TAC THENL [ASM_MESON_TAC [submartingale, adapted], ALL_TAC] THEN UNDISCH_TAC (← q r"(FF:num->(A->bool)->bool) n SUBSET FF (SUC n)") THEN REWRITE_TAC [measurable_wrt, SUBSET] THEN MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) (SUC n)"), (← q r"\x:A. gen_doob_compensator (p:A prob_space) FF X n x + gen_cond_exp p (FF n) (X (SUC n)) x"), (← q r"(X:num->A->real) n")] MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) (SUC n)"), (← q r"gen_doob_compensator (p:A prob_space) FF X n"), (← q r"gen_cond_exp (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((X:num->A->real) (SUC n))")] MEASURABLE_WRT_ADD) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let GEN_DOOB_COMPENSATOR_GEN_PREDICTABLE ← prove
    r"!p:A prob_space FF (X:num->A->real).
    submartingale p FF X
    ==> gen_predictable p FF (gen_doob_compensator p FF X)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [gen_predictable] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"gen_doob_compensator (p:A prob_space) FF X 0 = (\x:A. &0)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, gen_doob_compensator], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_MESON_TAC [submartingale, filtration], GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM ETA_AX)] THEN REWRITE_TAC [gen_doob_compensator] THEN SUBGOAL_THEN (← q r"(\x:A. gen_doob_compensator (p:A prob_space) FF X n x +
       gen_cond_exp p (FF n) (X (SUC n)) x - X n x) =
     (\x. (gen_doob_compensator p FF X n x + gen_cond_exp p (FF n) (X (SUC n)) x) - X n x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale, filtration], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"\x:A. gen_doob_compensator (p:A prob_space) FF X n x + gen_cond_exp p (FF n) (X (SUC n)) x"), (← q r"(X:num->A->real) n")] MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"gen_doob_compensator (p:A prob_space) FF X n"), (← q r"gen_cond_exp (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((X:num->A->real) (SUC n))")] MEASURABLE_WRT_ADD) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_SIMP_TAC [GEN_DOOB_COMPENSATOR_MEASURABLE_WRT], MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [submartingale]], ASM_MESON_TAC [submartingale, adapted]]])

  let GEN_DOOB_COMPENSATOR_AE_INCREASING ← prove
    r"!p:A prob_space FF (X:num->A->real) n.
    submartingale p FF X
    ==> almost_surely p
          {x | gen_doob_compensator p FF X n x <=
               gen_doob_compensator p FF X (SUC n) x}"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [gen_doob_compensator] THEN SUBGOAL_THEN (← q r"{x:A | gen_doob_compensator (p:A prob_space) FF X n x <=
            gen_doob_compensator p FF X n x +
            gen_cond_exp p (FF n) (X (SUC n)) x - X n x} =
     {x | (X:num->A->real) n x <= gen_cond_exp p (FF n) (X (SUC n)) x}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ASM_SIMP_TAC [SUBMARTINGALE_GEN_COND_EXP_GE]])

  let GEN_DOOB_COMPENSATOR_MARTINGALE ← prove
    r"!p:A prob_space FF (X:num->A->real).
    submartingale p FF X
    ==> martingale p FF (\n x. X n x - gen_doob_compensator p FF X n x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [martingale] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) FF X") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [ASM_MESON_TAC [submartingale], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [adapted] THEN GEN_TAC THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"(X:num->A->real) n"), (← q r"gen_doob_compensator (p:A prob_space) FF X n")] MEASURABLE_WRT_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM_MESON_TAC [adapted], ASM_SIMP_TAC [GEN_DOOB_COMPENSATOR_MEASURABLE_WRT]], GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"gen_doob_compensator (p:A prob_space) FF X n")] INTEGRABLE_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [GEN_DOOB_COMPENSATOR_INTEGRABLE], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==>
     (X (SUC n) x - gen_doob_compensator (p:A prob_space) FF X (SUC n) x) * indicator_fn a x =
     (X n x - gen_doob_compensator p FF X n x) * indicator_fn (a:A->bool) x +
     (X (SUC n) x - gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) x) * indicator_fn a x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [gen_doob_compensator] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [filtration, sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space) ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. ((X:num->A->real) n x - gen_doob_compensator p FF X n x) * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) n"), (← q r"gen_doob_compensator (p:A prob_space) FF X n")] INTEGRABLE_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [GEN_DOOB_COMPENSATOR_INTEGRABLE], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. ((X:num->A->real) (SUC n) x - gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) x) * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(X:num->A->real) (SUC n)"), (← q r"gen_cond_exp (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((X:num->A->real) (SUC n))")] INTEGRABLE_SUB) THEN REWRITE_TAC [ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
       (\x. (X (SUC n) x - gen_doob_compensator p FF X (SUC n) x) * indicator_fn (a:A->bool) x) =
      expectation p
       (\x. (X n x - gen_doob_compensator p FF X n x) * indicator_fn a x +
            (X (SUC n) x - gen_cond_exp p (FF n) (X (SUC n)) x) * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. ((X:num->A->real) n x - gen_doob_compensator (p:A prob_space) FF X n x) * indicator_fn (a:A->bool) x"), (← q r"\x:A. ((X:num->A->real) (SUC n) x - gen_cond_exp (p:A prob_space) ((FF:num->(A->bool)->bool) n) (X (SUC n)) x) * indicator_fn (a:A->bool) x")] EXPECTATION_ADD) THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
       (\x:A. ((X:num->A->real) (SUC n) x - gen_cond_exp p ((FF:num->(A->bool)->bool) n) (X (SUC n)) x) *
              indicator_fn (a:A->bool) x) = &0") (fun th => REWRITE_TAC [th] THEN REAL_ARITH_TAC) THEN SUBGOAL_THEN (← q r"(\x:A. ((X:num->A->real) (SUC n) x - gen_cond_exp (p:A prob_space) ((FF:num->(A->bool)->bool) n) (X (SUC n)) x) *
             indicator_fn (a:A->bool) x) =
      (\x. X (SUC n) x * indicator_fn a x - gen_cond_exp p (FF n) (X (SUC n)) x * indicator_fn a x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. gen_cond_exp p ((FF:num->(A->bool)->bool) n) ((X:num->A->real) (SUC n)) x * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:num->A->real) (SUC n) x * indicator_fn (a:A->bool) x"), (← q r"\x:A. gen_cond_exp (p:A prob_space) ((FF:num->(A->bool)->bool) n) ((X:num->A->real) (SUC n)) x * indicator_fn (a:A->bool) x")] EXPECTATION_SUB) THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"(X:num->A->real) (SUC n)"), (← q r"a:A->bool")] GEN_COND_EXP_CONDITIONING) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC])

  -- @@RETURN BEGIN
  return { OPTIONAL_STOPPING_UI, SUBMARTINGALE_OPTIONAL_STOPPING_UI,
           SUPERMARTINGALE_OPTIONAL_STOPPING_UI, gen_predictable, gen_doob_compensator,
           SUBMARTINGALE_GEN_COND_EXP_GE, GEN_DOOB_COMPENSATOR_INTEGRABLE,
           GEN_DOOB_COMPENSATOR_MEASURABLE_WRT, GEN_DOOB_COMPENSATOR_GEN_PREDICTABLE,
           GEN_DOOB_COMPENSATOR_AE_INCREASING, GEN_DOOB_COMPENSATOR_MARTINGALE }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 12329 to 12976             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence19 where
  -- @@FIELDS
  GEN_DOOB_DECOMPOSITION : thm
  SUPERMARTINGALE_NEG_SUBMARTINGALE : thm
  MARTINGALE_NEG : thm
  GEN_DOOB_DECOMPOSITION_SUPER : thm
  INDICATOR_SUM_SUBMARTINGALE : thm
  TELESCOPING_STEP : thm
  TELESCOPING_SUM_BOUND : thm
  TELESCOPING_SUM_BOUND_SIMPLE : thm
  SUMMATION_BY_PARTS : thm
  INDICATOR_SUM_BOUNDED : thm
  LIMSUP_EVENTS_IFF_SUM_UNBOUNDED : thm
  TELESCOPING_VARIANCE_BOUND : thm
  TELESCOPING_VARIANCE_BOUND_SIMPLE : thm
  INDICATOR_SUM_COND_EXP_STEP : thm
  INDICATOR_SUM_COMPENSATOR_IDENTITY : thm
  KRONECKER_RESCALED : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence19 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence11 : MartingaleConvergence11) (BMartingaleConvergence13 : MartingaleConvergence13) (BMartingaleConvergence18 : MartingaleConvergence18) :
    ExceptT String IO MartingaleConvergence19 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        INDUCT_TAC, NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, .. } := D
  let { ADD_CLAUSES, ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER,
        ALMOST_SURELY_SUBSET, BETA_THM, COND_ID, DISJOINT, ETA_AX, EXPECTATION_MONO,
        EXPECTATION_NEG_INTEGRABLE, EXTENSION, FINITE_NUMSEG, FUN_EQ_THM, GE, IN,
        INTEGRABLE_ADD, INTEGRABLE_INDICATOR, INTEGRABLE_MUL_INDICATOR_FN,
        INTEGRABLE_NEG, INTEGRABLE_SUM, IN_DIFF, IN_ELIM_THM, IN_INTER, IN_INTERS,
        IN_NUMSEG, IN_UNION, IN_UNIV, KRONECKER_LEMMA, LE_0, LE_REFL, .. } := D.core1
  let { LIMSUP_EVENTS_ALT, NOT_IN_EMPTY, REAL_ADD_LID, REAL_ADD_RDISTRIB, REAL_ADD_RID, .. } := D.core2
  let { REAL_INV_1, REAL_INV_LE_1, REAL_INV_MUL, REAL_LE_INV, REAL_LE_INV2,
        REAL_LE_LMUL, REAL_LE_NEG2, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS,
        REAL_LT_MUL, REAL_MUL_LNEG, REAL_MUL_RID, REAL_NEG_0, REAL_OF_NUM_ADD,
        REAL_OF_NUM_LE, REAL_OF_NUM_SUB, REAL_OF_NUM_SUC, REAL_POW_2, REAL_SUB_RZERO, .. } := D.core3
  let { SUBSET, SUB_0, SUB_SIGMA_ALGEBRA_IN_EVENTS, SUM_ADD_SPLIT, SUM_CLAUSES_NUMSEG,
        SUM_CONST_NUMSEG, SUM_EQ_0_NUMSEG, SUM_LE_NUMSEG, SUM_POS_LE_NUMSEG,
        SUM_SING_NUMSEG, SUM_SUBSET_SIMPLE, SUM_UNION, adapted, filtration,
        indicator_fn, martingale, real_div, submartingale, supermartingale, .. } := D.core4
  let { MEASURABLE_WRT_NEG, .. } := BMartingaleConvergence09
  let { GEN_COND_EXP_ADD, .. } := BMartingaleConvergence11
  let { GEN_COND_EXP_SELF, MEASURABLE_WRT_INDICATOR, MEASURABLE_WRT_SUM, .. } := BMartingaleConvergence13
  let { GEN_DOOB_COMPENSATOR_AE_INCREASING, GEN_DOOB_COMPENSATOR_GEN_PREDICTABLE,
        GEN_DOOB_COMPENSATOR_MARTINGALE, gen_doob_compensator, gen_predictable, .. } := BMartingaleConvergence18
  -- @@SCOPE END

  let GEN_DOOB_DECOMPOSITION ← prove
    r"!p:A prob_space FF (X:num->A->real).
    submartingale p FF X
    ==> ?M A. martingale p FF M /\
              gen_predictable p FF A /\
              (!x:A. A 0 x = &0) /\
              (!n. almost_surely p {x | A n x <= A (SUC n) x}) /\
              (!n x. X n x = M n x + A n x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC (← q r"\n (x:A). X n x - gen_doob_compensator (p:A prob_space) FF X n x") THEN EXISTS_TAC (← q r"gen_doob_compensator (p:A prob_space) FF X") THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC THENL [ASM_SIMP_TAC [GEN_DOOB_COMPENSATOR_MARTINGALE], ASM_SIMP_TAC [GEN_DOOB_COMPENSATOR_GEN_PREDICTABLE], REWRITE_TAC [gen_doob_compensator], ASM_SIMP_TAC [GEN_DOOB_COMPENSATOR_AE_INCREASING], REPEAT GEN_TAC THEN REAL_ARITH_TAC])

  let SUPERMARTINGALE_NEG_SUBMARTINGALE ← prove
    r"!p:A prob_space FF X.
     supermartingale p FF X
     ==> submartingale p FF (\n x. --((X:num->A->real) n x))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [supermartingale, submartingale] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [adapted] THEN GEN_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_NEG THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN SIMP_TAC [], UNDISCH_TAC (← q r"adapted (p:A prob_space) FF X") THEN REWRITE_TAC [adapted] THEN SIMP_TAC [ETA_AX]], GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_NEG THEN ASM_REWRITE_TAC [ETA_AX], REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_MUL_LNEG] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable (p:A prob_space) (\x:A. (X:num->A->real) k x * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_NEG_INTEGRABLE] THEN REWRITE_TAC [REAL_LE_NEG2] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let MARTINGALE_NEG ← prove
    r"!p:A prob_space FF X.
     martingale p FF X
     ==> martingale p FF (\n x. --((X:num->A->real) n x))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [martingale] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [adapted] THEN GEN_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_NEG THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN SIMP_TAC [], UNDISCH_TAC (← q r"adapted (p:A prob_space) FF X") THEN REWRITE_TAC [adapted] THEN SIMP_TAC [ETA_AX]], GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_NEG THEN ASM_REWRITE_TAC [ETA_AX], REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_MUL_LNEG] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable (p:A prob_space) (\x:A. (X:num->A->real) k x * indicator_fn (a:A->bool) x)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN ASM_SIMP_TAC [EXPECTATION_NEG_INTEGRABLE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []])

  let GEN_DOOB_DECOMPOSITION_SUPER ← prove
    r"!p:A prob_space FF (X:num->A->real).
    supermartingale p FF X
    ==> ?M A. martingale p FF M /\
              gen_predictable p FF A /\
              (!x:A. A 0 x = &0) /\
              (!n. almost_surely p {x | A (SUC n) x <= A n x}) /\
              (!n x. X n x = M n x + A n x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"submartingale (p:A prob_space) FF (\n x. --((X:num->A->real) n x))") (MP_TAC o (MATCH_MP GEN_DOOB_DECOMPOSITION)) THENL [MATCH_MP_TAC SUPERMARTINGALE_NEG_SUBMARTINGALE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"M':num->A->real") (X_CHOOSE_THEN (← q r"A':num->A->real") STRIP_ASSUME_TAC)) THEN EXISTS_TAC (← q r"\n (x:A). --((M':num->A->real) n x)") THEN EXISTS_TAC (← q r"\n (x:A). --((A':num->A->real) n x)") THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC MARTINGALE_NEG THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"gen_predictable (p:A prob_space) FF (A':num->A->real)") THEN REWRITE_TAC [gen_predictable] THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) FF") ASSUME_TAC THENL [ASM_MESON_TAC [supermartingale], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_NEG THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ASM_REWRITE_TAC [ETA_AX]], GEN_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_NEG THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ASM_REWRITE_TAC [ETA_AX]]], ASM_REWRITE_TAC [REAL_NEG_0], GEN_TAC THEN SUBGOAL_THEN (← q r"{x:A | --(A':num->A->real) (SUC n) x <= --A' n x} =
     {x | A' n x <= A' (SUC n) x}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ASM_REWRITE_TAC []], REPEAT GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"n:num"), (← q r"x:A")])) THEN REAL_ARITH_TAC])

  let INDICATOR_SUM_SUBMARTINGALE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= y ==> x <= x + y")
    prove
      r"!p:A prob_space FF (B:num->A->bool).
       filtration p FF /\
       (!n. B n IN prob_events p) /\
       (!n. B n SUBSET prob_carrier p) /\
       (!n. B n IN FF n)
       ==> submartingale p FF (\n x. sum(0..n) (\k. indicator_fn (B k) x))"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [submartingale] THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [adapted] THEN X_GEN_TAC (← q r"n:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"\k (x:A). indicator_fn ((B:num->A->bool) k) x"), (← q r"n:num")] MEASURABLE_WRT_SUM) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:A. indicator_fn ((B:num->A->bool) k) x) =
                     indicator_fn (B k)") SUBST1_TAC THENL [REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_INDICATOR THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) k SUBSET FF n") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REWRITE_TAC [SUBSET] THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]]], X_GEN_TAC (← q r"n:num") THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k. indicator_fn ((B:num->A->bool) k)"), (← q r"n:num")] INTEGRABLE_SUM) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. sum(0..SUC n) (\k. indicator_fn ((B:num->A->bool) k) x) =
              sum(0..n) (\k. indicator_fn (B k) x) + indicator_fn (B (SUC n)) x") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0], ALL_TAC] THEN REWRITE_TAC [REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC EXPECTATION_MONO THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k. indicator_fn ((B:num->A->bool) k)"), (← q r"n:num")] INTEGRABLE_SUM) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\k. indicator_fn ((B:num->A->bool) k)"), (← q r"n:num")] INTEGRABLE_SUM) THEN CONV_TAC (DEPTH_CONV BETA_CONV) THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"indicator_fn ((B:num->A->bool) (SUC n))"), (← q r"a:A->bool")] INTEGRABLE_MUL_INDICATOR_FN) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC []], REPEAT STRIP_TAC THEN MATCH_MP_TAC r1 THEN REWRITE_TAC [indicator_fn] THEN REPEAT COND_CASES_TAC THEN REAL_ARITH_TAC]])

  let TELESCOPING_STEP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"~(a = &0) /\ ~(b = &0) ==> inv a - inv b = (b - a) / (a * b)")
    prove
      r"!h c:real. &0 <= h /\ &0 <= c
      ==> h / (&1 + c + h) pow 2 <= inv(&1 + c) - inv(&1 + c + h)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < &1 + c /\ &0 < &1 + c + h") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&1 + c = &0) /\ ~(&1 + c + h = &0)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"inv(&1 + c) - inv(&1 + c + h) =
                   h / ((&1 + c) * (&1 + c + h))") SUBST1_TAC THENL [ASM_SIMP_TAC [r1] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]])

  let TELESCOPING_SUM_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"k <= n ==> k <= SUC n")
    prove
      r"!c:num->real n.
       c(0) = &0 /\ (!k. k <= n ==> &0 <= c(SUC k) - c(k))
       ==> sum(0..n) (\k. (c(SUC k) - c(k)) / (&1 + c(SUC k)) pow 2)
           <= &1 - inv(&1 + c(SUC n))"
      (GEN_TAC THEN INDUCT_TAC THENL [STRIP_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC [REAL_SUB_RZERO] THEN SUBGOAL_THEN (← q r"&0 <= (c:num->real) 1") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN REWRITE_TAC [LE_REFL] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC TELESCOPING_STEP THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"(c:num->real) 1"), (← q r"&0")])) THEN ASM_REWRITE_TAC [REAL_LE_REFL, REAL_ADD_RID, REAL_ADD_LID, REAL_INV_1], STRIP_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN SUBGOAL_THEN (← q r"!j:num. j <= SUC n ==> &0 <= (c:num->real) j") ASSUME_TAC THENL [INDUCT_TAC THENL [DISCH_TAC THEN ASM_REWRITE_TAC [REAL_LE_REFL], DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 <= (c:num->real)(SUC j) - c j") MP_TAC THENL [FIRST_ASSUM (MP_TAC o (SPEC (← q r"j:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, SIMP_TAC []], SUBGOAL_THEN (← q r"&0 <= (c:num->real) j") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, REAL_ARITH_TAC]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (0..n) (\k. ((c:num->real) (SUC k) - c k) /
                    (&1 + c (SUC k)) pow 2) <= &1 - inv(&1 + c(SUC n))") ASSUME_TAC THENL [FIRST_X_ASSUM (fun th => MATCH_MP_TAC th) THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN ASM_MESON_TAC [r1], ALL_TAC] THEN SUBGOAL_THEN (← q r"((c:num->real) (SUC (SUC n)) - c (SUC n)) /
                    (&1 + c (SUC (SUC n))) pow 2 <=
                    inv(&1 + c(SUC n)) - inv(&1 + c(SUC(SUC n)))") ASSUME_TAC THENL [MP_TAC TELESCOPING_STEP THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"(c:num->real)(SUC(SUC n)) - c(SUC n)"), (← q r"(c:num->real)(SUC n)")])) THEN ANTS_TAC THENL [ASM_MESON_TAC [LE_REFL], SUBGOAL_THEN (← q r"&1 + (c:num->real)(SUC n) + (c(SUC(SUC n)) - c(SUC n)) =
                      &1 + c(SUC(SUC n))") (fun th => REWRITE_TAC [th]) THEN REAL_ARITH_TAC], ALL_TAC] THEN ASM_REAL_ARITH_TAC])

  let TELESCOPING_SUM_BOUND_SIMPLE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= c ==> &0 <= &1 + c")
    let r2 ← REAL_ARITH (← q r"&0 <= x ==> &1 - x <= &1")
    prove
      r"!c:num->real n.
       c(0) = &0 /\ (!k. k <= n ==> &0 <= c(SUC k) - c(k))
       ==> sum(0..n) (\k. (c(SUC k) - c(k)) / (&1 + c(SUC k)) pow 2) <= &1"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 - inv(&1 + (c:num->real)(SUC n))") THEN CONJ_TAC THENL [MATCH_MP_TAC TELESCOPING_SUM_BOUND THEN ASM_REWRITE_TAC [], MATCH_MP_TAC r2 THEN MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC r1 THEN SUBGOAL_THEN (← q r"!j:num. j <= SUC n ==> &0 <= (c:num->real) j") MP_TAC THENL [INDUCT_TAC THENL [DISCH_TAC THEN ASM_REWRITE_TAC [REAL_LE_REFL], DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(c:num->real) j") THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"j:num"))) THEN ANTS_TAC THENL [ASM_ARITH_TAC, REAL_ARITH_TAC]]], DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN REWRITE_TAC [LE_REFL]]])

  let SUMMATION_BY_PARTS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"0 <= SUC n")
    let r2 ← ARITH_RULE (← q r"0 <= SUC(SUC n)")
    let r3 ← ARITH_RULE (← q r"0 <= SUC 0")
    prove
      r"!a b n. sum (0..SUC n) (\k. a k * b k) =
             sum (0..SUC n) a * b (SUC n) +
             sum (0..n) (\k. sum (0..k) a * (b k - b (SUC k)))"
      (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL [REWRITE_TAC [SUM_CLAUSES_NUMSEG, r3, LE_0] THEN REAL_ARITH_TAC, REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0, r2] THEN FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0, r1] THEN ABBREV_TAC (← q r"s1 = sum (0..n) (\k. (a:num->real) k * (b:num->real) k)") THEN ABBREV_TAC (← q r"s2 = sum (0..n) (a:num->real)") THEN ABBREV_TAC (← q r"t1 = sum (0..n) (\k. sum (0..k) (a:num->real) *
                      ((b:num->real) k - b (SUC k)))") THEN REAL_ARITH_TAC])

  let INDICATOR_SUM_BOUNDED ← prove
    r"!(B:num->A->bool) x n. sum (0..n) (\k. indicator_fn (B k) x) <= &n + &1"
    (REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum (0..n) (\k. &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0, ADD_CLAUSES] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD)] THEN REAL_ARITH_TAC])

  let LIMSUP_EVENTS_IFF_SUM_UNBOUNDED ← prove
    r"!(B:num->A->bool) (x:A). x IN limsup_events B <=>
     (!M. ?N. &M <= sum (0..N) (\k. indicator_fn (B k) x))"
    (REPEAT GEN_TAC THEN REWRITE_TAC [LIMSUP_EVENTS_ALT, IN_ELIM_THM] THEN EQ_TAC THENL [DISCH_TAC THEN INDUCT_TAC THENL [EXISTS_TAC (← q r"0") THEN REWRITE_TAC [SUM_SING_NUMSEG, indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, FIRST_X_ASSUM (X_CHOOSE_TAC (← q r"N0:num")) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N0 + 1"))) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"n:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum (0..N0) (\k. indicator_fn ((B:num->A->bool) k) (x:A)) +
                indicator_fn (B n) x") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"indicator_fn ((B:num->A->bool) n) (x:A) = &1") SUBST1_TAC THENL [ASM_REWRITE_TAC [indicator_fn, COND_ID], ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN ASM_REAL_ARITH_TAC, SUBGOAL_THEN (← q r"sum (0..N0) (\k. indicator_fn ((B:num->A->bool) k) (x:A)) +
                   indicator_fn (B n) x =
                   sum (0..N0) (\k. indicator_fn (B k) x) +
                   sum (n..n) (\k. indicator_fn (B k) x)") SUBST1_TAC THENL [AP_TERM_TAC THEN REWRITE_TAC [SUM_SING_NUMSEG], ALL_TAC] THEN SUBGOAL_THEN (← q r"DISJOINT (0..N0) (n..n:num)") ASSUME_TAC THENL [REWRITE_TAC [DISJOINT, EXTENSION, NOT_IN_EMPTY, IN_INTER, IN_NUMSEG] THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (0..N0) (\k. indicator_fn ((B:num->A->bool) k) (x:A)) +
       sum (n..n) (\k. indicator_fn (B k) x) =
       sum ((0..N0) UNION (n..n)) (\k. indicator_fn (B k) x)") SUBST1_TAC THENL [MATCH_MP_TAC (← GSYM SUM_UNION) THEN ASM_REWRITE_TAC [FINITE_NUMSEG], ALL_TAC] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC [FINITE_NUMSEG] THEN CONJ_TAC THENL [REWRITE_TAC [SUBSET, IN_UNION, IN_NUMSEG] THEN ASM_ARITH_TAC, X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_DIFF, IN_NUMSEG, IN_UNION] THEN STRIP_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC]]], DISCH_TAC THEN X_GEN_TAC (← q r"m:num") THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"SUC m"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN REWRITE_TAC [GE] THEN ASM_CASES_TAC (← q r"?n:num. m <= n /\ x IN (B:num->A->bool) n") THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. m <= k ==> indicator_fn ((B:num->A->bool) k) (x:A) = &0") ASSUME_TAC THENL [X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [FIRST_X_ASSUM (MP_TAC o (checkM (fun th => (do let z5 ← (pure "~"); let z4 ← (do pure (Prod.fst (← (do let z1 ← (do pure (Prod.fst (← (do let z2 ← (do let z3 ← (pure th); pure (concl z3)); pure (strip_comb z2))))); liftExcept (dest_const z1))))); pure (z4 == z5))))) THEN REWRITE_TAC [] THEN ASM_MESON_TAC [], REFL_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (0..N) (\k. indicator_fn ((B:num->A->bool) k) (x:A)) <= &m") MP_TAC THENL [ALL_TAC, UNDISCH_TAC (← q r"&(SUC m) <= sum (0..N) (\k. indicator_fn ((B:num->A->bool) k) (x:A))") THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_SUC)] THEN REAL_ARITH_TAC] THEN ASM_CASES_TAC (← q r"N < m:num") THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N + &1") THEN REWRITE_TAC [INDICATOR_SUM_BOUNDED] THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD), (← GSYM REAL_OF_NUM_LE)] THEN ASM_REWRITE_TAC [REAL_OF_NUM_LE, REAL_OF_NUM_ADD] THEN ASM_ARITH_TAC, ALL_TAC] THEN ASM_CASES_TAC (← q r"m = 0") THENL [SUBGOAL_THEN (← q r"sum (0..N) (\k. indicator_fn ((B:num->A->bool) k) (x:A)) = &0") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"k:num"))) THEN ASM_ARITH_TAC, REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"?p. N = (m - 1) + p:num") MP_TAC THENL [EXISTS_TAC (← q r"N - (m - 1):num") THEN ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"p:num") SUBST_ALL_TAC) THEN SUBGOAL_THEN (← q r"sum (0..m - 1 + p) (\k. indicator_fn ((B:num->A->bool) k) (x:A)) =
     sum (0..m - 1) (\k. indicator_fn (B k) x) +
     sum (m..m - 1 + p) (\k. indicator_fn (B k) x)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"\k. indicator_fn ((B:num->A->bool) k) (x:A)"), (← q r"0"), (← q r"m - 1"), (← q r"p:num")] SUM_ADD_SPLIT) THEN ANTS_TAC THENL [ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"m - 1 + 1 = m") (fun th => REWRITE_TAC [th]) THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (m..m - 1 + p) (\k. indicator_fn ((B:num->A->bool) k) (x:A)) = &0") SUBST1_TAC THENL [MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN BETA_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_ADD_RID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&(m - 1) + &1") THEN REWRITE_TAC [INDICATOR_SUM_BOUNDED] THEN SUBGOAL_THEN (← q r"1 <= m") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [(← GSYM REAL_OF_NUM_SUB)] THEN REAL_ARITH_TAC])

  let TELESCOPING_VARIANCE_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a - b + c <= a - d <=> c <= b - d")
    let r5 ← ARITH_RULE (← q r"0 <= SUC n")
    prove
      r"!v n. (!k. &0 <= v k) ==>
           sum (0..n) (\k. v k / (&1 + sum (0..k) v) pow 2)
           <= &1 - inv(&1 + sum (0..n) v)"
      (GEN_TAC THEN INDUCT_TAC THENL [DISCH_TAC THEN REWRITE_TAC [SUM_SING_NUMSEG] THEN FIRST_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN SPEC_TAC ((← q r"(v:num->real) 0"), (← q r"a:real")) THEN GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(&1 + a = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"a / (&1 + a)") THEN CONJ_TAC THENL [REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_POW_2, REAL_INV_MUL] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_RID)] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REAL_ARITH_TAC], UNDISCH_TAC (← q r"~(&1 + a = &0)") THEN CONV_TAC REAL_FIELD], DISCH_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r5] THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z2 => (do let z3 ← (do let z4 ← (pure z2); pure (concl z4)); pure (is_imp z3))))) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ABBREV_TAC (← q r"V = sum (0..n) (v:num->real)") THEN ABBREV_TAC (← q r"u = (v:num->real) (SUC n)") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(&1 - inv(&1 + V)) + u / (&1 + V + u) pow 2") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= V") ASSUME_TAC THENL [EXPAND_TAC "V" THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= u") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&1 + V = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(&1 + V + u = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [r1] THEN SUBGOAL_THEN (← q r"inv(&1 + V) - inv(&1 + V + u) = u / ((&1 + V) * (&1 + V + u))") SUBST1_TAC THENL [UNDISCH_TAC (← q r"~(&1 + V = &0)") THEN UNDISCH_TAC (← q r"~(&1 + V + u = &0)") THEN CONV_TAC REAL_FIELD, ALL_TAC] THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC, REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]])

  let TELESCOPING_VARIANCE_BOUND_SIMPLE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> &1 - x <= &1")
    prove
      r"!v n. (!k. &0 <= v k) ==>
           sum (0..n) (\k. v k / (&1 + sum (0..k) v) pow 2) <= &1"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 - inv(&1 + sum (0..n) (v:num->real))") THEN ASM_SIMP_TAC [TELESCOPING_VARIANCE_BOUND] THEN SUBGOAL_THEN (← q r"&0 <= sum (0..n) (v:num->real)") MP_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC)

  let INDICATOR_SUM_COND_EXP_STEP ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"0 <= SUC n")
    prove
      r"!p FF (B:num->A->bool) n.
         filtration p FF /\ (!n. B n IN prob_events p) /\
         (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
         ==> almost_surely p
             {x | gen_cond_exp p (FF n)
                    (\y. sum (0..SUC n) (\k. indicator_fn (B k) y)) x -
                  sum (0..n) (\k. indicator_fn (B k) x) =
                  gen_cond_exp p (FF n)
                    (\y. indicator_fn (B (SUC n)) y) x}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\y:A. sum (0..SUC n) (\k. indicator_fn (B k) y)) =
      (\y. sum (0..n) (\k. indicator_fn ((B:num->A->bool) k) y) +
           indicator_fn (B (SUC n)) y)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, SUM_CLAUSES_NUMSEG, r1] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. integrable p (\y:A. indicator_fn ((B:num->A->bool) k) y)") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p
        (\y:A. sum (0..n) (\k. indicator_fn ((B:num->A->bool) k) y))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUM THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
        {x:A | gen_cond_exp p ((FF:num->(A->bool)->bool) n)
             (\y. sum (0..n) (\k. indicator_fn ((B:num->A->bool) k) y) +
                  indicator_fn (B (SUC n)) y) x =
             gen_cond_exp p (FF n)
               (\y. sum (0..n) (\k. indicator_fn (B k) y)) x +
             gen_cond_exp p (FF n)
               (\y. indicator_fn (B (SUC n)) y) x}") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"\y:A. sum (0..n) (\k. indicator_fn ((B:num->A->bool) k) y)"), (← q r"\y:A. indicator_fn ((B:num->A->bool) (SUC n)) y")] GEN_COND_EXP_ADD) THEN REWRITE_TAC [BETA_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) n)
       (\y:A. sum (0..n) (\k. indicator_fn ((B:num->A->bool) k) y))") ASSUME_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUM THEN ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_INDICATOR THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(B:num->A->bool) k IN FF k") MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(FF:num->(A->bool)->bool) k SUBSET FF n") MP_TAC THENL [FIRST_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN SIMP_TAC [SUBSET, IN] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"k:num"), (← q r"n:num")])) THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [SUBSET, IN]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) n"), (← q r"\y:A. sum (0..n) (\k. indicator_fn ((B:num->A->bool) k) y)")] GEN_COND_EXP_SELF) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") ALMOST_SURELY_SUBSET) THEN EXISTS_TAC (← q r"{x:A | gen_cond_exp p ((FF:num->(A->bool)->bool) n)
      (\y. sum (0..n) (\k. indicator_fn ((B:num->A->bool) k) y) +
           indicator_fn (B (SUC n)) y) x =
      gen_cond_exp p (FF n)
        (\y. sum (0..n) (\k. indicator_fn (B k) y)) x +
      gen_cond_exp p (FF n) (\y. indicator_fn (B (SUC n)) y) x} INTER
     {x:A | gen_cond_exp p (FF n)
        (\y. sum (0..n) (\k. indicator_fn (B k) y)) x =
      sum (0..n) (\k. indicator_fn (B k) x)}") THEN CONJ_TAC THENL [MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_INTER, IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC)

  let INDICATOR_SUM_COMPENSATOR_IDENTITY ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"0 <= SUC n")
    let r2 ← ARITH_RULE (← q r"0 <= SUC 0")
    prove
      r"!p FF (B:num->A->bool).
       filtration p FF /\ (!n. B n IN prob_events p) /\
       (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
       ==> almost_surely p
         {x | !n. gen_doob_compensator p FF
               (\n x. sum (0..n) (\k. indicator_fn (B k) x)) (SUC n) x =
              sum (0..n) (\k. gen_cond_exp p (FF k)
                               (\y. indicator_fn (B (SUC k)) y) x)}"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"p:A prob_space") ALMOST_SURELY_SUBSET) THEN EXISTS_TAC (← q r"INTERS
      {({x:A | gen_cond_exp p ((FF:num->(A->bool)->bool) n)
          (\y. sum (0..SUC n) (\k. indicator_fn ((B:num->A->bool) k) y))
          x - sum (0..n) (\k. indicator_fn (B k) x) =
          gen_cond_exp p (FF n) (\y. indicator_fn (B (SUC n)) y) x})
       | n IN (:num)}") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | gen_cond_exp p ((FF:num->(A->bool)->bool) n)
          (\y. sum (0..SUC n) (\k. indicator_fn ((B:num->A->bool) k) y))
          x - sum (0..n) (\k. indicator_fn (B k) x) =
          gen_cond_exp p (FF n) (\y. indicator_fn (B (SUC n)) y) x}")] ALMOST_SURELY_COUNTABLE_INTER) THEN REWRITE_TAC [BETA_THM] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN MATCH_MP_TAC INDICATOR_SUM_COND_EXP_STEP THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTERS, IN_ELIM_THM, IN_UNIV] THEN DISCH_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN SUBGOAL_THEN (← q r"!m. gen_cond_exp p ((FF:num->(A->bool)->bool) m)
          (\y. sum (0..SUC m) (\k. indicator_fn ((B:num->A->bool) k) y))
          (x:A) - sum (0..m) (\k. indicator_fn (B k) x) =
          gen_cond_exp p (FF m) (\y. indicator_fn (B (SUC m)) y) x") ASSUME_TAC THENL [X_GEN_TAC (← q r"m:num") THEN FIRST_ASSUM (MP_TAC o (SPEC (← q r"{x:A | gen_cond_exp p ((FF:num->(A->bool)->bool) m)
           (\y. sum (0..SUC m)
             (\k. indicator_fn ((B:num->A->bool) k) y))
           x - sum (0..m) (\k. indicator_fn (B k) x) =
           gen_cond_exp p (FF m)
             (\y. indicator_fn (B (SUC m)) y) x}"))) THEN ANTS_TAC THENL [EXISTS_TAC (← q r"m:num") THEN REWRITE_TAC [], REWRITE_TAC [IN_ELIM_THM]], ALL_TAC] THEN INDUCT_TAC THENL [REWRITE_TAC [gen_doob_compensator, SUM_SING_NUMSEG, REAL_ADD_LID] THEN FIRST_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r2, LE_0, SUM_SING_NUMSEG] THEN REAL_ARITH_TAC, ONCE_REWRITE_TAC [gen_doob_compensator] THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, r1] THEN FIRST_ASSUM (MP_TAC o (SPEC (← q r"SUC n"))) THEN ABBREV_TAC (← q r"E1 = gen_cond_exp p ((FF:num->(A->bool)->bool) (SUC n))
        (\y. sum (0..SUC(SUC n))
          (\k. indicator_fn ((B:num->A->bool) k) y)) (x:A)") THEN ABBREV_TAC (← q r"S1 = sum (0..SUC n)
        (\k. indicator_fn ((B:num->A->bool) k) (x:A))") THEN ABBREV_TAC (← q r"C1 = gen_cond_exp p ((FF:num->(A->bool)->bool) (SUC n))
        (\y. indicator_fn ((B:num->A->bool) (SUC(SUC n))) y) (x:A)") THEN ABBREV_TAC (← q r"D1 = sum (0..n)
        (\k. gen_cond_exp p ((FF:num->(A->bool)->bool) k)
          (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) (x:A))") THEN DISCH_TAC THEN ASM_REAL_ARITH_TAC]])

  let KRONECKER_RESCALED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"0 <= SUC n")
    let r2 ← ARITH_RULE (← q r"n + 1 = SUC n")
    let r3 ← REAL_ARITH (← q r"&0 < x ==> ~(x = &0)")
    prove
      r"!a v. (!k. &0 <= v k) /\
           real_summable (from 0) a /\
           (!M. ?N. !n. N <= n ==> M <= &1 + sum(0..n) v)
           ==> ((\n. inv(&1 + sum(0..n) v) *
                     sum(0..n) (\k. a k * (&1 + sum(0..k) v)))
                ---> &0) sequentially"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!n. &0 < &1 + sum(0..n) (v:num->real)") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"&0 <= sum(0..n) (v:num->real)") MP_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. ~(&1 + sum(0..n) (v:num->real) = &0)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC r3 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\k. (a:num->real) k * (&1 + sum(0..k) (v:num->real))"), (← q r"\n. &1 + sum(0..n) (v:num->real)")] KRONECKER_LEMMA) THEN REWRITE_TAC [BETA_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [GEN_TAC THEN REWRITE_TAC [r2, SUM_CLAUSES_NUMSEG, r1] THEN MP_TAC (← SPEC (← q r"SUC n") (← ASSUME (← q r"!k. &0 <= (v:num->real) k"))) THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"(\k. (a k * (&1 + sum (0..k) (v:num->real))) /
            (&1 + sum (0..k) v)) = a") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN SUBGOAL_THEN (← q r"~(&1 + sum(0..x) (v:num->real) = &0)") MP_TAC THENL [ASM_REWRITE_TAC [], CONV_TAC REAL_FIELD], ASM_REWRITE_TAC []]])

  -- @@RETURN BEGIN
  return { GEN_DOOB_DECOMPOSITION, SUPERMARTINGALE_NEG_SUBMARTINGALE, MARTINGALE_NEG,
           GEN_DOOB_DECOMPOSITION_SUPER, INDICATOR_SUM_SUBMARTINGALE, TELESCOPING_STEP,
           TELESCOPING_SUM_BOUND, TELESCOPING_SUM_BOUND_SIMPLE, SUMMATION_BY_PARTS,
           INDICATOR_SUM_BOUNDED, LIMSUP_EVENTS_IFF_SUM_UNBOUNDED,
           TELESCOPING_VARIANCE_BOUND, TELESCOPING_VARIANCE_BOUND_SIMPLE,
           INDICATOR_SUM_COND_EXP_STEP, INDICATOR_SUM_COMPENSATOR_IDENTITY,
           KRONECKER_RESCALED }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 13013 to 13644             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence20 where
  -- @@FIELDS
  ABEL_SUMMATION_CONVERGENCE : thm
  DECOMPOSITION_UNBOUNDED_IFF : thm
  MEASURABLE_WRT_POW2 : thm
  MEASURABLE_WRT_MUL : thm
  MWRT_AFFINE : thm
  INTEGRABLE_AFFINE_IND_MUL : thm
  EXP_AFFINE_DECOMP : thm
  GEN_COND_EXP_TAKE_OUT_AFFINE : thm
  INTEGRABLE_MUL_BOUNDED : thm
  GEN_COND_EXP_TAKE_OUT_SIMPLE : thm
  DYADIC_APPROX_BOUND : thm
  DYADIC_LEVEL : thm
  DYADIC_MEASURABLE : thm
  DYADIC_SIMPLE : thm
  DYADIC_CONV : thm
  DYADIC_BOUND : thm
  GEN_COND_EXP_TAKE_OUT_BOUNDED : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence20 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence12 : MartingaleConvergence12) (BMartingaleConvergence13 : MartingaleConvergence13) (BMartingaleConvergence19 : MartingaleConvergence19) :
    ExceptT String IO MartingaleConvergence20 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, REAL_RING, TAUT, .. } := D
  let { ALMOST_SURELY_CARRIER, ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER,
        ALMOST_SURELY_SUBSET, ARITH, CONVERGENT_REAL_BOUNDED_MONOTONE, ETA_AX,
        EVENTUALLY_SEQUENTIALLY, EXPECTATION_ADD, EXPECTATION_CMUL, EXTENSION,
        FINITE_IMAGE, FINITE_INTSEG, FINITE_SUBSET, FLOOR, FORALL_IN_GSPEC,
        FORALL_IN_IMAGE, FROM_INTER_NUMSEG, FUN_EQ_THM, GE, INDICATOR_FN_INTER,
        INTEGRABLE_ABS, INTEGRABLE_ADD, INTEGRABLE_CMUL, INTEGRABLE_CMUL_ALT,
        INTEGRABLE_DOMINATED, INTEGRABLE_IMP_RANDOM_VARIABLE,
        INTEGRABLE_MUL_INDICATOR_FN, IN_ELIM_THM, IN_FROM, IN_IMAGE, IN_INTER,
        IN_INTERS, IN_UNIV, LE_0, .. } := D.core1
  let { MEASURABLE_WRT_CONST, MEASURABLE_WRT_GE, MEASURABLE_WRT_IMP_RV,
        MEMBER_NOT_EMPTY, NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IN_EMPTY,
        PROB_CARRIER_NONEMPTY, PROB_INTER_IN_EVENTS, RANDOM_VARIABLE_MUL, REALLIM_ADD,
        REALLIM_CONST, REALLIM_LMUL, REALLIM_MUL, REALLIM_NULL,
        REALLIM_NULL_COMPARISON, REALLIM_POWN, REALLIM_SEQUENTIALLY, REALLIM_SUB,
        REALLIM_UNIQUE, REAL_ABS_ABS, REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_POS,
        REAL_ARCH_SIMPLE, REAL_BOUNDED_POS, .. } := D.core2
  let { REAL_CONVERGENT_IMP_BOUNDED, REAL_FLOOR_LE, REAL_INV_LE_1, REAL_INV_POW,
        REAL_LE_FLOOR, REAL_LE_INV_EQ, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL2,
        REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_RSQRT, REAL_LE_TRANS,
        REAL_LT_IMP_LE, REAL_LT_LMUL, REAL_LT_RDIV_EQ, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_RINV, REAL_MUL_SYM, REAL_NOT_LE, REAL_OF_NUM_ADD, REAL_OF_NUM_MUL,
        REAL_POW2_ABS, REAL_POW_2, REAL_POW_LE_1, REAL_POW_LT, REAL_POW_NEG,
        REAL_RSQRT_LE, REAL_SUB_RZERO, REAL_SUMMABLE_COMPARISON, SIGMA_ALGEBRA_EMPTY,
        SIGMA_ALGEBRA_INTER, .. } := D.core3
  let { SUBSET, SUB_SIGMA_ALGEBRA_IN_EVENTS, SUM_CLAUSES_NUMSEG, SUM_EQ, SUM_EQ_NUMSEG,
        SUM_LMUL, SUM_NEG, SUM_POS_LE_NUMSEG, SUM_SING_NUMSEG, TRANSITIVE_STEPWISE_LE,
        TRIVIAL_LIMIT_SEQUENTIALLY, measurable_wrt, real_abs, real_bounded, real_div,
        real_summable, real_sums, simple_rv, sub_sigma_algebra, .. } := D.core4
  let { EXP_SIMPLE_MUL_DECOMP, GEN_COND_EXP_CONDITIONING, GEN_COND_EXP_INTEGRABLE,
        GEN_COND_EXP_MEASURABLE_WRT, MEASURABLE_WRT_CMUL, MEASURABLE_WRT_LEVEL_SET,
        MEASURABLE_WRT_STRICT_LT, SIMPLE_RV_ABS_BOUNDED, .. } := BMartingaleConvergence09
  let { GEN_COND_EXP_AE_UNIQUE, MEASURABLE_WRT_ADD, MEASURABLE_WRT_SUB, .. } := BMartingaleConvergence10
  let { GEN_COND_EXP_DCT, .. } := BMartingaleConvergence12
  let { MEASURABLE_WRT_INDICATOR, .. } := BMartingaleConvergence13
  let { KRONECKER_RESCALED, SUMMATION_BY_PARTS, .. } := BMartingaleConvergence19
  -- @@SCOPE END

  let ABEL_SUMMATION_CONVERGENCE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x ==> abs x = x")
    prove
      r"!a v. (!k. &0 <= v k) /\
           (?L. ((\n. sum(0..n) a) ---> L) sequentially) /\
           (?V_inf. ((\n. sum(0..n) v) ---> V_inf) sequentially)
           ==> ?M_inf.
             ((\n. sum(0..n) (\k. a k * (&1 + sum(0..k) v))) ---> M_inf)
             sequentially"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!f:num->real l. ((\n. f(SUC n)) ---> l) sequentially
                       ==> (f ---> l) sequentially") (LABEL_TAC "SUC_LIM") THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"SUC N") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n - 1"))) THEN SUBGOAL_THEN (← q r"SUC(n - 1) = n") SUBST1_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!f:num->real l. (f ---> l) sequentially
                       ==> ((\n. f(SUC n)) ---> l) sequentially") (LABEL_TAC "LIM_SUC") THENL [REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"?C. &0 < C /\ !n. abs(sum(0..n) (a:num->real)) <= C") STRIP_ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"\n. sum(0..n) (a:num->real)"), (← q r"L:real")] REAL_CONVERGENT_IMP_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_BOUNDED_POS, FORALL_IN_IMAGE, IN_UNIV], ALL_TAC] THEN SUBGOAL_THEN (← q r"?T_inf. ((\n. sum(0..n) (\k. sum(0..k) (a:num->real) * v(SUC k)))
                ---> T_inf) sequentially") (X_CHOOSE_TAC (← q r"T_inf:real")) THENL [SUBGOAL_THEN (← q r"real_summable (from 0) (\k. sum(0..k) (a:num->real) * v(SUC k))") MP_TAC THENL [MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN EXISTS_TAC (← q r"\k. C * (v:num->real)(SUC k)") THEN CONJ_TAC THENL [REWRITE_TAC [real_summable, real_sums, FROM_INTER_NUMSEG, SUM_LMUL] THEN EXISTS_TAC (← q r"C * (V_inf - (v:num->real) 0)") THEN MATCH_MP_TAC REALLIM_LMUL THEN SUBGOAL_THEN (← q r"!n. sum(0..n) (\k. (v:num->real)(SUC k)) =
                         sum(0..SUC n) v - v 0") (fun th => REWRITE_TAC [th]) THENL [INDUCT_TAC THENL [REWRITE_TAC [SUM_SING_NUMSEG, SUM_CLAUSES_NUMSEG, LE_0] THEN REAL_ARITH_TAC, ONCE_REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN REWRITE_TAC [LE_0] THEN ASM_REWRITE_TAC [] THEN ONCE_REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN REWRITE_TAC [LE_0] THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC [REALLIM_CONST] THEN REMOVE_THEN "LIM_SUC" (MP_TAC o (SPECL [(← q r"\n. sum(0..n) (v:num->real)"), (← q r"V_inf:real")])) THEN ASM_REWRITE_TAC [], EXISTS_TAC (← q r"0") THEN REWRITE_TAC [GE, LE_0, IN_FROM] THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC [REAL_ABS_POS, r1] THEN REAL_ARITH_TAC], REWRITE_TAC [real_summable, real_sums, FROM_INTER_NUMSEG] THEN MESON_TAC []], ALL_TAC] THEN EXISTS_TAC (← q r"L * (&1 + V_inf) - T_inf") THEN REMOVE_THEN "SUC_LIM" (fun th => MATCH_MP_TAC th) THEN SUBGOAL_THEN (← q r"!n. sum(0..SUC n) (\k. (a:num->real) k * (&1 + sum(0..k) v)) =
           sum(0..SUC n) a * (&1 + sum(0..SUC n) v) -
           sum(0..n) (\k. sum(0..k) a * v(SUC k))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REWRITE_TAC [SUMMATION_BY_PARTS] THEN SUBGOAL_THEN (← q r"sum (0..n) (\k. sum(0..k) (a:num->real) *
          ((&1 + sum(0..k) v) - (&1 + sum(0..SUC k) v))) =
        --(sum(0..n) (\k. sum(0..k) a * v(SUC k)))") (fun th => REWRITE_TAC [th] THEN CONV_TAC REAL_RING) THEN REWRITE_TAC [(← GSYM SUM_NEG)] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC [] THEN ONCE_REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN REWRITE_TAC [LE_0] THEN CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REALLIM_MUL THEN CONJ_TAC THENL [REMOVE_THEN "LIM_SUC" (MP_TAC o (SPECL [(← q r"\n. sum(0..n) (a:num->real)"), (← q r"L:real")])) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC [REALLIM_CONST] THEN REMOVE_THEN "LIM_SUC" (MP_TAC o (SPECL [(← q r"\n. sum(0..n) (v:num->real)"), (← q r"V_inf:real")])) THEN ASM_REWRITE_TAC []])

  let DECOMPOSITION_UNBOUNDED_IFF ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= s ==> s <= &1 + s")
    let r2 ← REAL_ARITH (← q r"&0 <= s ==> &0 < &1 + s")
    let r3 ← REAL_ARITH (← q r"abs(v) <= Cv /\ abs(m) <= Cm /\ c + Cv + Cm + &1 <= &M1
      ==> c + v + m < &M1")
    let r4 ← REAL_ARITH (← q r"&0 <= x /\ x < M ==> abs x <= M")
    let r5 ← TAUT (← q r"(p ==> q) <=> (~q ==> ~p)")
    prove
      r"!v a c.
     (!k. &0 <= v k) /\
     (?L. ((\n. sum(0..n) a) ---> L) sequentially) /\
     &0 <= c
     ==> ((!M. ?N. &M <= c + sum(0..N) v +
                sum(0..N) (\k. a k * (&1 + sum(0..k) v)))
          <=> (!M. ?N. &M <= sum(0..N) v))"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL [ONCE_REWRITE_TAC [r5] THEN REWRITE_TAC [NOT_FORALL_THM, NOT_EXISTS_THM, REAL_NOT_LE] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M0:num")) THEN SUBGOAL_THEN (← q r"?V_inf. ((\n. sum(0..n) (v:num->real)) ---> V_inf) sequentially") (X_CHOOSE_TAC (← q r"V_inf:real")) THENL [MATCH_MP_TAC CONVERGENT_REAL_BOUNDED_MONOTONE THEN CONJ_TAC THENL [REWRITE_TAC [real_bounded, FORALL_IN_IMAGE, IN_UNIV] THEN EXISTS_TAC (← q r"&M0") THEN GEN_TAC THEN MATCH_MP_TAC r4 THEN ASM_SIMP_TAC [SUM_POS_LE_NUMSEG], DISJ1_TAC THEN GEN_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN UNDISCH_TAC (← q r"!k. &0 <= (v:num->real) k") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"?M_inf. ((\n. sum(0..n) (\k. (a:num->real) k * (&1 + sum(0..k) v)))
                  ---> M_inf) sequentially") (X_CHOOSE_TAC (← q r"M_inf:real")) THENL [MATCH_MP_TAC ABEL_SUMMATION_CONVERGENCE THEN ASM_MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"\n:num. sum(0..n) (v:num->real)"), (← q r"V_inf:real")] REAL_CONVERGENT_IMP_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_BOUNDED_POS, FORALL_IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"Cv:real") STRIP_ASSUME_TAC) THEN MP_TAC (← ISPECL [(← q r"\n:num. sum(0..n)
       (\k. (a:num->real) k * (&1 + sum(0..k) v))"), (← q r"M_inf:real")] REAL_CONVERGENT_IMP_BOUNDED) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_BOUNDED_POS, FORALL_IN_IMAGE, IN_UNIV] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"Cm:real") STRIP_ASSUME_TAC) THEN MP_TAC (← SPEC (← q r"c + Cv + Cm + &1") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M1:num")) THEN EXISTS_TAC (← q r"M1:num") THEN GEN_TAC THEN MATCH_MP_TAC r3 THEN ASM_REWRITE_TAC [], DISCH_TAC THEN SUBGOAL_THEN (← q r"real_summable (from 0) (a:num->real)") ASSUME_TAC THENL [REWRITE_TAC [real_summable, real_sums, FROM_INTER_NUMSEG, LE_0] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!m n. m <= n ==> sum(0..m) (v:num->real) <= sum(0..n) v") (LABEL_TAC "V_MONO2") THENL [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN CONJ_TAC THENL [REWRITE_TAC [REAL_LE_REFL], CONJ_TAC THENL [MESON_TAC [REAL_LE_TRANS], ALL_TAC]] THEN GEN_TAC THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN UNDISCH_TAC (← q r"!k. &0 <= (v:num->real) k") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"SUC n"))) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. &0 < &1 + sum(0..n) (v:num->real)") (LABEL_TAC "VP") THENL [GEN_TAC THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"a:num->real"), (← q r"v:num->real")] KRONECKER_RESCALED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"r:real") THEN MP_TAC (← SPEC (← q r"r:real") REAL_ARCH_SIMPLE) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M1:num")) THEN UNDISCH_TAC (← q r"!M:num. ?N:num. &M <= sum(0..N) (v:num->real)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"M1:num"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN EXISTS_TAC (← q r"N1:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..N1) (v:num->real)") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (v:num->real)") THEN CONJ_TAC THENL [USE_THEN "V_MONO2" MATCH_MP_TAC THEN ASM_REWRITE_TAC [], MATCH_MP_TAC r1 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY, REAL_SUB_RZERO] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"inv(&2)"))) THEN ANTS_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN X_GEN_TAC (← q r"M2:num") THEN UNDISCH_TAC (← q r"!M:num. ?N. &M <= sum(0..N) (v:num->real)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"2 * M2 + 1"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N2:num")) THEN ABBREV_TAC (← q r"N = N1 + N2:num") THEN EXISTS_TAC (← q r"N:num") THEN SUBGOAL_THEN (← q r"&(2 * M2 + 1) <= sum(0..N) (v:num->real)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..N2) (v:num->real)") THEN ASM_REWRITE_TAC [] THEN USE_THEN "V_MONO2" MATCH_MP_TAC THEN ASM_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"N1 <= N:num") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (fun th => tactic_of do pure (MP_TAC (← MATCH_MP th (← ASSUME (← q r"N1 <= N:num"))))) THEN USE_THEN "VP" (MP_TAC o (SPEC (← q r"N:num"))) THEN ABBREV_TAC (← q r"W = &1 + sum(0..N) (v:num->real)") THEN ABBREV_TAC (← q r"Mn = sum(0..N)
       (\k. (a:num->real) k * (&1 + sum(0..k) v))") THEN REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"--(W / &2) < Mn") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"--inv(&2) < inv(W) * Mn") ASSUME_TAC THENL [UNDISCH_TAC (← q r"abs(inv W * Mn) < inv(&2)") THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"~(W = &0)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"W * --inv(&2) < W * inv W * Mn") MP_TAC THENL [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"W * inv W = &1") ASSUME_TAC THENL [MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC [REAL_MUL_LID] THEN REWRITE_TAC [real_div] THEN REAL_ARITH_TAC, ALL_TAC] THEN UNDISCH_TAC (← q r"--(W / &2) < Mn") THEN UNDISCH_TAC (← q r"&1 + sum(0..N) (v:num->real) = W") THEN UNDISCH_TAC (← q r"&(2 * M2 + 1) <= sum(0..N) (v:num->real)") THEN UNDISCH_TAC (← q r"&0 <= c") THEN REWRITE_TAC [(← GSYM REAL_OF_NUM_ADD), (← GSYM REAL_OF_NUM_MUL)] THEN REAL_ARITH_TAC])

  let MEASURABLE_WRT_POW2 ← prove
    r"!p:A prob_space G (f:A->real).
    sub_sigma_algebra p G /\ measurable_wrt p G f
    ==> measurable_wrt p G (\x. f x pow 2)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN ASM_CASES_TAC (← q r"v < &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x pow 2 <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN MP_TAC (← SPEC (← q r"(f:A->real) x") REAL_LE_POW_2) THEN UNDISCH_TAC (← q r"v < &0") THEN REAL_ARITH_TAC, ASM_MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_EMPTY]], SUBGOAL_THEN (← q r"&0 <= v") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ f x pow 2 <= v} =
     {x | x IN prob_carrier p /\ f x <= sqrt v} INTER
     {x | x IN prob_carrier p /\ f x >= --(sqrt v)}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_INTER] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(--(f:A->real) x) pow 2 <= v") MP_TAC THENL [REWRITE_TAC [REAL_POW_NEG, ARITH] THEN ASM_REWRITE_TAC [], DISCH_THEN (MP_TAC o (MATCH_MP REAL_LE_RSQRT)) THEN REAL_ARITH_TAC]], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"abs((f:A->real) x) <= sqrt v") MP_TAC THENL [ASM_REAL_ARITH_TAC, DISCH_TAC THEN SUBGOAL_THEN (← q r"abs((f:A->real) x) pow 2 <= v") MP_TAC THENL [MATCH_MP_TAC REAL_RSQRT_LE THEN ASM_REWRITE_TAC [REAL_ABS_POS], REWRITE_TAC [REAL_POW2_ABS]]]], SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G (f:A->real)") THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"sqrt v"))) THEN REWRITE_TAC [], MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"f:A->real"), (← q r"--(sqrt v)")] MEASURABLE_WRT_GE) THEN ASM_REWRITE_TAC []]]])

  let MEASURABLE_WRT_MUL ← prove
    r"!p:A prob_space G (f:A->real) (g:A->real).
    sub_sigma_algebra p G /\ measurable_wrt p G f /\ measurable_wrt p G g
    ==> measurable_wrt p G (\x. f x * g x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. f x * g x) =
     (\x. inv(&2) * ((f x + g x) pow 2 - f x pow 2 - g x pow 2))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_POW_2] THEN GEN_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC MEASURABLE_WRT_CMUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_SUB THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUB THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_POW2 THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_POW2 THEN ASM_REWRITE_TAC []], MATCH_MP_TAC MEASURABLE_WRT_POW2 THEN ASM_REWRITE_TAC []]])

  let MWRT_AFFINE ← prove
    r"!p:A prob_space G A c d.
     sub_sigma_algebra p G /\ A IN G
     ==> measurable_wrt p G (\x. c * indicator_fn A x + d)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) G (indicator_fn (A:A->bool))") ASSUME_TAC THENL [ASM_SIMP_TAC [MEASURABLE_WRT_INDICATOR], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) G (\x:A. c * indicator_fn A x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"indicator_fn (A:A->bool)"), (← q r"c:real")] MEASURABLE_WRT_CMUL) THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"\x:A. c * indicator_fn A x"), (← q r"\x:A. d:real")] MEASURABLE_WRT_ADD)) THEN ASM_SIMP_TAC [MEASURABLE_WRT_CONST])

  let INTEGRABLE_AFFINE_IND_MUL ← prove
    r"!p:A prob_space A X c d.
     integrable p X /\ A IN prob_events p
     ==> integrable p (\w. (c * indicator_fn A w + d) * X w)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\w:A. (c * indicator_fn A w + d) * X w) =
                (\w. c * (X w * indicator_fn A w) + d * X w)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_SIMP_TAC [INTEGRABLE_MUL_INDICATOR_FN])

  let EXP_AFFINE_DECOMP ← prove
    r"!p:A prob_space Z A A' c d.
     integrable p Z /\ A IN prob_events p /\ A' IN prob_events p
     ==> expectation p (\x. ((c * indicator_fn A x + d) * Z x) * indicator_fn A' x) =
         c * expectation p (\x. Z x * indicator_fn (A INTER A') x) +
         d * expectation p (\x. Z x * indicator_fn A' x)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\x:A. Z x * indicator_fn (A INTER A') x) /\
                integrable p (\x:A. Z x * indicator_fn A' x)") STRIP_ASSUME_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_SIMP_TAC [PROB_INTER_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((c * indicator_fn A x + d) * Z x) * indicator_fn A' x) =
    (\x. c * (Z x * indicator_fn (A INTER A') x) + d * (Z x * indicator_fn A' x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, INDICATOR_FN_INTER] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. c * (Z x * indicator_fn (A INTER A') x)"), (← q r"\x:A. d * (Z x * indicator_fn A' x)")] EXPECTATION_ADD) THEN ASM_SIMP_TAC [INTEGRABLE_CMUL] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC [EXPECTATION_CMUL])

  let GEN_COND_EXP_TAKE_OUT_AFFINE ← prove
    r"!p:A prob_space G X A c d.
     sub_sigma_algebra p G /\ A IN G /\ integrable p X
     ==> almost_surely p
       {x | gen_cond_exp p G (\w. (c * indicator_fn A w + d) * X w) x =
            (c * indicator_fn A x + d) * gen_cond_exp p G X x}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\w:A. (c * indicator_fn A w + d) * X w)") ASSUME_TAC THENL [ASM_SIMP_TAC [INTEGRABLE_AFFINE_IND_MUL], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p G (\x:A. (c * indicator_fn A x + d) * gen_cond_exp p G X x)") ASSUME_TAC THENL [MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"\x:A. c * indicator_fn A x + d"), (← q r"gen_cond_exp p G (X:A->real)")] MEASURABLE_WRT_MUL)) THEN ASM_SIMP_TAC [MWRT_AFFINE, GEN_COND_EXP_MEASURABLE_WRT], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (c * indicator_fn A x + d) * gen_cond_exp p G X x)") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"A:A->bool"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"c:real"), (← q r"d:real")] INTEGRABLE_AFFINE_IND_MUL) THEN ASM_SIMP_TAC [GEN_COND_EXP_INTEGRABLE], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [GEN_COND_EXP_MEASURABLE_WRT], REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [GEN_COND_EXP_INTEGRABLE], ALL_TAC] THEN X_GEN_TAC (← q r"A':A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(A':A->bool) IN prob_events p /\ A INTER A' IN G /\ A INTER A' IN prob_events p") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_IN_EVENTS, SIGMA_ALGEBRA_INTER, sub_sigma_algebra], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"\w:A. (c * indicator_fn A w + d) * X w"), (← q r"A':A->bool")] GEN_COND_EXP_CONDITIONING) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC [EXP_AFFINE_DECOMP, GEN_COND_EXP_INTEGRABLE] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"A:A->bool"), (← q r"A':A->bool"), (← q r"c:real"), (← q r"d:real")] EXP_AFFINE_DECOMP) THEN ASM_SIMP_TAC [GEN_COND_EXP_INTEGRABLE] THEN DISCH_THEN SUBST1_TAC THEN BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [])

  let INTEGRABLE_MUL_BOUNDED ← prove
    r"!p:A prob_space (h:A->real) (g:A->real) K.
    integrable p h /\ random_variable p g /\ &0 <= K /\
    (!x. x IN prob_carrier p ==> abs(g x) <= K)
    ==> integrable p (\x. h x * g x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. K * abs(h x)") THEN BETA_TAC THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"(\x:A. K * abs(h x)) = (\x. K * (\y. abs(h y)) x)") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_CMUL_ALT THEN MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_ABS] THEN SUBGOAL_THEN (← q r"abs K = K") SUBST1_TAC THENL [REWRITE_TAC [real_abs] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"K * abs((h:A->real) x) = abs(h x) * K") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_SIMP_TAC []])

  let GEN_COND_EXP_TAKE_OUT_SIMPLE ← prove
    r"!p:A prob_space G Y X.
     sub_sigma_algebra p G /\ integrable p X /\
     measurable_wrt p G Y /\ simple_rv p Y /\
     integrable p (\w. Y w * X w)
     ==> almost_surely p
           {x | gen_cond_exp p G (\w. Y w * X w) x =
                Y x * gen_cond_exp p G X x}"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real")] SIMPLE_RV_ABS_BOUNDED) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:real")) THEN SUBGOAL_THEN (← q r"measurable_wrt p G (\x:A. Y x * gen_cond_exp p G (X:A->real) x)") ASSUME_TAC THENL [MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"Y:A->real"), (← q r"gen_cond_exp p G (X:A->real)")] MEASURABLE_WRT_MUL)) THEN ASM_SIMP_TAC [GEN_COND_EXP_MEASURABLE_WRT], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. Y x * gen_cond_exp p G (X:A->real) x)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"&0 <= M") ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"p:A prob_space") PROB_CARRIER_NONEMPTY) THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"a:A")) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"a:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. Y x * gen_cond_exp p G (X:A->real) x) =
                 (\x:A. gen_cond_exp p G (X:A->real) x * Y x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"Y:A->real"), (← q r"M:real")] INTEGRABLE_MUL_BOUNDED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ASM_MESON_TAC [simple_rv]], REWRITE_TAC []], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [GEN_COND_EXP_MEASURABLE_WRT], REWRITE_TAC [ETA_AX] THEN ASM_SIMP_TAC [GEN_COND_EXP_INTEGRABLE], ALL_TAC] THEN X_GEN_TAC (← q r"A':A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(A':A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_IN_EVENTS], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w. Y w * X w):A->real"), (← q r"A':A->bool")] GEN_COND_EXP_CONDITIONING) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"X:A->real"), (← q r"A':A->bool")] EXP_SIMPLE_MUL_DECOMP) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"Y:A->real"), (← q r"gen_cond_exp p G (X:A->real)"), (← q r"A':A->bool")] EXP_SIMPLE_MUL_DECOMP) THEN ASM_SIMP_TAC [GEN_COND_EXP_INTEGRABLE] THEN DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:real") THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN SUBGOAL_THEN (← q r"{z:A | z IN prob_carrier p /\ (Y:A->real) z = u} INTER A' IN G") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN CONJ_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_LEVEL_SET THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"{z:A | z IN prob_carrier p /\ (Y:A->real) z = u} INTER A'")] GEN_COND_EXP_CONDITIONING) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN REFL_TAC)

  let DYADIC_APPROX_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < a ==> abs a = a")
    let r2 ← REAL_FIELD (← q r"&0 < a ==> (f/a - y = (f - a*y)*inv a)")
    prove
      r"!n y:real. abs(floor(&2 pow n * y) / &2 pow n - y) <= inv(&2 pow n)"
      (REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"&0 < &2 pow n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← SPEC (← q r"&2 pow n * y") FLOOR) THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"floor(&2 pow n * y) / &2 pow n - y =
       (floor(&2 pow n * y) - &2 pow n * y) * inv(&2 pow n)") SUBST1_TAC THENL [ASM_SIMP_TAC [r2], ALL_TAC] THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV] THEN ASM_SIMP_TAC [r1] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_LID)] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [REAL_LE_INV_EQ, REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC)

  let DYADIC_LEVEL ← prove
    r"!n y v:real. floor(&2 pow n * y) / &2 pow n <= v <=>
                y < (floor(&2 pow n * v) + &1) / &2 pow n"
    (REPEAT GEN_TAC THEN SUBGOAL_THEN (← q r"&0 < &2 pow n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integer(floor(&2 pow n * v))") ASSUME_TAC THENL [MESON_TAC [FLOOR], ALL_TAC] THEN SUBGOAL_THEN (← q r"integer(floor(&2 pow n * y))") ASSUME_TAC THENL [MESON_TAC [FLOOR], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ, REAL_LT_RDIV_EQ] THEN SUBGOAL_THEN (← q r"v * &2 pow n = &2 pow n * v") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"y * &2 pow n = &2 pow n * y") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"&2 pow n * v"), (← q r"floor(&2 pow n * y)")] REAL_LE_FLOOR) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MP_TAC (← ISPECL [(← q r"&2 pow n * y"), (← q r"floor(&2 pow n * v)")] REAL_FLOOR_LE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC)

  let DYADIC_MEASURABLE ← prove
    r"!p:A prob_space G Y n.
     sub_sigma_algebra p G /\ measurable_wrt p G Y
     ==> measurable_wrt p G (\x. floor(&2 pow n * Y x) / &2 pow n)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN BETA_TAC THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ floor(&2 pow n * Y x) / &2 pow n <= v} =
     {x | x IN prob_carrier p /\ Y x < (floor(&2 pow n * v) + &1) / &2 pow n}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN REWRITE_TAC [DYADIC_LEVEL], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"Y:A->real"), (← q r"(floor(&2 pow n * v) + &1) / &2 pow n")] MEASURABLE_WRT_STRICT_LT) THEN ASM_REWRITE_TAC [])

  let DYADIC_SIMPLE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 < a ==> abs a = a")
    prove
      r"!p:A prob_space G Y n K.
       sub_sigma_algebra p G /\ measurable_wrt p G Y /\
       (!x. x IN prob_carrier p ==> abs(Y x) <= K)
       ==> simple_rv p (\x. floor(&2 pow n * Y x) / &2 pow n)"
      (REPEAT STRIP_TAC THEN REWRITE_TAC [simple_rv] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_SIMP_TAC [DYADIC_MEASURABLE], ALL_TAC] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"IMAGE (\m:real. m / &2 pow n)
                  {m | integer m /\ --(&2 pow n * K + &1) <= m /\ m <= &2 pow n * K + &1}") THEN CONJ_TAC THENL [MATCH_MP_TAC FINITE_IMAGE THEN REWRITE_TAC [FINITE_INTSEG], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_IMAGE] THEN X_GEN_TAC (← q r"r:real") THEN DISCH_THEN (X_CHOOSE_THEN (← q r"x:A") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"floor(&2 pow n * (Y:A->real) x)") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&0 < &2 pow n") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [(← CONJUNCT1 (← SPEC_ALL FLOOR))] THEN MP_TAC (← SPEC (← q r"&2 pow n * (Y:A->real) x") FLOOR) THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"abs(&2 pow n * (Y:A->real) x) <= &2 pow n * K") MP_TAC THENL [REWRITE_TAC [REAL_ABS_MUL] THEN ASM_SIMP_TAC [r1] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC [REAL_LT_IMP_LE], ASM_REAL_ARITH_TAC])

  let DYADIC_CONV ← prove
    r"!Y:A->real x. ((\n. floor(&2 pow n * Y x) / &2 pow n) ---> Y x) sequentially"
    (REPEAT GEN_TAC THEN ONCE_REWRITE_TAC [REALLIM_NULL] THEN MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\n. inv(&2 pow n)") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC [DYADIC_APPROX_BOUND], REWRITE_TAC [REAL_INV_POW] THEN MATCH_MP_TAC REALLIM_POWN THEN REWRITE_TAC [REAL_ABS_INV] THEN REAL_ARITH_TAC])

  let DYADIC_BOUND ← prove
    r"!Y:A->real x K n. abs(Y x) <= K
     ==> abs(floor(&2 pow n * Y x) / &2 pow n) <= K + &1"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"n:num"), (← q r"(Y:A->real) x")] DYADIC_APPROX_BOUND) THEN SUBGOAL_THEN (← q r"inv(&2 pow n) <= &1") MP_TAC THENL [MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC, ASM_REAL_ARITH_TAC])

  let GEN_COND_EXP_TAKE_OUT_BOUNDED ← prove
    r"!p:A prob_space G Y X K.
     sub_sigma_algebra p G /\ integrable p X /\
     measurable_wrt p G Y /\ (!x. x IN prob_carrier p ==> abs(Y x) <= K)
     ==> almost_surely p
           {x | gen_cond_exp p G (\w. Y w * X w) x =
                Y x * gen_cond_exp p G X x}"
    (REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"Yn = \n:num. \x:A. floor(&2 pow n * Y x) / &2 pow n") THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (K + &1) * abs(X x))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL_ALT THEN MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= K") ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"p:A prob_space") PROB_CARRIER_NONEMPTY) THEN REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"a:A")) THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"a:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\w:A. Y w * X w)") ASSUME_TAC THENL [ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"Y:A->real"), (← q r"K:real")] INTEGRABLE_MUL_BOUNDED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable p (\w:A. (Yn:num->A->real) n w * X w)") ASSUME_TAC THENL [GEN_TAC THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real"), (← q r"(Yn:num->A->real) n"), (← q r"K + &1")] INTEGRABLE_MUL_BOUNDED) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXPAND_TAC "Yn" THEN BETA_TAC THEN ASM_SIMP_TAC [DYADIC_MEASURABLE], ASM_REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN EXPAND_TAC "Yn" THEN BETA_TAC THEN MATCH_MP_TAC DYADIC_BOUND THEN ASM_SIMP_TAC []], REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. almost_surely p
       {x:A | gen_cond_exp p G (\w. (Yn:num->A->real) n w * X w) x =
              Yn n x * gen_cond_exp p G X x}") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC GEN_COND_EXP_TAKE_OUT_SIMPLE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [EXPAND_TAC "Yn" THEN BETA_TAC THEN ASM_SIMP_TAC [DYADIC_MEASURABLE], EXPAND_TAC "Yn" THEN BETA_TAC THEN MATCH_MP_TAC DYADIC_SIMPLE THEN MAP_EVERY EXISTS_TAC [(← q r"G:(A->bool)->bool"), (← q r"K:real")] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
       {x:A | ((\n. gen_cond_exp p G (\w. (Yn:num->A->real) n w * X w) x) --->
               gen_cond_exp p G (\w. Y w * X w) x) sequentially}") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\n:num. \w:A. (Yn:num->A->real) n w * X w)"), (← q r"(\w:A. (Y:A->real) w * X w)"), (← q r"(\x:A. (K + &1) * abs((X:A->real) x))")] GEN_COND_EXP_DCT) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [MAP_EVERY X_GEN_TAC [(← q r"n:num"), (← q r"x:A")] THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN EXPAND_TAC "Yn" THEN BETA_TAC THEN MATCH_MP_TAC DYADIC_BOUND THEN ASM_SIMP_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"prob_carrier (p:A prob_space)") THEN REWRITE_TAC [ALMOST_SURELY_CARRIER] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN DISCH_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN MATCH_MP_TAC REALLIM_MUL THEN REWRITE_TAC [REALLIM_CONST] THEN EXPAND_TAC "Yn" THEN BETA_TAC THEN REWRITE_TAC [DYADIC_CONV]], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"(prob_carrier (p:A prob_space)) INTER
     (INTERS {{x:A | gen_cond_exp p G (\w. (Yn:num->A->real) n w * X w) x =
                     Yn n x * gen_cond_exp p G X x} | n IN (:num)}) INTER
     {x:A | ((\n. gen_cond_exp p G (\w. (Yn:num->A->real) n w * X w) x) --->
             gen_cond_exp p G (\w. Y w * X w) x) sequentially}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC THENL [REWRITE_TAC [ALMOST_SURELY_CARRIER], MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTER, IN_INTERS, IN_ELIM_THM, FORALL_IN_GSPEC, IN_UNIV] THEN STRIP_TAC THEN MATCH_MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n:num. (Yn:num->A->real) n x * gen_cond_exp p G X x"), (← q r"gen_cond_exp p G (\w. (Y:A->real) w * X w) x"), (← q r"(Y:A->real) x * gen_cond_exp p G X x")] REALLIM_UNIQUE) THEN REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\n. (Yn:num->A->real) n x * gen_cond_exp p G X x) =
      (\n. gen_cond_exp p G (\w. Yn n w * X w) x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REALLIM_MUL THEN REWRITE_TAC [REALLIM_CONST] THEN EXPAND_TAC "Yn" THEN BETA_TAC THEN REWRITE_TAC [DYADIC_CONV]])

  -- @@RETURN BEGIN
  return { ABEL_SUMMATION_CONVERGENCE, DECOMPOSITION_UNBOUNDED_IFF, MEASURABLE_WRT_POW2,
           MEASURABLE_WRT_MUL, MWRT_AFFINE, INTEGRABLE_AFFINE_IND_MUL, EXP_AFFINE_DECOMP,
           GEN_COND_EXP_TAKE_OUT_AFFINE, INTEGRABLE_MUL_BOUNDED,
           GEN_COND_EXP_TAKE_OUT_SIMPLE, DYADIC_APPROX_BOUND, DYADIC_LEVEL,
           DYADIC_MEASURABLE, DYADIC_SIMPLE, DYADIC_CONV, DYADIC_BOUND,
           GEN_COND_EXP_TAKE_OUT_BOUNDED }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 13762 to 14447             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence21 where
  -- @@FIELDS
  DISCRIMINANT_NONNEG : thm
  RATIONAL_DISCRIMINANT_DENSITY : thm
  RATIONAL_DISCRIMINANT : thm
  GEN_COND_EXP_LINEAR3 : thm
  GEN_COND_EXP_CAUCHY_SCHWARZ : thm
  THREE_SLOPES : thm
  REAL_CONVEX_SUPPORTING_LINE : thm
  SUPPORTING_SLOPE : thm
  CONVEX_CONT_AT : thm
  CONTINUOUS_COMPOSE_SEQ : thm
  ABS_CONT : thm
  ABS_LIM : thm
  CONVEX_AFFINE_MINORANT_SUP : thm
  GEN_COND_EXP_AFFINE : thm
  GEN_COND_EXP_JENSEN : thm
  X2_CONVEX : thm
  GEN_COND_EXP_L2_CONTRACTION : thm
  GEN_COND_EXP_JENSEN_EXP : thm
  GEN_COND_EXP_TRIANGLE : thm
  INTEGRABLE_PRODUCT_INDICATOR : thm
  INTEGRABLE_ABS_INDICATOR : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence21 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence11 : MartingaleConvergence11) (BMartingaleConvergence13 : MartingaleConvergence13) (BMartingaleConvergence20 : MartingaleConvergence20) :
    ExceptT String IO MartingaleConvergence21 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, NUM_REDUCE_CONV,
        REAL_ARITH, REAL_ARITH_TAC, REAL_DIFF_TAC, REAL_FIELD, REAL_RING, .. } := D
  let { ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER, ALMOST_SURELY_SUBSET,
        COUNTABLE_AS_IMAGE, COUNTABLE_RATIONAL, ETA_AX, EVENTUALLY_SEQUENTIALLY,
        EXTENSION, FORALL_IN_GSPEC, FUN_EQ_THM, IN, INF, INTEGRABLE_ABS,
        INTEGRABLE_ADD, INTEGRABLE_CMUL, INTEGRABLE_CONST, INTEGRABLE_MUL_INDICATOR_FN,
        INTEGRABLE_SUB, IN_ELIM_THM, IN_IMAGE, IN_INTER, IN_INTERS, IN_REAL_INTERVAL,
        IN_SING, IN_UNIV, IS_REALINTERVAL_UNIV, .. } := D.core1
  let { MEASURABLE_WRT_IMP_RV, MEMBER_NOT_EMPTY, RATIONAL_APPROXIMATION, RATIONAL_NUM,
        REALLIM_ADD, REALLIM_CONST, REALLIM_LBOUND, REALLIM_LMUL, REALLIM_MUL,
        REALLIM_NULL_COMPARISON, REALLIM_REAL_CONTINUOUS_FUNCTION,
        REALLIM_SEQUENTIALLY, REALLIM_SUB, REALLIM_UBOUND, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ADD_LID, REAL_ADD_RID, REAL_ARCH_INV, REAL_CONTINUOUS_ABS,
        REAL_CONTINUOUS_AT_ID, .. } := D.core2
  let { REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT, REAL_CONVEX_ON_CONTINUOUS,
        REAL_CONVEX_ON_EXP, REAL_CONVEX_ON_LEFT_SECANT_MUL,
        REAL_CONVEX_ON_SECOND_DERIVATIVE, REAL_LET_TRANS, REAL_LE_INV2,
        REAL_LE_LDIV_EQ, REAL_LE_POW_2, REAL_LE_RDIV_EQ, REAL_LE_RMUL, REAL_LT_INV,
        REAL_LT_TRANS, REAL_MUL_ASSOC, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO,
        REAL_MUL_SYM, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OPEN_UNIV,
        REAL_POW_1, REAL_POW_2, REAL_SEGMENT_INTERVAL, REAL_SUB_LDISTRIB,
        REAL_SUB_REFL, .. } := D.core3
  let { SKOLEM_THM, TRIVIAL_LIMIT_SEQUENTIALLY, indicator_fn, .. } := D.core4
  let { GEN_COND_EXP_NONNEG, .. } := BMartingaleConvergence10
  let { GEN_COND_EXP_ADD, GEN_COND_EXP_CMUL, GEN_COND_EXP_MONOTONE, GEN_COND_EXP_SUB, .. } := BMartingaleConvergence11
  let { GEN_COND_EXP_CONST, MEASURABLE_WRT_MUL_INDICATOR, .. } := BMartingaleConvergence13
  let { INTEGRABLE_MUL_BOUNDED, .. } := BMartingaleConvergence20
  -- @@SCOPE END

  let DISCRIMINANT_NONNEG ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"&0 < a ==> a * (b/a) pow 2 - &2 * b * (b/a) + c = c - b pow 2 / a")
    let r2 ← REAL_FIELD (← q r"~(b = &0) ==> &2 * b * (c + &1)/(&2 * b) = c + &1")
    prove
      r"!a b c:real. &0 <= a /\ (!t. &0 <= a * t pow 2 - &2 * b * t + c)
                  ==> b pow 2 <= a * c"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC (← q r"a = &0") THENL [FIRST_X_ASSUM SUBST_ALL_TAC THEN RULE_ASSUM_TAC (REWRITE_RULE [REAL_MUL_LZERO, REAL_ADD_LID]) THEN SUBGOAL_THEN (← q r"b = &0") SUBST_ALL_TAC THENL [ASM_CASES_TAC (← q r"b = &0") THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(c + &1) / (&2 * b)"))) THEN ASM_SIMP_TAC [r2] THEN REAL_ARITH_TAC, REWRITE_TAC [] THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"&0 < a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"b / a:real"))) THEN ASM_SIMP_TAC [r1] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"b pow 2 / a <= c") MP_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC])

  let RATIONAL_DISCRIMINANT_DENSITY ← prove
    r"!A B C:real. (!q. rational q ==> &0 <= A * q pow 2 - &2 * B * q + C)
                ==> (!t. &0 <= A * t pow 2 - &2 * B * t + C)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"?r:num->real. !n. rational(r n) /\ abs(r n - t) < inv(&n + &1)") (X_CHOOSE_THEN (← q r"r:num->real") STRIP_ASSUME_TAC) THENL [REWRITE_TAC [(← GSYM SKOLEM_THM)] THEN GEN_TAC THEN MATCH_MP_TAC RATIONAL_APPROXIMATION THEN MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((r:num->real) ---> t) sequentially") ASSUME_TAC THENL [REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"e:real") REAL_ARCH_INV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"inv(&n + &1)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(&N)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC, REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LE] THEN ASM_ARITH_TAC], ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. A * (r:num->real) n pow 2 - &2 * B * r n + C) --->
      (A * t pow 2 - &2 * B * t + C)) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC REALLIM_ADD THEN REWRITE_TAC [REALLIM_CONST] THEN MATCH_MP_TAC REALLIM_SUB THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_MUL THEN ASM_REWRITE_TAC [], REWRITE_TAC [(← GSYM REAL_MUL_ASSOC)] THEN MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n. A * (r:num->real) n pow 2 - &2 * B * r n + C"), (← q r"A * t pow 2 - &2 * B * t + C"), (← q r"&0:real")] REALLIM_LBOUND) THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [])

  let RATIONAL_DISCRIMINANT ← prove
    r"!A B C:real. &0 <= A /\
                (!q. rational q ==> &0 <= A * q pow 2 - &2 * B * q + C)
                ==> B pow 2 <= A * C"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC DISCRIMINANT_NONNEG THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC RATIONAL_DISCRIMINANT_DENSITY THEN ASM_REWRITE_TAC [])

  let GEN_COND_EXP_LINEAR3 ← prove
    r"!p:A prob_space G f g h c d.
     sub_sigma_algebra p G /\ integrable p f /\ integrable p g /\ integrable p h
     ==> almost_surely p
           {x | gen_cond_exp p G (\w. f w - c * g w + d * h w) x =
                gen_cond_exp p G f x - c * gen_cond_exp p G g x +
                d * gen_cond_exp p G h x}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\w:A. c * g w)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\w:A. d * h w)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\w:A. f w - c * g w)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\u:A. (f:A->real) u - (c:real) * (g:A->real) u)"), (← q r"(\u:A. (d:real) * (h:A->real) u)")] GEN_COND_EXP_ADD)) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"f:A->real"), (← q r"(\u:A. (c:real) * (g:A->real) u)")] GEN_COND_EXP_SUB) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"g:A->real"), (← q r"c:real")] GEN_COND_EXP_CMUL) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"h:A->real"), (← q r"d:real")] GEN_COND_EXP_CMUL) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"{x:A | gen_cond_exp p G (\w. f w - c * g w + d * h w) x =
            gen_cond_exp p G (\u:A. f u - c * g u) x +
            gen_cond_exp p G (\u:A. d * h u) x}"), (← q r"{x:A | gen_cond_exp p G (\w. f w - c * g w) x =
            gen_cond_exp p G f x - gen_cond_exp p G (\u:A. c * g u) x}")] ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"{x:A | gen_cond_exp p G (\w. c * g w) x = c * gen_cond_exp p G g x}"), (← q r"{x:A | gen_cond_exp p G (\w. d * h w) x = d * gen_cond_exp p G h x}")] ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"({x:A | gen_cond_exp p G (\w. f w - c * g w + d * h w) x =
            gen_cond_exp p G (\u:A. f u - c * g u) x +
            gen_cond_exp p G (\u:A. d * h u) x} INTER
      {x:A | gen_cond_exp p G (\w. f w - c * g w) x =
            gen_cond_exp p G f x - gen_cond_exp p G (\u:A. c * g u) x}) INTER
     ({x:A | gen_cond_exp p G (\w. c * g w) x = c * gen_cond_exp p G g x} INTER
      {x:A | gen_cond_exp p G (\w. d * h w) x = d * gen_cond_exp p G h x})") THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC])

  let GEN_COND_EXP_CAUCHY_SCHWARZ ← prove
    r"!p:A prob_space G X Y.
     sub_sigma_algebra p G /\
     integrable p (\x. X x pow 2) /\ integrable p (\x. Y x pow 2) /\
     integrable p (\x. X x * Y x)
     ==> almost_surely p
           {x | gen_cond_exp p G (\w. X w * Y w) x pow 2 <=
                gen_cond_exp p G (\w. X w pow 2) x *
                gen_cond_exp p G (\w. Y w pow 2) x}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!q. almost_surely p
       {x:A | &0 <= gen_cond_exp p G (\w. X w pow 2) x -
                    &2 * q * gen_cond_exp p G (\w. X w * Y w) x +
                    q pow 2 * gen_cond_exp p G (\w. Y w pow 2) x}") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"integrable p (\w:A. (X w - q * Y w) pow 2)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\w:A. (X w - q * Y w) pow 2) =
       (\w. (\w. X w pow 2) w - (\w. (&2 * q) * (\w. X w * Y w) w) w
            + (\w. (q pow 2) * (\w. Y w pow 2) w) w)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN BETA_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], BETA_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. ((X:A->real) w - q * (Y:A->real) w) pow 2)")] GEN_COND_EXP_NONNEG) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_LE_POW_2], ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. (X:A->real) w pow 2)"), (← q r"(\w:A. (X:A->real) w * (Y:A->real) w)"), (← q r"(\w:A. (Y:A->real) w pow 2)"), (← q r"(&2 * q)"), (← q r"(q:real) pow 2")] GEN_COND_EXP_LINEAR3) THEN ASM_REWRITE_TAC [] THEN BETA_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\w:A. ((X:A->real) w - q * (Y:A->real) w) pow 2) =
      (\w. X w pow 2 - (&2 * q) * X w * Y w + q pow 2 * Y w pow 2)") ASSUME_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN RULE_ASSUM_TAC (REWRITE_RULE [(← ASSUME (← q r"(\w:A. ((X:A->real) w - q * (Y:A->real) w) pow 2) =
      (\w. X w pow 2 - (&2 * q) * X w * Y w + q pow 2 * Y w pow 2)"))]) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"{x:A | &0 <= gen_cond_exp p G
            (\w. (X:A->real) w pow 2 - (&2 * q) * X w * Y w + q pow 2 * Y w pow 2) x}"), (← q r"{x:A | gen_cond_exp p G
            (\w. (X:A->real) w pow 2 - (&2 * q) * X w * Y w + q pow 2 * Y w pow 2) x =
            gen_cond_exp p G (\w. X w pow 2) x -
            (&2 * q) * gen_cond_exp p G (\w. X w * Y w) x +
            q pow 2 * gen_cond_exp p G (\w. Y w pow 2) x}")] ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN FIRST_X_ASSUM (fun th => tactic_of do pure (EXISTS_TAC (← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); liftExcept (rand z1))) THEN CONJ_TAC THENL [ACCEPT_TAC th, ALL_TAC])) THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p {x:A | &0 <= gen_cond_exp p G (\w. Y w pow 2) x}") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. (Y:A->real) w pow 2)")] GEN_COND_EXP_NONNEG) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_LE_POW_2], ALL_TAC] THEN MP_TAC (← ISPEC (← q r"rational") COUNTABLE_AS_IMAGE) THEN REWRITE_TAC [COUNTABLE_RATIONAL] THEN ANTS_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN EXISTS_TAC (← q r"&0:real") THEN REWRITE_TAC [IN] THEN MESON_TAC [RATIONAL_NUM], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"enum:num->real")) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | &0 <= gen_cond_exp p G (\w. X w pow 2) x -
                      &2 * ((enum:num->real) n) * gen_cond_exp p G (\w. X w * Y w) x +
                      ((enum:num->real) n) pow 2 * gen_cond_exp p G (\w. Y w pow 2) x}")] ALMOST_SURELY_COUNTABLE_INTER) THEN ASM_SIMP_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"{x:A | &0 <= gen_cond_exp p G (\w. Y w pow 2) x}"), (← q r"INTERS {{x:A | &0 <= gen_cond_exp p G (\w. X w pow 2) x -
                      &2 * ((enum:num->real) n) * gen_cond_exp p G (\w. X w * Y w) x +
                      ((enum:num->real) n) pow 2 * gen_cond_exp p G (\w. Y w pow 2) x} |
             n IN (:num)}")] ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | &0 <= gen_cond_exp p G (\w. Y w pow 2) x} INTER
     INTERS {{x:A | &0 <= gen_cond_exp p G (\w. X w pow 2) x -
                      &2 * ((enum:num->real) n) * gen_cond_exp p G (\w. X w * Y w) x +
                      ((enum:num->real) n) pow 2 * gen_cond_exp p G (\w. Y w pow 2) x} |
             n IN (:num)}") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTER, IN_INTERS, IN_ELIM_THM, FORALL_IN_GSPEC, IN_UNIV] THEN STRIP_TAC THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC RATIONAL_DISCRIMINANT THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], X_GEN_TAC (← q r"q:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?n. q = (enum:num->real) n") (X_CHOOSE_THEN (← q r"n:num") SUBST1_TAC) THENL [SUBGOAL_THEN (← q r"(q:real) IN rational") MP_TAC THENL [ASM_REWRITE_TAC [IN], ALL_TAC] THEN ASM_REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN MESON_TAC [], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REAL_ARITH_TAC]])

  let THREE_SLOPES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(fv - fu) * (m - u) - (fm - fu) * (v - u) =
     (fv - fm) * (m - u) - (fm - fu) * (v - m)
     ==> (fm - fu) * (v - u) <= (fv - fu) * (m - u)
         ==> (fm - fu) * (v - m) <= (fv - fm) * (m - u)")
    prove
      r"!f:real->real.
       (!a b x. a IN (:real) /\ b IN (:real) /\ x IN real_segment[a,b]
                ==> (f x - f a) * abs(b - a) <= (f b - f a) * abs(x - a))
       ==> !u m v. u < m /\ m < v
                   ==> (f m - f u) * (v - m) <= (f v - f m) * (m - u)"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"u:real"), (← q r"v:real"), (← q r"m:real")])) THEN REWRITE_TAC [IN_UNIV, REAL_SEGMENT_INTERVAL] THEN COND_CASES_TAC THENL [ALL_TAC, ASM_REAL_ARITH_TAC] THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(v - u) = v - u /\ abs(m - u) = m - u") STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r1 THEN REAL_ARITH_TAC)

  let REAL_CONVEX_SUPPORTING_LINE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_FIELD (← q r"&0 < a ==> (b * x / a = (b * x) / a)")
    let r2 ← REAL_FIELD (← q r"&0 < a ==> (x / a * b = x * b / a)")
    let r3 ← REAL_ARITH (← q r"y < m \/ y = m \/ m < y")
    let r4 ← REAL_ARITH (← q r"m - (m - &1) = &1")
    prove
      r"!f:real->real. f real_convex_on (:real)
       ==> !m. ?s. !y. f m + s * (y - m) <= f y"
      (GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!u m v. u < m /\ m < v
               ==> (f m - f u) * (v - m) <= (f v - f m) * (m - u)") ASSUME_TAC THENL [MATCH_MP_TAC THREE_SLOPES THEN ASM_REWRITE_TAC [(← GSYM REAL_CONVEX_ON_LEFT_SECANT_MUL)], ALL_TAC] THEN GEN_TAC THEN EXISTS_TAC (← q r"inf {((f:real->real) v - f m) / (v - m) | v | (m:real) < v}") THEN SUBGOAL_THEN (← q r"~({((f:real->real) v - f m) / (v - m) | v | (m:real) < v} = {})") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MAP_EVERY EXISTS_TAC [(← q r"((f:real->real)(m + &1) - f m) / ((m + &1) - m)"), (← q r"(m:real) + &1")] THEN REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!z. z IN {((f:real->real) v - f m) / (v - m) | v | (m:real) < v}
           ==> f m - f(m - &1) <= z") ASSUME_TAC THENL [REWRITE_TAC [IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&0 < v - m") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m - &1:real"), (← q r"m:real"), (← q r"v:real")])) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [r4] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPEC (← q r"{((f:real->real) v - f m) / (v - m) | v | (m:real) < v}") INF) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [EXISTS_TAC (← q r"(f:real->real) m - f(m - &1)") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"s = inf {((f:real->real) v - f m) / (v - m) | v | (m:real) < v}") THEN STRIP_TAC THEN X_GEN_TAC (← q r"y:real") THEN REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC r3 THENL [SUBGOAL_THEN (← q r"(f m - f y) / (m - y) <= s") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC (← q r"z:real") THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"v:real") STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&0 < v - m /\ &0 < m - y") STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(f m - f y) * (v - m) <= (f v - f m) * (m - y)") MP_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"y:real"), (← q r"m:real"), (← q r"v:real")])) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ, REAL_LE_RDIV_EQ] THEN ASM_SIMP_TAC [r2, r1] THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC, SUBGOAL_THEN (← q r"&0 < m - y") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"f m - f y <= s * (m - y)") MP_TAC THENL [ASM_SIMP_TAC [(← GSYM REAL_LE_LDIV_EQ)], ALL_TAC] THEN REWRITE_TAC [REAL_SUB_LDISTRIB] THEN REAL_ARITH_TAC], ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, SUBGOAL_THEN (← q r"s <= (f y - f m) / (y - m)") MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"y:real") THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"&0 < y - m") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"s * (y - m) <= f y - f m") MP_TAC THENL [ASM_SIMP_TAC [(← GSYM REAL_LE_RDIV_EQ)], ALL_TAC] THEN REWRITE_TAC [REAL_SUB_LDISTRIB] THEN REAL_ARITH_TAC]])

  let SUPPORTING_SLOPE ← prove
    r"!f:real->real. f real_convex_on (:real)
     ==> ?sl. (!m y. f m + sl m * (y - m) <= f y) /\
              (!m. sl m <= f(m + &1) - f m) /\
              (!m. f m - f(m - &1) <= sl m)"
    (REPEAT STRIP_TAC THEN MP_TAC (← MATCH_MP REAL_CONVEX_SUPPORTING_LINE (← ASSUME (← q r"f real_convex_on (:real)"))) THEN REWRITE_TAC [SKOLEM_THM] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"sl:real->real") ASSUME_TAC) THEN EXISTS_TAC (← q r"sl:real->real") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THEN GEN_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m:real"), (← q r"m + &1:real")])) THEN REAL_ARITH_TAC, FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"m:real"), (← q r"m - &1:real")])) THEN REAL_ARITH_TAC])

  let CONVEX_CONT_AT ← prove
    r"!f:real->real. f real_convex_on (:real) ==> !w. f real_continuous atreal w"
    (GEN_TAC THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"(:real)")] REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT) THEN REWRITE_TAC [REAL_OPEN_UNIV, IN_UNIV] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_CONVEX_ON_CONTINUOUS THEN ASM_REWRITE_TAC [REAL_OPEN_UNIV])

  let CONTINUOUS_COMPOSE_SEQ ← prove
    r"!f z q:num->real. f real_continuous atreal z /\ (q ---> z) sequentially
     ==> ((\n. f(q n)) ---> f z) sequentially"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_REAL_CONTINUOUS_FUNCTION THEN ASM_REWRITE_TAC [])

  let ABS_CONT ← prove
    r"!L:real. abs real_continuous atreal L"
    (GEN_TAC THEN MP_TAC (← ISPECL [(← q r"atreal L"), (← q r"\x:real. x")] REAL_CONTINUOUS_ABS) THEN REWRITE_TAC [REAL_CONTINUOUS_AT_ID, ETA_AX])

  let ABS_LIM ← prove
    r"!a L. (a ---> L) sequentially ==> ((\n. abs(a n)) ---> abs L) sequentially"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"abs"), (← q r"sequentially"), (← q r"a:num->real"), (← q r"L:real")] REALLIM_REAL_CONTINUOUS_FUNCTION) THEN REWRITE_TAC [ABS_CONT] THEN ASM_REWRITE_TAC [])

  let CONVEX_AFFINE_MINORANT_SUP ← prove
    r"!f sl:real->real. f real_convex_on (:real) /\
     (!m. sl m <= f(m + &1) - f m) /\ (!m. f m - f(m - &1) <= sl m)
     ==> !z C. (!q. rational q ==> f q + sl q * (z - q) <= C) ==> f z <= C"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"!w:real. f real_continuous atreal w") ASSUME_TAC THENL [MATCH_MP_TAC CONVEX_CONT_AT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?q:num->real. !n. rational(q n) /\ abs(q n - z) < inv(&n + &1)") (X_CHOOSE_THEN (← q r"q:num->real") STRIP_ASSUME_TAC) THENL [REWRITE_TAC [(← GSYM SKOLEM_THM)] THEN GEN_TAC THEN MATCH_MP_TAC RATIONAL_APPROXIMATION THEN MATCH_MP_TAC REAL_LT_INV THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"((q:num->real) ---> z) sequentially") ASSUME_TAC THENL [REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"e:real") REAL_ARCH_INV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"inv(&n + &1)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(&N)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC, REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LE] THEN ASM_ARITH_TAC], ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. f((q:num->real) n)) ---> f z) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC CONTINUOUS_COMPOSE_SEQ THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. f((q:num->real) n + &1)) ---> f(z + &1)) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC CONTINUOUS_COMPOSE_SEQ THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REALLIM_ADD THEN ASM_REWRITE_TAC [REALLIM_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. f((q:num->real) n - &1)) ---> f(z - &1)) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC CONTINUOUS_COMPOSE_SEQ THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC [REALLIM_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. sl((q:num->real) n) * (z - q n)) ---> &0) sequentially") ASSUME_TAC THENL [MATCH_MP_TAC REALLIM_NULL_COMPARISON THEN EXISTS_TAC (← q r"\n. (abs(f((q:num->real) n + &1) - f(q n)) +
           abs(f(q n - &1) - f(q n))) * abs(z - q n)") THEN CONJ_TAC THENL [REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN UNDISCH_TAC (← q r"!m. (sl:real->real) m <= f(m + &1) - f m") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(q:num->real) n"))) THEN UNDISCH_TAC (← q r"!m. f m - f(m - &1) <= (sl:real->real) m") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"(q:num->real) n"))) THEN ASM_REAL_ARITH_TAC, SUBGOAL_THEN (← q r"&0 = (abs(f(z + &1) - f z) + abs(f(z - &1) - f z)) * abs(z - z)") SUBST1_TAC THENL [REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_NUM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THEN MATCH_MP_TAC ABS_LIM THEN MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC [REALLIM_CONST], MATCH_MP_TAC ABS_LIM THEN MATCH_MP_TAC REALLIM_SUB THEN ASM_REWRITE_TAC [REALLIM_CONST]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. f((q:num->real) n) + sl(q n) * (z - q n)) ---> f z) sequentially") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(f:real->real) z = f z + &0") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REALLIM_ADD THEN ASM_REWRITE_TAC [REAL_ADD_RID], ALL_TAC] THEN MATCH_MP_TAC (← ISPECL [(← q r"sequentially"), (← q r"\n. f((q:num->real) n) + sl(q n) * (z - q n)"), (← q r"(f:real->real) z"), (← q r"C:real")] REALLIM_UBOUND) THEN ASM_REWRITE_TAC [TRIVIAL_LIMIT_SEQUENTIALLY] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC [])

  let GEN_COND_EXP_AFFINE ← prove
    r"!p:A prob_space G X a b.
     sub_sigma_algebra p G /\ integrable p X
     ==> almost_surely p
           {x | gen_cond_exp p G (\w. a * X w + b) x =
                a * gen_cond_exp p G X x + b}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\w:A. a * X w)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\w:A. b:real)") ASSUME_TAC THENL [REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. a * (X:A->real) w)"), (← q r"(\w:A. b:real)")] GEN_COND_EXP_ADD)) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"a:real")] GEN_COND_EXP_CMUL) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"b:real")] GEN_COND_EXP_CONST) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"{x:A | gen_cond_exp p G (\w. a * X w + b) x =
            gen_cond_exp p G (\w. a * X w) x + gen_cond_exp p G (\w. b) x}"), (← q r"{x:A | gen_cond_exp p G (\w. a * X w) x = a * gen_cond_exp p G X x}")] ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"({x:A | gen_cond_exp p G (\w. a * X w + b) x =
            gen_cond_exp p G (\w. a * X w) x + gen_cond_exp p G (\w. b) x} INTER
      {x:A | gen_cond_exp p G (\w. a * X w) x = a * gen_cond_exp p G X x})"), (← q r"{x:A | gen_cond_exp p G (\w. b) x = b}")] ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN FIRST_X_ASSUM (fun th => tactic_of do pure (EXISTS_TAC (← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); liftExcept (rand z1))) THEN CONJ_TAC THENL [ACCEPT_TAC th, ALL_TAC])) THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  let GEN_COND_EXP_JENSEN ← prove
    r"!p:A prob_space G X f.
     sub_sigma_algebra p G /\ integrable p X /\
     integrable p (\x. f(X x)) /\ f real_convex_on (:real)
     ==> almost_surely p
           {x | f(gen_cond_exp p G X x) <= gen_cond_exp p G (\w. f(X w)) x}"
    (REPEAT STRIP_TAC THEN FIRST_ASSUM ((X_CHOOSE_THEN (← q r"sl:real->real") STRIP_ASSUME_TAC) o (MATCH_MP SUPPORTING_SLOPE)) THEN SUBGOAL_THEN (← q r"!q. almost_surely p
       {x:A | sl q * gen_cond_exp p G X x + (f q - sl q * q) <=
              gen_cond_exp p G (\w. f(X w)) x}") ASSUME_TAC THENL [GEN_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"(sl:real->real) q"), (← q r"(f:real->real) q - sl q * q")] GEN_COND_EXP_AFFINE) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. (sl:real->real) q * (X:A->real) w + ((f:real->real) q - sl q * q))"), (← q r"(\w:A. (f:real->real)((X:A->real) w))")] GEN_COND_EXP_MONOTONE) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN MP_TAC (← SPECL [(← q r"q:real"), (← q r"(X:A->real) w")] (← ASSUME (← q r"!m y. f m + sl m * (y - m) <= f y"))) THEN REAL_ARITH_TAC], ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"{x:A | gen_cond_exp p G (\w. sl q * X w + (f q - sl q * q)) x =
             sl q * gen_cond_exp p G X x + (f q - sl q * q)}"), (← q r"{x:A | gen_cond_exp p G (\w. sl q * X w + (f q - sl q * q)) x <=
             gen_cond_exp p G (\w. f(X w)) x}")] ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN FIRST_X_ASSUM (fun th => tactic_of do pure (EXISTS_TAC (← (do let z3 ← (do let z4 ← (pure th); pure (concl z4)); liftExcept (rand z3))) THEN CONJ_TAC THENL [ACCEPT_TAC th, ALL_TAC])) THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPEC (← q r"rational") COUNTABLE_AS_IMAGE) THEN REWRITE_TAC [COUNTABLE_RATIONAL] THEN ANTS_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY)] THEN EXISTS_TAC (← q r"&0:real") THEN REWRITE_TAC [IN] THEN MESON_TAC [RATIONAL_NUM], ALL_TAC] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"enum:num->real")) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n. {x:A | (sl:real->real)((enum:num->real) n) * gen_cond_exp p G X x +
                (f(enum n) - sl(enum n) * (enum n)) <=
                gen_cond_exp p G (\w. f(X w)) x}")] ALMOST_SURELY_COUNTABLE_INTER) THEN ASM_SIMP_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN FIRST_X_ASSUM (fun th => tactic_of do pure (EXISTS_TAC (← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); liftExcept (rand z1))) THEN CONJ_TAC THENL [ACCEPT_TAC th, ALL_TAC])) THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTERS, IN_ELIM_THM, FORALL_IN_GSPEC, IN_UNIV] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"f:real->real"), (← q r"sl:real->real")] CONVEX_AFFINE_MINORANT_SUP) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"gen_cond_exp p G (X:A->real) x"), (← q r"gen_cond_exp p G (\w. f((X:A->real) w)) x")])) THEN ANTS_TAC THENL [X_GEN_TAC (← q r"q:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?n. q = (enum:num->real) n") (X_CHOOSE_THEN (← q r"n:num") SUBST1_TAC) THENL [SUBGOAL_THEN (← q r"(q:real) IN rational") MP_TAC THENL [ASM_REWRITE_TAC [IN], ALL_TAC] THEN ASM_REWRITE_TAC [IN_IMAGE, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN REAL_ARITH_TAC, REWRITE_TAC []])

  let X2_CONVEX ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"~(&0 = &1)")
    prove
      r"(\x:real. x pow 2) real_convex_on (:real)"
      (MP_TAC (← ISPECL [(← q r"\x:real. x pow 2"), (← q r"\x:real. &2 * x"), (← q r"\x:real. &2"), (← q r"(:real)")] REAL_CONVEX_ON_SECOND_DERIVATIVE) THEN REWRITE_TAC [IS_REALINTERVAL_UNIV, IN_UNIV] THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [EXTENSION, IN_UNIV, IN_SING] THEN MESON_TAC [r1], CONJ_TAC THEN GEN_TAC THEN REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_POW_1] THEN REAL_ARITH_TAC], DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC])

  let GEN_COND_EXP_L2_CONTRACTION ← prove
    r"!p:A prob_space G X.
     sub_sigma_algebra p G /\ integrable p X /\ integrable p (\x. X x pow 2)
     ==> almost_surely p
           {x | gen_cond_exp p G X x pow 2 <= gen_cond_exp p G (\w. X w pow 2) x}"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"\x:real. x pow 2")] GEN_COND_EXP_JENSEN) THEN ASM_REWRITE_TAC [X2_CONVEX] THEN BETA_TAC THEN REWRITE_TAC [])

  let GEN_COND_EXP_JENSEN_EXP ← prove
    r"!p:A prob_space G X.
     sub_sigma_algebra p G /\ integrable p X /\ integrable p (\x. exp(X x))
     ==> almost_surely p
           {x | exp(gen_cond_exp p G X x) <= gen_cond_exp p G (\w. exp(X w)) x}"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"exp")] GEN_COND_EXP_JENSEN) THEN ASM_REWRITE_TAC [REAL_CONVEX_ON_EXP, ETA_AX])

  let GEN_COND_EXP_TRIANGLE ← prove
    r"!p:A prob_space G X Y.
     sub_sigma_algebra p G /\ integrable p X /\ integrable p Y
     ==> almost_surely p
           {x | gen_cond_exp p G (\w. abs(X w + Y w)) x <=
                gen_cond_exp p G (\w. abs(X w)) x +
                gen_cond_exp p G (\w. abs(Y w)) x}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"integrable p (\w:A. abs(X w))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\w:A. abs(Y w))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\w:A. abs(X w + Y w))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. abs((X:A->real) w))"), (← q r"(\w:A. abs((Y:A->real) w))")] GEN_COND_EXP_ADD)) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"(\w:A. abs((X:A->real) w + Y w))"), (← q r"(\w:A. abs((X:A->real) w) + abs(Y w))")] GEN_COND_EXP_MONOTONE) THEN ASM_REWRITE_TAC [] THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], REPEAT STRIP_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"{x:A | gen_cond_exp p G (\w. abs(X w + Y w)) x <=
            gen_cond_exp p G (\w. abs(X w) + abs(Y w)) x}"), (← q r"{x:A | gen_cond_exp p G (\w. abs(X w) + abs(Y w)) x =
            gen_cond_exp p G (\w. abs(X w)) x + gen_cond_exp p G (\w. abs(Y w)) x}")] ALMOST_SURELY_INTER) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN FIRST_X_ASSUM (fun th => tactic_of do pure (EXISTS_TAC (← (do let z1 ← (do let z2 ← (pure th); pure (concl z2)); liftExcept (rand z1))) THEN CONJ_TAC THENL [ACCEPT_TAC th, ALL_TAC])) THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC)

  let INTEGRABLE_PRODUCT_INDICATOR ← prove
    r"!p:A prob_space G (h:A->real) (phi:A->real) (A:A->bool) K.
    sub_sigma_algebra p G /\ integrable p h /\
    measurable_wrt p G phi /\ A IN G /\ &0 <= K /\
    (!x. x IN prob_carrier p /\ x IN A ==> abs(phi x) <= K)
    ==> integrable p (\x. h x * phi x * indicator_fn A x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. h x * phi x * indicator_fn A x) =
                 (\x. h x * (phi x * indicator_fn A x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, REAL_MUL_ASSOC], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. phi x * indicator_fn A x) =
                  (\x. indicator_fn A x * phi x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MUL_INDICATOR THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RZERO, REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC]])

  let INTEGRABLE_ABS_INDICATOR ← prove
    r"!p:A prob_space (h:A->real) (A:A->bool).
    integrable p h /\ A IN prob_events p
    ==> integrable p (\x. abs(h x) * indicator_fn A x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. abs(h x) * indicator_fn A x) =
                 (\x. (\y. abs(h y)) x * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { DISCRIMINANT_NONNEG, RATIONAL_DISCRIMINANT_DENSITY, RATIONAL_DISCRIMINANT,
           GEN_COND_EXP_LINEAR3, GEN_COND_EXP_CAUCHY_SCHWARZ, THREE_SLOPES,
           REAL_CONVEX_SUPPORTING_LINE, SUPPORTING_SLOPE, CONVEX_CONT_AT,
           CONTINUOUS_COMPOSE_SEQ, ABS_CONT, ABS_LIM, CONVEX_AFFINE_MINORANT_SUP,
           GEN_COND_EXP_AFFINE, GEN_COND_EXP_JENSEN, X2_CONVEX,
           GEN_COND_EXP_L2_CONTRACTION, GEN_COND_EXP_JENSEN_EXP, GEN_COND_EXP_TRIANGLE,
           INTEGRABLE_PRODUCT_INDICATOR, INTEGRABLE_ABS_INDICATOR }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 14459 to 15061             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence22 where
  -- @@FIELDS
  EXPECTATION_ZERO_HALVING : thm
  POW2_SHRINK_ZERO : thm
  EXPECTATION_ZERO_BOUNDED_MEASURABLE : thm
  COND_EXP_L2_CONTRACTION : thm
  cond_variance : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence22 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence01 : MartingaleConvergence01) (BMartingaleConvergence04 : MartingaleConvergence04) (BMartingaleConvergence05 : MartingaleConvergence05) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence20 : MartingaleConvergence20) (BMartingaleConvergence21 : MartingaleConvergence21) :
    ExceptT String IO MartingaleConvergence22 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, new_definition, .. } := D
  let { EQ_SYM_EQ, ETA_AX, EXPECTATION_ABS_BOUND, EXPECTATION_ADD, EXPECTATION_CMUL,
        EXPECTATION_EXT, EXPECTATION_MONO, EXPECTATION_POS, EXPECTATION_SUB,
        FUN_EQ_THM, INTEGRABLE_ABS, INTEGRABLE_ADD, INTEGRABLE_CMUL,
        INTEGRABLE_CMUL_ALT, INTEGRABLE_DOMINATED, INTEGRABLE_MUL_INDICATOR_FN,
        INTEGRABLE_SIMPLE, INTEGRABLE_SUB, IN_ELIM_THM, IN_INTER, IN_UNIONS, .. } := D.core1
  let { MEASURABLE_WRT_CONST, MEASURABLE_WRT_GE, MEASURABLE_WRT_IMP_RV,
        RANDOM_VARIABLE_SQUARE, RANDOM_VARIABLE_SUB, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ADD_LDISTRIB, REAL_ADD_RID, REAL_ARCH_POW2, .. } := D.core2
  let { REAL_DIV_1, REAL_DIV_RMUL, REAL_INV_MUL, REAL_LE_ADD, REAL_LE_LMUL,
        REAL_LE_MUL, REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_SQUARE,
        REAL_LE_TRANS, REAL_LT_RMUL, REAL_MUL_ASSOC, REAL_MUL_LINV, REAL_MUL_RID,
        REAL_MUL_RZERO, REAL_MUL_SYM, REAL_POW_2, REAL_POW_LT, REAL_POW_NZ,
        SIGMA_ALGEBRA_INTER, .. } := D.core3
  let { SIMPLE_RV_ABS, SIMPLE_RV_BOUNDED, SIMPLE_RV_SQUARE, SUBSET,
        SUB_SIGMA_ALGEBRA_CARRIER_IN, SUB_SIGMA_ALGEBRA_IN_EVENTS, indicator_fn,
        integrable, prob_carrier, real_div, real_pow, sub_sigma_algebra, .. } := D.core4
  let { MEASURABLE_WRT_LT, .. } := BMartingaleConvergence01
  let { COND_EXP_MEASURABLE_WRT, COND_EXP_SIMPLE_RV, .. } := BMartingaleConvergence04
  let { COND_EXP_CONDITIONING, .. } := BMartingaleConvergence05
  let { MEASURABLE_WRT_ADD, MEASURABLE_WRT_SUB, .. } := BMartingaleConvergence10
  let { INTEGRABLE_MUL_BOUNDED, .. } := BMartingaleConvergence20
  let { INTEGRABLE_ABS_INDICATOR, INTEGRABLE_PRODUCT_INDICATOR, .. } := BMartingaleConvergence21
  -- @@SCOPE END

  let EXPECTATION_ZERO_HALVING ← prove
    r"!p G (h:A->real).
    sub_sigma_algebra p G /\ integrable p h /\
    (!B. B IN G ==>
       expectation p (\x. h x * indicator_fn B x) = &0)
    ==> !n K phi A.
          measurable_wrt p G phi /\ A IN G /\ &0 <= K /\
          (!x. x IN prob_carrier p /\ x IN A ==> abs(phi x) <= K)
          ==> abs(expectation p (\x. h x * phi x * indicator_fn A x))
              <= K / &2 pow n *
                 expectation p (\x. abs(h x) * indicator_fn A x)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"sigma_algebra (G:(A->bool)->bool)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra], ALL_TAC] THEN INDUCT_TAC THEN REPEAT STRIP_TAC THENL [REWRITE_TAC [real_pow, REAL_DIV_1] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. h x * phi x * indicator_fn A x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_PRODUCT_INDICATOR THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. abs(h x) * indicator_fn A x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation p (\x:A. abs(h x * phi x * indicator_fn A x))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_ABS_BOUND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"K * expectation p (\x:A. abs(h x) * indicator_fn A x) =
      expectation p (\x. K * (abs(h x) * indicator_fn A x))") SUBST1_TAC THENL [ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN MATCH_MP_TAC EXPECTATION_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. K * (abs(h x) * indicator_fn A x)) =
                   (\x. K * (\y. abs(h y) * indicator_fn A y) x)") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_CMUL_ALT THEN ASM_REWRITE_TAC [], BETA_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(indicator_fn A (x:A)) = indicator_fn A x") SUBST1_TAC THENL [REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REWRITE_TAC [REAL_ABS_NUM], ALL_TAC] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"K * abs((h:A->real) x) = abs(h x) * K") SUBST1_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], REAL_ARITH_TAC], REWRITE_TAC [REAL_MUL_RZERO, REAL_LE_REFL]]], ABBREV_TAC (← q r"Apos = (A:A->bool) INTER {x | x IN prob_carrier p /\ phi x >= &0}") THEN ABBREV_TAC (← q r"Aneg = (A:A->bool) INTER {x:A | x IN prob_carrier p /\ phi x < &0}") THEN SUBGOAL_THEN (← q r"(Apos:A->bool) IN G") ASSUME_TAC THENL [EXPAND_TAC "Apos" THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_GE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(Aneg:A->bool) IN G") ASSUME_TAC THENL [EXPAND_TAC "Aneg" THEN MATCH_MP_TAC SIGMA_ALGEBRA_INTER THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_LT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) SUBSET prob_carrier p") ASSUME_TAC THENL [REWRITE_TAC [prob_carrier, SUBSET, IN_UNIONS] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(Apos:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(Aneg:A->bool) IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_IN_EVENTS THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p /\ x IN Apos
     ==> abs(phi x - K / &2) <= K / &2") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN A /\ phi x >= &0") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"(x:A) IN Apos") THEN EXPAND_TAC "Apos" THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs((phi:A->real) x) <= K") ASSUME_TAC THENL [UNDISCH_TAC (← q r"!x:A. x IN prob_carrier p /\ x IN A ==> abs(phi x) <= K") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"(phi:A->real) x >= &0") THEN UNDISCH_TAC (← q r"abs((phi:A->real) x) <= K") THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p /\ x IN Aneg
     ==> abs(phi x + K / &2) <= K / &2") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(x:A) IN A /\ phi x < &0") STRIP_ASSUME_TAC THENL [UNDISCH_TAC (← q r"(x:A) IN Aneg") THEN EXPAND_TAC "Aneg" THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"abs((phi:A->real) x) <= K") ASSUME_TAC THENL [UNDISCH_TAC (← q r"!x:A. x IN prob_carrier p /\ x IN A ==> abs(phi x) <= K") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [], UNDISCH_TAC (← q r"(phi:A->real) x < &0") THEN UNDISCH_TAC (← q r"abs((phi:A->real) x) <= K") THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p G (\x:A. phi x - K / &2)") ASSUME_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p G (\x:A. phi x + K / &2)") ASSUME_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. h x * phi x * indicator_fn A x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_PRODUCT_INDICATOR THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. h x * (phi x - K / &2) * indicator_fn Apos x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_PRODUCT_INDICATOR THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K / &2") THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. h x * (phi x + K / &2) * indicator_fn Aneg x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_PRODUCT_INDICATOR THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K / &2") THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. abs(h x) * indicator_fn A x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. abs(h x) * indicator_fn Apos x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. abs(h x) * indicator_fn Aneg x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. h x * indicator_fn Apos x) = &0") ASSUME_TAC THENL [UNDISCH_TAC (← q r"!B:A->bool. B IN G ==>
      expectation p (\x. h x * indicator_fn B x) = &0") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"Apos:A->bool"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. h x * indicator_fn Aneg x) = &0") ASSUME_TAC THENL [UNDISCH_TAC (← q r"!B:A->bool. B IN G ==>
      expectation p (\x. h x * indicator_fn B x) = &0") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"Aneg:A->bool"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. h x * phi x * indicator_fn A x) =
      expectation p (\x. h x * (phi x - K / &2) * indicator_fn Apos x) +
      expectation p (\x. h x * (phi x + K / &2) * indicator_fn Aneg x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"integrable p (\x:A. h x * indicator_fn Apos x)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. h x * indicator_fn Apos x) =
                    (\x. h x * indicator_fn Apos x)") SUBST1_TAC THENL [REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. h x * indicator_fn Aneg x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p /\ x IN Apos ==> abs(phi x) <= K") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN UNDISCH_TAC (← q r"!x:A. x IN prob_carrier p /\ x IN A ==> abs(phi x) <= K") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN UNDISCH_TAC (← q r"(x:A) IN Apos") THEN EXPAND_TAC "Apos" THEN REWRITE_TAC [IN_INTER] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p /\ x IN Aneg ==> abs(phi x) <= K") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN UNDISCH_TAC (← q r"!x:A. x IN prob_carrier p /\ x IN A ==> abs(phi x) <= K") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN UNDISCH_TAC (← q r"(x:A) IN Aneg") THEN EXPAND_TAC "Aneg" THEN REWRITE_TAC [IN_INTER] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. h x * phi x * indicator_fn Apos x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_PRODUCT_INDICATOR THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. h x * phi x * indicator_fn Aneg x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_PRODUCT_INDICATOR THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. h x * phi x * indicator_fn A x) =
       expectation p (\x. h x * phi x * indicator_fn Apos x) +
       expectation p (\x. h x * phi x * indicator_fn Aneg x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. h x * phi x * indicator_fn A x) =
        (\x. h x * phi x * indicator_fn Apos x +
             h x * phi x * indicator_fn Aneg x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [(← GSYM REAL_ADD_LDISTRIB)] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "Apos" THEN EXPAND_TAC "Aneg" THEN REWRITE_TAC [indicator_fn, IN_INTER, IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"(x:A) IN A") THEN ASM_REWRITE_TAC [] THENL [ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THENL [ASM_CASES_TAC (← q r"(phi:A->real) x >= &0") THEN ASM_REWRITE_TAC [] THENL [SUBGOAL_THEN (← q r"~((phi:A->real) x < &0)") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], SUBGOAL_THEN (← q r"(phi:A->real) x < &0") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]], ASM_MESON_TAC [SUBSET]], REAL_ARITH_TAC], MATCH_MP_TAC EXPECTATION_ADD THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. h x * phi x * indicator_fn Apos x) =
       expectation p (\x. h x * (phi x - K / &2) * indicator_fn Apos x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. h x * phi x * indicator_fn Apos x) =
        (\x. h x * (phi x - K / &2) * indicator_fn Apos x +
             K / &2 * (h x * indicator_fn Apos x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. h x * (phi x - K / &2) * indicator_fn Apos x"), (← q r"\x:A. K / &2 * (h:A->real) x * indicator_fn (Apos:A->bool) x")] EXPECTATION_ADD) THEN CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL_ALT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"K / &2"), (← q r"\x:A. (h:A->real) x * indicator_fn (Apos:A->bool) x")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_ADD_RID], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. h x * phi x * indicator_fn Aneg x) =
       expectation p (\x. h x * (phi x + K / &2) * indicator_fn Aneg x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. h x * phi x * indicator_fn Aneg x) =
        (\x. h x * (phi x + K / &2) * indicator_fn Aneg x +
             --(K / &2) * (h x * indicator_fn Aneg x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. h x * (phi x + K / &2) * indicator_fn Aneg x"), (← q r"\x:A. --(K / &2) * (h:A->real) x * indicator_fn (Aneg:A->bool) x")] EXPECTATION_ADD) THEN CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL_ALT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"--(K / &2)"), (← q r"\x:A. (h:A->real) x * indicator_fn (Aneg:A->bool) x")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONV_TAC (ONCE_DEPTH_CONV BETA_CONV) THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_ADD_RID], ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs(expectation p (\x:A. h x * (phi x - K / &2) * indicator_fn Apos x)) +
      abs(expectation p (\x. h x * (phi x + K / &2) * indicator_fn Aneg x))") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(expectation p (\x:A. h x * (phi x - K / &2) * indicator_fn Apos x)) <=
      (K / &2) / &2 pow n *
      expectation p (\x. abs(h x) * indicator_fn Apos x)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"K / &2"), (← q r"\x:A. phi x - K / &2"), (← q r"Apos:A->bool")])) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(expectation p (\x:A. h x * (phi x + K / &2) * indicator_fn Aneg x)) <=
      (K / &2) / &2 pow n *
      expectation p (\x. abs(h x) * indicator_fn Aneg x)") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPECL [(← q r"K / &2"), (← q r"\x:A. phi x + K / &2"), (← q r"Aneg:A->bool")])) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(K / &2) / &2 pow n *
      expectation p (\x:A. abs(h x) * indicator_fn Apos x) +
      (K / &2) / &2 pow n *
      expectation p (\x. abs(h x) * indicator_fn Aneg x)") THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [(← GSYM REAL_ADD_LDISTRIB)] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. abs(h x) * indicator_fn Apos x) +
      expectation p (\x. abs(h x) * indicator_fn Aneg x) =
      expectation p (\x. abs(h x) * indicator_fn A x)") SUBST1_TAC THENL [ONCE_REWRITE_TAC [EQ_SYM_EQ] THEN SUBGOAL_THEN (← q r"(\x:A. abs(h x) * indicator_fn A x) =
       (\x. abs(h x) * indicator_fn Apos x +
            abs(h x) * indicator_fn Aneg x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [(← GSYM REAL_ADD_LDISTRIB)] THEN AP_TERM_TAC THEN EXPAND_TAC "Apos" THEN EXPAND_TAC "Aneg" THEN REWRITE_TAC [indicator_fn, IN_INTER, IN_ELIM_THM] THEN ASM_CASES_TAC (← q r"(x:A) IN A") THEN ASM_REWRITE_TAC [] THENL [ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THENL [ASM_CASES_TAC (← q r"(phi:A->real) x >= &0") THEN ASM_REWRITE_TAC [] THENL [SUBGOAL_THEN (← q r"~((phi:A->real) x < &0)") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, REAL_ARITH_TAC], SUBGOAL_THEN (← q r"(phi:A->real) x < &0") (fun th => REWRITE_TAC [th]) THENL [ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]], ASM_MESON_TAC [SUBSET]], REAL_ARITH_TAC], MATCH_MP_TAC EXPECTATION_ADD THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"(K / &2) / &2 pow n = K / &2 pow (SUC n)") SUBST1_TAC THENL [REWRITE_TAC [real_pow, real_div, REAL_INV_MUL] THEN REAL_ARITH_TAC, REAL_ARITH_TAC]])

  let POW2_SHRINK_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"(a * (b * c)) * d = (a * b) * (c * d):real")
    let r2 ← REAL_ARITH (← q r"(a * c) * b = (a * b) * c:real")
    prove
      r"(!n. abs x <= K / &2 pow n * C) /\ &0 <= C ==> x = &0"
      (STRIP_TAC THEN ASM_CASES_TAC (← q r"abs(x:real) = &0") THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < abs(x:real)") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < K * C") ASSUME_TAC THENL [FIRST_ASSUM (MP_TAC o (SPEC (← q r"0"))) THEN REWRITE_TAC [real_pow, REAL_DIV_1] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPEC (← q r"K * C * inv(abs(x:real))") REAL_ARCH_POW2) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN FIRST_ASSUM (MP_TAC o (SPEC (← q r"N:num"))) THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"~(&2 pow N = &0)") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_NZ THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"K / &2 pow N * &2 pow N = K") ASSUME_TAC THENL [MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 < &2 pow N") ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"abs(x:real) * &2 pow N <= (K / &2 pow N * C) * &2 pow N") MP_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(K / &2 pow N * C) * &2 pow N = K * C") SUBST1_TAC THENL [ONCE_REWRITE_TAC [r2] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(K * C * inv(abs(x:real))) * abs x < &2 pow N * abs x") MP_TAC THENL [MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(K * C * inv(abs(x:real))) * abs x = K * C") SUBST1_TAC THENL [ONCE_REWRITE_TAC [r1] THEN SUBGOAL_THEN (← q r"inv(abs(x:real)) * abs x = &1") SUBST1_TAC THENL [MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REWRITE_TAC [], REWRITE_TAC [REAL_MUL_RID]], ALL_TAC] THEN DISCH_TAC THEN UNDISCH_TAC (← q r"abs(x:real) * &2 pow N <= K * C") THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN ASM_REAL_ARITH_TAC)

  let EXPECTATION_ZERO_BOUNDED_MEASURABLE ← prove
    r"!p:A prob_space G (h:A->real) (phi:A->real) K.
    sub_sigma_algebra p G /\ integrable p h /\
    (!B. B IN G ==> expectation p (\x. h x * indicator_fn B x) = &0) /\
    measurable_wrt p G phi /\ &0 <= K /\
    (!x. x IN prob_carrier p ==> abs(phi x) <= K)
    ==> expectation p (\x. h x * phi x) = &0"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MP_TAC (← INST [((← q r"expectation p (\x:A. (h:A->real) x * (phi:A->real) x)"), (← q r"x:real")), ((← q r"expectation p (\x:A. abs((h:A->real) x))"), (← q r"C:real"))] POW2_SHRINK_ZERO) THEN ANTS_TAC THENL [CONJ_TAC THENL [GEN_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"h:A->real")] EXPECTATION_ZERO_HALVING) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"n:num"), (← q r"K:real"), (← q r"phi:A->real"), (← q r"prob_carrier(p:A prob_space)")])) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"prob_carrier(p:A prob_space) IN G") ASSUME_TAC THENL [MATCH_MP_TAC SUB_SIGMA_ALGEBRA_CARRIER_IN THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. h x * phi x * indicator_fn (prob_carrier p) x) =
       expectation p (\x. h x * phi x)") (fun th => REWRITE_TAC [th]) THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. abs(h x) * indicator_fn (prob_carrier p) x) =
       expectation p (\x. abs(h x))") (fun th => REWRITE_TAC [th]) THEN MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC, MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_POS]]], SIMP_TAC []])

  let COND_EXP_L2_CONTRACTION ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= (x + c) * (x + c) /\ &0 <= (x - c) * (x - c)
        ==> (x - c) * (x - c) <= &2 * (x * x + c * c)")
    let r2 ← REAL_ARITH (← q r"&0 <= a /\ a <= b /\ &0 <= b ==> abs a <= abs b")
    let r3 ← REAL_ARITH (← q r"&0 <= a - b ==> b <= a")
    let r4 ← REAL_ARITH (← q r"x <= M ==> x <= max M (&0)")
    prove
      r"!p:A prob_space G (X:A->real).
       sub_sigma_algebra p G /\ FINITE G /\
       integrable p X /\ integrable p (\x. X x pow 2)
       ==> expectation p (\x. cond_exp p G X x pow 2) <=
           expectation p (\x. X x pow 2)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_rv p (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC COND_EXP_SIMPLE_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SIMPLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p G (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?K. &0 <= K /\ !z:A. z IN prob_carrier p
           ==> abs(cond_exp p G (X:A->real) z) <= K") (X_CHOOSE_THEN (← q r"K:real") STRIP_ASSUME_TAC) THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. abs(cond_exp p G (X:A->real) x)")] SIMPLE_RV_BOUNDED) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:real")) THEN EXISTS_TAC (← q r"max M (&0)") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ASM_MESON_TAC [r4]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p
        (\x:A. ((X:A->real) x - cond_exp p G X x) * cond_exp p G X x) = &0") (LABEL_TAC "orth") THENL [MATCH_MP_TAC EXPECTATION_ZERO_BOUNDED_MEASURABLE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN X_GEN_TAC (← q r"B:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"B IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((X:A->real) x - cond_exp p G X x) * indicator_fn B x) =
        (\x. X x * indicator_fn B x - cond_exp p G X x * indicator_fn B x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:A->real) x * indicator_fn (B:A->bool) x"), (← q r"\x:A. cond_exp p G (X:A->real) x * indicator_fn (B:A->bool) x")] EXPECTATION_SUB) THEN ANTS_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"B:A->bool")] COND_EXP_CONDITIONING) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC r3 THEN SUBGOAL_THEN (← q r"integrable p (\x:A. cond_exp p G (X:A->real) x pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SIMPLE THEN MATCH_MP_TAC SIMPLE_RV_SQUARE THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:A->real) x pow 2"), (← q r"\x:A. cond_exp p G (X:A->real) x pow 2")] EXPECTATION_SUB) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN (SUBST1_TAC o GSYM) THEN SUBGOAL_THEN (← q r"(\x:A. (X:A->real) x pow 2 - cond_exp p G X x pow 2) =
       (\x. (X x - cond_exp p G X x) pow 2 +
            &2 * (X x - cond_exp p G X x) * cond_exp p G X x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"w:A") THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. ((X:A->real) x - cond_exp p G X x) pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. &2 * ((X:A->real) x pow 2 +
       cond_exp p G X x pow 2)") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SQUARE THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [ASM_MESON_TAC [integrable], MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [ETA_AX]], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r2 THEN REWRITE_TAC [REAL_LE_POW_2] THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC r1 THEN REWRITE_TAC [REAL_LE_SQUARE], MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC [REAL_LE_POW_2]]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. ((X:A->real) x - cond_exp p G X x) *
        cond_exp p G X x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. ((X:A->real) x - cond_exp p G X x) pow 2"), (← q r"\x:A. &2 * ((X:A->real) x - cond_exp p G X x) * cond_exp p G X x")] EXPECTATION_ADD) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"&2"), (← q r"\x:A. ((X:A->real) x - cond_exp p G X x) * cond_exp p G X x")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO, REAL_ADD_RID] THEN MATCH_MP_TAC EXPECTATION_POS THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [REAL_LE_POW_2])

  let cond_variance ← new_definition
    r"cond_variance (p:A prob_space) (G:(A->bool)->bool) (X:A->real) =
   cond_exp p G (\x. (X x - cond_exp p G X x) pow 2)"

  -- @@RETURN BEGIN
  return { EXPECTATION_ZERO_HALVING, POW2_SHRINK_ZERO,
           EXPECTATION_ZERO_BOUNDED_MEASURABLE, COND_EXP_L2_CONTRACTION, cond_variance }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 15066 to 15596             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence23 where
  -- @@FIELDS
  LAW_OF_TOTAL_VARIANCE : thm
  SHIFTED_FILTRATION : thm
  MEASURABLE_WRT_MAX_CONST : thm
  MEASURABLE_WRT_INV_GE_ONE : thm
  EXPECTATION_ABS_FROM_SQUARE : thm
  EXPECTATION_AE_ZERO : thm
  EXPECTATION_ZERO_AE_BOUNDED_MEASURABLE : thm
  EXPECTATION_MONO_AE : thm
  COND_EXP_INDICATOR_BOUNDED_AE : thm
  MEASURABLE_WRT_MIN_CONST : thm
  MARTINGALE_DIFF_ORTHOGONAL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence23 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence04 : MartingaleConvergence04) (BMartingaleConvergence05 : MartingaleConvergence05) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence11 : MartingaleConvergence11) (BMartingaleConvergence13 : MartingaleConvergence13) (BMartingaleConvergence20 : MartingaleConvergence20) (BMartingaleConvergence22 : MartingaleConvergence22) :
    ExceptT String IO MartingaleConvergence23 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, REAL_ARITH, REAL_ARITH_TAC, .. } := D
  let { ALMOST_SURELY_INTER, ALMOST_SURELY_SUBSET, ETA_AX, EXPECTATION_ADD,
        EXPECTATION_CMUL, EXPECTATION_CONST, EXPECTATION_EXT, EXPECTATION_MONO,
        EXPECTATION_POS, EXPECTATION_SUB, EXTENSION, FUN_EQ_THM, INTEGRABLE_ABS,
        INTEGRABLE_ADD, INTEGRABLE_CMUL, INTEGRABLE_CONST, INTEGRABLE_DOMINATED,
        INTEGRABLE_INDICATOR, INTEGRABLE_MAX, INTEGRABLE_MUL_INDICATOR_FN,
        INTEGRABLE_NEG, INTEGRABLE_SIMPLE, INTEGRABLE_SUB, IN_ELIM_THM, IN_INTER, .. } := D.core1
  let { MEASURABLE_WRT_CONST, MEASURABLE_WRT_GE, MEASURABLE_WRT_IMP_RV, NOT_IN_EMPTY,
        RANDOM_VARIABLE_SQUARE, RANDOM_VARIABLE_SUB, REAL_ABS_BOUNDS, .. } := D.core2
  let { REAL_INV_LE_1, REAL_LE_ADD, REAL_LE_LINV, REAL_LE_MUL, REAL_LE_POW_2,
        REAL_LE_SQUARE, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_01, REAL_LT_INV,
        REAL_MAX_LE, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_POW2_ABS,
        REAL_POW_2, REAL_SUB_RZERO, SIGMA_ALGEBRA_EMPTY, .. } := D.core3
  let { SIMPLE_RV_ABS, SIMPLE_RV_BOUNDED, SIMPLE_RV_SQUARE, SUBSET,
        SUB_SIGMA_ALGEBRA_CARRIER_IN, SUB_SIGMA_ALGEBRA_IN_EVENTS, VARIANCE_ALT,
        almost_surely, filtration, indicator_fn, integrable, measurable_wrt,
        null_event, real_ge, real_max, real_min, sub_sigma_algebra, .. } := D.core4
  let { COND_EXP_MEASURABLE_WRT, COND_EXP_SIMPLE_RV,
        EXPECTATION_MUL_INDICATOR_ZERO_PROB, .. } := BMartingaleConvergence04
  let { COND_EXP_CONDITIONING, COND_EXP_TOWER, .. } := BMartingaleConvergence05
  let { GEN_COND_EXP_CONDITIONING, GEN_COND_EXP_INTEGRABLE, MEASURABLE_WRT_NEG, .. } := BMartingaleConvergence09
  let { GEN_COND_EXP_NONNEG, MEASURABLE_WRT_SUB, .. } := BMartingaleConvergence10
  let { GEN_COND_EXP_MONOTONE, .. } := BMartingaleConvergence11
  let { GEN_COND_EXP_CONST, .. } := BMartingaleConvergence13
  let { INTEGRABLE_MUL_BOUNDED, .. } := BMartingaleConvergence20
  let { COND_EXP_L2_CONTRACTION, EXPECTATION_ZERO_BOUNDED_MEASURABLE, cond_variance, .. } := BMartingaleConvergence22
  -- @@SCOPE END

  let LAW_OF_TOTAL_VARIANCE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"x <= M ==> x <= max M (&0)")
    let r2 ← REAL_ARITH (← q r"&0 <= (x + c) * (x + c) /\ &0 <= (x - c) * (x - c)
        ==> (x - c) * (x - c) <= &2 * (x * x + c * c)")
    let r3 ← REAL_ARITH (← q r"&0 <= a /\ a <= b /\ &0 <= b ==> abs a <= abs b")
    prove
      r"!p:A prob_space G (X:A->real).
       sub_sigma_algebra p G /\ FINITE G /\
       integrable p X /\ integrable p (\x. X x pow 2)
       ==> variance p X =
           expectation p (cond_variance p G X) +
           variance p (cond_exp p G X)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"simple_rv p (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC COND_EXP_SIMPLE_RV THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SIMPLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. cond_exp p G (X:A->real) x pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SIMPLE THEN MATCH_MP_TAC SIMPLE_RV_SQUARE THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (cond_exp p G (X:A->real)) = expectation p X") (LABEL_TAC "tower") THENL [MATCH_MP_TAC COND_EXP_TOWER THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. ((X:A->real) x - cond_exp p G X x) pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_DOMINATED THEN EXISTS_TAC (← q r"\x:A. &2 * ((X:A->real) x pow 2 +
       cond_exp p G X x pow 2)") THEN SUBGOAL_THEN (← q r"measurable_wrt p G (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SQUARE THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [ASM_MESON_TAC [integrable], MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [ETA_AX]], MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"w:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r3 THEN REWRITE_TAC [REAL_LE_POW_2] THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POW_2] THEN MATCH_MP_TAC r2 THEN REWRITE_TAC [REAL_LE_SQUARE], MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC [REAL_LE_POW_2]]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (cond_variance p G (X:A->real)) =
       expectation p (\x. (X x - cond_exp p G X x) pow 2)") SUBST1_TAC THENL [REWRITE_TAC [cond_variance] THEN MATCH_MP_TAC COND_EXP_TOWER THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. ((X:A->real) x - cond_exp p G X x) pow 2) =
       expectation p (\x. X x pow 2) -
       expectation p (\x. cond_exp p G X x pow 2)") SUBST1_TAC THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real")] COND_EXP_L2_CONTRACTION) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"measurable_wrt p G (cond_exp p G (X:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?K. &0 <= K /\ !z:A. z IN prob_carrier p
            ==> abs(cond_exp p G (X:A->real) z) <= K") (X_CHOOSE_THEN (← q r"K:real") STRIP_ASSUME_TAC) THENL [MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"\x:A. abs(cond_exp p G (X:A->real) x)")] SIMPLE_RV_BOUNDED) THEN ANTS_TAC THENL [MATCH_MP_TAC SIMPLE_RV_ABS THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:real")) THEN EXISTS_TAC (← q r"max M (&0)") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ASM_MESON_TAC [r1]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p
         (\x:A. ((X:A->real) x - cond_exp p G X x) * cond_exp p G X x) = &0") (LABEL_TAC "orth") THENL [MATCH_MP_TAC EXPECTATION_ZERO_BOUNDED_MEASURABLE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN X_GEN_TAC (← q r"B:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"B IN prob_events (p:A prob_space)") ASSUME_TAC THENL [ASM_MESON_TAC [sub_sigma_algebra, SUBSET], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((X:A->real) x - cond_exp p G X x) * indicator_fn B x) =
         (\x. X x * indicator_fn B x - cond_exp p G X x * indicator_fn B x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:A->real) x * indicator_fn (B:A->bool) x"), (← q r"\x:A. cond_exp p G (X:A->real) x * indicator_fn (B:A->bool) x")] EXPECTATION_SUB) THEN ANTS_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← SPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"X:A->real"), (← q r"B:A->bool")] COND_EXP_CONDITIONING) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. ((X:A->real) x - cond_exp p G X x) *
         cond_exp p G X x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((X:A->real) x - cond_exp p G X x) pow 2) =
        (\x. X x pow 2 - &2 * (X x - cond_exp p G X x) * cond_exp p G X x -
             cond_exp p G X x pow 2)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"w:A") THEN REWRITE_TAC [REAL_POW_2] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:A->real) x pow 2 -
         &2 * (X x - cond_exp p G X x) * cond_exp p G X x"), (← q r"\x:A. cond_exp p G (X:A->real) x pow 2")] EXPECTATION_SUB) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:A->real) x pow 2"), (← q r"\x:A. &2 * ((X:A->real) x - cond_exp p G X x) * cond_exp p G X x")] EXPECTATION_SUB) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"&2"), (← q r"\x:A. ((X:A->real) x - cond_exp p G X x) * cond_exp p G X x")] EXPECTATION_CMUL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN BETA_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RZERO] THEN REAL_ARITH_TAC, ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"X:A->real")] VARIANCE_ALT) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"cond_exp p G (X:A->real)")] VARIANCE_ALT) THEN ASM_REWRITE_TAC [ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN USE_THEN "tower" (fun th => REWRITE_TAC [th]) THEN REAL_ARITH_TAC)

  let SHIFTED_FILTRATION ← prove
    r"!p:A prob_space FF.
     filtration p FF ==> filtration p (\n. FF(SUC n))"
    (REWRITE_TAC [filtration] THEN REPEAT STRIP_TAC THENL [ASM_SIMP_TAC [], FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC])

  let MEASURABLE_WRT_MAX_CONST ← prove
    r"!p:A prob_space G f c.
     sub_sigma_algebra p G /\ measurable_wrt p G f
     ==> measurable_wrt p G (\x. max (f x) c)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN ASM_CASES_TAC (← q r"v < c") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ max (f x) c <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY, REAL_MAX_LE] THEN GEN_TAC THEN ASM_REAL_ARITH_TAC, ASM_MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_EMPTY]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ max (f x) c <= v} =
     {x | x IN prob_carrier p /\ f x <= v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, REAL_MAX_LE] THEN GEN_TAC THEN EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC, UNDISCH_TAC (← q r"measurable_wrt (p:A prob_space) G (f:A->real)") THEN REWRITE_TAC [measurable_wrt] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"v:real"))) THEN REWRITE_TAC []]])

  let MEASURABLE_WRT_INV_GE_ONE ← prove
    r"!p:A prob_space G f.
     sub_sigma_algebra p G /\ measurable_wrt p G f /\
     (!x. x IN prob_carrier p ==> &1 <= f x)
     ==> measurable_wrt p G (\x. inv(f x))"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [measurable_wrt] THEN X_GEN_TAC (← q r"v:real") THEN ASM_CASES_TAC (← q r"v <= &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ inv(f x) <= v} = {}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < inv((f:A->real) x)") MP_TAC THENL [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ASM_SIMP_TAC []], ASM_REAL_ARITH_TAC], ASM_MESON_TAC [sub_sigma_algebra, SIGMA_ALGEBRA_EMPTY]], SUBGOAL_THEN (← q r"&0 < v") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_CASES_TAC (← q r"&1 <= v") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ inv(f x) <= v} =
      prob_carrier p") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [SIMP_TAC [], DISCH_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_SIMP_TAC []], ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_CARRIER_IN]], SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ inv(f x) <= v} =
      {x | x IN prob_carrier p /\ f x >= inv v}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM, real_ge] THEN X_GEN_TAC (← q r"x:A") THEN EQ_TAC THENL [STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_LINV THEN CONJ_TAC THENL [ASM_MESON_TAC [REAL_LTE_TRANS, REAL_LT_01], ASM_REWRITE_TAC []], STRIP_TAC THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_LINV THEN ASM_REWRITE_TAC []], MATCH_MP_TAC MEASURABLE_WRT_GE THEN ASM_REWRITE_TAC []]]])

  let EXPECTATION_ABS_FROM_SQUARE ← prove
    r"!p:A prob_space f.
     integrable p f /\ integrable p (\x. f x pow 2)
     ==> expectation p (\x. abs(f x)) <=
         (expectation p (\x. f x pow 2) + &1) / &2"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space) (\x:A. ((f:A->real) x pow 2 + &1) / &2)") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x pow 2 + &1) / &2) =
      (\x. inv(&2) * (f x pow 2 + &1))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [INTEGRABLE_CONST]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MP_TAC (← SPEC (← q r"abs((f:A->real) x) - &1") REAL_LE_POW_2) THEN REWRITE_TAC [REAL_POW2_ABS] THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x pow 2 + &1) / &2) =
     (\x. inv(&2) * (f x pow 2 + &1))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. inv(&2) * ((f:A->real) x pow 2 + &1)) =
     inv(&2) * expectation p (\x. f x pow 2 + &1)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_CMUL THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [INTEGRABLE_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. (f:A->real) x pow 2 + &1) =
     expectation p (\x. f x pow 2) + &1") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. (f:A->real) x pow 2 + &1) =
      expectation p (\x. f x pow 2) + expectation p (\x:A. &1)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_ADD THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [INTEGRABLE_CONST], REWRITE_TAC [EXPECTATION_CONST]], REAL_ARITH_TAC]])

  let EXPECTATION_AE_ZERO ← prove
    r"!p:A prob_space f.
    integrable p f /\ almost_surely p {x | f x = &0}
    ==> expectation p f = &0"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [almost_surely])) THEN REWRITE_TAC [null_event, IN_ELIM_THM] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (f:A->real) =
     expectation p (\x. f x * indicator_fn (n:A->bool) x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN ASM_CASES_TAC (← q r"(f:A->real) x = &0") THENL [ASM_REWRITE_TAC [REAL_MUL_LZERO], ALL_TAC] THEN SUBGOAL_THEN (← q r"(x:A) IN n") ASSUME_TAC THENL [UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\ ~(f x = &0)} SUBSET n") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC [REAL_MUL_RID]], MATCH_MP_TAC EXPECTATION_MUL_INDICATOR_ZERO_PROB THEN ASM_REWRITE_TAC []])

  let EXPECTATION_ZERO_AE_BOUNDED_MEASURABLE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"a <= K /\ --K <= K ==> max a (--K) <= K")
    let r2 ← REAL_ARITH (← q r"--K <= max (min (phi:real) K) (--K) /\
      max (min phi K) (--K) <= K
      ==> abs(max (min phi K) (--K)) <= K")
    prove
      r"!p:A prob_space G (h:A->real) (phi:A->real) K.
      sub_sigma_algebra p G /\ integrable p h /\
      (!B. B IN G ==> expectation p (\x. h x * indicator_fn B x) = &0) /\
      measurable_wrt p G phi /\
      integrable p (\x. h x * phi x) /\
      &0 <= K /\ almost_surely p {x | abs(phi x) <= K}
      ==> expectation p (\x. h x * phi x) = &0"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"phi_K = \x:A. max (min ((phi:A->real) x) K) (--K)") THEN SUBGOAL_THEN (← q r"measurable_wrt (p:A prob_space) G (phi_K:A->real)") ASSUME_TAC THENL [EXPAND_TAC "phi_K" THEN MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\x:A. min ((phi:A->real) x) K) = (\x. --(max (--phi x) (--K)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_NEG THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_NEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p ==> abs((phi_K:A->real) x) <= K") ASSUME_TAC THENL [EXPAND_TAC "phi_K" THEN GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC r2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, MATCH_MP_TAC r1 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ASM_REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. (h:A->real) x * (phi_K:A->real) x) = &0") ASSUME_TAC THENL [MATCH_MP_TAC EXPECTATION_ZERO_BOUNDED_MEASURABLE THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. (h:A->real) x * (phi:A->real) x - h x * (phi_K:A->real) x) = &0") MP_TAC THENL [MATCH_MP_TAC EXPECTATION_AE_ZERO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], REWRITE_TAC [] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | abs((phi:A->real) x) <= K}") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN REPEAT DISCH_TAC THEN EXPAND_TAC "phi_K" THEN UNDISCH_TAC (← q r"abs((phi:A->real) x) <= K") THEN REWRITE_TAC [REAL_ABS_BOUNDS] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"min ((phi:A->real) x) K = phi x") SUBST1_TAC THENL [REWRITE_TAC [real_min] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"max ((phi:A->real) x) (--K) = phi x") SUBST1_TAC THENL [REWRITE_TAC [real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC, REAL_ARITH_TAC]], DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. (h:A->real) x * (phi:A->real) x) =
        expectation p (\x. h x * (phi_K:A->real) x) +
        expectation p (\x. h x * phi x - h x * phi_K x)") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. (h:A->real) x * (phi:A->real) x) =
        expectation p (\x. h x * (phi_K:A->real) x +
                           (h x * phi x - h x * phi_K x))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"G:(A->bool)->bool") THEN ASM_REWRITE_TAC []]], ASM_REAL_ARITH_TAC]])

  let EXPECTATION_MONO_AE ← prove
    r"!p:A prob_space f g.
    integrable p f /\ integrable p g /\
    almost_surely p {x | f x <= g x}
    ==> expectation p f <= expectation p g"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space) (\x. (g:A->real) x - (f:A->real) x)") MP_TAC THENL [ALL_TAC, MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"g:A->real"), (← q r"f:A->real")] EXPECTATION_SUB) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. (g:A->real) x - (f:A->real) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"h = \x:A. (g:A->real) x - (f:A->real) x") THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. max (--(h:A->real) x) (&0))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_NEG THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x. max ((h:A->real) x) (&0))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MAX THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (h:A->real) =
     expectation p (\x. max (h x) (&0)) -
     expectation p (\x. max (--h x) (&0))") SUBST1_TAC THENL [SUBGOAL_THEN (← q r"expectation (p:A prob_space) (h:A->real) =
     expectation p (\x. max (h x) (&0) - max (--h x) (&0))") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC EXPECTATION_SUB THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. max (--(h:A->real) x) (&0)) = &0") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_AE_ZERO THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | (f:A->real) x <= (g:A->real) x}") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN GEN_TAC THEN EXPAND_TAC "h" THEN REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN MATCH_MP_TAC EXPECTATION_POS THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC)

  let COND_EXP_INDICATOR_BOUNDED_AE ← prove
    r"!p FF (B:num->A->bool).
    filtration p FF /\ (!n. B n IN prob_events p) /\
    (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
    ==> !k. almost_surely p
      {x | &0 <= gen_cond_exp p (FF k) (\y. indicator_fn (B (SUC k)) y) x /\
           gen_cond_exp p (FF k) (\y. indicator_fn (B (SUC k)) y) x <= &1}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p ((FF:num->(A->bool)->bool) k)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\y:A. indicator_fn ((B:num->A->bool) (SUC k)) y)") ASSUME_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | &0 <= gen_cond_exp p ((FF:num->(A->bool)->bool) k)
    (\y. indicator_fn (B (SUC k)) y) x} INTER
   ({x | gen_cond_exp p (FF k) (\y. indicator_fn (B (SUC k)) y) x <=
         gen_cond_exp p (FF k) (\w:A. &1) x} INTER
    {x | gen_cond_exp p (FF k) (\w. &1) x = &1})") THEN CONJ_TAC THENL [REPEAT (MATCH_MP_TAC ALMOST_SURELY_INTER THEN CONJ_TAC) THENL [MATCH_MP_TAC GEN_COND_EXP_NONNEG THEN ASM_REWRITE_TAC [] THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC GEN_COND_EXP_MONOTONE THEN ASM_REWRITE_TAC [INTEGRABLE_CONST] THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, MATCH_MP_TAC GEN_COND_EXP_CONST THEN ASM_REWRITE_TAC []], ALL_TAC] THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN STRIP_TAC THEN FIRST_ASSUM (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC [])

  let MEASURABLE_WRT_MIN_CONST ← prove
    r"!p G (f:A->real) c.
    sub_sigma_algebra p G /\ measurable_wrt p G f
    ==> measurable_wrt p G (\x. min (f x) c)"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. min ((f:A->real) x) c) =
    (\x. --(max (--f x) (--c)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. --(max (--(f:A->real) x) (--c))) =
    (\x. &0 - max (&0 - f x) (--c))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_SUB THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_SUB THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [])

  let MARTINGALE_DIFF_ORTHOGONAL ← prove
    r"!p:A prob_space G f.
    sub_sigma_algebra p G /\ integrable p f
    ==> !A. A IN G ==>
      expectation p (\x. (f x - gen_cond_exp p G f x) *
        indicator_fn A x) = &0"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (gen_cond_exp p G (f:A->real))") ASSUME_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x - gen_cond_exp p G f x) * indicator_fn A x) =
    (\x. f x * indicator_fn A x -
         gen_cond_exp p G f x * indicator_fn A x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space) (\x. (f:A->real) x * indicator_fn A x -
      gen_cond_exp p G f x * indicator_fn A x) =
    expectation p (\x. f x * indicator_fn A x) -
    expectation p (\x. gen_cond_exp p G f x * indicator_fn A x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_SUB THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"G:(A->bool)->bool"), (← q r"f:A->real"), (← q r"A:A->bool")] GEN_COND_EXP_CONDITIONING) THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { LAW_OF_TOTAL_VARIANCE, SHIFTED_FILTRATION, MEASURABLE_WRT_MAX_CONST,
           MEASURABLE_WRT_INV_GE_ONE, EXPECTATION_ABS_FROM_SQUARE, EXPECTATION_AE_ZERO,
           EXPECTATION_ZERO_AE_BOUNDED_MEASURABLE, EXPECTATION_MONO_AE,
           COND_EXP_INDICATOR_BOUNDED_AE, MEASURABLE_WRT_MIN_CONST,
           MARTINGALE_DIFF_ORTHOGONAL }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 15628 to 16035             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence24 where
  -- @@FIELDS
  RESCALED_MAX_MARTINGALE : thm
  TRUNCATED_DIFF_EXPECTATION_ZERO : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence24 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence13 : MartingaleConvergence13) (BMartingaleConvergence20 : MartingaleConvergence20) (BMartingaleConvergence22 : MartingaleConvergence22) (BMartingaleConvergence23 : MartingaleConvergence23) :
    ExceptT String IO MartingaleConvergence24 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, REAL_ARITH, REAL_ARITH_TAC, TAUT, .. } := D
  let { ALMOST_SURELY_SUBSET, ETA_AX, EXPECTATION_ADD, FUN_EQ_THM, INTEGRABLE_BOUNDED,
        INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_INDICATOR,
        INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_SUB, INTEGRABLE_SUM, IN_ELIM_THM, LE_0, .. } := D.core1
  let { MEASURABLE_WRT_CONST, MEASURABLE_WRT_IMP_RV, MEASURABLE_WRT_MONO, REAL_ABS_INV,
        REAL_ABS_MUL, REAL_ABS_POS, REAL_ADD_LID, .. } := D.core2
  let { REAL_INV_1, REAL_LE_INV2, REAL_LE_MUL2, REAL_LE_TRANS, REAL_MUL_ASSOC,
        REAL_MUL_LZERO, REAL_SUB_REFL, .. } := D.core3
  let { SUBSET, SUB_SIGMA_ALGEBRA_IN_EVENTS, SUM_CLAUSES_NUMSEG, adapted, filtration,
        indicator_fn, martingale, real_abs, real_div, .. } := D.core4
  let { GEN_COND_EXP_INTEGRABLE, GEN_COND_EXP_MEASURABLE_WRT, .. } := BMartingaleConvergence09
  let { MEASURABLE_WRT_ADD, MEASURABLE_WRT_SUB, .. } := BMartingaleConvergence10
  let { MEASURABLE_WRT_INDICATOR, MEASURABLE_WRT_SUM, .. } := BMartingaleConvergence13
  let { INTEGRABLE_MUL_BOUNDED, MEASURABLE_WRT_MUL, .. } := BMartingaleConvergence20
  let { EXPECTATION_ZERO_BOUNDED_MEASURABLE, .. } := BMartingaleConvergence22
  let { COND_EXP_INDICATOR_BOUNDED_AE, EXPECTATION_AE_ZERO, MARTINGALE_DIFF_ORTHOGONAL,
        MEASURABLE_WRT_INV_GE_ONE, MEASURABLE_WRT_MAX_CONST, MEASURABLE_WRT_MIN_CONST,
        SHIFTED_FILTRATION, .. } := BMartingaleConvergence23
  -- @@SCOPE END

  let RESCALED_MAX_MARTINGALE ← prove
    r"!p FF (B:num->A->bool).
     filtration p FF /\ (!n. B n IN prob_events p) /\
     (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
     ==> martingale p (\n. FF(SUC n))
       (\n x. sum(0..n)
         (\k. (indicator_fn (B (SUC k)) x -
               gen_cond_exp p (FF k)
                 (\y. indicator_fn (B (SUC k)) y) x) /
              max (&1 + sum(0..k)
                (\j. gen_cond_exp p (FF j)
                  (\y. indicator_fn (B (SUC j)) y) x)) (&1)))"
    (REWRITE_TAC [martingale] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!k. sub_sigma_algebra p ((FF:num->(A->bool)->bool) k)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. integrable p (indicator_fn ((B:num->A->bool) (SUC k)))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. measurable_wrt p ((FF:num->(A->bool)->bool) k)
     (gen_cond_exp p (FF k) (indicator_fn ((B:num->A->bool) (SUC k))))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable p
     (gen_cond_exp p ((FF:num->(A->bool)->bool) k)
       (indicator_fn ((B:num->A->bool) (SUC k))))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC SHIFTED_FILTRATION THEN ASM_REWRITE_TAC [], REWRITE_TAC [adapted] THEN X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_SUM THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC MEASURABLE_WRT_MUL THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUB THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) (SUC k)") THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_INDICATOR THEN ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) k") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]], MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_SUM THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) j") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC]], X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) (SUC n)") THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_SUM THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) j") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [real_abs] THEN REAL_ARITH_TAC], REWRITE_TAC [REAL_INV_1] THEN REAL_ARITH_TAC]], X_GEN_TAC (← q r"n:num") THEN X_GEN_TAC (← q r"a:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_IN_EVENTS, filtration], ALL_TAC] THEN REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN REWRITE_TAC [ETA_AX] THEN SUBGOAL_THEN (← q r"!x:A. (sum (0..n)
       (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
             gen_cond_exp p (FF k) (indicator_fn (B (SUC k))) x) /
            max (&1 + sum (0..k)
              (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x))
            (&1)) +
      (indicator_fn (B (SUC (SUC n))) x -
       gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x) /
      max (&1 + sum (0..n)
        (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x) +
        gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x)
      (&1)) * indicator_fn a x =
     sum (0..n)
       (\k. (indicator_fn (B (SUC k)) x -
             gen_cond_exp p (FF k) (indicator_fn (B (SUC k))) x) /
            max (&1 + sum (0..k)
              (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x))
            (&1)) * indicator_fn a x +
     (indicator_fn (B (SUC (SUC n))) x -
       gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x) /
      max (&1 + sum (0..n)
        (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x) +
        gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x)
      (&1) * indicator_fn a x") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
       gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A.
       (indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
        gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x) /
       max (&1 + sum (0..n)
         (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x) +
         gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x)
       (&1) * indicator_fn a x) = &0") ASSUME_TAC THENL [REWRITE_TAC [real_div] THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) (SUC n)"), (← q r"\x:A. indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
         gen_cond_exp p ((FF:num->(A->bool)->bool) (SUC n))
           (indicator_fn (B (SUC (SUC n)))) x"), (← q r"\x:A. inv(max (&1 + sum (0..n)
         (\j. gen_cond_exp p ((FF:num->(A->bool)->bool) j)
           (indicator_fn ((B:num->A->bool) (SUC j))) x) +
         gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x)
        (&1)) * indicator_fn (a:A->bool) x"), (← q r"&1")] EXPECTATION_ZERO_BOUNDED_MEASURABLE) THEN REWRITE_TAC [REAL_MUL_ASSOC] THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [ASM_MESON_TAC [filtration], ASM_REWRITE_TAC [], X_GEN_TAC (← q r"B':A->bool") THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) (SUC n)"), (← q r"indicator_fn ((B:num->A->bool) (SUC (SUC n)))")] MARTINGALE_DIFF_ORTHOGONAL) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"B':A->bool"))) THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_MUL THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_ADD THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUM THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) j") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_INDICATOR THEN ASM_REWRITE_TAC []], REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * &1") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN CONJ_TAC THENL [REWRITE_TAC [REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [real_abs] THEN REAL_ARITH_TAC], REWRITE_TAC [REAL_INV_1] THEN REAL_ARITH_TAC], REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], REAL_ARITH_TAC]], REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A.
       sum (0..n)
         (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
               gen_cond_exp p (FF k) (indicator_fn (B (SUC k))) x) /
              max (&1 + sum (0..k)
                (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x))
              (&1)) * indicator_fn a x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) (SUC n)") THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_SUM THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) j") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [real_abs] THEN REAL_ARITH_TAC], REWRITE_TAC [REAL_INV_1] THEN REAL_ARITH_TAC]], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A.
       (indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
        gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x) /
       max (&1 + sum (0..n)
         (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x) +
         gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x)
       (&1) * indicator_fn a x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN REPEAT CONJ_TAC THENL [REWRITE_TAC [real_div] THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) (SUC n)") THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_ADD THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUM THEN CONJ_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) j") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [filtration])) THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, REWRITE_TAC [real_abs] THEN REAL_ARITH_TAC], REWRITE_TAC [REAL_INV_1] THEN REAL_ARITH_TAC]], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
      (\x. sum (0..n)
        (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
              gen_cond_exp p (FF k) (indicator_fn (B (SUC k))) x) /
             max (&1 + sum (0..k)
               (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x))
             (&1)) * indicator_fn a x +
       (indicator_fn (B (SUC (SUC n))) x -
        gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x) /
       max (&1 + sum (0..n)
         (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x) +
         gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x)
       (&1) * indicator_fn a x) =
     expectation p
      (\x. sum (0..n)
        (\k. (indicator_fn (B (SUC k)) x -
              gen_cond_exp p (FF k) (indicator_fn (B (SUC k))) x) /
             max (&1 + sum (0..k)
               (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x))
             (&1)) * indicator_fn a x) +
     expectation p
      (\x. (indicator_fn (B (SUC (SUC n))) x -
        gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x) /
       max (&1 + sum (0..n)
         (\j. gen_cond_exp p (FF j) (indicator_fn (B (SUC j))) x) +
         gen_cond_exp p (FF (SUC n)) (indicator_fn (B (SUC (SUC n)))) x)
       (&1) * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC])

  let TRUNCATED_DIFF_EXPECTATION_ZERO ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= x /\ x <= &1 ==> max (min x (&1)) (&0) = x")
    let r2 ← TAUT (← q r"(a = b) ==> a ==> b")
    prove
      r"!p FF (B:num->A->bool) k phi K.
      filtration p FF /\ (!n. B n IN prob_events p) /\
      (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n) /\
      integrable p phi /\
      measurable_wrt p (FF k) phi /\
      &0 <= K /\
      (!x. x IN prob_carrier p ==> abs(phi x) <= K)
      ==> expectation p
        (\x. (indicator_fn (B (SUC k)) x -
              max (min (gen_cond_exp p (FF k)
                (\y. indicator_fn (B (SUC k)) y) x) (&1)) (&0)) *
             phi x) = &0"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"v = gen_cond_exp p ((FF:num->(A->bool)->bool) k)
      (\y. indicator_fn ((B:num->A->bool) (SUC k)) y)") THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p ((FF:num->(A->bool)->bool) k)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\y:A. indicator_fn ((B:num->A->bool) (SUC k)) y)") ASSUME_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_ZERO_BOUNDED_MEASURABLE THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) k") THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) k") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MIN_CONST THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [GEN_COND_EXP_MEASURABLE_WRT], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN X_GEN_TAC (← q r"A:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"(\x:A. (indicator_fn ((B:num->A->bool) (SUC k)) x -
       max (min (v x) (&1)) (&0)) * indicator_fn (A:A->bool) x) =
      (\x. (indicator_fn (B (SUC k)) x - v x) * indicator_fn A x +
           (v x - max (min (v x) (&1)) (&0)) * indicator_fn A x)") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"(A:A->bool) IN prob_events p") ASSUME_TAC THENL [ASM_MESON_TAC [SUB_SIGMA_ALGEBRA_IN_EVENTS], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p
       (\x:A. (indicator_fn ((B:num->A->bool) (SUC k)) x - v x) *
         indicator_fn (A:A->bool) x +
         (v x - max (min (v x) (&1)) (&0)) * indicator_fn A x) =
      expectation p (\x. (indicator_fn (B (SUC k)) x - v x) *
        indicator_fn A x) +
      expectation p (\x. (v x - max (min (v x) (&1)) (&0)) *
        indicator_fn A x)") SUBST1_TAC THENL [MATCH_MP_TAC EXPECTATION_ADD THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX] THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], EXPAND_TAC "v" THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [EXPAND_TAC "v" THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) k") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MIN_CONST THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [GEN_COND_EXP_MEASURABLE_WRT], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC]]], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. (indicator_fn ((B:num->A->bool) (SUC k)) x - v x) *
       indicator_fn (A:A->bool) x) = &0") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"(FF:num->(A->bool)->bool) k"), (← q r"\y:A. indicator_fn ((B:num->A->bool) (SUC k)) y")] MARTINGALE_DIFF_ORTHOGONAL) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"A:A->bool"))) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC r2 THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:A") THEN EXPAND_TAC "v" THEN REFL_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_ADD_LID] THEN MATCH_MP_TAC EXPECTATION_AE_ZERO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [EXPAND_TAC "v" THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) k") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MIN_CONST THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [GEN_COND_EXP_MEASURABLE_WRT], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REAL_ARITH_TAC]], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | &0 <= v x /\ v x <= &1}") THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"B:num->A->bool")] COND_EXP_INDICATOR_BOUNDED_AE) THEN ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"k:num"))) THEN ASM_REWRITE_TAC [], REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"max (min (v (x:A)) (&1)) (&0) = v x") SUBST1_TAC THENL [MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REAL_SUB_REFL, REAL_MUL_LZERO]])

  -- @@RETURN BEGIN
  return { RESCALED_MAX_MARTINGALE, TRUNCATED_DIFF_EXPECTATION_ZERO }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 16166 to 16426             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence25 where
  -- @@FIELDS
  TRUNCATED_DIFF_SQ_BOUND : thm
  RANDOM_VARIABLE_DIV_POS : thm
  REAL_DIV_ABS_LE_1 : thm
  REAL_ABS_DIV_LE : thm
  EXPECTATION_SQ_ORTHOGONAL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence25 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence20 : MartingaleConvergence20) (BMartingaleConvergence23 : MartingaleConvergence23) (BMartingaleConvergence24 : MartingaleConvergence24) :
    ExceptT String IO MartingaleConvergence25 := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_RING, .. } := D
  let { ETA_AX, EXPECTATION_ADD, EXPECTATION_CMUL, EXPECTATION_MONO, EXTENSION,
        FUN_EQ_THM, INTEGRABLE_ADD, INTEGRABLE_BOUNDED, INTEGRABLE_CMUL,
        INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_INDICATOR, IN_ELIM_THM, .. } := D.core1
  let { MEASURABLE_WRT_CONST, RANDOM_VARIABLE_CMUL, RANDOM_VARIABLE_CONST,
        RANDOM_VARIABLE_MAX, RANDOM_VARIABLE_MIN, RANDOM_VARIABLE_MUL,
        RANDOM_VARIABLE_SUB, REAL_ABS_MUL, REAL_ABS_POS, REAL_ADD_LID, .. } := D.core2
  let { REAL_INV_INV, REAL_LE_INV2, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL,
        REAL_LE_MUL2, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_INV, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_RID, RV_PREIMAGE_GE, .. } := D.core3
  let { filtration, indicator_fn, random_variable, real_div, real_ge, .. } := D.core4
  let { GEN_COND_EXP_INTEGRABLE, GEN_COND_EXP_MEASURABLE_WRT, MEASURABLE_WRT_CMUL, .. } := BMartingaleConvergence09
  let { MEASURABLE_WRT_SUB, .. } := BMartingaleConvergence10
  let { INTEGRABLE_MUL_BOUNDED, MEASURABLE_WRT_MUL, .. } := BMartingaleConvergence20
  let { MEASURABLE_WRT_MAX_CONST, MEASURABLE_WRT_MIN_CONST, .. } := BMartingaleConvergence23
  let { TRUNCATED_DIFF_EXPECTATION_ZERO, .. } := BMartingaleConvergence24
  -- @@SCOPE END

  let TRUNCATED_DIFF_SQ_BOUND ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs(v) <= &1")
    let r2 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs(&1 - v) <= &1")
    let r3 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs v <= &1")
    let r4 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs(&1 - &2 * v) <= &1")
    let r5 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs(&0 - v) <= &1")
    let r6 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs(&1 - v) <= &1")
    let r7 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs(&1 - &2 * v) <= &1")
    let r8 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs(&1 - &2 * v) <= &1")
    prove
      r"!p FF (B:num->A->bool) k phi (K:real).
       filtration p FF /\ (!n. B n IN prob_events p) /\
       (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n) /\
       integrable p phi /\ measurable_wrt p (FF k) phi /\
       &0 <= K /\ (!x:A. x IN prob_carrier p ==> abs(phi x) <= K) /\
       (!x:A. x IN prob_carrier p ==> &0 <= phi x)
       ==> expectation p
         (\x. (indicator_fn (B (SUC k)) x -
               max (min (gen_cond_exp p (FF k)
                 (\y. indicator_fn (B (SUC k)) y) x) (&1)) (&0)) pow 2 *
               phi x) <=
       expectation p
         (\x. max (min (gen_cond_exp p (FF k)
                 (\y. indicator_fn (B (SUC k)) y) x) (&1)) (&0) *
               phi x)"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"v' = \x:A. max (min (gen_cond_exp p ((FF:num->(A->bool)->bool) k)
      (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x) (&1)) (&0)") THEN SUBGOAL_THEN (← q r"!x:A. max (min (gen_cond_exp p ((FF:num->(A->bool)->bool) k)
      (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x) (&1)) (&0) =
      (v':A->real) x") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"!x:A. &0 <= (v':A->real) x /\ v' x <= &1") ASSUME_TAC THENL [GEN_TAC THEN EXPAND_TAC "v'" THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"sub_sigma_algebra p ((FF:num->(A->bool)->bool) k)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable p (v':A->real)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(v':A->real) =
      (\x. max (min (gen_cond_exp p ((FF:num->(A->bool)->bool) k)
        (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x) (&1)) (&0))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST]], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ALL_TAC] THEN SUBGOAL_THEN (← q r"measurable_wrt p ((FF:num->(A->bool)->bool) k) (v':A->real)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"(v':A->real) =
      (\x. max (min (gen_cond_exp p ((FF:num->(A->bool)->bool) k)
        (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x) (&1)) (&0))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MIN_CONST THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. (indicator_fn ((B:num->A->bool) (SUC k)) x -
      (v':A->real) x) pow 2 * phi x =
      (indicator_fn (B (SUC k)) x - v' x) * (&1 - &2 * v' x) * phi x +
      v' x * (&1 - v' x) * phi x") (fun th => REWRITE_TAC [th]) THENL [X_GEN_TAC (← q r"x:A") THEN REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p (\x:A. (indicator_fn ((B:num->A->bool) (SUC k)) x -
      (v':A->real) x) * (&1 - &2 * v' x) * (phi:A->real) x) = &0") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"B:num->A->bool"), (← q r"k:num"), (← q r"\x:A. (&1 - &2 * (v':A->real) x) * (phi:A->real) x"), (← q r"K:real")] TRUNCATED_DIFF_EXPECTATION_ZERO) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r8 THEN ASM_MESON_TAC []], MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC []], MATCH_MP_TAC MEASURABLE_WRT_MUL THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_SUB THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_CMUL THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * K") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN CONJ_TAC THENL [MATCH_MP_TAC r7 THEN ASM_MESON_TAC [], ASM_MESON_TAC []], ASM_REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (indicator_fn ((B:num->A->bool) (SUC k)) x -
      (v':A->real) x) * (&1 - &2 * v' x) * (phi:A->real) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], MATCH_MP_TAC RANDOM_VARIABLE_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs((indicator_fn ((B:num->A->bool) (SUC k)) (x:A) -
        (v':A->real) x) * (&1 - &2 * v' x) * (phi:A->real) x)") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN ONCE_REWRITE_TAC [REAL_MUL_ASSOC] THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs(indicator_fn ((B:num->A->bool) (SUC k)) (x:A) -
        (v':A->real) x) * abs(&1 - &2 * v' x) <= &1") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * &1") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN CONJ_TAC THENL [REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THENL [MATCH_MP_TAC r6 THEN ASM_MESON_TAC [], MATCH_MP_TAC r5 THEN ASM_MESON_TAC []], MATCH_MP_TAC r4 THEN ASM_MESON_TAC []], REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * K") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_ABS_POS] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_ABS_POS], ASM_MESON_TAC []], ASM_REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (v':A->real) x * (&1 - v' x) *
      (phi:A->real) x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MUL THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC RANDOM_VARIABLE_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ASM_REWRITE_TAC []], MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"abs((v':A->real) x * (&1 - v' x) * (phi:A->real) x)") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN ONCE_REWRITE_TAC [REAL_MUL_ASSOC] THEN REWRITE_TAC [REAL_ABS_MUL] THEN SUBGOAL_THEN (← q r"abs((v':A->real) x) * abs(&1 - v' x) <= &1") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * &1") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [REAL_ABS_POS] THEN CONJ_TAC THENL [MATCH_MP_TAC r3 THEN ASM_MESON_TAC [], MATCH_MP_TAC r2 THEN ASM_MESON_TAC []], REAL_ARITH_TAC], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * K") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [REAL_ABS_POS] THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_ABS_POS], ASM_MESON_TAC []], ASM_REAL_ARITH_TAC]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (indicator_fn ((B:num->A->bool) (SUC k)) x - (v':A->real) x) *
        (&1 - &2 * v' x) * (phi:A->real) x"), (← q r"\x:A. (v':A->real) x * (&1 - v' x) * (phi:A->real) x")] EXPECTATION_ADD) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN ASM_REWRITE_TAC [REAL_ADD_LID] THEN MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"K:real") THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC r1 THEN ASM_MESON_TAC [], MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"&0 <= (v':A->real) x /\ v' x <= &1") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= (phi:A->real) x") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [] THEN GEN_REWRITE_TAC RAND_CONV [(← GSYM REAL_MUL_LID)] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC]])

  let RANDOM_VARIABLE_DIV_POS ← prove
    r"!p (f:A->real) g. random_variable p f /\ random_variable p g /\
   (!x:A. x IN prob_carrier p ==> &0 < g x) ==>
   random_variable p (\x. f x / g x)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [real_div] THEN MATCH_MP_TAC RANDOM_VARIABLE_MUL THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [random_variable] THEN X_GEN_TAC (← q r"a:real") THEN ASM_CASES_TAC (← q r"a <= &0") THENL [SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ inv(g x) <= a} =
    {x | x IN prob_carrier p /\ (g:A->real) x <= &0}") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN EQ_TAC THEN STRIP_TAC THENL [SUBGOAL_THEN (← q r"&0 < inv((g:A->real) x)") MP_TAC THENL [ASM_SIMP_TAC [REAL_LT_INV], ASM_REAL_ARITH_TAC], SUBGOAL_THEN (← q r"&0 < (g:A->real) x") MP_TAC THENL [ASM_MESON_TAC [], ASM_REAL_ARITH_TAC]], FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [random_variable])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"&0"))) THEN REWRITE_TAC []], SUBGOAL_THEN (← q r"&0 < a") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"{x:A | x IN prob_carrier p /\ inv(g x) <= a} =
    {x | x IN prob_carrier p /\ (g:A->real) x >= inv a}") (fun th => REWRITE_TAC [th]) THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"&0 < (g:A->real) x") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN REWRITE_TAC [real_ge] THEN EQ_TAC THEN STRIP_TAC THENL [MP_TAC (← SPECL [(← q r"inv((g:A->real) x)"), (← q r"a:real")] REAL_LE_INV2) THEN ASM_SIMP_TAC [REAL_LT_INV, REAL_INV_INV], MP_TAC (← SPECL [(← q r"inv(a:real)"), (← q r"(g:A->real) x")] REAL_LE_INV2) THEN ASM_SIMP_TAC [REAL_LT_INV, REAL_INV_INV]], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"g:A->real"), (← q r"inv(a:real)")] RV_PREIMAGE_GE) THEN ASM_REWRITE_TAC []]])

  let REAL_DIV_ABS_LE_1 ← prove
    r"!a b. abs a <= &1 /\ &1 <= b ==> abs a / abs b <= &1"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < abs b") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC)

  let REAL_ABS_DIV_LE ← prove
    r"abs s <= t /\ &1 <= abs d ==> abs s / abs d <= t"
    (STRIP_TAC THEN SUBGOAL_THEN (← q r"&0 < abs d") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"t * &1") THEN CONJ_TAC THENL [REWRITE_TAC [REAL_MUL_RID] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC])

  let EXPECTATION_SQ_ORTHOGONAL ← prove
    r"!p (f:A->real) g.
    integrable p f /\ integrable p g /\
    integrable p (\x. f x pow 2) /\ integrable p (\x. g x pow 2) /\
    integrable p (\x. f x * g x) /\
    expectation p (\x. f x * g x) = &0
    ==> expectation p (\x. (f x + g x) pow 2) =
        expectation p (\x. f x pow 2) + expectation p (\x. g x pow 2)"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(\x:A. ((f:A->real) x + g x) pow 2) =
    (\x. f x pow 2 + g x pow 2 + &2 * f x * g x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC REAL_RING, ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. (f:A->real) x pow 2 + g x pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p (\x:A. &2 * (f:A->real) x * g x)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (f:A->real) x pow 2"), (← q r"\x:A. (g:A->real) x pow 2 + &2 * f x * g x")] EXPECTATION_ADD) THEN BETA_TAC THEN ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN MATCH_MP_TAC INTEGRABLE_ADD THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (g:A->real) x pow 2"), (← q r"\x:A. &2 * (f:A->real) x * g x")] EXPECTATION_ADD) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"&2"), (← q r"\x:A. (f:A->real) x * (g:A->real) x")] EXPECTATION_CMUL) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC)

  -- @@RETURN BEGIN
  return { TRUNCATED_DIFF_SQ_BOUND, RANDOM_VARIABLE_DIV_POS, REAL_DIV_ABS_LE_1,
           REAL_ABS_DIV_LE, EXPECTATION_SQ_ORTHOGONAL }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 16466 to 16466             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence26 where
  -- @@FIELDS
  RESCALED_TRUNCATED_L2 : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence26 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence13 : MartingaleConvergence13) (BMartingaleConvergence19 : MartingaleConvergence19) (BMartingaleConvergence20 : MartingaleConvergence20) (BMartingaleConvergence23 : MartingaleConvergence23) (BMartingaleConvergence24 : MartingaleConvergence24) (BMartingaleConvergence25 : MartingaleConvergence25) :
    ExceptT String IO MartingaleConvergence26 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, REAL_ARITH, REAL_ARITH_TAC, REAL_RING, .. } := D
  let { ETA_AX, EXPECTATION_ADD, EXPECTATION_CMUL, EXPECTATION_CONST, EXPECTATION_MONO,
        FINITE_NUMSEG, FUN_EQ_THM, IMP_IMP, INTEGRABLE_ADD, INTEGRABLE_BOUNDED,
        INTEGRABLE_CMUL, INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_INDICATOR,
        INTEGRABLE_SUB, INTEGRABLE_SUM, IN_NUMSEG, LE_0, LE_REFL, .. } := D.core1
  let { MEASURABLE_WRT_CONST, MEASURABLE_WRT_MONO, MULT_CLAUSES, RANDOM_VARIABLE_ADD,
        RANDOM_VARIABLE_CONST, RANDOM_VARIABLE_MAX, RANDOM_VARIABLE_MIN,
        RANDOM_VARIABLE_MUL, RANDOM_VARIABLE_POW, RANDOM_VARIABLE_SUB,
        RANDOM_VARIABLE_SUM, REAL_ABS_DIV, REAL_ABS_INV, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_POS, REAL_ABS_POW, .. } := D.core2
  let { REAL_INV_LE_1, REAL_LE_ADD2, REAL_LE_DIV, REAL_LE_INV, REAL_LE_MUL2,
        REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_TRANS, REAL_MUL_LID, REAL_OF_NUM_LE,
        REAL_OF_NUM_MUL, REAL_POS, REAL_POW_1_LE, REAL_POW_DIV, REAL_POW_INV,
        REAL_POW_LE, REAL_POW_LE2, REAL_POW_LT, REAL_POW_MUL, .. } := D.core3
  let { SUB_0, SUM_ABS_LE, SUM_CLAUSES_NUMSEG, SUM_CONST_NUMSEG, SUM_LE_NUMSEG,
        SUM_POS_LE_NUMSEG, SUM_SING_NUMSEG, filtration, indicator_fn, real_div, .. } := D.core4
  let { GEN_COND_EXP_INTEGRABLE, GEN_COND_EXP_MEASURABLE_WRT, .. } := BMartingaleConvergence09
  let { MEASURABLE_WRT_ADD, MEASURABLE_WRT_SUB, .. } := BMartingaleConvergence10
  let { MEASURABLE_WRT_INDICATOR, MEASURABLE_WRT_SUM, .. } := BMartingaleConvergence13
  let { TELESCOPING_VARIANCE_BOUND_SIMPLE, .. } := BMartingaleConvergence19
  let { INTEGRABLE_MUL_BOUNDED, MEASURABLE_WRT_MUL, MEASURABLE_WRT_POW2, .. } := BMartingaleConvergence20
  let { MEASURABLE_WRT_INV_GE_ONE, MEASURABLE_WRT_MAX_CONST, MEASURABLE_WRT_MIN_CONST, .. } := BMartingaleConvergence23
  let { TRUNCATED_DIFF_EXPECTATION_ZERO, .. } := BMartingaleConvergence24
  let { RANDOM_VARIABLE_DIV_POS, REAL_ABS_DIV_LE, REAL_DIV_ABS_LE_1,
        TRUNCATED_DIFF_SQ_BOUND, .. } := BMartingaleConvergence25
  -- @@SCOPE END

  let RESCALED_TRUNCATED_L2 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= t /\ t <= &1 ==> abs t <= &1")
    let r2 ← REAL_ARITH (← q r"&0 <= s ==> &0 < &1 + s")
    let r3 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= abs(&1 + s + t)")
    let r4 ← REAL_ARITH (← q r"&0 <= s ==> &1 <= abs(&1 + s)")
    let r5 ← REAL_ARITH (← q r"a = b ==> a <= b")
    let r6 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &0 <= &1 + s + t")
    let r7 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= abs(&1 + s + t)")
    let r8 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= &1 + s + t")
    let r9 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= abs(&1 + s + t)")
    let r10 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= abs(&1 + s + t)")
    let r11 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= abs(&1 + s + t)")
    let r12 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= abs(&1 + s + t)")
    let r13 ← REAL_ARITH (← q r"&0 <= s ==> &1 <= &1 + s")
    let r14 ← REAL_ARITH (← q r"&0 <= s ==> &1 <= abs(&1 + s)")
    let r15 ← REAL_ARITH (← q r"a = b ==> a <= b")
    let r16 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= abs(&1 + s + t)")
    let r17 ← REAL_ARITH (← q r"&0 <= s ==> &1 <= &1 + s")
    let r18 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= &1 + s + t")
    let r19 ← REAL_ARITH (← q r"&0 <= s ==> &1 <= &1 + s")
    let r20 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &1 <= abs(&1 + s + t)")
    let r21 ← REAL_ARITH (← q r"&0 <= s ==> &1 <= &1 + s")
    let r22 ← REAL_ARITH (← q r"&0 <= i /\ i <= &1 /\ &0 <= v /\ v <= &1
        ==> abs(i - v) <= &1")
    let r23 ← REAL_ARITH (← q r"&0 <= y /\ y <= &1 ==> abs(y) <= &1")
    let r24 ← REAL_ARITH (← q r"&0 <= s /\ &0 <= t ==> &0 < &1 + s + t")
    let r25 ← REAL_ARITH (← q r"&0 <= s ==> &0 < &1 + s")
    let r26 ← REAL_ARITH (← q r"&0 <= v ==> &0 <= &1 + v")
    let r27 ← REAL_ARITH (← q r"&0 <= v ==> &1 <= abs(&1 + v)")
    let r28 ← REAL_ARITH (← q r"&0 <= v ==> &1 <= &1 + v")
    let r29 ← REAL_ARITH (← q r"&0 <= v ==> &1 <= abs(&1 + v)")
    let r30 ← REAL_ARITH (← q r"&0 <= v ==> &0 < &1 + v")
    prove
      r"!p FF (B:num->A->bool).
       filtration p FF /\ (!n. B n IN prob_events p) /\
       (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
       ==> !n. expectation p
         (\x. (sum(0..n)
           (\k. (indicator_fn (B (SUC k)) x -
                 max (min (gen_cond_exp p (FF k)
                   (\y. indicator_fn (B (SUC k)) y) x) (&1)) (&0)) /
                (&1 + sum(0..k)
                  (\j. max (min (gen_cond_exp p (FF j)
                    (\y. indicator_fn (B (SUC j)) y) x) (&1)) (&0))))) pow 2)
         <= &1"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"v = \k x:A. gen_cond_exp p (FF k)
      (\y. indicator_fn (B (SUC k)) y) x") THEN SUBGOAL_THEN (← q r"!k (x:A). gen_cond_exp p (FF k)
      (\y. indicator_fn (B (SUC k)) y) x = (v:num->A->real) k x") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN ABBREV_TAC (← q r"v' = \k (x:A). max (min ((v:num->A->real) k x) (&1)) (&0)") THEN SUBGOAL_THEN (← q r"!k (x:A). max (min ((v:num->A->real) k x) (&1)) (&0) =
      (v':num->A->real) k x") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"!k (x:A). &0 <= (v':num->A->real) k x /\ v' k x <= &1") ASSUME_TAC THENL [REPEAT GEN_TAC THEN EXPAND_TAC "v'" THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. sub_sigma_algebra p ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable p (\y:A. indicator_fn
      ((B:num->A->bool) (SUC k)) y)") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. random_variable p ((v':num->A->real) k)") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(v':num->A->real) k =
       (\x. max (min ((v:num->A->real) k x) (&1)) (&0))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. (v:num->A->real) k x) =
        gen_cond_exp p ((FF:num->(A->bool)->bool) k)
          (\y. indicator_fn ((B:num->A->bool) (SUC k)) y)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], REWRITE_TAC [RANDOM_VARIABLE_CONST]], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. measurable_wrt p ((FF:num->(A->bool)->bool) k)
      ((v':num->A->real) k)") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(v':num->A->real) k =
       (\x. max (min ((v:num->A->real) k x) (&1)) (&0))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_MAX_CONST THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_MIN_CONST THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(\x:A. (v:num->A->real) k x) =
       gen_cond_exp p ((FF:num->(A->bool)->bool) k)
         (\y. indicator_fn ((B:num->A->bool) (SUC k)) y)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. expectation p
      (\x:A. (sum (0..n) (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
        (v':num->A->real) k x) /
        (&1 + sum (0..k) (\j. v' j x)))) pow 2) <=
      expectation p
        (\x. sum (0..n) (\k. v' k x /
          (&1 + sum (0..k) (\j. v' j x)) pow 2))") ASSUME_TAC THENL [INDUCT_TAC THENL [REWRITE_TAC [SUM_SING_NUMSEG, REAL_POW_DIV, real_div, REAL_POW_MUL, REAL_POW_INV] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"B:num->A->bool"), (← q r"0"), (← q r"\x:A. inv((&1 + (v':num->A->real) 0 x) pow 2)"), (← q r"&1")] TRUNCATED_DIFF_SQ_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (MATCH_MP_TAC (← BETA_RULE th))) THEN REWRITE_TAC [REAL_POS] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. inv((&1 + (v':num->A->real) 0 x) pow 2)) =
          (\x. &1 / (&1 + v' 0 x) pow 2)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC r30 THEN ASM_MESON_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_INV, REAL_ABS_POW] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r29 THEN ASM_MESON_TAC []], MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_POW2 THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r28 THEN ASM_MESON_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_INV, REAL_ABS_POW] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r27 THEN ASM_MESON_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC r26 THEN ASM_MESON_TAC []], REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN SUBGOAL_THEN (← q r"!k (x:A). x IN prob_carrier p
        ==> &0 < &1 + sum(0..k) (\j. (v':num->A->real) j x)") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC r25 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!(x:A). x IN prob_carrier p
        ==> &0 < &1 + sum(0..n) (\j. (v':num->A->real) j x) +
            v' (SUC n) x") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC r24 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k:num. integrable p ((v':num->A->real) k)") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC r23 THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k (x:A). x IN prob_carrier p
        ==> abs(indicator_fn ((B:num->A->bool) (SUC k)) x -
                (v':num->A->real) k x) <= &1") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC r22 THEN REWRITE_TAC [indicator_fn] THEN CONJ_TAC THENL [COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN CONJ_TAC THENL [COND_CASES_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation p
        (\x:A. (indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
                (v':num->A->real) (SUC n) x) *
         (sum (0..n)
           (\k. (indicator_fn (B (SUC k)) x - v' k x) /
                (&1 + sum (0..k) (\j. v' j x))) /
          (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x))) = &0") ASSUME_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"B:num->A->bool"), (← q r"SUC n"), (← q r"\x:A. sum (0..n)
            (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
                  (v':num->A->real) k x) /
                 (&1 + sum (0..k) (\j. v' j x))) /
            (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x)"), (← q r"&(SUC n)")] TRUNCATED_DIFF_EXPECTATION_ZERO) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (MATCH_MP_TAC (← BETA_RULE (← REWRITE_RULE [IMP_IMP] th)))) THEN REWRITE_TAC [REAL_POS] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&(SUC n)") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. indicator_fn ((B:num->A->bool) (SUC i)) x) =
             indicator_fn (B (SUC i))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, ETA_AX], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN ASM_MESON_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN ASM_MESON_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_DIV] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k:num. &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_ABS_DIV_LE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n)
             (\k. abs((indicator_fn ((B:num->A->bool) (SUC k)) x -
                       (v':num->A->real) k x) /
                      (&1 + sum (0..k) (\j. v' j x))))") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC [FINITE_NUMSEG] THEN SIMP_TAC [IN_NUMSEG, REAL_LE_REFL], ALL_TAC] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_DIV] THEN MATCH_MP_TAC REAL_DIV_ABS_LE_1 THEN CONJ_TAC THENL [ASM_MESON_TAC [], MATCH_MP_TAC r21 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC []], MATCH_MP_TAC r20 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0] THEN REWRITE_TAC [REAL_OF_NUM_LE, REAL_OF_NUM_MUL, MULT_CLAUSES] THEN ARITH_TAC]], REWRITE_TAC [real_div] THEN MATCH_MP_TAC MEASURABLE_WRT_MUL THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUM THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN REWRITE_TAC [real_div] THEN BETA_TAC THEN MATCH_MP_TAC MEASURABLE_WRT_MUL THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUB THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [ETA_AX] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) (SUC k)") THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_INDICATOR THEN ASM_REWRITE_TAC [], SUBGOAL_THEN (← q r"SUC k <= SUC (n:num)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"k:num <= n") THEN ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [filtration]], MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) k") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"k:num <= SUC n") ASSUME_TAC THENL [UNDISCH_TAC (← q r"k:num <= n") THEN ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [filtration]], MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_SUM THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) j") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"j:num <= SUC n") ASSUME_TAC THENL [UNDISCH_TAC (← q r"j:num <= k") THEN UNDISCH_TAC (← q r"k:num <= n") THEN ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [filtration]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC r19 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC []]], MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUM THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) j") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"j:num <= SUC n") ASSUME_TAC THENL [UNDISCH_TAC (← q r"j:num <= n") THEN ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [filtration], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) (SUC n)") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [filtration, LE_REFL]]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC r18 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_DIV] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k:num. &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_ABS_DIV_LE THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n)
            (\k. abs((indicator_fn ((B:num->A->bool) (SUC k)) x -
                      (v':num->A->real) k x) /
                     (&1 + sum (0..k) (\j. v' j x))))") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC [FINITE_NUMSEG] THEN SIMP_TAC [IN_NUMSEG, REAL_LE_REFL], ALL_TAC] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_DIV] THEN MATCH_MP_TAC REAL_DIV_ABS_LE_1 THEN CONJ_TAC THENL [ASM_MESON_TAC [], MATCH_MP_TAC r17 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC []], MATCH_MP_TAC r16 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0] THEN REWRITE_TAC [REAL_OF_NUM_LE, REAL_OF_NUM_MUL, MULT_CLAUSES] THEN ARITH_TAC]], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation p
        (\x:A. sum (0..n)
           (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
                (v':num->A->real) k x) /
                (&1 + sum (0..k) (\j. v' j x))) pow 2) +
        expectation p
        (\x. (indicator_fn (B (SUC (SUC n))) x - v' (SUC n) x) pow 2 *
             inv ((&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x) pow 2))") THEN CONJ_TAC THENL [MATCH_MP_TAC r15 THEN SUBGOAL_THEN (← q r"(\x:A. (sum (0..n)
           (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
                (v':num->A->real) k x) /
                (&1 + sum (0..k) (\j. v' j x))) +
          (indicator_fn (B (SUC (SUC n))) x - v' (SUC n) x) /
          (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x)) pow 2) =
         (\x. sum (0..n)
           (\k. (indicator_fn (B (SUC k)) x - v' k x) /
                (&1 + sum (0..k) (\j. v' j x))) pow 2 +
          (indicator_fn (B (SUC (SUC n))) x - v' (SUC n) x) pow 2 *
          inv ((&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x) pow 2) +
          &2 * ((indicator_fn (B (SUC (SUC n))) x - v' (SUC n) x) *
           (sum (0..n)
             (\k. (indicator_fn (B (SUC k)) x - v' k x) /
                  (&1 + sum (0..k) (\j. v' j x))) /
            (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x))))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:A") THEN BETA_TAC THEN SPEC_TAC ((← q r"sum (0..n)
          (\k. (indicator_fn ((B:num->A->bool) (SUC k)) (x:A) -
                (v':num->A->real) k x) /
               (&1 + sum (0..k) (\j. v' j x)))"), (← q r"s:real")) THEN SPEC_TAC ((← q r"indicator_fn ((B:num->A->bool) (SUC (SUC n))) (x:A) -
                  (v':num->A->real) (SUC n) x"), (← q r"dd:real")) THEN SPEC_TAC ((← q r"&1 + sum (0..n) (\j. (v':num->A->real) j (x:A)) +
                  v' (SUC n) x"), (← q r"cc:real")) THEN REPEAT GEN_TAC THEN REWRITE_TAC [real_div, REAL_POW_MUL, (← GSYM REAL_POW_INV)] THEN CONV_TAC REAL_RING, ALL_TAC] THEN SUBGOAL_THEN (← q r"!i:num. i <= n
         ==> integrable p (\x:A. (indicator_fn ((B:num->A->bool) (SUC i)) x -
             (v':num->A->real) i x) /
             (&1 + sum (0..i) (\j. v' j x)))") ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [real_div] THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. inv(&1 + sum (0..i)
            (\j. (v':num->A->real) j x))) =
           (\x. &1 / (&1 + sum (0..i) (\j. v' j x)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN ASM_MESON_TAC []], ALL_TAC] THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_INV] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC r14 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p
         (\x:A. sum (0..n) (\k.
           (indicator_fn ((B:num->A->bool) (SUC k)) x -
            (v':num->A->real) k x) /
           (&1 + sum (0..k) (\j. v' j x))))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!x:A. x IN prob_carrier p
         ==> abs(sum (0..n) (\k.
           (indicator_fn ((B:num->A->bool) (SUC k)) x -
            (v':num->A->real) k x) /
           (&1 + sum (0..k) (\j. v' j x)))) <= &(SUC n)") ASSUME_TAC THENL [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n) (\k:num. &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..n)
           (\k. abs((indicator_fn ((B:num->A->bool) (SUC k)) x -
                     (v':num->A->real) k x) /
                    (&1 + sum (0..k) (\j. v' j x))))") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_ABS_LE THEN REWRITE_TAC [FINITE_NUMSEG] THEN SIMP_TAC [IN_NUMSEG, REAL_LE_REFL], ALL_TAC] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_DIV] THEN MATCH_MP_TAC REAL_DIV_ABS_LE_1 THEN CONJ_TAC THENL [ASM_MESON_TAC [], MATCH_MP_TAC r13 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC []], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0] THEN REWRITE_TAC [REAL_OF_NUM_LE, REAL_OF_NUM_MUL, MULT_CLAUSES] THEN ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p
         (\x:A. sum (0..n) (\k.
           (indicator_fn ((B:num->A->bool) (SUC k)) x -
            (v':num->A->real) k x) /
           (&1 + sum (0..k) (\j. v' j x))) pow 2)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"(&(SUC n)) pow 2") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p
         (\x:A. (indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
          (v':num->A->real) (SUC n) x) pow 2 *
          inv ((&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x) pow 2))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MUL THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. indicator_fn
             ((B:num->A->bool) (SUC (SUC n))) x) =
             indicator_fn (B (SUC (SUC n)))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, ETA_AX], ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], SUBGOAL_THEN (← q r"(\x:A. inv((&1 + sum (0..n)
            (\j. (v':num->A->real) j x) + v' (SUC n) x) pow 2)) =
            (\x. &1 / (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x) pow 2)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_MESON_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_POW, REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 * &1") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC [REAL_ABS_POS], MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC [REAL_ABS_POS] THEN ASM_MESON_TAC [], MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC [REAL_ABS_POS], MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r12 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]], REAL_ARITH_TAC]], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable p
         (\x:A. (indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
          (v':num->A->real) (SUC n) x) *
          (sum (0..n) (\k. (indicator_fn (B (SUC k)) x - v' k x) /
                (&1 + sum (0..k) (\j. v' j x))) /
           (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x)))") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&(SUC n)") THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN ONCE_REWRITE_TAC [real_div] THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. inv(&1 + sum (0..n)
            (\j. (v':num->A->real) j x) + v' (SUC n) x)) =
            (\x. &1 / (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x))") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN ASM_MESON_TAC []], ALL_TAC] THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_INV] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC r11 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []], ALL_TAC] THEN CONJ_TAC THENL [REWRITE_TAC [REAL_POS], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_DIV] THEN MATCH_MP_TAC REAL_ABS_DIV_LE THEN CONJ_TAC THENL [ASM_MESON_TAC [], MATCH_MP_TAC r10 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. sum (0..n)
           (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
                (v':num->A->real) k x) /
                (&1 + sum (0..k) (\j. v' j x))) pow 2"), (← q r"\x:A. (indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
          (v':num->A->real) (SUC n) x) pow 2 *
          inv ((&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x) pow 2) +
          &2 * ((indicator_fn (B (SUC (SUC n))) x - v' (SUC n) x) *
           (sum (0..n) (\k. (indicator_fn (B (SUC k)) x - v' k x) /
                 (&1 + sum (0..k) (\j. v' j x))) /
            (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x)))")] EXPECTATION_ADD) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC []]], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
          (v':num->A->real) (SUC n) x) pow 2 *
          inv ((&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x) pow 2)"), (← q r"\x:A. &2 * ((indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
          (v':num->A->real) (SUC n) x) *
          (sum (0..n) (\k. (indicator_fn (B (SUC k)) x - v' k x) /
                (&1 + sum (0..k) (\j. v' j x))) /
           (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x)))")] EXPECTATION_ADD) THEN BETA_TAC THEN ANTS_TAC THENL [CONJ_TAC THENL [ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC []], ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"&2"), (← q r"\x:A. (indicator_fn ((B:num->A->bool) (SUC (SUC n))) x -
          (v':num->A->real) (SUC n) x) *
          (sum (0..n) (\k. (indicator_fn (B (SUC k)) x - v' k x) /
                (&1 + sum (0..k) (\j. v' j x))) /
           (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x))")] EXPECTATION_CMUL) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation p
        (\x:A. sum (0..n) (\k. (v':num->A->real) k x /
          (&1 + sum (0..k) (\j. v' j x)) pow 2)) +
        expectation p
        (\x. v' (SUC n) x *
             inv ((&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x) pow 2))") THEN CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC, MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"B:num->A->bool"), (← q r"SUC n"), (← q r"\x:A. inv((&1 + sum (0..n) (\j. (v':num->A->real) j x) +
                       v' (SUC n) x) pow 2)"), (← q r"&1")] TRUNCATED_DIFF_SQ_BOUND) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => tactic_of do pure (MATCH_MP_TAC (← BETA_RULE (← REWRITE_RULE [IMP_IMP] th)))) THEN REWRITE_TAC [REAL_POS] THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. inv((&1 + sum (0..n)
             (\j. (v':num->A->real) j x) + v' (SUC n) x) pow 2)) =
           (\x. &1 / (&1 + sum (0..n) (\j. v' j x) + v' (SUC n) x) pow 2)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_MESON_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_INV, REAL_ABS_POW] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r9 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]], MATCH_MP_TAC MEASURABLE_WRT_INV_GE_ONE THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_POW2 THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_CONST THEN ASM_REWRITE_TAC [], MATCH_MP_TAC MEASURABLE_WRT_ADD THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [MATCH_MP_TAC MEASURABLE_WRT_SUM THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) j") THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"j:num <= SUC n") ASSUME_TAC THENL [UNDISCH_TAC (← q r"j:num <= n") THEN ARITH_TAC, ALL_TAC] THEN ASM_MESON_TAC [filtration], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC MEASURABLE_WRT_MONO THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) (SUC n)") THEN ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [filtration, LE_REFL]]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r8 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_INV, REAL_ABS_POW] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r7 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC r6 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]]], REWRITE_TAC [real_div] THEN MATCH_MP_TAC r5 THEN MATCH_MP_TAC (← GSYM EXPECTATION_ADD) THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUM THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. inv((&1 + sum (0..i)
            (\j. (v':num->A->real) j x)) pow 2)) =
          (\x. &1 / (&1 + sum (0..i) (\j. v' j x)) pow 2)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_MESON_TAC []], CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_INV, REAL_ABS_POW] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r4 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC []], MATCH_MP_TAC INTEGRABLE_MUL_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"(\x:A. inv((&1 + sum (0..n)
            (\j. (v':num->A->real) j x) + v' (SUC n) x) pow 2)) =
          (\x. &1 / (&1 + sum (0..n) (\j. v' j x) +
               v' (SUC n) x) pow 2)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM, real_div, REAL_MUL_LID], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_MESON_TAC []], CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_INV, REAL_ABS_POW] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1 pow 2") THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC r3 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC [], ASM_MESON_TAC []]]]]], ALL_TAC] THEN GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation p
      (\x:A. sum (0..n) (\k. (v':num->A->real) k x /
        (&1 + sum (0..k) (\j. v' j x)) pow 2))") THEN CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation p (\x:A. &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_POW THEN MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN REWRITE_TAC [RANDOM_VARIABLE_CONST] THEN MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC []]], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r1 THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN GEN_TAC THEN STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ASM_MESON_TAC [], REWRITE_TAC [REAL_LE_POW_2]], MP_TAC (← ISPECL [(← q r"\k:num. (v':num->A->real) k (x:A)"), (← q r"n:num")] TELESCOPING_VARIANCE_BOUND_SIMPLE) THEN REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN GEN_TAC THEN ASM_MESON_TAC []]], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [REAL_ABS_NUM] THEN REAL_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC TELESCOPING_VARIANCE_BOUND_SIMPLE THEN GEN_TAC THEN ASM_MESON_TAC []], REWRITE_TAC [EXPECTATION_CONST, REAL_LE_REFL]])

  -- @@RETURN BEGIN
  return { RESCALED_TRUNCATED_L2 }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 17358 to 17995             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence27 where
  -- @@FIELDS
  RESCALED_MAX_L2_BOUNDED : thm
  RESCALED_INDICATOR_CONVERGENCE_MAX : thm
  RESCALED_INDICATOR_CONVERGENCE : thm
  LEVY_CONDITIONAL_BOREL_CANTELLI : thm
  TRUNCATION_ABS_DIFF : thm
  TRUNCATION_PRESERVES_LIMIT : thm
  RANDOM_VARIABLE_TRUNCATION : thm
  INTEGRABLE_TRUNCATION : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence27 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence17 : MartingaleConvergence17) (BMartingaleConvergence19 : MartingaleConvergence19) (BMartingaleConvergence20 : MartingaleConvergence20) (BMartingaleConvergence23 : MartingaleConvergence23) (BMartingaleConvergence24 : MartingaleConvergence24) (BMartingaleConvergence25 : MartingaleConvergence25) (BMartingaleConvergence26 : MartingaleConvergence26) :
    ExceptT String IO MartingaleConvergence27 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, .. } := D
  let { ADD1, ADD_CLAUSES, ALMOST_SURELY_COUNTABLE_INTER, ALMOST_SURELY_INTER,
        ALMOST_SURELY_SUBSET, ETA_AX, EVENTUALLY_SEQUENTIALLY, EXTENSION,
        FINITE_NUMSEG, FORALL_IN_GSPEC, FUN_EQ_THM, INTEGRABLE_ABS, INTEGRABLE_BOUNDED,
        INTEGRABLE_CONST, INTEGRABLE_IMP_RANDOM_VARIABLE, INTEGRABLE_INDICATOR,
        INTEGRABLE_MAX, INTEGRABLE_MIN, IN_ELIM_THM, IN_INTER, IN_INTERS, IN_NUMSEG,
        IN_UNIV, LE_0, .. } := D.core1
  let { MARTINGALE_IMP_SUBMARTINGALE, MEASURABLE_WRT_IMP_RV, MONO_EXISTS, MONO_FORALL,
        MONO_IMP, RANDOM_VARIABLE_ADD, RANDOM_VARIABLE_CONST, RANDOM_VARIABLE_MAX,
        RANDOM_VARIABLE_MIN, RANDOM_VARIABLE_POW, RANDOM_VARIABLE_SUB,
        RANDOM_VARIABLE_SUM, REALLIM_SEQUENTIALLY, REALLIM_TRANSFORM_EVENTUALLY,
        REAL_ABS_DIV, REAL_ABS_POS, REAL_ABS_POW, .. } := D.core2
  let { REAL_DIV_RMUL, REAL_LE_LDIV_EQ, REAL_LE_REFL, REAL_LE_TRANS, REAL_MUL_LID,
        REAL_MUL_RID, REAL_POW_LE2, .. } := D.core3
  let { SUBSET, SUB_0, SUM_ABS_NUMSEG, SUM_CLAUSES_LEFT, SUM_CONST_NUMSEG,
        SUM_EQ_NUMSEG, SUM_LE_NUMSEG, SUM_OFFSET, SUM_POS_LE_NUMSEG, SUM_SUBSET_SIMPLE,
        SUM_SUB_NUMSEG, filtration, indicator_fn, martingale, real_max, real_min,
        submartingale, .. } := D.core4
  let { GEN_COND_EXP_MEASURABLE_WRT, .. } := BMartingaleConvergence09
  let { GEN_COND_EXP_NONNEG, .. } := BMartingaleConvergence10
  let { SUBMARTINGALE_CONVERGENCE_L1_BOUNDED, .. } := BMartingaleConvergence17
  let { LIMSUP_EVENTS_IFF_SUM_UNBOUNDED, .. } := BMartingaleConvergence19
  let { DECOMPOSITION_UNBOUNDED_IFF, .. } := BMartingaleConvergence20
  let { COND_EXP_INDICATOR_BOUNDED_AE, EXPECTATION_ABS_FROM_SQUARE,
        EXPECTATION_MONO_AE, .. } := BMartingaleConvergence23
  let { RESCALED_MAX_MARTINGALE, .. } := BMartingaleConvergence24
  let { RANDOM_VARIABLE_DIV_POS, .. } := BMartingaleConvergence25
  let { RESCALED_TRUNCATED_L2, .. } := BMartingaleConvergence26
  -- @@SCOPE END

  let RESCALED_MAX_L2_BOUNDED ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"e <= &1 ==> (e + &1) / &2 <= &1")
    let r2 ← REAL_ARITH (← q r"&0 <= s ==> &0 < &1 + s")
    let r3 ← REAL_ARITH (← q r"&0 <= s ==> &0 < &1 + s")
    let r4 ← REAL_ARITH (← q r"&0 <= s ==> &1 <= abs(&1 + s)")
    let r5 ← REAL_ARITH (← q r"&0 <= v /\ v <= &1 ==> abs(&1 - v) <= &1 /\ abs(&0 - v) <= &1")
    let r6 ← REAL_ARITH (← q r"&0 <= s ==> &0 < abs(&1 + s)")
    let r7 ← REAL_ARITH (← q r"&0 <= s ==> max (&1 + s) (&1) = &1 + s")
    prove
      r"!p FF (B:num->A->bool).
       filtration p FF /\ (!n. B n IN prob_events p) /\
       (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
       ==> !n. expectation p
         (\x. abs(sum(0..n)
           (\k. (indicator_fn (B (SUC k)) x -
                 gen_cond_exp p (FF k)
                   (\y. indicator_fn (B (SUC k)) y) x) /
                max (&1 + sum(0..k)
                  (\j. gen_cond_exp p (FF j)
                    (\y. indicator_fn (B (SUC j)) y) x)) (&1)))) <= &1"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN ABBREV_TAC (← q r"v = \k x:A. gen_cond_exp p (FF k)
      (\y. indicator_fn (B (SUC k)) y) x") THEN SUBGOAL_THEN (← q r"!k (x:A). gen_cond_exp p (FF k)
      (\y. indicator_fn (B (SUC k)) y) x = (v:num->A->real) k x") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"!n. sub_sigma_algebra p ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [ASM_MESON_TAC [filtration], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. integrable p (\y:A. indicator_fn
      ((B:num->A->bool) (SUC k)) y)") ASSUME_TAC THENL [GEN_TAC THEN REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"v' = \k (x:A). max (min ((v:num->A->real) k x) (&1)) (&0)") THEN SUBGOAL_THEN (← q r"!k (x:A). &0 <= (v':num->A->real) k x /\ v' k x <= &1") ASSUME_TAC THENL [REPEAT GEN_TAC THEN EXPAND_TAC "v'" THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. random_variable p (\x:A. (v:num->A->real) k x)") (LABEL_TAC "RV_V") THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(\x:A. (v:num->A->real) k x) =
       gen_cond_exp p ((FF:num->(A->bool)->bool) k)
         (\y. indicator_fn ((B:num->A->bool) (SUC k)) y)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC MEASURABLE_WRT_IMP_RV THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) k") THEN ASM_MESON_TAC [GEN_COND_EXP_MEASURABLE_WRT], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
      {x:A | !k. (v:num->A->real) k x = (v':num->A->real) k x}") (LABEL_TAC "VV") THENL [MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"INTERS {(\k. {x:A | &0 <= (v:num->A->real) k x /\
       v k x <= &1}) n | n IN (:num)}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN GEN_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"{x:A | &0 <= (v:num->A->real) n x /\ v n x <= &1} =
        {x | &0 <= gen_cond_exp p (FF n) (\y. indicator_fn (B (SUC n)) y) x /\
         gen_cond_exp p (FF n) (\y. indicator_fn (B (SUC n)) y) x <= &1}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"B:num->A->bool")] COND_EXP_INDICATOR_BOUNDED_AE) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [], REWRITE_TAC [IN_INTERS, IN_ELIM_THM, IN_UNIV] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN DISCH_TAC THEN X_GEN_TAC (← q r"k:num") THEN SUBGOAL_THEN (← q r"&0 <= (v:num->A->real) k x /\ v k x <= &1") MP_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{x:A | &0 <= (v:num->A->real) k x /\ v k x <= &1}"))) THEN REWRITE_TAC [IN_ELIM_THM] THEN ANTS_TAC THENL [EXISTS_TAC (← q r"k:num") THEN REWRITE_TAC [], SIMP_TAC []], ALL_TAC] THEN EXPAND_TAC "v'" THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. almost_surely p
      {x:A | sum (0..n) (\k. (indicator_fn (B (SUC k)) x - (v:num->A->real) k x) /
        max (&1 + sum (0..k) (\j. v j x)) (&1)) =
       sum (0..n) (\k. (indicator_fn (B (SUC k)) x - (v':num->A->real) k x) /
        (&1 + sum (0..k) (\j. v' j x)))}") (LABEL_TAC "EQ") THENL [GEN_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | !k. (v:num->A->real) k x = (v':num->A->real) k x}") THEN CONJ_TAC THENL [REMOVE_THEN "VV" (fun th => REWRITE_TAC [th]), ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"(v:num->A->real) k x = (v':num->A->real) k x") ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"sum (0..k) (\j. (v:num->A->real) j x) =
       sum (0..k) (\j. (v':num->A->real) j x)") ASSUME_TAC THENL [MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 <= sum (0..k) (\j. (v':num->A->real) j x)") ASSUME_TAC THENL [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_MESON_TAC [], ALL_TAC] THEN ASM_REWRITE_TAC [] THEN AP_TERM_TAC THEN MATCH_MP_TAC r7 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. integrable p (\x:A. abs(sum (0..n)
      (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
        (v:num->A->real) k x) /
        max (&1 + sum (0..k) (\j. v j x)) (&1))))") (LABEL_TAC "INT") THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_ABS THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"B:num->A->bool")] RESCALED_MAX_MARTINGALE) THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [martingale, submartingale] THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. expectation p
      (\x:A. (sum (0..n) (\k. (indicator_fn (B (SUC k)) x -
        (v':num->A->real) k x) /
        (&1 + sum (0..k) (\j. v' j x)))) pow 2) <= &1") (LABEL_TAC "L2") THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"B:num->A->bool")] RESCALED_TRUNCATED_L2) THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"!k (x:A). max (min (gen_cond_exp p ((FF:num->(A->bool)->bool) k)
       (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x) (&1)) (&0) =
       (v':num->A->real) k x") (fun th => REWRITE_TAC [th]) THEN REPEAT GEN_TAC THEN EXPAND_TAC "v'" THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n (x:A). abs(sum (0..n) (\k. (indicator_fn
      ((B:num->A->bool) (SUC k)) x - (v':num->A->real) k x) /
      (&1 + sum (0..k) (\j. v' j x)))) <= &(SUC n)") (LABEL_TAC "BD") THENL [REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum (0..n) (\k:num. abs((indicator_fn
       ((B:num->A->bool) (SUC k)) x - (v':num->A->real) k x) /
       (&1 + sum (0..k) (\j. v' j x))))") THEN REWRITE_TAC [SUM_ABS_NUMSEG] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum (0..n) (\k:num. &1)") THEN CONJ_TAC THENL [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN REWRITE_TAC [REAL_ABS_DIV] THEN SUBGOAL_THEN (← q r"&0 < abs(&1 + sum(0..k) (\j. (v':num->A->real) j x))") ASSUME_TAC THENL [MATCH_MP_TAC r6 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_MESON_TAC [], ALL_TAC] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN REWRITE_TAC [REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&1") THEN CONJ_TAC THENL [REWRITE_TAC [indicator_fn] THEN COND_CASES_TAC THEN ASM_MESON_TAC [r5], MATCH_MP_TAC r4 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_MESON_TAC []], REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0, ADD1, REAL_MUL_RID] THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. integrable p (\x:A. (sum (0..n)
      (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
        (v':num->A->real) k x) /
        (&1 + sum (0..k) (\j. v' j x)))) pow 2)") (LABEL_TAC "I2") THENL [X_GEN_TAC (← q r"m:num") THEN MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"(&(SUC m)) pow 2") THEN CONJ_TAC THENL [SUBGOAL_THEN (← q r"random_variable p (\x:A. sum (0..m)
       (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
         (v':num->A->real) k x) /
         (&1 + sum (0..k) (\j. v' j x))))") (fun rv_th => tactic_of do pure (MP_TAC (← SPEC (← q r"2") (← MATCH_MP RANDOM_VARIABLE_POW rv_th)) THEN REWRITE_TAC [])) THEN MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "v'" THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN CONJ_TAC THENL [USE_THEN "RV_V" MATCH_ACCEPT_TAC, REWRITE_TAC [RANDOM_VARIABLE_CONST]], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN REPEAT STRIP_TAC THEN BETA_TAC THEN EXPAND_TAC "v'" THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN CONJ_TAC THENL [USE_THEN "RV_V" MATCH_ACCEPT_TAC, REWRITE_TAC [RANDOM_VARIABLE_CONST]], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r3 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC [REAL_ABS_POS] THEN USE_THEN "BD" (MP_TAC o (SPECL [(← q r"m:num"), (← q r"x:A")])) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. integrable p (\x:A. sum (0..n)
      (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
        (v':num->A->real) k x) /
        (&1 + sum (0..k) (\j. v' j x))))") (LABEL_TAC "IT") THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_BOUNDED THEN EXISTS_TAC (← q r"&(SUC n)") THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_DIV_POS THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_SUB THEN CONJ_TAC THENL [REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_IMP_RANDOM_VARIABLE THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], ALL_TAC] THEN EXPAND_TAC "v'" THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN CONJ_TAC THENL [USE_THEN "RV_V" MATCH_ACCEPT_TAC, REWRITE_TAC [RANDOM_VARIABLE_CONST]], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_ADD THEN CONJ_TAC THENL [REWRITE_TAC [RANDOM_VARIABLE_CONST], ALL_TAC] THEN MATCH_MP_TAC RANDOM_VARIABLE_SUM THEN REPEAT STRIP_TAC THEN BETA_TAC THEN EXPAND_TAC "v'" THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN CONJ_TAC THENL [USE_THEN "RV_V" MATCH_ACCEPT_TAC, REWRITE_TAC [RANDOM_VARIABLE_CONST]], REWRITE_TAC [RANDOM_VARIABLE_CONST]], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN USE_THEN "BD" (MP_TAC o (SPECL [(← q r"n:num"), (← q r"x:A")])) THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. expectation p
      (\x:A. abs(sum (0..n) (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
        (v':num->A->real) k x) /
        (&1 + sum (0..k) (\j. v' j x))))) <= &1") (LABEL_TAC "L1T") THENL [GEN_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"(expectation p (\x:A. (sum (0..n)
       (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
         (v':num->A->real) k x) /
         (&1 + sum (0..k) (\j. v' j x)))) pow 2) + &1) / &2") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_ABS_FROM_SQUARE THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_REWRITE_TAC []], MATCH_MP_TAC r1 THEN ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation p (\x:A. abs(sum (0..n)
      (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
        (v':num->A->real) k x) /
        (&1 + sum (0..k) (\j. v' j x)))))") THEN CONJ_TAC THENL [ALL_TAC, ASM_REWRITE_TAC []] THEN MATCH_MP_TAC EXPECTATION_MONO_AE THEN CONJ_TAC THENL [USE_THEN "INT" (fun th => REWRITE_TAC [th]), ALL_TAC] THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN USE_THEN "IT" (fun th => REWRITE_TAC [th]), ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"{x:A | sum (0..n) (\k. (indicator_fn
      ((B:num->A->bool) (SUC k)) x - (v:num->A->real) k x) /
      max (&1 + sum (0..k) (\j. v j x)) (&1)) =
      sum (0..n) (\k. (indicator_fn (B (SUC k)) x - (v':num->A->real) k x) /
      (&1 + sum (0..k) (\j. v' j x)))}") THEN CONJ_TAC THENL [USE_THEN "EQ" (fun th => REWRITE_TAC [th]), ALL_TAC] THEN REWRITE_TAC [IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC [REAL_LE_REFL])

  let RESCALED_INDICATOR_CONVERGENCE_MAX ← prove
    r"!p FF (B:num->A->bool).
     filtration p FF /\ (!n. B n IN prob_events p) /\
     (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
     ==> almost_surely p
         {x | ?L. ((\n. sum(0..n)
           (\k. (indicator_fn (B (SUC k)) x -
                 gen_cond_exp p (FF k)
                   (\y. indicator_fn (B (SUC k)) y) x) /
                max (&1 + sum(0..k)
                  (\j. gen_cond_exp p (FF j)
                    (\y. indicator_fn (B (SUC j)) y) x)) (&1)))
              ---> L) sequentially}"
    (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"martingale p (\n. (FF:num->(A->bool)->bool)(SUC n))
     (\n (x:A). sum(0..n)
       (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
             gen_cond_exp p (FF k)
               (\y. indicator_fn (B (SUC k)) y) x) /
            max (&1 + sum(0..k)
              (\j. gen_cond_exp p (FF j)
                (\y. indicator_fn (B (SUC j)) y) x)) (&1)))") (LABEL_TAC "MART") THENL [MATCH_MP_TAC RESCALED_MAX_MARTINGALE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. expectation (p:A prob_space)
     (\x. abs(sum(0..n)
       (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
             gen_cond_exp p (FF k)
               (\y. indicator_fn (B (SUC k)) y) x) /
            max (&1 + sum(0..k)
              (\j. gen_cond_exp p (FF j)
                (\y. indicator_fn (B (SUC j)) y) x)) (&1)))) <= &1") (LABEL_TAC "L1") THENL [MATCH_MP_TAC RESCALED_MAX_L2_BOUNDED THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\n:num. (FF:num->(A->bool)->bool)(SUC n)"), (← q r"\n (x:A). sum(0..n)
      (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
            gen_cond_exp p (FF k)
              (\y. indicator_fn (B (SUC k)) y) x) /
           max (&1 + sum(0..k)
             (\j. gen_cond_exp p (FF j)
               (\y. indicator_fn (B (SUC j)) y) x)) (&1))"), (← q r"&1")] SUBMARTINGALE_CONVERGENCE_L1_BOUNDED) THEN REWRITE_TAC [] THEN DISCH_THEN (fun th => MATCH_MP_TAC th) THEN CONJ_TAC THENL [MATCH_MP_TAC MARTINGALE_IMP_SUBMARTINGALE THEN ASM_REWRITE_TAC [], ASM_REWRITE_TAC []])

  let RESCALED_INDICATOR_CONVERGENCE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= s ==> &1 <= &1 + s")
    let r2 ← REAL_ARITH (← q r"max a b = a <=> b <= a")
    prove
      r"!p FF (B:num->A->bool).
       filtration p FF /\ (!n. B n IN prob_events p) /\
       (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
       ==> almost_surely p
           {x | ?L. ((\n. sum(0..n)
             (\k. (indicator_fn (B (SUC k)) x -
                   gen_cond_exp p (FF k)
                     (\y. indicator_fn (B (SUC k)) y) x) /
                  (&1 + sum(0..k)
                    (\j. gen_cond_exp p (FF j)
                      (\y. indicator_fn (B (SUC j)) y) x))))
                ---> L) sequentially}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"almost_surely p
       (INTERS {{x:A | &0 <=
         gen_cond_exp p (FF k)
           (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x} |
         k IN (:num)})") (LABEL_TAC "NONNEG_AS") THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN GEN_TAC THEN MATCH_MP_TAC GEN_COND_EXP_NONNEG THEN REPEAT CONJ_TAC THENL [ASM_MESON_TAC [filtration], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
       {x:A | ?L. ((\n. sum(0..n)
         (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
               gen_cond_exp p (FF k)
                 (\y. indicator_fn (B (SUC k)) y) x) /
              max (&1 + sum(0..k)
                (\j. gen_cond_exp p (FF j)
                  (\y. indicator_fn (B (SUC j)) y) x)) (&1)))
         ---> L) sequentially}") (LABEL_TAC "CONV_MAX") THENL [MATCH_MP_TAC RESCALED_INDICATOR_CONVERGENCE_MAX THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
       ((INTERS {{x:A | &0 <=
         gen_cond_exp p (FF k)
           (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x} |
         k IN (:num)}) INTER
        {x | ?L. ((\n. sum(0..n)
          (\k. (indicator_fn (B (SUC k)) x -
                gen_cond_exp p (FF k)
                  (\y. indicator_fn (B (SUC k)) y) x) /
               max (&1 + sum(0..k)
                 (\j. gen_cond_exp p (FF j)
                   (\y. indicator_fn (B (SUC j)) y) x)) (&1)))
          ---> L) sequentially})") MP_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC [], ALL_TAC] THEN DISCH_TAC THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"(INTERS {{x:A | &0 <=
        gen_cond_exp p (FF k)
          (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x} |
        k IN (:num)}) INTER
      {x | ?L. ((\n. sum(0..n)
        (\k. (indicator_fn (B (SUC k)) x -
              gen_cond_exp p (FF k)
                (\y. indicator_fn (B (SUC k)) y) x) /
             max (&1 + sum(0..k)
               (\j. gen_cond_exp p (FF j)
                 (\y. indicator_fn (B (SUC j)) y) x)) (&1)))
        ---> L) sequentially}") THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [IN_INTER, IN_INTERS, IN_ELIM_THM] THEN REWRITE_TAC [FORALL_IN_GSPEC, IN_UNIV] THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!k. &0 <= gen_cond_exp p (FF k)
       (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) (x:A)") ASSUME_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{x:A | &0 <= gen_cond_exp p (FF k)
        (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x}"))) THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC (← q r"k:num") THEN REFL_TAC, ALL_TAC] THEN EXISTS_TAC (← q r"L:real") THEN MATCH_MP_TAC (← ISPEC (← q r"sequentially") REALLIM_TRANSFORM_EVENTUALLY) THEN EXISTS_TAC (← q r"\n. sum(0..n)
      (\k. (indicator_fn ((B:num->A->bool) (SUC k)) (x:A) -
            gen_cond_exp p (FF k)
              (\y. indicator_fn (B (SUC k)) y) x) /
           max (&1 + sum(0..k)
             (\j. gen_cond_exp p (FF j)
               (\y. indicator_fn (B (SUC j)) y) x)) (&1))") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC (← q r"0") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q r"k:num") THEN STRIP_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"max (&1 + sum(0..k)
       (\j. gen_cond_exp p (FF j)
         (\y. indicator_fn ((B:num->A->bool) (SUC j)) y) (x:A))) (&1) =
      &1 + sum(0..k)
       (\j. gen_cond_exp p (FF j)
         (\y. indicator_fn (B (SUC j)) y) x)") (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [r2] THEN MATCH_MP_TAC r1 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC [])

  let LEVY_CONDITIONAL_BOREL_CANTELLI ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← ARITH_RULE (← q r"0 + 1 = 1")
    let r2 ← REAL_ARITH (← q r"&0 <= s ==> &0 < &1 + s")
    prove
      r"!p FF (B:num->A->bool).
       filtration p FF /\ (!n. B n IN prob_events p) /\
       (!n. B n SUBSET prob_carrier p) /\ (!n. B n IN FF n)
       ==> almost_surely p
           {x | x IN limsup_events B <=>
                (!M. ?N. &M <= sum(0..N)
                  (\k. gen_cond_exp p (FF k)
                    (\y. indicator_fn (B (SUC k)) y) x))}"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"almost_surely p
       (INTERS {{x:A | &0 <= gen_cond_exp p (FF k)
         (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x} | k IN (:num)})") (LABEL_TAC "NONNEG_AS") THENL [MATCH_MP_TAC ALMOST_SURELY_COUNTABLE_INTER THEN GEN_TAC THEN MATCH_MP_TAC GEN_COND_EXP_NONNEG THEN REPEAT CONJ_TAC THENL [ASM_MESON_TAC [filtration], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC INTEGRABLE_INDICATOR THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely p
       {x:A | ?L. ((\n. sum(0..n)
         (\k. (indicator_fn ((B:num->A->bool) (SUC k)) x -
               gen_cond_exp p (FF k)
                 (\y. indicator_fn (B (SUC k)) y) x) /
              (&1 + sum(0..k)
                (\j. gen_cond_exp p (FF j)
                  (\y. indicator_fn (B (SUC j)) y) x))))
         ---> L) sequentially}") (LABEL_TAC "CONV_AS") THENL [MATCH_MP_TAC RESCALED_INDICATOR_CONVERGENCE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC ALMOST_SURELY_SUBSET THEN EXISTS_TAC (← q r"(INTERS {{x:A | &0 <= gen_cond_exp p (FF k)
       (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x} | k IN (:num)})
      INTER
      {x | ?L. ((\n. sum(0..n)
        (\k. (indicator_fn (B (SUC k)) x -
              gen_cond_exp p (FF k)
                (\y. indicator_fn (B (SUC k)) y) x) /
             (&1 + sum(0..k)
               (\j. gen_cond_exp p (FF j)
                 (\y. indicator_fn (B (SUC j)) y) x))))
        ---> L) sequentially}") THEN CONJ_TAC THENL [MATCH_MP_TAC ALMOST_SURELY_INTER THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [IN_INTER, IN_ELIM_THM, IN_INTERS] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN (← q r"L:real") ASSUME_TAC)) THEN SUBGOAL_THEN (← q r"!k. &0 <= gen_cond_exp p (FF k)
       (\y:A. indicator_fn ((B:num->A->bool) (SUC k)) y) x") (LABEL_TAC "NONNEG") THENL [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"{x:A | &0 <= gen_cond_exp p (FF k)
        (\y. indicator_fn ((B:num->A->bool) (SUC k)) y) x}"))) THEN REWRITE_TAC [IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [IN_ELIM_THM, IN_UNIV] THEN MESON_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"v = \k. gen_cond_exp p (FF k)
       (\y:A. indicator_fn ((B:num->A->bool) (SUC k)) y) x") THEN SUBGOAL_THEN (← q r"((\n. sum(0..n) (\k:num. (indicator_fn ((B:num->A->bool) (SUC k)) x -
        (v:num->real) k) / (&1 + sum(0..k) v))) ---> L) sequentially") (LABEL_TAC "CONV2") THENL [FIRST_X_ASSUM (fun th => tactic_of do pure ((← do if ← (do let z4 ← (do let z5 ← (pure th); pure (concl z5)); let z3 ← (q r"sequentially"); pure (free_in z3 z4)) then pure (MP_TAC th) else throw ""))) THEN EXPAND_TAC "v" THEN REWRITE_TAC [], ALL_TAC] THEN ABBREV_TAC (← q r"a = \k:num. (indicator_fn ((B:num->A->bool) (SUC k)) x -
       (v:num->real) k) /
       (&1 + sum(0..k) v)") THEN REWRITE_TAC [LIMSUP_EVENTS_IFF_SUM_UNBOUNDED] THEN SUBGOAL_THEN (← q r"(!M:num. ?N. &M <= sum(0..N) (\k. indicator_fn ((B:num->A->bool) k) x))
      <=> (!M:num. ?N. &M <= sum(0..SUC N)
        (\k. indicator_fn (B k) x))") SUBST1_TAC THENL [EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC (← q r"M:num") THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"M:num"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN EXISTS_TAC (← q r"N0:num") THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum(0..N0) (\k. indicator_fn ((B:num->A->bool) k) x)") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN REWRITE_TAC [FINITE_NUMSEG, SUBSET, IN_NUMSEG] THEN CONJ_TAC THENL [ARITH_TAC, GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"M:num"))) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N0:num")) THEN EXISTS_TAC (← q r"SUC N0") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. &0 <= (v:num->real) k") ASSUME_TAC THENL [GEN_TAC THEN USE_THEN "NONNEG" (MP_TAC o (SPEC (← q r"k:num"))) THEN EXPAND_TAC "v" THEN REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. &0 < &1 + sum(0..k) (v:num->real)") (LABEL_TAC "VP") THENL [GEN_TAC THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!k. (a:num->real) k * (&1 + sum(0..k) v) =
       indicator_fn ((B:num->A->bool) (SUC k)) x - v k") ASSUME_TAC THENL [GEN_TAC THEN SUBGOAL_THEN (← q r"(a:num->real) k =
       (indicator_fn ((B:num->A->bool) (SUC k)) x - v k) /
       (&1 + sum(0..k) v)") SUBST1_TAC THENL [EXPAND_TAC "a" THEN REWRITE_TAC [], ALL_TAC] THEN MATCH_MP_TAC REAL_DIV_RMUL THEN USE_THEN "VP" (MP_TAC o (SPEC (← q r"k:num"))) THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!N. sum(0..SUC N) (\k. indicator_fn ((B:num->A->bool) k) x) =
       indicator_fn (B 0) x + sum(0..N) (v:num->real) +
       sum(0..N) (\k. a k * (&1 + sum(0..k) v))") (LABEL_TAC "IDENT") THENL [ASM_REWRITE_TAC [] THEN GEN_TAC THEN REWRITE_TAC [SUM_SUB_NUMSEG] THEN MP_TAC (← ISPECL [(← q r"\k:num. indicator_fn ((B:num->A->bool) k) x"), (← q r"0"), (← q r"SUC N")] SUM_CLAUSES_LEFT) THEN REWRITE_TAC [LE_0] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN REWRITE_TAC [r1] THEN SUBGOAL_THEN (← q r"sum(1..SUC N) (\k:num. indicator_fn ((B:num->A->bool) k) x) =
       sum(0..N) (\k. indicator_fn (B (SUC k)) x)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"1"), (← q r"\k:num. indicator_fn ((B:num->A->bool) k) x"), (← q r"0"), (← q r"N:num")] SUM_OFFSET) THEN REWRITE_TAC [ADD1, ADD_CLAUSES], ALL_TAC] THEN REAL_ARITH_TAC, ALL_TAC] THEN USE_THEN "IDENT" (fun th => REWRITE_TAC [th]) THEN MP_TAC (← ISPECL [(← q r"v:num->real"), (← q r"a:num->real"), (← q r"indicator_fn ((B:num->A->bool) 0) x")] DECOMPOSITION_UNBOUNDED_IFF) THEN ANTS_TAC THENL [REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], ASM_MESON_TAC [], REWRITE_TAC [indicator_fn, IN_ELIM_THM] THEN COND_CASES_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SIMP_TAC [])

  let TRUNCATION_ABS_DIFF ← prove
    r"!x M. &0 <= M ==> abs(x - max (min x M) (--M)) = max (abs x - M) (&0)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [real_max, real_min] THEN REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC []) THEN ASM_REAL_ARITH_TAC)

  let TRUNCATION_PRESERVES_LIMIT ← prove
    r"!f:num->real g M.
     (f ---> g) sequentially /\ &0 <= M
     ==> ((\n. max (min (f n) M) (--M)) ---> max (min g M) (--M)) sequentially"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC [] THEN REWRITE_TAC [real_max, real_min] THEN REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC []) THEN ASM_REAL_ARITH_TAC)

  let RANDOM_VARIABLE_TRUNCATION ← prove
    r"!p:A prob_space f M.
     random_variable p f
     ==> random_variable p (\x. max (min (f x) M) (--M))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC RANDOM_VARIABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC RANDOM_VARIABLE_MIN THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [RANDOM_VARIABLE_CONST], REWRITE_TAC [RANDOM_VARIABLE_CONST]])

  let INTEGRABLE_TRUNCATION ← prove
    r"!p:A prob_space f M.
     integrable p f
     ==> integrable p (\x. max (min (f x) M) (--M))"
    (REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_MAX THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MIN THEN ASM_REWRITE_TAC [INTEGRABLE_CONST], REWRITE_TAC [INTEGRABLE_CONST]])

  -- @@RETURN BEGIN
  return { RESCALED_MAX_L2_BOUNDED, RESCALED_INDICATOR_CONVERGENCE_MAX,
           RESCALED_INDICATOR_CONVERGENCE, LEVY_CONDITIONAL_BOREL_CANTELLI,
           TRUNCATION_ABS_DIFF, TRUNCATION_PRESERVES_LIMIT, RANDOM_VARIABLE_TRUNCATION,
           INTEGRABLE_TRUNCATION }
  -- @@RETURN END



/- ---------------------------------------------------------------------- -/
/- martingale_convergence.ml phrases from line 18008 to 18285             -/
/- ---------------------------------------------------------------------- -/

structure MartingaleConvergence28 where
  -- @@FIELDS
  UI_POINTWISE_L1_AE : thm
  REAL_EQ_EPSILON : thm
  UI_MARTINGALE_CLOSURE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupMartingaleConvergence28 [HolBase] (D : MartingaleConvergenceDeps) (BMartingaleConvergence09 : MartingaleConvergence09) (BMartingaleConvergence10 : MartingaleConvergence10) (BMartingaleConvergence17 : MartingaleConvergence17) :
    ExceptT String IO MartingaleConvergence28 := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, .. } := D
  let { CONTRAPOS_THM, DOMINATED_CONVERGENCE_AE, ETA_AX, EXPECTATION_ABS_LE,
        EXPECTATION_ADD, EXPECTATION_CONST, EXPECTATION_EXT, EXPECTATION_MONO,
        EXPECTATION_POS, EXPECTATION_SUB, EXPECTATION_TAIL_POS, FUN_EQ_THM, IMP_IMP,
        INTEGRABLE_ABS, INTEGRABLE_ADD, INTEGRABLE_CONST, INTEGRABLE_MAX_SUB_CONST,
        INTEGRABLE_MIN, INTEGRABLE_MUL_INDICATOR_FN, INTEGRABLE_POINTWISE_LIMIT_UI,
        INTEGRABLE_SUB, INTEGRABLE_TAIL_VANISHES, IN_DIFF, IN_ELIM_THM, LE_REFL, .. } := D.core1
  let { MARTINGALE_IMP_SUBMARTINGALE, MARTINGALE_TOWER, MAX_ABS_SUB_TRIANGLE,
        PROB_SPACE_SIGMA_ALGEBRA, RANDOM_VARIABLE_CONST, REALLIM_ABS, REALLIM_CONST,
        REALLIM_MIN, REALLIM_NULL, REALLIM_SEQUENTIALLY, REAL_ABS_MUL, REAL_ABS_NUM,
        REAL_ABS_POS, .. } := D.core2
  let { REAL_LET_TRANS, REAL_LE_MUL, REAL_LE_REFL, REAL_LE_TRANS, REAL_MUL_RID,
        REAL_MUL_RZERO, REAL_POS, REAL_SUB_RZERO, RIGHT_IMP_FORALL_THM,
        SIGMA_ALGEBRA_DIFF, .. } := D.core3
  let { SUBSET, SUBSET_TRANS, adapted, almost_surely, filtration, indicator_fn,
        integrable, martingale, null_event, prob_carrier, reallim, sigma_algebra,
        sub_sigma_algebra, uniformly_integrable, .. } := D.core4
  let { GEN_COND_EXP_CONDITIONING, GEN_COND_EXP_INTEGRABLE,
        GEN_COND_EXP_MEASURABLE_WRT, .. } := BMartingaleConvergence09
  let { GEN_COND_EXP_AE_UNIQUE, .. } := BMartingaleConvergence10
  let { UI_SUBMARTINGALE_CONVERGENCE_AS, .. } := BMartingaleConvergence17
  -- @@SCOPE END

  let UI_POINTWISE_L1_AE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"&0 <= a /\ &0 <= M ==> &0 <= min a M")
    let r2 ← REAL_ARITH (← q r"&0 <= M ==> min (&0) M = &0")
    let r6 ← REAL_ARITH (← q r"&0 <= M ==> abs(&0) <= M")
    let r7 ← REAL_ARITH (← q r"&0 <= a /\ &0 <= M ==> abs(min a M) <= M")
    let r8 ← REAL_ARITH (← q r"&0 <= x ==> abs x = x")
    prove
      r"!p:A prob_space (X:num->A->real) f.
      uniformly_integrable p X /\ integrable p f /\
      almost_surely p {x | ((\n. X n x) ---> f x) sequentially}
      ==> ((\n. expectation p (\x. abs(X n x - f x))) ---> &0) sequentially"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"uniformly_integrable (p:A prob_space) (X:num->A->real)") THEN REWRITE_TAC [uniformly_integrable] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. random_variable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [GEN_TAC THEN UNDISCH_TAC (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [integrable] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"random_variable (p:A prob_space) (f:A->real)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"integrable (p:A prob_space) (f:A->real)") THEN REWRITE_TAC [integrable] THEN STRIP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [REALLIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"&0 < e / &3") ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [REAL_SUB_RZERO] THEN SUBGOAL_THEN (← q r"!n:num. &0 <= expectation (p:A prob_space)
      (\x:A. abs((X:num->A->real) n x - (f:A->real) x))") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. abs(expectation (p:A prob_space)
      (\x:A. abs((X:num->A->real) n x - (f:A->real) x))) =
      expectation p (\x. abs(X n x - f x))") (fun th => REWRITE_TAC [th]) THENL [GEN_TAC THEN MATCH_MP_TAC r8 THEN ASM_REWRITE_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"uniformly_integrable (p:A prob_space) (X:num->A->real)") THEN REWRITE_TAC [uniformly_integrable] THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"K1:real")) THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"f:A->real")] INTEGRABLE_TAIL_VANISHES) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN ABBREV_TAC (← q r"K = max K1 (&N1)") THEN SUBGOAL_THEN (← q r"&0 <= K") ASSUME_TAC THENL [EXPAND_TAC "K" THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"!n:num. expectation (p:A prob_space)
      (\x:A. max (abs((X:num->A->real) n x) - K) (&0)) < e / &3") ASSUME_TAC THENL [GEN_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x:A. max (abs((X:num->A->real) n x) - K1) (&0))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MAX_SUB_CONST THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_MAX_SUB_CONST THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"K1 <= K") (fun th => MP_TAC th THEN REAL_ARITH_TAC) THEN EXPAND_TAC "K" THEN REAL_ARITH_TAC], ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
      (\x:A. max (abs((f:A->real) x) - &N1) (&0)) < e / &3") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space)
       (\x:A. max (abs((f:A->real) x) - &N1) (&0))") MP_TAC THENL [MATCH_MP_TAC EXPECTATION_TAIL_POS THEN ASM_REWRITE_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"!n:num. N1 <= n ==>
       abs(expectation (p:A prob_space)
         (\x:A. max (abs((f:A->real) x) - &n) (&0)) - &0) < e / &3") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"N1:num"))) THEN REWRITE_TAC [LE_REFL, REAL_SUB_RZERO] THEN REAL_ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
      (\x:A. max (abs((f:A->real) x) - K) (&0)) < e / &3") ASSUME_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x:A. max (abs((f:A->real) x) - &N1) (&0))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MAX_SUB_CONST THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC INTEGRABLE_MAX_SUB_CONST THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN SUBGOAL_THEN (← q r"&N1 <= K") (fun th => MP_TAC th THEN REAL_ARITH_TAC) THEN EXPAND_TAC "K" THEN REAL_ARITH_TAC], ASM_REWRITE_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. expectation (p:A prob_space) (\x:A. min (abs((X:num->A->real) n x -
         (f:A->real) x)) (&2 * K))) ---> &0) sequentially") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"&0 = expectation (p:A prob_space) (\x:A. &0)") SUBST1_TAC THENL [REWRITE_TAC [EXPECTATION_CONST], ALL_TAC] THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (\x:A. &0) /\
        ((\n. expectation (p:A prob_space) (\x:A. min (abs((X:num->A->real) n x -
         (f:A->real) x)) (&2 * K))) --->
        expectation p (\x:A. &0)) sequentially") MP_TAC THENL [ALL_TAC, SIMP_TAC []] THEN MATCH_MP_TAC DOMINATED_CONVERGENCE_AE THEN EXISTS_TAC (← q r"\x:A. &2 * K") THEN REPEAT CONJ_TAC THENL [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_MIN THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], REWRITE_TAC [INTEGRABLE_CONST], GEN_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r7 THEN ASM_SIMP_TAC [REAL_ABS_POS, REAL_LE_MUL, REAL_POS], REWRITE_TAC [RANDOM_VARIABLE_CONST], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r6 THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_POS] THEN ASM_REWRITE_TAC [], BETA_TAC THEN UNDISCH_TAC (← q r"almost_surely (p:A prob_space)
        {x:A | ((\n. (X:num->A->real) n x) ---> (f:A->real) x) sequentially}") THEN REWRITE_TAC [almost_surely] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:A->bool") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"N:A->bool") THEN ASM_REWRITE_TAC [] THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC (← q r"{x:A | x IN prob_carrier p /\
        ~(x IN {x | ((\n. (X:num->A->real) n x) ---> (f:A->real) x)
          sequentially})}") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN FIRST_X_ASSUM (MP_TAC o (checkM (fun z3 => (do let z4 ← (do let z5 ← (pure z3); pure (concl z5)); pure (is_neg z4))))) THEN REWRITE_TAC [CONTRAPOS_THM] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"((\n. (X:num->A->real) n x - (f:A->real) x) ---> &0)
        sequentially") ASSUME_TAC THENL [REWRITE_TAC [(← GSYM REALLIM_NULL)] THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n:num. abs((X:num->A->real) n x - (f:A->real) x)) ---> &0)
        sequentially") ASSUME_TAC THENL [MP_TAC (← ISPEC (← q r"sequentially") REALLIM_ABS) THEN DISCH_THEN (MP_TAC o (SPECL [(← q r"\n:num. (X:num->A->real) n x - (f:A->real) x"), (← q r"&0")])) THEN REWRITE_TAC [REAL_ABS_NUM] THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"&0 = min (&0) (&2 * K)") SUBST1_TAC THENL [CONV_TAC SYM_CONV THEN MATCH_MP_TAC r2 THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_POS] THEN ASM_REWRITE_TAC [], MATCH_MP_TAC REALLIM_MIN THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [REALLIM_CONST]]]], ALL_TAC] THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e / &3"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N2:num")) THEN EXISTS_TAC (← q r"N2:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
      (\x:A. min (abs((X:num->A->real) n x - (f:A->real) x)) (&2 * K)) <
      e / &3") ASSUME_TAC THENL [FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"n:num"))) THEN ASM_REWRITE_TAC [REAL_SUB_RZERO] THEN SUBGOAL_THEN (← q r"&0 <= expectation (p:A prob_space)
       (\x:A. min (abs((X:num->A->real) n x - (f:A->real) x)) (&2 * K))") MP_TAC THENL [MATCH_MP_TAC EXPECTATION_POS THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MIN THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC r1 THEN ASM_SIMP_TAC [REAL_ABS_POS, REAL_LE_MUL, REAL_POS]], REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
      (\x:A. abs((X:num->A->real) n x - (f:A->real) x)) =
      expectation p (\x. min (abs(X n x - f x)) (&2 * K)) +
      expectation p (\x. max (abs(X n x - f x) - &2 * K) (&0))") SUBST1_TAC THENL [MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. min (abs((X:num->A->real) n x - (f:A->real) x)) (&2 * K)"), (← q r"\x:A. max (abs((X:num->A->real) n x - (f:A->real) x) - &2 * K) (&0)")] EXPECTATION_ADD)) THEN ANTS_TAC THENL [CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MIN THEN CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [INTEGRABLE_CONST]], MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:num->A->real) n x - (f:A->real) x"), (← q r"&2 * K")] INTEGRABLE_MAX_SUB_CONST) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC []]], DISCH_THEN (SUBST1_TAC o GSYM) THEN MATCH_MP_TAC EXPECTATION_EXT THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN REAL_ARITH_TAC], ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
      (\x:A. max (abs((X:num->A->real) n x - (f:A->real) x) - &2 * K) (&0)) <
      &2 * e / &3") MP_TAC THENL [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x:A. max (abs((X:num->A->real) n x) - K) (&0) +
              max (abs((f:A->real) x) - K) (&0))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:num->A->real) n x - (f:A->real) x"), (← q r"&2 * K")] INTEGRABLE_MAX_SUB_CONST) THEN ANTS_TAC THENL [MATCH_MP_TAC INTEGRABLE_SUB THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC []], MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. max (abs((X:num->A->real) n x) - K) (&0)"), (← q r"\x:A. max (abs((f:A->real) x) - K) (&0)")] INTEGRABLE_ADD)) THEN ANTS_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MAX_SUB_CONST THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC []], GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN MP_TAC (← SPECL [(← q r"(X:num->A->real) n x"), (← q r"(f:A->real) x"), (← q r"K:real")] MAX_ABS_SUB_TRIANGLE) THEN REAL_ARITH_TAC], SUBGOAL_THEN (← q r"expectation (p:A prob_space)
        (\x:A. max (abs((X:num->A->real) n x) - K) (&0) +
               max (abs((f:A->real) x) - K) (&0)) =
        expectation p (\x. max (abs(X n x) - K) (&0)) +
        expectation p (\x. max (abs(f x) - K) (&0))") SUBST1_TAC THENL [MP_TAC (← BETA_RULE (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. max (abs((X:num->A->real) n x) - K) (&0)"), (← q r"\x:A. max (abs((f:A->real) x) - K) (&0)")] EXPECTATION_ADD)) THEN ANTS_TAC THENL [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_MAX_SUB_CONST THEN REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], DISCH_THEN (fun th => REWRITE_TAC [th])], UNDISCH_TAC (← q r"!n:num. expectation (p:A prob_space)
         (\x:A. max (abs((X:num->A->real) n x) - K) (&0)) < e / &3") THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN UNDISCH_TAC (← q r"expectation (p:A prob_space)
         (\x:A. max (abs((f:A->real) x) - K) (&0)) < e / &3") THEN REAL_ARITH_TAC]], UNDISCH_TAC (← q r"expectation (p:A prob_space)
       (\x:A. min (abs((X:num->A->real) n x - (f:A->real) x)) (&2 * K)) <
       e / &3") THEN REAL_ARITH_TAC])

  let REAL_EQ_EPSILON ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"~(&0 < abs(x - y)) ==> x = y")
    prove
      r"!x y:real. (!e. &0 < e ==> abs(x - y) <= e) ==> x = y"
      (REPEAT STRIP_TAC THEN MATCH_MP_TAC r1 THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"abs(x - y) / &2"))) THEN ASM_REAL_ARITH_TAC)

  let UI_MARTINGALE_CLOSURE ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    let r1 ← REAL_ARITH (← q r"abs(x:real) < e ==> x <= e")
    prove
      r"!p:A prob_space (FF:num->(A->bool)->bool) (X:num->A->real).
      martingale p FF X /\ uniformly_integrable p X
      ==> ?f. integrable p f /\
              almost_surely p {x | ((\n. X n x) ---> f x) sequentially} /\
              ((\n. expectation p (\x. abs(X n x - f x))) ---> &0)
                sequentially /\
              (!n. almost_surely p
                {x | X n x = gen_cond_exp p (FF n) f x})"
      (REPEAT GEN_TAC THEN STRIP_TAC THEN SUBGOAL_THEN (← q r"filtration (p:A prob_space) (FF:num->(A->bool)->bool)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"martingale (p:A prob_space) FF (X:num->A->real)") THEN REWRITE_TAC [martingale] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"adapted (p:A prob_space) (FF:num->(A->bool)->bool)
      (X:num->A->real)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"martingale (p:A prob_space) FF (X:num->A->real)") THEN REWRITE_TAC [martingale] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. integrable (p:A prob_space) ((X:num->A->real) n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"martingale (p:A prob_space) FF (X:num->A->real)") THEN REWRITE_TAC [martingale] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n. sub_sigma_algebra (p:A prob_space)
      ((FF:num->(A->bool)->bool) n)") ASSUME_TAC THENL [UNDISCH_TAC (← q r"filtration (p:A prob_space) FF") THEN REWRITE_TAC [filtration] THEN MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"submartingale (p:A prob_space) FF (X:num->A->real)") ASSUME_TAC THENL [MATCH_MP_TAC MARTINGALE_IMP_SUBMARTINGALE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real")] UI_SUBMARTINGALE_CONVERGENCE_AS) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (REWRITE_RULE [almost_surely])) THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N0:A->bool") STRIP_ASSUME_TAC) THEN SUBGOAL_THEN (← q r"prob_carrier (p:A prob_space) DIFF (N0:A->bool)
      IN prob_events p") ASSUME_TAC THENL [MATCH_MP_TAC SIGMA_ALGEBRA_DIFF THEN REWRITE_TAC [PROB_SPACE_SIGMA_ALGEBRA] THEN CONJ_TAC THENL [MP_TAC (← ISPEC (← q r"p:A prob_space") PROB_SPACE_SIGMA_ALGEBRA) THEN REWRITE_TAC [sigma_algebra] THEN REWRITE_TAC [(← GSYM prob_carrier)] THEN MESON_TAC [], UNDISCH_TAC (← q r"null_event (p:A prob_space) (N0:A->bool)") THEN REWRITE_TAC [null_event] THEN MESON_TAC []], ALL_TAC] THEN EXISTS_TAC (← q r"\x:A. if x IN prob_carrier p DIFF N0
      then reallim sequentially (\n. (X:num->A->real) n x) else &0") THEN ABBREV_TAC (← q r"f = \x:A. if x IN prob_carrier p DIFF N0
      then reallim sequentially (\n. (X:num->A->real) n x) else &0") THEN SUBGOAL_THEN (← q r"integrable (p:A prob_space) (f:A->real)") ASSUME_TAC THENL [MATCH_MP_TAC INTEGRABLE_POINTWISE_LIMIT_UI THEN EXISTS_TAC (← q r"\n (x:A). (X:num->A->real) n x *
       indicator_fn (prob_carrier (p:A prob_space) DIFF N0) x") THEN CONJ_TAC THENL [REWRITE_TAC [uniformly_integrable] THEN CONJ_TAC THENL [GEN_TAC THEN REWRITE_TAC [(← GSYM ETA_AX)] THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], ALL_TAC] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN UNDISCH_TAC (← q r"uniformly_integrable (p:A prob_space) (X:num->A->real)") THEN REWRITE_TAC [uniformly_integrable] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (SPEC (← q r"e:real")))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"K:real")) THEN EXISTS_TAC (← q r"K:real") THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
        (\x. max (abs((X:num->A->real) n x) - K) (&0))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_MAX_SUB_CONST THEN REWRITE_TAC [(← GSYM ETA_AX)] THEN MATCH_MP_TAC INTEGRABLE_MUL_INDICATOR_FN THEN ASM_REWRITE_TAC [ETA_AX], MATCH_MP_TAC INTEGRABLE_MAX_SUB_CONST THEN ASM_REWRITE_TAC [ETA_AX], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN REWRITE_TAC [indicator_fn, REAL_ABS_MUL] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_ABS_NUM, REAL_MUL_RID, REAL_LE_REFL], REWRITE_TAC [REAL_ABS_NUM, REAL_MUL_RZERO, REAL_ABS_NUM] THEN REAL_ARITH_TAC]], ASM_REWRITE_TAC []], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN BETA_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN BETA_TAC THEN REWRITE_TAC [indicator_fn] THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p DIFF N0") THENL [ASM_REWRITE_TAC [REAL_MUL_RID] THEN SUBGOAL_THEN (← q r"?L. ((\n. (X:num->A->real) n x) ---> L) sequentially") MP_TAC THENL [UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\
        ~(x IN {x | ?L. ((\n. (X:num->A->real) n x) ---> L) sequentially})}
        SUBSET N0") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN UNDISCH_TAC (← q r"(x:A) IN prob_carrier p DIFF N0") THEN REWRITE_TAC [IN_DIFF] THEN MESON_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← SELECT_RULE th))) THEN REWRITE_TAC [(← GSYM reallim)], ASM_REWRITE_TAC [REAL_MUL_RZERO] THEN REWRITE_TAC [REALLIM_CONST]], ALL_TAC] THEN SUBGOAL_THEN (← q r"almost_surely (p:A prob_space)
        {x:A | ((\n. (X:num->A->real) n x) ---> (f:A->real) x) sequentially}") ASSUME_TAC THENL [REWRITE_TAC [almost_surely] THEN EXISTS_TAC (← q r"N0:A->bool") THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN REWRITE_TAC [] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"(x:A) IN prob_carrier p DIFF N0") THENL [UNDISCH_TAC (← q r"~((\n. (X:num->A->real) n x) ---> (f:A->real) x)
        sequentially") THEN REWRITE_TAC [] THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN BETA_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"?L. ((\n. (X:num->A->real) n x) ---> L) sequentially") MP_TAC THENL [UNDISCH_TAC (← q r"{x:A | x IN prob_carrier p /\
        ~(x IN {x | ?L. ((\n. (X:num->A->real) n x) ---> L) sequentially})}
        SUBSET N0") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN UNDISCH_TAC (← q r"(x:A) IN prob_carrier p DIFF N0") THEN REWRITE_TAC [IN_DIFF] THEN MESON_TAC [], ALL_TAC] THEN DISCH_THEN (fun th => tactic_of do pure (MP_TAC (← SELECT_RULE th))) THEN REWRITE_TAC [(← GSYM reallim)] THEN MESON_TAC [], UNDISCH_TAC (← q r"(x:A) IN prob_carrier p") THEN UNDISCH_TAC (← q r"~((x:A) IN prob_carrier p DIFF N0)") THEN REWRITE_TAC [IN_DIFF] THEN MESON_TAC []], ALL_TAC] THEN SUBGOAL_THEN (← q r"((\n. expectation (p:A prob_space)
          (\x. abs((X:num->A->real) n x - (f:A->real) x))) ---> &0)
        sequentially") ASSUME_TAC THENL [MATCH_MP_TAC UI_POINTWISE_L1_AE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"!n (a:A->bool). a IN (FF:num->(A->bool)->bool) n ==>
        expectation (p:A prob_space)
          (\x. (X:num->A->real) n x * indicator_fn a x) =
        expectation p (\x. (f:A->real) x * indicator_fn a x)") (LABEL_TAC "EQ_COND") THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_EQ_EPSILON THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE id [REALLIM_SEQUENTIALLY])) THEN REWRITE_TAC [REAL_SUB_RZERO] THEN SIMP_TAC [] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"e:real"))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") ASSUME_TAC) THEN ABBREV_TAC (← q r"m = n + N:num") THEN SUBGOAL_THEN (← q r"n <= (m:num) /\ N <= m") STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ARITH_TAC, ALL_TAC] THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. (X:num->A->real) m x * indicator_fn (a:A->bool) x) =
        expectation p (\x. X n x * indicator_fn a x)") ASSUME_TAC THENL [MP_TAC (← SPECL [(← q r"n:num"), (← q r"m:num"), (← q r"a:A->bool")] (← REWRITE_RULE [RIGHT_IMP_FORALL_THM, IMP_IMP] (← ISPECL [(← q r"p:A prob_space"), (← q r"FF:num->(A->bool)->bool"), (← q r"X:num->A->real")] MARTINGALE_TOWER))) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"(a:A->bool) IN prob_events (p:A prob_space)") ASSUME_TAC THENL [SUBGOAL_THEN (← q r"sub_sigma_algebra (p:A prob_space)
        ((FF:num->(A->bool)->bool) n)") MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN REWRITE_TAC [sub_sigma_algebra] THEN ASM_MESON_TAC [SUBSET], ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
       (\x. abs((X:num->A->real) m x - (f:A->real) x))") THEN CONJ_TAC THENL [FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
          (\x. (X:num->A->real) m x * indicator_fn (a:A->bool) x) -
         expectation p (\x. (f:A->real) x * indicator_fn a x) =
         expectation p (\x. (X m x - f x) * indicator_fn a x)") SUBST1_TAC THENL [MP_TAC (← ISPECL [(← q r"p:A prob_space"), (← q r"\x:A. (X:num->A->real) m x * indicator_fn (a:A->bool) x"), (← q r"\x:A. (f:A->real) x * indicator_fn (a:A->bool) x")] EXPECTATION_SUB) THEN ASM_SIMP_TAC [INTEGRABLE_MUL_INDICATOR_FN, ETA_AX] THEN DISCH_THEN (SUBST1_TAC o GSYM) THEN AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"expectation (p:A prob_space)
        (\x. abs(((X:num->A->real) m x - (f:A->real) x) *
          indicator_fn (a:A->bool) x))") THEN CONJ_TAC THENL [MATCH_MP_TAC EXPECTATION_ABS_LE THEN SUBGOAL_THEN (← q r"(\x:A. ((X:num->A->real) m x - (f:A->real) x) *
           indicator_fn (a:A->bool) x) =
          (\x. X m x * indicator_fn a x - f x * indicator_fn a x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_SIMP_TAC [INTEGRABLE_MUL_INDICATOR_FN, ETA_AX], ALL_TAC] THEN MATCH_MP_TAC EXPECTATION_MONO THEN REPEAT CONJ_TAC THENL [MATCH_MP_TAC INTEGRABLE_ABS THEN SUBGOAL_THEN (← q r"(\x:A. ((X:num->A->real) m x - (f:A->real) x) *
           indicator_fn (a:A->bool) x) =
          (\x. X m x * indicator_fn a x - f x * indicator_fn a x)") SUBST1_TAC THENL [REWRITE_TAC [FUN_EQ_THM] THEN REAL_ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_SIMP_TAC [INTEGRABLE_MUL_INDICATOR_FN, ETA_AX], MATCH_MP_TAC INTEGRABLE_ABS THEN MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC [ETA_AX], X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [indicator_fn, REAL_ABS_MUL] THEN COND_CASES_TAC THENL [REWRITE_TAC [REAL_ABS_NUM, REAL_MUL_RID, REAL_LE_REFL], REWRITE_TAC [REAL_ABS_NUM, REAL_MUL_RZERO, REAL_ABS_POS]]], MATCH_MP_TAC r1 THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN CONJ_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC GEN_COND_EXP_AE_UNIQUE THEN EXISTS_TAC (← q r"(FF:num->(A->bool)->bool) n") THEN REPEAT CONJ_TAC THENL [ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN UNDISCH_TAC (← q r"adapted (p:A prob_space) FF (X:num->A->real)") THEN REWRITE_TAC [adapted] THEN DISCH_THEN (MP_TAC o (SPEC (← q r"n:num"))) THEN REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_MEASURABLE_WRT THEN ASM_REWRITE_TAC [], REWRITE_TAC [ETA_AX] THEN MATCH_MP_TAC GEN_COND_EXP_INTEGRABLE THEN ASM_REWRITE_TAC [], X_GEN_TAC (← q r"a:A->bool") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"expectation (p:A prob_space)
         (\x. gen_cond_exp p ((FF:num->(A->bool)->bool) n) (f:A->real) x *
              indicator_fn (a:A->bool) x) =
        expectation p (\x. f x * indicator_fn a x)") SUBST1_TAC THENL [MATCH_MP_TAC GEN_COND_EXP_CONDITIONING THEN ASM_REWRITE_TAC [], ALL_TAC] THEN REMOVE_THEN "EQ_COND" (MP_TAC o (SPECL [(← q r"n:num"), (← q r"a:A->bool")])) THEN ASM_REWRITE_TAC []])

  -- @@RETURN BEGIN
  return { UI_POINTWISE_L1_AE, REAL_EQ_EPSILON, UI_MARTINGALE_CLOSURE }
  -- @@RETURN END

end HolProbability.MartingaleConvergence

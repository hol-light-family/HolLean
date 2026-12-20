/- File: HolTest/ProbabilityTest.lean
Runtime test suite: the 10 files of Probability/ (HolProbability/, wired by
SessionProbability/).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Probability/<file>.ml"`, then `string_of_thm`, newlines joined).
tools/probgrpAdiff and probgrpBdiff compare every theorem structurally and as
printed, the constants and definitions after loading, and the load messages.
Theorems that print with `?NNN` invented type variables are omitted here.
The files are in one test module so that each SessionProbability module
replays once. -/

import HolTest.CommonTest
import SessionProbability.Measure
import SessionProbability.RandomVariables
import SessionProbability.Independence
import SessionProbability.Expectation
import SessionProbability.Martingales
import SessionProbability.MartingaleConvergence
import SessionProbability.CharacteristicFunctions
import SessionProbability.Clt
import SessionProbability.Ergodic
import SessionProbability.Distributions

open HolCore.Kernel HolTest.CommonTest

#eval SessionProbability.Measure.ensureMeasure
#eval SessionProbability.RandomVariables.ensureRandomVariables
#eval SessionProbability.Independence.ensureIndependence
#eval SessionProbability.Expectation.ensureExpectation
#eval SessionProbability.Martingales.ensureMartingales
#eval SessionProbability.MartingaleConvergence.ensureMartingaleConvergence
#eval SessionProbability.CharacteristicFunctions.ensureCharacteristicFunctions
#eval SessionProbability.Clt.ensureClt
#eval SessionProbability.Ergodic.ensureErgodic
#eval SessionProbability.Distributions.ensureDistributions

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

-- Measure
#eval thm' "Measure.sigma_algebra" SessionProbability.Measure.«sigma_algebra»
  "|- forall f.        sigma_algebra f <=>        UNIONS f IN f /\\        (forall a. a IN f ==> UNIONS f DIFF a IN f) /\\        (forall s. s SUBSET f /\\ COUNTABLE s ==> UNIONS s IN f)"
#eval thm' "Measure.PROB_SPACE" SessionProbability.Measure.«PROB_SPACE»
  "|- forall p. prob p (prob_carrier p) = &1"
#eval thm' "Measure.PROB_FINITE_UNION_IN_EVENTS" SessionProbability.Measure.«PROB_FINITE_UNION_IN_EVENTS»
  "|- forall p s.        s SUBSET prob_events p /\\ FINITE s ==> UNIONS s IN prob_events p"
#eval thm' "Measure.POSITIVE_SET_UNION" SessionProbability.Measure.«POSITIVE_SET_UNION»
  "|- forall p mu A B.        signed_measure p mu /\\ positive_set p mu A /\\ positive_set p mu B        ==> positive_set p mu (A UNION B)"

-- RandomVariables
#eval thm' "RandomVariables.random_variable" SessionProbability.RandomVariables.«random_variable»
  "|- forall X p.        random_variable p X <=>        (forall a. {x | x IN prob_carrier p /\\ X x <= a} IN prob_events p)"
#eval thm' "RandomVariables.REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL" SessionProbability.RandomVariables.«REAL_OPEN_COUNTABLE_UNION_REAL_INTERVAL»
  "|- forall s.        real_open s        ==> (exists D.                 COUNTABLE D /\\                 (forall i.                      i IN D                      ==> i SUBSET s /\\ (exists a b. i = real_interval (a,b))) /\\                 UNIONS D = s)"
#eval thm' "RandomVariables.PROB_INDEXED_UNION_IN_EVENTS" SessionProbability.RandomVariables.«PROB_INDEXED_UNION_IN_EVENTS»
  "|- forall p A.        (forall n. A n IN prob_events p)        ==> UNIONS {A n | n IN (:num)} IN prob_events p"
#eval thm' "RandomVariables.DISTRIBUTION_IN_EVENTS" SessionProbability.RandomVariables.«DISTRIBUTION_IN_EVENTS»
  "|- forall p X b.        random_variable p X /\\ borel_in euclideanreal b        ==> {x | x IN prob_carrier p /\\ X x IN b} IN prob_events p"

-- Independence
#eval thm' "Independence.indep_events" SessionProbability.Independence.«indep_events»
  "|- forall a p b.        indep_events p a b <=>        a IN prob_events p /\\        b IN prob_events p /\\        prob p (a INTER b) = prob p a * prob p b"
#eval thm' "Independence.COND_PROB_SELF" SessionProbability.Independence.«COND_PROB_SELF»
  "|- forall p a. a IN prob_events p /\\ &0 < prob p a ==> cond_prob p a a = &1"
#eval thm' "Independence.PROB_CONTINUITY_FROM_BELOW'" SessionProbability.Independence.«PROB_CONTINUITY_FROM_BELOW'»
  "|- forall p B.        (forall n. B n IN prob_events p) /\\ (forall n. B n SUBSET B (SUC n))        ==> ((\\n. prob p (B n)) ---> prob p (UNIONS {B n | n IN (:num)}))            sequentially"
#eval thm' "Independence.FIRST_BOREL_CANTELLI" SessionProbability.Independence.«FIRST_BOREL_CANTELLI»
  "|- forall p B.        (forall n. B n IN prob_events p) /\\        real_summable (from 0) (\\i. prob p (B i))        ==> prob p (limsup_events B) = &0"

-- Expectation
#eval thm' "Expectation.OPEN_HALFLINE_AS_UNION_BACKWARD" SessionProbability.Expectation.«OPEN_HALFLINE_AS_UNION_BACKWARD»
  "|- forall X v carrier y.        (exists t.             (exists n. t = {x | x IN carrier /\\ X x <= v - inv (&n + &1)}) /\\             y IN t)        ==> y IN carrier /\\ X y < v"
#eval thm' "Expectation.simple_converges_L2" SessionProbability.Expectation.«simple_converges_L2»
  "|- forall p X L.        simple_converges_L2 p X L <=>        ((\\n. simple_expectation p (\\x. (X n x - L x) pow 2)) ---> &0)        sequentially"
#eval thm' "Expectation.EXPECTATION_SUB" SessionProbability.Expectation.«EXPECTATION_SUB»
  "|- forall p f g.        integrable p f /\\ integrable p g        ==> expectation p (\\x. f x - g x) = expectation p f - expectation p g"
#eval thm' "Expectation.CONVERGES_IN_PROB_NEG" SessionProbability.Expectation.«CONVERGES_IN_PROB_NEG»
  "|- forall p X L.        converges_in_prob p X L        ==> converges_in_prob p (\\n x. --X n x) (\\x. --L x)"

-- Martingales
#eval thm' "Martingales.sub_sigma_algebra" SessionProbability.Martingales.«sub_sigma_algebra»
  "|- forall G p.        sub_sigma_algebra p G <=>        sigma_algebra G /\\ G SUBSET prob_events p /\\ UNIONS G = prob_carrier p"
#eval thm' "Martingales.bounded_stopping_time" SessionProbability.Martingales.«bounded_stopping_time»
  "|- forall FF p tau N.        bounded_stopping_time p FF tau N <=>        stopping_time p FF tau /\\        (forall x. x IN prob_carrier p ==> tau x <= N)"
#eval thm' "Martingales.SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS" SessionProbability.Martingales.«SIMPLE_SUPERMARTINGALE_STOPPED_PROCESS»
  "|- forall p FF X tau N.        simple_supermartingale p FF X /\\ bounded_stopping_time p FF tau N        ==> simple_supermartingale p FF (stopped_process X tau)"
#eval thm' "Martingales.EXPECTATION_CARRIER_INDICATOR" SessionProbability.Martingales.«EXPECTATION_CARRIER_INDICATOR»
  "|- forall p f.        integrable p f        ==> expectation p (\\x. f x * indicator_fn (prob_carrier p) x) =            expectation p f"

-- MartingaleConvergence
#eval thm' "MartingaleConvergence.pos_part" SessionProbability.MartingaleConvergence.«pos_part»
  "|- forall x. pos_part x = max x (&0)"
#eval thm' "MartingaleConvergence.COND_EXP_AGREES_SIMPLE" SessionProbability.MartingaleConvergence.«COND_EXP_AGREES_SIMPLE»
  "|- forall p G X x.        sub_sigma_algebra p G /\\        FINITE G /\\        simple_rv p X /\\        x IN prob_carrier p        ==> cond_exp p G X x = simple_cond_exp p G X x"
#eval thm' "MartingaleConvergence.MEASURABLE_WRT_SUB" SessionProbability.MartingaleConvergence.«MEASURABLE_WRT_SUB»
  "|- forall p G f g.        sub_sigma_algebra p G /\\ measurable_wrt p G f /\\ measurable_wrt p G g        ==> measurable_wrt p G (\\x. f x - g x)"
#eval thm' "MartingaleConvergence.GEN_DOOB_COMPENSATOR_MARTINGALE" SessionProbability.MartingaleConvergence.«GEN_DOOB_COMPENSATOR_MARTINGALE»
  "|- forall p FF X.        submartingale p FF X        ==> martingale p FF (\\n x. X n x - gen_doob_compensator p FF X n x)"

-- CharacteristicFunctions
#eval thm' "CharacteristicFunctions.simple_cdf" SessionProbability.CharacteristicFunctions.«simple_cdf»
  "|- forall p X x.        simple_cdf p X x = prob p {a | a IN prob_carrier p /\\ X a <= x}"
#eval thm' "CharacteristicFunctions.DOOB_COMPENSATOR_SIMPLE_RV" SessionProbability.CharacteristicFunctions.«DOOB_COMPENSATOR_SIMPLE_RV»
  "|- forall p FF X n.        simple_submartingale p FF X /\\ (forall n. FINITE (FF n))        ==> simple_rv p (doob_compensator p FF X n)"
#eval thm' "CharacteristicFunctions.COS_TAYLOR2_BOUND" SessionProbability.CharacteristicFunctions.«COS_TAYLOR2_BOUND»
  "|- forall x h. abs (cos (x + h) - cos x + h * sin x) <= h pow 2"
#eval thm' "CharacteristicFunctions.INDEP_RV_SIGMA_EVENT_CDF" SessionProbability.CharacteristicFunctions.«INDEP_RV_SIGMA_EVENT_CDF»
  "|- forall p X n m j b.        mutually_indep_rv p X n /\\        (forall k. k <= n ==> simple_rv p (X k)) /\\        1 <= m /\\        m <= j /\\        j <= n /\\        A IN rv_sigma p X m        ==> prob p (A INTER {y | y IN prob_carrier p /\\ X j y <= b}) =            prob p A * prob p {y | y IN prob_carrier p /\\ X j y <= b}"

-- Clt
#eval thm' "Clt.IN_PROB_IMP_IN_DIST" SessionProbability.Clt.«IN_PROB_IMP_IN_DIST»
  "|- forall p X L.        (forall n. random_variable p (X n)) /\\        random_variable p L /\\        converges_in_prob p X L        ==> (forall x.                 (\\y. cdf p L y) real_continuous atreal x                 ==> ((\\n. cdf p (X n) x) ---> cdf p L x) sequentially)"
#eval thm' "Clt.CHAR_FN_SUM_IID_IM_SQ_BOUND" SessionProbability.Clt.«CHAR_FN_SUM_IID_IM_SQ_BOUND»
  "|- forall p X n t.        (forall i. random_variable p (X i)) /\\        (forall i t.             char_fn_re p (X i) t = char_fn_re p (X 0) t /\\             char_fn_im p (X i) t = char_fn_im p (X 0) t) /\\        (forall k.             k < n ==> indep_rv p (\\x. sum (0..k) (\\i. X i x)) (X (SUC k)))        ==> char_fn_im p (\\x. sum (0..n) (\\i. X i x)) t pow 2 <=            &3 * &(SUC n) * abs (char_fn_im p (X 0) t)"
#eval thm' "Clt.REALLIM_IMP_BOUNDED_NUM" SessionProbability.Clt.«REALLIM_IMP_BOUNDED_NUM»
  "|- forall f L.        (f ---> L) sequentially ==> (exists K. forall n. abs (f n) <= &K)"
#eval thm' "Clt.RIEMANN_SUM_CONVERGES" SessionProbability.Clt.«RIEMANN_SUM_CONVERGES»
  "|- forall f TT M.        f real_integrable_on real_interval [&0,TT] /\\        &0 < TT /\\        &0 < M /\\        (forall t. t IN real_interval [&0,TT] ==> abs (f t) <= M) /\\        (forall t.             t IN real_interval [&0,TT] /\\ &0 < t             ==> f real_continuous atreal t within real_interval [&0,TT])        ==> ((\\n. sum (0..n) (\\k. TT / &(SUC n) * f (&k * TT / &(SUC n)))) --->             real_integral (real_interval [&0,TT]) f)            sequentially"

-- Ergodic
#eval thm' "Ergodic.ITER_ADD" SessionProbability.Ergodic.«ITER_ADD»
  "|- forall f m n x. ITER (m + n) f x = ITER m f (ITER n f x)"
#eval thm' "Ergodic.ERGODIC_SUM_EXPECTATION" SessionProbability.Ergodic.«ERGODIC_SUM_EXPECTATION»
  "|- forall p tt f n.        measure_preserving p tt /\\ integrable p f        ==> expectation p (\\x. sum (0..n) (\\k. f (ITER k tt x))) =            &(SUC n) * expectation p f"
#eval thm' "Ergodic.ERGODIC_OSCILLATION_MEASURABLE" SessionProbability.Ergodic.«ERGODIC_OSCILLATION_MEASURABLE»
  "|- forall p tt f a b C.        measure_preserving p tt /\\        integrable p f /\\        a < b /\\        (forall x. x IN prob_carrier p ==> abs (f x) <= C)        ==> {x | x IN prob_carrier p /\\                 real_liminf                 (\\n. inv (&(SUC n)) * sum (0..n) (\\k. f (ITER k tt x))) <                 a /\\                 real_limsup                 (\\n. inv (&(SUC n)) * sum (0..n) (\\k. f (ITER k tt x))) >                 b} IN            prob_events p"
#eval thm' "Ergodic.ERGODIC_TRUNCATION_L1" SessionProbability.Ergodic.«ERGODIC_TRUNCATION_L1»
  "|- forall p f.        integrable p f        ==> ((\\M.                  expectation p (\\x. abs (f x - max (-- &M) (min (&M) (f x))))) --->             &0)            sequentially"

-- Distributions
#eval thm' "Distributions.bernoulli_rv" SessionProbability.Distributions.«bernoulli_rv»
  "|- forall p X q.        bernoulli_rv p X q <=>        simple_rv p X /\\        &0 <= q /\\        q <= &1 /\\        (forall x. x IN prob_carrier p ==> X x = &0 \\/ X x = &1) /\\        prob p {x | x IN prob_carrier p /\\ X x = &1} = q"
#eval thm' "Distributions.BINOM_KBINOM_IDENTITY" SessionProbability.Distributions.«BINOM_KBINOM_IDENTITY»
  "|- forall k r.        1 <= k /\\ 1 <= r        ==> k * binom (k + r - 1,k) = r * binom (k + r - 1,k - 1)"
#eval thm' "Distributions.EXPONENTIAL_MEAN_ANTIDERIV" SessionProbability.Distributions.«EXPONENTIAL_MEAN_ANTIDERIV»
  "|- forall l x.        ~(l = &0)        ==> ((\\x. --(x + inv l) * exp (--l * x)) has_real_derivative             l * x * exp (--l * x))            (atreal x)"
#eval thm' "Distributions.GEOMETRIC_CHAR_FN_RE" SessionProbability.Distributions.«GEOMETRIC_CHAR_FN_RE»
  "|- forall p t.        &0 < p /\\ p <= &1        ==> ((\\k. cos (t * &k) * geometric_pmf p k) real_sums             p *             (&1 - (&1 - p) * cos t) /             (&1 - &2 * (&1 - p) * cos t + (&1 - p) pow 2))            (from 0)"

end T

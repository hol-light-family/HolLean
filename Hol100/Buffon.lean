/- File: Hol100/Buffon.lean
Translation of HOL Light's 100/buffon.ml, phrase by phrase.
Part of the Lean4 translation of HOL Light by Chris Walton 2026.
-/
import Hol100.Common
import SessionProbability.Measure
import SessionProbability.RandomVariables
import SessionProbability.Independence
import SessionProbability.Expectation
open HolCore.Kernel Session HolLight.Syntax HolExamples Hol100
open SessionLibrary.InclusionExclusion SessionLibrary.Wo SessionLibrary.Binomial SessionLibrary.Frag SessionLibrary.Prime SessionLibrary.Products SessionLibrary.Floor SessionLibrary.Iter SessionLibrary.Permutations SessionLibrary.Card SessionLibrary.Matroids SessionMultiLib.Misc SessionLibrary.GroupTheory SessionMultiLib.Vectors SessionMultiLib.Metric SessionMultiLib.Determinants SessionMultiLib.Homology SessionMultiLib.Topology SessionMultiLib.Convex SessionMultiLib.ComplexAlgebra SessionMultiLib.Complexes SessionMultiLib.Paths SessionMultiLib.Polytope SessionMultiLib.Degree SessionMultiLib.Derivatives SessionMultiLib.Integration SessionMultiLib.Measure SessionMultiLib.Canal SessionMultiLib.Transcendentals SessionMultiLib.RealAnalysis SessionProbability.Measure SessionProbability.RandomVariables SessionProbability.Independence SessionProbability.Expectation
namespace Hol100.Buffon

/- The session's `prove` lifted into `ExceptT String IO`, so tactic scripts
   read as the OCaml does. -/
private def prove (g : term) (tac : HolCore.Tactics.tactic) : ExceptT String IO thm :=
  ExceptT.mk (Session.prove g tac)
private def ar (tm : term) : ExceptT String IO thm := ExceptT.mk (ARITH_RULE tm)
private def rf (tm : term) : ExceptT String IO thm := ExceptT.mk (REAL_FIELD tm)
private def rr (tm : term) : ExceptT String IO thm := ExceptT.mk (Session.REAL_ARITH3 tm)
private def tt (tm : term) : ExceptT String IO thm := ExceptT.mk (TAUT tm)

/- ========================================================================= -/
/- Buffon's needle problem -- short and long needle cases.                   -/
/-                                                                           -/
/- A needle of length l is dropped uniformly at random on a floor ruled      -/
/- with parallel lines at distance d apart. The needle's position is         -/
/- described by two independent uniform random variables:                    -/
/-   X ~ Uniform(0, d/2)   (distance from center to nearest line)            -/
/-   Theta ~ Uniform(0, pi) (angle of the needle)                            -/
/- The needle crosses a line iff X <= (l/2) * sin(Theta).                    -/
/-                                                                           -/
/- We first prove a unified general theorem for any l, d > 0, expressing     -/
/- the crossing probability as an integral involving min(d/2, (l/2)*sin).    -/
/- The short and long needle formulas are then derived as special cases:     -/
/-                                                                           -/
/-   Short needle (l <= d):                                                  -/
/-     P(crossing) = 2l / (pi * d)                                           -/
/-                                                                           -/
/-   Long needle (d <= l):                                                   -/
/-     P(crossing) = (2 / (pi * d)) * (l - sqrt(l^2 - d^2) + d * acs(d/l))   -/
/-                                                                           -/
/- Main results:                                                             -/
/-   BUFFON_GENERAL     -- unified integral form for any l, d > 0            -/
/-   BUFFON_SHORT       -- P = 2l/(pi*d) when l <= d                         -/
/-   BUFFON_LONG        -- long needle formula when d <= l                   -/
/- ========================================================================= -/

/- The `check (fun th -> ...)` predicates of BUFFON_GENERAL_CORE_BOUND
   (named by patches/Buffon.pre.py).  Each quotation they test with
   `free_in` is a variable or a monomorphic constant, so its parsed term is
   written directly. -/
private def numTy : hol_type := .Tyapp "num" []
private def realTy : hol_type := .Tyapp "real" []
private def funTy (a b : hol_type) : hol_type := .Tyapp "fun" [a, b]
/-- `(m:num->real)`, `(M:num->real)`, `SUC`, `real_integral`. -/
private def tm_m : term := .Var "m" (funTy numTy realTy)
private def tm_M : term := .Var "M" (funTy numTy realTy)
private def tm_SUC : term := .Const "SUC" (funTy numTy numTy)
private def tm_real_integral : term :=
  .Const "real_integral" (funTy (funTy realTy (.Tyapp "bool" [])) (funTy (funTy realTy realTy) realTy))
private def fi (t : term) (th : thm) : Bool := HolCore.Basics.free_in t (concl th)
/-- `fun th -> free_in `(m:num->real)` (concl th) && free_in `(M:num->real)` (concl th)` -/
private def bp_mM (th : thm) : Bool := fi tm_m th && fi tm_M th
/-- the same `&& is_forall (concl th)` -/
private def bp_mM_forall (th : thm) : Bool :=
  fi tm_m th && fi tm_M th && HolCore.Basics.is_forall (concl th)
/-- `free_in `real_integral` .. && free_in `(m:num->real)` .. && not (free_in `(M:num->real)` ..)` -/
private def bp_ri_m_notM (th : thm) : Bool := fi tm_real_integral th && fi tm_m th && !(fi tm_M th)
/-- `free_in `real_integral` .. && free_in `(M:num->real)` ..` -/
private def bp_ri_M (th : thm) : Bool := fi tm_real_integral th && fi tm_M th
/-- `fun th -> free_in `SUC` (concl th)` -/
private def bp_SUC (th : thm) : Bool := fi tm_SUC th
/-- `fun th -> can (find_term (fun t -> is_const t && fst(dest_const t) = "prob_events")) (concl th)` -/
private def bp_prob_events (th : thm) : Bool :=
  match HolCore.Basics.find_term (fun t => HolCore.Kernel.is_const t &&
      (match HolCore.Kernel.dest_const t with | .ok (n, _) => n == "prob_events" | .error _ => false))
      (concl th) with
  | .ok _ => true
  | .error _ => false

#eval phrase 1
-- needs "Probability/measure.ml";;
#eval SessionProbability.Measure.ensureMeasure

#eval phrase 2
-- needs "Probability/random_variables.ml";;
#eval SessionProbability.RandomVariables.ensureRandomVariables

#eval phrase 3
-- needs "Probability/independence.ml";;
#eval SessionProbability.Independence.ensureIndependence

#eval phrase 4
-- needs "Probability/expectation.ml";;
#eval SessionProbability.Expectation.ensureExpectation

#eval phrase 5
#eval Session.prioritize_real

/- ===================================================================== -/
/- Uniform distribution on an interval                                   -/
/- ===================================================================== -/

#eval phrase 6
def uniform_rv : thm := keep "uniform_rv" fun _ => new_definition
 [[uniform_rv (p:A prob_space) (X:A->real) (a:real) (b:real) <=>
   random_variable p X /\
   a < b /\
   !t. distribution_fn p X t =
     if t < a then &0
     else if b <= t then &1
     else (t - a) / (b - a)]]
#eval uniform_rv

/- ===================================================================== -/
/- Basic properties of uniform distributions                             -/
/- ===================================================================== -/

#eval phrase 7
def UNIFORM_RV_IMP_RV : thm := keep "UNIFORM_RV_IMP_RV" fun _ => (do
  prove ([[!p:A prob_space X a b. uniform_rv p X a b ==> random_variable p X]])
   (REWRITE_TAC [uniform_rv] THEN MESON_TAC [])
  : ExceptT String IO thm).run
#eval UNIFORM_RV_IMP_RV

#eval phrase 8
def UNIFORM_RV_BOUNDS : thm := keep "UNIFORM_RV_BOUNDS" fun _ => (do
  prove ([[!p:A prob_space X a b. uniform_rv p X a b ==> a < b]])
   (REWRITE_TAC [uniform_rv] THEN MESON_TAC [])
  : ExceptT String IO thm).run
#eval UNIFORM_RV_BOUNDS

/- CDF value in the middle range -/

#eval phrase 9
def UNIFORM_RV_CDF_MID : thm := keep "UNIFORM_RV_CDF_MID" fun _ => (do
  prove ([[!p:A prob_space X a b t.
      uniform_rv p X a b /\ a <= t /\ t < b
      ==> distribution_fn p X t = (t - a) / (b - a)]])
   (REWRITE_TAC [uniform_rv] THEN REPEAT STRIP_TAC THEN
     ASM_REWRITE_TAC [] THEN
     COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     COND_CASES_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     REFL_TAC)
  : ExceptT String IO thm).run
#eval UNIFORM_RV_CDF_MID

/- CDF value at or above b -/

#eval phrase 10
def UNIFORM_RV_CDF_HIGH : thm := keep "UNIFORM_RV_CDF_HIGH" fun _ => (do
  prove ([[!p:A prob_space X a b t.
      uniform_rv p X a b /\ b <= t
      ==> distribution_fn p X t = &1]])
   (REWRITE_TAC [uniform_rv] THEN REPEAT STRIP_TAC THEN
     ASM_REWRITE_TAC [] THEN
     COND_CASES_TAC THEN ASM_REAL_ARITH_TAC)
  : ExceptT String IO thm).run
#eval UNIFORM_RV_CDF_HIGH

/- CDF value below a -/

#eval phrase 11
def UNIFORM_RV_CDF_LOW : thm := keep "UNIFORM_RV_CDF_LOW" fun _ => (do
  prove ([[!p:A prob_space X a b t.
      uniform_rv p X a b /\ t < a
      ==> distribution_fn p X t = &0]])
   (REWRITE_TAC [uniform_rv] THEN REPEAT STRIP_TAC THEN
     ASM_REWRITE_TAC [] THEN
     COND_CASES_TAC THEN ASM_REAL_ARITH_TAC)
  : ExceptT String IO thm).run
#eval UNIFORM_RV_CDF_LOW

/- CDF at zero for Uniform(0, b) -/

#eval phrase 12
def UNIFORM_RV_CDF_ZERO : thm := keep "UNIFORM_RV_CDF_ZERO" fun _ => (do
  prove ([[!p:A prob_space X b t.
      uniform_rv p X (&0) b /\ &0 <= t /\ t < b
      ==> distribution_fn p X t = t / b]])
   (REPEAT STRIP_TAC THEN
     MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[X:A->real]]), ([[&0]]), ([[b:real]]), ([[t:real]])] UNIFORM_RV_CDF_MID) THEN
     ASM_REWRITE_TAC [] THEN
     SUBGOAL_THEN ([[&0 < b]]) ASSUME_TAC THENL
     [ASM_MESON_TAC [UNIFORM_RV_BOUNDS], ALL_TAC] THEN
     SIMP_TAC [REAL_SUB_RZERO])
  : ExceptT String IO thm).run
#eval UNIFORM_RV_CDF_ZERO

/- CDF for Uniform(0, b) at any c in [0, b], including the right endpoint -/

#eval phrase 13
def UNIFORM_ZERO_CDF_RANGE : thm := keep "UNIFORM_ZERO_CDF_RANGE" fun _ => (do
  let h1 ← rr (← ExceptT.mk [[&0 < b ==> ~(b = &0)]])
  prove ([[!p:A prob_space X b c. uniform_rv p X (&0) b /\ &0 <= c /\ c <= b
   ==> distribution_fn p X c = c / b]])
   (REPEAT STRIP_TAC THEN
     ASM_CASES_TAC ([[c < b:real]]) THENL
     [ASM_MESON_TAC [UNIFORM_RV_CDF_ZERO], ALL_TAC] THEN
     SUBGOAL_THEN ([[c = b:real]]) SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     SUBGOAL_THEN ([[&0 < b]]) ASSUME_TAC THENL
     [ASM_MESON_TAC [UNIFORM_RV_BOUNDS], ALL_TAC] THEN
     SUBGOAL_THEN ([[b / b = &1]]) (fun th => REWRITE_TAC [th]) THENL
     [ASM_SIMP_TAC [REAL_DIV_REFL, h1],
      ALL_TAC] THEN
     MATCH_MP_TAC UNIFORM_RV_CDF_HIGH THEN
     EXISTS_TAC ([[&0:real]]) THEN EXISTS_TAC ([[b:real]]) THEN
     ASM_REWRITE_TAC [REAL_LE_REFL])
  : ExceptT String IO thm).run
#eval UNIFORM_ZERO_CDF_RANGE

/- ===================================================================== -/
/- The integral of sin from 0 to pi                                      -/
/- ===================================================================== -/
/- The key integral: integral of sin from 0 to pi equals 2 -/

#eval phrase 14
def HAS_REAL_INTEGRAL_SIN_0_PI : thm := keep "HAS_REAL_INTEGRAL_SIN_0_PI" fun _ => (do
  prove ([[(sin has_real_integral (&2)) (real_interval [&0, pi])]])
   (SUBGOAL_THEN ([[&2 = --(cos pi) - (--(cos(&0)))]]) SUBST1_TAC THENL
     [REWRITE_TAC [COS_0, COS_PI] THEN REAL_ARITH_TAC2, ALL_TAC] THEN
     MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
     CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC2, ALL_TAC] THEN
     REPEAT STRIP_TAC THEN
     MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
     MP_TAC (← HolLight.SPEC ([[x:real]]) HAS_REAL_DERIVATIVE_COS) THEN
     DISCH_THEN (MP_TAC o HolLight.MATCH_MP HAS_REAL_DERIVATIVE_NEG) THEN
     REWRITE_TAC [REAL_NEG_NEG])
  : ExceptT String IO thm).run
#eval HAS_REAL_INTEGRAL_SIN_0_PI

/- Scaled version: integral of c * sin from 0 to pi equals 2 * c -/

#eval phrase 15
def HAS_REAL_INTEGRAL_CMUL_SIN_0_PI : thm := keep "HAS_REAL_INTEGRAL_CMUL_SIN_0_PI" fun _ => (do
  prove ([[!c. ((\t. c * sin t) has_real_integral (&2 * c))
        (real_interval [&0, pi])]])
   (GEN_TAC THEN
     MP_TAC HAS_REAL_INTEGRAL_SIN_0_PI THEN
     DISCH_THEN (MP_TAC o HolLight.SPEC ([[c:real]]) o HolLight.MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
     REWRITE_TAC [REAL_MUL_SYM])
  : ExceptT String IO thm).run
#eval HAS_REAL_INTEGRAL_CMUL_SIN_0_PI

/- ===================================================================== -/
/- Helper lemmas for the bridge proof                                    -/
/- ===================================================================== -/
/- Lipschitz bound for sin: |sin(b) - sin(a)| <= |b - a| -/

#eval phrase 16
def SIN_LIPSCHITZ : thm := keep "SIN_LIPSCHITZ" fun _ => (do
  let h1 ← rr (← ExceptT.mk [[abs(x - y) = abs(y - x)]])
  prove ([[!a b. abs(sin b - sin a) <= abs(b - a)]])
   (REPEAT GEN_TAC THEN ASM_CASES_TAC ([[a:real = b]]) THENL
     [ASM_REWRITE_TAC [REAL_SUB_REFL, REAL_ABS_0, REAL_LE_REFL], ALL_TAC] THEN
     ASM_CASES_TAC ([[a:real < b]]) THENL
     [MP_TAC (← HolLight.ISPECL [([[sin]]), ([[cos]]), ([[a:real]]), ([[b:real]])] REAL_MVT_VERY_SIMPLE) THEN
      ANTS_TAC THENL
      [CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
       REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
       REWRITE_TAC [HAS_REAL_DERIVATIVE_SIN], ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN ([[x:real]]) STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC [REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC HolLight.RAND_CONV [(← HolLight.GSYM REAL_MUL_LID)] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
      [MP_TAC (← HolLight.SPEC ([[x:real]]) COS_BOUND) THEN REAL_ARITH_TAC2,
       REAL_ARITH_TAC2],
      ONCE_REWRITE_TAC [h1] THEN
      MP_TAC (← HolLight.ISPECL [([[sin]]), ([[cos]]), ([[b:real]]), ([[a:real]])] REAL_MVT_VERY_SIMPLE) THEN
      ANTS_TAC THENL
      [CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
       REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
       REWRITE_TAC [HAS_REAL_DERIVATIVE_SIN], ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN ([[x:real]]) STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC [REAL_ABS_MUL] THEN
      GEN_REWRITE_TAC HolLight.RAND_CONV [(← HolLight.GSYM REAL_MUL_LID)] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
      [MP_TAC (← HolLight.SPEC ([[x:real]]) COS_BOUND) THEN REAL_ARITH_TAC2,
       REAL_ARITH_TAC2]])
  : ExceptT String IO thm).run
#eval SIN_LIPSCHITZ

/- Epsilon-to-equality -/

#eval phrase 17
def REAL_EQ_EPSILON : thm := keep "REAL_EQ_EPSILON" fun _ => (do
  let h1 ← rr (← ExceptT.mk [[~(&0 < abs(x - y)) ==> x = y]])
  prove ([[!x y:real. (!e. &0 < e ==> abs(x - y) < e) ==> x = y]])
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC h1 THEN
     DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[abs(x - y:real)]])) THEN
     ASM_REWRITE_TAC [REAL_LT_REFL])
  : ExceptT String IO thm).run
#eval REAL_EQ_EPSILON

/- Sandwich bound: both in [L,U] implies |a-b| <= U-L -/

#eval phrase 18
def SANDWICH_ABS_BOUND : thm := keep "SANDWICH_ABS_BOUND" fun _ => (do
  prove ([[!a b l r. l <= a /\ a <= r /\ l <= b /\ b <= r
              ==> abs(a - b) <= r - l]])
   (REAL_ARITH_TAC2)
  : ExceptT String IO thm).run
#eval SANDWICH_ABS_BOUND

/- ===================================================================== -/
/- Independence and probability machinery                                -/
/- ===================================================================== -/
/- The joint CDF formula for independent RVs (from indep_rv definition) -/

#eval phrase 19
def INDEP_JOINT_CDF : thm := keep "INDEP_JOINT_CDF" fun _ => (do
  prove ([[!p:A prob_space X Y a b.
      indep_rv p X Y
      ==> prob p {x | x IN prob_carrier p /\ X x <= a /\ Y x <= b} =
          distribution_fn p X a * distribution_fn p Y b]])
   (REWRITE_TAC [indep_rv, distribution_fn] THEN MESON_TAC [])
  : ExceptT String IO thm).run
#eval INDEP_JOINT_CDF

/- Probability of a set difference when one is a subset -/

#eval phrase 20
def PROB_SUBSET_DIFF : thm := keep "PROB_SUBSET_DIFF" fun _ => (do
  prove ([[!p:A prob_space a b.
      a IN prob_events p /\ b IN prob_events p /\ b SUBSET a
      ==> prob p (a DIFF b) = prob p a - prob p b]])
   (REPEAT STRIP_TAC THEN
     MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[a:A->bool]]), ([[b:A->bool]])] PROB_DIFF) THEN
     ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
     AP_TERM_TAC THEN AP_TERM_TAC THEN HolLight.ASM SET_TAC [])
  : ExceptT String IO thm).run
#eval PROB_SUBSET_DIFF

/- Rectangle probability for independent RVs -/

#eval phrase 21
def INDEP_RECT_PROB : thm := keep "INDEP_RECT_PROB" fun _ => (do
  prove ([[!p:A prob_space X Theta c a' b'.
      indep_rv p X Theta /\ a' <= b'
      ==> prob p {x | x IN prob_carrier p /\ X x <= c /\
                      a' < Theta x /\ Theta x <= b'} =
          distribution_fn p X c *
          (distribution_fn p Theta b' - distribution_fn p Theta a')]])
   (REPEAT STRIP_TAC THEN
     SUBGOAL_THEN ([[random_variable p (X:A->real) /\ random_variable p (Theta:A->real)]]) STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC [indep_rv], ALL_TAC] THEN
     SUBGOAL_THEN ([[{x:A | x IN prob_carrier p /\ X x <= c /\ a' < Theta x /\ Theta x <= b'} =
      {x | x IN prob_carrier p /\ X x <= c /\ Theta x <= b'} DIFF
      {x | x IN prob_carrier p /\ X x <= c /\ Theta x <= a'}]]) SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM, (← HolLight.GSYM REAL_NOT_LE),
                  DE_MORGAN_THM] THEN
      GEN_TAC THEN ASM_CASES_TAC ([[(x:A) IN prob_carrier p]]) THEN
      ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC2,
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!t. {x:A | x IN prob_carrier p /\ X x <= c /\ Theta x <= t} =
          {x | x IN prob_carrier p /\ X x <= c} INTER
          {x | x IN prob_carrier p /\ Theta x <= t}]]) ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN
      MESON_TAC [],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[{x:A | x IN prob_carrier p /\ X x <= c /\ Theta x <= b'} IN prob_events p /\
      {x | x IN prob_carrier p /\ X x <= c /\ Theta x <= a'} IN prob_events p]]) STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC [] THEN CONJ_TAC THEN MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN
      ASM_SIMP_TAC [DIST_FN_IN_EVENTS],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[{x:A | x IN prob_carrier p /\ X x <= c /\ Theta x <= a'} SUBSET
      {x | x IN prob_carrier p /\ X x <= c /\ Theta x <= b'}]]) ASSUME_TAC THENL
     [REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!t. prob p ({x:A | x IN prob_carrier p /\ X x <= c} INTER
                  {x | x IN prob_carrier p /\ Theta x <= t}) =
          distribution_fn p X c * distribution_fn p Theta t]]) ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN ([[{x:A | x IN prob_carrier p /\ X x <= c} INTER
       {x | x IN prob_carrier p /\ Theta x <= t} =
       {x | x IN prob_carrier p /\ X x <= c /\ Theta x <= t}]]) SUBST1_TAC THENL
      [REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [],
       ASM_SIMP_TAC [INDEP_JOINT_CDF]],
      ALL_TAC] THEN
     ASM_SIMP_TAC [PROB_SUBSET_DIFF] THEN
     ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC2)
  : ExceptT String IO thm).run
#eval INDEP_RECT_PROB

/- Rectangle probability for specific uniform distributions -/

#eval phrase 22
def UNIFORM_RECT_PROB : thm := keep "UNIFORM_RECT_PROB" fun _ => (do
  let h1 ← rf (← ExceptT.mk [[~(p = &0) ==> b / p - a / p = (b - a) / p]])
  prove ([[!p:A prob_space X Theta d c a' b'.
       uniform_rv p X (&0) (d / &2) /\
       uniform_rv p Theta (&0) pi /\
       indep_rv p X Theta /\
       &0 <= c /\ c <= d / &2 /\
       &0 <= a' /\ a' <= b' /\ b' <= pi
       ==> prob p {x | x IN prob_carrier p /\ X x <= c /\
                       a' < Theta x /\ Theta x <= b'} =
           c / (d / &2) * ((b' - a') / pi)]])
   (REPEAT STRIP_TAC THEN
     MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[X:A->real]]), ([[Theta:A->real]]),
                     ([[c:real]]), ([[a':real]]), ([[b':real]])] INDEP_RECT_PROB) THEN
     ASM_SIMP_TAC [REAL_LE_TRANS] THEN DISCH_THEN SUBST1_TAC THEN
     SUBGOAL_THEN ([[distribution_fn p (X:A->real) c = c / (d / &2)]]) SUBST1_TAC THENL
     [MATCH_MP_TAC UNIFORM_ZERO_CDF_RANGE THEN ASM_REWRITE_TAC [], ALL_TAC] THEN
     SUBGOAL_THEN ([[distribution_fn p (Theta:A->real) b' = b' / pi]]) SUBST1_TAC THENL
     [MATCH_MP_TAC UNIFORM_ZERO_CDF_RANGE THEN ASM_REWRITE_TAC [] THEN
      ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     SUBGOAL_THEN ([[distribution_fn p (Theta:A->real) a' = a' / pi]]) SUBST1_TAC THENL
     [MATCH_MP_TAC UNIFORM_ZERO_CDF_RANGE THEN ASM_REWRITE_TAC [] THEN
      ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     SUBGOAL_THEN ([[~(pi = &0)]]) ASSUME_TAC THENL
     [MP_TAC PI_POS THEN REAL_ARITH_TAC2, ALL_TAC] THEN
     ASM_SIMP_TAC [h1])
  : ExceptT String IO thm).run
#eval UNIFORM_RECT_PROB

/- Finite additivity for pairwise disjoint indexed events -/

#eval phrase 23
def PROB_FINITE_ADDITIVE : thm := keep "PROB_FINITE_ADDITIVE" fun _ => (do
  let h1 ← tt (← ExceptT.mk [[~(a /\ b) <=> a ==> ~b]])
  prove ([[!p:A prob_space A.
      !n. (!k. k <= n ==> A k IN prob_events p) /\
          (!i j. i <= n /\ j <= n /\ ~(i = j) ==> DISJOINT (A i) (A j))
          ==> prob p (UNIONS (IMAGE A (0..n))) =
              sum (0..n) (\k. prob p (A k))]])
   (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
     [STRIP_TAC THEN
      REWRITE_TAC [NUMSEG_SING, IMAGE_CLAUSES, UNIONS_1, SUM_SING_NUMSEG],
      ALL_TAC] THEN
     STRIP_TAC THEN
     SUBGOAL_THEN ([[0..SUC n = (0..n) UNION {SUC n}]]) SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_UNION, IN_NUMSEG, IN_SING] THEN ARITH_TAC,
      ALL_TAC] THEN
     REWRITE_TAC [IMAGE_UNION, IMAGE_CLAUSES, UNIONS_UNION, UNIONS_1] THEN
     SUBGOAL_THEN ([[DISJOINT (UNIONS (IMAGE (A:num->A->bool) (0..n))) (A (SUC n))]]) ASSUME_TAC THENL
     [REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY,
                  IN_UNIONS, EXISTS_IN_IMAGE, IN_NUMSEG] THEN
      X_GEN_TAC ([[w:A]]) THEN
      REWRITE_TAC [h1] THEN
      DISCH_THEN (X_CHOOSE_THEN ([[j:num]]) STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM (MP_TAC o HolLight.SPECL [([[j:num]]), ([[SUC n]])]) THEN
      ASM_REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN (MP_TAC o HolLight.SPEC ([[w:A]])) THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[UNIONS (IMAGE (A:num->A->bool) (0..n)) IN prob_events p]]) ASSUME_TAC THENL
     [MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN
      SIMP_TAC [FINITE_IMAGE, FINITE_NUMSEG] THEN
      REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_NUMSEG] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC,
      ALL_TAC] THEN
     SUBGOAL_THEN ([[(A:num->A->bool) (SUC n) IN prob_events p]]) ASSUME_TAC THENL
     [FIRST_X_ASSUM (MATCH_MP_TAC o check (HolCore.Basics.is_forall o concl)) THEN ARITH_TAC,
      ALL_TAC] THEN
     MP_TAC (← HolLight.ISPECL [([[\k. prob p ((A:num->A->bool) k)]]), ([[0..n]]), ([[{SUC n}]])] SUM_UNION) THEN
     SIMP_TAC [FINITE_NUMSEG, FINITE_SING, SUM_SING] THEN
     ANTS_TAC THENL
     [REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, IN_NUMSEG, IN_SING,
                  NOT_IN_EMPTY] THEN ARITH_TAC,
      ALL_TAC] THEN
     DISCH_THEN SUBST1_TAC THEN
     MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]),
                     ([[UNIONS (IMAGE (A:num->A->bool) (0..n))]]),
                     ([[(A:num->A->bool) (SUC n)]])] PROB_ADDITIVE) THEN
     ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
     AP_THM_TAC THEN AP_TERM_TAC THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN
     CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC,
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC])
  : ExceptT String IO thm).run
#eval PROB_FINITE_ADDITIVE

/- Paired Skolemization -/

#eval phrase 24
def SKOLEM_PAIR : thm := keep "SKOLEM_PAIR" fun _ => (do
  prove ([[(!x:A. ?a:B b:C. P x a b) <=> (?f g. !x. P x (f x) (g x))]])
   (EQ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN ([[!x:A. ?(p:B#C). P x (FST p) (SND p)]]) MP_TAC THENL
      [GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[x:A]])) THEN
       STRIP_TAC THEN EXISTS_TAC ([[(a:B),(b:C)]]) THEN
       ASM_REWRITE_TAC [FST, SND], ALL_TAC] THEN
      REWRITE_TAC [SKOLEM_THM] THEN
      DISCH_THEN (X_CHOOSE_TAC ([[h:A->B#C]])) THEN
      EXISTS_TAC ([[(\x. FST((h:A->B#C) x))]]) THEN
      EXISTS_TAC ([[(\x. SND((h:A->B#C) x))]]) THEN
      GEN_TAC THEN FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[x:A]])) THEN
      SIMP_TAC [],
      STRIP_TAC THEN GEN_TAC THEN
      EXISTS_TAC ([[(f:A->B) x]]) THEN EXISTS_TAC ([[(g:A->C) x]]) THEN
      ASM_REWRITE_TAC []])
  : ExceptT String IO thm).run
#eval SKOLEM_PAIR

/- ===================================================================== -/
/- Generalized Buffon's needle (short and long needle cases)             -/
/-                                                                       -/
/- For arbitrary l, d > 0, the crossing probability equals               -/
/-   (2 / (pi * d)) * integral_0^pi min(d/2, l/2 * sin(t)) dt            -/
/-                                                                       -/
/- When l <= d this gives 2l/(pi*d) (short needle).                      -/
/- When d <= l this gives (2/(pi*d))*(l - sqrt(l^2-d^2) + d*acs(d/l))    -/
/- (long needle, Laplace 1812).                                          -/
/- ===================================================================== -/
/- ----- Helper lemmas for min-clipped sin function ----- -/
/- Lipschitz property of min with a constant: min is a contraction -/

#eval phrase 25
def MIN_CONTRACTION : thm := keep "MIN_CONTRACTION" fun _ => (do
  prove ([[!c x y. x <= y ==> min c y - min c x <= y - x]])
   (REPEAT STRIP_TAC THEN
     REWRITE_TAC [real_min] THEN
     REPEAT COND_CASES_TAC THEN
     ASM_REAL_ARITH_TAC)
  : ExceptT String IO thm).run
#eval MIN_CONTRACTION

/- Absolute Lipschitz form -/

#eval phrase 26
def MIN_ABS_LIPSCHITZ : thm := keep "MIN_ABS_LIPSCHITZ" fun _ => (do
  let h1 ← rr (← ExceptT.mk [[x <= y \/ y <= x]])
  prove ([[!c x y. abs(min c x - min c y) <= abs(x - y)]])
   (REPEAT GEN_TAC THEN
     DISJ_CASES_TAC h1 THENL
     [MP_TAC (← HolLight.SPECL [([[c:real]]), ([[x:real]]), ([[y:real]])] MIN_CONTRACTION) THEN
      ASM_REWRITE_TAC [] THEN
      MP_TAC (← HolLight.SPECL [([[c:real]]), ([[x:real]])] REAL_MIN_MIN) THEN
      REAL_ARITH_TAC2,
      MP_TAC (← HolLight.SPECL [([[c:real]]), ([[y:real]]), ([[x:real]])] MIN_CONTRACTION) THEN
      ASM_REWRITE_TAC [] THEN
      MP_TAC (← HolLight.SPECL [([[c:real]]), ([[y:real]])] REAL_MIN_MIN) THEN
      REAL_ARITH_TAC2])
  : ExceptT String IO thm).run
#eval MIN_ABS_LIPSCHITZ

/- Oscillation bound for min(d/2, l/2 * sin) on [a,b] within [0,pi] -/

#eval phrase 27
def MIN_SIN_OSCILLATION : thm := keep "MIN_SIN_OSCILLATION" fun _ => (do
  let h1 ← rr (← ExceptT.mk [[&0 < x ==> abs x = x]])
  prove ([[!l d a b. &0 < l /\ &0 < d /\ a <= b /\ &0 <= a /\ b <= pi
    ==> ?m M. (!t. t IN real_interval[a,b]
                 ==> m <= min (d / &2) (l / &2 * sin t) /\
                     min (d / &2) (l / &2 * sin t) <= M) /\
              M - m <= l / &2 * (b - a) /\
              &0 <= m /\ m <= d / &2 /\ M <= d / &2]])
   (REPEAT STRIP_TAC THEN
     MP_TAC (← HolLight.ISPECL [([[\t. min (d / &2) (l / &2 * sin t)]]),
                     ([[real_interval[a:real,b] ]])] REAL_CONTINUOUS_ATTAINS_SUP) THEN
     REWRITE_TAC [real_compact, IMAGE_LIFT_REAL_INTERVAL, COMPACT_INTERVAL] THEN
     ASM_REWRITE_TAC [REAL_INTERVAL_NE_EMPTY] THEN
     ANTS_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
      REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      REWRITE_TAC [REAL_CONTINUOUS_ON_SIN],
      ALL_TAC] THEN
     DISCH_THEN (X_CHOOSE_THEN ([[t_max:real]]) STRIP_ASSUME_TAC) THEN
     MP_TAC (← HolLight.ISPECL [([[\t. min (d / &2) (l / &2 * sin t)]]),
                     ([[real_interval[a:real,b] ]])] REAL_CONTINUOUS_ATTAINS_INF) THEN
     REWRITE_TAC [real_compact, IMAGE_LIFT_REAL_INTERVAL, COMPACT_INTERVAL] THEN
     ASM_REWRITE_TAC [REAL_INTERVAL_NE_EMPTY] THEN
     ANTS_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
      REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      REWRITE_TAC [REAL_CONTINUOUS_ON_SIN],
      ALL_TAC] THEN
     DISCH_THEN (X_CHOOSE_THEN ([[t_min:real]]) STRIP_ASSUME_TAC) THEN
     EXISTS_TAC ([[min (d / &2) (l / &2 * sin t_min)]]) THEN
     EXISTS_TAC ([[min (d / &2) (l / &2 * sin t_max)]]) THEN
     REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC [],
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC ([[abs(min (d / &2) (l / &2 * sin t_max) -
                    min (d / &2) (l / &2 * sin t_min))]]) THEN
      CONJ_TAC THENL [REAL_ARITH_TAC2, ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC ([[abs(l / &2 * sin t_max - l / &2 * sin t_min)]]) THEN
      CONJ_TAC THENL
      [REWRITE_TAC [MIN_ABS_LIPSCHITZ], ALL_TAC] THEN
      REWRITE_TAC [(← HolLight.GSYM REAL_SUB_LDISTRIB), REAL_ABS_MUL] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC ([[abs(l / &2) * abs(t_max - t_min)]]) THEN
      CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS, SIN_LIPSCHITZ],
       ALL_TAC] THEN
      SUBGOAL_THEN ([[abs(l / &2) = l / &2]]) SUBST1_TAC THENL
      [MATCH_MP_TAC h1 THEN ASM_REAL_ARITH_TAC,
       ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
      [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      UNDISCH_TAC ([[t_min IN real_interval[a,b] ]]) THEN
      UNDISCH_TAC ([[t_max IN real_interval[a,b] ]]) THEN
      REWRITE_TAC [IN_REAL_INTERVAL] THEN REAL_ARITH_TAC2,
      REWRITE_TAC [REAL_LE_MIN] THEN CONJ_TAC THENL
      [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
      [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      MATCH_MP_TAC SIN_POS_PI_LE THEN
      UNDISCH_TAC ([[t_min IN real_interval[a,b] ]]) THEN
      REWRITE_TAC [IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC,
      REWRITE_TAC [REAL_MIN_LE] THEN DISJ1_TAC THEN REAL_ARITH_TAC2,
      REWRITE_TAC [REAL_MIN_LE] THEN DISJ1_TAC THEN REAL_ARITH_TAC2])
  : ExceptT String IO thm).run
#eval MIN_SIN_OSCILLATION

/- Custom tactic for PROB_SUBADDITIVE that handles alpha-equivalence.
   MATCH_MP_TAC fails when the LHS and RHS sets come from different term
   parsings (same set expressions but different bound variable names).
   This tactic extracts the union from the goal's LHS, instantiates
   PROB_SUBADDITIVE with those exact terms, and uses AP_TERM/ALPHA to
   bridge any alpha-equivalence gap on the RHS. -/

#eval phrase 28
-- let SUBADDITIVE_TAC : tactic = ...;;
def SUBADDITIVE_TAC : HolCore.Tactics.tactic := fun (asl, w) => ExceptT.run do
  let lhs ← ec (HolCore.Equal.lhand w)
  let prob_p ← ec (HolCore.Kernel.rator lhs)
  let union_set ← ec (HolCore.Kernel.rand lhs)
  let a_set ← ec (HolCore.Equal.lhand union_set)
  let b_set ← ec (HolCore.Kernel.rand union_set)
  let p_tm ← ec (HolCore.Kernel.rand prob_p)
  let ith ← ec (Session.ISPECL [p_tm, a_set, b_set] PROB_SUBADDITIVE)
  let ant := (← ec (HolCore.Basics.dest_imp (concl ith))).1
  let just : HolCore.Tactics.justification := fun i ths => ExceptT.run do
    match ths with
    | [pth] =>
      let ith' ← ec (HolCore.Drule.INSTANTIATE_ALL Session.B i ith)
      let th ← ec (Session.MP ith' pth)
      if concl th == w then pure th
      else
        let rhs_eq ← ec (HolCore.Equal.ALPHA (← ec (HolCore.Kernel.rand (concl th))) (← ec (HolCore.Kernel.rand w)))
        ec (HolCore.Kernel.EQ_MP (← ec (HolCore.Equal.AP_TERM (← ec (HolCore.Kernel.rator (concl th))) rhs_eq)) th)
    | _ => throw "SUBADDITIVE_TAC"
  pure (HolCore.Tactics.null_meta, [(asl, ant)], just)
#eval IO.println "<fun>"

/- Tactic to rewrite "prob p S = &0" when S is alpha-equivalent to an
   assumption's argument. Handles alpha-equiv bound variable mismatch.
   Goal should be of the form: ... + prob p S <= ...
   where an assumption has |- prob p S' = &0 with S aconv S'. -/

#eval phrase 29
-- let PROB_ZERO_TAC : tactic = ...;;
def PROB_ZERO_TAC : HolCore.Tactics.tactic := fun (asl, w) => ExceptT.run do
  let prob_y ← ec (HolCore.Kernel.rand (← ec (HolCore.Equal.lhand w)))
  let zero ← ExceptT.mk [[&0]]
  let mkEq ← ExceptT.mk (mk_eq : IO _)
  let target_eq ← ec (mkEq (prob_y, zero))
  let (_, asm_th) ← ec (HolCore.Lib.find (fun (p : String × thm) =>
    match HolCore.Kernel.dest_eq (concl p.2) with
    | .ok (l, r) => aconv l prob_y && r == zero
    | .error _ => false) asl)
  let bridge ← if concl asm_th == target_eq then pure asm_th
    else ec (do HolCore.Kernel.EQ_MP (← HolCore.Equal.ALPHA (concl asm_th) target_eq) asm_th)
  ExceptT.mk ((SUBST1_TAC bridge THEN REWRITE_TAC [REAL_ADD_RID]) (asl, w))
#eval IO.println "<fun>"

/- ------------------------------------------------------------------------- -/
/- General core bound: Riemann sum approach with min clipping                -/
/- ------------------------------------------------------------------------- -/

#eval phrase 30
def BUFFON_GENERAL_CORE_BOUND : thm := keep "BUFFON_GENERAL_CORE_BOUND" fun _ => (do
  let h23 ← rr (← ExceptT.mk [[a:real = b ==> a <= b]])
  let h22 ← rr (← ExceptT.mk [[a * b - a * c = a * (b - c)]])
  let h21 ← rf (← ExceptT.mk [[~(&N = &0) ==> &N * pi / &N = pi]])
  let h20 ← rr (← ExceptT.mk [[a = b ==> b <= a]])
  let h19 ← rf (← ExceptT.mk [[~(d = &0) /\ ~(pi = &0) ==>
         &2 / (d * pi) * i = (&2 / d) * (i / pi)]])
  let h18 ← rf (← ExceptT.mk [[~(d = &0) /\ ~(&N = &0) ==>
         &2 / (d * &N) * s = (&2 / d) * (s / &N)]])
  let h17 ← rf (← ExceptT.mk [[~(&N = &0) ==> &N * pi / &N = pi]])
  let h16 ← rr (← ExceptT.mk [[a:real = b ==> a <= b]])
  let h15 ← rf (← ExceptT.mk [[~(d = &0) /\ ~(pi = &0) ==>
         &2 / (d * pi) * i = (&2 / d) * (i / pi)]])
  let h14 ← rf (← ExceptT.mk [[~(d = &0) /\ ~(&N = &0) ==>
         &2 / (d * &N) * s = (&2 / d) * (s / &N)]])
  let h13 ← rr (← ExceptT.mk [[&0 < t ==> &0 / n < t]])
  let h12 ← rf (← ExceptT.mk [[~(&N = &0) ==> &N * pi / &N = pi]])
  let h11 ← rf (← ExceptT.mk [[~(d = &0) /\ ~(pi = &0) /\ ~(&N = &0) ==>
           mk / (d / &2) * (pi / &N) / pi = &2 / (d * &N) * mk]])
  let h10 ← ar (← ExceptT.mk [[1 <= N /\ k <= N - 1 ==> k < N]])
  let h9 ← rr (← ExceptT.mk [[c * x / y < d * x / y <=> (c - d) * x / y < &0]])
  let h8 ← rr (← ExceptT.mk [[a * x / y < b * x / y <=> (a - b) * x / y < &0]])
  let h7 ← rr (← ExceptT.mk [[a:real = b ==> a <= b]])
  let h6 ← rr (← ExceptT.mk [[c * x / y < d * x / y <=> (c - d) * x / y < &0]])
  let h5 ← rr (← ExceptT.mk [[a * x / y < b * x / y <=> (a - b) * x / y < &0]])
  let h4 ← rf (← ExceptT.mk [[~(d = &0) /\ ~(pi = &0) /\ ~(&N = &0) ==>
           mk / (d / &2) * (pi / &N) / pi = &2 / (d * &N) * mk]])
  let h3 ← ar (← ExceptT.mk [[1 <= N /\ k <= N - 1 ==> k < N]])
  let h2 ← ar (← ExceptT.mk [[0 + 1 = 1]])
  let h1 ← rr (← ExceptT.mk [[a:real = b ==> a <= b]])
  prove ([[!p:A prob_space X Theta l d.
      &0 < l /\ &0 < d /\
      uniform_rv p X (&0) (d / &2) /\
      uniform_rv p Theta (&0) pi /\
      indep_rv p X Theta
      ==> !N. 1 <= N
          ==> abs(prob p {x:A | x IN prob_carrier p /\
                     X x <= l / &2 * sin(Theta x)} -
                  &2 / (d * pi) *
                  real_integral (real_interval [&0,pi])
                    (\t. min (d / &2) (l / &2 * sin t)))
              <= l * pi / (d * &N)]])
   (REPEAT STRIP_TAC THEN
     SUBGOAL_THEN ([[&0 < pi]]) ASSUME_TAC THENL [REWRITE_TAC [PI_POS], ALL_TAC] THEN
     SUBGOAL_THEN ([[&0 < &N]]) ASSUME_TAC THENL
     [UNDISCH_TAC ([[1 <= N]]) THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC,
      ALL_TAC] THEN
     SUBGOAL_THEN ([[~(&N = &0)]]) ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     SUBGOAL_THEN ([[~(d = &0)]]) ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     SUBGOAL_THEN ([[~(pi = &0)]]) ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     SUBGOAL_THEN ([[random_variable p (X:A->real)]]) ASSUME_TAC THENL
     [ASM_MESON_TAC [UNIFORM_RV_IMP_RV], ALL_TAC] THEN
     SUBGOAL_THEN ([[random_variable p (Theta:A->real)]]) ASSUME_TAC THENL
     [ASM_MESON_TAC [UNIFORM_RV_IMP_RV], ALL_TAC] THEN
     SUBGOAL_THEN ([[{x:A | x IN prob_carrier p /\ X x <= (l / &2) * sin(Theta x)}
        IN prob_events p]]) ASSUME_TAC THENL
     [MATCH_MP_TAC RV_LEVEL_LE_RV THEN ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC RANDOM_VARIABLE_CMUL THEN
      MATCH_MP_TAC RANDOM_VARIABLE_SIN THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[?m M. !k. (k:num) < N ==>
        (!t. &k * pi / &N <= t /\ t <= &(k+1) * pi / &N ==>
             (m:num->real) k <= min (d / &2) (l / &2 * sin t) /\
             min (d / &2) (l / &2 * sin t) <= M k) /\
        M k - m k <= l / &2 * pi / &N /\
        &0 <= m k /\ m k <= d / &2 /\ M k <= d / &2]]) STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN ([[!k. ?a b. (k:num) < N ==>
         (!t. &k * pi / &N <= t /\ t <= &(k+1) * pi / &N ==>
              a <= min (d / &2) (l / &2 * sin t) /\
              min (d / &2) (l / &2 * sin t) <= b) /\
         b - a <= l / &2 * pi / &N /\
         &0 <= a /\ a <= d / &2 /\ b <= d / &2]]) MP_TAC THENL
      [X_GEN_TAC ([[k:num]]) THEN ASM_CASES_TAC ([[(k:num) < N]]) THENL
       [SUBGOAL_THEN ([[&k * pi / &N <= &(k+1) * pi / &N]]) ASSUME_TAC THENL
        [REWRITE_TAC [real_div, REAL_MUL_ASSOC] THEN
         MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
          [REWRITE_TAC [REAL_OF_NUM_LE] THEN ARITH_TAC, ASM_REAL_ARITH_TAC],
          MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC], ALL_TAC] THEN
        SUBGOAL_THEN ([[&0 <= &k * pi / &N]]) ASSUME_TAC THENL
        [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_POS] THEN
         MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        SUBGOAL_THEN ([[&(k+1) * pi / &N <= pi]]) ASSUME_TAC THENL
        [SUBGOAL_THEN ([[&(k+1) * pi / &N = &(k+1) / &N * pi]]) SUBST1_TAC THENL
         [REWRITE_TAC [real_div, REAL_MUL_AC], ALL_TAC] THEN
         GEN_REWRITE_TAC HolLight.RAND_CONV [(← HolLight.GSYM REAL_MUL_LID)] THEN
         MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN
          REWRITE_TAC [REAL_MUL_LID, REAL_OF_NUM_LE] THEN
          UNDISCH_TAC ([[(k:num) < N]]) THEN ARITH_TAC,
          ASM_REAL_ARITH_TAC], ALL_TAC] THEN
        MP_TAC (← HolLight.ISPECL [([[l:real]]), ([[d:real]]), ([[&k * pi / &N]]), ([[&(k+1) * pi / &N]])] MIN_SIN_OSCILLATION) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_THEN ([[m0:real]]) (X_CHOOSE_THEN ([[M0:real]]) STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC ([[m0:real]]) THEN EXISTS_TAC ([[M0:real]]) THEN
        ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
        [REPEAT STRIP_TAC THEN
         FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[t:real]])) THEN
         REWRITE_TAC [IN_REAL_INTERVAL] THEN ASM_REWRITE_TAC [] THEN SIMP_TAC [],
         MATCH_MP_TAC REAL_LE_TRANS THEN
         EXISTS_TAC ([[l / &2 * (&(k + 1) * pi / &N - &k * pi / &N)]]) THEN
         ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
         CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC,
          MATCH_MP_TAC h1 THEN
          REWRITE_TAC [(← HolLight.GSYM REAL_OF_NUM_ADD)] THEN REAL_ARITH_TAC2]],
        EXISTS_TAC ([[&0]]) THEN EXISTS_TAC ([[&0]]) THEN ASM_REWRITE_TAC []],
       REWRITE_TAC [SKOLEM_PAIR]],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!k. k < N ==> &k * pi / &N <= &(k+1) * pi / &N]]) ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [real_div, REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REWRITE_TAC [REAL_OF_NUM_LE] THEN ARITH_TAC,
        ASM_REAL_ARITH_TAC],
       MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!k:num. k < N ==> &(k+1) * pi / &N - &k * pi / &N = pi / &N]]) ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [(← HolLight.GSYM REAL_OF_NUM_ADD)] THEN
      REAL_ARITH_TAC2,
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!k:num. k < N ==> &0 <= &k * pi / &N]]) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC [REAL_POS] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!k:num. k < N ==> &(k+1) * pi / &N <= pi]]) ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN ([[&(k+1) * pi / &N = &(k+1) / &N * pi]]) SUBST1_TAC THENL
      [REWRITE_TAC [real_div, REAL_MUL_AC], ALL_TAC] THEN
      GEN_REWRITE_TAC HolLight.RAND_CONV [(← HolLight.GSYM REAL_MUL_LID)] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
      [ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN
       REWRITE_TAC [REAL_MUL_LID, REAL_OF_NUM_LE] THEN
       UNDISCH_TAC ([[(k:num) < N]]) THEN ARITH_TAC,
       ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[(\t. min (d / &2) (l / &2 * sin t))
     real_integrable_on real_interval[&0, pi] ]]) ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
      REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      REWRITE_TAC [REAL_CONTINUOUS_ON_SIN],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!k. k < N ==>
       (m:num->real) k * pi / &N <=
       real_integral (real_interval [&k * pi / &N, &(k+1) * pi / &N])
         (\t. min (d / &2) (l / &2 * sin t))]]) ASSUME_TAC THENL
     [X_GEN_TAC ([[k:num]]) THEN DISCH_TAC THEN
      SUBGOAL_THEN ([[(m:num->real) k * pi / &N =
       m k * (&(k+1) * pi / &N - &k * pi / &N)]]) SUBST1_TAC THENL
      [AP_TERM_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN
      MP_TAC (← HolLight.ISPECL [([[\t:real. (m:num->real) k]]),
        ([[\t. min (d / &2) (l / &2 * sin t)]]),
        ([[real_interval [&k * pi / &N, &(k+1) * pi / &N] ]]),
        ([[(m:num->real) k * (&(k+1) * pi / &N - &k * pi / &N)]]),
        ([[real_integral (real_interval [&k * pi / &N, &(k+1) * pi / &N])
         (\t. min (d / &2) (l / &2 * sin t))]])] HAS_REAL_INTEGRAL_LE) THEN
      ANTS_TAC THENL
      [CONJ_TAC THENL
       [REWRITE_TAC [] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_CONST THEN
        ASM_SIMP_TAC [],
        CONJ_TAC THENL
        [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
         MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
         MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
         REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN
         MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
         REWRITE_TAC [REAL_CONTINUOUS_ON_SIN],
         REWRITE_TAC [IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
         FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[k:num]]) o
           check bp_mM) THEN
         ASM_REWRITE_TAC [] THEN
         DISCH_THEN (MP_TAC o HolLight.CONJUNCT1) THEN
         DISCH_THEN (MP_TAC o HolLight.SPEC ([[x:real]])) THEN ASM_REWRITE_TAC [] THEN
         SIMP_TAC []]],
       SIMP_TAC []],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!k. k < N ==>
       real_integral (real_interval [&k * pi / &N, &(k+1) * pi / &N])
         (\t. min (d / &2) (l / &2 * sin t)) <=
       (M:num->real) k * pi / &N]]) ASSUME_TAC THENL
     [X_GEN_TAC ([[k:num]]) THEN DISCH_TAC THEN
      SUBGOAL_THEN ([[(M:num->real) k * pi / &N =
       M k * (&(k+1) * pi / &N - &k * pi / &N)]]) SUBST1_TAC THENL
      [AP_TERM_TAC THEN ASM_SIMP_TAC [], ALL_TAC] THEN
      MP_TAC (← HolLight.ISPECL [([[\t. min (d / &2) (l / &2 * sin t)]]),
        ([[\t:real. (M:num->real) k]]),
        ([[real_interval [&k * pi / &N, &(k+1) * pi / &N] ]]),
        ([[real_integral (real_interval [&k * pi / &N, &(k+1) * pi / &N])
         (\t. min (d / &2) (l / &2 * sin t))]]),
        ([[(M:num->real) k * (&(k+1) * pi / &N - &k * pi / &N)]])] HAS_REAL_INTEGRAL_LE) THEN
      ANTS_TAC THENL
      [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN
        MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
        REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
        REWRITE_TAC [REAL_CONTINUOUS_ON_SIN],
        CONJ_TAC THENL
        [REWRITE_TAC [] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_CONST THEN
         ASM_SIMP_TAC [],
         REWRITE_TAC [IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
         FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[k:num]]) o
           check bp_mM) THEN
         ASM_REWRITE_TAC [] THEN
         DISCH_THEN (MP_TAC o HolLight.CONJUNCT1) THEN
         DISCH_THEN (MP_TAC o HolLight.SPEC ([[x:real]])) THEN ASM_REWRITE_TAC [] THEN
         SIMP_TAC []]],
       SIMP_TAC []],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[!n. SUC n <= N ==>
       sum(0..n) (\k. real_integral
         (real_interval [&k * pi / &N, &(k+1) * pi / &N])
           (\t. min (d / &2) (l / &2 * sin t))) =
       real_integral (real_interval [&0, &(SUC n) * pi / &N])
         (\t. min (d / &2) (l / &2 * sin t))]]) ASSUME_TAC THENL
     [INDUCT_TAC THENL
      [DISCH_TAC THEN REWRITE_TAC [SUM_SING_NUMSEG] THEN
       REWRITE_TAC [REAL_MUL_LZERO, REAL_ADD_LID, h2] THEN
       CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [REAL_MUL_LID],
       DISCH_TAC THEN
       SUBGOAL_THEN ([[SUC n <= N]]) ASSUME_TAC THENL
       [UNDISCH_TAC ([[SUC(SUC n) <= N]]) THEN ARITH_TAC, ALL_TAC] THEN
       FIRST_X_ASSUM (MP_TAC o check (HolCore.Basics.is_imp o concl)) THEN
       ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
       REWRITE_TAC [SUM_CLAUSES_NUMSEG, LE_0] THEN ASM_REWRITE_TAC [] THEN
       SUBGOAL_THEN ([[SUC n + 1 = SUC(SUC n)]]) SUBST1_TAC THENL
       [ARITH_TAC, ALL_TAC] THEN
       MP_TAC (← HolLight.ISPECL [([[\t. min (d / &2) (l / &2 * sin t)]]),
         ([[&0]]), ([[&(SUC(SUC n)) * pi / &N]]), ([[&(SUC n) * pi / &N]])] REAL_INTEGRAL_COMBINE) THEN
       ANTS_TAC THENL
       [CONJ_TAC THENL
        [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC [REAL_POS] THEN
         MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC,
         CONJ_TAC THENL
         [REWRITE_TAC [real_div, REAL_MUL_ASSOC] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
          [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
           [REWRITE_TAC [REAL_OF_NUM_LE] THEN ARITH_TAC, ASM_REAL_ARITH_TAC],
           MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC],
          MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
          MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN
          REWRITE_TAC [REAL_CONTINUOUS_ON_CONST] THEN
          MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
          REWRITE_TAC [REAL_CONTINUOUS_ON_SIN]]],
        SIMP_TAC []]],
      ALL_TAC] THEN
     MATCH_MP_TAC REAL_LE_TRANS THEN
     EXISTS_TAC ([[sum(0..N-1) (\k. &2 / (d * &N) * (M:num->real) k) -
               sum(0..N-1) (\k. &2 / (d * &N) * m k)]]) THEN
     CONJ_TAC THENL
     [MATCH_MP_TAC SANDWICH_ABS_BOUND THEN
      CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_TRANS THEN
       EXISTS_TAC ([[prob p (UNIONS (IMAGE (\k.
       {x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\
              &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N})
       (0..N-1)))]]) THEN
       CONJ_TAC THENL
       [SUBGOAL_THEN ([[!k. k <= N - 1 ==>
          prob p {x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\
            &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N} =
          &2 / (d * &N) * m k]]) ASSUME_TAC THENL
        [X_GEN_TAC ([[k:num]]) THEN DISCH_TAC THEN
         SUBGOAL_THEN ([[(k:num) < N]]) ASSUME_TAC THENL
         [MATCH_MP_TAC h3 THEN
          ASM_REWRITE_TAC [],
          ALL_TAC] THEN
         MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[X:A->real]]), ([[Theta:A->real]]),
           ([[d:real]]), ([[(m:num->real) k]]),
           ([[&k * pi / &N]]), ([[&(k+1) * pi / &N]])] UNIFORM_RECT_PROB) THEN
         ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
          [ASM_MESON_TAC [],
           ASM_MESON_TAC [],
           ASM_SIMP_TAC [REAL_LT_IMP_LE],
           ASM_SIMP_TAC [],
           ASM_SIMP_TAC [REAL_LT_IMP_LE]],
          DISCH_THEN SUBST1_TAC THEN
          SUBGOAL_THEN ([[&(k+1) * pi / &N - &k * pi / &N = pi / &N]]) SUBST1_TAC THENL
          [REWRITE_TAC [(← HolLight.GSYM REAL_OF_NUM_ADD)] THEN REAL_ARITH_TAC2,
           ALL_TAC] THEN
          ASM_SIMP_TAC [h4]],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[!k. k <= N - 1 ==>
          {x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\
            &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N}
          IN prob_events p]]) ASSUME_TAC THENL
        [X_GEN_TAC ([[k:num]]) THEN DISCH_TAC THEN
         SUBGOAL_THEN ([[{x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\
           &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N} =
          {x | x IN prob_carrier p /\ X x <= m k /\
               Theta x <= &(k+1) * pi / &N} DIFF
          {x | x IN prob_carrier p /\ X x <= m k /\
               Theta x <= &k * pi / &N}]]) SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM, (← HolLight.GSYM REAL_NOT_LE),
                       DE_MORGAN_THM] THEN
          GEN_TAC THEN ASM_CASES_TAC ([[(x:A) IN prob_carrier p]]) THEN
          ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC2,
          MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN CONJ_TAC THEN
          (SUBGOAL_THEN ([[!t. {x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\ Theta x <= t} =
           {x | x IN prob_carrier p /\ X x <= m k} INTER
           {x | x IN prob_carrier p /\ Theta x <= t}]]) (fun th => ONCE_REWRITE_TAC [th]) THENL
          [GEN_TAC THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [],
           MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN
           ASM_SIMP_TAC [DIST_FN_IN_EVENTS]])],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[!i j. i <= N - 1 /\ j <= N - 1 /\ ~(i = j) ==>
          DISJOINT
            ({x:A | x IN prob_carrier p /\ X x <= (m:num->real) i /\
              &i * pi / &N < Theta x /\ Theta x <= &(i+1) * pi / &N})
            ({x | x IN prob_carrier p /\ X x <= m j /\
              &j * pi / &N < Theta x /\ Theta x <= &(j+1) * pi / &N})]]) ASSUME_TAC THENL
        [REPEAT STRIP_TAC THEN
         REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_ELIM_THM] THEN
         X_GEN_TAC ([[w:A]]) THEN
         ASM_CASES_TAC ([[(w:A) IN prob_carrier p]]) THEN ASM_REWRITE_TAC [] THEN
         STRIP_TAC THEN
         SUBGOAL_THEN ([[&i * pi / &N < &(j+1) * pi / &N /\
                      &j * pi / &N < &(i+1) * pi / &N]]) MP_TAC THENL
         [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
         SUBGOAL_THEN ([[~(i:num = j)]]) MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
         REWRITE_TAC [h5,
                      h6] THEN
         DISCH_TAC THEN
         ASM_CASES_TAC ([[i:num < j]]) THENL
         [SUBGOAL_THEN ([[&(i+1) <= &j]]) MP_TAC THENL
          [REWRITE_TAC [REAL_OF_NUM_LE] THEN
           UNDISCH_TAC ([[i:num < j]]) THEN ARITH_TAC, ALL_TAC] THEN
          REWRITE_TAC [(← HolLight.GSYM REAL_OF_NUM_ADD)] THEN
          DISCH_TAC THEN
          DISCH_THEN (CONJUNCTS_THEN2 ((fun _ => ALL_TAC)) MP_TAC) THEN
          REWRITE_TAC [REAL_NOT_LT] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
          [ASM_REAL_ARITH_TAC,
           MATCH_MP_TAC REAL_LT_IMP_LE THEN
           MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC []],
          SUBGOAL_THEN ([[&(j+1) <= &i]]) MP_TAC THENL
          [REWRITE_TAC [REAL_OF_NUM_LE] THEN
           UNDISCH_TAC ([[~(i:num < j)]]) THEN
           UNDISCH_TAC ([[~(i:num = j)]]) THEN ARITH_TAC, ALL_TAC] THEN
          REWRITE_TAC [(← HolLight.GSYM REAL_OF_NUM_ADD)] THEN
          DISCH_TAC THEN
          DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ((fun _ => ALL_TAC))) THEN
          REWRITE_TAC [REAL_NOT_LT] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
          [ASM_REAL_ARITH_TAC,
           MATCH_MP_TAC REAL_LT_IMP_LE THEN
           MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC []]],
         ALL_TAC] THEN
        MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]),
          ([[\k. {x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\
          &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N}]]),
          ([[N - 1]])] PROB_FINITE_ADDITIVE) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC h7 THEN
        MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC [] THEN CONV_TAC HolLight.SYM_CONV THEN ASM_SIMP_TAC [],
        SUBGOAL_THEN ([[!k. k <= N - 1 ==>
          {x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\
            &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N}
          IN prob_events p]]) ASSUME_TAC THENL
        [X_GEN_TAC ([[k:num]]) THEN DISCH_TAC THEN
         SUBGOAL_THEN ([[{x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\
           &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N} =
          {x | x IN prob_carrier p /\ X x <= m k /\
               Theta x <= &(k+1) * pi / &N} DIFF
          {x | x IN prob_carrier p /\ X x <= m k /\
               Theta x <= &k * pi / &N}]]) SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM, (← HolLight.GSYM REAL_NOT_LE),
                       DE_MORGAN_THM] THEN
          GEN_TAC THEN ASM_CASES_TAC ([[(x:A) IN prob_carrier p]]) THEN
          ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC2,
          MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN CONJ_TAC THEN
          (SUBGOAL_THEN ([[!t. {x:A | x IN prob_carrier p /\ X x <= (m:num->real) k /\ Theta x <= t} =
           {x | x IN prob_carrier p /\ X x <= m k} INTER
           {x | x IN prob_carrier p /\ Theta x <= t}]]) (fun th => ONCE_REWRITE_TAC [th]) THENL
          [GEN_TAC THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [],
           MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN
           ASM_SIMP_TAC [DIST_FN_IN_EVENTS]])],
         ALL_TAC] THEN
        MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
        [MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN
         SIMP_TAC [FINITE_IMAGE, FINITE_NUMSEG] THEN
         REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_NUMSEG] THEN
         REPEAT STRIP_TAC THEN
         FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[x:num]]) o check bp_prob_events) THEN
         ASM_REWRITE_TAC [],
         REWRITE_TAC [SUBSET, IN_UNIONS, EXISTS_IN_IMAGE, IN_NUMSEG, IN_ELIM_THM] THEN
         X_GEN_TAC ([[w:A]]) THEN
         DISCH_THEN (X_CHOOSE_THEN ([[k:num]]) STRIP_ASSUME_TAC) THEN
         ASM_REWRITE_TAC [] THEN
         MATCH_MP_TAC REAL_LE_TRANS THEN
         EXISTS_TAC ([[(m:num->real) k]]) THEN ASM_REWRITE_TAC [] THEN
         MATCH_MP_TAC REAL_LE_TRANS THEN
         EXISTS_TAC ([[min (d / &2) (l / &2 * sin(Theta(w:A)))]]) THEN
         CONJ_TAC THENL
         [FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[k:num]]) o
            check bp_mM) THEN
          ANTS_TAC THENL
          [UNDISCH_TAC ([[k <= N - 1]]) THEN UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC,
           ALL_TAC] THEN
          DISCH_THEN (MP_TAC o HolLight.CONJUNCT1) THEN
          DISCH_THEN (MP_TAC o HolLight.SPEC ([[Theta(w:A):real]])) THEN
          ASM_REAL_ARITH_TAC,
          REWRITE_TAC [REAL_MIN_LE] THEN DISJ2_TAC THEN REAL_ARITH_TAC2]]],
       CONJ_TAC THENL
       [SUBGOAL_THEN ([[!k. k <= N - 1 ==>
          {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
            &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N}
          IN prob_events p]]) ASSUME_TAC THENL
        [X_GEN_TAC ([[k:num]]) THEN DISCH_TAC THEN
         SUBGOAL_THEN ([[{x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
           &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N} =
          {x | x IN prob_carrier p /\ X x <= M k /\
               Theta x <= &(k+1) * pi / &N} DIFF
          {x | x IN prob_carrier p /\ X x <= M k /\
               Theta x <= &k * pi / &N}]]) SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_DIFF, IN_ELIM_THM, (← HolLight.GSYM REAL_NOT_LE),
                       DE_MORGAN_THM] THEN
          GEN_TAC THEN ASM_CASES_TAC ([[(x:A) IN prob_carrier p]]) THEN
          ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC2,
          MATCH_MP_TAC PROB_DIFF_IN_EVENTS THEN CONJ_TAC THEN
          (SUBGOAL_THEN ([[!t. {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\ Theta x <= t} =
           {x | x IN prob_carrier p /\ X x <= M k} INTER
           {x | x IN prob_carrier p /\ Theta x <= t}]]) (fun th => ONCE_REWRITE_TAC [th]) THENL
          [GEN_TAC THEN REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN MESON_TAC [],
           MATCH_MP_TAC PROB_INTER_IN_EVENTS THEN
           ASM_SIMP_TAC [DIST_FN_IN_EVENTS]])],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[UNIONS (IMAGE (\k.
          {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
           &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N})
          (0..N-1)) IN prob_events p]]) ASSUME_TAC THENL
        [MATCH_MP_TAC PROB_FINITE_UNION_IN_EVENTS THEN
         SIMP_TAC [FINITE_IMAGE, FINITE_NUMSEG] THEN
         REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_NUMSEG] THEN
         ASM_MESON_TAC [],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[!i j. i <= N - 1 /\ j <= N - 1 /\ ~(i = j) ==>
          DISJOINT
            ({x:A | x IN prob_carrier p /\ X x <= (M:num->real) i /\
              &i * pi / &N < Theta x /\ Theta x <= &(i+1) * pi / &N})
            ({x | x IN prob_carrier p /\ X x <= M j /\
              &j * pi / &N < Theta x /\ Theta x <= &(j+1) * pi / &N})]]) ASSUME_TAC THENL
        [REPEAT STRIP_TAC THEN
         REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_ELIM_THM] THEN
         X_GEN_TAC ([[w:A]]) THEN
         ASM_CASES_TAC ([[(w:A) IN prob_carrier p]]) THEN ASM_REWRITE_TAC [] THEN
         STRIP_TAC THEN
         SUBGOAL_THEN ([[&i * pi / &N < &(j+1) * pi / &N /\
                      &j * pi / &N < &(i+1) * pi / &N]]) MP_TAC THENL
         [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
         SUBGOAL_THEN ([[~(i:num = j)]]) MP_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
         REWRITE_TAC [h8,
                      h9] THEN
         DISCH_TAC THEN
         ASM_CASES_TAC ([[i:num < j]]) THENL
         [SUBGOAL_THEN ([[&(i+1) <= &j]]) MP_TAC THENL
          [REWRITE_TAC [REAL_OF_NUM_LE] THEN
           UNDISCH_TAC ([[i:num < j]]) THEN ARITH_TAC, ALL_TAC] THEN
          REWRITE_TAC [(← HolLight.GSYM REAL_OF_NUM_ADD)] THEN
          DISCH_TAC THEN
          DISCH_THEN (CONJUNCTS_THEN2 ((fun _ => ALL_TAC)) MP_TAC) THEN
          REWRITE_TAC [REAL_NOT_LT] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
          [ASM_REAL_ARITH_TAC,
           MATCH_MP_TAC REAL_LT_IMP_LE THEN
           MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC []],
          SUBGOAL_THEN ([[&(j+1) <= &i]]) MP_TAC THENL
          [REWRITE_TAC [REAL_OF_NUM_LE] THEN
           UNDISCH_TAC ([[~(i:num < j)]]) THEN
           UNDISCH_TAC ([[~(i:num = j)]]) THEN ARITH_TAC, ALL_TAC] THEN
          REWRITE_TAC [(← HolLight.GSYM REAL_OF_NUM_ADD)] THEN
          DISCH_TAC THEN
          DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ((fun _ => ALL_TAC))) THEN
          REWRITE_TAC [REAL_NOT_LT] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
          [ASM_REAL_ARITH_TAC,
           MATCH_MP_TAC REAL_LT_IMP_LE THEN
           MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC []]],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[!k. k <= N - 1 ==>
          prob p {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
            &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N} =
          &2 / (d * &N) * M k]]) ASSUME_TAC THENL
        [X_GEN_TAC ([[k:num]]) THEN DISCH_TAC THEN
         SUBGOAL_THEN ([[(k:num) < N]]) ASSUME_TAC THENL
         [MATCH_MP_TAC h10 THEN
          ASM_REWRITE_TAC [],
          ALL_TAC] THEN
         SUBGOAL_THEN ([[(M:num->real) k <= d / &2]]) ASSUME_TAC THENL
         [ASM_MESON_TAC [], ALL_TAC] THEN
         SUBGOAL_THEN ([[&0 <= (M:num->real) k]]) ASSUME_TAC THENL
         [SUBGOAL_THEN ([[(m:num->real) k <= (M:num->real) k]]) MP_TAC THENL
          [FIRST_ASSUM (MP_TAC o HolLight.SPEC ([[k:num]]) o
             check bp_mM_forall) THEN
           REWRITE_TAC [(← HolLight.ASSUME ([[(k:num) < N]]))] THEN
           DISCH_THEN (MP_TAC o HolLight.CONJUNCT1) THEN
           DISCH_THEN (MP_TAC o HolLight.SPEC ([[&k * pi / &N]])) THEN
           ANTS_TAC THENL
           [CONJ_TAC THENL [REAL_ARITH_TAC2, ASM_SIMP_TAC []], ALL_TAC] THEN
           REAL_ARITH_TAC2,
           ALL_TAC] THEN
          SUBGOAL_THEN ([[&0 <= (m:num->real) k]]) MP_TAC THENL
          [ASM_MESON_TAC [], ALL_TAC] THEN
          REAL_ARITH_TAC2,
          ALL_TAC] THEN
         MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[X:A->real]]), ([[Theta:A->real]]),
           ([[d:real]]), ([[(M:num->real) k]]),
           ([[&k * pi / &N]]), ([[&(k+1) * pi / &N]])] UNIFORM_RECT_PROB) THEN
         ASM_REWRITE_TAC [] THEN
         ANTS_TAC THENL
         [ASM_SIMP_TAC [REAL_LT_IMP_LE],
          DISCH_THEN SUBST1_TAC THEN
          SUBGOAL_THEN ([[&(k+1) * pi / &N - &k * pi / &N = pi / &N]]) SUBST1_TAC THENL
          [REWRITE_TAC [(← HolLight.GSYM REAL_OF_NUM_ADD)] THEN REAL_ARITH_TAC2,
           ALL_TAC] THEN
          ASM_SIMP_TAC [h11]],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[prob p (UNIONS (IMAGE (\k.
          {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
           &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N})
          (0..N-1))) =
         sum(0..N-1) (\k. &2 / (d * &N) * (M:num->real) k)]]) ASSUME_TAC THENL
        [MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]),
          ([[\k. {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
          &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N}]]),
          ([[N - 1]])] PROB_FINITE_ADDITIVE) THEN
         ASM_REWRITE_TAC [] THEN
         DISCH_THEN SUBST1_TAC THEN
         MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
         REWRITE_TAC [] THEN ASM_SIMP_TAC [],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[prob p {x:A | x IN prob_carrier p /\ Theta x <= &0} = &0]]) ASSUME_TAC THENL
        [SUBGOAL_THEN ([[prob p {x:A | x IN prob_carrier p /\ Theta x <= &0} =
                      distribution_fn p (Theta:A->real) (&0)]]) SUBST1_TAC THENL
         [REWRITE_TAC [distribution_fn], ALL_TAC] THEN
         MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[Theta:A->real]]), ([[pi]]), ([[&0]])] UNIFORM_ZERO_CDF_RANGE) THEN
         ASM_REWRITE_TAC [REAL_LE_REFL] THEN
         ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
         SIMP_TAC [real_div, REAL_MUL_LZERO],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[prob p (prob_carrier p DIFF
          {x:A | x IN prob_carrier p /\ Theta x <= pi}) = &0]]) ASSUME_TAC THENL
        [MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]),
                          ([[{x:A | x IN prob_carrier p /\ Theta x <= pi}]])] PROB_COMPL) THEN
         ANTS_TAC THENL [ASM_SIMP_TAC [DIST_FN_IN_EVENTS], ALL_TAC] THEN
         DISCH_THEN SUBST1_TAC THEN
         SUBGOAL_THEN ([[prob p {x:A | x IN prob_carrier p /\ Theta x <= pi} = &1]]) (fun th => REWRITE_TAC [th] THEN REAL_ARITH_TAC2) THEN
         SUBGOAL_THEN ([[prob p {x:A | x IN prob_carrier p /\ Theta x <= pi} =
                      distribution_fn p (Theta:A->real) pi]]) SUBST1_TAC THENL
         [REWRITE_TAC [distribution_fn], ALL_TAC] THEN
         MATCH_MP_TAC UNIFORM_RV_CDF_HIGH THEN
         EXISTS_TAC ([[&0]]) THEN EXISTS_TAC ([[pi]]) THEN
         ASM_REWRITE_TAC [REAL_LE_REFL],
         ALL_TAC] THEN
        SUBGOAL_THEN ([[prob p (prob_carrier p DIFF
          {x:A | x IN prob_carrier p /\ X x <= d / &2}) = &0]]) ASSUME_TAC THENL
        [MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]),
                          ([[{x:A | x IN prob_carrier p /\ X x <= d / &2}]])] PROB_COMPL) THEN
         ANTS_TAC THENL [ASM_SIMP_TAC [DIST_FN_IN_EVENTS], ALL_TAC] THEN
         DISCH_THEN SUBST1_TAC THEN
         SUBGOAL_THEN ([[prob p {x:A | x IN prob_carrier p /\ X x <= d / &2} = &1]]) (fun th => REWRITE_TAC [th] THEN REAL_ARITH_TAC2) THEN
         SUBGOAL_THEN ([[prob p {x:A | x IN prob_carrier p /\ X x <= d / &2} =
                      distribution_fn p (X:A->real) (d / &2)]]) SUBST1_TAC THENL
         [REWRITE_TAC [distribution_fn], ALL_TAC] THEN
         MATCH_MP_TAC UNIFORM_RV_CDF_HIGH THEN
         EXISTS_TAC ([[&0]]) THEN EXISTS_TAC ([[d / &2]]) THEN
         ASM_REWRITE_TAC [REAL_LE_REFL],
         ALL_TAC] THEN
        TRANS_TAC REAL_LE_TRANS ([[prob p (UNIONS (IMAGE (\k.
        {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
               &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N})
        (0..N-1)) UNION
        {x:A | x IN prob_carrier p /\ Theta x <= &0} UNION
        (prob_carrier p DIFF
          {x:A | x IN prob_carrier p /\ Theta x <= pi}) UNION
        (prob_carrier p DIFF
          {x:A | x IN prob_carrier p /\ X x <= d / &2}))]]) THEN
        CONJ_TAC THENL
        [MATCH_MP_TAC PROB_MONO THEN ASM_REWRITE_TAC [] THEN
         CONJ_TAC THENL
         [MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN CONJ_TAC THENL
          [FIRST_X_ASSUM ACCEPT_TAC,
           MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN CONJ_TAC THENL
           [ASM_SIMP_TAC [DIST_FN_IN_EVENTS],
            MATCH_MP_TAC PROB_UNION_IN_EVENTS THEN CONJ_TAC THENL
            [ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS, DIST_FN_IN_EVENTS],
             ASM_SIMP_TAC [PROB_COMPL_IN_EVENTS, DIST_FN_IN_EVENTS]]]],
          REWRITE_TAC [SUBSET, IN_UNION, IN_UNIONS, EXISTS_IN_IMAGE,
                       IN_NUMSEG, IN_ELIM_THM, IN_DIFF] THEN
          X_GEN_TAC ([[w:A]]) THEN STRIP_TAC THEN
          ASM_CASES_TAC ([[Theta(w:A) <= &0]]) THENL
          [DISJ2_TAC THEN DISJ1_TAC THEN
           ASM_REWRITE_TAC [IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
          ASM_CASES_TAC ([[Theta(w:A) <= pi]]) THENL
          [ALL_TAC,
           DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
           ASM_REWRITE_TAC [IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC] THEN
          ASM_CASES_TAC ([[(X:A->real) w <= d / &2]]) THENL
          [ALL_TAC,
           DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
           ASM_REWRITE_TAC [IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC] THEN
          DISJ1_TAC THEN
          SUBGOAL_THEN ([[&0 < Theta(w:A)]]) ASSUME_TAC THENL
          [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
          SUBGOAL_THEN ([[?k. k < N /\ &k * pi / &N < Theta(w:A) /\
                          Theta w <= &(k+1) * pi / &N]]) STRIP_ASSUME_TAC THENL
          [SUBGOAL_THEN ([[?k. k < N /\ Theta(w:A) <= &(k+1) * pi / &N]]) STRIP_ASSUME_TAC THENL
           [EXISTS_TAC ([[N - 1]]) THEN CONJ_TAC THENL
            [UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC, ALL_TAC] THEN
            SUBGOAL_THEN ([[&(N - 1 + 1) = &N]]) SUBST1_TAC THENL
            [AP_TERM_TAC THEN UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC, ALL_TAC] THEN
            ASM_SIMP_TAC [h12],
            ALL_TAC] THEN
           MP_TAC (← HolLight.BETA_RULE (Prod.fst (← HolLight.EQ_IMP_RULE (← HolLight.ISPEC ([[\k. k < N /\ Theta(w:A) <= &(k+1) * pi / &N]]) num_WOP)))) THEN
           ANTS_TAC THENL
           [EXISTS_TAC ([[k:num]]) THEN ASM_REWRITE_TAC [], ALL_TAC] THEN
           DISCH_THEN (X_CHOOSE_THEN ([[j:num]]) STRIP_ASSUME_TAC) THEN
           EXISTS_TAC ([[j:num]]) THEN ASM_REWRITE_TAC [] THEN
           ASM_CASES_TAC ([[j = 0]]) THENL
           [ASM_REWRITE_TAC [REAL_MUL_LZERO] THEN
            ASM_SIMP_TAC [h13], ALL_TAC] THEN
           FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[j - 1]])) THEN
           ASM_REWRITE_TAC [DE_MORGAN_THM] THEN
           ANTS_TAC THENL
           [UNDISCH_TAC ([[~(j = 0)]]) THEN ARITH_TAC, ALL_TAC] THEN
           DISCH_THEN DISJ_CASES_TAC THENL
           [SUBGOAL_THEN ([[j - 1 < N]]) (fun th => UNDISCH_TAC ([[~(j - 1 < N)]]) THEN REWRITE_TAC [th]) THEN
            UNDISCH_TAC ([[(j:num) < N]]) THEN UNDISCH_TAC ([[~(j = 0)]]) THEN
            ARITH_TAC,
            ALL_TAC] THEN
           SUBGOAL_THEN ([[&(j - 1 + 1) = &j:real]]) SUBST_ALL_TAC THENL
           [AP_TERM_TAC THEN UNDISCH_TAC ([[~(j = 0)]]) THEN ARITH_TAC,
            ALL_TAC] THEN
           ASM_REAL_ARITH_TAC,
           ALL_TAC] THEN
          EXISTS_TAC ([[k:num]]) THEN ASM_REWRITE_TAC [] THEN
          CONJ_TAC THENL
          [UNDISCH_TAC ([[(k:num) < N]]) THEN UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC,
           ALL_TAC] THEN
          ASM_REWRITE_TAC [] THEN
          TRANS_TAC REAL_LE_TRANS ([[min (d / &2) (l / &2 * sin(Theta(w:A)))]]) THEN
          CONJ_TAC THENL
          [REWRITE_TAC [REAL_LE_MIN] THEN ASM_REWRITE_TAC [],
           FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[k:num]]) o
             check bp_mM) THEN
           ASM_REWRITE_TAC [] THEN
           DISCH_THEN (MP_TAC o HolLight.CONJUNCT1) THEN
           DISCH_THEN (MP_TAC o HolLight.SPEC ([[Theta(w:A):real]])) THEN
           ASM_REAL_ARITH_TAC]],
         TRANS_TAC REAL_LE_TRANS ([[prob p (UNIONS (IMAGE (\k.
         {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
                &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N})
         (0..N-1)) UNION
         {x:A | x IN prob_carrier p /\ Theta x <= &0} UNION
         (prob_carrier p DIFF
           {x:A | x IN prob_carrier p /\ Theta x <= pi})) +
         prob p (prob_carrier p DIFF
           {x:A | x IN prob_carrier p /\ X x <= d / &2})]]) THEN
         CONJ_TAC THENL
         [REWRITE_TAC [(← HolLight.GSYM UNION_ASSOC)] THEN
          SUBADDITIVE_TAC THEN
          ASM_SIMP_TAC [PROB_UNION_IN_EVENTS, PROB_COMPL_IN_EVENTS,
                        DIST_FN_IN_EVENTS],
          PROB_ZERO_TAC THEN
          TRANS_TAC REAL_LE_TRANS ([[prob p (UNIONS (IMAGE (\k.
          {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
                 &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N})
          (0..N-1)) UNION
          {x:A | x IN prob_carrier p /\ Theta x <= &0}) +
          prob p (prob_carrier p DIFF
            {x:A | x IN prob_carrier p /\ Theta x <= pi})]]) THEN
          CONJ_TAC THENL
          [REWRITE_TAC [(← HolLight.GSYM UNION_ASSOC)] THEN
           SUBADDITIVE_TAC THEN
           ASM_SIMP_TAC [PROB_UNION_IN_EVENTS, PROB_COMPL_IN_EVENTS,
                         DIST_FN_IN_EVENTS],
           PROB_ZERO_TAC THEN
           TRANS_TAC REAL_LE_TRANS ([[prob p (UNIONS (IMAGE (\k.
           {x:A | x IN prob_carrier p /\ X x <= (M:num->real) k /\
                  &k * pi / &N < Theta x /\ Theta x <= &(k+1) * pi / &N})
           (0..N-1))) +
           prob p {x:A | x IN prob_carrier p /\ Theta x <= &0}]]) THEN
           CONJ_TAC THENL
           [SUBADDITIVE_TAC THEN
            ASM_SIMP_TAC [DIST_FN_IN_EVENTS],
            PROB_ZERO_TAC THEN
            FIRST_X_ASSUM (fun th => GEN_REWRITE_TAC HolLight.LAND_CONV [th]) THEN
            REWRITE_TAC [REAL_LE_REFL]]]]],
        ASM_REWRITE_TAC [] THEN
        CONJ_TAC THENL
        [REWRITE_TAC [SUM_LMUL] THEN
         SUBGOAL_THEN ([[&0 < &2 / d]]) ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC [] THEN
          REAL_ARITH_TAC2, ALL_TAC] THEN
         ASM_SIMP_TAC [h14,
           h15] THEN
         ASM_SIMP_TAC [REAL_LE_LMUL_EQ] THEN
         REWRITE_TAC [real_div, (← HolLight.GSYM SUM_RMUL)] THEN
         TRANS_TAC REAL_LE_TRANS ([[sum(0..N-1)
         (\k. real_integral (real_interval [&k * pi / &N, &(k+1) * pi / &N])
                (\t. min (d * inv(&2)) ((l * inv(&2)) * sin t)) * inv pi)]]) THEN
         CONJ_TAC THENL
         [MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC ([[k:num]]) THEN STRIP_TAC THEN
          BETA_TAC THEN
          SUBGOAL_THEN ([[(m:num->real) k * inv(&N) =
          (m k * pi * inv(&N)) * inv pi]]) SUBST1_TAC THENL
          [UNDISCH_TAC ([[~(pi = &0)]]) THEN UNDISCH_TAC ([[~(&N = &0)]]) THEN
           CONV_TAC rf, ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
          [REWRITE_TAC [(← HolLight.GSYM real_div)] THEN
           FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[k:num]]) o check bp_ri_m_notM) THEN
           ANTS_TAC THENL
           [UNDISCH_TAC ([[k <= N - 1]]) THEN UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC,
            SIMP_TAC []],
           MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC],
          REWRITE_TAC [SUM_RMUL] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
          [MATCH_MP_TAC h16 THEN
           REWRITE_TAC [(← HolLight.GSYM real_div)] THEN
           SUBGOAL_THEN ([[SUC(N - 1) = N]]) ASSUME_TAC THENL
           [UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC, ALL_TAC] THEN
           FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[N - 1]]) o check bp_SUC) THEN
           ASM_REWRITE_TAC [LE_REFL] THEN
           DISCH_THEN SUBST1_TAC THEN
           ASM_SIMP_TAC [h17],
           MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC]],
         REWRITE_TAC [SUM_LMUL] THEN
         SUBGOAL_THEN ([[&0 < &2 / d]]) ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC [] THEN
          REAL_ARITH_TAC2, ALL_TAC] THEN
         ASM_SIMP_TAC [h18,
           h19] THEN
         ASM_SIMP_TAC [REAL_LE_LMUL_EQ] THEN
         REWRITE_TAC [real_div, (← HolLight.GSYM SUM_RMUL)] THEN
         TRANS_TAC REAL_LE_TRANS ([[sum(0..N-1)
         (\k. real_integral (real_interval [&k * pi / &N, &(k+1) * pi / &N])
                (\t. min (d * inv(&2)) ((l * inv(&2)) * sin t)) * inv pi)]]) THEN
         CONJ_TAC THENL
         [REWRITE_TAC [SUM_RMUL] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
          [MATCH_MP_TAC h20 THEN
           REWRITE_TAC [(← HolLight.GSYM real_div)] THEN
           SUBGOAL_THEN ([[SUC(N - 1) = N]]) ASSUME_TAC THENL
           [UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC, ALL_TAC] THEN
           FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[N - 1]]) o check bp_SUC) THEN
           ASM_REWRITE_TAC [LE_REFL] THEN
           DISCH_THEN SUBST1_TAC THEN
           ASM_SIMP_TAC [h21],
           MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC],
          MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC ([[k:num]]) THEN STRIP_TAC THEN
          BETA_TAC THEN
          SUBGOAL_THEN ([[(M:num->real) k * inv(&N) =
          (M k * pi * inv(&N)) * inv pi]]) SUBST1_TAC THENL
          [UNDISCH_TAC ([[~(pi = &0)]]) THEN UNDISCH_TAC ([[~(&N = &0)]]) THEN
           CONV_TAC rf, ALL_TAC] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
          [REWRITE_TAC [(← HolLight.GSYM real_div)] THEN
           FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[k:num]]) o check bp_ri_M) THEN
           ANTS_TAC THENL
           [UNDISCH_TAC ([[k <= N - 1]]) THEN UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC,
            SIMP_TAC []],
           MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC]]]]],
       REWRITE_TAC [(← HolLight.GSYM SUM_SUB_NUMSEG)] THEN
       REWRITE_TAC [h22] THEN
       REWRITE_TAC [SUM_LMUL] THEN
       MATCH_MP_TAC REAL_LE_TRANS THEN
       EXISTS_TAC ([[&2 / (d * &N) * sum(0..N-1) (\k. l / &2 * pi / &N)]]) THEN
       CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
        [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
         [REAL_ARITH_TAC2,
          MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC [REAL_LT_MUL]],
         MATCH_MP_TAC SUM_LE_NUMSEG THEN X_GEN_TAC ([[k:num]]) THEN STRIP_TAC THEN
         FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[k:num]]) o
           check bp_mM) THEN
         ANTS_TAC THENL
         [UNDISCH_TAC ([[k <= N - 1]]) THEN UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC,
          SIMP_TAC []]],
        REWRITE_TAC [SUM_CONST_NUMSEG, SUB_0] THEN
        SUBGOAL_THEN ([[N - 1 + 1 = N]]) SUBST1_TAC THENL
        [UNDISCH_TAC ([[1 <= N]]) THEN ARITH_TAC, ALL_TAC] THEN
        MATCH_MP_TAC h23 THEN
        UNDISCH_TAC ([[~(&N = &0)]]) THEN UNDISCH_TAC ([[~(d = &0)]]) THEN
        CONV_TAC rf]])
  : ExceptT String IO thm).run
#eval BUFFON_GENERAL_CORE_BOUND

/- ===================================================================== -/
/- BUFFON_GENERAL_BRIDGE: crossing probability = integral formula        -/
/- (epsilon-delta from core bound, no l <= d hypothesis)                 -/
/- ===================================================================== -/

#eval phrase 31
def BUFFON_GENERAL_BRIDGE : thm := keep "BUFFON_GENERAL_BRIDGE" fun _ => (do
  let h2 ← rr (← ExceptT.mk [[&0 <= x ==> x < &0 ==> F]])
  let h1 ← ar (← ExceptT.mk [[1 <= N <=> ~(N = 0)]])
  prove ([[!p:A prob_space X Theta l d.
      &0 < l /\ &0 < d /\
      uniform_rv p X (&0) (d / &2) /\
      uniform_rv p Theta (&0) pi /\
      indep_rv p X Theta
      ==> prob p {x | x IN prob_carrier p /\ X x <= (l / &2) * sin(Theta x)} =
          (&2 / (d * pi)) *
          real_integral (real_interval [&0, pi])
            (\t. min (d / &2) (l / &2 * sin t))]])
   (REPEAT STRIP_TAC THEN
     MATCH_MP_TAC REAL_EQ_EPSILON THEN
     X_GEN_TAC ([[e:real]]) THEN DISCH_TAC THEN
     SUBGOAL_THEN ([[&0 < pi]]) ASSUME_TAC THENL [REWRITE_TAC [PI_POS], ALL_TAC] THEN
     SUBGOAL_THEN ([[&0 < d * pi]]) ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_LT_MUL], ALL_TAC] THEN
     SUBGOAL_THEN ([[~(d = &0)]]) ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     SUBGOAL_THEN ([[~(pi = &0)]]) ASSUME_TAC THENL
     [MP_TAC PI_POS THEN REAL_ARITH_TAC2, ALL_TAC] THEN
     SUBGOAL_THEN ([[~(d * pi = &0)]]) ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_ENTIRE], ALL_TAC] THEN
     MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[X:A->real]]), ([[Theta:A->real]]),
                     ([[l:real]]), ([[d:real]])] BUFFON_GENERAL_CORE_BOUND) THEN
     ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
     MP_TAC (← HolLight.SPEC ([[l * pi / (d * e)]]) REAL_ARCH_LT) THEN
     DISCH_THEN (X_CHOOSE_TAC ([[N:num]])) THEN
     SUBGOAL_THEN ([[1 <= N]]) ASSUME_TAC THENL
     [REWRITE_TAC [h1] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC ([[l * pi / (d * e) < &0]]) THEN
      MATCH_MP_TAC h2 THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
      [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [real_div] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC2, ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV THEN
      ASM_SIMP_TAC [REAL_LT_IMP_LE, REAL_LT_MUL],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[&0 < &N]]) ASSUME_TAC THENL
     [UNDISCH_TAC ([[1 <= N]]) THEN REWRITE_TAC [REAL_OF_NUM_LT] THEN ARITH_TAC,
      ALL_TAC] THEN
     SUBGOAL_THEN ([[&0 < d * &N]]) ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_LT_MUL], ALL_TAC] THEN
     MATCH_MP_TAC REAL_LET_TRANS THEN
     EXISTS_TAC ([[l * pi / (d * &N)]]) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o HolLight.SPEC ([[N:num]])) THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[&0 < d * e]]) ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_LT_MUL], ALL_TAC] THEN
     SUBGOAL_THEN ([[l * pi / (d * &N) = (l * pi) / (d * &N)]]) SUBST1_TAC THENL
     [REWRITE_TAC [real_div, REAL_MUL_ASSOC], ALL_TAC] THEN
     ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN
     SUBGOAL_THEN ([[(l * pi) / (d * e) < &N]]) MP_TAC THENL
     [UNDISCH_TAC ([[l * pi / (d * e) < &N]]) THEN
      REWRITE_TAC [real_div, REAL_MUL_ASSOC], ALL_TAC] THEN
     ASM_SIMP_TAC [REAL_LT_LDIV_EQ] THEN
     REWRITE_TAC [REAL_MUL_AC])
  : ExceptT String IO thm).run
#eval BUFFON_GENERAL_BRIDGE

/- ===================================================================== -/
/- BUFFON_GENERAL: unified integral form (commuted coefficient)          -/
/- ===================================================================== -/

#eval phrase 32
def BUFFON_GENERAL : thm := keep "BUFFON_GENERAL" fun _ => (do
  prove ([[!p:A prob_space X Theta l d.
      &0 < l /\ &0 < d /\
      uniform_rv p X (&0) (d / &2) /\
      uniform_rv p Theta (&0) pi /\
      indep_rv p X Theta
      ==> prob p {x | x IN prob_carrier p /\ X x <= (l / &2) * sin(Theta x)} =
          (&2 / (pi * d)) *
          real_integral (real_interval [&0, pi])
            (\t. min (d / &2) (l / &2 * sin t))]])
   (REPEAT STRIP_TAC THEN
     MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[X:A->real]]), ([[Theta:A->real]]),
                     ([[l:real]]), ([[d:real]])] BUFFON_GENERAL_BRIDGE) THEN
     ASM_REWRITE_TAC [] THEN
     DISCH_THEN SUBST1_TAC THEN
     REWRITE_TAC [REAL_MUL_AC])
  : ExceptT String IO thm).run
#eval BUFFON_GENERAL

/- ===================================================================== -/
/- Short needle integral: when l <= d, min(d/2, l/2*sin t) = l/2*sin t  -/
/- ===================================================================== -/

#eval phrase 33
def MIN_SIN_INTEGRAL_SHORT : thm := keep "MIN_SIN_INTEGRAL_SHORT" fun _ => (do
  prove ([[!l d. &0 < l /\ &0 < d /\ l <= d
      ==> real_integral (real_interval [&0, pi])
            (\t. min (d / &2) (l / &2 * sin t)) = l]])
   (REPEAT STRIP_TAC THEN
     SUBGOAL_THEN ([[!t. t IN real_interval [&0, pi]
       ==> min (d / &2) (l / &2 * sin t) = l / &2 * sin t]]) ASSUME_TAC THENL
     [X_GEN_TAC ([[t:real]]) THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      REWRITE_TAC [real_min] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
      SUBGOAL_THEN ([[l / &2 * sin t <= d / &2]]) MP_TAC THENL
      [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC ([[l / &2 * &1]]) THEN
       CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
        [ASM_REAL_ARITH_TAC, MP_TAC (← HolLight.SPEC ([[t:real]]) SIN_BOUNDS) THEN REAL_ARITH_TAC2],
        ASM_REAL_ARITH_TAC],
       ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[real_integral (real_interval [&0, pi])
        (\t. min (d / &2) (l / &2 * sin t)) =
      real_integral (real_interval [&0, pi])
        (\t. l / &2 * sin t)]]) SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SIMP_TAC [], ALL_TAC] THEN
     MP_TAC (← HolLight.SPEC ([[l / &2]]) HAS_REAL_INTEGRAL_CMUL_SIN_0_PI) THEN
     DISCH_THEN (SUBST1_TAC o HolLight.MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
     ASM_REAL_ARITH_TAC)
  : ExceptT String IO thm).run
#eval MIN_SIN_INTEGRAL_SHORT

/- ===================================================================== -/
/- BUFFON_SHORT: re-derive the short needle formula from general         -/
/- ===================================================================== -/

#eval phrase 34
def BUFFON_SHORT : thm := keep "BUFFON_SHORT" fun _ => (do
  prove ([[!p:A prob_space X Theta l d.
      &0 < l /\ l <= d /\ &0 < d /\
      uniform_rv p X (&0) (d / &2) /\
      uniform_rv p Theta (&0) pi /\
      indep_rv p X Theta
      ==> prob p {x | x IN prob_carrier p /\ X x <= (l / &2) * sin(Theta x)} =
          (&2 * l) / (pi * d)]])
   (REPEAT STRIP_TAC THEN
     MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[X:A->real]]), ([[Theta:A->real]]),
                     ([[l:real]]), ([[d:real]])] BUFFON_GENERAL) THEN
     ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
     MP_TAC (← HolLight.SPECL [([[l:real]]), ([[d:real]])] MIN_SIN_INTEGRAL_SHORT) THEN
     ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
     SUBGOAL_THEN ([[~(d = &0) /\ ~(pi = &0)]]) STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
      [ASM_REAL_ARITH_TAC, MP_TAC PI_POS THEN REAL_ARITH_TAC2],
      ALL_TAC] THEN
     CONV_TAC rf)
  : ExceptT String IO thm).run
#eval BUFFON_SHORT

/- ===================================================================== -/
/- Long needle integral evaluation: when d <= l,                         -/
/-   integral_0^pi min(d/2, l/2 * sin t) dt                             -/
/-     = l - sqrt(l^2 - d^2) + d * acs(d/l)                             -/
/- ===================================================================== -/
/- Helper: sin(pi - x) = sin(x) -/

#eval phrase 35
def SIN_PI_SUB : thm := keep "SIN_PI_SUB" fun _ => (do
  prove ([[!x. sin(pi - x) = sin(x)]])
   (GEN_TAC THEN REWRITE_TAC [SIN_SUB, SIN_PI, COS_PI] THEN REAL_ARITH_TAC2)
  : ExceptT String IO thm).run
#eval SIN_PI_SUB

/- Helper: cos(pi - x) = --(cos x) -/

#eval phrase 36
def COS_PI_SUB : thm := keep "COS_PI_SUB" fun _ => (do
  prove ([[!x. cos(pi - x) = --(cos(x))]])
   (GEN_TAC THEN REWRITE_TAC [COS_SUB, COS_PI, SIN_PI] THEN REAL_ARITH_TAC2)
  : ExceptT String IO thm).run
#eval COS_PI_SUB

/- Helper: integral of sin over [a,b] = cos(a) - cos(b) via FTC -/

#eval phrase 37
def HAS_REAL_INTEGRAL_SIN : thm := keep "HAS_REAL_INTEGRAL_SIN" fun _ => (do
  prove ([[!a b. a <= b
     ==> (sin has_real_integral (cos(a) - cos(b))) (real_interval [a, b])]])
   (REPEAT STRIP_TAC THEN
     SUBGOAL_THEN ([[cos a - cos b = (--(cos b)) - (--(cos a))]]) SUBST1_TAC THENL
     [REAL_ARITH_TAC2, ALL_TAC] THEN
     MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
     ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
     MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
     MP_TAC (← HolLight.SPEC ([[x:real]]) HAS_REAL_DERIVATIVE_COS) THEN
     DISCH_THEN (MP_TAC o HolLight.MATCH_MP HAS_REAL_DERIVATIVE_NEG) THEN
     REWRITE_TAC [REAL_NEG_NEG])
  : ExceptT String IO thm).run
#eval HAS_REAL_INTEGRAL_SIN

/- Helper: integral of c*sin over [a,b] = c*(cos(a) - cos(b)) -/

#eval phrase 38
def HAS_REAL_INTEGRAL_CMUL_SIN : thm := keep "HAS_REAL_INTEGRAL_CMUL_SIN" fun _ => (do
  prove ([[!c a b. a <= b
     ==> ((\t. c * sin t) has_real_integral (c * (cos a - cos b)))
          (real_interval [a, b])]])
   (REPEAT STRIP_TAC THEN
     MP_TAC (← HolLight.SPECL [([[a:real]]), ([[b:real]])] HAS_REAL_INTEGRAL_SIN) THEN
     ASM_REWRITE_TAC [] THEN
     DISCH_THEN (MP_TAC o HolLight.SPEC ([[c:real]]) o HolLight.MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
     REWRITE_TAC [])
  : ExceptT String IO thm).run
#eval HAS_REAL_INTEGRAL_CMUL_SIN

#eval phrase 39
def MIN_SIN_INTEGRAL_LONG : thm := keep "MIN_SIN_INTEGRAL_LONG" fun _ => (do
  let h1 ← tt (← ExceptT.mk [[p ==> ~p ==> q]])
  prove ([[!l d. &0 < l /\ &0 < d /\ d <= l
      ==> real_integral (real_interval [&0, pi])
            (\t. min (d / &2) (l / &2 * sin t)) =
          l - sqrt(l pow 2 - d pow 2) + d * acs(d / l)]])
   (REPEAT STRIP_TAC THEN
     SUBGOAL_THEN ([[&0 < pi]]) ASSUME_TAC THENL [REWRITE_TAC [PI_POS], ALL_TAC] THEN
     SUBGOAL_THEN ([[~(l = &0)]]) ASSUME_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     ABBREV_TAC ([[alpha = asn(d / l)]]) THEN
     SUBGOAL_THEN ([[&0 < d / l /\ d / l <= &1]]) STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_LT_DIV, REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
     SUBGOAL_THEN ([[-- &1 <= d / l /\ d / l <= &1]]) STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
     SUBGOAL_THEN ([[sin(alpha) = d / l]]) ASSUME_TAC THENL
     [EXPAND_TAC "alpha" THEN ASM_SIMP_TAC [SIN_ASN], ALL_TAC] THEN
     SUBGOAL_THEN ([[cos(alpha) = sqrt(&1 - (d / l) pow 2)]]) ASSUME_TAC THENL
     [EXPAND_TAC "alpha" THEN ASM_SIMP_TAC [COS_ASN], ALL_TAC] THEN
     SUBGOAL_THEN ([[--(pi / &2) <= alpha /\ alpha <= pi / &2]]) STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "alpha" THEN ASM_SIMP_TAC [ASN_BOUNDS], ALL_TAC] THEN
     SUBGOAL_THEN ([[&0 <= alpha]]) ASSUME_TAC THENL
     [REWRITE_TAC [(← HolLight.GSYM REAL_NOT_LT)] THEN DISCH_TAC THEN
      SUBGOAL_THEN ([[sin alpha <= sin (&0)]]) MP_TAC THENL
      [MATCH_MP_TAC SIN_MONO_LE THEN
       UNDISCH_TAC ([[alpha < &0]]) THEN
       UNDISCH_TAC ([[--(pi / &2) <= alpha]]) THEN
       MP_TAC PI_POS THEN REAL_ARITH_TAC2,
       ASM_REWRITE_TAC [SIN_0] THEN
       UNDISCH_TAC ([[&0 < d / l]]) THEN REAL_ARITH_TAC2],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[alpha <= pi]]) ASSUME_TAC THENL
     [UNDISCH_TAC ([[alpha <= pi / &2]]) THEN
      UNDISCH_TAC ([[&0 < pi]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
     SUBGOAL_THEN ([[pi - alpha <= pi]]) ASSUME_TAC THENL
     [UNDISCH_TAC ([[&0 <= alpha]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
     SUBGOAL_THEN ([[alpha <= pi - alpha]]) ASSUME_TAC THENL
     [UNDISCH_TAC ([[alpha <= pi / &2]]) THEN
      UNDISCH_TAC ([[&0 < pi]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
     SUBGOAL_THEN ([[&0 <= pi - alpha]]) ASSUME_TAC THENL
     [UNDISCH_TAC ([[alpha <= pi]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
     SUBGOAL_THEN ([[(\t. min (d / &2) (l / &2 * sin t))
     real_integrable_on real_interval [&0, pi] ]]) ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MIN THEN CONJ_TAC THENL
      [REWRITE_TAC [REAL_CONTINUOUS_ON_CONST], ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
      REWRITE_TAC [REAL_CONTINUOUS_ON_SIN],
      ALL_TAC] THEN
     MP_TAC (← HolLight.ISPECL [([[\t. min (d / &2) (l / &2 * sin t)]]),
                     ([[&0]]), ([[pi]]), ([[alpha:real]])] REAL_INTEGRAL_COMBINE) THEN
     ANTS_TAC THENL
     [CONJ_TAC THENL
      [UNDISCH_TAC ([[&0 <= alpha]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
      CONJ_TAC THENL
      [UNDISCH_TAC ([[alpha <= pi]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
      ASM_REWRITE_TAC [],
      ALL_TAC] THEN DISCH_THEN (ASSUME_TAC o HolLight.SYM) THEN
     MP_TAC (← HolLight.ISPECL [([[\t. min (d / &2) (l / &2 * sin t)]]),
                     ([[alpha:real]]), ([[pi]]), ([[pi - alpha]])] REAL_INTEGRAL_COMBINE) THEN
     ANTS_TAC THENL
     [CONJ_TAC THENL
      [UNDISCH_TAC ([[alpha <= pi - alpha]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
      CONJ_TAC THENL
      [UNDISCH_TAC ([[pi - alpha <= pi]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
      MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [([[&0]]), ([[pi]])] THEN
      ASM_REWRITE_TAC [SUBSET_REAL_INTERVAL] THEN
      UNDISCH_TAC ([[&0 <= alpha]]) THEN UNDISCH_TAC ([[pi - alpha <= pi]]) THEN
      REAL_ARITH_TAC2,
      ALL_TAC] THEN DISCH_THEN (ASSUME_TAC o HolLight.SYM) THEN
     SUBGOAL_THEN ([[real_integral (real_interval [&0, alpha])
        (\t. min (d / &2) (l / &2 * sin t)) =
      real_integral (real_interval [&0, alpha])
        (\t. l / &2 * sin t)]]) ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      X_GEN_TAC ([[t:real]]) THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      REWRITE_TAC [real_min] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN
      SUBGOAL_THEN ([[l / &2 * sin t <= d / &2]]) MP_TAC THENL
      [SUBGOAL_THEN ([[sin t <= sin alpha]]) MP_TAC THENL
       [MATCH_MP_TAC SIN_MONO_LE THEN
        UNDISCH_TAC ([[&0 <= t]]) THEN UNDISCH_TAC ([[t <= alpha]]) THEN
        UNDISCH_TAC ([[alpha <= pi / &2]]) THEN
        MP_TAC PI_POS THEN REAL_ARITH_TAC2, ALL_TAC] THEN
       ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
       SUBGOAL_THEN ([[l / &2 * (d / l) = d / &2]]) (SUBST1_TAC o HolLight.GSYM) THENL
       [UNDISCH_TAC ([[~(l = &0)]]) THEN CONV_TAC rf, ALL_TAC] THEN
       MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC ([[&0 < l]]) THEN REAL_ARITH_TAC2,
        FIRST_ASSUM ACCEPT_TAC],
       UNDISCH_TAC ([[d / &2 <= l / &2 * sin t]]) THEN REAL_ARITH_TAC2],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[real_integral (real_interval [alpha, pi - alpha])
        (\t. min (d / &2) (l / &2 * sin t)) =
      real_integral (real_interval [alpha, pi - alpha])
        (\t. d / &2)]]) ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      X_GEN_TAC ([[t:real]]) THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      REWRITE_TAC [real_min] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN
      UNDISCH_TAC ([[~(d / &2 <= l / &2 * sin t)]]) THEN
      MATCH_MP_TAC h1 THEN
      SUBGOAL_THEN ([[sin alpha <= sin t]]) MP_TAC THENL
      [SUBGOAL_THEN ([[t <= pi - alpha ==> sin alpha <= sin t]]) MP_TAC THENL
       [DISCH_TAC THEN
        DISJ_CASES_TAC (← HolLight.SPECL [([[t:real]]), ([[pi / &2]])] REAL_LE_TOTAL) THENL
        [MATCH_MP_TAC SIN_MONO_LE THEN
         UNDISCH_TAC ([[&0 <= alpha]]) THEN UNDISCH_TAC ([[alpha <= t]]) THEN
         UNDISCH_TAC ([[t <= pi / &2]]) THEN
         MP_TAC PI_POS THEN REAL_ARITH_TAC2,
         SUBGOAL_THEN ([[sin alpha <= sin(pi - t)]]) MP_TAC THENL
         [MATCH_MP_TAC SIN_MONO_LE THEN
          UNDISCH_TAC ([[&0 <= alpha]]) THEN UNDISCH_TAC ([[t <= pi - alpha]]) THEN
          UNDISCH_TAC ([[pi / &2 <= t]]) THEN
          MP_TAC PI_POS THEN REAL_ARITH_TAC2, ALL_TAC] THEN
         REWRITE_TAC [SIN_PI_SUB] THEN REAL_ARITH_TAC2],
        ASM_REWRITE_TAC []],
       ALL_TAC] THEN
      ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
      SUBGOAL_THEN ([[d / &2 = l / &2 * (d / l)]]) SUBST1_TAC THENL
      [UNDISCH_TAC ([[~(l = &0)]]) THEN CONV_TAC rf, ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
      [UNDISCH_TAC ([[&0 < l]]) THEN REAL_ARITH_TAC2,
       FIRST_ASSUM ACCEPT_TAC],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[real_integral (real_interval [pi - alpha, pi])
        (\t. min (d / &2) (l / &2 * sin t)) =
      real_integral (real_interval [pi - alpha, pi])
        (\t. l / &2 * sin t)]]) ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
      X_GEN_TAC ([[t:real]]) THEN REWRITE_TAC [IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      REWRITE_TAC [real_min] THEN COND_CASES_TAC THEN REWRITE_TAC [] THEN
      SUBGOAL_THEN ([[l / &2 * sin t <= d / &2]]) MP_TAC THENL
      [SUBGOAL_THEN ([[sin t <= sin alpha]]) MP_TAC THENL
       [SUBGOAL_THEN ([[sin(pi - t) <= sin alpha]]) MP_TAC THENL
        [MATCH_MP_TAC SIN_MONO_LE THEN
         UNDISCH_TAC ([[pi - alpha <= t]]) THEN UNDISCH_TAC ([[t <= pi]]) THEN
         UNDISCH_TAC ([[alpha <= pi / &2]]) THEN
         MP_TAC PI_POS THEN REAL_ARITH_TAC2, ALL_TAC] THEN
        REWRITE_TAC [SIN_PI_SUB],
        ALL_TAC] THEN
       ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
       SUBGOAL_THEN ([[l / &2 * (d / l) = d / &2]]) (SUBST1_TAC o HolLight.GSYM) THENL
       [UNDISCH_TAC ([[~(l = &0)]]) THEN CONV_TAC rf, ALL_TAC] THEN
       MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [UNDISCH_TAC ([[&0 < l]]) THEN REAL_ARITH_TAC2,
        FIRST_ASSUM ACCEPT_TAC],
       UNDISCH_TAC ([[d / &2 <= l / &2 * sin t]]) THEN REAL_ARITH_TAC2],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[real_integral (real_interval [&0, alpha])
        (\t. l / &2 * sin t) = l / &2 * (&1 - cos alpha)]]) ASSUME_TAC THENL
     [MP_TAC (← HolLight.SPECL [([[l / &2]]), ([[&0]]), ([[alpha:real]])] HAS_REAL_INTEGRAL_CMUL_SIN) THEN
      ANTS_TAC THENL [UNDISCH_TAC ([[&0 <= alpha]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
      REWRITE_TAC [COS_0] THEN
      DISCH_THEN (SUBST1_TAC o HolLight.MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      REWRITE_TAC [],
      ALL_TAC] THEN
     SUBGOAL_THEN ([[real_integral (real_interval [alpha, pi - alpha])
        (\t. d / &2) = d / &2 * (pi - &2 * alpha)]]) ASSUME_TAC THENL
     [MP_TAC (← HolLight.SPECL [([[alpha:real]]), ([[pi - alpha]]), ([[d / &2]])] HAS_REAL_INTEGRAL_CONST) THEN
      ANTS_TAC THENL
      [UNDISCH_TAC ([[alpha <= pi - alpha]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
      DISCH_THEN (SUBST1_TAC o HolLight.MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      REAL_ARITH_TAC2,
      ALL_TAC] THEN
     SUBGOAL_THEN ([[real_integral (real_interval [pi - alpha, pi])
        (\t. l / &2 * sin t) = l / &2 * (&1 - cos alpha)]]) ASSUME_TAC THENL
     [MP_TAC (← HolLight.SPECL [([[l / &2]]), ([[pi - alpha]]), ([[pi]])] HAS_REAL_INTEGRAL_CMUL_SIN) THEN
      ANTS_TAC THENL
      [UNDISCH_TAC ([[pi - alpha <= pi]]) THEN REAL_ARITH_TAC2, ALL_TAC] THEN
      REWRITE_TAC [COS_PI_SUB, COS_PI] THEN
      DISCH_THEN (SUBST1_TAC o HolLight.MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
      REAL_ARITH_TAC2,
      ALL_TAC] THEN
     ASM_REWRITE_TAC [] THEN
     SUBGOAL_THEN ([[pi - &2 * alpha = &2 * acs(d / l)]]) ASSUME_TAC THENL
     [EXPAND_TAC "alpha" THEN
      MP_TAC (← HolLight.SPEC ([[d / l]]) ASN_PLUS_ACS) THEN
      ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC2,
      ALL_TAC] THEN
     ASM_REWRITE_TAC [] THEN
     SUBGOAL_THEN ([[sqrt(&1 - (d / l) pow 2) = sqrt(l pow 2 - d pow 2) / l]]) ASSUME_TAC THENL
     [SUBGOAL_THEN ([[&1 - (d / l) pow 2 = (l pow 2 - d pow 2) / l pow 2]]) SUBST1_TAC THENL
      [UNDISCH_TAC ([[~(l = &0)]]) THEN CONV_TAC rf, ALL_TAC] THEN
      ASM_SIMP_TAC [SQRT_DIV, REAL_POW_LE, REAL_LT_IMP_LE] THEN
      ASM_SIMP_TAC [POW_2_SQRT, REAL_LT_IMP_LE],
      ALL_TAC] THEN
     ASM_REWRITE_TAC [] THEN
     UNDISCH_TAC ([[~(l = &0)]]) THEN CONV_TAC rf)
  : ExceptT String IO thm).run
#eval MIN_SIN_INTEGRAL_LONG

/- ===================================================================== -/
/- BUFFON_LONG: long needle formula from general                         -/
/- ===================================================================== -/

#eval phrase 40
def BUFFON_LONG : thm := keep "BUFFON_LONG" fun _ => (do
  prove ([[!p:A prob_space X Theta l d.
      &0 < l /\ &0 < d /\ d <= l /\
      uniform_rv p X (&0) (d / &2) /\
      uniform_rv p Theta (&0) pi /\
      indep_rv p X Theta
      ==> prob p {x | x IN prob_carrier p /\ X x <= (l / &2) * sin(Theta x)} =
          (&2 / (pi * d)) *
          (l - sqrt(l pow 2 - d pow 2) + d * acs(d / l))]])
   (REPEAT STRIP_TAC THEN
     MP_TAC (← HolLight.ISPECL [([[p:A prob_space]]), ([[X:A->real]]), ([[Theta:A->real]]),
                     ([[l:real]]), ([[d:real]])] BUFFON_GENERAL) THEN
     ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
     MP_TAC (← HolLight.SPECL [([[l:real]]), ([[d:real]])] MIN_SIN_INTEGRAL_LONG) THEN
     ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
     REWRITE_TAC [])
  : ExceptT String IO thm).run
#eval BUFFON_LONG

end Hol100.Buffon

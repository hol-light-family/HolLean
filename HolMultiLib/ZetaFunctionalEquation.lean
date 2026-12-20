/- ========================================================================= -/
/- The functional equations of the Riemann zeta function and of Dirichlet    -/
/- L-functions (even and odd characters) via Hecke's lemma and theta series, -/
/- values at negative integers and even positive integers, and the Riemann   -/
/- xi function.  (zeta_functional_equation.ml)                               -/
/- ========================================================================= -/
/- File: HolMultiLib/ZetaFunctionalEquation.lean

  Original (c) Copyright, John Harrison (see zeta_functional_equation.ml).
  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Multivariate/zeta_functional_equation.ml`, in
  the style of HolMultiLib/Zeta.lean: pure, the proofs translated by hand, one
  `let` per OCaml `let`, in file order.  The load-time effects are at their
  file positions.  What the file uses from earlier files (zeta.ml, mellin.ml,
  poisson_summation.ml) is passed in `ZetaFunctionalEquationDeps`.
  SessionMultiLib/ZetaFunctionalEquation.lean supplies it.
-/

import HolMultiLib.Zeta
import HolMultiLib.Mellin
import HolMultiLib.PoissonSummation

open HolCore HolCore.Lib
open HolCore.Kernel hiding ASSUME INST
open HolCore.Equal (ioconv lhs rhs lhand)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal)
open HolLight HolLight.Syntax

namespace HolMultiLib.ZetaFunctionalEquation

/- The theorems zeta_functional_equation.ml uses that the deps chain does
   not carry, grouped by the file that proves them. -/

structure QPathsThms where
  (CONNECTED_OPEN_DIFF_COUNTABLE : thm)
  deriving Inhabited

structure QVectorsThms where
  (VSUM_INJECTION VSUM_SWAP_NUMSEG : thm)
  deriving Inhabited

structure QTopologyThms where
  (SERIES_VSUM_FINITE : thm)
  deriving Inhabited


structure ZetaFunctionalEquationDeps where
  zt : HolMultiLib.Zeta.ZetaDeps
  zta : HolMultiLib.Zeta.ZTA
  ztb : HolMultiLib.Zeta.ZTB
  ztc : HolMultiLib.Zeta.ZTC
  ztd : HolMultiLib.Zeta.ZTD
  zte : HolMultiLib.Zeta.ZTE
  ztf : HolMultiLib.Zeta.ZTF
  mn : HolMultiLib.Mellin.MellinDeps
  mna : HolMultiLib.Mellin.MNA
  mnb : HolMultiLib.Mellin.MNB
  mnc : HolMultiLib.Mellin.MNC
  mnd : HolMultiLib.Mellin.MND
  mne : HolMultiLib.Mellin.MNE
  mnf : HolMultiLib.Mellin.MNF
  mng : HolMultiLib.Mellin.MNG
  po : HolMultiLib.PoissonSummation.PoissonSummationDeps
  poa : HolMultiLib.PoissonSummation.POA
  pob : HolMultiLib.PoissonSummation.POB
  poc : HolMultiLib.PoissonSummation.POC
  -- theorems
  qpaths : QPathsThms
  qvectors : QVectorsThms
  qtopology : QTopologyThms

/- ------------------------------------------------------------------------- -/
/- prioritize_complex(); from the two Mellin identities of Hecke's lemma to  -/
/- a functional equation; pairing the residue classes r and q - r;           -/
/- exponential series with the exponents pi n^2 / q.                         -/
/- (zeta_functional_equation.ml 1-458)                                       -/
/- ------------------------------------------------------------------------- -/

structure ZFA where
  -- @@FIELDS
  HECKE_FUNCTIONAL_EQUATION : thm
  SERIES_RESIDUE_REFLECTION : thm
  REAL_SUMMABLE_QUADRATIC_EXPONENTS : thm
  SUMMABLE_QUADRATIC_EXP_SERIES : thm
  QUADRATIC_EXPONENT_CPOW : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZFA [HolBase] (D : ZetaFunctionalEquationDeps) :
    ExceptT String IO ZFA := do
  -- @@SCOPE BEGIN
  let { PERIODIC_OFFSET_MULT, VSUM_RESIDUE_CLASSES, .. } := D.ztc
  let { REAL_SUMMABLE_EXP_SERIES, SUMMABLE_EXP_SERIES, .. } := D.mna
  let { CONNECTED_OPEN_DIFF_COUNTABLE, .. } := D.qpaths
  let { VSUM_INJECTION, VSUM_SWAP_NUMSEG, .. } := D.qvectors
  let { HOLOMORPHIC_ON_CGAMMA, OPEN_CGAMMA_DOMAIN, .. } := D.zt.gmc
  let { LT_ADD_RCANCEL, LT_MULT_RCANCEL, .. } := D.zt.qsession
  let { SERIES_DIFFS, .. } := D.mn.qtopology
  let { ANALYTIC_CONTINUATION, .. } := D.zt.gm.kybc
  let { REAL_SUMMABLE_LMUL, .. } := D.zt.fs.rzd
  let { REAL_SUMMABLE_COMPARISON, REAL_SUMMABLE_ZETA, .. } := D.zt.fs.rze
  let { SERIES_0, SERIES_ADD, .. } := D.zt.fs.qtopology
  let { INTERIOR_LIMIT_POINT, .. } := D.zt.gm.ky.qtopology
  let { PI_POS, PI_POS_LE, .. } := D.zt.fs.ra.tse
  let { CPOW_MUL_REAL, .. } := D.zt.fs.ra.tso
  let { RPOW_DIV, RPOW_MUL, RPOW_POS_LT, RPOW_POW, RPOW_RPOW, RPOW_SUB,
        .. } := D.zt.fs.ra.tsab
  let { CPOW_CX_INV, CPOW_CX_POW_2, .. } := D.zt.fs.ra.tsag
  let { OPEN_HALFSPACE_RE_GT, .. } := D.zt.fs.ra.ts.kna
  let { LIM_NULL_COMPLEX_LMUL, .. } := D.zt.fs.ra.ts.knb
  let { SERIES_COMPLEX_LMUL, .. } := D.zt.fs.ra.ts.knc
  let { HOLOMORPHIC_ON_SUBSET, .. } := D.zt.fs.ra.ts.kne
  let { HOLOMORPHIC_ON_COMPOSE_GEN, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_DIV,
        HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_SUB, .. } := D.zt.fs.ra.ts.knh
  let { VSUM_CLAUSES_RIGHT, .. } := D.zt.fs.ra.ts.qvectors
  let { IN_FROM, .. } := D.zt.fs.ra.ts.qmisc
  let { prioritize_complex, .. } := D.zt.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_LDISTRIB, COMPLEX_ADD_RID, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO,
        COMPLEX_SUB_0, COMPLEX_SUB_REFL, .. } := D.zt.fs.ra.ts.cn.cxb
  let { COMPLEX_VEC_0, CX_INJ, CX_MUL, RE_ADD, RE_CX, .. } := D.zt.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.zt.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_MUL, .. } := D.zt.fs.ra.ts.cn.cxe
  let { COMPLEX_NORM_GE_RE_IM, .. } := D.zt.fs.ra.ts.cn.cxg
  let { REAL_CX, .. } := D.zt.fs.ra.ts.cn.cxi
  let { SUMS_INFSUM, .. } := D.zt.fs.ra.ts.cn.qtopology
  let { NUM_COUNTABLE, .. } := D.zt.fs.ra.ts.cn.ms.qcard
  let { FROM_0, FROM_INTER_NUMSEG, .. } := D.zt.fs.ra.ts.cn.ms.qmisc
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_REAL_ARITH_TAC, MESON, MESON_TAC,
        REAL_ARITH_TAC, REAL_FIELD, SET_TAC, .. } := D.zt.fs.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, LE_0, SUB_0, SUB_REFL, .. } := D.zt.fs.ra.ts.cn.cx.cpx
  let { DE_MORGAN_THM, DIMINDEX_2, EQ_IMP, EXTENSION, FINITE_INSERT, FINITE_NUMSEG,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, GE, IMP_CONJ_ALT, IN_DIFF, INTER_UNIV,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_NUMSEG, IN_UNION, IN_UNIV, LE_1, LE_REFL,
        MULT_CLAUSES, REAL_ABS_REFL, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_DIV, REAL_LE_DIV, REAL_LE_DIV2_EQ, REAL_LE_MUL, REAL_LE_RMUL,
        REAL_LE_TRANS, REAL_LT_DIV, REAL_LT_IMP_LE, REAL_LT_MUL,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_AC, REAL_OF_NUM_LT, REAL_POS, REAL_POW_LE, REAL_POW_LT, SUBSET,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, real_gt, SUBSET_UNIV, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core6
  let { COUNTABLE_IMAGE, COUNTABLE_UNION, .. } := D.zt.fs.ra.ts.cn.cx.cvx.lib
  let { NORM_POS_LE, .. } := D.zt.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_ADD, VSUM_EQ, .. } := D.zt.fs.ra.ts.cn.cx.cvx.vec4
  let { FINITE_IMP_BOUNDED, .. } := D.zt.fs.ra.ts.cn.cx.cvx.top3
  let { INTERIOR_OPEN, LIM_SUBSEQUENCE, .. } := D.zt.fs.ra.ts.cn.cx.cvx.top4
  let { bounded, OPEN_UNIV, .. } := D.zt.fs.ra.ts.cn.cx.cvx.top5
  let { sums, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.qtopology2
  let { CONNECTED_UNIV, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.dg.qtopology1
  let { FINITE_IMP_CLOSED, OPEN_DIFF, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.dg.qtopology2
  let { FINITE_IMP_COUNTABLE, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.dg.pt.qcard
  -- @@SCOPE END

  prioritize_complex

  -- From the two Mellin identities of Hecke's lemma to a functional equation.

  let HECKE_FUNCTIONAL_EQUATION ← prove
   r"!X LA LB A B eps k K r.
        X holomorphic_on (:complex) /\ ~(eps = Cx(&0)) /\ FINITE K /\
        LA holomorphic_on ((:complex) DIFF K) /\
        LB holomorphic_on ((:complex) DIFF K) /\
        (!u. r < Re u
             ==> cgamma u * LA u = X u - A / u - eps * B / (Cx k - u)) /\
        (!u. r < Re u
             ==> cgamma u * LB u =
                 inv eps * (X(Cx k - u) - A / (Cx k - u)) - B / u)
        ==> !u. (!n. ~(u + Cx(&n) = Cx(&0))) /\
                (!n. ~(Cx k - u + Cx(&n) = Cx(&0))) /\
                ~(u IN K) /\ ~(Cx k - u IN K)
                ==> cgamma(Cx k - u) * LB(Cx k - u) =
                    inv eps * cgamma u * LA u"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    ABBREV_TAC
     (← q r"D = {z | !n. ~(z + Cx(&n) = Cx(&0))} DIFF (Cx k INSERT K)") THEN
    SUBGOAL_THEN (← q r"open(D:complex->bool) /\ connected D") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC [OPEN_CGAMMA_DOMAIN] THEN
        MATCH_MP_TAC FINITE_IMP_CLOSED THEN ASM_REWRITE_TAC [FINITE_INSERT],
        SUBGOAL_THEN
         (← q r"{z | !n. ~(z + Cx(&n) = Cx(&0))} DIFF (Cx k INSERT K) =
          (:complex) DIFF (IMAGE (\n. --Cx(&n)) (:num) UNION (Cx k INSERT K))")
        SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_DIFF, IN_UNION, IN_IMAGE, IN_UNIV,
                       IN_ELIM_THM] THEN
          GEN_TAC THEN
          REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"z + n = Cx(&0) <=> z = --n"))] THEN
          MESON_TAC [],
          MATCH_MP_TAC CONNECTED_OPEN_DIFF_COUNTABLE THEN
          REWRITE_TAC [DIMINDEX_2, LE_REFL, OPEN_UNIV, CONNECTED_UNIV] THEN
          REWRITE_TAC [COUNTABLE_UNION] THEN
          SIMP_TAC [COUNTABLE_IMAGE, NUM_COUNTABLE] THEN
          MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN
          ASM_REWRITE_TAC [FINITE_INSERT]]],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"?R. r <= R /\ k <= R /\ &0 <= R /\ !x:complex. x IN K ==> norm x <= R")
    STRIP_ASSUME_TAC THENL
     [FIRST_ASSUM (MP_TAC o MATCH_MP FINITE_IMP_BOUNDED) THEN
      REWRITE_TAC [bounded] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"M:real")) THEN
      EXISTS_TAC (← q r"abs r + abs k + abs M") THEN
      REPEAT (CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC]) THEN
      X_GEN_TAC (← q r"x:complex") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"x:complex")) THEN
      ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"{u | Re u > R} SUBSET (D:complex->bool)") ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN
      REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_DIFF, IN_INSERT, real_gt] THEN
      X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC (← q r"n:num") THEN DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
        REWRITE_TAC [RE_ADD, RE_CX] THEN MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN
        ASM_REAL_ARITH_TAC,
        REWRITE_TAC [DE_MORGAN_THM] THEN CONJ_TAC THENL
         [DISCH_TAC THEN UNDISCH_TAC (← q r"R < Re u") THEN
          ASM_REWRITE_TAC [RE_CX] THEN ASM_REAL_ARITH_TAC,
          DISCH_TAC THEN
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:complex")) THEN ASM_REWRITE_TAC [] THEN
          MP_TAC (← SPEC (← q r"u:complex") COMPLEX_NORM_GE_RE_IM) THEN
          ASM_REAL_ARITH_TAC]],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"(D:complex->bool) SUBSET {z | !n. ~(z + Cx(&n) = Cx(&0))} /\
                  D SUBSET (:complex) DIFF K /\
                  (!z. z IN D ==> ~(z = Cx(&0)) /\ ~(Cx k - z = Cx(&0)))")
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN REPEAT CONJ_TAC THENL
       [SET_TAC [], SET_TAC [], ALL_TAC] THEN
      REWRITE_TAC [IN_DIFF, IN_ELIM_THM, IN_INSERT, COMPLEX_SUB_0] THEN
      X_GEN_TAC (← q r"z:complex") THEN
      DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o SPEC (← q r"0")) MP_TAC) THEN
      REWRITE_TAC [COMPLEX_ADD_RID] THEN MESON_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!u. u IN D
          ==> cgamma u * LA u - (X u - A / u - eps * B / (Cx k - u)) = Cx(&0)")
    (LABEL_TAC "A") THENL
     [MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
      MAP_EVERY EXISTS_TAC [← q r"{u | Re u > R}", ← q r"Cx(R + &1)"] THEN
      ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
          ASM_SIMP_TAC [HOLOMORPHIC_ON_CGAMMA] THEN
          ASM_SMT_TAC [HOLOMORPHIC_ON_SUBSET],
          ALL_TAC] THEN
        REPEAT (MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC) THENL
         [ASM_SMT_TAC [HOLOMORPHIC_ON_SUBSET, SUBSET_UNIV],
          MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
          ASM_SIMP_TAC [HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID],
          MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
          REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
          ASM_SIMP_TAC [HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_SUB,
                        HOLOMORPHIC_ON_ID]],
        FIRST_X_ASSUM (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        REWRITE_TAC [IN_ELIM_THM, RE_CX] THEN REAL_ARITH_TAC,
        MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
        SIMP_TAC [INTERIOR_OPEN, OPEN_HALFSPACE_RE_GT] THEN
        REWRITE_TAC [IN_ELIM_THM, RE_CX] THEN REAL_ARITH_TAC,
        REWRITE_TAC [IN_ELIM_THM, real_gt, COMPLEX_SUB_0] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!u. u IN D
          ==> cgamma u * LB u -
              (inv eps * (X(Cx k - u) - A / (Cx k - u)) - B / u) = Cx(&0)")
    (LABEL_TAC "B") THENL
     [MATCH_MP_TAC ANALYTIC_CONTINUATION THEN
      MAP_EVERY EXISTS_TAC [← q r"{u | Re u > R}", ← q r"Cx(R + &1)"] THEN
      ASM_REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
          ASM_SIMP_TAC [HOLOMORPHIC_ON_CGAMMA] THEN
          ASM_SMT_TAC [HOLOMORPHIC_ON_SUBSET],
          ALL_TAC] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
          REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
          MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
           [MP_TAC (← ISPECL [← q r"\u:complex. Cx k - u", ← q r"X:complex->complex",
                              ← q r"D:complex->bool", ← q r"(:complex)"]
              HOLOMORPHIC_ON_COMPOSE_GEN) THEN
            ASM_SIMP_TAC [o_DEF, IN_UNIV, HOLOMORPHIC_ON_SUB,
                          HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID],
            MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
            ASM_SIMP_TAC [HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_SUB,
                          HOLOMORPHIC_ON_ID]],
          MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
          ASM_SIMP_TAC [HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID]],
        FIRST_X_ASSUM (MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
        REWRITE_TAC [IN_ELIM_THM, RE_CX] THEN REAL_ARITH_TAC,
        MATCH_MP_TAC INTERIOR_LIMIT_POINT THEN
        SIMP_TAC [INTERIOR_OPEN, OPEN_HALFSPACE_RE_GT] THEN
        REWRITE_TAC [IN_ELIM_THM, RE_CX] THEN REAL_ARITH_TAC,
        REWRITE_TAC [IN_ELIM_THM, real_gt, COMPLEX_SUB_0] THEN
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    X_GEN_TAC (← q r"u:complex") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(u = Cx(&0)) /\ ~(Cx k - u = Cx(&0))") STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC (← q r"!n. ~(u + Cx(&n) = Cx(&0))"),
        UNDISCH_TAC (← q r"!n. ~(Cx k - u + Cx(&n) = Cx(&0))")] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"0")) THEN REWRITE_TAC [COMPLEX_ADD_RID],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"(u:complex) IN D /\ (Cx k - u) IN D") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN
      ASM_REWRITE_TAC [IN_DIFF, IN_ELIM_THM, IN_INSERT] THEN
      REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx k - u = Cx k <=> u = Cx(&0)"))] THEN
      ASM_REWRITE_TAC [] THEN ASM_SMT_TAC [COMPLEX_SUB_REFL],
      ALL_TAC] THEN
    REMOVE_THEN "A" (MP_TAC o SPEC (← q r"u:complex")) THEN
    REMOVE_THEN "B" (MP_TAC o SPEC (← q r"Cx k - u")) THEN
    ASM_REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx k - (Cx k - u) = u")),
                     COMPLEX_SUB_0] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC (← q r"~(eps = Cx(&0))") THEN
    MAP_EVERY SPEC_TAC
     [(← q r"B / (Cx k - u)", ← q r"b:complex"), (← q r"A / u", ← q r"a:complex"),
      (← q r"(X:complex->complex) u", ← q r"x:complex")] THEN
    CONV_TAC COMPLEX_FIELD))

  -- Pairing the residue classes r and q - r.

  let SERIES_RESIDUE_REFLECTION ← prove
   r"!q (c:num->complex) (w:num->complex) sg.
        ~(q = 0) /\ (!n. c(n + q) = c n) /\
        (sg = Cx(&1) \/ sg = --Cx(&1)) /\
        (!n. n <= q ==> c(q - n) = sg * c n) /\
        summable (from 1) (\n. c n * w n) /\
        (w --> Cx(&0)) sequentially
        ==> ((\m. vsum(1..q)
                    (\r. c r * (w(r + m * q) + sg * w((q - r) + m * q))))
             sums (Cx(&2) * infsum (from 1) (\n. c n * w n) + c 0 * w 0))
            (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN
    REWRITE_TAC [← TAUT (← q r"a /\ b /\ c /\ d ==> e <=> a /\ b ==> c ==> d ==> e")] THEN
    STRIP_TAC THEN DISCH_THEN (LABEL_TAC "sg") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"sg * sg = Cx(&1)") ASSUME_TAC THENL
     [REMOVE_THEN "sg" (DISJ_CASES_THEN SUBST1_TAC) THEN
      CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"(c:num->complex) q = c 0") ASSUME_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0") o check (fun th =>
        match HolCore.Basics.dest_forall (concl th) with
        | .ok (_, t) => is_eq t
        | .error _ => false)) THEN REWRITE_TAC [ADD_CLAUSES],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!m. vsum(1..q)
            (\r. c r * (w(r + m * q) + sg * w((q - r) + m * q))) =
          Cx(&2) * vsum(1..q) (\r. c r * w(r + m * q)) +
          c q * (sg * w(m * q) - w(q + m * q))")
     (fun th => REWRITE_TAC [th])
    THENL
     [X_GEN_TAC (← q r"m:num") THEN
      REWRITE_TAC [COMPLEX_ADD_LDISTRIB] THEN
      SIMP_TAC [VSUM_ADD, FINITE_NUMSEG] THEN
      MATCH_MP_TAC (← ExceptT.mk (COMPLEX_RING
       (← q r"b = a + x ==> a + b = Cx(&2) * a + x"))) THEN
      ASM_SIMP_TAC [VSUM_CLAUSES_RIGHT, LE_1, ← ARITH_RULE (← q r"0 < q <=> ~(q = 0)"),
                    ← ARITH_RULE (← q r"1 <= q <=> ~(q = 0)")] THEN
      REWRITE_TAC [SUB_REFL, ADD_CLAUSES] THEN
      MATCH_MP_TAC (← ExceptT.mk (COMPLEX_RING
       (← q r"a = b ==> a + cq * sg * wm = (b + cq * wq) + cq * (sg * wm - wq)"))) THEN
      MP_TAC (← ISPECL
       [← q r"\r. (c:num->complex)(q - r) * sg * w(r + m * q)",
        ← q r"\r:num. q - r", ← q r"1..q-1"] VSUM_INJECTION) THEN
      REWRITE_TAC [FINITE_NUMSEG, IN_NUMSEG, o_DEF] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [ARITH_TAC, ALL_TAC] THEN
        REPEAT GEN_TAC THEN ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC (← MESON []
       (← q r"(a:complex) = a' /\ (b:complex) = b' ==> a' = b' ==> a = b")) THEN
      CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
      X_GEN_TAC (← q r"r:num") THEN REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN
      REWRITE_TAC [] THENL
       [AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC,
        SUBGOAL_THEN (← q r"(c:num->complex)(q - r) = sg * c r") SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC,
          UNDISCH_TAC (← q r"sg * sg = Cx(&1)") THEN CONV_TAC COMPLEX_RING]],
      ALL_TAC] THEN
    MATCH_MP_TAC SERIES_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
      REWRITE_TAC [sums, FROM_0, INTER_UNIV] THEN
      SUBGOAL_THEN
       (← q r"!n. vsum(0..n) (\m. vsum(1..q) (\r. c r * w(r + m * q))) =
            vsum(1..(n + 1) * q) (\n. c n * w n)")
       (fun th => REWRITE_TAC [th])
      THENL
       [GEN_TAC THEN REWRITE_TAC [VSUM_RESIDUE_CLASSES] THEN
        FIRST_ASSUM (fun th => tactic_of do pure (
          REWRITE_TAC [← MATCH_MP PERIODIC_OFFSET_MULT th])) THEN
        GEN_REWRITE_TAC LAND_CONV [VSUM_SWAP_NUMSEG] THEN REWRITE_TAC [],
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [← GSYM SUMS_INFSUM]) THEN
      REWRITE_TAC [sums, FROM_INTER_NUMSEG] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"\n. (n + 1) * q") o MATCH_MP
       (← REWRITE_RULE [IMP_CONJ_ALT] LIM_SUBSEQUENCE)) THEN
      REWRITE_TAC [o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC [LT_MULT_RCANCEL, LT_ADD_RCANCEL],
      ALL_TAC] THEN
    REMOVE_THEN "sg" (DISJ_CASES_THEN SUBST_ALL_TAC) THENL
     [REWRITE_TAC [COMPLEX_MUL_LID] THEN
      MP_TAC (← ISPECL [← q r"\m. (c:num->complex) q * w(m * q)", ← q r"0"]
        SERIES_DIFFS) THEN
      ASM_REWRITE_TAC [MULT_CLAUSES, COMPLEX_VEC_0] THEN ANTS_TAC THENL
       [MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL THEN
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"\m:num. m * q") o MATCH_MP
         (← REWRITE_RULE [IMP_CONJ_ALT] LIM_SUBSEQUENCE)) THEN
        REWRITE_TAC [o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC [LT_MULT_RCANCEL],
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
        AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN
        REWRITE_TAC [← ARITH_RULE (← q r"(m + 1) * q = q + m * q")] THEN
        CONV_TAC COMPLEX_RING],
      SUBGOAL_THEN (← q r"(c:num->complex) 0 = Cx(&0)") ASSUME_TAC THENL
       [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0")) THEN
        ASM_REWRITE_TAC [LE_0, SUB_0] THEN CONV_TAC COMPLEX_RING,
        ASM_REWRITE_TAC [COMPLEX_MUL_LZERO] THEN
        REWRITE_TAC [← GSYM COMPLEX_VEC_0, SERIES_0]]]))

  -- Exponential series with the exponents pi n^2 / q.

  let REAL_SUMMABLE_QUADRATIC_EXPONENTS ← prove
   r"!q (a:num->real^N) B j x.
        ~(q = 0) /\ (!n. 1 <= n ==> norm(a n) <= B * &n pow j) /\
        &j + &1 < &2 * x
        ==> real_summable (from 1)
              (\n. norm(a n) / (pi * &n pow 2 / &q) rpow x)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUMMABLE_COMPARISON THEN
    EXISTS_TAC
     (← q r"\n. (abs B * inv((pi / &q) rpow x)) * inv(&n rpow (&2 * x - &j))") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_LMUL THEN MATCH_MP_TAC REAL_SUMMABLE_ZETA THEN
      ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    EXISTS_TAC (← q r"1") THEN REWRITE_TAC [GE, IN_FROM] THEN X_GEN_TAC (← q r"n:num") THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 < &n /\ &0 < pi / &q") STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_LT_DIV, PI_POS, REAL_OF_NUM_LT, LE_1],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"(pi * &n pow 2 / &q) rpow x = (pi / &q) rpow x * &n rpow (&2 * x)")
    SUBST1_TAC THENL
     [REWRITE_TAC [RPOW_MUL, RPOW_DIV] THEN
      SUBGOAL_THEN (← q r"(&n pow 2) rpow x = &n rpow (&2 * x)") SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM RPOW_POW] THEN
        ASM_SIMP_TAC [RPOW_RPOW, REAL_LT_IMP_LE],
        REWRITE_TAC [real_div, REAL_MUL_AC]],
      ALL_TAC] THEN
    ASM_SIMP_TAC [RPOW_SUB, RPOW_POW] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num")) THEN ASM_REWRITE_TAC [] THEN
    MP_TAC (← ISPEC (← q r"(a:num->real^N) n") NORM_POS_LE) THEN
    SUBGOAL_THEN
     (← q r"&0 < (pi / &q) rpow x /\ &0 < &n rpow (&2 * x) /\ &0 < &n pow j")
    MP_TAC THENL
     [ASM_SIMP_TAC [RPOW_POS_LT, REAL_POW_LT], ALL_TAC] THEN
    SPEC_TAC (← q r"(pi / &q) rpow x", ← q r"A:real") THEN
    SPEC_TAC (← q r"&n rpow (&2 * x)", ← q r"N:real") THEN
    SPEC_TAC (← q r"&n pow j", ← q r"M:real") THEN
    SPEC_TAC (← q r"norm((a:num->real^N) n)", ← q r"z:real") THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"abs(z / (A * N)) = z / (A * N) /\
      (abs B * inv A) * inv(N / M) = (abs B * M) / (A * N)")
    (CONJUNCTS_THEN SUBST1_TAC) THENL
     [CONJ_TAC THENL
       [REWRITE_TAC [REAL_ABS_REFL] THEN MATCH_MP_TAC REAL_LE_DIV THEN
        ASM_SIMP_TAC [REAL_LE_MUL, REAL_LT_IMP_LE],
        MAP_EVERY UNDISCH_TAC [← q r"&0 < A", ← q r"&0 < N", ← q r"&0 < M"] THEN
        CONV_TAC REAL_FIELD],
      ALL_TAC] THEN
    ASM_SIMP_TAC [REAL_LE_DIV2_EQ, REAL_LT_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"B * M:real") THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REAL_ARITH_TAC))

  let SUMMABLE_QUADRATIC_EXP_SERIES ← prove
   r"!q (a:num->complex) B j t.
        ~(q = 0) /\ (!n. 1 <= n ==> norm(a n) <= B * &n pow j) /\ &0 < t
        ==> real_summable (from 1)
              (\n. norm(a n) * exp(--((pi * &n pow 2 / &q) * t))) /\
            summable (from 1)
              (\n. a n * cexp(--Cx((pi * &n pow 2 / &q) * t)))"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC (← TAUT (← q r"a /\ (a ==> b) ==> a /\ b")) THEN
    REWRITE_TAC [SUMMABLE_EXP_SERIES] THEN
    MATCH_MP_TAC REAL_SUMMABLE_EXP_SERIES THEN EXISTS_TAC (← q r"&j + &1") THEN
    ASM_REWRITE_TAC [IN_FROM] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
      REWRITE_TAC [PI_POS] THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_SIMP_TAC [REAL_POW_LT, REAL_OF_NUM_LT, LE_1],
      REAL_ARITH_TAC,
      MATCH_MP_TAC REAL_SUMMABLE_QUADRATIC_EXPONENTS THEN
      MAP_EVERY EXISTS_TAC [← q r"B:real", ← q r"j:num"] THEN ASM_REWRITE_TAC [] THEN
      REAL_ARITH_TAC]))

  let QUADRATIC_EXPONENT_CPOW ← prove
   r"!q n u. ~(q = 0) /\ 1 <= n
           ==> inv(Cx(pi * &n pow 2 / &q) cpow u) =
               Cx(&q / pi) cpow u * inv(Cx(&n) cpow (Cx(&2) * u))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"&0 < &n /\ &0 < &q") STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_OF_NUM_LT, LE_1], ALL_TAC] THEN
    SUBGOAL_THEN (← q r"Cx(pi * &n pow 2 / &q) = Cx(pi / &q) * Cx(&n pow 2)")
    SUBST1_TAC THENL
     [REWRITE_TAC [← GSYM CX_MUL, CX_INJ] THEN REAL_ARITH_TAC, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"(Cx(pi / &q) * Cx(&n pow 2)) cpow u =
      Cx(pi / &q) cpow u * Cx(&n pow 2) cpow u")
    SUBST1_TAC THENL
     [MATCH_MP_TAC CPOW_MUL_REAL THEN REWRITE_TAC [REAL_CX, RE_CX] THEN
      ASM_SIMP_TAC [REAL_LE_DIV, PI_POS_LE, REAL_LT_IMP_LE, REAL_POW_LE],
      ALL_TAC] THEN
    ASM_SIMP_TAC [CPOW_CX_POW_2, COMPLEX_INV_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN (← q r"&q / pi = inv(pi / &q)") SUBST1_TAC THENL
     [REWRITE_TAC [REAL_INV_DIV], ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPOW_CX_INV THEN
    ASM_SIMP_TAC [REAL_LE_DIV, PI_POS_LE, REAL_LT_IMP_LE]))

  -- @@RETURN BEGIN
  pure { HECKE_FUNCTIONAL_EQUATION, SERIES_RESIDUE_REFLECTION,
         REAL_SUMMABLE_QUADRATIC_EXPONENTS, SUMMABLE_QUADRATIC_EXP_SERIES,
         QUADRATIC_EXPONENT_CPOW }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- From a theta relation with the exponents pi n^2 / q to a functional       -/
/- equation; the cosine and sine transforms of a periodic sequence; the      -/
/- residue form of theta inversion for even sequences.                       -/
/- (zeta_functional_equation.ml 459-859)                                     -/
/- ------------------------------------------------------------------------- -/

structure ZFB where
  -- @@FIELDS
  THETA_PAIR_FUNCTIONAL_EQUATION : thm
  PERIODIC_COSINE_TRANSFORM : thm
  PERIODIC_SINE_TRANSFORM : thm
  ODD_PERIODIC_VSUM_ZERO : thm
  PERIODIC_SINE_TRANSFORM_ODD : thm
  EVEN_PERIODIC_SINE_SUM : thm
  ODD_PERIODIC_COSINE_SUM : thm
  THETA_INVERSION_EVEN_RESIDUE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZFB [HolBase] (D : ZetaFunctionalEquationDeps) (BZFA : ZFA) :
    ExceptT String IO ZFB := do
  -- @@SCOPE BEGIN
  let { HECKE_FUNCTIONAL_EQUATION, QUADRATIC_EXPONENT_CPOW,
        REAL_SUMMABLE_QUADRATIC_EXPONENTS, SUMMABLE_QUADRATIC_EXP_SERIES, .. } := BZFA
  let { CONTINUOUS_ON_EXP_SERIES, HAS_INTEGRAL_MELLIN_EXP_SERIES, NORM_EXP_SERIES_BOUND,
        .. } := D.mna
  let { HECKE_MELLIN, .. } := D.mnb
  let { THETA_INVERSION_EVEN, .. } := D.poc
  let { VSUM_INJECTION, .. } := D.qvectors
  let { COS_ADD, COS_BOUND, COS_SUB, SIN_ADD, SIN_BOUND, SIN_SUB, .. } := D.zt.fs.ra.tsc
  let { COS_NPI, PI_POS, PI_POS_LE, SIN_NPI, .. } := D.zt.fs.ra.tse
  let { HOLOMORPHIC_ON_CPOW_RIGHT, .. } := D.zt.fs.ra.tso
  let { SERIES_COMPLEX_LMUL, .. } := D.zt.fs.ra.ts.knc
  let { HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_MUL, .. } := D.zt.fs.ra.ts.knh
  let { VSUM_CLAUSES_RIGHT, .. } := D.zt.fs.ra.ts.qvectors
  let { IN_FROM, .. } := D.zt.fs.ra.ts.qmisc
  let { complex_div, .. } := D.zt.fs.ra.ts.cn.cxa
  let { COMPLEX_MUL_AC, COMPLEX_MUL_LNEG, COMPLEX_MUL_RNEG, .. } := D.zt.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, CX_NEG, .. } := D.zt.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.zt.fs.ra.ts.cn.cxd
  let { COMPLEX_NORM_MUL, .. } := D.zt.fs.ra.ts.cn.cxf
  let { INFSUM_UNIQUE, .. } := D.zt.fs.ra.ts.cn.qtopology
  let { HAS_INTEGRAL_UNIQUE, .. } := D.zt.fs.ra.ts.cn.ms.qintegration2
  let { SUMS_EQ, .. } := D.zt.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_REAL_ARITH_TAC, REAL_ARITH_TAC,
        REAL_FIELD, .. } := D.zt.fs.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, LE_0, SUB_0, VSUM_NORM_LE, .. } := D.zt.fs.ra.ts.cn.cx.cpx
  let { REAL_POW_LE_1, .. } := D.zt.fs.ra.ts.cn.ms.ig.qsession
  let { ARITH, ETA_AX, FINITE_NUMSEG, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IMP_CONJ, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core2
  let { IN_NUMSEG, LE_1, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_INV_EQ, REAL_LE_LMUL, REAL_LE_RMUL, REAL_LT_01, REAL_LT_DIV,
        REAL_LT_IMP_LE, REAL_LT_MUL, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_AC, REAL_MUL_ASSOC, REAL_MUL_RID, REAL_MUL_SYM, REAL_OF_NUM_ADD,
        REAL_OF_NUM_EQ, REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_OF_NUM_SUB,
        REAL_POW_ONE, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core6
  let { NORM_POS_LE, .. } := D.zt.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_EQ, VSUM_NEG, .. } := D.zt.fs.ra.ts.cn.cx.cvx.vec4
  let { EVEN_MULT, REAL_POW_NEG, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  -- From a theta relation with these exponents to a functional equation.

  let THETA_PAIR_FUNCTIONAL_EQUATION ← prove
   r"!q a b A B eps k Bd j LA LB K r.
        ~(q = 0) /\ &0 < k /\ ~(eps = Cx(&0)) /\ k <= r /\
        &j + &1 <= &2 * r /\
        (!n. 1 <= n ==> norm(a n) <= Bd * &n pow j) /\
        (!n. 1 <= n ==> norm(b n) <= Bd * &n pow j) /\
        (!t. &0 < t
             ==> infsum (from 1)
                   (\n. a n * cexp(--Cx((pi * &n pow 2 / &q) * t))) + A =
                 eps * Cx t cpow (--Cx k) *
                 (infsum (from 1)
                   (\n. b n * cexp(--Cx((pi * &n pow 2 / &q) * inv t))) +
                  B)) /\
        FINITE K /\
        LA holomorphic_on ((:complex) DIFF K) /\
        LB holomorphic_on ((:complex) DIFF K) /\
        (!u. r < Re u
             ==> ((\n. a n / Cx(&n) cpow (Cx(&2) * u)) sums LA u) (from 1)) /\
        (!u. r < Re u
             ==> ((\n. b n / Cx(&n) cpow (Cx(&2) * u)) sums LB u) (from 1))
        ==> !u. (!n. ~(u + Cx(&n) = Cx(&0))) /\
                (!n. ~(Cx k - u + Cx(&n) = Cx(&0))) /\
                ~(u IN K) /\ ~(Cx k - u IN K)
                ==> cgamma(Cx k - u) * Cx(&q / pi) cpow (Cx k - u) *
                    LB(Cx k - u) =
                    inv eps * cgamma u * Cx(&q / pi) cpow u * LA u"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"!c:num->complex.
          (!n. 1 <= n ==> norm(c n) <= Bd * &n pow j)
          ==> (\t. (\t. infsum (from 1)
                     (\n. c n * cexp(--Cx((pi * &n pow 2 / &q) * t))))
                   (drop t)) continuous_on {t | &0 < drop t} /\
              (?C d. &0 < d /\
                     !t. &1 <= t
                         ==> norm((\t. infsum (from 1)
                               (\n. c n * cexp(--Cx((pi * &n pow 2 / &q) * t))))
                              t) <= C * exp(--(d * t))) /\
              (!u. r < Re u
                   ==> ((\t. Cx(drop t) cpow (u - Cx(&1)) *
                             infsum (from 1)
                              (\n. c n *
                                   cexp(--Cx((pi * &n pow 2 / &q) * drop t))))
                        has_integral
                        cgamma u *
                        infsum (from 1)
                          (\n. c n / Cx(pi * &n pow 2 / &q) cpow u))
                       {t | &0 <= drop t})")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"c:num->complex") THEN DISCH_TAC THEN
      SUBGOAL_THEN
       (← q r"!n. n IN from 1
            ==> &0 < pi * &n pow 2 / &q /\
                pi / &q <= pi * &n pow 2 / &q")
      ASSUME_TAC THENL
       [REWRITE_TAC [IN_FROM] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
        SUBGOAL_THEN (← q r"&0 < &q /\ &1 <= &n pow 2") STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC [REAL_OF_NUM_LT, LE_1, REAL_POW_LE_1, REAL_OF_NUM_LE],
          ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC [PI_POS] THEN
          MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC,
          REWRITE_TAC [real_div, REAL_MUL_ASSOC] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN
          ASM_SIMP_TAC [REAL_LE_INV_EQ, REAL_LT_IMP_LE] THEN
          GEN_REWRITE_TAC LAND_CONV [← GSYM REAL_MUL_RID] THEN
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [PI_POS_LE]],
        ALL_TAC] THEN
      REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL
       [MP_TAC (← ISPECL [← q r"c:num->complex", ← q r"\n. pi * &n pow 2 / &q", ← q r"from 1"]
          CONTINUOUS_ON_EXP_SERIES) THEN
        REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN REPEAT STRIP_TAC THEN
        MP_TAC (← ISPECL [← q r"q:num", ← q r"c:num->complex", ← q r"Bd:real", ← q r"j:num",
                          ← q r"d:real"]
          SUMMABLE_QUADRATIC_EXP_SERIES) THEN ASM_SIMP_TAC [],
        MAP_EVERY EXISTS_TAC
         [← q r"exp(pi / &q) *
           real_infsum (from 1)
             (\n. norm((c:num->complex) n) * exp(--(pi * &n pow 2 / &q)))",
          ← q r"pi / &q"] THEN
        CONJ_TAC THENL
         [ASM_SIMP_TAC [REAL_LT_DIV, PI_POS, REAL_OF_NUM_LT, LE_1], ALL_TAC] THEN
        X_GEN_TAC (← q r"t:real") THEN DISCH_TAC THEN
        MP_TAC (← ISPECL [← q r"c:num->complex", ← q r"\n. pi * &n pow 2 / &q", ← q r"from 1",
                          ← q r"pi / &q", ← q r"t:real"] NORM_EXP_SERIES_BOUND) THEN
        REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [] THEN
        MP_TAC (← ISPECL [← q r"q:num", ← q r"c:num->complex", ← q r"Bd:real", ← q r"j:num",
                          ← q r"&1"]
          SUMMABLE_QUADRATIC_EXP_SERIES) THEN
        ASM_REWRITE_TAC [REAL_LT_01, REAL_MUL_RID] THEN SIMP_TAC [],
        X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
        MP_TAC (← ISPECL [← q r"c:num->complex", ← q r"\n. pi * &n pow 2 / &q", ← q r"from 1",
                          ← q r"u:complex"] HAS_INTEGRAL_MELLIN_EXP_SERIES) THEN
        REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC [] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        MATCH_MP_TAC REAL_SUMMABLE_QUADRATIC_EXPONENTS THEN
        MAP_EVERY EXISTS_TAC [← q r"Bd:real", ← q r"j:num"] THEN ASM_REWRITE_TAC [] THEN
        ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"\t. infsum (from 1)
             (\n. (a:num->complex) n * cexp(--Cx((pi * &n pow 2 / &q) * t)))",
      ← q r"\t. infsum (from 1)
             (\n. (b:num->complex) n * cexp(--Cx((pi * &n pow 2 / &q) * t)))",
      ← q r"A:complex", ← q r"B:complex", ← q r"eps:complex", ← q r"k:real"] HECKE_MELLIN) THEN
    ANTS_TAC THENL
     [MAP_EVERY (fun (t : term) =>
          FIRST_ASSUM (MP_TAC o SPEC t) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN
          REWRITE_TAC [] THEN
          DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)))
         [← q r"a:num->complex", ← q r"b:num->complex"] THEN
        ASM_REWRITE_TAC [],
      REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"X:complex->complex")
         (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
           (CONJUNCTS_THEN2 (LABEL_TAC "F") (LABEL_TAC "G")))))] THEN
    SUBGOAL_THEN
     (← q r"!c L u. ((\n. c n / Cx(&n) cpow (Cx(&2) * u)) sums L) (from 1)
              ==> infsum (from 1) (\n. c n / Cx(pi * &n pow 2 / &q) cpow u) =
                  Cx(&q / pi) cpow u * L")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"Cx(&q / pi) cpow u") o
        MATCH_MP SERIES_COMPLEX_LMUL) THEN
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
      REWRITE_TAC [IN_FROM] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      ASM_SIMP_TAC [complex_div, QUADRATIC_EXPONENT_CPOW] THEN
      REWRITE_TAC [COMPLEX_MUL_AC],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"X:complex->complex",
      ← q r"\u. Cx(&q / pi) cpow u * (LA:complex->complex) u",
      ← q r"\u. Cx(&q / pi) cpow u * (LB:complex->complex) u",
      ← q r"A:complex", ← q r"B:complex", ← q r"eps:complex", ← q r"k:real",
      ← q r"K:complex->bool", ← q r"r:real"] HECKE_FUNCTIONAL_EQUATION) THEN
    REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC [ETA_AX] THEN
      MP_TAC (← ISPECL [← q r"Cx(&q / pi)", ← q r"\u:complex. u", ← q r"(:complex) DIFF K"]
        HOLOMORPHIC_ON_CPOW_RIGHT) THEN
      REWRITE_TAC [HOLOMORPHIC_ON_ID, ETA_AX],
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC [ETA_AX] THEN
      MP_TAC (← ISPECL [← q r"Cx(&q / pi)", ← q r"\u:complex. u", ← q r"(:complex) DIFF K"]
        HOLOMORPHIC_ON_CPOW_RIGHT) THEN
      REWRITE_TAC [HOLOMORPHIC_ON_ID, ETA_AX],
      X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
      MATCH_MP_TAC (← ISPECL
       [← q r"\t. Cx(drop t) cpow (u - Cx(&1)) *
             infsum (from 1)
              (\n. (a:num->complex) n *
                   cexp(--Cx((pi * &n pow 2 / &q) * drop t)))",
        ← q r"{t:real^1 | &0 <= drop t}"] HAS_INTEGRAL_UNIQUE) THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         (← q r"cgamma u * Cx(&q / pi) cpow u * LA u =
          cgamma u *
          infsum (from 1) (\n. (a:num->complex) n /
                               Cx(pi * &n pow 2 / &q) cpow u)")
        SUBST1_TAC THENL
         [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [],
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"a:num->complex") o check
           (fun th => match HolCore.Basics.dest_forall (concl th) with
            | .ok (_, t) => HolCore.Basics.is_imp t
            | .error _ => false)) THEN
          ASM_REWRITE_TAC [] THEN
          DISCH_THEN (MP_TAC o SPEC (← q r"u:complex") o CONJUNCT2 o CONJUNCT2) THEN
          ASM_REWRITE_TAC []],
        REMOVE_THEN "F" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC],
      X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
      MATCH_MP_TAC (← ISPECL
       [← q r"\t. Cx(drop t) cpow (u - Cx(&1)) *
             infsum (from 1)
              (\n. (b:num->complex) n *
                   cexp(--Cx((pi * &n pow 2 / &q) * drop t)))",
        ← q r"{t:real^1 | &0 <= drop t}"] HAS_INTEGRAL_UNIQUE) THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         (← q r"cgamma u * Cx(&q / pi) cpow u * LB u =
          cgamma u *
          infsum (from 1) (\n. (b:num->complex) n /
                               Cx(pi * &n pow 2 / &q) cpow u)")
        SUBST1_TAC THENL
         [AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [],
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"b:num->complex") o check
           (fun th => match HolCore.Basics.dest_forall (concl th) with
            | .ok (_, t) => HolCore.Basics.is_imp t
            | .error _ => false)) THEN
          ASM_REWRITE_TAC [] THEN
          DISCH_THEN (MP_TAC o SPEC (← q r"u:complex") o CONJUNCT2 o CONJUNCT2) THEN
          ASM_REWRITE_TAC []],
        REMOVE_THEN "G" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]]))

  -- The cosine and sine transforms of a periodic sequence.

  let PERIODIC_COSINE_TRANSFORM ← prove
   r"!q c chat.
        ~(q = 0) /\
        (!n. chat n = vsum(1..q) (\r. c r * Cx(cos(&2 * pi * &r * &n / &q))))
        ==> (!n. chat(n + q) = chat n) /\
            (!n. norm(chat n) <= sum(1..q) (\r. norm(c r)))"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC (← q r"r:num") THEN DISCH_TAC THEN
      REWRITE_TAC [] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       (← q r"&2 * pi * &r * &(n + q) / &q =
        &2 * pi * &r * &n / &q + &(2 * r) * pi")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [COS_ADD, SIN_NPI, COS_NPI, REAL_POW_NEG, EVEN_MULT,
                     ARITH, REAL_POW_ONE] THEN
        REAL_ARITH_TAC],
      MATCH_MP_TAC VSUM_NORM_LE THEN
      REWRITE_TAC [FINITE_NUMSEG, COMPLEX_NORM_MUL, COMPLEX_NORM_CX] THEN
      REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE, COS_BOUND]]))

  let PERIODIC_SINE_TRANSFORM ← prove
   r"!q c chat.
        ~(q = 0) /\
        (!n. chat n = vsum(1..q) (\r. c r * Cx(sin(&2 * pi * &r * &n / &q))))
        ==> (!n. chat(n + q) = chat n) /\
            (!n. norm(chat n) <= sum(1..q) (\r. norm(c r)))"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THENL
     [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC (← q r"r:num") THEN DISCH_TAC THEN
      REWRITE_TAC [] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       (← q r"&2 * pi * &r * &(n + q) / &q =
        &2 * pi * &r * &n / &q + &(2 * r) * pi")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [SIN_ADD, SIN_NPI, COS_NPI, REAL_POW_NEG, EVEN_MULT,
                     ARITH, REAL_POW_ONE] THEN
        REAL_ARITH_TAC],
      MATCH_MP_TAC VSUM_NORM_LE THEN
      REWRITE_TAC [FINITE_NUMSEG, COMPLEX_NORM_MUL, COMPLEX_NORM_CX] THEN
      REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE, SIN_BOUND]]))

  let ODD_PERIODIC_VSUM_ZERO ← prove
   r"!q (c:num->complex).
        ~(q = 0) /\ (!n. c(n + q) = c n) /\
        (!n. n <= q ==> c(q - n) = --(c n))
        ==> vsum(1..q) c = Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC [VSUM_CLAUSES_RIGHT, ← ARITH_RULE (← q r"0 < q <=> ~(q = 0)"),
                  ← ARITH_RULE (← q r"1 <= q <=> ~(q = 0)")] THEN
    MATCH_MP_TAC (← ExceptT.mk (COMPLEX_RING
     (← q r"v = Cx(&0) /\ x = Cx(&0) ==> v + x = Cx(&0)"))) THEN
    CONJ_TAC THENL
     [MP_TAC (← ISPECL [← q r"c:num->complex", ← q r"\r:num. q - r", ← q r"1..q-1"]
        VSUM_INJECTION) THEN
      REWRITE_TAC [FINITE_NUMSEG, IN_NUMSEG, o_DEF] THEN ANTS_TAC THENL
       [CONJ_TAC THENL [ARITH_TAC, ALL_TAC] THEN
        REPEAT GEN_TAC THEN ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"vsum(1..q-1) (\x. (c:num->complex)(q - x)) = --vsum(1..q-1) c")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM VSUM_NEG] THEN MATCH_MP_TAC VSUM_EQ THEN
        REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC,
        CONV_TAC COMPLEX_RING],
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0")) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0")) THEN
      REWRITE_TAC [LE_0, SUB_0, ADD_CLAUSES] THEN
      CONV_TAC COMPLEX_RING]))

  let PERIODIC_SINE_TRANSFORM_ODD ← prove
   r"!q c chat.
        ~(q = 0) /\
        (!n. chat n = vsum(1..q) (\r. c r * Cx(sin(&2 * pi * &r * &n / &q))))
        ==> !n. n <= q ==> chat(q - n) = --(chat n)"
   (← do pure (
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [← GSYM VSUM_NEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC (← q r"r:num") THEN DISCH_TAC THEN
    REWRITE_TAC [← GSYM COMPLEX_MUL_RNEG, ← GSYM CX_NEG] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN
     (← q r"&2 * pi * &r * &(q - n) / &q =
      &(2 * r) * pi - &2 * pi * &r * &n / &q")
    SUBST1_TAC THENL
     [ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, ← GSYM REAL_OF_NUM_MUL] THEN
      UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD,
      REWRITE_TAC [SIN_SUB, SIN_NPI, COS_NPI, REAL_POW_NEG, EVEN_MULT,
                   ARITH, REAL_POW_ONE] THEN
      REAL_ARITH_TAC]))

  let EVEN_PERIODIC_SINE_SUM ← prove
   r"!q (c:num->complex) n.
        ~(q = 0) /\ (!m. c(m + q) = c m) /\ (!m. m <= q ==> c(q - m) = c m)
        ==> vsum(1..q) (\r. c r * Cx(sin(&2 * pi * &r * &n / &q))) = Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ODD_PERIODIC_VSUM_ZERO THEN
    ASM_REWRITE_TAC [] THEN CONJ_TAC THEN X_GEN_TAC (← q r"r:num") THENL
     [AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       (← q r"&2 * pi * &(r + q) * &n / &q = &2 * pi * &r * &n / &q + &(2 * n) * pi")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [SIN_ADD, SIN_NPI, COS_NPI, REAL_POW_NEG, EVEN_MULT,
                     ARITH, REAL_POW_ONE] THEN
        REAL_ARITH_TAC],
      DISCH_TAC THEN ASM_SIMP_TAC [] THEN
      REWRITE_TAC [← GSYM COMPLEX_MUL_RNEG, ← GSYM CX_NEG] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       (← q r"&2 * pi * &(q - r) * &n / &q = &(2 * n) * pi - &2 * pi * &r * &n / &q")
      SUBST1_TAC THENL
       [ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, ← GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [SIN_SUB, SIN_NPI, COS_NPI, REAL_POW_NEG, EVEN_MULT,
                     ARITH, REAL_POW_ONE] THEN
        REAL_ARITH_TAC]]))

  let ODD_PERIODIC_COSINE_SUM ← prove
   r"!q (c:num->complex) n.
        ~(q = 0) /\ (!m. c(m + q) = c m) /\
        (!m. m <= q ==> c(q - m) = --(c m))
        ==> vsum(1..q) (\r. c r * Cx(cos(&2 * pi * &r * &n / &q))) = Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC ODD_PERIODIC_VSUM_ZERO THEN
    ASM_REWRITE_TAC [] THEN CONJ_TAC THEN X_GEN_TAC (← q r"r:num") THENL
     [AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       (← q r"&2 * pi * &(r + q) * &n / &q = &2 * pi * &r * &n / &q + &(2 * n) * pi")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [COS_ADD, SIN_NPI, COS_NPI, REAL_POW_NEG, EVEN_MULT,
                     ARITH, REAL_POW_ONE] THEN
        REAL_ARITH_TAC],
      DISCH_TAC THEN ASM_SIMP_TAC [COMPLEX_MUL_LNEG] THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       (← q r"&2 * pi * &(q - r) * &n / &q = &(2 * n) * pi - &2 * pi * &r * &n / &q")
      SUBST1_TAC THENL
       [ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, ← GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [COS_SUB, SIN_NPI, COS_NPI, REAL_POW_NEG, EVEN_MULT,
                     ARITH, REAL_POW_ONE] THEN
        REAL_ARITH_TAC]]))

  -- Even periodic sequences: the theta relation and the functional equation.

  let THETA_INVERSION_EVEN_RESIDUE ← prove
   r"!q r t.
        ~(q = 0) /\ r <= q /\ &0 < t
        ==> real_summable (from 1)
              (\k. cos(&2 * pi * &r * &k / &q) *
                   exp(--((pi * &k pow 2 / &q) * inv t))) /\
            ((\m. exp(--((pi * &(r + m * q) pow 2 / &q) * t)) +
                  exp(--((pi * &((q - r) + m * q) pow 2 / &q) * t)))
             real_sums
             inv(sqrt(&q * t)) *
             (&1 + &2 * real_infsum (from 1)
                (\k. cos(&2 * pi * &r * &k / &q) *
                     exp(--((pi * &k pow 2 / &q) * inv t))))) (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(&q = &0) /\ &0 < &q /\ ~(t = &0)") STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_OF_NUM_EQ, REAL_OF_NUM_LT, LE_1] THEN
      ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"&q * t", ← q r"&r / &q"] THETA_INVERSION_EVEN) THEN
    ASM_SIMP_TAC [REAL_LT_MUL] THEN
    SUBGOAL_THEN
     (← q r"(\n. exp(--(pi * &n pow 2 / (&q * t))) * cos(&2 * pi * &n * &r / &q)) =
      (\k. cos(&2 * pi * &r * &k / &q) *
           exp(--((pi * &k pow 2 / &q) * inv t))) /\
      (\n. exp(--(pi * (&q * t) * (&n + &r / &q) pow 2)) +
           exp(--(pi * (&q * t) * (&n + &1 - &r / &q) pow 2))) =
      (\m. exp(--((pi * &(r + m * q) pow 2 / &q) * t)) +
           exp(--((pi * &((q - r) + m * q) pow 2 / &q) * t)))")
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ALL_TAC, REWRITE_TAC []] THEN
    REWRITE_TAC [FUN_EQ_THM] THEN CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THENL
     [GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN BINOP_TAC THEN
      AP_TERM_TAC THENL
       [AP_TERM_TAC THEN
        MAP_EVERY UNDISCH_TAC [← q r"~(&q = &0)", ← q r"~(t = &0)"] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [real_div, REAL_MUL_AC]],
      ASM_SIMP_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL,
                    ← GSYM REAL_OF_NUM_SUB] THEN
      BINOP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      UNDISCH_TAC (← q r"~(&q = &0)") THEN CONV_TAC REAL_FIELD]))

  -- @@RETURN BEGIN
  pure { THETA_PAIR_FUNCTIONAL_EQUATION, PERIODIC_COSINE_TRANSFORM,
         PERIODIC_SINE_TRANSFORM, ODD_PERIODIC_VSUM_ZERO, PERIODIC_SINE_TRANSFORM_ODD,
         EVEN_PERIODIC_SINE_SUM, ODD_PERIODIC_COSINE_SUM, THETA_INVERSION_EVEN_RESIDUE }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The theta relation of an even periodic sequence and the functional        -/
/- equation of its Dirichlet L-function.                                     -/
/- (zeta_functional_equation.ml 860-1121)                                    -/
/- ------------------------------------------------------------------------- -/

structure ZFC where
  -- @@FIELDS
  PERIODIC_THETA_EVEN : thm
  DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZFC [HolBase] (D : ZetaFunctionalEquationDeps) (BZFA : ZFA) (BZFB : ZFB) :
    ExceptT String IO ZFC := do
  -- @@SCOPE BEGIN
  let { SERIES_RESIDUE_REFLECTION, SUMMABLE_QUADRATIC_EXP_SERIES, .. } := BZFA
  let { PERIODIC_COSINE_TRANSFORM, THETA_INVERSION_EVEN_RESIDUE,
        THETA_PAIR_FUNCTIONAL_EQUATION, .. } := BZFB
  let { DIRICHLET_LFUNCTION_SUMS, HOLOMORPHIC_ON_DIRICHLET_LFUNCTION, PERIODIC_NORM_BOUND,
        .. } := D.ztc
  let { SERIES_VSUM_FINITE, .. } := D.qtopology
  let { REAL_SUMS_COMPLEX, REAL_SUMS_INFSUM, .. } := D.zt.fs.rzc
  let { CEXP_0, .. } := D.zt.fs.ra.tsa
  let { CX_EXP, .. } := D.zt.fs.ra.tsb
  let { COS_0, COS_BOUND, .. } := D.zt.fs.ra.tsc
  let { CPOW_NEG_HALF, .. } := D.zt.fs.ra.tsag
  let { INFSUM_COMPLEX_LMUL, SERIES_COMPLEX_LMUL, .. } := D.zt.fs.ra.ts.knc
  let { HOLOMORPHIC_ON_COMPOSE_GEN, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID,
        HOLOMORPHIC_ON_MUL, .. } := D.zt.fs.ra.ts.knh
  let { SERIES_TERMS_TOZERO, .. } := D.zt.fs.ra.ts.qtopology
  let { complex_div, .. } := D.zt.fs.ra.ts.cn.cxa
  let { COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID, COMPLEX_MUL_RID, COMPLEX_NEG_0,
        .. } := D.zt.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_VEC_0, CX_ADD, CX_DIV, CX_INJ, CX_INV, CX_MUL, CX_NEG,
        RE_MUL_CX, .. } := D.zt.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.zt.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.zt.fs.ra.ts.cn.cxe
  let { COMPLEX_NORM_MUL, .. } := D.zt.fs.ra.ts.cn.cxf
  let { VSUM_COMPLEX_LMUL, VSUM_COMPLEX_RMUL, .. } := D.zt.fs.ra.ts.cn.cxi
  let { INFSUM_UNIQUE, summable, .. } := D.zt.fs.ra.ts.cn.qtopology
  let { SERIES_UNIQUE, .. } := D.zt.fs.ra.ts.cn.ms.qtopology2
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, NUM_REDUCE_CONV, REAL_RAT_REDUCE_CONV,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx
  let { VSUM_NORM_LE, .. } := D.zt.fs.ra.ts.cn.cx.cpx
  let { ETA_AX, FINITE_NUMSEG, FINITE_SING, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IN_DELETE, IN_DIFF, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core2
  let { IN_NUMSEG, IN_SING, IN_UNIV, REAL_ABS_NUM, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_EQ_0, REAL_INV_MUL, REAL_LE_LMUL, REAL_LE_REFL, REAL_LT_INV_EQ,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ,
        REAL_OF_NUM_MUL, REAL_POS, SQRT_EQ_0, SQRT_MUL,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, real_pow, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core6
  let { NORM_POS_LE, .. } := D.zt.fs.ra.ts.cn.cx.cvx.vec3
  let { VSUM_ADD, VSUM_EQ, .. } := D.zt.fs.ra.ts.cn.cx.cvx.vec4
  let { REAL_INV_INV, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.qsession
  -- @@SCOPE END

  let PERIODIC_THETA_EVEN ← prove
   r"!q c chat t.
        ~(q = 0) /\ (!n. c(n + q) = c n) /\ (!n. n <= q ==> c(q - n) = c n) /\
        (!n. chat n =
             vsum(1..q) (\r. c r * Cx(cos(&2 * pi * &r * &n / &q)))) /\
        &0 < t
        ==> infsum (from 1)
              (\n. Cx(&2) * c n * cexp(--Cx((pi * &n pow 2 / &q) * t))) + c 0 =
            Cx(inv(sqrt(&q))) * Cx t cpow (--Cx(&1 / &2)) *
            (infsum (from 1)
              (\n. Cx(&2) * chat n *
                   cexp(--Cx((pi * &n pow 2 / &q) * inv t))) + chat 0)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"?B. (!n. 1 <= n ==> norm((c:num->complex) n) <= B * &n pow 0) /\
          (!n. 1 <= n ==> norm((chat:num->complex) n) <= B * &n pow 0)")
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC (← q r"sum(1..q) (\r. norm((c:num->complex) r))") THEN
      REWRITE_TAC [real_pow, REAL_MUL_RID] THEN CONJ_TAC THENL
       [ASM_MESON_TAC [PERIODIC_NORM_BOUND], ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC VSUM_NORM_LE THEN
      REWRITE_TAC [FINITE_NUMSEG, COMPLEX_NORM_MUL, COMPLEX_NORM_CX] THEN
      REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [NORM_POS_LE, COS_BOUND],
      ALL_TAC] THEN
    ABBREV_TAC (← q r"w = \n. cexp(--Cx((pi * &n pow 2 / &q) * t))") THEN
    SUBGOAL_THEN
     (← q r"summable (from 1) (\n. (c:num->complex) n * w n) /\
      (w --> Cx(&0)) sequentially /\
      summable (from 1)
        (\k. (chat:num->complex) k *
             cexp(--Cx((pi * &k pow 2 / &q) * inv t)))")
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL
       [MP_TAC (← ISPECL [← q r"q:num", ← q r"c:num->complex", ← q r"B:real", ← q r"0",
                          ← q r"t:real"]
          SUMMABLE_QUADRATIC_EXP_SERIES) THEN ASM_SIMP_TAC [],
        MP_TAC (← ISPECL [← q r"q:num", ← q r"\n:num. Cx(&1)", ← q r"&1", ← q r"0",
                          ← q r"t:real"]
          SUMMABLE_QUADRATIC_EXP_SERIES) THEN
        ASM_REWRITE_TAC [COMPLEX_MUL_LID, real_pow, REAL_MUL_RID,
                         COMPLEX_NORM_CX, REAL_ABS_NUM, REAL_LE_REFL] THEN
        DISCH_THEN (MP_TAC o CONJUNCT2) THEN REWRITE_TAC [summable] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"l:complex") MP_TAC) THEN
        DISCH_THEN (MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
        REWRITE_TAC [COMPLEX_VEC_0],
        MP_TAC (← ISPECL
         [← q r"q:num", ← q r"chat:num->complex", ← q r"B:real", ← q r"0", ← q r"inv(t:real)"]
          SUMMABLE_QUADRATIC_EXP_SERIES) THEN
        ASM_SIMP_TAC [REAL_LT_INV_EQ]],
      ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"q:num", ← q r"c:num->complex", ← q r"w:num->complex",
                      ← q r"Cx(&1)"]
      SERIES_RESIDUE_REFLECTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [COMPLEX_MUL_LID],
      REWRITE_TAC [COMPLEX_MUL_LID] THEN DISCH_THEN (LABEL_TAC "R")] THEN
    ABBREV_TAC
     (← q r"C = \r. real_infsum (from 1)
                (\k. cos(&2 * pi * &r * &k / &q) *
                     exp(--((pi * &k pow 2 / &q) * inv t)))") THEN
    SUBGOAL_THEN
     (← q r"!r. 1 <= r /\ r <= q
          ==> ((\m. (c:num->complex) r * (w(r + m * q) + w((q - r) + m * q)))
               sums c r * Cx(inv(sqrt(&q * t)) * (&1 + &2 * C r))) (from 0) /\
              ((\k. c r * Cx(cos(&2 * pi * &r * &k / &q)) *
                    cexp(--Cx((pi * &k pow 2 / &q) * inv t)))
               sums c r * Cx(C r)) (from 1)")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"r:num") THEN STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"q:num", ← q r"r:num", ← q r"t:real"]
        THETA_INVERSION_EVEN_RESIDUE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      EXPAND_TAC "C" THEN REWRITE_TAC [] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [← GSYM REAL_SUMS_INFSUM] THEN
      REWRITE_TAC [REAL_SUMS_COMPLEX, o_DEF] THEN
      DISCH_THEN (CONJUNCTS_THEN (MP_TAC o SPEC (← q r"(c:num->complex) r") o
        MATCH_MP SERIES_COMPLEX_LMUL)) THEN
      EXPAND_TAC "w" THEN REWRITE_TAC [CX_ADD, CX_MUL, CX_EXP, CX_NEG] THEN
      SIMP_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"Cx(&2) * infsum (from 1) (\n. (c:num->complex) n * w n) + c 0 * w 0 =
      vsum(1..q) (\r. c r * Cx(inv(sqrt(&q * t)) * (&1 + &2 * C r)))")
    MP_TAC THENL
     [MATCH_MP_TAC SERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [← q r"\m. vsum(1..q)
              (\r. (c:num->complex) r * (w(r + m * q) + w((q - r) + m * q)))",
        ← q r"from 0"] THEN
      ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC SERIES_VSUM_FINITE THEN
      ASM_SIMP_TAC [FINITE_NUMSEG, IN_NUMSEG],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"infsum (from 1)
        (\k. (chat:num->complex) k *
             cexp(--Cx((pi * &k pow 2 / &q) * inv t))) =
      vsum(1..q) (\r. c r * Cx(C r))")
    MP_TAC THENL
     [MATCH_MP_TAC INFSUM_UNIQUE THEN
      SUBGOAL_THEN
       (← q r"(\k. (chat:num->complex) k *
             cexp(--Cx((pi * &k pow 2 / &q) * inv t))) =
        (\k. vsum(1..q)
              (\r. c r * Cx(cos(&2 * pi * &r * &k / &q)) *
                   cexp(--Cx((pi * &k pow 2 / &q) * inv t))))")
      SUBST1_TAC THENL
       [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN ASM_REWRITE_TAC [] THEN
        SIMP_TAC [← GSYM VSUM_COMPLEX_RMUL, FINITE_NUMSEG, COMPLEX_MUL_ASSOC],
        MATCH_MP_TAC SERIES_VSUM_FINITE THEN
        ASM_SIMP_TAC [FINITE_NUMSEG, IN_NUMSEG]],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"(!n. cexp(--Cx((pi * &n pow 2 / &q) * t)) = w n) /\ w 0 = Cx(&1) /\
      (chat:num->complex) 0 = vsum(1..q) c /\
      Cx(inv(sqrt(&q * t))) = Cx(inv(sqrt(&q))) * Cx t cpow (--Cx(&1 / &2))")
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "w" THEN REWRITE_TAC [],
        EXPAND_TAC "w" THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        REWRITE_TAC [real_div, REAL_MUL_LZERO, REAL_MUL_RZERO, COMPLEX_NEG_0,
                     CEXP_0],
        ASM_REWRITE_TAC [REAL_MUL_RZERO, real_div, REAL_MUL_LZERO, COS_0,
                         COMPLEX_MUL_RID, ETA_AX],
        ASM_SIMP_TAC [CPOW_NEG_HALF, SQRT_MUL, REAL_INV_MUL, CX_MUL]],
      ALL_TAC] THEN
    ASM_SIMP_TAC [INFSUM_COMPLEX_LMUL] THEN
    DISCH_THEN (K ALL_TAC) THEN REWRITE_TAC [COMPLEX_MUL_RID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [CX_MUL, CX_ADD] THEN
    ASM_REWRITE_TAC [] THEN
    SIMP_TAC [← GSYM VSUM_COMPLEX_LMUL, FINITE_NUMSEG, ← GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING))

  let DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN ← prove
   r"!q c chat s.
      ~(q = 0) /\ (!n. c(n + q) = c n) /\ (!n. n <= q ==> c(q - n) = c n) /\
      (!n. chat n = vsum(1..q) (\r. c r * Cx(cos(&2 * pi * &r * &n / &q)))) /\
      (!n. ~(s = --Cx(&(2 * n)))) /\ (!n. ~(s = Cx(&(2 * n + 1))))
      ==> cgamma((Cx(&1) - s) / Cx(&2)) *
          Cx(&q / pi) cpow ((Cx(&1) - s) / Cx(&2)) *
          dirichlet_lfunction q chat (Cx(&1) - s) =
          Cx(sqrt(&q)) * cgamma(s / Cx(&2)) *
          Cx(&q / pi) cpow (s / Cx(&2)) * dirichlet_lfunction q c s"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"q:num", ← q r"c:num->complex", ← q r"chat:num->complex"]
      PERIODIC_COSINE_TRANSFORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN
    SUBGOAL_THEN
     (← q r"!t. &0 < t
          ==> infsum (from 1)
                (\n. Cx(&2) * c n * cexp(--Cx((pi * &n pow 2 / &q) * t))) + c 0 =
              Cx(inv(sqrt(&q))) * Cx t cpow (--Cx(&1 / &2)) *
              (infsum (from 1)
                (\n. Cx(&2) * chat n *
                     cexp(--Cx((pi * &n pow 2 / &q) * inv t))) + chat 0)")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERIODIC_THETA_EVEN THEN
      ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    UNDISCH_THEN
     (← q r"!n. chat n = vsum(1..q) (\r. c r * Cx(cos(&2 * pi * &r * &n / &q)))")
     (K ALL_TAC) THEN
    MP_TAC (← ISPECL
     [← q r"q:num", ← q r"\n. Cx(&2) * (c:num->complex) n",
      ← q r"\n. Cx(&2) * (chat:num->complex) n",
      ← q r"(c:num->complex) 0", ← q r"(chat:num->complex) 0",
      ← q r"Cx(inv(sqrt(&q)))", ← q r"&1 / &2",
      ← q r"&2 * sum(1..q) (\r. norm((c:num->complex) r))", ← q r"0",
      ← q r"\u. Cx(&2) * dirichlet_lfunction q c (Cx(&2) * u)",
      ← q r"\u. Cx(&2) * dirichlet_lfunction q chat (Cx(&2) * u)",
      ← q r"{Cx(&1 / &2)}", ← q r"&1 / &2"] THETA_PAIR_FUNCTIONAL_EQUATION) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC [FINITE_SING, CX_INJ, REAL_INV_EQ_0, SQRT_EQ_0,
                       REAL_OF_NUM_EQ, ← GSYM COMPLEX_MUL_ASSOC] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [real_pow, REAL_MUL_RID, COMPLEX_NORM_MUL, COMPLEX_NORM_CX,
                   REAL_ABS_NUM] THEN
      REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC [REAL_POS] THEN
        ASM_MESON_TAC [PERIODIC_NORM_BOUND],
        REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC [REAL_POS],
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
        MP_TAC (← ISPECL
         [← q r"\u:complex. Cx(&2) * u", ← q r"dirichlet_lfunction q c",
          ← q r"(:complex) DIFF {Cx(&1 / &2)}", ← q r"(:complex) DELETE Cx(&1)"]
         HOLOMORPHIC_ON_COMPOSE_GEN) THEN
        REWRITE_TAC [o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        SIMP_TAC [HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_CONST,
                  HOLOMORPHIC_ON_ID] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_DIRICHLET_LFUNCTION THEN
          ASM_REWRITE_TAC [IN_DELETE],
          REWRITE_TAC [IN_DIFF, IN_UNIV, IN_SING, IN_DELETE, CX_DIV] THEN
          CONV_TAC COMPLEX_FIELD],
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
        MP_TAC (← ISPECL
         [← q r"\u:complex. Cx(&2) * u", ← q r"dirichlet_lfunction q chat",
          ← q r"(:complex) DIFF {Cx(&1 / &2)}", ← q r"(:complex) DELETE Cx(&1)"]
         HOLOMORPHIC_ON_COMPOSE_GEN) THEN
        REWRITE_TAC [o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
        SIMP_TAC [HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_CONST,
                  HOLOMORPHIC_ON_ID] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_DIRICHLET_LFUNCTION THEN
          ASM_REWRITE_TAC [IN_DELETE],
          REWRITE_TAC [IN_DIFF, IN_UNIV, IN_SING, IN_DELETE, CX_DIV] THEN
          CONV_TAC COMPLEX_FIELD],
        X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
        MP_TAC (← SPECL [← q r"q:num", ← q r"c:num->complex", ← q r"Cx(&2) * u"]
          DIRICHLET_LFUNCTION_SUMS) THEN
        ASM_REWRITE_TAC [RE_MUL_CX] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&2)") o MATCH_MP SERIES_COMPLEX_LMUL) THEN
        REWRITE_TAC [complex_div, COMPLEX_MUL_ASSOC],
        X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
        MP_TAC (← SPECL [← q r"q:num", ← q r"chat:num->complex", ← q r"Cx(&2) * u"]
          DIRICHLET_LFUNCTION_SUMS) THEN
        ASM_REWRITE_TAC [RE_MUL_CX] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&2)") o MATCH_MP SERIES_COMPLEX_LMUL) THEN
        REWRITE_TAC [complex_div, COMPLEX_MUL_ASSOC]],
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"s / Cx(&2)")) THEN REWRITE_TAC [IN_SING] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [X_GEN_TAC (← q r"n:num") THEN
        UNDISCH_TAC (← q r"!n. ~(s = --Cx(&(2 * n)))") THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"n:num")) THEN
        REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, CX_MUL] THEN
        CONV_TAC COMPLEX_FIELD,
        X_GEN_TAC (← q r"n:num") THEN
        UNDISCH_TAC (← q r"!n. ~(s = Cx(&(2 * n + 1)))") THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"n:num")) THEN
        REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, ← GSYM REAL_OF_NUM_ADD, CX_MUL,
                     CX_ADD, CX_DIV] THEN
        CONV_TAC COMPLEX_FIELD,
        UNDISCH_TAC (← q r"!n. ~(s = Cx(&(2 * n + 1)))") THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"0")) THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [CX_DIV] THEN
        CONV_TAC COMPLEX_FIELD,
        UNDISCH_TAC (← q r"!n. ~(s = --Cx(&(2 * n)))") THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"0")) THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [CX_DIV] THEN
        CONV_TAC COMPLEX_FIELD],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"Cx(&1 / &2) - s / Cx(&2) = (Cx(&1) - s) / Cx(&2) /\
      Cx(&2) * (Cx(&1) - s) / Cx(&2) = Cx(&1) - s /\
      Cx(&2) * s / Cx(&2) = s /\
      inv(Cx(inv(sqrt(&q)))) = Cx(sqrt(&q))")
     (fun th => REWRITE_TAC [th])
    THENL
     [REWRITE_TAC [CX_DIV, ← GSYM CX_INV, REAL_INV_INV] THEN
      CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    CONV_TAC COMPLEX_RING))

  -- @@RETURN BEGIN
  pure { PERIODIC_THETA_EVEN, DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The functional equation of the Riemann zeta function; zeros of zeta with  -/
/- Re s < 0 and their reflection in the critical strip.                      -/
/- (zeta_functional_equation.ml 1122-1316)                                   -/
/- ------------------------------------------------------------------------- -/

structure ZFD where
  -- @@FIELDS
  RIEMANN_ZETA_FUNCTIONAL_EQUATION : thm
  RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT : thm
  RIEMANN_ZETA_REFLECT_EQ_0 : thm
  RIEMANN_ZETA_EQ_0_RE_NEG : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZFD [HolBase] (D : ZetaFunctionalEquationDeps) (BZFC : ZFC) :
    ExceptT String IO ZFD := do
  -- @@SCOPE BEGIN
  let { DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN, .. } := BZFC
  let { RIEMANN_ZETA_0, RIEMANN_ZETA_NEG_EVEN, .. } := D.ztb
  let { DIRICHLET_LFUNCTION_TRIVIAL, .. } := D.ztc
  let { RIEMANN_ZETA_NONZERO_RE_GT_1, .. } := D.zte
  let { CGAMMA_EQ_0, CGAMMA_NONZERO_RE_POS, .. } := D.zt.gmc
  let { CGAMMA_LEGENDRE, CGAMMA_REFLECTION, .. } := D.zt.gmd
  let { CSIN_NEG, .. } := D.zt.fs.ra.tsb
  let { CX_SIN, .. } := D.zt.fs.ra.tsc
  let { COS_NPI, PI_NZ, PI_POS, PI_POS_LE, SIN_NPI, .. } := D.zt.fs.ra.tse
  let { CPOW_ADD, CPOW_EQ_0, CPOW_NEG, .. } := D.zt.fs.ra.tso
  let { CX_RPOW, RPOW_SQRT, .. } := D.zt.fs.ra.tsab
  let { CPOW_CX_INV, .. } := D.zt.fs.ra.tsag
  let { complex_div, .. } := D.zt.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_RID, COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO,
        COMPLEX_NEG_0, .. } := D.zt.fs.ra.ts.cn.cxb
  let { COMPLEX_ENTIRE, CX_ADD, CX_DIV, CX_INJ, CX_MUL, CX_NEG, RE_CX, RE_DIV_CX, RE_NEG,
        RE_SUB, .. } := D.zt.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.zt.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_0, .. } := D.zt.fs.ra.ts.cn.cxe
  let { VSUM_SING_NUMSEG, .. } := D.zt.fs.ra.ts.cn.qvectors
  let { ASM_ARITH_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, REAL_ARITH_TAC,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx
  let { ARITH, ARITH_EQ, CONTRAPOS_THM, DE_MORGAN_THM, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core1
  let { LE_1, MULT_CLAUSES, NOT_EXISTS_THM, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_MUL_LID, REAL_OF_NUM_ADD, REAL_OF_NUM_MUL, REAL_POS, REAL_POW_2, REAL_POW_ONE,
        SQRT_1, SQRT_EQ_0, SQRT_POW_2, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core5
  let { real_div, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core6
  let { EVEN_MULT, REAL_POW_NEG, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  -- The functional equation of the Riemann zeta function.

  let RIEMANN_ZETA_FUNCTIONAL_EQUATION ← prove
   r"!s. (!n. ~(s = --Cx(&(2 * n)))) /\ (!n. ~(s = Cx(&(2 * n + 1))))
       ==> Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2)) *
           riemann_zeta s =
           Cx pi cpow (--((Cx(&1) - s) / Cx(&2))) *
           cgamma((Cx(&1) - s) / Cx(&2)) * riemann_zeta(Cx(&1) - s)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"1", ← q r"\n:num. Cx(&1)", ← q r"\n:num. Cx(&1)", ← q r"s:complex"]
      DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN) THEN
    ASM_REWRITE_TAC [DIRICHLET_LFUNCTION_TRIVIAL, ARITH_EQ] THEN
    ANTS_TAC THENL
     [X_GEN_TAC (← q r"n:num") THEN
      REWRITE_TAC [VSUM_SING_NUMSEG, COMPLEX_MUL_LID, CX_INJ] THEN
      SUBGOAL_THEN (← q r"&2 * pi * &1 * &n / &1 = &(2 * n) * pi") SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC,
        REWRITE_TAC [COS_NPI, REAL_POW_NEG, EVEN_MULT, ARITH, REAL_POW_ONE]],
      ALL_TAC] THEN
    REWRITE_TAC [SQRT_1, COMPLEX_MUL_LID] THEN
    SUBGOAL_THEN (← q r"!z. Cx(&1 / pi) cpow z = Cx pi cpow (--z)")
     (fun th => REWRITE_TAC [th])
    THENL
     [GEN_TAC THEN REWRITE_TAC [CPOW_NEG, real_div, REAL_MUL_LID] THEN
      MATCH_MP_TAC CPOW_CX_INV THEN REWRITE_TAC [PI_POS_LE],
      ALL_TAC] THEN
    CONV_TAC COMPLEX_RING))

  let RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT ← prove
   r"!s. (!n. ~(s = Cx(&n)))
       ==> riemann_zeta s =
           Cx(&2) cpow s * Cx pi cpow (s - Cx(&1)) *
           csin(Cx pi * s / Cx(&2)) * cgamma(Cx(&1) - s) *
           riemann_zeta(Cx(&1) - s)"
   (← do pure (
    GEN_TAC THEN DISCH_TAC THEN
    ASM_CASES_TAC (← q r"?n. 1 <= n /\ s = --Cx(&(2 * n))") THENL
     [FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"n:num") STRIP_ASSUME_TAC) THEN
      ASM_SIMP_TAC [RIEMANN_ZETA_NEG_EVEN] THEN
      SUBGOAL_THEN (← q r"Cx pi * --Cx(&(2 * n)) / Cx(&2) = --Cx(&n * pi)")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, CX_MUL] THEN
        CONV_TAC COMPLEX_FIELD,
        REWRITE_TAC [CSIN_NEG, ← GSYM CX_SIN, SIN_NPI, CX_NEG, COMPLEX_NEG_0,
                     COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO]],
      ALL_TAC] THEN
    MP_TAC (← SPEC (← q r"s:complex") RIEMANN_ZETA_FUNCTIONAL_EQUATION) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THENL
       [ASM_CASES_TAC (← q r"n = 0") THENL
         [ASM_REWRITE_TAC [MULT_CLAUSES, COMPLEX_NEG_0],
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num") o
            GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
          ASM_SIMP_TAC [LE_1]],
        ASM_REWRITE_TAC []],
      ALL_TAC] THEN
    MP_TAC (← SPEC (← q r"s / Cx(&2)") CGAMMA_REFLECTION) THEN
    MP_TAC (← SPEC (← q r"(Cx(&1) - s) / Cx(&2)") CGAMMA_LEGENDRE) THEN
    SUBGOAL_THEN
     (← q r"(Cx(&1) - s) / Cx(&2) + Cx(&1) / Cx(&2) = Cx(&1) - s / Cx(&2) /\
      Cx(&1) - Cx(&2) * (Cx(&1) - s) / Cx(&2) = s /\
      Cx(&2) * (Cx(&1) - s) / Cx(&2) = Cx(&1) - s /\
      Cx pi * s / Cx(&2) = Cx pi * (s / Cx(&2))")
     (fun th => REWRITE_TAC [th])
    THENL [CONV_TAC COMPLEX_FIELD, ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"~(cgamma(s / Cx(&2)) = Cx(&0)) /\
      ~(cgamma(Cx(&1) - s / Cx(&2)) = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC [CGAMMA_EQ_0, NOT_EXISTS_THM] THEN
      CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THENL
       [ASM_CASES_TAC (← q r"n = 0") THENL
         [ASM_REWRITE_TAC [COMPLEX_ADD_RID] THEN
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0") o check (HolCore.Basics.is_forall o concl)) THEN
          CONV_TAC COMPLEX_FIELD,
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num") o
            GEN_REWRITE_RULE I [NOT_EXISTS_THM]) THEN
          ASM_SIMP_TAC [LE_1, ← GSYM REAL_OF_NUM_MUL, CX_MUL] THEN
          CONV_TAC COMPLEX_FIELD],
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"2 * n + 2") o
          check (HolCore.Basics.is_forall o concl)) THEN
        REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, ← GSYM REAL_OF_NUM_ADD, CX_MUL,
                     CX_ADD] THEN
        CONV_TAC COMPLEX_FIELD],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"Cx pi cpow (s - Cx(&1)) =
      Cx pi cpow (--((Cx(&1) - s) / Cx(&2))) *
      inv(Cx pi cpow (--(s / Cx(&2)))) * inv(Cx(sqrt pi)) /\
      Cx(sqrt pi) * Cx(sqrt pi) = Cx pi /\
      ~(Cx(sqrt pi) = Cx(&0)) /\ ~(Cx pi = Cx(&0)) /\
      ~(Cx pi cpow (--(s / Cx(&2))) = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC [CPOW_EQ_0, CX_INJ, PI_NZ, SQRT_EQ_0, ← GSYM CX_MUL] THEN
      SIMP_TAC [← GSYM REAL_POW_2, SQRT_POW_2, PI_POS_LE] THEN
      SUBGOAL_THEN (← q r"Cx(sqrt pi) = Cx pi cpow Cx(&1 / &2)") SUBST1_TAC THENL
       [SIMP_TAC [← GSYM CX_RPOW, PI_POS, RPOW_SQRT, PI_POS_LE], ALL_TAC] THEN
      REWRITE_TAC [← GSYM CPOW_NEG, ← GSYM CPOW_ADD] THEN AP_TERM_TAC THEN
      REWRITE_TAC [CX_DIV] THEN CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN
    ASM_CASES_TAC (← q r"csin(Cx pi * s / Cx(&2)) = Cx(&0)") THENL
     [ASM_REWRITE_TAC [COMPLEX_ENTIRE, ← prove
       r"!z. z / Cx(&0) = Cx(&0)"
        (REWRITE_TAC [complex_div, COMPLEX_INV_0, COMPLEX_MUL_RZERO])],
      ALL_TAC] THEN
    POP_ASSUM MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [← q r"~(cgamma(s / Cx(&2)) = Cx(&0))",
      ← q r"~(cgamma(Cx(&1) - s / Cx(&2)) = Cx(&0))",
      ← q r"Cx(sqrt pi) * Cx(sqrt pi) = Cx pi",
      ← q r"~(Cx(sqrt pi) = Cx(&0))", ← q r"~(Cx pi = Cx(&0))",
      ← q r"~(Cx pi cpow (--(s / Cx(&2))) = Cx(&0))"] THEN
    MAP_EVERY SPEC_TAC
     [(← q r"csin(Cx pi * s / Cx(&2))", ← q r"S:complex"),
      (← q r"cgamma(s / Cx(&2))", ← q r"G1:complex"),
      (← q r"cgamma((Cx(&1) - s) / Cx(&2))", ← q r"G2:complex"),
      (← q r"cgamma(Cx(&1) - s / Cx(&2))", ← q r"G3:complex"),
      (← q r"cgamma(Cx(&1) - s)", ← q r"G4:complex"),
      (← q r"riemann_zeta(Cx(&1) - s)", ← q r"Z':complex"),
      (← q r"riemann_zeta s", ← q r"Z:complex"),
      (← q r"Cx pi cpow (--((Cx(&1) - s) / Cx(&2)))", ← q r"B:complex"),
      (← q r"Cx pi cpow (--(s / Cx(&2)))", ← q r"A:complex"),
      (← q r"Cx(&2) cpow s", ← q r"W:complex"),
      (← q r"Cx(sqrt pi)", ← q r"R:complex"),
      (← q r"Cx pi", ← q r"p:complex")] THEN
    CONV_TAC COMPLEX_FIELD))

  -- Zeros of the Riemann zeta function: those with Re s < 0 are the negative
  -- even integers (the gamma factors have no zero, and zeta has none with
  -- Re s > 1), and those with 0 < Re s < 1 are symmetric about the point 1/2.

  let RIEMANN_ZETA_REFLECT_EQ_0 ← prove
   r"!s. &0 < Re s /\ Re s < &1
       ==> (riemann_zeta(Cx(&1) - s) = Cx(&0) <=> riemann_zeta s = Cx(&0))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"s:complex") RIEMANN_ZETA_FUNCTIONAL_EQUATION) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
      REWRITE_TAC [RE_NEG, RE_CX, ← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
      MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"~(cgamma(s / Cx(&2)) = Cx(&0)) /\
      ~(cgamma((Cx(&1) - s) / Cx(&2)) = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC CGAMMA_NONZERO_RE_POS THEN
      REWRITE_TAC [RE_DIV_CX, RE_SUB, RE_CX] THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!z. ~(Cx pi cpow z = Cx(&0))")
    ASSUME_TAC THENL
     [REWRITE_TAC [CPOW_EQ_0, CX_INJ, PI_NZ], ALL_TAC] THEN
    DISCH_THEN (MP_TAC o AP_TERM (← q r"\z:complex. z = Cx(&0)")) THEN
    ASM_REWRITE_TAC [COMPLEX_ENTIRE] THEN MESON_TAC []))

  let RIEMANN_ZETA_EQ_0_RE_NEG ← prove
   r"!s. Re s < &0
       ==> (riemann_zeta s = Cx(&0) <=> ?n. 1 <= n /\ s = --Cx(&(2 * n)))"
   (← do pure (
    REPEAT STRIP_TAC THEN EQ_TAC THENL
     [ALL_TAC, MESON_TAC [RIEMANN_ZETA_NEG_EVEN]] THEN
    ONCE_REWRITE_TAC [← GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC [NOT_EXISTS_THM, ← TAUT (← q r"~(a /\ b) <=> a ==> ~b")] THEN
    DISCH_TAC THEN
    ASM_CASES_TAC (← q r"s = Cx(&0)") THENL
     [ASM_REWRITE_TAC [RIEMANN_ZETA_0] THEN CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    MP_TAC (← SPEC (← q r"s:complex") RIEMANN_ZETA_FUNCTIONAL_EQUATION) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THENL
       [ASM_CASES_TAC (← q r"n = 0") THENL
         [ASM_REWRITE_TAC [MULT_CLAUSES, COMPLEX_NEG_0],
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC],
        DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
        REWRITE_TAC [RE_CX, ← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
        MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"~(cgamma((Cx(&1) - s) / Cx(&2)) = Cx(&0)) /\
      ~(riemann_zeta(Cx(&1) - s) = Cx(&0)) /\
      ~(Cx pi cpow (--((Cx(&1) - s) / Cx(&2))) = Cx(&0))")
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC CGAMMA_NONZERO_RE_POS THEN
        REWRITE_TAC [RE_DIV_CX, RE_SUB, RE_CX] THEN ASM_REAL_ARITH_TAC,
        MATCH_MP_TAC RIEMANN_ZETA_NONZERO_RE_GT_1 THEN
        REWRITE_TAC [RE_SUB, RE_CX] THEN ASM_REAL_ARITH_TAC,
        REWRITE_TAC [CPOW_EQ_0, CX_INJ, PI_NZ]],
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o AP_TERM (← q r"\z:complex. z = Cx(&0)")) THEN
    ASM_REWRITE_TAC [COMPLEX_ENTIRE, DE_MORGAN_THM] THEN SIMP_TAC []))

  -- @@RETURN BEGIN
  pure { RIEMANN_ZETA_FUNCTIONAL_EQUATION, RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT,
         RIEMANN_ZETA_REFLECT_EQ_0, RIEMANN_ZETA_EQ_0_RE_NEG }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Odd periodic sequences: the residue form of theta inversion and the theta -/
/- relation.  (zeta_functional_equation.ml 1317-1538)                        -/
/- ------------------------------------------------------------------------- -/

structure ZFE where
  -- @@FIELDS
  THETA_INVERSION_ODD_RESIDUE : thm
  PERIODIC_THETA_ODD : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZFE [HolBase] (D : ZetaFunctionalEquationDeps) (BZFA : ZFA) (BZFB : ZFB) :
    ExceptT String IO ZFE := do
  -- @@SCOPE BEGIN
  let { SERIES_RESIDUE_REFLECTION, SUMMABLE_QUADRATIC_EXP_SERIES, .. } := BZFA
  let { PERIODIC_SINE_TRANSFORM, .. } := BZFB
  let { PERIODIC_NORM_BOUND, .. } := D.ztc
  let { THETA_INVERSION_ODD, .. } := D.poc
  let { SERIES_VSUM_FINITE, .. } := D.qtopology
  let { REAL_SERIES_LMUL, REAL_SUMS_COMPLEX, REAL_SUMS_INFSUM, .. } := D.zt.fs.rzc
  let { CX_EXP, .. } := D.zt.fs.ra.tsb
  let { CPOW_NEG_THREE_HALVES, .. } := D.zt.fs.ra.tsag
  let { INFSUM_COMPLEX_LMUL, SERIES_COMPLEX_LMUL, .. } := D.zt.fs.ra.ts.knc
  let { SERIES_TERMS_TOZERO, .. } := D.zt.fs.ra.ts.qtopology
  let { complex_sub, .. } := D.zt.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_RID, COMPLEX_MUL_AC, COMPLEX_MUL_LID, COMPLEX_MUL_LNEG,
        COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO, .. } := D.zt.fs.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, COMPLEX_VEC_0, CX_MUL, CX_NEG, CX_SUB, .. } := D.zt.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.zt.fs.ra.ts.cn.cxd
  let { COMPLEX_NORM_MUL, .. } := D.zt.fs.ra.ts.cn.cxf
  let { VSUM_COMPLEX_LMUL, VSUM_COMPLEX_RMUL, .. } := D.zt.fs.ra.ts.cn.cxi
  let { INFSUM_UNIQUE, summable, .. } := D.zt.fs.ra.ts.cn.qtopology
  let { SERIES_UNIQUE, .. } := D.zt.fs.ra.ts.cn.ms.qtopology2
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, REAL_FIELD, .. } := D.zt.fs.ra.ts.cn.cx.cvx
  let { REAL_POW_1, .. } := D.zt.fs.ra.ts.cn.cx.cpx
  let { EQ_IMP, FINITE_NUMSEG, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core2
  let { IN_NUMSEG, LE_1, REAL_ABS_NUM, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_MUL, REAL_LE_LMUL, REAL_LE_REFL, REAL_LT_INV_EQ, REAL_LT_MUL,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_AC, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_RINV, REAL_MUL_SYM,
        REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_OF_NUM_SUB,
        REAL_POS, REAL_SUB_LDISTRIB, SQRT_MUL, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core6
  let { VSUM_EQ, .. } := D.zt.fs.ra.ts.cn.cx.cvx.vec4
  -- @@SCOPE END

  -- Odd periodic sequences: the theta relation and the functional equation.

  let THETA_INVERSION_ODD_RESIDUE ← prove
   r"!q r t.
        ~(q = 0) /\ r <= q /\ &0 < t
        ==> real_summable (from 1)
              (\k. &k * sin(&2 * pi * &r * &k / &q) *
                   exp(--((pi * &k pow 2 / &q) * inv t))) /\
            ((\m. &(r + m * q) * exp(--((pi * &(r + m * q) pow 2 / &q) * t)) -
                  &((q - r) + m * q) *
                  exp(--((pi * &((q - r) + m * q) pow 2 / &q) * t)))
             real_sums
             &2 * inv(t * sqrt(&q * t)) *
             real_infsum (from 1)
                (\k. &k * sin(&2 * pi * &r * &k / &q) *
                     exp(--((pi * &k pow 2 / &q) * inv t)))) (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(&q = &0) /\ &0 < &q /\ ~(t = &0)") STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC [REAL_OF_NUM_EQ, REAL_OF_NUM_LT, LE_1] THEN
      ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"&q * t", ← q r"&r / &q"] THETA_INVERSION_ODD) THEN
    ASM_SIMP_TAC [REAL_LT_MUL] THEN
    SUBGOAL_THEN
     (← q r"(\n. &n * exp(--(pi * &n pow 2 / (&q * t))) *
           sin(&2 * pi * &n * &r / &q)) =
      (\k. &k * sin(&2 * pi * &r * &k / &q) *
           exp(--((pi * &k pow 2 / &q) * inv t))) /\
      (\n. (&n + &r / &q) * exp(--(pi * (&q * t) * (&n + &r / &q) pow 2)) -
           (&n + &1 - &r / &q) *
           exp(--(pi * (&q * t) * (&n + &1 - &r / &q) pow 2))) =
      (\m. inv(&q) *
           (&(r + m * q) * exp(--((pi * &(r + m * q) pow 2 / &q) * t)) -
            &((q - r) + m * q) *
            exp(--((pi * &((q - r) + m * q) pow 2 / &q) * t))))")
     (CONJUNCTS_THEN SUBST1_TAC) THENL
     [ALL_TAC,
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"&q") o MATCH_MP REAL_SERIES_LMUL) THEN
      ASM_SIMP_TAC [REAL_MUL_ASSOC, REAL_MUL_RINV, REAL_MUL_LID] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [← GSYM REAL_MUL_ASSOC] THEN
      SUBGOAL_THEN (← q r"&q * &2 * inv((&q * t) * sqrt(&q * t)) =
                    &2 * inv(t * sqrt(&q * t))")
       (fun th => tactic_of do pure (REWRITE_TAC [REAL_MUL_ASSOC, th] THEN
                  REWRITE_TAC [← GSYM REAL_MUL_ASSOC, th])) THEN
      REWRITE_TAC [REAL_INV_MUL] THEN
      MAP_EVERY UNDISCH_TAC [← q r"~(&q = &0)", ← q r"~(t = &0)"] THEN
      CONV_TAC REAL_FIELD] THEN
    REWRITE_TAC [FUN_EQ_THM] THEN CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THENL
     [AP_TERM_TAC THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      BINOP_TAC THEN AP_TERM_TAC THENL
       [AP_TERM_TAC THEN
        MAP_EVERY UNDISCH_TAC [← q r"~(&q = &0)", ← q r"~(t = &0)"] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [real_div, REAL_MUL_AC]],
      ASM_SIMP_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL,
                    ← GSYM REAL_OF_NUM_SUB] THEN
      REWRITE_TAC [REAL_SUB_LDISTRIB, REAL_MUL_ASSOC] THEN
      BINOP_TAC THEN BINOP_TAC THENL
       [UNDISCH_TAC (← q r"~(&q = &0)") THEN CONV_TAC REAL_FIELD,
        AP_TERM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC (← q r"~(&q = &0)") THEN CONV_TAC REAL_FIELD,
        UNDISCH_TAC (← q r"~(&q = &0)") THEN CONV_TAC REAL_FIELD,
        AP_TERM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC (← q r"~(&q = &0)") THEN CONV_TAC REAL_FIELD]]))

  let PERIODIC_THETA_ODD ← prove
   r"!q c chat t.
        ~(q = 0) /\ (!n. c(n + q) = c n) /\
        (!n. n <= q ==> c(q - n) = --(c n)) /\
        (!n. chat n =
             vsum(1..q) (\r. c r * Cx(sin(&2 * pi * &r * &n / &q)))) /\
        &0 < t
        ==> infsum (from 1)
              (\n. (Cx(&2) * Cx(&n) * c n) *
                   cexp(--Cx((pi * &n pow 2 / &q) * t))) =
            Cx(inv(sqrt(&q))) * Cx t cpow (--Cx(&3 / &2)) *
            infsum (from 1)
              (\n. (Cx(&2) * Cx(&n) * chat n) *
                   cexp(--Cx((pi * &n pow 2 / &q) * inv t)))"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"?B. (!n. 1 <= n ==> norm(Cx(&n) * (c:num->complex) n) <= B * &n pow 1) /\
          (!n. 1 <= n ==> norm(Cx(&n) * (chat:num->complex) n) <= B * &n pow 1)")
    STRIP_ASSUME_TAC THENL
     [EXISTS_TAC (← q r"sum(1..q) (\r. norm((c:num->complex) r))") THEN
      REWRITE_TAC [REAL_POW_1, COMPLEX_NORM_MUL, COMPLEX_NORM_CX,
                   REAL_ABS_NUM] THEN
      CONJ_TAC THEN REPEAT STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_POS] THENL
       [ASM_MESON_TAC [PERIODIC_NORM_BOUND],
        ASM_MESON_TAC [PERIODIC_SINE_TRANSFORM]],
      ALL_TAC] THEN
    UNDISCH_THEN
     (← q r"!n. chat n = vsum(1..q) (\r. c r * Cx(sin(&2 * pi * &r * &n / &q)))")
     (LABEL_TAC "chat" o GSYM) THEN
    ABBREV_TAC (← q r"w = \n. Cx(&n) * cexp(--Cx((pi * &n pow 2 / &q) * t))") THEN
    SUBGOAL_THEN
     (← q r"summable (from 1) (\n. (c:num->complex) n * w n) /\
      (w --> Cx(&0)) sequentially /\
      summable (from 1)
        (\k. (Cx(&k) * (chat:num->complex) k) *
             cexp(--Cx((pi * &k pow 2 / &q) * inv t)))")
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL
       [MP_TAC (← ISPECL [← q r"q:num", ← q r"\n. Cx(&n) * (c:num->complex) n", ← q r"B:real",
                          ← q r"1", ← q r"t:real"] SUMMABLE_QUADRATIC_EXP_SERIES) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o CONJUNCT2) THEN
        REWRITE_TAC [COMPLEX_MUL_AC],
        MP_TAC (← ISPECL [← q r"q:num", ← q r"\n:num. Cx(&n)", ← q r"&1", ← q r"1",
                          ← q r"t:real"]
          SUMMABLE_QUADRATIC_EXP_SERIES) THEN
        ASM_REWRITE_TAC [REAL_POW_1, REAL_MUL_LID, COMPLEX_NORM_CX,
                         REAL_ABS_NUM, REAL_LE_REFL] THEN
        DISCH_THEN (MP_TAC o CONJUNCT2) THEN REWRITE_TAC [summable] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"l:complex") MP_TAC) THEN
        DISCH_THEN (MP_TAC o MATCH_MP SERIES_TERMS_TOZERO) THEN
        REWRITE_TAC [COMPLEX_VEC_0],
        MP_TAC (← ISPECL
         [← q r"q:num", ← q r"\n. Cx(&n) * (chat:num->complex) n", ← q r"B:real", ← q r"1",
          ← q r"inv(t:real)"] SUMMABLE_QUADRATIC_EXP_SERIES) THEN
        ASM_REWRITE_TAC [REAL_LT_INV_EQ] THEN
        DISCH_THEN (ACCEPT_TAC o CONJUNCT2)],
      ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"q:num", ← q r"c:num->complex", ← q r"w:num->complex",
                      ← q r"--Cx(&1)"]
      SERIES_RESIDUE_REFLECTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [COMPLEX_MUL_LNEG, COMPLEX_MUL_LID],
      REWRITE_TAC [COMPLEX_MUL_LNEG, COMPLEX_MUL_LID] THEN
      DISCH_THEN (LABEL_TAC "R")] THEN
    ABBREV_TAC
     (← q r"S = \r. real_infsum (from 1)
                (\k. &k * sin(&2 * pi * &r * &k / &q) *
                     exp(--((pi * &k pow 2 / &q) * inv t)))") THEN
    SUBGOAL_THEN
     (← q r"!r. 1 <= r /\ r <= q
          ==> ((\m. (c:num->complex) r * (w(r + m * q) + --(w((q - r) + m * q))))
               sums c r * Cx(&2 * inv(t * sqrt(&q * t)) * S r)) (from 0) /\
              ((\k. c r * Cx(&k) * Cx(sin(&2 * pi * &r * &k / &q)) *
                    cexp(--Cx((pi * &k pow 2 / &q) * inv t)))
               sums c r * Cx(S r)) (from 1)")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"r:num") THEN STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"q:num", ← q r"r:num", ← q r"t:real"]
        THETA_INVERSION_ODD_RESIDUE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      EXPAND_TAC "S" THEN REWRITE_TAC [] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [← GSYM REAL_SUMS_INFSUM] THEN
      REWRITE_TAC [REAL_SUMS_COMPLEX, o_DEF] THEN
      DISCH_THEN (CONJUNCTS_THEN (MP_TAC o SPEC (← q r"(c:num->complex) r") o
        MATCH_MP SERIES_COMPLEX_LMUL)) THEN
      EXPAND_TAC "w" THEN
      REWRITE_TAC [CX_SUB, CX_MUL, CX_EXP, CX_NEG, complex_sub] THEN
      SIMP_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"Cx(&2) * infsum (from 1) (\n. (c:num->complex) n * w n) + c 0 * w 0 =
      vsum(1..q) (\r. c r * Cx(&2 * inv(t * sqrt(&q * t)) * S r))")
    MP_TAC THENL
     [MATCH_MP_TAC SERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [← q r"\m. vsum(1..q)
              (\r. (c:num->complex) r *
                   (w(r + m * q) + --(w((q - r) + m * q))))",
        ← q r"from 0"] THEN
      ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC SERIES_VSUM_FINITE THEN
      ASM_SIMP_TAC [FINITE_NUMSEG, IN_NUMSEG],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"infsum (from 1)
        (\k. (Cx(&k) * (chat:num->complex) k) *
             cexp(--Cx((pi * &k pow 2 / &q) * inv t))) =
      vsum(1..q) (\r. c r * Cx(S r))")
    MP_TAC THENL
     [MATCH_MP_TAC INFSUM_UNIQUE THEN
      SUBGOAL_THEN
       (← q r"(\k. (Cx(&k) * (chat:num->complex) k) *
             cexp(--Cx((pi * &k pow 2 / &q) * inv t))) =
        (\k. vsum(1..q)
              (\r. c r * Cx(&k) * Cx(sin(&2 * pi * &r * &k / &q)) *
                   cexp(--Cx((pi * &k pow 2 / &q) * inv t))))")
      SUBST1_TAC THENL
       [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN
        USE_THEN "chat" (fun th => tactic_of do pure (REWRITE_TAC [← GSYM th])) THEN
        SIMP_TAC [← GSYM VSUM_COMPLEX_RMUL, ← GSYM VSUM_COMPLEX_LMUL,
                  FINITE_NUMSEG] THEN
        MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC [COMPLEX_MUL_AC],
        MATCH_MP_TAC SERIES_VSUM_FINITE THEN
        ASM_SIMP_TAC [FINITE_NUMSEG, IN_NUMSEG]],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"(\n. (Cx(&2) * Cx(&n) * c n) * cexp(--Cx((pi * &n pow 2 / &q) * t))) =
      (\n. Cx(&2) * c n * w n) /\
      (\n. (Cx(&2) * Cx(&n) * (chat:num->complex) n) *
           cexp(--Cx((pi * &n pow 2 / &q) * inv t))) =
      (\n. Cx(&2) * (Cx(&n) * chat n) *
           cexp(--Cx((pi * &n pow 2 / &q) * inv t))) /\
      w 0 = Cx(&0) /\
      Cx(inv(t * sqrt(&q * t))) =
      Cx(inv(sqrt(&q))) * Cx t cpow (--Cx(&3 / &2))")
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [EXPAND_TAC "w" THEN REWRITE_TAC [FUN_EQ_THM, COMPLEX_MUL_AC],
        REWRITE_TAC [FUN_EQ_THM, COMPLEX_MUL_AC],
        EXPAND_TAC "w" THEN REWRITE_TAC [COMPLEX_MUL_LZERO],
        ASM_SIMP_TAC [CPOW_NEG_THREE_HALVES, SQRT_MUL, REAL_INV_MUL, CX_MUL] THEN
        REWRITE_TAC [COMPLEX_MUL_AC]],
      ALL_TAC] THEN
    ASM_SIMP_TAC [INFSUM_COMPLEX_LMUL] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [CX_MUL] THEN
    ASM_REWRITE_TAC [] THEN
    SIMP_TAC [← GSYM VSUM_COMPLEX_LMUL, FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
    CONV_TAC COMPLEX_RING))

  -- @@RETURN BEGIN
  pure { THETA_INVERSION_ODD_RESIDUE, PERIODIC_THETA_ODD }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The functional equation of the Dirichlet L-function of an odd periodic    -/
/- sequence; trivial zeros: values at nonpositive integers by parity.        -/
/- (zeta_functional_equation.ml 1539-1787)                                   -/
/- ------------------------------------------------------------------------- -/

structure ZFF where
  -- @@FIELDS
  DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_ODD : thm
  VSUM_ANTISYMMETRIC_ZERO : thm
  DIRICHLET_LFUNCTION_NEG_ODD : thm
  DIRICHLET_LFUNCTION_NEG_EVEN : thm
  DIRICHLET_LFUNCTION_0_EVEN : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZFF [HolBase] (D : ZetaFunctionalEquationDeps) (BZFB : ZFB) (BZFE : ZFE) :
    ExceptT String IO ZFF := do
  -- @@SCOPE BEGIN
  let { ODD_PERIODIC_VSUM_ZERO, PERIODIC_SINE_TRANSFORM, PERIODIC_SINE_TRANSFORM_ODD,
        THETA_PAIR_FUNCTIONAL_EQUATION, .. } := BZFB
  let { PERIODIC_THETA_ODD, .. } := BZFE
  let { DIRICHLET_LFUNCTION_NEG_NUM, DIRICHLET_LFUNCTION_SUMS,
        HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM, PERIODIC_NORM_BOUND, .. } := D.ztc
  let { VSUM_INJECTION, .. } := D.qvectors
  let { BERNOULLI_CONV, .. } := D.zt.fs.rzbn
  let { BERNOULLI_1_0, BERNOULLI_NUMBER_ZERO, BERNOULLI_REFLECT, .. } := D.zt.fs.rzbo
  let { CPOW_EQ_0, CPOW_N, CPOW_SUB, .. } := D.zt.fs.ra.tso
  let { SERIES_COMPLEX_LMUL, .. } := D.zt.fs.ra.ts.knc
  let { HOLOMORPHIC_ON_COMPOSE_GEN, HOLOMORPHIC_ON_CONST, HOLOMORPHIC_ON_ID,
        HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_SUB, .. } := D.zt.fs.ra.ts.knh
  let { VSUM_CLAUSES_RIGHT, .. } := D.zt.fs.ra.ts.qvectors
  let { ODD_ADD, ODD_MULT, .. } := D.zt.fs.ra.ts.qsession
  let { IN_FROM, .. } := D.zt.fs.ra.ts.qmisc
  let { complex_pow, .. } := D.zt.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_RID, COMPLEX_MUL_LNEG, COMPLEX_MUL_LZERO, COMPLEX_MUL_RNEG,
        COMPLEX_MUL_RZERO, COMPLEX_NEG_0, .. } := D.zt.fs.ra.ts.cn.cxb
  let { COMPLEX_ENTIRE, COMPLEX_NORM_CX, COMPLEX_POW_1, CX_ADD, CX_DIV, CX_INJ, CX_INV,
        CX_MUL, CX_NEG, RE_CX, RE_MUL_CX, RE_SUB, .. } := D.zt.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.zt.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.zt.fs.ra.ts.cn.cxe
  let { COMPLEX_DIV_1, COMPLEX_NORM_MUL, .. } := D.zt.fs.ra.ts.cn.cxf
  let { SUMS_EQ, .. } := D.zt.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC,
        REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, REAL_RAT_REDUCE_CONV, VECTOR_ARITH,
        VECTOR_ARITH_TAC, .. } := D.zt.fs.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, LE_0, REAL_POW_1, SUB_0, .. } := D.zt.fs.ra.ts.cn.cx.cpx
  let { ARITH, DIFF_EMPTY, FINITE_EMPTY, FINITE_NUMSEG,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core1
  let { IMP_CONJ, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core2
  let { IN_NUMSEG, IN_UNIV, LE_1, LT_IMP_LE, NOT_IN_EMPTY, REAL_ABS_NUM, REAL_DIV_REFL,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_EQ_0, REAL_LE_LMUL, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LID, REAL_MUL_RZERO, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_MUL,
        REAL_OF_NUM_SUB, REAL_POS, REAL_POW_ONE, SQRT_EQ_0,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core6
  let { VSUM_EQ, VSUM_NEG, .. } := D.zt.fs.ra.ts.cn.cx.cvx.vec4
  let { REAL_INV_INV, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.qsession
  let { EVEN_ADD, EVEN_MULT, REAL_POW_NEG, .. } := D.zt.fs.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  let DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_ODD ← prove
   r"!q c chat s.
      ~(q = 0) /\ (!n. c(n + q) = c n) /\
      (!n. n <= q ==> c(q - n) = --(c n)) /\
      (!n. chat n = vsum(1..q) (\r. c r * Cx(sin(&2 * pi * &r * &n / &q)))) /\
      (!n. ~(s = --Cx(&(2 * n + 1)))) /\ (!n. ~(s = Cx(&(2 * n + 2))))
      ==> cgamma((Cx(&2) - s) / Cx(&2)) *
          Cx(&q / pi) cpow ((Cx(&2) - s) / Cx(&2)) *
          dirichlet_lfunction q chat (Cx(&1) - s) =
          Cx(sqrt(&q)) * cgamma((s + Cx(&1)) / Cx(&2)) *
          Cx(&q / pi) cpow ((s + Cx(&1)) / Cx(&2)) *
          dirichlet_lfunction q c s"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"q:num", ← q r"c:num->complex", ← q r"chat:num->complex"]
      PERIODIC_SINE_TRANSFORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC [], STRIP_TAC] THEN
    MP_TAC (← SPECL [← q r"q:num", ← q r"c:num->complex", ← q r"chat:num->complex"]
      PERIODIC_SINE_TRANSFORM_ODD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC [], DISCH_TAC] THEN
    SUBGOAL_THEN
     (← q r"!t. &0 < t
          ==> infsum (from 1)
                (\n. (Cx(&2) * Cx(&n) * c n) *
                     cexp(--Cx((pi * &n pow 2 / &q) * t))) =
              Cx(inv(sqrt(&q))) * Cx t cpow (--Cx(&3 / &2)) *
              infsum (from 1)
                (\n. (Cx(&2) * Cx(&n) * chat n) *
                     cexp(--Cx((pi * &n pow 2 / &q) * inv t)))")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERIODIC_THETA_ODD THEN
      ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    UNDISCH_THEN
     (← q r"!n. chat n = vsum(1..q) (\r. c r * Cx(sin(&2 * pi * &r * &n / &q)))")
     (K ALL_TAC) THEN
    SUBGOAL_THEN
     (← q r"vsum(1..q) (c:num->complex) = Cx(&0) /\
      vsum(1..q) (chat:num->complex) = Cx(&0)")
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC ODD_PERIODIC_VSUM_ZERO THEN
      ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"q:num", ← q r"\n. Cx(&2) * Cx(&n) * (c:num->complex) n",
      ← q r"\n. Cx(&2) * Cx(&n) * (chat:num->complex) n",
      ← q r"Cx(&0)", ← q r"Cx(&0)",
      ← q r"Cx(inv(sqrt(&q)))", ← q r"&3 / &2",
      ← q r"&2 * sum(1..q) (\r. norm((c:num->complex) r))", ← q r"1",
      ← q r"\u. Cx(&2) * dirichlet_lfunction q c (Cx(&2) * u - Cx(&1))",
      ← q r"\u. Cx(&2) * dirichlet_lfunction q chat (Cx(&2) * u - Cx(&1))",
      ← q r"{}:complex->bool", ← q r"&3 / &2"] THETA_PAIR_FUNCTIONAL_EQUATION) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC [FINITE_EMPTY, CX_INJ, REAL_INV_EQ_0, SQRT_EQ_0,
                    REAL_OF_NUM_EQ, COMPLEX_ADD_RID, DIFF_EMPTY] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [REAL_POW_1, COMPLEX_NORM_MUL, COMPLEX_NORM_CX,
                   REAL_ABS_NUM] THEN
      REPEAT CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN
        REWRITE_TAC [← REAL_ARITH
         (← q r"&2 * n * x <= (&2 * b) * n <=> n * x <= n * b")] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_POS] THEN
        ASM_MESON_TAC [PERIODIC_NORM_BOUND],
        REPEAT STRIP_TAC THEN
        REWRITE_TAC [← REAL_ARITH
         (← q r"&2 * n * x <= (&2 * b) * n <=> n * x <= n * b")] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [REAL_POS],
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
        MP_TAC (← ISPECL
         [← q r"\u:complex. Cx(&2) * u - Cx(&1)", ← q r"dirichlet_lfunction q c",
          ← q r"(:complex)", ← q r"(:complex)"] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
        REWRITE_TAC [o_DEF, IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
        SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_CONST,
                  HOLOMORPHIC_ON_ID] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM THEN
        ASM_REWRITE_TAC [],
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
        REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
        MP_TAC (← ISPECL
         [← q r"\u:complex. Cx(&2) * u - Cx(&1)", ← q r"dirichlet_lfunction q chat",
          ← q r"(:complex)", ← q r"(:complex)"] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
        REWRITE_TAC [o_DEF, IN_UNIV] THEN DISCH_THEN MATCH_MP_TAC THEN
        SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_CONST,
                  HOLOMORPHIC_ON_ID] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_DIRICHLET_LFUNCTION_ZEROSUM THEN
        ASM_REWRITE_TAC [],
        X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
        MP_TAC (← SPECL [← q r"q:num", ← q r"c:num->complex", ← q r"Cx(&2) * u - Cx(&1)"]
          DIRICHLET_LFUNCTION_SUMS) THEN
        ASM_REWRITE_TAC [RE_SUB, RE_MUL_CX, RE_CX] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&2)") o MATCH_MP SERIES_COMPLEX_LMUL) THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        REWRITE_TAC [IN_FROM] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
        ASM_SIMP_TAC [CPOW_SUB, CPOW_N, CX_INJ, REAL_OF_NUM_EQ, LE_1,
                      COMPLEX_POW_1] THEN
        SUBGOAL_THEN
         (← q r"~(Cx(&n) = Cx(&0)) /\ ~(Cx(&n) cpow (Cx(&2) * u) = Cx(&0))")
        MP_TAC THENL
         [ASM_SIMP_TAC [CPOW_EQ_0, CX_INJ, REAL_OF_NUM_EQ, LE_1], ALL_TAC] THEN
        SPEC_TAC (← q r"Cx(&n) cpow (Cx(&2) * u)", ← q r"y:complex") THEN
        SPEC_TAC (← q r"Cx(&n)", ← q r"x:complex") THEN CONV_TAC COMPLEX_FIELD,
        X_GEN_TAC (← q r"u:complex") THEN DISCH_TAC THEN
        MP_TAC (← SPECL [← q r"q:num", ← q r"chat:num->complex", ← q r"Cx(&2) * u - Cx(&1)"]
          DIRICHLET_LFUNCTION_SUMS) THEN
        ASM_REWRITE_TAC [RE_SUB, RE_MUL_CX, RE_CX] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&2)") o MATCH_MP SERIES_COMPLEX_LMUL) THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        REWRITE_TAC [IN_FROM] THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
        ASM_SIMP_TAC [CPOW_SUB, CPOW_N, CX_INJ, REAL_OF_NUM_EQ, LE_1,
                      COMPLEX_POW_1] THEN
        SUBGOAL_THEN
         (← q r"~(Cx(&n) = Cx(&0)) /\ ~(Cx(&n) cpow (Cx(&2) * u) = Cx(&0))")
        MP_TAC THENL
         [ASM_SIMP_TAC [CPOW_EQ_0, CX_INJ, REAL_OF_NUM_EQ, LE_1], ALL_TAC] THEN
        SPEC_TAC (← q r"Cx(&n) cpow (Cx(&2) * u)", ← q r"y:complex") THEN
        SPEC_TAC (← q r"Cx(&n)", ← q r"x:complex") THEN CONV_TAC COMPLEX_FIELD],
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"(s + Cx(&1)) / Cx(&2)")) THEN
    REWRITE_TAC [NOT_IN_EMPTY] THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC (← q r"n:num") THENL
       [UNDISCH_TAC (← q r"!n. ~(s = --Cx(&(2 * n + 1)))"),
        UNDISCH_TAC (← q r"!n. ~(s = Cx(&(2 * n + 2)))")] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"n:num")) THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, ← GSYM REAL_OF_NUM_ADD, CX_MUL,
                   CX_ADD, CX_DIV] THEN
      CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"Cx(&3 / &2) - (s + Cx(&1)) / Cx(&2) = (Cx(&2) - s) / Cx(&2) /\
      Cx(&2) * (Cx(&2) - s) / Cx(&2) - Cx(&1) = Cx(&1) - s /\
      Cx(&2) * (s + Cx(&1)) / Cx(&2) - Cx(&1) = s /\
      inv(Cx(inv(sqrt(&q)))) = Cx(sqrt(&q))")
     (fun th => REWRITE_TAC [th])
    THENL
     [REWRITE_TAC [CX_DIV, ← GSYM CX_INV, REAL_INV_INV] THEN
      CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    CONV_TAC COMPLEX_RING))

  -- Trivial zeros: values at nonpositive integers by parity.

  let VSUM_ANTISYMMETRIC_ZERO ← prove
   r"!q (f:num->real^N).
        ~(q = 0) /\ (!r. 1 <= r /\ r < q ==> f(q - r) = --(f r))
        ==> vsum(1..q) f = f q"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC [VSUM_CLAUSES_RIGHT, ← ARITH_RULE (← q r"0 < q <=> ~(q = 0)"),
                  ← ARITH_RULE (← q r"1 <= q <=> ~(q = 0)")] THEN
    MATCH_MP_TAC (← VECTOR_ARITH (← q r"v:real^N = vec 0 ==> v + x = x")) THEN
    MP_TAC (← ISPECL [← q r"f:num->real^N", ← q r"\r:num. q - r", ← q r"1..q-1"]
      VSUM_INJECTION) THEN
    REWRITE_TAC [FINITE_NUMSEG, IN_NUMSEG, o_DEF] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ARITH_TAC, ALL_TAC] THEN
      REPEAT GEN_TAC THEN ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"vsum(1..q-1) (\x. (f:num->real^N)(q - x)) = --vsum(1..q-1) f")
    SUBST1_TAC THENL
     [REWRITE_TAC [← GSYM VSUM_NEG] THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC,
      VECTOR_ARITH_TAC]))

  let DIRICHLET_LFUNCTION_NEG_ODD ← prove
   r"!q c m. ~(q = 0) /\ (!n. c(n + q) = c n) /\
           (!n. n <= q ==> c(q - n) = --(c n))
           ==> dirichlet_lfunction q c (--Cx(&(2 * m + 1))) = Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC [DIRICHLET_LFUNCTION_NEG_NUM] THEN
    REWRITE_TAC [COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    MP_TAC (← ISPECL
     [← q r"q:num",
      ← q r"\r. (c:num->complex) r * Cx(bernoulli ((2 * m + 1) + 1) (&r / &q))"]
     VSUM_ANTISYMMETRIC_ZERO) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [X_GEN_TAC (← q r"r:num") THEN STRIP_TAC THEN
      ASM_SIMP_TAC [LT_IMP_LE, COMPLEX_MUL_LNEG] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, LT_IMP_LE] THEN
      SUBGOAL_THEN (← q r"(&q - &r) / &q = &1 - &r / &q") SUBST1_TAC THENL
       [UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [BERNOULLI_REFLECT, REAL_POW_NEG, EVEN_ADD, EVEN_MULT,
                     ARITH, REAL_POW_ONE, REAL_MUL_LID]],
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN (← q r"(c:num->complex) q = Cx(&0)")
       (fun th => REWRITE_TAC [th, COMPLEX_MUL_LZERO]) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0")) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0")) THEN
      REWRITE_TAC [LE_0, SUB_0, ADD_CLAUSES] THEN CONV_TAC COMPLEX_RING]))

  let DIRICHLET_LFUNCTION_NEG_EVEN ← prove
   r"!q c m. ~(q = 0) /\ (!n. n <= q ==> c(q - n) = c n) /\ 1 <= m
           ==> dirichlet_lfunction q c (--Cx(&(2 * m))) = Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC [DIRICHLET_LFUNCTION_NEG_NUM] THEN
    REWRITE_TAC [COMPLEX_ENTIRE] THEN DISJ2_TAC THEN
    MP_TAC (← ISPECL
     [← q r"q:num",
      ← q r"\r. (c:num->complex) r * Cx(bernoulli (2 * m + 1) (&r / &q))"]
     VSUM_ANTISYMMETRIC_ZERO) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [X_GEN_TAC (← q r"r:num") THEN STRIP_TAC THEN
      ASM_SIMP_TAC [LT_IMP_LE, ← GSYM COMPLEX_MUL_RNEG, ← GSYM CX_NEG] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, LT_IMP_LE] THEN
      SUBGOAL_THEN (← q r"(&q - &r) / &q = &1 - &r / &q") SUBST1_TAC THENL
       [UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [BERNOULLI_REFLECT, REAL_POW_NEG, EVEN_ADD, EVEN_MULT,
                     ARITH, REAL_POW_ONE] THEN
        REAL_ARITH_TAC],
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC [REAL_DIV_REFL, REAL_OF_NUM_EQ, BERNOULLI_1_0] THEN
      SUBGOAL_THEN (← q r"bernoulli (2 * m + 1) (&0) = &0")
       (fun th => REWRITE_TAC [th, REAL_MUL_RZERO, COMPLEX_MUL_RZERO]) THEN
      MATCH_MP_TAC BERNOULLI_NUMBER_ZERO THEN
      REWRITE_TAC [ODD_ADD, ODD_MULT, ARITH] THEN ASM_ARITH_TAC]))

  let DIRICHLET_LFUNCTION_0_EVEN ← prove
   r"!q c. ~(q = 0) /\ (!n. n <= q ==> c(q - n) = c n)
         ==> dirichlet_lfunction q c (Cx(&0)) = --(c q / Cx(&2))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"q:num", ← q r"c:num->complex", ← q r"0"]
      DIRICHLET_LFUNCTION_NEG_NUM) THEN
    ASM_REWRITE_TAC [COMPLEX_NEG_0, ADD_CLAUSES, complex_pow,
                     COMPLEX_DIV_1] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC (← ISPECL
     [← q r"q:num", ← q r"\r. (c:num->complex) r * Cx(bernoulli 1 (&r / &q))"]
     VSUM_ANTISYMMETRIC_ZERO) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [X_GEN_TAC (← q r"r:num") THEN STRIP_TAC THEN
      ASM_SIMP_TAC [LT_IMP_LE, ← GSYM COMPLEX_MUL_RNEG, ← GSYM CX_NEG] THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, LT_IMP_LE] THEN
      CONV_TAC (ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
      UNDISCH_TAC (← q r"~(q = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD,
      DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC [REAL_DIV_REFL, REAL_OF_NUM_EQ] THEN
      CONV_TAC (ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [CX_DIV] THEN CONV_TAC COMPLEX_FIELD]))

  -- @@RETURN BEGIN
  pure { DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_ODD, VSUM_ANTISYMMETRIC_ZERO,
         DIRICHLET_LFUNCTION_NEG_ODD, DIRICHLET_LFUNCTION_NEG_EVEN,
         DIRICHLET_LFUNCTION_0_EVEN }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Euler's formula for the values of zeta at the positive even integers.     -/
/- (zeta_functional_equation.ml 1788-1895)                                   -/
/- ------------------------------------------------------------------------- -/

structure ZFG where
  -- @@FIELDS
  RIEMANN_ZETA_EVEN : thm
  REAL_SUMS_ZETA_EVEN : thm
  RIEMANN_ZETA_2 : thm
  RIEMANN_ZETA_4 : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZFG [HolBase] (D : ZetaFunctionalEquationDeps) (BZFD : ZFD) :
    ExceptT String IO ZFG := do
  -- @@SCOPE BEGIN
  let { RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT, .. } := BZFD
  let { RIEMANN_ZETA_NEG_NUM, RIEMANN_ZETA_SUMS, .. } := D.ztb
  let { CGAMMA_FACT, .. } := D.zt.gmc
  let { REAL_SUMS_COMPLEX, .. } := D.zt.fs.rzc
  let { BERNOULLI_1, BERNOULLI_CONV, .. } := D.zt.fs.rzbn
  let { CX_SIN, SIN_ADD, SIN_NEG, .. } := D.zt.fs.ra.tsc
  let { COS_NPI, COS_PI2, PI_NZ, SIN_NPI, SIN_PI2, .. } := D.zt.fs.ra.tse
  let { CPOW_N, CPOW_NEG, .. } := D.zt.fs.ra.tso
  let { IN_FROM, .. } := D.zt.fs.ra.ts.qmisc
  let { COMPLEX_MUL_ASSOC, .. } := D.zt.fs.ra.ts.cn.cxb
  let { CX_DIV, CX_INJ, CX_INV, CX_MUL, CX_NEG, CX_POW, CX_SUB, RE_CX,
        .. } := D.zt.fs.ra.ts.cn.cxc
  let { COMPLEX_FIELD, .. } := D.zt.fs.ra.ts.cn.cxe
  let { FACT, .. } := D.zt.fs.ra.ts.cn.qsession
  let { FACT_NZ, .. } := D.zt.fs.ra.ts.cn.ms.qsession
  let { SUMS_EQ, .. } := D.zt.fs.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, NUM_REDUCE_CONV, REAL_ARITH_TAC, REAL_FIELD,
        REAL_RAT_REDUCE_CONV, .. } := D.zt.fs.ra.ts.cn.cx.cvx
  let { REAL_POW_ADD, .. } := D.zt.fs.ra.ts.cn.cx.cpx
  let { ARITH_EQ, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core1
  let { IMP_CONJ, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core2
  let { REAL_ADD_LID, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_ENTIRE, REAL_INV_EQ_0, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RID, REAL_NEG_EQ_0, REAL_OF_NUM_ADD,
        REAL_OF_NUM_EQ, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_POS, REAL_POW_EQ_0,
        REAL_POW_MUL, REAL_POW_ONE, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core5
  let { o_THM, real_div, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core6
  -- @@SCOPE END

  -- Euler's formula for the values of zeta at the positive even integers.

  let RIEMANN_ZETA_EVEN ← prove
   r"!n. 1 <= n
       ==> riemann_zeta(Cx(&(2 * n))) =
           Cx(--(&1) pow (n + 1) * &2 pow (2 * n - 1) * pi pow (2 * n) *
              bernoulli (2 * n) (&0) / &(FACT(2 * n)))"
   (← do pure (
    GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"?m. n = m + 1") (CHOOSE_THEN SUBST1_TAC) THENL
     [EXISTS_TAC (← q r"n - 1") THEN ASM_ARITH_TAC, ALL_TAC] THEN
    REWRITE_TAC [← ARITH_RULE
     (← q r"2 * (m + 1) = 2 * m + 2 /\ (m + 1) + 1 = m + 2 /\
      (2 * m + 2) - 1 = 2 * m + 1")] THEN
    MP_TAC (← SPEC (← q r"--Cx(&(2 * m + 1))") RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT) THEN
    ANTS_TAC THENL
     [X_GEN_TAC (← q r"k:num") THEN
      REWRITE_TAC [← GSYM CX_NEG, CX_INJ, ← GSYM REAL_OF_NUM_ADD,
                   ← GSYM REAL_OF_NUM_MUL] THEN
      MAP_EVERY (MP_TAC o C SPEC REAL_POS) [← q r"m:num", ← q r"k:num"] THEN
      REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"Cx(&1) - --Cx(&(2 * m + 1)) = Cx(&(2 * m + 2)) /\
      --Cx(&(2 * m + 1)) - Cx(&1) = --Cx(&(2 * m + 2)) /\
      Cx pi * --Cx(&(2 * m + 1)) / Cx(&2) = Cx(--(&m * pi + pi / &2))")
     (fun th => REWRITE_TAC [th])
    THENL
     [REWRITE_TAC [← GSYM CX_NEG, ← GSYM CX_SUB, ← GSYM CX_DIV, ← GSYM CX_MUL, CX_INJ,
                   ← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
      REAL_ARITH_TAC,
      ALL_TAC] THEN
    REWRITE_TAC [RIEMANN_ZETA_NEG_NUM, BERNOULLI_1, CPOW_NEG, CPOW_N, CX_INJ,
                 PI_NZ, REAL_OF_NUM_EQ, ARITH_EQ,
                 ← ARITH_RULE (← q r"(2 * m + 1) + 1 = 2 * m + 2 /\ ~(2 * m + 2 = 1)"),
                 ← GSYM CX_SIN, SIN_NEG, SIN_ADD, SIN_NPI, COS_NPI, SIN_PI2,
                 COS_PI2, REAL_MUL_LZERO, REAL_MUL_RID, REAL_ADD_LID] THEN
    MP_TAC (← SPEC (← q r"2 * m + 1") CGAMMA_FACT) THEN
    REWRITE_TAC [← ARITH_RULE (← q r"(2 * m + 1) + 1 = 2 * m + 2")] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [COMPLEX_MUL_ASSOC] THEN
    REWRITE_TAC [← GSYM CX_POW, ← GSYM CX_INV, ← GSYM CX_MUL, ← GSYM CX_NEG] THEN
    DISCH_THEN (MP_TAC o MATCH_MP (← ExceptT.mk (COMPLEX_FIELD
     (← q r"a = b * z ==> ~(b = Cx(&0)) ==> z = a / b")))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC [CX_INJ, REAL_ENTIRE, REAL_INV_EQ_0, REAL_POW_EQ_0, PI_NZ,
                   REAL_NEG_EQ_0, REAL_OF_NUM_EQ, FACT_NZ, ARITH_EQ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV,
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [← GSYM CX_DIV, CX_INJ] THEN
    SUBGOAL_THEN (← q r"FACT(2 * m + 2) = (2 * m + 2) * FACT(2 * m + 1)")
    SUBST1_TAC THENL
     [REWRITE_TAC [← ARITH_RULE (← q r"2 * m + 2 = SUC(2 * m + 1)"), FACT],
      ALL_TAC] THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, REAL_POW_ADD] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    SUBGOAL_THEN (← q r"--(&1) pow m * --(&1) pow m = &1") MP_TAC THENL
     [REWRITE_TAC [← GSYM REAL_POW_MUL] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [REAL_POW_ONE],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"~(&2 pow (2 * m + 1) = &0) /\ ~(pi pow (2 * m + 2) = &0) /\
      ~(&(FACT(2 * m + 1)) = &0) /\ ~(&(2 * m + 2) = &0)")
    MP_TAC THENL
     [REWRITE_TAC [REAL_POW_EQ_0, PI_NZ, REAL_OF_NUM_EQ, FACT_NZ, ARITH_EQ] THEN
      ARITH_TAC,
      ALL_TAC] THEN
    SPEC_TAC (← q r"bernoulli (2 * m + 2) (&0)", ← q r"b:real") THEN
    SPEC_TAC (← q r"&(2 * m + 2)", ← q r"k:real") THEN
    SPEC_TAC (← q r"&(FACT(2 * m + 1))", ← q r"f:real") THEN
    SPEC_TAC (← q r"pi pow (2 * m + 2)", ← q r"p:real") THEN
    SPEC_TAC (← q r"&2 pow (2 * m + 1)", ← q r"t:real") THEN
    SPEC_TAC (← q r"--(&1) pow m", ← q r"e:real") THEN
    CONV_TAC REAL_FIELD))

  let REAL_SUMS_ZETA_EVEN ← prove
   r"!n. 1 <= n
       ==> ((\k. inv(&k pow (2 * n))) real_sums
            (--(&1) pow (n + 1) * &2 pow (2 * n - 1) * pi pow (2 * n) *
             bernoulli (2 * n) (&0) / &(FACT(2 * n)))) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"Cx(&(2 * n))") RIEMANN_ZETA_SUMS) THEN
    ASM_SIMP_TAC [RE_CX, RIEMANN_ZETA_EVEN] THEN
    ANTS_TAC THENL [REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC, ALL_TAC] THEN
    REWRITE_TAC [REAL_SUMS_COMPLEX] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
    REWRITE_TAC [IN_FROM, o_THM] THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN
    ASM_SIMP_TAC [CPOW_N, CX_INJ, REAL_OF_NUM_EQ,
                  ← ARITH_RULE (← q r"1 <= k ==> ~(k = 0)")] THEN
    REWRITE_TAC [← GSYM CX_POW, ← GSYM CX_DIV, real_div, REAL_MUL_LID]))

  let RIEMANN_ZETA_2 ← prove
   r"riemann_zeta(Cx(&2)) = Cx(pi pow 2 / &6)"
   (← do pure (
    MP_TAC (← SPEC (← q r"1") RIEMANN_ZETA_EVEN) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC (ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC))

  let RIEMANN_ZETA_4 ← prove
   r"riemann_zeta(Cx(&4)) = Cx(pi pow 4 / &90)"
   (← do pure (
    MP_TAC (← SPEC (← q r"2") RIEMANN_ZETA_EVEN) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC (ONCE_DEPTH_CONV BERNOULLI_CONV) THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC))

  -- @@RETURN BEGIN
  pure { RIEMANN_ZETA_EVEN, REAL_SUMS_ZETA_EVEN, RIEMANN_ZETA_2, RIEMANN_ZETA_4 }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Riemann's xi function; Euler's formula in the form                        -/
/- zeta(k) = -(2 pi i)^k B_k / (2 k!) for all even k.                        -/
/- (zeta_functional_equation.ml 1896-2117)                                   -/
/- ------------------------------------------------------------------------- -/

structure ZFH where
  -- @@FIELDS
  riemann_xi : thm
  RIEMANN_XI_RE_POS : thm
  HOLOMORPHIC_ON_RIEMANN_XI_RE_POS : thm
  RIEMANN_XI : thm
  RIEMANN_XI_REFLECT : thm
  HOLOMORPHIC_ON_RIEMANN_XI : thm
  RIEMANN_XI_1 : thm
  RIEMANN_XI_0 : thm
  CNJ_RIEMANN_XI : thm
  REAL_RIEMANN_XI : thm
  REAL_RIEMANN_XI_CRITICAL_LINE : thm
  RIEMANN_ZETA_EVEN_ALT : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupZFH [HolBase] (D : ZetaFunctionalEquationDeps) (BZFD : ZFD) (BZFG : ZFG) :
    ExceptT String IO ZFH := do
  -- @@SCOPE BEGIN
  let { RIEMANN_ZETA_FUNCTIONAL_EQUATION, .. } := BZFD
  let { RIEMANN_ZETA_EVEN, .. } := BZFG
  let { CNJ_RIEMANN_ZETA, HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE, RIEMANN_ZETA_0,
        .. } := D.ztb
  let { CNJ_CGAMMA, HOLOMORPHIC_ON_CGAMMA, .. } := D.zt.gmc
  let { CGAMMA_HALF, .. } := D.zt.gmd
  let { bernoulli, .. } := D.zt.fs.rzbn
  let { PI_POS, .. } := D.zt.fs.ra.tse
  let { HOLOMORPHIC_ON_CPOW_RIGHT, .. } := D.zt.fs.ra.tso
  let { CNJ_CPOW, CPOW_NEG_HALF, .. } := D.zt.fs.ra.tsag
  let { OPEN_HALFSPACE_RE_GT, OPEN_HALFSPACE_RE_LT, .. } := D.zt.fs.ra.ts.kna
  let { complex_differentiable, HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT, HOLOMORPHIC_ON_OPEN,
        HOLOMORPHIC_ON_SUBSET, .. } := D.zt.fs.ra.ts.kne
  let { HOLOMORPHIC_TRANSFORM, .. } := D.zt.fs.ra.ts.kng
  let { HOLOMORPHIC_ON_ADD, HOLOMORPHIC_ON_COMPOSE_GEN, HOLOMORPHIC_ON_CONST,
        HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_NEG, HOLOMORPHIC_ON_SUB,
        .. } := D.zt.fs.ra.ts.knh
  let { REAL_POW_POW, .. } := D.zt.fs.ra.ts.qsession
  let { complex_div, COMPLEX_EQ, .. } := D.zt.fs.ra.ts.cn.cxa
  let { COMPLEX_ADD_LID, COMPLEX_MUL_LZERO, COMPLEX_MUL_RID, COMPLEX_NEG_0,
        COMPLEX_SUB_REFL, .. } := D.zt.fs.ra.ts.cn.cxb
  let { COMPLEX_POW_II_2, COMPLEX_POW_POW, CX_DIV, CX_INJ, CX_MUL, CX_NEG, CX_POW, IM_CX,
        IM_SUB, RE_ADD, RE_CX, RE_DIV_CX, RE_NEG, RE_SUB, .. } := D.zt.fs.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.zt.fs.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.zt.fs.ra.ts.cn.cxe
  let { CNJ_ADD, CNJ_CX, CNJ_DIV, CNJ_INV, CNJ_MUL, CNJ_NEG, CNJ_SUB, IM_CNJ, RE_CNJ,
        .. } := D.zt.fs.ra.ts.cn.cxg
  let { REAL_CNJ, .. } := D.zt.fs.ra.ts.cn.cxi
  let { FACT, .. } := D.zt.fs.ra.ts.cn.qsession
  let { FACT_NZ, .. } := D.zt.fs.ra.ts.cn.ms.qsession
  let { ASM_ARITH_TAC, ASM_REAL_ARITH_TAC, new_definition, REAL_ARITH, REAL_ARITH_TAC,
        REAL_FIELD, REAL_RAT_REDUCE_CONV, .. } := D.zt.fs.ra.ts.cn.cx.cvx
  let { EVEN_EXISTS, REAL_POW_1, REAL_POW_ADD, SQRT_POS_LT, .. } := D.zt.fs.ra.ts.cn.cx.cpx
  let { IN_ELIM_THM, IN_UNIV, LE_1, MULT_CLAUSES, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core3
  let { REAL_LT_01, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_MUL, REAL_POS, REAL_POW_MUL, SUBSET,
        .. } := D.zt.fs.ra.ts.cn.cx.cvx.core5
  let { o_DEF, o_THM, real_gt, real_pow, SUBSET_UNIV, .. } := D.zt.fs.ra.ts.cn.cx.cvx.core6
  let { OPEN_UNIV, .. } := D.zt.fs.ra.ts.cn.cx.cvx.top5
  -- @@SCOPE END

  -- Riemann's xi function.

  let riemann_xi ← new_definition
   r"riemann_xi s =
    (\w. w / Cx(&2) * Cx pi cpow (--(w / Cx(&2))) * cgamma(w / Cx(&2)) *
         ((w - Cx(&1)) * (riemann_zeta w - inv(w - Cx(&1))) + Cx(&1)))
    (if &0 < Re s then s else Cx(&1) - s)"

  let RIEMANN_XI_RE_POS ← prove
   r"!s. &0 < Re s
       ==> riemann_xi s =
           s / Cx(&2) * Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2)) *
           ((s - Cx(&1)) * (riemann_zeta s - inv(s - Cx(&1))) + Cx(&1))"
   (← do pure (
    SIMP_TAC [riemann_xi]))

  let HOLOMORPHIC_ON_RIEMANN_XI_RE_POS ← prove
   r"(\s. s / Cx(&2) * Cx pi cpow (--(s / Cx(&2))) * cgamma(s / Cx(&2)) *
        ((s - Cx(&1)) * (riemann_zeta s - inv(s - Cx(&1))) + Cx(&1)))
   holomorphic_on {s | Re s > &0}"
   (← do pure (
    SUBGOAL_THEN (← q r"!t. (\s. s / Cx(&2)) holomorphic_on t") ASSUME_TAC THENL
     [GEN_TAC THEN REWRITE_TAC [complex_div] THEN
      SIMP_TAC [HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_CONST],
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_CPOW_RIGHT THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN CONJ_TAC THENL
     [MP_TAC (← ISPECL
       [← q r"\s:complex. s / Cx(&2)", ← q r"cgamma", ← q r"{s | Re s > &0}",
        ← q r"{s | Re s > &0}"] HOLOMORPHIC_ON_COMPOSE_GEN) THEN
      ASM_REWRITE_TAC [o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_CGAMMA THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM, real_gt] THEN
        X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN X_GEN_TAC (← q r"n:num") THEN
        DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
        REWRITE_TAC [RE_ADD, RE_CX] THEN
        MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
        REWRITE_TAC [IN_ELIM_THM, RE_DIV_CX] THEN REAL_ARITH_TAC],
      MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC (← q r"(:complex)") THEN
      REWRITE_TAC [SUBSET_UNIV] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN
      REWRITE_TAC [HOLOMORPHIC_ON_CONST] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN
      REWRITE_TAC [HOLOMORPHIC_ON_RIEMANN_ZETA_MINUS_POLE] THEN
      SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_ID, HOLOMORPHIC_ON_CONST]]))

  let RIEMANN_XI ← prove
   r"!s. (!n. ~(s = --Cx(&(2 * n)))) /\ ~(s = Cx(&1))
       ==> riemann_xi s =
           s * (s - Cx(&1)) / Cx(&2) * Cx pi cpow (--(s / Cx(&2))) *
           cgamma(s / Cx(&2)) * riemann_zeta s"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [riemann_xi] THEN
    COND_CASES_TAC THEN REWRITE_TAC [] THENL
     [UNDISCH_TAC (← q r"~(s = Cx(&1))") THEN CONV_TAC COMPLEX_FIELD,
      ALL_TAC] THEN
    MP_TAC (← SPEC (← q r"s:complex") RIEMANN_ZETA_FUNCTIONAL_EQUATION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_THEN (MP_TAC o AP_TERM (← q r"Re")) THEN
      REWRITE_TAC [RE_CX, ← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
      MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"~(s = Cx(&0))") MP_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0")) THEN
      REWRITE_TAC [MULT_CLAUSES, COMPLEX_NEG_0],
      CONV_TAC COMPLEX_FIELD]))

  let RIEMANN_XI_REFLECT ← (do
    let lemma ← prove
     r"!s. &0 < Re s /\ Re s < &1
           ==> (!n. ~(s = --Cx(&(2 * n)))) /\ (!n. ~(s = Cx(&(2 * n + 1)))) /\
               ~(s = Cx(&1))"
     (← do pure (
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o AP_TERM (← q r"Re")) THEN
      REWRITE_TAC [RE_NEG, RE_CX, ← GSYM REAL_OF_NUM_ADD,
                   ← GSYM REAL_OF_NUM_MUL] THEN
      MP_TAC (← SPEC (← q r"n:num") REAL_POS) THEN ASM_REAL_ARITH_TAC))
    prove
     r"!s. riemann_xi(Cx(&1) - s) = riemann_xi s"
     (← do pure (
      GEN_TAC THEN ASM_CASES_TAC (← q r"&0 < Re s") THENL
       [ALL_TAC,
        REWRITE_TAC [riemann_xi, RE_SUB, RE_CX] THEN
        ASM_SIMP_TAC [← REAL_ARITH (← q r"~(&0 < x) ==> &0 < &1 - x")]] THEN
      ASM_CASES_TAC (← q r"Re s < &1") THENL
       [ALL_TAC,
        REWRITE_TAC [riemann_xi, RE_SUB, RE_CX] THEN
        ASM_SIMP_TAC [← REAL_ARITH (← q r"~(x < &1) ==> ~(&0 < &1 - x)")] THEN
        REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx(&1) - (Cx(&1) - s) = s"))]] THEN
      MP_TAC (← SPEC (← q r"s:complex") lemma) THEN
      MP_TAC (← SPEC (← q r"Cx(&1) - s") lemma) THEN
      ASM_REWRITE_TAC [RE_SUB, RE_CX] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC [RIEMANN_XI] THEN
      MP_TAC (← SPEC (← q r"s:complex") RIEMANN_ZETA_FUNCTIONAL_EQUATION) THEN
      ASM_REWRITE_TAC [] THEN CONV_TAC COMPLEX_FIELD)))

  let HOLOMORPHIC_ON_RIEMANN_XI ← prove
   r"riemann_xi holomorphic_on (:complex)"
   (← do pure (
    SUBGOAL_THEN
     (← q r"riemann_xi holomorphic_on {s | Re s > &0} /\
      riemann_xi holomorphic_on {s | Re s < &1}")
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THENL
       [EXISTS_TAC
         (← q r"\s. s / Cx(&2) * Cx pi cpow (--(s / Cx(&2))) *
              cgamma(s / Cx(&2)) *
              ((s - Cx(&1)) * (riemann_zeta s - inv(s - Cx(&1))) + Cx(&1))") THEN
        REWRITE_TAC [HOLOMORPHIC_ON_RIEMANN_XI_RE_POS] THEN
        SIMP_TAC [IN_ELIM_THM, real_gt, RIEMANN_XI_RE_POS],
        EXISTS_TAC
         (← q r"(\s. s / Cx(&2) * Cx pi cpow (--(s / Cx(&2))) *
               cgamma(s / Cx(&2)) *
               ((s - Cx(&1)) * (riemann_zeta s - inv(s - Cx(&1))) +
                Cx(&1))) o
          (\s. Cx(&1) - s)") THEN
        CONJ_TAC THENL
         [REWRITE_TAC [IN_ELIM_THM, o_THM] THEN X_GEN_TAC (← q r"s:complex") THEN
          DISCH_TAC THEN
          GEN_REWRITE_TAC RAND_CONV [← GSYM RIEMANN_XI_REFLECT] THEN
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC RIEMANN_XI_RE_POS THEN
          REWRITE_TAC [RE_SUB, RE_CX] THEN ASM_REAL_ARITH_TAC,
          MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
          EXISTS_TAC (← q r"{s | Re s > &0}") THEN
          REWRITE_TAC [HOLOMORPHIC_ON_RIEMANN_XI_RE_POS] THEN
          SIMP_TAC [HOLOMORPHIC_ON_SUB, HOLOMORPHIC_ON_ID,
                    HOLOMORPHIC_ON_CONST] THEN
          REWRITE_TAC [IN_ELIM_THM, RE_SUB, RE_CX] THEN REAL_ARITH_TAC]],
      ALL_TAC] THEN
    SIMP_TAC [HOLOMORPHIC_ON_OPEN, OPEN_UNIV, IN_UNIV,
              ← GSYM complex_differentiable] THEN
    X_GEN_TAC (← q r"z:complex") THEN ASM_CASES_TAC (← q r"&0 < Re z") THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THENL
     [EXISTS_TAC (← q r"{s | Re s > &0}") THEN
      ASM_REWRITE_TAC [OPEN_HALFSPACE_RE_GT, IN_ELIM_THM, real_gt],
      EXISTS_TAC (← q r"{s | Re s < &1}") THEN
      ASM_REWRITE_TAC [OPEN_HALFSPACE_RE_LT, IN_ELIM_THM] THEN
      ASM_REAL_ARITH_TAC]))

  let RIEMANN_XI_1 ← prove
   r"riemann_xi(Cx(&1)) = Cx(&1 / &2)"
   (← do pure (
    SIMP_TAC [RIEMANN_XI_RE_POS, RE_CX, REAL_LT_01, CGAMMA_HALF] THEN
    REWRITE_TAC [COMPLEX_SUB_REFL, COMPLEX_MUL_LZERO, COMPLEX_ADD_LID,
                 COMPLEX_MUL_RID] THEN
    REWRITE_TAC [← GSYM CX_DIV] THEN SIMP_TAC [CPOW_NEG_HALF, PI_POS] THEN
    REWRITE_TAC [← GSYM CX_MUL, CX_INJ] THEN
    MP_TAC (← MATCH_MP SQRT_POS_LT PI_POS) THEN CONV_TAC REAL_FIELD))

  let RIEMANN_XI_0 ← prove
   r"riemann_xi(Cx(&0)) = Cx(&1 / &2)"
   (← do pure (
    MP_TAC (← SPEC (← q r"Cx(&1)") RIEMANN_XI_REFLECT) THEN
    REWRITE_TAC [COMPLEX_SUB_REFL, RIEMANN_XI_1]))

  let CNJ_RIEMANN_XI ← (do
    let lemma ← prove
     r"!s. &0 < Re s ==> cnj(riemann_xi s) = riemann_xi(cnj s)"
     (← do pure (
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC [RIEMANN_XI_RE_POS, RE_CNJ] THEN
      SUBGOAL_THEN (← q r"!z. cnj(Cx pi cpow z) = Cx pi cpow (cnj z)") ASSUME_TAC THENL
       [GEN_TAC THEN MP_TAC (← SPECL [← q r"Cx pi", ← q r"z:complex"] CNJ_CPOW) THEN
        REWRITE_TAC [RE_CX, IM_CX, PI_POS, CNJ_CX],
        ASM_REWRITE_TAC [CNJ_MUL, CNJ_DIV, CNJ_ADD, CNJ_SUB, CNJ_INV, CNJ_NEG,
                         CNJ_CX, CNJ_CGAMMA, CNJ_RIEMANN_ZETA]]))
    prove
     r"!s. cnj(riemann_xi s) = riemann_xi(cnj s)"
     (← do pure (
      GEN_TAC THEN ASM_CASES_TAC (← q r"&0 < Re s") THEN ASM_SIMP_TAC [lemma] THEN
      ONCE_REWRITE_TAC [← GSYM RIEMANN_XI_REFLECT] THEN
      MP_TAC (← SPEC (← q r"Cx(&1) - s") lemma) THEN
      REWRITE_TAC [RE_SUB, RE_CX, CNJ_SUB, CNJ_CX] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC)))

  let REAL_RIEMANN_XI ← prove
   r"!s. real s ==> real(riemann_xi s)"
   (← do pure (
    REWRITE_TAC [REAL_CNJ] THEN SIMP_TAC [CNJ_RIEMANN_XI]))

  let REAL_RIEMANN_XI_CRITICAL_LINE ← prove
   r"!s. Re s = &1 / &2 ==> real(riemann_xi s)"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [REAL_CNJ, CNJ_RIEMANN_XI] THEN
    GEN_REWRITE_TAC RAND_CONV [← GSYM RIEMANN_XI_REFLECT] THEN AP_TERM_TAC THEN
    REWRITE_TAC [COMPLEX_EQ, RE_CNJ, IM_CNJ, RE_SUB, IM_SUB, RE_CX, IM_CX] THEN
    ASM_REAL_ARITH_TAC))

  -- Euler's formula (RIEMANN_ZETA_EVEN) in the form zeta(k) = -(2 pi i)^k B_k
  -- / (2 k!), which holds for all even k, including k = 0.

  let RIEMANN_ZETA_EVEN_ALT ← prove
   r"!k. EVEN k
       ==> riemann_zeta(Cx(&k)) =
           --((Cx(&2) * Cx pi * ii) pow k * Cx(bernoulli k (&0))) /
           Cx(&2 * &(FACT k))"
   (← do pure (
    GEN_TAC THEN REWRITE_TAC [EVEN_EXISTS] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"n:num") SUBST1_TAC) THEN
    SUBGOAL_THEN
     (← q r"(Cx(&2) * Cx pi * ii) pow (2 * n) =
      Cx(--(&1) pow n * &2 pow (2 * n) * pi pow (2 * n))")
    SUBST1_TAC THENL
     [REWRITE_TAC [← GSYM COMPLEX_POW_POW] THEN
      SUBGOAL_THEN
       (← q r"(Cx(&2) * Cx pi * ii) pow 2 = Cx(--(&1) * &2 pow 2 * pi pow 2)")
      SUBST1_TAC THENL
       [REWRITE_TAC [CX_MUL, CX_NEG, CX_POW] THEN MP_TAC COMPLEX_POW_II_2 THEN
        CONV_TAC COMPLEX_RING,
        REWRITE_TAC [← GSYM CX_POW, REAL_POW_MUL, REAL_POW_POW]],
      ALL_TAC] THEN
    REWRITE_TAC [← GSYM CX_MUL, ← GSYM CX_NEG, ← GSYM CX_DIV] THEN
    ASM_CASES_TAC (← q r"n = 0") THENL
     [ASM_REWRITE_TAC [MULT_CLAUSES, RIEMANN_ZETA_0, FACT, real_pow,
                       ← CONJUNCT1 bernoulli] THEN
      REWRITE_TAC [← GSYM CX_NEG, ← GSYM CX_DIV, CX_INJ] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV,
      ALL_TAC] THEN
    ASM_SIMP_TAC [RIEMANN_ZETA_EVEN, LE_1, CX_INJ] THEN
    SUBGOAL_THEN (← q r"(&2:real) pow (2 * n) = &2 * &2 pow (2 * n - 1)")
    SUBST1_TAC THENL
     [REWRITE_TAC [← GSYM (← CONJUNCT2 real_pow)] THEN AP_TERM_TAC THEN
      ASM_ARITH_TAC,
      ALL_TAC] THEN
    REWRITE_TAC [REAL_POW_ADD, REAL_POW_1] THEN
    MP_TAC (← SPEC (← q r"2 * n") FACT_NZ) THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD))

  -- @@RETURN BEGIN
  pure { riemann_xi, RIEMANN_XI_RE_POS, HOLOMORPHIC_ON_RIEMANN_XI_RE_POS, RIEMANN_XI,
         RIEMANN_XI_REFLECT, HOLOMORPHIC_ON_RIEMANN_XI, RIEMANN_XI_1, RIEMANN_XI_0,
         CNJ_RIEMANN_XI, REAL_RIEMANN_XI, REAL_RIEMANN_XI_CRITICAL_LINE,
         RIEMANN_ZETA_EVEN_ALT }
  -- @@RETURN END

end HolMultiLib.ZetaFunctionalEquation

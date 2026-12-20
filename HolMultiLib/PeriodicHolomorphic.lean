/- ========================================================================= -/
/- Periodic holomorphic functions on a half-plane and their expansions in    -/
/- the nome q = exp(2 pi i z / h) (periodic_holomorphic.ml).                 -/
/- ========================================================================= -/
/- File: HolMultiLib/PeriodicHolomorphic.lean

  Original (c) Copyright, John Harrison (see periodic_holomorphic.ml).
  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Multivariate/periodic_holomorphic.ml`, in the
  style of HolMultiLib/Gamma.lean: pure, the proofs translated by hand, one
  `let` per OCaml `let`, in file order.  The load-time effects are at their
  file positions.  What periodic_holomorphic.ml uses from earlier files is
  passed in `PeriodicHolomorphicDeps`.  SessionMultiLib/PeriodicHolomorphic.lean
  supplies it.
-/

import HolMultiLib.Cauchy

open HolCore HolCore.Lib
open HolCore.Kernel hiding ASSUME INST
open HolCore.Equal (ioconv lhs rhs lhand)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal)
open HolLight HolLight.Syntax

namespace HolMultiLib.PeriodicHolomorphic

/- The theorems periodic_holomorphic.ml uses that the deps chain does not
   carry, grouped by the file that proves them. -/

structure QMetricThms where
  (net_tybij netfilter netlimits : thm)
  deriving Inhabited

structure QTopologyThms where
  (LIM_IMP_EVENTUALLY_BOUNDED SERIES_ADD SERIES_DILATION SERIES_NEG : thm)
  deriving Inhabited

structure QFloorThms where
  (INTEGER_ADD INTEGER_MUL INTEGER_SUB : thm)
  deriving Inhabited

structure QCanalThms where
  (LIM_NULL_COMPLEX_LMUL_EVENTUALLY_BOUNDED : thm)
  deriving Inhabited

structure QSessionThms where
  (DIVIDES_DIV_MULT : thm)
  deriving Inhabited


structure PeriodicHolomorphicDeps where
  ky : HolMultiLib.Cauchy.CauchyDeps
  kya : HolMultiLib.Cauchy.KYA
  kyb : HolMultiLib.Cauchy.KYB
  kyc : HolMultiLib.Cauchy.KYC
  kyd : HolMultiLib.Cauchy.KYD
  kye : HolMultiLib.Cauchy.KYE
  kyf : HolMultiLib.Cauchy.KYF
  kyg : HolMultiLib.Cauchy.KYG
  kyh : HolMultiLib.Cauchy.KYH
  kyi : HolMultiLib.Cauchy.KYI
  kyj : HolMultiLib.Cauchy.KYJ
  kyk : HolMultiLib.Cauchy.KYK
  kyl : HolMultiLib.Cauchy.KYL
  kym : HolMultiLib.Cauchy.KYM
  kyn : HolMultiLib.Cauchy.KYN
  kyo : HolMultiLib.Cauchy.KYO
  kyp : HolMultiLib.Cauchy.KYP
  kyq : HolMultiLib.Cauchy.KYQ
  kyr : HolMultiLib.Cauchy.KYR
  kys : HolMultiLib.Cauchy.KYS
  kyt : HolMultiLib.Cauchy.KYT
  kyu : HolMultiLib.Cauchy.KYU
  kyv : HolMultiLib.Cauchy.KYV
  kyw : HolMultiLib.Cauchy.KYW
  kyx : HolMultiLib.Cauchy.KYX
  kyy : HolMultiLib.Cauchy.KYY
  kyz : HolMultiLib.Cauchy.KYZ
  kyaa : HolMultiLib.Cauchy.KYAA
  kyab : HolMultiLib.Cauchy.KYAB
  kyac : HolMultiLib.Cauchy.KYAC
  kyad : HolMultiLib.Cauchy.KYAD
  kyae : HolMultiLib.Cauchy.KYAE
  kyaf : HolMultiLib.Cauchy.KYAF
  kyag : HolMultiLib.Cauchy.KYAG
  kyah : HolMultiLib.Cauchy.KYAH
  kyai : HolMultiLib.Cauchy.KYAI
  kyaj : HolMultiLib.Cauchy.KYAJ
  kyak : HolMultiLib.Cauchy.KYAK
  kyal : HolMultiLib.Cauchy.KYAL
  kyam : HolMultiLib.Cauchy.KYAM
  kyan : HolMultiLib.Cauchy.KYAN
  kyao : HolMultiLib.Cauchy.KYAO
  kyap : HolMultiLib.Cauchy.KYAP
  kyaq : HolMultiLib.Cauchy.KYAQ
  kyar : HolMultiLib.Cauchy.KYAR
  kyas : HolMultiLib.Cauchy.KYAS
  kyat : HolMultiLib.Cauchy.KYAT
  kyau : HolMultiLib.Cauchy.KYAU
  kyav : HolMultiLib.Cauchy.KYAV
  kyaw : HolMultiLib.Cauchy.KYAW
  kyax : HolMultiLib.Cauchy.KYAX
  kyay : HolMultiLib.Cauchy.KYAY
  kyaz : HolMultiLib.Cauchy.KYAZ
  kyba : HolMultiLib.Cauchy.KYBA
  kybb : HolMultiLib.Cauchy.KYBB
  kybc : HolMultiLib.Cauchy.KYBC
  kybd : HolMultiLib.Cauchy.KYBD
  kybe : HolMultiLib.Cauchy.KYBE
  kybf : HolMultiLib.Cauchy.KYBF
  kybg : HolMultiLib.Cauchy.KYBG
  kybh : HolMultiLib.Cauchy.KYBH
  kybi : HolMultiLib.Cauchy.KYBI
  kybj : HolMultiLib.Cauchy.KYBJ
  kybk : HolMultiLib.Cauchy.KYBK
  kybl : HolMultiLib.Cauchy.KYBL
  kybm : HolMultiLib.Cauchy.KYBM
  kybn : HolMultiLib.Cauchy.KYBN
  kybo : HolMultiLib.Cauchy.KYBO
  kybp : HolMultiLib.Cauchy.KYBP
  kybq : HolMultiLib.Cauchy.KYBQ
  kybr : HolMultiLib.Cauchy.KYBR
  kybs : HolMultiLib.Cauchy.KYBS
  kybt : HolMultiLib.Cauchy.KYBT
  kybu : HolMultiLib.Cauchy.KYBU
  kybv : HolMultiLib.Cauchy.KYBV
  kybw : HolMultiLib.Cauchy.KYBW
  kybx : HolMultiLib.Cauchy.KYBX
  kyby : HolMultiLib.Cauchy.KYBY
  kybz : HolMultiLib.Cauchy.KYBZ
  kyca : HolMultiLib.Cauchy.KYCA
  kycb : HolMultiLib.Cauchy.KYCB
  kycc : HolMultiLib.Cauchy.KYCC
  kycd : HolMultiLib.Cauchy.KYCD
  kyce : HolMultiLib.Cauchy.KYCE
  kycf : HolMultiLib.Cauchy.KYCF
  kycg : HolMultiLib.Cauchy.KYCG
  kych : HolMultiLib.Cauchy.KYCH
  -- theorems
  qmetric : QMetricThms
  qtopology : QTopologyThms
  qfloor : QFloorThms
  qcanal : QCanalThms
  qsession : QSessionThms

/- ------------------------------------------------------------------------- -/
/- prioritize_complex(); the net "Im z -> +oo" on the complex plane; the     -/
/- nome q = exp(2 pi i z / h): algebraic properties; the nome as a           -/
/- holomorphic map (periodic_holomorphic.ml 131-441).                        -/
/- ------------------------------------------------------------------------- -/

structure PHA where
  -- @@FIELDS
  at_im_posinfinity : thm
  AT_IM_POSINFINITY : thm
  NETLIMITS_AT_IM_POSINFINITY : thm
  EVENTUALLY_AT_IM_POSINFINITY : thm
  EVENTUALLY_AT_IM_POSINFINITY_LT : thm
  TRIVIAL_LIMIT_AT_IM_POSINFINITY : thm
  LIM_AT_IM_POSINFINITY : thm
  nome : thm
  NOME_NZ : thm
  NORM_NOME : thm
  NOME_0 : thm
  NOME_ADD : thm
  NOME_NEG : thm
  NOME_SUB : thm
  NOME_POW : thm
  NOME_CNJ : thm
  NOME_II_CX : thm
  NOME_EQ : thm
  NOME_EQ_1 : thm
  NOME_ADD_INTEGER_PERIOD : thm
  NOME_ADD_PERIOD : thm
  HAS_COMPLEX_DERIVATIVE_NOME : thm
  COMPLEX_DIFFERENTIABLE_AT_NOME : thm
  HOLOMORPHIC_ON_NOME : thm
  CONTINUOUS_AT_NOME : thm
  CONTINUOUS_ON_NOME : thm
  NORM_NOME_LT : thm
  NORM_NOME_LT_1 : thm
  NORM_NOME_LE : thm
  NORM_NOME_EQ : thm
  NOME_IN_BALL : thm
  NOME_CLOG : thm
  NOME_SURJ : thm
  NOME_SURJ_BALL : thm
  IMAGE_NOME_HALFPLANE : thm
  EVENTUALLY_AT_IM_POSINFINITY_NOME : thm
  LIM_AT_IM_POSINFINITY_NOME : thm
  LIM_NOME_AT_IM_POSINFINITY : thm
  NOME_LOCAL_INVERSE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPHA [HolBase] (D : PeriodicHolomorphicDeps) :
    ExceptT String IO PHA := do
  -- @@SCOPE BEGIN
  let { CX_2PII_NZ, .. } := D.kyn
  let { net_tybij, netfilter, netlimits, .. } := D.qmetric
  let { CEXP_0, CEXP_ADD, CEXP_N, CEXP_NEG, CEXP_NZ, .. } := D.ky.mt.ra.tsa
  let { CNJ_CEXP, CX_EXP, REAL_EXP_0, REAL_EXP_INJ, REAL_EXP_MONO_LE, REAL_EXP_MONO_LT,
        REAL_EXP_NZ, REAL_EXP_POS_LT, .. } := D.ky.mt.ra.tsb
  let { EXP_LOG, .. } := D.ky.mt.ra.tsd
  let { PI_NZ, PI_POS, .. } := D.ky.mt.ra.tse
  let { CEXP_EQ, NORM_CEXP, .. } := D.ky.mt.ra.tsf
  let { CEXP_CLOG, .. } := D.ky.mt.ra.tsm
  let { CLOG_1, .. } := D.ky.mt.ra.tsn
  let { eventually, trivial_limit, .. } := D.ky.mt.ra.qmetric
  let { COMPLEX_IN_BALL_0, .. } := D.ky.mt.ra.ts.kna
  let { complex_differentiable, COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
        HAS_COMPLEX_DERIVATIVE_AT_WITHIN, holomorphic_on, HOLOMORPHIC_ON_IMP_CONTINUOUS_ON,
        HOLOMORPHIC_ON_OPEN, .. } := D.ky.mt.ra.ts.kne
  let { COMPLEX_DIFF_TAC, COMPLEX_DIFFERENTIABLE_TAC, .. } := D.ky.mt.ra.ts.knk
  let { complex_div, complex_sub, prioritize_complex, .. } := D.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_ADD_LID, COMPLEX_ADD_RID, COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO,
        COMPLEX_SUB_RZERO, .. } := D.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_DIV_REFL, CX_DIV, CX_INJ, CX_MUL, CX_NEG, IM_DIV_CX, IM_MUL_II, RE_CX,
        RE_MUL_CX, RE_MUL_II, RE_SUB, .. } := D.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_DIV_LMUL, COMPLEX_NORM_DIV, COMPLEX_NORM_NZ, COMPLEX_NORM_ZERO,
        .. } := D.ky.mt.ra.ts.cn.cxf
  let { CNJ_CX, CNJ_DIV, CNJ_II, CNJ_MUL, COMPLEX_NORM_GE_RE_IM,
        .. } := D.ky.mt.ra.ts.cn.cxg
  let { LIM_AT_ID, .. } := D.ky.mt.ra.ts.cn.ms.qtopology2
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC, new_definition, REAL_ARITH_TAC,
        REAL_FIELD, SET_RULE, .. } := D.ky.mt.ra.ts.cn.cx.cvx
  let { INTEGER_CLOSED, .. } := D.ky.mt.ra.ts.cn.ms.ig.qfloor
  let { ARITH, DIFF_EMPTY, ETA_AX, EXISTS_IN_GSPEC, EXTENSION, FORALL_IN_GSPEC,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, FUN_EQ_THM, IMP_CONJ, IN_DELETE,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_INTER, IN_UNIV, NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IMP,
        PAIR_EQ, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_EQ_NEG2, REAL_LE_DIV2_EQ, REAL_LE_LMUL_EQ, REAL_LE_NEG2, REAL_LE_REFL,
        REAL_LT_DIV2_EQ, REAL_LT_IMP_NZ, REAL_LT_LDIV_EQ, REAL_LT_LMUL_EQ, REAL_LT_NEG2,
        REAL_LT_REFL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_NEG_0, REAL_OF_NUM_LT,
        RIGHT_FORALL_IMP_THM, SUBSET, SUBSET_ANTISYM, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core5
  let { real_div, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core6
  let { NORM_NEG, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { dist, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { EVENTUALLY_AT, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top3
  let { IN_BALL, OPEN_BALL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top4
  let { tendsto, .. } := D.ky.mt.ra.ts.cn.ms.ig.dv.dg.qtopology2
  -- @@SCOPE END

  prioritize_complex

  -- The net "Im z -> +oo" on the complex plane.

  let at_im_posinfinity ← new_definition
   r"at_im_posinfinity =
    mk_net({{z:complex | b <= Im z} | b IN (:real)},{})"

  let (AT_IM_POSINFINITY, NETLIMITS_AT_IM_POSINFINITY) ←
    CONJ_PAIR (← prove
     r"netfilter at_im_posinfinity = {{z | b <= Im z} | b IN (:real)} /\
   netlimits at_im_posinfinity = {}"
     (← do pure (
      REWRITE_TAC [netfilter, netlimits, at_im_posinfinity, ← GSYM PAIR_EQ] THEN
      REWRITE_TAC [← GSYM (← CONJUNCT2 net_tybij)] THEN
      REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM, FORALL_IN_GSPEC, IN_UNIV] THEN
      MAP_EVERY X_GEN_TAC [← q r"b1:real", ← q r"b2:real"] THEN REWRITE_TAC [IN_ELIM_THM] THEN
      EXISTS_TAC (← q r"max b1 b2:real") THEN
      REWRITE_TAC [EXTENSION, IN_INTER, IN_ELIM_THM] THEN REAL_ARITH_TAC)))

  let EVENTUALLY_AT_IM_POSINFINITY ← prove
   r"!p. eventually p at_im_posinfinity <=> ?b. !z. b <= Im z ==> p z"
   (← do pure (
    REWRITE_TAC [eventually, AT_IM_POSINFINITY, NETLIMITS_AT_IM_POSINFINITY] THEN
    REWRITE_TAC [EXISTS_IN_GSPEC] THEN
    REWRITE_TAC [← SET_RULE (← q r"~({(f:A->B) x | x IN (:A)} = {})")] THEN
    REWRITE_TAC [IN_ELIM_THM, DIFF_EMPTY, IN_UNIV]))

  let EVENTUALLY_AT_IM_POSINFINITY_LT ← prove
   r"!p. eventually p at_im_posinfinity <=> ?b. !z. b < Im z ==> p z"
   (← do pure (
    GEN_TAC THEN REWRITE_TAC [EVENTUALLY_AT_IM_POSINFINITY] THEN
    EQ_TAC THEN DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THENL
     [EXISTS_TAC (← q r"b:real"), EXISTS_TAC (← q r"(b:real) + &1")] THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC))

  let TRIVIAL_LIMIT_AT_IM_POSINFINITY ← prove
   r"~(trivial_limit at_im_posinfinity)"
   (← do pure (
    REWRITE_TAC [trivial_limit, EVENTUALLY_AT_IM_POSINFINITY] THEN
    REWRITE_TAC [NOT_EXISTS_THM, NOT_FORALL_THM, NOT_IMP] THEN
    X_GEN_TAC (← q r"b:real") THEN EXISTS_TAC (← q r"ii * Cx b") THEN
    REWRITE_TAC [IM_MUL_II, RE_CX, REAL_LE_REFL]))

  let LIM_AT_IM_POSINFINITY ← prove
   r"!f:complex->real^N l.
        (f --> l) at_im_posinfinity <=>
        !e. &0 < e ==> ?b. !z. b <= Im z ==> dist(f z,l) < e"
   (← do pure (
    REWRITE_TAC [tendsto, EVENTUALLY_AT_IM_POSINFINITY]))

  -- The nome q = exp(2 pi i z / h) of period h: algebraic properties.

  let nome ← new_definition
   r"nome h z = cexp(Cx(&2) * Cx pi * ii * z / Cx h)"

  let NOME_NZ ← prove
   r"!h z. ~(nome h z = Cx(&0))"
   (← do pure (
    REWRITE_TAC [nome, CEXP_NZ]))

  let NORM_NOME ← prove
   r"!h z. norm(nome h z) = exp(--(&2 * pi * Im z / h))"
   (← do pure (
    REWRITE_TAC [nome, NORM_CEXP] THEN REPEAT GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [RE_MUL_CX, RE_MUL_II, IM_DIV_CX] THEN REAL_ARITH_TAC))

  let NOME_0 ← prove
   r"!h. nome h (Cx(&0)) = Cx(&1)"
   (← do pure (
    REWRITE_TAC [nome, complex_div, COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO,
                 CEXP_0]))

  let NOME_ADD ← prove
   r"!h w z. nome h (w + z) = nome h w * nome h z"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [nome, ← GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING))

  let NOME_NEG ← prove
   r"!h z. nome h (--z) = inv(nome h z)"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [nome, ← GSYM CEXP_NEG] THEN AP_TERM_TAC THEN
    REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING))

  let NOME_SUB ← prove
   r"!h w z. nome h (w - z) = nome h w / nome h z"
   (← do pure (
    REWRITE_TAC [complex_sub, complex_div, NOME_ADD, NOME_NEG]))

  let NOME_POW ← prove
   r"!h z n. nome h z pow n = nome h (Cx(&n) * z)"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [nome, ← GSYM CEXP_N] THEN AP_TERM_TAC THEN
    REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING))

  let NOME_CNJ ← prove
   r"!h z. cnj(nome h z) = nome h (--cnj z)"
   (← do pure (
    REPEAT GEN_TAC THEN
    REWRITE_TAC [nome, CNJ_CEXP, CNJ_DIV, CNJ_MUL, CNJ_CX, CNJ_II] THEN
    AP_TERM_TAC THEN REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING))

  let NOME_II_CX ← prove
   r"!h y. nome h (ii * Cx y) = Cx(exp(--(&2 * pi * y / h)))"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [nome, CX_EXP] THEN AP_TERM_TAC THEN
    REWRITE_TAC [CX_NEG, CX_MUL, CX_DIV, complex_div] THEN
    CONV_TAC COMPLEX_RING))

  let NOME_EQ ← prove
   r"!h w z. ~(h = &0)
           ==> (nome h w = nome h z <=>
                ?n. integer n /\ w = z + Cx(n * h))"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [nome, CEXP_EQ] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    MP_TAC PI_NZ THEN UNDISCH_TAC (← q r"~(h = &0)") THEN
    REWRITE_TAC [← GSYM CX_INJ, CX_MUL] THEN CONV_TAC COMPLEX_FIELD))

  let NOME_EQ_1 ← prove
   r"!h z. ~(h = &0)
         ==> (nome h z = Cx(&1) <=> ?n. integer n /\ z = Cx(n * h))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"h:real", ← q r"z:complex", ← q r"Cx(&0)"] NOME_EQ) THEN
    ASM_REWRITE_TAC [NOME_0, COMPLEX_ADD_LID]))

  let NOME_ADD_INTEGER_PERIOD ← prove
   r"!h z n. integer n ==> nome h (z + Cx(n * h)) = nome h z"
   (← do pure (
    REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"h = &0") THENL
     [ASM_REWRITE_TAC [REAL_MUL_RZERO, COMPLEX_ADD_RID],
      ASM_SIMP_TAC [NOME_EQ] THEN EXISTS_TAC (← q r"n:real") THEN ASM_REWRITE_TAC []]))

  let NOME_ADD_PERIOD ← prove
   r"!h z. nome h (z + Cx h) = nome h z"
   (← do pure (
    REPEAT GEN_TAC THEN
    MP_TAC (← SPECL [← q r"h:real", ← q r"z:complex", ← q r"&1:real"] NOME_ADD_INTEGER_PERIOD) THEN
    REWRITE_TAC [INTEGER_CLOSED, REAL_MUL_LID]))

  -- The nome as a holomorphic map: derivative, modulus, image, behaviour at
  -- +i oo and local inverses.

  let HAS_COMPLEX_DERIVATIVE_NOME ← prove
   r"!h z. (nome h has_complex_derivative
          (Cx(&2) * Cx pi * ii / Cx h * nome h z)) (at z)"
   (← do pure (
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     (← q r"nome h = \z. cexp((Cx(&2) * Cx pi * ii / Cx h) * z)")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, nome] THEN GEN_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING,
      COMPLEX_DIFF_TAC THEN CONV_TAC COMPLEX_RING]))

  let COMPLEX_DIFFERENTIABLE_AT_NOME ← prove
   r"!h z. nome h complex_differentiable at z"
   (← do pure (
    REWRITE_TAC [complex_differentiable] THEN
    MESON_TAC [HAS_COMPLEX_DERIVATIVE_NOME]))

  let HOLOMORPHIC_ON_NOME ← prove
   r"!h s. nome h holomorphic_on s"
   (← do pure (
    REWRITE_TAC [holomorphic_on] THEN
    MESON_TAC [HAS_COMPLEX_DERIVATIVE_NOME, HAS_COMPLEX_DERIVATIVE_AT_WITHIN]))

  let CONTINUOUS_AT_NOME ← prove
   r"!h z. nome h continuous at z"
   (← do pure (
    SIMP_TAC [COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
              COMPLEX_DIFFERENTIABLE_AT_NOME]))

  let CONTINUOUS_ON_NOME ← prove
   r"!h s. nome h continuous_on s"
   (← do pure (
    SIMP_TAC [HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_NOME]))

  let NORM_NOME_LT ← prove
   r"!h b z. &0 < h
           ==> (norm(nome h z) < exp(--(&2 * pi * b / h)) <=> b < Im z)"
   (← do pure (
    SIMP_TAC [NORM_NOME, REAL_EXP_MONO_LT, REAL_LT_NEG2, REAL_LT_LMUL_EQ,
              REAL_LT_DIV2_EQ, PI_POS, REAL_OF_NUM_LT, ARITH]))

  let NORM_NOME_LT_1 ← prove
   r"!h z. &0 < h ==> (norm(nome h z) < &1 <=> &0 < Im z)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"h:real", ← q r"&0:real", ← q r"z:complex"] NORM_NOME_LT) THEN
    ASM_REWRITE_TAC [real_div, REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_NEG_0,
                     REAL_EXP_0]))

  let NORM_NOME_LE ← prove
   r"!h b z. &0 < h
           ==> (norm(nome h z) <= exp(--(&2 * pi * b / h)) <=> b <= Im z)"
   (← do pure (
    SIMP_TAC [NORM_NOME, REAL_EXP_MONO_LE, REAL_LE_NEG2, REAL_LE_LMUL_EQ,
              REAL_LE_DIV2_EQ, PI_POS, REAL_OF_NUM_LT, ARITH]))

  let NORM_NOME_EQ ← prove
   r"!h y z. ~(h = &0)
           ==> (norm(nome h z) = exp(--(&2 * pi * y / h)) <=> Im z = y)"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [NORM_NOME, REAL_EXP_INJ, REAL_EQ_NEG2] THEN
    MP_TAC PI_POS THEN UNDISCH_TAC (← q r"~(h = &0)") THEN CONV_TAC REAL_FIELD))

  let NOME_IN_BALL ← prove
   r"!h b z. &0 < h
           ==> (nome h z IN ball(Cx(&0),exp(--(&2 * pi * b / h))) <=>
                b < Im z)"
   (← do pure (
    SIMP_TAC [COMPLEX_IN_BALL_0, NORM_NOME_LT]))

  let NOME_CLOG ← prove
   r"!h q. ~(h = &0) /\ ~(q = Cx(&0))
         ==> nome h (Cx h * clog q / (Cx(&2) * Cx pi * ii)) = q"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [nome] THEN
    SUBGOAL_THEN
     (← q r"Cx(&2) * Cx pi * ii * (Cx h * clog q / (Cx(&2) * Cx pi * ii)) / Cx h =
      clog q")
    SUBST1_TAC THENL
     [MP_TAC PI_NZ THEN UNDISCH_TAC (← q r"~(h = &0)") THEN
      REWRITE_TAC [← GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD,
      ASM_SIMP_TAC [CEXP_CLOG]]))

  let NOME_SURJ ← prove
   r"!h q y. ~(h = &0) /\ norm q = exp(--(&2 * pi * y / h))
           ==> ?z. Im z = y /\ nome h z = q"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(q = Cx(&0))") ASSUME_TAC THENL
     [ASM_REWRITE_TAC [← GSYM COMPLEX_NORM_ZERO, REAL_EXP_NZ], ALL_TAC] THEN
    EXISTS_TAC (← q r"Cx h * clog q / (Cx(&2) * Cx pi * ii)") THEN
    MP_TAC (← SPECL [← q r"h:real", ← q r"y:real",
                     ← q r"Cx h * clog q / (Cx(&2) * Cx pi * ii)"] NORM_NOME_EQ) THEN
    ASM_SIMP_TAC [NOME_CLOG]))

  let NOME_SURJ_BALL ← prove
   r"!h b q. &0 < h /\ q IN ball(Cx(&0),exp(--(&2 * pi * b / h))) /\
           ~(q = Cx(&0))
           ==> ?z. b < Im z /\ nome h z = q"
   (← do pure (
    REPEAT STRIP_TAC THEN
    EXISTS_TAC (← q r"Cx h * clog q / (Cx(&2) * Cx pi * ii)") THEN
    MP_TAC (← SPECL [← q r"h:real", ← q r"b:real",
                     ← q r"Cx h * clog q / (Cx(&2) * Cx pi * ii)"] NOME_IN_BALL) THEN
    ASM_SIMP_TAC [NOME_CLOG, REAL_LT_IMP_NZ]))

  let IMAGE_NOME_HALFPLANE ← prove
   r"!h b. &0 < h
         ==> IMAGE (nome h) {z | b < Im z} =
             ball(Cx(&0),exp(--(&2 * pi * b / h))) DELETE Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
    REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM, IN_DELETE, IN_IMAGE] THEN
    ASM_SIMP_TAC [NOME_IN_BALL, NOME_NZ] THEN
    ASM_SMT_TAC [NOME_SURJ_BALL]))

  let EVENTUALLY_AT_IM_POSINFINITY_NOME ← prove
   r"!h p. &0 < h
         ==> (eventually (\z. p(nome h z)) at_im_posinfinity <=>
              eventually p (at(Cx(&0))))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    REWRITE_TAC [EVENTUALLY_AT_IM_POSINFINITY_LT, EVENTUALLY_AT] THEN
    REWRITE_TAC [dist, COMPLEX_SUB_RZERO, COMPLEX_NORM_NZ] THEN EQ_TAC THENL
     [DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN
      EXISTS_TAC (← q r"exp(--(&2 * pi * b / h))") THEN
      REWRITE_TAC [REAL_EXP_POS_LT, ← GSYM COMPLEX_IN_BALL_0] THEN
      ASM_SMT_TAC [NOME_SURJ_BALL],
      DISCH_THEN (X_CHOOSE_THEN (← q r"d:real") STRIP_ASSUME_TAC) THEN
      EXISTS_TAC (← q r"--(h * log d / (&2 * pi))") THEN
      X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC [NOME_NZ] THEN
      SUBGOAL_THEN (← q r"d = exp(--(&2 * pi * --(h * log d / (&2 * pi)) / h))")
      SUBST1_TAC THENL
       [SUBGOAL_THEN (← q r"--(&2 * pi * --(h * log d / (&2 * pi)) / h) = log d")
        SUBST1_TAC THENL
         [MP_TAC PI_POS THEN UNDISCH_TAC (← q r"&0 < h") THEN CONV_TAC REAL_FIELD,
          ASM_SIMP_TAC [EXP_LOG]],
        ASM_SIMP_TAC [NORM_NOME_LT]]]))

  let LIM_AT_IM_POSINFINITY_NOME ← prove
   r"!h (g:complex->real^N) l.
        &0 < h
        ==> (((\z. g(nome h z)) --> l) at_im_posinfinity <=>
             (g --> l) (at(Cx(&0))))"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [tendsto] THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"\q. dist((g:complex->real^N) q,l) < e"]
      EVENTUALLY_AT_IM_POSINFINITY_NOME) THEN
    ASM_REWRITE_TAC []))

  let LIM_NOME_AT_IM_POSINFINITY ← prove
   r"!h. &0 < h ==> (nome h --> Cx(&0)) at_im_posinfinity"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"\q:complex. q", ← q r"Cx(&0)"]
      LIM_AT_IM_POSINFINITY_NOME) THEN
    ASM_REWRITE_TAC [LIM_AT_ID, ETA_AX]))

  let NOME_LOCAL_INVERSE ← prove
   r"!h z. ~(h = &0)
         ==> ?l. l holomorphic_on ball(nome h z,norm(nome h z)) /\
                 l(nome h z) = z /\
                 !q. q IN ball(nome h z,norm(nome h z)) ==> nome h (l q) = q"
   (← do pure (
    REPEAT STRIP_TAC THEN ABBREV_TAC (← q r"q0 = nome h z") THEN
    SUBGOAL_THEN (← q r"~(q0 = Cx(&0))") ASSUME_TAC THENL
     [ASM_MESON_TAC [NOME_NZ], ALL_TAC] THEN
    SUBGOAL_THEN (← q r"!q. q IN ball(q0,norm q0) ==> &0 < Re(q / q0)")
    ASSUME_TAC THENL
     [REWRITE_TAC [IN_BALL, dist] THEN X_GEN_TAC (← q r"q:complex") THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"norm(q / q0 - Cx(&1)) < &1") MP_TAC THENL
       [SUBGOAL_THEN (← q r"q / q0 - Cx(&1) = --((q0 - q) / q0)") SUBST1_TAC THENL
         [UNDISCH_TAC (← q r"~(q0 = Cx(&0))") THEN CONV_TAC COMPLEX_FIELD,
          ASM_SIMP_TAC [NORM_NEG, COMPLEX_NORM_DIV, REAL_LT_LDIV_EQ,
                        COMPLEX_NORM_NZ, REAL_MUL_LID]],
        MP_TAC (← SPEC (← q r"q / q0 - Cx(&1)") COMPLEX_NORM_GE_RE_IM) THEN
        REWRITE_TAC [RE_SUB, RE_CX] THEN REAL_ARITH_TAC],
      ALL_TAC] THEN
    EXISTS_TAC (← q r"\q. z + Cx h * clog(q / q0) / (Cx(&2) * Cx pi * ii)") THEN
    REWRITE_TAC [] THEN REPEAT CONJ_TAC THENL
     [SIMP_TAC [HOLOMORPHIC_ON_OPEN, OPEN_BALL, ← GSYM complex_differentiable] THEN
      X_GEN_TAC (← q r"q:complex") THEN DISCH_TAC THEN
      COMPLEX_DIFFERENTIABLE_TAC THEN ASM_SIMP_TAC [CX_2PII_NZ],
      ASM_SIMP_TAC [COMPLEX_DIV_REFL, CLOG_1] THEN
      REWRITE_TAC [complex_div, COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO,
                   COMPLEX_ADD_RID],
      X_GEN_TAC (← q r"q:complex") THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"~(q / q0 = Cx(&0))") ASSUME_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"q:complex")) THEN
        ASM_REWRITE_TAC [RE_CX, REAL_LT_REFL],
        ASM_SIMP_TAC [NOME_ADD, NOME_CLOG, COMPLEX_DIV_LMUL]]]))

  -- @@RETURN BEGIN
  pure { at_im_posinfinity, AT_IM_POSINFINITY, NETLIMITS_AT_IM_POSINFINITY,
         EVENTUALLY_AT_IM_POSINFINITY, EVENTUALLY_AT_IM_POSINFINITY_LT,
         TRIVIAL_LIMIT_AT_IM_POSINFINITY, LIM_AT_IM_POSINFINITY, nome, NOME_NZ, NORM_NOME,
         NOME_0, NOME_ADD, NOME_NEG, NOME_SUB, NOME_POW, NOME_CNJ, NOME_II_CX, NOME_EQ,
         NOME_EQ_1, NOME_ADD_INTEGER_PERIOD, NOME_ADD_PERIOD, HAS_COMPLEX_DERIVATIVE_NOME,
         COMPLEX_DIFFERENTIABLE_AT_NOME, HOLOMORPHIC_ON_NOME, CONTINUOUS_AT_NOME,
         CONTINUOUS_ON_NOME, NORM_NOME_LT, NORM_NOME_LT_1, NORM_NOME_LE, NORM_NOME_EQ,
         NOME_IN_BALL, NOME_CLOG, NOME_SURJ, NOME_SURJ_BALL, IMAGE_NOME_HALFPLANE,
         EVENTUALLY_AT_IM_POSINFINITY_NOME, LIM_AT_IM_POSINFINITY_NOME,
         LIM_NOME_AT_IM_POSINFINITY, NOME_LOCAL_INVERSE }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Periodic functions on a half-plane are functions of the nome; q-series    -/
/- are power series on a disc; the coefficients qcoefficient; behaviour at   -/
/- +i oo (periodic_holomorphic.ml 443-866).                                  -/
/- ------------------------------------------------------------------------- -/

structure PHB where
  -- @@FIELDS
  PERIODIC_INTEGER_MULTIPLE_HALFPLANE : thm
  PERIODIC_NOME_EQ : thm
  HOLOMORPHIC_PERIODIC_FACTORIZATION : thm
  HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED : thm
  HOLOMORPHIC_PERIODIC_QSERIES : thm
  QSERIES_POWER_SERIES : thm
  QSERIES_UNIQUE : thm
  qcoefficient : thm
  QCOEFFICIENT_UNIQUE : thm
  QSERIES_QCOEFFICIENT : thm
  HOLOMORPHIC_PERIODIC_QCOEFFICIENT : thm
  QCOEFFICIENT_EVENTUALLY : thm
  QSERIES_LIMIT : thm
  QSERIES_LIM_NULL : thm
  QSERIES_EQ_0 : thm
  QSERIES_IMP_HOLOMORPHIC : thm
  QSERIES_IMP_PERIODIC : thm
  QSERIES_IMP_BOUNDED : thm
  QSERIES_QCOEFFICIENT_EQ : thm
  HOLOMORPHIC_PERIODIC_LIMIT : thm
  HOLOMORPHIC_PERIODIC_LIM_NULL : thm
  HOLOMORPHIC_PERIODIC_EQ_0 : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPHB [HolBase] (D : PeriodicHolomorphicDeps) (BPHA : PHA) :
    ExceptT String IO PHB := do
  -- @@SCOPE BEGIN
  let { EVENTUALLY_AT_IM_POSINFINITY_LT, EVENTUALLY_AT_IM_POSINFINITY_NOME,
        HOLOMORPHIC_ON_NOME, LIM_AT_IM_POSINFINITY_NOME, NOME_ADD_PERIOD, NOME_EQ,
        NOME_IN_BALL, NOME_LOCAL_INVERSE, NOME_NZ, NOME_SURJ_BALL,
        TRIVIAL_LIMIT_AT_IM_POSINFINITY, .. } := BPHA
  let { HOLOMORPHIC_POWER_SERIES, .. } := D.kyal
  let { HIGHER_COMPLEX_DERIVATIVE_POWER_SERIES, POWER_SERIES_HOLOMORPHIC, .. } := D.kyaq
  let { HOLOMORPHIC_ON_EXTEND_BOUNDED, .. } := D.kyaw
  let { LIM_IMP_EVENTUALLY_BOUNDED, .. } := D.qtopology
  let { LIMPT_BALL, LIMPT_DELETE, SERIES_0, .. } := D.ky.qtopology
  let { REAL_MAX_LT, .. } := D.ky.qsession
  let { REAL_EXP_POS_LE, REAL_EXP_POS_LT, .. } := D.ky.mt.ra.tsb
  let { COMPLEX_IN_BALL_0, .. } := D.ky.mt.ra.ts.kna
  let { complex_differentiable, COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT,
        higher_complex_derivative, HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT,
        HOLOMORPHIC_ON_OPEN, HOLOMORPHIC_ON_SUBSET, .. } := D.ky.mt.ra.ts.kne
  let { HOLOMORPHIC_TRANSFORM, .. } := D.ky.mt.ra.ts.kng
  let { HOLOMORPHIC_ON_COMPOSE_GEN, .. } := D.ky.mt.ra.ts.knh
  let { POWER_SERIES_UNIQUE, .. } := D.ky.mt.ra.ts.knr
  let { INTEGER_CASES, .. } := D.ky.mt.ra.ts.qfloor
  let { IN_FROM, .. } := D.ky.mt.ra.ts.qmisc
  let { COMPLEX_ADD_RID, COMPLEX_MUL_LZERO, COMPLEX_MUL_RID, COMPLEX_MUL_RZERO,
        COMPLEX_SUB_RZERO, .. } := D.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_POW_ZERO, COMPLEX_VEC_0, CX_ADD, CX_MUL, CX_NEG, IM_ADD, IM_CX,
        .. } := D.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_DIV_1, COMPLEX_NORM_NZ, .. } := D.ky.mt.ra.ts.cn.cxf
  let { INFSUM_UNIQUE, SERIES_VSUM, summable, SUMS_INFSUM,
        .. } := D.ky.mt.ra.ts.cn.qtopology
  let { FACT, .. } := D.ky.mt.ra.ts.cn.qsession
  let { SERIES_UNIQUE, .. } := D.ky.mt.ra.ts.cn.ms.qtopology2
  let { ASM_MESON_TAC, INDUCT_TAC, MESON_TAC, new_definition, SELECT_CONV,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx
  let { LE_0, .. } := D.ky.mt.ra.ts.cn.cx.cpx
  let { EQ_TRANS, FINITE_SING, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IN_DELETE, INTER_SUBSET, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_INTER, IN_SING, REAL_ADD_RID, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_LT_IMP_NZ, REAL_LT_REFL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LZERO, REAL_OF_NUM_SUC, RIGHT_IMP_EXISTS_THM, SING_SUBSET, SKOLEM_THM,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_THM, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core6
  let { dist, VSUM_SING, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { CENTRE_IN_BALL, CENTRE_IN_CBALL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top1
  let { IN_BALL, INTERIOR_OPEN, LIM_UNIQUE, OPEN_BALL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top4
  let { OPEN_INTER, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top5
  let { CONTINUOUS_AT, .. } := D.ky.mt.ra.ts.cn.ms.ig.dv.qtopology1
  let { LIM_TRANSFORM_EVENTUALLY, .. } := D.ky.mt.ra.ts.cn.ms.ig.dv.qtopology2
  let { OPEN_DELETE, .. } := D.ky.mt.ra.ts.cn.ms.ig.dv.dg.qtopology2
  -- @@SCOPE END

  -- Periodic functions on a half-plane are functions of the nome, and the
  -- holomorphic ones are holomorphic functions of the nome.

  let PERIODIC_INTEGER_MULTIPLE_HALFPLANE ← prove
   r"!(f:complex->A) h b.
        (!z. b < Im z ==> f(z + Cx h) = f z)
        ==> !n z. integer n /\ b < Im z ==> f(z + Cx(n * h)) = f z"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (← q r"!m z. b < Im z ==> (f:complex->A)(z + Cx(&m * h)) = f z")
    ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC [REAL_MUL_LZERO, COMPLEX_ADD_RID] THEN
      X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex")) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z + Cx(&m * h)")) THEN
      ASM_REWRITE_TAC [IM_ADD, IM_CX, REAL_ADD_RID] THEN
      DISCH_THEN (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_SUC, CX_ADD, CX_MUL] THEN
      CONV_TAC COMPLEX_RING,
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [← q r"n:real", ← q r"z:complex"] THEN
    REWRITE_TAC [INTEGER_CASES] THEN
    DISCH_THEN (CONJUNCTS_THEN2
     (DISJ_CASES_THEN (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC)) ASSUME_TAC) THENL
     [ASM_SIMP_TAC [], ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPECL [← q r"m:num", ← q r"z + Cx(-- &m * h)"]) THEN
    ASM_REWRITE_TAC [IM_ADD, IM_CX, REAL_ADD_RID] THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
    REWRITE_TAC [CX_MUL, CX_NEG] THEN CONV_TAC COMPLEX_RING))

  let PERIODIC_NOME_EQ ← prove
   r"!(f:complex->A) h b w z.
        ~(h = &0) /\ (!z. b < Im z ==> f(z + Cx h) = f z) /\
        b < Im z /\ nome h w = nome h z
        ==> f w = f z"
   (← do pure (
    REPEAT STRIP_TAC THEN UNDISCH_TAC (← q r"nome h w = nome h z") THEN
    ASM_SIMP_TAC [NOME_EQ] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"n:real")
     (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    MP_TAC (← ISPECL [← q r"f:complex->A", ← q r"h:real", ← q r"b:real"]
      PERIODIC_INTEGER_MULTIPLE_HALFPLANE) THEN
    ASM_SIMP_TAC []))

  let HOLOMORPHIC_PERIODIC_FACTORIZATION ← prove
   r"!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z)
        ==> ?g. g holomorphic_on
                (ball(Cx(&0),exp(--(&2 * pi * b / h))) DELETE Cx(&0)) /\
                !z. b < Im z ==> f z = g(nome h z)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"b:real"] NOME_SURJ_BALL) THEN
    ASM_REWRITE_TAC [] THEN
    GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV)
     [RIGHT_IMP_EXISTS_THM, SKOLEM_THM] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"l:complex->complex")) THEN
    EXISTS_TAC (← q r"\q. (f:complex->complex)((l:complex->complex) q)") THEN
    REWRITE_TAC [] THEN
    SUBGOAL_THEN
     (← q r"!w z. b < Im z /\ nome h w = nome h z ==> (f:complex->complex) w = f z")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PERIODIC_NOME_EQ THEN
      MAP_EVERY EXISTS_TAC [← q r"h:real", ← q r"b:real"] THEN
      ASM_SIMP_TAC [REAL_LT_IMP_NZ],
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ALL_TAC,
      X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
      ASM_SIMP_TAC [NOME_IN_BALL, NOME_NZ]] THEN
    SIMP_TAC [HOLOMORPHIC_ON_OPEN, OPEN_DELETE, OPEN_BALL, IN_DELETE,
              ← GSYM complex_differentiable] THEN
    X_GEN_TAC (← q r"q0:complex") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"?z0. b < Im z0 /\ nome h z0 = q0")
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"h:real", ← q r"z0:complex"] NOME_LOCAL_INVERSE) THEN
    ASM_SIMP_TAC [REAL_LT_IMP_NZ] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"m:complex->complex") STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     (← q r"!q. q IN ball(q0:complex,norm q0) /\
        q IN ball(Cx(&0),exp(--(&2 * pi * b / h)))
        ==> b < Im((m:complex->complex) q) /\
            (f:complex->complex)(l q) = f(m q)")
    ASSUME_TAC THENL
     [X_GEN_TAC (← q r"q:complex") THEN STRIP_TAC THEN
      MATCH_MP_TAC (← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")) THEN CONJ_TAC THENL
       [MP_TAC (← SPECL [← q r"h:real", ← q r"b:real", ← q r"(m:complex->complex) q"]
          NOME_IN_BALL) THEN
        ASM_SIMP_TAC [],
        DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [] THEN
        SUBGOAL_THEN (← q r"~(q = Cx(&0))") ASSUME_TAC THENL
         [DISCH_THEN SUBST_ALL_TAC THEN
          UNDISCH_TAC (← q r"Cx(&0) IN ball(q0,norm q0)") THEN
          REWRITE_TAC [IN_BALL, dist, COMPLEX_SUB_RZERO, REAL_LT_REFL],
          ASM_SIMP_TAC []]],
      ALL_TAC] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC
     (← q r"ball(q0,norm q0) INTER ball(Cx(&0),exp(--(&2 * pi * b / h)))") THEN
    ASM_SIMP_TAC [OPEN_INTER, OPEN_BALL, IN_INTER, CENTRE_IN_BALL,
                  COMPLEX_NORM_NZ] THEN
    MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC (← q r"(f:complex->complex) o (m:complex->complex)") THEN
    ASM_SIMP_TAC [IN_INTER, o_THM] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC (← q r"{z | b < Im z}") THEN
    ASM_SIMP_TAC [IN_ELIM_THM, IN_INTER] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC (← q r"ball(q0:complex,norm q0)") THEN
    ASM_REWRITE_TAC [INTER_SUBSET]))

  let HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED ← prove
   r"!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?g. g holomorphic_on ball(Cx(&0),exp(--(&2 * pi * b / h))) /\
                !z. b < Im z ==> f z = g(nome h z)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"b:real"]
      HOLOMORPHIC_PERIODIC_FACTORIZATION) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex") STRIP_ASSUME_TAC) THEN
    MP_TAC (← ISPECL [← q r"g:complex->complex", ← q r"Cx(&0)",
                      ← q r"ball(Cx(&0),exp(--(&2 * pi * b / h)))"]
      HOLOMORPHIC_ON_EXTEND_BOUNDED) THEN
    ASM_SIMP_TAC [INTERIOR_OPEN, OPEN_BALL, CENTRE_IN_BALL, REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC (← TAUT (← q r"q /\ (p ==> r) ==> (p <=> q) ==> r")) THEN CONJ_TAC THENL
     [EXISTS_TAC (← q r"B:real") THEN
      MP_TAC (← ISPECL [← q r"h:real", ← q r"\q. norm((g:complex->complex) q) <= B"]
        EVENTUALLY_AT_IM_POSINFINITY_NOME) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
      UNDISCH_TAC
       (← q r"eventually (\z. norm((f:complex->complex) z) <= B)
                 at_im_posinfinity") THEN
      REWRITE_TAC [EVENTUALLY_AT_IM_POSINFINITY_LT] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"c:real")) THEN EXISTS_TAC (← q r"max b c:real") THEN
      REWRITE_TAC [REAL_MAX_LT] THEN ASM_MESON_TAC [],
      DISCH_THEN (X_CHOOSE_THEN (← q r"g':complex->complex") STRIP_ASSUME_TAC) THEN
      EXISTS_TAC (← q r"g':complex->complex") THEN ASM_REWRITE_TAC [] THEN
      X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC [IN_DELETE, NOME_IN_BALL, NOME_NZ]]))

  let HOLOMORPHIC_PERIODIC_QSERIES ← prove
   r"!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ?a. !z. b < Im z
                    ==> ((\n. a n * nome h z pow n) sums f z) (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM (X_CHOOSE_THEN (← q r"g:complex->complex") STRIP_ASSUME_TAC o
      MATCH_MP HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED) THEN
    EXISTS_TAC (← q r"\n. higher_complex_derivative n g (Cx(&0)) / Cx(&(FACT n))") THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    MP_TAC (← ISPECL [← q r"g:complex->complex", ← q r"Cx(&0)", ← q r"nome h z",
                      ← q r"exp(--(&2 * pi * b / h))"] HOLOMORPHIC_POWER_SERIES) THEN
    ASM_SIMP_TAC [NOME_IN_BALL, COMPLEX_SUB_RZERO]))

  -- Series in the nome ("q-series") are power series on a disc; uniqueness
  -- of the coefficients.

  let QSERIES_POWER_SERIES ← (do
    let lemma ← prove
     r"!a:num->complex. ((\n. a n * Cx(&0) pow n) sums a 0) (from 0)"
     (← do pure (
      GEN_TAC THEN MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC (← q r"{0}") THEN
      SIMP_TAC [FINITE_SING, SING_SUBSET, IN_FROM, LE_0, IN_SING, VSUM_SING,
                COMPLEX_POW_ZERO, COMPLEX_MUL_RZERO, COMPLEX_MUL_RID,
                COMPLEX_VEC_0]))
    prove
     r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> ?g. g holomorphic_on ball(Cx(&0),exp(--(&2 * pi * b / h))) /\
                (!q. q IN ball(Cx(&0),exp(--(&2 * pi * b / h)))
                     ==> ((\n. a n * q pow n) sums g q) (from 0)) /\
                (!n. higher_complex_derivative n g (Cx(&0)) /
                     Cx(&(FACT n)) = a n) /\
                (!z. b < Im z ==> f z = g(nome h z))"
     (← do pure (
      REPEAT STRIP_TAC THEN
      EXISTS_TAC (← q r"\q. infsum (from 0) (\n. (a:num->complex) n * q pow n)") THEN
      REWRITE_TAC [] THEN
      MATCH_MP_TAC (← TAUT
       (← q r"q /\ (q ==> p) /\ (q ==> r) /\ s ==> p /\ q /\ r /\ s")) THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC (← q r"q:complex") THEN DISCH_TAC THEN REWRITE_TAC [SUMS_INFSUM] THEN
        ASM_CASES_TAC (← q r"q = Cx(&0)") THENL
         [ASM_REWRITE_TAC [summable] THEN MESON_TAC [lemma],
          MP_TAC (← SPECL [← q r"h:real", ← q r"b:real", ← q r"q:complex"] NOME_SURJ_BALL) THEN
          ASM_REWRITE_TAC [] THEN
          DISCH_THEN (X_CHOOSE_THEN (← q r"z:complex")
           (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
          REWRITE_TAC [summable] THEN EXISTS_TAC (← q r"(f:complex->complex) z") THEN
          ASM_SIMP_TAC []],
        DISCH_TAC THEN MATCH_MP_TAC POWER_SERIES_HOLOMORPHIC THEN
        MAP_EVERY EXISTS_TAC [← q r"a:num->complex", ← q r"from 0"] THEN
        ASM_REWRITE_TAC [COMPLEX_SUB_RZERO],
        DISCH_TAC THEN X_GEN_TAC (← q r"n:num") THEN
        MATCH_MP_TAC (← INST [(← q r"from 0", ← q r"k:num->bool")]
          HIGHER_COMPLEX_DERIVATIVE_POWER_SERIES) THEN
        EXISTS_TAC (← q r"exp(--(&2 * pi * b / h))") THEN
        ASM_REWRITE_TAC [REAL_EXP_POS_LT, IN_FROM, LE_0, dist, COMPLEX_SUB_RZERO,
                         ← GSYM COMPLEX_IN_BALL_0],
        X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC []])))

  let QSERIES_UNIQUE ← prove
   r"!h f a a' b b'.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b' < Im z ==> ((\n. a' n * nome h z pow n) sums f z) (from 0))
        ==> a = a'"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real"]
      QSERIES_POWER_SERIES) THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"a':num->complex", ← q r"b':real"]
      QSERIES_POWER_SERIES) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g':complex->complex") STRIP_ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex") STRIP_ASSUME_TAC) THEN
    REWRITE_TAC [FUN_EQ_THM] THEN
    MP_TAC (← ISPECL
     [← q r"g:complex->complex", ← q r"g':complex->complex",
      ← q r"a:num->complex", ← q r"a':num->complex", ← q r"from 0",
      ← q r"exp(--(&2 * pi * b / h))", ← q r"exp(--(&2 * pi * b' / h))",
      ← q r"ball(Cx(&0),exp(--(&2 * pi * max b b' / h))) DELETE Cx(&0)",
      ← q r"Cx(&0)"] POWER_SERIES_UNIQUE) THEN
    ASM_REWRITE_TAC [IN_FROM, LE_0, REAL_EXP_POS_LT, COMPLEX_SUB_RZERO] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC (← q r"q:complex") THEN REWRITE_TAC [IN_DELETE] THEN STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"h:real", ← q r"max b b':real", ← q r"q:complex"] NOME_SURJ_BALL) THEN
      ASM_REWRITE_TAC [REAL_MAX_LT] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"z:complex") STRIP_ASSUME_TAC) THEN
      UNDISCH_THEN (← q r"nome h z = q") (SUBST1_TAC o SYM) THEN
      TRANS_TAC EQ_TRANS (← q r"(f:complex->complex) z") THEN
      CONJ_TAC THENL [CONV_TAC SYM_CONV, ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
      REWRITE_TAC [LIMPT_DELETE, LIMPT_BALL, CENTRE_IN_CBALL, REAL_EXP_POS_LT,
                   REAL_EXP_POS_LE]]))

  -- The coefficients of the expansion of f in the nome of period h.

  let qcoefficient ← new_definition
   r"qcoefficient h (f:complex->complex) =
    @a. ?b. !z. b < Im z
                ==> ((\n. a n * nome h z pow n) sums f z) (from 0)"

  let QCOEFFICIENT_UNIQUE ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> qcoefficient h f = a"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"?c. !z. c < Im z
            ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z) (from 0)")
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC [qcoefficient] THEN CONV_TAC SELECT_CONV THEN
      MAP_EVERY EXISTS_TAC [← q r"a:num->complex", ← q r"b:real"] THEN ASM_REWRITE_TAC [],
      MATCH_MP_TAC QSERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [← q r"h:real", ← q r"f:complex->complex", ← q r"c:real", ← q r"b:real"] THEN
      ASM_REWRITE_TAC []]))

  let QSERIES_QCOEFFICIENT ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                    (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP QCOEFFICIENT_UNIQUE) THEN
    ASM_REWRITE_TAC []))

  let HOLOMORPHIC_PERIODIC_QCOEFFICIENT ← prove
   r"!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> !z. b < Im z
                ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                    (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM (X_CHOOSE_TAC (← q r"a:num->complex") o
      MATCH_MP HOLOMORPHIC_PERIODIC_QSERIES) THEN
    MATCH_MP_TAC QSERIES_QCOEFFICIENT THEN EXISTS_TAC (← q r"a:num->complex") THEN
    ASM_REWRITE_TAC []))

  let QCOEFFICIENT_EVENTUALLY ← prove
   r"!h f g. eventually (\z. f z = g z) at_im_posinfinity
           ==> qcoefficient h f = qcoefficient h g"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [EVENTUALLY_AT_IM_POSINFINITY_LT] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"c:real")) THEN REWRITE_TAC [qcoefficient] THEN
    AP_TERM_TAC THEN ABS_TAC THEN EQ_TAC THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN EXISTS_TAC (← q r"max b c:real") THEN
    REWRITE_TAC [REAL_MAX_LT] THEN X_GEN_TAC (← q r"z:complex") THEN STRIP_TAC THEN
    REPEAT (FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex"))) THEN
    ASM_REWRITE_TAC [] THEN MESON_TAC []))

  -- Behaviour at +i oo, and the converse of the expansion theorem.

  let QSERIES_LIMIT ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> (f --> a 0) at_im_posinfinity"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real"]
      QSERIES_POWER_SERIES) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex") STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
    EXISTS_TAC (← q r"\z. (g:complex->complex)(nome h z)") THEN CONJ_TAC THENL
     [REWRITE_TAC [EVENTUALLY_AT_IM_POSINFINITY_LT] THEN
      EXISTS_TAC (← q r"b:real") THEN ASM_SIMP_TAC [],
      ALL_TAC] THEN
    ASM_SIMP_TAC [LIM_AT_IM_POSINFINITY_NOME] THEN
    SUBGOAL_THEN (← q r"(a:num->complex) 0 = g(Cx(&0))") SUBST1_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"0") o
        check (fun th => is_eq (HolCore.Basics.strip_forall (concl th)).2)) THEN
      REWRITE_TAC [higher_complex_derivative, FACT, COMPLEX_DIV_1] THEN
      DISCH_THEN (ACCEPT_TAC o SYM),
      ALL_TAC] THEN
    REWRITE_TAC [← GSYM CONTINUOUS_AT] THEN
    MATCH_MP_TAC COMPLEX_DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC (← q r"ball(Cx(&0),exp(--(&2 * pi * b / h)))") THEN
    ASM_REWRITE_TAC [OPEN_BALL, CENTRE_IN_BALL, REAL_EXP_POS_LT]))

  let QSERIES_LIM_NULL ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> ((f --> Cx(&0)) at_im_posinfinity <=> a 0 = Cx(&0))"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_THEN (ASSUME_TAC o MATCH_MP QSERIES_LIMIT) THEN
    EQ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC (← ISPEC (← q r"at_im_posinfinity") LIM_UNIQUE) THEN
      EXISTS_TAC (← q r"f:complex->complex") THEN
      ASM_REWRITE_TAC [TRIVIAL_LIMIT_AT_IM_POSINFINITY],
      DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC []]))

  let QSERIES_EQ_0 ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> ((!z. b < Im z ==> f z = Cx(&0)) <=> !n. a n = Cx(&0))"
   (← do pure (
    REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [MP_TAC (← ISPECL
       [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"\n:num. Cx(&0)",
        ← q r"b:real", ← q r"b:real"] QSERIES_UNIQUE) THEN
      ASM_SIMP_TAC [COMPLEX_MUL_LZERO, FUN_EQ_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC [← GSYM COMPLEX_VEC_0, SERIES_0],
      X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
      MAP_EVERY EXISTS_TAC
       [← q r"\n. (a:num->complex) n * nome h z pow n", ← q r"from 0"] THEN
      ASM_SIMP_TAC [] THEN
      ASM_REWRITE_TAC [COMPLEX_MUL_LZERO, ← GSYM COMPLEX_VEC_0, SERIES_0]]))

  let QSERIES_IMP_HOLOMORPHIC ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> f holomorphic_on {z | b < Im z}"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real"]
      QSERIES_POWER_SERIES) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex") STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC (← q r"(g:complex->complex) o nome h") THEN
    ASM_SIMP_TAC [IN_ELIM_THM, o_THM] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN
    EXISTS_TAC (← q r"ball(Cx(&0),exp(--(&2 * pi * b / h)))") THEN
    ASM_SIMP_TAC [HOLOMORPHIC_ON_NOME, NOME_IN_BALL, IN_ELIM_THM]))

  let QSERIES_IMP_PERIODIC ← prove
   r"!h f a b.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z ==> f(z + Cx h) = f z"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [← q r"\n. (a:num->complex) n * nome h z pow n", ← q r"from 0"] THEN
    ASM_SIMP_TAC [] THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z + Cx h")) THEN
    ASM_SIMP_TAC [NOME_ADD_PERIOD, IM_ADD, IM_CX, REAL_ADD_RID]))

  let QSERIES_IMP_BOUNDED ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> ?B. eventually (\z. norm(f z) <= B) at_im_posinfinity"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_THEN (MP_TAC o MATCH_MP QSERIES_LIMIT) THEN
    REWRITE_TAC [LIM_IMP_EVENTUALLY_BOUNDED]))

  let QSERIES_QCOEFFICIENT_EQ ← prove
   r"!h f b.
        &0 < h
        ==> ((!z. b < Im z
                  ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                      (from 0)) <=>
             f holomorphic_on {z | b < Im z} /\
             (!z. b < Im z ==> f(z + Cx h) = f z) /\
             (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity))"
   (← do pure (
    REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
        MAP_EVERY EXISTS_TAC [← q r"h:real", ← q r"qcoefficient h f"] THEN
        ASM_REWRITE_TAC [],
        MATCH_MP_TAC QSERIES_IMP_PERIODIC THEN
        EXISTS_TAC (← q r"qcoefficient h f") THEN ASM_SIMP_TAC [REAL_LT_IMP_NZ],
        MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
        MAP_EVERY EXISTS_TAC [← q r"h:real", ← q r"qcoefficient h f", ← q r"b:real"] THEN
        ASM_REWRITE_TAC []],
      STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN
      ASM_REWRITE_TAC [] THEN EXISTS_TAC (← q r"B:real") THEN ASM_REWRITE_TAC []]))

  let HOLOMORPHIC_PERIODIC_LIMIT ← prove
   r"!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> (f --> qcoefficient h f 0) at_im_posinfinity"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC QSERIES_LIMIT THEN
    MAP_EVERY EXISTS_TAC [← q r"h:real", ← q r"b:real"] THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN ASM_REWRITE_TAC []))

  let HOLOMORPHIC_PERIODIC_LIM_NULL ← prove
   r"!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ((f --> Cx(&0)) at_im_posinfinity <=>
             qcoefficient h f 0 = Cx(&0))"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC QSERIES_LIM_NULL THEN
    MAP_EVERY EXISTS_TAC [← q r"h:real", ← q r"b:real"] THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN ASM_REWRITE_TAC []))

  let HOLOMORPHIC_PERIODIC_EQ_0 ← prove
   r"!h f b.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
        ==> ((!z. b < Im z ==> f z = Cx(&0)) <=>
             !n. qcoefficient h f n = Cx(&0))"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC QSERIES_EQ_0 THEN
    EXISTS_TAC (← q r"h:real") THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN ASM_REWRITE_TAC []))

  -- @@RETURN BEGIN
  pure { PERIODIC_INTEGER_MULTIPLE_HALFPLANE, PERIODIC_NOME_EQ,
         HOLOMORPHIC_PERIODIC_FACTORIZATION, HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED,
         HOLOMORPHIC_PERIODIC_QSERIES, QSERIES_POWER_SERIES, QSERIES_UNIQUE, qcoefficient,
         QCOEFFICIENT_UNIQUE, QSERIES_QCOEFFICIENT, HOLOMORPHIC_PERIODIC_QCOEFFICIENT,
         QCOEFFICIENT_EVENTUALLY, QSERIES_LIMIT, QSERIES_LIM_NULL, QSERIES_EQ_0,
         QSERIES_IMP_HOLOMORPHIC, QSERIES_IMP_PERIODIC, QSERIES_IMP_BOUNDED,
         QSERIES_QCOEFFICIENT_EQ, HOLOMORPHIC_PERIODIC_LIMIT,
         HOLOMORPHIC_PERIODIC_LIM_NULL, HOLOMORPHIC_PERIODIC_EQ_0 }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Algebra of the coefficients; a pole of finite order at +i oo; Cauchy's    -/
/- inequality and integral formula for the coefficients                      -/
/- (periodic_holomorphic.ml 867-1356).                                       -/
/- ------------------------------------------------------------------------- -/

structure PHC where
  -- @@FIELDS
  QSERIES_NOME_POW : thm
  QSERIES_CONST : thm
  QCOEFFICIENT_NOME_POW : thm
  QCOEFFICIENT_CONST : thm
  QCOEFFICIENT_CMUL : thm
  QCOEFFICIENT_NEG : thm
  QCOEFFICIENT_ADD : thm
  QCOEFFICIENT_SUB : thm
  QSERIES_ABSCONV : thm
  QSERIES_MUL : thm
  QCOEFFICIENT_MUL : thm
  QCOEFFICIENT_NOME_POW_MUL : thm
  QSERIES_TRANSLATION : thm
  QCOEFFICIENT_TRANSLATION : thm
  HOLOMORPHIC_PERIODIC_QSERIES_POLE : thm
  QSERIES_COEFFICIENT_BOUND : thm
  QCOEFFICIENT_BOUND : thm
  QSERIES_COEFFICIENT_PATH_INTEGRAL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPHC [HolBase] (D : PeriodicHolomorphicDeps) (BPHA : PHA) (BPHB : PHB) :
    ExceptT String IO PHC := do
  -- @@SCOPE BEGIN
  let { HOLOMORPHIC_ON_NOME, nome, NOME_ADD, NOME_ADD_PERIOD, NOME_NZ, NOME_SURJ,
        NORM_NOME_LT, .. } := BPHA
  let { HOLOMORPHIC_PERIODIC_QCOEFFICIENT, QCOEFFICIENT_UNIQUE, QSERIES_POWER_SERIES,
        .. } := BPHB
  let { HAS_PATH_INTEGRAL, .. } := D.kyc
  let { HAS_PATH_INTEGRAL_LINEPATH, VECTOR_DERIVATIVE_LINEPATH_AT, .. } := D.kye
  let { CX_2PII_NZ, .. } := D.kyn
  let { CIRCLEPATH, VECTOR_DERIVATIVE_CIRCLEPATH, .. } := D.kyae
  let { CAUCHY_HAS_PATH_INTEGRAL_HIGHER_DERIVATIVE_CIRCLEPATH, .. } := D.kyak
  let { CAUCHY_INEQUALITY, .. } := D.kybc
  let { SERIES_ADD, SERIES_NEG, .. } := D.qtopology
  let { SUMS_REINDEX, .. } := D.ky.qtopology
  let { REAL_MAX_LT, .. } := D.ky.qsession
  let { REAL_SUMMABLE, REAL_SUMMABLE_COMPLEX, .. } := D.ky.mt.rzc
  let { CEXP_ADD, CEXP_NZ, .. } := D.ky.mt.ra.tsa
  let { CX_EXP, REAL_EXP_MONO_LT, REAL_EXP_N, REAL_EXP_NEG, REAL_EXP_NZ, REAL_EXP_POS_LT,
        .. } := D.ky.mt.ra.tsb
  let { PI_POS, .. } := D.ky.mt.ra.tse
  let { COMPLEX_IN_BALL_0, .. } := D.ky.mt.ra.ts.kna
  let { SERIES_COMPLEX_DIV, SERIES_COMPLEX_LMUL, SERIES_COMPLEX_MUL,
        .. } := D.ky.mt.ra.ts.knc
  let { HOLOMORPHIC_ON_IMP_CONTINUOUS_ON, HOLOMORPHIC_ON_SUBSET, .. } := D.ky.mt.ra.ts.kne
  let { HOLOMORPHIC_ON_MUL, HOLOMORPHIC_ON_POW, .. } := D.ky.mt.ra.ts.knh
  let { HAS_INTEGRAL_COMPLEX_LMUL, POWER_SERIES_CONV_IMP_ABSCONV, .. } := D.ky.mt.ra.ts.kno
  let { IN_FROM, .. } := D.ky.mt.ra.ts.qmisc
  let { complex_div, complex_pow, .. } := D.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_ADD_LID, COMPLEX_ADD_RDISTRIB, COMPLEX_MUL_AC, COMPLEX_MUL_ASSOC,
        COMPLEX_MUL_LID, COMPLEX_MUL_LNEG, COMPLEX_MUL_LZERO, COMPLEX_MUL_RID,
        COMPLEX_SUB_LZERO, COMPLEX_SUB_RDISTRIB, COMPLEX_SUB_RZERO,
        .. } := D.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_CMUL, COMPLEX_ENTIRE, COMPLEX_EXPAND, COMPLEX_NORM_CX, COMPLEX_POW_1,
        COMPLEX_POW_ADD, COMPLEX_POW_EQ_0, COMPLEX_POW_MUL, COMPLEX_VEC_0, CX_DIV, CX_INJ,
        CX_MUL, CX_NEG, CX_SUB, IM_ADD, IM_CX, IM_MUL_II, RE_CX,
        .. } := D.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_NORM_DIV, .. } := D.ky.mt.ra.ts.cn.cxf
  let { VSUM_COMPLEX_RMUL, .. } := D.ky.mt.ra.ts.cn.cxi
  let { SERIES_RESTRICT, SERIES_SUB, SERIES_VSUM, summable,
        .. } := D.ky.mt.ra.ts.cn.qtopology
  let { FACT_LT, .. } := D.ky.mt.ra.ts.cn.qsession
  let { FROM_0, .. } := D.ky.mt.ra.ts.cn.ms.qmisc
  let { SUMS_EQ, .. } := D.ky.mt.ra.ts.cn.ms.qtopology2
  let { ARITH_TAC, ASM_MESON_TAC, REAL_ARITH_TAC, .. } := D.ky.mt.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, LE_0, .. } := D.ky.mt.ra.ts.cn.cx.cpx
  let { linepath, .. } := D.ky.mt.ra.ts.cn.ms.ig.qpaths
  let { ARITH, EQ_IMP, ETA_AX, FINITE_NUMSEG, FINITE_SING,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_NUMSEG, IN_SING, NOT_LT, REAL_ABS_NUM, REAL_ADD_LID, REAL_ADD_RID,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_LDIV_EQ, REAL_LT_DIV2_EQ, REAL_LT_IMP_NZ, REAL_LT_LMUL_EQ, REAL_LT_NEG2,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_LT, SING_SUBSET, SUBSET_TRANS, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_div, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core6
  let { DIST_REFL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec1
  let { NORM_NEG, NORM_POS_LE, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { VSUM_EQ, VSUM_SING, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { BALL_SUBSET_CBALL, CENTRE_IN_BALL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top1
  let { REAL_INV_INV, .. } := D.ky.mt.ra.ts.cn.ms.ig.dv.qsession
  let { ADD_SUB, .. } := D.ky.mt.ra.ts.cn.ms.ig.dv.dg.qsession
  let { SUBSET_BALLS, .. } := D.ky.mt.ra.ts.cn.ms.ig.dv.dg.qtopology2
  -- @@SCOPE END

  -- Algebra of the coefficients. The hypotheses say that the functions have
  -- expansions, with any coefficients and on any half-planes.

  let QSERIES_NOME_POW ← prove
   r"!h k z. ((\n. (if n = k then Cx(&1) else Cx(&0)) * nome h z pow n) sums
            nome h z pow k) (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC (← q r"{k:num}") THEN
    SIMP_TAC [FINITE_SING, SING_SUBSET, IN_FROM, LE_0, IN_SING, VSUM_SING,
              COMPLEX_MUL_LZERO, COMPLEX_VEC_0, COMPLEX_MUL_LID]))

  let QSERIES_CONST ← prove
   r"!h c z. ((\n. (if n = 0 then c else Cx(&0)) * nome h z pow n) sums c)
           (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN MATCH_MP_TAC SERIES_VSUM THEN EXISTS_TAC (← q r"{0}") THEN
    SIMP_TAC [FINITE_SING, SING_SUBSET, IN_FROM, LE_0, IN_SING, VSUM_SING,
              COMPLEX_MUL_LZERO, COMPLEX_VEC_0, complex_pow, COMPLEX_MUL_RID]))

  let QCOEFFICIENT_NOME_POW ← prove
   r"!h k n. &0 < h
           ==> qcoefficient h (\z. nome h z pow k) n =
               if n = k then Cx(&1) else Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h (\z. nome h z pow k) =
    \n. if n = k then Cx(&1) else Cx(&0)")
     (fun th => REWRITE_TAC [th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC (← q r"&0:real") THEN
    ASM_REWRITE_TAC [QSERIES_NOME_POW]))

  let QCOEFFICIENT_CONST ← prove
   r"!h c n. &0 < h
           ==> qcoefficient h (\z. c) n = if n = 0 then c else Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h (\z. c) = \n. if n = 0 then c else Cx(&0)")
     (fun th => REWRITE_TAC [th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC (← q r"&0:real") THEN
    ASM_REWRITE_TAC [QSERIES_CONST]))

  let QCOEFFICIENT_CMUL ← prove
   r"!h c f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. c * f z) n = c * qcoefficient h f n"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h f = a /\ qcoefficient h (\z. c * f z) = \n. c * a n")
     (fun th => REWRITE_TAC [th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC (← q r"b:real") THEN
    ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC [← GSYM COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC []))

  let QCOEFFICIENT_NEG ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. --(f z)) n = --(qcoefficient h f n)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h f = a /\ qcoefficient h (\z. --(f z)) = \n. --(a n)")
     (fun th => REWRITE_TAC [th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC (← q r"b:real") THEN
    ASM_REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC [COMPLEX_MUL_LNEG] THEN
    MATCH_MP_TAC SERIES_NEG THEN ASM_SIMP_TAC []))

  let QCOEFFICIENT_ADD ← prove
   r"!h f g a a' b b'.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b' < Im z ==> ((\n. a' n * nome h z pow n) sums g z) (from 0))
        ==> !n. qcoefficient h (\z. f z + g z) n =
                qcoefficient h f n + qcoefficient h g n"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h f = a /\ qcoefficient h g = a' /\
    qcoefficient h (\z. f z + g z) = \n. a n + a' n")
     (fun th => REWRITE_TAC [th]) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THENL
     [EXISTS_TAC (← q r"b:real"), EXISTS_TAC (← q r"b':real"), EXISTS_TAC (← q r"max b b':real")] THEN
    ASM_REWRITE_TAC [REAL_MAX_LT] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC [COMPLEX_ADD_RDISTRIB] THEN MATCH_MP_TAC SERIES_ADD THEN
    ASM_SIMP_TAC []))

  let QCOEFFICIENT_SUB ← prove
   r"!h f g a a' b b'.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b' < Im z ==> ((\n. a' n * nome h z pow n) sums g z) (from 0))
        ==> !n. qcoefficient h (\z. f z - g z) n =
                qcoefficient h f n - qcoefficient h g n"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h f = a /\ qcoefficient h g = a' /\
    qcoefficient h (\z. f z - g z) = \n. a n - a' n")
     (fun th => REWRITE_TAC [th]) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THENL
     [EXISTS_TAC (← q r"b:real"), EXISTS_TAC (← q r"b':real"), EXISTS_TAC (← q r"max b b':real")] THEN
    ASM_REWRITE_TAC [REAL_MAX_LT] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC [COMPLEX_SUB_RDISTRIB] THEN MATCH_MP_TAC SERIES_SUB THEN
    ASM_SIMP_TAC []))

  let QSERIES_ABSCONV ← prove
   r"!h f a b z.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < Im z
        ==> summable (from 0) (\n. lift(norm(a n * nome h z pow n)))"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real"]
      QSERIES_POWER_SERIES) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex") STRIP_ASSUME_TAC) THEN
    ABBREV_TAC (← q r"r = exp(--(&2 * pi * b / h))") THEN
    SUBGOAL_THEN (← q r"norm(nome h z) < r") ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN ASM_SIMP_TAC [NORM_NOME_LT], ALL_TAC] THEN
    ABBREV_TAC (← q r"w = Cx((norm(nome h z) + r) / &2)") THEN
    SUBGOAL_THEN (← q r"norm(nome h z) < norm(w:complex) /\ norm(w:complex) < r")
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN REWRITE_TAC [COMPLEX_NORM_CX] THEN
      MP_TAC (← ISPEC (← q r"nome h z") NORM_POS_LE) THEN
      UNDISCH_TAC (← q r"norm(nome h z) < r") THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"a:num->complex", ← q r"from 0", ← q r"nome h z", ← q r"w:complex"]
      POWER_SERIES_CONV_IMP_ABSCONV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [summable] THEN EXISTS_TAC (← q r"(g:complex->complex) w") THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [COMPLEX_IN_BALL_0],
      DISCH_TAC] THEN
    SUBGOAL_THEN
     (← q r"real_summable (from 0) (\n. norm((a:num->complex) n * nome h z pow n))")
    MP_TAC THENL
     [ASM_REWRITE_TAC [REAL_SUMMABLE_COMPLEX, o_DEF],
      REWRITE_TAC [REAL_SUMMABLE, o_DEF]]))

  let QSERIES_MUL ← prove
   r"!h f g a a' b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b < Im z ==> ((\n. a' n * nome h z pow n) sums g z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. vsum(0..n) (\i. a i * a' (n - i)) * nome h z pow n)
                     sums f z * g z) (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUMS_EQ THEN
    EXISTS_TAC
     (← q r"\n. vsum(0..n)
          (\i. ((a:num->complex) i * nome h z pow i) *
               ((a':num->complex)(n - i) * nome h z pow (n - i)))") THEN
    CONJ_TAC THENL
     [X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
      SIMP_TAC [← GSYM VSUM_COMPLEX_RMUL, FINITE_NUMSEG] THEN
      MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC [IN_NUMSEG] THEN
      X_GEN_TAC (← q r"i:num") THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"nome h z pow n = nome h z pow i * nome h z pow (n - i)")
      SUBST1_TAC THENL
       [REWRITE_TAC [← GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN
        UNDISCH_TAC (← q r"i <= n:num") THEN ARITH_TAC,
        CONV_TAC COMPLEX_RING],
      MP_TAC (← ISPECL [← q r"\n. (a:num->complex) n * nome h z pow n",
                        ← q r"\n. (a':num->complex) n * nome h z pow n",
                        ← q r"(f:complex->complex) z", ← q r"(g:complex->complex) z"]
        SERIES_COMPLEX_MUL) THEN
      REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC [] THEN DISJ1_TAC THEN MATCH_MP_TAC QSERIES_ABSCONV THEN
      MAP_EVERY EXISTS_TAC [← q r"f:complex->complex", ← q r"b:real"] THEN
      ASM_REWRITE_TAC []]))

  let QCOEFFICIENT_MUL ← prove
   r"!h f g a a' b b'.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!z. b' < Im z ==> ((\n. a' n * nome h z pow n) sums g z) (from 0))
        ==> !n. qcoefficient h (\z. f z * g z) n =
                vsum(0..n)
                  (\i. qcoefficient h f i * qcoefficient h g (n - i))"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h f = a /\ qcoefficient h g = a' /\
    qcoefficient h (\z. f z * g z) = \n. vsum(0..n) (\i. a i * a' (n - i))")
     (fun th => REWRITE_TAC [th]) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THENL
     [EXISTS_TAC (← q r"b:real"), EXISTS_TAC (← q r"b':real"), EXISTS_TAC (← q r"max b b':real")] THEN
    ASM_REWRITE_TAC [] THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"f:complex->complex", ← q r"g:complex->complex",
      ← q r"a:num->complex", ← q r"a':num->complex", ← q r"max b b':real"] QSERIES_MUL) THEN
    ASM_SIMP_TAC [REAL_MAX_LT]))

  let QCOEFFICIENT_NOME_POW_MUL ← prove
   r"!h k f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. nome h z pow k * f z) n =
                if n < k then Cx(&0) else qcoefficient h f (n - k)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h f = a /\
    qcoefficient h (\z. nome h z pow k * f z) =
    \n. if n < k then Cx(&0) else a (n - k)")
     (fun th => REWRITE_TAC [th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC (← q r"b:real") THEN
    ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    SUBGOAL_THEN
     (← q r"(\n. (if n < k then Cx(&0) else a (n - k)) * nome h z pow n) =
    (\n. if n IN from k then a (n - k) * nome h z pow n else vec 0)")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, IN_FROM, ← GSYM NOT_LT] THEN GEN_TAC THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_VEC_0],
      ALL_TAC] THEN
    REWRITE_TAC [FROM_0, SERIES_RESTRICT] THEN
    MP_TAC (← ISPECL
     [← q r"k:num", ← q r"\n. (a:num->complex) (n - k) * nome h z pow n",
      ← q r"nome h z pow k * (f:complex->complex) z", ← q r"0"] SUMS_REINDEX) THEN
    REWRITE_TAC [ADD_CLAUSES, ADD_SUB] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    REWRITE_TAC [COMPLEX_POW_ADD] THEN
    GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ABS_CONV)
     [← ExceptT.mk (COMPLEX_RING (← q r"a * q * p = p * a * q"))] THEN
    MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN ASM_SIMP_TAC []))

  let QSERIES_TRANSLATION ← prove
   r"!h f a b x.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. (a n * nome h (Cx x) pow n) * nome h z pow n) sums
                     f(z + Cx x)) (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z + Cx x")) THEN
    ASM_REWRITE_TAC [IM_ADD, IM_CX, REAL_ADD_RID, NOME_ADD, COMPLEX_POW_MUL] THEN
    REWRITE_TAC [COMPLEX_MUL_AC]))

  let QCOEFFICIENT_TRANSLATION ← prove
   r"!h f a b x.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. f(z + Cx x)) n =
                qcoefficient h f n * nome h (Cx x) pow n"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"qcoefficient h f = a /\
    qcoefficient h (\z. f(z + Cx x)) = \n. a n * nome h (Cx x) pow n")
     (fun th => REWRITE_TAC [th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC (← q r"b:real") THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC QSERIES_TRANSLATION THEN
    ASM_REWRITE_TAC []))

  -- A pole of finite order at +i oo: if q^N f(z) is bounded at +i oo, where
  -- q = nome h z, then it has an expansion, and so f has one with
  -- denominator q^N.

  let HOLOMORPHIC_PERIODIC_QSERIES_POLE ← prove
   r"!h f b N.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?B. eventually (\z. norm(nome h z pow N * f z) <= B)
                        at_im_posinfinity)
        ==> !z. b < Im z
                ==> ((\n. qcoefficient h (\z. nome h z pow N * f z) n *
                          nome h z pow n) sums
                     nome h z pow N * f z) (from 0) /\
                    ((\n. qcoefficient h (\z. nome h z pow N * f z) n *
                          nome h z pow n / nome h z pow N) sums
                     f z) (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"\z. nome h z pow N * (f:complex->complex) z", ← q r"b:real"]
     HOLOMORPHIC_PERIODIC_QCOEFFICIENT) THEN
    ASM_SIMP_TAC [NOME_ADD_PERIOD, REAL_LT_IMP_NZ] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN
        REWRITE_TAC [HOLOMORPHIC_ON_NOME, ETA_AX],
        EXISTS_TAC (← q r"B:real") THEN ASM_REWRITE_TAC []],
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"z:complex")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (fun th => tactic_of do pure (
      REWRITE_TAC [th] THEN
      MP_TAC (← SPEC (← q r"nome h z pow N") (← MATCH_MP SERIES_COMPLEX_DIV th)))) THEN
    REWRITE_TAC [complex_div, COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC (← ExceptT.mk (COMPLEX_FIELD (← q r"~(x = Cx(&0)) ==> (x * y) * inv x = y"))) THEN
    REWRITE_TAC [COMPLEX_POW_EQ_0, NOME_NZ]))

  -- Cauchy's inequality and Cauchy's integral formula for the coefficients.

  let QSERIES_COEFFICIENT_BOUND ← prove
   r"!h f a b B y n.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < y /\ (!z. Im z = y ==> norm(f z) <= B)
        ==> norm(a n) <= B * exp(&2 * pi * &n * y / h)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real"]
      QSERIES_POWER_SERIES) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex") STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM (SUBST1_TAC o SYM o SPEC (← q r"n:num") o
      check (fun th => is_eq (HolCore.Basics.strip_forall (concl th)).2)) THEN
    MP_TAC (← ISPECL
     [← q r"g:complex->complex", ← q r"Cx(&0)", ← q r"exp(--(&2 * pi * y / h))", ← q r"B:real",
      ← q r"n:num"] CAUCHY_INEQUALITY) THEN
    REWRITE_TAC [REAL_EXP_POS_LT, COMPLEX_SUB_LZERO, NORM_NEG] THEN
    ANTS_TAC THENL
     [SUBGOAL_THEN
       (← q r"cball(Cx(&0),exp(--(&2 * pi * y / h))) SUBSET
      ball(Cx(&0),exp(--(&2 * pi * b / h)))")
      ASSUME_TAC THENL
       [REWRITE_TAC [SUBSET_BALLS, DIST_REFL, REAL_ADD_LID, REAL_EXP_MONO_LT,
                     REAL_LT_NEG2] THEN
        DISJ1_TAC THEN
        ASM_SIMP_TAC [REAL_LT_LMUL_EQ, REAL_LT_DIV2_EQ, PI_POS, REAL_OF_NUM_LT,
                      ARITH],
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        ASM_MESON_TAC [HOLOMORPHIC_ON_SUBSET],
        ASM_MESON_TAC [HOLOMORPHIC_ON_SUBSET, BALL_SUBSET_CBALL, SUBSET_TRANS],
        X_GEN_TAC (← q r"q:complex") THEN DISCH_TAC THEN
        MP_TAC (← SPECL [← q r"h:real", ← q r"q:complex", ← q r"y:real"] NOME_SURJ) THEN
        ASM_SIMP_TAC [REAL_LT_IMP_NZ] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"z:complex")
         (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
        SUBGOAL_THEN (← q r"(g:complex->complex)(nome h z) = f z") SUBST1_TAC THENL
         [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC [],
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC []]],
      ALL_TAC] THEN
    REWRITE_TAC [COMPLEX_NORM_DIV, COMPLEX_NORM_CX, REAL_ABS_NUM] THEN
    SIMP_TAC [REAL_LE_LDIV_EQ, REAL_OF_NUM_LT, FACT_LT] THEN
    SUBGOAL_THEN
     (← q r"exp(--(&2 * pi * y / h)) pow n = inv(exp(&2 * pi * &n * y / h))")
    SUBST1_TAC THENL
     [REWRITE_TAC [← GSYM REAL_EXP_N, ← GSYM REAL_EXP_NEG] THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC,
      REWRITE_TAC [real_div, REAL_INV_INV] THEN REAL_ARITH_TAC]))

  let QCOEFFICIENT_BOUND ← prove
   r"!h f b B y n.
        &0 < h /\ f holomorphic_on {z | b < Im z} /\
        (!z. b < Im z ==> f(z + Cx h) = f z) /\
        (?C. eventually (\z. norm(f z) <= C) at_im_posinfinity) /\
        b < y /\ (!z. Im z = y ==> norm(f z) <= B)
        ==> norm(qcoefficient h f n) <= B * exp(&2 * pi * &n * y / h)"
   (← do pure (
    REPEAT STRIP_TAC THEN MATCH_MP_TAC QSERIES_COEFFICIENT_BOUND THEN
    MAP_EVERY EXISTS_TAC [← q r"f:complex->complex", ← q r"b:real"] THEN
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC HOLOMORPHIC_PERIODIC_QCOEFFICIENT THEN ASM_REWRITE_TAC [] THEN
    EXISTS_TAC (← q r"C:real") THEN ASM_REWRITE_TAC []))

  let QSERIES_COEFFICIENT_PATH_INTEGRAL ← (do
    let lemma ← prove
     r"!h f a b y n.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < y
        ==> ((\z. f z / nome h z pow n) has_path_integral Cx h * a n)
            (linepath(ii * Cx y,ii * Cx y + Cx h))"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real"]
       QSERIES_POWER_SERIES) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex") STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM (SUBST1_TAC o SYM o SPEC (← q r"n:num") o
        check (fun th => is_eq (HolCore.Basics.strip_forall (concl th)).2)) THEN
      MP_TAC (← ISPECL
       [← q r"g:complex->complex", ← q r"Cx(&0)", ← q r"exp(--(&2 * pi * y / h))", ← q r"n:num",
        ← q r"Cx(&0)"] CAUCHY_HAS_PATH_INTEGRAL_HIGHER_DERIVATIVE_CIRCLEPATH) THEN
      REWRITE_TAC [CENTRE_IN_BALL, REAL_EXP_POS_LT, COMPLEX_SUB_RZERO] THEN
      ANTS_TAC THENL
       [SUBGOAL_THEN
         (← q r"cball(Cx(&0),exp(--(&2 * pi * y / h))) SUBSET
        ball(Cx(&0),exp(--(&2 * pi * b / h)))")
        ASSUME_TAC THENL
         [REWRITE_TAC [SUBSET_BALLS, DIST_REFL, REAL_ADD_LID, REAL_EXP_MONO_LT,
                       REAL_LT_NEG2] THEN
          DISJ1_TAC THEN
          ASM_SIMP_TAC [REAL_LT_LMUL_EQ, REAL_LT_DIV2_EQ, PI_POS,
                        REAL_OF_NUM_LT, ARITH],
          ALL_TAC] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
          ASM_MESON_TAC [HOLOMORPHIC_ON_SUBSET],
          ASM_MESON_TAC [HOLOMORPHIC_ON_SUBSET, BALL_SUBSET_CBALL,
                         SUBSET_TRANS]],
        ALL_TAC] THEN
      REWRITE_TAC [HAS_PATH_INTEGRAL, VECTOR_DERIVATIVE_CIRCLEPATH, CIRCLEPATH,
                   VECTOR_DERIVATIVE_LINEPATH_AT, COMPLEX_ADD_LID] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"Cx h / (Cx(&2) * Cx pi * ii)") o
        MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
       [ALL_TAC, MP_TAC CX_2PII_NZ THEN CONV_TAC COMPLEX_FIELD] THEN
      REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real^1") THEN
      SUBGOAL_THEN
       (← q r"linepath(ii * Cx y,ii * Cx y + Cx h) x = ii * Cx y + Cx(drop x) * Cx h")
      SUBST1_TAC THENL
       [REWRITE_TAC [linepath, COMPLEX_CMUL, CX_SUB] THEN CONV_TAC COMPLEX_RING,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"nome h (ii * Cx y + Cx(drop x) * Cx h) =
      Cx(exp(--(&2 * pi * y / h))) * cexp(Cx(&2) * Cx pi * ii * Cx(drop x))")
      ASSUME_TAC THENL
       [REWRITE_TAC [nome, CX_EXP, ← GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
        REWRITE_TAC [CX_NEG, CX_MUL, CX_DIV] THEN
        UNDISCH_TAC (← q r"&0 < h") THEN
        DISCH_THEN (MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
        REWRITE_TAC [← GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"(f:complex->complex)(ii * Cx y + Cx(drop x) * Cx h) =
      g(nome h (ii * Cx y + Cx(drop x) * Cx h))")
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC [IM_ADD, IM_MUL_II, RE_CX, ← GSYM CX_MUL, IM_CX,
                         REAL_ADD_RID],
        ALL_TAC] THEN
      ASM_REWRITE_TAC [] THEN
      ABBREV_TAC
       (← q r"q = Cx(exp(--(&2 * pi * y / h))) *
          cexp(Cx(&2) * Cx pi * ii * Cx(drop x))") THEN
      SUBGOAL_THEN (← q r"~(q = Cx(&0))") ASSUME_TAC THENL
       [EXPAND_TAC "q" THEN
        REWRITE_TAC [COMPLEX_ENTIRE, CX_INJ, REAL_EXP_NZ, CEXP_NZ],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"~(q pow n = Cx(&0))") MP_TAC THENL
       [ASM_REWRITE_TAC [COMPLEX_POW_EQ_0], ALL_TAC] THEN
      POP_ASSUM MP_TAC THEN MP_TAC CX_2PII_NZ THEN
      REWRITE_TAC [COMPLEX_POW_ADD, COMPLEX_POW_1] THEN
      CONV_TAC COMPLEX_FIELD))
    prove
     r"!h f a b w n.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < Im w
        ==> ((\z. f z / nome h z pow n) has_path_integral Cx h * a n)
            (linepath(w,w + Cx h))"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"h:real", ← q r"\z. (f:complex->complex)(z + Cx(Re w))",
        ← q r"\n. (a:num->complex) n * nome h (Cx(Re w)) pow n",
        ← q r"b:real", ← q r"Im w", ← q r"n:num"] lemma) THEN
      ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
       [MATCH_MP_TAC QSERIES_TRANSLATION THEN ASM_REWRITE_TAC [], ALL_TAC] THEN
      REWRITE_TAC [HAS_PATH_INTEGRAL_LINEPATH] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"inv(nome h (Cx(Re w)) pow n)") o
        MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
      SUBGOAL_THEN (← q r"~(nome h (Cx(Re w)) pow n = Cx(&0))") ASSUME_TAC THENL
       [REWRITE_TAC [COMPLEX_POW_EQ_0, NOME_NZ], ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
       [ALL_TAC, POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD] THEN
      REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"x:real^1") THEN
      SUBGOAL_THEN
       (← q r"linepath(w,w + Cx h) x =
    linepath(ii * Cx(Im w),ii * Cx(Im w) + Cx h) x + Cx(Re w)")
      SUBST1_TAC THENL
       [REWRITE_TAC [linepath, COMPLEX_CMUL, CX_SUB] THEN
        MP_TAC (← SPEC (← q r"w:complex") COMPLEX_EXPAND) THEN CONV_TAC COMPLEX_RING,
        ALL_TAC] THEN
      REWRITE_TAC [NOME_ADD, COMPLEX_POW_MUL] THEN
      SUBGOAL_THEN
       (← q r"~(nome h (linepath(ii * Cx(Im w),ii * Cx(Im w) + Cx h) x) pow n =
      Cx(&0))")
      MP_TAC THENL [REWRITE_TAC [COMPLEX_POW_EQ_0, NOME_NZ], ALL_TAC] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC COMPLEX_FIELD)))

  -- @@RETURN BEGIN
  pure { QSERIES_NOME_POW, QSERIES_CONST, QCOEFFICIENT_NOME_POW, QCOEFFICIENT_CONST,
         QCOEFFICIENT_CMUL, QCOEFFICIENT_NEG, QCOEFFICIENT_ADD, QCOEFFICIENT_SUB,
         QSERIES_ABSCONV, QSERIES_MUL, QCOEFFICIENT_MUL, QCOEFFICIENT_NOME_POW_MUL,
         QSERIES_TRANSLATION, QCOEFFICIENT_TRANSLATION, HOLOMORPHIC_PERIODIC_QSERIES_POLE,
         QSERIES_COEFFICIENT_BOUND, QCOEFFICIENT_BOUND, QSERIES_COEFFICIENT_PATH_INTEGRAL }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Limits at +i oo composed with functions; the cotangent at +i oo; affine   -/
/- substitutions; division by a power of the nome; powers without constant   -/
/- term; the tail bound; integer q-series: constants, sums, differences and  -/
/- integer multiples (periodic_holomorphic.ml 1358-1781).                    -/
/- ------------------------------------------------------------------------- -/

structure PHD where
  -- @@FIELDS
  LIM_AT_IM_POSINFINITY_COMPOSE : thm
  LIM_AT_IM_POSINFINITY_SEQUENTIALLY : thm
  LIM_CCOT_AT_IM_POSINFINITY : thm
  LIM_CCOT_IM_POS_SEQUENTIALLY : thm
  LIM_CCOT_IM_NEG_SEQUENTIALLY : thm
  EVENTUALLY_AT_IM_POSINFINITY_AFFINE : thm
  LIM_AT_IM_POSINFINITY_AFFINE : thm
  QSERIES_DIV_NOME_POW : thm
  HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED : thm
  QSERIES_POW_LOW : thm
  QCOEFFICIENT_POW_LOW : thm
  QSERIES_TAIL_BOUND : thm
  INTEGER_QSERIES_CONST : thm
  INTEGER_QSERIES_ADD : thm
  INTEGER_QSERIES_SUB : thm
  INTEGER_QSERIES_CMUL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPHD [HolBase] (D : PeriodicHolomorphicDeps) (BPHA : PHA) (BPHB : PHB) (BPHC : PHC) :
    ExceptT String IO PHD := do
  -- @@SCOPE BEGIN
  let { EVENTUALLY_AT_IM_POSINFINITY, LIM_AT_IM_POSINFINITY, LIM_NOME_AT_IM_POSINFINITY,
        nome, NOME_NZ, NORM_NOME, NORM_NOME_LE, .. } := BPHA
  let { HOLOMORPHIC_PERIODIC_LIM_NULL, HOLOMORPHIC_PERIODIC_QCOEFFICIENT,
        QCOEFFICIENT_UNIQUE, QSERIES_IMP_BOUNDED, .. } := BPHB
  let { QSERIES_ABSCONV, QSERIES_CONST, QSERIES_MUL, .. } := BPHC
  let { LIM_IMP_EVENTUALLY_BOUNDED, SERIES_ADD, .. } := D.qtopology
  let { INTEGER_ADD, INTEGER_MUL, INTEGER_SUB, .. } := D.qfloor
  let { SUMS_OFFSET, SUMS_REINDEX, .. } := D.ky.qtopology
  let { REAL_SERIES_LMUL, REAL_SUMMABLE, REAL_SUMMABLE_FROM_ELSEWHERE, REAL_SUMS,
        REAL_SUMS_INFSUM, .. } := D.ky.mt.rzc
  let { CEXP_N, CEXP_NEG, CEXP_NZ, .. } := D.ky.mt.ra.tsa
  let { ccos, CCOS_NEG, csin, CSIN_NEG, REAL_EXP_POS_LT, .. } := D.ky.mt.ra.tsb
  let { PI_NZ, PI_POS, .. } := D.ky.mt.ra.tse
  let { SERIES_BOUND, .. } := D.ky.mt.ra.qtopology
  let { LIM_COMPLEX_DIV, LIM_COMPLEX_LMUL, .. } := D.ky.mt.ra.ts.knb
  let { SERIES_COMPLEX_DIV, SERIES_COMPLEX_LMUL, .. } := D.ky.mt.ra.ts.knc
  let { IN_FROM, .. } := D.ky.mt.ra.ts.qmisc
  let { complex_div, complex_pow, .. } := D.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_ADD_RDISTRIB, COMPLEX_MUL_ASSOC, COMPLEX_MUL_LNEG, COMPLEX_MUL_LZERO,
        COMPLEX_MUL_RID, COMPLEX_MUL_RNEG, COMPLEX_MUL_RZERO, COMPLEX_NEG_NEG,
        COMPLEX_SUB_RDISTRIB, COMPLEX_SUB_REFL, .. } := D.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_POW_1, COMPLEX_POW_ADD, COMPLEX_POW_EQ_0, COMPLEX_POW_II_2, COMPLEX_VEC_0,
        CX_ADD, CX_INJ, CX_MUL, CX_SUB, IM_ADD, IM_DIV_CX, IM_MUL_CX, IM_MUL_II, IM_NEG,
        IM_SUB, RE_CX, .. } := D.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, COMPLEX_INV_0, .. } := D.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_INV_NEG, COMPLEX_NORM_MUL, COMPLEX_NORM_POW, .. } := D.ky.mt.ra.ts.cn.cxf
  let { SERIES_SUB, .. } := D.ky.mt.ra.ts.cn.qtopology
  let { VSUM_SING_NUMSEG, .. } := D.ky.mt.ra.ts.cn.qvectors
  let { REAL_NEG_GT0, .. } := D.ky.mt.ra.ts.cn.ms.qsession
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC,
        NUM_REDUCE_CONV, REAL_ARITH, REAL_FIELD, VECTOR_ARITH,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx
  let { LE_0, LT, .. } := D.ky.mt.ra.ts.cn.cx.cpx
  let { INTEGER_CLOSED, .. } := D.ky.mt.ra.ts.cn.ms.ig.qfloor
  let { LIM_NEG, .. } := D.ky.mt.ra.ts.cn.ms.ig.qtopology
  let { EQ_IMP, EQ_TRANS, ETA_AX, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FORALL_UNWIND_THM2, FUN_EQ_THM, IMP_CONJ, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_NUMSEG, LE_1, MONO_EXISTS, MONO_FORALL, REAL_ARCH_SIMPLE,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_RDIV_EQ, REAL_LE_TRANS,
        REAL_LT_IMP_NZ, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_OF_NUM_LE, REAL_POW_LE2, RIGHT_IMP_FORALL_THM,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_DEF, real_pow, SWAP_FORALL_THM, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core6
  let { NORM_POS_LE, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec3
  let { VSUM_DELTA, VSUM_EQ, VSUM_EQ_0, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { EVENTUALLY_MONO, EVENTUALLY_SEQUENTIALLY, .. } := D.ky.mt.ra.ts.cn.cx.cvx.met
  let { LIM_ADD, LIM_CONST, LIM_SUB, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top4
  let { tendsto, .. } := D.ky.mt.ra.ts.cn.ms.ig.dv.dg.qtopology2
  -- @@SCOPE END

  -- Limits at +i oo composed with a function whose imaginary part tends to
  -- infinity along a net, in particular with the sequence of the multiples of
  -- a point of the upper half-plane.

  let LIM_AT_IM_POSINFINITY_COMPOSE ← prove
   r"!net:(A)net f:complex->real^N g l.
        (f --> l) at_im_posinfinity /\
        (!b. eventually (\x. b <= Im(g x)) net)
        ==> ((\x. f(g x)) --> l) net"
   (← do pure (
    REPEAT GEN_TAC THEN REWRITE_TAC [LIM_AT_IM_POSINFINITY] THEN
    REWRITE_TAC [tendsto] THEN
    DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"e:real") THEN
    ASM_CASES_TAC (← q r"&0 < e") THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"b:real")) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] EVENTUALLY_MONO) THEN
    ASM_SIMP_TAC []))

  let LIM_AT_IM_POSINFINITY_SEQUENTIALLY ← prove
   r"!f:complex->real^N l u.
        (f --> l) at_im_posinfinity /\ &0 < Im u
        ==> ((\n. f(Cx(&n) * u)) --> l) sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"sequentially", ← q r"f:complex->real^N", ← q r"\n. Cx(&n) * u",
                      ← q r"l:real^N"] LIM_AT_IM_POSINFINITY_COMPOSE) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC (← q r"b:real") THEN REWRITE_TAC [EVENTUALLY_SEQUENTIALLY, IM_MUL_CX] THEN
    MP_TAC (← SPEC (← q r"b / Im u") REAL_ARCH_SIMPLE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    ASM_SIMP_TAC [← GSYM REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS (← q r"&N:real") THEN
    ASM_REWRITE_TAC [REAL_OF_NUM_LE]))

  -- The cotangent ccos z / csin z tends to -i as Im z tends to +oo, since it
  -- is i (q + 1) / (q - 1) with q = cexp(2 i z) = nome pi z. Hence cot(n u)
  -- tends to -i for Im u > 0 and to i for Im u < 0.

  let LIM_CCOT_AT_IM_POSINFINITY ← prove
   r"((\z. ccos z / csin z) --> --ii) at_im_posinfinity"
   (← do pure (
    SUBGOAL_THEN
     (← q r"(\z. ccos z / csin z) =
    (\z. ii * (nome pi z + Cx(&1)) / (nome pi z - Cx(&1)))")
    SUBST1_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"z:complex") THEN
      SUBGOAL_THEN (← q r"nome pi z = cexp(ii * z) pow 2") SUBST1_TAC THENL
       [REWRITE_TAC [nome, ← GSYM CEXP_N] THEN AP_TERM_TAC THEN
        MP_TAC PI_NZ THEN REWRITE_TAC [← GSYM CX_INJ] THEN
        CONV_TAC COMPLEX_FIELD,
        ALL_TAC] THEN
      REWRITE_TAC [ccos, csin, COMPLEX_MUL_LNEG, CEXP_NEG] THEN
      MP_TAC (← SPEC (← q r"ii * z") CEXP_NZ) THEN
      SPEC_TAC (← q r"cexp(ii * z)", ← q r"e:complex") THEN GEN_TAC THEN DISCH_TAC THEN
      ASM_CASES_TAC (← q r"e pow 2 = Cx(&1)") THENL
       [SUBGOAL_THEN (← q r"e - inv e = Cx(&0)") SUBST1_TAC THENL
         [REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC COMPLEX_FIELD,
          ASM_REWRITE_TAC [COMPLEX_SUB_REFL, complex_div, COMPLEX_INV_0,
                           COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO]],
        MP_TAC COMPLEX_POW_II_2 THEN REPEAT (POP_ASSUM MP_TAC) THEN
        CONV_TAC COMPLEX_FIELD],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"--ii = ii * (Cx(&0) + Cx(&1)) / (Cx(&0) - Cx(&1))")
    SUBST1_TAC THENL [CONV_TAC COMPLEX_FIELD, ALL_TAC] THEN
    MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_COMPLEX_DIV THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LIM_ADD THEN REWRITE_TAC [LIM_CONST, ETA_AX] THEN
      MATCH_MP_TAC LIM_NOME_AT_IM_POSINFINITY THEN REWRITE_TAC [PI_POS],
      MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC [LIM_CONST, ETA_AX] THEN
      MATCH_MP_TAC LIM_NOME_AT_IM_POSINFINITY THEN REWRITE_TAC [PI_POS],
      CONV_TAC COMPLEX_RING]))

  let LIM_CCOT_IM_POS_SEQUENTIALLY ← prove
   r"!u. &0 < Im u
       ==> ((\n. ccos(Cx(&n) * u) / csin(Cx(&n) * u)) --> --ii)
           sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\z. ccos z / csin z", ← q r"--ii", ← q r"u:complex"]
      LIM_AT_IM_POSINFINITY_SEQUENTIALLY) THEN
    ASM_REWRITE_TAC [LIM_CCOT_AT_IM_POSINFINITY]))

  let LIM_CCOT_IM_NEG_SEQUENTIALLY ← prove
   r"!u. Im u < &0
       ==> ((\n. ccos(Cx(&n) * u) / csin(Cx(&n) * u)) --> ii)
           sequentially"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"--u:complex") LIM_CCOT_IM_POS_SEQUENTIALLY) THEN
    ASM_REWRITE_TAC [IM_NEG, REAL_NEG_GT0] THEN
    DISCH_THEN (MP_TAC o MATCH_MP LIM_NEG) THEN
    REWRITE_TAC [COMPLEX_MUL_RNEG, CCOS_NEG, CSIN_NEG, complex_div,
                 COMPLEX_INV_NEG, COMPLEX_NEG_NEG]))

  -- Limits at +i oo are unchanged by a substitution z |-> a z + b with a > 0,
  -- and finite sums of functions that are eventually bounded along a net are
  -- eventually bounded.

  let EVENTUALLY_AT_IM_POSINFINITY_AFFINE ← prove
   r"!p a b. &0 < a
           ==> (eventually (\z. p(Cx a * z + b)) at_im_posinfinity <=>
                eventually p at_im_posinfinity)"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [EVENTUALLY_AT_IM_POSINFINITY] THEN
    EQ_TAC THEN DISCH_THEN (X_CHOOSE_TAC (← q r"c:real")) THENL
     [EXISTS_TAC (← q r"a * c + Im b") THEN X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"(w - b) / Cx a")) THEN
      REWRITE_TAC [IM_DIV_CX, IM_SUB] THEN ASM_SIMP_TAC [REAL_LE_RDIV_EQ] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      SUBGOAL_THEN (← q r"~(Cx a = Cx(&0))") MP_TAC THENL
       [ASM_SIMP_TAC [CX_INJ, REAL_LT_IMP_NZ], CONV_TAC COMPLEX_FIELD],
      EXISTS_TAC (← q r"(c - Im b) / a") THEN X_GEN_TAC (← q r"z:complex") THEN
      ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC [IM_ADD, IM_MUL_CX] THEN ASM_REAL_ARITH_TAC]))

  let LIM_AT_IM_POSINFINITY_AFFINE ← prove
   r"!(f:complex->real^N) l a b.
        &0 < a
        ==> (((\z. f(Cx a * z + b)) --> l) at_im_posinfinity <=>
             (f --> l) at_im_posinfinity)"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [tendsto] THEN
    EQ_TAC THEN DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    MP_TAC (← ISPECL
     [← q r"\w. dist((f:complex->real^N) w,l) < e", ← q r"a:real", ← q r"b:complex"]
     EVENTUALLY_AT_IM_POSINFINITY_AFFINE) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th])))

  -- Division by a power of the nome: a q-series whose coefficients of index
  -- less than m vanish can be divided by q^m, and a periodic holomorphic
  -- function that tends to 0 at +i oo is still bounded there after division
  -- by q.

  let QSERIES_DIV_NOME_POW ← prove
   r"!h f a b m.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (!n. n < m ==> a n = Cx(&0))
        ==> !z. b < Im z
                ==> ((\n. a(n + m) * nome h z pow n) sums
                     f z / nome h z pow m) (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"((\n. a n * nome h z pow n) sums (f:complex->complex) z) (from m)")
    MP_TAC THENL
     [ASM_CASES_TAC (← q r"m = 0") THENL [ASM_SIMP_TAC [], ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"\n. (a:num->complex) n * nome h z pow n",
        ← q r"(f:complex->complex) z", ← q r"0", ← q r"m:num"] SUMS_OFFSET) THEN
      ASM_SIMP_TAC [LE_0, LE_1] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [← VECTOR_ARITH (← q r"x - y:complex = x <=> y = vec 0")] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC [IN_NUMSEG] THEN
      X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"(a:num->complex) n = Cx(&0)") SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC,
        REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_VEC_0]],
      ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
     [← ARITH_RULE (← q r"m = 0 + m")] THEN
    REWRITE_TAC [← GSYM SUMS_REINDEX] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"nome h z pow m") o
      MATCH_MP SERIES_COMPLEX_DIV) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
    REWRITE_TAC [COMPLEX_POW_ADD] THEN
    SUBGOAL_THEN (← q r"~(nome h z pow m = Cx(&0))") MP_TAC THENL
     [REWRITE_TAC [COMPLEX_POW_EQ_0, NOME_NZ], CONV_TAC COMPLEX_FIELD]))

  let HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED ← prove
   r"!h f b. &0 < h /\ f holomorphic_on {z | b < Im z} /\
           (!z. b < Im z ==> f(z + Cx h) = f z) /\
           (f --> Cx(&0)) at_im_posinfinity
           ==> ?B. eventually (\z. norm(f z / nome h z) <= B)
                              at_im_posinfinity"
   (← do pure (
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"?B. eventually (\z. norm((f:complex->complex) z) <= B) at_im_posinfinity")
    ASSUME_TAC THENL
     [MATCH_MP_TAC LIM_IMP_EVENTUALLY_BOUNDED THEN ASM_MESON_TAC [],
      ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"b:real"]
      HOLOMORPHIC_PERIODIC_QCOEFFICIENT) THEN
    ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"b:real"]
      HOLOMORPHIC_PERIODIC_LIM_NULL) THEN
    ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"f:complex->complex", ← q r"qcoefficient h (f:complex->complex)",
      ← q r"b:real", ← q r"1"] QSERIES_DIV_NOME_POW) THEN
    ASM_REWRITE_TAC [← ARITH_RULE (← q r"n < 1 <=> n = 0"), FORALL_UNWIND_THM2,
                     COMPLEX_POW_1] THEN
    DISCH_TAC THEN MATCH_MP_TAC QSERIES_IMP_BOUNDED THEN
    MAP_EVERY EXISTS_TAC
     [← q r"h:real", ← q r"\n. qcoefficient h (f:complex->complex) (n + 1)", ← q r"b:real"] THEN
    ASM_REWRITE_TAC []))

  -- Powers of a q-series without constant term: the expansion of f^m starts
  -- with a(1)^m q^m.

  let QSERIES_POW_LOW ← prove
   r"!h f a b m.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        a 0 = Cx(&0)
        ==> ?c. (!z. b < Im z
                     ==> ((\n. c n * nome h z pow n) sums f z pow m)
                         (from 0)) /\
                (!n. n < m ==> c n = Cx(&0)) /\
                c m = a 1 pow m"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC (← q r"m:num", ← q r"m:num") THEN
    INDUCT_TAC THENL
     [EXISTS_TAC (← q r"\n. if n = 0 then Cx(&1) else Cx(&0)") THEN
      REWRITE_TAC [complex_pow, QSERIES_CONST, LT],
      ALL_TAC] THEN
    FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"c:num->complex") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"\n. vsum (0..n) (\i. (a:num->complex) i * c(n - i))") THEN
    REWRITE_TAC [complex_pow] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC QSERIES_MUL THEN ASM_REWRITE_TAC [],
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [← GSYM COMPLEX_VEC_0] THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC (← q r"i:num") THEN
      REWRITE_TAC [IN_NUMSEG, COMPLEX_VEC_0] THEN STRIP_TAC THEN
      ASM_CASES_TAC (← q r"i = 0") THEN ASM_REWRITE_TAC [COMPLEX_MUL_LZERO] THEN
      SUBGOAL_THEN (← q r"(c:num->complex)(n - i) = Cx(&0)")
       (fun th => REWRITE_TAC [th, COMPLEX_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC,
      TRANS_TAC EQ_TRANS
       (← q r"vsum (0..SUC m)
           (\i. if i = 1 then (a:num->complex) 1 * c(m:num) else vec 0)") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN
        REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN REWRITE_TAC [] THEN
        COND_CASES_TAC THENL
         [ASM_REWRITE_TAC [← ARITH_RULE (← q r"SUC m - 1 = m")], ALL_TAC] THEN
        ASM_CASES_TAC (← q r"i = 0") THEN
        ASM_REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_VEC_0] THEN
        SUBGOAL_THEN (← q r"(c:num->complex)(SUC m - i) = Cx(&0)")
         (fun th => REWRITE_TAC [th, COMPLEX_MUL_RZERO]) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC,
        REWRITE_TAC [VSUM_DELTA, IN_NUMSEG] THEN
        ASM_REWRITE_TAC [← ARITH_RULE (← q r"0 <= 1 /\ 1 <= SUC m"), complex_pow]]]))

  let QCOEFFICIENT_POW_LOW ← prove
   r"!h f a b m.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        a 0 = Cx(&0)
        ==> (!n. n < m ==> qcoefficient h (\z. f z pow m) n = Cx(&0)) /\
            qcoefficient h (\z. f z pow m) m = a 1 pow m"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM (X_CHOOSE_THEN (← q r"c:num->complex") STRIP_ASSUME_TAC o
      SPEC (← q r"m:num") o MATCH_MP (← ONCE_REWRITE_RULE [SWAP_FORALL_THM]
       (← REWRITE_RULE [RIGHT_IMP_FORALL_THM] (← GEN_ALL (← SPEC_ALL QSERIES_POW_LOW)))))
    THEN
    SUBGOAL_THEN (← q r"qcoefficient h (\z. (f:complex->complex) z pow m) = c")
     (fun th => ASM_REWRITE_TAC [th]) THEN
    MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC (← q r"b:real") THEN
    ASM_REWRITE_TAC []))

  -- A function with a q-series differs from its constant term by O(|q|),
  -- uniformly on each closed half-plane inside the domain of the expansion.

  let QSERIES_TAIL_BOUND ← prove
   r"!h f a b y.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        b < y
        ==> ?C. !z. y <= Im z ==> norm(f z - a 0) <= C * norm(nome h z)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    ABBREV_TAC (← q r"q0 = nome h (ii * Cx y)") THEN
    SUBGOAL_THEN (← q r"norm(q0:complex) = exp(--(&2 * pi * y / h))") ASSUME_TAC THENL
     [EXPAND_TAC "q0" THEN REWRITE_TAC [NORM_NOME, IM_MUL_II, RE_CX],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"&0 < norm(q0:complex)") ASSUME_TAC THENL
     [ASM_REWRITE_TAC [REAL_EXP_POS_LT], ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"real_summable (from 1) (\n. norm((a:num->complex) n * q0 pow n))")
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_SUMMABLE_FROM_ELSEWHERE THEN EXISTS_TAC (← q r"0") THEN
      REWRITE_TAC [REAL_SUMMABLE, o_DEF] THEN EXPAND_TAC "q0" THEN
      MATCH_MP_TAC QSERIES_ABSCONV THEN
      MAP_EVERY EXISTS_TAC [← q r"f:complex->complex", ← q r"b:real"] THEN
      ASM_REWRITE_TAC [IM_MUL_II, RE_CX],
      ALL_TAC] THEN
    EXISTS_TAC
     (← q r"real_infsum (from 1) (\n. norm((a:num->complex) n * q0 pow n)) /
    norm(q0:complex)") THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    MATCH_MP_TAC SERIES_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [← q r"\n. (a:num->complex) n * nome h z pow n",
      ← q r"\n. norm(nome h z) / norm(q0:complex) *
         norm((a:num->complex) n * q0 pow n)",
      ← q r"from 1"] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC (← ISPECL [← q r"\n. (a:num->complex) n * nome h z pow n",
                        ← q r"(f:complex->complex) z", ← q r"0", ← q r"1"] SUMS_OFFSET) THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC [VSUM_SING_NUMSEG, complex_pow, COMPLEX_MUL_RID] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC,
      REWRITE_TAC [← GSYM REAL_SUMS] THEN
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV)
       [← REAL_ARITH (← q r"s / q0 * q:real = q / q0 * s")] THEN
      MATCH_MP_TAC REAL_SERIES_LMUL THEN ASM_REWRITE_TAC [REAL_SUMS_INFSUM],
      X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_FROM] THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"norm(nome h z) <= norm(q0:complex)") ASSUME_TAC THENL
       [ASM_SIMP_TAC [NORM_NOME_LE], ALL_TAC] THEN
      SUBGOAL_THEN (← q r"?m. n = SUC m") (CHOOSE_THEN SUBST1_TAC) THENL
       [EXISTS_TAC (← q r"n - 1") THEN ASM_ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_POW, real_pow] THEN
      SUBGOAL_THEN
       (← q r"norm(nome h z) / norm(q0:complex) *
      norm((a:num->complex)(SUC m)) * norm q0 * norm q0 pow m =
      (norm(a(SUC m)) * norm(nome h z)) * norm q0 pow m")
      SUBST1_TAC THENL
       [UNDISCH_TAC (← q r"&0 < norm(q0:complex)") THEN CONV_TAC REAL_FIELD,
        ALL_TAC] THEN
      REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC [REAL_LE_MUL, NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC [NORM_POS_LE]]))

  -- Functions that are sums of q-series with integer coefficients on a
  -- half-plane b < Im z: there is a sequence a of integers such that f(z) is
  -- the sum of the a(n) q^n, q = nome h z, for all z with b < Im z. Integer
  -- constants, sums, differences, integer multiples, products and powers of
  -- such functions are of the same kind (in this form the lemmas can be
  -- chained by MATCH_MP_TAC). The last two lemmas relate this to
  -- qcoefficient: the q-coefficients of such a function are integers (for
  -- h > 0), and a function that is the sum of its q-series on the half-plane,
  -- with integers as q-coefficients, is of this kind. Finally, a finite sum
  -- of complex numbers Cx x with integers x is again of this form.

  let INTEGER_QSERIES_CONST ← prove
   r"!h b c. integer c
           ==> ?a. (!n. integer(a n)) /\
                   !z. b < Im z
                       ==> ((\n. Cx(a n) * nome h z pow n) sums Cx c)
                           (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"\n. if n = 0 then c else &0") THEN
    CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC [] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC [INTEGER_CLOSED],
      REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"h:real", ← q r"Cx c", ← q r"z:complex"] QSERIES_CONST) THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC []]))

  let INTEGER_QSERIES_ADD ← prove
   r"!h f g b.
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z + g z)
                        (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (← q r"a:num->real") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (← q r"a':num->real") STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC (← q r"\n. (a:num->real) n + a' n") THEN
    ASM_SIMP_TAC [INTEGER_ADD, CX_ADD, COMPLEX_ADD_RDISTRIB] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_ADD THEN ASM_SIMP_TAC []))

  let INTEGER_QSERIES_SUB ← prove
   r"!h f g b.
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z - g z)
                        (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (← q r"a:num->real") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (← q r"a':num->real") STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC (← q r"\n. (a:num->real) n - a' n") THEN
    ASM_SIMP_TAC [INTEGER_SUB, CX_SUB, COMPLEX_SUB_RDISTRIB] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_SUB THEN ASM_SIMP_TAC []))

  let INTEGER_QSERIES_CMUL ← prove
   r"!h f b c.
        integer c /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums Cx c * f z)
                        (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (← q r"a:num->real") STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC (← q r"\n. c * (a:num->real) n") THEN
    ASM_SIMP_TAC [INTEGER_MUL, CX_MUL, ← GSYM COMPLEX_MUL_ASSOC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_COMPLEX_LMUL THEN
    ASM_SIMP_TAC []))

  -- @@RETURN BEGIN
  pure { LIM_AT_IM_POSINFINITY_COMPOSE, LIM_AT_IM_POSINFINITY_SEQUENTIALLY,
         LIM_CCOT_AT_IM_POSINFINITY, LIM_CCOT_IM_POS_SEQUENTIALLY,
         LIM_CCOT_IM_NEG_SEQUENTIALLY, EVENTUALLY_AT_IM_POSINFINITY_AFFINE,
         LIM_AT_IM_POSINFINITY_AFFINE, QSERIES_DIV_NOME_POW,
         HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED, QSERIES_POW_LOW, QCOEFFICIENT_POW_LOW,
         QSERIES_TAIL_BOUND, INTEGER_QSERIES_CONST, INTEGER_QSERIES_ADD,
         INTEGER_QSERIES_SUB, INTEGER_QSERIES_CMUL }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Integer q-series: products, powers, the q-coefficients; termwise          -/
/- differentiation of a series in the nome; the derivative of a bounded      -/
/- function tends to 0 at +i oo (periodic_holomorphic.ml 1782-2057).         -/
/- ------------------------------------------------------------------------- -/

structure PHE where
  -- @@FIELDS
  INTEGER_QSERIES_MUL : thm
  INTEGER_QSERIES_POW : thm
  INTEGER_QSERIES_IMP_QCOEFFICIENT : thm
  INTEGER_QCOEFFICIENT_IMP_QSERIES : thm
  QSERIES_COMPLEX_DERIVATIVE : thm
  HAS_COMPLEX_DERIVATIVE_QSERIES : thm
  QCOEFFICIENT_COMPLEX_DERIVATIVE : thm
  LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPHE [HolBase] (D : PeriodicHolomorphicDeps) (BPHA : PHA) (BPHB : PHB) (BPHC : PHC) (BPHD : PHD) :
    ExceptT String IO PHE := do
  -- @@SCOPE BEGIN
  let { EVENTUALLY_AT_IM_POSINFINITY, HAS_COMPLEX_DERIVATIVE_NOME, LIM_AT_IM_POSINFINITY,
        NOME_II_CX, NORM_NOME_LT, .. } := BPHA
  let { QCOEFFICIENT_UNIQUE, QSERIES_IMP_HOLOMORPHIC, .. } := BPHB
  let { QSERIES_MUL, .. } := BPHC
  let { INTEGER_QSERIES_CONST, .. } := BPHD
  let { POWER_SERIES_AND_DERIVATIVE_0, .. } := D.kyaq
  let { CAUCHY_HIGHER_COMPLEX_DERIVATIVE_BOUND, .. } := D.kybb
  let { INTEGER_MUL, .. } := D.qfloor
  let { PI_NZ, .. } := D.ky.mt.ra.tse
  let { COMPLEX_IN_BALL_0, OPEN_HALFSPACE_IM_GT, .. } := D.ky.mt.ra.ts.kna
  let { SERIES_COMPLEX_LMUL, .. } := D.ky.mt.ra.ts.knc
  let { COMPLEX_DIFF_CHAIN_AT, HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN,
        HIGHER_COMPLEX_DERIVATIVE_1, HOLOMORPHIC_ON_IMP_CONTINUOUS_ON,
        HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT, HOLOMORPHIC_ON_SUBSET,
        .. } := D.ky.mt.ra.ts.kne
  let { HAS_COMPLEX_DERIVATIVE_DERIVATIVE, HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE,
        .. } := D.ky.mt.ra.ts.knh
  let { complex_div, complex_pow, .. } := D.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO, COMPLEX_SUB_RZERO,
        .. } := D.ky.mt.ra.ts.cn.cxb
  let { CX_INJ, CX_MUL, II_NZ, IM_MUL_II, IM_SUB, RE_CX, .. } := D.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_NORM_GE_RE_IM, .. } := D.ky.mt.ra.ts.cn.cxg
  let { VSUM_CX, .. } := D.ky.mt.ra.ts.cn.cxi
  let { INFSUM_UNIQUE, summable, .. } := D.ky.mt.ra.ts.cn.qtopology
  let { SUC_SUB1, .. } := D.ky.mt.ra.ts.cn.ms.qsession
  let { SERIES_UNIQUE, SUMS_EQ, .. } := D.ky.mt.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, NUM_REDUCE_CONV,
        REAL_ARITH, REAL_FIELD, .. } := D.ky.mt.ra.ts.cn.cx.cvx
  let { INTEGER_SUM, REAL_POW_1, .. } := D.ky.mt.ra.ts.cn.cx.cpx
  let { INTEGER_CLOSED, .. } := D.ky.mt.ra.ts.cn.ms.ig.qfloor
  let { ARITH, EQ_IMP, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IMP_CONJ, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_LT_DIV, REAL_LT_IMP_NZ, REAL_LT_MUL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_LT, SUBSET, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core5
  let { o_THM, real_gt, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core6
  let { dist, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { BALL_SUBSET_CBALL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top1
  let { IN_CBALL, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top4
  -- @@SCOPE END

  let INTEGER_QSERIES_MUL ← prove
   r"!h f g b.
        &0 < h /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)) /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums g z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z * g z)
                        (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
     (X_CHOOSE_THEN (← q r"a:num->real") STRIP_ASSUME_TAC)
     (X_CHOOSE_THEN (← q r"a':num->real") STRIP_ASSUME_TAC))) THEN
    EXISTS_TAC (← q r"\n. sum(0..n) (\i. (a:num->real) i * a'(n - i))") THEN
    ASM_SIMP_TAC [INTEGER_SUM, INTEGER_MUL] THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"f:complex->complex", ← q r"g:complex->complex",
      ← q r"\n. Cx((a:num->real) n)", ← q r"\n. Cx((a':num->real) n)", ← q r"b:real"]
     QSERIES_MUL) THEN
    ASM_REWRITE_TAC [← GSYM CX_MUL, VSUM_CX]))

  let INTEGER_QSERIES_POW ← prove
   r"!h f b m.
        &0 < h /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z pow m)
                        (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC (← q r"m:num", ← q r"m:num") THEN
    INDUCT_TAC THEN REWRITE_TAC [complex_pow] THENL
     [MATCH_MP_TAC INTEGER_QSERIES_CONST THEN REWRITE_TAC [INTEGER_CLOSED],
      MATCH_MP_TAC INTEGER_QSERIES_MUL THEN ASM_REWRITE_TAC [] THEN
      EXISTS_TAC (← q r"a:num->real") THEN ASM_REWRITE_TAC []]))

  let INTEGER_QSERIES_IMP_QCOEFFICIENT ← prove
   r"!h f b.
        &0 < h /\
        (?a. (!n. integer(a n)) /\
             !z. b < Im z
                 ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0))
        ==> !n. ?x. integer x /\ qcoefficient h f n = Cx x"
   (← do pure (
    REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (← q r"a:num->real") STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN (← q r"qcoefficient h f = \n. Cx((a:num->real) n)") SUBST1_TAC THENL
     [MATCH_MP_TAC QCOEFFICIENT_UNIQUE THEN EXISTS_TAC (← q r"b:real") THEN
      ASM_REWRITE_TAC [],
      X_GEN_TAC (← q r"n:num") THEN EXISTS_TAC (← q r"(a:num->real) n") THEN
      ASM_REWRITE_TAC []]))

  let INTEGER_QCOEFFICIENT_IMP_QSERIES ← prove
   r"!h f b.
        (!z. b < Im z
             ==> ((\n. qcoefficient h f n * nome h z pow n) sums f z)
                 (from 0)) /\
        (!n. ?x. integer x /\ qcoefficient h f n = Cx x)
        ==> ?a. (!n. integer(a n)) /\
                !z. b < Im z
                    ==> ((\n. Cx(a n) * nome h z pow n) sums f z) (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"\n. Re(qcoefficient h f n)") THEN
    SUBGOAL_THEN
     (← q r"!n. integer(Re(qcoefficient h f n)) /\
        Cx(Re(qcoefficient h f n)) = qcoefficient h f n")
     (fun th => ASM_REWRITE_TAC [th]) THEN
    X_GEN_TAC (← q r"n:num") THEN
    FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"x:real") STRIP_ASSUME_TAC o SPEC (← q r"n:num")) THEN
    ASM_REWRITE_TAC [RE_CX]))

  -- Termwise differentiation of a series in the nome: if f(z) is the sum of
  -- the a(n) q^n, q = nome h z, on the half-plane b < Im z, then there the
  -- derivative of f is 2 pi i / h times the sum of the n a(n) q^n. So
  -- f' h / (2 pi i), the derivative q d/dq with respect to the nome, has the
  -- coefficients n a(n). (A series in the nome is a power series composed
  -- with the nome, so this is POWER_SERIES_AND_DERIVATIVE_0 with the chain
  -- rule.)

  let QSERIES_COMPLEX_DERIVATIVE ← (do
    let lemma ← prove
     r"!h f a b z.
          &0 < h /\
          (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
          b < Im z
          ==> ?d. ((\n. (Cx(&n) * a n) * nome h z pow n) sums d) (from 0) /\
                  (f has_complex_derivative Cx(&2) * Cx pi * ii / Cx h * d)
                  (at z)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      ABBREV_TAC (← q r"y = (b + Im z) / &2") THEN
      SUBGOAL_THEN (← q r"b < y /\ y < Im z") STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "y" THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      MP_TAC (← ISPECL [← q r"from 0", ← q r"a:num->complex", ← q r"exp(--(&2 * pi * y / h))"]
        POWER_SERIES_AND_DERIVATIVE_0) THEN
      ANTS_TAC THENL
       [REWRITE_TAC [← GSYM NOME_II_CX, summable] THEN
        EXISTS_TAC (← q r"(f:complex->complex)(ii * Cx y)") THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [IM_MUL_II, RE_CX],
        ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"g:complex->complex")
       (X_CHOOSE_THEN (← q r"g':complex->complex")
         (MP_TAC o GEN (← q r"w:complex") o SPEC (← q r"nome h w")))) THEN
      ASM_SIMP_TAC [NORM_NOME_LT] THEN DISCH_TAC THEN
      EXISTS_TAC (← q r"nome h z * (g':complex->complex)(nome h z)") THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"z:complex")) THEN ASM_REWRITE_TAC [] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"nome h z") o MATCH_MP SERIES_COMPLEX_LMUL o
          CONJUNCT1 o CONJUNCT2) THEN
        MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
        X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
        ASM_CASES_TAC (← q r"n = 0") THEN
        ASM_REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO] THEN
        FIRST_X_ASSUM (SUBST1_TAC o
          MATCH_MP (← ARITH_RULE (← q r"~(n = 0) ==> n = SUC(n - 1)"))) THEN
        REWRITE_TAC [SUC_SUB1, complex_pow] THEN CONV_TAC COMPLEX_RING,
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
        MAP_EVERY EXISTS_TAC
         [← q r"(g:complex->complex) o nome h", ← q r"{w | y < Im w}"] THEN
        REWRITE_TAC [← REWRITE_RULE [real_gt] OPEN_HALFSPACE_IM_GT] THEN
        ASM_REWRITE_TAC [IN_ELIM_THM, o_THM] THEN CONJ_TAC THENL
         [X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN
          MATCH_MP_TAC SERIES_UNIQUE THEN
          MAP_EVERY EXISTS_TAC [← q r"\n. a n * nome h w pow n", ← q r"from 0"] THEN
          ASM_SIMP_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REAL_ARITH_TAC,
          SUBGOAL_THEN
           (← q r"Cx(&2) * Cx pi * ii / Cx h * nome h z * g'(nome h z) =
          g'(nome h z) * (Cx(&2) * Cx pi * ii / Cx h * nome h z)")
          SUBST1_TAC THENL [CONV_TAC COMPLEX_RING, ALL_TAC] THEN
          MATCH_MP_TAC COMPLEX_DIFF_CHAIN_AT THEN
          ASM_SIMP_TAC [HAS_COMPLEX_DERIVATIVE_NOME]]]))
    prove
     r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. (Cx(&n) * a n) * nome h z pow n) sums
                     complex_derivative f z * Cx h / (Cx(&2) * Cx pi * ii))
                    (from 0)"
     (← do pure (
      REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL
       [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real", ← q r"z:complex"]
       lemma) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"d:complex") STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM (SUBST1_TAC o MATCH_MP HAS_COMPLEX_DERIVATIVE_DERIVATIVE) THEN
      SUBGOAL_THEN
       (← q r"(Cx(&2) * Cx pi * ii / Cx h * d) * Cx h / (Cx(&2) * Cx pi * ii) = d")
      SUBST1_TAC THENL
       [MP_TAC (← REWRITE_RULE [← GSYM CX_INJ] PI_NZ) THEN MP_TAC II_NZ THEN
        SUBGOAL_THEN (← q r"~(Cx h = Cx(&0))") MP_TAC THENL
         [ASM_SIMP_TAC [CX_INJ, REAL_LT_IMP_NZ], CONV_TAC COMPLEX_FIELD],
        ASM_REWRITE_TAC []])))

  let HAS_COMPLEX_DERIVATIVE_QSERIES ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> (f has_complex_derivative
                     Cx(&2) * Cx pi * ii / Cx h *
                     infsum (from 0) (\n. (Cx(&n) * a n) * nome h z pow n))
                    (at z)"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"z:complex") o
      MATCH_MP QSERIES_COMPLEX_DERIVATIVE) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (SUBST1_TAC o MATCH_MP INFSUM_UNIQUE) THEN
    SUBGOAL_THEN
     (← q r"Cx(&2) * Cx pi * ii / Cx h *
    complex_derivative f z * Cx h / (Cx(&2) * Cx pi * ii) =
    complex_derivative f z")
    SUBST1_TAC THENL
     [MP_TAC (← REWRITE_RULE [← GSYM CX_INJ] PI_NZ) THEN MP_TAC II_NZ THEN
      SUBGOAL_THEN (← q r"~(Cx h = Cx(&0))") MP_TAC THENL
       [ASM_SIMP_TAC [CX_INJ, REAL_LT_IMP_NZ], CONV_TAC COMPLEX_FIELD],
      REWRITE_TAC [HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC (← q r"{z | b < Im z}") THEN
      ASM_REWRITE_TAC [IN_ELIM_THM] THEN
      REWRITE_TAC [← REWRITE_RULE [real_gt] OPEN_HALFSPACE_IM_GT] THEN
      MATCH_MP_TAC QSERIES_IMP_HOLOMORPHIC THEN
      MAP_EVERY EXISTS_TAC [← q r"h:real", ← q r"a:num->complex"] THEN
      ASM_REWRITE_TAC []]))

  let QCOEFFICIENT_COMPLEX_DERIVATIVE ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (complex_derivative f) n =
                Cx(&2) * Cx pi * ii * Cx(&n) / Cx h * qcoefficient h f n"
   (← do pure (
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP QCOEFFICIENT_UNIQUE) THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"complex_derivative f",
      ← q r"\n. Cx(&2) * Cx pi * ii * Cx(&n) / Cx h * (a:num->complex) n",
      ← q r"b:real"] QCOEFFICIENT_UNIQUE) THEN
    ANTS_TAC THENL [ALL_TAC, SIMP_TAC []] THEN
    ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"z:complex") o
      MATCH_MP QSERIES_COMPLEX_DERIVATIVE) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&2) * Cx pi * ii / Cx h") o
      MATCH_MP SERIES_COMPLEX_LMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN
      REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING,
      MP_TAC (← REWRITE_RULE [← GSYM CX_INJ] PI_NZ) THEN MP_TAC II_NZ THEN
      SUBGOAL_THEN (← q r"~(Cx h = Cx(&0))") MP_TAC THENL
       [ASM_SIMP_TAC [CX_INJ, REAL_LT_IMP_NZ], CONV_TAC COMPLEX_FIELD]]))

  -- The derivative of a function that is holomorphic on a half-plane b < Im z
  -- and bounded at +i oo tends to 0 there, by Cauchy's inequality on discs of
  -- large radius.

  let LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY ← prove
   r"!f b. f holomorphic_on {z | b < Im z} /\
         (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
         ==> (complex_derivative f --> Cx(&0)) at_im_posinfinity"
   (← do pure (
    REPEAT GEN_TAC THEN
    REWRITE_TAC [EVENTUALLY_AT_IM_POSINFINITY, LIM_AT_IM_POSINFINITY] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN (← q r"B:real") (X_CHOOSE_TAC (← q r"c:real")))) THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    ABBREV_TAC (← q r"r = &2 * (abs B + &1) / e") THEN
    SUBGOAL_THEN (← q r"&0 < r /\ (abs B + &1) / r < e") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "r" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC [REAL_OF_NUM_LT, ARITH] THEN
        MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"(abs B + &1) / (&2 * (abs B + &1) / e) = e / &2")
      SUBST1_TAC THENL
       [MATCH_MP_TAC (← REAL_FIELD
         (← q r"&0 < x /\ &0 < e ==> x / (&2 * x / e) = e / &2")) THEN
        ASM_REAL_ARITH_TAC,
        ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    EXISTS_TAC (← q r"max b c + r + &1") THEN X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    REWRITE_TAC [dist, COMPLEX_SUB_RZERO] THEN
    SUBGOAL_THEN (← q r"!w. w IN cball(z,r) ==> b < Im w /\ c <= Im w")
    ASSUME_TAC THENL
     [REWRITE_TAC [IN_CBALL, dist] THEN X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN
      MP_TAC (← SPEC (← q r"z - w:complex") COMPLEX_NORM_GE_RE_IM) THEN
      REWRITE_TAC [IM_SUB] THEN ASM_REAL_ARITH_TAC,
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"f:complex->complex", ← q r"z:complex", ← q r"Cx(&0)", ← q r"r:real",
      ← q r"abs B + &1", ← q r"1"]
     CAUCHY_HIGHER_COMPLEX_DERIVATIVE_BOUND) THEN
    ASM_REWRITE_TAC [HIGHER_COMPLEX_DERIVATIVE_1, ARITH, REAL_POW_1] THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
        EXISTS_TAC (← q r"{z | b < Im z}") THEN ASM_REWRITE_TAC [] THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN
        ASM_MESON_TAC [BALL_SUBSET_CBALL, SUBSET],
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
        EXISTS_TAC (← q r"{z | b < Im z}") THEN ASM_REWRITE_TAC [] THEN
        ASM_SIMP_TAC [SUBSET, IN_ELIM_THM],
        X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN
        REWRITE_TAC [COMPLEX_IN_BALL_0] THEN
        MATCH_MP_TAC (← REAL_ARITH (← q r"x <= B ==> x < abs B + &1")) THEN
        ASM_MESON_TAC [BALL_SUBSET_CBALL, SUBSET]],
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC]))

  -- @@RETURN BEGIN
  pure { INTEGER_QSERIES_MUL, INTEGER_QSERIES_POW, INTEGER_QSERIES_IMP_QCOEFFICIENT,
         INTEGER_QCOEFFICIENT_IMP_QSERIES, QSERIES_COMPLEX_DERIVATIVE,
         HAS_COMPLEX_DERIVATIVE_QSERIES, QCOEFFICIENT_COMPLEX_DERIVATIVE,
         LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Bounded quotients by powers of the nome; NOME_POW_NUM; the expansion of   -/
/- z |-> f(d z); the function z |-> cnj(f(--cnj z)); series on the          -/
/- imaginary axis (periodic_holomorphic.ml 2059-2281).                       -/
/- ------------------------------------------------------------------------- -/

structure PHF where
  -- @@FIELDS
  QSERIES_BOUNDED_DIV_NOME_POW : thm
  NOME_POW_NUM : thm
  QSERIES_DILATION : thm
  QCOEFFICIENT_DILATION : thm
  QSERIES_NUM_DILATION : thm
  QCOEFFICIENT_NUM_DILATION : thm
  EVENTUALLY_BOUNDED_CNJ_AT_IM_POSINFINITY : thm
  LIM_CNJ_AT_IM_POSINFINITY : thm
  QSERIES_CNJ : thm
  QCOEFFICIENT_CNJ : thm
  QSERIES_II_CX_SUMS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupPHF [HolBase] (D : PeriodicHolomorphicDeps) (BPHA : PHA) (BPHB : PHB) (BPHD : PHD) :
    ExceptT String IO PHF := do
  -- @@SCOPE BEGIN
  let { EVENTUALLY_AT_IM_POSINFINITY, LIM_AT_IM_POSINFINITY, LIM_NOME_AT_IM_POSINFINITY,
        nome, NOME_II_CX, NOME_NZ, NOME_POW, TRIVIAL_LIMIT_AT_IM_POSINFINITY, .. } := BPHA
  let { QCOEFFICIENT_UNIQUE, QSERIES_LIMIT, .. } := BPHB
  let { QSERIES_DIV_NOME_POW, .. } := BPHD
  let { SERIES_DILATION, .. } := D.qtopology
  let { LIM_NULL_COMPLEX_LMUL_EVENTUALLY_BOUNDED, .. } := D.qcanal
  let { DIVIDES_DIV_MULT, .. } := D.qsession
  let { SUMS_OFFSET, .. } := D.ky.qtopology
  let { REAL_MAX_LT, .. } := D.ky.qsession
  let { CNJ_CEXP, CX_EXP, REAL_EXP_N, .. } := D.ky.mt.ra.tsb
  let { LIM_NULL_COMPLEX_POW, .. } := D.ky.mt.ra.ts.knb
  let { SUMS_CNJ, .. } := D.ky.mt.ra.ts.knm
  let { LT_NZ, .. } := D.ky.mt.ra.ts.qsession
  let { complex_div, complex_pow, .. } := D.ky.mt.ra.ts.cn.cxa
  let { COMPLEX_MUL_LZERO, COMPLEX_MUL_RID, .. } := D.ky.mt.ra.ts.cn.cxb
  let { COMPLEX_POW_ADD, COMPLEX_POW_EQ_0, COMPLEX_POW_POW, COMPLEX_VEC_0, CX_INJ, CX_NEG,
        CX_POW, IM_MUL_CX, IM_MUL_II, IM_NEG, RE_CX, .. } := D.ky.mt.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.ky.mt.ra.ts.cn.cxd
  let { COMPLEX_FIELD, .. } := D.ky.mt.ra.ts.cn.cxe
  let { COMPLEX_DIV_1, .. } := D.ky.mt.ra.ts.cn.cxf
  let { CNJ_CNJ, CNJ_CX, CNJ_DIV, CNJ_II, CNJ_MUL, CNJ_NEG, CNJ_POW, CNJ_SUB,
        COMPLEX_NORM_CNJ, IM_CNJ, .. } := D.ky.mt.ra.ts.cn.cxg
  let { VSUM_SING_NUMSEG, .. } := D.ky.mt.ra.ts.cn.qvectors
  let { MULT_SYM, .. } := D.ky.mt.ra.ts.cn.ms.qsession
  let { SUMS_EQ, .. } := D.ky.mt.ra.ts.cn.ms.qtopology2
  let { ASM_ARITH_TAC, ASM_MESON_TAC, NUM_REDUCE_CONV, REAL_ARITH_TAC,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, num_WF, .. } := D.ky.mt.ra.ts.cn.cx.cpx
  let { EQ_IMP, ETA_AX, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core1
  let { FUN_EQ_THM, IMP_CONJ, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core2
  let { MONO_EXISTS, MONO_FORALL, MONO_IMP, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_RMUL, REAL_LT_IMP_LE, REAL_LT_LDIV_EQ, REAL_LTE_TRANS,
        .. } := D.ky.mt.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_LID, REAL_MUL_SYM, REAL_NEG_NEG, REAL_OF_NUM_EQ, REAL_OF_NUM_LE,
        REAL_OF_NUM_LT, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core5
  let { real_div, .. } := D.ky.mt.ra.ts.cn.cx.cvx.core6
  let { dist, .. } := D.ky.mt.ra.ts.cn.cx.cvx.vec4
  let { LIM_UNIQUE, .. } := D.ky.mt.ra.ts.cn.cx.cvx.top4
  -- @@SCOPE END

  -- If f is the sum of a q-series and f / q^m is bounded at +i oo, the
  -- coefficients of index less than m vanish (a converse of
  -- QSERIES_DIV_NOME_POW); and the nome of period n to the power n is the
  -- nome of period 1.

  let QSERIES_BOUNDED_DIV_NOME_POW ← prove
   r"!h f a b m.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0)) /\
        (?B. eventually (\z. norm(f z / nome h z pow m) <= B)
                        at_im_posinfinity)
        ==> !n. n < m ==> a n = Cx(&0)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q r"n:num") THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"!i. i < n ==> (a:num->complex) i = Cx(&0)") ASSUME_TAC THENL
     [X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"i:num")) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC,
      ALL_TAC] THEN
    MATCH_MP_TAC (← ISPEC (← q r"at_im_posinfinity") LIM_UNIQUE) THEN
    EXISTS_TAC (← q r"\z. (f:complex->complex) z / nome h z pow n") THEN
    REWRITE_TAC [TRIVIAL_LIMIT_AT_IM_POSINFINITY] THEN CONJ_TAC THENL
     [MP_TAC (← ISPECL
       [← q r"h:real", ← q r"\z. (f:complex->complex) z / nome h z pow n",
        ← q r"\i. (a:num->complex)(i + n)", ← q r"b:real"] QSERIES_LIMIT) THEN
      ASM_REWRITE_TAC [ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC QSERIES_DIV_NOME_POW THEN ASM_REWRITE_TAC [],
      SUBGOAL_THEN
       (← q r"(\z. (f:complex->complex) z / nome h z pow n) =
      (\z. f z / nome h z pow m * nome h z pow (m - n))")
      SUBST1_TAC THENL
       [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"z:complex") THEN
        SUBGOAL_THEN (← q r"nome h z pow m = nome h z pow (m - n) * nome h z pow n")
        SUBST1_TAC THENL
         [REWRITE_TAC [← GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN
          ASM_ARITH_TAC,
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"~(nome h z pow n = Cx(&0)) /\
                    ~(nome h z pow (m - n) = Cx(&0))")
        MP_TAC THENL
         [REWRITE_TAC [COMPLEX_POW_EQ_0, NOME_NZ], CONV_TAC COMPLEX_FIELD],
        MATCH_MP_TAC LIM_NULL_COMPLEX_LMUL_EVENTUALLY_BOUNDED THEN
        CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN
        MATCH_MP_TAC LIM_NULL_COMPLEX_POW THEN
        ASM_SIMP_TAC [LIM_NOME_AT_IM_POSINFINITY, ETA_AX] THEN
        ASM_ARITH_TAC]]))

  let NOME_POW_NUM ← prove
   r"!n z. ~(n = 0) ==> nome (&n) z pow n = nome (&1) z"
   (← do pure (
    REPEAT STRIP_TAC THEN REWRITE_TAC [NOME_POW, nome] THEN AP_TERM_TAC THEN
    REWRITE_TAC [COMPLEX_DIV_1] THEN
    SUBGOAL_THEN (← q r"~(Cx(&n) = Cx(&0))") MP_TAC THENL
     [ASM_REWRITE_TAC [CX_INJ, REAL_OF_NUM_EQ], CONV_TAC COMPLEX_FIELD]))

  -- The expansion of z |-> f(d z): if f(z) is the sum of the a(n) q^n, then
  -- f(d z) is the sum of the a(n / d) q^n over the multiples n of d.
  -- (QSERIES_NUM_DILATION and QCOEFFICIENT_NUM_DILATION are the same facts,
  -- with the half-plane written as b / &d < Im z and with the coefficients of
  -- f as qcoefficient h f.)

  let QSERIES_DILATION ← prove
   r"!h f a b d.
        ~(d = 0) /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < &d * Im z
                ==> ((\n. (if d divides n then a(n DIV d) else Cx(&0)) *
                          nome h z pow n)
                     sums f(Cx(&d) * z)) (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"Cx(&d) * z")) THEN
    ASM_REWRITE_TAC [IM_MUL_CX, ← GSYM NOME_POW, COMPLEX_POW_POW] THEN
    FIRST_ASSUM (fun th => tactic_of do pure (GEN_REWRITE_TAC LAND_CONV
     [← GSYM (← MATCH_MP SERIES_DILATION th)])) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] SUMS_EQ) THEN
    X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
    COND_CASES_TAC THEN REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_VEC_0] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_MESON_TAC [DIVIDES_DIV_MULT, MULT_SYM]))

  let QCOEFFICIENT_DILATION ← prove
   r"!h f a b d n.
        &0 < h /\ ~(d = 0) /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> qcoefficient h (\z. f(Cx(&d) * z)) n =
            if d divides n then a(n DIV d) else Cx(&0)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"\z. (f:complex->complex)(Cx(&d) * z)",
      ← q r"\n. if d divides n then (a:num->complex)(n DIV d) else Cx(&0)",
      ← q r"max b (&0)"] QCOEFFICIENT_UNIQUE) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [ALL_TAC, DISCH_THEN SUBST1_TAC THEN REWRITE_TAC []] THEN
    X_GEN_TAC (← q r"z:complex") THEN REWRITE_TAC [REAL_MAX_LT] THEN STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real", ← q r"d:num"]
     QSERIES_DILATION) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
    TRANS_TAC REAL_LTE_TRANS (← q r"Im z") THEN ASM_REWRITE_TAC [] THEN
    GEN_REWRITE_TAC LAND_CONV [← GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN
    REWRITE_TAC [REAL_OF_NUM_LE] THEN ASM_ARITH_TAC))

  let QSERIES_NUM_DILATION ← prove
   r"!h f a b d.
        ~(d = 0) /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b / &d < Im z
                ==> ((\n. (if d divides n then a(n DIV d) else Cx(&0)) *
                          nome h z pow n) sums
                     f(Cx(&d) * z)) (from 0)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real", ← q r"d:num"]
     QSERIES_DILATION) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC [← GSYM REAL_LT_LDIV_EQ, REAL_OF_NUM_LT, LT_NZ]))

  let QCOEFFICIENT_NUM_DILATION ← prove
   r"!h f a b d.
        &0 < h /\ ~(d = 0) /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. f(Cx(&d) * z)) n =
                if d divides n then qcoefficient h f (n DIV d) else Cx(&0)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC (← q r"n:num") THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real"]
      QCOEFFICIENT_UNIQUE) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC QCOEFFICIENT_DILATION THEN EXISTS_TAC (← q r"b:real") THEN
    ASM_REWRITE_TAC []))

  -- The function z |-> cnj(f(--cnj z)): it is bounded or has a limit at
  -- +i oo if f does, and if f is the sum of a series in the nome then it is
  -- the sum of the series with the conjugate coefficients.

  let EVENTUALLY_BOUNDED_CNJ_AT_IM_POSINFINITY ← prove
   r"!f. (?B. eventually (\z. norm(f z) <= B) at_im_posinfinity)
       ==> ?B. eventually (\z. norm(cnj(f(--cnj z))) <= B)
                          at_im_posinfinity"
   (← do pure (
    GEN_TAC THEN REWRITE_TAC [EVENTUALLY_AT_IM_POSINFINITY, COMPLEX_NORM_CNJ] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"B:real") THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"b:real") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC [IM_NEG, IM_CNJ, REAL_NEG_NEG]))

  let LIM_CNJ_AT_IM_POSINFINITY ← prove
   r"!f l. (f --> l) at_im_posinfinity
         ==> ((\z. cnj(f(--cnj z))) --> cnj l) at_im_posinfinity"
   (← do pure (
    REPEAT GEN_TAC THEN
    REWRITE_TAC [LIM_AT_IM_POSINFINITY, dist, ← GSYM CNJ_SUB,
                 COMPLEX_NORM_CNJ] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"e:real") THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC [] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"b:real") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC [IM_NEG, IM_CNJ, REAL_NEG_NEG]))

  let QSERIES_CNJ ← prove
   r"!h f a b.
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !z. b < Im z
                ==> ((\n. cnj(a n) * nome h z pow n) sums cnj(f(--cnj z)))
                    (from 0)"
   (← do pure (
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"--cnj z")) THEN
    ASM_REWRITE_TAC [IM_NEG, IM_CNJ, REAL_NEG_NEG] THEN
    GEN_REWRITE_TAC LAND_CONV [← GSYM SUMS_CNJ] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM, CNJ_MUL, CNJ_POW] THEN X_GEN_TAC (← q r"n:num") THEN
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [nome, CNJ_CEXP, CNJ_DIV, CNJ_MUL, CNJ_CX, CNJ_II, CNJ_NEG,
                 CNJ_CNJ] THEN
    AP_TERM_TAC THEN REWRITE_TAC [complex_div] THEN CONV_TAC COMPLEX_RING))

  let QCOEFFICIENT_CNJ ← prove
   r"!h f a b.
        &0 < h /\
        (!z. b < Im z ==> ((\n. a n * nome h z pow n) sums f z) (from 0))
        ==> !n. qcoefficient h (\z. cnj(f(--cnj z))) n =
                cnj(qcoefficient h f n)"
   (← do pure (
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"h:real", ← q r"f:complex->complex", ← q r"a:num->complex", ← q r"b:real"]
      QCOEFFICIENT_UNIQUE) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC (← ISPECL
     [← q r"h:real", ← q r"\z. cnj((f:complex->complex)(--cnj z))",
      ← q r"\n. cnj((a:num->complex) n)", ← q r"b:real"] QCOEFFICIENT_UNIQUE) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [MATCH_MP_TAC QSERIES_CNJ THEN ASM_REWRITE_TAC [],
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC []]))

  -- On the imaginary axis a series in the nome is an exponential series in t:
  -- f(i t) - a(0) is the sum of the a(m) exp(-2 pi m t / h), m >= 1.

  let QSERIES_II_CX_SUMS ← prove
   r"!h f a b t.
        (!z. b < Im z ==> ((\m. a m * nome h z pow m) sums f z) (from 0)) /\
        b < t
        ==> ((\m. a m * cexp(--Cx(&2 * pi * &m * t / h))) sums
             (f(ii * Cx t) - a 0)) (from 1)"
   (← do pure (
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"ii * Cx t")) THEN
    ASM_REWRITE_TAC [IM_MUL_II, RE_CX] THEN DISCH_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\m. (a:num->complex) m * nome h (ii * Cx t) pow m",
      ← q r"(f:complex->complex)(ii * Cx t)", ← q r"0", ← q r"1"] SUMS_OFFSET) THEN
    ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC [VSUM_SING_NUMSEG, complex_pow, COMPLEX_MUL_RID] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"m:num") THEN AP_TERM_TAC THEN
    REWRITE_TAC [NOME_II_CX, ← GSYM CX_POW, ← GSYM REAL_EXP_N, ← GSYM CX_NEG,
                 ← GSYM CX_EXP] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [real_div] THEN
    REAL_ARITH_TAC))

  -- @@RETURN BEGIN
  pure { QSERIES_BOUNDED_DIV_NOME_POW, NOME_POW_NUM, QSERIES_DILATION,
         QCOEFFICIENT_DILATION, QSERIES_NUM_DILATION, QCOEFFICIENT_NUM_DILATION,
         EVENTUALLY_BOUNDED_CNJ_AT_IM_POSINFINITY, LIM_CNJ_AT_IM_POSINFINITY, QSERIES_CNJ,
         QCOEFFICIENT_CNJ, QSERIES_II_CX_SUMS }
  -- @@RETURN END

end HolMultiLib.PeriodicHolomorphic

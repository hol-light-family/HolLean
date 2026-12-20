/- ---------------------------------------------------------------------- -/
/- Session wiring for Multivariate/periodic_holomorphic.ml.                        -/
/- ---------------------------------------------------------------------- -/
/- File: SessionMultiLib/PeriodicHolomorphic.lean

  The session half of the periodic_holomorphic.ml translation: it supplies
  HolMultiLib.PeriodicHolomorphic's dependencies and exports every theorem by name.
  Importing this module is `needs "Multivariate/periodic_holomorphic.ml"`: its own
  `needs` are its imports, and each bundle is built by `initialize` when the
  module is loaded, in file order.
-/

import SessionMultiLib.Cauchy
import HolMultiLib.PeriodicHolomorphic

open HolCore HolCore.Kernel

namespace SessionMultiLib.PeriodicHolomorphic

/- The theorem groups (names only; each group's names come from one file). -/

open SessionMultiLib.Metric in
def qmetric : HolMultiLib.PeriodicHolomorphic.QMetricThms :=
  { net_tybij, netfilter, netlimits }

open SessionMultiLib.Topology in
def qtopology : HolMultiLib.PeriodicHolomorphic.QTopologyThms :=
  { LIM_IMP_EVENTUALLY_BOUNDED, SERIES_ADD, SERIES_DILATION, SERIES_NEG }

open SessionLibrary.Floor in
def qfloor : HolMultiLib.PeriodicHolomorphic.QFloorThms :=
  { INTEGER_ADD, INTEGER_MUL, INTEGER_SUB }

open SessionMultiLib.Canal in
def qcanal : HolMultiLib.PeriodicHolomorphic.QCanalThms :=
  { LIM_NULL_COMPLEX_LMUL_EVENTUALLY_BOUNDED }

open Session in
def qsession : HolMultiLib.PeriodicHolomorphic.QSessionThms :=
  { DIVIDES_DIV_MULT }

def deps : HolMultiLib.PeriodicHolomorphic.PeriodicHolomorphicDeps where
  ky := SessionMultiLib.Cauchy.deps
  kya := SessionMultiLib.Cauchy.BKYA
  kyb := SessionMultiLib.Cauchy.BKYB
  kyc := SessionMultiLib.Cauchy.BKYC
  kyd := SessionMultiLib.Cauchy.BKYD
  kye := SessionMultiLib.Cauchy.BKYE
  kyf := SessionMultiLib.Cauchy.BKYF
  kyg := SessionMultiLib.Cauchy.BKYG
  kyh := SessionMultiLib.Cauchy.BKYH
  kyi := SessionMultiLib.Cauchy.BKYI
  kyj := SessionMultiLib.Cauchy.BKYJ
  kyk := SessionMultiLib.Cauchy.BKYK
  kyl := SessionMultiLib.Cauchy.BKYL
  kym := SessionMultiLib.Cauchy.BKYM
  kyn := SessionMultiLib.Cauchy.BKYN
  kyo := SessionMultiLib.Cauchy.BKYO
  kyp := SessionMultiLib.Cauchy.BKYP
  kyq := SessionMultiLib.Cauchy.BKYQ
  kyr := SessionMultiLib.Cauchy.BKYR
  kys := SessionMultiLib.Cauchy.BKYS
  kyt := SessionMultiLib.Cauchy.BKYT
  kyu := SessionMultiLib.Cauchy.BKYU
  kyv := SessionMultiLib.Cauchy.BKYV
  kyw := SessionMultiLib.Cauchy.BKYW
  kyx := SessionMultiLib.Cauchy.BKYX
  kyy := SessionMultiLib.Cauchy.BKYY
  kyz := SessionMultiLib.Cauchy.BKYZ
  kyaa := SessionMultiLib.Cauchy.BKYAA
  kyab := SessionMultiLib.Cauchy.BKYAB
  kyac := SessionMultiLib.Cauchy.BKYAC
  kyad := SessionMultiLib.Cauchy.BKYAD
  kyae := SessionMultiLib.Cauchy.BKYAE
  kyaf := SessionMultiLib.Cauchy.BKYAF
  kyag := SessionMultiLib.Cauchy.BKYAG
  kyah := SessionMultiLib.Cauchy.BKYAH
  kyai := SessionMultiLib.Cauchy.BKYAI
  kyaj := SessionMultiLib.Cauchy.BKYAJ
  kyak := SessionMultiLib.Cauchy.BKYAK
  kyal := SessionMultiLib.Cauchy.BKYAL
  kyam := SessionMultiLib.Cauchy.BKYAM
  kyan := SessionMultiLib.Cauchy.BKYAN
  kyao := SessionMultiLib.Cauchy.BKYAO
  kyap := SessionMultiLib.Cauchy.BKYAP
  kyaq := SessionMultiLib.Cauchy.BKYAQ
  kyar := SessionMultiLib.Cauchy.BKYAR
  kyas := SessionMultiLib.Cauchy.BKYAS
  kyat := SessionMultiLib.Cauchy.BKYAT
  kyau := SessionMultiLib.Cauchy.BKYAU
  kyav := SessionMultiLib.Cauchy.BKYAV
  kyaw := SessionMultiLib.Cauchy.BKYAW
  kyax := SessionMultiLib.Cauchy.BKYAX
  kyay := SessionMultiLib.Cauchy.BKYAY
  kyaz := SessionMultiLib.Cauchy.BKYAZ
  kyba := SessionMultiLib.Cauchy.BKYBA
  kybb := SessionMultiLib.Cauchy.BKYBB
  kybc := SessionMultiLib.Cauchy.BKYBC
  kybd := SessionMultiLib.Cauchy.BKYBD
  kybe := SessionMultiLib.Cauchy.BKYBE
  kybf := SessionMultiLib.Cauchy.BKYBF
  kybg := SessionMultiLib.Cauchy.BKYBG
  kybh := SessionMultiLib.Cauchy.BKYBH
  kybi := SessionMultiLib.Cauchy.BKYBI
  kybj := SessionMultiLib.Cauchy.BKYBJ
  kybk := SessionMultiLib.Cauchy.BKYBK
  kybl := SessionMultiLib.Cauchy.BKYBL
  kybm := SessionMultiLib.Cauchy.BKYBM
  kybn := SessionMultiLib.Cauchy.BKYBN
  kybo := SessionMultiLib.Cauchy.BKYBO
  kybp := SessionMultiLib.Cauchy.BKYBP
  kybq := SessionMultiLib.Cauchy.BKYBQ
  kybr := SessionMultiLib.Cauchy.BKYBR
  kybs := SessionMultiLib.Cauchy.BKYBS
  kybt := SessionMultiLib.Cauchy.BKYBT
  kybu := SessionMultiLib.Cauchy.BKYBU
  kybv := SessionMultiLib.Cauchy.BKYBV
  kybw := SessionMultiLib.Cauchy.BKYBW
  kybx := SessionMultiLib.Cauchy.BKYBX
  kyby := SessionMultiLib.Cauchy.BKYBY
  kybz := SessionMultiLib.Cauchy.BKYBZ
  kyca := SessionMultiLib.Cauchy.BKYCA
  kycb := SessionMultiLib.Cauchy.BKYCB
  kycc := SessionMultiLib.Cauchy.BKYCC
  kycd := SessionMultiLib.Cauchy.BKYCD
  kyce := SessionMultiLib.Cauchy.BKYCE
  kycf := SessionMultiLib.Cauchy.BKYCF
  kycg := SessionMultiLib.Cauchy.BKYCG
  kych := SessionMultiLib.Cauchy.BKYCH
  qmetric := qmetric
  qtopology := qtopology
  qfloor := qfloor
  qcanal := qcanal
  qsession := qsession

private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in periodic_holomorphic.ml order. -/

initialize BPHA : HolMultiLib.PeriodicHolomorphic.PHA ←
  ioB "setupPHA" (HolMultiLib.PeriodicHolomorphic.setupPHA deps).run

-- PHA
def at_im_posinfinity : thm := BPHA.at_im_posinfinity
def AT_IM_POSINFINITY : thm := BPHA.AT_IM_POSINFINITY
def NETLIMITS_AT_IM_POSINFINITY : thm := BPHA.NETLIMITS_AT_IM_POSINFINITY
def EVENTUALLY_AT_IM_POSINFINITY : thm := BPHA.EVENTUALLY_AT_IM_POSINFINITY
def EVENTUALLY_AT_IM_POSINFINITY_LT : thm := BPHA.EVENTUALLY_AT_IM_POSINFINITY_LT
def TRIVIAL_LIMIT_AT_IM_POSINFINITY : thm := BPHA.TRIVIAL_LIMIT_AT_IM_POSINFINITY
def LIM_AT_IM_POSINFINITY : thm := BPHA.LIM_AT_IM_POSINFINITY
def nome : thm := BPHA.nome
def NOME_NZ : thm := BPHA.NOME_NZ
def NORM_NOME : thm := BPHA.NORM_NOME
def NOME_0 : thm := BPHA.NOME_0
def NOME_ADD : thm := BPHA.NOME_ADD
def NOME_NEG : thm := BPHA.NOME_NEG
def NOME_SUB : thm := BPHA.NOME_SUB
def NOME_POW : thm := BPHA.NOME_POW
def NOME_CNJ : thm := BPHA.NOME_CNJ
def NOME_II_CX : thm := BPHA.NOME_II_CX
def NOME_EQ : thm := BPHA.NOME_EQ
def NOME_EQ_1 : thm := BPHA.NOME_EQ_1
def NOME_ADD_INTEGER_PERIOD : thm := BPHA.NOME_ADD_INTEGER_PERIOD
def NOME_ADD_PERIOD : thm := BPHA.NOME_ADD_PERIOD
def HAS_COMPLEX_DERIVATIVE_NOME : thm := BPHA.HAS_COMPLEX_DERIVATIVE_NOME
def COMPLEX_DIFFERENTIABLE_AT_NOME : thm := BPHA.COMPLEX_DIFFERENTIABLE_AT_NOME
def HOLOMORPHIC_ON_NOME : thm := BPHA.HOLOMORPHIC_ON_NOME
def CONTINUOUS_AT_NOME : thm := BPHA.CONTINUOUS_AT_NOME
def CONTINUOUS_ON_NOME : thm := BPHA.CONTINUOUS_ON_NOME
def NORM_NOME_LT : thm := BPHA.NORM_NOME_LT
def NORM_NOME_LT_1 : thm := BPHA.NORM_NOME_LT_1
def NORM_NOME_LE : thm := BPHA.NORM_NOME_LE
def NORM_NOME_EQ : thm := BPHA.NORM_NOME_EQ
def NOME_IN_BALL : thm := BPHA.NOME_IN_BALL
def NOME_CLOG : thm := BPHA.NOME_CLOG
def NOME_SURJ : thm := BPHA.NOME_SURJ
def NOME_SURJ_BALL : thm := BPHA.NOME_SURJ_BALL
def IMAGE_NOME_HALFPLANE : thm := BPHA.IMAGE_NOME_HALFPLANE
def EVENTUALLY_AT_IM_POSINFINITY_NOME : thm := BPHA.EVENTUALLY_AT_IM_POSINFINITY_NOME
def LIM_AT_IM_POSINFINITY_NOME : thm := BPHA.LIM_AT_IM_POSINFINITY_NOME
def LIM_NOME_AT_IM_POSINFINITY : thm := BPHA.LIM_NOME_AT_IM_POSINFINITY
def NOME_LOCAL_INVERSE : thm := BPHA.NOME_LOCAL_INVERSE

initialize BPHB : HolMultiLib.PeriodicHolomorphic.PHB ←
  ioB "setupPHB" (HolMultiLib.PeriodicHolomorphic.setupPHB deps BPHA).run

-- PHB
def PERIODIC_INTEGER_MULTIPLE_HALFPLANE : thm := BPHB.PERIODIC_INTEGER_MULTIPLE_HALFPLANE
def PERIODIC_NOME_EQ : thm := BPHB.PERIODIC_NOME_EQ
def HOLOMORPHIC_PERIODIC_FACTORIZATION : thm := BPHB.HOLOMORPHIC_PERIODIC_FACTORIZATION
def HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED : thm := BPHB.HOLOMORPHIC_PERIODIC_FACTORIZATION_BOUNDED
def HOLOMORPHIC_PERIODIC_QSERIES : thm := BPHB.HOLOMORPHIC_PERIODIC_QSERIES
def QSERIES_POWER_SERIES : thm := BPHB.QSERIES_POWER_SERIES
def QSERIES_UNIQUE : thm := BPHB.QSERIES_UNIQUE
def qcoefficient : thm := BPHB.qcoefficient
def QCOEFFICIENT_UNIQUE : thm := BPHB.QCOEFFICIENT_UNIQUE
def QSERIES_QCOEFFICIENT : thm := BPHB.QSERIES_QCOEFFICIENT
def HOLOMORPHIC_PERIODIC_QCOEFFICIENT : thm := BPHB.HOLOMORPHIC_PERIODIC_QCOEFFICIENT
def QCOEFFICIENT_EVENTUALLY : thm := BPHB.QCOEFFICIENT_EVENTUALLY
def QSERIES_LIMIT : thm := BPHB.QSERIES_LIMIT
def QSERIES_LIM_NULL : thm := BPHB.QSERIES_LIM_NULL
def QSERIES_EQ_0 : thm := BPHB.QSERIES_EQ_0
def QSERIES_IMP_HOLOMORPHIC : thm := BPHB.QSERIES_IMP_HOLOMORPHIC
def QSERIES_IMP_PERIODIC : thm := BPHB.QSERIES_IMP_PERIODIC
def QSERIES_IMP_BOUNDED : thm := BPHB.QSERIES_IMP_BOUNDED
def QSERIES_QCOEFFICIENT_EQ : thm := BPHB.QSERIES_QCOEFFICIENT_EQ
def HOLOMORPHIC_PERIODIC_LIMIT : thm := BPHB.HOLOMORPHIC_PERIODIC_LIMIT
def HOLOMORPHIC_PERIODIC_LIM_NULL : thm := BPHB.HOLOMORPHIC_PERIODIC_LIM_NULL
def HOLOMORPHIC_PERIODIC_EQ_0 : thm := BPHB.HOLOMORPHIC_PERIODIC_EQ_0

initialize BPHC : HolMultiLib.PeriodicHolomorphic.PHC ←
  ioB "setupPHC" (HolMultiLib.PeriodicHolomorphic.setupPHC deps BPHA BPHB).run

-- PHC
def QSERIES_NOME_POW : thm := BPHC.QSERIES_NOME_POW
def QSERIES_CONST : thm := BPHC.QSERIES_CONST
def QCOEFFICIENT_NOME_POW : thm := BPHC.QCOEFFICIENT_NOME_POW
def QCOEFFICIENT_CONST : thm := BPHC.QCOEFFICIENT_CONST
def QCOEFFICIENT_CMUL : thm := BPHC.QCOEFFICIENT_CMUL
def QCOEFFICIENT_NEG : thm := BPHC.QCOEFFICIENT_NEG
def QCOEFFICIENT_ADD : thm := BPHC.QCOEFFICIENT_ADD
def QCOEFFICIENT_SUB : thm := BPHC.QCOEFFICIENT_SUB
def QSERIES_ABSCONV : thm := BPHC.QSERIES_ABSCONV
def QSERIES_MUL : thm := BPHC.QSERIES_MUL
def QCOEFFICIENT_MUL : thm := BPHC.QCOEFFICIENT_MUL
def QCOEFFICIENT_NOME_POW_MUL : thm := BPHC.QCOEFFICIENT_NOME_POW_MUL
def QSERIES_TRANSLATION : thm := BPHC.QSERIES_TRANSLATION
def QCOEFFICIENT_TRANSLATION : thm := BPHC.QCOEFFICIENT_TRANSLATION
def HOLOMORPHIC_PERIODIC_QSERIES_POLE : thm := BPHC.HOLOMORPHIC_PERIODIC_QSERIES_POLE
def QSERIES_COEFFICIENT_BOUND : thm := BPHC.QSERIES_COEFFICIENT_BOUND
def QCOEFFICIENT_BOUND : thm := BPHC.QCOEFFICIENT_BOUND
def QSERIES_COEFFICIENT_PATH_INTEGRAL : thm := BPHC.QSERIES_COEFFICIENT_PATH_INTEGRAL

initialize BPHD : HolMultiLib.PeriodicHolomorphic.PHD ←
  ioB "setupPHD" (HolMultiLib.PeriodicHolomorphic.setupPHD deps BPHA BPHB BPHC).run

-- PHD
def LIM_AT_IM_POSINFINITY_COMPOSE : thm := BPHD.LIM_AT_IM_POSINFINITY_COMPOSE
def LIM_AT_IM_POSINFINITY_SEQUENTIALLY : thm := BPHD.LIM_AT_IM_POSINFINITY_SEQUENTIALLY
def LIM_CCOT_AT_IM_POSINFINITY : thm := BPHD.LIM_CCOT_AT_IM_POSINFINITY
def LIM_CCOT_IM_POS_SEQUENTIALLY : thm := BPHD.LIM_CCOT_IM_POS_SEQUENTIALLY
def LIM_CCOT_IM_NEG_SEQUENTIALLY : thm := BPHD.LIM_CCOT_IM_NEG_SEQUENTIALLY
def EVENTUALLY_AT_IM_POSINFINITY_AFFINE : thm := BPHD.EVENTUALLY_AT_IM_POSINFINITY_AFFINE
def LIM_AT_IM_POSINFINITY_AFFINE : thm := BPHD.LIM_AT_IM_POSINFINITY_AFFINE
def QSERIES_DIV_NOME_POW : thm := BPHD.QSERIES_DIV_NOME_POW
def HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED : thm := BPHD.HOLOMORPHIC_PERIODIC_DIV_NOME_BOUNDED
def QSERIES_POW_LOW : thm := BPHD.QSERIES_POW_LOW
def QCOEFFICIENT_POW_LOW : thm := BPHD.QCOEFFICIENT_POW_LOW
def QSERIES_TAIL_BOUND : thm := BPHD.QSERIES_TAIL_BOUND
def INTEGER_QSERIES_CONST : thm := BPHD.INTEGER_QSERIES_CONST
def INTEGER_QSERIES_ADD : thm := BPHD.INTEGER_QSERIES_ADD
def INTEGER_QSERIES_SUB : thm := BPHD.INTEGER_QSERIES_SUB
def INTEGER_QSERIES_CMUL : thm := BPHD.INTEGER_QSERIES_CMUL

initialize BPHE : HolMultiLib.PeriodicHolomorphic.PHE ←
  ioB "setupPHE" (HolMultiLib.PeriodicHolomorphic.setupPHE deps BPHA BPHB BPHC BPHD).run

-- PHE
def INTEGER_QSERIES_MUL : thm := BPHE.INTEGER_QSERIES_MUL
def INTEGER_QSERIES_POW : thm := BPHE.INTEGER_QSERIES_POW
def INTEGER_QSERIES_IMP_QCOEFFICIENT : thm := BPHE.INTEGER_QSERIES_IMP_QCOEFFICIENT
def INTEGER_QCOEFFICIENT_IMP_QSERIES : thm := BPHE.INTEGER_QCOEFFICIENT_IMP_QSERIES
def QSERIES_COMPLEX_DERIVATIVE : thm := BPHE.QSERIES_COMPLEX_DERIVATIVE
def HAS_COMPLEX_DERIVATIVE_QSERIES : thm := BPHE.HAS_COMPLEX_DERIVATIVE_QSERIES
def QCOEFFICIENT_COMPLEX_DERIVATIVE : thm := BPHE.QCOEFFICIENT_COMPLEX_DERIVATIVE
def LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY : thm := BPHE.LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY

initialize BPHF : HolMultiLib.PeriodicHolomorphic.PHF ←
  ioB "setupPHF" (HolMultiLib.PeriodicHolomorphic.setupPHF deps BPHA BPHB BPHD).run

-- PHF
def QSERIES_BOUNDED_DIV_NOME_POW : thm := BPHF.QSERIES_BOUNDED_DIV_NOME_POW
def NOME_POW_NUM : thm := BPHF.NOME_POW_NUM
def QSERIES_DILATION : thm := BPHF.QSERIES_DILATION
def QCOEFFICIENT_DILATION : thm := BPHF.QCOEFFICIENT_DILATION
def QSERIES_NUM_DILATION : thm := BPHF.QSERIES_NUM_DILATION
def QCOEFFICIENT_NUM_DILATION : thm := BPHF.QCOEFFICIENT_NUM_DILATION
def EVENTUALLY_BOUNDED_CNJ_AT_IM_POSINFINITY : thm := BPHF.EVENTUALLY_BOUNDED_CNJ_AT_IM_POSINFINITY
def LIM_CNJ_AT_IM_POSINFINITY : thm := BPHF.LIM_CNJ_AT_IM_POSINFINITY
def QSERIES_CNJ : thm := BPHF.QSERIES_CNJ
def QCOEFFICIENT_CNJ : thm := BPHF.QCOEFFICIENT_CNJ
def QSERIES_II_CX_SUMS : thm := BPHF.QSERIES_II_CX_SUMS

/-- `needs "Multivariate/periodic_holomorphic.ml"`: importing this module has built every
    bundle; this is a no-op kept for symmetry with the other wiring files. -/
def ensurePeriodicHolomorphic : IO Unit := pure ()

end SessionMultiLib.PeriodicHolomorphic

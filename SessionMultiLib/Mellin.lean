/- ---------------------------------------------------------------------- -/
/- Session wiring for Multivariate/mellin.ml.                        -/
/- ---------------------------------------------------------------------- -/
/- File: SessionMultiLib/Mellin.lean

  The session half of the mellin.ml translation: it supplies
  HolMultiLib.Mellin's dependencies and exports every theorem by name.
  Importing this module is `needs "Multivariate/mellin.ml"`: its own
  `needs` are its imports, and each bundle is built by `initialize` when the
  module is loaded, in file order.
-/

import SessionMultiLib.Gamma
import HolMultiLib.Mellin

open HolCore HolCore.Kernel

namespace SessionMultiLib.Mellin

/- The theorem groups (names only; each group's names come from one file). -/

open SessionMultiLib.Measure in
def qmeasure : HolMultiLib.Mellin.QMeasureThms :=
  { ABSOLUTELY_INTEGRABLE_ON_LEBESGUE_MEASURABLE_SUBSET }

open SessionMultiLib.Topology in
def qtopology : HolMultiLib.Mellin.QTopologyThms :=
  { CONTINUOUS_WITHIN_OPEN_IN, SERIES_DIFFS, SERIES_LIFT_ABSCONV_IMP_CONV }

open SessionMultiLib.Integration in
def qintegration : HolMultiLib.Mellin.QIntegrationThms :=
  { HAS_INTEGRAL_NORM_BOUND_INTEGRAL_COMPONENT, HAS_INTEGRAL_SPIKE_SET, LIM_INTEGRAL_UNIV_1 }

open SessionMultiLib.Canal in
def qcanal : HolMultiLib.Mellin.QCanalThms :=
  { OPEN_VERTICAL_STRIP }

open SessionMultiLib.RealAnalysis in
def qrealanalysis : HolMultiLib.Mellin.QRealAnalysisThms :=
  { HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE }

def deps : HolMultiLib.Mellin.MellinDeps where
  gm := SessionMultiLib.Gamma.deps
  gma := SessionMultiLib.Gamma.BGMA
  gmb := SessionMultiLib.Gamma.BGMB
  gmc := SessionMultiLib.Gamma.BGMC
  gmd := SessionMultiLib.Gamma.BGMD
  gme := SessionMultiLib.Gamma.BGME
  gmf := SessionMultiLib.Gamma.BGMF
  gmg := SessionMultiLib.Gamma.BGMG
  gmh := SessionMultiLib.Gamma.BGMH
  gmi := SessionMultiLib.Gamma.BGMI
  gmj := SessionMultiLib.Gamma.BGMJ
  gmk := SessionMultiLib.Gamma.BGMK
  kych := SessionMultiLib.Cauchy.BKYCH
  qmeasure := qmeasure
  qtopology := qtopology
  qintegration := qintegration
  qcanal := qcanal
  qrealanalysis := qrealanalysis

private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in mellin.ml order. -/

initialize BMNA : HolMultiLib.Mellin.MNA ←
  ioB "setupMNA" (HolMultiLib.Mellin.setupMNA deps).run

-- MNA
def CONTINUOUS_ON_CX_DROP_CPOW : thm := BMNA.CONTINUOUS_ON_CX_DROP_CPOW
def CONTINUOUS_ON_CX_DROP_CPOW_ZERO : thm := BMNA.CONTINUOUS_ON_CX_DROP_CPOW_ZERO
def HAS_INTEGRAL_CPOW_UNIT_INTERVAL : thm := BMNA.HAS_INTEGRAL_CPOW_UNIT_INTERVAL
def HAS_INTEGRAL_MELLIN_EXP : thm := BMNA.HAS_INTEGRAL_MELLIN_EXP
def HAS_INTEGRAL_NORM_MELLIN_EXP : thm := BMNA.HAS_INTEGRAL_NORM_MELLIN_EXP
def ABSOLUTELY_INTEGRABLE_MELLIN_EXP : thm := BMNA.ABSOLUTELY_INTEGRABLE_MELLIN_EXP
def ABSOLUTELY_INTEGRABLE_SERIES : thm := BMNA.ABSOLUTELY_INTEGRABLE_SERIES
def REAL_SUMMABLE_EXP_SERIES : thm := BMNA.REAL_SUMMABLE_EXP_SERIES
def SUMMABLE_EXP_SERIES : thm := BMNA.SUMMABLE_EXP_SERIES
def CONTINUOUS_ON_EXP_SERIES : thm := BMNA.CONTINUOUS_ON_EXP_SERIES
def NORM_EXP_SERIES_BOUND : thm := BMNA.NORM_EXP_SERIES_BOUND
def MELLIN_EXP_SERIES : thm := BMNA.MELLIN_EXP_SERIES
def HAS_INTEGRAL_MELLIN_EXP_SERIES : thm := BMNA.HAS_INTEGRAL_MELLIN_EXP_SERIES
def ABSOLUTELY_INTEGRABLE_MELLIN_EXP_SERIES : thm := BMNA.ABSOLUTELY_INTEGRABLE_MELLIN_EXP_SERIES
def MELLIN_TAIL_MAJORANT : thm := BMNA.MELLIN_TAIL_MAJORANT
def ABSOLUTELY_INTEGRABLE_MELLIN_TAIL : thm := BMNA.ABSOLUTELY_INTEGRABLE_MELLIN_TAIL
def BOUNDED_MELLIN_TAIL : thm := BMNA.BOUNDED_MELLIN_TAIL
def HOLOMORPHIC_ON_MELLIN_TAIL : thm := BMNA.HOLOMORPHIC_ON_MELLIN_TAIL

initialize BMNB : HolMultiLib.Mellin.MNB ←
  ioB "setupMNB" (HolMultiLib.Mellin.setupMNB deps BMNA).run

-- MNB
def HAS_ABSOLUTE_INTEGRAL_INVERSION : thm := BMNB.HAS_ABSOLUTE_INTEGRAL_INVERSION
def HAS_INTEGRAL_MELLIN_INVERSION : thm := BMNB.HAS_INTEGRAL_MELLIN_INVERSION
def HECKE_MELLIN_GEN : thm := BMNB.HECKE_MELLIN_GEN
def HECKE_MELLIN_EXPLICIT : thm := BMNB.HECKE_MELLIN_EXPLICIT
def HECKE_MELLIN : thm := BMNB.HECKE_MELLIN
def HECKE_MELLIN_SYMMETRIC_EXPLICIT : thm := BMNB.HECKE_MELLIN_SYMMETRIC_EXPLICIT
def HECKE_MELLIN_SYMMETRIC : thm := BMNB.HECKE_MELLIN_SYMMETRIC

initialize BMNC : HolMultiLib.Mellin.MNC ←
  ioB "setupMNC" (HolMultiLib.Mellin.setupMNC deps BMNA).run

-- MNC
def NORM_CGAMMA_LE_GAMMA : thm := BMNC.NORM_CGAMMA_LE_GAMMA
def NORM_CGAMMA_VERTICAL_STRIP : thm := BMNC.NORM_CGAMMA_VERTICAL_STRIP
def NORM_CGAMMA_IM_POW_2 : thm := BMNC.NORM_CGAMMA_IM_POW_2
def CGAMMA_DECAY_VERTICAL_STRIP_POS : thm := BMNC.CGAMMA_DECAY_VERTICAL_STRIP_POS
def CGAMMA_DECAY_VERTICAL_STRIP : thm := BMNC.CGAMMA_DECAY_VERTICAL_STRIP
def CGAMMA_DECAY_VERTICAL_LINE : thm := BMNC.CGAMMA_DECAY_VERTICAL_LINE
def VERTICAL_LINE_INTEGRAL_SHIFT_GEN : thm := BMNC.VERTICAL_LINE_INTEGRAL_SHIFT_GEN
def VERTICAL_LINE_INTEGRAL_SHIFT : thm := BMNC.VERTICAL_LINE_INTEGRAL_SHIFT
def VERTICAL_LINE_INTEGRAL_SHIFT_POLE : thm := BMNC.VERTICAL_LINE_INTEGRAL_SHIFT_POLE
def VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE : thm := BMNC.VERTICAL_LINE_INTEGRAL_SHIFT_SIMPLE_POLE
def VERTICAL_LINE_INTEGRAL_SHIFT_POLES : thm := BMNC.VERTICAL_LINE_INTEGRAL_SHIFT_POLES

initialize BMND : HolMultiLib.Mellin.MND ←
  ioB "setupMND" (HolMultiLib.Mellin.setupMND deps BMNC).run

-- MND
def PHRAGMEN_LINDELOF_VERTICAL_STRIP : thm := BMND.PHRAGMEN_LINDELOF_VERTICAL_STRIP
def PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW : thm := BMND.PHRAGMEN_LINDELOF_VERTICAL_STRIP_POW
def VERTICAL_STRIP_DECAY : thm := BMND.VERTICAL_STRIP_DECAY
def ABSOLUTELY_INTEGRABLE_QUADRATIC_DECAY : thm := BMND.ABSOLUTELY_INTEGRABLE_QUADRATIC_DECAY
def ABSOLUTELY_INTEGRABLE_VERTICAL_LINE : thm := BMND.ABSOLUTELY_INTEGRABLE_VERTICAL_LINE
def VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER : thm := BMND.VERTICAL_LINE_INTEGRAL_SHIFT_FINITE_ORDER
def ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE : thm := BMND.ABSOLUTELY_INTEGRABLE_CGAMMA_MUL_VERTICAL_LINE
def ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE : thm := BMND.ABSOLUTELY_INTEGRABLE_CGAMMA_VERTICAL_LINE

initialize BMNE : HolMultiLib.Mellin.MNE ←
  ioB "setupMNE" (HolMultiLib.Mellin.setupMNE deps BMNC BMND).run

-- MNE
def NORM_CGAMMA_EXP_DECAY : thm := BMNE.NORM_CGAMMA_EXP_DECAY
def CGAMMA_EXP_DECAY_VERTICAL_STRIP : thm := BMNE.CGAMMA_EXP_DECAY_VERTICAL_STRIP
def ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN : thm := BMNE.ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN_GEN
def ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN : thm := BMNE.ABSOLUTELY_INTEGRABLE_CAHEN_MELLIN
def HAS_INTEGRAL_CAHEN_MELLIN : thm := BMNE.HAS_INTEGRAL_CAHEN_MELLIN

initialize BMNF : HolMultiLib.Mellin.MNF ←
  ioB "setupMNF" (HolMultiLib.Mellin.setupMNF deps BMNA BMNC BMND BMNE).run

-- MNF
def MELLIN_INVERSION_EXP_SERIES : thm := BMNF.MELLIN_INVERSION_EXP_SERIES
def MELLIN_EXP_SERIES_DECAY : thm := BMNF.MELLIN_EXP_SERIES_DECAY
def HECKE_MELLIN_CONVERSE_LINE_INTEGRALS : thm := BMNF.HECKE_MELLIN_CONVERSE_LINE_INTEGRALS
def HECKE_MELLIN_CONVERSE : thm := BMNF.HECKE_MELLIN_CONVERSE

initialize BMNG : HolMultiLib.Mellin.MNG ←
  ioB "setupMNG" (HolMultiLib.Mellin.setupMNG deps BMNC BMND BMNF).run

-- MNG
def HECKE_MELLIN_CONVERSE_GEN : thm := BMNG.HECKE_MELLIN_CONVERSE_GEN
def DIRICHLET_SERIES_SCALE : thm := BMNG.DIRICHLET_SERIES_SCALE
def MELLIN_INVERSION_DIRICHLET_SERIES : thm := BMNG.MELLIN_INVERSION_DIRICHLET_SERIES
def HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES : thm := BMNG.HECKE_MELLIN_CONVERSE_DIRICHLET_SERIES
def HECKE_MELLIN_CONVERSE_GEN_DIRICHLET_SERIES : thm := BMNG.HECKE_MELLIN_CONVERSE_GEN_DIRICHLET_SERIES
def BOUNDED_VERTICAL_STRIPS_IMP_FINITE_ORDER : thm := BMNG.BOUNDED_VERTICAL_STRIPS_IMP_FINITE_ORDER

/-- `needs "Multivariate/mellin.ml"`: importing this module has built every
    bundle; this is a no-op kept for symmetry with the other wiring files. -/
def ensureMellin : IO Unit := pure ()

end SessionMultiLib.Mellin

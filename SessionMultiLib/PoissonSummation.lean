/- ---------------------------------------------------------------------- -/
/- Session wiring for Multivariate/poisson_summation.ml.                  -/
/- ---------------------------------------------------------------------- -/
/- File: SessionMultiLib/PoissonSummation.lean

  The session half of the poisson_summation.ml translation: it supplies
  HolMultiLib.PoissonSummation's dependencies and exports every theorem by
  name.  Importing this module is `needs "Multivariate/poisson_summation.ml"`:
  its own `needs` are its imports, and each bundle is built by `initialize`
  when the module is loaded, in file order.
-/

import SessionMultiLib.Gamma
import SessionMultiLib.Fourier
import HolMultiLib.PoissonSummation

open HolCore HolCore.Kernel

namespace SessionMultiLib.PoissonSummation

/- The theorem groups (names only; each group's names come from one file). -/

open Session in
def qsession : HolMultiLib.PoissonSummation.QSessionThms :=
  { SQRT_DIV, SQRT_INV }

open SessionMultiLib.Metric in
def qmetric : HolMultiLib.PoissonSummation.QMetricThms :=
  { REAL_CLOSED_UNIV }

open SessionMultiLib.Topology in
def qtopology : HolMultiLib.PoissonSummation.QTopologyThms :=
  { LIM_CESARO }

open SessionMultiLib.RealAnalysis in
def qrealanalysis : HolMultiLib.PoissonSummation.QRealAnalysisThms :=
  { HAS_REAL_INTEGRAL_INV_ONE_PLUS_SQUARE, HAS_REAL_INTEGRAL_RE_IM,
    REAL_CONTINUOUS_UNIFORM_LIMIT }

def deps : HolMultiLib.PoissonSummation.PoissonSummationDeps where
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
  fo := SessionMultiLib.Fourier.deps
  fra := SessionMultiLib.Fourier.BFRA
  frb := SessionMultiLib.Fourier.BFRB
  frc := SessionMultiLib.Fourier.BFRC
  frd := SessionMultiLib.Fourier.BFRD
  fre := SessionMultiLib.Fourier.BFRE
  frf := SessionMultiLib.Fourier.BFRF
  frg := SessionMultiLib.Fourier.BFRG
  frh := SessionMultiLib.Fourier.BFRH
  fri := SessionMultiLib.Fourier.BFRI
  frj := SessionMultiLib.Fourier.BFRJ
  prioritize_num := Session.prioritize_num
  qsession := qsession
  qmetric := qmetric
  qtopology := qtopology
  qrealanalysis := qrealanalysis

private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in poisson_summation.ml order. -/

initialize BPOA : HolMultiLib.PoissonSummation.POA ←
  ioB "setupPOA" (HolMultiLib.PoissonSummation.setupPOA deps).run

-- POA
def REALLIM_CESARO : thm := BPOA.REALLIM_CESARO
def REAL_SUMMABLE_INV_ONE_PLUS_SQUARE : thm := BPOA.REAL_SUMMABLE_INV_ONE_PLUS_SQUARE
def INV_ONE_PLUS_SQUARE_SHIFT : thm := BPOA.INV_ONE_PLUS_SQUARE_SHIFT
def QUADRATIC_DECAY_SHIFT_BOUND : thm := BPOA.QUADRATIC_DECAY_SHIFT_BOUND
def QUADRATIC_DECAY_TERM_BOUND : thm := BPOA.QUADRATIC_DECAY_TERM_BOUND
def ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY : thm := BPOA.ABSOLUTELY_REAL_INTEGRABLE_QUADRATIC_DECAY
def PERIODIZATION_CONTINUOUS : thm := BPOA.PERIODIZATION_CONTINUOUS
def PERIODIZATION_INTEGRAL : thm := BPOA.PERIODIZATION_INTEGRAL
def FOURIER_FEJER_CESARO_UNIT_PERIOD : thm := BPOA.FOURIER_FEJER_CESARO_UNIT_PERIOD
def FOURIER_COSINE_SERIES_UNIT_PERIOD : thm := BPOA.FOURIER_COSINE_SERIES_UNIT_PERIOD

initialize BPOB : HolMultiLib.PoissonSummation.POB ←
  ioB "setupPOB" (HolMultiLib.PoissonSummation.setupPOB deps BPOA).run

-- POB
def POISSON_SUMMATION_EXPLICIT : thm := BPOB.POISSON_SUMMATION_EXPLICIT
def POISSON_SUMMATION : thm := BPOB.POISSON_SUMMATION
def HAS_REAL_INTEGRAL_GAUSSIAN : thm := BPOB.HAS_REAL_INTEGRAL_GAUSSIAN
def GAUSSIAN_HLINE_DECAY : thm := BPOB.GAUSSIAN_HLINE_DECAY
def GAUSSIAN_HLINE_LIMITS : thm := BPOB.GAUSSIAN_HLINE_LIMITS
def GAUSSIAN_MOMENT_COMPLEX_SHIFT : thm := BPOB.GAUSSIAN_MOMENT_COMPLEX_SHIFT
def GAUSSIAN_INTEGRAL_COMPLEX_SHIFT : thm := BPOB.GAUSSIAN_INTEGRAL_COMPLEX_SHIFT

initialize BPOC : HolMultiLib.PoissonSummation.POC ←
  ioB "setupPOC" (HolMultiLib.PoissonSummation.setupPOC deps BPOA BPOB).run

-- POC
def GAUSSIAN_REAL_INTEGRALS : thm := BPOC.GAUSSIAN_REAL_INTEGRALS
def GAUSSIAN_FOURIER_INTEGRALS : thm := BPOC.GAUSSIAN_FOURIER_INTEGRALS
def GAUSSIAN_FOURIER_TRANSFORM : thm := BPOC.GAUSSIAN_FOURIER_TRANSFORM
def GAUSSIAN_SHIFT_INTEGRALS : thm := BPOC.GAUSSIAN_SHIFT_INTEGRALS
def GAUSSIAN_DECAY : thm := BPOC.GAUSSIAN_DECAY
def GAUSSIAN_MOMENT_DECAY : thm := BPOC.GAUSSIAN_MOMENT_DECAY
def THETA_INVERSION_EVEN : thm := BPOC.THETA_INVERSION_EVEN
def THETA_INVERSION_ODD : thm := BPOC.THETA_INVERSION_ODD
def THETA_INVERSION : thm := BPOC.THETA_INVERSION

/-- `needs "Multivariate/poisson_summation.ml"`: importing this module has
    built every bundle; this is a no-op kept for symmetry with the other
    wiring files. -/
def ensurePoissonSummation : IO Unit := pure ()

end SessionMultiLib.PoissonSummation

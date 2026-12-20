/- ---------------------------------------------------------------------- -/
/- Session wiring for Multivariate/zeta_functional_equation.ml.           -/
/- ---------------------------------------------------------------------- -/
/- File: SessionMultiLib/ZetaFunctionalEquation.lean

  The session half of the zeta_functional_equation.ml translation: it
  supplies HolMultiLib.ZetaFunctionalEquation's dependencies and exports
  every theorem by name.  Importing this module is
  `needs "Multivariate/zeta_functional_equation.ml"`: its own `needs` are its
  imports, and each bundle is built by `initialize` when the module is
  loaded, in file order.
-/

import SessionMultiLib.Zeta
import SessionMultiLib.Mellin
import SessionMultiLib.PoissonSummation
import HolMultiLib.ZetaFunctionalEquation

open HolCore HolCore.Kernel

namespace SessionMultiLib.ZetaFunctionalEquation

/- The theorem groups (names only; each group's names come from one file). -/

open SessionMultiLib.Paths in
def qpaths : HolMultiLib.ZetaFunctionalEquation.QPathsThms :=
  { CONNECTED_OPEN_DIFF_COUNTABLE }

open SessionMultiLib.Vectors in
def qvectors : HolMultiLib.ZetaFunctionalEquation.QVectorsThms :=
  { VSUM_INJECTION, VSUM_SWAP_NUMSEG }

open SessionMultiLib.Topology in
def qtopology : HolMultiLib.ZetaFunctionalEquation.QTopologyThms :=
  { SERIES_VSUM_FINITE }

def deps : HolMultiLib.ZetaFunctionalEquation.ZetaFunctionalEquationDeps where
  zt := SessionMultiLib.Zeta.deps
  zta := SessionMultiLib.Zeta.BZTA
  ztb := SessionMultiLib.Zeta.BZTB
  ztc := SessionMultiLib.Zeta.BZTC
  ztd := SessionMultiLib.Zeta.BZTD
  zte := SessionMultiLib.Zeta.BZTE
  ztf := SessionMultiLib.Zeta.BZTF
  mn := SessionMultiLib.Mellin.deps
  mna := SessionMultiLib.Mellin.BMNA
  mnb := SessionMultiLib.Mellin.BMNB
  mnc := SessionMultiLib.Mellin.BMNC
  mnd := SessionMultiLib.Mellin.BMND
  mne := SessionMultiLib.Mellin.BMNE
  mnf := SessionMultiLib.Mellin.BMNF
  mng := SessionMultiLib.Mellin.BMNG
  po := SessionMultiLib.PoissonSummation.deps
  poa := SessionMultiLib.PoissonSummation.BPOA
  pob := SessionMultiLib.PoissonSummation.BPOB
  poc := SessionMultiLib.PoissonSummation.BPOC
  qpaths := qpaths
  qvectors := qvectors
  qtopology := qtopology

private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in zeta_functional_equation.ml order. -/

initialize BZFA : HolMultiLib.ZetaFunctionalEquation.ZFA ←
  ioB "setupZFA" (HolMultiLib.ZetaFunctionalEquation.setupZFA deps).run

-- ZFA
def HECKE_FUNCTIONAL_EQUATION : thm := BZFA.HECKE_FUNCTIONAL_EQUATION
def SERIES_RESIDUE_REFLECTION : thm := BZFA.SERIES_RESIDUE_REFLECTION
def REAL_SUMMABLE_QUADRATIC_EXPONENTS : thm := BZFA.REAL_SUMMABLE_QUADRATIC_EXPONENTS
def SUMMABLE_QUADRATIC_EXP_SERIES : thm := BZFA.SUMMABLE_QUADRATIC_EXP_SERIES
def QUADRATIC_EXPONENT_CPOW : thm := BZFA.QUADRATIC_EXPONENT_CPOW

initialize BZFB : HolMultiLib.ZetaFunctionalEquation.ZFB ←
  ioB "setupZFB" (HolMultiLib.ZetaFunctionalEquation.setupZFB deps BZFA).run

-- ZFB
def THETA_PAIR_FUNCTIONAL_EQUATION : thm := BZFB.THETA_PAIR_FUNCTIONAL_EQUATION
def PERIODIC_COSINE_TRANSFORM : thm := BZFB.PERIODIC_COSINE_TRANSFORM
def PERIODIC_SINE_TRANSFORM : thm := BZFB.PERIODIC_SINE_TRANSFORM
def ODD_PERIODIC_VSUM_ZERO : thm := BZFB.ODD_PERIODIC_VSUM_ZERO
def PERIODIC_SINE_TRANSFORM_ODD : thm := BZFB.PERIODIC_SINE_TRANSFORM_ODD
def EVEN_PERIODIC_SINE_SUM : thm := BZFB.EVEN_PERIODIC_SINE_SUM
def ODD_PERIODIC_COSINE_SUM : thm := BZFB.ODD_PERIODIC_COSINE_SUM
def THETA_INVERSION_EVEN_RESIDUE : thm := BZFB.THETA_INVERSION_EVEN_RESIDUE

initialize BZFC : HolMultiLib.ZetaFunctionalEquation.ZFC ←
  ioB "setupZFC" (HolMultiLib.ZetaFunctionalEquation.setupZFC deps BZFA BZFB).run

-- ZFC
def PERIODIC_THETA_EVEN : thm := BZFC.PERIODIC_THETA_EVEN
def DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN : thm := BZFC.DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_EVEN

initialize BZFD : HolMultiLib.ZetaFunctionalEquation.ZFD ←
  ioB "setupZFD" (HolMultiLib.ZetaFunctionalEquation.setupZFD deps BZFC).run

-- ZFD
def RIEMANN_ZETA_FUNCTIONAL_EQUATION : thm := BZFD.RIEMANN_ZETA_FUNCTIONAL_EQUATION
def RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT : thm := BZFD.RIEMANN_ZETA_FUNCTIONAL_EQUATION_ALT
def RIEMANN_ZETA_REFLECT_EQ_0 : thm := BZFD.RIEMANN_ZETA_REFLECT_EQ_0
def RIEMANN_ZETA_EQ_0_RE_NEG : thm := BZFD.RIEMANN_ZETA_EQ_0_RE_NEG

initialize BZFE : HolMultiLib.ZetaFunctionalEquation.ZFE ←
  ioB "setupZFE" (HolMultiLib.ZetaFunctionalEquation.setupZFE deps BZFA BZFB).run

-- ZFE
def THETA_INVERSION_ODD_RESIDUE : thm := BZFE.THETA_INVERSION_ODD_RESIDUE
def PERIODIC_THETA_ODD : thm := BZFE.PERIODIC_THETA_ODD

initialize BZFF : HolMultiLib.ZetaFunctionalEquation.ZFF ←
  ioB "setupZFF" (HolMultiLib.ZetaFunctionalEquation.setupZFF deps BZFB BZFE).run

-- ZFF
def DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_ODD : thm := BZFF.DIRICHLET_LFUNCTION_FUNCTIONAL_EQUATION_ODD
def VSUM_ANTISYMMETRIC_ZERO : thm := BZFF.VSUM_ANTISYMMETRIC_ZERO
def DIRICHLET_LFUNCTION_NEG_ODD : thm := BZFF.DIRICHLET_LFUNCTION_NEG_ODD
def DIRICHLET_LFUNCTION_NEG_EVEN : thm := BZFF.DIRICHLET_LFUNCTION_NEG_EVEN
def DIRICHLET_LFUNCTION_0_EVEN : thm := BZFF.DIRICHLET_LFUNCTION_0_EVEN

initialize BZFG : HolMultiLib.ZetaFunctionalEquation.ZFG ←
  ioB "setupZFG" (HolMultiLib.ZetaFunctionalEquation.setupZFG deps BZFD).run

-- ZFG
def RIEMANN_ZETA_EVEN : thm := BZFG.RIEMANN_ZETA_EVEN
def REAL_SUMS_ZETA_EVEN : thm := BZFG.REAL_SUMS_ZETA_EVEN
def RIEMANN_ZETA_2 : thm := BZFG.RIEMANN_ZETA_2
def RIEMANN_ZETA_4 : thm := BZFG.RIEMANN_ZETA_4

initialize BZFH : HolMultiLib.ZetaFunctionalEquation.ZFH ←
  ioB "setupZFH" (HolMultiLib.ZetaFunctionalEquation.setupZFH deps BZFD BZFG).run

-- ZFH
def riemann_xi : thm := BZFH.riemann_xi
def RIEMANN_XI_RE_POS : thm := BZFH.RIEMANN_XI_RE_POS
def HOLOMORPHIC_ON_RIEMANN_XI_RE_POS : thm := BZFH.HOLOMORPHIC_ON_RIEMANN_XI_RE_POS
def RIEMANN_XI : thm := BZFH.RIEMANN_XI
def RIEMANN_XI_REFLECT : thm := BZFH.RIEMANN_XI_REFLECT
def HOLOMORPHIC_ON_RIEMANN_XI : thm := BZFH.HOLOMORPHIC_ON_RIEMANN_XI
def RIEMANN_XI_1 : thm := BZFH.RIEMANN_XI_1
def RIEMANN_XI_0 : thm := BZFH.RIEMANN_XI_0
def CNJ_RIEMANN_XI : thm := BZFH.CNJ_RIEMANN_XI
def REAL_RIEMANN_XI : thm := BZFH.REAL_RIEMANN_XI
def REAL_RIEMANN_XI_CRITICAL_LINE : thm := BZFH.REAL_RIEMANN_XI_CRITICAL_LINE
def RIEMANN_ZETA_EVEN_ALT : thm := BZFH.RIEMANN_ZETA_EVEN_ALT

/-- `needs "Multivariate/zeta_functional_equation.ml"`: importing this module
    has built every bundle; this is a no-op kept for symmetry with the other
    wiring files. -/
def ensureZetaFunctionalEquation : IO Unit := pure ()

end SessionMultiLib.ZetaFunctionalEquation

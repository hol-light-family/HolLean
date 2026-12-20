/- ---------------------------------------------------------------------- -/
/- Session wiring for Multivariate/qseries.ml.                        -/
/- ---------------------------------------------------------------------- -/
/- File: SessionMultiLib/QSeries.lean

  The session half of the qseries.ml translation: it supplies
  HolMultiLib.QSeries's dependencies and exports every theorem by name.
  Importing this module is `needs "Multivariate/qseries.ml"`: its own
  `needs` are its imports, and each bundle is built by `initialize` when the
  module is loaded, in file order.
-/

import SessionLibrary.Multiplicative
import SessionMultiLib.Gamma
import SessionMultiLib.FamilySums
import HolMultiLib.QSeries

open HolCore HolCore.Kernel

namespace SessionMultiLib.QSeries

/- The theorem groups (names only; each group's names come from one file). -/

open SessionMultiLib.Misc in
def qmisc : HolMultiLib.QSeries.QMiscThms :=
  { FROM_INTER_NUMSEG_GEN }

open Session in
def qsession : HolMultiLib.QSeries.QSessionThms :=
  { EQ_MULT_LCANCEL, FST, int_add_th, LE_MULT_LCANCEL, LE_MULT_RCANCEL, REAL_OF_NUM_SUM }

open SessionLibrary.Multiplicative in
def qmult : HolMultiLib.QSeries.QMultThms :=
  { DIVISORSUM_MOBIUS, PHI_DIVISORSUM, REAL_ABS_MOBIUS, REAL_OF_NUM_DIVISOR_SUM }

open SessionLibrary.Prime in
def qprime : HolMultiLib.QSeries.QPrimeThms :=
  { FINITE_DIVISORS }

open SessionLibrary.Pocklington in
def qpock : HolMultiLib.QSeries.QPocklingtonThms :=
  { PHI_LIMIT }

open SessionMultiLib.Topology in
def qtop : HolMultiLib.QSeries.QTopThms :=
  { SERIES_NEG, SUMMABLE_CMUL, SUMS_SUMMABLE, TENDSTO_LIM }

def deps : HolMultiLib.QSeries.QSeriesDeps where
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
  fs := SessionMultiLib.FamilySums.deps
  fsa := SessionMultiLib.FamilySums.BFSA
  fsb := SessionMultiLib.FamilySums.BFSB
  fsc := SessionMultiLib.FamilySums.BFSC
  fsd := SessionMultiLib.FamilySums.BFSD
  fse := SessionMultiLib.FamilySums.BFSE
  fsf := SessionMultiLib.FamilySums.BFSF
  fsg := SessionMultiLib.FamilySums.BFSG
  fsh := SessionMultiLib.FamilySums.BFSH
  qmisc := qmisc
  qsession := qsession
  qmult := qmult
  qprime := qprime
  qpock := qpock
  qtop := qtop

private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in qseries.ml order. -/

initialize BQSA : HolMultiLib.QSeries.QSA ←
  ioB "setupQSA" (HolMultiLib.QSeries.setupQSA deps).run

-- QSA
def CSIN_PRODUCT_UNIFORM : thm := BQSA.CSIN_PRODUCT_UNIFORM
def HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG : thm := BQSA.HAS_COMPLEX_DERIVATIVE_CPRODUCT_LOG
def CCOT_PARTIAL_FRACTIONS : thm := BQSA.CCOT_PARTIAL_FRACTIONS
def CSIN_PI_EQ_0 : thm := BQSA.CSIN_PI_EQ_0
def OPEN_COMPLEX_NONINTEGERS : thm := BQSA.OPEN_COMPLEX_NONINTEGERS
def CCOT_PI_PARTIAL_FRACTIONS : thm := BQSA.CCOT_PI_PARTIAL_FRACTIONS
def CCOT_PI_CEXP : thm := BQSA.CCOT_PI_CEXP
def NORM_CEXP_2PII_LT_1 : thm := BQSA.NORM_CEXP_2PII_LT_1
def NORM_CEXP_2PII : thm := BQSA.NORM_CEXP_2PII
def CCOT_PI_UPPER_HALFPLANE : thm := BQSA.CCOT_PI_UPPER_HALFPLANE
def CCOT_PI_UPPER_HALFPLANE_SERIES : thm := BQSA.CCOT_PI_UPPER_HALFPLANE_SERIES

initialize BQSB : HolMultiLib.QSeries.QSB ←
  ioB "setupQSB" (HolMultiLib.QSeries.setupQSB deps BQSA).run

-- QSB
def SUMMABLE_POW_MUL_GP : thm := BQSB.SUMMABLE_POW_MUL_GP
def HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP : thm := BQSB.HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_GP
def HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP : thm := BQSB.HAS_COMPLEX_DERIVATIVE_INFSUM_POW_MUL_CEXP
def NORM_INV_POW_SHIFT_LE : thm := BQSB.NORM_INV_POW_SHIFT_LE
def NORM_INV_POW_SHIFT_PAIR_LE : thm := BQSB.NORM_INV_POW_SHIFT_PAIR_LE
def SUMMABLE_INV_POW_SHIFT_PAIR : thm := BQSB.SUMMABLE_INV_POW_SHIFT_PAIR
def SUMMABLE_NORM_INV_POW_SHIFT : thm := BQSB.SUMMABLE_NORM_INV_POW_SHIFT

initialize BQSC : HolMultiLib.QSeries.QSC ←
  ioB "setupQSC" (HolMultiLib.QSeries.setupQSC deps BQSA BQSB).run

-- QSC
def HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT : thm := BQSC.HAS_COMPLEX_DERIVATIVE_INFSUM_INV_POW_SHIFT
def LIPSCHITZ_FORMULA : thm := BQSC.LIPSCHITZ_FORMULA

initialize BQSD : HolMultiLib.QSeries.QSD ←
  ioB "setupQSD" (HolMultiLib.QSeries.setupQSD deps BQSA BQSB BQSC).run

-- QSD
def INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS : thm := BQSD.INV_CSIN_PI_POW_2_PARTIAL_FRACTIONS
def CCOT_PI_SYMMETRIC_SUMS : thm := BQSD.CCOT_PI_SYMMETRIC_SUMS
def FAMILY_SUMMABLE_INV_POW_SHIFT : thm := BQSD.FAMILY_SUMMABLE_INV_POW_SHIFT
def INV_CSIN_PI_POW_2_FAMILY_SUMS : thm := BQSD.INV_CSIN_PI_POW_2_FAMILY_SUMS
def LIPSCHITZ_FORMULA_FAMILY_SUMS : thm := BQSD.LIPSCHITZ_FORMULA_FAMILY_SUMS
def FAMILY_SUMS_INV_POW_SHIFT_NEG : thm := BQSD.FAMILY_SUMS_INV_POW_SHIFT_NEG
def SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE : thm := BQSD.SYMMETRIC_SUMS_INV_SHIFT_TELESCOPE
def SYMMETRIC_SUMS_INV_POW_2_SHIFT_CORRECTED : thm := BQSD.SYMMETRIC_SUMS_INV_POW_2_SHIFT_CORRECTED
def CCOT_PI_SYMMETRIC_SUMS_LINEAR : thm := BQSD.CCOT_PI_SYMMETRIC_SUMS_LINEAR
def FAMILY_SUMMABLE_INV_POW_LINEAR : thm := BQSD.FAMILY_SUMMABLE_INV_POW_LINEAR

initialize BQSE : HolMultiLib.QSeries.QSE ←
  ioB "setupQSE" (HolMultiLib.QSeries.setupQSE deps BQSB BQSD).run

-- QSE
def FAMILY_SUM_INV_POW_LINEAR_INVERSION : thm := BQSE.FAMILY_SUM_INV_POW_LINEAR_INVERSION
def LAMBERT_FAMILY_SUMMABLE : thm := BQSE.LAMBERT_FAMILY_SUMMABLE
def LAMBERT_SERIES_SUMS : thm := BQSE.LAMBERT_SERIES_SUMS
def LAMBERT_SERIES_DIVISORS : thm := BQSE.LAMBERT_SERIES_DIVISORS
def LAMBERT_SERIES_POWERS : thm := BQSE.LAMBERT_SERIES_POWERS
def SUMMABLE_NORM_POW_MUL_GP : thm := BQSE.SUMMABLE_NORM_POW_MUL_GP
def LAMBERT_SERIES_DIVISOR_SUM : thm := BQSE.LAMBERT_SERIES_DIVISOR_SUM
def SUMMABLE_DIVISOR_SUM_MUL_POW : thm := BQSE.SUMMABLE_DIVISOR_SUM_MUL_POW
def LAMBERT_SERIES_DIVISOR_SUM_POWERS : thm := BQSE.LAMBERT_SERIES_DIVISOR_SUM_POWERS
def LAMBERT_SERIES_SUMS_EQ : thm := BQSE.LAMBERT_SERIES_SUMS_EQ

initialize BQSF : HolMultiLib.QSeries.QSF ←
  ioB "setupQSF" (HolMultiLib.QSeries.setupQSF deps BQSE).run

-- QSF
def LAMBERT_SERIES_MOBIUS : thm := BQSF.LAMBERT_SERIES_MOBIUS
def SUMS_NUM_MUL_GP : thm := BQSF.SUMS_NUM_MUL_GP
def LAMBERT_SERIES_PHI : thm := BQSF.LAMBERT_SERIES_PHI
def LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS : thm := BQSF.LAMBERT_SERIES_DIRICHLET_CONVOLUTION_SUMS
def LAMBERT_SERIES_DIRICHLET_CONVOLUTION : thm := BQSF.LAMBERT_SERIES_DIRICHLET_CONVOLUTION

initialize BQSG : HolMultiLib.QSeries.QSG ←
  ioB "setupQSG" (HolMultiLib.QSeries.setupQSG deps BQSE).run

-- QSG
def NORM_CPRODUCT_LE_EXP : thm := BQSG.NORM_CPRODUCT_LE_EXP
def SUMMABLE_NORM_CLOG : thm := BQSG.SUMMABLE_NORM_CLOG
def LIM_CPRODUCT_ABSCONV : thm := BQSG.LIM_CPRODUCT_ABSCONV
def CPRODUCT_ABSCONV_IMP_CONV : thm := BQSG.CPRODUCT_ABSCONV_IMP_CONV
def euler_function : thm := BQSG.euler_function
def EULER_FUNCTION_PRODUCT : thm := BQSG.EULER_FUNCTION_PRODUCT
def EULER_FUNCTION_CEXP : thm := BQSG.EULER_FUNCTION_CEXP
def EULER_FUNCTION_NONZERO : thm := BQSG.EULER_FUNCTION_NONZERO
def EULER_FUNCTION_0 : thm := BQSG.EULER_FUNCTION_0
def CNJ_EULER_FUNCTION : thm := BQSG.CNJ_EULER_FUNCTION
def REAL_EULER_FUNCTION : thm := BQSG.REAL_EULER_FUNCTION
def EULER_FUNCTION_POS : thm := BQSG.EULER_FUNCTION_POS
def NORM_EULER_FUNCTION_LE : thm := BQSG.NORM_EULER_FUNCTION_LE
def EULER_FUNCTION_LOG_SERIES : thm := BQSG.EULER_FUNCTION_LOG_SERIES
def HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION : thm := BQSG.HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION
def COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION : thm := BQSG.COMPLEX_DIFFERENTIABLE_AT_EULER_FUNCTION
def HOLOMORPHIC_ON_EULER_FUNCTION : thm := BQSG.HOLOMORPHIC_ON_EULER_FUNCTION
def CONTINUOUS_AT_EULER_FUNCTION : thm := BQSG.CONTINUOUS_AT_EULER_FUNCTION
def CONTINUOUS_ON_EULER_FUNCTION : thm := BQSG.CONTINUOUS_ON_EULER_FUNCTION
def LIM_EULER_FUNCTION_AT_ZERO : thm := BQSG.LIM_EULER_FUNCTION_AT_ZERO
def COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM : thm := BQSG.COMPLEX_DERIVATIVE_EULER_FUNCTION_DIVISOR_SUM
def HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO : thm := BQSG.HAS_COMPLEX_DERIVATIVE_EULER_FUNCTION_AT_ZERO

/-- `needs "Multivariate/qseries.ml"`: importing this module has built every
    bundle; this is a no-op kept for symmetry with the other wiring files. -/
def ensureQSeries : IO Unit := pure ()

end SessionMultiLib.QSeries

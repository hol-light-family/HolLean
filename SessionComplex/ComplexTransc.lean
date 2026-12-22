/- ---------------------------------------------------------------------- -/
/- Session wiring for Complex/complex_transc.ml                             . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionComplex/ComplexTransc.lean

  The session half of the complex_transc.ml translation: it supplies HolComplex.ComplexTransc's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Complex/complex_transc.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolComplex.ComplexTransc
import SessionLibrary.Analysis
import SessionLibrary.Transc
import SessionLibrary.Floor
import SessionComplex.ComplexNumbers

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionComplex.ComplexTransc

/-- The core theorems complex_transc.ml uses. -/
def core1 : HolComplex.ComplexTransc.CoreThms1 where
  ARITH := Session.ARITH
  CIRCLE_SINCOS := SessionLibrary.Transc.«CIRCLE_SINCOS»
  COMPLEX := SessionComplex.ComplexNumbers.«COMPLEX»
  COMPLEX_ABS_NORM := SessionComplex.ComplexNumbers.«COMPLEX_ABS_NORM»
  COMPLEX_ADD_LDISTRIB := SessionComplex.ComplexNumbers.«COMPLEX_ADD_LDISTRIB»
  COMPLEX_ADD_LINV := SessionComplex.ComplexNumbers.«COMPLEX_ADD_LINV»
  COMPLEX_ADD_RDISTRIB := SessionComplex.ComplexNumbers.«COMPLEX_ADD_RDISTRIB»
  COMPLEX_ADD_RINV := SessionComplex.ComplexNumbers.«COMPLEX_ADD_RINV»
  COMPLEX_DIV_LMUL := SessionComplex.ComplexNumbers.«COMPLEX_DIV_LMUL»
  COMPLEX_ENTIRE := SessionComplex.ComplexNumbers.«COMPLEX_ENTIRE»
  COMPLEX_EQ := SessionComplex.ComplexNumbers.«COMPLEX_EQ»
  COMPLEX_MUL_AC := SessionComplex.ComplexNumbers.«COMPLEX_MUL_AC»
  COMPLEX_MUL_ASSOC := SessionComplex.ComplexNumbers.«COMPLEX_MUL_ASSOC»
  COMPLEX_MUL_LID := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LID»
  COMPLEX_MUL_LINV_UNIQ := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LINV_UNIQ»
  COMPLEX_MUL_LNEG := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LNEG»
  COMPLEX_MUL_LZERO := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LZERO»
  COMPLEX_MUL_RNEG := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RNEG»
  COMPLEX_NEG_NEG := SessionComplex.ComplexNumbers.«COMPLEX_NEG_NEG»
  COMPLEX_NORM_CX := SessionComplex.ComplexNumbers.«COMPLEX_NORM_CX»
  COMPLEX_NORM_DIV := SessionComplex.ComplexNumbers.«COMPLEX_NORM_DIV»
  COMPLEX_NORM_NZ := SessionComplex.ComplexNumbers.«COMPLEX_NORM_NZ»
  COMPLEX_NORM_ZERO := SessionComplex.ComplexNumbers.«COMPLEX_NORM_ZERO»
  COMPLEX_POW_2 := SessionComplex.ComplexNumbers.«COMPLEX_POW_2»
  COMPLEX_POW_II_2 := SessionComplex.ComplexNumbers.«COMPLEX_POW_II_2»
  COS_0 := SessionLibrary.Transc.«COS_0»
  COS_ADD := SessionLibrary.Transc.«COS_ADD»
  COS_DOUBLE := SessionLibrary.Transc.«COS_DOUBLE»
  COS_NEG := SessionLibrary.Transc.«COS_NEG»
  COS_NPI := SessionLibrary.Transc.«COS_NPI»
  CX_ADD := SessionComplex.ComplexNumbers.«CX_ADD»
  CX_DEF := SessionComplex.ComplexNumbers.«CX_DEF»
  CX_INJ := SessionComplex.ComplexNumbers.«CX_INJ»
  CX_MUL := SessionComplex.ComplexNumbers.«CX_MUL»
  FLOOR_FRAC := SessionLibrary.Floor.«FLOOR_FRAC»
  FRAC_FLOOR := SessionLibrary.Floor.«FRAC_FLOOR»
  IM := SessionComplex.ComplexNumbers.«IM»
  MONO_EXISTS := Session.MONO_EXISTS
  MULT_SYM := Session.MULT_SYM
  PI_POS := SessionLibrary.Transc.«PI_POS»
  POW_2_SQRT_ABS := Session.POW_2_SQRT_ABS
  RE := SessionComplex.ComplexNumbers.«RE»
  REAL_ABS_INV := Session.REAL_ABS_INV
  REAL_ABS_MUL := Session.REAL_ABS_MUL
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_ZERO := Session.REAL_ABS_ZERO
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ADD_SUB := Session.REAL_ADD_SUB
  REAL_DIFFSQ := Session.REAL_DIFFSQ
  REAL_DIV_LMUL := Session.REAL_DIV_LMUL
  REAL_DIV_REFL := Session.REAL_DIV_REFL
  REAL_ENTIRE := Session.REAL_ENTIRE
  REAL_EXP_0 := SessionLibrary.Transc.«REAL_EXP_0»
  REAL_EXP_ADD := SessionLibrary.Transc.«REAL_EXP_ADD»
  REAL_EXP_LN := SessionLibrary.Transc.«REAL_EXP_LN»
  REAL_EXP_NZ := SessionLibrary.Transc.«REAL_EXP_NZ»
  REAL_LE_ADD := Session.REAL_LE_ADD
  REAL_LE_ADDL := Session.REAL_LE_ADDL
  REAL_LE_ADDR := Session.REAL_LE_ADDR
  REAL_LE_DIV := Session.REAL_LE_DIV
  REAL_LE_LMUL_EQ := Session.REAL_LE_LMUL_EQ
  REAL_LE_SQUARE := SessionLibrary.Analysis.«REAL_LE_SQUARE»
  REAL_LT_IMP_NZ := SessionLibrary.Analysis.«REAL_LT_IMP_NZ»
  REAL_LT_LMUL_EQ := SessionLibrary.Analysis.«REAL_LT_LMUL_EQ»
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_MUL_2 := Session.REAL_MUL_2
  REAL_MUL_AC := Session.REAL_MUL_AC
  REAL_MUL_ASSOC := Session.REAL_MUL_ASSOC
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LNEG := Session.REAL_MUL_LNEG
  REAL_MUL_LZERO := SessionLibrary.Analysis.«REAL_MUL_LZERO»
  REAL_MUL_RID := SessionLibrary.Analysis.«REAL_MUL_RID»
  REAL_MUL_RNEG := Session.REAL_MUL_RNEG
  REAL_MUL_RZERO := SessionLibrary.Analysis.«REAL_MUL_RZERO»
  REAL_NEG_0 := SessionLibrary.Analysis.«REAL_NEG_0»
  REAL_NEG_EQ := SessionLibrary.Analysis.«REAL_NEG_EQ»
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_SUC := Session.REAL_OF_NUM_SUC
  REAL_POS := SessionLibrary.Analysis.«REAL_POS»
  REAL_POW2_ABS := Session.REAL_POW2_ABS
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_DIV := Session.REAL_POW_DIV
  REAL_POW_EQ_0 := Session.REAL_POW_EQ_0
  REAL_POW_MUL := Session.REAL_POW_MUL
  REAL_POW_ONE := Session.REAL_POW_ONE
  REAL_POW_POW := Session.REAL_POW_POW
  REAL_SUB_LDISTRIB := SessionLibrary.Analysis.«REAL_SUB_LDISTRIB»
  REAL_SUB_LZERO := SessionLibrary.Analysis.«REAL_SUB_LZERO»
  REAL_SUB_RDISTRIB := SessionLibrary.Analysis.«REAL_SUB_RDISTRIB»
  REAL_SUB_REFL := SessionLibrary.Analysis.«REAL_SUB_REFL»
  REAL_SUB_RNEG := SessionLibrary.Analysis.«REAL_SUB_RNEG»
  REAL_SUB_RZERO := SessionLibrary.Analysis.«REAL_SUB_RZERO»
  SIN_0 := SessionLibrary.Transc.«SIN_0»
  SIN_ADD := SessionLibrary.Transc.«SIN_ADD»
  SIN_CIRCLE := SessionLibrary.Transc.«SIN_CIRCLE»
  SIN_DOUBLE := SessionLibrary.Transc.«SIN_DOUBLE»
  SIN_NEG := SessionLibrary.Transc.«SIN_NEG»
  SIN_NPI := SessionLibrary.Transc.«SIN_NPI»
  SQRT_MONO_LE := Session.SQRT_MONO_LE
  SQRT_MUL := Session.SQRT_MUL
  SQRT_POW_2 := Session.SQRT_POW_2
  complex_add := SessionComplex.ComplexNumbers.«complex_add»
  complex_div := SessionComplex.ComplexNumbers.«complex_div»
  complex_inv := SessionComplex.ComplexNumbers.«complex_inv»
  complex_mul := SessionComplex.ComplexNumbers.«complex_mul»
  complex_neg := SessionComplex.ComplexNumbers.«complex_neg»
  complex_norm := SessionComplex.ComplexNumbers.«complex_norm»
  complex_pow := SessionComplex.ComplexNumbers.«complex_pow»
  complex_sub := SessionComplex.ComplexNumbers.«complex_sub»
  ii := SessionComplex.ComplexNumbers.«ii»
  integer := Session.integer
  real_div := Session.real_div
  real_sub := Session.real_sub

/-- What complex_transc.ml uses from Session. -/
def deps : HolComplex.ComplexTransc.ComplexTranscDeps where
  new_definition s := do ExceptT.mk (Session.new_definition (← HolLight.q s))
  define s := do ExceptT.mk (Session.define (← HolLight.q s))
  ARITH_RULE t := ExceptT.mk (Session.ARITH_RULE t)
  ARITH_TAC := Session.ARITH_TAC
  ASM_ARITH_TAC := Session.ASM_ARITH_TAC
  MESON ths t := ExceptT.mk (Session.MESON ths t)
  MESON_TAC := Session.MESON_TAC
  ASM_MESON_TAC := Session.ASM_MESON_TAC
  METIS_TAC := Session.METIS_TAC
  ASM_METIS_TAC := Session.ASM_METIS_TAC
  SET_RULE t := ExceptT.mk (Session.SET_RULE t)
  SET_TAC := Session.SET_TAC
  TAUT t := ExceptT.mk (Session.TAUT t)
  INDUCT_TAC := Session.INDUCT_TAC
  INT_ARITH t := ExceptT.mk (Session.INT_ARITH t)
  INT_ARITH_TAC := Session.INT_ARITH_TAC
  ASM_INT_ARITH_TAC := Session.ASM_INT_ARITH_TAC
  INTEGER_RULE t := ExceptT.mk (Session.INTEGER_RULE t)
  INTEGER_TAC := Session.INTEGER_TAC
  NUMBER_RULE := Session.NUMBER_RULE
  NUM_REDUCE_CONV := Session.NUM_REDUCE_CONV
  INT_REDUCE_CONV := Session.INT_REDUCE_CONV
  INT_RED_CONV := Session.INT_RED_CONV
  INT_REM_DOWN_CONV := Session.INT_REM_DOWN_CONV
  HAS_SIZE_CONV := Session.HAS_SIZE_CONV
  let_CONV := Session.let_CONV
  num_CONV := Session.num_CONV
  mk_numeral := Session.mk_numeral
  LET_TAC := Session.LET_TAC
  basic_ss := Session.basic_ss
  NUM_SUB_CONV := Session.NUM_SUB_CONV
  NUM_EQ_CONV := Session.NUM_EQ_CONV
  NUM_DIV_CONV := Session.NUM_DIV_CONV
  EXP_MOD_CONV := Session.EXP_MOD_CONV
  EXPAND_CASES_CONV := Session.EXPAND_CASES_CONV
  unparse_as_infix := HolCore.Printer.unparse_as_infix
  remove_interface := Session.remove_interface
  REAL_ARITH t := ExceptT.mk (Session.REAL_ARITH3 t)
  REAL_ARITH_TAC := Session.REAL_ARITH_TAC2
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  COMPLEX_RING := SessionComplex.ComplexNumbers.COMPLEX_RING
  COMPLEX_FIELD := SessionComplex.ComplexNumbers.COMPLEX_FIELD
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in complex_transc.ml order. -/
initialize BCTTrig : HolComplex.ComplexTransc.CTTrig ←
  ioB "setupCTTrig" (HolComplex.ComplexTransc.setupCTTrig deps).run
initialize BCTLog : HolComplex.ComplexTransc.CTLog ←
  ioB "setupCTLog" (HolComplex.ComplexTransc.setupCTLog deps BCTTrig).run

-- CTTrig
def csqrt : thm := BCTTrig.csqrt
def COMPLEX_NORM_GE_RE_IM : thm := BCTTrig.COMPLEX_NORM_GE_RE_IM
def CSQRT : thm := BCTTrig.CSQRT
def cexp : thm := BCTTrig.cexp
def CX_CEXP : thm := BCTTrig.CX_CEXP
def CEXP_0 : thm := BCTTrig.CEXP_0
def CEXP_ADD : thm := BCTTrig.CEXP_ADD
def CEXP_MUL : thm := BCTTrig.CEXP_MUL
def CEXP_NONZERO : thm := BCTTrig.CEXP_NONZERO
def CEXP_NEG_LMUL : thm := BCTTrig.CEXP_NEG_LMUL
def CEXP_NEG_RMUL : thm := BCTTrig.CEXP_NEG_RMUL
def CEXP_NEG : thm := BCTTrig.CEXP_NEG
def CEXP_SUB : thm := BCTTrig.CEXP_SUB
def ccos : thm := BCTTrig.ccos
def csin : thm := BCTTrig.csin
def CX_CSIN : thm := BCTTrig.CX_CSIN
def CX_CCOS : thm := BCTTrig.CX_CCOS
def CSIN_0 : thm := BCTTrig.CSIN_0
def CCOS_0 : thm := BCTTrig.CCOS_0
def CSIN_CIRCLE : thm := BCTTrig.CSIN_CIRCLE
def CSIN_ADD : thm := BCTTrig.CSIN_ADD
def CCOS_ADD : thm := BCTTrig.CCOS_ADD
def CSIN_NEG : thm := BCTTrig.CSIN_NEG
def CCOS_NEG : thm := BCTTrig.CCOS_NEG
def CSIN_DOUBLE : thm := BCTTrig.CSIN_DOUBLE
def CCOS_DOUBLE : thm := BCTTrig.CCOS_DOUBLE

-- CTLog
def CEXP_EULER : thm := BCTLog.CEXP_EULER
def DEMOIVRE : thm := BCTLog.DEMOIVRE
def EXISTS_COMPLEX : thm := BCTLog.EXISTS_COMPLEX
def COMPLEX_UNIMODULAR_POLAR : thm := BCTLog.COMPLEX_UNIMODULAR_POLAR
def SIN_INTEGER_2PI : thm := BCTLog.SIN_INTEGER_2PI
def COS_INTEGER_2PI : thm := BCTLog.COS_INTEGER_2PI
def SINCOS_PRINCIPAL_VALUE : thm := BCTLog.SINCOS_PRINCIPAL_VALUE
def clog : thm := BCTLog.clog
def CLOG_WORKS : thm := BCTLog.CLOG_WORKS
def CEXP_CLOG : thm := BCTLog.CEXP_CLOG
def unwinding : thm := BCTLog.unwinding
def COMPLEX_II_NZ : thm := BCTLog.COMPLEX_II_NZ
def UNWINDING_2PI : thm := BCTLog.UNWINDING_2PI
def CLOG_MUL : thm := BCTLog.CLOG_MUL

/-- `needs "Complex/complex_transc.ml"`: already done by importing this module. -/
def ensureComplexTransc : IO Unit := pure ()

end SessionComplex.ComplexTransc

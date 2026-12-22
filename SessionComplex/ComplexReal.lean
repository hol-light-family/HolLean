/- ---------------------------------------------------------------------- -/
/- Session wiring for Complex/complex_real.ml                               . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionComplex/ComplexReal.lean

  The session half of the complex_real.ml translation: it supplies HolComplex.ComplexReal's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Complex/complex_real.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolComplex.ComplexReal
import SessionLibrary.Analysis
import SessionLibrary.Transc
import SessionComplex.ComplexNumbers
import SessionLibrary.Floor
import SessionComplex.ComplexTransc
import SessionComplex.CPoly
import SessionComplex.Fundamental
import SessionComplex.Quelim
import SessionComplex.ComplexGrobner

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionComplex.ComplexReal

/-- The core theorems complex_real.ml uses. -/
def core1 : HolComplex.ComplexReal.CoreThms1 where
  CX_ADD := SessionComplex.ComplexNumbers.«CX_ADD»
  CX_INJ := SessionComplex.ComplexNumbers.«CX_INJ»
  CX_MUL := SessionComplex.ComplexNumbers.«CX_MUL»
  CX_NEG := SessionComplex.ComplexNumbers.«CX_NEG»
  CX_POW := SessionComplex.ComplexNumbers.«CX_POW»
  CX_SUB := SessionComplex.ComplexNumbers.«CX_SUB»

/-- What complex_real.ml uses from Session. -/
def deps : HolComplex.ComplexReal.ComplexRealDeps where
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
  COMPLEX_ARITH := SessionComplex.ComplexGrobner.COMPLEX_ARITH
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in complex_real.ml order. -/
initialize BCReal : HolComplex.ComplexReal.CReal ←
  ioB "setupCReal" (HolComplex.ComplexReal.setupCReal deps).run

-- CReal
def GROBNER_REAL_ARITH : term → ExceptT String IO thm := BCReal.GROBNER_REAL_ARITH

/-- `needs "Complex/complex_real.ml"`: already done by importing this module. -/
def ensureComplexReal : IO Unit := pure ()

end SessionComplex.ComplexReal

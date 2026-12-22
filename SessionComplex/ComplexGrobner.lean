/- ---------------------------------------------------------------------- -/
/- Session wiring for Complex/complex_grobner.ml                            . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionComplex/ComplexGrobner.lean

  The session half of the complex_grobner.ml translation: it supplies HolComplex.ComplexGrobner's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Complex/complex_grobner.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolComplex.ComplexGrobner
import SessionLibrary.Analysis
import SessionLibrary.Transc
import SessionComplex.ComplexNumbers
import SessionLibrary.Floor
import SessionComplex.ComplexTransc
import SessionComplex.CPoly
import SessionComplex.Fundamental
import SessionComplex.Quelim

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionComplex.ComplexGrobner

/-- The core theorems complex_grobner.ml uses. -/
def core1 : HolComplex.ComplexGrobner.CoreThms1 where
  AND_FORALL_THM := Session.AND_FORALL_THM
  LEFT_AND_EXISTS_THM := Session.LEFT_AND_EXISTS_THM
  LEFT_AND_FORALL_THM := Session.LEFT_AND_FORALL_THM
  LEFT_OR_EXISTS_THM := Session.LEFT_OR_EXISTS_THM
  LEFT_OR_FORALL_THM := Session.LEFT_OR_FORALL_THM
  OR_EXISTS_THM := Session.OR_EXISTS_THM
  RIGHT_AND_EXISTS_THM := Session.RIGHT_AND_EXISTS_THM
  RIGHT_AND_FORALL_THM := Session.RIGHT_AND_FORALL_THM
  RIGHT_OR_EXISTS_THM := Session.RIGHT_OR_EXISTS_THM
  RIGHT_OR_FORALL_THM := Session.RIGHT_OR_FORALL_THM
  TRUTH := Session.TRUTH

/-- What complex_grobner.ml uses from Session. -/
def deps : HolComplex.ComplexGrobner.ComplexGrobnerDeps where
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
  prioritize_complex := SessionComplex.ComplexNumbers.prioritize_complex
  SIMPLE_COMPLEX_ARITH := SessionComplex.CPoly.SIMPLE_COMPLEX_ARITH
  is_complex_const := SessionComplex.ComplexNumbers.is_complex_const
  COMPLEX_POLY_CONV := SessionComplex.ComplexNumbers.COMPLEX_POLY_CONV
  COMPLEX_RAT_EQ_CONV := SessionComplex.CPoly.COMPLEX_RAT_EQ_CONV
  FULL_COMPLEX_QUELIM_CONV := SessionComplex.Quelim.FULL_COMPLEX_QUELIM_CONV
  NNF_CONV := Session.NNF_CONV
  DNF_CONV := Session.DNF_CONV
  ratSyntax := Session.RSyn
  mk_small_numeral := Session.mk_small_numeral
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in complex_grobner.ml order. -/
initialize BGrob : HolComplex.ComplexGrobner.Grob ←
  ioB "setupGrob" (HolComplex.ComplexGrobner.setupGrob deps).run

-- Grob
def grob_const : List term → term → Except String HolComplex.ComplexGrobner.cpoly := BGrob.grob_const
def grobify_term : List term → term → Except String HolComplex.ComplexGrobner.cpoly := BGrob.grobify_term
def grobvars : term → Except String (List term) := BGrob.grobvars
def grobify_equations : term → Except String (List term × List HolComplex.ComplexGrobner.cpoly) := BGrob.grobify_equations
def holify_polynomial : List term → HolComplex.ComplexGrobner.cpoly → Except String term := BGrob.holify_polynomial
def GROBNER_REFUTE : HolComplex.ComplexGrobner.CGRule := BGrob.GROBNER_REFUTE
def COMPLEX_ARITH : HolComplex.ComplexGrobner.CGRule := BGrob.COMPLEX_ARITH

/-- `needs "Complex/complex_grobner.ml"`: already done by importing this module. -/
def ensureComplexGrobner : IO Unit := pure ()

end SessionComplex.ComplexGrobner

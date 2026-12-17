/- ---------------------------------------------------------------------- -/
/- Session wiring for Library/pythagorean.ml.                             -/
/- ---------------------------------------------------------------------- -/
/- File: SessionLibrary/Pythagorean.lean

  The session half of the pythagorean.ml translation: it supplies
  HolLibrary.Pythagorean's dependencies from Session and
  SessionLibrary.Prime, and exports every name under its HOL Light name.
  Importing this module is `needs "Library/pythagorean.ml"`; its `needs` of
  prime.ml is the import of that module.  The bundles are built by
  `initialize` when the module is loaded, in file order.
-/

import Session
import HolLibrary.Pythagorean
import SessionLibrary.Prime

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionLibrary.Pythagorean

/-- The core theorems pythagorean.ml uses. -/
def core1 : HolLibrary.Pythagorean.CoreThms1 where
  ADD1 := Session.ADD1
  ADD_CLAUSES := Session.ADD_CLAUSES
  ADD_SYM := Session.ADD_SYM
  ARITH := Session.ARITH
  ARITH_EQ := Session.ARITH_EQ
  ARITH_EVEN := Session.ARITH_EVEN
  CONJ_ASSOC := Session.CONJ_ASSOC
  COPRIME_EXP2 := SessionLibrary.Prime.«COPRIME_EXP2»
  COPRIME_ODD_CASES := SessionLibrary.Prime.«COPRIME_ODD_CASES»
  COPRIME_POW := SessionLibrary.Prime.«COPRIME_POW»
  COPRIME_SYM := SessionLibrary.Prime.«COPRIME_SYM»
  DIVIDES_EXP2_REV := SessionLibrary.Prime.«DIVIDES_EXP2_REV»
  EVEN_ADD := Session.EVEN_ADD
  EVEN_EXISTS := Session.EVEN_EXISTS
  EVEN_EXP := Session.EVEN_EXP
  EVEN_MULT := Session.EVEN_MULT
  EVEN_OR_ODD := Session.EVEN_OR_ODD
  EXP_2 := Session.EXP_2
  EXP_EQ_0 := Session.EXP_EQ_0
  EXP_EXP := Session.EXP_EXP
  EXP_MONO_EQ := Session.EXP_MONO_EQ
  EXP_MONO_LE := Session.EXP_MONO_LE
  EXP_ZERO := Session.EXP_ZERO
  GCD_COPRIME_EXISTS := SessionLibrary.Prime.«GCD_COPRIME_EXISTS»
  INT_IMAGE := Session.INT_IMAGE
  INT_NEG_EQ_0 := Session.INT_NEG_EQ_0
  INT_OF_NUM_ADD := Session.INT_OF_NUM_ADD
  INT_OF_NUM_EQ := Session.INT_OF_NUM_EQ
  INT_OF_NUM_POW := Session.INT_OF_NUM_POW
  INT_POW_NEG := Session.INT_POW_NEG
  INT_POW_POW := Session.INT_POW_POW
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LE_ADD := Session.LE_ADD
  LE_EXISTS := Session.LE_EXISTS
  LE_MULT2 := Session.LE_MULT2
  LE_REFL := Session.LE_REFL
  LE_SQUARE_REFL := Session.LE_SQUARE_REFL
  LT_NZ := Session.LT_NZ
  MONO_EXISTS := Session.MONO_EXISTS
  MULT_AC := Session.MULT_AC
  MULT_CLAUSES := Session.MULT_CLAUSES
  MULT_EQ_0 := Session.MULT_EQ_0
  MULT_EXP := Session.MULT_EXP
  MULT_SYM := Session.MULT_SYM
  NOT_EVEN := Session.NOT_EVEN
  NOT_ODD := Session.NOT_ODD
  ODD_ADD := Session.ODD_ADD
  ODD_EXISTS := Session.ODD_EXISTS
  ODD_EXP := Session.ODD_EXP
  divides := Session.divides
  num_WF := Session.num_WF

/-- What pythagorean.ml uses from Session. -/
def deps : HolLibrary.Pythagorean.PythagoreanDeps where
  NUM_RING t := ExceptT.mk (Session.NUM_RING t)
  NUMBER_RULE t := ExceptT.mk (Session.NUMBER_RULE t)
  ARITH_RULE t := ExceptT.mk (Session.ARITH_RULE t)
  ARITH_TAC := Session.ARITH_TAC
  ASM_ARITH_TAC := Session.ASM_ARITH_TAC
  MESON ths t := ExceptT.mk (Session.MESON ths t)
  MESON_TAC := Session.MESON_TAC
  ASM_MESON_TAC := Session.ASM_MESON_TAC
  SET_RULE t := ExceptT.mk (Session.SET_RULE t)
  SET_TAC := Session.SET_TAC
  TAUT t := ExceptT.mk (Session.TAUT t)
  INDUCT_TAC := Session.INDUCT_TAC
  NUM_REDUCE_CONV := Session.NUM_REDUCE_CONV
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in pythagorean.ml order. -/
initialize BTriples : HolLibrary.Pythagorean.Triples ←
  ioB "setupTriples" (HolLibrary.Pythagorean.setupTriples deps).run
initialize BQuartic : HolLibrary.Pythagorean.Quartic ←
  ioB "setupQuartic" (HolLibrary.Pythagorean.setupQuartic deps BTriples).run

-- Triples
def SUM_ODD_SQUARES_NOT_SQUARE : thm := BTriples.SUM_ODD_SQUARES_NOT_SQUARE
def PYTHAGOREAN_TRIPLE_PRIMITIVE : thm := BTriples.PYTHAGOREAN_TRIPLE_PRIMITIVE
def PYTHAGOREAN_TRIPLE_CONVERSE : thm := BTriples.PYTHAGOREAN_TRIPLE_CONVERSE
def PYTHAGOREAN_TRIPLE : thm := BTriples.PYTHAGOREAN_TRIPLE

-- Quartic
def FERMAT_QUARTIC_DESCENT_STEP : thm := BQuartic.FERMAT_QUARTIC_DESCENT_STEP
def FERMAT_QUARTIC : thm := BQuartic.FERMAT_QUARTIC
def FERMAT_QUARTIC_INT : thm := BQuartic.FERMAT_QUARTIC_INT
def FLT4 : thm := BQuartic.FLT4
def FLT4_INT : thm := BQuartic.FLT4_INT

/-- `needs "Library/pythagorean.ml"`: already done by importing this module. -/
def ensurePythagorean : IO Unit := pure ()

end SessionLibrary.Pythagorean

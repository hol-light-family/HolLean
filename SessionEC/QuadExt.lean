/- ---------------------------------------------------------------------- -/
/- Session wiring for EC/quadext.ml                                    . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionEC/QuadExt.lean

  The session half of the quadext.ml translation: it supplies HolEC.QuadExt's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "EC/quadext.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolEC.QuadExt
import SessionLibrary.Iter
import SessionLibrary.Prime
import SessionLibrary.Pocklington
import SessionLibrary.Integer
import SessionLibrary.Isum
import SessionLibrary.Binomial
import SessionLibrary.Products
import SessionLibrary.Multiplicative
import SessionLibrary.Primitive
import SessionLibrary.Frag
import SessionLibrary.Wo
import SessionLibrary.Card
import SessionLibrary.GroupTheory
import SessionLibrary.RingTheory
import SessionEC.Misc

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionEC.QuadExt

/-- The core theorems quadext.ml uses. -/
def core1 : HolEC.QuadExt.CoreThms1 where
  AND_FORALL_THM := Session.AND_FORALL_THM
  EXISTS_PAIR_THM := Session.EXISTS_PAIR_THM
  FIELD_NONTRIVIAL := SessionLibrary.RingTheory.«FIELD_NONTRIVIAL»
  FORALL_INT_CASES := Session.FORALL_INT_CASES
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FORALL_PAIR_THM := Session.FORALL_PAIR_THM
  IN_CROSS := Session.IN_CROSS
  PAIR_EQ := Session.PAIR_EQ
  RING_CHAR_MONOMORPHIC_IMAGE := SessionLibrary.RingTheory.«RING_CHAR_MONOMORPHIC_IMAGE»
  RING_DIV := SessionLibrary.RingTheory.«RING_DIV»
  RING_HOMOMORPHISM := SessionLibrary.RingTheory.«RING_HOMOMORPHISM»
  RING_MONOMORPHISM_ALT := SessionLibrary.RingTheory.«RING_MONOMORPHISM_ALT»
  RING_NEG_0 := SessionLibrary.RingTheory.«RING_NEG_0»
  RING_OF_INT_NEG := SessionLibrary.RingTheory.«RING_OF_INT_NEG»
  RING_OF_INT_OF_NUM := SessionLibrary.RingTheory.«RING_OF_INT_OF_NUM»
  SUBSET := Session.SUBSET
  field := SessionLibrary.RingTheory.«field»
  ring_0 := SessionLibrary.RingTheory.«ring_0»
  ring_1 := SessionLibrary.RingTheory.«ring_1»
  ring_add := SessionLibrary.RingTheory.«ring_add»
  ring_carrier := SessionLibrary.RingTheory.«ring_carrier»
  ring_mul := SessionLibrary.RingTheory.«ring_mul»
  ring_neg := SessionLibrary.RingTheory.«ring_neg»
  ring_of_num := SessionLibrary.RingTheory.«ring_of_num»
  ring_tybij := SessionLibrary.RingTheory.«ring_tybij»

/-- What quadext.ml uses from Session. -/
def deps : HolEC.QuadExt.QuadExtDeps where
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
  PRIME_CONV t := ExceptT.mk (SessionLibrary.Pocklington.PRIME_CONV t)
  PRIME_RULE := SessionLibrary.Pocklington.PRIME_RULE
  RING_RULE t := ExceptT.mk (SessionLibrary.RingTheory.RING_RULE t)
  INTEGRAL_DOMAIN_RULE t := ExceptT.mk (SessionLibrary.RingTheory.INTEGRAL_DOMAIN_RULE t)
  FIELD_TAC := SessionLibrary.RingTheory.FIELD_TAC
  RING_CARRIER_TAC := SessionLibrary.RingTheory.RING_CARRIER_TAC
  RING_TAC := SessionLibrary.RingTheory.RING_TAC
  RING_PULL_DIV_TAC := SessionLibrary.RingTheory.RING_PULL_DIV_TAC
  LET_TAC := Session.LET_TAC
  GROUP_RULE t := ExceptT.mk (SessionLibrary.GroupTheory.GROUP_RULE t)
  basic_ss := Session.basic_ss
  INTEGER_MOD_RING_RED_CONV := SessionLibrary.RingTheory.INTEGER_MOD_RING_RED_CONV
  NUM_SUB_CONV := Session.NUM_SUB_CONV
  NUM_EQ_CONV := Session.NUM_EQ_CONV
  NUM_DIV_CONV := Session.NUM_DIV_CONV
  EXP_MOD_CONV := Session.EXP_MOD_CONV
  EXPAND_CASES_CONV := Session.EXPAND_CASES_CONV
  DIVIDES_CONV := SessionLibrary.Prime.DIVIDES_CONV
  COPRIME_CONV := SessionLibrary.Prime.COPRIME_CONV
  NOT_RING_CHAR_DIVIDES_TAC := SessionEC.Misc.NOT_RING_CHAR_DIVIDES_TAC
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in quadext.ml order. -/
initialize BQuadExt : HolEC.QuadExt.QuadExt ←
  ioB "setupQuadExt" (HolEC.QuadExt.setupQuadExt deps).run

-- QuadExt
def quadratic_extension : thm := BQuadExt.quadratic_extension
def QUADRATIC_EXTENSION : thm := BQuadExt.QUADRATIC_EXTENSION
def RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION : thm := BQuadExt.RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION
def RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION : thm := BQuadExt.RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION
def RING_OF_NUM_QUADRATIC_EXTENSION : thm := BQuadExt.RING_OF_NUM_QUADRATIC_EXTENSION
def RING_OF_INT_QUADRATIC_EXTENSION : thm := BQuadExt.RING_OF_INT_QUADRATIC_EXTENSION
def RING_CHAR_QUADRATIC_EXTENSION : thm := BQuadExt.RING_CHAR_QUADRATIC_EXTENSION
def FIELD_QUADRATIC_EXTENSION : thm := BQuadExt.FIELD_QUADRATIC_EXTENSION

/-- `needs "EC/quadext.ml"`: already done by importing this module. -/
def ensureQuadExt : IO Unit := pure ()

end SessionEC.QuadExt

/- ---------------------------------------------------------------------- -/
/- Session wiring for EC/family448.ml                                  . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionEC/Family448.lean

  The session half of the family448.ml translation: it supplies HolEC.Family448's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "EC/family448.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolEC.Family448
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
import SessionEC.Edwards
import SessionEC.Montgomery
import SessionEC.XZProjective
import SessionEC.Edmont4
import SessionEC.ExcludeRoots
import SessionEC.ComputeGroup
import SessionEC.Edwards448
import SessionEC.Curve448
import SessionEC.QuadExt
import SessionEC.XLadder
import SessionEC.X448

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionEC.Family448

/-- The core theorems family448.ml uses. -/
def core1 : HolEC.Family448.CoreThms1 where
  A_448 := SessionEC.Curve448.«A_448»
  CC_448 := SessionEC.Curve448.«CC_448»
  CURVE448X_CURVE448_GROUP := SessionEC.X448.«CURVE448X_CURVE448_GROUP»
  C_448 := SessionEC.Curve448.«C_448»
  EDWARDS448_GROUP := SessionEC.Edwards448.«EDWARDS448_GROUP»
  EDWARDS_MONTGOMERY_ISOGENY_KERNEL := SessionEC.Edmont4.«EDWARDS_MONTGOMERY_ISOGENY_KERNEL»
  EDWARDS_MONTGOMERY_ISOGENY_XMAP := SessionEC.Edmont4.«EDWARDS_MONTGOMERY_ISOGENY_XMAP»
  EDWARDS_NONSINGULAR_448 := SessionEC.Edwards448.«EDWARDS_NONSINGULAR_448»
  EE_448 := SessionEC.Edwards448.«EE_448»
  E_448 := SessionEC.Edwards448.«E_448»
  FIELD_INTEGER_MOD_RING := SessionLibrary.RingTheory.«FIELD_INTEGER_MOD_RING»
  F_448 := SessionEC.Edwards448.«F_448»
  GENERATOR_IN_GROUP_CARRIER_CURVE448 := SessionEC.Curve448.«GENERATOR_IN_GROUP_CARRIER_CURVE448»
  GENERATOR_IN_GROUP_CARRIER_F448 := SessionEC.Edwards448.«GENERATOR_IN_GROUP_CARRIER_F448»
  GROUP_HOMOMORPHISM := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM»
  GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY := SessionEC.Edmont4.«GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY»
  GROUP_HOMOMORPHISM_POW := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM_POW»
  GROUP_POW := SessionLibrary.GroupTheory.«GROUP_POW»
  IN := Session.IN
  INTEGER_MOD_RING_CHAR := SessionLibrary.RingTheory.«INTEGER_MOD_RING_CHAR»
  INTEGER_MOD_RING_CLAUSES := SessionLibrary.RingTheory.«INTEGER_MOD_RING_CLAUSES»
  INTEGER_MOD_RING_OF_NUM := SessionLibrary.RingTheory.«INTEGER_MOD_RING_OF_NUM»
  INT_OF_NUM_REM := Session.INT_OF_NUM_REM
  IN_INTEGER_MOD_RING_CARRIER := SessionLibrary.RingTheory.«IN_INTEGER_MOD_RING_CARRIER»
  MOD_LT := Session.MOD_LT
  PRIME_P448 := SessionEC.Curve448.«PRIME_P448»
  PUREX448 := SessionEC.X448.«PUREX448»
  PUREX448_BOUND := SessionEC.X448.«PUREX448_BOUND»
  curve448_group := SessionEC.Curve448.«curve448_group»
  d_448 := SessionEC.Edwards448.«d_448»
  e_448 := SessionEC.Edwards448.«e_448»
  edwards448_group := SessionEC.Edwards448.«edwards448_group»
  edwards_curve := SessionEC.Edwards.«edwards_curve»
  edwards_montgomery_isogeny := SessionEC.Edmont4.«edwards_montgomery_isogeny»
  montgomery_xmap := SessionEC.XZProjective.«montgomery_xmap»
  p_448 := SessionEC.Curve448.«p_448»
  rfcx448 := SessionEC.X448.«rfcx448»

/-- What family448.ml uses from Session. -/
def deps : HolEC.Family448.Family448Deps where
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
  EXCLUDE_MODULAR_CUBIC_ROOTS_TAC := SessionEC.ExcludeRoots.EXCLUDE_MODULAR_CUBIC_ROOTS_TAC
  add_curve := SessionEC.ComputeGroup.add_curve
  add_curvezero := SessionEC.ComputeGroup.add_curvezero
  add_curveneg := SessionEC.ComputeGroup.add_curveneg
  add_curveadd := SessionEC.ComputeGroup.add_curveadd
  add_ecgroup := SessionEC.ComputeGroup.add_ecgroup
  ECGROUP_CARRIER_CONV := SessionEC.ComputeGroup.ECGROUP_CARRIER_CONV
  ECGROUP_ID_CONV := SessionEC.ComputeGroup.ECGROUP_ID_CONV
  ECGROUP_INV_CONV := SessionEC.ComputeGroup.ECGROUP_INV_CONV
  ECGROUP_MUL_CONV := SessionEC.ComputeGroup.ECGROUP_MUL_CONV
  ECGROUP_POW_CONV := SessionEC.ComputeGroup.ECGROUP_POW_CONV
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in family448.ml order. -/
initialize BFamily448Maps : HolEC.Family448.Family448Maps ←
  ioB "setupFamily448Maps" (HolEC.Family448.setupFamily448Maps deps).run

-- Family448Maps
def curve448_of_edwards448 : thm := BFamily448Maps.curve448_of_edwards448
def EDWARDS448_GROUP_ALT : thm := BFamily448Maps.EDWARDS448_GROUP_ALT
def CURVE448_GROUP_ALT : thm := BFamily448Maps.CURVE448_GROUP_ALT
def GROUP_HOMOMORPHISM_EDWARDS448_CURVE448 : thm := BFamily448Maps.GROUP_HOMOMORPHISM_EDWARDS448_CURVE448
def CURVE448_OF_EDWARDS448_ADD : thm := BFamily448Maps.CURVE448_OF_EDWARDS448_ADD
def CURVE448_OF_EDWARDS448_POW : thm := BFamily448Maps.CURVE448_OF_EDWARDS448_POW
def CURVE448_OF_EDWARDS448_F448 : thm := BFamily448Maps.CURVE448_OF_EDWARDS448_F448
def CURVE448_OF_EDWARDS448_E448 : thm := BFamily448Maps.CURVE448_OF_EDWARDS448_E448
def CURVE448_OF_EDWARDS448_EE448 : thm := BFamily448Maps.CURVE448_OF_EDWARDS448_EE448
def CURVE448_OF_EDWARDS448_F448_POW : thm := BFamily448Maps.CURVE448_OF_EDWARDS448_F448_POW
def CURVE448_OF_EDWARDS448_EQ_NONE : thm := BFamily448Maps.CURVE448_OF_EDWARDS448_EQ_NONE
def MONTGOMERY_XMAP_CURVE448_OF_EDWARDS448 : thm := BFamily448Maps.MONTGOMERY_XMAP_CURVE448_OF_EDWARDS448
def PUREX448_BASE_EDWARDS448 : thm := BFamily448Maps.PUREX448_BASE_EDWARDS448
def RFCX448_BASE_EDWARDS448 : thm := BFamily448Maps.RFCX448_BASE_EDWARDS448

/-- `needs "EC/family448.ml"`: already done by importing this module. -/
def ensureFamily448 : IO Unit := pure ()

end SessionEC.Family448

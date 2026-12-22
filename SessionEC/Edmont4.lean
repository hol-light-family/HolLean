/- ---------------------------------------------------------------------- -/
/- Session wiring for EC/edmont4.ml                                    . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionEC/Edmont4.lean

  The session half of the edmont4.ml translation: it supplies HolEC.Edmont4's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "EC/edmont4.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolEC.Edmont4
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

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionEC.Edmont4

/-- The core theorems edmont4.ml uses. -/
def core1 : HolEC.Edmont4.CoreThms1 where
  ARITH_EQ := Session.ARITH_EQ
  CONTRAPOS_THM := Session.CONTRAPOS_THM
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  EDWARDS_GROUP := SessionEC.Edwards.«EDWARDS_GROUP»
  EDWARDS_NONSINGULAR_DENOMINATORS := SessionEC.Edwards.«EDWARDS_NONSINGULAR_DENOMINATORS»
  FIELD_CHAR_NOT2 := SessionEC.Misc.«FIELD_CHAR_NOT2»
  FIELD_DIV_EQ_0 := SessionLibrary.RingTheory.«FIELD_DIV_EQ_0»
  FIELD_MUL_EQ_0 := SessionLibrary.RingTheory.«FIELD_MUL_EQ_0»
  FIELD_POW_EQ_0 := SessionLibrary.RingTheory.«FIELD_POW_EQ_0»
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FORALL_OPTION_THM := Session.FORALL_OPTION_THM
  FORALL_PAIR_THM := Session.FORALL_PAIR_THM
  GROUP_HOMOMORPHISM := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM»
  GROUP_HOMOMORPHISM_POW := SessionLibrary.GroupTheory.«GROUP_HOMOMORPHISM_POW»
  MONTGOMERY_GROUP := SessionEC.Montgomery.«MONTGOMERY_GROUP»
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  PAIR_EQ := Session.PAIR_EQ
  PRIME_2 := SessionLibrary.Prime.«PRIME_2»
  RING_1 := SessionLibrary.RingTheory.«RING_1»
  RING_ADD_LZERO := SessionLibrary.RingTheory.«RING_ADD_LZERO»
  RING_ADD_RZERO := SessionLibrary.RingTheory.«RING_ADD_RZERO»
  RING_CHAR_DIVIDES_PRIME := SessionLibrary.RingTheory.«RING_CHAR_DIVIDES_PRIME»
  RING_INV := SessionLibrary.RingTheory.«RING_INV»
  RING_MUL := SessionLibrary.RingTheory.«RING_MUL»
  RING_MUL_LID := SessionLibrary.RingTheory.«RING_MUL_LID»
  RING_MUL_LZERO := SessionLibrary.RingTheory.«RING_MUL_LZERO»
  RING_MUL_RZERO := SessionLibrary.RingTheory.«RING_MUL_RZERO»
  RING_NEG_EQ_0 := SessionLibrary.RingTheory.«RING_NEG_EQ_0»
  RING_OF_NUM_EQ_0 := SessionLibrary.RingTheory.«RING_OF_NUM_EQ_0»
  RING_POW := SessionLibrary.RingTheory.«RING_POW»
  RING_SUB_EQ_0 := SessionLibrary.RingTheory.«RING_SUB_EQ_0»
  SUBSET := Session.SUBSET
  edwards_add := SessionEC.Edwards.«edwards_add»
  edwards_curve := SessionEC.Edwards.«edwards_curve»
  edwards_neg := SessionEC.Edwards.«edwards_neg»
  edwards_nonsingular := SessionEC.Edwards.«edwards_nonsingular»
  montgomery_add := SessionEC.Montgomery.«montgomery_add»
  montgomery_curve := SessionEC.Montgomery.«montgomery_curve»
  montgomery_neg := SessionEC.Montgomery.«montgomery_neg»
  montgomery_nonsingular := SessionEC.Montgomery.«montgomery_nonsingular»
  montgomery_point := SessionEC.Montgomery.«montgomery_point»
  montgomery_xmap := SessionEC.XZProjective.«montgomery_xmap»
  option_DISTINCT := Session.indTypesBoot.option_DISTINCT
  option_INJ := Session.indTypesBoot.option_INJ

/-- What edmont4.ml uses from Session. -/
def deps : HolEC.Edmont4.Edmont4Deps where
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
  RING_CARRIER_RULE := SessionLibrary.RingTheory.RING_CARRIER_RULE
  NOT_RING_CHAR_DIVIDES_TAC := SessionEC.Misc.NOT_RING_CHAR_DIVIDES_TAC
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in edmont4.ml order. -/
initialize BEdmont4Basic : HolEC.Edmont4.Edmont4Basic ←
  ioB "setupEdmont4Basic" (HolEC.Edmont4.setupEdmont4Basic deps).run
initialize BEdmont4Add : HolEC.Edmont4.Edmont4Add ←
  ioB "setupEdmont4Add" (HolEC.Edmont4.setupEdmont4Add deps BEdmont4Basic).run
initialize BEdmont4Hom : HolEC.Edmont4.Edmont4Hom ←
  ioB "setupEdmont4Hom" (HolEC.Edmont4.setupEdmont4Hom deps BEdmont4Basic BEdmont4Add).run

-- Edmont4Basic
def edwards_montgomery_isogeny : thm := BEdmont4Basic.edwards_montgomery_isogeny
def EDWARDS_MONTGOMERY_ISOGENY_POINT : thm := BEdmont4Basic.EDWARDS_MONTGOMERY_ISOGENY_POINT
def EDWARDS_MONTGOMERY_ISOGENY : thm := BEdmont4Basic.EDWARDS_MONTGOMERY_ISOGENY
def EDWARDS_MONTGOMERY_ISOGENY_XMAP : thm := BEdmont4Basic.EDWARDS_MONTGOMERY_ISOGENY_XMAP
def EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE : thm := BEdmont4Basic.EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE
def EDWARDS_MONTGOMERY_ISOGENY_NEG : thm := BEdmont4Basic.EDWARDS_MONTGOMERY_ISOGENY_NEG
def EDWARDS_MONTGOMERY_ISOGENY_NEG2 : thm := BEdmont4Basic.EDWARDS_MONTGOMERY_ISOGENY_NEG2

-- Edmont4Add
def EDWARDS_MONTGOMERY_ISOGENY_ADD : thm := BEdmont4Add.EDWARDS_MONTGOMERY_ISOGENY_ADD

-- Edmont4Hom
def GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY : thm := BEdmont4Hom.GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY
def EDWARDS_MONTGOMERY_ISOGENY_POW : thm := BEdmont4Hom.EDWARDS_MONTGOMERY_ISOGENY_POW
def EDWARDS_MONTGOMERY_ISOGENY_KERNEL : thm := BEdmont4Hom.EDWARDS_MONTGOMERY_ISOGENY_KERNEL

/-- `needs "EC/edmont4.ml"`: already done by importing this module. -/
def ensureEdmont4 : IO Unit := pure ()

end SessionEC.Edmont4

/- ---------------------------------------------------------------------- -/
/- Session wiring for EC/xladder.ml                                    . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionEC/XLadder.lean

  The session half of the xladder.ml translation: it supplies HolEC.XLadder's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "EC/xladder.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolEC.XLadder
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
import SessionEC.Montgomery
import SessionEC.XZProjective

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionEC.XLadder

/-- The core theorems xladder.ml uses. -/
def core1 : HolEC.XLadder.CoreThms1 where
  ADD_CLAUSES := Session.ADD_CLAUSES
  ARITH_EQ := Session.ARITH_EQ
  DIVIDES_MOD := Session.DIVIDES_MOD
  EQ_IMP := Session.EQ_IMP
  FIELD_NONTRIVIAL := SessionLibrary.RingTheory.«FIELD_NONTRIVIAL»
  FORALL_OPTION_THM := Session.FORALL_OPTION_THM
  FORALL_PAIR_THM := Session.FORALL_PAIR_THM
  GROUP_POW_1 := SessionLibrary.GroupTheory.«GROUP_POW_1»
  GROUP_POW_ID := SessionLibrary.GroupTheory.«GROUP_POW_ID»
  GROUP_POW_MONTGOMERY_TORSION := SessionEC.Montgomery.«GROUP_POW_MONTGOMERY_TORSION»
  INTEGER_MOD_RING_CLAUSES := SessionLibrary.RingTheory.«INTEGER_MOD_RING_CLAUSES»
  INT_CONG_LMUL := SessionLibrary.Integer.«INT_CONG_LMUL»
  INT_CONG_REFL := SessionLibrary.Integer.«INT_CONG_REFL»
  INT_CONG_RREM := Session.INT_CONG_RREM
  INT_CONG_TRANS := SessionLibrary.Integer.«INT_CONG_TRANS»
  INT_OF_NUM_CLAUSES := Session.INT_OF_NUM_CLAUSES
  INT_OF_NUM_EQ := Session.INT_OF_NUM_EQ
  INT_OF_NUM_OF_INT := Session.INT_OF_NUM_OF_INT
  INT_REM_EQ := Session.INT_REM_EQ
  INT_REM_EQ_0 := Session.INT_REM_EQ_0
  INT_REM_POS_EQ := Session.INT_REM_POS_EQ
  INT_REM_REM := Session.INT_REM_REM
  INVERSE_MOD_LMUL_EQ := SessionLibrary.Pocklington.«INVERSE_MOD_LMUL_EQ»
  MOD_LT_EQ_LT := Session.MOD_LT_EQ_LT
  MONTGOMERY_GROUP := SessionEC.Montgomery.«MONTGOMERY_GROUP»
  MONTGOMERY_XZDIFFADD_GROUP := SessionEC.XZProjective.«MONTGOMERY_XZDIFFADD_GROUP»
  MONTGOMERY_XZDOUBLE_GROUP := SessionEC.XZProjective.«MONTGOMERY_XZDOUBLE_GROUP»
  PAIR_EQ := Session.PAIR_EQ
  PRIME_COPRIME_EQ := SessionLibrary.Prime.«PRIME_COPRIME_EQ»
  PRIME_IMP_NZ := SessionLibrary.Prime.«PRIME_IMP_NZ»
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  RING_1 := SessionLibrary.RingTheory.«RING_1»
  RING_DIV_1 := SessionLibrary.RingTheory.«RING_DIV_1»
  RING_LINV_UNIQUE := SessionLibrary.RingTheory.«RING_LINV_UNIQUE»
  RING_OF_INT := SessionLibrary.RingTheory.«RING_OF_INT»
  RING_OF_INT_CLAUSES := SessionLibrary.RingTheory.«RING_OF_INT_CLAUSES»
  RING_OF_INT_EQ := SessionLibrary.RingTheory.«RING_OF_INT_EQ»
  RING_OF_INT_EQ_0 := SessionLibrary.RingTheory.«RING_OF_INT_EQ_0»
  RING_OF_INT_OF_NUM := SessionLibrary.RingTheory.«RING_OF_INT_OF_NUM»
  RING_OF_INT_REM := SessionLibrary.RingTheory.«RING_OF_INT_REM»
  RING_OF_NUM := SessionLibrary.RingTheory.«RING_OF_NUM»
  RING_OF_NUM_0 := SessionLibrary.RingTheory.«RING_OF_NUM_0»
  RING_OF_NUM_EQ_0 := SessionLibrary.RingTheory.«RING_OF_NUM_EQ_0»
  RING_OF_NUM_MOD := SessionLibrary.RingTheory.«RING_OF_NUM_MOD»
  RING_OF_NUM_MUL := SessionLibrary.RingTheory.«RING_OF_NUM_MUL»
  group_pow := SessionLibrary.GroupTheory.«group_pow»
  montgomery_curve := SessionEC.Montgomery.«montgomery_curve»
  montgomery_xmap := SessionEC.XZProjective.«montgomery_xmap»
  montgomery_xz := SessionEC.XZProjective.«montgomery_xz»
  montgomery_xzdiffadd := SessionEC.XZProjective.«montgomery_xzdiffadd»
  montgomery_xzdouble := SessionEC.XZProjective.«montgomery_xzdouble»
  num_WF := Session.num_WF
  num_congruent := Session.num_congruent
  num_divides := Session.num_divides
  ring_div := SessionLibrary.RingTheory.«ring_div»

/-- What xladder.ml uses from Session. -/
def deps : HolEC.XLadder.XLadderDeps where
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

/- The bundles, in xladder.ml order. -/
initialize BXLadder : HolEC.XLadder.XLadder ←
  ioB "setupXLadder" (HolEC.XLadder.setupXLadder deps).run

-- XLadder
def montgomery_xladderstep : thm := BXLadder.montgomery_xladderstep
def montgomery_xladder : thm := BXLadder.montgomery_xladder
def montgomery_purex : thm := BXLadder.montgomery_purex
def MONTGOMERY_XLADDER : thm := BXLadder.MONTGOMERY_XLADDER
def MONTGOMERY_PUREX_BOUND : thm := BXLadder.MONTGOMERY_PUREX_BOUND
def MONTGOMERY_PUREX : thm := BXLadder.MONTGOMERY_PUREX

/-- `needs "EC/xladder.ml"`: already done by importing this module. -/
def ensureXLadder : IO Unit := pure ()

end SessionEC.XLadder

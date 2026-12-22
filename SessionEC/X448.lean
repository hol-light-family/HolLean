/- ---------------------------------------------------------------------- -/
/- Session wiring for EC/x448.ml                                       . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionEC/X448.lean

  The session half of the x448.ml translation: it supplies HolEC.X448's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "EC/x448.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolEC.X448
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
import SessionEC.ExcludeRoots
import SessionEC.ComputeGroup
import SessionEC.Curve448
import SessionEC.XZProjective
import SessionEC.QuadExt
import SessionEC.XLadder

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionEC.X448

/-- The core theorems x448.ml uses. -/
def core1 : HolEC.X448.CoreThms1 where
  ADD_CLAUSES := Session.ADD_CLAUSES
  ARITH_EQ := Session.ARITH_EQ
  ARITH_EVEN := Session.ARITH_EVEN
  ARITH_LE := Session.ARITH_LE
  ARITH_LT := Session.ARITH_LT
  A_448 := SessionEC.Curve448.«A_448»
  COND_SWAP := Session.COND_SWAP
  CONG := Session.CONG
  CONG_SQUARE_1_PRIME_POWER := SessionLibrary.Pocklington.«CONG_SQUARE_1_PRIME_POWER»
  CONTRAPOS_THM := Session.CONTRAPOS_THM
  COPRIME_SYM := SessionLibrary.Prime.«COPRIME_SYM»
  CURVE448_GROUP := SessionEC.Curve448.«CURVE448_GROUP»
  C_448 := SessionEC.Curve448.«C_448»
  DIVIDES_ONE := Session.DIVIDES_ONE
  DIVIDES_REFL := SessionLibrary.Prime.«DIVIDES_REFL»
  EQ_MULT_LCANCEL := Session.EQ_MULT_LCANCEL
  EULER_CRITERION := SessionLibrary.Primitive.«EULER_CRITERION»
  EVEN := Session.EVEN
  EXISTS_OPTION_THM := Session.EXISTS_OPTION_THM
  EXISTS_OR_THM := Session.EXISTS_OR_THM
  EXISTS_PAIR_THM := Session.EXISTS_PAIR_THM
  EXP_1 := Session.EXP_1
  EXP_2 := Session.EXP_2
  EXP_EXP := Session.EXP_EXP
  FERMAT_LITTLE_PRIME := SessionLibrary.Pocklington.«FERMAT_LITTLE_PRIME»
  FIELD_CHAR_NOT2 := SessionEC.Misc.«FIELD_CHAR_NOT2»
  FIELD_IMP_INTEGRAL_DOMAIN := SessionLibrary.RingTheory.«FIELD_IMP_INTEGRAL_DOMAIN»
  FIELD_INTEGER_MOD_RING := SessionLibrary.RingTheory.«FIELD_INTEGER_MOD_RING»
  FIELD_QUADRATIC_EXTENSION := SessionEC.QuadExt.«FIELD_QUADRATIC_EXTENSION»
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_OPTION_THM := Session.FORALL_OPTION_THM
  FORALL_PAIR_THM := Session.FORALL_PAIR_THM
  GENERATOR_IN_GROUP_CARRIER_CURVE448 := SessionEC.Curve448.«GENERATOR_IN_GROUP_CARRIER_CURVE448»
  GROUP_ELEMENT_ORDER_CURVE448_C448 := SessionEC.Curve448.«GROUP_ELEMENT_ORDER_CURVE448_C448»
  GROUP_POW := SessionLibrary.GroupTheory.«GROUP_POW»
  GROUP_POW_2 := SessionLibrary.GroupTheory.«GROUP_POW_2»
  GROUP_POW_ELEMENT_ORDER := SessionLibrary.GroupTheory.«GROUP_POW_ELEMENT_ORDER»
  GROUP_POW_EQ_ID := SessionLibrary.GroupTheory.«GROUP_POW_EQ_ID»
  GROUP_POW_ID := SessionLibrary.GroupTheory.«GROUP_POW_ID»
  GROUP_POW_MONTGOMERY_TORSION := SessionEC.Montgomery.«GROUP_POW_MONTGOMERY_TORSION»
  GROUP_POW_POW := SessionLibrary.GroupTheory.«GROUP_POW_POW»
  IMP_CONJ := Session.IMP_CONJ
  IN := Session.IN
  INTEGER_MOD_RING_CHAR := SessionLibrary.RingTheory.«INTEGER_MOD_RING_CHAR»
  INTEGER_MOD_RING_CLAUSES := SessionLibrary.RingTheory.«INTEGER_MOD_RING_CLAUSES»
  INTEGER_MOD_RING_OF_NUM := SessionLibrary.RingTheory.«INTEGER_MOD_RING_OF_NUM»
  INTEGER_MOD_RING_ROOT_EXISTS := SessionEC.Misc.«INTEGER_MOD_RING_ROOT_EXISTS»
  INTEGRAL_DOMAIN_CHAR := SessionLibrary.RingTheory.«INTEGRAL_DOMAIN_CHAR»
  INT_CONG := SessionLibrary.Integer.«INT_CONG»
  INT_LT_REM_EQ := Session.INT_LT_REM_EQ
  INT_OF_NUM_CLAUSES := Session.INT_OF_NUM_CLAUSES
  INT_OF_NUM_EQ := Session.INT_OF_NUM_EQ
  INT_OF_NUM_REM := Session.INT_OF_NUM_REM
  INT_POS := Session.INT_POS
  INT_REM_POS_EQ := Session.INT_REM_POS_EQ
  INVERSE_MOD_RMUL_EQ := SessionLibrary.Pocklington.«INVERSE_MOD_RMUL_EQ»
  IN_CROSS := Session.IN_CROSS
  IN_INSERT := Session.IN_INSERT
  IN_INTEGER_MOD_RING_CARRIER := SessionLibrary.RingTheory.«IN_INTEGER_MOD_RING_CARRIER»
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LET_DEF := Session.LET_DEF
  LET_END_DEF := Session.LET_END_DEF
  MOD_0 := Session.MOD_0
  MOD_LT := Session.MOD_LT
  MOD_MOD_EXP_MIN := Session.MOD_MOD_EXP_MIN
  MOD_MULT_ADD := Session.MOD_MULT_ADD
  MOD_MULT_MOD2 := Session.MOD_MULT_MOD2
  MONTGOMERY_GROUP := SessionEC.Montgomery.«MONTGOMERY_GROUP»
  MONTGOMERY_NONSINGULAR_CURVE448 := SessionEC.Curve448.«MONTGOMERY_NONSINGULAR_CURVE448»
  MONTGOMERY_PUREX := SessionEC.XLadder.«MONTGOMERY_PUREX»
  MONTGOMERY_PUREX_BOUND := SessionEC.XLadder.«MONTGOMERY_PUREX_BOUND»
  MONTGOMERY_XLADDER := SessionEC.XLadder.«MONTGOMERY_XLADDER»
  MONTGOMERY_XMAP_EQ_0 := SessionEC.XZProjective.«MONTGOMERY_XMAP_EQ_0»
  MULT_CLAUSES := Session.MULT_CLAUSES
  MULT_EXP := Session.MULT_EXP
  MULT_SYM := Session.MULT_SYM
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_IMP := Session.NOT_IMP
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  PAIR_EQ := Session.PAIR_EQ
  PRIME_1 := SessionLibrary.Prime.«PRIME_1»
  PRIME_COPRIME_EQ := SessionLibrary.Prime.«PRIME_COPRIME_EQ»
  PRIME_DIVEXP_EQ := SessionLibrary.Prime.«PRIME_DIVEXP_EQ»
  PRIME_DIVPROD_EQ := SessionLibrary.Prime.«PRIME_DIVPROD_EQ»
  PRIME_P448 := SessionEC.Curve448.«PRIME_P448»
  QUADRATIC_EXTENSION := SessionEC.QuadExt.«QUADRATIC_EXTENSION»
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  RING_CHAR_QUADRATIC_EXTENSION := SessionEC.QuadExt.«RING_CHAR_QUADRATIC_EXTENSION»
  RING_MUL_LID := SessionLibrary.RingTheory.«RING_MUL_LID»
  RING_OF_INT_CLAUSES := SessionLibrary.RingTheory.«RING_OF_INT_CLAUSES»
  RING_OF_INT_EQ := SessionLibrary.RingTheory.«RING_OF_INT_EQ»
  RING_OF_INT_EQ_0 := SessionLibrary.RingTheory.«RING_OF_INT_EQ_0»
  RING_OF_INT_NEG := SessionLibrary.RingTheory.«RING_OF_INT_NEG»
  RING_OF_INT_OF_NUM := SessionLibrary.RingTheory.«RING_OF_INT_OF_NUM»
  RING_OF_NUM := SessionLibrary.RingTheory.«RING_OF_NUM»
  RING_OF_NUM_0 := SessionLibrary.RingTheory.«RING_OF_NUM_0»
  RING_OF_NUM_1 := SessionLibrary.RingTheory.«RING_OF_NUM_1»
  RING_OF_NUM_EQ := SessionLibrary.RingTheory.«RING_OF_NUM_EQ»
  RING_OF_NUM_EXP := SessionLibrary.RingTheory.«RING_OF_NUM_EXP»
  RING_OF_NUM_MOD := SessionLibrary.RingTheory.«RING_OF_NUM_MOD»
  RING_OF_NUM_QUADRATIC_EXTENSION := SessionEC.QuadExt.«RING_OF_NUM_QUADRATIC_EXTENSION»
  RING_POW := SessionLibrary.RingTheory.«RING_POW»
  RING_POW_2 := SessionLibrary.RingTheory.«RING_POW_2»
  SELECT_UNIQUE := Session.SELECT_UNIQUE
  SUB_0 := Session.SUB_0
  curve448 := SessionEC.Curve448.«curve448»
  curve448_group := SessionEC.Curve448.«curve448_group»
  divides := Session.divides
  group_pow := SessionLibrary.GroupTheory.«group_pow»
  montgomery_add := SessionEC.Montgomery.«montgomery_add»
  montgomery_curve := SessionEC.Montgomery.«montgomery_curve»
  montgomery_nonsingular := SessionEC.Montgomery.«montgomery_nonsingular»
  montgomery_purex := SessionEC.XLadder.«montgomery_purex»
  montgomery_xladder := SessionEC.XLadder.«montgomery_xladder»
  montgomery_xladderstep := SessionEC.XLadder.«montgomery_xladderstep»
  montgomery_xmap := SessionEC.XZProjective.«montgomery_xmap»
  n_448 := SessionEC.Curve448.«n_448»
  num_WF := Session.num_WF
  num_congruent := Session.num_congruent
  num_divides := Session.num_divides
  option_DISTINCT := Session.indTypesBoot.option_DISTINCT
  option_INJ := Session.indTypesBoot.option_INJ
  p_448 := SessionEC.Curve448.«p_448»

/-- What x448.ml uses from Session. -/
def deps : HolEC.X448.X448Deps where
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

/- The bundles, in x448.ml order. -/
initialize BX448Curve : HolEC.X448.X448Curve ←
  ioB "setupX448Curve" (HolEC.X448.setupX448Curve deps).run
initialize BX448Quadratic : HolEC.X448.X448Quadratic ←
  ioB "setupX448Quadratic" (HolEC.X448.setupX448Quadratic deps).run
initialize BX448Pure : HolEC.X448.X448Pure ←
  ioB "setupX448Pure" (HolEC.X448.setupX448Pure deps BX448Curve BX448Quadratic).run
initialize BX448Rfc : HolEC.X448.X448Rfc ←
  ioB "setupX448Rfc" (HolEC.X448.setupX448Rfc deps BX448Curve BX448Pure).run

-- X448Curve
def curve448x : thm := BX448Curve.curve448x
def curve448x_curve448 : thm := BX448Curve.curve448x_curve448
def MONTGOMERY_NONSINGULAR_CURVE448X_GEN : thm := BX448Curve.MONTGOMERY_NONSINGULAR_CURVE448X_GEN
def MONTGOMERY_NONSINGULAR_CURVE448X : thm := BX448Curve.MONTGOMERY_NONSINGULAR_CURVE448X
def SPECIALLY_NONSINGULAR_CURVE448X : thm := BX448Curve.SPECIALLY_NONSINGULAR_CURVE448X
def curve448x_group : thm := BX448Curve.curve448x_group
def CURVE448X_CURVE448_GROUP : thm := BX448Curve.CURVE448X_CURVE448_GROUP
def CURVE448X_GROUP_GEN : thm := BX448Curve.CURVE448X_GROUP_GEN
def CURVE448X_GROUP : thm := BX448Curve.CURVE448X_GROUP
def GROUP_POW_CURVE448X_TORSION : thm := BX448Curve.GROUP_POW_CURVE448X_TORSION

-- X448Quadratic
def sqintmod448_field : thm := BX448Quadratic.sqintmod448_field
def FIELD_SQINTMOD448_FIELD : thm := BX448Quadratic.FIELD_SQINTMOD448_FIELD
def RING_CHAR_SQINTMOD448_FIELD : thm := BX448Quadratic.RING_CHAR_SQINTMOD448_FIELD
def SQUARE_ROOTS_SQINTMOD448_FIELD : thm := BX448Quadratic.SQUARE_ROOTS_SQINTMOD448_FIELD

-- X448Pure
def x448_ladderstep : thm := BX448Pure.x448_ladderstep
def x448_ladder : thm := BX448Pure.x448_ladder
def purex448_def : thm := BX448Pure.purex448_def
def X448_LADDERSTEP_MONTGOMERY : thm := BX448Pure.X448_LADDERSTEP_MONTGOMERY
def X448_LADDER_MONTGOMERY : thm := BX448Pure.X448_LADDER_MONTGOMERY
def PUREX448_MONTGOMERY : thm := BX448Pure.PUREX448_MONTGOMERY
def PUREX448_LADDER : thm := BX448Pure.PUREX448_LADDER
def PUREX448_BOUND : thm := BX448Pure.PUREX448_BOUND
def PUREX448 : thm := BX448Pure.PUREX448
def PUREX448_UNIQUE : thm := BX448Pure.PUREX448_UNIQUE
def purex448 : thm := BX448Pure.purex448
def PUREX448_MOD : thm := BX448Pure.PUREX448_MOD
def PUREX448_UNIQUE_IMP : thm := BX448Pure.PUREX448_UNIQUE_IMP

-- X448Rfc
def rfcx448 : thm := BX448Rfc.rfcx448
def RFCX448_PUREX448 : thm := BX448Rfc.RFCX448_PUREX448
def PUREX448_BASE_EQ_0 : thm := BX448Rfc.PUREX448_BASE_EQ_0
def RFCX448_BASE_EQ_0 : thm := BX448Rfc.RFCX448_BASE_EQ_0
def PUREX448_LOW_ORDER : thm := BX448Rfc.PUREX448_LOW_ORDER
def RFCX448_LOW_ORDER : thm := BX448Rfc.RFCX448_LOW_ORDER

/-- `needs "EC/x448.ml"`: already done by importing this module. -/
def ensureX448 : IO Unit := pure ()

end SessionEC.X448

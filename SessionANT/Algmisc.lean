/- ---------------------------------------------------------------------- -/
/- Session wiring for ANT/algmisc.ml                                    . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionANT/Algmisc.lean

  The session half of the algmisc.ml translation: it supplies HolANT.Algmisc's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "ANT/algmisc.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolANT.Algmisc
import SessionLibrary.Binomial
import SessionLibrary.Iter
import SessionLibrary.Prime
import SessionLibrary.Pocklington
import SessionLibrary.Wo
import SessionLibrary.Card
import SessionLibrary.RingTheory
import SessionLibrary.Products

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionANT.Algmisc

/-- The core theorems algmisc.ml uses. -/
def core1 : HolANT.Algmisc.CoreThms1 where
  ADD_CLAUSES := Session.ADD_CLAUSES
  CARD_IMAGE_INJ := Session.CARD_IMAGE_INJ
  CARD_IMAGE_LE := Session.CARD_IMAGE_LE
  CARD_UNIONS_LE := Session.CARD_UNIONS_LE
  CONTRAPOS_THM := Session.CONTRAPOS_THM
  EMPTY_SUBSET := Session.EMPTY_SUBSET
  EVEN_EXISTS := Session.EVEN_EXISTS
  EXP := Session.EXP
  EXP_1 := Session.EXP_1
  EXP_MONO_LE := Session.EXP_MONO_LE
  EXP_ZERO := Session.EXP_ZERO
  EXTENSION := Session.EXTENSION
  FINITE_DELETE := Session.FINITE_DELETE
  FINITE_EMPTY := Session.FINITE_EMPTY
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_PRODUCT_DEPENDENT := Session.FINITE_PRODUCT_DEPENDENT
  FINITE_SING := Session.FINITE_SING
  FINITE_UNION := Session.FINITE_UNION
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FORALL_IN_INSERT := Session.FORALL_IN_INSERT
  FORALL_PAIR_THM := Session.FORALL_PAIR_THM
  FUN_EQ_THM := Session.FUN_EQ_THM
  HAS_SIZE := Session.HAS_SIZE
  HAS_SIZE_IMAGE_INJ := Session.HAS_SIZE_IMAGE_INJ
  HAS_SIZE_NUMSEG_LT := Session.HAS_SIZE_NUMSEG_LT
  IMAGE_o := Session.IMAGE_o
  IMP_CONJ := Session.IMP_CONJ
  INSERT_INSERT := Session.INSERT_INSERT
  INT_ABS_POS := Session.INT_ABS_POS
  INT_DIVIDES_ABS := Session.INT_DIVIDES_ABS
  INT_LE_ANTISYM := Session.INT_LE_ANTISYM
  INT_LE_NEG2 := Session.INT_LE_NEG2
  INT_NOT_LE := Session.INT_NOT_LE
  INT_OF_NUM_EQ := Session.INT_OF_NUM_EQ
  INT_OF_NUM_LT := Session.INT_OF_NUM_LT
  INT_OF_NUM_MUL := Session.INT_OF_NUM_MUL
  INT_OF_NUM_OF_INT := Session.INT_OF_NUM_OF_INT
  INT_OF_NUM_POW := Session.INT_OF_NUM_POW
  INT_POS := Session.INT_POS
  INT_POW_LE := Session.INT_POW_LE
  IN_DELETE := Session.IN_DELETE
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_IMAGE := Session.IN_IMAGE
  IN_INSERT := Session.IN_INSERT
  IN_SING := Session.IN_SING
  IN_UNION := Session.IN_UNION
  ITERATE_CLAUSES := Session.ITERATE_CLAUSES
  ITERATE_DELTA := Session.ITERATE_DELTA
  ITERATE_SING := Session.ITERATE_SING
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LE_0 := Session.LE_0
  LE_ADD_LCANCEL := Session.LE_ADD_LCANCEL
  LE_EXP := Session.LE_EXP
  LE_MULT2 := Session.LE_MULT2
  LE_MULT_LCANCEL := Session.LE_MULT_LCANCEL
  LE_MULT_RCANCEL := Session.LE_MULT_RCANCEL
  LE_REFL := Session.LE_REFL
  LE_TRANS := Session.LE_TRANS
  LT := Session.LT
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  MONOIDAL_REAL_ADD := Session.MONOIDAL_REAL_ADD
  MONO_EXISTS := Session.MONO_EXISTS
  MULT_CLAUSES := Session.MULT_CLAUSES
  NEUTRAL_ADD := Session.NEUTRAL_ADD
  NEUTRAL_REAL_ADD := Session.NEUTRAL_REAL_ADD
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NSUM_CLAUSES := Session.NSUM_CLAUSES
  NSUM_DELETE := Session.NSUM_DELETE
  NSUM_POS_LT_ALL := Session.NSUM_POS_LT_ALL
  NSUM_SING := Session.NSUM_SING
  PAIR_EQ := Session.PAIR_EQ
  REAL_ABS_LE := Session.REAL_ABS_LE
  REAL_ABS_POS := Session.REAL_ABS_POS
  REAL_ARCH_POW := Session.REAL_ARCH_POW
  REAL_ARCH_POW_INV := Session.REAL_ARCH_POW_INV
  REAL_INV_1_LE := Session.REAL_INV_1_LE
  REAL_INV_1_LT := Session.REAL_INV_1_LT
  REAL_INV_INV := Session.REAL_INV_INV
  REAL_INV_LT_1 := Session.REAL_INV_LT_1
  REAL_INV_POW := Session.REAL_INV_POW
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_TRANS := Session.REAL_LE_TRANS
  REAL_LT_01 := Session.REAL_LT_01
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_MIN := Session.REAL_LT_MIN
  REAL_MIN_LE := Session.REAL_MIN_LE
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_ZPOW_0 := Session.REAL_ZPOW_0
  REAL_ZPOW_INV := Session.REAL_ZPOW_INV
  REAL_ZPOW_MONO := Session.REAL_ZPOW_MONO
  REAL_ZPOW_MONO_LT := Session.REAL_ZPOW_MONO_LT
  REAL_ZPOW_NEG := Session.REAL_ZPOW_NEG
  REAL_ZPOW_NUM := Session.REAL_ZPOW_NUM
  REAL_ZPOW_ONE := Session.REAL_ZPOW_ONE
  RIGHT_ADD_DISTRIB := Session.RIGHT_ADD_DISTRIB
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  RIGHT_IMP_EXISTS_THM := Session.RIGHT_IMP_EXISTS_THM
  SELECT_AX := Session.SELECT_AX
  SET_OF_LIST_APPEND := Session.SET_OF_LIST_APPEND
  SKOLEM_THM := Session.SKOLEM_THM
  SUBSET := Session.SUBSET
  SUM_UNION := Session.SUM_UNION
  SUP := Session.SUP
  UNIONS_GSPEC := Session.UNIONS_GSPEC
  UNION_SUBSET := Session.UNION_SUBSET
  int_divides := Session.int_divides
  iterate := Session.iterate
  list_of_seq := Session.listDefs.«list_of_seq»
  nsum := Session.nsum
  num_FINITE := Session.num_FINITE
  num_MAX := Session.num_MAX
  num_divides := Session.num_divides
  o_DEF := Session.o_DEF
  set_of_list := Session.set_of_list
  sum := Session.sum
  support := Session.support

/-- What algmisc.ml uses from Session. -/
def deps : HolANT.Algmisc.AlgmiscDeps where
  new_definition s := do ExceptT.mk (Session.new_definition (← HolLight.q s))
  define s := do ExceptT.mk (Session.define (← HolLight.q s))
  ARITH_RULE t := ExceptT.mk (Session.ARITH_RULE t)
  ARITH_TAC := Session.ARITH_TAC
  new_recursive_definition ax s := do
    ExceptT.mk (Session.new_recursive_definition ax (← HolLight.q s))
  LIST_INDUCT_TAC := Session.LIST_INDUCT_TAC
  ASM_ARITH_TAC := Session.ASM_ARITH_TAC
  MESON ths t := ExceptT.mk (Session.MESON ths t)
  MESON_TAC := Session.MESON_TAC
  ASM_MESON_TAC := Session.ASM_MESON_TAC
  METIS_TAC := Session.METIS_TAC
  ASM_METIS_TAC := Session.ASM_METIS_TAC
  SET_RULE t := ExceptT.mk (Session.SET_RULE t)
  SET_TAC := Session.SET_TAC
  TAUT t := ExceptT.mk (Session.TAUT t)
  ITAUT t := ExceptT.mk (Session.ITAUT t)
  REAL_ARITH t := ExceptT.mk (Session.REAL_ARITH t)
  REAL_FIELD t := ExceptT.mk (Session.REAL_FIELD t)
  REAL_ARITH_TAC := Session.REAL_ARITH_TAC
  ASM_REAL_ARITH_TAC := Session.ASM_REAL_ARITH_TAC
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
  basic_ss := Session.basic_ss
  INTEGER_MOD_RING_RED_CONV := SessionLibrary.RingTheory.INTEGER_MOD_RING_RED_CONV
  NUM_SUB_CONV := Session.NUM_SUB_CONV
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  NUM_EQ_CONV := Session.NUM_EQ_CONV
  NUM_DIV_CONV := Session.NUM_DIV_CONV
  EXP_MOD_CONV := Session.EXP_MOD_CONV
  EXPAND_CASES_CONV := Session.EXPAND_CASES_CONV
  DIVIDES_CONV := SessionLibrary.Prime.DIVIDES_CONV
  COPRIME_CONV := SessionLibrary.Prime.COPRIME_CONV
  SELECT_CONV t := pure (Session.SELECT_CONV t)
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in algmisc.ml order. -/
initialize BAlgmisc : HolANT.Algmisc.Algmisc ←
  ioB "setupAlgmisc" (HolANT.Algmisc.setupAlgmisc deps).run

-- Algmisc
def UPPER_BOUND_FINITE_SET_INT : thm := BAlgmisc.UPPER_BOUND_FINITE_SET_INT
def HAS_SIZE_INT_SEG_LT : thm := BAlgmisc.HAS_SIZE_INT_SEG_LT
def NUM_ROOT_FLOOR : thm := BAlgmisc.NUM_ROOT_FLOOR
def INT_DIVIDES_NUM_OF_INT_ABS : thm := BAlgmisc.INT_DIVIDES_NUM_OF_INT_ABS
def NUM_OF_INT_ABS_POW : thm := BAlgmisc.NUM_OF_INT_ABS_POW
def FORALL_LT_2 : thm := BAlgmisc.FORALL_LT_2
def REAL_ZPOW_MONO_LE_EQ : thm := BAlgmisc.REAL_ZPOW_MONO_LE_EQ
def REAL_ZPOW_MONO_LT_EQ : thm := BAlgmisc.REAL_ZPOW_MONO_LT_EQ
def REAL_ZPOW_INJ : thm := BAlgmisc.REAL_ZPOW_INJ
def REAL_ZPOW_EQ_1_LT : thm := BAlgmisc.REAL_ZPOW_EQ_1_LT
def REAL_ZPOW_LE_1_EQ : thm := BAlgmisc.REAL_ZPOW_LE_1_EQ
def REAL_ZPOW_LT_1_EQ : thm := BAlgmisc.REAL_ZPOW_LT_1_EQ
def REAL_ZPOW_1_LE_EQ : thm := BAlgmisc.REAL_ZPOW_1_LE_EQ
def REAL_ZPOW_1_LT_EQ : thm := BAlgmisc.REAL_ZPOW_1_LT_EQ
def FINITE_IMAGE_FACTOR : thm := BAlgmisc.FINITE_IMAGE_FACTOR
def HAS_SIZE_IMAGE_SAME_FIBRES : thm := BAlgmisc.HAS_SIZE_IMAGE_SAME_FIBRES
def CARD_PRODUCT_DEPENDENT_LE : thm := BAlgmisc.CARD_PRODUCT_DEPENDENT_LE
def CARD_IMAGE_EQ_FIBRES : thm := BAlgmisc.CARD_IMAGE_EQ_FIBRES
def FINITE_EVENTUALLY_FORALL : thm := BAlgmisc.FINITE_EVENTUALLY_FORALL
def EXP_DOMINATES_LINEAR : thm := BAlgmisc.EXP_DOMINATES_LINEAR
def TWICE_LE_EXP : thm := BAlgmisc.TWICE_LE_EXP
def REAL_MAX_LMUL_POS : thm := BAlgmisc.REAL_MAX_LMUL_POS
def LIST_OF_SEQ_EQ_ON : thm := BAlgmisc.LIST_OF_SEQ_EQ_ON
def SET_OF_LIST_LIST_OF_SEQ : thm := BAlgmisc.SET_OF_LIST_LIST_OF_SEQ
def EVEN_INT_DIVIDES_2 : thm := BAlgmisc.EVEN_INT_DIVIDES_2
def REAL_ZPOW_MONO_INV : thm := BAlgmisc.REAL_ZPOW_MONO_INV
def REAL_ZPOW_MONO_INV_LE_EQ : thm := BAlgmisc.REAL_ZPOW_MONO_INV_LE_EQ
def REAL_ZPOW_MONO_INV_LT_EQ : thm := BAlgmisc.REAL_ZPOW_MONO_INV_LT_EQ
def REAL_ZPOW_INJ_GEN : thm := BAlgmisc.REAL_ZPOW_INJ_GEN
def REAL_ZPOW_EQ_1 : thm := BAlgmisc.REAL_ZPOW_EQ_1
def REAL_POW_INJ : thm := BAlgmisc.REAL_POW_INJ
def REAL_ARCH_ZPOW : thm := BAlgmisc.REAL_ARCH_ZPOW
def REAL_ARCH_ZPOW_INV : thm := BAlgmisc.REAL_ARCH_ZPOW_INV
def REAL_LE_LMUL_ABS : thm := BAlgmisc.REAL_LE_LMUL_ABS
def INVOLUTION_SECTION_NOFIXPOINTS : thm := BAlgmisc.INVOLUTION_SECTION_NOFIXPOINTS
def ITERATE_DOUBLETON : thm := BAlgmisc.ITERATE_DOUBLETON
def SUM_DELTA_GEN : thm := BAlgmisc.SUM_DELTA_GEN
def SUM_BOUNDED_TAIL : thm := BAlgmisc.SUM_BOUNDED_TAIL
def LOWER_BOUND_FINITE_SET_REAL_POS : thm := BAlgmisc.LOWER_BOUND_FINITE_SET_REAL_POS
def NSUM_EQ_2 : thm := BAlgmisc.NSUM_EQ_2

/-- `needs "ANT/algmisc.ml"`: already done by importing this module. -/
def ensureAlgmisc : IO Unit := pure ()

end SessionANT.Algmisc

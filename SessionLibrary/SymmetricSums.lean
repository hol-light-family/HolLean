/- ---------------------------------------------------------------------- -/
/- Session wiring for Library/symmetric_sums.ml.                          -/
/- ---------------------------------------------------------------------- -/
/- File: SessionLibrary/SymmetricSums.lean

  The session half of the symmetric_sums.ml translation: it supplies
  HolLibrary.SymmetricSums's dependencies from Session and
  SessionLibrary.RingTheory, and exports every name under its HOL Light
  name.  Importing this module is `needs "Library/symmetric_sums.ml"`; its
  `needs` of ringtheory.ml is the import of that module.  The bundles are
  built by `initialize` when the module is loaded, in file order.
-/

import Session
import HolLibrary.SymmetricSums
import SessionLibrary.RingTheory

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionLibrary.SymmetricSums

/-- The core theorems symmetric_sums.ml uses. -/
def core1 : HolLibrary.SymmetricSums.CoreThms1 where
  ADD1 := Session.ADD1
  ADD_SUB := Session.ADD_SUB
  ARITH_EQ := Session.ARITH_EQ
  CARD_CLAUSES := Session.CARD_CLAUSES
  CARD_DELETE := Session.CARD_DELETE
  CARD_DIFF := Session.CARD_DIFF
  CARD_SUBSET := Session.CARD_SUBSET
  CARD_SUBSET_EQ := Session.CARD_SUBSET_EQ
  DISJOINT := Session.DISJOINT
  EMPTY_DIFF := Session.EMPTY_DIFF
  EQ_TRANS := Session.EQ_TRANS
  EVEN := Session.EVEN
  EXTENSION := Session.EXTENSION
  FACT := Session.FACT
  FINITE_DELETE := Session.FINITE_DELETE
  FINITE_DIFF := Session.FINITE_DIFF
  FINITE_EMPTY := Session.FINITE_EMPTY
  FINITE_FUNSPACE := Session.FINITE_FUNSPACE
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_POWERSET := Session.FINITE_POWERSET
  FINITE_RESTRICTED_POWERSET := Session.FINITE_RESTRICTED_POWERSET
  FINITE_SUBSET := Session.FINITE_SUBSET
  FINITE_UNION := Session.FINITE_UNION
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FORALL_IN_INSERT := Session.FORALL_IN_INSERT
  FUN_EQ_THM := Session.FUN_EQ_THM
  HAS_SIZE := Session.HAS_SIZE
  HAS_SIZE_0 := Session.HAS_SIZE_0
  HAS_SIZE_IMAGE_INJ_EQ := Session.HAS_SIZE_IMAGE_INJ_EQ
  IMP_CONJ := Session.IMP_CONJ
  IMP_IMP := Session.IMP_IMP
  INSERT_DELETE := Session.INSERT_DELETE
  IN_DELETE := Session.IN_DELETE
  IN_DIFF := Session.IN_DIFF
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_IMAGE := Session.IN_IMAGE
  IN_INTER := Session.IN_INTER
  IN_NUMSEG := Session.IN_NUMSEG
  IN_SING := Session.IN_SING
  IN_SUBRING_PRODUCT := SessionLibrary.RingTheory.«IN_SUBRING_PRODUCT»
  IN_SUBRING_SUM := SessionLibrary.RingTheory.«IN_SUBRING_SUM»
  IN_UNION := Session.IN_UNION
  LE_0 := Session.LE_0
  LE_EXISTS := Session.LE_EXISTS
  LE_REFL := Session.LE_REFL
  LE_TRANS := Session.LE_TRANS
  MULT_CLAUSES := Session.MULT_CLAUSES
  MULT_EQ_0 := Session.MULT_EQ_0
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_SUC := Session.NOT_SUC
  NSUM_ADD := Session.NSUM_ADD
  NSUM_DELTA := Session.NSUM_DELTA
  NSUM_EQ := Session.NSUM_EQ
  NSUM_EQ_0_IFF_NUMSEG := Session.NSUM_EQ_0_IFF_NUMSEG
  NSUM_POS_BOUND := Session.NSUM_POS_BOUND
  ONE := Session.ONE
  POWERSET_CLAUSES := Session.POWERSET_CLAUSES
  RING_1 := SessionLibrary.RingTheory.«RING_1»
  RING_ADD := SessionLibrary.RingTheory.«RING_ADD»
  RING_ADD_ASSOC := SessionLibrary.RingTheory.«RING_ADD_ASSOC»
  RING_ADD_RZERO := SessionLibrary.RingTheory.«RING_ADD_RZERO»
  RING_ADD_SYM := SessionLibrary.RingTheory.«RING_ADD_SYM»
  RING_HOMOMORPHISM_PRODUCT := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_PRODUCT»
  RING_HOMOMORPHISM_SUM := SessionLibrary.RingTheory.«RING_HOMOMORPHISM_SUM»
  RING_INV := SessionLibrary.RingTheory.«RING_INV»
  RING_INV_1 := SessionLibrary.RingTheory.«RING_INV_1»
  RING_INV_MUL := SessionLibrary.RingTheory.«RING_INV_MUL»
  RING_MUL := SessionLibrary.RingTheory.«RING_MUL»
  RING_MUL_ASSOC := SessionLibrary.RingTheory.«RING_MUL_ASSOC»
  RING_MUL_LCANCEL := SessionLibrary.RingTheory.«RING_MUL_LCANCEL»
  RING_MUL_LID := SessionLibrary.RingTheory.«RING_MUL_LID»
  RING_MUL_LINV := SessionLibrary.RingTheory.«RING_MUL_LINV»
  RING_MUL_LNEG := SessionLibrary.RingTheory.«RING_MUL_LNEG»
  RING_MUL_LZERO := SessionLibrary.RingTheory.«RING_MUL_LZERO»
  RING_MUL_RID := SessionLibrary.RingTheory.«RING_MUL_RID»
  RING_MUL_RINV := SessionLibrary.RingTheory.«RING_MUL_RINV»
  RING_MUL_RZERO := SessionLibrary.RingTheory.«RING_MUL_RZERO»
  RING_NEG := SessionLibrary.RingTheory.«RING_NEG»
  RING_OF_NUM := SessionLibrary.RingTheory.«RING_OF_NUM»
  RING_OF_NUM_0 := SessionLibrary.RingTheory.«RING_OF_NUM_0»
  RING_OF_NUM_1 := SessionLibrary.RingTheory.«RING_OF_NUM_1»
  RING_OF_NUM_MUL := SessionLibrary.RingTheory.«RING_OF_NUM_MUL»
  RING_OF_NUM_NSUM := SessionLibrary.RingTheory.«RING_OF_NUM_NSUM»
  RING_POW := SessionLibrary.RingTheory.«RING_POW»
  RING_POW_NEG := SessionLibrary.RingTheory.«RING_POW_NEG»
  RING_POW_ONE := SessionLibrary.RingTheory.«RING_POW_ONE»
  RING_PRODUCT := SessionLibrary.RingTheory.«RING_PRODUCT»
  RING_PRODUCT_1 := SessionLibrary.RingTheory.«RING_PRODUCT_1»
  RING_PRODUCT_CLAUSES := SessionLibrary.RingTheory.«RING_PRODUCT_CLAUSES»
  RING_PRODUCT_CONST := SessionLibrary.RingTheory.«RING_PRODUCT_CONST»
  RING_PRODUCT_EQ := SessionLibrary.RingTheory.«RING_PRODUCT_EQ»
  RING_PRODUCT_EQ_1 := SessionLibrary.RingTheory.«RING_PRODUCT_EQ_1»
  RING_PRODUCT_IMAGE := SessionLibrary.RingTheory.«RING_PRODUCT_IMAGE»
  RING_PRODUCT_MUL := SessionLibrary.RingTheory.«RING_PRODUCT_MUL»
  RING_SUM := SessionLibrary.RingTheory.«RING_SUM»
  RING_SUM_ADD := SessionLibrary.RingTheory.«RING_SUM_ADD»
  RING_SUM_CLAUSES := SessionLibrary.RingTheory.«RING_SUM_CLAUSES»
  RING_SUM_CLAUSES_LEFT := SessionLibrary.RingTheory.«RING_SUM_CLAUSES_LEFT»
  RING_SUM_CLAUSES_NUMSEG := SessionLibrary.RingTheory.«RING_SUM_CLAUSES_NUMSEG»
  RING_SUM_EQ := SessionLibrary.RingTheory.«RING_SUM_EQ»
  RING_SUM_EQ_0 := SessionLibrary.RingTheory.«RING_SUM_EQ_0»
  RING_SUM_EQ_GENERAL_INVERSES := SessionLibrary.RingTheory.«RING_SUM_EQ_GENERAL_INVERSES»
  RING_SUM_IMAGE := SessionLibrary.RingTheory.«RING_SUM_IMAGE»
  RING_SUM_IMAGE_GEN := SessionLibrary.RingTheory.«RING_SUM_IMAGE_GEN»
  RING_SUM_LMUL := SessionLibrary.RingTheory.«RING_SUM_LMUL»
  RING_SUM_NEG := SessionLibrary.RingTheory.«RING_SUM_NEG»
  RING_SUM_NUMSEG_SHIFT_SUC := SessionLibrary.RingTheory.«RING_SUM_NUMSEG_SHIFT_SUC»
  RING_SUM_OFFSET := SessionLibrary.RingTheory.«RING_SUM_OFFSET»
  RING_SUM_RMUL := SessionLibrary.RingTheory.«RING_SUM_RMUL»
  RING_SUM_SING := SessionLibrary.RingTheory.«RING_SUM_SING»
  RING_SUM_SUPERSET := SessionLibrary.RingTheory.«RING_SUM_SUPERSET»
  RING_SUM_SWAP := SessionLibrary.RingTheory.«RING_SUM_SWAP»
  RING_SUM_UNION := SessionLibrary.RingTheory.«RING_SUM_UNION»
  RING_UNIT_IMP_REGULAR := SessionLibrary.RingTheory.«RING_UNIT_IMP_REGULAR»
  SING_GSPEC := Session.SING_GSPEC
  SUBSET := Session.SUBSET
  SUBSET_EMPTY := Session.SUBSET_EMPTY
  SUBSET_IMAGE := Session.SUBSET_IMAGE
  SUBSET_NUMSEG := Session.SUBSET_NUMSEG
  SUBSET_REFL := Session.SUBSET_REFL
  SUB_0 := Session.SUB_0
  SUB_REFL := Session.SUB_REFL
  SUB_SUC := Session.SUB_SUC
  SUC_SUB1 := Session.SUC_SUB1
  SWAP_FORALL_THM := Session.SWAP_FORALL_THM
  UNION_EMPTY := Session.UNION_EMPTY
  num_CASES := Session.num_CASES
  num_INDUCTION := Session.num_INDUCTION
  num_WF := Session.num_WF
  o_THM := Session.o_THM
  ring_of_num := SessionLibrary.RingTheory.«ring_of_num»
  ring_pow := SessionLibrary.RingTheory.«ring_pow»
  ring_sub := SessionLibrary.RingTheory.«ring_sub»

/-- What symmetric_sums.ml uses from Session. -/
def deps : HolLibrary.SymmetricSums.SymmetricSumsDeps where
  new_definition s := do ExceptT.mk (Session.new_definition (← HolLight.q s))
  RING_RULE t := ExceptT.mk (SessionLibrary.RingTheory.RING_RULE t)
  ARITH_RULE t := ExceptT.mk (Session.ARITH_RULE t)
  ARITH_TAC := Session.ARITH_TAC
  ASM_ARITH_TAC := Session.ASM_ARITH_TAC
  MESON ths t := ExceptT.mk (Session.MESON ths t)
  ASM_MESON_TAC := Session.ASM_MESON_TAC
  SET_RULE t := ExceptT.mk (Session.SET_RULE t)
  SET_TAC := Session.SET_TAC
  INDUCT_TAC := Session.INDUCT_TAC
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in symmetric_sums.ml order. -/
initialize BEsymm : HolLibrary.SymmetricSums.Esymm ←
  ioB "setupEsymm" (HolLibrary.SymmetricSums.setupEsymm deps).run
initialize BNewton : HolLibrary.SymmetricSums.Newton ←
  ioB "setupNewton" (HolLibrary.SymmetricSums.setupNewton deps BEsymm).run
initialize BExponential : HolLibrary.SymmetricSums.Exponential ←
  ioB "setupExponential" (HolLibrary.SymmetricSums.setupExponential deps BEsymm BNewton).run

-- Esymm
def RING_PRODUCT_ADD_POWERSET : thm := BEsymm.RING_PRODUCT_ADD_POWERSET
def RING_SUM_POWERSET_HAS_SIZE : thm := BEsymm.RING_SUM_POWERSET_HAS_SIZE
def ring_esymm : thm := BEsymm.ring_esymm
def RING_ESYMM : thm := BEsymm.RING_ESYMM
def RING_ESYMM_EQ : thm := BEsymm.RING_ESYMM_EQ
def RING_ESYMM_0 : thm := BEsymm.RING_ESYMM_0
def RING_ESYMM_TRIVIAL : thm := BEsymm.RING_ESYMM_TRIVIAL
def RING_ESYMM_EMPTY : thm := BEsymm.RING_ESYMM_EMPTY
def RING_ESYMM_INSERT : thm := BEsymm.RING_ESYMM_INSERT
def RING_ESYMM_DELETE : thm := BEsymm.RING_ESYMM_DELETE
def RING_ESYMM_1 : thm := BEsymm.RING_ESYMM_1
def RING_ESYMM_CARD : thm := BEsymm.RING_ESYMM_CARD
def RING_ESYMM_IMAGE : thm := BEsymm.RING_ESYMM_IMAGE
def RING_ESYMM_LMUL : thm := BEsymm.RING_ESYMM_LMUL
def RING_ESYMM_NEG : thm := BEsymm.RING_ESYMM_NEG
def RING_ESYMM_IN_SUBRING : thm := BEsymm.RING_ESYMM_IN_SUBRING
def RING_HOMOMORPHISM_ESYMM : thm := BEsymm.RING_HOMOMORPHISM_ESYMM
def RING_PRODUCT_ONE_ADD_ESYMM : thm := BEsymm.RING_PRODUCT_ONE_ADD_ESYMM
def RING_PRODUCT_SUB_ESYMM : thm := BEsymm.RING_PRODUCT_SUB_ESYMM
def RING_PRODUCT_ONE_SUB_ESYMM : thm := BEsymm.RING_PRODUCT_ONE_SUB_ESYMM

-- Newton
def RING_ESYMM_UNION : thm := BNewton.RING_ESYMM_UNION
def RING_ESYMM_SUM_DELETE : thm := BNewton.RING_ESYMM_SUM_DELETE
def RING_SUM_MUL_ESYMM_DELETE : thm := BNewton.RING_SUM_MUL_ESYMM_DELETE
def RING_ESYMM_NEWTON_SUC : thm := BNewton.RING_ESYMM_NEWTON_SUC
def RING_ESYMM_NEWTON : thm := BNewton.RING_ESYMM_NEWTON
def RING_ESYMM_NEWTON_INV : thm := BNewton.RING_ESYMM_NEWTON_INV
def RING_NEWTON_RECURSION_UNIQUE : thm := BNewton.RING_NEWTON_RECURSION_UNIQUE
def RING_ESYMM_NEWTON_UNIQUE : thm := BNewton.RING_ESYMM_NEWTON_UNIQUE
def RING_ESYMM_EQ_POWER_SUMS : thm := BNewton.RING_ESYMM_EQ_POWER_SUMS

-- Exponential
def NSUM_WEIGHTED_TERM_LE : thm := BExponential.NSUM_WEIGHTED_TERM_LE
def FINITE_WEIGHTED_MULTIPLICITIES : thm := BExponential.FINITE_WEIGHTED_MULTIPLICITIES
def RING_EXPONENTIAL_SHIFT : thm := BExponential.RING_EXPONENTIAL_SHIFT
def RING_EXPONENTIAL_RECURSION : thm := BExponential.RING_EXPONENTIAL_RECURSION
def RING_EXPONENTIAL_FORMULA : thm := BExponential.RING_EXPONENTIAL_FORMULA
def RING_SUM_WEIGHTED_MULTIPLICITIES : thm := BExponential.RING_SUM_WEIGHTED_MULTIPLICITIES
def RING_ESYMM_POWER_SUM_EXPANSION : thm := BExponential.RING_ESYMM_POWER_SUM_EXPANSION
def RING_PRODUCT_ONE_SUB_POWER_SUM_EXPANSION : thm := BExponential.RING_PRODUCT_ONE_SUB_POWER_SUM_EXPANSION

/-- `needs "Library/symmetric_sums.ml"`: already done by importing this module. -/
def ensureSymmetricSums : IO Unit := pure ()

end SessionLibrary.SymmetricSums

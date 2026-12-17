/- ---------------------------------------------------------------------- -/
/- Session wiring for Library/multiplicative.ml.                    -/
/- ---------------------------------------------------------------------- -/
/- File: SessionLibrary/Multiplicative.lean

  The session half of the multiplicative.ml translation: it supplies
  HolLibrary.Multiplicative's dependencies from Session and
  SessionLibrary.Products, Iter, Prime and Pocklington, and exports every
  name under its HOL Light name.  Importing this module is
  `needs "Library/multiplicative.ml"`; its `needs` of products.ml, iter.ml,
  prime.ml and pocklington.ml are the imports of those modules.  The bundles
  are built by `initialize` when the module is loaded, in file order.
-/

import Session
import HolLibrary.Multiplicative
import SessionLibrary.Products
import SessionLibrary.Iter
import SessionLibrary.Prime
import SessionLibrary.Pocklington

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionLibrary.Multiplicative

/-- The core theorems multiplicative.ml uses. -/
def core1 : HolLibrary.Multiplicative.CoreThms1 where
  ADD_CLAUSES := Session.ADD_CLAUSES
  ADD_SUB := Session.ADD_SUB
  ARITH_EQ := Session.ARITH_EQ
  CARD_CLAUSES := Session.CARD_CLAUSES
  CARD_SING := Session.CARD_SING
  CARD_UNION_EQ := Session.CARD_UNION_EQ
  CHINESE_REMAINDER_USUAL := SessionLibrary.Pocklington.«CHINESE_REMAINDER_USUAL»
  COND_SWAP := Session.COND_SWAP
  CONG_CHINESE_EQ := SessionLibrary.Pocklington.«CONG_CHINESE_EQ»
  CONG_DIVIDES_MODULUS := SessionLibrary.Pocklington.«CONG_DIVIDES_MODULUS»
  CONG_MOD_1 := SessionLibrary.Pocklington.«CONG_MOD_1»
  CONG_TRANS := SessionLibrary.Pocklington.«CONG_TRANS»
  CONTRAPOS_THM := Session.CONTRAPOS_THM
  COPRIME_0 := SessionLibrary.Prime.«COPRIME_0»
  COPRIME_DIVISORS := SessionLibrary.Prime.«COPRIME_DIVISORS»
  COPRIME_DIVPROD := SessionLibrary.Prime.«COPRIME_DIVPROD»
  COPRIME_GCD := SessionLibrary.Prime.«COPRIME_GCD»
  COPRIME_NPRODUCT := SessionLibrary.Prime.«COPRIME_NPRODUCT»
  COPRIME_PRIME := SessionLibrary.Prime.«COPRIME_PRIME»
  COPRIME_PRIME_EQ := SessionLibrary.Prime.«COPRIME_PRIME_EQ»
  COPRIME_SYM := SessionLibrary.Prime.«COPRIME_SYM»
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  DISJOINT := Session.DISJOINT
  DIVIDES_0 := SessionLibrary.Prime.«DIVIDES_0»
  DIVIDES_1 := SessionLibrary.Prime.«DIVIDES_1»
  DIVIDES_ANTISYM := Session.DIVIDES_ANTISYM
  DIVIDES_DIVIDES_DIV := Session.DIVIDES_DIVIDES_DIV
  DIVIDES_DIV_MULT := Session.DIVIDES_DIV_MULT
  DIVIDES_LE := Session.DIVIDES_LE
  DIVIDES_LMUL2_EQ := SessionLibrary.Prime.«DIVIDES_LMUL2_EQ»
  DIVIDES_MUL2 := SessionLibrary.Prime.«DIVIDES_MUL2»
  DIVIDES_ONE := Session.DIVIDES_ONE
  DIVIDES_PRIMEPOW := SessionLibrary.Prime.«DIVIDES_PRIMEPOW»
  DIVIDES_PRIME_PRIME := SessionLibrary.Prime.«DIVIDES_PRIME_PRIME»
  DIVIDES_REFL := SessionLibrary.Prime.«DIVIDES_REFL»
  DIVIDES_RMUL := SessionLibrary.Prime.«DIVIDES_RMUL»
  DIVIDES_TRANS := SessionLibrary.Prime.«DIVIDES_TRANS»
  DIVIDES_ZERO := SessionLibrary.Prime.«DIVIDES_ZERO»
  DIVISION_DECOMP := SessionLibrary.Prime.«DIVISION_DECOMP»
  DIV_0 := Session.DIV_0
  DIV_1 := Session.DIV_1
  DIV_EQ_0 := Session.DIV_EQ_0
  DIV_MULT := Session.DIV_MULT
  DIV_REFL := Session.DIV_REFL
  EMPTY_GSPEC := Session.EMPTY_GSPEC
  EQ_ADD_LCANCEL_0 := Session.EQ_ADD_LCANCEL_0
  EQ_ADD_RCANCEL_0 := Session.EQ_ADD_RCANCEL_0
  EQ_EXP := Session.EQ_EXP
  EQ_PRIMEPOW := SessionLibrary.Prime.«EQ_PRIMEPOW»
  EQ_TRANS := Session.EQ_TRANS
  ETA_AX := Session.ETA_AX
  EXISTS_PAIR_THM := Session.EXISTS_PAIR_THM
  EXISTS_UNIQUE_DEF := Session.EXISTS_UNIQUE_DEF
  EXP := Session.EXP
  EXP_1 := Session.EXP_1
  EXP_ADD := Session.EXP_ADD
  EXP_EQ_0 := Session.EXP_EQ_0
  EXP_EXP := Session.EXP_EXP
  EXP_MONO_LE_IMP := Session.EXP_MONO_LE_IMP
  EXP_ONE := Session.EXP_ONE
  EXTENSION := Session.EXTENSION
  FINITE_COMMON_DIVISORS_EQ := SessionLibrary.Prime.«FINITE_COMMON_DIVISORS_EQ»
  FINITE_DELETE := Session.FINITE_DELETE
  FINITE_DIVISORS := SessionLibrary.Prime.«FINITE_DIVISORS»
  FINITE_EMPTY := Session.FINITE_EMPTY
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_NUMSEG_LE := Session.FINITE_NUMSEG_LE
  FINITE_RULES := Session.FINITE_RULES
  FINITE_SPECIAL_DIVISORS := SessionLibrary.Prime.«FINITE_SPECIAL_DIVISORS»
  FINITE_SUBSET := Session.FINITE_SUBSET
  FORALL_IN_INSERT := Session.FORALL_IN_INSERT
  FORALL_PAIR_THM := Session.FORALL_PAIR_THM
  GCD_1 := SessionLibrary.Prime.«GCD_1»
  GCD_COPRIME_EXISTS := SessionLibrary.Prime.«GCD_COPRIME_EXISTS»
  GCD_LMUL := SessionLibrary.Prime.«GCD_LMUL»
  GCD_SYM := SessionLibrary.Prime.«GCD_SYM»
  GCD_ZERO := SessionLibrary.Prime.«GCD_ZERO»
  IMP_CONJ := Session.IMP_CONJ
  IMP_IMP := Session.IMP_IMP
  INDEX_EQ_0 := SessionLibrary.Prime.«INDEX_EQ_0»
  INDEX_EXP := SessionLibrary.Prime.«INDEX_EXP»
  INDEX_GCD := SessionLibrary.Prime.«INDEX_GCD»
  INDEX_LCM := SessionLibrary.Prime.«INDEX_LCM»
  INDEX_MUL := SessionLibrary.Prime.«INDEX_MUL»
  INDEX_REFL := SessionLibrary.Prime.«INDEX_REFL»
  INDEX_ZERO := SessionLibrary.Prime.«INDEX_ZERO»
  INDUCT_COPRIME_STRONG := SessionLibrary.Prime.«INDUCT_COPRIME_STRONG»
  INFINITE := Session.INFINITE
  IN_DELETE := Session.IN_DELETE
  IN_ELIM_PAIR_THM := Session.IN_ELIM_PAIR_THM
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_IMAGE := Session.IN_IMAGE
  IN_INSERT := Session.IN_INSERT
  IN_INTER := Session.IN_INTER
  IN_NUMSEG := Session.IN_NUMSEG
  IN_SING := Session.IN_SING
  IN_UNIV := Session.IN_UNIV
  LCM_0 := SessionLibrary.Prime.«LCM_0»
  LCM_DIVIDES := SessionLibrary.Prime.«LCM_DIVIDES»
  LCM_ZERO := SessionLibrary.Prime.«LCM_ZERO»
  LE := Session.LE
  LE_0 := Session.LE_0
  LE_1 := Session.LE_1
  LE_EXP := Session.LE_EXP
  LE_REFL := Session.LE_REFL
  LE_TRANS := Session.LE_TRANS
  MAX := Session.MAX
  MIN := Session.MIN
  MONO_EXISTS := Session.MONO_EXISTS
  MONO_FORALL := Session.MONO_FORALL
  MULT_AC := Session.MULT_AC
  MULT_ASSOC := Session.MULT_ASSOC
  MULT_CLAUSES := Session.MULT_CLAUSES
  MULT_EQ_0 := Session.MULT_EQ_0
  MULT_EQ_1 := Session.MULT_EQ_1
  MULT_EXP := Session.MULT_EXP
  MULT_SYM := Session.MULT_SYM
/-- The core theorems multiplicative.ml uses. -/
def core2 : HolLibrary.Multiplicative.CoreThms2 where
  NEUTRAL_ADD := Session.NEUTRAL_ADD
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_LT := Session.NOT_LT
  NOT_SUC := Session.NOT_SUC
  NPRODUCT_CLAUSES := Session.NPRODUCT_CLAUSES
  NPRODUCT_DELETE := SessionLibrary.Products.«NPRODUCT_DELETE»
  NPRODUCT_EQ := SessionLibrary.Products.«NPRODUCT_EQ»
  NPRODUCT_MUL := SessionLibrary.Products.«NPRODUCT_MUL»
  NPRODUCT_SING := SessionLibrary.Products.«NPRODUCT_SING»
  NPRODUCT_SUPERSET := SessionLibrary.Products.«NPRODUCT_SUPERSET»
  NPRODUCT_UNION := SessionLibrary.Products.«NPRODUCT_UNION»
  NSUM_0 := Session.NSUM_0
  NSUM_CLAUSES := Session.NSUM_CLAUSES
  NSUM_CONST := Session.NSUM_CONST
  NSUM_CONST_NUMSEG := Session.NSUM_CONST_NUMSEG
  NSUM_EQ_GENERAL := Session.NSUM_EQ_GENERAL
  NSUM_EQ_GENERAL_INVERSES := Session.NSUM_EQ_GENERAL_INVERSES
  NSUM_IMAGE := Session.NSUM_IMAGE
  NSUM_LE_NUMSEG := Session.NSUM_LE_NUMSEG
  NSUM_LMUL := Session.NSUM_LMUL
  NSUM_NSUM_PRODUCT := Session.NSUM_NSUM_PRODUCT
  NSUM_RMUL := Session.NSUM_RMUL
  NSUM_SING := Session.NSUM_SING
  NSUM_SUBSET_SIMPLE := Session.NSUM_SUBSET_SIMPLE
  PAIRWISE_INSERT := Session.PAIRWISE_INSERT
  PAIR_EQ := Session.PAIR_EQ
  PHI_0 := SessionLibrary.Pocklington.«PHI_0»
  PHI_1 := SessionLibrary.Pocklington.«PHI_1»
  PHI_MULTIPLICATIVE := SessionLibrary.Pocklington.«PHI_MULTIPLICATIVE»
  PHI_PRIMEPOW := SessionLibrary.Pocklington.«PHI_PRIMEPOW»
  PHI_PRIMEPOW_ALT := SessionLibrary.Pocklington.«PHI_PRIMEPOW_ALT»
  PRIME_0 := SessionLibrary.Prime.«PRIME_0»
  PRIME_1 := SessionLibrary.Prime.«PRIME_1»
  PRIME_DIVEXP_EQ := SessionLibrary.Prime.«PRIME_DIVEXP_EQ»
  PRIME_DIVPROD_EQ := SessionLibrary.Prime.«PRIME_DIVPROD_EQ»
  PRIME_IMP_NZ := SessionLibrary.Prime.«PRIME_IMP_NZ»
  PRIME_IMP_SQUAREFREE := SessionLibrary.Pocklington.«PRIME_IMP_SQUAREFREE»
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_POW := Session.REAL_ABS_POW
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ADD_RINV := Session.REAL_ADD_RINV
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LZERO := Session.REAL_MUL_LZERO
  REAL_MUL_RID := Session.REAL_MUL_RID
  REAL_MUL_RZERO := Session.REAL_MUL_RZERO
  REAL_MUL_SYM := Session.REAL_MUL_SYM
  REAL_OF_NUM_POW := Session.REAL_OF_NUM_POW
  REAL_OF_NUM_SUM := Session.REAL_OF_NUM_SUM
  REAL_POW_ADD := Session.REAL_POW_ADD
  REAL_POW_ONE := Session.REAL_POW_ONE
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  SING_GSPEC := Session.SING_GSPEC
  SING_SUBSET := Session.SING_SUBSET
  SQUAREFREE_0 := SessionLibrary.Pocklington.«SQUAREFREE_0»
  SQUAREFREE_1 := SessionLibrary.Pocklington.«SQUAREFREE_1»
  SQUAREFREE_EXP := SessionLibrary.Pocklington.«SQUAREFREE_EXP»
  SQUAREFREE_MUL := SessionLibrary.Pocklington.«SQUAREFREE_MUL»
  SQUAREFREE_PRIME := SessionLibrary.Pocklington.«SQUAREFREE_PRIME»
  SUBSET := Session.SUBSET
  SUC_SUB1 := Session.SUC_SUB1
  SUM_CLAUSES := Session.SUM_CLAUSES
  SUM_EQ_GENERAL := Session.SUM_EQ_GENERAL
  SUM_EQ_GENERAL_INVERSES := Session.SUM_EQ_GENERAL_INVERSES
  SUM_LMUL := Session.SUM_LMUL
  SUM_SING := Session.SUM_SING
  SUM_SUM_PRODUCT := Session.SUM_SUM_PRODUCT
  SUM_SUPERSET := Session.SUM_SUPERSET
  divides := Session.divides
  iterate := Session.iterate
  nsum := Session.nsum
  num_INFINITE := Session.num_INFINITE
  num_WF := Session.num_WF
  o_DEF := Session.o_DEF
  prime := Session.prime
  real_pow := Session.real_pow
  support := Session.support
/-- The core theorems multiplicative.ml uses. -/
def core3 : HolLibrary.Multiplicative.CoreThms3 where
/-- The core theorems multiplicative.ml uses. -/
def core4 : HolLibrary.Multiplicative.CoreThms4 where

/-- What multiplicative.ml uses from Session. -/
def deps : HolLibrary.Multiplicative.MultiplicativeDeps where
  new_definition s := do ExceptT.mk (Session.new_definition (← HolLight.q s))
  prioritize_real := Session.prioritize_real
  ARITH_RULE t := ExceptT.mk (Session.ARITH_RULE t)
  ARITH_TAC := Session.ARITH_TAC
  NUMBER_RULE t := ExceptT.mk (Session.NUMBER_RULE t)
  NUMBER_TAC := Session.NUMBER_TAC
  MESON ths t := ExceptT.mk (Session.MESON ths t)
  MESON_TAC := Session.MESON_TAC
  ASM_MESON_TAC := Session.ASM_MESON_TAC
  SET_RULE t := ExceptT.mk (Session.SET_RULE t)
  SET_TAC := Session.SET_TAC
  REAL_ARITH_TAC := Session.REAL_ARITH_TAC2
  INDUCT_TAC := Session.INDUCT_TAC
  GEN_BETA_CONV := Session.GEN_BETA_CONV
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  ASM_ARITH_TAC := Session.ASM_ARITH_TAC
  core1 := core1
  core2 := core2
  core3 := core3
  core4 := core4

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in multiplicative.ml order. -/
initialize BBasics : HolLibrary.Multiplicative.Basics ←
  ioB "setupBasics" (HolLibrary.Multiplicative.setupBasics deps).run
initialize BParticular : HolLibrary.Multiplicative.Particular ←
  ioB "setupParticular" (HolLibrary.Multiplicative.setupParticular deps BBasics).run
initialize BReal : HolLibrary.Multiplicative.Real ←
  ioB "setupReal" (HolLibrary.Multiplicative.setupReal deps).run
initialize BMobius : HolLibrary.Multiplicative.Mobius ←
  ioB "setupMobius" (HolLibrary.Multiplicative.setupMobius deps BParticular BReal).run

-- Basics
def multiplicative : thm := BBasics.multiplicative
def MULTIPLICATIVE_1 : thm := BBasics.MULTIPLICATIVE_1
def MULTIPLICATIVE : thm := BBasics.MULTIPLICATIVE
def MULTIPLICATIVE_IGNOREZERO : thm := BBasics.MULTIPLICATIVE_IGNOREZERO
def MULTIPLICATIVE_EXPAND : thm := BBasics.MULTIPLICATIVE_EXPAND
def MULTIPLICATIVE_CONVOLUTION : thm := BBasics.MULTIPLICATIVE_CONVOLUTION
def MULTIPLICATIVE_CONST : thm := BBasics.MULTIPLICATIVE_CONST
def MULTIPLICATIVE_DELTA : thm := BBasics.MULTIPLICATIVE_DELTA
def MULTIPLICATIVE_DIVISORSUM : thm := BBasics.MULTIPLICATIVE_DIVISORSUM

-- Particular
def MULTIPLICATIVE_ID : thm := BParticular.MULTIPLICATIVE_ID
def MULTIPLICATIVE_POWERSUM : thm := BParticular.MULTIPLICATIVE_POWERSUM
def sigma : thm := BParticular.sigma
def tau : thm := BParticular.tau
def MULTIPLICATIVE_SIGMA : thm := BParticular.MULTIPLICATIVE_SIGMA
def MULTIPLICATIVE_TAU : thm := BParticular.MULTIPLICATIVE_TAU
def MULTIPLICATIVE_PHI : thm := BParticular.MULTIPLICATIVE_PHI
def MULTIPLICATIVE_GCD : thm := BParticular.MULTIPLICATIVE_GCD
def PHI_EXPAND : thm := BParticular.PHI_EXPAND
def MULTIPLICATIVE_LCM_GCD : thm := BParticular.MULTIPLICATIVE_LCM_GCD
def PHI_LCM_GCD : thm := BParticular.PHI_LCM_GCD
def MULTIPLICATIVE_UNIQUE : thm := BParticular.MULTIPLICATIVE_UNIQUE
def PHI_DIVISORSUM : thm := BParticular.PHI_DIVISORSUM

-- Real
def real_multiplicative : thm := BReal.real_multiplicative
def REAL_MULTIPLICATIVE : thm := BReal.REAL_MULTIPLICATIVE
def REAL_MULTIPLICATIVE_CONST : thm := BReal.REAL_MULTIPLICATIVE_CONST
def REAL_MULTIPLICATIVE_DELTA : thm := BReal.REAL_MULTIPLICATIVE_DELTA
def REAL_MULTIPLICATIVE_IGNOREZERO : thm := BReal.REAL_MULTIPLICATIVE_IGNOREZERO
def REAL_MULTIPLICATIVE_CONVOLUTION : thm := BReal.REAL_MULTIPLICATIVE_CONVOLUTION
def REAL_MULTIPLICATIVE_DIVISORSUM : thm := BReal.REAL_MULTIPLICATIVE_DIVISORSUM

-- Mobius
def mobius : thm := BMobius.mobius
def MOBIUS_ALT : thm := BMobius.MOBIUS_ALT
def MOBIUS_0 : thm := BMobius.MOBIUS_0
def MOBIUS_1 : thm := BMobius.MOBIUS_1
def REAL_ABS_MOBIUS : thm := BMobius.REAL_ABS_MOBIUS
def MOBIUS_MULT : thm := BMobius.MOBIUS_MULT
def REAL_MULTIPLICATIVE_MOBIUS : thm := BMobius.REAL_MULTIPLICATIVE_MOBIUS
def MOBIUS_PRIME : thm := BMobius.MOBIUS_PRIME
def MOBIUS_PRIMEPOW : thm := BMobius.MOBIUS_PRIMEPOW
def DIVISORSUM_MOBIUS : thm := BMobius.DIVISORSUM_MOBIUS
def MOBIUS_INVERSION : thm := BMobius.MOBIUS_INVERSION
def CHINESE_REMAINDER_FAMILY : thm := BMobius.CHINESE_REMAINDER_FAMILY
def CONG_CHINESE_FAMILY_EQ : thm := BMobius.CONG_CHINESE_FAMILY_EQ
def divisor_sum : thm := BMobius.divisor_sum
def DIVISOR_SUM_0 : thm := BMobius.DIVISOR_SUM_0
def DIVISOR_SUM_1 : thm := BMobius.DIVISOR_SUM_1
def MULTIPLICATIVE_DIVISOR_SUM : thm := BMobius.MULTIPLICATIVE_DIVISOR_SUM
def DIVISOR_SUM_PRIME : thm := BMobius.DIVISOR_SUM_PRIME
def DIVISOR_SUM_PRIMEPOW : thm := BMobius.DIVISOR_SUM_PRIMEPOW
def DIVISOR_SUM_SIGMA : thm := BMobius.DIVISOR_SUM_SIGMA
def DIVISOR_SUM_TAU : thm := BMobius.DIVISOR_SUM_TAU
def DIVISOR_SUM_LE : thm := BMobius.DIVISOR_SUM_LE
def DIVISOR_SUM_GE : thm := BMobius.DIVISOR_SUM_GE
def DIVISOR_SUM_EQ_0 : thm := BMobius.DIVISOR_SUM_EQ_0
def REAL_OF_NUM_DIVISOR_SUM : thm := BMobius.REAL_OF_NUM_DIVISOR_SUM
def DIVISOR_SUM_MUL : thm := BMobius.DIVISOR_SUM_MUL
/-- `needs "Library/multiplicative.ml"`: already done by importing this module. -/
def ensureMultiplicative : IO Unit := pure ()

end SessionLibrary.Multiplicative

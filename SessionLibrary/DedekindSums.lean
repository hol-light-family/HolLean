/- ---------------------------------------------------------------------- -/
/- Session wiring for Library/dedekind_sums.ml.                           -/
/- ---------------------------------------------------------------------- -/
/- File: SessionLibrary/DedekindSums.lean

  The session half of the dedekind_sums.ml translation: it supplies
  HolLibrary.DedekindSums' dependencies from Session and the parent
  libraries, and exports every name under its HOL Light name.  Importing
  this module is `needs "Library/dedekind_sums.ml"`; its `needs` of
  floor.ml, prime.ml, pocklington.ml and jacobi.ml are the imports of
  SessionLibrary.Floor and SessionLibrary.Jacobi (which imports the others).
  The bundles are built by `initialize` when the module is loaded, in file
  order.
-/

import Session
import HolLibrary.DedekindSums
import SessionLibrary.Floor
import SessionLibrary.Jacobi

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionLibrary.DedekindSums

/-- The core theorems dedekind_sums.ml uses. -/
def core1 : HolLibrary.DedekindSums.CoreThms1 where
  ADD1 := Session.ADD1
  ADD_CLAUSES := Session.ADD_CLAUSES
  ARITH := Session.ARITH
  CARD_NUMSEG_1 := Session.CARD_NUMSEG_1
  COND_RAND := Session.COND_RAND
  CONG := Session.CONG
  CONG_COPRIME := SessionLibrary.Pocklington.«CONG_COPRIME»
  CONG_IMP_EQ := SessionLibrary.Pocklington.«CONG_IMP_EQ»
  CONG_MOD_LT := SessionLibrary.Pocklington.«CONG_MOD_LT»
  CONG_MULT := SessionLibrary.Pocklington.«CONG_MULT»
  CONG_MULT_LCANCEL := SessionLibrary.Pocklington.«CONG_MULT_LCANCEL»
  CONG_REFL := SessionLibrary.Pocklington.«CONG_REFL»
  COPRIME_0 := SessionLibrary.Prime.«COPRIME_0»
  COPRIME_1 := SessionLibrary.Prime.«COPRIME_1»
  COPRIME_2 := SessionLibrary.Prime.«COPRIME_2»
  COPRIME_DIVPROD := SessionLibrary.Prime.«COPRIME_DIVPROD»
  COPRIME_GCD := SessionLibrary.Prime.«COPRIME_GCD»
  COPRIME_LMOD := Session.COPRIME_LMOD
  COPRIME_RMUL := SessionLibrary.Prime.«COPRIME_RMUL»
  COPRIME_SYM := SessionLibrary.Prime.«COPRIME_SYM»
  DIVIDES_GCD_LEFT := SessionLibrary.Prime.«DIVIDES_GCD_LEFT»
  DIVIDES_LE := Session.DIVIDES_LE
  DIVIDES_MOD := Session.DIVIDES_MOD
  DIVIDES_ONE := Session.DIVIDES_ONE
  DIVISION := Session.DIVISION
  EMPTY_GSPEC := Session.EMPTY_GSPEC
  EQ_IMP := Session.EQ_IMP
  EQ_TRANS := Session.EQ_TRANS
  ETA_AX := Session.ETA_AX
  EVEN_EXISTS := Session.EVEN_EXISTS
  EXTENSION := Session.EXTENSION
  FERMAT_LITTLE_PRIME := SessionLibrary.Pocklington.«FERMAT_LITTLE_PRIME»
  FINITE_NUMSEG := Session.FINITE_NUMSEG
  FINITE_NUMSEG_LT := Session.FINITE_NUMSEG_LT
  FINITE_RESTRICT := Session.FINITE_RESTRICT
  FLOOR := SessionLibrary.Floor.«FLOOR»
  FLOOR_FRAC := SessionLibrary.Floor.«FLOOR_FRAC»
  FRAC_FLOOR := SessionLibrary.Floor.«FRAC_FLOOR»
  FRAC_NEG := SessionLibrary.Floor.«FRAC_NEG»
  FRAC_NUM := SessionLibrary.Floor.«FRAC_NUM»
  FRAC_UNIQUE := SessionLibrary.Floor.«FRAC_UNIQUE»
  GCD := Session.GCD
  GCD_1 := SessionLibrary.Prime.«GCD_1»
  IMP_CONJ := Session.IMP_CONJ
  IMP_IMP := Session.IMP_IMP
  INTEGER_CLOSED := SessionLibrary.Floor.«INTEGER_CLOSED»
  INTEGER_NEG := SessionLibrary.Floor.«INTEGER_NEG»
  INTEGER_REAL_OF_INT := Session.INTEGER_REAL_OF_INT
  INT_ABS_NUM := Session.INT_ABS_NUM
  INT_CONG_0_DIVIDES := SessionLibrary.Integer.«INT_CONG_0_DIVIDES»
  INT_CONG_ADD := SessionLibrary.Integer.«INT_CONG_ADD»
  INT_CONG_MUL := SessionLibrary.Integer.«INT_CONG_MUL»
  INT_CONG_NUM_EXISTS := Session.INT_CONG_NUM_EXISTS
  INT_CONG_POW := SessionLibrary.Integer.«INT_CONG_POW»
  INT_CONG_REFL := SessionLibrary.Integer.«INT_CONG_REFL»
  INT_CONG_RREM := Session.INT_CONG_RREM
  INT_CONG_SUB := SessionLibrary.Integer.«INT_CONG_SUB»
  INT_DIVISION := Session.INT_DIVISION
  INT_JACOBI_CASES := SessionLibrary.Jacobi.«INT_JACOBI_CASES»
  INT_JACOBI_CONG := SessionLibrary.Jacobi.«INT_JACOBI_CONG»
  INT_JACOBI_EQ_0 := SessionLibrary.Jacobi.«INT_JACOBI_EQ_0»
  INT_JACOBI_NUMS := SessionLibrary.Jacobi.«INT_JACOBI_NUMS»
  INT_MUL_EQ_1 := Session.INT_MUL_EQ_1
  INT_OF_NUM_ADD := Session.INT_OF_NUM_ADD
  INT_OF_NUM_EQ := Session.INT_OF_NUM_EQ
  INT_OF_NUM_LT := Session.INT_OF_NUM_LT
  INT_OF_NUM_MUL := Session.INT_OF_NUM_MUL
  INT_OF_NUM_OF_INT := Session.INT_OF_NUM_OF_INT
  INT_OF_NUM_POW := Session.INT_OF_NUM_POW
  INT_OF_NUM_SUB := Session.INT_OF_NUM_SUB
  INT_POW := Session.INT_POW
  INT_REM_EQ := Session.INT_REM_EQ
  INT_REM_MOD_SELF := Session.INT_REM_MOD_SELF
  INT_SUB_REFL := Session.INT_SUB_REFL
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_NUMSEG := Session.IN_NUMSEG
  JACOBI_1 := SessionLibrary.Jacobi.«JACOBI_1»
  JACOBI_CASES := SessionLibrary.Jacobi.«JACOBI_CASES»
  JACOBI_CONG := SessionLibrary.Jacobi.«JACOBI_CONG»
  JACOBI_EQ_0 := SessionLibrary.Jacobi.«JACOBI_EQ_0»
  JACOBI_LMUL := SessionLibrary.Jacobi.«JACOBI_LMUL»
  JACOBI_MINUS1 := SessionLibrary.Jacobi.«JACOBI_MINUS1»
  JACOBI_MOD := SessionLibrary.Jacobi.«JACOBI_MOD»
  JACOBI_RECIPROCITY := SessionLibrary.Jacobi.«JACOBI_RECIPROCITY»
  LE_0 := Session.LE_0
  LE_1 := Session.LE_1
/-- The core theorems dedekind_sums.ml uses. -/
def core2 : HolLibrary.DedekindSums.CoreThms2 where
  LE_RDIV_EQ := Session.LE_RDIV_EQ
  LT := Session.LT
  LT_IMP_LE := Session.LT_IMP_LE
  LT_MULT := Session.LT_MULT
  LT_MULT_LCANCEL := Session.LT_MULT_LCANCEL
  LT_NZ := Session.LT_NZ
  MOD_0 := Session.MOD_0
  MOD_LT_EQ := Session.MOD_LT_EQ
  MOD_MULT_RMOD := Session.MOD_MULT_RMOD
  MOD_ZERO := Session.MOD_ZERO
  MULT_AC := Session.MULT_AC
  MULT_CLAUSES := Session.MULT_CLAUSES
  MULT_SYM := Session.MULT_SYM
  NOT_ODD := Session.NOT_ODD
  ODD := Session.ODD
  ODD_EXISTS := Session.ODD_EXISTS
  ODD_MULT := Session.ODD_MULT
  ODD_SUB := Session.ODD_SUB
  PRIME_COPRIME_EQ := SessionLibrary.Prime.«PRIME_COPRIME_EQ»
  RDIV_LT_EQ := Session.RDIV_LT_EQ
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ADD_SYM := Session.REAL_ADD_SYM
  REAL_DIV_1 := Session.REAL_DIV_1
  REAL_FRAC_EQ := SessionLibrary.Floor.«REAL_FRAC_EQ»
  REAL_FRAC_EQ_0 := SessionLibrary.Floor.«REAL_FRAC_EQ_0»
  REAL_FRAC_ZERO := SessionLibrary.Floor.«REAL_FRAC_ZERO»
  REAL_INV_0 := Session.REAL_INV_0
  REAL_LT_DIV := Session.REAL_LT_DIV
  REAL_LT_LDIV_EQ := Session.REAL_LT_LDIV_EQ
  REAL_MUL_ASSOC := Session.REAL_MUL_ASSOC
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LNEG := Session.REAL_MUL_LNEG
  REAL_MUL_LZERO := Session.REAL_MUL_LZERO
  REAL_MUL_RNEG := Session.REAL_MUL_RNEG
  REAL_MUL_RZERO := Session.REAL_MUL_RZERO
  REAL_MUL_SYM := Session.REAL_MUL_SYM
  REAL_NEG_0 := Session.REAL_NEG_0
  REAL_NEG_NEG := Session.REAL_NEG_NEG
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_MUL := Session.REAL_OF_NUM_MUL
  REAL_OF_NUM_SUB := Session.REAL_OF_NUM_SUB
  REAL_OF_NUM_SUC := Session.REAL_OF_NUM_SUC
  REAL_OF_NUM_SUM_NUMSEG := Session.REAL_OF_NUM_SUM_NUMSEG
  REAL_POS := Session.REAL_POS
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  SING_GSPEC := Session.SING_GSPEC
  SUB_ADD := Session.SUB_ADD
  SUM_0 := Session.SUM_0
  SUM_ADD_NUMSEG := Session.SUM_ADD_NUMSEG
  SUM_CLAUSES := Session.SUM_CLAUSES
  SUM_CLAUSES_LEFT := Session.SUM_CLAUSES_LEFT
  SUM_CLAUSES_NUMSEG := Session.SUM_CLAUSES_NUMSEG
  SUM_COMBINE_R := Session.SUM_COMBINE_R
  SUM_CONST := Session.SUM_CONST
  SUM_CONST_NUMSEG := Session.SUM_CONST_NUMSEG
  SUM_EQ := Session.SUM_EQ
  SUM_EQ_0_NUMSEG := Session.SUM_EQ_0_NUMSEG
  SUM_EQ_GENERAL_INVERSES := Session.SUM_EQ_GENERAL_INVERSES
  SUM_EQ_NUMSEG := Session.SUM_EQ_NUMSEG
  SUM_INJECTION := Session.SUM_INJECTION
  SUM_LMUL := Session.SUM_LMUL
  SUM_NEG := Session.SUM_NEG
  SUM_RESTRICT_SET := Session.SUM_RESTRICT_SET
  SUM_SING := Session.SUM_SING
  SUM_SUB_NUMSEG := Session.SUM_SUB_NUMSEG
  SUM_SWAP_NUMSEG := Session.SUM_SWAP_NUMSEG
  divides := Session.divides
  int_add_th := Session.int_add_th
  int_congruent := Session.int_congruent
  int_coprime := Session.int_coprime
  int_divides := Session.int_divides
  int_eq := Session.int_eq
  int_mul_th := Session.int_mul_th
  int_neg_th := Session.int_neg_th
  int_of_num_th := Session.int_of_num_th
  int_pow_th := Session.int_pow_th
  int_sub_th := Session.int_sub_th
  num_WF := Session.num_WF
  num_congruent := Session.num_congruent
  num_coprime := Session.num_coprime
  num_divides := Session.num_divides
  o_DEF := Session.o_DEF
  real_div := Session.real_div

/-- What dedekind_sums.ml uses from Session. -/
def deps : HolLibrary.DedekindSums.DedekindSumsDeps where
  new_definition s := do ExceptT.mk (Session.new_definition (← HolLight.q s))
  prioritize_num := do
    match ← HolCore.Kernel.mk_type "num" [] with
    | .ok ty => Session.prioritize_overload ty
    | .error e => throw (IO.userError e)
  prioritize_real := Session.prioritize_real
  ARITH_RULE t := ExceptT.mk (Session.ARITH_RULE t)
  ARITH_TAC := Session.ARITH_TAC
  ASM_ARITH_TAC := Session.ASM_ARITH_TAC
  MESON ths t := ExceptT.mk (Session.MESON ths t)
  MESON_TAC := Session.MESON_TAC
  ASM_MESON_TAC := Session.ASM_MESON_TAC
  TAUT t := ExceptT.mk (Session.TAUT t)
  INDUCT_TAC := Session.INDUCT_TAC
  NUMBER_RULE t := ExceptT.mk (Session.NUMBER_RULE t)
  INTEGER_RULE t := ExceptT.mk (Session.INTEGER_RULE t)
  INT_ARITH t := ExceptT.mk (Session.INT_ARITH t)
  INT_ARITH_TAC := Session.INT_ARITH_TAC
  INT_RING t := ExceptT.mk (Session.INT_RING t)
  REAL_ARITH t := ExceptT.mk (Session.REAL_ARITH3 t)
  REAL_ARITH_TAC := Session.REAL_ARITH_TAC2
  ASM_REAL_ARITH_TAC := Session.ASM_REAL_ARITH_TAC
  REAL_FIELD t := ExceptT.mk (Session.REAL_FIELD t)
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  NUM_REDUCE_CONV := Session.NUM_REDUCE_CONV
  INT_REDUCE_CONV := Session.INT_REDUCE_CONV
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  EXPAND_CASES_CONV := Session.EXPAND_CASES_CONV
  mk_small_numeral := Session.mk_small_numeral
  PRIME_CONV t := ExceptT.mk (SessionLibrary.Pocklington.PRIME_CONV t)
  core1 := core1
  core2 := core2

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in dedekind_sums.ml order. -/
initialize BSawtooth : HolLibrary.DedekindSums.Sawtooth ←
  ioB "setupSawtooth" (HolLibrary.DedekindSums.setupSawtooth deps).run
initialize BDSum : HolLibrary.DedekindSums.DSum ←
  ioB "setupDSum" (HolLibrary.DedekindSums.setupDSum deps BSawtooth).run
initialize BInverse : HolLibrary.DedekindSums.Inverse ←
  ioB "setupInverse" (HolLibrary.DedekindSums.setupInverse deps BSawtooth BDSum).run
initialize BOneLeft : HolLibrary.DedekindSums.OneLeft ←
  ioB "setupOneLeft" (HolLibrary.DedekindSums.setupOneLeft deps BSawtooth BDSum).run
initialize BFloor6K : HolLibrary.DedekindSums.Floor6K ←
  ioB "setupFloor6K" (HolLibrary.DedekindSums.setupFloor6K deps BSawtooth BDSum).run
initialize BReciprocity : HolLibrary.DedekindSums.Reciprocity ←
  ioB "setupReciprocity" (HolLibrary.DedekindSums.setupReciprocity deps BInverse BFloor6K).run
initialize BSmallValues : HolLibrary.DedekindSums.SmallValues ←
  ioB "setupSmallValues" (HolLibrary.DedekindSums.setupSmallValues deps BDSum BOneLeft BReciprocity).run
initialize BResidueTac : HolLibrary.DedekindSums.ResidueTac ←
  ioB "setupResidueTac" (HolLibrary.DedekindSums.setupResidueTac deps).run
initialize BMod3 : HolLibrary.DedekindSums.Mod3 ←
  ioB "setupMod3" (HolLibrary.DedekindSums.setupMod3 deps BDSum BFloor6K BReciprocity BResidueTac).run
initialize BJacobiMod8 : HolLibrary.DedekindSums.JacobiMod8 ←
  ioB "setupJacobiMod8" (HolLibrary.DedekindSums.setupJacobiMod8 deps BDSum BFloor6K BReciprocity BResidueTac).run
initialize BRademacherStep : HolLibrary.DedekindSums.RademacherStep ←
  ioB "setupRademacherStep" (HolLibrary.DedekindSums.setupRademacherStep deps BDSum BReciprocity).run
initialize BRademacherCong : HolLibrary.DedekindSums.RademacherCong ←
  ioB "setupRademacherCong" (HolLibrary.DedekindSums.setupRademacherCong deps BResidueTac BRademacherStep).run
initialize BRademacherCong8 : HolLibrary.DedekindSums.RademacherCong8 ←
  ioB "setupRademacherCong8" (HolLibrary.DedekindSums.setupRademacherCong8 deps BResidueTac BJacobiMod8 BRademacherCong).run
initialize BLevel : HolLibrary.DedekindSums.Level ←
  ioB "setupLevel" (HolLibrary.DedekindSums.setupLevel deps BDSum BRademacherCong).run

-- Sawtooth
def dedekind_saw : thm := BSawtooth.dedekind_saw
def DEDEKIND_SAW_OF_FRAC_EQ_0 : thm := BSawtooth.DEDEKIND_SAW_OF_FRAC_EQ_0
def DEDEKIND_SAW_OF_FRAC_NE_0 : thm := BSawtooth.DEDEKIND_SAW_OF_FRAC_NE_0
def DEDEKIND_SAW_INT : thm := BSawtooth.DEDEKIND_SAW_INT
def DEDEKIND_SAW_NUM : thm := BSawtooth.DEDEKIND_SAW_NUM
def DEDEKIND_SAW_0 : thm := BSawtooth.DEDEKIND_SAW_0
def DEDEKIND_SAW_1 : thm := BSawtooth.DEDEKIND_SAW_1
def DEDEKIND_SAW_ADD_INT : thm := BSawtooth.DEDEKIND_SAW_ADD_INT
def DEDEKIND_SAW_INT_ADD : thm := BSawtooth.DEDEKIND_SAW_INT_ADD
def DEDEKIND_SAW_ADD_NUM : thm := BSawtooth.DEDEKIND_SAW_ADD_NUM
def DEDEKIND_SAW_NUM_ADD : thm := BSawtooth.DEDEKIND_SAW_NUM_ADD
def DEDEKIND_SAW_NEG : thm := BSawtooth.DEDEKIND_SAW_NEG
def REAL_ABS_DEDEKIND_SAW_LT_HALF : thm := BSawtooth.REAL_ABS_DEDEKIND_SAW_LT_HALF
def DEDEKIND_SAW_HALF : thm := BSawtooth.DEDEKIND_SAW_HALF
def DEDEKIND_SAW_NUM_DIV : thm := BSawtooth.DEDEKIND_SAW_NUM_DIV

-- DSum
def dedekind_sum : thm := BDSum.dedekind_sum
def DEDEKIND_SUM_0_RIGHT : thm := BDSum.DEDEKIND_SUM_0_RIGHT
def DEDEKIND_SUM_1_RIGHT : thm := BDSum.DEDEKIND_SUM_1_RIGHT
def DEDEKIND_SUM_0_LEFT : thm := BDSum.DEDEKIND_SUM_0_LEFT
def DEDEKIND_SUM_NEG : thm := BDSum.DEDEKIND_SUM_NEG
def DEDEKIND_SUM_ADD_MUL : thm := BDSum.DEDEKIND_SUM_ADD_MUL
def DEDEKIND_SUM_CONG : thm := BDSum.DEDEKIND_SUM_CONG
def DEDEKIND_SUM_REM : thm := BDSum.DEDEKIND_SUM_REM
def DEDEKIND_SUM_EQ_SUM_NUMSEG : thm := BDSum.DEDEKIND_SUM_EQ_SUM_NUMSEG

-- Inverse
def SUM_MUL_MOD_PERMUTE : thm := BInverse.SUM_MUL_MOD_PERMUTE
def DEDEKIND_SAW_DIV_MOD : thm := BInverse.DEDEKIND_SAW_DIV_MOD
def DEDEKIND_SUM_NUM_MOD : thm := BInverse.DEDEKIND_SUM_NUM_MOD
def DEDEKIND_SUM_INVERSE_EQ : thm := BInverse.DEDEKIND_SUM_INVERSE_EQ
def DEDEKIND_SUM_INVERSE : thm := BInverse.DEDEKIND_SUM_INVERSE
def DEDEKIND_SUM_EQ_0 : thm := BInverse.DEDEKIND_SUM_EQ_0

-- OneLeft
def DEDEKIND_SUM_NUM_SUB_1 : thm := BOneLeft.DEDEKIND_SUM_NUM_SUB_1
def DEDEKIND_SUM_1_LEFT : thm := BOneLeft.DEDEKIND_SUM_1_LEFT

-- Floor6K
def DEDEKIND_SAW_SUM_MUL : thm := BFloor6K.DEDEKIND_SAW_SUM_MUL
def DEDEKIND_SAW_MUL_NUM_DIV : thm := BFloor6K.DEDEKIND_SAW_MUL_NUM_DIV
def DEDEKIND_SUM_6K_FLOOR : thm := BFloor6K.DEDEKIND_SUM_6K_FLOOR
def DEDEKIND_SUM_6K_INTEGER : thm := BFloor6K.DEDEKIND_SUM_6K_INTEGER

-- Reciprocity
def DEDEKIND_SUM_SWAP_COUNT : thm := BReciprocity.DEDEKIND_SUM_SWAP_COUNT
def DEDEKIND_SUM_FLOOR_MOMENTS : thm := BReciprocity.DEDEKIND_SUM_FLOOR_MOMENTS
def DEDEKIND_SUM_RECIPROCITY : thm := BReciprocity.DEDEKIND_SUM_RECIPROCITY
def DEDEKIND_SUM_RECIPROCITY_ALT : thm := BReciprocity.DEDEKIND_SUM_RECIPROCITY_ALT

-- SmallValues
def DEDEKIND_SUM_2_LEFT : thm := BSmallValues.DEDEKIND_SUM_2_LEFT
def DEDEKIND_SUM_1_2 : thm := BSmallValues.DEDEKIND_SUM_1_2
def DEDEKIND_SUM_1_3 : thm := BSmallValues.DEDEKIND_SUM_1_3
def DEDEKIND_SUM_2_5 : thm := BSmallValues.DEDEKIND_SUM_2_5
def DEDEKIND_SUM_2_7 : thm := BSmallValues.DEDEKIND_SUM_2_7
def DEDEKIND_SUM_3_5 : thm := BSmallValues.DEDEKIND_SUM_3_5

-- ResidueTac
def INT_CONG_RESIDUE_TAC : Int → HolCore.Tactics.tactic := BResidueTac.INT_CONG_RESIDUE_TAC

-- Mod3
def DEDEKIND_SUM_12K_MOD_3 : thm := BMod3.DEDEKIND_SUM_12K_MOD_3
def DEDEKIND_SUM_12K_DIVISIBLE_3 : thm := BMod3.DEDEKIND_SUM_12K_DIVISIBLE_3
def DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME : thm := BMod3.DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME
def DEDEKIND_SUM_12HK_MOD : thm := BMod3.DEDEKIND_SUM_12HK_MOD
def DEDEKIND_SUM_2GK_INTEGER : thm := BMod3.DEDEKIND_SUM_2GK_INTEGER

-- JacobiMod8
def DEDEKIND_SUM_JACOBI_MOD_8 : thm := BJacobiMod8.DEDEKIND_SUM_JACOBI_MOD_8
def DEDEKIND_SUM_INT_JACOBI_MOD_8 : thm := BJacobiMod8.DEDEKIND_SUM_INT_JACOBI_MOD_8

-- RademacherStep
def RADEMACHER_PHI_STEP : thm := BRademacherStep.RADEMACHER_PHI_STEP
def RADEMACHER_PHI_BASE : thm := BRademacherStep.RADEMACHER_PHI_BASE
def RADEMACHER_PHI_INDUCT : thm := BRademacherStep.RADEMACHER_PHI_INDUCT

-- RademacherCong
def RADEMACHER_PHI_INTEGER : thm := BRademacherCong.RADEMACHER_PHI_INTEGER
def RADEMACHER_PHI_CONG_3 : thm := BRademacherCong.RADEMACHER_PHI_CONG_3
def RADEMACHER_PHI_CONG_4 : thm := BRademacherCong.RADEMACHER_PHI_CONG_4

-- RademacherCong8
def RADEMACHER_PHI_CONG_8 : thm := BRademacherCong8.RADEMACHER_PHI_CONG_8

-- Level
def RADEMACHER_PHI_LEVEL_CONGRUENCE : thm := BLevel.RADEMACHER_PHI_LEVEL_CONGRUENCE

/-- `needs "Library/dedekind_sums.ml"`: already done by importing this module. -/
def ensureDedekindSums : IO Unit := pure ()

end SessionLibrary.DedekindSums

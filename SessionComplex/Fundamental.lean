/- ---------------------------------------------------------------------- -/
/- Session wiring for Complex/fundamental.ml                                . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionComplex/Fundamental.lean

  The session half of the fundamental.ml translation: it supplies HolComplex.Fundamental's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Complex/fundamental.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolComplex.Fundamental
import SessionLibrary.Analysis
import SessionLibrary.Transc
import SessionLibrary.Floor
import SessionComplex.ComplexNumbers
import SessionComplex.ComplexTransc
import SessionComplex.CPoly

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionComplex.Fundamental

/-- The core theorems fundamental.ml uses. -/
def core1 : HolComplex.Fundamental.CoreThms1 where
  ADD1 := Session.ADD1
  ADD_CLAUSES := Session.ADD_CLAUSES
  ADD_SYM := Session.ADD_SYM
  ALL := Session.listDefs.ALL
  APPEND := Session.listDefs.APPEND
  ARITH := Session.ARITH
  ARITH_EQ := Session.ARITH_EQ
  ARITH_EVEN := Session.ARITH_EVEN
  COMPLEX_ABS_NORM := SessionComplex.ComplexNumbers.«COMPLEX_ABS_NORM»
  COMPLEX_ADD_ASSOC := SessionComplex.ComplexNumbers.«COMPLEX_ADD_ASSOC»
  COMPLEX_ADD_LDISTRIB := SessionComplex.ComplexNumbers.«COMPLEX_ADD_LDISTRIB»
  COMPLEX_ADD_LID := SessionComplex.ComplexNumbers.«COMPLEX_ADD_LID»
  COMPLEX_ADD_RID := SessionComplex.ComplexNumbers.«COMPLEX_ADD_RID»
  COMPLEX_ADD_SUB := SessionComplex.ComplexNumbers.«COMPLEX_ADD_SUB»
  COMPLEX_ADD_SYM := SessionComplex.ComplexNumbers.«COMPLEX_ADD_SYM»
  COMPLEX_ENTIRE := SessionComplex.ComplexNumbers.«COMPLEX_ENTIRE»
  COMPLEX_EQ_ADD_LCANCEL := SessionComplex.ComplexNumbers.«COMPLEX_EQ_ADD_LCANCEL»
  COMPLEX_EQ_MUL_RCANCEL := SessionComplex.ComplexNumbers.«COMPLEX_EQ_MUL_RCANCEL»
  COMPLEX_MUL_AC := SessionComplex.ComplexNumbers.«COMPLEX_MUL_AC»
  COMPLEX_MUL_ASSOC := SessionComplex.ComplexNumbers.«COMPLEX_MUL_ASSOC»
  COMPLEX_MUL_LID := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LID»
  COMPLEX_MUL_LZERO := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LZERO»
  COMPLEX_MUL_RID := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RID»
  COMPLEX_MUL_RINV := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RINV»
  COMPLEX_MUL_RNEG := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RNEG»
  COMPLEX_MUL_RZERO := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RZERO»
  COMPLEX_MUL_SYM := SessionComplex.ComplexNumbers.«COMPLEX_MUL_SYM»
  COMPLEX_NEG_NEG := SessionComplex.ComplexNumbers.«COMPLEX_NEG_NEG»
  COMPLEX_NORM_ABS_NORM := SessionComplex.ComplexNumbers.«COMPLEX_NORM_ABS_NORM»
  COMPLEX_NORM_CX := SessionComplex.ComplexNumbers.«COMPLEX_NORM_CX»
  COMPLEX_NORM_DIV := SessionComplex.ComplexNumbers.«COMPLEX_NORM_DIV»
  COMPLEX_NORM_MUL := SessionComplex.ComplexNumbers.«COMPLEX_NORM_MUL»
  COMPLEX_NORM_NEG := SessionComplex.ComplexNumbers.«COMPLEX_NORM_NEG»
  COMPLEX_NORM_NZ := SessionComplex.ComplexNumbers.«COMPLEX_NORM_NZ»
  COMPLEX_NORM_POS := SessionComplex.ComplexNumbers.«COMPLEX_NORM_POS»
  COMPLEX_NORM_POW := SessionComplex.ComplexNumbers.«COMPLEX_NORM_POW»
  COMPLEX_NORM_TRIANGLE := SessionComplex.ComplexNumbers.«COMPLEX_NORM_TRIANGLE»
  COMPLEX_NORM_TRIANGLE_SUB := SessionComplex.ComplexNumbers.«COMPLEX_NORM_TRIANGLE_SUB»
  COMPLEX_NORM_ZERO := SessionComplex.ComplexNumbers.«COMPLEX_NORM_ZERO»
  COMPLEX_POW_DIV := SessionComplex.ComplexNumbers.«COMPLEX_POW_DIV»
  COMPLEX_POW_II_2 := SessionComplex.ComplexNumbers.«COMPLEX_POW_II_2»
  COMPLEX_POW_MUL := SessionComplex.ComplexNumbers.«COMPLEX_POW_MUL»
  COMPLEX_POW_NEG := SessionComplex.ComplexNumbers.«COMPLEX_POW_NEG»
  COMPLEX_POW_ONE := SessionComplex.ComplexNumbers.«COMPLEX_POW_ONE»
  COMPLEX_POW_POW := SessionComplex.ComplexNumbers.«COMPLEX_POW_POW»
  COMPLEX_SUB_0 := SessionComplex.ComplexNumbers.«COMPLEX_SUB_0»
  COMPLEX_SUB_ADD2 := SessionComplex.ComplexNumbers.«COMPLEX_SUB_ADD2»
  COMPLEX_SUB_REFL := SessionComplex.ComplexNumbers.«COMPLEX_SUB_REFL»
  CONJ_ACI := Session.CONJ_ACI
  CONJ_ASSOC := Session.CONJ_ASSOC
  CONS_11 := Session.listThms1.CONS_11
  CSQRT := SessionComplex.ComplexTransc.«CSQRT»
  CX_ADD := SessionComplex.ComplexNumbers.«CX_ADD»
  CX_DEF := SessionComplex.ComplexNumbers.«CX_DEF»
  CX_INJ := SessionComplex.ComplexNumbers.«CX_INJ»
  CX_MUL := SessionComplex.ComplexNumbers.«CX_MUL»
  CX_NEG := SessionComplex.ComplexNumbers.«CX_NEG»
  CX_POW := SessionComplex.ComplexNumbers.«CX_POW»
  EVEN := Session.EVEN
  EVEN_EXISTS := Session.EVEN_EXISTS
  EVEN_MULT := Session.EVEN_MULT
  EX := Session.listDefs.EX
  EXISTS_REFL := Session.EXISTS_REFL
  FORALL_AND_THM := Session.FORALL_AND_THM
  GE := Session.GE
  IM := SessionComplex.ComplexNumbers.«IM»
  LEFT_AND_EXISTS_THM := Session.LEFT_AND_EXISTS_THM
  LEFT_EXISTS_AND_THM := Session.LEFT_EXISTS_AND_THM
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LENGTH := Session.listDefs.LENGTH
  LENGTH_APPEND := Session.listThms1.LENGTH_APPEND
  LENGTH_EQ_NIL := Session.listThms1.LENGTH_EQ_NIL
  LENGTH_MAP := Session.listThms1.LENGTH_MAP
  LENGTH_REPLICATE := Session.listThms1.LENGTH_REPLICATE
  LE_0 := Session.LE_0
  LE_ADD := Session.LE_ADD
  LE_SUC := Session.LE_SUC
  LE_TRANS := Session.LE_TRANS
  LT_0 := Session.LT_0
  MAP := Session.listDefs.MAP
  MONO_EXISTS := Session.MONO_EXISTS
  MR1_DEF := SessionLibrary.Analysis.«MR1_DEF»
  NOT_EVEN := Session.NOT_EVEN
  NOT_EX := Session.listThms1.NOT_EX
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_SUC := Session.NOT_SUC
  ODD_EXISTS := Session.ODD_EXISTS
  POW_2_SQRT_ABS := Session.POW_2_SQRT_ABS
  RE := SessionComplex.ComplexNumbers.«RE»
  REAL_ABS_MUL := Session.REAL_ABS_MUL
/-- The core theorems fundamental.ml uses. -/
def core2 : HolComplex.Fundamental.CoreThms2 where
  REAL_ABS_NEG := Session.REAL_ABS_NEG
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_POS := Session.REAL_ABS_POS
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_ARCH_SIMPLE := SessionLibrary.Analysis.«REAL_ARCH_SIMPLE»
  REAL_DIV_LMUL := Session.REAL_DIV_LMUL
  REAL_DIV_REFL := Session.REAL_DIV_REFL
  REAL_DIV_RMUL := Session.REAL_DIV_RMUL
  REAL_DOWN2 := Session.REAL_DOWN2
  REAL_EQ_LADD := SessionLibrary.Analysis.«REAL_EQ_LADD»
  REAL_INV_DIV := Session.REAL_INV_DIV
  REAL_LET_TRANS := Session.REAL_LET_TRANS
  REAL_LE_ADD := Session.REAL_LE_ADD
  REAL_LE_ADDL := Session.REAL_LE_ADDL
  REAL_LE_ADDR := Session.REAL_LE_ADDR
  REAL_LE_INV2 := Session.REAL_LE_INV2
  REAL_LE_LADD := SessionLibrary.Analysis.«REAL_LE_LADD»
  REAL_LE_LDIV_EQ := Session.REAL_LE_LDIV_EQ
  REAL_LE_LMUL := Session.REAL_LE_LMUL
  REAL_LE_MUL2 := Session.REAL_LE_MUL2
  REAL_LE_REFL := SessionLibrary.Analysis.«REAL_LE_REFL»
  REAL_LE_RMUL := Session.REAL_LE_RMUL
  REAL_LE_SQUARE := SessionLibrary.Analysis.«REAL_LE_SQUARE»
  REAL_LE_SUB_LADD := SessionLibrary.Analysis.«REAL_LE_SUB_LADD»
  REAL_LE_SUB_RADD := SessionLibrary.Analysis.«REAL_LE_SUB_RADD»
  REAL_LE_TRANS := SessionLibrary.Analysis.«REAL_LE_TRANS»
  REAL_LTE_TRANS := SessionLibrary.Analysis.«REAL_LTE_TRANS»
  REAL_LT_01 := SessionLibrary.Analysis.«REAL_LT_01»
  REAL_LT_ADDR := Session.REAL_LT_ADDR
  REAL_LT_DIV := Session.REAL_LT_DIV
  REAL_LT_IMP_LE := SessionLibrary.Analysis.«REAL_LT_IMP_LE»
  REAL_LT_IMP_NZ := SessionLibrary.Analysis.«REAL_LT_IMP_NZ»
  REAL_LT_INV_EQ := Session.REAL_LT_INV_EQ
  REAL_LT_LCANCEL_IMP := Session.REAL_LT_LCANCEL_IMP
  REAL_LT_LMUL := Session.REAL_LT_LMUL
  REAL_LT_MUL := Session.REAL_LT_MUL
  REAL_LT_RDIV_EQ := Session.REAL_LT_RDIV_EQ
  REAL_LT_REFL := Session.REAL_LT_REFL
  REAL_LT_RMUL := Session.REAL_LT_RMUL
  REAL_LT_TRANS := Session.REAL_LT_TRANS
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LNEG := Session.REAL_MUL_LNEG
  REAL_MUL_RID := SessionLibrary.Analysis.«REAL_MUL_RID»
  REAL_MUL_RNEG := Session.REAL_MUL_RNEG
  REAL_NEG_0 := SessionLibrary.Analysis.«REAL_NEG_0»
  REAL_NEG_ADD := SessionLibrary.Analysis.«REAL_NEG_ADD»
  REAL_NEG_NEG := SessionLibrary.Analysis.«REAL_NEG_NEG»
  REAL_NOT_LE := SessionLibrary.Analysis.«REAL_NOT_LE»
  REAL_NOT_LT := SessionLibrary.Analysis.«REAL_NOT_LT»
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_LE := Session.REAL_OF_NUM_LE
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_POS := SessionLibrary.Analysis.«REAL_POS»
  REAL_POW2_ABS := Session.REAL_POW2_ABS
  REAL_POW_1_LE := Session.REAL_POW_1_LE
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_LE := Session.REAL_POW_LE
  REAL_POW_LT := Session.REAL_POW_LT
  REAL_SUB_LZERO := SessionLibrary.Analysis.«REAL_SUB_LZERO»
  REAL_SUP_EXISTS := SessionLibrary.Analysis.«REAL_SUP_EXISTS»
  REPLICATE := Session.listDefs.REPLICATE
  RIGHT_EXISTS_AND_THM := Session.RIGHT_EXISTS_AND_THM
  ROOT_POW_POS := SessionLibrary.Transc.«ROOT_POW_POS»
  SEQ := SessionLibrary.Analysis.«SEQ»
  SEQ_BCONV := SessionLibrary.Analysis.«SEQ_BCONV»
  SEQ_MONOSUB := SessionLibrary.Analysis.«SEQ_MONOSUB»
  SEQ_SUBLE := SessionLibrary.Analysis.«SEQ_SUBLE»
  SKOLEM_THM := Session.SKOLEM_THM
  SQRT_1 := Session.SQRT_1
  SQRT_INJ := Session.SQRT_INJ
  SQRT_MONO_LE := Session.SQRT_MONO_LE
  SQRT_MONO_LT_EQ := Session.SQRT_MONO_LT_EQ
  SWAP_EXISTS_THM := Session.SWAP_EXISTS_THM
  SWAP_FORALL_THM := Session.SWAP_FORALL_THM
  UNWIND_THM1 := Session.UNWIND_THM1
  bounded := SessionLibrary.Analysis.«bounded»
  complex_add := SessionComplex.ComplexNumbers.«complex_add»
  complex_div := SessionComplex.ComplexNumbers.«complex_div»
  complex_neg := SessionComplex.ComplexNumbers.«complex_neg»
  complex_norm := SessionComplex.ComplexNumbers.«complex_norm»
  complex_pow := SessionComplex.ComplexNumbers.«complex_pow»
  complex_sub := SessionComplex.ComplexNumbers.«complex_sub»
  convergent := SessionLibrary.Analysis.«convergent»
  ii := SessionComplex.ComplexNumbers.«ii»
  num_WF := Session.num_WF
  o_THM := Session.o_THM
  poly := SessionComplex.CPoly.«poly»
  real_abs := Session.real_abs
  real_div := Session.real_div
  real_sub := Session.real_sub
  subseq := SessionLibrary.Analysis.«subseq»

/-- What fundamental.ml uses from Session. -/
def deps : HolComplex.Fundamental.FundamentalDeps where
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
  LET_TAC := Session.LET_TAC
  basic_ss := Session.basic_ss
  NUM_SUB_CONV := Session.NUM_SUB_CONV
  NUM_EQ_CONV := Session.NUM_EQ_CONV
  NUM_DIV_CONV := Session.NUM_DIV_CONV
  EXP_MOD_CONV := Session.EXP_MOD_CONV
  EXPAND_CASES_CONV := Session.EXPAND_CASES_CONV
  prioritize_complex := SessionComplex.ComplexNumbers.prioritize_complex
  SIMPLE_COMPLEX_ARITH_TAC := SessionComplex.ComplexNumbers.SIMPLE_COMPLEX_ARITH_TAC
  SIMPLE_COMPLEX_ARITH := SessionComplex.CPoly.SIMPLE_COMPLEX_ARITH
  REAL_ARITH t := ExceptT.mk (Session.REAL_ARITH3 t)
  LIST_INDUCT_TAC := Session.LIST_INDUCT_TAC
  core1 := core1
  core2 := core2

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in fundamental.ml order. -/
initialize BFundReduce : HolComplex.Fundamental.FundReduce ←
  ioB "setupFundReduce" (HolComplex.Fundamental.setupFundReduce deps).run
initialize BFundTheorem : HolComplex.Fundamental.FundTheorem ←
  ioB "setupFundTheorem" (HolComplex.Fundamental.setupFundTheorem deps BFundReduce).run

-- FundReduce
def SQRT_SOS_LT_1 : thm := BFundReduce.SQRT_SOS_LT_1
def SQRT_SOS_EQ_1 : thm := BFundReduce.SQRT_SOS_EQ_1
def UNIMODULAR_REDUCE_NORM : thm := BFundReduce.UNIMODULAR_REDUCE_NORM
def REDUCE_POLY_SIMPLE : thm := BFundReduce.REDUCE_POLY_SIMPLE
def POLY_CMUL_MAP : thm := BFundReduce.POLY_CMUL_MAP
def POLY_0 : thm := BFundReduce.POLY_0
def POLY_BOUND_EXISTS : thm := BFundReduce.POLY_BOUND_EXISTS
def POLY_OFFSET_LEMMA : thm := BFundReduce.POLY_OFFSET_LEMMA
def POLY_OFFSET : thm := BFundReduce.POLY_OFFSET
def METRIC_BOUND_LEMMA : thm := BFundReduce.METRIC_BOUND_LEMMA
def BOLZANO_WEIERSTRASS_COMPLEX_DISC : thm := BFundReduce.BOLZANO_WEIERSTRASS_COMPLEX_DISC

-- FundTheorem
def POLY_CONT : thm := BFundTheorem.POLY_CONT
def POLY_MINIMUM_MODULUS_DISC : thm := BFundTheorem.POLY_MINIMUM_MODULUS_DISC
def POLY_INFINITY : thm := BFundTheorem.POLY_INFINITY
def POLY_MINIMUM_MODULUS : thm := BFundTheorem.POLY_MINIMUM_MODULUS
def constant : thm := BFundTheorem.constant
def NONCONSTANT_LENGTH : thm := BFundTheorem.NONCONSTANT_LENGTH
def POLY_DECOMPOSE_LEMMA : thm := BFundTheorem.POLY_DECOMPOSE_LEMMA
def POLY_DECOMPOSE : thm := BFundTheorem.POLY_DECOMPOSE
def POLY_REPLICATE_APPEND : thm := BFundTheorem.POLY_REPLICATE_APPEND
def FUNDAMENTAL_THEOREM_OF_ALGEBRA : thm := BFundTheorem.FUNDAMENTAL_THEOREM_OF_ALGEBRA
def FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT : thm := BFundTheorem.FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT

/-- `needs "Complex/fundamental.ml"`: already done by importing this module. -/
def ensureFundamental : IO Unit := pure ()

end SessionComplex.Fundamental

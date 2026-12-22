/- ---------------------------------------------------------------------- -/
/- Session wiring for Complex/quelim.ml                                     . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionComplex/Quelim.lean

  The session half of the quelim.ml translation: it supplies HolComplex.Quelim's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Complex/quelim.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolComplex.Quelim
import SessionLibrary.Analysis
import SessionLibrary.Transc
import SessionLibrary.Floor
import SessionComplex.ComplexNumbers
import SessionComplex.ComplexTransc
import SessionComplex.CPoly
import SessionComplex.Fundamental

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionComplex.Quelim

/-- The core theorems quelim.ml uses. -/
def core1 : HolComplex.Quelim.CoreThms1 where
  ALL := Session.listDefs.ALL
  ARITH := Session.ARITH
  COMPLEX_ADD_LID := SessionComplex.ComplexNumbers.«COMPLEX_ADD_LID»
  COMPLEX_ADD_RID := SessionComplex.ComplexNumbers.«COMPLEX_ADD_RID»
  COMPLEX_ENTIRE := SessionComplex.ComplexNumbers.«COMPLEX_ENTIRE»
  COMPLEX_MUL_AC := SessionComplex.ComplexNumbers.«COMPLEX_MUL_AC»
  COMPLEX_MUL_ASSOC := SessionComplex.ComplexNumbers.«COMPLEX_MUL_ASSOC»
  COMPLEX_MUL_LID := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LID»
  COMPLEX_MUL_LINV := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LINV»
  COMPLEX_MUL_LZERO := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LZERO»
  COMPLEX_MUL_RID := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RID»
  COMPLEX_MUL_RINV := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RINV»
  COMPLEX_MUL_RZERO := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RZERO»
  COMPLEX_MUL_SYM := SessionComplex.ComplexNumbers.«COMPLEX_MUL_SYM»
  COMPLEX_POW_ADD := SessionComplex.ComplexNumbers.«COMPLEX_POW_ADD»
  COMPLEX_POW_EQ_0 := SessionComplex.ComplexNumbers.«COMPLEX_POW_EQ_0»
  COMPLEX_POW_MUL := SessionComplex.ComplexNumbers.«COMPLEX_POW_MUL»
  COMPLEX_SUB_RZERO := SessionComplex.ComplexNumbers.«COMPLEX_SUB_RZERO»
  CONJ_ACI := Session.CONJ_ACI
  CONJ_ASSOC := Session.CONJ_ASSOC
  CONS_11 := Session.listThms1.CONS_11
  CX_INJ := SessionComplex.ComplexNumbers.«CX_INJ»
  DEGREE_WELLDEF := SessionComplex.CPoly.«DEGREE_WELLDEF»
  DEGREE_ZERO := SessionComplex.CPoly.«DEGREE_ZERO»
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  EX := Session.listDefs.EX
  EXISTS_OR_THM := Session.EXISTS_OR_THM
  EXISTS_SIMP := Session.EXISTS_SIMP
  EXISTS_UNIQUE_THM := Session.EXISTS_UNIQUE_THM
  FUNDAMENTAL_THEOREM_OF_ALGEBRA := SessionComplex.Fundamental.«FUNDAMENTAL_THEOREM_OF_ALGEBRA»
  FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT := SessionComplex.Fundamental.«FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT»
  FUN_EQ_THM := Session.FUN_EQ_THM
  LAST := Session.listDefs.LAST
  LAST_CLAUSES := Session.listThms1.LAST_CLAUSES
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LENGTH := Session.listDefs.LENGTH
  LENGTH_EQ_NIL := Session.listThms1.LENGTH_EQ_NIL
  LENGTH_NORMALIZE_LE := SessionComplex.CPoly.«LENGTH_NORMALIZE_LE»
  LE_0 := Session.LE_0
  LINEAR_MUL_DEGREE := SessionComplex.CPoly.«LINEAR_MUL_DEGREE»
  LINEAR_POW_MUL_DEGREE := SessionComplex.CPoly.«LINEAR_POW_MUL_DEGREE»
  LT_IMP_LE := Session.LT_IMP_LE
  NORMALIZE_EQ := SessionComplex.CPoly.«NORMALIZE_EQ»
  NORMAL_DEGREE := SessionComplex.CPoly.«NORMAL_DEGREE»
  NORMAL_NORMALIZE := SessionComplex.CPoly.«NORMAL_NORMALIZE»
  NOT_CONS_NIL := Session.listThms1.NOT_CONS_NIL
  NOT_EX := Session.listThms1.NOT_EX
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IMP := Session.NOT_IMP
  NOT_LE := Session.NOT_LE
  NOT_SUC := Session.NOT_SUC
  ORDER := SessionComplex.CPoly.«ORDER»
  ORDER_DEGREE := SessionComplex.CPoly.«ORDER_DEGREE»
  ORDER_ROOT := SessionComplex.CPoly.«ORDER_ROOT»
  POLY_0 := SessionComplex.Fundamental.«POLY_0»
  POLY_ADD := SessionComplex.CPoly.«POLY_ADD»
  POLY_ADD_CLAUSES := SessionComplex.CPoly.«POLY_ADD_CLAUSES»
  POLY_CMUL := SessionComplex.CPoly.«POLY_CMUL»
  POLY_DIVIDES_REFL := SessionComplex.CPoly.«POLY_DIVIDES_REFL»
  POLY_DIVIDES_ZERO := SessionComplex.CPoly.«POLY_DIVIDES_ZERO»
  POLY_ENTIRE := SessionComplex.CPoly.«POLY_ENTIRE»
  POLY_EXP := SessionComplex.CPoly.«POLY_EXP»
  POLY_LINEAR_DIVIDES := SessionComplex.CPoly.«POLY_LINEAR_DIVIDES»
  POLY_MUL := SessionComplex.CPoly.«POLY_MUL»
  POLY_MUL_CLAUSES := SessionComplex.CPoly.«POLY_MUL_CLAUSES»
  POLY_NORMALIZE := SessionComplex.CPoly.«POLY_NORMALIZE»
  POLY_NORMALIZE_ZERO := SessionComplex.CPoly.«POLY_NORMALIZE_ZERO»
  POLY_ZERO := SessionComplex.CPoly.«POLY_ZERO»
  PRE := Session.PRE
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  RIGHT_EXISTS_AND_THM := Session.RIGHT_EXISTS_AND_THM
  SUB := Session.SUB
  SUB_ADD := Session.SUB_ADD
  complex_pow := SessionComplex.ComplexNumbers.«complex_pow»
  constant := SessionComplex.Fundamental.«constant»
  degree := SessionComplex.CPoly.«degree»
  divides := SessionComplex.CPoly.«divides»
  list_INDUCT := Session.list_INDUCT
  normalize := SessionComplex.CPoly.«normalize»
  num_WF := Session.num_WF
  poly := SessionComplex.CPoly.«poly»
  poly_cmul := SessionComplex.CPoly.«poly_cmul»
  poly_exp := SessionComplex.CPoly.«poly_exp»

/-- What quelim.ml uses from Session. -/
def deps : HolComplex.Quelim.QuelimDeps where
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
  SIMPLE_COMPLEX_ARITH_TAC := SessionComplex.ComplexNumbers.SIMPLE_COMPLEX_ARITH_TAC
  SIMPLE_COMPLEX_ARITH := SessionComplex.CPoly.SIMPLE_COMPLEX_ARITH
  COMPLEX_RAT_ADD_CONV := SessionComplex.CPoly.COMPLEX_RAT_ADD_CONV
  COMPLEX_RAT_MUL_CONV := SessionComplex.CPoly.COMPLEX_RAT_MUL_CONV
  COMPLEX_RAT_EQ_CONV := SessionComplex.CPoly.COMPLEX_RAT_EQ_CONV
  LIST_INDUCT_TAC := Session.LIST_INDUCT_TAC
  NUM_SUC_CONV := Session.NUM_SUC_CONV
  NUM_LT_CONV := Session.NUM_LT_CONV
  DNF_CONV := Session.DNF_CONV
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  basic_rewrites := Session.basic_rewrites
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in quelim.ml order. -/
initialize BQuelimThms : HolComplex.Quelim.QuelimThms ←
  ioB "setupQuelimThms" (HolComplex.Quelim.setupQuelimThms deps).run
initialize BQuelimConvs : HolComplex.Quelim.QuelimConvs ←
  ioB "setupQuelimConvs" (HolComplex.Quelim.setupQuelimConvs deps BQuelimThms).run

-- QuelimThms
def NULLSTELLENSATZ_LEMMA : thm := BQuelimThms.NULLSTELLENSATZ_LEMMA
def NULLSTELLENSATZ_UNIVARIATE : thm := BQuelimThms.NULLSTELLENSATZ_UNIVARIATE
def CONSTANT_DEGREE : thm := BQuelimThms.CONSTANT_DEGREE
def DIVIDES_DEGREE_LEMMA : thm := BQuelimThms.DIVIDES_DEGREE_LEMMA
def DIVIDES_DEGREE : thm := BQuelimThms.DIVIDES_DEGREE

-- QuelimConvs
def MPOLY_BASE_CONV : List term → HolCore.Equal.ioconv := BQuelimConvs.MPOLY_BASE_CONV
def MPOLY_NORM_CONV : List term → HolCore.Equal.ioconv := BQuelimConvs.MPOLY_NORM_CONV
def MPOLY_ADD_CONV : (List term → HolCore.Equal.ioconv) := BQuelimConvs.MPOLY_ADD_CONV
def MPOLY_TADD_CONV : (List term → HolCore.Equal.ioconv) := BQuelimConvs.MPOLY_TADD_CONV
def MPOLY_CMUL_CONV : (List term → HolCore.Equal.ioconv) := BQuelimConvs.MPOLY_CMUL_CONV
def MPOLY_TCMUL_CONV : (List term → HolCore.Equal.ioconv) := BQuelimConvs.MPOLY_TCMUL_CONV
def MPOLY_MUL_CONV : (List term → HolCore.Equal.ioconv) := BQuelimConvs.MPOLY_MUL_CONV
def MPOLY_TMUL_CONV : (List term → HolCore.Equal.ioconv) := BQuelimConvs.MPOLY_TMUL_CONV
def MPOLY_SUB_CONV : List term → HolCore.Equal.ioconv := BQuelimConvs.MPOLY_SUB_CONV
def MPOLY_POW_CONV : List term → HolCore.Equal.ioconv := BQuelimConvs.MPOLY_POW_CONV
def POLYNATE_CONV : List term → HolCore.Equal.ioconv := BQuelimConvs.POLYNATE_CONV
def POLY_PAD_RULE : List term → thm → ExceptT String IO thm := BQuelimConvs.POLY_PAD_RULE
def POLY_CANCEL_EQ_CONV : List term → Nat → thm → thm → HolCore.Equal.ioconv := BQuelimConvs.POLY_CANCEL_EQ_CONV
def RESOLVE_EQ_RAW : List thm → term → ExceptT String IO thm := BQuelimConvs.RESOLVE_EQ_RAW
def RESOLVE_EQ : List thm → term → ExceptT String IO thm := BQuelimConvs.RESOLVE_EQ
def POLY_CANCEL_ENE_CONV : List term → Nat → thm → thm → HolCore.Equal.ioconv := BQuelimConvs.POLY_CANCEL_ENE_CONV
def RESOLVE_NE : List thm → HolCore.Equal.ioconv := BQuelimConvs.RESOLVE_NE
def LAST_CONV : HolCore.Equal.ioconv := BQuelimConvs.LAST_CONV
def LENGTH_CONV : HolCore.Equal.ioconv := BQuelimConvs.LENGTH_CONV
def EXPAND_EX_BETA_CONV : HolCore.Equal.ioconv := BQuelimConvs.EXPAND_EX_BETA_CONV
def POLY_DIVIDES_PAD_RULE : List term → Nat → term → ExceptT String IO thm := BQuelimConvs.POLY_DIVIDES_PAD_RULE
def POLY_DIVIDES_PAD_CONST_RULE : List term → Nat → term → term → ExceptT String IO thm := BQuelimConvs.POLY_DIVIDES_PAD_CONST_RULE
def EXPAND_EX_BETA_RESOLVE_CONV : List thm → HolCore.Equal.ioconv := BQuelimConvs.EXPAND_EX_BETA_RESOLVE_CONV
def POLY_DIVIDES_CONV : List thm → List term → HolCore.Equal.ioconv := BQuelimConvs.POLY_DIVIDES_CONV
def BASIC_QUELIM_CONV : List thm → List term → HolCore.Equal.ioconv := BQuelimConvs.BASIC_QUELIM_CONV
def POLY_NE_MULT_CONV : List term → HolCore.Equal.ioconv := BQuelimConvs.POLY_NE_MULT_CONV
def CORE_QUELIM_CONV : List thm → List term → HolCore.Equal.ioconv := BQuelimConvs.CORE_QUELIM_CONV
def RESOLVE_EQ_NE : List thm → term → ExceptT String IO thm := BQuelimConvs.RESOLVE_EQ_NE
def COMPLEX_QUELIM_CONV : List thm → List term → HolCore.Equal.ioconv := BQuelimConvs.COMPLEX_QUELIM_CONV
def NNF_COND_CONV : HolCore.Equal.ioconv := BQuelimConvs.NNF_COND_CONV
def FULL_COMPLEX_QUELIM_CONV : HolCore.Equal.ioconv := BQuelimConvs.FULL_COMPLEX_QUELIM_CONV

/-- `needs "Complex/quelim.ml"`: already done by importing this module. -/
def ensureQuelim : IO Unit := pure ()

end SessionComplex.Quelim

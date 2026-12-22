/- ---------------------------------------------------------------------- -/
/- Session wiring for Complex/cpoly.ml                                      . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionComplex/CPoly.lean

  The session half of the cpoly.ml translation: it supplies HolComplex.CPoly's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Complex/cpoly.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolComplex.CPoly
import SessionLibrary.Analysis
import SessionLibrary.Transc
import SessionComplex.ComplexNumbers

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionComplex.CPoly

/-- The core theorems cpoly.ml uses. -/
def core1 : HolComplex.CPoly.CoreThms1 where
  ADD_CLAUSES := Session.ADD_CLAUSES
  ALL := Session.listDefs.ALL
  ARITH := Session.ARITH
  COMPLEX_ADD_AC := SessionComplex.ComplexNumbers.«COMPLEX_ADD_AC»
  COMPLEX_ADD_LDISTRIB := SessionComplex.ComplexNumbers.«COMPLEX_ADD_LDISTRIB»
  COMPLEX_ADD_LID := SessionComplex.ComplexNumbers.«COMPLEX_ADD_LID»
  COMPLEX_ADD_LINV := SessionComplex.ComplexNumbers.«COMPLEX_ADD_LINV»
  COMPLEX_ADD_RID := SessionComplex.ComplexNumbers.«COMPLEX_ADD_RID»
  COMPLEX_ENTIRE := SessionComplex.ComplexNumbers.«COMPLEX_ENTIRE»
  COMPLEX_MUL_AC := SessionComplex.ComplexNumbers.«COMPLEX_MUL_AC»
  COMPLEX_MUL_ASSOC := SessionComplex.ComplexNumbers.«COMPLEX_MUL_ASSOC»
  COMPLEX_MUL_LID := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LID»
  COMPLEX_MUL_LNEG := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LNEG»
  COMPLEX_MUL_LZERO := SessionComplex.ComplexNumbers.«COMPLEX_MUL_LZERO»
  COMPLEX_MUL_RID := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RID»
  COMPLEX_MUL_RNEG := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RNEG»
  COMPLEX_MUL_RZERO := SessionComplex.ComplexNumbers.«COMPLEX_MUL_RZERO»
  COMPLEX_NEG_NEG := SessionComplex.ComplexNumbers.«COMPLEX_NEG_NEG»
  COMPLEX_NORM_CX := SessionComplex.ComplexNumbers.«COMPLEX_NORM_CX»
  COMPLEX_NORM_POS := SessionComplex.ComplexNumbers.«COMPLEX_NORM_POS»
  COMPLEX_SUB_REFL := SessionComplex.ComplexNumbers.«COMPLEX_SUB_REFL»
  COND_CLAUSES := Session.COND_CLAUSES
  CONS_11 := Session.listThms1.CONS_11
  CX_ADD := SessionComplex.ComplexNumbers.«CX_ADD»
  CX_INJ := SessionComplex.ComplexNumbers.«CX_INJ»
  CX_MUL := SessionComplex.ComplexNumbers.«CX_MUL»
  DE_MORGAN_THM := Session.DE_MORGAN_THM
  EQ_IMP := Session.EQ_IMP
  EQ_REFL := Session.EQ_REFL
  EQ_TRANS := Session.EQ_TRANS
  EXTENSION := Session.EXTENSION
  FINITE_RULES := Session.FINITE_RULES
  FINITE_SUBSET := Session.FINITE_SUBSET
  FUN_EQ_THM := Session.FUN_EQ_THM
  HD := Session.listDefs.HD
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_INSERT := Session.IN_INSERT
  LAST := Session.listDefs.LAST
  LE := Session.LE
  LEFT_AND_FORALL_THM := Session.LEFT_AND_FORALL_THM
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LENGTH := Session.listDefs.LENGTH
  LENGTH_EQ_NIL := Session.listThms1.LENGTH_EQ_NIL
  LE_EXISTS := Session.LE_EXISTS
  LE_REFL := Session.LE_REFL
  LE_SUC := Session.LE_SUC
  LE_SUC_LT := Session.LE_SUC_LT
  LT := Session.LT
  LT_ADD_LCANCEL := Session.LT_ADD_LCANCEL
  LT_CASES := Session.LT_CASES
  LT_SUC_LE := Session.LT_SUC_LE
  NOT_CONS_NIL := Session.listThms1.NOT_CONS_NIL
  NOT_EXISTS_THM := Session.NOT_EXISTS_THM
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_LE := Session.NOT_LE
  NOT_SUC := Session.NOT_SUC
  PRE := Session.PRE
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  RIGHT_IMP_EXISTS_THM := Session.RIGHT_IMP_EXISTS_THM
  SELECT_UNIQUE := Session.SELECT_UNIQUE
  SUBSET := Session.SUBSET
  SUC_INJ := Session.SUC_INJ
  TL := Session.listDefs.TL
  complex_pow := SessionComplex.ComplexNumbers.«complex_pow»
  complex_sub := SessionComplex.ComplexNumbers.«complex_sub»
  list_INDUCT := Session.list_INDUCT
  list_RECURSION := Session.list_RECURSION
  num_RECURSION := Session.num_RECURSION

/-- What cpoly.ml uses from Session. -/
def deps : HolComplex.CPoly.CPolyDeps where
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
  new_recursive_definition ax s := do
    ExceptT.mk (Session.new_recursive_definition ax (← HolLight.q s))
  prioritize_complex := SessionComplex.ComplexNumbers.prioritize_complex
  parse_as_infix := Session.parse_as_infix
  override_interface s t := ExceptT.mk (Session.override_interface s t)
  LIST_INDUCT_TAC := Session.LIST_INDUCT_TAC
  REAL_ARITH t := ExceptT.mk (Session.REAL_ARITH3 t)
  REAL_ARITH_TAC := Session.REAL_ARITH_TAC2
  SIMPLE_COMPLEX_ARITH_TAC := SessionComplex.ComplexNumbers.SIMPLE_COMPLEX_ARITH_TAC
  prove_recursive_functions_exist ax t :=
    ExceptT.mk (Session.prove_recursive_functions_exist ax t)
  REAL_RAT_ADD_CONV := Session.REAL_RAT_ADD_CONV
  REAL_RAT_MUL_CONV := Session.REAL_RAT_MUL_CONV
  REAL_RAT_EQ_CONV := Session.REAL_RAT_EQ_CONV
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in cpoly.ml order. -/
initialize BBasics : HolComplex.CPoly.Basics ←
  ioB "setupBasics" (HolComplex.CPoly.setupBasics deps).run
initialize BOrder : HolComplex.CPoly.Order ←
  ioB "setupOrder" (HolComplex.CPoly.setupOrder deps BBasics).run

-- Basics
def SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm := BBasics.SIMPLE_COMPLEX_ARITH
def poly : thm := BBasics.poly
def poly_add : thm := BBasics.poly_add
def poly_cmul : thm := BBasics.poly_cmul
def poly_neg : thm := BBasics.poly_neg
def poly_mul : thm := BBasics.poly_mul
def poly_exp : thm := BBasics.poly_exp
def POLY_ADD_CLAUSES : thm := BBasics.POLY_ADD_CLAUSES
def POLY_CMUL_CLAUSES : thm := BBasics.POLY_CMUL_CLAUSES
def POLY_NEG_CLAUSES : thm := BBasics.POLY_NEG_CLAUSES
def POLY_MUL_CLAUSES : thm := BBasics.POLY_MUL_CLAUSES
def POLY_ADD : thm := BBasics.POLY_ADD
def POLY_CMUL : thm := BBasics.POLY_CMUL
def POLY_NEG : thm := BBasics.POLY_NEG
def POLY_MUL : thm := BBasics.POLY_MUL
def POLY_EXP : thm := BBasics.POLY_EXP
def POLY_ADD_RZERO : thm := BBasics.POLY_ADD_RZERO
def POLY_MUL_ASSOC : thm := BBasics.POLY_MUL_ASSOC
def POLY_EXP_ADD : thm := BBasics.POLY_EXP_ADD
def POLY_LINEAR_REM : thm := BBasics.POLY_LINEAR_REM
def POLY_LINEAR_DIVIDES : thm := BBasics.POLY_LINEAR_DIVIDES
def POLY_LENGTH_MUL : thm := BBasics.POLY_LENGTH_MUL
def POLY_ROOTS_INDEX_LEMMA : thm := BBasics.POLY_ROOTS_INDEX_LEMMA
def POLY_ROOTS_INDEX_LENGTH : thm := BBasics.POLY_ROOTS_INDEX_LENGTH
def POLY_ROOTS_FINITE_LEMMA : thm := BBasics.POLY_ROOTS_FINITE_LEMMA
def FINITE_LEMMA : thm := BBasics.FINITE_LEMMA
def POLY_ROOTS_FINITE : thm := BBasics.POLY_ROOTS_FINITE
def POLY_ENTIRE_LEMMA : thm := BBasics.POLY_ENTIRE_LEMMA
def POLY_ENTIRE : thm := BBasics.POLY_ENTIRE
def POLY_MUL_LCANCEL : thm := BBasics.POLY_MUL_LCANCEL
def POLY_EXP_EQ_0 : thm := BBasics.POLY_EXP_EQ_0
def POLY_PRIME_EQ_0 : thm := BBasics.POLY_PRIME_EQ_0
def POLY_EXP_PRIME_EQ_0 : thm := BBasics.POLY_EXP_PRIME_EQ_0
def POLY_ZERO_LEMMA : thm := BBasics.POLY_ZERO_LEMMA
def POLY_ZERO : thm := BBasics.POLY_ZERO
def divides : thm := BBasics.divides
def POLY_PRIMES : thm := BBasics.POLY_PRIMES
def POLY_DIVIDES_REFL : thm := BBasics.POLY_DIVIDES_REFL
def POLY_DIVIDES_TRANS : thm := BBasics.POLY_DIVIDES_TRANS
def POLY_DIVIDES_EXP : thm := BBasics.POLY_DIVIDES_EXP
def POLY_EXP_DIVIDES : thm := BBasics.POLY_EXP_DIVIDES
def POLY_DIVIDES_ADD : thm := BBasics.POLY_DIVIDES_ADD
def POLY_DIVIDES_SUB : thm := BBasics.POLY_DIVIDES_SUB
def POLY_DIVIDES_SUB2 : thm := BBasics.POLY_DIVIDES_SUB2
def POLY_DIVIDES_ZERO : thm := BBasics.POLY_DIVIDES_ZERO

-- Order
def POLY_ORDER_EXISTS : thm := BOrder.POLY_ORDER_EXISTS
def POLY_ORDER : thm := BOrder.POLY_ORDER
def order : thm := BOrder.order
def ORDER : thm := BOrder.ORDER
def ORDER_THM : thm := BOrder.ORDER_THM
def ORDER_UNIQUE : thm := BOrder.ORDER_UNIQUE
def ORDER_POLY : thm := BOrder.ORDER_POLY
def ORDER_ROOT : thm := BOrder.ORDER_ROOT
def ORDER_DIVIDES : thm := BOrder.ORDER_DIVIDES
def ORDER_DECOMP : thm := BOrder.ORDER_DECOMP
def ORDER_MUL : thm := BOrder.ORDER_MUL
def normalize : thm := BOrder.normalize
def POLY_NORMALIZE : thm := BOrder.POLY_NORMALIZE
def LENGTH_NORMALIZE_LE : thm := BOrder.LENGTH_NORMALIZE_LE
def degree : thm := BOrder.degree
def DEGREE_ZERO : thm := BOrder.DEGREE_ZERO
def POLY_CONS_EQ : thm := BOrder.POLY_CONS_EQ
def POLY_NORMALIZE_ZERO : thm := BOrder.POLY_NORMALIZE_ZERO
def POLY_NORMALIZE_EQ_LEMMA : thm := BOrder.POLY_NORMALIZE_EQ_LEMMA
def POLY_NORMALIZE_EQ : thm := BOrder.POLY_NORMALIZE_EQ
def DEGREE_WELLDEF : thm := BOrder.DEGREE_WELLDEF
def NORMALIZE_EQ : thm := BOrder.NORMALIZE_EQ
def NORMAL_DEGREE : thm := BOrder.NORMAL_DEGREE
def LAST_LINEAR_MUL_LEMMA : thm := BOrder.LAST_LINEAR_MUL_LEMMA
def LAST_LINEAR_MUL : thm := BOrder.LAST_LINEAR_MUL
def NORMAL_NORMALIZE : thm := BOrder.NORMAL_NORMALIZE
def LINEAR_MUL_DEGREE : thm := BOrder.LINEAR_MUL_DEGREE
def LINEAR_POW_MUL_DEGREE : thm := BOrder.LINEAR_POW_MUL_DEGREE
def ORDER_DEGREE : thm := BOrder.ORDER_DEGREE
def POLY_ROOTS_FINITE_SET : thm := BOrder.POLY_ROOTS_FINITE_SET
def COMPLEX_RAT_MUL_CONV : HolCore.Equal.ioconv := BOrder.COMPLEX_RAT_MUL_CONV
def COMPLEX_RAT_ADD_CONV : HolCore.Equal.ioconv := BOrder.COMPLEX_RAT_ADD_CONV
def COMPLEX_RAT_EQ_CONV : HolCore.Equal.ioconv := BOrder.COMPLEX_RAT_EQ_CONV
def POLY_CMUL_CONV : HolCore.Equal.ioconv := BOrder.POLY_CMUL_CONV
def POLY_ADD_CONV : HolCore.Equal.ioconv := BOrder.POLY_ADD_CONV
def POLY_MUL_CONV : HolCore.Equal.ioconv := BOrder.POLY_MUL_CONV
def POLY_NORMALIZE_CONV : HolCore.Equal.ioconv := BOrder.POLY_NORMALIZE_CONV

/-- `needs "Complex/cpoly.ml"`: already done by importing this module. -/
def ensureCPoly : IO Unit := pure ()

end SessionComplex.CPoly

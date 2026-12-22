/- ---------------------------------------------------------------------- -/
/- Session wiring for Complex/complexnumbers.ml                             . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionComplex/ComplexNumbers.lean

  The session half of the complexnumbers.ml translation: it supplies HolComplex.ComplexNumbers's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "Complex/complexnumbers.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolComplex.ComplexNumbers
import SessionLibrary.Analysis
import SessionLibrary.Transc

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionComplex.ComplexNumbers

/-- The core theorems complexnumbers.ml uses. -/
def core1 : HolComplex.ComplexNumbers.CoreThms1 where
  ADD_CLAUSES := Session.ADD_CLAUSES
  EVEN := Session.EVEN
  EXISTS_SIMP := Session.EXISTS_SIMP
  FORALL_SIMP := Session.FORALL_SIMP
  MULT_CLAUSES := Session.MULT_CLAUSES
  NOT_SUC := Session.NOT_SUC
  PAIR_EQ := Session.PAIR_EQ
  POW_2_SQRT_ABS := Session.POW_2_SQRT_ABS
  REAL_ABS_NUM := Session.REAL_ABS_NUM
  REAL_ABS_NZ := Session.REAL_ABS_NZ
  REAL_ADD_LID := Session.REAL_ADD_LID
  REAL_ADD_RID := Session.REAL_ADD_RID
  REAL_DIV_1 := Session.REAL_DIV_1
  REAL_ENTIRE := Session.REAL_ENTIRE
  REAL_EQ_NEG2 := Session.REAL_EQ_NEG2
  REAL_INV_0 := Session.REAL_INV_0
  REAL_INV_MUL := Session.REAL_INV_MUL
  REAL_LE_ADD := Session.REAL_LE_ADD
  REAL_LE_INV_EQ := Session.REAL_LE_INV_EQ
  REAL_LE_MUL := SessionLibrary.Analysis.«REAL_LE_MUL»
  REAL_LE_SQUARE := SessionLibrary.Analysis.«REAL_LE_SQUARE»
  REAL_LE_SQUARE_ABS := Session.REAL_LE_SQUARE_ABS
  REAL_LE_SUB_RADD := SessionLibrary.Analysis.«REAL_LE_SUB_RADD»
  REAL_MUL_AC := Session.REAL_MUL_AC
  REAL_MUL_ASSOC := Session.REAL_MUL_ASSOC
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LNEG := Session.REAL_MUL_LNEG
  REAL_MUL_LZERO := SessionLibrary.Analysis.«REAL_MUL_LZERO»
  REAL_MUL_RINV := SessionLibrary.Analysis.«REAL_MUL_RINV»
  REAL_MUL_RINV_UNIQ := Session.REAL_MUL_RINV_UNIQ
  REAL_MUL_RNEG := Session.REAL_MUL_RNEG
  REAL_MUL_RZERO := SessionLibrary.Analysis.«REAL_MUL_RZERO»
  REAL_NEG_0 := SessionLibrary.Analysis.«REAL_NEG_0»
  REAL_NEG_ADD := SessionLibrary.Analysis.«REAL_NEG_ADD»
  REAL_NEG_NEG := SessionLibrary.Analysis.«REAL_NEG_NEG»
  REAL_POS := SessionLibrary.Analysis.«REAL_POS»
  REAL_POW_2 := Session.REAL_POW_2
  REAL_POW_INV := Session.REAL_POW_INV
  REAL_SOS_EQ_0 := Session.REAL_SOS_EQ_0
  REAL_SUB_RZERO := SessionLibrary.Analysis.«REAL_SUB_RZERO»
  SQRT_0 := Session.SQRT_0
  SQRT_1 := Session.SQRT_1
  SQRT_INJ := Session.SQRT_INJ
  SQRT_MUL := Session.SQRT_MUL
  SQRT_POS_LE := Session.SQRT_POS_LE
  SQRT_POW_2 := Session.SQRT_POW_2
  TRUTH := Session.TRUTH
  num_RECURSION := Session.num_RECURSION
  real_abs := Session.real_abs
  real_div := Session.real_div
  real_pow := Session.real_pow
  real_sub := Session.real_sub

/-- What complexnumbers.ml uses from Session. -/
def deps : HolComplex.ComplexNumbers.ComplexNumbersDeps where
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
  new_type_definition ty names th :=
    ExceptT.mk (Session.new_type_definition ty names.1 names.2 th)
  new_recursive_definition ax s := do
    ExceptT.mk (Session.new_recursive_definition ax (← HolLight.q s))
  prioritize_real := Session.prioritize_real
  prioritize_overload := Session.prioritize_overload
  make_overloadable s ty := ExceptT.mk (Session.make_overloadable s ty)
  overload_interface s t := ExceptT.mk (Session.overload_interface s t)
  REAL_ARITH t := ExceptT.mk (Session.REAL_ARITH3 t)
  REAL_ARITH_TAC := Session.REAL_ARITH_TAC2
  REAL_RING t := ExceptT.mk (Session.REAL_RING t)
  REAL_FIELD t := ExceptT.mk (Session.REAL_FIELD t)
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  REAL_RAT_ADD_CONV := Session.REAL_RAT_ADD_CONV
  REAL_RAT_MUL_CONV := Session.REAL_RAT_MUL_CONV
  REAL_RAT_EQ_CONV := Session.REAL_RAT_EQ_CONV
  REAL_RAT_INV_CONV := Session.REAL_RAT_INV_CONV
  NNF_CONV := Session.NNF_CONV
  NNFC_CONV := Session.NNFC_CONV
  PRENEX_CONV := Session.PRENEX_CONV
  WEAK_CNF_CONV := Session.WEAK_CNF_CONV
  CONJ_CANON_CONV := Session.CONJ_CANON_CONV
  CONDS_CELIM_CONV := Session.CONDS_CELIM_CONV
  ratSyntax := Session.RSyn
  SEMIRING_NORMALIZERS_CONV sth rth isc addc mulc powc ord := do
    let sctx ← HolMath.Normalizer.setupSemiringCtx Session.TRUTH Session.NmzP.2 sth rth isc
      addc mulc powc ord
    pure (HolMath.Normalizer.SEMIRING_NORMALIZERS_CONV sctx Session.NUM_ADD_CONV
      Session.NUM_SUC_CONV Session.NUM_MULT_CONV Session.num_CONV)
  RING_AND_IDEAL_CONV K := do
    let R ← HolMath.Grobner.setupRingCtx Session.GrG Session.Nm.numK (concl Session.TRUTH)
      Session.PRESIMP_CONV Session.CONDS_ELIM_CONV Session.NNF_CONV Session.WEAK_DNF_CONV
      Session.T.AND_FORALL_THM Session.T.LEFT_AND_FORALL_THM Session.T.RIGHT_AND_FORALL_THM
      Session.C.LEFT_OR_FORALL_THM Session.C.RIGHT_OR_FORALL_THM Session.T.OR_EXISTS_THM
      Session.T.LEFT_OR_EXISTS_THM Session.T.RIGHT_OR_EXISTS_THM
      Session.T.LEFT_AND_EXISTS_THM Session.T.RIGHT_AND_EXISTS_THM K
    pure (HolMath.Grobner.RING' R, HolMath.Grobner.ideal_cofactors R)
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in complexnumbers.ml order. -/
initialize BCNDefs : HolComplex.ComplexNumbers.CNDefs ←
  ioB "setupCNDefs" (HolComplex.ComplexNumbers.setupCNDefs deps).run
initialize BCNArith : HolComplex.ComplexNumbers.CNArith ←
  ioB "setupCNArith" (HolComplex.ComplexNumbers.setupCNArith deps BCNDefs).run
initialize BCNNorm : HolComplex.ComplexNumbers.CNNorm ←
  ioB "setupCNNorm" (HolComplex.ComplexNumbers.setupCNNorm deps BCNDefs BCNArith).run
initialize BCNRing : HolComplex.ComplexNumbers.CNRing ←
  ioB "setupCNRing" (HolComplex.ComplexNumbers.setupCNRing deps BCNDefs BCNArith BCNNorm).run

-- CNDefs
def complex_tybij_raw : thm := BCNDefs.complex_tybij_raw
def complex_tybij : thm := BCNDefs.complex_tybij
def RE_DEF : thm := BCNDefs.RE_DEF
def IM_DEF : thm := BCNDefs.IM_DEF
def prioritize_complex : ExceptT String IO Unit := BCNDefs.prioritize_complex
def complex_norm : thm := BCNDefs.complex_norm
def ii : thm := BCNDefs.ii
def CX_DEF : thm := BCNDefs.CX_DEF
def complex_neg : thm := BCNDefs.complex_neg
def complex_add : thm := BCNDefs.complex_add
def complex_sub : thm := BCNDefs.complex_sub
def complex_mul : thm := BCNDefs.complex_mul
def complex_inv : thm := BCNDefs.complex_inv
def complex_div : thm := BCNDefs.complex_div
def complex_pow : thm := BCNDefs.complex_pow
def RE : thm := BCNDefs.RE
def IM : thm := BCNDefs.IM
def COMPLEX : thm := BCNDefs.COMPLEX
def COMPLEX_EQ : thm := BCNDefs.COMPLEX_EQ
def SIMPLE_COMPLEX_ARITH_TAC : HolCore.Tactics.tactic := BCNDefs.SIMPLE_COMPLEX_ARITH_TAC
def SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm := BCNDefs.SIMPLE_COMPLEX_ARITH

-- CNArith
def COMPLEX_ADD_SYM : thm := BCNArith.COMPLEX_ADD_SYM
def COMPLEX_ADD_ASSOC : thm := BCNArith.COMPLEX_ADD_ASSOC
def COMPLEX_ADD_LID : thm := BCNArith.COMPLEX_ADD_LID
def COMPLEX_ADD_LINV : thm := BCNArith.COMPLEX_ADD_LINV
def COMPLEX_MUL_SYM : thm := BCNArith.COMPLEX_MUL_SYM
def COMPLEX_MUL_ASSOC : thm := BCNArith.COMPLEX_MUL_ASSOC
def COMPLEX_MUL_LID : thm := BCNArith.COMPLEX_MUL_LID
def COMPLEX_ADD_LDISTRIB : thm := BCNArith.COMPLEX_ADD_LDISTRIB
def COMPLEX_ADD_AC : thm := BCNArith.COMPLEX_ADD_AC
def COMPLEX_MUL_AC : thm := BCNArith.COMPLEX_MUL_AC
def COMPLEX_ADD_RID : thm := BCNArith.COMPLEX_ADD_RID
def COMPLEX_MUL_RID : thm := BCNArith.COMPLEX_MUL_RID
def COMPLEX_ADD_RINV : thm := BCNArith.COMPLEX_ADD_RINV
def COMPLEX_ADD_RDISTRIB : thm := BCNArith.COMPLEX_ADD_RDISTRIB
def COMPLEX_EQ_ADD_LCANCEL : thm := BCNArith.COMPLEX_EQ_ADD_LCANCEL
def COMPLEX_EQ_ADD_RCANCEL : thm := BCNArith.COMPLEX_EQ_ADD_RCANCEL
def COMPLEX_MUL_RZERO : thm := BCNArith.COMPLEX_MUL_RZERO
def COMPLEX_MUL_LZERO : thm := BCNArith.COMPLEX_MUL_LZERO
def COMPLEX_NEG_NEG : thm := BCNArith.COMPLEX_NEG_NEG
def COMPLEX_MUL_RNEG : thm := BCNArith.COMPLEX_MUL_RNEG
def COMPLEX_MUL_LNEG : thm := BCNArith.COMPLEX_MUL_LNEG
def COMPLEX_NEG_ADD : thm := BCNArith.COMPLEX_NEG_ADD
def COMPLEX_NEG_0 : thm := BCNArith.COMPLEX_NEG_0
def COMPLEX_EQ_ADD_LCANCEL_0 : thm := BCNArith.COMPLEX_EQ_ADD_LCANCEL_0
def COMPLEX_EQ_ADD_RCANCEL_0 : thm := BCNArith.COMPLEX_EQ_ADD_RCANCEL_0
def COMPLEX_LNEG_UNIQ : thm := BCNArith.COMPLEX_LNEG_UNIQ
def COMPLEX_RNEG_UNIQ : thm := BCNArith.COMPLEX_RNEG_UNIQ
def COMPLEX_NEG_LMUL : thm := BCNArith.COMPLEX_NEG_LMUL
def COMPLEX_NEG_RMUL : thm := BCNArith.COMPLEX_NEG_RMUL
def COMPLEX_NEG_MUL2 : thm := BCNArith.COMPLEX_NEG_MUL2
def COMPLEX_SUB_ADD : thm := BCNArith.COMPLEX_SUB_ADD
def COMPLEX_SUB_ADD2 : thm := BCNArith.COMPLEX_SUB_ADD2
def COMPLEX_SUB_REFL : thm := BCNArith.COMPLEX_SUB_REFL
def COMPLEX_SUB_0 : thm := BCNArith.COMPLEX_SUB_0
def COMPLEX_NEG_EQ_0 : thm := BCNArith.COMPLEX_NEG_EQ_0
def COMPLEX_NEG_SUB : thm := BCNArith.COMPLEX_NEG_SUB
def COMPLEX_ADD_SUB : thm := BCNArith.COMPLEX_ADD_SUB
def COMPLEX_NEG_EQ : thm := BCNArith.COMPLEX_NEG_EQ
def COMPLEX_NEG_MINUS1 : thm := BCNArith.COMPLEX_NEG_MINUS1
def COMPLEX_SUB_SUB : thm := BCNArith.COMPLEX_SUB_SUB
def COMPLEX_ADD2_SUB2 : thm := BCNArith.COMPLEX_ADD2_SUB2
def COMPLEX_SUB_LZERO : thm := BCNArith.COMPLEX_SUB_LZERO
def COMPLEX_SUB_RZERO : thm := BCNArith.COMPLEX_SUB_RZERO
def COMPLEX_SUB_LNEG : thm := BCNArith.COMPLEX_SUB_LNEG
def COMPLEX_SUB_RNEG : thm := BCNArith.COMPLEX_SUB_RNEG
def COMPLEX_SUB_NEG2 : thm := BCNArith.COMPLEX_SUB_NEG2
def COMPLEX_SUB_TRIANGLE : thm := BCNArith.COMPLEX_SUB_TRIANGLE
def COMPLEX_EQ_SUB_LADD : thm := BCNArith.COMPLEX_EQ_SUB_LADD
def COMPLEX_EQ_SUB_RADD : thm := BCNArith.COMPLEX_EQ_SUB_RADD
def COMPLEX_SUB_SUB2 : thm := BCNArith.COMPLEX_SUB_SUB2
def COMPLEX_ADD_SUB2 : thm := BCNArith.COMPLEX_ADD_SUB2
def COMPLEX_DIFFSQ : thm := BCNArith.COMPLEX_DIFFSQ
def COMPLEX_EQ_NEG2 : thm := BCNArith.COMPLEX_EQ_NEG2
def COMPLEX_SUB_LDISTRIB : thm := BCNArith.COMPLEX_SUB_LDISTRIB
def COMPLEX_SUB_RDISTRIB : thm := BCNArith.COMPLEX_SUB_RDISTRIB
def COMPLEX_MUL_2 : thm := BCNArith.COMPLEX_MUL_2

-- CNNorm
def CX_INJ : thm := BCNNorm.CX_INJ
def CX_NEG : thm := BCNNorm.CX_NEG
def CX_INV : thm := BCNNorm.CX_INV
def CX_ADD : thm := BCNNorm.CX_ADD
def CX_SUB : thm := BCNNorm.CX_SUB
def CX_MUL : thm := BCNNorm.CX_MUL
def CX_DIV : thm := BCNNorm.CX_DIV
def CX_POW : thm := BCNNorm.CX_POW
def CX_ABS : thm := BCNNorm.CX_ABS
def COMPLEX_NORM_CX : thm := BCNNorm.COMPLEX_NORM_CX
def COMPLEX_ENTIRE : thm := BCNNorm.COMPLEX_ENTIRE
def COMPLEX_POW_ADD : thm := BCNNorm.COMPLEX_POW_ADD
def COMPLEX_POW_POW : thm := BCNNorm.COMPLEX_POW_POW
def COMPLEX_POW_1 : thm := BCNNorm.COMPLEX_POW_1
def COMPLEX_POW_2 : thm := BCNNorm.COMPLEX_POW_2
def COMPLEX_POW_NEG : thm := BCNNorm.COMPLEX_POW_NEG
def COMPLEX_POW_ONE : thm := BCNNorm.COMPLEX_POW_ONE
def COMPLEX_POW_MUL : thm := BCNNorm.COMPLEX_POW_MUL
def COMPLEX_POW_II_2 : thm := BCNNorm.COMPLEX_POW_II_2
def COMPLEX_POW_EQ_0 : thm := BCNNorm.COMPLEX_POW_EQ_0
def COMPLEX_NORM_POS : thm := BCNNorm.COMPLEX_NORM_POS
def COMPLEX_ABS_NORM : thm := BCNNorm.COMPLEX_ABS_NORM
def COMPLEX_NORM_ZERO : thm := BCNNorm.COMPLEX_NORM_ZERO
def COMPLEX_NORM_NUM : thm := BCNNorm.COMPLEX_NORM_NUM
def COMPLEX_NORM_0 : thm := BCNNorm.COMPLEX_NORM_0
def COMPLEX_NORM_NZ : thm := BCNNorm.COMPLEX_NORM_NZ
def COMPLEX_NORM_NEG : thm := BCNNorm.COMPLEX_NORM_NEG
def COMPLEX_NORM_MUL : thm := BCNNorm.COMPLEX_NORM_MUL
def COMPLEX_NORM_POW : thm := BCNNorm.COMPLEX_NORM_POW
def COMPLEX_NORM_INV : thm := BCNNorm.COMPLEX_NORM_INV
def COMPLEX_NORM_DIV : thm := BCNNorm.COMPLEX_NORM_DIV
def COMPLEX_NORM_TRIANGLE : thm := BCNNorm.COMPLEX_NORM_TRIANGLE
def COMPLEX_NORM_TRIANGLE_SUB : thm := BCNNorm.COMPLEX_NORM_TRIANGLE_SUB
def COMPLEX_NORM_ABS_NORM : thm := BCNNorm.COMPLEX_NORM_ABS_NORM
def cnj : thm := BCNNorm.cnj
def CNJ_INJ : thm := BCNNorm.CNJ_INJ
def CNJ_CNJ : thm := BCNNorm.CNJ_CNJ
def CNJ_CX : thm := BCNNorm.CNJ_CX
def COMPLEX_NORM_CNJ : thm := BCNNorm.COMPLEX_NORM_CNJ
def CNJ_NEG : thm := BCNNorm.CNJ_NEG
def CNJ_INV : thm := BCNNorm.CNJ_INV
def CNJ_ADD : thm := BCNNorm.CNJ_ADD
def CNJ_SUB : thm := BCNNorm.CNJ_SUB
def CNJ_MUL : thm := BCNNorm.CNJ_MUL
def CNJ_DIV : thm := BCNNorm.CNJ_DIV
def CNJ_POW : thm := BCNNorm.CNJ_POW

-- CNRing
def is_complex_const : term → Bool := BCNRing.is_complex_const
def dest_complex_const : term → Except String Rat := BCNRing.dest_complex_const
def mk_complex_const : Rat → Except String term := BCNRing.mk_complex_const
def COMPLEX_RAT_MUL_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_RAT_MUL_CONV
def COMPLEX_RAT_ADD_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_RAT_ADD_CONV
def COMPLEX_RAT_EQ_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_RAT_EQ_CONV
def COMPLEX_RAT_POW_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_RAT_POW_CONV
def COMPLEX_POLY_CLAUSES : thm := BCNRing.COMPLEX_POLY_CLAUSES
def COMPLEX_POLY_NEG_CLAUSES : thm := BCNRing.COMPLEX_POLY_NEG_CLAUSES
def COMPLEX_POLY_NEG_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_POLY_NEG_CONV
def COMPLEX_POLY_ADD_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_POLY_ADD_CONV
def COMPLEX_POLY_SUB_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_POLY_SUB_CONV
def COMPLEX_POLY_MUL_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_POLY_MUL_CONV
def COMPLEX_POLY_POW_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_POLY_POW_CONV
def COMPLEX_POLY_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_POLY_CONV
def COMPLEX_RAT_INV_CONV : HolCore.Equal.ioconv := BCNRing.COMPLEX_RAT_INV_CONV
def COMPLEX_MUL_LINV : thm := BCNRing.COMPLEX_MUL_LINV
def COMPLEX_MUL_RINV : thm := BCNRing.COMPLEX_MUL_RINV
def COMPLEX_RING : (term → IO (Except String thm)) := BCNRing.COMPLEX_RING
def complex_ideal_cofactors : (List term → term → IO (Except String (List term))) := BCNRing.complex_ideal_cofactors
def COMPLEX_INV_0 : thm := BCNRing.COMPLEX_INV_0
def COMPLEX_INV_MUL : thm := BCNRing.COMPLEX_INV_MUL
def COMPLEX_INV_1 : thm := BCNRing.COMPLEX_INV_1
def COMPLEX_POW_INV : thm := BCNRing.COMPLEX_POW_INV
def COMPLEX_INV_INV : thm := BCNRing.COMPLEX_INV_INV
def COMPLEX_FIELD : term → IO (Except String thm) := BCNRing.COMPLEX_FIELD
def COMPLEX_POW_DIV : thm := BCNRing.COMPLEX_POW_DIV
def COMPLEX_DIV_REFL : thm := BCNRing.COMPLEX_DIV_REFL
def COMPLEX_EQ_MUL_LCANCEL : thm := BCNRing.COMPLEX_EQ_MUL_LCANCEL
def COMPLEX_EQ_MUL_RCANCEL : thm := BCNRing.COMPLEX_EQ_MUL_RCANCEL
def COMPLEX_MUL_RINV_UNIQ : thm := BCNRing.COMPLEX_MUL_RINV_UNIQ
def COMPLEX_MUL_LINV_UNIQ : thm := BCNRing.COMPLEX_MUL_LINV_UNIQ
def COMPLEX_DIV_LMUL : thm := BCNRing.COMPLEX_DIV_LMUL
def COMPLEX_DIV_RMUL : thm := BCNRing.COMPLEX_DIV_RMUL

/-- `needs "Complex/complexnumbers.ml"`: already done by importing this module. -/
def ensureComplexNumbers : IO Unit := pure ()

end SessionComplex.ComplexNumbers

/- ---------------------------------------------------------------------- -/
/- Session wiring for ANT/valuation_absolute.ml                         . -/
/- ---------------------------------------------------------------------- -/
/- File: SessionANT/ValuationAbsolute.lean

  The session half of the valuation_absolute.ml translation: it supplies HolANT.ValuationAbsolute's
  dependencies from Session and the modules of its `needs`, and exports
  every name under its HOL Light name.  Importing this module is
  `needs "ANT/valuation_absolute.ml"`.  The bundles are built by `initialize` when the module
  is loaded.
-/

import Session
import HolANT.ValuationAbsolute
import SessionLibrary.Binomial
import SessionLibrary.Iter
import SessionLibrary.Prime
import SessionLibrary.Pocklington
import SessionLibrary.Wo
import SessionLibrary.Card
import SessionLibrary.RingTheory
import SessionLibrary.Frag
import SessionLibrary.GroupTheory
import SessionLibrary.RingGroups
import SessionLibrary.Matroids
import SessionLibrary.Permutations
import SessionLibrary.RingDet
import SessionLibrary.FieldTheory
import SessionANT.Integral
import SessionANT.IdealArith
import SessionLibrary.Products
import SessionANT.Algmisc
import SessionANT.Dedekind
import SessionANT.DedekindStruct
import SessionANT.DedekindLocal
import SessionANT.DedekindValuation
import SessionANT.ValuationRing
import SessionANT.IdealNorm
import SessionANT.DedekindAbsolute
import SessionLibrary.Floor
import SessionMultiLib.Misc
import SessionMultiLib.Metric
import SessionMultiLib.Homology
import SessionMultiLib.Vectors
import SessionMultiLib.Determinants
import SessionMultiLib.Topology
import SessionMultiLib.Convex
import SessionMultiLib.Paths
import SessionMultiLib.Polytope
import SessionMultiLib.Degree
import SessionMultiLib.Derivatives
import SessionMultiLib.Integration
import SessionMultiLib.Measure
import SessionMultiLib.ComplexAlgebra
import SessionMultiLib.Complexes
import SessionMultiLib.Canal
import SessionMultiLib.Transcendentals
import SessionMultiLib.RealAnalysis
import SessionANT.AbsoluteValues

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionANT.ValuationAbsolute

/-- The core theorems valuation_absolute.ml uses. -/
def core1 : HolANT.ValuationAbsolute.CoreThms1 where
  ABSOLUTE_VALUE_DIV := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_DIV»
  ABSOLUTE_VALUE_EQUIVALENT_LE := SessionANT.AbsoluteValues.«ABSOLUTE_VALUE_EQUIVALENT_LE»
  ABSOLUTE_VALUE_INV := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_INV»
  ABSOLUTE_VALUE_POS := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_POS»
  ABSOLUTE_VALUE_POW := SessionANT.DedekindAbsolute.«ABSOLUTE_VALUE_POW»
  ARITH_EQ := Session.ARITH_EQ
  CARRIER_SUBRING_GENERATED_SUBRING := SessionLibrary.RingTheory.«CARRIER_SUBRING_GENERATED_SUBRING»
  CONTRAPOS_THM := Session.CONTRAPOS_THM
  EXTENSION := Session.EXTENSION
  FIELD_IMP_INTEGRAL_DOMAIN := SessionLibrary.RingTheory.«FIELD_IMP_INTEGRAL_DOMAIN»
  FIELD_INV_EQ_0 := SessionLibrary.RingTheory.«FIELD_INV_EQ_0»
  FIELD_MUL_LINV := SessionLibrary.RingTheory.«FIELD_MUL_LINV»
  FIELD_MUL_RINV := SessionLibrary.RingTheory.«FIELD_MUL_RINV»
  FIELD_NONTRIVIAL := SessionLibrary.RingTheory.«FIELD_NONTRIVIAL»
  FIELD_UNIT := SessionLibrary.RingTheory.«FIELD_UNIT»
  FIELD_ZPOW_CLAUSES := SessionLibrary.RingGroups.«FIELD_ZPOW_CLAUSES»
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  GROUP_ZPOW_ADD := SessionLibrary.GroupTheory.«GROUP_ZPOW_ADD»
  GROUP_ZPOW_MUL := SessionLibrary.GroupTheory.«GROUP_ZPOW_MUL»
  GROUP_ZPOW_POW := SessionLibrary.GroupTheory.«GROUP_ZPOW_POW»
  IMP_IMP := Session.IMP_IMP
  INTEGRAL_DOMAIN_MUL_EQ_0 := SessionLibrary.RingTheory.«INTEGRAL_DOMAIN_MUL_EQ_0»
  INT_IMAGE := Session.INT_IMAGE
  INT_NEG_0 := Session.INT_NEG_0
  INT_NEG_ADD := Session.INT_NEG_ADD
  INT_NEG_GE0 := Session.INT_NEG_GE0
  INT_NEG_NEG := Session.INT_NEG_NEG
  INT_NOT_LE := Session.INT_NOT_LE
  INT_OF_NUM_LE := Session.INT_OF_NUM_LE
  INT_POS := Session.INT_POS
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_RING_IDEAL_0 := SessionLibrary.RingTheory.«IN_RING_IDEAL_0»
  IN_RING_IDEAL_RMUL := SessionLibrary.RingTheory.«IN_RING_IDEAL_RMUL»
  IN_SING := Session.IN_SING
  IN_SUBRING_0 := SessionLibrary.RingTheory.«IN_SUBRING_0»
  IN_SUBRING_1 := SessionLibrary.RingTheory.«IN_SUBRING_1»
  IN_SUBRING_ADD := SessionLibrary.RingTheory.«IN_SUBRING_ADD»
  IN_SUBRING_MUL := SessionLibrary.RingTheory.«IN_SUBRING_MUL»
  IN_SUBRING_NEG := SessionLibrary.RingTheory.«IN_SUBRING_NEG»
  IN_SUBRING_POW := SessionLibrary.RingTheory.«IN_SUBRING_POW»
  LE := Session.LE
  LE_1 := Session.LE_1
  MAXIMAL_IMP_RING_IDEAL := SessionLibrary.RingTheory.«MAXIMAL_IMP_RING_IDEAL»
  MEMBER_NOT_EMPTY := Session.MEMBER_NOT_EMPTY
  MONO_EXISTS := Session.MONO_EXISTS
  MONO_OR := Session.MONO_OR
  MULT_2 := Session.MULT_2
  MULT_EQ_0 := Session.MULT_EQ_0
  MULT_SYM := Session.MULT_SYM
  NONARCHIMEDEAN_ABSOLUTE_VALUE := SessionANT.DedekindAbsolute.«NONARCHIMEDEAN_ABSOLUTE_VALUE»
  NONARCHIMEDEAN_ABSOLUTE_VALUE_VALUATION_SUBRING := SessionANT.DedekindAbsolute.«NONARCHIMEDEAN_ABSOLUTE_VALUE_VALUATION_SUBRING»
  NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE := SessionANT.DedekindAbsolute.«NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE»
  NOT_FORALL_THM := Session.NOT_FORALL_THM
  PRIME_IMP_RING_IDEAL := SessionLibrary.RingTheory.«PRIME_IMP_RING_IDEAL»
  PSUBSET := Session.PSUBSET
  RAT_LEMMA4 := Session.RAT_LEMMA4
  REAL_ARCH_POW_INV := Session.REAL_ARCH_POW_INV
  REAL_DIV_1 := Session.REAL_DIV_1
  REAL_INT_FRACTION_BETWEEN := SessionLibrary.Floor.«REAL_INT_FRACTION_BETWEEN»
  REAL_LE_ANTISYM := Session.REAL_LE_ANTISYM
  REAL_LE_LDIV_EQ := Session.REAL_LE_LDIV_EQ
  REAL_LE_MAX := Session.REAL_LE_MAX
  REAL_LE_REFL := Session.REAL_LE_REFL
  REAL_LT_01 := Session.REAL_LT_01
  REAL_LT_IMP_LE := Session.REAL_LT_IMP_LE
  REAL_LT_IMP_NZ := Session.REAL_LT_IMP_NZ
  REAL_LT_INV := Session.REAL_LT_INV
  REAL_LT_LDIV_EQ := Session.REAL_LT_LDIV_EQ
  REAL_LT_LE := Session.REAL_LT_LE
  REAL_LT_RDIV_EQ := Session.REAL_LT_RDIV_EQ
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LNEG := Session.REAL_MUL_LNEG
  REAL_MUL_LZERO := Session.REAL_MUL_LZERO
  REAL_MUL_RZERO := Session.REAL_MUL_RZERO
  REAL_NEG_ADD := Session.REAL_NEG_ADD
  REAL_NEG_LT0 := Session.REAL_NEG_LT0
  REAL_NOT_LE := Session.REAL_NOT_LE
  REAL_NOT_LT := Session.REAL_NOT_LT
  REAL_OF_NUM_EQ := Session.REAL_OF_NUM_EQ
  REAL_OF_NUM_LT := Session.REAL_OF_NUM_LT
  REAL_OF_NUM_MUL := Session.REAL_OF_NUM_MUL
  REAL_POS := Session.REAL_POS
  REAL_POW_1 := Session.REAL_POW_1
  REAL_ZPOW_NEG := Session.REAL_ZPOW_NEG
  REAL_ZPOW_NUM := Session.REAL_ZPOW_NUM
  RING_0 := SessionLibrary.RingTheory.«RING_0»
  RING_1 := SessionLibrary.RingTheory.«RING_1»
  RING_1_NOT_IN_PRIME_IDEAL := SessionLibrary.RingTheory.«RING_1_NOT_IN_PRIME_IDEAL»
  RING_ADD := SessionLibrary.RingTheory.«RING_ADD»
  RING_ADD_LZERO := SessionLibrary.RingTheory.«RING_ADD_LZERO»
  RING_ADD_RZERO := SessionLibrary.RingTheory.«RING_ADD_RZERO»
  RING_ADD_SYM := SessionLibrary.RingTheory.«RING_ADD_SYM»
  RING_DIV := SessionLibrary.RingTheory.«RING_DIV»
  RING_IDEAL_IMP_SUBSET := SessionLibrary.RingTheory.«RING_IDEAL_IMP_SUBSET»
  RING_INV := SessionLibrary.RingTheory.«RING_INV»
  RING_INV_INV := SessionLibrary.RingTheory.«RING_INV_INV»
  RING_INV_MUL := SessionLibrary.RingTheory.«RING_INV_MUL»
  RING_INV_POW := SessionLibrary.RingTheory.«RING_INV_POW»
  RING_MUL := SessionLibrary.RingTheory.«RING_MUL»
  RING_MUL_ASSOC := SessionLibrary.RingTheory.«RING_MUL_ASSOC»
  RING_MUL_LID := SessionLibrary.RingTheory.«RING_MUL_LID»
  RING_MUL_LNEG := SessionLibrary.RingTheory.«RING_MUL_LNEG»
  RING_MUL_LZERO := SessionLibrary.RingTheory.«RING_MUL_LZERO»
  RING_MUL_POW := SessionLibrary.RingTheory.«RING_MUL_POW»
  RING_MUL_RID := SessionLibrary.RingTheory.«RING_MUL_RID»
  RING_MUL_RZERO := SessionLibrary.RingTheory.«RING_MUL_RZERO»
  RING_MUL_SYM := SessionLibrary.RingTheory.«RING_MUL_SYM»
  RING_POW := SessionLibrary.RingTheory.«RING_POW»
  RING_POW_1 := SessionLibrary.RingTheory.«RING_POW_1»
  RING_POW_ADD := SessionLibrary.RingTheory.«RING_POW_ADD»
  RING_POW_IN_PRIME_IDEAL := SessionLibrary.RingTheory.«RING_POW_IN_PRIME_IDEAL»
  RING_POW_ONE := SessionLibrary.RingTheory.«RING_POW_ONE»
  RING_POW_POW := SessionLibrary.RingTheory.«RING_POW_POW»
  RING_POW_SUBRING_GENERATED := SessionLibrary.RingTheory.«RING_POW_SUBRING_GENERATED»
  RPOW_0 := SessionMultiLib.Transcendentals.«RPOW_0»
  RPOW_ADD := SessionMultiLib.Transcendentals.«RPOW_ADD»
  RPOW_MONO_LE_EQ := SessionMultiLib.Transcendentals.«RPOW_MONO_LE_EQ»
  RPOW_MONO_LT_EQ := SessionMultiLib.Transcendentals.«RPOW_MONO_LT_EQ»
  RPOW_NEG := SessionMultiLib.Transcendentals.«RPOW_NEG»
  RPOW_POS_LT := SessionMultiLib.Transcendentals.«RPOW_POS_LT»
  RPOW_POW := SessionMultiLib.Transcendentals.«RPOW_POW»
  SUBRING_GENERATED := SessionLibrary.RingTheory.«SUBRING_GENERATED»
  SUBRING_OF_IMP_SUBSET := SessionLibrary.RingTheory.«SUBRING_OF_IMP_SUBSET»
  SUBSET := Session.SUBSET
  SUP := Session.SUP
  UNIT_GROUP := SessionLibrary.RingGroups.«UNIT_GROUP»
  UNIT_GROUP_POW := SessionLibrary.RingGroups.«UNIT_GROUP_POW»
  VALUATION_SUBRING_MAXIMAL_IDEAL := SessionANT.ValuationRing.«VALUATION_SUBRING_MAXIMAL_IDEAL»
  VALUATION_SUBRING_POW_IN := SessionANT.ValuationRing.«VALUATION_SUBRING_POW_IN»
  absolute_value := SessionANT.DedekindAbsolute.«absolute_value»
  int_add_th := Session.int_add_th
  int_le := Session.int_le
  int_lt := Session.int_lt
  int_mul_th := Session.int_mul_th
  int_neg_th := Session.int_neg_th
  int_of_num_th := Session.int_of_num_th
  prime_ideal := SessionLibrary.RingTheory.«prime_ideal»
  proper_ideal := SessionLibrary.RingTheory.«proper_ideal»
  real_div := Session.real_div
  real_min := Session.real_min
  ring_div := SessionLibrary.RingTheory.«ring_div»
  ring_ideal := SessionLibrary.RingTheory.«ring_ideal»
  ring_pow := SessionLibrary.RingTheory.«ring_pow»
  valuation_subring := SessionANT.ValuationRing.«valuation_subring»

/-- What valuation_absolute.ml uses from Session. -/
def deps : HolANT.ValuationAbsolute.ValuationAbsoluteDeps where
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
  GROUP_RULE t := ExceptT.mk (SessionLibrary.GroupTheory.GROUP_RULE t)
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
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in valuation_absolute.ml order. -/
initialize BValuationAbsolute01 : HolANT.ValuationAbsolute.ValuationAbsolute01 ←
  ioB "setupValuationAbsolute01" (HolANT.ValuationAbsolute.setupValuationAbsolute01 deps).run
initialize BValuationAbsolute02 : HolANT.ValuationAbsolute.ValuationAbsolute02 ←
  ioB "setupValuationAbsolute02" (HolANT.ValuationAbsolute.setupValuationAbsolute02 deps BValuationAbsolute01).run

-- ValuationAbsolute01
def REAL_INT_FRACTION_ADD : thm := BValuationAbsolute01.REAL_INT_FRACTION_ADD
def VALUATION_SUBRING_MUL_NOTIN : thm := BValuationAbsolute01.VALUATION_SUBRING_MUL_NOTIN
def FIELD_ZPOW_UNIT_GROUP : thm := BValuationAbsolute01.FIELD_ZPOW_UNIT_GROUP
def ABSOLUTE_VALUE_ZPOW : thm := BValuationAbsolute01.ABSOLUTE_VALUE_ZPOW
def VALUATION_SUBRING_ZPOW_IN : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_IN
def VALUATION_SUBRING_ZPOW_SCALE : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_SCALE
def VALUATION_SUBRING_ZPOW_SCALE_LEFT : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_SCALE_LEFT
def VALUATION_SUBRING_ZPOW_MONO : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_MONO
def VALUATION_SUBRING_ZPOW_COMPARE : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_COMPARE
def VALUATION_SUBRING_ZPOW_MUL_EQ : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_MUL_EQ
def VALUATION_SUBRING_ZPOW_MUL : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_MUL
def VALUATION_SUBRING_ZPOW_MUL_NOTIN : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_MUL_NOTIN
def VALUATION_SUBRING_ZPOW_NONEMPTY : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_NONEMPTY
def VALUATION_SUBRING_ZPOW_BOUNDED : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_BOUNDED
def VALUATION_SUBRING_ZPOW_CUT : thm := BValuationAbsolute01.VALUATION_SUBRING_ZPOW_CUT
def VALUATION_SUBRING_CUT_MUL : thm := BValuationAbsolute01.VALUATION_SUBRING_CUT_MUL
def VALUATION_SUBRING_CUT_POS : thm := BValuationAbsolute01.VALUATION_SUBRING_CUT_POS
def VALUATION_SUBRING_CUT_ADD : thm := BValuationAbsolute01.VALUATION_SUBRING_CUT_ADD
def VALUATION_SUBRING_CUT_UNIFORMIZER : thm := BValuationAbsolute01.VALUATION_SUBRING_CUT_UNIFORMIZER
def VALUATION_SUBRING_CUT_VALUATION : thm := BValuationAbsolute01.VALUATION_SUBRING_CUT_VALUATION

-- ValuationAbsolute02
def VALUATION_SUBRING_REAL_VALUATION : thm := BValuationAbsolute02.VALUATION_SUBRING_REAL_VALUATION
def VALUATION_SUBRING_ABSOLUTE_VALUE : thm := BValuationAbsolute02.VALUATION_SUBRING_ABSOLUTE_VALUE
def ABSOLUTE_VALUE_SMALL_POW_DIV : thm := BValuationAbsolute02.ABSOLUTE_VALUE_SMALL_POW_DIV
def VALUATION_SUBRING_ABSOLUTE_VALUE_UNIQUE : thm := BValuationAbsolute02.VALUATION_SUBRING_ABSOLUTE_VALUE_UNIQUE
def VALUATION_SUBRING_MAXIMAL_IDEAL_ABSOLUTE_VALUE : thm := BValuationAbsolute02.VALUATION_SUBRING_MAXIMAL_IDEAL_ABSOLUTE_VALUE
def VALUATION_SUBRING_RANK_ONE_ABSOLUTE_VALUE : thm := BValuationAbsolute02.VALUATION_SUBRING_RANK_ONE_ABSOLUTE_VALUE
def VALUATION_SUBRING_QUOTIENT_CASES : thm := BValuationAbsolute02.VALUATION_SUBRING_QUOTIENT_CASES
def VALUATION_SUBRING_POWER_DIVIDES_PRIME : thm := BValuationAbsolute02.VALUATION_SUBRING_POWER_DIVIDES_PRIME
def VALUATION_SUBRING_RANK_ONE_PRIME : thm := BValuationAbsolute02.VALUATION_SUBRING_RANK_ONE_PRIME

/-- `needs "ANT/valuation_absolute.ml"`: already done by importing this module. -/
def ensureValuationAbsolute : IO Unit := pure ()

end SessionANT.ValuationAbsolute

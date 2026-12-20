/- ---------------------------------------------------------------------- -/
/- Session wiring for 100/inclusion_exclusion.ml.                         -/
/- ---------------------------------------------------------------------- -/
/- File: SessionLibrary/InclusionExclusion.lean

  The session half of the inclusion_exclusion.ml translation: it supplies
  HolLibrary.InclusionExclusion's dependencies from Session and exports
  every name under its HOL Light name.  Importing this module is
  `needs "100/inclusion_exclusion.ml"`.  The bundles are built by
  `initialize` when the module is loaded.
-/

import Session
import HolLibrary.InclusionExclusion

open HolCore HolCore.Kernel
open HolCore.Equal (ioconv)

namespace SessionLibrary.InclusionExclusion

/-- The core theorems inclusion_exclusion.ml uses. -/
def core1 : HolLibrary.InclusionExclusion.CoreThms1 where
  ADD_SYM := Session.ADD_SYM
  CARD_CLAUSES := Session.CARD_CLAUSES
  CARD_EQ_0 := Session.CARD_EQ_0
  CARD_IMAGE_INJ := Session.CARD_IMAGE_INJ
  CARD_SUBSET := Session.CARD_SUBSET
  CARD_UNION := Session.CARD_UNION
  CARD_UNION_EQ := Session.CARD_UNION_EQ
  CHOOSE_SUBSET := Session.CHOOSE_SUBSET
  CONJ_ASSOC := Session.CONJ_ASSOC
  CONJ_SYM := Session.CONJ_SYM
  DELETE := Session.DELETE
  DISJOINT := Session.DISJOINT
  DISJOINT_EMPTY := Session.DISJOINT_EMPTY
  EMPTY_GSPEC := Session.EMPTY_GSPEC
  EMPTY_SUBSET := Session.EMPTY_SUBSET
  EQ_TRANS := Session.EQ_TRANS
  ETA_AX := Session.ETA_AX
  EVEN := Session.EVEN
  EVEN_ADD := Session.EVEN_ADD
  EXISTS_IN_GSPEC := Session.EXISTS_IN_GSPEC
  EXTENSION := Session.EXTENSION
  FINITE_DIFF := Session.FINITE_DIFF
  FINITE_EMPTY := Session.FINITE_EMPTY
  FINITE_IMAGE := Session.FINITE_IMAGE
  FINITE_INDUCT_STRONG := Session.FINITE_INDUCT_STRONG
  FINITE_INSERT := Session.FINITE_INSERT
  FINITE_INTER := Session.FINITE_INTER
  FINITE_POWERSET := Session.FINITE_POWERSET
  FINITE_RESTRICT := Session.FINITE_RESTRICT
  FINITE_SUBSET := Session.FINITE_SUBSET
  FINITE_UNION := Session.FINITE_UNION
  FORALL_IN_GSPEC := Session.FORALL_IN_GSPEC
  FORALL_IN_IMAGE := Session.FORALL_IN_IMAGE
  FORALL_IN_INSERT := Session.FORALL_IN_INSERT
  FUN_EQ_THM := Session.FUN_EQ_THM
  HAS_SIZE := Session.HAS_SIZE
  HAS_SIZE_CLAUSES := Session.HAS_SIZE_CLAUSES
  IMAGE_CLAUSES := Session.IMAGE_CLAUSES
  IMAGE_ID := Session.IMAGE_ID
  IMAGE_o := Session.IMAGE_o
  IMP_CONJ := Session.IMP_CONJ
  IMP_IMP := Session.IMP_IMP
  INTERS_1 := Session.INTERS_1
  INTERS_IMAGE := Session.INTERS_IMAGE
  INTERS_INSERT := Session.INTERS_INSERT
  INTER_UNIONS := Session.INTER_UNIONS
  IN_DISJOINT := Session.IN_DISJOINT
  IN_ELIM_THM := Session.IN_ELIM_THM
  IN_IMAGE := Session.IN_IMAGE
  IN_INTER := Session.IN_INTER
  IN_NUMSEG := Session.IN_NUMSEG
  IN_UNION := Session.IN_UNION
  LEFT_AND_EXISTS_THM := Session.LEFT_AND_EXISTS_THM
  LEFT_IMP_EXISTS_THM := Session.LEFT_IMP_EXISTS_THM
  LT := Session.LT
  MULT_2 := Session.MULT_2
  NOT_EVEN := Session.NOT_EVEN
  NOT_INSERT_EMPTY := Session.NOT_INSERT_EMPTY
  NOT_IN_EMPTY := Session.NOT_IN_EMPTY
  NOT_ODD := Session.NOT_ODD
  PSUBSET := Session.PSUBSET
  PSUBSET_ALT := Session.PSUBSET_ALT
  REAL_ENTIRE := Session.REAL_ENTIRE
  REAL_MUL_ASSOC := Session.REAL_MUL_ASSOC
  REAL_MUL_LID := Session.REAL_MUL_LID
  REAL_MUL_LNEG := Session.REAL_MUL_LNEG
  REAL_MUL_RID := Session.REAL_MUL_RID
  REAL_MUL_RNEG := Session.REAL_MUL_RNEG
  REAL_NEG_NEG := Session.REAL_NEG_NEG
  REAL_OF_NUM_ADD := Session.REAL_OF_NUM_ADD
  REAL_POW_1 := Session.REAL_POW_1
  REAL_POW_ADD := Session.REAL_POW_ADD
  REAL_POW_NEG := Session.REAL_POW_NEG
  REAL_POW_ONE := Session.REAL_POW_ONE
  REAL_POW_POW := Session.REAL_POW_POW
  REAL_POW_SUB := Session.REAL_POW_SUB
  REAL_SUB_ADD2 := Session.REAL_SUB_ADD2
  RIGHT_FORALL_IMP_THM := Session.RIGHT_FORALL_IMP_THM
  RIGHT_IMP_FORALL_THM := Session.RIGHT_IMP_FORALL_THM
  RIGHT_OR_DISTRIB := Session.RIGHT_OR_DISTRIB
  SIMPLE_IMAGE := Session.SIMPLE_IMAGE
  SIMPLE_IMAGE_GEN := Session.SIMPLE_IMAGE_GEN
  SUBSET := Session.SUBSET
  SUBSET_ANTISYM_EQ := Session.SUBSET_ANTISYM_EQ
  SUBSET_EMPTY := Session.SUBSET_EMPTY
  SUBSET_REFL := Session.SUBSET_REFL
  SUM_CLAUSES := Session.SUM_CLAUSES
  SUM_CONST := Session.SUM_CONST
  SUM_DELETE_CASES := Session.SUM_DELETE_CASES
  SUM_DELTA := Session.SUM_DELTA
  SUM_EQ := Session.SUM_EQ
  SUM_IMAGE := Session.SUM_IMAGE
  SUM_IMAGE_GEN := Session.SUM_IMAGE_GEN
  SUM_LMUL := Session.SUM_LMUL
  SUM_NEG := Session.SUM_NEG
  SUM_RMUL := Session.SUM_RMUL
  SUM_SING := Session.SUM_SING
  SUM_SUM_RESTRICT := Session.SUM_SUM_RESTRICT
  SUM_UNION := Session.SUM_UNION
  SUM_UNION_EQ := Session.SUM_UNION_EQ
  UNIONS_0 := Session.UNIONS_0
  UNIONS_INSERT := Session.UNIONS_INSERT
  UNION_EMPTY := Session.UNION_EMPTY
  num_INDUCTION := Session.num_INDUCTION
  num_WF := Session.num_WF
  o_DEF := Session.o_DEF
  real_pow := Session.real_pow

/-- What inclusion_exclusion.ml uses from Session. -/
def deps : HolLibrary.InclusionExclusion.InclusionExclusionDeps where
  MESON ths t := ExceptT.mk (Session.MESON ths t)
  MESON_TAC := Session.MESON_TAC
  ASM_MESON_TAC := Session.ASM_MESON_TAC
  ARITH_RULE t := ExceptT.mk (Session.ARITH_RULE t)
  SET_RULE t := ExceptT.mk (Session.SET_RULE t)
  SET_TAC := Session.SET_TAC
  TAUT t := ExceptT.mk (Session.TAUT t)
  REAL_ARITH t := ExceptT.mk (Session.REAL_ARITH t)
  REAL_ARITH_TAC := Session.REAL_ARITH_TAC
  ASM_REAL_ARITH_TAC := Session.ASM_REAL_ARITH_TAC
  WF_INDUCT_TAC := Session.WF_INDUCT_TAC
  REAL_RAT_REDUCE_CONV := Session.REAL_RAT_REDUCE_CONV
  core1 := core1

/-- Run one bundle's setup at load, failing the load if it fails. -/
private def ioB {α : Type} [Inhabited α] (name : String) (x : IO (Except String α)) :
    IO α := do
  if !(← Session.bundlesWanted) then return default
  match ← Session.quietly x with
  | .ok d => pure d
  | .error e => throw (IO.userError s!"{name} failed: {e}")

/- The bundles, in inclusion_exclusion.ml order. -/
initialize BIncExc : HolLibrary.InclusionExclusion.IncExc ←
  ioB "setupIncExc" (HolLibrary.InclusionExclusion.setupIncExc deps).run

-- IncExc
def SUBSET_INSERT_EXISTS : thm := BIncExc.SUBSET_INSERT_EXISTS
def FINITE_SUBSETS_RESTRICT : thm := BIncExc.FINITE_SUBSETS_RESTRICT
def INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED : thm := BIncExc.INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED
def INCLUSION_EXCLUSION_REAL_RESTRICTED : thm := BIncExc.INCLUSION_EXCLUSION_REAL_RESTRICTED
def INCLUSION_EXCLUSION_REAL_INDEXED : thm := BIncExc.INCLUSION_EXCLUSION_REAL_INDEXED
def INCLUSION_EXCLUSION_REAL : thm := BIncExc.INCLUSION_EXCLUSION_REAL
def INCLUSION_EXCLUSION : thm := BIncExc.INCLUSION_EXCLUSION
def INCLUSION_EXCLUSION_USUAL : thm := BIncExc.INCLUSION_EXCLUSION_USUAL
def CARD_ADJUST_LEMMA : thm := BIncExc.CARD_ADJUST_LEMMA
def CARD_SUBSETS_STEP : thm := BIncExc.CARD_SUBSETS_STEP
def CARD_SUBSUPERSETS_EVEN_ODD : thm := BIncExc.CARD_SUBSUPERSETS_EVEN_ODD
def SUM_ALTERNATING_CANCELS : thm := BIncExc.SUM_ALTERNATING_CANCELS
def INCLUSION_EXCLUSION_SYMMETRIC : thm := BIncExc.INCLUSION_EXCLUSION_SYMMETRIC
def INCLUSION_EXCLUSION_MOBIUS : thm := BIncExc.INCLUSION_EXCLUSION_MOBIUS

/-- `needs "100/inclusion_exclusion.ml"`: already done by importing this module. -/
def ensureInclusionExclusion : IO Unit := pure ()

end SessionLibrary.InclusionExclusion

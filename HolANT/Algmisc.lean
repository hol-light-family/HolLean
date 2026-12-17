/- ========================================================================= -/
/- ANT: Generic lemmas used by the algebraic number theory files ...       -/
/- ========================================================================= -/
/- File: HolANT/Algmisc.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `ANT/algmisc.ml` (078839e), in file order, one Lean
  `let` per OCaml `let`.  The theorem phrases were converted by
  gxwork/ant/ml2lean.py (disclosed; the user agreed to a converter for ANT/,
  2026-11-11) and checked against the .ml (quotations and tokens) and by
  tools/antalgmiscdiff; the rest is by hand.  Its `needs` closure is
  Library/binomial.ml, Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/wo.ml, Library/card.ml, Library/ringtheory.ml, Library/products.ml;
  the theorems it uses from them and from the core library are supplied via
  the CoreThms structures (SessionANT.Algmisc fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left.  The `do` macro of HolCore/OcamlOrder.lean
  (HolLight.Syntax) binds each statement's `(← ...)` actions in that order,
  so quotations and rules (MESON, ARITH_RULE, ...) run as in HOL Light;
  where a rule is bound by a `let` before the proof, it is bound in OCaml's
  order.
-/

import HolANT.Prelude
import HolLibrary.Binomial
import HolLibrary.Iter
import HolLibrary.Prime
import HolLibrary.Pocklington
import HolLibrary.Wo
import HolLibrary.Card
import HolLibrary.RingTheory
import HolLibrary.Products

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP INST_TYPE
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolANT.Prelude

namespace HolANT.Algmisc

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES CARD_IMAGE_INJ CARD_IMAGE_LE
   CARD_UNIONS_LE CONTRAPOS_THM EMPTY_SUBSET EVEN_EXISTS EXP EXP_1 EXP_MONO_LE
   EXP_ZERO EXTENSION FINITE_DELETE
   FINITE_EMPTY FINITE_IMAGE FINITE_INDUCT_STRONG
   FINITE_INSERT FINITE_PRODUCT_DEPENDENT
   FINITE_SING FINITE_UNION FORALL_IN_GSPEC
   FORALL_IN_IMAGE FORALL_IN_INSERT FORALL_PAIR_THM FUN_EQ_THM HAS_SIZE
   HAS_SIZE_IMAGE_INJ HAS_SIZE_NUMSEG_LT IMAGE_o
   IMP_CONJ INSERT_INSERT INT_ABS_POS
   INT_DIVIDES_ABS INT_LE_ANTISYM INT_LE_NEG2 INT_NOT_LE
   INT_OF_NUM_EQ INT_OF_NUM_LT INT_OF_NUM_MUL
   INT_OF_NUM_OF_INT INT_OF_NUM_POW INT_POS
   INT_POW_LE IN_DELETE IN_ELIM_THM IN_IMAGE
   IN_INSERT IN_SING IN_UNION
   ITERATE_CLAUSES ITERATE_DELTA ITERATE_SING LEFT_IMP_EXISTS_THM
   LE_0 LE_ADD_LCANCEL LE_EXP LE_MULT2
   LE_MULT_LCANCEL LE_MULT_RCANCEL LE_REFL
   LE_TRANS LT MEMBER_NOT_EMPTY MONOIDAL_REAL_ADD
   MONO_EXISTS MULT_CLAUSES NEUTRAL_ADD
   NEUTRAL_REAL_ADD NOT_FORALL_THM NOT_IMP
   NOT_IN_EMPTY NSUM_CLAUSES NSUM_DELETE
   NSUM_POS_LT_ALL NSUM_SING PAIR_EQ REAL_ABS_LE
   REAL_ABS_POS REAL_ARCH_POW REAL_ARCH_POW_INV
   REAL_INV_1_LE REAL_INV_1_LT REAL_INV_INV
   REAL_INV_LT_1 REAL_INV_POW REAL_LE_ANTISYM
   REAL_LE_LMUL REAL_LE_REFL REAL_LE_RMUL
   REAL_LE_TRANS REAL_LT_01 REAL_LT_IMP_LE
   REAL_LT_MIN REAL_MIN_LE REAL_NOT_LE
   REAL_ZPOW_0 REAL_ZPOW_INV REAL_ZPOW_MONO
   REAL_ZPOW_MONO_LT REAL_ZPOW_NEG REAL_ZPOW_NUM
   REAL_ZPOW_ONE RIGHT_ADD_DISTRIB RIGHT_FORALL_IMP_THM RIGHT_IMP_EXISTS_THM
   SELECT_AX SET_OF_LIST_APPEND SKOLEM_THM SUBSET
   SUM_UNION SUP UNIONS_GSPEC UNION_SUBSET
   int_divides iterate list_of_seq nsum num_FINITE num_MAX
   num_divides o_DEF set_of_list sum support : thm)
  deriving Inhabited

/-- What algmisc.ml uses from Session besides theorems. -/
structure AlgmiscDeps where
  new_definition : String → ExceptT String IO thm
  define : String → ExceptT String IO thm
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  new_recursive_definition : thm → String → ExceptT String IO thm
  LIST_INDUCT_TAC : tactic
  ASM_ARITH_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  METIS_TAC : List thm → tactic
  ASM_METIS_TAC : List thm → tactic
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
  ITAUT : term → ExceptT String IO thm
  REAL_ARITH : term → ExceptT String IO thm
  REAL_FIELD : term → ExceptT String IO thm
  REAL_ARITH_TAC : tactic
  ASM_REAL_ARITH_TAC : tactic
  INDUCT_TAC : tactic
  INT_ARITH : term → ExceptT String IO thm
  INT_ARITH_TAC : tactic
  ASM_INT_ARITH_TAC : tactic
  INTEGER_RULE : term → ExceptT String IO thm  -- ints.ml's INTEGER_RULE
  INTEGER_TAC : tactic
  NUMBER_RULE : ioconv  -- ints.ml's NUMBER_RULE
  NUM_REDUCE_CONV : ioconv
  INT_REDUCE_CONV : ioconv
  INT_RED_CONV : ioconv
  INT_REM_DOWN_CONV : ioconv
  HAS_SIZE_CONV : ioconv  -- card.ml's HAS_SIZE_CONV
  let_CONV : ioconv
  num_CONV : ioconv
  mk_numeral : Rat → Except String term
  PRIME_CONV : term → ExceptT String IO thm  -- pocklington.ml's PRIME_CONV
  PRIME_RULE : List String → term → ExceptT String IO thm  -- pocklington.ml's PRIME_RULE
  RING_RULE : term → ExceptT String IO thm  -- ringtheory.ml's RING_RULE
  INTEGRAL_DOMAIN_RULE : term → ExceptT String IO thm
  FIELD_TAC : tactic  -- ringtheory.ml's FIELD_TAC
  RING_CARRIER_TAC : tactic
  RING_TAC : tactic
  RING_PULL_DIV_TAC : tactic
  LET_TAC : tactic
  basic_ss : List thm → IO (Except String HolCore.Simp.simpset)
  INTEGER_MOD_RING_RED_CONV : ioconv
  NUM_SUB_CONV : ioconv
  REAL_RAT_REDUCE_CONV : ioconv
  NUM_EQ_CONV : ioconv
  NUM_DIV_CONV : ioconv
  EXP_MOD_CONV : ioconv
  EXPAND_CASES_CONV : ioconv
  DIVIDES_CONV : ioconv  -- prime.ml's DIVIDES_CONV
  COPRIME_CONV : ioconv
  SELECT_CONV : ioconv
  core1 : CoreThms1

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)



/- ---------------------------------------------------------------------- -/
/- algmisc.ml phrases from line 31 to 91                                  -/
/- ---------------------------------------------------------------------- -/

structure Algmisc where
  -- @@FIELDS
  UPPER_BOUND_FINITE_SET_INT : thm
  HAS_SIZE_INT_SEG_LT : thm
  NUM_ROOT_FLOOR : thm
  INT_DIVIDES_NUM_OF_INT_ABS : thm
  NUM_OF_INT_ABS_POW : thm
  FORALL_LT_2 : thm
  REAL_ZPOW_MONO_LE_EQ : thm
  REAL_ZPOW_MONO_LT_EQ : thm
  REAL_ZPOW_INJ : thm
  REAL_ZPOW_EQ_1_LT : thm
  REAL_ZPOW_LE_1_EQ : thm
  REAL_ZPOW_LT_1_EQ : thm
  REAL_ZPOW_1_LE_EQ : thm
  REAL_ZPOW_1_LT_EQ : thm
  FINITE_IMAGE_FACTOR : thm
  HAS_SIZE_IMAGE_SAME_FIBRES : thm
  CARD_PRODUCT_DEPENDENT_LE : thm
  CARD_IMAGE_EQ_FIBRES : thm
  FINITE_EVENTUALLY_FORALL : thm
  EXP_DOMINATES_LINEAR : thm
  TWICE_LE_EXP : thm
  REAL_MAX_LMUL_POS : thm
  LIST_OF_SEQ_EQ_ON : thm
  SET_OF_LIST_LIST_OF_SEQ : thm
  EVEN_INT_DIVIDES_2 : thm
  REAL_ZPOW_MONO_INV : thm
  REAL_ZPOW_MONO_INV_LE_EQ : thm
  REAL_ZPOW_MONO_INV_LT_EQ : thm
  REAL_ZPOW_INJ_GEN : thm
  REAL_ZPOW_EQ_1 : thm
  REAL_POW_INJ : thm
  REAL_ARCH_ZPOW : thm
  REAL_ARCH_ZPOW_INV : thm
  REAL_LE_LMUL_ABS : thm
  INVOLUTION_SECTION_NOFIXPOINTS : thm
  ITERATE_DOUBLETON : thm
  SUM_DELTA_GEN : thm
  SUM_BOUNDED_TAIL : thm
  LOWER_BOUND_FINITE_SET_REAL_POS : thm
  NSUM_EQ_2 : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupAlgmisc [HolBase] (D : AlgmiscDeps) :
    ExceptT String IO Algmisc := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_INT_ARITH_TAC, ASM_MESON_TAC,
        ASM_REAL_ARITH_TAC, INDUCT_TAC, INT_ARITH_TAC, MESON_TAC, NUM_REDUCE_CONV,
        REAL_ARITH, SELECT_CONV, SET_RULE, SET_TAC, TAUT, .. } := D
  let { ADD_CLAUSES, CARD_IMAGE_INJ, CARD_IMAGE_LE, CARD_UNIONS_LE, CONTRAPOS_THM,
        EMPTY_SUBSET, EVEN_EXISTS, EXP, EXP_1, EXP_MONO_LE, EXP_ZERO, EXTENSION,
        FINITE_DELETE, FINITE_EMPTY, FINITE_IMAGE, FINITE_INDUCT_STRONG, FINITE_INSERT,
        FINITE_PRODUCT_DEPENDENT, FINITE_SING, FINITE_UNION, FORALL_IN_GSPEC,
        FORALL_IN_IMAGE, FORALL_IN_INSERT, FORALL_PAIR_THM, FUN_EQ_THM, HAS_SIZE,
        HAS_SIZE_IMAGE_INJ, HAS_SIZE_NUMSEG_LT, IMAGE_o, IMP_CONJ, INSERT_INSERT,
        INT_ABS_POS, INT_DIVIDES_ABS, INT_LE_ANTISYM, INT_LE_NEG2, INT_NOT_LE,
        INT_OF_NUM_EQ, INT_OF_NUM_LT, INT_OF_NUM_MUL, INT_OF_NUM_OF_INT,
        INT_OF_NUM_POW, INT_POS, INT_POW_LE, IN_DELETE, IN_ELIM_THM, IN_IMAGE,
        IN_INSERT, IN_SING, IN_UNION, ITERATE_CLAUSES, ITERATE_DELTA, ITERATE_SING,
        LEFT_IMP_EXISTS_THM, LE_0, LE_ADD_LCANCEL, LE_EXP, LE_MULT2, LE_MULT_LCANCEL,
        LE_MULT_RCANCEL, LE_REFL, LE_TRANS, LT, MEMBER_NOT_EMPTY, MONOIDAL_REAL_ADD,
        MONO_EXISTS, MULT_CLAUSES, NEUTRAL_ADD, NEUTRAL_REAL_ADD, NOT_FORALL_THM,
        NOT_IMP, NOT_IN_EMPTY, NSUM_CLAUSES, NSUM_DELETE, NSUM_POS_LT_ALL, NSUM_SING,
        PAIR_EQ, REAL_ABS_LE, REAL_ABS_POS, REAL_ARCH_POW, REAL_ARCH_POW_INV,
        REAL_INV_1_LE, REAL_INV_1_LT, REAL_INV_INV, REAL_INV_LT_1, REAL_INV_POW,
        REAL_LE_ANTISYM, REAL_LE_LMUL, REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_TRANS,
        REAL_LT_01, REAL_LT_IMP_LE, REAL_LT_MIN, REAL_MIN_LE, REAL_NOT_LE, REAL_ZPOW_0,
        REAL_ZPOW_INV, REAL_ZPOW_MONO, REAL_ZPOW_MONO_LT, REAL_ZPOW_NEG, REAL_ZPOW_NUM,
        REAL_ZPOW_ONE, RIGHT_ADD_DISTRIB, RIGHT_FORALL_IMP_THM, RIGHT_IMP_EXISTS_THM,
        SELECT_AX, SET_OF_LIST_APPEND, SKOLEM_THM, SUBSET, SUM_UNION, SUP,
        UNIONS_GSPEC, UNION_SUBSET, int_divides, iterate, list_of_seq, nsum,
        num_FINITE, num_MAX, num_divides, o_DEF, set_of_list, sum, support, .. } := D.core1
  -- @@SCOPE END

  let UPPER_BOUND_FINITE_SET_INT ← prove
    r"!f:A->int s. FINITE s ==> ?a. !x. x IN s ==> f x <= a"
    (GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC [NOT_IN_EMPTY, FORALL_IN_INSERT] THEN MAP_EVERY X_GEN_TAC [(← q r"b:A"), (← q r"t:A->bool")] THEN DISCH_THEN ((X_CHOOSE_TAC (← q r"a:int")) o CONJUNCT1) THEN EXISTS_TAC (← q r"max ((f:A->int) b) a") THEN CONJ_TAC THENL [INT_ARITH_TAC, X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN INT_ARITH_TAC])

  let HAS_SIZE_INT_SEG_LT ← prove
    r"!n. {k:int | &0 <= k /\ k < &n} HAS_SIZE n"
    (GEN_TAC THEN SUBGOAL_THEN (← q r"{k:int | &0 <= k /\ k < &n} = IMAGE int_of_num {m | m < n}") SUBST1_TAC THENL [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN X_GEN_TAC (← q r"k:int") THEN EQ_TAC THENL [STRIP_TAC THEN EXISTS_TAC (← q r"num_of_int k") THEN ASM_SIMP_TAC [INT_OF_NUM_OF_INT, (← GSYM INT_OF_NUM_LT)], STRIP_TAC THEN ASM_REWRITE_TAC [INT_POS, INT_OF_NUM_LT]], MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN REWRITE_TAC [HAS_SIZE_NUMSEG_LT, INT_OF_NUM_EQ] THEN MESON_TAC []])

  let NUM_ROOT_FLOOR ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!n N. ~(n = 0) ==> ?t. t EXP n <= N /\ N < (t + 1) EXP n"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPEC (← q r"\t. t EXP n <= N") num_MAX) THEN REWRITE_TAC [] THEN MATCH_MP_TAC (← TAUT (← q r"p /\ (q ==> r) ==> (p <=> q) ==> r")) THEN CONJ_TAC THENL [CONJ_TAC THENL [EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [EXP_ZERO, LE_0], EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"t:num") THEN MATCH_MP_TAC (← ARITH_RULE (← q r"t:num <= u ==> u <= N ==> t <= N")) THEN MP_TAC (← SPECL [(← q r"t:num"), (← q r"1"), (← q r"n:num")] LE_EXP) THEN REWRITE_TAC [EXP_1] THEN DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC], MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:num") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (SPEC (← q r"t + 1")))) THEN ASM_REWRITE_TAC [] THEN ARITH_TAC])

  let INT_DIVIDES_NUM_OF_INT_ABS ← prove
    r"!d n:int. d divides n <=> num_of_int(abs d) divides num_of_int(abs n)"
    (SIMP_TAC [num_divides, INT_OF_NUM_OF_INT, INT_ABS_POS, INT_DIVIDES_ABS])

  let NUM_OF_INT_ABS_POW ← prove
    r"!x:int n. num_of_int(abs x pow n) = num_of_int(abs x) EXP n"
    (SIMP_TAC [(← GSYM INT_OF_NUM_EQ), INT_OF_NUM_OF_INT, INT_ABS_POS, INT_POW_LE, (← GSYM INT_OF_NUM_POW)])

  let FORALL_LT_2 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!P. (!i. i < 2 ==> P i) <=> P 0 /\ P 1"
      (MESON_TAC [(← ARITH_RULE (← q r"i < 2 <=> i = 0 \/ i = 1")), (← ARITH_RULE (← q r"0 < 2 /\ 1 < 2"))])

  let REAL_ZPOW_MONO_LE_EQ ← prove
    r"!x m n. &1 < x ==> (x zpow m <= x zpow n <=> m <= n)"
    (REPEAT STRIP_TAC THEN EQ_TAC THENL [ONCE_REWRITE_TAC [(← GSYM CONTRAPOS_THM)] THEN REWRITE_TAC [REAL_NOT_LE, INT_NOT_LE] THEN ASM_SIMP_TAC [REAL_ZPOW_MONO_LT], ASM_SIMP_TAC [REAL_ZPOW_MONO, REAL_LT_IMP_LE]])

  let REAL_ZPOW_MONO_LT_EQ ← prove
    r"!x m n. &1 < x ==> (x zpow m < x zpow n <=> m < n)"
    (SIMP_TAC [(← GSYM REAL_NOT_LE), (← GSYM INT_NOT_LE), REAL_ZPOW_MONO_LE_EQ])

  let REAL_ZPOW_INJ ← prove
    r"!x m n. &1 < x ==> (x zpow m = x zpow n <=> m = n)"
    (REPEAT STRIP_TAC THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM), (← GSYM INT_LE_ANTISYM)] THEN ASM_SIMP_TAC [REAL_ZPOW_MONO_LE_EQ])

  let REAL_ZPOW_EQ_1_LT ← prove
    r"!x n. &1 < x ==> (x zpow n = &1 <=> n = &0)"
    (MESON_TAC [REAL_ZPOW_INJ, REAL_ZPOW_0])

  let REAL_ZPOW_LE_1_EQ ← prove
    r"!x n. &1 < x ==> (&1 <= x zpow n <=> &0 <= n)"
    (MESON_TAC [REAL_ZPOW_MONO_LE_EQ, REAL_ZPOW_0])

  let REAL_ZPOW_LT_1_EQ ← prove
    r"!x n. &1 < x ==> (&1 < x zpow n <=> &0 < n)"
    (MESON_TAC [REAL_ZPOW_MONO_LT_EQ, REAL_ZPOW_0])

  let REAL_ZPOW_1_LE_EQ ← prove
    r"!x n. &1 < x ==> (x zpow n <= &1 <=> n <= &0)"
    (MESON_TAC [REAL_ZPOW_MONO_LE_EQ, REAL_ZPOW_0])

  let REAL_ZPOW_1_LT_EQ ← prove
    r"!x n. &1 < x ==> (x zpow n < &1 <=> n < &0)"
    (MESON_TAC [REAL_ZPOW_MONO_LT_EQ, REAL_ZPOW_0])

  let FINITE_IMAGE_FACTOR ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(f:A->B) (r:A->C) s.
          FINITE(IMAGE r s) /\
          (!x y. x IN s /\ y IN s /\ r x = r y ==> f x = f y)
          ==> FINITE(IMAGE f s)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"IMAGE (f:A->B) s =
      IMAGE (\z. f(@x. x IN s /\ (r:A->C) x = z)) (IMAGE r s)") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM IMAGE_o), o_DEF] THEN MATCH_MP_TAC (← SET_RULE (← q r"(!x. x IN s ==> (f:A->B) x = h x) ==> IMAGE f s = IMAGE h s")) THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"?y:A. y IN s /\ (r:A->C) y = r x") MP_TAC THENL [ASM_MESON_TAC [], DISCH_THEN (MP_TAC o SELECT_RULE)] THEN MESON_TAC [], ASM_SIMP_TAC [FINITE_IMAGE]])

  let HAS_SIZE_IMAGE_SAME_FIBRES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(f:A->B) (g:A->C) s n.
          (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y)) /\
          IMAGE g s HAS_SIZE n
          ==> IMAGE f s HAS_SIZE n"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!x:A. x IN s ==> (@y. y IN s /\ (g:A->C) y = g x) IN s /\
                       g (@y. y IN s /\ g y = g x) = g x") ASSUME_TAC THENL [GEN_TAC THEN DISCH_TAC THEN CONV_TAC SELECT_CONV THEN EXISTS_TAC (← q r"x:A") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"IMAGE (f:A->B) s =
      IMAGE (\z. f (@x. x IN s /\ (g:A->C) x = z)) (IMAGE g s)") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM IMAGE_o), o_DEF] THEN MATCH_MP_TAC (← SET_RULE (← q r"(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s = IMAGE g s")) THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN REWRITE_TAC [] THEN ASM_MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM, FORALL_IN_IMAGE] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN ASM_MESON_TAC [])

  let CARD_PRODUCT_DEPENDENT_LE ← prove
    r"!s:A->bool t:A->B->bool m n.
        FINITE s /\ CARD s <= m /\
        (!x. x IN s ==> FINITE(t x) /\ CARD(t x) <= n)
        ==> FINITE {(x,y) | x IN s /\ y IN t x} /\
            CARD {(x,y) | x IN s /\ y IN t x} <= m * n"
    (REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL [MP_TAC (← ISPECL [(← q r"(,):A->B->A#B"), (← q r"s:A->bool"), (← q r"t:A->B->bool")] FINITE_PRODUCT_DEPENDENT) THEN ASM_SIMP_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"{(x,y) | x IN s /\ y IN t x} =
                UNIONS {IMAGE (\y. (x:A,y:B)) (t x) | x IN s}") SUBST1_TAC THENL [REWRITE_TAC [UNIONS_GSPEC, EXTENSION, FORALL_PAIR_THM, IN_ELIM_THM, IN_IMAGE, PAIR_EQ] THEN MESON_TAC [], ALL_TAC] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"CARD(s:A->bool) * n") THEN ASM_REWRITE_TAC [LE_MULT_RCANCEL] THEN MATCH_MP_TAC CARD_UNIONS_LE THEN ASM_REWRITE_TAC [HAS_SIZE] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"CARD((t:A->B->bool) x)") THEN ASM_SIMP_TAC [CARD_IMAGE_LE])

  let CARD_IMAGE_EQ_FIBRES ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(f:A->B) (g:A->C) s.
       FINITE(IMAGE g s) /\
       (!x y. x IN s /\ y IN s ==> (f x = f y <=> g x = g y))
       ==> CARD(IMAGE f s) = CARD(IMAGE g s)"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"IMAGE (f:A->B) s =
                  IMAGE (\z. f(@x. x IN s /\ (g:A->C) x = z)) (IMAGE g s)") SUBST1_TAC THENL [REWRITE_TAC [(← GSYM IMAGE_o), o_DEF] THEN MATCH_MP_TAC (← SET_RULE (← q r"(!x:A. x IN s ==> (f:A->B) x = g x) ==> IMAGE f s =
        IMAGE g s")) THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?y. y IN s /\ (g:A->C) y = g x") (MP_TAC o SELECT_RULE) THENL [ASM_MESON_TAC [], ASM_MESON_TAC []], MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC [] THEN REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM, FORALL_IN_IMAGE] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN X_GEN_TAC (← q r"y:A") THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"?z. z IN s /\ (g:A->C) z = g x") (MP_TAC o SELECT_RULE) THENL [ASM_MESON_TAC [], ALL_TAC] THEN SUBGOAL_THEN (← q r"?z. z IN s /\ (g:A->C) z = g y") (MP_TAC o SELECT_RULE) THENL [ASM_MESON_TAC [], ALL_TAC] THEN ASM_MESON_TAC []])

  let FINITE_EVENTUALLY_FORALL ← prove
    r"!(P:K->num->bool) k.
        FINITE k /\ (!i. i IN k ==> ?n. !m. n <= m ==> P i m)
        ==> ?n. !m. n <= m ==> !i. i IN k ==> P i m"
    (REPEAT STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM])) THEN REWRITE_TAC [SKOLEM_THM] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"nn:K->num")) THEN MP_TAC (← ISPEC (← q r"IMAGE (nn:K->num) k") num_FINITE) THEN ASM_SIMP_TAC [FINITE_IMAGE, FORALL_IN_IMAGE] THEN MATCH_MP_TAC MONO_EXISTS THEN ASM_MESON_TAC [LE_TRANS])

  let EXP_DOMINATES_LINEAR ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!p a b. 2 <= p ==> ?N1. !N. N1 <= N ==> a * N + b <= p EXP N"
      (REPEAT STRIP_TAC THEN SUBGOAL_THEN (← q r"!k. (k + 4) * (k + 4) <= 2 EXP (k + 4)") ASSUME_TAC THENL [INDUCT_TAC THENL [CONV_TAC NUM_REDUCE_CONV, ALL_TAC] THEN REWRITE_TAC [(← ARITH_RULE (← q r"SUC k + 4 = SUC(k + 4)"))] THEN REWRITE_TAC [EXP] THEN TRANS_TAC LE_TRANS (← q r"2 * (k + 4) * (k + 4)") THEN CONJ_TAC THENL [ARITH_TAC, UNDISCH_TAC (← q r"(k + 4) * (k + 4) <= 2 EXP (k + 4)") THEN ARITH_TAC], ALL_TAC] THEN EXISTS_TAC (← q r"a + b + 4") THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN TRANS_TAC LE_TRANS (← q r"2 EXP N") THEN CONJ_TAC THENL [ALL_TAC, ASM_REWRITE_TAC [EXP_MONO_LE]] THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"N - 4"))) THEN SUBGOAL_THEN (← q r"N - 4 + 4 = N") SUBST1_TAC THENL [UNDISCH_TAC (← q r"a + b + 4 <= N") THEN ARITH_TAC, ALL_TAC] THEN MATCH_MP_TAC (← ARITH_RULE (← q r"(x:num) <= y ==> y <= z ==> x <= z")) THEN TRANS_TAC LE_TRANS (← q r"(a + b) * (N:num)") THEN CONJ_TAC THENL [REWRITE_TAC [RIGHT_ADD_DISTRIB, LE_ADD_LCANCEL] THEN GEN_REWRITE_TAC LAND_CONV [(← ARITH_RULE (← q r"(b:num) = b * 1"))] THEN REWRITE_TAC [LE_MULT_LCANCEL] THEN UNDISCH_TAC (← q r"a + b + 4 <= N") THEN ARITH_TAC, REWRITE_TAC [LE_MULT_RCANCEL] THEN UNDISCH_TAC (← q r"a + b + 4 <= N") THEN ARITH_TAC])

  let TWICE_LE_EXP ← prove
    r"!p n. 2 <= p ==> 2 * n <= p EXP n"
    (GEN_TAC THEN REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN INDUCT_TAC THEN REWRITE_TAC [EXP, MULT_CLAUSES, LE_0] THEN SUBGOAL_THEN (← q r"2 * p EXP n <= p * p EXP n") ASSUME_TAC THENL [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC [LE_REFL], ALL_TAC] THEN ASM_CASES_TAC (← q r"n = 0") THENL [UNDISCH_TAC (← q r"2 <= p") THEN ASM_REWRITE_TAC [EXP] THEN ARITH_TAC, ASM_ARITH_TAC])

  let REAL_MAX_LMUL_POS ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(c:real) (u:real) (v:real). &0 <= c ==> max (c * u) (c * v) = c * max u v"
      (REPEAT STRIP_TAC THEN DISJ_CASES_TAC (← REAL_ARITH (← q r"(u:real) <= v \/ v <= u")) THENL [SUBGOAL_THEN (← q r"max (u:real) v = v /\ c * u <= c * v") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LE_LMUL] THEN ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC], SUBGOAL_THEN (← q r"max (u:real) v = u /\ c * v <= c * u") STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC [REAL_LE_LMUL] THEN ASM_REAL_ARITH_TAC, ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC]])

  let LIST_OF_SEQ_EQ_ON ← prove
    r"!(f:num->A) g n.
        (!i. i < n ==> f i = g i) ==> list_of_seq f n = list_of_seq g n"
    (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC [list_of_seq] THEN DISCH_TAC THEN BINOP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC, AP_THM_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC])

  let SET_OF_LIST_LIST_OF_SEQ ← prove
    r"!(f:num->A) n. set_of_list (list_of_seq f n) = {f i | i | i < n}"
    (GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [list_of_seq, SET_OF_LIST_APPEND, set_of_list] THEN REWRITE_TAC [EXTENSION, IN_UNION, IN_INSERT, NOT_IN_EMPTY, IN_ELIM_THM, LT] THEN MESON_TAC [])

  let EVEN_INT_DIVIDES_2 ← prove
    r"!n. EVEN n <=> (&2:int) divides &n"
    (GEN_TAC THEN REWRITE_TAC [EVEN_EXISTS, int_divides] THEN EQ_TAC THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC) THEN EXISTS_TAC (← q r"&m:int") THEN REWRITE_TAC [INT_OF_NUM_MUL], DISCH_THEN (X_CHOOSE_TAC (← q r"x:int")) THEN EXISTS_TAC (← q r"num_of_int x") THEN SUBGOAL_THEN (← q r"&0 <= x:int") ASSUME_TAC THENL [MP_TAC (← SPEC (← q r"n:num") INT_POS) THEN ASM_INT_ARITH_TAC, ALL_TAC] THEN REWRITE_TAC [(← GSYM INT_OF_NUM_EQ), (← GSYM INT_OF_NUM_MUL)] THEN ASM_SIMP_TAC [INT_OF_NUM_OF_INT]])

  let REAL_ZPOW_MONO_INV ← prove
    r"!x m n. &0 < x /\ x <= &1 /\ n <= m ==> x zpow m <= x zpow n"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"inv(x:real)"), (← q r"--(m:int)"), (← q r"--(n:int)")] REAL_ZPOW_MONO) THEN ASM_SIMP_TAC [REAL_INV_1_LE, INT_LE_NEG2] THEN REWRITE_TAC [REAL_ZPOW_INV, REAL_ZPOW_NEG, REAL_INV_INV])

  let REAL_ZPOW_MONO_INV_LE_EQ ← prove
    r"!x m n. &0 < x /\ x < &1 ==> (x zpow m <= x zpow n <=> n <= m)"
    (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL [(← q r"inv(x:real)"), (← q r"--(m:int)"), (← q r"--(n:int)")] REAL_ZPOW_MONO_LE_EQ) THEN ASM_SIMP_TAC [REAL_INV_1_LT, INT_LE_NEG2] THEN REWRITE_TAC [REAL_ZPOW_INV, REAL_ZPOW_NEG, REAL_INV_INV])

  let REAL_ZPOW_MONO_INV_LT_EQ ← prove
    r"!x m n. &0 < x /\ x < &1 ==> (x zpow m < x zpow n <=> n < m)"
    (SIMP_TAC [(← GSYM REAL_NOT_LE), (← GSYM INT_NOT_LE), REAL_ZPOW_MONO_INV_LE_EQ])

  let REAL_ZPOW_INJ_GEN ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!x m n. &0 < x ==> (x zpow m = x zpow n <=> x = &1 \/ m = n)"
      (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"(x:real) = &1") THEN ASM_REWRITE_TAC [REAL_ZPOW_ONE] THEN FIRST_X_ASSUM (DISJ_CASES_TAC o (MATCH_MP (← REAL_ARITH (← q r"~((x:real) = &1) ==> x < &1 \/ &1 < x")))) THEN ASM_SIMP_TAC [REAL_ZPOW_INJ] THEN REWRITE_TAC [(← GSYM REAL_LE_ANTISYM)] THEN ASM_SIMP_TAC [REAL_ZPOW_MONO_INV_LE_EQ] THEN INT_ARITH_TAC)

  let REAL_ZPOW_EQ_1 ← prove
    r"!x n. &0 < x ==> (x zpow n = &1 <=> x = &1 \/ n = &0)"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"n:int"), (← q r"&0:int")] REAL_ZPOW_INJ_GEN) THEN ASM_REWRITE_TAC [REAL_ZPOW_0])

  let REAL_POW_INJ ← prove
    r"!(x:real) m n. &0 < x ==> (x pow m = x pow n <=> x = &1 \/ m = n)"
    (REPEAT STRIP_TAC THEN MP_TAC (← SPECL [(← q r"x:real"), (← q r"&m:int"), (← q r"&n:int")] REAL_ZPOW_INJ_GEN) THEN ASM_REWRITE_TAC [REAL_ZPOW_NUM, INT_OF_NUM_EQ])

  let REAL_ARCH_ZPOW ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!x y. &0 < x /\ ~(x = &1) ==> ?n. y < x zpow n"
      (REPEAT STRIP_TAC THEN FIRST_X_ASSUM (DISJ_CASES_TAC o (MATCH_MP (← REAL_ARITH (← q r"~((x:real) = &1) ==> x < &1 \/ &1 < x")))) THENL [MP_TAC (← ISPECL [(← q r"inv(x:real)"), (← q r"y:real")] REAL_ARCH_POW) THEN ASM_SIMP_TAC [REAL_INV_1_LT] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"k:num")) THEN EXISTS_TAC (← q r"--(&k:int)") THEN ASM_REWRITE_TAC [REAL_ZPOW_NEG, REAL_ZPOW_NUM, REAL_INV_POW], MP_TAC (← ISPECL [(← q r"x:real"), (← q r"y:real")] REAL_ARCH_POW) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"k:num")) THEN EXISTS_TAC (← q r"&k:int") THEN ASM_REWRITE_TAC [REAL_ZPOW_NUM]])

  let REAL_ARCH_ZPOW_INV ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!x y. ~(x = &1) /\ &0 < y ==> ?n. x zpow n < y"
      (REPEAT STRIP_TAC THEN FIRST_X_ASSUM (DISJ_CASES_TAC o (MATCH_MP (← REAL_ARITH (← q r"~((x:real) = &1) ==> x < &1 \/ &1 < x")))) THENL [MP_TAC (← ISPECL [(← q r"x:real"), (← q r"y:real")] REAL_ARCH_POW_INV) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"k:num")) THEN EXISTS_TAC (← q r"&k:int") THEN ASM_REWRITE_TAC [REAL_ZPOW_NUM], MP_TAC (← ISPECL [(← q r"inv(x:real)"), (← q r"y:real")] REAL_ARCH_POW_INV) THEN ASM_SIMP_TAC [REAL_INV_LT_1] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"k:num")) THEN EXISTS_TAC (← q r"--(&k:int)") THEN ASM_REWRITE_TAC [REAL_ZPOW_NEG, REAL_ZPOW_NUM, REAL_INV_POW]])

  let REAL_LE_LMUL_ABS ← prove
    r"!(x:real) y z. &0 <= y /\ y <= z ==> x * y <= abs x * z"
    (REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS (← q r"abs(x:real) * y") THEN ASM_SIMP_TAC [REAL_LE_LMUL, REAL_LE_RMUL, REAL_ABS_POS, REAL_ABS_LE])

  let INVOLUTION_SECTION_NOFIXPOINTS ← prove
    r"!(f:A->A) s.
        (!x. x IN s ==> ~(f x = x) /\ f(f x) = x)
        ==> ?t. t SUBSET s /\ !x. x IN s ==> (f x IN t <=> ~(x IN t))"
    (REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"{x:A | x IN s /\ (f x IN s ==> (@y. y = x \/ y = f x) = x)}") THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN CONJ_TAC THENL [SIMP_TAC [], ALL_TAC] THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"x:A"))) THEN ASM_REWRITE_TAC [] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN SUBGOAL_THEN (← q r"(@y:A. y = f x \/ y = x) = (@y. y = x \/ y = f x)") SUBST1_TAC THENL [AP_TERM_TAC THEN REWRITE_TAC [FUN_EQ_THM] THEN MESON_TAC [], ALL_TAC] THEN MP_TAC (← ISPEC (← q r"\y:A. y = x \/ y = f x") SELECT_AX) THEN DISCH_THEN (MP_TAC o (SPEC (← q r"x:A"))) THEN REWRITE_TAC [] THEN ASM_MESON_TAC [])

  let ITERATE_DOUBLETON ← prove
    r"!op. monoidal op
        ==> !(f:A->B) a b.
                iterate op {a,b} f = if a = b then f a else op (f a) (f b)"
    (REPEAT STRIP_TAC THEN COND_CASES_TAC THENL [ASM_SIMP_TAC [INSERT_INSERT, ITERATE_SING], ASM_SIMP_TAC [ITERATE_CLAUSES, FINITE_SING, IN_SING, ITERATE_SING]])

  let SUM_DELTA_GEN ← prove
    r"!s (f:A->real) a.
        sum s (\x. if x = a then f x else &0) = if a IN s then f a else &0"
    (REWRITE_TAC [sum, (← GSYM NEUTRAL_REAL_ADD)] THEN SIMP_TAC [ITERATE_DELTA, MONOIDAL_REAL_ADD])

  let SUM_BOUNDED_TAIL ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(s:A->bool) (f:A->real) b.
          (!t. FINITE t /\ t SUBSET s ==> sum t f <= b)
          ==> !e. &0 < e
                  ==> ?t. FINITE t /\ t SUBSET s /\
                          !u. FINITE u /\ u SUBSET s /\ DISJOINT t u
                              ==> sum u f < e"
      (REPEAT STRIP_TAC THEN MP_TAC (← ISPEC (← q r"{sum t (f:A->real) | FINITE t /\ t SUBSET s}") SUP) THEN REWRITE_TAC [FORALL_IN_GSPEC] THEN ANTS_TAC THENL [CONJ_TAC THENL [REWRITE_TAC [(← GSYM MEMBER_NOT_EMPTY), IN_ELIM_THM] THEN MESON_TAC [FINITE_EMPTY, EMPTY_SUBSET], EXISTS_TAC (← q r"b:real") THEN ASM_REWRITE_TAC []], ALL_TAC] THEN ABBREV_TAC (← q r"l = sup {sum t (f:A->real) | FINITE t /\ t SUBSET s}") THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o (SPEC (← q r"(l:real) - e")))) THEN ASM_REWRITE_TAC [(← REAL_ARITH (← q r"(l:real) <= l - e <=> ~(&0 < e)"))] THEN REWRITE_TAC [NOT_FORALL_THM, NOT_IMP, REAL_NOT_LE] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o (SPEC (← q r"(t:A->bool) UNION u"))) THEN ASM_SIMP_TAC [FINITE_UNION, UNION_SUBSET, SUM_UNION] THEN ASM_REAL_ARITH_TAC)

  let LOWER_BOUND_FINITE_SET_REAL_POS ← prove
    r"!(f:A->real) s.
        FINITE s /\ (!x. x IN s ==> &0 < f x)
        ==> ?a. &0 < a /\ !x. x IN s ==> a <= f x"
    (GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REWRITE_TAC [NOT_IN_EMPTY, FORALL_IN_INSERT] THEN CONJ_TAC THENL [EXISTS_TAC (← q r"&1:real") THEN REWRITE_TAC [REAL_LT_01], ALL_TAC] THEN MAP_EVERY X_GEN_TAC [(← q r"b:A"), (← q r"t:A->bool")] THEN DISCH_THEN (fun th => tactic_of do pure (STRIP_TAC THEN MP_TAC (← CONJUNCT1 th))) THEN ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q r"a:real") STRIP_ASSUME_TAC) THEN EXISTS_TAC (← q r"min ((f:A->real) b) a") THEN ASM_SIMP_TAC [REAL_LT_MIN, REAL_MIN_LE, REAL_LE_REFL])

  let NSUM_EQ_2 ← do
    -- the rules of the tactics, in OCaml's order (right to left)
    prove
      r"!(f:A->num) s.
          (!x. x IN s ==> 1 <= f x)
          ==> (nsum s f = 2 <=>
               (?a. s = {a} /\ f a = 2) \/
               (?a b. ~(a = b) /\ s = {a,b} /\ f a = 1 /\ f b = 1))"
      (REPEAT GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL [ALL_TAC, DISCH_THEN (DISJ_CASES_THEN MP_TAC) THENL [DISCH_THEN (X_CHOOSE_THEN (← q r"a:A") (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN ASM_REWRITE_TAC [NSUM_SING], REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN MAP_EVERY X_GEN_TAC [(← q r"a:A"), (← q r"b:A")] THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN ASM_SIMP_TAC [NSUM_CLAUSES, FINITE_INSERT, FINITE_EMPTY, IN_INSERT, NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV]] THEN ASM_CASES_TAC (← q r"FINITE(s:A->bool)") THENL [DISCH_TAC, REWRITE_TAC [nsum, iterate] THEN SUBGOAL_THEN (← q r"support (+) (f:A->num) s = s") SUBST1_TAC THENL [REWRITE_TAC [support, NEUTRAL_ADD, EXTENSION, IN_ELIM_THM] THEN ASM_MESON_TAC [(← ARITH_RULE (← q r"1 <= n ==> ~(n = 0)"))], ASM_REWRITE_TAC [NEUTRAL_ADD] THEN CONV_TAC NUM_REDUCE_CONV]] THEN ASM_CASES_TAC (← q r"s:A->bool = {}") THENL [UNDISCH_TAC (← q r"nsum (s:A->bool) f = 2") THEN ASM_REWRITE_TAC [NSUM_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV, ALL_TAC] THEN FIRST_X_ASSUM ((X_CHOOSE_TAC (← q r"a:A")) o (GEN_REWRITE_RULE id [(← GSYM MEMBER_NOT_EMPTY)])) THEN MP_TAC (← ISPECL [(← q r"f:A->num"), (← q r"s:A->bool"), (← q r"a:A")] NSUM_DELETE) THEN ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_CASES_TAC (← q r"s DELETE (a:A) = {}") THENL [DISJ1_TAC THEN EXISTS_TAC (← q r"a:A") THEN CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN UNDISCH_TAC (← q r"(f:A->num) a + nsum (s DELETE a) f = 2") THEN ASM_REWRITE_TAC [NSUM_CLAUSES, ADD_CLAUSES], ALL_TAC] THEN FIRST_X_ASSUM ((X_CHOOSE_TAC (← q r"b:A")) o (GEN_REWRITE_RULE id [(← GSYM MEMBER_NOT_EMPTY)])) THEN MP_TAC (← ISPECL [(← q r"f:A->num"), (← q r"s DELETE (a:A)"), (← q r"b:A")] NSUM_DELETE) THEN ASM_REWRITE_TAC [FINITE_DELETE] THEN DISCH_TAC THEN SUBGOAL_THEN (← q r"1 <= (f:A->num) a /\ 1 <= f b") STRIP_ASSUME_TAC THENL [ASM_MESON_TAC [IN_DELETE], ALL_TAC] THEN SUBGOAL_THEN (← q r"(s DELETE a) DELETE (b:A) = {}") ASSUME_TAC THENL [MATCH_MP_TAC (← TAUT (← q r"(~p ==> F) ==> p")) THEN DISCH_TAC THEN MP_TAC (← ISPECL [(← q r"(s DELETE a) DELETE (b:A)"), (← q r"f:A->num")] NSUM_POS_LT_ALL) THEN ASM_REWRITE_TAC [FINITE_DELETE, IN_DELETE, NOT_IMP] THEN CONJ_TAC THENL [ASM_MESON_TAC [(← ARITH_RULE (← q r"1 <= n ==> 0 < n"))], ASM_ARITH_TAC], ALL_TAC] THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [(← q r"a:A"), (← q r"b:A")] THEN UNDISCH_TAC (← q r"(f:A->num) b + nsum ((s DELETE a) DELETE b) f = nsum (s DELETE a) f") THEN ASM_REWRITE_TAC [NSUM_CLAUSES, ADD_CLAUSES] THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL [ASM SET_TAC [], ASM SET_TAC [], ASM_ARITH_TAC, ASM_ARITH_TAC])

  -- @@RETURN BEGIN
  return { UPPER_BOUND_FINITE_SET_INT, HAS_SIZE_INT_SEG_LT, NUM_ROOT_FLOOR,
           INT_DIVIDES_NUM_OF_INT_ABS, NUM_OF_INT_ABS_POW, FORALL_LT_2,
           REAL_ZPOW_MONO_LE_EQ, REAL_ZPOW_MONO_LT_EQ, REAL_ZPOW_INJ, REAL_ZPOW_EQ_1_LT,
           REAL_ZPOW_LE_1_EQ, REAL_ZPOW_LT_1_EQ, REAL_ZPOW_1_LE_EQ, REAL_ZPOW_1_LT_EQ,
           FINITE_IMAGE_FACTOR, HAS_SIZE_IMAGE_SAME_FIBRES, CARD_PRODUCT_DEPENDENT_LE,
           CARD_IMAGE_EQ_FIBRES, FINITE_EVENTUALLY_FORALL, EXP_DOMINATES_LINEAR,
           TWICE_LE_EXP, REAL_MAX_LMUL_POS, LIST_OF_SEQ_EQ_ON, SET_OF_LIST_LIST_OF_SEQ,
           EVEN_INT_DIVIDES_2, REAL_ZPOW_MONO_INV, REAL_ZPOW_MONO_INV_LE_EQ,
           REAL_ZPOW_MONO_INV_LT_EQ, REAL_ZPOW_INJ_GEN, REAL_ZPOW_EQ_1, REAL_POW_INJ,
           REAL_ARCH_ZPOW, REAL_ARCH_ZPOW_INV, REAL_LE_LMUL_ABS,
           INVOLUTION_SECTION_NOFIXPOINTS, ITERATE_DOUBLETON, SUM_DELTA_GEN,
           SUM_BOUNDED_TAIL, LOWER_BOUND_FINITE_SET_REAL_POS, NSUM_EQ_2 }
  -- @@RETURN END

end HolANT.Algmisc

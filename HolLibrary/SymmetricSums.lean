/- ========================================================================= -/
/- Elementary symmetric functions and power sums of finite families of       -/
/- elements of a commutative ring: Vieta's formulas, Newton's identities,    -/
/- and the expansion in power sums.                                          -/
/- ========================================================================= -/
/- File: HolLibrary/SymmetricSums.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Library/symmetric_sums.ml`, by hand, in file
  order, in the style of HolLibrary/FiniteFields.lean (see there and
  HolMath/Base.lean for the conventions).  symmetric_sums.ml begins with
  `needs "Library/ringtheory.ml"`; the theorems it uses from it and from the
  core library are supplied via the CoreThms structures
  (SessionLibrary.SymmetricSums fills them).  Each section is a bundle (a
  `structure`) built by a `setup` function; SessionLibrary/SymmetricSums.lean
  builds the bundles in order and exports every name under its HOL Light
  name.
-/

import HolLibrary.RingTheory

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolLibrary.SymmetricSums

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD1 ADD_SUB ARITH_EQ CARD_CLAUSES CARD_DELETE CARD_DIFF CARD_SUBSET
   CARD_SUBSET_EQ DISJOINT EMPTY_DIFF EQ_TRANS EVEN EXTENSION FACT FINITE_DELETE
   FINITE_DIFF FINITE_EMPTY FINITE_FUNSPACE FINITE_IMAGE FINITE_INDUCT_STRONG
   FINITE_INSERT FINITE_NUMSEG FINITE_POWERSET FINITE_RESTRICTED_POWERSET
   FINITE_SUBSET FINITE_UNION FORALL_IN_IMAGE FORALL_IN_INSERT FUN_EQ_THM
   HAS_SIZE HAS_SIZE_0 HAS_SIZE_IMAGE_INJ_EQ IMP_CONJ IMP_IMP INSERT_DELETE
   IN_DELETE IN_DIFF IN_ELIM_THM IN_IMAGE IN_INTER IN_NUMSEG IN_SING
   IN_SUBRING_PRODUCT IN_SUBRING_SUM IN_UNION LE_0 LE_EXISTS LE_REFL LE_TRANS
   MULT_CLAUSES MULT_EQ_0 NOT_EXISTS_THM NOT_IN_EMPTY NOT_SUC NSUM_ADD
   NSUM_DELTA NSUM_EQ NSUM_EQ_0_IFF_NUMSEG NSUM_POS_BOUND ONE POWERSET_CLAUSES
   RING_1 RING_ADD RING_ADD_ASSOC RING_ADD_RZERO RING_ADD_SYM
   RING_HOMOMORPHISM_PRODUCT RING_HOMOMORPHISM_SUM RING_INV RING_INV_1
   RING_INV_MUL RING_MUL RING_MUL_ASSOC RING_MUL_LCANCEL RING_MUL_LID
   RING_MUL_LINV RING_MUL_LNEG RING_MUL_LZERO RING_MUL_RID RING_MUL_RINV
   RING_MUL_RZERO RING_NEG RING_OF_NUM RING_OF_NUM_0 RING_OF_NUM_1
   RING_OF_NUM_MUL RING_OF_NUM_NSUM RING_POW RING_POW_NEG RING_POW_ONE
   RING_PRODUCT RING_PRODUCT_1 RING_PRODUCT_CLAUSES RING_PRODUCT_CONST
   RING_PRODUCT_EQ RING_PRODUCT_EQ_1 RING_PRODUCT_IMAGE RING_PRODUCT_MUL
   RING_SUM RING_SUM_ADD RING_SUM_CLAUSES RING_SUM_CLAUSES_LEFT
   RING_SUM_CLAUSES_NUMSEG RING_SUM_EQ RING_SUM_EQ_0
   RING_SUM_EQ_GENERAL_INVERSES RING_SUM_IMAGE RING_SUM_IMAGE_GEN RING_SUM_LMUL
   RING_SUM_NEG RING_SUM_NUMSEG_SHIFT_SUC RING_SUM_OFFSET RING_SUM_RMUL
   RING_SUM_SING RING_SUM_SUPERSET RING_SUM_SWAP RING_SUM_UNION
   RING_UNIT_IMP_REGULAR SING_GSPEC SUBSET SUBSET_EMPTY SUBSET_IMAGE
   SUBSET_NUMSEG SUBSET_REFL SUB_0 SUB_REFL SUB_SUC SUC_SUB1 SWAP_FORALL_THM
   UNION_EMPTY num_CASES num_INDUCTION num_WF o_THM ring_of_num ring_pow
   ring_sub : thm)
  deriving Inhabited

/-- What symmetric_sums.ml uses from Session besides theorems. -/
structure SymmetricSumsDeps where
  new_definition : String → ExceptT String IO thm
  RING_RULE : term → ExceptT String IO thm  -- ringtheory.ml's RING_RULE
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  ASM_ARITH_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  ASM_MESON_TAC : List thm → tactic
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  INDUCT_TAC : tactic
  core1 : CoreThms1

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)

/- ------------------------------------------------------------------------- -/
/- The product of two-term sums as a sum over the subsets of the index set;  -/
/- the elementary symmetric functions and their basic properties; Vieta's    -/
/- formulas.  (symmetric_sums.ml 76-523)                                     -/
/- ------------------------------------------------------------------------- -/

structure Esymm where
  -- @@FIELDS
  RING_PRODUCT_ADD_POWERSET : thm
  RING_SUM_POWERSET_HAS_SIZE : thm
  ring_esymm : thm
  RING_ESYMM : thm
  RING_ESYMM_EQ : thm
  RING_ESYMM_0 : thm
  RING_ESYMM_TRIVIAL : thm
  RING_ESYMM_EMPTY : thm
  RING_ESYMM_INSERT : thm
  RING_ESYMM_DELETE : thm
  RING_ESYMM_1 : thm
  RING_ESYMM_CARD : thm
  RING_ESYMM_IMAGE : thm
  RING_ESYMM_LMUL : thm
  RING_ESYMM_NEG : thm
  RING_ESYMM_IN_SUBRING : thm
  RING_HOMOMORPHISM_ESYMM : thm
  RING_PRODUCT_ONE_ADD_ESYMM : thm
  RING_PRODUCT_SUB_ESYMM : thm
  RING_PRODUCT_ONE_SUB_ESYMM : thm
  deriving Inhabited

@[nospecialize]
def setupEsymm [HolBase] (D : SymmetricSumsDeps) :
    ExceptT String IO Esymm := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, RING_RULE, SET_RULE, SET_TAC, new_definition, .. } := D
  let { ARITH_EQ, CARD_CLAUSES, CARD_DELETE, CARD_DIFF, CARD_SUBSET, CARD_SUBSET_EQ,
        DISJOINT, EMPTY_DIFF, EQ_TRANS, EXTENSION, FINITE_DELETE, FINITE_DIFF,
        FINITE_EMPTY, FINITE_IMAGE, FINITE_INDUCT_STRONG, FINITE_INSERT,
        FINITE_POWERSET, FINITE_RESTRICTED_POWERSET, FINITE_SUBSET, FORALL_IN_IMAGE,
        FORALL_IN_INSERT, HAS_SIZE, HAS_SIZE_0, HAS_SIZE_IMAGE_INJ_EQ, IMP_CONJ,
        INSERT_DELETE, IN_DELETE, IN_DIFF, IN_ELIM_THM, IN_IMAGE, IN_INTER, IN_NUMSEG,
        IN_SING, IN_SUBRING_PRODUCT, IN_SUBRING_SUM, IN_UNION, LE_0, NOT_IN_EMPTY, ONE,
        POWERSET_CLAUSES, RING_1, RING_ADD, RING_ADD_SYM, RING_HOMOMORPHISM_PRODUCT,
        RING_HOMOMORPHISM_SUM, RING_MUL, RING_MUL_ASSOC, RING_MUL_LID, RING_MUL_LNEG,
        RING_MUL_RID, RING_NEG, RING_POW, RING_POW_ONE, RING_PRODUCT, RING_PRODUCT_1,
        RING_PRODUCT_CLAUSES, RING_PRODUCT_CONST, RING_PRODUCT_EQ, RING_PRODUCT_IMAGE,
        RING_PRODUCT_MUL, RING_SUM, RING_SUM_CLAUSES, RING_SUM_EQ, RING_SUM_IMAGE,
        RING_SUM_IMAGE_GEN, RING_SUM_LMUL, RING_SUM_RMUL, RING_SUM_SING,
        RING_SUM_SUPERSET, RING_SUM_UNION, SING_GSPEC, SUBSET, SUBSET_EMPTY,
        SUBSET_IMAGE, SUBSET_REFL, SUC_SUB1, SWAP_FORALL_THM, o_THM, ring_sub, .. } := D.core1
  -- @@SCOPE END

  let RING_PRODUCT_ADD_POWERSET ← prove
   r"!(r:A ring) (a:K->A) (b:K->A) (s:K->bool).
        FINITE s /\
        (!i. i IN s ==> a i IN ring_carrier r /\ b i IN ring_carrier r)
        ==> ring_product r s (\i. ring_add r (a i) (b i)) =
            ring_sum r {t | t SUBSET s}
              (\t. ring_mul r (ring_product r t a)
                              (ring_product r (s DIFF t) b))"
   (← do
    pure (GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [DISCH_TAC THEN
        REWRITE_TAC [RING_PRODUCT_CLAUSES, SUBSET_EMPTY, SING_GSPEC,
                     RING_SUM_SING, EMPTY_DIFF] THEN
        SIMP_TAC [RING_MUL_LID, RING_1],
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [← q r"c:K", ← q r"s:K->bool"] THEN
      REWRITE_TAC [FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC, DISCH_TAC] THEN
      SUBGOAL_THEN
       (← q r"ring_product r (c INSERT s) (\i:K. ring_add r (a i) (b i)):A =
        ring_mul r (ring_add r (a c) (b c))
                   (ring_product r s (\i. ring_add r (a i) (b i)))")
      SUBST1_TAC THENL
       [ASM_SIMP_TAC [RING_PRODUCT_CLAUSES, RING_ADD], ALL_TAC] THEN
      REWRITE_TAC [POWERSET_CLAUSES] THEN
      wPart rand (fun t => do lhand (← rand t)) RING_SUM_UNION THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_POWERSET, FINITE_IMAGE] THEN
        REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_IMAGE,
                     IN_ELIM_THM] THEN
        X_GEN_TAC (← q r"t:K->bool") THEN
        DISCH_THEN (CONJUNCTS_THEN2 MP_TAC
         (X_CHOOSE_THEN (← q r"u:K->bool") (MP_TAC o CONJUNCT1))) THEN
        UNDISCH_TAC (← q r"~((c:K) IN s)") THEN SET_TAC [],
        DISCH_THEN SUBST1_TAC] THEN
      wPart (fun t => do rand (← rand t)) (fun t => do lhand (← rand t)) RING_SUM_IMAGE THEN
      ANTS_TAC THENL
       [REWRITE_TAC [IN_ELIM_THM] THEN UNDISCH_TAC (← q r"~((c:K) IN s)") THEN SET_TAC [],
        DISCH_THEN SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_add r
         (ring_mul r (b c)
           (ring_sum r {t:K->bool | t SUBSET s}
             (\t. ring_mul r (ring_product r t a)
                             (ring_product r (s DIFF t) b))))
         (ring_mul r (a c)
           (ring_sum r {t:K->bool | t SUBSET s}
             (\t. ring_mul r (ring_product r t a)
                             (ring_product r (s DIFF t) b)))):A") THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM (SUBST1_TAC o check (is_eq o concl)) THEN
        MATCH_MP_TAC (← RING_RULE
         (← q r"ring_mul (r:A ring) (ring_add r x y) z =
          ring_add r (ring_mul r y z) (ring_mul r x z)")) THEN
        ASM_REWRITE_TAC [RING_SUM],
        ALL_TAC] THEN
      BINOP_TAC THENL
       [wPart lhand (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC [FINITE_POWERSET, RING_MUL, RING_PRODUCT],
          DISCH_THEN (SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"t:K->bool") THEN
        REWRITE_TAC [IN_ELIM_THM] THEN DISCH_TAC THEN
        SUBGOAL_THEN (← q r"(c INSERT s) DIFF t = (c:K) INSERT (s DIFF t)")
        SUBST1_TAC THENL
         [MAP_EVERY UNDISCH_TAC [← q r"(t:K->bool) SUBSET s", ← q r"~((c:K) IN s)"] THEN
          SET_TAC [],
          ALL_TAC] THEN
        ASM_SIMP_TAC [RING_PRODUCT_CLAUSES, FINITE_DIFF, IN_DIFF] THEN
        MATCH_MP_TAC (← RING_RULE
         (← q r"ring_mul (r:A ring) y (ring_mul r x z) =
          ring_mul r x (ring_mul r y z)")) THEN
        ASM_REWRITE_TAC [RING_PRODUCT],
        wPart lhand (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC [FINITE_POWERSET, RING_MUL, RING_PRODUCT],
          DISCH_THEN (SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"t:K->bool") THEN
        REWRITE_TAC [IN_ELIM_THM, o_THM] THEN DISCH_TAC THEN
        SUBGOAL_THEN (← q r"(c INSERT s) DIFF (c INSERT t) = s DIFF (t:K->bool)")
        SUBST1_TAC THENL
         [UNDISCH_TAC (← q r"~((c:K) IN s)") THEN SET_TAC [], ALL_TAC] THEN
        SUBGOAL_THEN (← q r"FINITE(t:K->bool) /\ ~((c:K) IN t)") STRIP_ASSUME_TAC THENL
         [ASM_SMT_TAC [FINITE_SUBSET, SUBSET], ALL_TAC] THEN
        ASM_SIMP_TAC [RING_PRODUCT_CLAUSES] THEN
        MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_REWRITE_TAC [RING_PRODUCT]]))

  let RING_SUM_POWERSET_HAS_SIZE ← prove
   r"!(r:A ring) (s:K->bool) (f:(K->bool)->A).
        FINITE s
        ==> ring_sum r {t | t SUBSET s} f =
            ring_sum r (0..CARD s)
                     (\k. ring_sum r {t | t SUBSET s /\ t HAS_SIZE k} f)"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"CARD:(K->bool)->num", ← q r"f:(K->bool)->A",
                        ← q r"{t:K->bool | t SUBSET s}"] RING_SUM_IMAGE_GEN) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC [FINITE_POWERSET], DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       (← q r"!k. {t:K->bool | t IN {t | t SUBSET s} /\ CARD t = k} =
            {t | t SUBSET s /\ t HAS_SIZE k}")
       (fun th => REWRITE_TAC [th])
      THENL
       [REWRITE_TAC [EXTENSION, IN_ELIM_THM, HAS_SIZE] THEN
        ASM_MESON_TAC [FINITE_SUBSET],
        ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC I [SUBSET] THEN
        REWRITE_TAC [FORALL_IN_IMAGE, IN_ELIM_THM, IN_NUMSEG, LE_0] THEN
        ASM_MESON_TAC [CARD_SUBSET],
        X_GEN_TAC (← q r"k:num") THEN REWRITE_TAC [IN_IMAGE, IN_ELIM_THM] THEN
        STRIP_TAC THEN
        MATCH_MP_TAC (← SMT [RING_SUM_CLAUSES]
         (← q r"!(r:A ring) (f:(K->bool)->A) u.
              u = {} ==> ring_sum r u f = ring_0 r")) THEN
        REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY, HAS_SIZE] THEN
        ASM_MESON_TAC []]))

  let ring_esymm ← new_definition
   r"ring_esymm (r:A ring) (s:K->bool) (x:K->A) k =
        ring_sum r {t | t SUBSET s /\ t HAS_SIZE k}
                   (\t. ring_product r t x)"

  let RING_ESYMM ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) k.
        ring_esymm r s x k IN ring_carrier r"
   (REWRITE_TAC [ring_esymm, RING_SUM])

  let RING_ESYMM_EQ ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) y k.
        (!i. i IN s ==> x i = y i)
        ==> ring_esymm r s x k = ring_esymm r s y k"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_esymm] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"t:K->bool") THEN
      REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_PRODUCT_EQ THEN ASM_MESON_TAC [SUBSET]))

  let RING_ESYMM_0 ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A). ring_esymm r s x 0 = ring_1 r"
   (← do
    pure (REPEAT GEN_TAC THEN
      REWRITE_TAC [ring_esymm, HAS_SIZE_0,
                   (← SET_RULE (← q r"(t:K->bool) SUBSET s /\ t = {} <=> t = {}"))] THEN
      REWRITE_TAC [SING_GSPEC, RING_SUM_SING, RING_PRODUCT_CLAUSES, RING_1]))

  let RING_ESYMM_TRIVIAL ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ CARD s < k ==> ring_esymm r s x k = ring_0 r"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_esymm] THEN
      SUBGOAL_THEN (← q r"{t:K->bool | t SUBSET s /\ t HAS_SIZE k} = {}")
       (fun th => REWRITE_TAC [th, RING_SUM_CLAUSES]) THEN
      REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY, HAS_SIZE] THEN
      X_GEN_TAC (← q r"t:K->bool") THEN STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"t:K->bool", ← q r"s:K->bool"] CARD_SUBSET) THEN
      ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC))

  let RING_ESYMM_EMPTY ← prove
   r"!(r:A ring) (x:K->A) k.
        ring_esymm r {} x k = if k = 0 then ring_1 r else ring_0 r"
   (REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [RING_ESYMM_0] THEN
    MATCH_MP_TAC RING_ESYMM_TRIVIAL THEN
    REWRITE_TAC [FINITE_EMPTY, CARD_CLAUSES] THEN ASM_ARITH_TAC)

  let RING_ESYMM_INSERT ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) a k.
        FINITE s /\ ~(a IN s) /\ x a IN ring_carrier r
        ==> ring_esymm r (a INSERT s) x (SUC k) =
            ring_add r (ring_esymm r s x (SUC k))
                       (ring_mul r (x a) (ring_esymm r s x k))"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_esymm] THEN
      SUBGOAL_THEN
       (← q r"{t:K->bool | t SUBSET a INSERT s /\ t HAS_SIZE SUC k} =
        {t | t SUBSET s /\ t HAS_SIZE SUC k} UNION
        IMAGE (\u. a INSERT u) {u | u SUBSET s /\ u HAS_SIZE k}")
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC [IN_UNION, IN_IMAGE, IN_ELIM_THM, HAS_SIZE] THEN
        X_GEN_TAC (← q r"t:K->bool") THEN EQ_TAC THENL
         [STRIP_TAC THEN ASM_CASES_TAC (← q r"(a:K) IN t") THENL
           [DISJ2_TAC THEN EXISTS_TAC (← q r"t DELETE (a:K)") THEN
            ASM_SIMP_TAC [CARD_DELETE, FINITE_DELETE, SUC_SUB1] THEN
            MAP_EVERY UNDISCH_TAC
             [← q r"(a:K) IN t", ← q r"(t:K->bool) SUBSET a INSERT s"] THEN
            SET_TAC [],
            DISJ1_TAC THEN ASM_REWRITE_TAC [] THEN
            MAP_EVERY UNDISCH_TAC
             [← q r"~((a:K) IN t)", ← q r"(t:K->bool) SUBSET a INSERT s"] THEN
            SET_TAC []],
          DISCH_THEN (DISJ_CASES_THEN2 STRIP_ASSUME_TAC
           (X_CHOOSE_THEN (← q r"u:K->bool") STRIP_ASSUME_TAC))
          THENL
           [ASM_REWRITE_TAC [] THEN
            UNDISCH_TAC (← q r"(t:K->bool) SUBSET s") THEN SET_TAC [],
            SUBGOAL_THEN (← q r"~((a:K) IN u)") ASSUME_TAC THENL
             [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN
            ASM_SIMP_TAC [CARD_CLAUSES, FINITE_INSERT] THEN
            UNDISCH_TAC (← q r"(u:K->bool) SUBSET s") THEN SET_TAC []]],
        ALL_TAC] THEN
      wPart lhand (fun t => do lhand (← rand t)) RING_SUM_UNION THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_RESTRICTED_POWERSET, FINITE_IMAGE] THEN
        REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, NOT_IN_EMPTY, IN_IMAGE,
                     IN_ELIM_THM] THEN
        X_GEN_TAC (← q r"t:K->bool") THEN
        DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1)
         (X_CHOOSE_THEN (← q r"u:K->bool") (MP_TAC o CONJUNCT1))) THEN
        UNDISCH_TAC (← q r"~((a:K) IN s)") THEN SET_TAC [],
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN
      wPart lhand (fun t => do lhand (← rand t)) RING_SUM_IMAGE THEN
      ANTS_TAC THENL
       [REWRITE_TAC [IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [← q r"u:K->bool", ← q r"v:K->bool"] THEN
        DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1)
         (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) MP_TAC)) THEN
        UNDISCH_TAC (← q r"~((a:K) IN s)") THEN SET_TAC [],
        DISCH_THEN SUBST1_TAC] THEN
      wPart rand (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_RESTRICTED_POWERSET, RING_PRODUCT],
        DISCH_THEN (SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"u:K->bool") THEN
      REWRITE_TAC [IN_ELIM_THM, o_THM, HAS_SIZE] THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"~((a:K) IN u)") ASSUME_TAC THENL
       [ASM_MESON_TAC [SUBSET], ALL_TAC] THEN
      ASM_SIMP_TAC [RING_PRODUCT_CLAUSES]))

  let RING_ESYMM_DELETE ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) a k.
        FINITE s /\ a IN s /\ x a IN ring_carrier r
        ==> ring_esymm r s x (SUC k) =
            ring_add r (ring_esymm r (s DELETE a) x (SUC k))
                       (ring_mul r (x a) (ring_esymm r (s DELETE a) x k))"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"(s:K->bool) DELETE a", ← q r"x:K->A",
                        ← q r"a:K", ← q r"k:num"]
            RING_ESYMM_INSERT) THEN
      ASM_SIMP_TAC [FINITE_DELETE, IN_DELETE, INSERT_DELETE]))

  let RING_ESYMM_1 ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_esymm r s x 1 = ring_sum r s x"
   (← do
    pure (GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
      REWRITE_TAC [IMP_CONJ] THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [REWRITE_TAC [RING_ESYMM_EMPTY, RING_SUM_CLAUSES, ARITH_EQ],
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [← q r"a:K", ← q r"s:K->bool"] THEN
      REWRITE_TAC [FORALL_IN_INSERT] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC, DISCH_TAC] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"x:K->A", ← q r"a:K", ← q r"0"]
            RING_ESYMM_INSERT) THEN
      ASM_REWRITE_TAC [← GSYM ONE, RING_ESYMM_0] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC [RING_SUM_CLAUSES, RING_MUL_RID] THEN
      MATCH_MP_TAC RING_ADD_SYM THEN ASM_REWRITE_TAC [RING_SUM]))

  let RING_ESYMM_CARD ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s ==> ring_esymm r s x (CARD s) = ring_product r s x"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_esymm] THEN
      SUBGOAL_THEN (← q r"{t:K->bool | t SUBSET s /\ t HAS_SIZE CARD s} = {s}")
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN
        REWRITE_TAC [IN_ELIM_THM, IN_SING, HAS_SIZE] THEN
        X_GEN_TAC (← q r"t:K->bool") THEN EQ_TAC THENL
         [STRIP_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC [],
          DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC [SUBSET_REFL]],
        REWRITE_TAC [RING_SUM_SING, RING_PRODUCT]]))

  let RING_ESYMM_IMAGE ← prove
   r"!(r:A ring) (f:L->K) (x:K->A) (s:L->bool) k.
        (!i j. i IN s /\ j IN s /\ f i = f j ==> i = j)
        ==> ring_esymm r (IMAGE f s) x k = ring_esymm r s (x o f) k"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_esymm] THEN
      SUBGOAL_THEN
       (← q r"!u. u SUBSET s ==> (IMAGE (f:L->K) u HAS_SIZE k <=> u HAS_SIZE k)")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_SIZE_IMAGE_INJ_EQ THEN
        ASM_MESON_TAC [SUBSET],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"{t | t SUBSET IMAGE (f:L->K) s /\ t HAS_SIZE k} =
        IMAGE (IMAGE f) {u | u SUBSET s /\ u HAS_SIZE k}")
      SUBST1_TAC THENL
       [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC (← q r"t:K->bool") THEN
        REWRITE_TAC [IN_ELIM_THM, IN_IMAGE, SUBSET_IMAGE] THEN
        ASM_MESON_TAC [],
        ALL_TAC] THEN
      wPart lhand (fun t => do lhand (← rand t)) RING_SUM_IMAGE THEN
      ANTS_TAC THENL
       [REWRITE_TAC [IN_ELIM_THM] THEN
        MAP_EVERY X_GEN_TAC [← q r"u:L->bool", ← q r"v:L->bool"] THEN
        DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1)
         (CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) MP_TAC)) THEN
        UNDISCH_TAC (← q r"!i j. i IN s /\ j IN s /\ (f:L->K) i = f j ==> i = j") THEN
        SET_TAC [],
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"u:L->bool") THEN
      REWRITE_TAC [IN_ELIM_THM, o_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_PRODUCT_IMAGE THEN ASM_MESON_TAC [SUBSET]))

  let RING_ESYMM_LMUL ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) c k.
        FINITE s /\ c IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_esymm r s (\i. ring_mul r c (x i)) k =
            ring_mul r (ring_pow r c k) (ring_esymm r s x k)"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_esymm] THEN
      wPart rand (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_RESTRICTED_POWERSET, RING_POW, RING_PRODUCT],
        DISCH_THEN (SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"t:K->bool") THEN
      REWRITE_TAC [IN_ELIM_THM, HAS_SIZE] THEN STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"(\i. c):K->A", ← q r"x:K->A", ← q r"t:K->bool"]
            RING_PRODUCT_MUL) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SUBSET], DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC [RING_PRODUCT_CONST]))

  let RING_ESYMM_NEG ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_esymm r s (\i. ring_neg r (x i)) k =
            ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)
                       (ring_esymm r s x k)"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"x:K->A",
                        ← q r"ring_neg r (ring_1 r):A", ← q r"k:num"] RING_ESYMM_LMUL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [RING_NEG, RING_1], DISCH_THEN (SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_ESYMM_EQ THEN
      ASM_SIMP_TAC [RING_MUL_LNEG, RING_MUL_LID, RING_1]))

  let RING_ESYMM_IN_SUBRING ← prove
   r"!(r:A ring) h (s:K->bool) (x:K->A) k.
        h subring_of r /\ (!i. i IN s ==> x i IN h)
        ==> ring_esymm r s x k IN h"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_esymm] THEN
      MATCH_MP_TAC IN_SUBRING_SUM THEN ASM_REWRITE_TAC [] THEN
      X_GEN_TAC (← q r"t:K->bool") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
      MATCH_MP_TAC IN_SUBRING_PRODUCT THEN ASM_MESON_TAC [SUBSET]))

  let RING_HOMOMORPHISM_ESYMM ← prove
   r"!(r:A ring) (r':B ring) (f:A->B) (s:K->bool) (x:K->A) k.
        ring_homomorphism(r,r') f /\ FINITE s /\
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> f(ring_esymm r s x k) = ring_esymm r' s (f o x) k"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_esymm] THEN
      FIRST_ASSUM (MP_TAC o ISPECL
       [← q r"\t:K->bool. ring_product r t (x:K->A):A",
        ← q r"{t:K->bool | t SUBSET s /\ t HAS_SIZE k}"] o
       MATCH_MP RING_HOMOMORPHISM_SUM) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_RESTRICTED_POWERSET, RING_PRODUCT],
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"t:K->bool") THEN
      REWRITE_TAC [IN_ELIM_THM, o_THM, HAS_SIZE] THEN STRIP_TAC THEN
      FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP RING_HOMOMORPHISM_PRODUCT) THEN
      ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [SUBSET]))

  -- Vieta's formulas.

  let RING_PRODUCT_ONE_ADD_ESYMM ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_product r s (\i. ring_add r (ring_1 r) (x i)) =
            ring_sum r (0..CARD s) (\k. ring_esymm r s x k)"
   (← do
    pure (REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_product r s (\i:K. ring_add r (x i) (ring_1 r)):A") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC (← q r"i:K") THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN MATCH_MP_TAC RING_ADD_SYM THEN
        ASM_SIMP_TAC [RING_1],
        ALL_TAC] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"x:K->A", ← q r"(\i. ring_1 r):K->A", ← q r"s:K->bool"]
            RING_PRODUCT_ADD_POWERSET) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [RING_1], DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC [RING_PRODUCT_1] THEN
      SIMP_TAC [RING_MUL_RID, RING_PRODUCT] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool",
                        ← q r"\t:K->bool. ring_product r t (x:K->A):A"]
            RING_SUM_POWERSET_HAS_SIZE) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [ring_esymm]))

  let RING_PRODUCT_SUB_ESYMM ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) y.
        FINITE s /\ y IN ring_carrier r /\
        (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_product r s (\i. ring_sub r y (x i)) =
            ring_sum r (0..CARD s)
              (\k. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)
                     (ring_mul r (ring_esymm r s x k)
                                 (ring_pow r y (CARD s - k))))"
   (← do
    pure (REPEAT STRIP_TAC THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_product r s (\i:K. ring_add r (ring_neg r (x i)) y):A") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_PRODUCT_EQ THEN X_GEN_TAC (← q r"i:K") THEN DISCH_TAC THEN
        REWRITE_TAC [ring_sub] THEN MATCH_MP_TAC RING_ADD_SYM THEN
        ASM_SIMP_TAC [RING_NEG],
        ALL_TAC] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"(\i. ring_neg r (x i)):K->A", ← q r"(\i. y):K->A",
                        ← q r"s:K->bool"] RING_PRODUCT_ADD_POWERSET) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [RING_NEG], DISCH_THEN SUBST1_TAC] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool",
                        ← q r"\t:K->bool. ring_mul r
                    (ring_product r t (\i. ring_neg r ((x:K->A) i)))
                    (ring_product r (s DIFF t) (\i. y)):A"]
            RING_SUM_POWERSET_HAS_SIZE) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN
      REWRITE_TAC [] THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_sum r {t:K->bool | t SUBSET s /\ t HAS_SIZE k}
          (\t. ring_mul r (ring_product r t (\i. ring_neg r (x i)))
                          (ring_pow r y (CARD s - k))):A") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"t:K->bool") THEN
        REWRITE_TAC [IN_ELIM_THM, HAS_SIZE] THEN STRIP_TAC THEN AP_TERM_TAC THEN
        ASM_SIMP_TAC [RING_PRODUCT_CONST, FINITE_DIFF, CARD_DIFF],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\t:K->bool. ring_product r t (\i. ring_neg r ((x:K->A) i)):A",
        ← q r"ring_pow r (y:A) (CARD(s:K->bool) - k)",
        ← q r"{t:K->bool | t SUBSET s /\ t HAS_SIZE k}"] RING_SUM_RMUL) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_RESTRICTED_POWERSET, RING_POW, RING_PRODUCT],
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC [← GSYM ring_esymm] THEN ASM_SIMP_TAC [RING_ESYMM_NEG] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
      ASM_SIMP_TAC [RING_POW, RING_NEG, RING_1, RING_ESYMM]))

  let RING_PRODUCT_ONE_SUB_ESYMM ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_product r s (\i. ring_sub r (ring_1 r) (x i)) =
            ring_sum r (0..CARD s)
              (\k. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)
                              (ring_esymm r s x k))"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"x:K->A", ← q r"ring_1 r:A"]
            RING_PRODUCT_SUB_ESYMM) THEN
      ASM_REWRITE_TAC [RING_1] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"k:num") THEN DISCH_TAC THEN
      REWRITE_TAC [RING_POW_ONE] THEN SIMP_TAC [RING_MUL_RID, RING_ESYMM]))

  -- @@RETURN BEGIN
  return { RING_PRODUCT_ADD_POWERSET, RING_SUM_POWERSET_HAS_SIZE, ring_esymm, RING_ESYMM,
           RING_ESYMM_EQ, RING_ESYMM_0, RING_ESYMM_TRIVIAL, RING_ESYMM_EMPTY,
           RING_ESYMM_INSERT, RING_ESYMM_DELETE, RING_ESYMM_1, RING_ESYMM_CARD,
           RING_ESYMM_IMAGE, RING_ESYMM_LMUL, RING_ESYMM_NEG, RING_ESYMM_IN_SUBRING,
           RING_HOMOMORPHISM_ESYMM, RING_PRODUCT_ONE_ADD_ESYMM, RING_PRODUCT_SUB_ESYMM,
           RING_PRODUCT_ONE_SUB_ESYMM }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The elementary symmetric functions of a disjoint union; Newton's          -/
/- identities; uniqueness of the solution of Newton's recursion.             -/
/- (symmetric_sums.ml 525-959)                                               -/
/- ------------------------------------------------------------------------- -/

structure Newton where
  -- @@FIELDS
  RING_ESYMM_UNION : thm
  RING_ESYMM_SUM_DELETE : thm
  RING_SUM_MUL_ESYMM_DELETE : thm
  RING_ESYMM_NEWTON_SUC : thm
  RING_ESYMM_NEWTON : thm
  RING_ESYMM_NEWTON_INV : thm
  RING_NEWTON_RECURSION_UNIQUE : thm
  RING_ESYMM_NEWTON_UNIQUE : thm
  RING_ESYMM_EQ_POWER_SUMS : thm
  deriving Inhabited

@[nospecialize]
def setupNewton [HolBase] (D : SymmetricSumsDeps) (BEsymm : Esymm) :
    ExceptT String IO Newton := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, MESON, RING_RULE, SET_TAC, .. } := D
  let { ADD1, ADD_SUB, ARITH_EQ, EQ_TRANS, FINITE_DELETE, FINITE_INDUCT_STRONG,
        FINITE_NUMSEG, FINITE_UNION, FORALL_IN_INSERT, IMP_CONJ, IMP_IMP, IN_DELETE,
        IN_NUMSEG, LE_0, NOT_SUC, RING_1, RING_ADD_ASSOC, RING_ADD_RZERO, RING_INV,
        RING_MUL, RING_MUL_ASSOC, RING_MUL_LCANCEL, RING_MUL_LID, RING_MUL_LINV,
        RING_MUL_LZERO, RING_MUL_RID, RING_MUL_RZERO, RING_NEG, RING_OF_NUM,
        RING_OF_NUM_0, RING_POW, RING_SUM, RING_SUM_ADD, RING_SUM_CLAUSES,
        RING_SUM_CLAUSES_LEFT, RING_SUM_CLAUSES_NUMSEG, RING_SUM_EQ, RING_SUM_EQ_0,
        RING_SUM_LMUL, RING_SUM_NUMSEG_SHIFT_SUC, RING_SUM_OFFSET, RING_SUM_SWAP,
        SUB_0, SUB_REFL, SUB_SUC, SUC_SUB1, SWAP_FORALL_THM, UNION_EMPTY, num_CASES,
        num_INDUCTION, num_WF, ring_of_num, ring_pow, .. } := D.core1
  let { RING_ESYMM, RING_ESYMM_0, RING_ESYMM_DELETE, RING_ESYMM_EMPTY,
        RING_ESYMM_INSERT, .. } := BEsymm
  -- @@SCOPE END

  let RING_ESYMM_UNION ← prove
   r"!(r:A ring) (s:K->bool) (t:K->bool) (x:K->A).
        FINITE s /\ FINITE t /\ DISJOINT s t /\
        (!i. i IN s UNION t ==> x i IN ring_carrier r)
        ==> !k. ring_esymm r (s UNION t) x k =
                ring_sum r (0..k)
                  (\j. ring_mul r (ring_esymm r s x j)
                                  (ring_esymm r t x (k - j)))"
   (← do
    pure (REPEAT GEN_TAC THEN SPEC_TAC (← q r"s:K->bool", ← q r"s:K->bool") THEN
      REWRITE_TAC [IMP_CONJ] THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC [UNION_EMPTY, RING_ESYMM_EMPTY] THEN
        MP_TAC (← ISPECL
         [← q r"r:A ring",
          ← q r"\j. ring_mul r (if j = 0 then ring_1 r else ring_0 r)
                          (ring_esymm r (t:K->bool) (x:K->A) (k - j)):A",
          ← q r"0", ← q r"k:num"] RING_SUM_CLAUSES_LEFT) THEN
        REWRITE_TAC [LE_0, SUB_0] THEN
        SIMP_TAC [RING_MUL_LID, RING_ESYMM] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC (← MESON [RING_ADD_RZERO]
         (← q r"!(r:A ring) a b. a IN ring_carrier r /\ b = ring_0 r
                           ==> a = ring_add r a b")) THEN
        REWRITE_TAC [RING_ESYMM] THEN MATCH_MP_TAC RING_SUM_EQ_0 THEN
        X_GEN_TAC (← q r"j:num") THEN REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN
        SUBGOAL_THEN (← q r"~(j = 0)") (fun th => REWRITE_TAC [th]) THENL
         [UNDISCH_TAC (← q r"0 + 1 <= j") THEN ARITH_TAC,
          SIMP_TAC [RING_MUL_LZERO, RING_ESYMM]],
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [← q r"a:K", ← q r"s:K->bool"] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
      DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN
       (← q r"~((a:K) IN s UNION t) /\ DISJOINT s (t:K->bool) /\
        (x:K->A) a IN ring_carrier r /\
        (!i. i IN s UNION t ==> x i IN ring_carrier r) /\
        (a INSERT s) UNION t = a INSERT (s UNION t)")
      STRIP_ASSUME_TAC THENL
       [REPEAT CONJ_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [← q r"DISJOINT ((a:K) INSERT s) t", ← q r"~((a:K) IN s)"] THEN SET_TAC [],
          UNDISCH_TAC (← q r"DISJOINT ((a:K) INSERT s) t") THEN SET_TAC [],
          FIRST_X_ASSUM MATCH_MP_TAC THEN SET_TAC [],
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          UNDISCH_TAC (← q r"(i:K) IN s UNION t") THEN SET_TAC [],
          SET_TAC []],
        ALL_TAC] THEN
      REMOVE_THEN "ih" (MP_TAC o SPEC_ALL) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (LABEL_TAC "ih") THEN
      MATCH_MP_TAC num_INDUCTION THEN CONJ_TAC THENL
       [REWRITE_TAC [RING_ESYMM_0, RING_SUM_CLAUSES_NUMSEG, SUB_REFL] THEN
        SIMP_TAC [RING_MUL_LID, RING_1],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"k:num") THEN DISCH_THEN (K ALL_TAC) THEN
      ASM_SIMP_TAC [RING_ESYMM_INSERT, FINITE_UNION] THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\j. ring_mul r (ring_esymm r ((a:K) INSERT s) (x:K->A) j)
                        (ring_esymm r (t:K->bool) x (SUC k - j)):A",
        ← q r"k:num"] RING_SUM_NUMSEG_SHIFT_SUC) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [SIMP_TAC [RING_MUL, RING_ESYMM], DISCH_THEN SUBST1_TAC] THEN
      ASM_SIMP_TAC [RING_ESYMM_INSERT, RING_ESYMM_0, SUB_SUC, SUB_0] THEN
      USE_THEN "ih" (fun th => REWRITE_TAC [th]) THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\j. ring_mul r (ring_esymm r (s:K->bool) (x:K->A) j)
                        (ring_esymm r (t:K->bool) x (SUC k - j)):A",
        ← q r"k:num"] RING_SUM_NUMSEG_SHIFT_SUC) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [SIMP_TAC [RING_MUL, RING_ESYMM], DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC [RING_ESYMM_0, SUB_SUC, SUB_0] THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\j. ring_mul r (ring_esymm r (s:K->bool) (x:K->A) j)
                        (ring_esymm r (t:K->bool) x (k - j)):A",
        ← q r"(x:K->A) a", ← q r"0..k"] RING_SUM_LMUL) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_NUMSEG, RING_MUL, RING_ESYMM],
        DISCH_THEN (SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC (← MESON [RING_ADD_ASSOC]
       (← q r"!(r:A ring) a b b' c.
            a IN ring_carrier r /\ b IN ring_carrier r /\
            c IN ring_carrier r /\ b' = ring_add r b c
            ==> ring_add r (ring_add r a b) c = ring_add r a b'")) THEN
      REWRITE_TAC [RING_SUM] THEN
      CONJ_TAC THENL [SIMP_TAC [RING_MUL, RING_1, RING_ESYMM], ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\j. ring_mul r (ring_esymm r (s:K->bool) (x:K->A) (SUC j))
                        (ring_esymm r (t:K->bool) x (k - j)):A",
        ← q r"\j. ring_mul r ((x:K->A) a)
               (ring_mul r (ring_esymm r (s:K->bool) x j)
                           (ring_esymm r (t:K->bool) x (k - j))):A",
        ← q r"0..k"] RING_SUM_ADD) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_NUMSEG, RING_MUL, RING_ESYMM],
        DISCH_THEN (SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN
      REWRITE_TAC [] THEN
      MATCH_MP_TAC (← RING_RULE
       (← q r"ring_mul (r:A ring) (ring_add r u (ring_mul r z v)) w =
        ring_add r (ring_mul r u w) (ring_mul r z (ring_mul r v w))")) THEN
      ASM_REWRITE_TAC [RING_ESYMM]))

  -- Newton's identities.

  let RING_ESYMM_SUM_DELETE ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) a k.
        FINITE s /\ a IN s /\ x a IN ring_carrier r
        ==> ring_sum r (0..k)
              (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
                     (ring_mul r (ring_esymm r s x (k - i))
                                 (ring_pow r (x a) (SUC i)))) =
            ring_mul r (x a) (ring_esymm r (s DELETE a) x k)"
   (← do
    pure (REPEAT GEN_TAC THEN STRIP_TAC THEN SPEC_TAC (← q r"k:num", ← q r"k:num") THEN
      INDUCT_TAC THENL
       [REWRITE_TAC [RING_SUM_CLAUSES_NUMSEG, SUB_REFL, ring_pow, RING_ESYMM_0] THEN
        ASM_SIMP_TAC [RING_MUL_LID, RING_MUL_RID, RING_1, RING_MUL],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
               (ring_mul r (ring_esymm r (s:K->bool) (x:K->A) (SUC k - i))
                           (ring_pow r (x a) (SUC i))):A",
        ← q r"k:num"] RING_SUM_NUMSEG_SHIFT_SUC) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [RING_MUL, RING_POW, RING_NEG, RING_1, RING_ESYMM],
        DISCH_THEN SUBST1_TAC] THEN
      SUBGOAL_THEN
       (← q r"ring_sum r (0..k)
         (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (SUC i))
                (ring_mul r (ring_esymm r (s:K->bool) (x:K->A) (SUC k - SUC i))
                            (ring_pow r (x a) (SUC(SUC i))))):A =
        ring_mul r (ring_neg r (x a))
         (ring_sum r (0..k)
           (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
                  (ring_mul r (ring_esymm r s x (k - i))
                              (ring_pow r (x a) (SUC i)))))")
      SUBST1_TAC THENL
       [wPart rand (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC [FINITE_NUMSEG, RING_MUL, RING_POW, RING_NEG, RING_1,
                        RING_ESYMM],
          DISCH_THEN (SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN
        REWRITE_TAC [SUB_SUC, ring_pow] THEN
        MATCH_MP_TAC (← RING_RULE
         (← q r"ring_mul (r:A ring) (ring_mul r (ring_neg r (ring_1 r)) u)
                   (ring_mul r v (ring_mul r z (ring_mul r z w))) =
          ring_mul r (ring_neg r z)
                   (ring_mul r u (ring_mul r v (ring_mul r z w)))")) THEN
        ASM_SIMP_TAC [RING_POW, RING_NEG, RING_1, RING_ESYMM],
        ALL_TAC] THEN
      FIRST_X_ASSUM (SUBST1_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC [SUB_0, ring_pow] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"x:K->A", ← q r"a:K", ← q r"k:num"]
            RING_ESYMM_DELETE) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC (← RING_RULE
       (← q r"ring_add (r:A ring)
          (ring_mul r (ring_1 r)
            (ring_mul r (ring_add r u (ring_mul r z v))
                        (ring_mul r z (ring_1 r))))
          (ring_mul r (ring_neg r z) (ring_mul r z v)) =
        ring_mul r z u")) THEN
      ASM_REWRITE_TAC [RING_ESYMM]))

  let RING_SUM_MUL_ESYMM_DELETE ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> !k. ring_sum r s
                 (\a. ring_mul r (x a) (ring_esymm r (s DELETE a) x k)) =
                ring_mul r (ring_of_num r (SUC k))
                           (ring_esymm r s x (SUC k))"
   (← do
    pure (GEN_TAC THEN GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC THEN
      REWRITE_TAC [IMP_CONJ] THEN
      MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
       [DISCH_TAC THEN GEN_TAC THEN
        REWRITE_TAC [RING_SUM_CLAUSES, RING_ESYMM_EMPTY, NOT_SUC] THEN
        SIMP_TAC [RING_MUL_RZERO, RING_OF_NUM],
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [← q r"c:K", ← q r"s:K->bool"] THEN
      REWRITE_TAC [FORALL_IN_INSERT] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
      STRIP_TAC THEN
      REMOVE_THEN "ih" MP_TAC THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC, DISCH_THEN (LABEL_TAC "ih")] THEN
      X_GEN_TAC (← q r"k:num") THEN
      ASM_SIMP_TAC [RING_SUM_CLAUSES, RING_MUL, RING_ESYMM] THEN
      SUBGOAL_THEN (← q r"(c INSERT s) DELETE (c:K) = s") SUBST1_TAC THENL
       [UNDISCH_TAC (← q r"~((c:K) IN s)") THEN SET_TAC [], ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"ring_sum r s (\a:K. ring_mul r (x a)
                        (ring_esymm r ((c INSERT s) DELETE a) x k)):A =
        ring_sum r s (\a. ring_mul r (x a)
                        (ring_esymm r (c INSERT (s DELETE a)) x k))")
      SUBST1_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"a:K") THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN
        SUBGOAL_THEN (← q r"(c INSERT s) DELETE a = (c:K) INSERT (s DELETE a)")
         (fun th => REWRITE_TAC [th]) THEN
        MAP_EVERY UNDISCH_TAC [← q r"(a:K) IN s", ← q r"~((c:K) IN s)"] THEN SET_TAC [],
        ALL_TAC] THEN
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC)
       (← SPEC (← q r"k:num") num_CASES)
      THENL
       [REWRITE_TAC [RING_ESYMM_0] THEN
        USE_THEN "ih" (MP_TAC o SPEC (← q r"0")) THEN
        REWRITE_TAC [RING_ESYMM_0] THEN DISCH_THEN SUBST1_TAC THEN
        ASM_SIMP_TAC [RING_ESYMM_INSERT, RING_ESYMM_0] THEN
        REWRITE_TAC [ring_of_num] THEN
        MATCH_MP_TAC (← RING_RULE
         (← q r"ring_add (r:A ring) (ring_mul r z (ring_1 r))
                    (ring_mul r (ring_add r (ring_0 r) (ring_1 r)) u) =
          ring_mul r (ring_add r (ring_0 r) (ring_1 r))
                     (ring_add r u (ring_mul r z (ring_1 r)))")) THEN
        ASM_REWRITE_TAC [RING_ESYMM],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"ring_sum r s (\a:K. ring_mul r (x a)
                        (ring_esymm r (c INSERT (s DELETE a)) x (SUC m))):A =
        ring_add r
         (ring_sum r s
           (\a. ring_mul r (x a) (ring_esymm r (s DELETE a) x (SUC m))))
         (ring_mul r (x c)
           (ring_sum r s
             (\a. ring_mul r (x a) (ring_esymm r (s DELETE a) x m))))")
      SUBST1_TAC THENL
       [wPart (fun t => do rand (← rand t)) (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC [RING_MUL, RING_ESYMM], DISCH_THEN (SUBST1_TAC o SYM)] THEN
        wPart rand (fun t => do rand (← rand t)) RING_SUM_ADD THEN
        ANTS_TAC THENL
         [ASM_SIMP_TAC [RING_MUL, RING_ESYMM], DISCH_THEN (SUBST1_TAC o SYM)] THEN
        MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"a:K") THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN
        MP_TAC (← ISPECL [← q r"r:A ring", ← q r"(s:K->bool) DELETE a", ← q r"x:K->A", ← q r"c:K",
                          ← q r"m:num"] RING_ESYMM_INSERT) THEN
        ASM_REWRITE_TAC [FINITE_DELETE, IN_DELETE] THEN DISCH_THEN SUBST1_TAC THEN
        MATCH_MP_TAC (← RING_RULE
         (← q r"ring_mul (r:A ring) u (ring_add r v (ring_mul r z w)) =
          ring_add r (ring_mul r u v) (ring_mul r z (ring_mul r u w))")) THEN
        ASM_SIMP_TAC [RING_ESYMM],
        ALL_TAC] THEN
      USE_THEN "ih" (fun th => REWRITE_TAC [th]) THEN
      ASM_SIMP_TAC [RING_ESYMM_INSERT] THEN REWRITE_TAC [ring_of_num] THEN
      MATCH_MP_TAC (← RING_RULE
       (← q r"ring_add (r:A ring) (ring_mul r z u)
         (ring_add r
           (ring_mul r (ring_add r (ring_add r n (ring_1 r)) (ring_1 r)) v)
           (ring_mul r z (ring_mul r (ring_add r n (ring_1 r)) u))) =
        ring_mul r (ring_add r (ring_add r n (ring_1 r)) (ring_1 r))
                   (ring_add r v (ring_mul r z u))")) THEN
      ASM_REWRITE_TAC [RING_ESYMM, RING_OF_NUM]))

  let RING_ESYMM_NEWTON_SUC ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_mul r (ring_of_num r (SUC k)) (ring_esymm r s x (SUC k)) =
            ring_sum r (0..k)
              (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
                     (ring_mul r (ring_esymm r s x (k - i))
                        (ring_sum r s (\a. ring_pow r (x a) (SUC i)))))"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"x:K->A"]
            RING_SUM_MUL_ESYMM_DELETE) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [← GSYM th])) THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_sum r s (\a:K. ring_sum r (0..k)
          (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
                 (ring_mul r (ring_esymm r s x (k - i))
                             (ring_pow r (x a) (SUC i))))):A") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"a:K") THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC RING_ESYMM_SUM_DELETE THEN ASM_SIMP_TAC [],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\(a:K) (i:num). ring_mul r (ring_pow r (ring_neg r (ring_1 r)) i)
            (ring_mul r (ring_esymm r (s:K->bool) (x:K->A) (k - i))
                        (ring_pow r (x a) (SUC i))):A",
        ← q r"s:K->bool", ← q r"0..k"] RING_SUM_SWAP) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
        REPEAT (MATCH_MP_TAC RING_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC [RING_POW, RING_NEG, RING_1, RING_ESYMM],
        DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN
      REWRITE_TAC [] THEN
      wPart (fun t => do rand (← rand t)) (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [RING_POW, RING_ESYMM], DISCH_THEN (SUBST1_TAC o SYM)] THEN
      wPart rand (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC [RING_MUL, RING_POW, RING_NEG, RING_1, RING_ESYMM],
        DISCH_THEN (SUBST1_TAC o SYM)] THEN
      REWRITE_TAC []))

  let RING_ESYMM_NEWTON ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r)
        ==> ring_mul r (ring_of_num r k) (ring_esymm r s x k) =
            ring_sum r (1..k)
              (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                     (ring_mul r (ring_esymm r s x (k - i))
                        (ring_sum r s (\a. ring_pow r (x a) i))))"
   (← do
    pure (REPEAT STRIP_TAC THEN
      DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN (← q r"m:num") SUBST1_TAC)
       (← SPEC (← q r"k:num") num_CASES)
      THENL
       [REWRITE_TAC [RING_SUM_CLAUSES_NUMSEG, ARITH_EQ, RING_OF_NUM_0] THEN
        SIMP_TAC [RING_MUL_LZERO, RING_ESYMM],
        ALL_TAC] THEN
      ASM_SIMP_TAC [RING_ESYMM_NEWTON_SUC] THEN
      SUBGOAL_THEN (← q r"1..SUC m = (0+1)..(m+1)") SUBST1_TAC THENL
       [REWRITE_TAC [(← ARITH_RULE (← q r"0 + 1 = 1")), ADD1], ALL_TAC] THEN
      REWRITE_TAC [RING_SUM_OFFSET] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN
      REWRITE_TAC [ADD_SUB, SUC_SUB1, ← GSYM ADD1, SUB_SUC]))

  let RING_ESYMM_NEWTON_INV ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) k.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r) /\
        ring_unit r (ring_of_num r k)
        ==> ring_esymm r s x k =
            ring_mul r (ring_inv r (ring_of_num r k))
             (ring_sum r (1..k)
               (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                      (ring_mul r (ring_esymm r s x (k - i))
                         (ring_sum r s (\a. ring_pow r (x a) i)))))"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"x:K->A", ← q r"k:num"]
            RING_ESYMM_NEWTON) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
      ASM_SIMP_TAC [RING_MUL_ASSOC, RING_INV, RING_OF_NUM, RING_ESYMM,
                    RING_MUL_LINV, RING_MUL_LID]))

  -- Uniqueness of the solution of Newton's recursion.

  let RING_NEWTON_RECURSION_UNIQUE ← prove
   r"!(r:A ring) (p:num->A) (e:num->A) (e':num->A) m.
        e 0 = e' 0 /\
        (!n. 1 <= n /\ n <= m
             ==> e n IN ring_carrier r /\ e' n IN ring_carrier r /\
                 ring_regular r (ring_of_num r n) /\
                 ring_mul r (ring_of_num r n) (e n) =
                 ring_sum r (1..n)
                  (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                         (ring_mul r (e(n - i)) (p i))) /\
                 ring_mul r (ring_of_num r n) (e' n) =
                 ring_sum r (1..n)
                  (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                         (ring_mul r (e'(n - i)) (p i))))
        ==> !n. n <= m ==> e n = e' n"
   (← do
    pure (REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec")) THEN
      MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_THEN (LABEL_TAC "ih") THEN DISCH_TAC THEN
      ASM_CASES_TAC (← q r"n = 0") THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      REMOVE_THEN "rec" (MP_TAC o SPEC (← q r"n:num")) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"~(n = 0)") THEN ARITH_TAC,
        STRIP_TAC] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"ring_of_num r n:A", ← q r"(e:num->A) n",
                        ← q r"(e':num->A) n"] RING_MUL_LCANCEL) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN
      REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE [IMP_IMP]) THEN
      MAP_EVERY UNDISCH_TAC [← q r"1 <= i", ← q r"(i:num) <= n", ← q r"(n:num) <= m"] THEN
      ARITH_TAC))

  let RING_ESYMM_NEWTON_UNIQUE ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) (e:num->A) m.
        FINITE s /\ (!i. i IN s ==> x i IN ring_carrier r) /\
        e 0 = ring_1 r /\
        (!n. 1 <= n /\ n <= m
             ==> e n IN ring_carrier r /\
                 ring_regular r (ring_of_num r n) /\
                 ring_mul r (ring_of_num r n) (e n) =
                 ring_sum r (1..n)
                  (\i. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (i - 1))
                         (ring_mul r (e(n - i))
                            (ring_sum r s (\a. ring_pow r (x a) i)))))
        ==> !n. n <= m ==> e n = ring_esymm r s x n"
   (← do
    pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\i. ring_sum r (s:K->bool) (\a. ring_pow r ((x:K->A) a) i):A",
        ← q r"e:num->A", ← q r"ring_esymm r (s:K->bool) (x:K->A)", ← q r"m:num"]
       RING_NEWTON_RECURSION_UNIQUE) THEN
      REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC [RING_ESYMM_0] THEN
      X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num")) THEN ASM_REWRITE_TAC [] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [RING_ESYMM] THEN
      MATCH_MP_TAC RING_ESYMM_NEWTON THEN ASM_REWRITE_TAC []))

  let RING_ESYMM_EQ_POWER_SUMS ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) (t:L->bool) (y:L->A) m.
        FINITE s /\ FINITE t /\
        (!i. i IN s ==> x i IN ring_carrier r) /\
        (!j. j IN t ==> y j IN ring_carrier r) /\
        (!n. 1 <= n /\ n <= m
             ==> ring_regular r (ring_of_num r n) /\
                 ring_sum r s (\i. ring_pow r (x i) n) =
                 ring_sum r t (\j. ring_pow r (y j) n))
        ==> !n. n <= m ==> ring_esymm r s x n = ring_esymm r t y n"
   (← do
    pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_ESYMM_NEWTON_UNIQUE THEN
      ASM_REWRITE_TAC [RING_ESYMM_0, RING_ESYMM] THEN
      X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN
      ASM_SIMP_TAC [RING_ESYMM_NEWTON] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN
      REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"i:num")) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [] THEN
        MAP_EVERY UNDISCH_TAC [← q r"(i:num) <= n", ← q r"(n:num) <= m"] THEN ARITH_TAC,
        DISCH_THEN (ACCEPT_TAC o CONJUNCT2)]))

  -- @@RETURN BEGIN
  return { RING_ESYMM_UNION, RING_ESYMM_SUM_DELETE, RING_SUM_MUL_ESYMM_DELETE,
           RING_ESYMM_NEWTON_SUC, RING_ESYMM_NEWTON, RING_ESYMM_NEWTON_INV,
           RING_NEWTON_RECURSION_UNIQUE, RING_ESYMM_NEWTON_UNIQUE,
           RING_ESYMM_EQ_POWER_SUMS }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The exponential formula; the elementary symmetric functions, and the      -/
/- product of the 1 - x i, as sums of monomials in the power sums.           -/
/- (symmetric_sums.ml 961-1518)                                              -/
/- ------------------------------------------------------------------------- -/

structure Exponential where
  -- @@FIELDS
  NSUM_WEIGHTED_TERM_LE : thm
  FINITE_WEIGHTED_MULTIPLICITIES : thm
  RING_EXPONENTIAL_SHIFT : thm
  RING_EXPONENTIAL_RECURSION : thm
  RING_EXPONENTIAL_FORMULA : thm
  RING_SUM_WEIGHTED_MULTIPLICITIES : thm
  RING_ESYMM_POWER_SUM_EXPANSION : thm
  RING_PRODUCT_ONE_SUB_POWER_SUM_EXPANSION : thm
  deriving Inhabited

@[nospecialize]
def setupExponential [HolBase] (D : SymmetricSumsDeps) (BEsymm : Esymm) (BNewton : Newton) :
    ExceptT String IO Exponential := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, RING_RULE, .. } := D
  let { ADD_SUB, EQ_TRANS, EVEN, EXTENSION, FACT, FINITE_DELETE, FINITE_FUNSPACE,
        FINITE_NUMSEG, FINITE_SUBSET, FORALL_IN_IMAGE, FUN_EQ_THM, IMP_IMP,
        INSERT_DELETE, IN_DELETE, IN_ELIM_THM, IN_IMAGE, IN_NUMSEG, IN_SING, LE_0,
        LE_EXISTS, LE_REFL, LE_TRANS, MULT_CLAUSES, MULT_EQ_0, NOT_EXISTS_THM,
        NOT_IN_EMPTY, NOT_SUC, NSUM_ADD, NSUM_DELTA, NSUM_EQ, NSUM_EQ_0_IFF_NUMSEG,
        NSUM_POS_BOUND, RING_1, RING_INV, RING_INV_1, RING_INV_MUL, RING_MUL,
        RING_MUL_ASSOC, RING_MUL_LCANCEL, RING_MUL_LID, RING_MUL_LNEG, RING_MUL_LZERO,
        RING_MUL_RINV, RING_NEG, RING_OF_NUM, RING_OF_NUM_0, RING_OF_NUM_1,
        RING_OF_NUM_MUL, RING_OF_NUM_NSUM, RING_POW, RING_POW_NEG, RING_POW_ONE,
        RING_PRODUCT, RING_PRODUCT_CLAUSES, RING_PRODUCT_EQ, RING_PRODUCT_EQ_1,
        RING_SUM, RING_SUM_CLAUSES, RING_SUM_EQ, RING_SUM_EQ_0,
        RING_SUM_EQ_GENERAL_INVERSES, RING_SUM_IMAGE_GEN, RING_SUM_LMUL, RING_SUM_NEG,
        RING_SUM_RMUL, RING_SUM_SING, RING_SUM_SUPERSET, RING_SUM_SWAP,
        RING_UNIT_IMP_REGULAR, SUBSET, SUBSET_NUMSEG, SUC_SUB1, num_CASES, num_WF,
        ring_pow, ring_sub, .. } := D.core1
  let { RING_ESYMM, RING_ESYMM_0, RING_PRODUCT_ONE_ADD_ESYMM, .. } := BEsymm
  let { RING_ESYMM_NEWTON, .. } := BNewton
  -- @@SCOPE END

  let NSUM_WEIGHTED_TERM_LE ← prove
   r"!(w:num->num) N n i.
        nsum (1..N) (\i. i * w i) <= n /\ i IN 1..N ==> w i <= n"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"\i. i * (w:num->num) i", ← q r"n:num", ← q r"1..N"]
            NSUM_POS_BOUND) THEN
      ASM_REWRITE_TAC [FINITE_NUMSEG] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"i:num")) THEN ASM_REWRITE_TAC [] THEN
      UNDISCH_TAC (← q r"i IN 1..N") THEN REWRITE_TAC [IN_NUMSEG] THEN
      DISCH_THEN (MP_TAC o CONJUNCT1) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"d:num") SUBST1_TAC o REWRITE_RULE [LE_EXISTS]) THEN
      ARITH_TAC))

  let FINITE_WEIGHTED_MULTIPLICITIES ← prove
   r"!N n. FINITE {w:num->num | (!i. ~(i IN 1..N) ==> w i = 0) /\
                              nsum (1..N) (\i. i * w i) <= n}"
   (← do
    pure (REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC
       (← q r"{w:num->num | (!i. i IN 1..N ==> w i IN 0..n) /\
                      (!i. ~(i IN 1..N) ==> w i = 0)}") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_FUNSPACE THEN REWRITE_TAC [FINITE_NUMSEG],
        ALL_TAC] THEN
      REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"w:num->num") THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN REWRITE_TAC [IN_NUMSEG, LE_0] THEN
      MATCH_MP_TAC NSUM_WEIGHTED_TERM_LE THEN EXISTS_TAC (← q r"N:num") THEN
      ASM_REWRITE_TAC []))

  let RING_EXPONENTIAL_SHIFT ← prove
   r"!(r:A ring) (f:num->num->A) (q:A) N n i.
        i IN 1..N /\ i <= n /\ n <= N /\ q IN ring_carrier r /\
        (!m. m <= N ==> f i m IN ring_carrier r) /\
        (!m. SUC m <= N
             ==> ring_mul r (ring_of_num r (i * SUC m)) (f i (SUC m)) =
                 ring_mul r q (f i m))
        ==> ring_sum r
             {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                  nsum (1..N) (\j. j * w j) = n}
             (\w. ring_mul r (ring_of_num r (i * w i))
                             (ring_product r (1..N) (\j. f j (w j)))) =
            ring_mul r q
             (ring_sum r
               {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                    nsum (1..N) (\j. j * w j) = n - i}
               (\w. ring_product r (1..N) (\j. f j (w j))))"
   (← do
    pure (REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 (LABEL_TAC "car") (LABEL_TAC "f2")))))) THEN
      wPart rand (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [RING_PRODUCT] THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         (← q r"{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                        nsum (1..N) (\j. j * w j) <= n - i}") THEN
        REWRITE_TAC [FINITE_WEIGHTED_MULTIPLICITIES] THEN
        SIMP_TAC [SUBSET, IN_ELIM_THM, LE_REFL],
        DISCH_THEN (SUBST1_TAC o SYM)] THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_sum r
         {w:num->num | ((!j. ~(j IN 1..N) ==> w j = 0) /\
                        nsum (1..N) (\j. j * w j) = n) /\ ~(w i = 0)}
         (\w. ring_mul r (ring_of_num r (i * w i))
                (ring_product r (1..N) (\j. (f:num->num->A) j (w j))))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN CONJ_TAC THENL
         [GEN_TAC THEN DISCH_THEN (ACCEPT_TAC o CONJUNCT1), ALL_TAC] THEN
        X_GEN_TAC (← q r"w:num->num") THEN
        DISCH_THEN (CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
        REWRITE_TAC [MULT_CLAUSES, RING_OF_NUM_0] THEN
        SIMP_TAC [RING_MUL_LZERO, RING_PRODUCT],
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ_GENERAL_INVERSES THEN
      EXISTS_TAC (← q r"\(w:num->num) j. if j = i then w j - 1 else w j") THEN
      EXISTS_TAC (← q r"\(w:num->num) j. if j = i then w j + 1 else w j") THEN
      REWRITE_TAC [IN_ELIM_THM] THEN CONJ_TAC THENL
       [X_GEN_TAC (← q r"v:num->num") THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
         [X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN
          COND_CASES_TAC THENL [ASM_MESON_TAC [], ASM_SIMP_TAC []],
          SUBGOAL_THEN
           (← q r"(\j. j * (if j = i then (v:num->num) j + 1 else v j)) =
            (\j. j * v j + (if j = i then i else 0))")
          SUBST1_TAC THENL
           [REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"j:num") THEN
            COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN ARITH_TAC,
            ALL_TAC] THEN
          ASM_SIMP_TAC [NSUM_ADD, FINITE_NUMSEG, NSUM_DELTA] THEN
          UNDISCH_TAC (← q r"(i:num) <= n") THEN ARITH_TAC,
          ARITH_TAC,
          REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"j:num") THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC [ADD_SUB]],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"w:num->num") THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN
        COND_CASES_TAC THENL [ASM_MESON_TAC [], ASM_SIMP_TAC []],
        MATCH_MP_TAC (← ARITH_RULE (← q r"(a:num) + i = n ==> a = n - i")) THEN
        SUBGOAL_THEN
         (← q r"nsum (1..N) (\j. j * (if j = i then (w:num->num) j - 1 else w j)) + i =
          nsum (1..N) (\j. j * (if j = i then w j - 1 else w j) +
                           (if j = i then i else 0))")
        SUBST1_TAC THENL
         [ASM_SIMP_TAC [NSUM_ADD, FINITE_NUMSEG, NSUM_DELTA], ALL_TAC] THEN
        FIRST_X_ASSUM (SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC (← q r"j:num") THEN DISCH_TAC THEN
        REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THENL
         [UNDISCH_TAC (← q r"~((w:num->num) i = 0)") THEN
          SPEC_TAC (← q r"(w:num->num) i", ← q r"a:num") THEN INDUCT_TAC THEN
          REWRITE_TAC [SUC_SUB1, NOT_SUC] THEN ARITH_TAC,
          ARITH_TAC],
        REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"j:num") THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
        UNDISCH_TAC (← q r"~((w:num->num) i = 0)") THEN ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"?m. (w:num->num) i = SUC m") (X_CHOOSE_TAC (← q r"m:num")) THENL
       [ASM_MESON_TAC [num_CASES], ALL_TAC] THEN
      SUBGOAL_THEN (← q r"SUC m <= N /\ m <= N") STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC (← ARITH_RULE (← q r"SUC m <= N ==> SUC m <= N /\ m <= N")) THEN
        FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
        TRANS_TAC LE_TRANS (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC NSUM_WEIGHTED_TERM_LE THEN EXISTS_TAC (← q r"N:num") THEN
        ASM_REWRITE_TAC [LE_REFL],
        ALL_TAC] THEN
      ABBREV_TAC
       (← q r"pr = ring_product r ((1..N) DELETE i)
               (\j. (f:num->num->A) j ((w:num->num) j))") THEN
      SUBGOAL_THEN (← q r"(pr:A) IN ring_carrier r") ASSUME_TAC THENL
       [EXPAND_TAC "pr" THEN REWRITE_TAC [RING_PRODUCT], ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"ring_product r (1..N) (\j. (f:num->num->A) j ((w:num->num) j)) =
        ring_mul r (f i (SUC m)) pr /\
        ring_product r (1..N) (\j. f j (if j = i then w j - 1 else w j)) =
        ring_mul r (f i m) pr")
       (CONJUNCTS_THEN SUBST1_TAC)
      THENL
       [CONJ_TAC THENL
         [MP_TAC (← ISPECL [← q r"r:A ring", ← q r"i:num",
                            ← q r"\j. (f:num->num->A) j ((w:num->num) j)",
                            ← q r"(1..N) DELETE i"] (← CONJUNCT2 RING_PRODUCT_CLAUSES)) THEN
          ASM_SIMP_TAC [FINITE_DELETE, FINITE_NUMSEG, IN_DELETE, INSERT_DELETE],
          MP_TAC (← ISPECL [← q r"r:A ring", ← q r"i:num",
                            ← q r"\j. (f:num->num->A) j
                                (if j = i then (w:num->num) j - 1 else w j)",
                            ← q r"(1..N) DELETE i"] (← CONJUNCT2 RING_PRODUCT_CLAUSES)) THEN
          ASM_SIMP_TAC [FINITE_DELETE, FINITE_NUMSEG, IN_DELETE, INSERT_DELETE,
                        SUC_SUB1] THEN
          DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "pr" THEN
          MATCH_MP_TAC RING_PRODUCT_EQ THEN SIMP_TAC [IN_DELETE]],
        ALL_TAC] THEN
      ASM_REWRITE_TAC [] THEN USE_THEN "f2" (MP_TAC o SPEC (← q r"m:num")) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC, DISCH_TAC] THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_mul r (ring_mul r q ((f:num->num->A) i m)) pr") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_MUL_ASSOC THEN ASM_SIMP_TAC [],
        FIRST_X_ASSUM (SUBST1_TAC o SYM o check (is_eq o concl)) THEN
        CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_MUL_ASSOC THEN
        ASM_SIMP_TAC [RING_OF_NUM]]))

  let RING_EXPONENTIAL_RECURSION ← prove
   r"!(r:A ring) (q:num->A) (f:num->num->A) N.
        (!i m. 1 <= i /\ i <= N /\ m <= N ==> f i m IN ring_carrier r) /\
        (!i. 1 <= i /\ i <= N
             ==> q i IN ring_carrier r /\ f i 0 = ring_1 r) /\
        (!i m. 1 <= i /\ i <= N /\ SUC m <= N
               ==> ring_mul r (ring_of_num r (i * SUC m)) (f i (SUC m)) =
                   ring_mul r (q i) (f i m))
        ==> ring_sum r
             {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                  nsum (1..N) (\j. j * w j) = 0}
             (\w. ring_product r (1..N) (\j. f j (w j))) = ring_1 r /\
            !n. 1 <= n /\ n <= N
                ==> ring_mul r (ring_of_num r n)
                     (ring_sum r
                       {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                            nsum (1..N) (\j. j * w j) = n}
                       (\w. ring_product r (1..N) (\j. f j (w j)))) =
                    ring_sum r (1..n)
                     (\i. ring_mul r (q i)
                           (ring_sum r
                             {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                                  nsum (1..N) (\j. j * w j) = n - i}
                             (\w. ring_product r (1..N) (\j. f j (w j)))))"
   (← do
    pure (REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "car")
       (CONJUNCTS_THEN2 (LABEL_TAC "q0") (LABEL_TAC "f2"))) THEN
      SUBGOAL_THEN
       (← q r"!n. FINITE {w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                                 nsum (1..N) (\j. j * w j) = n}")
      ASSUME_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC
         (← q r"{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                        nsum (1..N) (\j. j * w j) <= n}") THEN
        REWRITE_TAC [FINITE_WEIGHTED_MULTIPLICITIES] THEN
        SIMP_TAC [SUBSET, IN_ELIM_THM, LE_REFL],
        ALL_TAC] THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN
         (← q r"{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                        nsum (1..N) (\j. j * w j) = 0} = {(\j. 0)}")
        SUBST1_TAC THENL
         [GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC (← q r"w:num->num") THEN
          REWRITE_TAC [IN_ELIM_THM, IN_SING, NSUM_EQ_0_IFF_NUMSEG, MULT_EQ_0] THEN
          REWRITE_TAC [FUN_EQ_THM, IN_NUMSEG] THEN EQ_TAC THENL
           [STRIP_TAC THEN X_GEN_TAC (← q r"j:num") THEN
            ASM_CASES_TAC (← q r"1 <= j /\ j <= N") THENL
             [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"j:num")) THEN ASM_REWRITE_TAC [] THEN
              UNDISCH_TAC (← q r"1 <= j /\ j <= N") THEN ARITH_TAC,
              ASM_SIMP_TAC []],
            SIMP_TAC []],
          ALL_TAC] THEN
        REWRITE_TAC [RING_SUM_SING, RING_PRODUCT] THEN
        MATCH_MP_TAC RING_PRODUCT_EQ_1 THEN REWRITE_TAC [IN_NUMSEG] THEN
        ASM_SIMP_TAC [],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
      wPart lhand (fun t => do rand (← rand t)) RING_SUM_LMUL THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [RING_OF_NUM, RING_PRODUCT],
        DISCH_THEN (SUBST1_TAC o SYM)] THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_sum r
         {w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                       nsum (1..N) (\j. j * w j) = n}
         (\w. ring_sum r (1..N)
               (\i. ring_mul r (ring_of_num r (i * w i))
                      (ring_product r (1..N) (\j. (f:num->num->A) j (w j)))))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"w:num->num") THEN
        REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
        MP_TAC (← ISPECL
         [← q r"r:A ring", ← q r"\i. ring_of_num r (i * (w:num->num) i):A",
          ← q r"ring_product r (1..N) (\j. (f:num->num->A) j ((w:num->num) j))",
          ← q r"1..N"] RING_SUM_RMUL) THEN
        REWRITE_TAC [FINITE_NUMSEG, RING_OF_NUM, RING_PRODUCT] THEN
        DISCH_THEN SUBST1_TAC THEN
        MP_TAC (← ISPECL [← q r"r:A ring", ← q r"\i. i * (w:num->num) i", ← q r"1..N"]
              RING_OF_NUM_NSUM) THEN
        REWRITE_TAC [FINITE_NUMSEG] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
        ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\(w:num->num) (i:num). ring_mul r (ring_of_num r (i * w i))
            (ring_product r (1..N) (\j. (f:num->num->A) j (w j)))",
        ← q r"{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                       nsum (1..N) (\j. j * w j) = n}",
        ← q r"1..N"] RING_SUM_SWAP) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [FINITE_NUMSEG, RING_MUL, RING_OF_NUM, RING_PRODUCT],
        DISCH_THEN SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_sum r (1..n)
         (\i. ring_sum r
           {w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                         nsum (1..N) (\j. j * w j) = n}
           (\w. ring_mul r (ring_of_num r (i * w i))
                  (ring_product r (1..N) (\j. (f:num->num->A) j (w j)))))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_SUPERSET THEN
        ASM_REWRITE_TAC [SUBSET_NUMSEG, LE_REFL] THEN
        X_GEN_TAC (← q r"i:num") THEN REWRITE_TAC [IN_NUMSEG] THEN STRIP_TAC THEN
        MATCH_MP_TAC RING_SUM_EQ_0 THEN X_GEN_TAC (← q r"w:num->num") THEN
        REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
        SUBGOAL_THEN (← q r"(w:num->num) i = 0") SUBST1_TAC THENL
         [MP_TAC (← ISPECL [← q r"\j. j * (w:num->num) j", ← q r"n:num", ← q r"1..N"]
                NSUM_POS_BOUND) THEN
          ASM_REWRITE_TAC [FINITE_NUMSEG, LE_REFL] THEN
          DISCH_THEN (MP_TAC o SPEC (← q r"i:num")) THEN
          ASM_REWRITE_TAC [IN_NUMSEG] THEN
          UNDISCH_TAC (← q r"~(1 <= i /\ i <= n)") THEN ASM_REWRITE_TAC [] THEN
          SPEC_TAC (← q r"(w:num->num) i", ← q r"a:num") THEN INDUCT_TAC THEN
          REWRITE_TAC [] THEN ARITH_TAC,
          REWRITE_TAC [MULT_CLAUSES, RING_OF_NUM_0] THEN
          SIMP_TAC [RING_MUL_LZERO, RING_PRODUCT]],
        ALL_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN
      DISCH_THEN (STRIP_ASSUME_TAC o REWRITE_RULE [IN_NUMSEG]) THEN
      REWRITE_TAC [] THEN
      SUBGOAL_THEN (← q r"(i:num) <= N") ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [← q r"(i:num) <= n", ← q r"(n:num) <= N"] THEN ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC RING_EXPONENTIAL_SHIFT THEN
      ASM_REWRITE_TAC [IN_NUMSEG] THEN REPEAT CONJ_TAC THENL
       [ASM_SMT_TAC [],
        X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN
        USE_THEN "car" MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
        X_GEN_TAC (← q r"m:num") THEN DISCH_TAC THEN
        USE_THEN "f2" MATCH_MP_TAC THEN ASM_REWRITE_TAC []]))

  let RING_EXPONENTIAL_FORMULA ← prove
   r"!(r:A ring) (q:num->A) (e:num->A) N.
        (!i. 1 <= i /\ i <= N
             ==> q i IN ring_carrier r /\ ring_unit r (ring_of_num r i)) /\
        e 0 = ring_1 r /\
        (!n. 1 <= n /\ n <= N
             ==> e n IN ring_carrier r /\
                 ring_mul r (ring_of_num r n) (e n) =
                 ring_sum r (1..n) (\i. ring_mul r (q i) (e (n - i))))
        ==> !n. n <= N
                ==> e n =
                    ring_sum r
                     {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                          nsum (1..N) (\j. j * w j) = n}
                     (\w. ring_product r (1..N)
                           (\j. ring_mul r
                                 (ring_pow r
                                   (ring_mul r (ring_inv r (ring_of_num r j))
                                               (q j))
                                   (w j))
                                 (ring_inv r (ring_of_num r (FACT (w j))))))"
   (← do
    pure (REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "qu")
       (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec"))) THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring", ← q r"q:num->A",
        ← q r"\j m. ring_mul r
                (ring_pow r (ring_mul r (ring_inv r (ring_of_num r j))
                                        ((q:num->A) j)) m)
                (ring_inv r (ring_of_num r (FACT m))):A",
        ← q r"N:num"] RING_EXPONENTIAL_RECURSION) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_MUL THEN
          ASM_SIMP_TAC [RING_POW, RING_MUL, RING_INV, RING_OF_NUM],
          REPEAT STRIP_TAC THENL
           [ASM_SIMP_TAC [],
            REWRITE_TAC [ring_pow, FACT, RING_OF_NUM_1, RING_INV_1] THEN
            SIMP_TAC [RING_MUL_LID, RING_1]],
          MAP_EVERY X_GEN_TAC [← q r"i:num", ← q r"m:num"] THEN STRIP_TAC THEN
          REWRITE_TAC [FACT, ring_pow, RING_OF_NUM_MUL] THEN
          SIMP_TAC [RING_INV_MUL, RING_OF_NUM] THEN
          SUBGOAL_THEN
           (← q r"ring_mul r (ring_of_num r i) (ring_inv r (ring_of_num r i)):A =
            ring_1 r /\
            ring_mul r (ring_of_num r (SUC m))
                       (ring_inv r (ring_of_num r (SUC m))):A = ring_1 r")
          MP_TAC THENL
           [CONJ_TAC THEN MATCH_MP_TAC RING_MUL_RINV THENL
             [USE_THEN "qu" (MP_TAC o SPEC (← q r"i:num")),
              USE_THEN "qu" (MP_TAC o SPEC (← q r"SUC m"))] THEN
            (ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ARITH_TAC, SIMP_TAC []]),
            ALL_TAC] THEN
          MATCH_MP_TAC (← RING_RULE
           (← q r"ring_mul (r:A ring) a a' = ring_1 r /\ ring_mul r b b' = ring_1 r
            ==> ring_mul r (ring_mul r a b)
                    (ring_mul r (ring_mul r (ring_mul r a' q) u)
                                (ring_mul r b' v)) =
                ring_mul r q (ring_mul r u v)")) THEN
          ASM_SIMP_TAC [RING_OF_NUM, RING_INV, RING_POW, RING_MUL]],
        ALL_TAC] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "grec")) THEN
      MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_THEN (LABEL_TAC "ih") THEN DISCH_TAC THEN
      ASM_CASES_TAC (← q r"n = 0") THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      SUBGOAL_THEN (← q r"1 <= n") ASSUME_TAC THENL
       [UNDISCH_TAC (← q r"~(n = 0)") THEN ARITH_TAC, ALL_TAC] THEN
      REMOVE_THEN "rec" (MP_TAC o SPEC (← q r"n:num")) THEN
      REMOVE_THEN "grec" (MP_TAC o SPEC (← q r"n:num")) THEN
      REMOVE_THEN "qu" (MP_TAC o SPEC (← q r"n:num")) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (ASSUME_TAC o MATCH_MP RING_UNIT_IMP_REGULAR o CONJUNCT2) THEN
      DISCH_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_MUL_LCANCEL THEN
      MAP_EVERY EXISTS_TAC [← q r"r:A ring", ← q r"ring_of_num r n:A"] THEN
      ASM_REWRITE_TAC [RING_SUM] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN
      DISCH_THEN (STRIP_ASSUME_TAC o REWRITE_RULE [IN_NUMSEG]) THEN
      REWRITE_TAC [] THEN AP_TERM_TAC THEN
      REMOVE_THEN "ih" (MATCH_MP_TAC o REWRITE_RULE [IMP_IMP]) THEN
      MAP_EVERY UNDISCH_TAC [← q r"1 <= i", ← q r"(i:num) <= n", ← q r"(n:num) <= N"] THEN
      ARITH_TAC))

  -- The elementary symmetric functions, and the product of the 1 - x i, as
  -- sums of monomials in the power sums.

  let RING_SUM_WEIGHTED_MULTIPLICITIES ← prove
   r"!(r:A ring) (f:(num->num)->A) N M.
        ring_sum r {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                        nsum (1..N) (\j. j * w j) <= M} f =
        ring_sum r (0..M)
         (\n. ring_sum r {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                              nsum (1..N) (\j. j * w j) = n} f)"
   (← do
    pure (REPEAT GEN_TAC THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring", ← q r"\w:num->num. nsum (1..N) (\j. j * w j)",
        ← q r"f:(num->num)->A",
        ← q r"{w:num->num | (!j. ~(j IN 1..N) ==> w j = 0) /\
                       nsum (1..N) (\j. j * w j) <= M}"] RING_SUM_IMAGE_GEN) THEN
      REWRITE_TAC [FINITE_WEIGHTED_MULTIPLICITIES] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN
      TRANS_TAC EQ_TRANS
       (← q r"ring_sum r (0..M)
         (\n. ring_sum r
               {w:num->num | w IN {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                                       nsum (1..N) (\j. j * w j) <= M} /\
                             nsum (1..N) (\j. j * w j) = n}
               (f:(num->num)->A))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"n:num") THEN
        DISCH_THEN (STRIP_ASSUME_TAC o REWRITE_RULE [IN_NUMSEG]) THEN
        REWRITE_TAC [] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC (← q r"w:num->num") THEN
        REWRITE_TAC [IN_ELIM_THM] THEN
        ASM_CASES_TAC (← q r"nsum (1..N) (\j. j * (w:num->num) j) = n") THEN
        ASM_REWRITE_TAC [],
        MATCH_MP_TAC RING_SUM_SUPERSET THEN CONJ_TAC THENL
         [GEN_REWRITE_TAC I [SUBSET] THEN
          REWRITE_TAC [FORALL_IN_IMAGE, IN_ELIM_THM, IN_NUMSEG, LE_0] THEN
          SIMP_TAC [],
          X_GEN_TAC (← q r"n:num") THEN
          DISCH_THEN (CONJUNCTS_THEN2
           (STRIP_ASSUME_TAC o REWRITE_RULE [IN_NUMSEG])
           (ASSUME_TAC o REWRITE_RULE [IN_IMAGE, IN_ELIM_THM,
                                       NOT_EXISTS_THM])) THEN
          REWRITE_TAC [] THEN
          MATCH_MP_TAC (← SMT [RING_SUM_CLAUSES]
           (← q r"!(r:A ring) (f:(num->num)->A) u.
                u = {} ==> ring_sum r u f = ring_0 r")) THEN
          REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY] THEN
          X_GEN_TAC (← q r"w:num->num") THEN STRIP_TAC THEN
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"w:num->num") o
                         check (is_forall o concl)) THEN
          ASM_REWRITE_TAC []]]))

  let RING_ESYMM_POWER_SUM_EXPANSION ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A) N.
        FINITE s /\ (!a. a IN s ==> x a IN ring_carrier r) /\
        (!i. 1 <= i /\ i <= N ==> ring_unit r (ring_of_num r i))
        ==> !n. n <= N
                ==> ring_esymm r s x n =
                    ring_sum r
                     {w | (!j. ~(j IN 1..N) ==> w j = 0) /\
                          nsum (1..N) (\j. j * w j) = n}
                     (\w. ring_product r (1..N)
                           (\j. ring_mul r
                                 (ring_pow r
                                   (ring_mul r (ring_inv r (ring_of_num r j))
                                     (ring_mul r
                                       (ring_pow r (ring_neg r (ring_1 r))
                                                   (j - 1))
                                       (ring_sum r s
                                         (\a. ring_pow r (x a) j))))
                                   (w j))
                                 (ring_inv r (ring_of_num r (FACT (w j))))))"
   (← do
    pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\j. ring_mul r (ring_pow r (ring_neg r (ring_1 r)) (j - 1))
               (ring_sum r (s:K->bool) (\a. ring_pow r ((x:K->A) a) j)):A",
        ← q r"ring_esymm r (s:K->bool) (x:K->A)", ← q r"N:num"]
       RING_EXPONENTIAL_FORMULA) THEN
      REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC [RING_ESYMM_0, RING_ESYMM, RING_MUL, RING_POW, RING_NEG,
                    RING_1, RING_SUM] THEN
      X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
      ASM_SIMP_TAC [RING_ESYMM_NEWTON] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN DISCH_TAC THEN
      REWRITE_TAC [] THEN
      MATCH_MP_TAC (← RING_RULE
       (← q r"ring_mul (r:A ring) u (ring_mul r v w) =
        ring_mul r (ring_mul r u w) v")) THEN
      SIMP_TAC [RING_POW, RING_NEG, RING_1, RING_ESYMM, RING_SUM]))

  let RING_PRODUCT_ONE_SUB_POWER_SUM_EXPANSION ← prove
   r"!(r:A ring) (s:K->bool) (x:K->A).
        FINITE s /\ (!a. a IN s ==> x a IN ring_carrier r) /\
        (!i. 1 <= i /\ i <= CARD s ==> ring_unit r (ring_of_num r i))
        ==> ring_product r s (\a. ring_sub r (ring_1 r) (x a)) =
            ring_sum r
             {w | (!j. ~(j IN 1..CARD s) ==> w j = 0) /\
                  nsum (1..CARD s) (\j. j * w j) <= CARD s}
             (\w. ring_product r (1..CARD s)
                   (\j. ring_mul r
                         (ring_pow r
                           (ring_mul r (ring_inv r (ring_of_num r j))
                             (ring_neg r
                               (ring_sum r s (\a. ring_pow r (x a) j))))
                           (w j))
                         (ring_inv r (ring_of_num r (FACT (w j))))))"
   (← do
    -- `let lemma = prove (...) in tactic`: the lemma first, then the tactic
    let lemma ← prove
     r"!(r:A ring) (s:K->bool) (x:K->A) k.
          FINITE s /\ (!a. a IN s ==> x a IN ring_carrier r)
          ==> ring_mul r (ring_pow r (ring_neg r (ring_1 r)) k)
                (ring_sum r s (\a. ring_pow r (ring_neg r (x a)) (SUC k))) =
              ring_neg r (ring_sum r s (\a. ring_pow r (x a) (SUC k)))"
     (← do
      pure (REPEAT STRIP_TAC THEN
        SUBGOAL_THEN
         (← q r"ring_sum r s (\a:K. ring_pow r (ring_neg r (x a)) (SUC k)):A =
          ring_sum r s (\a. if EVEN(SUC k) then ring_pow r (x a) (SUC k)
                            else ring_neg r (ring_pow r (x a) (SUC k)))")
        SUBST1_TAC THENL
         [MATCH_MP_TAC RING_SUM_EQ THEN ASM_SIMP_TAC [RING_POW_NEG], ALL_TAC] THEN
        SIMP_TAC [RING_POW_NEG, RING_1, RING_POW_ONE] THEN
        REWRITE_TAC [EVEN] THEN ASM_CASES_TAC (← q r"EVEN k") THEN ASM_REWRITE_TAC [] THENL
         [ASM_SIMP_TAC [RING_SUM_NEG, RING_POW, RING_MUL_LID, RING_NEG, RING_SUM],
          ASM_SIMP_TAC [RING_MUL_LNEG, RING_MUL_LID, RING_1, RING_SUM]]))
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [ring_sub] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"\a. ring_neg r ((x:K->A) a):A"]
            RING_PRODUCT_ONE_ADD_ESYMM) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [RING_NEG], DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC [RING_SUM_WEIGHTED_MULTIPLICITIES] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"n:num") THEN
      DISCH_THEN (MP_TAC o CONJUNCT2 o REWRITE_RULE [IN_NUMSEG]) THEN
      REWRITE_TAC [] THEN SPEC_TAC (← q r"n:num", ← q r"n:num") THEN
      MP_TAC (← ISPECL
       [← q r"r:A ring",
        ← q r"\j. ring_neg r
              (ring_sum r (s:K->bool) (\a. ring_pow r ((x:K->A) a) j)):A",
        ← q r"ring_esymm r (s:K->bool) (\a. ring_neg r ((x:K->A) a))",
        ← q r"CARD(s:K->bool)"] RING_EXPONENTIAL_FORMULA) THEN
      REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC [RING_ESYMM_0, RING_ESYMM, RING_NEG, RING_SUM] THEN
      X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"\a. ring_neg r ((x:K->A) a):A",
                        ← q r"n:num"] RING_ESYMM_NEWTON) THEN
      REWRITE_TAC [] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC [RING_NEG], DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC (← q r"i:num") THEN
      DISCH_THEN (STRIP_ASSUME_TAC o REWRITE_RULE [IN_NUMSEG]) THEN
      REWRITE_TAC [] THEN
      DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN (← q r"k:num") SUBST_ALL_TAC)
       (← SPEC (← q r"i:num") num_CASES)
      THENL [UNDISCH_TAC (← q r"1 <= 0") THEN ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [SUC_SUB1] THEN
      MP_TAC (← ISPECL [← q r"r:A ring", ← q r"s:K->bool", ← q r"x:K->A", ← q r"k:num"] lemma) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
      MATCH_MP_TAC (← RING_RULE
       (← q r"ring_mul (r:A ring) u (ring_mul r v w) =
        ring_mul r (ring_mul r u w) v")) THEN
      ASM_SIMP_TAC [RING_POW, RING_NEG, RING_1, RING_ESYMM, RING_SUM]))

  -- @@RETURN BEGIN
  return { NSUM_WEIGHTED_TERM_LE, FINITE_WEIGHTED_MULTIPLICITIES, RING_EXPONENTIAL_SHIFT,
           RING_EXPONENTIAL_RECURSION, RING_EXPONENTIAL_FORMULA,
           RING_SUM_WEIGHTED_MULTIPLICITIES, RING_ESYMM_POWER_SUM_EXPANSION,
           RING_PRODUCT_ONE_SUB_POWER_SUM_EXPANSION }
  -- @@RETURN END

end HolLibrary.SymmetricSums

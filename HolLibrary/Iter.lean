/- ========================================================================= -/
/- Iterated application of a function, ITER n f x = f^n(x).                   -/
/- ========================================================================= -/
/- File: HolLibrary/Iter.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Library/iter.ml`, by hand, in file order, in
  the style of HolLibrary/Products.lean (see there and HolMath/Base.lean for
  the conventions).  iter.ml has no `needs`: it runs on the core library.
  The whole file is one bundle (a `structure`) built by a `setup` function;
  SessionLibrary/Iter.lean builds it and exports every name under its HOL
  Light name.

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left.  The `do` macro of HolCore/OcamlOrder.lean
  (HolLight.Syntax) binds each statement's `(← ...)` actions in that order,
  so quotations and rules (MESON, ARITH_RULE, ...) run as in HOL Light;
  where a rule is bound by a `let` before the proof, it is bound in OCaml's
  order.
-/

import HolMath

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolLibrary.Iter

/- ------------------------------------------------------------------------- -/
/- What iter.ml uses from the core library (supplied by Session).            -/
/- ------------------------------------------------------------------------- -/

/-- Theorems iter.ml uses from the core library. -/
structure CoreThms1 where
  (ADD ADD_AC ADD_CLAUSES ADD_SYM
   CARD_IMAGE_EQ_INJ CARD_IMAGE_INJ CARD_NUMSEG
   CARD_NUMSEG_LE CARD_SUBSET DIVIDES_LE EQ_TRANS FINITE_FUNSPACE
   FINITE_NUMSEG FINITE_NUMSEG_LE FORALL_IN_IMAGE FUN_EQ_THM
   IMP_CONJ_ALT IN_ELIM_THM IN_NUMSEG I_THM LEFT_IMP_EXISTS_THM
   LE_1 LE_MULT_LCANCEL LE_REFL LE_TRANS LT_NZ
   MONO_EXISTS MULT MULT_CLAUSES MULT_EQ_0
   NOT_FORALL_THM NOT_IMP NOT_LT RESTRICTION
   RIGHT_FORALL_IMP_THM SUBSET SUB_0 SUB_REFL WLOG_LT num_WF num_WOP o_THM : thm)
  deriving Inhabited

/-- What iter.ml uses from Session besides theorems. -/
structure IterDeps where
  -- definitions and the number conversion
  define : String → ExceptT String IO thm
  num_CONV : ioconv
  -- decision procedures and tactics
  ARITH_RULE : term → ExceptT String IO thm
  ASM_ARITH_TAC : tactic
  ASM_MESON_TAC : List thm → tactic
  ASM_SIMP_TAC : List thm → tactic
  INDUCT_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  NUMBER_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
  ARITH_TAC : tactic
  core1 : CoreThms1

/- ------------------------------------------------------------------------- -/
/- The whole file is one bundle.  (iter.ml 1-215)                            -/
/- ------------------------------------------------------------------------- -/

structure Iter where
  -- @@FIELDS
  ITER : thm
  ITER_POINTLESS : thm
  ITER_ALT : thm
  ITER_ALT_POINTLESS : thm
  ITER_1 : thm
  ITER_ADD : thm
  ITER_ADD_POINTLESS : thm
  ITER_MUL : thm
  ITER_FIXPOINT : thm
  ITER_INTERTWINE_INVARIANT : thm
  ORDER_EXISTENCE_GEN : thm
  ORDER_EXISTENCE_ITER : thm
  ORDER_EXISTENCE_CARD : thm
  ORDER_EXISTENCE_FINITE : thm
  ITER_IDEMPOTENT_POWER : thm
  ITER_COMPOSE_RIGHT : thm
  deriving Inhabited

@[nospecialize]
def setupIter [HolBase] (D : IterDeps) :
    ExceptT String IO Iter := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_SIMP_TAC, INDUCT_TAC,
        MESON, MESON_TAC, NUMBER_RULE, SET_TAC, TAUT, define, num_CONV, .. } := D
  let { ADD, ADD_AC, ADD_CLAUSES, ADD_SYM, CARD_IMAGE_EQ_INJ, CARD_IMAGE_INJ,
        CARD_NUMSEG, CARD_NUMSEG_LE, CARD_SUBSET, DIVIDES_LE, EQ_TRANS,
        FINITE_FUNSPACE, FINITE_NUMSEG, FINITE_NUMSEG_LE, FORALL_IN_IMAGE, FUN_EQ_THM,
        IMP_CONJ_ALT, IN_ELIM_THM, IN_NUMSEG, I_THM, LEFT_IMP_EXISTS_THM, LE_1,
        LE_MULT_LCANCEL, LE_REFL, LE_TRANS, LT_NZ, MONO_EXISTS, MULT, MULT_CLAUSES,
        MULT_EQ_0, NOT_FORALL_THM, NOT_IMP, NOT_LT, RESTRICTION, RIGHT_FORALL_IMP_THM,
        SUBSET, SUB_0, SUB_REFL, WLOG_LT, num_WF, num_WOP, o_THM, .. } := D.core1
  -- @@SCOPE END

  let ITER ← define
   r"(!f. ITER 0 f x = x) /\
    (!f n. ITER (SUC n) f x = f (ITER n f x))"

  let ITER_POINTLESS ← prove
   r"(!f. ITER 0 f = I) /\
     (!f n. ITER (SUC n) f = f o ITER n f)"
   (REWRITE_TAC [FUN_EQ_THM, I_THM, o_THM, ITER])

  let ITER_ALT ← prove
   r"(!f x. ITER 0 f x = x) /\
     (!f n x. ITER (SUC n) f x = ITER n f (f x))"
   (REWRITE_TAC [ITER] THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [ITER])

  let ITER_ALT_POINTLESS ← prove
   r"(!f. ITER 0 f = I) /\
     (!f n. ITER (SUC n) f = ITER n f o f)"
   (REWRITE_TAC [FUN_EQ_THM, I_THM, o_THM, ITER_ALT])

  let ITER_1 ← prove
   r"!f x. ITER 1 f x = f x"
   (REWRITE_TAC [← ExceptT.mk (num_CONV (← q "1")), ITER])

  let ITER_ADD ← prove
   r"!f n m x. ITER n f (ITER m f x) = ITER (n + m) f x"
   (GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC [ITER, ADD])

  let ITER_ADD_POINTLESS ← prove
   r"!m n. ITER (m + n) f = ITER m f o ITER n f"
   (REWRITE_TAC [FUN_EQ_THM, o_THM, ITER_ADD])

  let ITER_MUL ← prove
   r"!f n m x. ITER n (ITER m f) x = ITER (n * m) f x"
   (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [ITER, MULT, ITER_ADD, ADD_AC])

  let ITER_FIXPOINT ← prove
   r"!f n x. f x = x ==> ITER n f x = x"
   (GEN_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC [ITER_ALT])

  let ITER_INTERTWINE_INVARIANT ← prove
   r"!s (f:B->C) h k.
        (!x. x IN s ==> h x IN s) /\ (!x. x IN s ==> f(h x) = k(f x))
        ==> !n x. x IN s
                  ==> ITER n h x IN s /\ f(ITER n h x) = ITER n k (f x)"
   (REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC [ITER])

  /- --------------------------------------------------------------------- -/
  /- Existence of "order" or "characteristic" in a general setting.        -/
  /- --------------------------------------------------------------------- -/

  let ORDER_EXISTENCE_GEN ← prove
   r"!P f:num->A.
          P(f 0) /\ (!m n. P(f m) /\ ~(m = 0) ==> (P(f(m + n)) <=> P(f n)))
          ==> ?d. !n. P(f n) <=> d divides n"
   (← do
    pure (REPEAT STRIP_TAC THEN
    ASM_CASES_TAC (← q r"!n. ~(n = 0) ==> ~P(f n:A)") THENL
     [EXISTS_TAC (← q "0") THEN REWRITE_TAC [(← NUMBER_RULE (← q r"0 divides n <=> n = 0"))] THEN
      ASM_MESON_TAC [],
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [NOT_FORALL_THM])] THEN
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC (← q "d:num") THEN REWRITE_TAC [NOT_IMP] THEN
    REWRITE_TAC [← GSYM IMP_CONJ_ALT] THEN STRIP_TAC THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q "n:num") THEN DISCH_TAC THEN
    ASM_CASES_TAC (← q "n = 0") THENL
     [ASM_MESON_TAC [(← NUMBER_RULE (← q r"n divides 0"))], ALL_TAC] THEN
    ASM_CASES_TAC (← q "d <= n:num") THENL
     [ALL_TAC, ASM_MESON_TAC [NOT_LT, DIVIDES_LE]] THEN
    SUBGOAL_THEN (← q "n:num = (n - d) + d") SUBST1_TAC THENL
     [ASM_ARITH_TAC, ABBREV_TAC (← q "m:num = n - d")] THEN
    REWRITE_TAC [(← NUMBER_RULE (← q r"(d:num) divides m + d <=> d divides m"))] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q "m:num")) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC, ASM_MESON_TAC [ADD_SYM]]))

  let ORDER_EXISTENCE_ITER ← prove
   r"!R f z:A.
          R z z /\
          (!x y. R x y ==> R y x) /\
          (!x y z. R x y /\ R y z ==> R x z) /\
          (!x y. R x y ==> R (f x) (f y))
          ==> ?d. !n. R (ITER n f z) z <=> d divides n"
   (← do
    pure (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\x. (R:A->A->bool) x z",
                   ← q r"\n. ITER n f (z:A)"] ORDER_EXISTENCE_GEN) THEN
    ASM_REWRITE_TAC [ITER] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN X_GEN_TAC (← q "m:num") THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC [ADD_SYM] THEN REWRITE_TAC [← GSYM ITER_ADD] THEN
    MP_TAC (← MESON []
      (← q r"!a b:num->A. (!x y. R x y ==> R y x) /\
            (!x y z. R x y /\ R y z ==> R x z) /\
            (!n. R (a n) (b n))
            ==> (!n. R (a n) z <=> R (b n) z)")) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC [ITER] THEN
    ASM_MESON_TAC []))

  let ORDER_EXISTENCE_CARD ← prove
   r"!R f z:A k.
       FINITE { R(ITER n f z) | n IN (:num)} /\
       CARD { R(ITER n f z) | n IN (:num)} <= k /\
       R z z /\
       (!x y. R x y ==> R y x) /\
       (!x y z. R x y /\ R y z ==> R x z) /\
       (!x y. R (f x) (f y) <=> R x y)
       ==> ?d. 0 < d /\ d <= k /\ !n. R (ITER n f z) z <=> d divides n"
   (← do
    pure (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"?m. 0 < m /\ m <= k /\ (R:A->A->bool) (ITER m f z) z")
    STRIP_ASSUME_TAC THENL
      [MP_TAC (← ISPECL [← q r"\n. (R:A->A->bool) (ITER n f z)", ← q r"0..k"]
        CARD_IMAGE_EQ_INJ) THEN
       REWRITE_TAC [FINITE_NUMSEG, CARD_NUMSEG, SUB_0] THEN
       MATCH_MP_TAC (← TAUT (← q r"~p /\ (~q ==> r) ==> (p <=> q) ==> r")) THEN
       CONJ_TAC THENL
        [FIRST_X_ASSUM (MATCH_MP_TAC o MATCH_MP (← ARITH_RULE
      (← q r"c <= k ==> s <= c ==> ~(s = k + 1)"))) THEN
         MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC [] THEN ASM SET_TAC [],
         REWRITE_TAC [NOT_FORALL_THM, NOT_IMP, LEFT_IMP_EXISTS_THM] THEN
         MATCH_MP_TAC WLOG_LT THEN REWRITE_TAC [] THEN
         CONJ_TAC THENL [MESON_TAC [], ALL_TAC] THEN
         MAP_EVERY X_GEN_TAC [← q "p:num", ← q "q:num"] THEN
         REWRITE_TAC [IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
         EXISTS_TAC (← q "q - p:num") THEN
         REPEAT (CONJ_TAC THENL [ASM_ARITH_TAC, ALL_TAC]) THEN
         SUBGOAL_THEN
          (← q r"!d. d <= p
               ==> (R:A->A->bool) (ITER (p - d) f z) (ITER (q - d) f z)")
         MP_TAC THENL
          [INDUCT_TAC THEN ASM_REWRITE_TAC [SUB_0] THENL
            [SPEC_TAC (← q "q:num", ← q "q:num") THEN INDUCT_TAC THEN
             ASM_REWRITE_TAC [ITER],
             DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o check (is_imp ∘ concl)) THEN
             ANTS_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
             SUBGOAL_THEN (← q r"q - d = SUC(q - SUC d) /\ p - d = SUC(p - SUC d)")
              (fun th => REWRITE_TAC [th]) THENL [ASM_ARITH_TAC, ALL_TAC] THEN
             ASM_REWRITE_TAC [ITER]],
           DISCH_THEN (MP_TAC o SPEC (← q "p:num")) THEN
           REWRITE_TAC [LE_REFL, SUB_REFL, ITER] THEN ASM_MESON_TAC []]],
       MP_TAC (← ISPECL [← q r"R:A->A->bool", ← q r"f:A->A", ← q r"z:A"] ORDER_EXISTENCE_ITER) THEN
       ASM_REWRITE_TAC [] THEN MATCH_MP_TAC MONO_EXISTS THEN
       X_GEN_TAC (← q "d:num") THEN ASM_CASES_TAC (← q "d = 0") THEN ASM_SIMP_TAC [] THEN
       DISCH_THEN (MP_TAC o SPEC (← q "m:num")) THEN
       ASM_SIMP_TAC [LE_1, (← NUMBER_RULE (← q r"!n. 0 divides n <=> n = 0"))] THEN
       DISCH_THEN (MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC]))

  let ORDER_EXISTENCE_FINITE ← prove
   r"!R f z:A.
       FINITE { R(ITER n f z) | n IN (:num)} /\
       R z z /\
       (!x y. R x y ==> R y x) /\
       (!x y z. R x y /\ R y z ==> R x z) /\
       (!x y. R (f x) (f y) <=> R x y)
       ==> ?d. 0 < d /\ !n. R (ITER n f z) z <=> d divides n"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"R:A->A->bool", ← q r"f:A->A", ← q r"z:A",
     ← q r"CARD {(R:A->A->bool)(ITER n f z) | n IN (:num)}"]
     ORDER_EXISTENCE_CARD) THEN ASM_REWRITE_TAC [LE_REFL] THEN MESON_TAC [])

  /- --------------------------------------------------------------------- -/
  /- Iterates of a map of a finite set into itself (some iterate is         -/
  /- idempotent), and of composition on the right.  (iter.ml 166-266)       -/
  /- --------------------------------------------------------------------- -/

  let ITER_IDEMPOTENT_POWER ← prove
   r"!(f:A->A) s.
        FINITE s /\ (!x. x IN s ==> f x IN s)
        ==> ?c. 0 < c /\ !x. x IN s ==> ITER c f (ITER c f x) = ITER c f x"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"!n x. x IN s ==> ITER n (f:A->A) x IN s") ASSUME_TAC THENL
       [INDUCT_TAC THEN ASM_SIMP_TAC [ITER], ALL_TAC] THEN
      ABBREV_TAC
       (← q r"fs = {gf:A->A | (!x. x IN s ==> gf x IN s) /\ (!x. ~(x IN s) ==> gf x
           = ARB)}") THEN
      SUBGOAL_THEN (← q r"FINITE(fs:(A->A)->bool)") ASSUME_TAC THENL
       [EXPAND_TAC "fs" THEN MATCH_MP_TAC FINITE_FUNSPACE THEN ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"?a b. a < b /\ !x. x IN s ==> ITER a (f:A->A) x = ITER b f x")
      STRIP_ASSUME_TAC THENL
       [MATCH_MP_TAC (← TAUT (← q r"(~p ==> F) ==> p")) THEN DISCH_TAC THEN
        MP_TAC (← ISPECL [← q r"\n. RESTRICTION s (ITER n (f:A->A))",
                       ← q r"{n:num | n <= CARD(fs:(A->A)->bool)}"] CARD_IMAGE_INJ) THEN
        ANTS_TAC THENL
         [REWRITE_TAC [IN_ELIM_THM, FINITE_NUMSEG_LE] THEN
          MATCH_MP_TAC WLOG_LT THEN REWRITE_TAC [] THEN
          CONJ_TAC THENL [MESON_TAC [], ALL_TAC] THEN
          MAP_EVERY X_GEN_TAC [← q "a:num", ← q "b:num"] THEN REPEAT STRIP_TAC THEN
          FIRST_X_ASSUM (MP_TAC o check (is_neg o concl)) THEN
          MATCH_MP_TAC (← TAUT (← q r"p ==> ~p ==> q")) THEN
          MAP_EVERY EXISTS_TAC [← q "a:num", ← q "b:num"] THEN ASM_REWRITE_TAC [] THEN
          X_GEN_TAC (← q "x:A") THEN DISCH_TAC THEN
          FIRST_X_ASSUM (MP_TAC o C AP_THM (← q "x:A") o check (is_eq o concl)) THEN
          ASM_REWRITE_TAC [RESTRICTION],
          REWRITE_TAC [CARD_NUMSEG_LE] THEN DISCH_TAC THEN
          MP_TAC (← ISPECL [← q r"IMAGE (\n. RESTRICTION s (ITER n (f:A->A)))
                           {n:num | n <= CARD(fs:(A->A)->bool)}",
                         ← q r"fs:(A->A)->bool"] CARD_SUBSET) THEN
          ASM_REWRITE_TAC [NOT_IMP] THEN CONJ_TAC THENL
           [EXPAND_TAC "fs" THEN
            REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM, RESTRICTION] THEN
            ASM_SIMP_TAC [],
            ARITH_TAC]],
        ALL_TAC] THEN
      ABBREV_TAC (← q r"d = b - a:num") THEN
      SUBGOAL_THEN (← q r"0 < d") ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [← q r"b - a:num = d", ← q r"a < b:num"] THEN ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!j x. a <= j /\ x IN s ==> ITER (d + j) (f:A->A) x = ITER j f x")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (← q r"ITER ((j - a) + b) (f:A->A) x") THEN
        CONJ_TAC THENL
         [AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
          MAP_EVERY UNDISCH_TAC [← q r"a <= j:num", ← q r"b - a:num = d", ← q r"a < b:num"] THEN
          ARITH_TAC,
          ALL_TAC] THEN
        REWRITE_TAC [← GSYM ITER_ADD] THEN
        FIRST_ASSUM (((fun th => tactic_of do
            pure (REWRITE_TAC [← GSYM (← MATCH_MP th (← ASSUME (← q r"(x:A) IN s")))])) :
            thm → tactic) o check (fun th =>
          ((do
            let (x, b) ← dest_forall (concl th)
            let (n, _) ← dest_var x
            if n != "x" then return false
            let (_, c) ← dest_imp b
            if !(is_eq c) then return false
            return can (find_term (fun t => match dest_const t with
                                            | .ok (n, _) => n == "ITER"
                                            | .error _ => false)) (concl th)) :
            Except String Bool).toOption.getD false)) THEN
        REWRITE_TAC [ITER_ADD] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        UNDISCH_TAC (← q r"a <= j:num") THEN ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!k j x. a <= j /\ x IN s ==> ITER (k * d + j) (f:A->A) x = ITER j f x")
      ASSUME_TAC THENL
       [INDUCT_TAC THEN REWRITE_TAC [MULT_CLAUSES, ADD_CLAUSES] THEN
        REPEAT STRIP_TAC THEN
        SUBGOAL_THEN (← q r"(k * d + d) + j = d + (k * d + j):num") SUBST1_TAC THENL
         [ARITH_TAC, ALL_TAC] THEN
        ONCE_REWRITE_TAC [← GSYM ITER_ADD] THEN
        FIRST_X_ASSUM (fun th => tactic_of do
          pure (REWRITE_TAC [← MATCH_MP th
            (← CONJ (← ASSUME (← q r"a <= j:num")) (← ASSUME (← q r"(x:A) IN s")))])) THEN
        REWRITE_TAC [ITER_ADD] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      EXISTS_TAC (← q r"(a + 1) * d") THEN CONJ_TAC THENL
       [REWRITE_TAC [LT_NZ, MULT_EQ_0] THEN UNDISCH_TAC (← q r"0 < d") THEN ARITH_TAC,
        ALL_TAC] THEN
      X_GEN_TAC (← q "x:A") THEN DISCH_TAC THEN REWRITE_TAC [ITER_ADD] THEN
      FIRST_X_ASSUM (MP_TAC o SPECL [← q r"a + 1", ← q r"(a + 1) * d", ← q "x:A"] o check
        (fun th => ((do
          let (x, _) ← dest_forall (concl th)
          let (n, _) ← dest_var x
          return n == "k") : Except String Bool).toOption.getD false)) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC (← q r"(a + 1) * 1") THEN CONJ_TAC THENL
         [ARITH_TAC, REWRITE_TAC [LE_MULT_LCANCEL] THEN ASM_ARITH_TAC],
        REWRITE_TAC []]))

  let ITER_COMPOSE_RIGHT ← prove
   r"!(f:V->V) k (d:V->W). ITER k (\d. d o f) d = d o ITER k f"
   (← do
    pure (GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
      X_GEN_TAC (← q "v:V") THEN ASM_REWRITE_TAC [ITER, o_THM] THEN
      ONCE_REWRITE_TAC [← GSYM (← CONJUNCT2 ITER_ALT)] THEN REWRITE_TAC [ITER]))

  -- @@RETURN BEGIN
  return { ITER, ITER_POINTLESS, ITER_ALT, ITER_ALT_POINTLESS, ITER_1, ITER_ADD,
           ITER_ADD_POINTLESS, ITER_MUL, ITER_FIXPOINT, ITER_INTERTWINE_INVARIANT,
           ORDER_EXISTENCE_GEN,
           ORDER_EXISTENCE_ITER, ORDER_EXISTENCE_CARD, ORDER_EXISTENCE_FINITE, ITER_IDEMPOTENT_POWER, ITER_COMPOSE_RIGHT }
  -- @@RETURN END

end HolLibrary.Iter

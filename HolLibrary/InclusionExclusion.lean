/- ========================================================================= -/
/- Inclusion-exclusion principle, the usual and generalized forms.           -/
/- ========================================================================= -/
/- File: HolLibrary/InclusionExclusion.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `100/inclusion_exclusion.ml` (18bf208), by
  hand, in file order, in the style of HolLibrary/Bertrand.lean (see there
  and HolMath/Base.lean for the conventions).  It is a library module, not
  a Hol100 session, because other files `need` it; HOL Light loads 100/
  files with `needs` like any other.  The proofs follow the phrase-by-phrase
  translation in Hol100/InclusionExclusion.lean.  inclusion_exclusion.ml
  has no live `needs` (its `needs "Library/products.ml"` sits inside the
  commented-out last section, which is not translated), so the theorems it
  uses all come from the core library, via the CoreThms structure
  (SessionLibrary.InclusionExclusion fills it).  The file rebinds
  FINITE_SUBSETS_RESTRICT (lines 16 and 230, the same statement); the
  second `let` shadows the first, as at OCaml's toplevel, and the bundle
  exports the second.

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left.  The `do` macro of HolCore/OcamlOrder.lean
  (HolLight.Syntax) binds each statement's `(← ...)` actions in that order,
  so quotations and rules (MESON, SET_RULE, ...) run as in HOL Light;
  where a rule is bound by a `let` before the proof, it is bound in OCaml's
  order.
-/

import HolMath

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolLibrary.InclusionExclusion

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_SYM CARD_CLAUSES CARD_EQ_0 CARD_IMAGE_INJ CARD_SUBSET CARD_UNION
   CARD_UNION_EQ CHOOSE_SUBSET CONJ_ASSOC CONJ_SYM DELETE DISJOINT
   DISJOINT_EMPTY EMPTY_GSPEC EMPTY_SUBSET EQ_TRANS ETA_AX EVEN EVEN_ADD
   EXISTS_IN_GSPEC EXTENSION FINITE_DIFF FINITE_EMPTY FINITE_IMAGE
   FINITE_INDUCT_STRONG FINITE_INSERT FINITE_INTER FINITE_POWERSET
   FINITE_RESTRICT FINITE_SUBSET FINITE_UNION FORALL_IN_GSPEC FORALL_IN_IMAGE
   FORALL_IN_INSERT FUN_EQ_THM HAS_SIZE HAS_SIZE_CLAUSES IMAGE_CLAUSES IMAGE_ID
   IMAGE_o IMP_CONJ IMP_IMP INTERS_1 INTERS_IMAGE INTERS_INSERT INTER_UNIONS
   IN_DISJOINT IN_ELIM_THM IN_IMAGE IN_INTER IN_NUMSEG IN_UNION
   LEFT_AND_EXISTS_THM LEFT_IMP_EXISTS_THM LT MULT_2 NOT_EVEN NOT_INSERT_EMPTY
   NOT_IN_EMPTY NOT_ODD PSUBSET PSUBSET_ALT REAL_ENTIRE REAL_MUL_ASSOC
   REAL_MUL_LID REAL_MUL_LNEG REAL_MUL_RID REAL_MUL_RNEG REAL_NEG_NEG
   REAL_OF_NUM_ADD REAL_POW_1 REAL_POW_ADD REAL_POW_NEG REAL_POW_ONE
   REAL_POW_POW REAL_POW_SUB REAL_SUB_ADD2 RIGHT_FORALL_IMP_THM
   RIGHT_IMP_FORALL_THM RIGHT_OR_DISTRIB SIMPLE_IMAGE SIMPLE_IMAGE_GEN SUBSET
   SUBSET_ANTISYM_EQ SUBSET_EMPTY SUBSET_REFL SUM_CLAUSES SUM_CONST
   SUM_DELETE_CASES SUM_DELTA SUM_EQ SUM_IMAGE SUM_IMAGE_GEN SUM_LMUL SUM_NEG
   SUM_RMUL SUM_SING SUM_SUM_RESTRICT SUM_UNION SUM_UNION_EQ UNIONS_0
   UNIONS_INSERT UNION_EMPTY num_INDUCTION num_WF o_DEF real_pow : thm)
  deriving Inhabited

/-- What inclusion_exclusion.ml uses from Session besides theorems. -/
structure InclusionExclusionDeps where
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  ARITH_RULE : term → ExceptT String IO thm
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
  REAL_ARITH : term → ExceptT String IO thm  -- calc_rat.ml's final REAL_ARITH
  REAL_ARITH_TAC : tactic
  ASM_REAL_ARITH_TAC : tactic
  WF_INDUCT_TAC : term → tactic
  REAL_RAT_REDUCE_CONV : ioconv  -- calc_rat.ml's REAL_RAT_REDUCE_CONV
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
/- The whole file (inclusion_exclusion.ml 1-380): simple set theory lemmas;  -/
/- versions for additive real functions; the special case of cardinality;   -/
/- a combinatorial lemma about subsets; the Moebius-inversion forms.         -/
/- ------------------------------------------------------------------------- -/

structure IncExc where
  -- @@FIELDS
  SUBSET_INSERT_EXISTS : thm
  FINITE_SUBSETS_RESTRICT : thm
  INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED : thm
  INCLUSION_EXCLUSION_REAL_RESTRICTED : thm
  INCLUSION_EXCLUSION_REAL_INDEXED : thm
  INCLUSION_EXCLUSION_REAL : thm
  INCLUSION_EXCLUSION : thm
  INCLUSION_EXCLUSION_USUAL : thm
  CARD_ADJUST_LEMMA : thm
  CARD_SUBSETS_STEP : thm
  CARD_SUBSUPERSETS_EVEN_ODD : thm
  SUM_ALTERNATING_CANCELS : thm
  INCLUSION_EXCLUSION_SYMMETRIC : thm
  INCLUSION_EXCLUSION_MOBIUS : thm
  deriving Inhabited

@[nospecialize]
def setupIncExc [HolBase] (D : InclusionExclusionDeps) :
    ExceptT String IO IncExc := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_RAT_REDUCE_CONV, SET_RULE, SET_TAC, TAUT, WF_INDUCT_TAC, .. } := D
  let { ADD_SYM, CARD_CLAUSES, CARD_EQ_0, CARD_IMAGE_INJ, CARD_SUBSET, CARD_UNION,
        CARD_UNION_EQ, CHOOSE_SUBSET, CONJ_ASSOC, CONJ_SYM, DELETE, DISJOINT,
        DISJOINT_EMPTY, EMPTY_GSPEC, EMPTY_SUBSET, EQ_TRANS, ETA_AX, EVEN, EVEN_ADD,
        EXISTS_IN_GSPEC, EXTENSION, FINITE_DIFF, FINITE_EMPTY, FINITE_IMAGE,
        FINITE_INDUCT_STRONG, FINITE_INSERT, FINITE_INTER, FINITE_POWERSET,
        FINITE_RESTRICT, FINITE_SUBSET, FINITE_UNION, FORALL_IN_GSPEC, FORALL_IN_IMAGE,
        FORALL_IN_INSERT, FUN_EQ_THM, HAS_SIZE, HAS_SIZE_CLAUSES, IMAGE_CLAUSES,
        IMAGE_ID, IMAGE_o, IMP_CONJ, IMP_IMP, INTERS_1, INTERS_IMAGE, INTERS_INSERT,
        INTER_UNIONS, IN_DISJOINT, IN_ELIM_THM, IN_IMAGE, IN_INTER, IN_NUMSEG,
        IN_UNION, LEFT_AND_EXISTS_THM, LEFT_IMP_EXISTS_THM, LT, MULT_2, NOT_EVEN,
        NOT_INSERT_EMPTY, NOT_IN_EMPTY, NOT_ODD, PSUBSET, PSUBSET_ALT, REAL_ENTIRE,
        REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LNEG, REAL_MUL_RID, REAL_MUL_RNEG,
        REAL_NEG_NEG, REAL_OF_NUM_ADD, REAL_POW_1, REAL_POW_ADD, REAL_POW_NEG,
        REAL_POW_ONE, REAL_POW_POW, REAL_POW_SUB, REAL_SUB_ADD2, RIGHT_FORALL_IMP_THM,
        RIGHT_IMP_FORALL_THM, RIGHT_OR_DISTRIB, SIMPLE_IMAGE, SIMPLE_IMAGE_GEN, SUBSET,
        SUBSET_ANTISYM_EQ, SUBSET_EMPTY, SUBSET_REFL, SUM_CLAUSES, SUM_CONST,
        SUM_DELETE_CASES, SUM_DELTA, SUM_EQ, SUM_IMAGE, SUM_IMAGE_GEN, SUM_LMUL,
        SUM_NEG, SUM_RMUL, SUM_SING, SUM_SUM_RESTRICT, SUM_UNION, SUM_UNION_EQ,
        UNIONS_0, UNIONS_INSERT, UNION_EMPTY, num_INDUCTION, num_WF, o_DEF, real_pow, .. } := D.core1
  -- @@SCOPE END

  /- Simple set theory lemmas. -/

  let SUBSET_INSERT_EXISTS ← prove
   r"!s x:A t. s SUBSET (x INSERT t) <=>
                s SUBSET t \/ ?u. u SUBSET t /\ s = x INSERT u"
   (← do
    let t1 ← TAUT (← q r"(a /\ ~b ==> c) ==> a ==> b \/ c")
    pure (REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC, SET_TAC []] THEN
    MATCH_MP_TAC t1 THEN
    DISCH_TAC THEN EXISTS_TAC (← q r"s DELETE (x:A)") THEN ASM SET_TAC []))

  let FINITE_SUBSETS_RESTRICT ← prove
   r"!s:A->bool p. FINITE s ==> FINITE {t | t SUBSET s /\ p t}"
   (← do
    pure (REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC (← q r"{t:A->bool | t SUBSET s}") THEN
    ASM_SIMP_TAC [FINITE_POWERSET] THEN SET_TAC []))

  /- Versions for additive real functions, where the additivity applies only
     to some specific subsets (e.g. cardinality of finite sets, measurable
     sets with bounded measure). -/

  let INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED ← prove
   r"!P (f:(A->bool)->real) (A:I->bool) (x:I->(A->bool)).
        (!s t. P s /\ P t /\ DISJOINT s t
               ==> f(s UNION t) = f(s) + f(t)) /\
        P {} /\
        (!s t. P s /\ P t ==> P(s INTER t) /\ P(s UNION t) /\ P(s DIFF t)) /\
        FINITE A /\ (!a. a IN A ==> P(x a))
        ==> f(UNIONS(IMAGE x A)) =
            sum {B | B SUBSET A /\ ~(B = {})}
                (\B. (-- &1) pow (CARD B + 1) * f(INTERS(IMAGE x B)))"
   (← do
    let lemma ← prove
     r"{t | t SUBSET (a INSERT s) /\ P t} =
     {t | t SUBSET s /\ P t} UNION
     {a INSERT t |t| t SUBSET s /\ P(a INSERT t)}"
     (REWRITE_TAC [SUBSET_INSERT_EXISTS] THEN
      GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC [IN_ELIM_THM, IN_UNION] THEN MESON_TAC [])
    -- right to left: the rules from the last
    let s4 ← SET_RULE (← q r"{s | P s /\ ~(s = e)} = {s | P s} DELETE e")
    let r3 ← REAL_ARITH (← q r"x - a:real = x + b <=> b = --a")
    let r2 ← REAL_ARITH (← q r"(fa + s) - fas:real = s + s' <=> fa - fas = s'")
    let s3 ← SET_RULE (← q r"(s INTER t) UNION (t DIFF s) = t")
    let s2 ← SET_RULE (← q r"s UNION (t DIFF s) = s UNION t")
    let t1 ← TAUT (← q r"~(p /\ ~p)")
    let m1 ← MESON [HAS_SIZE]
     (← q r"(!n s. s HAS_SIZE n ==> P s) ==> (!s. FINITE s ==> P s)")
    pure (REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC [IMP_IMP, ← GSYM CONJ_ASSOC] THEN
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [RIGHT_IMP_FORALL_THM] THEN
    REWRITE_TAC [IMP_IMP] THEN STRIP_TAC THEN
    MATCH_MP_TAC m1 THEN
    MATCH_MP_TAC num_WF THEN MATCH_MP_TAC num_INDUCTION THEN
    REWRITE_TAC [HAS_SIZE_CLAUSES, LEFT_IMP_EXISTS_THM] THEN CONJ_TAC THENL
     [DISCH_THEN (K ALL_TAC) THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [UNIONS_0, IMAGE_CLAUSES, SUBSET_EMPTY, t1] THEN
      ASM_REWRITE_TAC [EMPTY_GSPEC, SUM_CLAUSES] THEN REPEAT STRIP_TAC THEN
      REPEAT (FIRST_X_ASSUM (MP_TAC o SPECL [← q r"{}:A->bool", ← q r"{}:A->bool"])) THEN
      ASM_SIMP_TAC [UNION_EMPTY, DISJOINT_EMPTY] THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    X_GEN_TAC (← q r"n:num") THEN DISCH_THEN (K ALL_TAC) THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [← q r"A0:I->bool", ← q r"a:I", ← q r"A:I->bool"] THEN
    REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN SUBST1_TAC THEN X_GEN_TAC (← q r"x:I->A->bool") THEN
    REWRITE_TAC [FORALL_IN_INSERT] THEN STRIP_TAC THEN
    REWRITE_TAC [IMAGE_CLAUSES, UNIONS_INSERT] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC (← q r"(f(x a) + f(UNIONS (IMAGE (x:I->(A->bool)) A))) -
              f(x a INTER UNIONS (IMAGE x A)):real") THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN
       (← q r"P(x a) /\ P(UNIONS(IMAGE (x:I->(A->bool)) A))")
      MP_TAC THENL
       [ASM_REWRITE_TAC [] THEN
        UNDISCH_TAC (← q r"!b. b IN A ==> P((x:I->(A->bool)) b)") THEN
        SUBGOAL_THEN (← q r"FINITE(A:I->bool)") MP_TAC THENL
         [ASM_MESON_TAC [HAS_SIZE], ALL_TAC] THEN
        SPEC_TAC (← q r"A:I->bool", ← q r"u:I->bool") THEN
        MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
        ASM_SIMP_TAC [IMAGE_CLAUSES, UNIONS_0, UNIONS_INSERT, FORALL_IN_INSERT],
        SPEC_TAC (← q r"UNIONS(IMAGE (x:I->(A->bool)) A)", ← q r"t:A->bool") THEN
        SPEC_TAC (← q r"(x:I->(A->bool)) a", ← q r"s:A->bool") THEN
        REPEAT STRIP_TAC THEN
        UNDISCH_TAC (← q r"!s t:A->bool. P s /\ P t /\ DISJOINT s t
                                 ==> f(s UNION t):real = f(s) + f(t)") THEN
        DISCH_THEN (fun th => tactic_of do
       pure (MP_TAC (← ISPECL [← q r"s INTER t:A->bool", ← q r"t DIFF s:A->bool"] th) THEN
       MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"t DIFF s:A->bool"] th))) THEN
       ASM_SIMP_TAC [s2,
                    s3] THEN
       REPEAT (ANTS_TAC THENL [SET_TAC [], DISCH_TAC]) THEN ASM_REAL_ARITH_TAC],
      ALL_TAC] THEN
    REWRITE_TAC [INTER_UNIONS, SIMPLE_IMAGE, ← GSYM IMAGE_o, o_DEF] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n:num")) THEN REWRITE_TAC [LT] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"A:I->bool")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (fun th => tactic_of do
      pure (MP_TAC (← ISPEC (← q r"\s. (x:I->(A->bool)) a INTER x s") th) THEN
      MP_TAC (← ISPEC (← q r"x:I->(A->bool)") th))) THEN
    ASM_SIMP_TAC [] THEN REPEAT (DISCH_THEN SUBST1_TAC) THEN
    FIRST_ASSUM (ASSUME_TAC o GEN_REWRITE_RULE I [HAS_SIZE]) THEN
    REWRITE_TAC [lemma] THEN
    wPart rand (fun t => do lhand (← rand t)) SUM_UNION THEN
    ANTS_TAC THENL
     [ONCE_REWRITE_TAC [SIMPLE_IMAGE_GEN] THEN
      ASM_SIMP_TAC [FINITE_SUBSETS_RESTRICT, FINITE_IMAGE] THEN
      REWRITE_TAC [← GSYM SIMPLE_IMAGE_GEN] THEN
      REWRITE_TAC [IN_DISJOINT, EXISTS_IN_GSPEC] THEN
      ONCE_REWRITE_TAC [CONJ_SYM] THEN
      REWRITE_TAC [EXISTS_IN_GSPEC] THEN ASM SET_TAC [],
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [NOT_INSERT_EMPTY, r2] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC (← q r"f((x:I->(A->bool)) a) +
              sum {B | B SUBSET A /\ ~(B = {})}
                  (\B. --(&1) pow (CARD B) *
                       f(INTERS(IMAGE x (a INSERT B))))") THEN
    CONJ_TAC THENL
     [REWRITE_TAC [r3] THEN
      REWRITE_TAC [← GSYM SUM_NEG] THEN MATCH_MP_TAC SUM_EQ THEN
      REWRITE_TAC [IMAGE_CLAUSES, INTERS_INSERT, o_DEF, FORALL_IN_GSPEC] THEN
      REWRITE_TAC [] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC [REAL_POW_ADD, REAL_POW_1, REAL_MUL_RNEG, REAL_MUL_LNEG] THEN
      REWRITE_TAC [REAL_NEG_NEG, REAL_MUL_RID] THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC [INTERS_IMAGE] THEN ASM SET_TAC [],
      REWRITE_TAC [s4] THEN
      ASM_SIMP_TAC [SUM_DELETE_CASES, ← GSYM DELETE, FINITE_POWERSET] THEN
      REWRITE_TAC [IN_ELIM_THM, EMPTY_SUBSET, IMAGE_CLAUSES] THEN
      GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [SIMPLE_IMAGE_GEN] THEN
      wPart rand (fun t => do lhand (← rand t)) SUM_IMAGE THEN
      ANTS_TAC THENL [ASM SET_TAC [], DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC [o_DEF, INTERS_1, CARD_CLAUSES, real_pow, REAL_MUL_LID] THEN
      REWRITE_TAC [REAL_SUB_ADD2] THEN MATCH_MP_TAC SUM_EQ THEN
      REWRITE_TAC [FORALL_IN_GSPEC, REAL_POW_ADD, REAL_POW_1] THEN
      X_GEN_TAC (← q r"B:I->bool") THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"FINITE(B:I->bool)") ASSUME_TAC THENL
       [ASM_MESON_TAC [FINITE_SUBSET], ALL_TAC] THEN
      ASM_SIMP_TAC [CARD_CLAUSES, REAL_POW_ADD, real_pow] THEN
      COND_CASES_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
      REWRITE_TAC [IMAGE_CLAUSES, real_pow] THEN REAL_ARITH_TAC]))

  let INCLUSION_EXCLUSION_REAL_RESTRICTED ← prove
   r"!P (f:(A->bool)->real) (A:(A->bool)->bool).
        (!s t. P s /\ P t /\ DISJOINT s t
               ==> f(s UNION t) = f(s) + f(t)) /\
        P {} /\
        (!s t. P s /\ P t ==> P(s INTER t) /\ P(s UNION t) /\ P(s DIFF t)) /\
        FINITE A /\ (!a. a IN A ==> P(a))
        ==> f(UNIONS A) =
            sum {B | B SUBSET A /\ ~(B = {})}
                (\B. (-- &1) pow (CARD B + 1) * f(INTERS B))"
   (← do
    pure (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"P:(A->bool)->bool", ← q r"f:(A->bool)->real",
                   ← q r"A:(A->bool)->bool", ← q r"\x:A->bool. x"]
      INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED) THEN
    ASM_REWRITE_TAC [IMAGE_ID]))

  /- Versions for unrestrictedly additive functions. -/

  let INCLUSION_EXCLUSION_REAL_INDEXED ← prove
   r"!(f:(A->bool)->real) (A:I->bool) (x:I->(A->bool)).
        (!s t. DISJOINT s t ==> f(s UNION t) = f(s) + f(t)) /\ FINITE A
        ==> f(UNIONS(IMAGE x A)) =
            sum {B | B SUBSET A /\ ~(B = {})}
                (\B. (-- &1) pow (CARD B + 1) * f(INTERS(IMAGE x B)))"
   (← do
    pure (MP_TAC (← ISPEC (← q r"\x:A->bool. T") INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED) THEN
    REWRITE_TAC []))

  let INCLUSION_EXCLUSION_REAL ← prove
   r"!(f:(A->bool)->real) (A:(A->bool)->bool).
        (!s t. DISJOINT s t ==> f(s UNION t) = f(s) + f(t)) /\ FINITE A
        ==> f(UNIONS A) =
            sum {B | B SUBSET A /\ ~(B = {})}
                (\B. (-- &1) pow (CARD B + 1) * f(INTERS B))"
   (← do
    pure (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"f:(A->bool)->real", ← q r"A:(A->bool)->bool",
                      ← q r"\x:A->bool. x"] INCLUSION_EXCLUSION_REAL_INDEXED) THEN
    ASM_REWRITE_TAC [IMAGE_ID]))

  /- Special case of cardinality, the most common case. -/

  let INCLUSION_EXCLUSION ← prove
   r"!s:(A->bool)->bool.
        FINITE s /\ (!k. k IN s ==> FINITE k)
        ==> &(CARD(UNIONS s)) =
                sum {t | t SUBSET s /\ ~(t = {})}
                    (\t. (-- &1) pow (CARD t + 1) * &(CARD(INTERS t)))"
   (← do
    pure (REPEAT STRIP_TAC THEN MP_TAC (← ISPECL
     [← q r"\s:A->bool. FINITE s", ← q r"\s:A->bool. &(CARD s)",
      ← q r"s:(A->bool)->bool"] INCLUSION_EXCLUSION_REAL_RESTRICTED) THEN
    ASM_SIMP_TAC [FINITE_INTER, FINITE_UNION, FINITE_DIFF, FINITE_EMPTY] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC [CARD_UNION, DISJOINT, REAL_OF_NUM_ADD]))

  /- A more conventional form. -/

  let INCLUSION_EXCLUSION_USUAL ← prove
   r"!s:(A->bool)->bool.
        FINITE s /\ (!k. k IN s ==> FINITE k)
        ==> &(CARD(UNIONS s)) =
                sum (1..CARD s) (\n. (-- &1) pow (n + 1) *
                                     sum {t | t SUBSET s /\ t HAS_SIZE n}
                                         (\t. &(CARD(INTERS t))))"
   (← do
    -- right to left: the rules from the last
    let a2 ← ARITH_RULE (← q r"~(1 <= 0)")
    let a1 ← ARITH_RULE (← q r"1 <= a <=> ~(a = 0)")
    let m1 ← MESON [] (← q r"s = t /\ sum t f = sum t g ==> sum s f = sum t g")
    pure (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [INCLUSION_EXCLUSION] THEN
    wPart lhand (fun t => do lhs (← rand t)) (← ISPEC (← q r"CARD") SUM_IMAGE_GEN) THEN
    ASM_SIMP_TAC [FINITE_SUBSETS_RESTRICT] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC m1 THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC I [EXTENSION] THEN
      REWRITE_TAC [IN_IMAGE, IN_NUMSEG, IN_ELIM_THM] THEN
      REWRITE_TAC [a1] THEN
      ASM_MESON_TAC [CHOOSE_SUBSET, CARD_SUBSET, FINITE_SUBSET, CARD_EQ_0,
                    HAS_SIZE],
      ALL_TAC] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"n:num") THEN REWRITE_TAC [IN_NUMSEG] THEN
    STRIP_TAC THEN REWRITE_TAC [SUM_LMUL] THEN AP_TERM_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC [IN_ELIM_THM, HAS_SIZE] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN REWRITE_TAC [IN_ELIM_THM] THEN
    ASM_MESON_TAC [CARD_EQ_0, a2, FINITE_SUBSET]))

  /- A combinatorial lemma about subsets of a finite set.  (Rebinds
     FINITE_SUBSETS_RESTRICT, as inclusion_exclusion.ml 230 does.) -/

  let FINITE_SUBSETS_RESTRICT ← prove
   r"!s:A->bool p. FINITE s ==> FINITE {t | t SUBSET s /\ p t}"
   (← do
    pure (REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC (← q r"{t:A->bool | t SUBSET s}") THEN
    ASM_SIMP_TAC [FINITE_POWERSET] THEN SET_TAC []))

  let CARD_ADJUST_LEMMA ← prove
   r"!f:A->B s x y.
        FINITE s /\
        (!x y. x IN s /\ y IN s /\ f x = f y ==> x = y) /\
        x = y + CARD (IMAGE f s)
        ==> x = y + CARD s"
   (MESON_TAC [CARD_IMAGE_INJ])

  let CARD_SUBSETS_STEP ← prove
   r"!x:A s. FINITE s /\ ~(x IN s) /\ u SUBSET s
           ==> CARD {t | t SUBSET (x INSERT s) /\ u SUBSET t /\ ODD(CARD t)} =
                 CARD {t | t SUBSET s /\ u SUBSET t /\ ODD(CARD t)} +
                 CARD {t | t SUBSET s /\ u SUBSET t /\ EVEN(CARD t)} /\
               CARD {t | t SUBSET (x INSERT s) /\ u SUBSET t /\ EVEN(CARD t)} =
                 CARD {t | t SUBSET s /\ u SUBSET t /\ EVEN(CARD t)} +
                 CARD {t | t SUBSET s /\ u SUBSET t /\ ODD(CARD t)}"
   (← do
    let t1 ← TAUT (← q r"~(a /\ b) <=> b ==> ~a")
    pure (REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (← HolLight.INST_TYPE [(← qty "A", ← qty "B")] CARD_ADJUST_LEMMA) THEN
    EXISTS_TAC (← q r"\u. (x:A) INSERT u") THEN
    ASM_SIMP_TAC [FINITE_SUBSETS_RESTRICT] THEN
    (CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
     CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_UNION_EQ THEN
     ASM_SIMP_TAC [FINITE_SUBSETS_RESTRICT, FINITE_INSERT] THEN CONJ_TAC THENL
      [REWRITE_TAC [EXTENSION, NOT_IN_EMPTY, IN_INTER] THEN
       REWRITE_TAC [t1, FORALL_IN_IMAGE] THEN
       ASM SET_TAC [],
       ALL_TAC] THEN
     GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC (← q r"t:A->bool") THEN
     REWRITE_TAC [IN_ELIM_THM, IN_UNION, SUBSET_INSERT_EXISTS] THEN
     REWRITE_TAC [IN_IMAGE, IN_ELIM_THM] THEN
     REWRITE_TAC [RIGHT_OR_DISTRIB, LEFT_AND_EXISTS_THM] THEN AP_TERM_TAC THEN
     AP_TERM_TAC THEN GEN_REWRITE_TAC I [FUN_EQ_THM] THEN
     X_GEN_TAC (← q r"v:A->bool") THEN
     ASM_CASES_TAC (← q r"t = (x:A) INSERT v") THEN ASM_REWRITE_TAC [] THEN
     ASM_CASES_TAC (← q r"(v:A->bool) SUBSET s") THEN ASM_REWRITE_TAC [] THEN
     BINOP_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
     ASM_MESON_TAC [CARD_CLAUSES, EVEN, NOT_ODD, FINITE_SUBSET, SUBSET] THEN
     ASM_MESON_TAC [CARD_CLAUSES, EVEN, NOT_ODD, FINITE_SUBSET, SUBSET])))

  let CARD_SUBSUPERSETS_EVEN_ODD ← prove
   r"!s u:A->bool.
        FINITE u /\ s PSUBSET u
        ==> CARD {t | s SUBSET t /\ t SUBSET u /\ EVEN(CARD t)} =
            CARD {t | s SUBSET t /\ t SUBSET u /\ ODD(CARD t)}"
   (← do
    -- right to left: the rules from the last
    let s2 ← SET_RULE (← q r"~((x:A) IN (u DELETE x))")
    let s1 ← SET_RULE (← q r"x IN s ==> s = x INSERT (s DELETE x)")
    let t1 ← TAUT (← q r"a /\ b /\ c <=> b /\ a /\ c")
    pure (ONCE_REWRITE_TAC [t1] THEN
    REPEAT GEN_TAC THEN WF_INDUCT_TAC (← q r"CARD(u:A->bool)") THEN
    REWRITE_TAC [PSUBSET_ALT] THEN
    REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"x:A") STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM (SUBST_ALL_TAC o MATCH_MP s1) THEN
    MP_TAC s2 THEN
    ABBREV_TAC (← q r"v:A->bool = u DELETE x") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"FINITE v /\ (s:A->bool) SUBSET v") STRIP_ASSUME_TAC THENL
     [ASM SET_TAC [FINITE_INSERT], ALL_TAC] THEN
    ASM_SIMP_TAC [CARD_SUBSETS_STEP] THEN ASM_CASES_TAC (← q r"s:A->bool = v") THENL
     [REWRITE_TAC [CONJ_ASSOC, SUBSET_ANTISYM_EQ] THEN MATCH_ACCEPT_TAC ADD_SYM,
      ASM_SIMP_TAC [CARD_CLAUSES, LT, PSUBSET]]))

  let SUM_ALTERNATING_CANCELS ← prove
   r"!s:A->bool f.
        FINITE s /\
        CARD {x | x IN s /\ EVEN(f x)} = CARD {x | x IN s /\ ODD(f x)}
        ==> sum s (\x. (-- &1) pow (f x)) = &0"
   (← do
    let r1 ← REAL_ARITH (← q r"x * &1 + x * -- &1 = &0")
    pure (REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC (← q r"sum {x | x IN s /\ EVEN(f x)} (\x. (-- &1) pow (f x)) +
              sum {x:A | x IN s /\ ODD(f x)} (\x. (-- &1) pow (f x))") THEN
    CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_UNION_EQ THEN
      ASM_SIMP_TAC [EXTENSION, IN_ELIM_THM, IN_INTER, IN_UNION, NOT_IN_EMPTY] THEN
      REWRITE_TAC [← GSYM NOT_EVEN] THEN MESON_TAC [],
      ALL_TAC] THEN
    ASM_SIMP_TAC [REAL_POW_NEG, REAL_POW_ONE, ← GSYM NOT_EVEN, SUM_CONST,
                 FINITE_RESTRICT, r1]))

  /- Hence a general "Moebius inversion" inclusion-exclusion principle.
     This "symmetric" form is from Ira Gessel: "Symmetric Inclusion-Exclusion" -/

  let INCLUSION_EXCLUSION_SYMMETRIC ← prove
   r"!f g:(A->bool)->real.
    (!s. FINITE s
         ==> g(s) = sum {t | t SUBSET s} (\t. (-- &1) pow (CARD t) * f(t)))
    ==> !s. FINITE s
            ==> f(s) = sum {t | t SUBSET s} (\t. (-- &1) pow (CARD t) * g(t))"
   (← do
    -- right to left: the rules from the last
    let t1 ← TAUT (← q r"(a /\ b) /\ c <=> b /\ a /\ c")
    let s2 ← SET_RULE (← q r"{x | x = a} = {a}")
    let s1 ← SET_RULE (← q r"s SUBSET t ==> (u SUBSET t /\ u SUBSET s <=> u SUBSET s)")
    pure (REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC (← q r"sum {t:A->bool | t SUBSET s}
                  (\t. (-- &1) pow (CARD t) *
                       sum {u | u IN {u | u SUBSET s} /\ u SUBSET t}
                           (\u. (-- &1) pow (CARD u) * f(u)))") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC [IN_ELIM_THM, s1] THEN
      ASM_MESON_TAC [FINITE_SUBSET],
      ALL_TAC] THEN
    REWRITE_TAC [← GSYM SUM_LMUL] THEN
    wPart lhs (fun t => do lhand (← rand t)) SUM_SUM_RESTRICT THEN
    ASM_SIMP_TAC [FINITE_POWERSET] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [SUM_RMUL, IN_ELIM_THM] THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC (← q r"sum {u | u SUBSET s} (\u:A->bool. if u = s then f(s) else &0)") THEN
    CONJ_TAC THENL [ALL_TAC, SIMP_TAC [SUM_DELTA, IN_ELIM_THM, SUBSET_REFL]] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"u:A->bool") THEN
    REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [] THENL
     [REWRITE_TAC [SUBSET_ANTISYM_EQ, s2] THEN
      REWRITE_TAC [SUM_SING, REAL_MUL_ASSOC, ← GSYM REAL_POW_ADD] THEN
      REWRITE_TAC [REAL_POW_NEG, EVEN_ADD, REAL_POW_ONE, REAL_MUL_LID],
      ALL_TAC] THEN
    REWRITE_TAC [REAL_ENTIRE] THEN REPEAT DISJ1_TAC THEN
    MATCH_MP_TAC SUM_ALTERNATING_CANCELS THEN
    ASM_SIMP_TAC [FINITE_SUBSETS_RESTRICT, IN_ELIM_THM] THEN
    ONCE_REWRITE_TAC [t1] THEN
    MATCH_MP_TAC CARD_SUBSUPERSETS_EVEN_ODD THEN ASM SET_TAC []))

  /- The more typical non-symmetric version. -/

  let INCLUSION_EXCLUSION_MOBIUS ← prove
   r"!f g:(A->bool)->real.
        (!s. FINITE s ==> g(s) = sum {t | t SUBSET s} f)
        ==> !s. FINITE s
                ==> f(s) = sum {t | t SUBSET s}
                               (\t. (-- &1) pow (CARD s - CARD t) * g(t))"
   (← do
    let r1 ← REAL_ARITH (← q r"~(-- &1 = &0)")
    pure (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\t. -- &1 pow CARD(t:A->bool) * f t", ← q r"g:(A->bool)->real"]
                INCLUSION_EXCLUSION_SYMMETRIC) THEN
    REWRITE_TAC [REAL_MUL_ASSOC, ← GSYM REAL_POW_ADD] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC [EVEN_ADD, REAL_POW_ONE, REAL_POW_NEG, REAL_MUL_LID, ETA_AX],
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"s:A->bool")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o AP_TERM (← q r"(*) ((-- &1) pow (CARD(s:A->bool)))")) THEN
    REWRITE_TAC [REAL_MUL_ASSOC, ← GSYM REAL_POW_ADD, ← GSYM MULT_2] THEN
    REWRITE_TAC [← GSYM REAL_POW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC [REAL_POW_ONE, REAL_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC [← GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC (← q r"u:A->bool") THEN REWRITE_TAC [IN_ELIM_THM, REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC [REAL_POW_SUB, r1, CARD_SUBSET] THEN
    REWRITE_TAC [REAL_POW_NEG, REAL_POW_ONE] THEN
    REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC []) THEN REAL_ARITH_TAC))

  -- @@RETURN BEGIN
  return { SUBSET_INSERT_EXISTS, FINITE_SUBSETS_RESTRICT,
           INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED,
           INCLUSION_EXCLUSION_REAL_RESTRICTED, INCLUSION_EXCLUSION_REAL_INDEXED,
           INCLUSION_EXCLUSION_REAL, INCLUSION_EXCLUSION, INCLUSION_EXCLUSION_USUAL,
           CARD_ADJUST_LEMMA, CARD_SUBSETS_STEP, CARD_SUBSUPERSETS_EVEN_ODD,
           SUM_ALTERNATING_CANCELS, INCLUSION_EXCLUSION_SYMMETRIC,
           INCLUSION_EXCLUSION_MOBIUS }
  -- @@RETURN END

end HolLibrary.InclusionExclusion

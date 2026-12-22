/- ========================================================================= -/
/- Properties of complex polynomials (not canonically represented).        -/
/- ========================================================================= -/
/- File: HolComplex/CPoly.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Complex/cpoly.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/analysis.ml, Library/transc.ml, Complex/complexnumbers.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionComplex.CPoly fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left, so in a proof the rules nearer the end are
  evaluated first.  Where one proof applies two or more rules that print or
  use counters (MESON, ARITH_RULE, INT_ARITH, TAUT, SET_RULE, ...) they are
  bound first, in OCaml's order.
-/

import HolLibrary.Analysis
import HolLibrary.Transc
import HolComplex.ComplexNumbers

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolLibrary.Analysis (undischCheck SELECT_CONV)

namespace HolComplex.CPoly

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES ALL ARITH COMPLEX_ADD_AC COMPLEX_ADD_LDISTRIB COMPLEX_ADD_LID
   COMPLEX_ADD_LINV COMPLEX_ADD_RID COMPLEX_ENTIRE COMPLEX_MUL_AC
   COMPLEX_MUL_ASSOC COMPLEX_MUL_LID COMPLEX_MUL_LNEG COMPLEX_MUL_LZERO
   COMPLEX_MUL_RID COMPLEX_MUL_RNEG COMPLEX_MUL_RZERO COMPLEX_NEG_NEG
   COMPLEX_NORM_CX COMPLEX_NORM_POS COMPLEX_SUB_REFL COND_CLAUSES CONS_11 CX_ADD
   CX_INJ CX_MUL DE_MORGAN_THM EQ_IMP EQ_REFL EQ_TRANS EXTENSION FINITE_RULES
   FINITE_SUBSET FUN_EQ_THM HD IN_ELIM_THM IN_INSERT LAST LE LEFT_AND_FORALL_THM
   LEFT_IMP_EXISTS_THM LENGTH LENGTH_EQ_NIL LE_EXISTS LE_REFL LE_SUC LE_SUC_LT
   LT LT_ADD_LCANCEL LT_CASES LT_SUC_LE NOT_CONS_NIL NOT_EXISTS_THM
   NOT_FORALL_THM NOT_IN_EMPTY NOT_LE NOT_SUC PRE REAL_OF_NUM_EQ
   RIGHT_IMP_EXISTS_THM SELECT_UNIQUE SUBSET SUC_INJ TL complex_pow complex_sub
   list_INDUCT list_RECURSION num_RECURSION : thm)
  deriving Inhabited

/-- What cpoly.ml uses from Session besides theorems. -/
structure CPolyDeps where
  new_definition : String → ExceptT String IO thm
  define : String → ExceptT String IO thm
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  ASM_ARITH_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  METIS_TAC : List thm → tactic
  ASM_METIS_TAC : List thm → tactic
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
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
  LET_TAC : tactic
  basic_ss : List thm → IO (Except String HolCore.Simp.simpset)
  NUM_SUB_CONV : ioconv
  NUM_EQ_CONV : ioconv
  NUM_DIV_CONV : ioconv
  EXP_MOD_CONV : ioconv
  EXPAND_CASES_CONV : ioconv
  new_recursive_definition : thm → String → ExceptT String IO thm
  prioritize_complex : ExceptT String IO Unit  -- complexnumbers.ml's
  parse_as_infix : String × (Int × String) → IO Unit
  override_interface : String → term → ExceptT String IO Unit
  LIST_INDUCT_TAC : tactic
  REAL_ARITH : term → ExceptT String IO thm
  REAL_ARITH_TAC : tactic
  SIMPLE_COMPLEX_ARITH_TAC : tactic  -- complexnumbers.ml's
  prove_recursive_functions_exist : thm → term → ExceptT String IO thm
  REAL_RAT_ADD_CONV : ioconv
  REAL_RAT_MUL_CONV : ioconv
  REAL_RAT_EQ_CONV : ioconv
  core1 : CoreThms1

/-- RingTheory's `wPart` (copied verbatim).  `W(MP_TAC o PART_MATCH f th o g
    o snd)`: match `th`'s part `f` against the part `g` of the goal, and
    MP_TAC the instance. -/
def wPart [HolBase] (g : term → Except String term) (f : term → Except String term)
    (th : thm) : tactic := fun gl =>
  ExceptT.run do
    let t ← liftExcept (g gl.2)
    ExceptT.mk (MP_TAC (← PART_MATCH f th t) gl)

/-- tactics.ml's NO_TAC. -/
def NO_TAC : tactic := HolCore.Tactics.NO_TAC


/- ------------------------------------------------------------------------- -/
/- Header, polynomials and their arithmetic, clausifications, consequences,  -/
/- the linear remainder, finiteness of roots, entirety and cancellation, the -/
/- constructive zero test and the basics of divisibility.  (cpoly.ml 1-478)  -/
/- ------------------------------------------------------------------------- -/

structure Basics where
  -- @@FIELDS
  SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm
  poly : thm
  poly_add : thm
  poly_cmul : thm
  poly_neg : thm
  poly_mul : thm
  poly_exp : thm
  POLY_ADD_CLAUSES : thm
  POLY_CMUL_CLAUSES : thm
  POLY_NEG_CLAUSES : thm
  POLY_MUL_CLAUSES : thm
  POLY_ADD : thm
  POLY_CMUL : thm
  POLY_NEG : thm
  POLY_MUL : thm
  POLY_EXP : thm
  POLY_ADD_RZERO : thm
  POLY_MUL_ASSOC : thm
  POLY_EXP_ADD : thm
  POLY_LINEAR_REM : thm
  POLY_LINEAR_DIVIDES : thm
  POLY_LENGTH_MUL : thm
  POLY_ROOTS_INDEX_LEMMA : thm
  POLY_ROOTS_INDEX_LENGTH : thm
  POLY_ROOTS_FINITE_LEMMA : thm
  FINITE_LEMMA : thm
  POLY_ROOTS_FINITE : thm
  POLY_ENTIRE_LEMMA : thm
  POLY_ENTIRE : thm
  POLY_MUL_LCANCEL : thm
  POLY_EXP_EQ_0 : thm
  POLY_PRIME_EQ_0 : thm
  POLY_EXP_PRIME_EQ_0 : thm
  POLY_ZERO_LEMMA : thm
  POLY_ZERO : thm
  divides : thm
  POLY_PRIMES : thm
  POLY_DIVIDES_REFL : thm
  POLY_DIVIDES_TRANS : thm
  POLY_DIVIDES_EXP : thm
  POLY_EXP_DIVIDES : thm
  POLY_DIVIDES_ADD : thm
  POLY_DIVIDES_SUB : thm
  POLY_DIVIDES_SUB2 : thm
  POLY_DIVIDES_ZERO : thm
  deriving Inhabited

@[nospecialize]
def setupBasics [HolBase] (D : CPolyDeps) :
    ExceptT String IO Basics := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, LIST_INDUCT_TAC, MESON_TAC,
        REAL_ARITH, REAL_ARITH_TAC, SIMPLE_COMPLEX_ARITH_TAC, TAUT, new_definition,
        new_recursive_definition, override_interface, parse_as_infix,
        prioritize_complex, .. } := D
  let { ADD_CLAUSES, ALL, ARITH, COMPLEX_ADD_AC, COMPLEX_ADD_LDISTRIB, COMPLEX_ADD_LID,
        COMPLEX_ADD_LINV, COMPLEX_ADD_RID, COMPLEX_ENTIRE, COMPLEX_MUL_ASSOC,
        COMPLEX_MUL_LID, COMPLEX_MUL_LNEG, COMPLEX_MUL_LZERO, COMPLEX_MUL_RID,
        COMPLEX_MUL_RNEG, COMPLEX_MUL_RZERO, COMPLEX_NEG_NEG, COMPLEX_NORM_CX,
        COMPLEX_NORM_POS, COMPLEX_SUB_REFL, CONS_11, CX_INJ, DE_MORGAN_THM, FUN_EQ_THM,
        HD, LE, LEFT_AND_FORALL_THM, LEFT_IMP_EXISTS_THM, LENGTH, LENGTH_EQ_NIL,
        LE_EXISTS, LT, LT_ADD_LCANCEL, LT_SUC_LE, NOT_CONS_NIL, NOT_EXISTS_THM,
        NOT_FORALL_THM, NOT_SUC, REAL_OF_NUM_EQ, RIGHT_IMP_EXISTS_THM, SUC_INJ, TL,
        complex_pow, complex_sub, list_RECURSION, num_RECURSION, .. } := D.core1
  -- @@SCOPE END

  prioritize_complex

  parse_as_infix ("++", (16, "right"))
  parse_as_infix ("**", (20, "right"))
  parse_as_infix ("##", (20, "right"))
  parse_as_infix ("divides", (14, "right"))
  parse_as_infix ("exp", (22, "right"))

  -- do_list override_interface [...]: in list order
  override_interface "++" (← q r"poly_add:complex list->complex list->complex list")
  override_interface "**" (← q r"poly_mul:complex list->complex list->complex list")
  override_interface "##" (← q r"poly_cmul:complex->complex list->complex list")
  override_interface "neg" (← q r"poly_neg:complex list->complex list")
  override_interface "divides" (← q r"poly_divides:complex list->complex list->bool")
  override_interface "exp" (← q r"poly_exp:complex list -> num -> complex list")
  override_interface "diff" (← q r"poly_diff:complex list->complex list")

  let SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm ←
    pure (fun tm => ExceptT.mk (HolCore.Tactics.prove HolBase.B tm SIMPLE_COMPLEX_ARITH_TAC))

  /- --------------------------------------------------------------------- -/
  /- Polynomials.                                                          -/
  /- --------------------------------------------------------------------- -/

  let poly ← new_recursive_definition list_RECURSION
   r"(poly [] x = Cx(&0)) /\
   (poly (CONS h t) x = h + x * poly t x)"

  /- --------------------------------------------------------------------- -/
  /- Arithmetic operations on polynomials.                                 -/
  /- --------------------------------------------------------------------- -/

  let poly_add ← new_recursive_definition list_RECURSION
   r"([] ++ l2 = l2) /\
   ((CONS h t) ++ l2 =
        (if l2 = [] then CONS h t
                    else CONS (h + HD l2) (t ++ TL l2)))"

  let poly_cmul ← new_recursive_definition list_RECURSION
   r"(c ## [] = []) /\
   (c ## (CONS h t) = CONS (c * h) (c ## t))"

  let poly_neg ← new_definition
   r"neg = (##) (--(Cx(&1)))"

  let poly_mul ← new_recursive_definition list_RECURSION
   r"([] ** l2 = []) /\
   ((CONS h t) ** l2 =
        if t = [] then h ## l2
        else (h ## l2) ++ CONS (Cx(&0)) (t ** l2))"

  let poly_exp ← new_recursive_definition num_RECURSION
   r"(p exp 0 = [Cx(&1)]) /\
   (p exp (SUC n) = p ** p exp n)"

  /- --------------------------------------------------------------------- -/
  /- Useful clausifications.                                               -/
  /- --------------------------------------------------------------------- -/

  let POLY_ADD_CLAUSES ← prove
   r"([] ++ p2 = p2) /\
   (p1 ++ [] = p1) /\
   ((CONS h1 t1) ++ (CONS h2 t2) = CONS (h1 + h2) (t1 ++ t2))"
   (REWRITE_TAC [poly_add, NOT_CONS_NIL, HD, TL] THEN
    SPEC_TAC (← q r"p1:complex list", ← q r"p1:complex list") THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [poly_add])

  let POLY_CMUL_CLAUSES ← prove
   r"(c ## [] = []) /\
   (c ## (CONS h t) = CONS (c * h) (c ## t))"
   (REWRITE_TAC [poly_cmul])

  let POLY_NEG_CLAUSES ← prove
   r"(neg [] = []) /\
   (neg (CONS h t) = CONS (--h) (neg t))"
   (REWRITE_TAC [poly_neg, POLY_CMUL_CLAUSES,
                 COMPLEX_MUL_LNEG, COMPLEX_MUL_LID])

  let POLY_MUL_CLAUSES ← prove
   r"([] ** p2 = []) /\
   ([h1] ** p2 = h1 ## p2) /\
   ((CONS h1 (CONS k1 t1)) ** p2 =
        h1 ## p2 ++ CONS (Cx(&0)) (CONS k1 t1 ** p2))"
   (REWRITE_TAC [poly_mul, NOT_CONS_NIL])

  /- --------------------------------------------------------------------- -/
  /- Various natural consequences of syntactic definitions.                -/
  /- --------------------------------------------------------------------- -/

  let POLY_ADD ← prove
   r"!p1 p2 x. poly (p1 ++ p2) x = poly p1 x + poly p2 x"
   (LIST_INDUCT_TAC THEN REWRITE_TAC [poly_add, poly, COMPLEX_ADD_LID] THEN
    LIST_INDUCT_TAC THEN
    ASM_REWRITE_TAC [NOT_CONS_NIL, HD, TL, poly, COMPLEX_ADD_RID] THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_CMUL ← prove
   r"!p c x. poly (c ## p) x = c * poly p x"
   (LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [poly, poly_cmul] THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_NEG ← prove
   r"!p x. poly (neg p) x = --(poly p x)"
   (REWRITE_TAC [poly_neg, POLY_CMUL] THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_MUL ← prove
   r"!x p1 p2. poly (p1 ** p2) x = poly p1 x * poly p2 x"
   (GEN_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC [poly_mul, poly, COMPLEX_MUL_LZERO, POLY_CMUL, POLY_ADD] THEN
    SPEC_TAC (← q r"h:complex", ← q r"h:complex") THEN
    SPEC_TAC (← q r"t:complex list", ← q r"t:complex list") THEN
    LIST_INDUCT_TAC THEN
    REWRITE_TAC [poly_mul, POLY_CMUL, POLY_ADD, poly, POLY_CMUL,
      COMPLEX_MUL_RZERO, COMPLEX_ADD_RID, NOT_CONS_NIL] THEN
    ASM_REWRITE_TAC [POLY_ADD, POLY_CMUL, poly] THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_EXP ← prove
   r"!p n x. poly (p exp n) x = (poly p x) pow n"
   (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [poly_exp, complex_pow, POLY_MUL] THEN
    REWRITE_TAC [poly] THEN SIMPLE_COMPLEX_ARITH_TAC)

  /- --------------------------------------------------------------------- -/
  /- Lemmas.                                                               -/
  /- --------------------------------------------------------------------- -/

  let POLY_ADD_RZERO ← prove
   r"!p. poly (p ++ []) = poly p"
   (REWRITE_TAC [FUN_EQ_THM, POLY_ADD, poly, COMPLEX_ADD_RID])

  let POLY_MUL_ASSOC ← prove
   r"!p q r. poly (p ** (q ** r)) = poly ((p ** q) ** r)"
   (REWRITE_TAC [FUN_EQ_THM, POLY_MUL, COMPLEX_MUL_ASSOC])

  let POLY_EXP_ADD ← prove
   r"!d n p. poly(p exp (n + d)) = poly(p exp n ** p exp d)"
   (REWRITE_TAC [FUN_EQ_THM, POLY_MUL] THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC [POLY_MUL, ADD_CLAUSES, poly_exp, poly] THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  /- --------------------------------------------------------------------- -/
  /- Key property that f(a) = 0 ==> (x - a) divides p(x). Very delicate!   -/
  /- --------------------------------------------------------------------- -/

  let POLY_LINEAR_REM ← prove
   r"!t h. ?q r. CONS h t = [r] ++ [--a; Cx(&1)] ** q"
   (LIST_INDUCT_TAC THEN REWRITE_TAC [] THENL
     [GEN_TAC THEN EXISTS_TAC (← q r"[]:complex list") THEN
      EXISTS_TAC (← q r"h:complex") THEN
      REWRITE_TAC [poly_add, poly_mul, poly_cmul, NOT_CONS_NIL] THEN
      REWRITE_TAC [HD, TL, COMPLEX_ADD_RID],
      X_GEN_TAC (← q r"k:complex") THEN
      POP_ASSUM (STRIP_ASSUME_TAC o SPEC (← q r"h:complex")) THEN
      EXISTS_TAC (← q r"CONS (r:complex) q") THEN EXISTS_TAC (← q r"r * a + k") THEN
      ASM_REWRITE_TAC [POLY_ADD_CLAUSES, POLY_MUL_CLAUSES, poly_cmul] THEN
      REWRITE_TAC [CONS_11] THEN CONJ_TAC THENL
       [SIMPLE_COMPLEX_ARITH_TAC, ALL_TAC] THEN
      SPEC_TAC (← q r"q:complex list", ← q r"q:complex list") THEN
      LIST_INDUCT_TAC THEN
      REWRITE_TAC [POLY_ADD_CLAUSES, POLY_MUL_CLAUSES, poly_cmul] THEN
      REWRITE_TAC [COMPLEX_ADD_RID, COMPLEX_MUL_LID] THEN
      REWRITE_TAC [COMPLEX_ADD_AC]])

  let POLY_LINEAR_DIVIDES ← prove
   r"!a p. (poly p a = Cx(&0)) <=> (p = []) \/ ?q. p = [--a; Cx(&1)] ** q"
   (GEN_TAC THEN LIST_INDUCT_TAC THENL
     [REWRITE_TAC [poly], ALL_TAC] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [DISJ2_TAC THEN STRIP_ASSUME_TAC (← SPEC_ALL POLY_LINEAR_REM) THEN
      EXISTS_TAC (← q r"q:complex list") THEN ASM_REWRITE_TAC [] THEN
      SUBGOAL_THEN (← q r"r = Cx(&0)") SUBST_ALL_TAC THENL
       [UNDISCH_TAC (← q r"poly (CONS h t) a = Cx(&0)") THEN
        ASM_REWRITE_TAC [] THEN REWRITE_TAC [POLY_ADD, POLY_MUL] THEN
        REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID,
                     COMPLEX_MUL_RID] THEN
        REWRITE_TAC [COMPLEX_ADD_LINV] THEN SIMPLE_COMPLEX_ARITH_TAC,
        REWRITE_TAC [poly_mul] THEN REWRITE_TAC [NOT_CONS_NIL] THEN
        SPEC_TAC (← q r"q:complex list", ← q r"q:complex list") THEN LIST_INDUCT_TAC THENL
         [REWRITE_TAC [poly_cmul, poly_add, NOT_CONS_NIL,
                       HD, TL, COMPLEX_ADD_LID],
          REWRITE_TAC [poly_cmul, poly_add, NOT_CONS_NIL,
                       HD, TL, COMPLEX_ADD_LID]]],
      ASM_REWRITE_TAC [] THEN REWRITE_TAC [poly],
      ASM_REWRITE_TAC [] THEN REWRITE_TAC [poly] THEN
      REWRITE_TAC [POLY_MUL] THEN REWRITE_TAC [poly] THEN
      REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID, COMPLEX_MUL_RID] THEN
      REWRITE_TAC [COMPLEX_ADD_LINV] THEN SIMPLE_COMPLEX_ARITH_TAC])

  /- --------------------------------------------------------------------- -/
  /- Thanks to the finesse of the above, we can use length rather than     -/
  /- degree.                                                               -/
  /- --------------------------------------------------------------------- -/

  let POLY_LENGTH_MUL ← prove
   r"!q. LENGTH([--a; Cx(&1)] ** q) = SUC(LENGTH q)"
   (← do
    let lemma ← prove
     r"!p h k a. LENGTH (k ## p ++ CONS h (a ## p)) = SUC(LENGTH p)"
     (LIST_INDUCT_TAC THEN
      ASM_REWRITE_TAC [poly_cmul, POLY_ADD_CLAUSES, LENGTH])
    pure (REWRITE_TAC [poly_mul, NOT_CONS_NIL, lemma]))

  /- --------------------------------------------------------------------- -/
  /- Thus a nontrivial polynomial of degree n has no more than n roots.    -/
  /- --------------------------------------------------------------------- -/

  let POLY_ROOTS_INDEX_LEMMA ← prove
   r"!n. !p. ~(poly p = poly []) /\ (LENGTH p = n)
           ==> ?i. !x. (poly p x = Cx(&0)) ==> ?m. m <= n /\ (x = i m)"
   (INDUCT_TAC THENL
     [REWRITE_TAC [LENGTH_EQ_NIL] THEN MESON_TAC [],
      REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"?a. poly p a = Cx(&0)") THENL
       [UNDISCH_TAC (← q r"?a. poly p a = Cx(&0)") THEN
        DISCH_THEN (CHOOSE_THEN MP_TAC) THEN
        GEN_REWRITE_TAC LAND_CONV [POLY_LINEAR_DIVIDES] THEN
        DISCH_THEN (DISJ_CASES_THEN MP_TAC) THENL [ASM_MESON_TAC [], ALL_TAC] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"q:complex list") SUBST_ALL_TAC) THEN
        FIRST_ASSUM (undischCheck (fun c => pure (is_forall c))) THEN
        UNDISCH_TAC (← q r"~(poly ([-- a; Cx(&1)] ** q) = poly [])") THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC [POLY_LENGTH_MUL, SUC_INJ] THEN
        DISCH_TAC THEN ASM_CASES_TAC (← q r"poly q = poly []") THENL
         [ASM_REWRITE_TAC [POLY_MUL, poly, COMPLEX_MUL_RZERO, FUN_EQ_THM],
          DISCH_THEN (K ALL_TAC)] THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"q:complex list")) THEN ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_TAC (← q r"i:num->complex")) THEN
        EXISTS_TAC (← q r"\m. if m = SUC n then a:complex else i m") THEN
        REWRITE_TAC [POLY_MUL, LE, COMPLEX_ENTIRE] THEN
        X_GEN_TAC (← q r"x:complex") THEN DISCH_THEN (DISJ_CASES_THEN MP_TAC) THENL
         [DISCH_THEN (fun th => tactic_of do
           pure (EXISTS_TAC (← q r"SUC n") THEN MP_TAC th)) THEN
          REWRITE_TAC [poly] THEN SIMPLE_COMPLEX_ARITH_TAC,
          DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN
          DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC) THEN
          EXISTS_TAC (← q r"m:num") THEN ASM_REWRITE_TAC [] THEN
          COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
          UNDISCH_TAC (← q r"m:num <= n") THEN ASM_REWRITE_TAC [] THEN ARITH_TAC],
        UNDISCH_TAC (← q r"~(?a. poly p a = Cx(&0))") THEN
        REWRITE_TAC [NOT_EXISTS_THM] THEN DISCH_TAC THEN ASM_REWRITE_TAC []]])

  let POLY_ROOTS_INDEX_LENGTH ← prove
   r"!p. ~(poly p = poly [])
       ==> ?i. !x. (poly p(x) = Cx(&0)) ==> ?n. n <= LENGTH p /\ (x = i n)"
   (MESON_TAC [POLY_ROOTS_INDEX_LEMMA])

  let POLY_ROOTS_FINITE_LEMMA ← prove
   r"!p. ~(poly p = poly [])
       ==> ?N i. !x. (poly p(x) = Cx(&0)) ==> ?n:num. n < N /\ (x = i n)"
   (MESON_TAC [POLY_ROOTS_INDEX_LENGTH, LT_SUC_LE])

  let FINITE_LEMMA ← prove
   r"!i N P. (!x. P x ==> ?n:num. n < N /\ (x = i n))
           ==> ?a. !x. P x ==> norm(x) < a"
   (GEN_TAC THEN ONCE_REWRITE_TAC [RIGHT_IMP_EXISTS_THM] THEN INDUCT_TAC THENL
     [REWRITE_TAC [LT] THEN MESON_TAC [], ALL_TAC] THEN
    X_GEN_TAC (← q r"P:complex->bool") THEN
    POP_ASSUM (MP_TAC o SPEC (← q r"\z. P z /\ ~(z = (i:num->complex) N)")) THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"a:real")) THEN
    EXISTS_TAC (← q r"abs(a) + norm(i(N:num)) + &1") THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC [LT] THEN
    SUBGOAL_THEN (← q r"(!x. norm(x) < abs(a) + norm(x) + &1) /\
                (!x y. norm(x) < a ==> norm(x) < abs(a) + norm(y) + &1)")
     (fun th => MP_TAC th THEN MESON_TAC []) THEN
    CONJ_TAC THENL [REAL_ARITH_TAC, ALL_TAC] THEN
    REPEAT GEN_TAC THEN MP_TAC (← SPEC (← q r"y:complex") COMPLEX_NORM_POS) THEN
    REAL_ARITH_TAC)

  let POLY_ROOTS_FINITE ← prove
   r"!p. ~(poly p = poly []) <=>
       ?N i. !x. (poly p(x) = Cx(&0)) ==> ?n:num. n < N /\ (x = i n)"
   (← do
    let r1 ← REAL_ARITH (← q r"~(abs(x) < x)")
    pure (GEN_TAC THEN EQ_TAC THEN REWRITE_TAC [POLY_ROOTS_FINITE_LEMMA] THEN
    REWRITE_TAC [FUN_EQ_THM, LEFT_IMP_EXISTS_THM, NOT_FORALL_THM, poly] THEN
    MP_TAC (← GENL [← q r"i:num->complex", ← q r"N:num"]
     (← SPECL [← q r"i:num->complex", ← q r"N:num", ← q r"\x. poly p x = Cx(&0)"]
           FINITE_LEMMA)) THEN
    REWRITE_TAC [] THEN MESON_TAC [r1, COMPLEX_NORM_CX]))

  /- --------------------------------------------------------------------- -/
  /- Hence get entirety and cancellation for polynomials.                  -/
  /- --------------------------------------------------------------------- -/

  let POLY_ENTIRE_LEMMA ← prove
   r"!p q. ~(poly p = poly []) /\ ~(poly q = poly [])
         ==> ~(poly (p ** q) = poly [])"
   (← do
    let a1 ← ARITH_RULE (← q r"~(m + n < m:num)")
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [POLY_ROOTS_FINITE] THEN
    DISCH_THEN (CONJUNCTS_THEN MP_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"N2:num") (X_CHOOSE_TAC (← q r"i2:num->complex"))) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"N1:num") (X_CHOOSE_TAC (← q r"i1:num->complex"))) THEN
    EXISTS_TAC (← q r"N1 + N2:num") THEN
    EXISTS_TAC (← q r"\n:num. if n < N1 then i1(n):complex else i2(n - N1)") THEN
    X_GEN_TAC (← q r"x:complex") THEN REWRITE_TAC [COMPLEX_ENTIRE, POLY_MUL] THEN
    DISCH_THEN (DISJ_CASES_THEN (ANTE_RES_THEN (X_CHOOSE_TAC (← q r"n:num")))) THENL
     [EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN
      FIRST_ASSUM (MP_TAC o CONJUNCT1) THEN ARITH_TAC,
      EXISTS_TAC (← q r"N1 + n:num") THEN ASM_REWRITE_TAC [LT_ADD_LCANCEL] THEN
      REWRITE_TAC [a1] THEN
      AP_TERM_TAC THEN ARITH_TAC]))

  let POLY_ENTIRE ← prove
   r"!p q. (poly (p ** q) = poly []) <=>
         (poly p = poly []) \/ (poly q = poly [])"
   (REPEAT GEN_TAC THEN EQ_TAC THENL
     [MESON_TAC [POLY_ENTIRE_LEMMA],
      REWRITE_TAC [FUN_EQ_THM, POLY_MUL] THEN
      STRIP_TAC THEN
      ASM_REWRITE_TAC [COMPLEX_MUL_RZERO, COMPLEX_MUL_LZERO, poly]])

  let POLY_MUL_LCANCEL ← prove
   r"!p q r. (poly (p ** q) = poly (p ** r)) <=>
           (poly p = poly []) \/ (poly q = poly r)"
   (← do
    let lemma1 ← prove
     r"!p q. (poly (p ++ neg q) = poly []) <=> (poly p = poly q)"
     (← do
      let s1 ← SIMPLE_COMPLEX_ARITH (← q r"(p + --q = Cx(&0)) <=> (p = q)")
      pure (REWRITE_TAC [FUN_EQ_THM, POLY_ADD, POLY_NEG, poly] THEN
      REWRITE_TAC [s1]))
    let lemma2 ← prove
     r"!p q r. poly (p ** q ++ neg(p ** r)) = poly (p ** (q ++ neg(r)))"
     (REWRITE_TAC [FUN_EQ_THM, POLY_ADD, POLY_NEG, POLY_MUL] THEN
      SIMPLE_COMPLEX_ARITH_TAC)
    pure (ONCE_REWRITE_TAC [← GSYM lemma1] THEN
    REWRITE_TAC [lemma2, POLY_ENTIRE] THEN
    REWRITE_TAC [lemma1]))

  let POLY_EXP_EQ_0 ← prove
   r"!p n. (poly (p exp n) = poly []) <=> (poly p = poly []) /\ ~(n = 0)"
   (REPEAT GEN_TAC THEN REWRITE_TAC [FUN_EQ_THM, poly] THEN
    REWRITE_TAC [LEFT_AND_FORALL_THM] THEN AP_TERM_TAC THEN ABS_TAC THEN
    SPEC_TAC (← q r"n:num", ← q r"n:num") THEN INDUCT_TAC THEN
    REWRITE_TAC [poly_exp, poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID,
      CX_INJ, REAL_OF_NUM_EQ, ARITH, NOT_SUC] THEN
    ASM_REWRITE_TAC [POLY_MUL, poly, COMPLEX_ENTIRE] THEN
    CONV_TAC (fun t => (TAUT t).run))

  let POLY_PRIME_EQ_0 ← prove
   r"!a. ~(poly [a ; Cx(&1)] = poly [])"
   (GEN_TAC THEN REWRITE_TAC [FUN_EQ_THM, poly] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&1) - a")) THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_EXP_PRIME_EQ_0 ← prove
   r"!a n. ~(poly ([a ; Cx(&1)] exp n) = poly [])"
   (MESON_TAC [POLY_EXP_EQ_0, POLY_PRIME_EQ_0])

  /- --------------------------------------------------------------------- -/
  /- Can also prove a more "constructive" notion of polynomial being       -/
  /- trivial.                                                              -/
  /- --------------------------------------------------------------------- -/

  let POLY_ZERO_LEMMA ← prove
   r"!h t. (poly (CONS h t) = poly []) ==> (h = Cx(&0)) /\ (poly t = poly [])"
   (← do
    let lemma ← REWRITE_RULE [FUN_EQ_THM, poly] POLY_ROOTS_FINITE
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [FUN_EQ_THM, poly] THEN
    ASM_CASES_TAC (← q r"h = Cx(&0)") THEN ASM_REWRITE_TAC [] THENL
     [REWRITE_TAC [COMPLEX_ADD_LID],
      DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&0)")) THEN
      POP_ASSUM MP_TAC THEN SIMPLE_COMPLEX_ARITH_TAC] THEN
    CONV_TAC CONTRAPOS_CONV THEN
    DISCH_THEN (MP_TAC o REWRITE_RULE [lemma]) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") (X_CHOOSE_TAC (← q r"i:num->complex"))) THEN
    MP_TAC (← SPECL
      [← q r"i:num->complex", ← q r"N:num", ← q r"\x. poly t x = Cx(&0)"] FINITE_LEMMA) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"a:real")) THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"Cx(abs(a) + &1)")) THEN
    REWRITE_TAC [COMPLEX_ENTIRE, DE_MORGAN_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC [CX_INJ] THEN REAL_ARITH_TAC,
      DISCH_THEN (MP_TAC o MATCH_MP
       (← ASSUME (← q r"!x. (poly t x = Cx(&0)) ==> norm(x) < a"))) THEN
      REWRITE_TAC [COMPLEX_NORM_CX] THEN REAL_ARITH_TAC]))

  let POLY_ZERO ← prove
   r"!p. (poly p = poly []) <=> ALL (\c. c = Cx(&0)) p"
   (LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [ALL] THEN EQ_TAC THENL
     [DISCH_THEN (MP_TAC o MATCH_MP POLY_ZERO_LEMMA) THEN ASM_REWRITE_TAC [],
      POP_ASSUM (SUBST1_TAC o SYM) THEN STRIP_TAC THEN
      ASM_REWRITE_TAC [FUN_EQ_THM, poly] THEN SIMPLE_COMPLEX_ARITH_TAC])

  /- --------------------------------------------------------------------- -/
  /- Basics of divisibility.                                               -/
  /- --------------------------------------------------------------------- -/

  let divides ← new_definition
   r"p1 divides p2 <=> ?q. poly p2 = poly (p1 ** q)"

  let POLY_PRIMES ← prove
   r"!a p q. [a; Cx(&1)] divides (p ** q) <=>
           [a; Cx(&1)] divides p \/ [a; Cx(&1)] divides q"
   (REPEAT GEN_TAC THEN REWRITE_TAC [divides, POLY_MUL, FUN_EQ_THM, poly] THEN
    REWRITE_TAC [COMPLEX_MUL_RZERO, COMPLEX_ADD_RID, COMPLEX_MUL_RID] THEN
    EQ_TAC THENL
     [DISCH_THEN (X_CHOOSE_THEN (← q r"r:complex list") (MP_TAC o SPEC (← q r"--a"))) THEN
      REWRITE_TAC [COMPLEX_ENTIRE, ← GSYM complex_sub,
                   COMPLEX_SUB_REFL, COMPLEX_MUL_LZERO] THEN
      DISCH_THEN DISJ_CASES_TAC THENL [DISJ1_TAC, DISJ2_TAC] THEN
      (POP_ASSUM (MP_TAC o REWRITE_RULE [POLY_LINEAR_DIVIDES]) THEN
       REWRITE_TAC [COMPLEX_NEG_NEG] THEN
       DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC
          (X_CHOOSE_THEN (← q r"s:complex list") SUBST_ALL_TAC)) THENL
        [EXISTS_TAC (← q r"[]:complex list") THEN REWRITE_TAC [poly, COMPLEX_MUL_RZERO],
         EXISTS_TAC (← q r"s:complex list") THEN GEN_TAC THEN
         REWRITE_TAC [POLY_MUL, poly] THEN SIMPLE_COMPLEX_ARITH_TAC]),
      DISCH_THEN (DISJ_CASES_THEN (X_CHOOSE_TAC (← q r"s:complex list"))) THEN
      ASM_REWRITE_TAC [] THENL
       [EXISTS_TAC (← q r"s ** q"), EXISTS_TAC (← q r"p ** s")] THEN
      GEN_TAC THEN REWRITE_TAC [POLY_MUL] THEN SIMPLE_COMPLEX_ARITH_TAC])

  let POLY_DIVIDES_REFL ← prove
   r"!p. p divides p"
   (GEN_TAC THEN REWRITE_TAC [divides] THEN EXISTS_TAC (← q r"[Cx(&1)]") THEN
    REWRITE_TAC [FUN_EQ_THM, POLY_MUL, poly] THEN SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_DIVIDES_TRANS ← prove
   r"!p q r. p divides q /\ q divides r ==> p divides r"
   (REPEAT GEN_TAC THEN REWRITE_TAC [divides] THEN
    DISCH_THEN (CONJUNCTS_THEN MP_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"s:complex list") ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:complex list") ASSUME_TAC) THEN
    EXISTS_TAC (← q r"t ** s") THEN
    ASM_REWRITE_TAC [FUN_EQ_THM, POLY_MUL, COMPLEX_MUL_ASSOC])

  let POLY_DIVIDES_EXP ← prove
   r"!p m n. m <= n ==> (p exp m) divides (p exp n)"
   (REPEAT GEN_TAC THEN REWRITE_TAC [LE_EXISTS] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"d:num") SUBST1_TAC) THEN
    SPEC_TAC (← q r"d:num", ← q r"d:num") THEN INDUCT_TAC THEN
    REWRITE_TAC [ADD_CLAUSES, POLY_DIVIDES_REFL] THEN
    MATCH_MP_TAC POLY_DIVIDES_TRANS THEN
    EXISTS_TAC (← q r"p exp (m + d)") THEN ASM_REWRITE_TAC [] THEN
    REWRITE_TAC [divides] THEN EXISTS_TAC (← q r"p:complex list") THEN
    REWRITE_TAC [poly_exp, FUN_EQ_THM, POLY_MUL] THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_EXP_DIVIDES ← prove
   r"!p q m n. (p exp n) divides q /\ m <= n ==> (p exp m) divides q"
   (MESON_TAC [POLY_DIVIDES_TRANS, POLY_DIVIDES_EXP])

  let POLY_DIVIDES_ADD ← prove
   r"!p q r. p divides q /\ p divides r ==> p divides (q ++ r)"
   (REPEAT GEN_TAC THEN REWRITE_TAC [divides] THEN
    DISCH_THEN (CONJUNCTS_THEN MP_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"s:complex list") ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:complex list") ASSUME_TAC) THEN
    EXISTS_TAC (← q r"t ++ s") THEN
    ASM_REWRITE_TAC [FUN_EQ_THM, POLY_ADD, POLY_MUL] THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_DIVIDES_SUB ← prove
   r"!p q r. p divides q /\ p divides (q ++ r) ==> p divides r"
   (REPEAT GEN_TAC THEN REWRITE_TAC [divides] THEN
    DISCH_THEN (CONJUNCTS_THEN MP_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"s:complex list") ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:complex list") ASSUME_TAC) THEN
    EXISTS_TAC (← q r"s ++ neg(t)") THEN
    POP_ASSUM_LIST (MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC [FUN_EQ_THM, POLY_ADD, POLY_MUL, POLY_NEG] THEN
    DISCH_THEN (STRIP_ASSUME_TAC o GSYM) THEN
    REWRITE_TAC [COMPLEX_ADD_LDISTRIB, COMPLEX_MUL_RNEG] THEN
    ASM_REWRITE_TAC [] THEN SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_DIVIDES_SUB2 ← prove
   r"!p q r. p divides r /\ p divides (q ++ r) ==> p divides q"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC POLY_DIVIDES_SUB THEN
    EXISTS_TAC (← q r"r:complex list") THEN ASM_REWRITE_TAC [] THEN
    UNDISCH_TAC (← q r"p divides (q ++ r)") THEN
    REWRITE_TAC [divides, POLY_ADD, FUN_EQ_THM, POLY_MUL] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"s:complex list")) THEN
    EXISTS_TAC (← q r"s:complex list") THEN
    X_GEN_TAC (← q r"x:complex") THEN POP_ASSUM (MP_TAC o SPEC (← q r"x:complex")) THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  let POLY_DIVIDES_ZERO ← prove
   r"!p q. (poly p = poly []) ==> q divides p"
   (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [divides] THEN
    EXISTS_TAC (← q r"[]:complex list") THEN
    ASM_REWRITE_TAC [FUN_EQ_THM, POLY_MUL, poly, COMPLEX_MUL_RZERO])

  -- @@RETURN BEGIN
  return { SIMPLE_COMPLEX_ARITH, poly, poly_add, poly_cmul, poly_neg, poly_mul, poly_exp,
           POLY_ADD_CLAUSES, POLY_CMUL_CLAUSES, POLY_NEG_CLAUSES, POLY_MUL_CLAUSES,
           POLY_ADD, POLY_CMUL, POLY_NEG, POLY_MUL, POLY_EXP, POLY_ADD_RZERO,
           POLY_MUL_ASSOC, POLY_EXP_ADD, POLY_LINEAR_REM, POLY_LINEAR_DIVIDES,
           POLY_LENGTH_MUL, POLY_ROOTS_INDEX_LEMMA, POLY_ROOTS_INDEX_LENGTH,
           POLY_ROOTS_FINITE_LEMMA, FINITE_LEMMA, POLY_ROOTS_FINITE, POLY_ENTIRE_LEMMA,
           POLY_ENTIRE, POLY_MUL_LCANCEL, POLY_EXP_EQ_0, POLY_PRIME_EQ_0,
           POLY_EXP_PRIME_EQ_0, POLY_ZERO_LEMMA, POLY_ZERO, divides, POLY_PRIMES,
           POLY_DIVIDES_REFL, POLY_DIVIDES_TRANS, POLY_DIVIDES_EXP, POLY_EXP_DIVIDES,
           POLY_DIVIDES_ADD, POLY_DIVIDES_SUB, POLY_DIVIDES_SUB2, POLY_DIVIDES_ZERO }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- The order of a root, its definition and composition properties,          -/
/- normalization, degree, the bound of order by degree, finiteness of roots  -/
/- as a set, and the conversions on polynomials with rational coefficients.  -/
/- (cpoly.ml 479-977)                                                        -/
/- ------------------------------------------------------------------------- -/

structure Order where
  -- @@FIELDS
  POLY_ORDER_EXISTS : thm
  POLY_ORDER : thm
  order : thm
  ORDER : thm
  ORDER_THM : thm
  ORDER_UNIQUE : thm
  ORDER_POLY : thm
  ORDER_ROOT : thm
  ORDER_DIVIDES : thm
  ORDER_DECOMP : thm
  ORDER_MUL : thm
  normalize : thm
  POLY_NORMALIZE : thm
  LENGTH_NORMALIZE_LE : thm
  degree : thm
  DEGREE_ZERO : thm
  POLY_CONS_EQ : thm
  POLY_NORMALIZE_ZERO : thm
  POLY_NORMALIZE_EQ_LEMMA : thm
  POLY_NORMALIZE_EQ : thm
  DEGREE_WELLDEF : thm
  NORMALIZE_EQ : thm
  NORMAL_DEGREE : thm
  LAST_LINEAR_MUL_LEMMA : thm
  LAST_LINEAR_MUL : thm
  NORMAL_NORMALIZE : thm
  LINEAR_MUL_DEGREE : thm
  LINEAR_POW_MUL_DEGREE : thm
  ORDER_DEGREE : thm
  POLY_ROOTS_FINITE_SET : thm
  COMPLEX_RAT_MUL_CONV : ioconv
  COMPLEX_RAT_ADD_CONV : ioconv
  COMPLEX_RAT_EQ_CONV : ioconv
  POLY_CMUL_CONV : ioconv
  POLY_ADD_CONV : ioconv
  POLY_MUL_CONV : ioconv
  POLY_NORMALIZE_CONV : ioconv
  deriving Inhabited

/-- cpoly.ml's `POLY_CMUL_CONV` (the inner `let rec`). -/
partial def loc_POLY_CMUL_CONV (cmul_conv0 cmul_conv1 COMPLEX_RAT_MUL_CONV : ioconv) :
    ioconv := fun tm =>
 (cmul_conv0 ORELSEC
  (cmul_conv1 THENC
   LAND_CONV COMPLEX_RAT_MUL_CONV THENC
   RAND_CONV (loc_POLY_CMUL_CONV cmul_conv0 cmul_conv1 COMPLEX_RAT_MUL_CONV))) tm

/-- cpoly.ml's `POLY_ADD_CONV` (the inner `let rec`). -/
partial def loc_POLY_ADD_CONV (add_conv0 add_conv1 COMPLEX_RAT_ADD_CONV : ioconv) :
    ioconv := fun tm =>
 (add_conv0 ORELSEC
  (add_conv1 THENC
   LAND_CONV COMPLEX_RAT_ADD_CONV THENC
   RAND_CONV (loc_POLY_ADD_CONV add_conv0 add_conv1 COMPLEX_RAT_ADD_CONV))) tm

/-- cpoly.ml's `POLY_MUL_CONV` (the inner `let rec`); it uses the top-level
    `POLY_CMUL_CONV` and `POLY_ADD_CONV`, passed in as `cmul`, `add`. -/
partial def loc_POLY_MUL_CONV (mul_conv0 mul_conv1 mul_conv2 cmul add : ioconv) :
    ioconv := fun tm =>
 (mul_conv0 ORELSEC
  (mul_conv1 THENC cmul) ORELSEC
  (mul_conv2 THENC
   LAND_CONV cmul THENC
   RAND_CONV (RAND_CONV (loc_POLY_MUL_CONV mul_conv0 mul_conv1 mul_conv2 cmul add)) THENC
   add)) tm

/-- cpoly.ml's `POLY_NORMALIZE_CONV` (the inner `let rec`). -/
partial def loc_POLY_NORMALIZE_CONV
    (norm_conv0 norm_conv1 norm_conv2 COMPLEX_RAT_EQ_CONV : ioconv) : ioconv := fun tm =>
 (norm_conv0 ORELSEC
  (norm_conv1 THENC
   RAND_CONV (loc_POLY_NORMALIZE_CONV norm_conv0 norm_conv1 norm_conv2 COMPLEX_RAT_EQ_CONV) THENC
   BETA_CONV THENC
   RATOR_CONV (RAND_CONV (RATOR_CONV (LAND_CONV COMPLEX_RAT_EQ_CONV))) THENC
   norm_conv2)) tm

@[nospecialize]
def setupOrder [HolBase] (D : CPolyDeps) (BBasics : Basics) :
    ExceptT String IO Order := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, LIST_INDUCT_TAC, MESON_TAC,
        REAL_RAT_ADD_CONV, REAL_RAT_EQ_CONV, REAL_RAT_MUL_CONV,
        SIMPLE_COMPLEX_ARITH_TAC, new_definition, new_recursive_definition,
        prove_recursive_functions_exist, .. } := D
  let { ADD_CLAUSES, ALL, ARITH, COMPLEX_ADD_LID, COMPLEX_ADD_RID, COMPLEX_MUL_AC,
        COMPLEX_MUL_LID, COMPLEX_MUL_LNEG, COMPLEX_MUL_RZERO, COMPLEX_NEG_NEG,
        COND_CLAUSES, CX_ADD, CX_INJ, CX_MUL, DE_MORGAN_THM, EQ_IMP, EQ_REFL, EQ_TRANS,
        EXTENSION, FINITE_RULES, FINITE_SUBSET, FUN_EQ_THM, HD, IN_ELIM_THM, IN_INSERT,
        LAST, LENGTH, LENGTH_EQ_NIL, LE_REFL, LE_SUC, LE_SUC_LT, LT, LT_CASES,
        NOT_CONS_NIL, NOT_IN_EMPTY, NOT_LE, NOT_SUC, PRE, REAL_OF_NUM_EQ,
        SELECT_UNIQUE, SUBSET, SUC_INJ, TL, list_INDUCT, list_RECURSION, num_RECURSION, .. } := D.core1
  let { POLY_ADD, POLY_ADD_CLAUSES, POLY_ENTIRE, POLY_EXP_ADD, POLY_EXP_DIVIDES,
        POLY_EXP_PRIME_EQ_0, POLY_LENGTH_MUL, POLY_LINEAR_DIVIDES, POLY_MUL,
        POLY_MUL_ASSOC, POLY_MUL_CLAUSES, POLY_MUL_LCANCEL, POLY_NEG, POLY_PRIMES,
        POLY_ROOTS_FINITE, POLY_ZERO, POLY_ZERO_LEMMA, SIMPLE_COMPLEX_ARITH, divides,
        poly, poly_add, poly_cmul, poly_exp, poly_mul, poly_neg, .. } := BBasics
  -- @@SCOPE END

  /- --------------------------------------------------------------------- -/
  /- At last, we can consider the order of a root.                         -/
  /- --------------------------------------------------------------------- -/

  let POLY_ORDER_EXISTS ← prove
   r"!a d. !p. (LENGTH p = d) /\ ~(poly p = poly [])
             ==> ?n. ([--a; Cx(&1)] exp n) divides p /\
                     ~(([--a; Cx(&1)] exp (SUC n)) divides p)"
   (← do
    let pt ← q
      r"(!p q. mulexp 0 p q = q) /\
     (!p q n. mulexp (SUC n) p q = p ** (mulexp n p q))"
    pure (GEN_TAC THEN
    (fun g => tactic_of (do
       pure (STRIP_ASSUME_TAC (← prove_recursive_functions_exist num_RECURSION pt))) g)
      THEN
    SUBGOAL_THEN
     (← q r"!d. !p. (LENGTH p = d) /\ ~(poly p = poly [])
           ==> ?n q. (p = mulexp (n:num) [--a; Cx(&1)] q) /\
                     ~(poly q a = Cx(&0))")
    MP_TAC THENL
     [INDUCT_TAC THENL
       [REWRITE_TAC [LENGTH_EQ_NIL] THEN MESON_TAC [], ALL_TAC] THEN
      X_GEN_TAC (← q r"p:complex list") THEN
      ASM_CASES_TAC (← q r"poly p a = Cx(&0)") THENL
       [STRIP_TAC THEN UNDISCH_TAC (← q r"poly p a = Cx(&0)") THEN
        DISCH_THEN (MP_TAC o REWRITE_RULE [POLY_LINEAR_DIVIDES]) THEN
        DISCH_THEN (DISJ_CASES_THEN MP_TAC) THENL [ASM_MESON_TAC [], ALL_TAC] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"q:complex list") SUBST_ALL_TAC) THEN
        UNDISCH_TAC
         (← q r"!p. (LENGTH p = d) /\ ~(poly p = poly [])
            ==> ?n q. (p = mulexp (n:num) [--a; Cx(&1)] q) /\
                      ~(poly q a = Cx(&0))") THEN
        DISCH_THEN (MP_TAC o SPEC (← q r"q:complex list")) THEN
        RULE_ASSUM_TAC (REWRITE_RULE [POLY_LENGTH_MUL, POLY_ENTIRE,
          DE_MORGAN_THM, SUC_INJ]) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q r"n:num")
         (X_CHOOSE_THEN (← q r"s:complex list") STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC (← q r"SUC n") THEN EXISTS_TAC (← q r"s:complex list") THEN
        ASM_REWRITE_TAC [],
        STRIP_TAC THEN EXISTS_TAC (← q r"0") THEN EXISTS_TAC (← q r"p:complex list") THEN
        ASM_REWRITE_TAC []],
      DISCH_TAC THEN REPEAT GEN_TAC THEN
      DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"n:num")
         (X_CHOOSE_THEN (← q r"s:complex list") STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC (← q r"n:num") THEN ASM_REWRITE_TAC [] THEN
      REWRITE_TAC [divides] THEN CONJ_TAC THENL
       [EXISTS_TAC (← q r"s:complex list") THEN
        SPEC_TAC (← q r"n:num", ← q r"n:num") THEN INDUCT_TAC THEN
        ASM_REWRITE_TAC [poly_exp, FUN_EQ_THM, POLY_MUL, poly] THEN
        SIMPLE_COMPLEX_ARITH_TAC,
        DISCH_THEN (X_CHOOSE_THEN (← q r"r:complex list") MP_TAC) THEN
        SPEC_TAC (← q r"n:num", ← q r"n:num") THEN INDUCT_TAC THEN
        ASM_REWRITE_TAC [] THENL
         [UNDISCH_TAC (← q r"~(poly s a = Cx(&0))") THEN CONV_TAC CONTRAPOS_CONV THEN
          REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
          REWRITE_TAC [poly, poly_exp, POLY_MUL] THEN SIMPLE_COMPLEX_ARITH_TAC,
          REWRITE_TAC [] THEN ONCE_ASM_REWRITE_TAC [] THEN
          ONCE_REWRITE_TAC [poly_exp] THEN
          REWRITE_TAC [← GSYM POLY_MUL_ASSOC, POLY_MUL_LCANCEL] THEN
          REWRITE_TAC [DE_MORGAN_THM] THEN CONJ_TAC THENL
           [REWRITE_TAC [FUN_EQ_THM] THEN
            DISCH_THEN (MP_TAC o SPEC (← q r"a + Cx(&1)")) THEN
            REWRITE_TAC [poly] THEN SIMPLE_COMPLEX_ARITH_TAC,
            DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN REWRITE_TAC []]]]]))

  let POLY_ORDER ← prove
   r"!p a. ~(poly p = poly [])
         ==> ?!n. ([--a; Cx(&1)] exp n) divides p /\
                      ~(([--a; Cx(&1)] exp (SUC n)) divides p)"
   (MESON_TAC [POLY_ORDER_EXISTS, POLY_EXP_DIVIDES, LE_SUC_LT, LT_CASES])

  /- --------------------------------------------------------------------- -/
  /- Definition of order.                                                  -/
  /- --------------------------------------------------------------------- -/

  let order ← new_definition
   r"order a p = @n. ([--a; Cx(&1)] exp n) divides p /\
                   ~(([--a; Cx(&1)] exp (SUC n)) divides p)"

  let ORDER ← prove
   r"!p a n. ([--a; Cx(&1)] exp n) divides p /\
           ~(([--a; Cx(&1)] exp (SUC n)) divides p) <=>
           (n = order a p) /\
           ~(poly p = poly [])"
   (REPEAT GEN_TAC THEN REWRITE_TAC [order] THEN
    EQ_TAC THEN STRIP_TAC THENL
     [SUBGOAL_THEN (← q r"~(poly p = poly [])") ASSUME_TAC THENL
       [FIRST_ASSUM (undischCheck (fun c => pure (is_neg c))) THEN
        CONV_TAC CONTRAPOS_CONV THEN REWRITE_TAC [divides] THEN
        DISCH_THEN SUBST1_TAC THEN EXISTS_TAC (← q r"[]:complex list") THEN
        REWRITE_TAC [FUN_EQ_THM, POLY_MUL, poly, COMPLEX_MUL_RZERO],
        ASM_REWRITE_TAC [] THEN CONV_TAC SYM_CONV THEN
        MATCH_MP_TAC SELECT_UNIQUE THEN REWRITE_TAC []],
      ONCE_ASM_REWRITE_TAC [] THEN CONV_TAC SELECT_CONV] THEN
    ASM_MESON_TAC [POLY_ORDER])

  let ORDER_THM ← prove
   r"!p a. ~(poly p = poly [])
         ==> ([--a; Cx(&1)] exp (order a p)) divides p /\
             ~(([--a; Cx(&1)] exp (SUC(order a p))) divides p)"
   (MESON_TAC [ORDER])

  let ORDER_UNIQUE ← prove
   r"!p a n. ~(poly p = poly []) /\
           ([--a; Cx(&1)] exp n) divides p /\
           ~(([--a; Cx(&1)] exp (SUC n)) divides p)
           ==> (n = order a p)"
   (MESON_TAC [ORDER])

  let ORDER_POLY ← prove
   r"!p q a. (poly p = poly q) ==> (order a p = order a q)"
   (REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC [order, divides, FUN_EQ_THM, POLY_MUL])

  let ORDER_ROOT ← prove
   r"!p a. (poly p a = Cx(&0)) <=> (poly p = poly []) \/ ~(order a p = 0)"
   (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"poly p = poly []") THEN
    ASM_REWRITE_TAC [poly] THEN EQ_TAC THENL
     [DISCH_THEN (MP_TAC o REWRITE_RULE [POLY_LINEAR_DIVIDES]) THEN
      ASM_CASES_TAC (← q r"p:complex list = []") THENL [ASM_MESON_TAC [], ALL_TAC] THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"q:complex list") SUBST_ALL_TAC) THEN DISCH_TAC THEN
      FIRST_ASSUM (MP_TAC o SPEC (← q r"a:complex") o MATCH_MP ORDER_THM) THEN
      ASM_REWRITE_TAC [poly_exp, DE_MORGAN_THM] THEN DISJ2_TAC THEN
      REWRITE_TAC [divides] THEN EXISTS_TAC (← q r"q:complex list") THEN
      REWRITE_TAC [FUN_EQ_THM, POLY_MUL, poly] THEN SIMPLE_COMPLEX_ARITH_TAC,
      DISCH_TAC THEN
      FIRST_ASSUM (MP_TAC o SPEC (← q r"a:complex") o MATCH_MP ORDER_THM) THEN
      UNDISCH_TAC (← q r"~(order a p = 0)") THEN
      SPEC_TAC (← q r"order a p", ← q r"n:num") THEN
      INDUCT_TAC THEN ASM_REWRITE_TAC [poly_exp, NOT_SUC] THEN
      DISCH_THEN (MP_TAC o CONJUNCT1) THEN REWRITE_TAC [divides] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"s:complex list") SUBST1_TAC) THEN
      REWRITE_TAC [POLY_MUL, poly] THEN SIMPLE_COMPLEX_ARITH_TAC])

  let ORDER_DIVIDES ← prove
   r"!p a n. ([--a; Cx(&1)] exp n) divides p <=>
           (poly p = poly []) \/ n <= order a p"
   (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"poly p = poly []") THEN
    ASM_REWRITE_TAC [] THENL
     [ASM_REWRITE_TAC [divides] THEN EXISTS_TAC (← q r"[]:complex list") THEN
      REWRITE_TAC [FUN_EQ_THM, POLY_MUL, poly, COMPLEX_MUL_RZERO],
      ASM_MESON_TAC [ORDER_THM, POLY_EXP_DIVIDES, NOT_LE, LE_SUC_LT]])

  let ORDER_DECOMP ← prove
   r"!p a. ~(poly p = poly [])
         ==> ?q. (poly p = poly (([--a; Cx(&1)] exp (order a p)) ** q)) /\
                 ~([--a; Cx(&1)] divides q)"
   (REPEAT STRIP_TAC THEN FIRST_ASSUM (MP_TAC o MATCH_MP ORDER_THM) THEN
    DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC o SPEC (← q r"a:complex")) THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"q:complex list") o REWRITE_RULE [divides]) THEN
    EXISTS_TAC (← q r"q:complex list") THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"r: complex list") o REWRITE_RULE [divides]) THEN
    UNDISCH_TAC (← q r"~([-- a; Cx(&1)] exp SUC (order a p) divides p)") THEN
    ASM_REWRITE_TAC [] THEN REWRITE_TAC [divides] THEN
    EXISTS_TAC (← q r"r:complex list") THEN
    ASM_REWRITE_TAC [POLY_MUL, FUN_EQ_THM, poly_exp] THEN
    SIMPLE_COMPLEX_ARITH_TAC)

  /- --------------------------------------------------------------------- -/
  /- Important composition properties of orders.                           -/
  /- --------------------------------------------------------------------- -/

  let ORDER_MUL ← prove
   r"!a p q. ~(poly (p ** q) = poly []) ==>
           (order a (p ** q) = order a p + order a q)"
   (REPEAT GEN_TAC THEN
    DISCH_THEN (fun th => ASSUME_TAC th THEN MP_TAC th) THEN
    REWRITE_TAC [POLY_ENTIRE, DE_MORGAN_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"(order a p + order a q = order a (p ** q)) /\
                ~(poly (p ** q) = poly [])")
    MP_TAC THENL [ALL_TAC, MESON_TAC []] THEN
    REWRITE_TAC [← GSYM ORDER] THEN CONJ_TAC THENL
     [MP_TAC (← CONJUNCT1 (← SPEC (← q r"a:complex")
        (← MATCH_MP ORDER_THM (← ASSUME (← q r"~(poly p = poly [])"))))) THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"r: complex list") o REWRITE_RULE [divides]) THEN
      MP_TAC (← CONJUNCT1 (← SPEC (← q r"a:complex")
        (← MATCH_MP ORDER_THM (← ASSUME (← q r"~(poly q = poly [])"))))) THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"s: complex list") o REWRITE_RULE [divides]) THEN
      REWRITE_TAC [divides, FUN_EQ_THM] THEN EXISTS_TAC (← q r"s ** r") THEN
      ASM_REWRITE_TAC [POLY_MUL, POLY_EXP_ADD] THEN SIMPLE_COMPLEX_ARITH_TAC,
      X_CHOOSE_THEN (← q r"r: complex list") STRIP_ASSUME_TAC
      (← SPEC (← q r"a:complex") (← MATCH_MP ORDER_DECOMP
         (← ASSUME (← q r"~(poly p = poly [])")))) THEN
      X_CHOOSE_THEN (← q r"s: complex list") STRIP_ASSUME_TAC
      (← SPEC (← q r"a:complex") (← MATCH_MP ORDER_DECOMP
         (← ASSUME (← q r"~(poly q = poly [])")))) THEN
      ASM_REWRITE_TAC [divides, FUN_EQ_THM, POLY_EXP_ADD, POLY_MUL, poly_exp] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"t:complex list") STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN (← q r"[--a; Cx(&1)] divides (r ** s)") MP_TAC THENL
       [ALL_TAC, ASM_REWRITE_TAC [POLY_PRIMES]] THEN
      REWRITE_TAC [divides] THEN EXISTS_TAC (← q r"t:complex list") THEN
      SUBGOAL_THEN (← q r"poly ([-- a; Cx(&1)] exp (order a p) ** r ** s) =
                  poly ([-- a; Cx(&1)] exp (order a p) **
                       ([-- a; Cx(&1)] ** t))")
      MP_TAC THENL
       [ALL_TAC, MESON_TAC [POLY_MUL_LCANCEL, POLY_EXP_PRIME_EQ_0]] THEN
      SUBGOAL_THEN (← q r"poly ([-- a; Cx(&1)] exp (order a q) **
                        [-- a; Cx(&1)] exp (order a p) ** r ** s) =
                  poly ([-- a; Cx(&1)] exp (order a q) **
                        [-- a; Cx(&1)] exp (order a p) **
                        [-- a; Cx(&1)] ** t)")
      MP_TAC THENL
       [ALL_TAC, MESON_TAC [POLY_MUL_LCANCEL, POLY_EXP_PRIME_EQ_0]] THEN
      REWRITE_TAC [FUN_EQ_THM, POLY_MUL, POLY_ADD] THEN
      FIRST_ASSUM (undischCheck (fun c => pure (is_forall c))) THEN
      REWRITE_TAC [COMPLEX_MUL_AC]])

  /- --------------------------------------------------------------------- -/
  /- Normalization of a polynomial.                                        -/
  /- --------------------------------------------------------------------- -/

  let normalize ← new_recursive_definition list_RECURSION
   r"(normalize [] = []) /\
   (normalize (CONS h t) =
        if normalize t = [] then if h = Cx(&0) then [] else [h]
        else CONS h (normalize t))"

  let POLY_NORMALIZE ← prove
   r"!p. poly (normalize p) = poly p"
   (LIST_INDUCT_TAC THEN REWRITE_TAC [normalize, poly] THEN
    ASM_CASES_TAC (← q r"h = Cx(&0)") THEN ASM_REWRITE_TAC [] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [poly, FUN_EQ_THM] THEN
    UNDISCH_TAC (← q r"poly (normalize t) = poly t") THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC [poly] THEN
    REWRITE_TAC [COMPLEX_MUL_RZERO, COMPLEX_ADD_LID])

  let LENGTH_NORMALIZE_LE ← prove
   r"!p. LENGTH(normalize p) <= LENGTH p"
   (LIST_INDUCT_TAC THEN REWRITE_TAC [LENGTH, normalize, LE_REFL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [LENGTH, LE_SUC] THEN
    COND_CASES_TAC THEN REWRITE_TAC [LENGTH] THEN ARITH_TAC)

  /- --------------------------------------------------------------------- -/
  /- The degree of a polynomial.                                           -/
  /- --------------------------------------------------------------------- -/

  let degree ← new_definition
   r"degree p = PRE(LENGTH(normalize p))"

  let DEGREE_ZERO ← prove
   r"!p. (poly p = poly []) ==> (degree p = 0)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [degree] THEN
    SUBGOAL_THEN (← q r"normalize p = []") SUBST1_TAC THENL
     [POP_ASSUM MP_TAC THEN SPEC_TAC (← q r"p:complex list", ← q r"p:complex list") THEN
      REWRITE_TAC [POLY_ZERO] THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC [normalize, ALL] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      SUBGOAL_THEN (← q r"normalize t = []") (fun th => REWRITE_TAC [th]) THEN
      FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [],
      REWRITE_TAC [LENGTH, PRE]])

  /- --------------------------------------------------------------------- -/
  /- Show that the degree is welldefined.                                  -/
  /- --------------------------------------------------------------------- -/

  let POLY_CONS_EQ ← prove
   r"(poly (CONS h1 t1) = poly (CONS h2 t2)) <=>
   (h1 = h2) /\ (poly t1 = poly t2)"
   (← do
    let s1 ← SIMPLE_COMPLEX_ARITH (← q r"(a = b) <=> (a + --b = Cx(&0))")
    pure (REWRITE_TAC [FUN_EQ_THM] THEN EQ_TAC THENL [ALL_TAC, SIMP_TAC [poly]] THEN
    ONCE_REWRITE_TAC [s1] THEN
    REWRITE_TAC [← GSYM POLY_NEG, ← GSYM POLY_ADD] THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"poly (CONS h1 t1 ++ neg(CONS h2 t2)) = poly []") MP_TAC THENL
     [ASM_REWRITE_TAC [poly, FUN_EQ_THM], ALL_TAC] THEN
    REWRITE_TAC [poly_neg, poly_cmul, poly_add, NOT_CONS_NIL, HD, TL] THEN
    DISCH_THEN (MP_TAC o MATCH_MP POLY_ZERO_LEMMA) THEN
    SIMP_TAC [poly, COMPLEX_MUL_LNEG, COMPLEX_MUL_LID]))

  let POLY_NORMALIZE_ZERO ← prove
   r"!p. (poly p = poly []) <=> (normalize p = [])"
   (REWRITE_TAC [POLY_ZERO] THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC [ALL, normalize] THEN
    ASM_CASES_TAC (← q r"normalize t = []") THEN ASM_REWRITE_TAC [] THEN
    REWRITE_TAC [NOT_CONS_NIL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [NOT_CONS_NIL])

  let POLY_NORMALIZE_EQ_LEMMA ← prove
   r"!p q. (poly p = poly q) ==> (normalize p = normalize q)"
   (LIST_INDUCT_TAC THENL
     [MESON_TAC [POLY_NORMALIZE_ZERO], ALL_TAC] THEN
    LIST_INDUCT_TAC THENL
     [MESON_TAC [POLY_NORMALIZE_ZERO], ALL_TAC] THEN
    REWRITE_TAC [POLY_CONS_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [normalize] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t':complex list")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC)

  let POLY_NORMALIZE_EQ ← prove
   r"!p q. (poly p = poly q) <=> (normalize p = normalize q)"
   (MESON_TAC [POLY_NORMALIZE_EQ_LEMMA, POLY_NORMALIZE])

  let DEGREE_WELLDEF ← prove
   r"!p q. (poly p = poly q) ==> (degree p = degree q)"
   (SIMP_TAC [degree, POLY_NORMALIZE_EQ])

  /- --------------------------------------------------------------------- -/
  /- Degree of a product with a power of linear terms.                     -/
  /- --------------------------------------------------------------------- -/

  let NORMALIZE_EQ ← prove
   r"!p. ~(LAST p = Cx(&0)) ==> (normalize p = p)"
   (MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC [NOT_CONS_NIL] THEN
    REWRITE_TAC [normalize, LAST] THEN REPEAT GEN_TAC THEN
    REPEAT (COND_CASES_TAC THEN ASM_SIMP_TAC [normalize]))

  let NORMAL_DEGREE ← prove
   r"!p. ~(LAST p = Cx(&0)) ==> (degree p = LENGTH p - 1)"
   (SIMP_TAC [degree, NORMALIZE_EQ] THEN REPEAT STRIP_TAC THEN ARITH_TAC)

  let LAST_LINEAR_MUL_LEMMA ← prove
   r"!p a b x.
     LAST(a ## p ++ CONS x (b ## p)) = if p = [] then x else b * LAST(p)"
   (LIST_INDUCT_TAC THEN
    REWRITE_TAC [poly_cmul, poly_add, LAST, HD, TL, NOT_CONS_NIL] THEN
    REPEAT GEN_TAC THEN
    SUBGOAL_THEN (← q r"~(a ## t ++ CONS (b * h) (b ## t) = [])")
    ASSUME_TAC THENL
     [SPEC_TAC (← q r"t:complex list", ← q r"t:complex list") THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC [poly_cmul, poly_add, NOT_CONS_NIL],
      ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [])

  let LAST_LINEAR_MUL ← prove
   r"!p. ~(p = []) ==> (LAST([a; Cx(&1)] ** p) = LAST p)"
   (SIMP_TAC [poly_mul, NOT_CONS_NIL, LAST_LINEAR_MUL_LEMMA, COMPLEX_MUL_LID])

  let NORMAL_NORMALIZE ← prove
   r"!p. ~(normalize p = []) ==> ~(LAST(normalize p) = Cx(&0))"
   (LIST_INDUCT_TAC THEN REWRITE_TAC [normalize] THEN
    POP_ASSUM MP_TAC THEN ASM_CASES_TAC (← q r"normalize t = []") THEN
    ASM_REWRITE_TAC [LAST, NOT_CONS_NIL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [LAST])

  let LINEAR_MUL_DEGREE ← prove
   r"!p a. ~(poly p = poly []) ==> (degree([a; Cx(&1)] ** p) = degree(p) + 1)"
   (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"degree([a; Cx(&1)] ** normalize p) = degree(normalize p) + 1")
    MP_TAC THENL
     [FIRST_ASSUM (ASSUME_TAC o
        GEN_REWRITE_RULE RAND_CONV [POLY_NORMALIZE_ZERO]) THEN
      FIRST_ASSUM (MP_TAC o MATCH_MP NORMAL_NORMALIZE) THEN
      FIRST_ASSUM (MP_TAC o MATCH_MP LAST_LINEAR_MUL) THEN
      SIMP_TAC [NORMAL_DEGREE] THEN REPEAT STRIP_TAC THEN
      SUBST1_TAC (← SYM (← SPEC (← q r"a:complex") COMPLEX_NEG_NEG)) THEN
      REWRITE_TAC [POLY_LENGTH_MUL] THEN
      UNDISCH_TAC (← q r"~(normalize p = [])") THEN
      SPEC_TAC (← q r"normalize p", ← q r"p:complex list") THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC [NOT_CONS_NIL, LENGTH] THEN ARITH_TAC,
      MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
      TRY (AP_THM_TAC THEN AP_TERM_TAC) THEN MATCH_MP_TAC DEGREE_WELLDEF THEN
      REWRITE_TAC [FUN_EQ_THM, POLY_MUL, POLY_NORMALIZE]])

  let LINEAR_POW_MUL_DEGREE ← prove
   r"!n a p. degree([a; Cx(&1)] exp n ** p) =
                if poly p = poly [] then 0 else degree p + n"
   (INDUCT_TAC THEN REWRITE_TAC [poly_exp] THENL
     [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [] THENL
       [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (← q r"degree(p)") THEN CONJ_TAC THENL
         [MATCH_MP_TAC DEGREE_WELLDEF THEN
          REWRITE_TAC [FUN_EQ_THM, POLY_MUL, poly, COMPLEX_MUL_RZERO,
                       COMPLEX_ADD_RID, COMPLEX_MUL_LID],
          MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (← q r"degree []") THEN CONJ_TAC THENL
           [MATCH_MP_TAC DEGREE_WELLDEF THEN ASM_REWRITE_TAC [],
            REWRITE_TAC [degree, LENGTH, normalize, ARITH]]],
        REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC DEGREE_WELLDEF THEN
        REWRITE_TAC [FUN_EQ_THM, POLY_MUL, poly, COMPLEX_MUL_RZERO,
                     COMPLEX_ADD_RID, COMPLEX_MUL_LID]],
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC (← q r"degree([a; Cx (&1)] exp n ** ([a; Cx (&1)] ** p))") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DEGREE_WELLDEF THEN
      REWRITE_TAC [FUN_EQ_THM, POLY_MUL, COMPLEX_MUL_AC], ALL_TAC] THEN
    ASM_REWRITE_TAC [POLY_ENTIRE] THEN
    ASM_CASES_TAC (← q r"poly p = poly []") THEN ASM_REWRITE_TAC [] THEN
    ASM_SIMP_TAC [LINEAR_MUL_DEGREE] THEN
    SUBGOAL_THEN (← q r"~(poly [a; Cx (&1)] = poly [])")
     (fun th => REWRITE_TAC [th] THEN ARITH_TAC) THEN
    REWRITE_TAC [POLY_NORMALIZE_EQ] THEN
    REWRITE_TAC [normalize, CX_INJ, REAL_OF_NUM_EQ, ARITH, NOT_CONS_NIL])

  /- --------------------------------------------------------------------- -/
  /- Show that the order of a root (or nonroot!) is bounded by degree.     -/
  /- --------------------------------------------------------------------- -/

  let ORDER_DEGREE ← prove
   r"!a p. ~(poly p = poly []) ==> order a p <= degree p"
   (REPEAT STRIP_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"a:complex") o MATCH_MP ORDER_THM) THEN
    DISCH_THEN (MP_TAC o REWRITE_RULE [divides] o CONJUNCT1) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"q:complex list") ASSUME_TAC) THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP DEGREE_WELLDEF) THEN
    ASM_REWRITE_TAC [LINEAR_POW_MUL_DEGREE] THEN
    FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE id [FUN_EQ_THM]) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [POLY_MUL] THENL
     [UNDISCH_TAC (← q r"~(poly p = poly [])") THEN
      SIMP_TAC [FUN_EQ_THM, POLY_MUL, poly, COMPLEX_MUL_RZERO],
      DISCH_TAC THEN ARITH_TAC])

  /- --------------------------------------------------------------------- -/
  /- Tidier versions of finiteness of roots.                               -/
  /- --------------------------------------------------------------------- -/

  let POLY_ROOTS_FINITE_SET ← prove
   r"!p. ~(poly p = poly []) ==> FINITE { x | poly p x = Cx(&0)}"
   (GEN_TAC THEN REWRITE_TAC [POLY_ROOTS_FINITE] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") MP_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"i:num->complex") ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC (← q r"{x:complex | ?n:num. n < N /\ (x = i n)}") THEN
    CONJ_TAC THENL
     [SPEC_TAC (← q r"N:num", ← q r"N:num") THEN POP_ASSUM_LIST (K ALL_TAC) THEN
      INDUCT_TAC THENL
       [SUBGOAL_THEN (← q r"{x:complex | ?n. n < 0 /\ (x = i n)} = {}")
        (fun th => REWRITE_TAC [th, FINITE_RULES]) THEN
        REWRITE_TAC [EXTENSION, IN_ELIM_THM, NOT_IN_EMPTY, LT],
        SUBGOAL_THEN (← q r"{x:complex | ?n. n < SUC N /\ (x = i n)} =
                    (i N) INSERT {x:complex | ?n. n < N /\ (x = i n)}")
        SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_INSERT, LT] THEN MESON_TAC [],
          MATCH_MP_TAC (← CONJUNCT2 FINITE_RULES) THEN ASM_REWRITE_TAC []]],
      ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM]])

  /- --------------------------------------------------------------------- -/
  /- Conversions to perform operations if coefficients are rational        -/
  /- constants.                                                            -/
  /- --------------------------------------------------------------------- -/

  let COMPLEX_RAT_MUL_CONV : ioconv ← do
    let c1 ← GEN_REWRITE_CONV_NET id [← GSYM CX_MUL]
    pure (c1 THENC RAND_CONV REAL_RAT_MUL_CONV)

  let COMPLEX_RAT_ADD_CONV : ioconv ← do
    let c1 ← GEN_REWRITE_CONV_NET id [← GSYM CX_ADD]
    pure (c1 THENC RAND_CONV REAL_RAT_ADD_CONV)

  let COMPLEX_RAT_EQ_CONV : ioconv ← do
    let c1 ← GEN_REWRITE_CONV_NET id [CX_INJ]
    pure (c1 THENC REAL_RAT_EQ_CONV)

  let POLY_CMUL_CONV : ioconv ← do
    let cmul_conv0 ← GEN_REWRITE_CONV_NET id [← CONJUNCT1 poly_cmul]
    let cmul_conv1 ← GEN_REWRITE_CONV_NET id [← CONJUNCT2 poly_cmul]
    pure (loc_POLY_CMUL_CONV cmul_conv0 cmul_conv1 COMPLEX_RAT_MUL_CONV)

  let POLY_ADD_CONV : ioconv ← do
    let add_conv0 ← GEN_REWRITE_CONV_NET id (← liftExcept (butlast (CONJUNCTS POLY_ADD_CLAUSES)))
    let add_conv1 ← GEN_REWRITE_CONV_NET id [← liftExcept (last (CONJUNCTS POLY_ADD_CLAUSES))]
    pure (loc_POLY_ADD_CONV add_conv0 add_conv1 COMPLEX_RAT_ADD_CONV)

  let POLY_MUL_CONV : ioconv ← do
    let mul_conv0 ← GEN_REWRITE_CONV_NET id [← CONJUNCT1 POLY_MUL_CLAUSES]
    let mul_conv1 ← GEN_REWRITE_CONV_NET id [← CONJUNCT1 (← CONJUNCT2 POLY_MUL_CLAUSES)]
    let mul_conv2 ← GEN_REWRITE_CONV_NET id [← CONJUNCT2 (← CONJUNCT2 POLY_MUL_CLAUSES)]
    pure (loc_POLY_MUL_CONV mul_conv0 mul_conv1 mul_conv2 POLY_CMUL_CONV POLY_ADD_CONV)

  let POLY_NORMALIZE_CONV : ioconv ← do
    let pth ← prove
     r"normalize (CONS h t) =
      (\n. if n = [] then if h = Cx(&0) then [] else [h] else CONS h n)
      (normalize t)"
     (REWRITE_TAC [normalize])
    let norm_conv0 ← GEN_REWRITE_CONV_NET id [← CONJUNCT1 normalize]
    let norm_conv1 ← GEN_REWRITE_CONV_NET id [pth]
    let norm_conv2 ← GEN_REWRITE_CONV_NET DEPTH_CONV
     [COND_CLAUSES, NOT_CONS_NIL, ← EQT_INTRO (← SPEC_ALL EQ_REFL)]
    pure (loc_POLY_NORMALIZE_CONV norm_conv0 norm_conv1 norm_conv2 COMPLEX_RAT_EQ_CONV)

  /- (* keep this for now: do_list reduce_interface [...]; unparse_as_infix
     "exp" *) is inside a comment in cpoly.ml, so it is not translated. -/

  -- @@RETURN BEGIN
  return { POLY_ORDER_EXISTS, POLY_ORDER, order, ORDER, ORDER_THM, ORDER_UNIQUE,
           ORDER_POLY, ORDER_ROOT, ORDER_DIVIDES, ORDER_DECOMP, ORDER_MUL, normalize,
           POLY_NORMALIZE, LENGTH_NORMALIZE_LE, degree, DEGREE_ZERO, POLY_CONS_EQ,
           POLY_NORMALIZE_ZERO, POLY_NORMALIZE_EQ_LEMMA, POLY_NORMALIZE_EQ,
           DEGREE_WELLDEF, NORMALIZE_EQ, NORMAL_DEGREE, LAST_LINEAR_MUL_LEMMA,
           LAST_LINEAR_MUL, NORMAL_NORMALIZE, LINEAR_MUL_DEGREE, LINEAR_POW_MUL_DEGREE,
           ORDER_DEGREE, POLY_ROOTS_FINITE_SET, COMPLEX_RAT_MUL_CONV,
           COMPLEX_RAT_ADD_CONV, COMPLEX_RAT_EQ_CONV, POLY_CMUL_CONV, POLY_ADD_CONV,
           POLY_MUL_CONV, POLY_NORMALIZE_CONV }
  -- @@RETURN END

end HolComplex.CPoly

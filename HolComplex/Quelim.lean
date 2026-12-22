/- ========================================================================= -/
/- Naive quantifier elimination for complex numbers.                       -/
/- ========================================================================= -/
/- File: HolComplex/Quelim.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Complex/quelim.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/analysis.ml, Library/transc.ml, Library/floor.ml, Complex/complexnumbers.ml, Complex/complex_transc.ml, Complex/cpoly.ml, Complex/fundamental.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionComplex.Quelim fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left, so in a proof the rules nearer the end are
  evaluated first.  Where one proof applies two or more rules that print or
  use counters (MESON, ARITH_RULE, INT_ARITH, TAUT, SET_RULE, ...) they are
  bound first, in OCaml's order.
-/

import HolLibrary.Analysis
import HolLibrary.Transc
import HolLibrary.Floor
import HolComplex.ComplexNumbers
import HolComplex.ComplexTransc
import HolComplex.CPoly
import HolComplex.Fundamental

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolComplex.Quelim

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ALL ARITH COMPLEX_ADD_LID COMPLEX_ADD_RID COMPLEX_ENTIRE COMPLEX_MUL_AC
   COMPLEX_MUL_ASSOC COMPLEX_MUL_LID COMPLEX_MUL_LINV COMPLEX_MUL_LZERO
   COMPLEX_MUL_RID COMPLEX_MUL_RINV COMPLEX_MUL_RZERO COMPLEX_MUL_SYM
   COMPLEX_POW_ADD COMPLEX_POW_EQ_0 COMPLEX_POW_MUL COMPLEX_SUB_RZERO CONJ_ACI
   CONJ_ASSOC CONS_11 CX_INJ DEGREE_WELLDEF DEGREE_ZERO DE_MORGAN_THM EX
   EXISTS_OR_THM EXISTS_SIMP EXISTS_UNIQUE_THM FUNDAMENTAL_THEOREM_OF_ALGEBRA
   FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT FUN_EQ_THM LAST LAST_CLAUSES
   LEFT_IMP_EXISTS_THM LENGTH LENGTH_EQ_NIL LENGTH_NORMALIZE_LE LE_0
   LINEAR_MUL_DEGREE LINEAR_POW_MUL_DEGREE LT_IMP_LE NORMALIZE_EQ NORMAL_DEGREE
   NORMAL_NORMALIZE NOT_CONS_NIL NOT_EX NOT_EXISTS_THM NOT_FORALL_THM NOT_IMP
   NOT_LE NOT_SUC ORDER ORDER_DEGREE ORDER_ROOT POLY_0 POLY_ADD POLY_ADD_CLAUSES
   POLY_CMUL POLY_DIVIDES_REFL POLY_DIVIDES_ZERO POLY_ENTIRE POLY_EXP
   POLY_LINEAR_DIVIDES POLY_MUL POLY_MUL_CLAUSES POLY_NORMALIZE
   POLY_NORMALIZE_ZERO POLY_ZERO PRE REAL_OF_NUM_EQ RIGHT_EXISTS_AND_THM SUB
   SUB_ADD complex_pow constant degree divides list_INDUCT normalize num_WF poly
   poly_cmul poly_exp : thm)
  deriving Inhabited

/-- What quelim.ml uses from Session besides theorems. -/
structure QuelimDeps where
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
  SIMPLE_COMPLEX_ARITH_TAC : tactic  -- complexnumbers.ml's
  SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm
  COMPLEX_RAT_ADD_CONV : ioconv
  COMPLEX_RAT_MUL_CONV : ioconv
  COMPLEX_RAT_EQ_CONV : ioconv
  LIST_INDUCT_TAC : tactic
  NUM_SUC_CONV : ioconv
  NUM_LT_CONV : ioconv
  DNF_CONV : ioconv  -- canon.ml's
  REAL_RAT_REDUCE_CONV : ioconv
  basic_rewrites : IO (List thm)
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
/- The univariate Nullstellensatz, constant polynomials and the degree of a  -/
/- divisor.  (quelim.ml 1-233)                                               -/
/- ------------------------------------------------------------------------- -/

structure QuelimThms where
  -- @@FIELDS
  NULLSTELLENSATZ_LEMMA : thm
  NULLSTELLENSATZ_UNIVARIATE : thm
  CONSTANT_DEGREE : thm
  DIVIDES_DEGREE_LEMMA : thm
  DIVIDES_DEGREE : thm
  deriving Inhabited

@[nospecialize]
def setupQuelimThms [HolBase] (D : QuelimDeps) :
    ExceptT String IO QuelimThms := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, LIST_INDUCT_TAC, MESON_TAC,
        NUM_REDUCE_CONV, SIMPLE_COMPLEX_ARITH, TAUT, .. } := D
  let { ARITH, COMPLEX_ADD_RID, COMPLEX_ENTIRE, COMPLEX_MUL_AC, COMPLEX_MUL_ASSOC,
        COMPLEX_MUL_LID, COMPLEX_MUL_LINV, COMPLEX_MUL_LZERO, COMPLEX_MUL_RID,
        COMPLEX_MUL_RINV, COMPLEX_MUL_RZERO, COMPLEX_POW_ADD, COMPLEX_POW_EQ_0,
        COMPLEX_POW_MUL, CX_INJ, DEGREE_WELLDEF, DEGREE_ZERO, DE_MORGAN_THM,
        FUNDAMENTAL_THEOREM_OF_ALGEBRA, FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT, FUN_EQ_THM,
        LAST, LEFT_IMP_EXISTS_THM, LENGTH, LENGTH_EQ_NIL, LE_0, LINEAR_MUL_DEGREE,
        LINEAR_POW_MUL_DEGREE, LT_IMP_LE, NORMAL_NORMALIZE, NOT_CONS_NIL, NOT_SUC,
        ORDER, ORDER_DEGREE, ORDER_ROOT, POLY_0, POLY_DIVIDES_ZERO, POLY_ENTIRE,
        POLY_EXP, POLY_LINEAR_DIVIDES, POLY_MUL, POLY_NORMALIZE, POLY_NORMALIZE_ZERO,
        PRE, REAL_OF_NUM_EQ, SUB_ADD, constant, degree, divides, list_INDUCT,
        normalize, num_WF, poly, poly_exp, .. } := D.core1
  -- @@SCOPE END

  let NULLSTELLENSATZ_LEMMA ← prove
   r"!n p q. (!x. (poly p x = Cx(&0)) ==> (poly q x = Cx(&0))) /\
           (degree p = n) /\ ~(n = 0)
           ==> p divides (q exp n)"
   (← do
    pure (MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [← q r"p:complex list", ← q r"q:complex list"] THEN
    ASM_CASES_TAC (← q r"?a. poly p a = Cx(&0)") THENL
     [ALL_TAC,
      DISCH_THEN (K ALL_TAC) THEN
      FIRST_ASSUM (MP_TAC o MATCH_MP
       (← ONCE_REWRITE_RULE [(← TAUT (← q r"a ==> b <=> ~b ==> ~a"))]
                         FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT)) THEN
      REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [← q r"k:complex", ← q r"zeros:complex list"] THEN
      STRIP_TAC THEN REWRITE_TAC [divides] THEN
      EXISTS_TAC (← q r"[inv(k)] ** q exp n") THEN
      ASM_REWRITE_TAC [FUN_EQ_THM, POLY_MUL] THEN X_GEN_TAC (← q r"z:complex") THEN
      ASM_SIMP_TAC [COMPLEX_MUL_ASSOC, COMPLEX_MUL_RINV, COMPLEX_MUL_LID,
                   poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID, POLY_0]] THEN
    FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"a:complex") MP_TAC) THEN
    DISCH_THEN (fun th => ASSUME_TAC th THEN MP_TAC th) THEN
    GEN_REWRITE_TAC LAND_CONV [ORDER_ROOT] THEN
    ASM_CASES_TAC (← q r"poly p = poly []") THEN ASM_REWRITE_TAC [] THENL
     [ASM_SIMP_TAC [DEGREE_ZERO] THEN MESON_TAC [], ALL_TAC] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"p:complex list", ← q r"a:complex", ← q r"order a p"] ORDER) THEN
    ASM_REWRITE_TAC [] THEN STRIP_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"a:complex") o MATCH_MP ORDER_DEGREE) THEN
    ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"a:complex")) THEN
    REWRITE_TAC [(← ASSUME (← q r"poly p a = Cx(&0)"))] THEN
    REWRITE_TAC [POLY_LINEAR_DIVIDES] THEN
    ASM_CASES_TAC (← q r"q:complex list = []") THENL
     [DISCH_TAC THEN MATCH_MP_TAC POLY_DIVIDES_ZERO THEN
      UNDISCH_TAC (← q r"~(n = 0)") THEN SPEC_TAC (← q r"n:num", ← q r"n:num") THEN
      INDUCT_TAC THEN ASM_REWRITE_TAC [poly_exp] THEN DISCH_TAC THEN
      REWRITE_TAC [FUN_EQ_THM, POLY_MUL, COMPLEX_MUL_LZERO, poly],
      ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"r:complex list") SUBST_ALL_TAC) THEN
    UNDISCH_TAC (← q r"[--a; Cx (&1)] exp (order a p) divides p") THEN
    GEN_REWRITE_TAC LAND_CONV [divides] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"s:complex list") ASSUME_TAC) THEN
    SUBGOAL_THEN (← q r"~(poly s = poly [])") ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC (← q r"~(poly p = poly [])") THEN
      ASM_REWRITE_TAC [POLY_ENTIRE], ALL_TAC] THEN
    ASM_CASES_TAC (← q r"degree s = 0") THENL
     [SUBGOAL_THEN (← q r"?k. ~(k = Cx(&0)) /\ (poly s = poly [k])") MP_TAC THENL
       [EXISTS_TAC (← q r"LAST(normalize s)") THEN
        ASM_SIMP_TAC [NORMAL_NORMALIZE, ← GSYM POLY_NORMALIZE_ZERO] THEN
        GEN_REWRITE_TAC LAND_CONV [← GSYM POLY_NORMALIZE] THEN
        UNDISCH_TAC (← q r"degree s = 0") THEN
        FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE RAND_CONV
          [POLY_NORMALIZE_ZERO]) THEN
        REWRITE_TAC [degree] THEN
        SPEC_TAC (← q r"normalize s", ← q r"s:complex list") THEN
        LIST_INDUCT_TAC THEN REWRITE_TAC [NOT_CONS_NIL] THEN
        REWRITE_TAC [LENGTH, PRE, poly, LAST] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC [] THEN
        ASM_REWRITE_TAC [LENGTH_EQ_NIL], ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"k:complex") STRIP_ASSUME_TAC) THEN
      REWRITE_TAC [divides] THEN
      EXISTS_TAC (← q r"[inv(k)] ** [--a; Cx (&1)] exp (n - order a p) ** r exp n") THEN
      ASM_REWRITE_TAC [FUN_EQ_THM, POLY_MUL, POLY_EXP, COMPLEX_POW_MUL] THEN
      X_GEN_TAC (← q r"z:complex") THEN
      ONCE_REWRITE_TAC [← AC COMPLEX_MUL_AC
       (← q r"(a * b) * c * d * e = ((d * a) * (c * b)) * e")] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [← GSYM COMPLEX_POW_ADD] THEN ASM_SIMP_TAC [SUB_ADD] THEN
      REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID, COMPLEX_MUL_RID] THEN
      ASM_SIMP_TAC [COMPLEX_MUL_LINV, COMPLEX_MUL_RID], ALL_TAC] THEN
    SUBGOAL_THEN (← q r"degree s < n") ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN
      FIRST_ASSUM (SUBST1_TAC o MATCH_MP DEGREE_WELLDEF) THEN
      REWRITE_TAC [LINEAR_POW_MUL_DEGREE] THEN
      ASM_REWRITE_TAC [] THEN UNDISCH_TAC (← q r"~(order a p = 0)") THEN ARITH_TAC,
      ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"degree s")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o SPECL [← q r"s:complex list", ← q r"r:complex list"]) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
      UNDISCH_TAC
       (← q r"!x. (poly p x = Cx(&0)) ==> (poly([--a; Cx (&1)] ** r) x = Cx(&0))") THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"z:complex")) THEN ASM_REWRITE_TAC [] THEN
      ASM_REWRITE_TAC [POLY_MUL, COMPLEX_MUL_RID] THEN
      REWRITE_TAC [COMPLEX_ENTIRE] THEN
      MATCH_MP_TAC (← TAUT (← q r"~a ==> (a \/ b ==> b)")) THEN
      REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
      REWRITE_TAC [(← SIMPLE_COMPLEX_ARITH
       (← q r"(--a + z * Cx(&1) = Cx(&0)) <=> (z = a)"))] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC (← q r"poly s a = Cx (&0)") THEN
      ASM_REWRITE_TAC [POLY_LINEAR_DIVIDES, DE_MORGAN_THM] THEN
      CONJ_TAC THENL [ASM_MESON_TAC [], ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"u:complex list") SUBST_ALL_TAC) THEN
      UNDISCH_TAC (← q r"~([--a; Cx (&1)] exp SUC (order a p) divides p)") THEN
      REWRITE_TAC [divides] THEN
      EXISTS_TAC (← q r"u:complex list") THEN ASM_REWRITE_TAC [] THEN
      REWRITE_TAC [POLY_MUL, poly_exp, COMPLEX_MUL_AC, FUN_EQ_THM],
      ALL_TAC] THEN
    REWRITE_TAC [divides] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"u:complex list") ASSUME_TAC) THEN
    EXISTS_TAC
     (← q r"u ** [--a; Cx(&1)] exp (n - order a p) ** r exp (n - degree s)") THEN
    ASM_REWRITE_TAC [FUN_EQ_THM, POLY_MUL, POLY_EXP, COMPLEX_POW_MUL] THEN
    X_GEN_TAC (← q r"z:complex") THEN
    ONCE_REWRITE_TAC [← AC COMPLEX_MUL_AC
     (← q r"(ap * s) * u * anp * rns = (anp * ap) * rns * s * u")] THEN
    REWRITE_TAC [← GSYM COMPLEX_POW_ADD] THEN
    ASM_SIMP_TAC [SUB_ADD] THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [← GSYM POLY_MUL] THEN
    SUBST1_TAC (← SYM (← ASSUME (← q r"poly (r exp degree s) = poly (s ** u)"))) THEN
    REWRITE_TAC [POLY_EXP, ← GSYM COMPLEX_POW_ADD] THEN
    ASM_SIMP_TAC [SUB_ADD, LT_IMP_LE]))

  let NULLSTELLENSATZ_UNIVARIATE ← prove
   r"!p q. (!x. (poly p x = Cx(&0)) ==> (poly q x = Cx(&0))) <=>
         p divides (q exp (degree p)) \/
         ((poly p = poly []) /\ (poly q = poly []))"
   (← do
    pure (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"poly p = poly []") THENL
     [ASM_REWRITE_TAC [poly] THEN
      FIRST_ASSUM (SUBST1_TAC o MATCH_MP DEGREE_WELLDEF) THEN
      REWRITE_TAC [degree, normalize, LENGTH, ARITH, poly_exp] THEN
      ASM_REWRITE_TAC [divides, FUN_EQ_THM, POLY_MUL, poly,
                      COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
      REWRITE_TAC [CX_INJ, REAL_OF_NUM_EQ, ARITH], ALL_TAC] THEN
    ASM_CASES_TAC (← q r"degree p = 0") THENL
     [ALL_TAC,
      MP_TAC (← SPECL [← q r"degree p", ← q r"p:complex list", ← q r"q:complex list"]
                   NULLSTELLENSATZ_LEMMA) THEN
      ASM_REWRITE_TAC [] THEN DISCH_TAC THEN EQ_TAC THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (fun th => tactic_of do
        pure (X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN MP_TAC th)) THEN
      ASM_REWRITE_TAC [divides, FUN_EQ_THM, POLY_MUL] THEN
      DISCH_THEN (CHOOSE_THEN (MP_TAC o SPEC (← q r"z:complex"))) THEN
      ASM_REWRITE_TAC [POLY_EXP, COMPLEX_MUL_LZERO, COMPLEX_POW_EQ_0]] THEN
    ASM_REWRITE_TAC [poly_exp] THEN
    SUBGOAL_THEN (← q r"?k. ~(k = Cx(&0)) /\ (poly p = poly [k])") MP_TAC THENL
     [SUBST1_TAC (← SYM (← SPEC (← q r"p:complex list") POLY_NORMALIZE)) THEN
      EXISTS_TAC (← q r"LAST(normalize p)") THEN
      ASM_SIMP_TAC [NORMAL_NORMALIZE, ← GSYM POLY_NORMALIZE_ZERO] THEN
      GEN_REWRITE_TAC LAND_CONV [← GSYM POLY_NORMALIZE] THEN
      UNDISCH_TAC (← q r"degree p = 0") THEN
      FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE RAND_CONV
        [POLY_NORMALIZE_ZERO]) THEN
      REWRITE_TAC [degree] THEN
      SPEC_TAC (← q r"normalize p", ← q r"p:complex list") THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC [NOT_CONS_NIL] THEN
      REWRITE_TAC [LENGTH, PRE, poly, LAST] THEN
      SIMP_TAC [LENGTH_EQ_NIL, POLY_NORMALIZE], ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"k:complex") STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC [divides, poly, FUN_EQ_THM, POLY_MUL] THEN
    ASM_REWRITE_TAC [COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
    EXISTS_TAC (← q r"[inv(k)]") THEN
    ASM_REWRITE_TAC [divides, poly, FUN_EQ_THM, POLY_MUL] THEN
    ASM_REWRITE_TAC [COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
    ASM_SIMP_TAC [COMPLEX_MUL_RINV]))

  /- Useful lemma I should have proved ages ago. -/

  let CONSTANT_DEGREE ← prove
   r"!p. constant(poly p) <=> (degree p = 0)"
   (← do
    pure (GEN_TAC THEN REWRITE_TAC [constant] THEN EQ_TAC THENL
     [DISCH_THEN (ASSUME_TAC o GSYM o SPEC (← q r"Cx(&0)")) THEN
      SUBGOAL_THEN (← q r"degree [poly p (Cx(&0))] = 0") MP_TAC THENL
       [REWRITE_TAC [degree, normalize] THEN
        COND_CASES_TAC THEN REWRITE_TAC [LENGTH] THEN CONV_TAC NUM_REDUCE_CONV,
        ALL_TAC] THEN
      MATCH_MP_TAC (← ARITH_RULE (← q r"(x = y) ==> (x = 0) ==> (y = 0)")) THEN
      MATCH_MP_TAC DEGREE_WELLDEF THEN
      REWRITE_TAC [FUN_EQ_THM, poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
      FIRST_ASSUM (ACCEPT_TAC o GSYM),
      ONCE_REWRITE_TAC [← GSYM POLY_NORMALIZE] THEN REWRITE_TAC [degree] THEN
      SPEC_TAC (← q r"normalize p", ← q r"l:complex list") THEN
      MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC [poly] THEN
      SIMP_TAC [LENGTH, PRE, LENGTH_EQ_NIL, poly, COMPLEX_MUL_RZERO]]))

  /- It would be nicer to prove this without using algebraic closure... -/

  let DIVIDES_DEGREE_LEMMA ← prove
   r"!n p q. (degree(p) = n)
           ==> n <= degree(p ** q) \/ (poly(p ** q) = poly [])"
   (← do
    pure (INDUCT_TAC THEN REWRITE_TAC [LE_0] THEN REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"p:complex list") FUNDAMENTAL_THEOREM_OF_ALGEBRA) THEN
    ASM_REWRITE_TAC [CONSTANT_DEGREE, NOT_SUC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"a:complex") MP_TAC) THEN
    GEN_REWRITE_TAC LAND_CONV [POLY_LINEAR_DIVIDES] THEN
    DISCH_THEN (DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC) THENL
     [REWRITE_TAC [POLY_MUL, poly, COMPLEX_MUL_LZERO, FUN_EQ_THM],
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"r:complex list") SUBST_ALL_TAC) THEN
    SUBGOAL_THEN (← q r"poly (([--a; Cx (&1)] ** r) ** q) =
                poly ([--a; Cx (&1)] ** (r ** q))")
    ASSUME_TAC THENL
     [REWRITE_TAC [FUN_EQ_THM, POLY_MUL, COMPLEX_MUL_ASSOC], ALL_TAC] THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP DEGREE_WELLDEF) THEN
    ASM_REWRITE_TAC [] THEN
    MP_TAC (← SPECL [← q r"r ** q", ← q r"--a"] LINEAR_MUL_DEGREE) THEN
    ASM_CASES_TAC (← q r"poly (r ** q) = poly []") THENL
     [REWRITE_TAC [FUN_EQ_THM] THEN
      ONCE_REWRITE_TAC [POLY_MUL] THEN ASM_REWRITE_TAC [] THEN
      REWRITE_TAC [poly, COMPLEX_MUL_RZERO], ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN DISCH_TAC THEN ASM_REWRITE_TAC [] THEN
    SUBGOAL_THEN (← q r"n <= degree(r ** q) \/ (poly(r ** q) = poly [])") MP_TAC THENL
     [ALL_TAC,
      REWRITE_TAC [(← ARITH_RULE (← q r"SUC n <= m + 1 <=> n <= m"))] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      REWRITE_TAC [FUN_EQ_THM] THEN
      ONCE_REWRITE_TAC [POLY_MUL] THEN ASM_REWRITE_TAC [] THEN
      REWRITE_TAC [poly, COMPLEX_MUL_RZERO]] THEN
    MP_TAC (← SPECL [← q r"r:complex list", ← q r"--a"] LINEAR_MUL_DEGREE) THEN ANTS_TAC THENL
     [UNDISCH_TAC (← q r"~(poly (r ** q) = poly [])") THEN
      REWRITE_TAC [(← TAUT (← q r"~b ==> ~a <=> a ==> b"))] THEN
      SIMP_TAC [poly, FUN_EQ_THM, POLY_MUL, COMPLEX_ENTIRE], ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC (← q r"degree r + 1 = SUC n") THEN ARITH_TAC))

  let DIVIDES_DEGREE ← prove
   r"!p q. p divides q ==> degree(p) <= degree(q) \/ (poly q = poly [])"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [divides, LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC (← q r"r:complex list") THEN DISCH_TAC THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP DEGREE_WELLDEF) THEN ASM_REWRITE_TAC [] THEN
    ASM_MESON_TAC [DIVIDES_DEGREE_LEMMA]))

  -- @@RETURN BEGIN
  return { NULLSTELLENSATZ_LEMMA, NULLSTELLENSATZ_UNIVARIATE, CONSTANT_DEGREE,
           DIVIDES_DEGREE_LEMMA, DIVIDES_DEGREE }
  -- @@RETURN END


/-- The recursive `MPOLY_BASE_CONV` of quelim.ml's MPOLY_BASE_CONV (241-256). -/
partial def mpolyBaseGo [HolBase] (pth_0 pth_1 pth_var : thm) (zero_tm c_tm x_tm : term)
    (avs : List term) : ioconv := fun tm => ExceptT.run do
  let go := mpolyBaseGo pth_0 pth_1 pth_var zero_tm c_tm x_tm
  if avs.isEmpty then pure (REFL tm)
  else if tm == zero_tm then INST [(← liftExcept (hd avs), x_tm)] pth_0
  else
  let a ← liftExcept (hd avs)
  if tm == a then
    let th1 ← INST [(tm, x_tm)] pth_var
    let avs' ← liftExcept (tl avs)
    let th2 ← ExceptT.mk ((LAND_CONV
      (COMB2_CONV (RAND_CONV (go avs'))
                  (LAND_CONV (go avs'))))
      (← liftExcept (rand (concl th1))))
    TRANS th1 th2
  else
    let th1 ← ExceptT.mk (go (← liftExcept (tl avs)) tm)
    let th2 ← INST [(a, x_tm), (← liftExcept (rand (concl th1)), c_tm)] pth_1
    TRANS th1 th2

/-- `NORM0_CONV` and `NORM1_CONV` of quelim.ml's MPOLY_NORM_CONV (269-276),
    which differ only in the conversion tried first (`conv_0` or `conv_1`). -/
partial def mpolyNormGo [HolBase] (conv_c conv_fwd conv_bck : ioconv) : ioconv := fun tm =>
  let go := mpolyNormGo conv_c conv_fwd conv_bck
  (conv_c ORELSEC
   (conv_fwd THENC RAND_CONV (RAND_CONV go) THENC conv_bck THENC
    TRY_CONV go)) tm

/-- The mutually recursive `MPOLY_ADD_CONV` and `MPOLY_TADD_CONV`
    (quelim.ml 283-292); `tadd` selects the second. -/
partial def mpolyAddGo [HolBase] (CRAC : ioconv) (NORM : List term → ioconv)
    (add_conv0 add_conv1 add_conv : ioconv) (tadd : Bool) (avs : List term) : ioconv :=
  fun tm => ExceptT.run do
  let go := mpolyAddGo CRAC NORM add_conv0 add_conv1 add_conv
  if !tadd then
    if avs.isEmpty then ExceptT.mk (CRAC tm) else
    let avs' ← liftExcept (tl avs)
    ExceptT.mk ((add_conv THENC LAND_CONV (go true avs) THENC NORM avs') tm)
  else
    let avs' ← liftExcept (tl avs)
    ExceptT.mk ((add_conv0 ORELSEC
      (add_conv1 THENC
       LAND_CONV (go false avs') THENC
       RAND_CONV (go true avs))) tm)

/-- The conversions `MPOLY_CMUL_CONV` .. `MPOLY_TMUL_CONV` close over. -/
structure MpolyMulParts where
  cmul_conv0 : ioconv
  cmul_conv1 : ioconv
  cmul_conv : ioconv
  mul_conv0 : ioconv
  mul_conv1 : ioconv
  mul_conv2 : ioconv
  mul_conv : ioconv
  COMPLEX_RAT_MUL_CONV : ioconv
  MPOLY_BASE_CONV : List term → ioconv
  MPOLY_TADD_CONV : List term → ioconv

/-- The four mutually recursive conversions of quelim.ml's
    MPOLY_CMUL_CONV,..,MPOLY_TMUL_CONV (305-322): `k` = 0 CMUL, 1 TCMUL,
    2 MUL, 3 TMUL. -/
partial def mpolyMulGo [HolBase] (P : MpolyMulParts) (k : Nat) (avs : List term) : ioconv :=
  fun tm => ExceptT.run do
  let go := mpolyMulGo P
  match k with
  | 0 => ExceptT.mk ((P.cmul_conv THENC LAND_CONV (go 1 avs)) tm)
  | 1 =>
    let avs' ← liftExcept (tl avs)
    ExceptT.mk ((P.cmul_conv0 ORELSEC
      (P.cmul_conv1 THENC
       LAND_CONV (go 2 avs') THENC
       RAND_CONV (go 1 avs))) tm)
  | 2 =>
    if avs.isEmpty then ExceptT.mk (P.COMPLEX_RAT_MUL_CONV tm) else
    ExceptT.mk ((P.mul_conv THENC LAND_CONV (go 3 avs)) tm)
  | _ =>
    let avs' ← liftExcept (tl avs)
    ExceptT.mk ((P.mul_conv0 ORELSEC
     (P.mul_conv1 THENC go 1 avs) ORELSEC
     (P.mul_conv2 THENC
      COMB2_CONV (RAND_CONV (go 1 avs))
                 (COMB2_CONV (RAND_CONV (P.MPOLY_BASE_CONV avs'))
                             (go 3 avs)) THENC
      P.MPOLY_TADD_CONV avs)) tm)

/-- The recursive `MPOLY_POW_CONV` (quelim.ml 341-345). -/
partial def mpolyPowGo [HolBase] (cnv_0 cnv_1 num_CONV : ioconv)
    (BASE MUL : List term → ioconv) (avs : List term) : ioconv := fun tm => ExceptT.run do
  tryWith (ExceptT.mk ((cnv_0 THENC BASE avs) tm))
    (ExceptT.mk ((RAND_CONV num_CONV THENC
     cnv_1 THENC (RAND_CONV (mpolyPowGo cnv_0 cnv_1 num_CONV BASE MUL avs)) THENC
     MUL avs) tm))

/-- POLYNATE_CONV's `ELIM_POW_CONV` (quelim.ml 360-362; unused there). -/
partial def elimPowGo [HolBase] (ELIM_POW_0_CONV ELIM_POW_1_CONV : ioconv) : ioconv := fun tm =>
  (ELIM_POW_0_CONV ORELSEC
   (ELIM_POW_1_CONV THENC RAND_CONV (elimPowGo ELIM_POW_0_CONV ELIM_POW_1_CONV))) tm

/-- The recursive `POLYNATE_CONV` (quelim.ml 370-372). -/
partial def polynateGo [HolBase]
    (polynet : HolCore.Nets.net (Nat × ((List term → ioconv) → List term → ioconv)))
    (BASE : List term → ioconv) (avs : List term) : ioconv := fun tm => ExceptT.run do
  tryWith (do
      let (_, f) ← liftExcept (hd (HolCore.Nets.lookup tm polynet))
      ExceptT.mk (f (polynateGo polynet BASE) avs tm))
    (ExceptT.mk (BASE avs tm))

/-- The recursive `POLY_CANCEL_EQ_CONV` (quelim.ml 393-403). -/
partial def polyCancelEqGo [HolBase] (MATCH_CANCEL_THM : thm → ExceptT String IO thm)
    (PAD : List term → thm → ExceptT String IO thm) (CMUL SUB : List term → ioconv)
    (avs : List term) (n : Nat) (ath eth : thm) : ioconv := fun tm => ExceptT.run do
  let m := length (← liftExcept (do dest_list (← lhand (← lhand tm))))
  if m < n then pure (REFL tm) else
  let mut th1 := eth
  for _ in [0:m - n] do
    th1 ← PAD avs th1
  let th2 ← MATCH_CANCEL_THM (← CONJ th1 ath)
  -- `SPECL [lhs tm; last(dest_list(lhand(lhs tm)))]`: right to left
  let t2 ← liftExcept (do last (← dest_list (← lhand (← lhs tm))))
  let t1 ← liftExcept (lhs tm)
  let th3 ← SPECL [t1, t2] th2
  let th4 ← CONV_RULE (RAND_CONV (LAND_CONV
              (BINOP_CONV (CMUL avs)))) th3
  let th5 ← CONV_RULE (RAND_CONV (LAND_CONV (SUB avs))) th4
  TRANS th5 (← ExceptT.mk (polyCancelEqGo MATCH_CANCEL_THM PAD CMUL SUB avs n ath eth
    (← liftExcept (rand (concl th5)))))

/-- The recursive `RESOLVE_EQ` of RESOLVE_EQ_RAW (quelim.ml 412-418). -/
partial def resolveEqGo [HolBase] (REWRITE_pth COMPLEX_RAT_EQ_CONV : ioconv)
    (asm : List thm) (tm : term) : ExceptT String IO thm := do
  tryWith (do EQT_INTRO (← liftExcept (find (fun th => concl th == tm) asm))) do
  let tm' ← liftExcept (HolCore.Bool.mk_neg tm)
  tryWith (do EQF_INTRO (← liftExcept (find (fun th => concl th == tm') asm))) do
  tryWith (do
      let th1 ← ExceptT.mk (REWRITE_pth tm)
      TRANS th1 (← resolveEqGo REWRITE_pth COMPLEX_RAT_EQ_CONV asm
        (← liftExcept (rand (concl th1)))))
    (ExceptT.mk (COMPLEX_RAT_EQ_CONV tm))

/-- The recursive `LENGTH_CONV` (quelim.ml 462-464). -/
partial def lengthGo [HolBase] (cnv_0 cnv_1 NUM_SUC_CONV : ioconv) : ioconv := fun tm =>
  ExceptT.run do
  tryWith (ExceptT.mk (cnv_0 tm))
    (ExceptT.mk ((cnv_1 THENC RAND_CONV (lengthGo cnv_0 cnv_1 NUM_SUC_CONV) THENC
      NUM_SUC_CONV) tm))

/-- The recursive `EXPAND_EX_BETA_CONV` (quelim.ml 473-479). -/
partial def expandExBetaGo [HolBase] (cnv_0 cnv_1 cnv_2 : ioconv) : ioconv := fun tm =>
  ExceptT.run do
  tryWith (ExceptT.mk ((cnv_1 THENC BETA_CONV) tm)) do
  tryWith (ExceptT.mk ((cnv_2 THENC COMB2_CONV (RAND_CONV BETA_CONV)
                                (expandExBetaGo cnv_0 cnv_1 cnv_2)) tm))
    (ExceptT.mk (cnv_0 tm))

/-- The recursive `DIVIDE_STEP_CONV` of POLY_DIVIDES_CONV (quelim.ml 559-570). -/
partial def divideStepGo [HolBase]
    (PADC : List term → Nat → term → term → ExceptT String IO thm)
    (CMUL SUB : List term → ioconv)
    (avs : List term) (sfn : term → ExceptT String IO thm) (n : Nat) : ioconv :=
  fun tm => ExceptT.run do
  let m := length (← liftExcept (do dest_list (← rand tm)))
  if m < n then pure (REFL tm) else
  -- arguments right to left
  let a3 ← liftExcept (lhand tm)
  let a2 ← liftExcept (do last (← dest_list (← rand tm)))
  let th1 ← PADC avs (m - n) a2 a3
  let th2 ← MATCH_MP (← sfn tm) th1
  let (av, bod) ← liftExcept (do dest_forall (← lhand (concl th2)))
  let a ← liftExcept (hd avs)
  let tm1 := (← liftExcept (vsubst [(a, av)])) (← liftExcept (lhand bod))
  let th3 ← ExceptT.mk ((LAND_CONV (CMUL avs) THENC SUB avs) tm1)
  let th4 ← MATCH_MP th2 (← GEN a th3)
  TRANS th4 (← ExceptT.mk (divideStepGo PADC CMUL SUB avs sfn n
    (← liftExcept (rand (concl th4)))))

/-- The recursive `POLY_NE_MULT_CONV` (quelim.ml 727-735). -/
partial def polyNeMultGo [HolBase] (APPLY_pth : ioconv) (MUL : List term → ioconv)
    (avs : List term) : ioconv := fun tm => ExceptT.run do
  let go := polyNeMultGo APPLY_pth MUL
  if !(is_conj tm) then pure (REFL tm) else
  let (l, r) ← liftExcept (dest_conj tm)
  -- `MK_COMB(AP_TERM (rator(rator tm)) (.. l), .. r)`: right to left
  let thr ← ExceptT.mk (go avs r)
  let thl ← ExceptT.mk (go avs l)
  let th1 ← MK_COMB (← AP_TERM (← liftExcept (do rator (← rator tm))) thl, thr)
  let th2 ← TRANS th1 (← ExceptT.mk (APPLY_pth (← liftExcept (rand (concl th1)))))
  CONV_RULE (RAND_CONV (RAND_CONV (LAND_CONV (MUL avs)))) th2

/-- What COMPLEX_QUELIM_CONV's recursive `COMPLEX_QUELIM_CONV` closes over
    (quelim.ml 765-806 and the earlier conversions it calls). -/
structure QuelimParts where
  mkEq : term × term → Except String term
  zero_tm : term
  false_tm : term
  ELIM_ZERO_RULE : thm → ExceptT String IO thm
  ELIM_NONZERO_RULE : thm → ExceptT String IO thm
  INCORP_ASSUM_THM : thm → ExceptT String IO thm
  CONJ_AC_RULE : term → ExceptT String IO thm
  POLY_CONST_CONV : ioconv
  EXISTS_TRIV_CONV : ioconv
  EXISTS_PUSH_CONV : ioconv
  AND_SIMP_CONV : ioconv
  RESOLVE_OR_CONST_CONV : List thm → ioconv
  BASIC_QUELIM_CONV : List thm → List term → ioconv
  CORE_QUELIM_CONV : List thm → List term → ioconv
  RESOLVE_EQ : List thm → term → ExceptT String IO thm
  RESOLVE_EQ_THEN : List thm → term → (List thm → thm → ExceptT String IO thm) →
    (List thm → thm → ExceptT String IO thm) → ExceptT String IO thm
  MPOLY_BASE_CONV : List term → ioconv
  MPOLY_NORM_CONV : List term → ioconv
  POLY_CANCEL_ENE_CONV : List term → Nat → thm → thm → ioconv

/-- The recursive `COMPLEX_QUELIM_CONV` (quelim.ml 807-886). -/
partial def complexQuelimGo [HolBase] (P : QuelimParts) (asm : List thm) (avs : List term) :
    ioconv := fun tm => ExceptT.run do
  let go := complexQuelimGo P
  let (ev, bod) ← liftExcept (dest_exists tm)
  let cjs := conjuncts bod
  let cjs_set := setify cjs
  if length cjs_set < length cjs then
    let th1 ← P.CONJ_AC_RULE (← liftExcept (P.mkEq (bod, ← liftExcept (HolCore.Bool.list_mk_conj cjs_set))))
    let th2 ← MK_EXISTS ev th1
    return ← TRANS th2 (← ExceptT.mk (go asm avs (← liftExcept (rand (concl th2)))))
  let (eqs, neqs) := partition is_eq cjs
  -- `let lens = .. and nens = ..`, left to right
  let lens ← liftExcept (eqs.mapM (fun e => do return length (← dest_list (← lhand (← lhs e)))))
  let nens ← liftExcept (neqs.mapM (fun e => do return length (← dest_list (← lhand (← lhs (← rand e))))))
  tryWith (do
      let zeq ← liftExcept (el (← liftExcept (index 0 lens)) eqs)
      if cjs == [zeq] then ExceptT.mk (P.BASIC_QUELIM_CONV asm avs tm) else
      let cjs' := zeq :: subtract cjs [zeq]
      let th1 ← P.ELIM_ZERO_RULE (← P.CONJ_AC_RULE
        (← liftExcept (P.mkEq (bod, ← liftExcept (HolCore.Bool.list_mk_conj cjs')))))
      let th2 ← MK_EXISTS ev th1
      TRANS th2 (← ExceptT.mk (go asm avs (← liftExcept (rand (concl th2)))))) do
  tryWith (do
      let zne ← liftExcept (el (← liftExcept (index 0 nens)) neqs)
      if cjs == [zne] then ExceptT.mk (P.BASIC_QUELIM_CONV asm avs tm) else
      let cjs' := zne :: subtract cjs [zne]
      let th1 ← P.ELIM_NONZERO_RULE
        (← P.CONJ_AC_RULE (← liftExcept (P.mkEq (bod, ← liftExcept (HolCore.Bool.list_mk_conj cjs')))))
      CONV_RULE (RAND_CONV P.EXISTS_TRIV_CONV) (← MK_EXISTS ev th1)) do
  tryWith (do
      -- `zip lens eqs @ zip nens neqs`: right to left
      let z2 ← liftExcept (zip nens neqs)
      let z1 ← liftExcept (zip lens eqs)
      let ones := (List.filter (fun (n, _) => n == 1) (z1 ++ z2)).map Prod.snd
      if ones.isEmpty then throw "" else
      let cjs' := subtract cjs ones
      if cjs'.isEmpty then
        let ths ← cjs.mapM (fun c => ExceptT.mk (P.POLY_CONST_CONV c))
        let th1 ← MK_EXISTS ev (← ExceptT.mk (SUBS_CONV ths bod))
        TRANS th1 (← ExceptT.mk (P.EXISTS_TRIV_CONV (← liftExcept (rand (concl th1)))))
      else
        let ths ← ones.mapM (fun c => ExceptT.mk (P.RESOLVE_OR_CONST_CONV asm c))
        let tha ← ExceptT.mk (SUBS_CONV ths (← liftExcept (HolCore.Bool.list_mk_conj ones)))
        let thb ← CONV_RULE (RAND_CONV P.AND_SIMP_CONV) tha
        if (← liftExcept (rand (concl thb))) == P.false_tm then
          let thc ← liftExcept (HolCore.Drule.MK_CONJ thb (REFL (← liftExcept (HolCore.Bool.list_mk_conj cjs'))))
          let thd ← CONV_RULE (RAND_CONV P.AND_SIMP_CONV) thc
          let the ← P.CONJ_AC_RULE (← liftExcept (P.mkEq (bod, ← liftExcept (lhand (concl thd)))))
          let thf ← MK_EXISTS ev (← TRANS the thd)
          CONV_RULE (RAND_CONV P.EXISTS_TRIV_CONV) thf
        else
          let thc ← liftExcept (HolCore.Drule.MK_CONJ thb (REFL (← liftExcept (HolCore.Bool.list_mk_conj cjs'))))
          let thd ← P.CONJ_AC_RULE (← liftExcept (P.mkEq (bod, ← liftExcept (lhand (concl thc)))))
          let the ← MK_EXISTS ev (← TRANS thd thc)
          let th4 ← TRANS the (← ExceptT.mk (P.EXISTS_PUSH_CONV (← liftExcept (rand (concl the)))))
          let tm4 ← liftExcept (rand (concl th4))
          let th5 ← ExceptT.mk (go asm avs (← liftExcept (rand tm4)))
          TRANS th4 (← AP_TERM (← liftExcept (rator tm4)) th5)) do
  -- the guard of CORE_QUELIM_CONV; `||` and `&&` evaluate left to right
  let core ← if eqs.isEmpty then pure true else if length eqs != 1 then pure false else do
    let ceq ← liftExcept (P.mkEq (← liftExcept (do last (← dest_list (← lhand (← lhs (← hd eqs))))),
      P.zero_tm))
    let ok ← tryWith (do
        let th ← P.RESOLVE_EQ asm ceq
        pure (concl th == (← liftExcept (HolCore.Bool.mk_neg ceq))))
      (pure false)
    if !ok then pure false else do
    let h ← liftExcept (hd lens)
    pure (nens.all (fun n => n < h))
  if core then ExceptT.mk (P.CORE_QUELIM_CONV asm avs tm) else
  let n ← liftExcept (HolCore.Lib.end_itlist min lens)
  let eq ← liftExcept (el (← liftExcept (index n lens)) eqs)
  let pol ← liftExcept (do lhand (← lhand eq))
  let atm ← liftExcept (do last (← dest_list pol))
  let zeq ← liftExcept (P.mkEq (atm, P.zero_tm))
  P.RESOLVE_EQ_THEN asm zeq
   (fun asm' yth => do
      let th0 ← TRANS yth (← ExceptT.mk (P.MPOLY_BASE_CONV (← liftExcept (tl avs)) P.zero_tm))
      let th1 ← ExceptT.mk
        (GEN_REWRITE_CONV
         (fun c => LAND_CONV (LAND_CONV (funpow (n - 1) RAND_CONV (LAND_CONV c))))
         [th0] eq)
      let th2 ← ExceptT.mk (LAND_CONV (P.MPOLY_NORM_CONV avs) (← liftExcept (rand (concl th1))))
      let th3 ← MK_EXISTS ev (← ExceptT.mk (SUBS_CONV [← TRANS th1 th2] bod))
      TRANS th3 (← ExceptT.mk (go asm' avs (← liftExcept (rand (concl th3))))))
   (fun asm' nth => do
      let oth := subtract cjs [eq]
      if oth.isEmpty then ExceptT.mk (go asm' avs tm) else
      let eth ← ASSUME eq
      let ths ← oth.mapM (fun c => ExceptT.mk (P.POLY_CANCEL_ENE_CONV avs n nth eth c))
      let th1 ← DISCH eq (← end_itlist (fun a b => liftExcept (HolCore.Drule.MK_CONJ a b)) ths)
      let th2 ← P.INCORP_ASSUM_THM th1
      let th3 ← TRANS (← P.CONJ_AC_RULE (← liftExcept (P.mkEq (bod, ← liftExcept (lhand (concl th2)))))) th2
      let th4 ← MK_EXISTS ev th3
      TRANS th4 (← ExceptT.mk (go asm' avs (← liftExcept (rand (concl th4))))))

/-- The mutually recursive `FULL_COMPLEX_QUELIM_CONV` and
    `DISTRIB_AND_COMPLEX_QUELIM_CONV` (quelim.ml 893-916); `distrib`
    selects the second. -/
partial def fullQuelimGo [HolBase] (ELIM_FORALL_CONV SIMP_DNF_CONV DISTRIB_EXISTS_CONV
    TRIV_EXISTS_CONV : ioconv) (ELIM_EQ_CONV : List term → ioconv)
    (CQC : List thm → List term → ioconv) (distrib : Bool) (avs : List term) : ioconv :=
  fun tm => ExceptT.run do
  let go := fullQuelimGo ELIM_FORALL_CONV SIMP_DNF_CONV DISTRIB_EXISTS_CONV TRIV_EXISTS_CONV
    ELIM_EQ_CONV CQC
  if distrib then
    tryWith (ExceptT.mk (TRIV_EXISTS_CONV tm)) do
    tryWith (ExceptT.mk ((DISTRIB_EXISTS_CONV THENC BINOP_CONV (go true avs)) tm))
      (ExceptT.mk (CQC [] avs tm))
  else if is_forall tm then
    let th1 ← ExceptT.mk (ELIM_FORALL_CONV tm)
    let th2 ← ExceptT.mk (go false avs (← liftExcept (rand (concl th1))))
    TRANS th1 th2
  else if is_neg tm then
    -- `AP_TERM (rator tm) (..)`: right to left
    let th ← ExceptT.mk (go false avs (← liftExcept (rand tm)))
    AP_TERM (← liftExcept (rator tm)) th
  else if is_conj tm || is_disj tm || is_imp tm || HolCore.Bool.is_iff tm then
    let (lop, r) ← liftExcept (dest_comb tm)
    let (_op, l) ← liftExcept (dest_comb lop)
    -- `let thl = .. and thr = ..`, left to right
    let thl ← ExceptT.mk (go false avs l)
    let thr ← ExceptT.mk (go false avs r)
    MK_COMB (← AP_TERM (← liftExcept (do rator (← rator tm))) thl, thr)
  else if is_exists tm then
    let (ev, bod) ← liftExcept (dest_exists tm)
    let th0 ← ExceptT.mk (go false (ev :: avs) bod)
    let th1 ← MK_EXISTS ev (← CONV_RULE (RAND_CONV SIMP_DNF_CONV) th0)
    TRANS th1 (← ExceptT.mk (go true (ev :: avs) (← liftExcept (rand (concl th1)))))
  else if is_eq tm then
    ExceptT.mk (ELIM_EQ_CONV avs tm)
  else throw "unexpected type of formula"

/- ------------------------------------------------------------------------- -/
/- Arithmetic operations on multivariate polynomials, conversion to          -/
/- polynomial form, cancellation, division of polynomials, the basic         -/
/- Nullstellensatz step, the canonical form, the elimination of one          -/
/- quantifier and the full procedure.  (quelim.ml 234-923; the recursive     -/
/- functions are above.)                                                     -/
/- ------------------------------------------------------------------------- -/

structure QuelimConvs where
  -- @@FIELDS
  MPOLY_BASE_CONV : List term → ioconv
  MPOLY_NORM_CONV : List term → ioconv
  MPOLY_ADD_CONV : (List term → ioconv)
  MPOLY_TADD_CONV : (List term → ioconv)
  MPOLY_CMUL_CONV : (List term → ioconv)
  MPOLY_TCMUL_CONV : (List term → ioconv)
  MPOLY_MUL_CONV : (List term → ioconv)
  MPOLY_TMUL_CONV : (List term → ioconv)
  MPOLY_SUB_CONV : List term → ioconv
  MPOLY_POW_CONV : List term → ioconv
  POLYNATE_CONV : List term → ioconv
  POLY_PAD_RULE : List term → thm → ExceptT String IO thm
  POLY_CANCEL_EQ_CONV : List term → Nat → thm → thm → ioconv
  RESOLVE_EQ_RAW : List thm → term → ExceptT String IO thm
  RESOLVE_EQ : List thm → term → ExceptT String IO thm
  POLY_CANCEL_ENE_CONV : List term → Nat → thm → thm → ioconv
  RESOLVE_NE : List thm → ioconv
  LAST_CONV : ioconv
  LENGTH_CONV : ioconv
  EXPAND_EX_BETA_CONV : ioconv
  POLY_DIVIDES_PAD_RULE : List term → Nat → term → ExceptT String IO thm
  POLY_DIVIDES_PAD_CONST_RULE : List term → Nat → term → term → ExceptT String IO thm
  EXPAND_EX_BETA_RESOLVE_CONV : List thm → ioconv
  POLY_DIVIDES_CONV : List thm → List term → ioconv
  BASIC_QUELIM_CONV : List thm → List term → ioconv
  POLY_NE_MULT_CONV : List term → ioconv
  CORE_QUELIM_CONV : List thm → List term → ioconv
  RESOLVE_EQ_NE : List thm → term → ExceptT String IO thm
  COMPLEX_QUELIM_CONV : List thm → List term → ioconv
  NNF_COND_CONV : ioconv
  FULL_COMPLEX_QUELIM_CONV : ioconv
  deriving Inhabited

@[nospecialize]
def setupQuelimConvs [HolBase] (D : QuelimDeps) (BQuelimThms : QuelimThms) :
    ExceptT String IO QuelimConvs := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_MESON_TAC, COMPLEX_RAT_ADD_CONV, COMPLEX_RAT_EQ_CONV,
        COMPLEX_RAT_MUL_CONV, DNF_CONV, LIST_INDUCT_TAC, MESON_TAC, NUM_LT_CONV,
        NUM_SUC_CONV, REAL_RAT_REDUCE_CONV, SIMPLE_COMPLEX_ARITH,
        SIMPLE_COMPLEX_ARITH_TAC, TAUT, basic_rewrites, num_CONV, .. } := D
  let { ALL, COMPLEX_ADD_LID, COMPLEX_ADD_RID, COMPLEX_ENTIRE, COMPLEX_MUL_AC,
        COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID, COMPLEX_MUL_LINV, COMPLEX_MUL_RID,
        COMPLEX_MUL_RZERO, COMPLEX_MUL_SYM, COMPLEX_SUB_RZERO, CONJ_ACI, CONJ_ASSOC,
        CONS_11, CX_INJ, DE_MORGAN_THM, EX, EXISTS_OR_THM, EXISTS_SIMP,
        EXISTS_UNIQUE_THM, FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT, FUN_EQ_THM, LAST,
        LAST_CLAUSES, LEFT_IMP_EXISTS_THM, LENGTH, LENGTH_EQ_NIL, LENGTH_NORMALIZE_LE,
        NORMALIZE_EQ, NORMAL_DEGREE, NOT_CONS_NIL, NOT_EX, NOT_EXISTS_THM,
        NOT_FORALL_THM, NOT_IMP, NOT_LE, POLY_ADD, POLY_ADD_CLAUSES, POLY_CMUL,
        POLY_DIVIDES_REFL, POLY_EXP, POLY_MUL, POLY_MUL_CLAUSES, POLY_ZERO, PRE,
        RIGHT_EXISTS_AND_THM, complex_pow, degree, divides, poly, poly_cmul, .. } := D.core1
  let { DIVIDES_DEGREE, NULLSTELLENSATZ_UNIVARIATE, .. } := BQuelimThms
  -- @@SCOPE END

  /- Arithmetic operations on multivariate polynomials. -/

  let MPOLY_BASE_CONV : List term → ioconv ← do
    -- `let pth_0 = .. and pth_1 = .. and .. and x_tm = .. in`, left to right
    let pth_0 ← prove
     r"Cx(&0) = poly [] x"
     (← do
      pure (REWRITE_TAC [poly]))
    let pth_1 ← prove
     r"c = poly [c] x"
     (← do
      pure (REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID]))
    let pth_var ← prove
     r"x = poly [Cx(&0); Cx(&1)] x"
     (← do
      pure (REWRITE_TAC [poly, COMPLEX_ADD_LID, COMPLEX_MUL_RZERO] THEN
      REWRITE_TAC [COMPLEX_ADD_RID, COMPLEX_MUL_RID]))
    let zero_tm ← q r"Cx(&0)"
    let c_tm ← q r"c:complex"
    let x_tm ← q r"x:complex"
    pure (mpolyBaseGo pth_0 pth_1 pth_var zero_tm c_tm x_tm)

  let MPOLY_NORM_CONV : List term → ioconv ← do
    let pth_0 ← prove
     r"poly [Cx(&0)] x = poly [] x"
     (← do
      pure (REWRITE_TAC [poly, COMPLEX_ADD_RID, COMPLEX_MUL_RZERO]))
    let pth_1 ← prove
     r"poly [poly [] y] x = poly [] x"
     (← do
      pure (REWRITE_TAC [poly, COMPLEX_ADD_RID, COMPLEX_MUL_RZERO]))
    let conv_fwd := REWR_CONV (← CONJUNCT2 poly)
    let conv_bck := REWR_CONV (← GSYM (← CONJUNCT2 poly))
    let conv_0 ← GEN_REWRITE_CONV_NET I [pth_0]
    let conv_1 ← GEN_REWRITE_CONV_NET I [pth_1]
    let NORM0_CONV := mpolyNormGo conv_0 conv_fwd conv_bck
    let NORM1_CONV := mpolyNormGo conv_1 conv_fwd conv_bck
    pure (fun avs => TRY_CONV (if avs.isEmpty then NORM0_CONV else NORM1_CONV))

  let (MPOLY_ADD_CONV, MPOLY_TADD_CONV) : (List term → ioconv) × (List term → ioconv) ← do
    let add_conv0 ← GEN_REWRITE_CONV_NET I (← liftExcept (butlast (CONJUNCTS POLY_ADD_CLAUSES)))
    let add_conv1 ← GEN_REWRITE_CONV_NET I [← liftExcept (last (CONJUNCTS POLY_ADD_CLAUSES))]
    let add_conv := REWR_CONV (← GSYM POLY_ADD)
    let go := mpolyAddGo COMPLEX_RAT_ADD_CONV MPOLY_NORM_CONV add_conv0 add_conv1 add_conv
    pure ((go false : List term → ioconv), (go true : List term → ioconv))

  let (MPOLY_CMUL_CONV, MPOLY_TCMUL_CONV, MPOLY_MUL_CONV, MPOLY_TMUL_CONV) : (List term → ioconv) × (List term → ioconv) × (List term → ioconv) × (List term → ioconv) ← do
    let cmul_conv0 ← GEN_REWRITE_CONV_NET I [← CONJUNCT1 poly_cmul]
    let cmul_conv1 ← GEN_REWRITE_CONV_NET I [← CONJUNCT2 poly_cmul]
    let cmul_conv := REWR_CONV (← GSYM POLY_CMUL)
    let mul_conv0 ← GEN_REWRITE_CONV_NET I [← CONJUNCT1 POLY_MUL_CLAUSES]
    let mul_conv1 ← GEN_REWRITE_CONV_NET I [← CONJUNCT1 (← CONJUNCT2 POLY_MUL_CLAUSES)]
    let mul_conv2 ← GEN_REWRITE_CONV_NET I [← CONJUNCT2 (← CONJUNCT2 POLY_MUL_CLAUSES)]
    let mul_conv := REWR_CONV (← GSYM POLY_MUL)
    let P : MpolyMulParts := ⟨cmul_conv0, cmul_conv1, cmul_conv, mul_conv0, mul_conv1,
      mul_conv2, mul_conv, COMPLEX_RAT_MUL_CONV, MPOLY_BASE_CONV, MPOLY_TADD_CONV⟩
    pure ((mpolyMulGo P 0 : List term → ioconv), (mpolyMulGo P 1 : List term → ioconv),
          (mpolyMulGo P 2 : List term → ioconv), (mpolyMulGo P 3 : List term → ioconv))

  let MPOLY_SUB_CONV : List term → ioconv ← do
    let pth ← prove
     r"(poly p x - poly q x) = (poly p x + Cx(--(&1)) * poly q x)"
     (← do
      pure SIMPLE_COMPLEX_ARITH_TAC)
    let APPLY_PTH_CONV := REWR_CONV pth
    pure (fun avs tm => ExceptT.run do
      let avs' ← liftExcept (tl avs)
      ExceptT.mk ((APPLY_PTH_CONV THENC
       RAND_CONV (LAND_CONV (MPOLY_BASE_CONV avs') THENC
                 MPOLY_CMUL_CONV avs) THENC
       MPOLY_ADD_CONV avs) tm))

  let MPOLY_POW_CONV : List term → ioconv ← do
    let cnv_0 ← GEN_REWRITE_CONV_NET I [← CONJUNCT1 complex_pow]
    let cnv_1 ← GEN_REWRITE_CONV_NET I [← CONJUNCT2 complex_pow]
    pure (mpolyPowGo cnv_0 cnv_1 num_CONV MPOLY_BASE_CONV MPOLY_MUL_CONV)

  /- Recursive conversion to polynomial form. -/

  let POLYNATE_CONV : List term → ioconv ← do
    -- `let ELIM_SUB_CONV = .. and .. and ELIM_POW_1_CONV = .. in`, left to
    -- right; ELIM_SUB_CONV and ELIM_POW_CONV are unused, as in quelim.ml
    let _ELIM_SUB_CONV := REWR_CONV
      (← SIMPLE_COMPLEX_ARITH (← q r"x - y = x + Cx(--(&1)) * y"))
    let ELIM_NEG_CONV := REWR_CONV
      (← SIMPLE_COMPLEX_ARITH (← q r"--x = Cx(--(&1)) * x"))
    let ELIM_POW_0_CONV ← GEN_REWRITE_CONV_NET I [← CONJUNCT1 complex_pow]
    let ELIM_POW_1_CONV :=
      RAND_CONV num_CONV THENC (← GEN_REWRITE_CONV_NET I [← CONJUNCT2 complex_pow])
    let _ELIM_POW_CONV := elimPowGo ELIM_POW_0_CONV ELIM_POW_1_CONV
    -- `itlist (uncurry net_of_conv) [..] empty_net`: the list's quotations
    -- are parsed right to left, and itlist enters its elements from the last
    let tneg ← q r"--x"
    let tsub ← q r"x - y"
    let tadd ← q r"x + y"
    let tmul ← q r"x * y"
    let tpow ← q r"x pow n"
    let entries : List (term × ((List term → ioconv) → List term → ioconv)) :=
      [(tpow, fun cnv avs => LAND_CONV (cnv avs) THENC MPOLY_POW_CONV avs),
       (tmul, fun cnv avs => BINOP_CONV (cnv avs) THENC MPOLY_MUL_CONV avs),
       (tadd, fun cnv avs => BINOP_CONV (cnv avs) THENC MPOLY_ADD_CONV avs),
       (tsub, fun cnv avs => BINOP_CONV (cnv avs) THENC MPOLY_SUB_CONV avs),
       (tneg, fun cnv avs => ELIM_NEG_CONV THENC (cnv avs))]
    let mut polynet : HolCore.Nets.net (Nat × ((List term → ioconv) → List term → ioconv)) :=
      HolCore.Nets.empty_net
    for (t, f) in entries.reverse do
      polynet ← ExceptT.mk (HolCore.Nets.enter' [] (t, (2, f)) polynet)
    pure (polynateGo polynet MPOLY_BASE_CONV)

  /- Cancellation conversion. -/

  let POLY_PAD_RULE : List term → thm → ExceptT String IO thm ← do
    let pth ← prove
     r"(poly p x = Cx(&0)) ==> (poly (CONS (Cx(&0)) p) x = Cx(&0))"
     (← do
      pure (SIMP_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_LID]))
    let MATCH_pth := MATCH_MP pth
    pure (fun avs th => do
       let th1 ← MATCH_pth th
       CONV_RULE (funpow 3 LAND_CONV (MPOLY_BASE_CONV (← liftExcept (tl avs)))) th1)

  let POLY_CANCEL_EQ_CONV : List term → Nat → thm → thm → ioconv ← do
    let pth_1 ← prove
     r"(p = Cx(&0)) /\ ~(a = Cx(&0))
       ==> !q b. (q = Cx(&0)) <=> (a * q - b * p = Cx(&0))"
     (← do
      pure (SIMP_TAC [COMPLEX_MUL_RZERO, COMPLEX_SUB_RZERO, COMPLEX_ENTIRE]))
    let MATCH_CANCEL_THM := MATCH_MP pth_1
    pure (polyCancelEqGo MATCH_CANCEL_THM POLY_PAD_RULE MPOLY_CMUL_CONV MPOLY_SUB_CONV)

  let RESOLVE_EQ_RAW : List thm → term → ExceptT String IO thm ← do
    let pth ← prove
     r"(poly [] x = Cx(&0)) /\
       (poly [c] x = c)"
     (← do
      pure (REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID]))
    let REWRITE_pth ← GEN_REWRITE_CONV_NET LAND_CONV [pth]
    pure (resolveEqGo REWRITE_pth COMPLEX_RAT_EQ_CONV)

  let RESOLVE_EQ : List thm → term → ExceptT String IO thm ← pure (fun asm tm => do
    let th ← RESOLVE_EQ_RAW asm tm
    tryWith (EQF_ELIM th) (EQT_ELIM th))

  let RESOLVE_EQ_THEN : List thm → term → (List thm → thm → ExceptT String IO thm) →
      (List thm → thm → ExceptT String IO thm) → ExceptT String IO thm ← do
    let MATCH_pth := MATCH_MP
     (← TAUT (← q r"(p ==> (q <=> q1)) /\ (~p ==> (q <=> q2))
           ==> (q <=> (p /\ q1 \/ ~p /\ q2))"))
    pure (fun asm tm yfn nfn => do
      tryWith (do
          let th ← RESOLVE_EQ asm tm
          if is_neg (concl th) then nfn (th :: asm) th else yfn (th :: asm) th) do
        let tm' ← liftExcept (HolCore.Bool.mk_neg tm)
        -- `let yth = .. and nth = ..`, left to right
        let yth ← DISCH tm (← yfn ((← ASSUME tm) :: asm) (← ASSUME tm))
        let nth ← DISCH tm' (← nfn ((← ASSUME tm') :: asm) (← ASSUME tm'))
        MATCH_pth (← CONJ yth nth))

  let POLY_CANCEL_ENE_CONV : List term → Nat → thm → thm → ioconv ← pure
    (fun avs n ath eth tm =>
      if is_neg tm then RAND_CONV (POLY_CANCEL_EQ_CONV avs n ath eth) tm
      else POLY_CANCEL_EQ_CONV avs n ath eth tm)

  let RESOLVE_NE : List thm → ioconv ← do
    let NEGATE_NEGATE_RULE := CONV_RULE
      (← GEN_REWRITE_CONV_NET I [← TAUT (← q r"p <=> (~p <=> F)")])
    pure (fun asm tm => ExceptT.run do
      tryWith (do
          let th ← RESOLVE_EQ asm (← liftExcept (rand tm))
          if is_neg (concl th) then EQT_INTRO th
          else NEGATE_NEGATE_RULE th)
        (pure (REFL tm)))

  /- Conversion for division of polynomials. -/

  let LAST_CONV : ioconv ← GEN_REWRITE_CONV_NET REPEATC [LAST_CLAUSES]

  let LENGTH_CONV : ioconv ← do
    let cnv_0 ← GEN_REWRITE_CONV_NET I [← CONJUNCT1 LENGTH]
    let cnv_1 ← GEN_REWRITE_CONV_NET I [← CONJUNCT2 LENGTH]
    pure (lengthGo cnv_0 cnv_1 NUM_SUC_CONV)

  let EXPAND_EX_BETA_CONV : ioconv ← do
    let pth ← prove r"EX P [c] = P c" (← do pure (REWRITE_TAC [EX]))
    let cnv_0 ← GEN_REWRITE_CONV_NET I [← CONJUNCT1 EX]
    let cnv_1 ← GEN_REWRITE_CONV_NET I [pth]
    let cnv_2 ← GEN_REWRITE_CONV_NET I [← CONJUNCT2 EX]
    pure (expandExBetaGo cnv_0 cnv_1 cnv_2)

  let POLY_DIVIDES_PAD_RULE : List term → Nat → term → ExceptT String IO thm ← do
    let pth ← prove
     r"p divides q ==> p divides (CONS (Cx(&0)) q)"
     (← do
      pure (REWRITE_TAC [divides, FUN_EQ_THM, POLY_MUL, poly, COMPLEX_ADD_LID] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"r:complex list") ASSUME_TAC) THEN
      EXISTS_TAC (← q r"[Cx(&0); Cx(&1)] ** r") THEN
      ASM_REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_LID, COMPLEX_ADD_RID,
                      COMPLEX_MUL_RID, POLY_MUL] THEN
      REWRITE_TAC [COMPLEX_MUL_AC]))
    let APPLY_pth := MATCH_MP pth
    pure (fun avs n tm => do
      -- `funpow n (CONV_RULE(..) o APPLY_pth) (SPEC tm ..)`: the argument first
      let th0 ← SPEC tm POLY_DIVIDES_REFL
      let cnv := RAND_CONV (LAND_CONV (MPOLY_BASE_CONV (← liftExcept (tl avs))))
      let mut th := th0
      for _ in [0:n] do
        th ← CONV_RULE cnv (← APPLY_pth th)
      pure th)

  let POLY_DIVIDES_PAD_CONST_RULE : List term → Nat → term → term → ExceptT String IO thm ← do
    let pth ← prove
     r"p divides q ==> !a. p divides (a ## q)"
     (← do
      pure (REWRITE_TAC [FUN_EQ_THM, divides, POLY_CMUL, POLY_MUL] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"r:complex list") ASSUME_TAC) THEN
      X_GEN_TAC (← q r"a:complex") THEN EXISTS_TAC (← q r"[a] ** r") THEN
      ASM_REWRITE_TAC [POLY_MUL, poly] THEN SIMPLE_COMPLEX_ARITH_TAC))
    let APPLY_pth := MATCH_MP pth
    pure (fun avs n a tm => do
      let th1 ← POLY_DIVIDES_PAD_RULE avs n tm
      let th2 ← SPEC a (← APPLY_pth th1)
      CONV_RULE (RAND_CONV (MPOLY_TCMUL_CONV avs)) th2)

  let EXPAND_EX_BETA_RESOLVE_CONV : List thm → ioconv ← pure (fun asm tm => ExceptT.run do
    let th1 ← ExceptT.mk (EXPAND_EX_BETA_CONV tm)
    let djs := disjuncts (← liftExcept (rand (concl th1)))
    let th2 ← end_itlist (fun a b => liftExcept (HolCore.Drule.MK_DISJ a b))
      (← djs.mapM (fun d => ExceptT.mk (RESOLVE_NE asm d)))
    TRANS th1 th2)

  let POLY_DIVIDES_CONV : List thm → List term → ioconv ← do
    let pth_0 ← prove
     r"LENGTH q < LENGTH p
       ==> ~(LAST p = Cx(&0))
           ==> (p divides q <=> ~(EX (\c. ~(c = Cx(&0))) q))"
     (← do
      pure (REPEAT STRIP_TAC THEN REWRITE_TAC [NOT_EX, ← GSYM POLY_ZERO] THEN EQ_TAC THENL
       [ALL_TAC,
        SIMP_TAC [divides, POLY_MUL, FUN_EQ_THM] THEN
        DISCH_TAC THEN EXISTS_TAC (← q r"[]:complex list") THEN
        REWRITE_TAC [poly, COMPLEX_MUL_RZERO]] THEN
      DISCH_THEN (MP_TAC o MATCH_MP DIVIDES_DEGREE) THEN
      MATCH_MP_TAC (← TAUT (← q r"(~b ==> ~a) ==> (a \/ b ==> b)")) THEN
      DISCH_TAC THEN REWRITE_TAC [NOT_LE] THEN ASM_SIMP_TAC [NORMAL_DEGREE] THEN
      REWRITE_TAC [degree] THEN
      FIRST_ASSUM (MATCH_MP_TAC o MATCH_MP (← ARITH_RULE
       (← q r"lq < lp ==> ~(lq = 0) /\ dq <= lq - 1 ==> dq < lp - 1"))) THEN
      CONJ_TAC THENL [ASM_MESON_TAC [LENGTH_EQ_NIL], ALL_TAC] THEN
      MATCH_MP_TAC (← ARITH_RULE (← q r"m <= n ==> PRE m <= n - 1")) THEN
      REWRITE_TAC [LENGTH_NORMALIZE_LE]))
    let APPLY_pth0 := PART_MATCH (fun t => do lhand (← rand (← rand t))) pth_0
    let pth_1 ← prove
     r"~(a = Cx(&0))
       ==> p divides p'
           ==> (!x. a * poly q x - poly p' x = poly r x)
               ==> (p divides q <=> p divides r)"
     (← do
      pure (DISCH_TAC THEN REWRITE_TAC [divides, LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC (← q r"t:complex list") THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [FUN_EQ_THM, POLY_MUL] THEN
      DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [← GSYM th])) THEN EQ_TAC THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"s:complex list") MP_TAC) THENL
       [DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
        EXISTS_TAC (← q r"a ## s ++ --(Cx(&1)) ## t") THEN
        REWRITE_TAC [POLY_MUL, POLY_ADD, POLY_CMUL] THEN
        REWRITE_TAC [poly] THEN SIMPLE_COMPLEX_ARITH_TAC,
        REWRITE_TAC [POLY_MUL] THEN DISCH_TAC THEN
        EXISTS_TAC (← q r"[inv(a)] ** (t ++ s)") THEN
        X_GEN_TAC (← q r"z:complex") THEN
        ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN
        REWRITE_TAC [POLY_MUL, POLY_ADD, ← GSYM COMPLEX_MUL_ASSOC] THEN
        REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
        SUBGOAL_THEN (← q r"a * poly q z = (poly t z + poly s z) * poly p z")
        MP_TAC THENL
         [FIRST_ASSUM (MP_TAC o SPEC (← q r"z:complex")) THEN SIMPLE_COMPLEX_ARITH_TAC,
          ALL_TAC] THEN
        DISCH_THEN (MP_TAC o AP_TERM (← q r"( * ) (inv a)")) THEN
        ASM_SIMP_TAC [COMPLEX_MUL_ASSOC, COMPLEX_MUL_LINV, COMPLEX_MUL_LID]]))
    let MATCH_pth1 := MATCH_MP pth_1
    let zero_tm ← q r"Cx(&0)"
    let mkEq ← ExceptT.mk (mk_eq : IO _)
    pure (fun asm avs tm => ExceptT.run do
      let ath ← RESOLVE_EQ asm (← liftExcept (mkEq
        (← liftExcept (do last (← dest_list (← lhand tm))), zero_tm)))
      -- `let sfn = .. and n = .. in`, left to right
      let sfn := PART_MATCH (fun t => do lhand (← rand (← rand t))) (← MATCH_pth1 ath)
      let n := length (← liftExcept (do dest_list (← lhand tm)))
      let th1 ← ExceptT.mk (divideStepGo POLY_DIVIDES_PAD_CONST_RULE MPOLY_CMUL_CONV
        MPOLY_SUB_CONV avs sfn n tm)
      let th2 ← APPLY_pth0 (← liftExcept (rand (concl th1)))
      let th3 ← ExceptT.mk ((BINOP_CONV LENGTH_CONV THENC NUM_LT_CONV)
        (← liftExcept (lhand (concl th2))))
      let th4 ← MP th2 (← EQT_ELIM th3)
      let th5 ← CONV_RULE (LAND_CONV (RAND_CONV (LAND_CONV LAST_CONV))) th4
      let th6 ← TRANS th1 (← MP th5 ath)
      CONV_RULE (RAND_CONV (RAND_CONV (EXPAND_EX_BETA_RESOLVE_CONV asm))) th6)

  /- Apply basic Nullstellensatz principle. -/

  let BASIC_QUELIM_CONV : List thm → List term → ioconv ← do
    let pth_1 ← prove
     r"((?x. (poly p x = Cx(&0)) /\ ~(poly [] x = Cx(&0))) <=> F) /\
       ((?x. ~(poly [] x = Cx(&0))) <=> F) /\
       ((?x. ~(poly [c] x = Cx(&0))) <=> ~(c = Cx(&0))) /\
       ((?x. (poly [] x = Cx(&0))) <=> T) /\
       ((?x. (poly [c] x = Cx(&0))) <=> (c = Cx(&0)))"
     (← do
      pure (REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID]))
    let APPLY_pth1 ← GEN_REWRITE_CONV_NET I [pth_1]
    let pth_2 ← prove
     r"~(LAST(CONS a (CONS b p)) = Cx(&0))
       ==> ((?x. poly (CONS a (CONS b p)) x = Cx(&0)) <=> T)"
     (← do
      pure (REPEAT STRIP_TAC THEN
      MP_TAC (← SPEC (← q r"CONS (a:complex) (CONS b p)")
               FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT) THEN
      REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC [NOT_EXISTS_THM, CONS_11] THEN
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"~(ALL (\c. c = Cx(&0)) (CONS b p))")
       (fun th => MP_TAC th THEN ASM_REWRITE_TAC []) THEN
      UNDISCH_TAC (← q r"~(LAST (CONS a (CONS b p)) = Cx (&0))") THEN
      ONCE_REWRITE_TAC [LAST] THEN REWRITE_TAC [NOT_CONS_NIL] THEN
      REWRITE_TAC [(← TAUT (← q r"~a ==> ~b <=> b ==> a"))] THEN
      SPEC_TAC (← q r"p:complex list", ← q r"p:complex list") THEN
      LIST_INDUCT_TAC THEN ONCE_REWRITE_TAC [LAST] THEN
      REWRITE_TAC [ALL, NOT_CONS_NIL] THEN
      -- `FIRST_ASSUM(UNDISCH_TAC o check is_imp o concl)`
      STRIP_TAC THEN FIRST_ASSUM (fun th => tactic_of do
        pure (UNDISCH_TAC (← liftExcept (check is_imp (concl th))))) THEN
      REWRITE_TAC [LAST] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [ALL]))
    let APPLY_pth2 := PART_MATCH (fun t => do lhand (← rand t)) pth_2
    let pth_2b ← prove
     r"(?x. ~(poly p x = Cx(&0))) <=> EX (\c. ~(c = Cx(&0))) p"
     (← do
      pure (REWRITE_TAC [← GSYM NOT_FORALL_THM] THEN
      ONCE_REWRITE_TAC [(← TAUT (← q r"(~a <=> b) <=> (a <=> ~b)"))] THEN
      REWRITE_TAC [NOT_EX, ← GSYM POLY_ZERO, poly, FUN_EQ_THM]))
    let APPLY_pth2b ← GEN_REWRITE_CONV_NET I [pth_2b]
    let pth_3 ← prove
     r"~(LAST(CONS a p) = Cx(&0))
       ==> ((?x. (poly (CONS a p) x = Cx(&0)) /\ ~(poly q x = Cx(&0))) <=>
            ~((CONS a p) divides (q exp (LENGTH p))))"
     (← do
      pure (REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"CONS (a:complex) p", ← q r"q:complex list"]
                   NULLSTELLENSATZ_UNIVARIATE) THEN
      ASM_SIMP_TAC [degree, NORMALIZE_EQ, LENGTH, PRE] THEN
      SUBGOAL_THEN (← q r"~(poly (CONS a p) = poly [])")
       (fun th => REWRITE_TAC [th] THEN MESON_TAC []) THEN
      REWRITE_TAC [POLY_ZERO] THEN POP_ASSUM MP_TAC THEN
      SPEC_TAC (← q r"p:complex list", ← q r"p:complex list") THEN
      REWRITE_TAC [LAST] THEN
      LIST_INDUCT_TAC THEN REWRITE_TAC [LAST, ALL, NOT_CONS_NIL] THEN
      POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC [ALL] THEN
      CONV_TAC (fun t => (TAUT t).run)))
    let APPLY_pth3 := PART_MATCH (fun t => do lhand (← rand t)) pth_3
    let POLY_EXP_DIVIDES_CONV : List term → ioconv ← do
      let pth_4 ← prove
       r"(!x. (poly (q exp n) x = poly r x))
         ==> (p divides (q exp n) <=> p divides r)"
       (← do
        pure (SIMP_TAC [divides, POLY_EXP, FUN_EQ_THM]))
      -- `let APPLY_pth4 = .. and poly_tm = .. and REWR_POLY_EXP_CONV = ..`
      let APPLY_pth4 := MATCH_MP pth_4
      let poly_tm ← q r"poly"
      let REWR_POLY_EXP_CONV := REWR_CONV POLY_EXP
      pure (fun avs tm => ExceptT.run do
        let a ← liftExcept (hd avs)
        let tm1 ← liftExcept (do mk_comb (← mk_comb poly_tm (← rand tm)) a)
        let th1 ← ExceptT.mk (REWR_POLY_EXP_CONV tm1)
        let th2 ← TRANS th1 (← ExceptT.mk (MPOLY_POW_CONV avs (← liftExcept (rand (concl th1)))))
        PART_MATCH lhand (← APPLY_pth4 (← GEN a th2)) tm)
    pure (fun asm avs tm => ExceptT.run do
      tryWith (ExceptT.mk (APPLY_pth1 tm)) do
      tryWith (do
          let th1 ← APPLY_pth2 tm
          let th2 ← CONV_RULE (LAND_CONV (RAND_CONV (LAND_CONV LAST_CONV))) th1
          let th3 ← tryWith (do
              MATCH_MP th2 (← RESOLVE_EQ asm (← liftExcept (do rand (← lhand (concl th2))))))
            (throw "Sanity failure (2a)")
          pure th3) do
      tryWith (do
          let th1 ← ExceptT.mk (APPLY_pth2b tm)
          TRANS th1 (← ExceptT.mk (EXPAND_EX_BETA_RESOLVE_CONV asm
            (← liftExcept (rand (concl th1)))))) do
        let th1 ← APPLY_pth3 tm
        let th2 ← CONV_RULE (LAND_CONV (RAND_CONV (LAND_CONV LAST_CONV))) th1
        let th3 ← tryWith (do
            MATCH_MP th2 (← RESOLVE_EQ asm (← liftExcept (do rand (← lhand (concl th2))))))
          (throw "Sanity failure (2b)")
        let th4 ← CONV_RULE (funpow 4 RAND_CONV LENGTH_CONV) th3
        let th5 ←
           CONV_RULE (RAND_CONV (RAND_CONV (POLY_EXP_DIVIDES_CONV avs))) th4
        CONV_RULE (RAND_CONV (RAND_CONV (POLY_DIVIDES_CONV asm avs))) th5)

  /- Put into canonical form by multiplying inequalities. -/

  let POLY_NE_MULT_CONV : List term → ioconv ← do
    let pth ← prove
     r"~(poly p x = Cx(&0)) /\ ~(poly q x = Cx(&0)) <=>
       ~(poly p x * poly q x = Cx(&0))"
     (← do
      pure (REWRITE_TAC [COMPLEX_ENTIRE, DE_MORGAN_THM]))
    let APPLY_pth := REWR_CONV pth
    pure (polyNeMultGo APPLY_pth MPOLY_MUL_CONV)

  let CORE_QUELIM_CONV : List thm → List term → ioconv ← do
    let CONJ_AC_RULE := AC CONJ_ACI
    let mkEq ← ExceptT.mk (mk_eq : IO _)
    pure (fun asm avs tm => ExceptT.run do
      let (ev, bod) ← liftExcept (dest_exists tm)
      let cjs := conjuncts bod
      let (eqs, neqs) := partition is_eq cjs
      if eqs.isEmpty then
        let th1 ← MK_EXISTS ev (← ExceptT.mk (POLY_NE_MULT_CONV avs bod))
        TRANS th1 (← ExceptT.mk (BASIC_QUELIM_CONV asm avs (← liftExcept (rand (concl th1)))))
      else if length eqs > 1 then throw "CORE_QUELIM_CONV: Sanity failure"
      else if neqs.isEmpty then ExceptT.mk (BASIC_QUELIM_CONV asm avs tm) else
      let tm1 ← liftExcept (do HolCore.Bool.mk_conj (← hd eqs) (← HolCore.Bool.list_mk_conj neqs))
      let th1 ← CONJ_AC_RULE (← liftExcept (mkEq (bod, tm1)))
      let th2 ← CONV_RULE (funpow 2 RAND_CONV (POLY_NE_MULT_CONV avs)) th1
      let th3 ← MK_EXISTS ev th2
      TRANS th3 (← ExceptT.mk (BASIC_QUELIM_CONV asm avs (← liftExcept (rand (concl th3))))))

  /- Main elimination coversion (for a single quantifier). -/

  let RESOLVE_EQ_NE : List thm → term → ExceptT String IO thm ← do
    let DNE_RULE := CONV_RULE (← GEN_REWRITE_CONV_NET I
     [← TAUT (← q r"((p <=> T) <=> (~p <=> F)) /\ ((p <=> F) <=> (~p <=> T))")])
    pure (fun asm tm => do
      if is_neg tm then DNE_RULE (← RESOLVE_EQ_RAW asm (← liftExcept (rand tm)))
      else RESOLVE_EQ_RAW asm tm)

  let COMPLEX_QUELIM_CONV : List thm → List term → ioconv ← do
    -- `let pth_0 = .. and pth_1 = .. and pth_2 = .. and zero_tm = .. and
    -- true_tm = .. in`, left to right (true_tm is unused, as in quelim.ml)
    let pth_0 ← prove
     r"((poly [] x = Cx(&0)) <=> T) /\
       ((poly [] x = Cx(&0)) /\ p <=> p)"
     (← do
      pure (REWRITE_TAC [poly]))
    let pth_1 ← prove
     r"(~(poly [] x = Cx(&0)) <=> F) /\
       (~(poly [] x = Cx(&0)) /\ p <=> F)"
     (← do
      pure (REWRITE_TAC [poly]))
    let pth_2 ← prove
     r"(p ==> (q <=> r)) ==> (p /\ q <=> p /\ r)"
     (← do
      pure (CONV_TAC (fun t => (TAUT t).run)))
    let zero_tm ← q r"Cx(&0)"
    let _true_tm ← q r"T"
    let ELIM_ZERO_RULE := CONV_RULE (← GEN_REWRITE_CONV_NET RAND_CONV [pth_0])
    let ELIM_NONZERO_RULE := CONV_RULE (← GEN_REWRITE_CONV_NET RAND_CONV [pth_1])
    let INCORP_ASSUM_THM := MATCH_MP pth_2
    let CONJ_AC_RULE := AC CONJ_ACI
    let POLY_CONST_CONV : ioconv ← do
      let pth ← prove
       r"((poly [c] x = y) <=> (c = y)) /\
         (~(poly [c] x = y) <=> ~(c = y))"
       (← do
        pure (REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID]))
      pure (TRY_CONV (← GEN_REWRITE_CONV_NET I [pth]))
    -- `let EXISTS_TRIV_CONV = .. and .. and false_tm = .. in`, left to right
    let EXISTS_TRIV_CONV := REWR_CONV EXISTS_SIMP
    let EXISTS_PUSH_CONV := REWR_CONV RIGHT_EXISTS_AND_THM
    let AND_SIMP_CONV ← GEN_REWRITE_CONV_NET DEPTH_CONV
      [← TAUT (← q r"(p /\ F <=> F) /\ (p /\ T <=> p) /\
             (F /\ p <=> F) /\ (T /\ p <=> p)")]
    let RESOLVE_OR_CONST_CONV : List thm → ioconv := fun asm tm => ExceptT.run do
      tryWith (RESOLVE_EQ_NE asm tm) (ExceptT.mk (POLY_CONST_CONV tm))
    let false_tm ← q r"F"
    let mkEq ← ExceptT.mk (mk_eq : IO _)
    let P : QuelimParts := ⟨mkEq, zero_tm, false_tm, ELIM_ZERO_RULE, ELIM_NONZERO_RULE,
      INCORP_ASSUM_THM, CONJ_AC_RULE, POLY_CONST_CONV, EXISTS_TRIV_CONV, EXISTS_PUSH_CONV,
      AND_SIMP_CONV, RESOLVE_OR_CONST_CONV, BASIC_QUELIM_CONV, CORE_QUELIM_CONV, RESOLVE_EQ,
      RESOLVE_EQ_THEN, MPOLY_BASE_CONV, MPOLY_NORM_CONV, POLY_CANCEL_ENE_CONV⟩
    pure (fun asm avs => time (complexQuelimGo P asm avs))

  /- NNF conversion doing "conditionals" ~(p /\ q \/ ~p /\ r) intelligently. -/

  let NNF_COND_CONV : ioconv ← do
    let NOT_EXISTS_UNIQUE_THM ← prove
     r"~(?!x. P x) <=> (!x. ~P x) \/ ?x x'. P x /\ P x' /\ ~(x = x')"
     (← do
      pure (REWRITE_TAC [EXISTS_UNIQUE_THM, DE_MORGAN_THM, NOT_EXISTS_THM] THEN
      REWRITE_TAC [NOT_FORALL_THM, NOT_IMP, CONJ_ASSOC]))
    -- the list's TAUTs run right to left
    let t12 ← TAUT (← q r"~(p /\ q \/ ~p /\ r) <=> p /\ ~q \/ ~p /\ ~r")
    let t11 ← TAUT (← q r"(p <=> q) <=> (p /\ q) \/ (~p /\ ~q)")
    let t10 ← TAUT (← q r"~(p <=> q) <=> (p /\ ~q) \/ (~p /\ q)")
    let t5 ← TAUT (← q r"p ==> q <=> ~p \/ q")
    let t4 ← TAUT (← q r"~(p ==> q) <=> p /\ ~q")
    let t3 ← TAUT (← q r"~(p \/ q) <=> ~p /\ ~q")
    let t2 ← TAUT (← q r"~(p /\ q) <=> ~p \/ ~q")
    let t1 ← TAUT (← q r"~(~p) <=> p")
    let tauts :=
      [t1,
       t2,
       t3,
       t4,
       t5,
       NOT_FORALL_THM,
       NOT_EXISTS_THM,
       EXISTS_UNIQUE_THM,
       NOT_EXISTS_UNIQUE_THM,
       t10,
       t11,
       t12]
    GEN_REWRITE_CONV_NET TOP_SWEEP_CONV tauts

  /- Overall procedure for multiple quantifiers in any first order formula. -/

  let FULL_COMPLEX_QUELIM_CONV : ioconv ← do
    let ELIM_FORALL_CONV : ioconv ← do
      let pth ← prove r"(!x. P x) <=> ~(?x. ~(P x))" (← do pure (MESON_TAC []))
      pure (REWR_CONV pth)
    let ELIM_EQ_CONV : List term → ioconv ← do
      -- `let pth = .. and zero_tm = .. in`, left to right
      let pth ← SIMPLE_COMPLEX_ARITH (← q r"(x = y) <=> (x - y = Cx(&0))")
      let zero_tm ← q r"Cx(&0)"
      let REWR_pth := REWR_CONV pth
      pure (fun avs tm => ExceptT.run do
        if (← liftExcept (rand tm)) == zero_tm then ExceptT.mk (LAND_CONV (POLYNATE_CONV avs) tm)
        else ExceptT.mk ((REWR_pth THENC LAND_CONV (POLYNATE_CONV avs)) tm))
    -- `A THENC B THENC C`: the operands right to left
    let SIMP_DNF_CONV :=
      (← GEN_REWRITE_CONV_NET TOP_DEPTH_CONV (← basic_rewrites)) THENC
      NNF_COND_CONV THENC DNF_CONV
    let DISTRIB_EXISTS_CONV ← GEN_REWRITE_CONV_NET I [EXISTS_OR_THM]
    let TRIV_EXISTS_CONV ← GEN_REWRITE_CONV_NET I [EXISTS_SIMP]
    let complex_ty ← qty "complex"
    let fs2 ← GEN_REWRITE_CONV_NET TOP_DEPTH_CONV (← basic_rewrites)
    let fs1 ← GEN_REWRITE_CONV_NET DEPTH_CONV [CX_INJ]
    let FINAL_SIMP_CONV :=
      fs1 THENC
      REAL_RAT_REDUCE_CONV THENC
      fs2
    let go := fullQuelimGo ELIM_FORALL_CONV SIMP_DNF_CONV DISTRIB_EXISTS_CONV TRIV_EXISTS_CONV
      ELIM_EQ_CONV COMPLEX_QUELIM_CONV
    pure (fun tm =>
          let avs := List.filter (fun t => type_of t == complex_ty) (frees tm)
          (go false avs THENC FINAL_SIMP_CONV) tm)

  -- @@RETURN BEGIN
  return { MPOLY_BASE_CONV, MPOLY_NORM_CONV, MPOLY_ADD_CONV, MPOLY_TADD_CONV,
           MPOLY_CMUL_CONV, MPOLY_TCMUL_CONV, MPOLY_MUL_CONV, MPOLY_TMUL_CONV,
           MPOLY_SUB_CONV, MPOLY_POW_CONV, POLYNATE_CONV, POLY_PAD_RULE,
           POLY_CANCEL_EQ_CONV, RESOLVE_EQ_RAW, RESOLVE_EQ, POLY_CANCEL_ENE_CONV,
           RESOLVE_NE, LAST_CONV, LENGTH_CONV, EXPAND_EX_BETA_CONV,
           POLY_DIVIDES_PAD_RULE, POLY_DIVIDES_PAD_CONST_RULE,
           EXPAND_EX_BETA_RESOLVE_CONV, POLY_DIVIDES_CONV, BASIC_QUELIM_CONV,
           POLY_NE_MULT_CONV, CORE_QUELIM_CONV, RESOLVE_EQ_NE, COMPLEX_QUELIM_CONV,
           NNF_COND_CONV, FULL_COMPLEX_QUELIM_CONV }
  -- @@RETURN END

end HolComplex.Quelim

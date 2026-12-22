/- ========================================================================= -/
/- Fundamental theorem of algebra.                                         -/
/- ========================================================================= -/
/- File: HolComplex/Fundamental.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Complex/fundamental.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/analysis.ml, Library/transc.ml, Library/floor.ml, Complex/complexnumbers.ml, Complex/complex_transc.ml, Complex/cpoly.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionComplex.Fundamental fills them).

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

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolComplex.Fundamental

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD1 ADD_CLAUSES ADD_SYM ALL APPEND ARITH ARITH_EQ ARITH_EVEN
   COMPLEX_ABS_NORM COMPLEX_ADD_ASSOC COMPLEX_ADD_LDISTRIB COMPLEX_ADD_LID
   COMPLEX_ADD_RID COMPLEX_ADD_SUB COMPLEX_ADD_SYM COMPLEX_ENTIRE
   COMPLEX_EQ_ADD_LCANCEL COMPLEX_EQ_MUL_RCANCEL COMPLEX_MUL_AC
   COMPLEX_MUL_ASSOC COMPLEX_MUL_LID COMPLEX_MUL_LZERO COMPLEX_MUL_RID
   COMPLEX_MUL_RINV COMPLEX_MUL_RNEG COMPLEX_MUL_RZERO COMPLEX_MUL_SYM
   COMPLEX_NEG_NEG COMPLEX_NORM_ABS_NORM COMPLEX_NORM_CX COMPLEX_NORM_DIV
   COMPLEX_NORM_MUL COMPLEX_NORM_NEG COMPLEX_NORM_NZ COMPLEX_NORM_POS
   COMPLEX_NORM_POW COMPLEX_NORM_TRIANGLE COMPLEX_NORM_TRIANGLE_SUB
   COMPLEX_NORM_ZERO COMPLEX_POW_DIV COMPLEX_POW_II_2 COMPLEX_POW_MUL
   COMPLEX_POW_NEG COMPLEX_POW_ONE COMPLEX_POW_POW COMPLEX_SUB_0
   COMPLEX_SUB_ADD2 COMPLEX_SUB_REFL CONJ_ACI CONJ_ASSOC CONS_11 CSQRT CX_ADD
   CX_DEF CX_INJ CX_MUL CX_NEG CX_POW EVEN EVEN_EXISTS EVEN_MULT EX EXISTS_REFL
   FORALL_AND_THM GE IM LEFT_AND_EXISTS_THM LEFT_EXISTS_AND_THM
   LEFT_IMP_EXISTS_THM LENGTH LENGTH_APPEND LENGTH_EQ_NIL LENGTH_MAP
   LENGTH_REPLICATE LE_0 LE_ADD LE_SUC LE_TRANS LT_0 MAP MONO_EXISTS MR1_DEF
   NOT_EVEN NOT_EX NOT_EXISTS_THM NOT_FORALL_THM NOT_SUC ODD_EXISTS
   POW_2_SQRT_ABS RE REAL_ABS_MUL : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (REAL_ABS_NEG REAL_ABS_NUM REAL_ABS_POS REAL_ADD_RID REAL_ARCH_SIMPLE
   REAL_DIV_LMUL REAL_DIV_REFL REAL_DIV_RMUL REAL_DOWN2 REAL_EQ_LADD
   REAL_INV_DIV REAL_LET_TRANS REAL_LE_ADD REAL_LE_ADDL REAL_LE_ADDR
   REAL_LE_INV2 REAL_LE_LADD REAL_LE_LDIV_EQ REAL_LE_LMUL REAL_LE_MUL2
   REAL_LE_REFL REAL_LE_RMUL REAL_LE_SQUARE REAL_LE_SUB_LADD REAL_LE_SUB_RADD
   REAL_LE_TRANS REAL_LTE_TRANS REAL_LT_01 REAL_LT_ADDR REAL_LT_DIV
   REAL_LT_IMP_LE REAL_LT_IMP_NZ REAL_LT_INV_EQ REAL_LT_LCANCEL_IMP REAL_LT_LMUL
   REAL_LT_MUL REAL_LT_RDIV_EQ REAL_LT_REFL REAL_LT_RMUL REAL_LT_TRANS
   REAL_MUL_LID REAL_MUL_LNEG REAL_MUL_RID REAL_MUL_RNEG REAL_NEG_0 REAL_NEG_ADD
   REAL_NEG_NEG REAL_NOT_LE REAL_NOT_LT REAL_OF_NUM_EQ REAL_OF_NUM_LE
   REAL_OF_NUM_LT REAL_POS REAL_POW2_ABS REAL_POW_1_LE REAL_POW_2 REAL_POW_LE
   REAL_POW_LT REAL_SUB_LZERO REAL_SUP_EXISTS REPLICATE RIGHT_EXISTS_AND_THM
   ROOT_POW_POS SEQ SEQ_BCONV SEQ_MONOSUB SEQ_SUBLE SKOLEM_THM SQRT_1 SQRT_INJ
   SQRT_MONO_LE SQRT_MONO_LT_EQ SWAP_EXISTS_THM SWAP_FORALL_THM UNWIND_THM1
   bounded complex_add complex_div complex_neg complex_norm complex_pow
   complex_sub convergent ii num_WF o_THM poly real_abs real_div real_sub subseq : thm)
  deriving Inhabited

/-- What fundamental.ml uses from Session besides theorems. -/
structure FundamentalDeps where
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
  prioritize_complex : ExceptT String IO Unit  -- complexnumbers.ml's
  SIMPLE_COMPLEX_ARITH_TAC : tactic
  SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm
  REAL_ARITH : term → ExceptT String IO thm
  LIST_INDUCT_TAC : tactic
  core1 : CoreThms1
  core2 : CoreThms2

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
/- A trick to reduce the magnitude of a unimodular number, the reduction of  -/
/- 1 + b z^n, basic polynomial lemmas, offsetting the variable and           -/
/- Bolzano-Weierstrass for the closed disc.  (fundamental.ml 1-245)          -/
/- ------------------------------------------------------------------------- -/

structure FundReduce where
  -- @@FIELDS
  SQRT_SOS_LT_1 : thm
  SQRT_SOS_EQ_1 : thm
  UNIMODULAR_REDUCE_NORM : thm
  REDUCE_POLY_SIMPLE : thm
  POLY_CMUL_MAP : thm
  POLY_0 : thm
  POLY_BOUND_EXISTS : thm
  POLY_OFFSET_LEMMA : thm
  POLY_OFFSET : thm
  METRIC_BOUND_LEMMA : thm
  BOLZANO_WEIERSTRASS_COMPLEX_DISC : thm
  deriving Inhabited

@[nospecialize]
def setupFundReduce [HolBase] (D : FundamentalDeps) :
    ExceptT String IO FundReduce := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_MESON_TAC, INDUCT_TAC, LIST_INDUCT_TAC, MESON_TAC, REAL_ARITH,
        SIMPLE_COMPLEX_ARITH_TAC, prioritize_complex, .. } := D
  let { ADD_SYM, ALL, ARITH, ARITH_EVEN, COMPLEX_ABS_NORM, COMPLEX_ADD_LDISTRIB,
        COMPLEX_ADD_RID, COMPLEX_MUL_AC, COMPLEX_MUL_LID, COMPLEX_MUL_RID,
        COMPLEX_MUL_RINV, COMPLEX_MUL_RNEG, COMPLEX_MUL_RZERO, COMPLEX_NEG_NEG,
        COMPLEX_NORM_CX, COMPLEX_NORM_DIV, COMPLEX_NORM_MUL, COMPLEX_NORM_POS,
        COMPLEX_NORM_TRIANGLE, COMPLEX_NORM_ZERO, COMPLEX_POW_DIV, COMPLEX_POW_II_2,
        COMPLEX_POW_NEG, COMPLEX_POW_ONE, COMPLEX_POW_POW, CSQRT, CX_DEF, CX_INJ,
        CX_POW, EVEN, EVEN_EXISTS, EVEN_MULT, GE, IM, LEFT_IMP_EXISTS_THM, LENGTH,
        LE_0, LE_ADD, LE_TRANS, MAP, MR1_DEF, NOT_EVEN, ODD_EXISTS, POW_2_SQRT_ABS, RE,
        REAL_ABS_MUL, .. } := D.core1
  let { REAL_ABS_NEG, REAL_ABS_NUM, REAL_ABS_POS, REAL_ADD_RID, REAL_DIV_LMUL,
        REAL_DIV_REFL, REAL_LE_ADD, REAL_LE_ADDL, REAL_LE_ADDR, REAL_LE_MUL2,
        REAL_LE_REFL, REAL_LE_SQUARE, REAL_LE_TRANS, REAL_LTE_TRANS, REAL_LT_01,
        REAL_LT_DIV, REAL_LT_LCANCEL_IMP, REAL_MUL_LNEG, REAL_MUL_RID, REAL_MUL_RNEG,
        REAL_NEG_0, REAL_NEG_ADD, REAL_NEG_NEG, REAL_OF_NUM_EQ, REAL_OF_NUM_LT,
        REAL_POS, REAL_POW2_ABS, REAL_POW_1_LE, REAL_POW_2, REAL_SUB_LZERO,
        ROOT_POW_POS, SEQ, SEQ_BCONV, SEQ_MONOSUB, SEQ_SUBLE, SQRT_1, SQRT_INJ,
        SQRT_MONO_LE, SQRT_MONO_LT_EQ, SWAP_FORALL_THM, bounded, complex_add,
        complex_div, complex_neg, complex_norm, complex_pow, complex_sub, convergent,
        ii, num_WF, o_THM, poly, real_sub, subseq, .. } := D.core2
  -- @@SCOPE END

  prioritize_complex

  /- A cute trick to reduce magnitude of unimodular number. -/

  let SQRT_SOS_LT_1 ← prove
   r"!x y. sqrt(x pow 2 + y pow 2) < &1 <=> x pow 2 + y pow 2 < &1"
   (← do
    pure (REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [← GSYM SQRT_1] THEN
    REWRITE_TAC [REAL_POW_2] THEN
    SIMP_TAC [SQRT_MONO_LT_EQ, REAL_POS, REAL_LE_ADD, REAL_LE_SQUARE]))

  let SQRT_SOS_EQ_1 ← prove
   r"!x y. (sqrt(x pow 2 + y pow 2) = &1) <=> (x pow 2 + y pow 2 = &1)"
   (← do
    pure (REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [← GSYM SQRT_1] THEN
    REWRITE_TAC [REAL_POW_2] THEN
    SIMP_TAC [SQRT_INJ, REAL_POS, REAL_LE_ADD, REAL_LE_SQUARE]))

  let UNIMODULAR_REDUCE_NORM ← prove
   r"!z. (norm(z) = &1)
       ==> norm(z + Cx(&1)) < &1 \/
           norm(z - Cx(&1)) < &1 \/
           norm(z + ii) < &1 \/
           norm(z - ii) < &1"
   (← do
    pure (GEN_TAC THEN
    REWRITE_TAC [ii, CX_DEF, complex_add, complex_sub, complex_neg, complex_norm,
          RE, IM, REAL_ADD_RID, REAL_NEG_0, SQRT_SOS_LT_1, SQRT_SOS_EQ_1] THEN
    SIMP_TAC [REAL_POW_2,
             (← REAL_ARITH (← q r"a * a + (b + c) * (b + c) =
                       (a * a + b * b) + (&2 * b * c + c * c)")),
             (← REAL_ARITH (← q r"(b + c) * (b + c) + a * a =
                       (b * b + a * a) + (&2 * b * c + c * c)"))] THEN
    DISCH_TAC THEN REWRITE_TAC [(← REAL_ARITH (← q r"&1 + x < &1 <=> &0 < --x"))] THEN
    REWRITE_TAC [REAL_NEG_ADD, REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG] THEN
    REWRITE_TAC [REAL_MUL_RID] THEN
    MATCH_MP_TAC (← REAL_ARITH
      (← q r"~(abs(a) <= &1 /\ abs(b) <= &1)
       ==> &0 < --a + --(&1) \/ &0 < a + --(&1) \/
           &0 < --b + --(&1) \/ &0 < b + --(&1)")) THEN
    STRIP_TAC THEN UNDISCH_TAC (← q r"Re z * Re z + Im z * Im z = &1") THEN
    REWRITE_TAC [] THEN
    MATCH_MP_TAC (← REAL_ARITH
     (← q r"(&2 * r) * (&2 * r) <= &1 /\ (&2 * i) * (&2 * i) <= &1
      ==> ~(r * r + i * i = &1)")) THEN
    REWRITE_TAC [← GSYM REAL_POW_2] THEN ONCE_REWRITE_TAC [← GSYM REAL_POW2_ABS] THEN
    ASM_SIMP_TAC [REAL_POW_1_LE, REAL_ABS_POS]))

  /- Hence we can always reduce modulus of 1 + b z^n if nonzero -/

  let REDUCE_POLY_SIMPLE ← prove
   r"!b n. ~(b = Cx(&0)) /\ ~(n = 0)
         ==> ?z. norm(Cx(&1) + b * z pow n) < &1"
   (← do
    pure (GEN_TAC THEN MATCH_MP_TAC num_WF THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC (← q r"EVEN(n)") THENL
     [FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [EVEN_EXISTS]) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"m:num")) THEN
      ASM_SIMP_TAC [(← ARITH_RULE (← q r"~(2 * m = 0) ==> m < 2 * m /\ ~(m = 0)"))] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"w:complex")) THEN EXISTS_TAC (← q r"csqrt w") THEN
      ASM_REWRITE_TAC [← GSYM COMPLEX_POW_POW, CSQRT], ALL_TAC] THEN
    MP_TAC (← SPEC (← q r"Cx(norm b) / b") UNIMODULAR_REDUCE_NORM) THEN ANTS_TAC THENL
     [REWRITE_TAC [COMPLEX_NORM_DIV, COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC [COMPLEX_ABS_NORM, REAL_DIV_REFL, COMPLEX_NORM_ZERO],
      ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"?v. norm(Cx(norm b) / b + v pow n) < &1") MP_TAC THENL
     [SUBGOAL_THEN (← q r"(Cx(&1) pow n = Cx(&1)) /\
                  (--Cx(&1) pow n = --Cx(&1)) /\
                  (((ii pow n = ii) /\ (--ii pow n = --ii)) \/
                   ((ii pow n = --ii) /\ (--ii pow n = ii)))")
      MP_TAC THENL
       [ALL_TAC,
        RULE_ASSUM_TAC (REWRITE_RULE [complex_sub]) THEN ASM_MESON_TAC []] THEN
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [NOT_EVEN]) THEN
      SIMP_TAC [ODD_EXISTS, LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC (← q r"m:num") THEN DISCH_THEN (K ALL_TAC) THEN
      REWRITE_TAC [complex_pow, COMPLEX_POW_NEG, EVEN, EVEN_MULT, ARITH_EVEN] THEN
      REWRITE_TAC [← GSYM COMPLEX_POW_POW] THEN
      REWRITE_TAC [COMPLEX_POW_ONE, COMPLEX_POW_II_2, COMPLEX_MUL_LID,
                  COMPLEX_POW_NEG] THEN
      COND_CASES_TAC THEN
      REWRITE_TAC [COMPLEX_MUL_RID, COMPLEX_MUL_RNEG, COMPLEX_NEG_NEG],
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"v:complex") ASSUME_TAC) THEN
    EXISTS_TAC (← q r"v / Cx(root(n) (norm b))") THEN
    REWRITE_TAC [COMPLEX_POW_DIV, ← GSYM CX_POW] THEN
    SUBGOAL_THEN (← q r"root n (norm b) pow n = norm b") SUBST1_TAC THENL
     [UNDISCH_TAC (← q r"~(EVEN n)") THEN SPEC_TAC (← q r"n:num", ← q r"n:num") THEN
      INDUCT_TAC THEN SIMP_TAC [EVEN, ROOT_POW_POS, COMPLEX_NORM_POS],
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC (← q r"norm(Cx(norm b) / b)") THEN
    REWRITE_TAC [← GSYM COMPLEX_NORM_MUL, COMPLEX_ADD_LDISTRIB] THEN
    REWRITE_TAC [COMPLEX_MUL_RID, REAL_MUL_RID] THEN
    SUBGOAL_THEN (← q r"norm(Cx(norm b) / b) = &1") SUBST1_TAC THENL
     [REWRITE_TAC [COMPLEX_NORM_DIV, COMPLEX_NORM_CX, COMPLEX_ABS_NORM] THEN
      ASM_SIMP_TAC [REAL_DIV_REFL, COMPLEX_NORM_ZERO], ALL_TAC] THEN
    REWRITE_TAC [REAL_LT_01, complex_div] THEN
    ONCE_REWRITE_TAC [← AC COMPLEX_MUL_AC
     (← q r"(m * b') * b * p * m' = (m * m') * (b * b') * p")] THEN
    ASM_SIMP_TAC [COMPLEX_MUL_RINV, COMPLEX_MUL_LID,
                 CX_INJ, COMPLEX_NORM_ZERO] THEN
    ASM_REWRITE_TAC [← GSYM complex_div]))

  /- Basic lemmas about polynomials. -/

  let POLY_CMUL_MAP ← prove
   r"!p c x. poly (MAP (( * ) c) p) x = c * poly p x"
   (← do
    pure (LIST_INDUCT_TAC THEN REWRITE_TAC [MAP, poly, COMPLEX_MUL_RZERO] THEN
    ASM_REWRITE_TAC [COMPLEX_ADD_LDISTRIB] THEN REWRITE_TAC [COMPLEX_MUL_AC]))

  let POLY_0 ← prove
   r"!p x. ALL (\b. b = Cx(&0)) p ==> (poly p x = Cx(&0))"
   (← do
    pure (LIST_INDUCT_TAC THEN
    ASM_SIMP_TAC [ALL, poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID]))

  let POLY_BOUND_EXISTS ← prove
   r"!p r. ?m. &0 < m /\ !z. norm(z) <= r ==> norm(poly p z) <= m"
   (← do
    pure (ONCE_REWRITE_TAC [SWAP_FORALL_THM] THEN GEN_TAC THEN
    LIST_INDUCT_TAC THENL
     [EXISTS_TAC (← q r"&1") THEN REWRITE_TAC [poly, COMPLEX_NORM_CX] THEN
      REWRITE_TAC [REAL_ABS_NUM, REAL_LT_01, REAL_POS], ALL_TAC] THEN
    POP_ASSUM (X_CHOOSE_THEN (← q r"m:real") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"&1 + norm(h) + abs(r * m)") THEN
    ASM_SIMP_TAC [(← REAL_ARITH (← q r"&0 <= x /\ &0 <= y ==> &0 < &1 + x + y")),
                 REAL_ABS_POS, COMPLEX_NORM_POS] THEN
    X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
    REWRITE_TAC [poly] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"norm(h) + norm(z * poly t z)") THEN
    REWRITE_TAC [COMPLEX_NORM_TRIANGLE] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"y <= z ==> x + y <= &1 + x + abs(z)")) THEN
    REWRITE_TAC [COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC [COMPLEX_NORM_POS]))

  /- Offsetting the variable in a polynomial gives another of same degree. -/

  let POLY_OFFSET_LEMMA ← prove
   r"!a p. ?b q. (LENGTH q = LENGTH p) /\
               !x. poly (CONS b q) x = (a + x) * poly p x"
   (← do
    pure (GEN_TAC THEN LIST_INDUCT_TAC THENL
     [EXISTS_TAC (← q r"Cx(&0)") THEN EXISTS_TAC (← q r"[]:complex list") THEN
      REWRITE_TAC [poly, LENGTH, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID],
      ALL_TAC] THEN
    POP_ASSUM STRIP_ASSUME_TAC THEN
    EXISTS_TAC (← q r"a * h") THEN EXISTS_TAC (← q r"CONS (b + h) q") THEN
    ASM_REWRITE_TAC [LENGTH, poly] THEN X_GEN_TAC (← q r"x:complex ") THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"x:complex")) THEN
    REWRITE_TAC [poly] THEN DISCH_THEN (MP_TAC o AP_TERM (← q r"( * ) x")) THEN
    SIMPLE_COMPLEX_ARITH_TAC))

  let POLY_OFFSET ← prove
   r"!a p. ?q. (LENGTH q = LENGTH p) /\ !x. poly q x = poly p (a + x)"
   (← do
    pure (GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC [LENGTH, poly] THENL
     [EXISTS_TAC (← q r"[]:complex list") THEN REWRITE_TAC [poly, LENGTH], ALL_TAC] THEN
    POP_ASSUM (X_CHOOSE_THEN (← q r"p:complex list") (STRIP_ASSUME_TAC o GSYM)) THEN
    ASM_REWRITE_TAC [] THEN
    MP_TAC (← SPECL [← q r"a:complex", ← q r"p:complex list"] POLY_OFFSET_LEMMA) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"b:complex") (X_CHOOSE_THEN (← q r"r: complex list")
          (STRIP_ASSUME_TAC o GSYM))) THEN
    EXISTS_TAC (← q r"CONS (h + b) r") THEN ASM_REWRITE_TAC [LENGTH] THEN
    REWRITE_TAC [poly] THEN SIMPLE_COMPLEX_ARITH_TAC))

  /- Bolzano-Weierstrass type property for closed disc in complex plane. -/

  let METRIC_BOUND_LEMMA ← prove
   r"!x y. norm(x - y) <= abs(Re(x) - Re(y)) + abs(Im(x) - Im(y))"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [complex_norm] THEN
    MATCH_MP_TAC (← REAL_ARITH
     (← q r"a <= abs(abs x + abs y) ==> a <= abs x + abs y")) THEN
    GEN_REWRITE_TAC RAND_CONV [← GSYM POW_2_SQRT_ABS] THEN
    MATCH_MP_TAC SQRT_MONO_LE THEN
    SIMP_TAC [REAL_POW_2, REAL_LE_ADD, REAL_LE_SQUARE] THEN
    REWRITE_TAC [complex_add, complex_sub, complex_neg, RE, IM] THEN
    REWRITE_TAC [← GSYM real_sub] THEN
    REWRITE_TAC [(← REAL_ARITH (← q r"(a + b) * (a + b) = a * a + b * b + &2 * a * b"))] THEN
    REWRITE_TAC [← GSYM REAL_ABS_MUL] THEN
    REWRITE_TAC [(← REAL_ARITH (← q r"a + b <= abs a + abs b + &2 * abs c"))]))

  let BOLZANO_WEIERSTRASS_COMPLEX_DISC ← prove
   r"!s r. (!n. norm(s n) <= r)
         ==> ?f z. subseq f /\
                   !e. &0 < e ==> ?N. !n. n >= N ==> norm(s(f n) - z) < e"
   (← do
    pure (REPEAT STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"Re o (s:num->complex)") SEQ_MONOSUB) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"f:num->num") MP_TAC) THEN
    REWRITE_TAC [o_THM] THEN STRIP_TAC THEN
    MP_TAC (← SPEC (← q r"Im o (s:num->complex) o (f:num->num)") SEQ_MONOSUB) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"g:num->num") MP_TAC) THEN
    REWRITE_TAC [o_THM] THEN STRIP_TAC THEN
    EXISTS_TAC (← q r"(f:num->num) o (g:num->num)") THEN
    SUBGOAL_THEN (← q r"convergent (\n. Re(s(f n :num))) /\
                convergent (\n. Im(s((f:num->num)(g n))))")
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SEQ_BCONV THEN ASM_REWRITE_TAC [bounded] THEN
      MAP_EVERY EXISTS_TAC [← q r"r + &1", ← q r"&0", ← q r"0"] THEN
      REWRITE_TAC [GE, LE_0, MR1_DEF, REAL_SUB_LZERO, REAL_ABS_NEG] THEN
      X_GEN_TAC (← q r"n:num") THEN
      -- `W(fun (_,w) -> FIRST_ASSUM(MP_TAC o SPEC (funpow 3 rand (lhand w))))`
      W (fun (_asl, w) => tactic_of do
        pure (FIRST_ASSUM (MP_TAC o SPEC (← liftExcept (do rand (← rand (← rand (← lhand w)))))))) THEN
      REWRITE_TAC [complex_norm] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"a <= b ==> b <= r ==> a < r + &1")) THEN
      GEN_REWRITE_TAC LAND_CONV [← GSYM POW_2_SQRT_ABS] THEN
      MATCH_MP_TAC SQRT_MONO_LE THEN
      REWRITE_TAC [REAL_POW_2, REAL_LE_SQUARE, REAL_LE_ADDR, REAL_LE_ADDL],
      ALL_TAC] THEN
    REWRITE_TAC [convergent, SEQ, GE] THEN
    DISCH_THEN (CONJUNCTS_THEN2
      (X_CHOOSE_TAC (← q r"x:real")) (X_CHOOSE_TAC (← q r"y:real"))) THEN
    EXISTS_TAC (← q r"complex(x,y)") THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [← q r"subseq f", ← q r"subseq g"] THEN
      REWRITE_TAC [subseq, o_THM] THEN MESON_TAC [], ALL_TAC] THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    UNDISCH_TAC
     (← q r"!e. &0 < e
        ==> (?N. !n. N <= n ==> abs(Re(s ((f:num->num) n)) - x) < e)") THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"e / &2")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN
    ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"N2:num")) THEN DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN
    EXISTS_TAC (← q r"N1 + N2:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"&2 * e / &2") THEN
    CONJ_TAC THENL
     [ALL_TAC,
      SIMP_TAC [REAL_DIV_LMUL, REAL_OF_NUM_EQ, ARITH, REAL_LE_REFL]] THEN
    W (MP_TAC o PART_MATCH lhand METRIC_BOUND_LEMMA o lhand o snd) THEN
    MATCH_MP_TAC (← REAL_ARITH
      (← q r"a < c /\ b < c ==> x <= a + b ==> x < &2 * c")) THEN
    REWRITE_TAC [o_THM, RE, IM] THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC [LE_ADD, SEQ_SUBLE, LE_TRANS, ADD_SYM]))

  -- @@RETURN BEGIN
  return { SQRT_SOS_LT_1, SQRT_SOS_EQ_1, UNIMODULAR_REDUCE_NORM, REDUCE_POLY_SIMPLE,
           POLY_CMUL_MAP, POLY_0, POLY_BOUND_EXISTS, POLY_OFFSET_LEMMA, POLY_OFFSET,
           METRIC_BOUND_LEMMA, BOLZANO_WEIERSTRASS_COMPLEX_DISC }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- Continuity of polynomials, the minimum modulus on a disc and in the       -/
/- plane, constant functions, decomposition of polynomials and the           -/
/- fundamental theorem of algebra.  (fundamental.ml 246-683)                 -/
/- ------------------------------------------------------------------------- -/

structure FundTheorem where
  -- @@FIELDS
  POLY_CONT : thm
  POLY_MINIMUM_MODULUS_DISC : thm
  POLY_INFINITY : thm
  POLY_MINIMUM_MODULUS : thm
  constant : thm
  NONCONSTANT_LENGTH : thm
  POLY_DECOMPOSE_LEMMA : thm
  POLY_DECOMPOSE : thm
  POLY_REPLICATE_APPEND : thm
  FUNDAMENTAL_THEOREM_OF_ALGEBRA : thm
  FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT : thm
  deriving Inhabited

@[nospecialize]
def setupFundTheorem [HolBase] (D : FundamentalDeps) (BFundReduce : FundReduce) :
    ExceptT String IO FundTheorem := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, LIST_INDUCT_TAC, MESON_TAC,
        REAL_ARITH, SIMPLE_COMPLEX_ARITH, TAUT, new_definition, .. } := D
  let { ADD1, ADD_CLAUSES, ALL, APPEND, ARITH, ARITH_EQ, COMPLEX_ADD_ASSOC,
        COMPLEX_ADD_LDISTRIB, COMPLEX_ADD_LID, COMPLEX_ADD_RID, COMPLEX_ADD_SUB,
        COMPLEX_ADD_SYM, COMPLEX_ENTIRE, COMPLEX_EQ_ADD_LCANCEL,
        COMPLEX_EQ_MUL_RCANCEL, COMPLEX_MUL_AC, COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID,
        COMPLEX_MUL_LZERO, COMPLEX_MUL_RID, COMPLEX_MUL_RINV, COMPLEX_MUL_RZERO,
        COMPLEX_MUL_SYM, COMPLEX_NORM_ABS_NORM, COMPLEX_NORM_CX, COMPLEX_NORM_MUL,
        COMPLEX_NORM_NEG, COMPLEX_NORM_NZ, COMPLEX_NORM_POS, COMPLEX_NORM_POW,
        COMPLEX_NORM_TRIANGLE, COMPLEX_NORM_TRIANGLE_SUB, COMPLEX_NORM_ZERO,
        COMPLEX_POW_MUL, COMPLEX_POW_ONE, COMPLEX_SUB_0, COMPLEX_SUB_ADD2,
        COMPLEX_SUB_REFL, CONJ_ACI, CONJ_ASSOC, CONS_11, CX_ADD, CX_INJ, CX_MUL,
        CX_NEG, CX_POW, EX, EXISTS_REFL, FORALL_AND_THM, GE, LEFT_AND_EXISTS_THM,
        LEFT_EXISTS_AND_THM, LEFT_IMP_EXISTS_THM, LENGTH, LENGTH_APPEND, LENGTH_EQ_NIL,
        LENGTH_MAP, LENGTH_REPLICATE, LE_ADD, LE_SUC, LT_0, MONO_EXISTS, NOT_EX,
        NOT_EXISTS_THM, NOT_FORALL_THM, NOT_SUC, .. } := D.core1
  let { REAL_ABS_NUM, REAL_ABS_POS, REAL_ARCH_SIMPLE, REAL_DIV_LMUL, REAL_DIV_REFL,
        REAL_DIV_RMUL, REAL_DOWN2, REAL_EQ_LADD, REAL_INV_DIV, REAL_LET_TRANS,
        REAL_LE_INV2, REAL_LE_LADD, REAL_LE_LDIV_EQ, REAL_LE_LMUL, REAL_LE_MUL2,
        REAL_LE_REFL, REAL_LE_RMUL, REAL_LE_SUB_LADD, REAL_LE_SUB_RADD, REAL_LE_TRANS,
        REAL_LTE_TRANS, REAL_LT_01, REAL_LT_ADDR, REAL_LT_DIV, REAL_LT_IMP_LE,
        REAL_LT_IMP_NZ, REAL_LT_INV_EQ, REAL_LT_LMUL, REAL_LT_MUL, REAL_LT_RDIV_EQ,
        REAL_LT_REFL, REAL_LT_RMUL, REAL_LT_TRANS, REAL_MUL_LID, REAL_MUL_RID,
        REAL_NEG_NEG, REAL_NOT_LE, REAL_NOT_LT, REAL_OF_NUM_EQ, REAL_OF_NUM_LE,
        REAL_OF_NUM_LT, REAL_POW_1_LE, REAL_POW_LE, REAL_POW_LT, REAL_SUP_EXISTS,
        REPLICATE, RIGHT_EXISTS_AND_THM, SEQ_SUBLE, SKOLEM_THM, SWAP_EXISTS_THM,
        SWAP_FORALL_THM, UNWIND_THM1, complex_pow, num_WF, poly, real_abs, real_div, .. } := D.core2
  let { BOLZANO_WEIERSTRASS_COMPLEX_DISC, POLY_0, POLY_BOUND_EXISTS, POLY_CMUL_MAP,
        POLY_OFFSET, REDUCE_POLY_SIMPLE, .. } := BFundReduce
  -- @@SCOPE END

  /- Polynomial is continuous. -/

  let POLY_CONT ← prove
   r"!p z e. &0 < e
           ==> ?d. &0 < d /\ !w. &0 < norm(w - z) /\ norm(w - z) < d
                   ==> norm(poly p w - poly p z) < e"
   (← do
    pure (REPEAT STRIP_TAC THEN
    MP_TAC (← SPECL [← q r"z:complex", ← q r"p:complex list"] POLY_OFFSET) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"q:complex list") (MP_TAC o CONJUNCT2)) THEN
    DISCH_THEN (MP_TAC o GEN (← q r"w:complex") o SYM o SPEC (← q r"w - z")) THEN
    REWRITE_TAC [COMPLEX_SUB_ADD2] THEN
    DISCH_THEN (fun th => ONCE_REWRITE_TAC [th]) THEN
    REWRITE_TAC [COMPLEX_SUB_REFL] THEN
    SPEC_TAC (← q r"q:complex list", ← q r"p:complex list") THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC [poly] THENL
     [EXISTS_TAC (← q r"e:real") THEN
      ASM_REWRITE_TAC [COMPLEX_SUB_REFL, COMPLEX_NORM_CX, REAL_ABS_NUM],
      ALL_TAC] THEN
    REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_ADD_RID, COMPLEX_ADD_SUB] THEN
    MP_TAC (← SPECL [← q r"t:complex list", ← q r"&1"] POLY_BOUND_EXISTS) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"m:real") STRIP_ASSUME_TAC) THEN
    MP_TAC (← SPECL [← q r"&1", ← q r"e / m:real"] REAL_DOWN2) THEN
    ASM_SIMP_TAC [REAL_LT_DIV, REAL_LT_01] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"d:real") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"w:complex") THEN
    STRIP_TAC THEN REWRITE_TAC [COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"d * m:real") THEN
    ASM_SIMP_TAC [← GSYM REAL_LT_RDIV_EQ] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_MESON_TAC [REAL_LT_TRANS, REAL_LT_IMP_LE, COMPLEX_NORM_POS]))

  /- Hence a polynomial attains minimum on a closed disc in the complex plane. -/

  let POLY_MINIMUM_MODULUS_DISC ← prove
   r"!p r. ?z. !w. norm(w) <= r ==> norm(poly p z) <= norm(poly p w)"
   (← do
    -- `let lemma = prove ... in` first
    let lemma ← prove
     r"P /\ (m = --x) /\ --x < y <=> (--x = m) /\ P /\ m < y"
     (← do
      pure (MESON_TAC []))
    pure (REPEAT GEN_TAC THEN
    ASM_CASES_TAC (← q r"&0 <= r") THENL
     [ALL_TAC, ASM_MESON_TAC [COMPLEX_NORM_POS, REAL_LE_TRANS]] THEN
    MP_TAC (← SPEC (← q r"\x. ?z. norm(z) <= r /\ (norm(poly p z) = --x)")
      REAL_SUP_EXISTS) THEN
    REWRITE_TAC [] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [← q r"--norm(poly p (Cx(&0)))", ← q r"Cx(&0)"] THEN
        ASM_REWRITE_TAC [REAL_NEG_NEG, COMPLEX_NORM_CX, REAL_ABS_NUM],
        EXISTS_TAC (← q r"&1") THEN
        REWRITE_TAC [(← REAL_ARITH (← q r"(a = --b) <=> (--b = a:real)"))] THEN
        REWRITE_TAC [(← REAL_ARITH (← q r"x < &1 <=>  --(&1) < --x"))] THEN
        SIMP_TAC [LEFT_IMP_EXISTS_THM] THEN
        SIMP_TAC [(← REAL_ARITH (← q r"&0 <= x ==> --(&1) < x")), COMPLEX_NORM_POS]],
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"s:real") MP_TAC) THEN
    ONCE_REWRITE_TAC [(← REAL_ARITH (← q r"a < b <=> --b < --a:real"))] THEN
    ABBREV_TAC (← q r"m = --s:real") THEN
    DISCH_THEN (MP_TAC o GEN (← q r"y:real") o SPEC (← q r"--y:real")) THEN
    REWRITE_TAC [REAL_NEG_NEG] THEN
    REWRITE_TAC [LEFT_AND_EXISTS_THM, ← GSYM CONJ_ASSOC, lemma] THEN
    ONCE_REWRITE_TAC [SWAP_EXISTS_THM] THEN
    ONCE_REWRITE_TAC [(← REAL_ARITH (← q r"(--a = b) <=> (a = --b:real)"))] THEN
    REWRITE_TAC [LEFT_EXISTS_AND_THM, EXISTS_REFL] THEN
    DISCH_THEN (fun th => tactic_of do
      pure (MP_TAC th THEN MP_TAC (← SPEC (← q r"m:real") th))) THEN
    REWRITE_TAC [REAL_LT_REFL, NOT_EXISTS_THM] THEN
    REWRITE_TAC [(← TAUT (← q r"~(a /\ b) <=> a ==> ~b"))] THEN
    REWRITE_TAC [REAL_NOT_LT] THEN DISCH_TAC THEN
    DISCH_THEN (MP_TAC o GEN (← q r"n:num") o SPEC (← q r"m + inv(&(SUC n))")) THEN
    REWRITE_TAC [REAL_LT_ADDR, REAL_LT_INV_EQ, REAL_OF_NUM_LT, LT_0] THEN
    REWRITE_TAC [SKOLEM_THM, FORALL_AND_THM] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"s:num->complex") STRIP_ASSUME_TAC) THEN
    MP_TAC (← SPECL [← q r"s:num->complex", ← q r"r:real"]
      BOLZANO_WEIERSTRASS_COMPLEX_DISC) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"f:num->num") (X_CHOOSE_THEN (← q r"z:complex")
      STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC (← q r"z:complex") THEN X_GEN_TAC (← q r"w:complex") THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"norm(poly p z) = m") (fun th => ASM_SIMP_TAC [th]) THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"~(&0 < abs(a - b)) ==> (a = b)")) THEN DISCH_TAC THEN
    ABBREV_TAC (← q r"e = abs(norm(poly p z) - m)") THEN
    MP_TAC (← SPECL [← q r"p:complex list", ← q r"z:complex", ← q r"e / &2"] POLY_CONT) THEN
    ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"d:real") STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN (← q r"!w. norm(w - z) < d ==> norm(poly p w - poly p z) < e / &2")
    MP_TAC THENL
     [X_GEN_TAC (← q r"u:complex") THEN
      ASM_CASES_TAC (← q r"u = z:complex") THEN
      ASM_SIMP_TAC [COMPLEX_SUB_REFL, REAL_LT_DIV, REAL_OF_NUM_LT, ARITH,
                   COMPLEX_NORM_CX, REAL_ABS_NUM] THEN
      DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
      ASM_REWRITE_TAC [COMPLEX_NORM_NZ, COMPLEX_SUB_0], ALL_TAC] THEN
    -- `FIRST_ASSUM(K ALL_TAC o check (is_conj o lhand o snd o dest_forall o concl))`
    FIRST_ASSUM ((K ALL_TAC : thm → tactic) o check (fun th =>
      match dest_forall (concl th) >>= (fun p => lhand p.2) with
      | .ok t => is_conj t
      | .error _ => false)) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"d:real")) THEN ASM_REWRITE_TAC [GE] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"N1:num") ASSUME_TAC) THEN
    MP_TAC (← SPEC (← q r"&2 / e") REAL_ARCH_SIMPLE) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"N2:num") ASSUME_TAC) THEN
    SUBGOAL_THEN (← q r"norm(poly p (s((f:num->num) (N1 + N2))) - poly p z) < e / &2")
    MP_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [LE_ADD], ALL_TAC] THEN
    MATCH_MP_TAC (← REAL_ARITH
     (← q r"!m. abs(norm(psfn) - m) < e2 /\
        &2 * e2 <= abs(norm(psfn) - m) + norm(psfn - pz)
        ==> norm(psfn - pz) < e2 ==> F")) THEN
    EXISTS_TAC (← q r"m:real") THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"inv(&(SUC(N1 + N2)))") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC (← REAL_ARITH
         (← q r"m <= x /\ x < m + e ==> abs(x - m:real) < e")) THEN
        ASM_SIMP_TAC [] THEN
        MATCH_MP_TAC REAL_LTE_TRANS THEN
        EXISTS_TAC (← q r"m + inv(&(SUC(f(N1 + N2:num))))") THEN
        ASM_REWRITE_TAC [REAL_LE_LADD] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_SIMP_TAC [REAL_OF_NUM_LT, REAL_OF_NUM_LE, LT_0, LE_SUC, SEQ_SUBLE],
        GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_INV_DIV] THEN
        MATCH_MP_TAC REAL_LE_INV2 THEN
        ASM_SIMP_TAC [REAL_LT_DIV, REAL_OF_NUM_LT, ARITH] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"&N2") THEN
        ASM_REWRITE_TAC [REAL_OF_NUM_LE] THEN ARITH_TAC], ALL_TAC] THEN
    SIMP_TAC [REAL_DIV_LMUL, REAL_OF_NUM_EQ, ARITH] THEN
    EXPAND_TAC "e" THEN
    MATCH_MP_TAC (← REAL_ARITH
     (← q r"abs(norm(psfn) - norm(pz)) <= norm(psfn - pz)
      ==> abs(norm(pz) - m) <= abs(norm(psfn) - m) + norm(psfn - pz)")) THEN
    REWRITE_TAC [COMPLEX_NORM_ABS_NORM]))

  /- Nonzero polynomial in z goes to infinity as z does. -/

  let POLY_INFINITY ← prove
   r"!p a. EX (\b. ~(b = Cx(&0))) p
         ==> !d. ?r. !z. r <= norm(z) ==> d <= norm(poly (CONS a p) z)"
   (← do
    pure (LIST_INDUCT_TAC THEN REWRITE_TAC [EX] THEN X_GEN_TAC (← q r"a:complex") THEN
    ASM_CASES_TAC (← q r"EX (\b. ~(b = Cx(&0))) t") THEN ASM_REWRITE_TAC [] THENL
     [X_GEN_TAC (← q r"d:real") THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"h:complex")) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"r:real") o SPEC (← q r"d + norm(a)")) THEN
      EXISTS_TAC (← q r"&1 + abs(r)") THEN X_GEN_TAC (← q r"z:complex") THEN DISCH_TAC THEN
      ONCE_REWRITE_TAC [poly] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC (← q r"norm(z * poly (CONS h t) z) - norm(a)") THEN CONJ_TAC THENL
       [ALL_TAC,
        ONCE_REWRITE_TAC [COMPLEX_ADD_SYM] THEN
        REWRITE_TAC [REAL_LE_SUB_RADD, COMPLEX_NORM_TRIANGLE_SUB]] THEN
      REWRITE_TAC [REAL_LE_SUB_LADD] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC (← q r"&1 * norm(poly (CONS h t) z)") THEN CONJ_TAC THENL
       [REWRITE_TAC [REAL_MUL_LID] THEN FIRST_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC [(← REAL_ARITH (← q r"&1 + abs(r) <= x ==> r <= x"))],
        REWRITE_TAC [COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC [COMPLEX_NORM_POS] THEN
        ASM_MESON_TAC [(← REAL_ARITH (← q r"&1 + abs(r) <= x ==> &1 <= x"))]],
      RULE_ASSUM_TAC (REWRITE_RULE [NOT_EX]) THEN
      ASM_SIMP_TAC [poly, POLY_0, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
      DISCH_TAC THEN X_GEN_TAC (← q r"d:real") THEN
      EXISTS_TAC (← q r"(abs(d) + norm(a)) / norm(h)") THEN X_GEN_TAC (← q r"z:complex") THEN
      ASM_SIMP_TAC [REAL_LE_LDIV_EQ, COMPLEX_NORM_NZ, ← GSYM COMPLEX_NORM_MUL] THEN
      MATCH_MP_TAC (← REAL_ARITH
       (← q r"mzh <= mazh + ma ==> abs(d) + ma <= mzh ==> d <= mazh")) THEN
      ONCE_REWRITE_TAC [COMPLEX_ADD_SYM] THEN
      REWRITE_TAC [COMPLEX_NORM_TRIANGLE_SUB]]))

  /- Hence polynomial's modulus attains its minimum somewhere. -/

  let POLY_MINIMUM_MODULUS ← prove
   r"!p. ?z. !w. norm(poly p z) <= norm(poly p w)"
   (← do
    pure (LIST_INDUCT_TAC THEN REWRITE_TAC [poly, REAL_LE_REFL] THEN
    ASM_CASES_TAC (← q r"EX (\b. ~(b = Cx(&0))) t") THENL
     [FIRST_ASSUM (MP_TAC o SPEC (← q r"h:complex") o MATCH_MP POLY_INFINITY) THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"norm(poly (CONS h t) (Cx(&0)))")) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"r:real") ASSUME_TAC) THEN
      MP_TAC (← SPECL [← q r"CONS (h:complex) t", ← q r"abs(r)"]
         POLY_MINIMUM_MODULUS_DISC) THEN
      REWRITE_TAC [← GSYM (← CONJUNCT2 poly)] THEN
      ASM_MESON_TAC [(← REAL_ARITH (← q r"r <= z \/ z <= abs(r)")), REAL_LE_TRANS,
                    COMPLEX_NORM_CX, REAL_ABS_NUM, REAL_ABS_POS],
      FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE I [NOT_EX]) THEN
      REWRITE_TAC [] THEN DISCH_THEN (ASSUME_TAC o MATCH_MP POLY_0) THEN
      ASM_REWRITE_TAC [COMPLEX_MUL_RZERO, REAL_LE_REFL]]))

  /- Constant function (non-syntactic characterization). -/

  let constant ← new_definition
    r"constant f = !w z. f(w) = f(z)"

  let NONCONSTANT_LENGTH ← prove
   r"!p. ~constant(poly p) ==> 2 <= LENGTH p"
   (← do
    pure (REWRITE_TAC [constant] THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC [poly] THEN
    REWRITE_TAC [LENGTH, (← ARITH_RULE (← q r"2 <= SUC n <=> ~(n = 0)"))] THEN
    SIMP_TAC [(← TAUT (← q r"~a ==> ~b <=> b ==> a")), LENGTH_EQ_NIL, poly] THEN
    REWRITE_TAC [COMPLEX_MUL_RZERO]))

  /- Decomposition of polynomial, skipping zero coefficients after the first. -/

  let POLY_DECOMPOSE_LEMMA ← prove
   r"!p. ~(!z. ~(z = Cx(&0)) ==> (poly p z = Cx(&0)))
       ==> ?k a q. ~(a = Cx(&0)) /\
                   (SUC(LENGTH q + k) = LENGTH p) /\
                   !z. poly p z = z pow k * poly (CONS a q) z"
   (← do
    pure (LIST_INDUCT_TAC THENL [REWRITE_TAC [poly], ALL_TAC] THEN
    ASM_CASES_TAC (← q r"h = Cx(&0)") THENL
     [GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [poly] THEN
      ASM_SIMP_TAC [COMPLEX_ADD_LID, COMPLEX_ENTIRE] THEN
      DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") (X_CHOOSE_THEN (← q r"a:complex")
       (X_CHOOSE_THEN (← q r"q:complex list") STRIP_ASSUME_TAC))) THEN
      MAP_EVERY EXISTS_TAC [← q r"k + 1", ← q r"a:complex", ← q r"q:complex list"] THEN
      ASM_REWRITE_TAC [poly, LENGTH, ← GSYM ADD1, ADD_CLAUSES] THEN
      REWRITE_TAC [COMPLEX_ADD_LID, complex_pow, ← GSYM COMPLEX_MUL_ASSOC],
      DISCH_THEN (K ALL_TAC) THEN
      MAP_EVERY EXISTS_TAC [← q r"0", ← q r"h:complex", ← q r"t:complex list"] THEN
      ASM_REWRITE_TAC [complex_pow, COMPLEX_MUL_LID, ADD_CLAUSES, LENGTH]]))

  let POLY_DECOMPOSE ← prove
   r"!p. ~constant(poly p)
       ==> ?k a q. ~(a = Cx(&0)) /\ ~(k = 0) /\
                   (LENGTH q + k + 1 = LENGTH p) /\
                   !z. poly p z = poly p (Cx(&0)) +
                                  z pow k * poly (CONS a q) z"
   (← do
    pure (LIST_INDUCT_TAC THENL [REWRITE_TAC [constant, poly], ALL_TAC] THEN
    POP_ASSUM (K ALL_TAC) THEN DISCH_TAC THEN
    MP_TAC (← SPEC (← q r"t:complex list") POLY_DECOMPOSE_LEMMA) THEN ANTS_TAC THENL
     [POP_ASSUM MP_TAC THEN REWRITE_TAC [constant, poly] THEN
      REWRITE_TAC [(← TAUT (← q r"~b ==> ~a <=> a ==> b")), COMPLEX_EQ_ADD_LCANCEL] THEN
      SIMP_TAC [(← TAUT (← q r"~a ==> b <=> a \/ b")), ← GSYM COMPLEX_ENTIRE], ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") (X_CHOOSE_THEN (← q r"a:complex")
       (X_CHOOSE_THEN (← q r"q:complex list") STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [← q r"SUC k", ← q r"a:complex", ← q r"q:complex list"] THEN
    ASM_REWRITE_TAC [ADD_CLAUSES, ← GSYM ADD1, LENGTH, NOT_SUC] THEN
    ASM_REWRITE_TAC [poly, COMPLEX_MUL_LZERO, COMPLEX_ADD_RID, complex_pow] THEN
    REWRITE_TAC [← GSYM COMPLEX_MUL_ASSOC]))

  let POLY_REPLICATE_APPEND ← prove
   r"!n p x. poly (APPEND (REPLICATE n (Cx(&0))) p) x = x pow n * poly p x"
   (← do
    pure (INDUCT_TAC THEN
    REWRITE_TAC [REPLICATE, APPEND, complex_pow, COMPLEX_MUL_LID] THEN
    ASM_REWRITE_TAC [poly, COMPLEX_ADD_LID] THEN REWRITE_TAC [COMPLEX_MUL_ASSOC]))

  /- Fundamental theorem. -/

  let FUNDAMENTAL_THEOREM_OF_ALGEBRA ← prove
   r"!p. ~constant(poly p) ==> ?z. poly p z = Cx(&0)"
   (← do
    pure (SUBGOAL_THEN
     (← q r"!n p. (LENGTH p = n) /\ ~constant(poly p) ==> ?z. poly p z = Cx(&0)")
     (fun th => MESON_TAC [th]) THEN
    MATCH_MP_TAC num_WF THEN
    X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
    X_GEN_TAC (← q r"p:complex list") THEN STRIP_TAC THEN
    FIRST_ASSUM (MP_TAC o MATCH_MP NONCONSTANT_LENGTH) THEN
    ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
    X_CHOOSE_TAC (← q r"c:complex") (← SPEC (← q r"p:complex list") POLY_MINIMUM_MODULUS) THEN
    ASM_CASES_TAC (← q r"poly p c = Cx(&0)") THENL [ASM_MESON_TAC [], ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"c:complex", ← q r"p:complex list"] POLY_OFFSET) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"q:complex list") MP_TAC) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) ASSUME_TAC) THEN
    SUBGOAL_THEN (← q r"~constant(poly q)") ASSUME_TAC THENL
     [UNDISCH_TAC (← q r"~(constant(poly p))") THEN
      SUBGOAL_THEN (← q r"!z. poly q (z - c) = poly p z")
        (fun th => MESON_TAC [th, constant]) THEN
      ASM_MESON_TAC [(← SIMPLE_COMPLEX_ARITH (← q r"a + (x - a) = x"))], ALL_TAC] THEN
    SUBGOAL_THEN (← q r"poly p c = poly q (Cx(&0))") SUBST_ALL_TAC THENL
     [ASM_MESON_TAC [COMPLEX_ADD_RID], ALL_TAC] THEN
    SUBGOAL_THEN (← q r"!w. norm(poly q (Cx(&0))) <= norm(poly q w)") MP_TAC THENL
     [ASM_MESON_TAC [], ALL_TAC] THEN
    POP_ASSUM_LIST (MAP_EVERY (fun th => tactic_of do
      pure (if free_in (← q r"p:complex list") (concl th)
      then ALL_TAC else ASSUME_TAC th))) THEN
    MATCH_MP_TAC (← TAUT (← q r"~a ==> a ==> b")) THEN
    REWRITE_TAC [NOT_FORALL_THM, REAL_NOT_LE] THEN
    ABBREV_TAC (← q r"a0 = poly q (Cx(&0))") THEN
    SUBGOAL_THEN
     (← q r"!z. poly q z = poly (MAP (( * ) (inv(a0))) q) z * a0")
    ASSUME_TAC THENL
     [REWRITE_TAC [POLY_CMUL_MAP] THEN
      ONCE_REWRITE_TAC [← AC COMPLEX_MUL_AC (← q r"(a * b) * c = b * c * a")] THEN
      ASM_SIMP_TAC [COMPLEX_MUL_RINV, COMPLEX_MUL_RID],
      ALL_TAC] THEN
    ABBREV_TAC (← q r"r = MAP (( * ) (inv(a0))) q") THEN
    SUBGOAL_THEN (← q r"LENGTH(q:complex list) = LENGTH(r:complex list)")
    SUBST_ALL_TAC THENL
     [EXPAND_TAC "r" THEN REWRITE_TAC [LENGTH_MAP], ALL_TAC] THEN
    SUBGOAL_THEN (← q r"~(constant(poly r))") ASSUME_TAC THENL
     [UNDISCH_TAC (← q r"~constant(poly q)") THEN
      ASM_REWRITE_TAC [constant, COMPLEX_EQ_MUL_RCANCEL] THEN MESON_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN (← q r"poly r (Cx(&0)) = Cx(&1)") ASSUME_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"Cx(&0)")) THEN
      ASM_REWRITE_TAC [] THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [← GSYM COMPLEX_MUL_LID] THEN
      ASM_SIMP_TAC [COMPLEX_EQ_MUL_RCANCEL], ALL_TAC] THEN
    ASM_REWRITE_TAC [] THEN
    POP_ASSUM_LIST (MAP_EVERY (fun th => tactic_of do
      pure (if free_in (← q r"q:complex list") (concl th)
      then ALL_TAC else ASSUME_TAC th))) THEN
    ASM_SIMP_TAC [← GSYM REAL_LT_RDIV_EQ, COMPLEX_NORM_NZ, COMPLEX_NORM_MUL,
                 REAL_DIV_REFL, COMPLEX_NORM_ZERO] THEN
    FIRST_ASSUM (MP_TAC o MATCH_MP POLY_DECOMPOSE) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"k:num") (X_CHOOSE_THEN (← q r"a:complex")
          (X_CHOOSE_THEN (← q r"s:complex list") MP_TAC))) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST_ALL_TAC o SYM) MP_TAC) THEN
    DISCH_THEN (fun th => ONCE_REWRITE_TAC [th]) THEN ASM_REWRITE_TAC [] THEN
    ASM_CASES_TAC (← q r"k + 1 = n") THENL
     [UNDISCH_TAC (← q r"LENGTH(s:complex list) + k + 1 = n") THEN
      ASM_REWRITE_TAC [(← ARITH_RULE (← q r"(s + m = m) <=> (s = 0)")), LENGTH_EQ_NIL] THEN
      REWRITE_TAC [LENGTH_EQ_NIL] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [poly, COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
      ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN
      MATCH_MP_TAC REDUCE_POLY_SIMPLE THEN ASM_REWRITE_TAC [] THEN
      MAP_EVERY UNDISCH_TAC [← q r"k + 1 = n", ← q r"2 <= n"] THEN ARITH_TAC, ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"k + 1")) THEN ANTS_TAC THENL
     [UNDISCH_TAC (← q r"~(k + 1 = n)") THEN
      UNDISCH_TAC (← q r"LENGTH(s:complex list) + k + 1 = n") THEN ARITH_TAC,
      ALL_TAC] THEN
    DISCH_THEN (MP_TAC o SPEC
     (← q r"CONS (Cx(&1)) (APPEND (REPLICATE (k - 1) (Cx(&0))) [a])")) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC [LENGTH, LENGTH_APPEND, LENGTH_REPLICATE] THEN
        UNDISCH_TAC (← q r"~(k = 0)") THEN ARITH_TAC, ALL_TAC] THEN
      REWRITE_TAC [constant, POLY_REPLICATE_APPEND, poly] THEN
      REWRITE_TAC [COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
      DISCH_THEN (MP_TAC o SPECL [← q r"Cx(&0)", ← q r"Cx(&1)"]) THEN
      REWRITE_TAC [COMPLEX_MUL_LID, COMPLEX_MUL_LZERO, COMPLEX_ADD_RID] THEN
      ASM_REWRITE_TAC [COMPLEX_ENTIRE, COMPLEX_POW_ONE, (← SIMPLE_COMPLEX_ARITH
                    (← q r"(a = a + b) <=> (b = Cx(&0))"))] THEN
      REWRITE_TAC [CX_INJ, REAL_OF_NUM_EQ, ARITH_EQ], ALL_TAC] THEN
    REWRITE_TAC [constant, POLY_REPLICATE_APPEND, poly] THEN
    REWRITE_TAC [COMPLEX_MUL_RZERO, COMPLEX_ADD_RID] THEN
    ONCE_REWRITE_TAC [← AC COMPLEX_MUL_AC (← q r"a * b * c = (a * b) * c")] THEN
    REWRITE_TAC [← GSYM (← CONJUNCT2 complex_pow)] THEN
    ASM_SIMP_TAC [(← ARITH_RULE (← q r"~(k = 0) ==> (SUC(k - 1) = k)"))] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"w:complex")) THEN
    MP_TAC (← SPECL [← q r"s:complex list", ← q r"norm(w)"] POLY_BOUND_EXISTS) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"m:real") STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN (← q r"~(w = Cx(&0))") ASSUME_TAC THENL
     [UNDISCH_TAC (← q r"Cx(&1) + w pow k * a = Cx(&0)") THEN
      ONCE_REWRITE_TAC [(← TAUT (← q r"a ==> ~b <=> b ==> ~a"))] THEN
      DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC (← q r"~(k = 0)") THEN SPEC_TAC (← q r"k:num", ← q r"k:num") THEN
      INDUCT_TAC THEN REWRITE_TAC [complex_pow, COMPLEX_MUL_LZERO] THEN
      REWRITE_TAC [COMPLEX_ADD_RID, CX_INJ, REAL_OF_NUM_EQ, ARITH_EQ],
      ALL_TAC] THEN
    MP_TAC (← SPECL [← q r"&1", ← q r"inv(norm(w) pow (k + 1) * m)"] REAL_DOWN2) THEN
    ASM_SIMP_TAC [REAL_LT_01, REAL_LT_INV_EQ, REAL_LT_MUL, REAL_POW_LT,
                 COMPLEX_NORM_NZ] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:real") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"Cx(t) * w") THEN REWRITE_TAC [COMPLEX_POW_MUL] THEN
    REWRITE_TAC [COMPLEX_ADD_LDISTRIB, ← GSYM COMPLEX_MUL_ASSOC] THEN
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP (← SIMPLE_COMPLEX_ARITH
     (← q r"(a + w = Cx(&0)) ==> (w = --a)"))) THEN
    REWRITE_TAC [← GSYM CX_NEG, ← GSYM CX_POW, ← GSYM CX_MUL] THEN
    REWRITE_TAC [COMPLEX_ADD_ASSOC, ← GSYM CX_ADD] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC (← q r"norm(Cx(&1 + t pow k * -- &1)) +
              norm(Cx(t pow k) * w pow k * Cx t * w * poly s (Cx t * w))") THEN
    REWRITE_TAC [COMPLEX_NORM_TRIANGLE] THEN REWRITE_TAC [COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC (← REAL_ARITH
     (← q r"&0 <= x /\ x < t /\ t <= &1 ==> abs(&1 + t * --(&1)) + x < &1")) THEN
    REWRITE_TAC [COMPLEX_NORM_POS] THEN
    ASM_SIMP_TAC [REAL_POW_1_LE, REAL_LT_IMP_LE] THEN
    ONCE_REWRITE_TAC [COMPLEX_NORM_MUL] THEN REWRITE_TAC [COMPLEX_NORM_CX] THEN
    ASM_SIMP_TAC [real_abs, REAL_LT_IMP_LE, REAL_POW_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC [REAL_POW_LT] THEN
    ONCE_REWRITE_TAC [← AC COMPLEX_MUL_AC (← q r"a * b * c * d = b * (c * a) * d")] THEN
    REWRITE_TAC [← GSYM (← CONJUNCT2 complex_pow)] THEN
    REWRITE_TAC [COMPLEX_NORM_MUL, ADD1, COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC (← q r"abs t * norm(w pow (k + 1)) * m") THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC [COMPLEX_NORM_POS] THEN
      FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC [COMPLEX_NORM_MUL] THEN
      GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC [COMPLEX_NORM_POS] THEN
      ASM_SIMP_TAC [COMPLEX_NORM_CX, (← REAL_ARITH
        (← q r"&0 < t /\ t < &1 ==> abs(t) <= &1"))], ALL_TAC] THEN
    ASM_SIMP_TAC [← GSYM REAL_LT_RDIV_EQ, REAL_LT_MUL, COMPLEX_NORM_POW,
                 REAL_POW_LT, COMPLEX_NORM_NZ] THEN
    ASM_SIMP_TAC [real_div, REAL_MUL_LID,
                 (← REAL_ARITH (← q r"&0 < t /\ t < x ==> abs(t) < x"))]))

  /- Alternative version with a syntactic notion of constant polynomial. -/

  let FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT ← prove
   r"!p. ~(?a l. ~(a = Cx(&0)) /\ ALL (\b. b = Cx(&0)) l /\ (p = CONS a l))
       ==> ?z. poly p z = Cx(&0)"
   (← do
    pure (LIST_INDUCT_TAC THEN REWRITE_TAC [poly, CONS_11] THEN
    POP_ASSUM_LIST (K ALL_TAC) THEN
    ONCE_REWRITE_TAC [← AC CONJ_ACI (← q r"a /\ b /\ c /\ d <=> c /\ d /\ a /\ b")] THEN
    REWRITE_TAC [RIGHT_EXISTS_AND_THM, UNWIND_THM1] THEN
    ASM_CASES_TAC (← q r"h = Cx(&0)") THEN ASM_REWRITE_TAC [COMPLEX_ADD_LID] THENL
     [EXISTS_TAC (← q r"Cx(&0)") THEN ASM_REWRITE_TAC [COMPLEX_MUL_LZERO], ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC [← GSYM (← CONJUNCT2 poly)] THEN
    MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_ALGEBRA THEN
    UNDISCH_TAC (← q r"~ALL (\b. b = Cx (&0)) t") THEN
    REWRITE_TAC [(← TAUT (← q r"~b ==> ~a <=> a ==> b"))] THEN POP_ASSUM (K ALL_TAC) THEN
    REWRITE_TAC [constant, poly, REAL_EQ_LADD] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"Cx(&0)") o ONCE_REWRITE_RULE [SWAP_FORALL_THM]) THEN
    REWRITE_TAC [COMPLEX_MUL_LZERO, COMPLEX_EQ_ADD_LCANCEL] THEN
    REWRITE_TAC [COMPLEX_ENTIRE, (← TAUT (← q r"a \/ b <=> ~a ==> b"))] THEN
    SPEC_TAC (← q r"t:complex list", ← q r"p:complex list") THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC [ALL] THEN
    ASM_CASES_TAC (← q r"h = Cx(&0)") THEN
    ASM_SIMP_TAC [poly, COMPLEX_ADD_LID, COMPLEX_ENTIRE] THEN
    MP_TAC (← SPECL [← q r"t:complex list", ← q r"&1"] POLY_BOUND_EXISTS) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"m:real") STRIP_ASSUME_TAC) THEN
    MP_TAC (← SPECL [← q r"norm(h) / m", ← q r"&1"] REAL_DOWN2) THEN
    ASM_SIMP_TAC [REAL_LT_01, REAL_LT_DIV, COMPLEX_NORM_NZ] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"x:real") STRIP_ASSUME_TAC) THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"Cx(x)")) THEN
    ASM_SIMP_TAC [CX_INJ, REAL_LT_IMP_NZ] THEN
    REWRITE_TAC [(← SIMPLE_COMPLEX_ARITH (← q r"(x + y = Cx(&0)) <=> (y = --x)"))] THEN
    DISCH_THEN (MP_TAC o AP_TERM (← q r"norm")) THEN REWRITE_TAC [COMPLEX_NORM_NEG] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"abs(a) < abs(b) ==> ~(a = b)")) THEN
    REWRITE_TAC [real_abs, COMPLEX_NORM_POS] THEN
    REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_CX] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC (← q r"norm(h) / m * m") THEN
    CONJ_TAC THENL
     [ALL_TAC, ASM_SIMP_TAC [REAL_LE_REFL, REAL_DIV_RMUL, REAL_LT_IMP_NZ]] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"abs(x) * m") THEN
    ASM_SIMP_TAC [REAL_LT_RMUL, (← REAL_ARITH (← q r"&0 < x /\ x < a ==> abs(x) < a"))] THEN
    ASM_MESON_TAC [REAL_LE_LMUL, REAL_ABS_POS, COMPLEX_NORM_CX,
                  (← REAL_ARITH (← q r"&0 < x /\ x < &1 ==> abs(x) <= &1"))]))

  -- @@RETURN BEGIN
  return { POLY_CONT, POLY_MINIMUM_MODULUS_DISC, POLY_INFINITY, POLY_MINIMUM_MODULUS,
           constant, NONCONSTANT_LENGTH, POLY_DECOMPOSE_LEMMA, POLY_DECOMPOSE,
           POLY_REPLICATE_APPEND, FUNDAMENTAL_THEOREM_OF_ALGEBRA,
           FUNDAMENTAL_THEOREM_OF_ALGEBRA_ALT }
  -- @@RETURN END

end HolComplex.Fundamental

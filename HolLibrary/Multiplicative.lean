/- ========================================================================= -/
/- Multiplicative functions into N or R (could add Z, C etc.)                -/
/- ========================================================================= -/
/- File: HolLibrary/Multiplicative.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Library/multiplicative.ml`, by hand, in file
  order, in the style of HolLibrary/Pocklington.lean and HolLibrary/Card.lean
  (see there and HolMath/Base.lean for the conventions).  multiplicative.ml
  begins with `needs "Library/products.ml"`, `needs "Library/prime.ml"` and
  `needs "Library/pocklington.ml"`; the theorems it uses from those files
  and the core library are supplied via the CoreThms structures
  (SessionLibrary.Multiplicative fills them).  Each section is a bundle (a
  `structure`) built by a `setup` function; SessionLibrary/Multiplicative.lean
  builds the bundles in order and exports every name under its HOL Light
  name.

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left.  The `do` macro of HolCore/OcamlOrder.lean
  (HolLight.Syntax) binds each statement's `(← ...)` actions in that order,
  so quotations and rules (MESON, ARITH_RULE, ...) run as in HOL Light;
  where a rule is bound by a `let` before the proof, it is bound in OCaml's
  order.
-/

import HolLibrary.Pocklington

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolLibrary.Multiplicative

-- @@COREFILL BEGIN
/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES ADD_SUB ARITH_EQ CARD_CLAUSES
   CARD_SING CARD_UNION_EQ CHINESE_REMAINDER_USUAL
   COND_SWAP CONG_CHINESE_EQ CONG_DIVIDES_MODULUS
   CONG_MOD_1 CONG_TRANS CONTRAPOS_THM COPRIME_0
   COPRIME_DIVISORS COPRIME_DIVPROD COPRIME_GCD
   COPRIME_NPRODUCT COPRIME_PRIME COPRIME_PRIME_EQ
   COPRIME_SYM DE_MORGAN_THM DISJOINT
   DIVIDES_0 DIVIDES_1 DIVIDES_ANTISYM DIVIDES_DIVIDES_DIV
   DIVIDES_DIV_MULT DIVIDES_LE DIVIDES_LMUL2_EQ
   DIVIDES_MUL2 DIVIDES_ONE DIVIDES_PRIMEPOW
   DIVIDES_PRIME_PRIME DIVIDES_REFL DIVIDES_RMUL
   DIVIDES_TRANS DIVIDES_ZERO DIVISION_DECOMP DIV_0
   DIV_1 DIV_EQ_0 DIV_MULT DIV_REFL EMPTY_GSPEC EQ_ADD_LCANCEL_0
   EQ_ADD_RCANCEL_0 EQ_EXP EQ_PRIMEPOW EQ_TRANS ETA_AX EXISTS_PAIR_THM
   EXISTS_UNIQUE_DEF EXP EXP_1 EXP_ADD
   EXP_EQ_0 EXP_EXP EXP_MONO_LE_IMP
   EXP_ONE EXTENSION FINITE_COMMON_DIVISORS_EQ
   FINITE_DELETE FINITE_DIVISORS FINITE_EMPTY
   FINITE_INDUCT_STRONG FINITE_INSERT FINITE_NUMSEG
   FINITE_NUMSEG_LE FINITE_RULES
   FINITE_SPECIAL_DIVISORS FINITE_SUBSET FORALL_IN_INSERT FORALL_PAIR_THM
   GCD_1 GCD_COPRIME_EXISTS GCD_LMUL GCD_SYM GCD_ZERO IMP_CONJ IMP_IMP
   INDEX_EQ_0 INDEX_EXP INDEX_GCD INDEX_LCM INDEX_MUL INDEX_REFL INDEX_ZERO
   INDUCT_COPRIME_STRONG INFINITE IN_DELETE
   IN_ELIM_PAIR_THM IN_ELIM_THM IN_IMAGE IN_INSERT IN_INTER IN_NUMSEG
   IN_SING IN_UNIV LCM_0 LCM_DIVIDES LCM_ZERO LE LE_0
   LE_1 LE_EXP LE_REFL LE_TRANS MAX
   MIN MONO_EXISTS MONO_FORALL MULT_AC MULT_ASSOC MULT_CLAUSES MULT_EQ_0
   MULT_EQ_1 MULT_EXP MULT_SYM : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (NEUTRAL_ADD NOT_IN_EMPTY NOT_LT NOT_SUC
   NPRODUCT_CLAUSES NPRODUCT_DELETE NPRODUCT_EQ
   NPRODUCT_MUL NPRODUCT_SING NPRODUCT_SUPERSET
   NPRODUCT_UNION NSUM_0 NSUM_CLAUSES
   NSUM_CONST NSUM_CONST_NUMSEG
   NSUM_EQ_GENERAL NSUM_EQ_GENERAL_INVERSES NSUM_IMAGE NSUM_LE_NUMSEG
   NSUM_LMUL NSUM_NSUM_PRODUCT NSUM_RMUL NSUM_SING
   NSUM_SUBSET_SIMPLE PAIRWISE_INSERT PAIR_EQ PHI_0 PHI_1
   PHI_MULTIPLICATIVE PHI_PRIMEPOW PHI_PRIMEPOW_ALT PRIME_0 PRIME_1
   PRIME_DIVEXP_EQ PRIME_DIVPROD_EQ PRIME_IMP_NZ PRIME_IMP_SQUAREFREE
   REAL_ABS_NEG REAL_ABS_NUM REAL_ABS_POW REAL_ADD_RID REAL_ADD_RINV
   REAL_MUL_LID REAL_MUL_LZERO REAL_MUL_RID
   REAL_MUL_RZERO REAL_MUL_SYM REAL_OF_NUM_POW REAL_OF_NUM_SUM
   REAL_POW_ADD REAL_POW_ONE RIGHT_FORALL_IMP_THM
   SING_GSPEC SING_SUBSET SQUAREFREE_0
   SQUAREFREE_1 SQUAREFREE_EXP SQUAREFREE_MUL SQUAREFREE_PRIME SUBSET
   SUC_SUB1 SUM_CLAUSES SUM_EQ_GENERAL SUM_EQ_GENERAL_INVERSES SUM_LMUL
   SUM_SING SUM_SUM_PRODUCT SUM_SUPERSET divides
   iterate nsum num_INFINITE num_WF o_DEF prime real_pow support : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms3 where
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms4 where
  deriving Inhabited

-- @@COREFILL END

/-- What multiplicative.ml uses from Session besides theorems. -/
structure MultiplicativeDeps where
  -- definitions and parser state
  new_definition : String → ExceptT String IO thm
  prioritize_real : IO Unit
  -- decision procedures and tactics
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  NUMBER_RULE : term → ExceptT String IO thm
  NUMBER_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  SET_RULE : term → ExceptT String IO thm
  SET_TAC : List thm → tactic
  REAL_ARITH_TAC : tactic
  INDUCT_TAC : tactic
  -- conversions (HOL Light GEN_BETA_CONV, REAL_RAT_REDUCE_CONV)
  GEN_BETA_CONV : ioconv
  REAL_RAT_REDUCE_CONV : ioconv
  ASM_ARITH_TAC : tactic
  core1 : CoreThms1
  core2 : CoreThms2
  core3 : CoreThms3
  core4 : CoreThms4

/- ------------------------------------------------------------------------- -/
/- Definition of multiplicativity of functions into N.  (multiplicative.ml   -/
/- 9-149)                                                                     -/
/- ------------------------------------------------------------------------- -/

structure Basics where
  -- @@FIELDS
  multiplicative : thm
  MULTIPLICATIVE_1 : thm
  MULTIPLICATIVE : thm
  MULTIPLICATIVE_IGNOREZERO : thm
  MULTIPLICATIVE_EXPAND : thm
  MULTIPLICATIVE_CONVOLUTION : thm
  MULTIPLICATIVE_CONST : thm
  MULTIPLICATIVE_DELTA : thm
  MULTIPLICATIVE_DIVISORSUM : thm
  deriving Inhabited

@[nospecialize]
def setupBasics [HolBase] (D : MultiplicativeDeps) :
    ExceptT String IO Basics := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, GEN_BETA_CONV, MESON, NUMBER_RULE,
        SET_RULE, new_definition, .. } := D
  let { ARITH_EQ, COPRIME_0, COPRIME_DIVISORS, COPRIME_DIVPROD, COPRIME_PRIME_EQ,
        COPRIME_SYM, DE_MORGAN_THM, DISJOINT, DIVIDES_ANTISYM, DIVIDES_MUL2,
        DIVIDES_ONE, DIVIDES_PRIME_PRIME, DIVIDES_REFL, DIVIDES_RMUL, DIVISION_DECOMP,
        DIV_1, DIV_MULT, EMPTY_GSPEC, EQ_ADD_LCANCEL_0, EQ_ADD_RCANCEL_0, ETA_AX,
        EXISTS_PAIR_THM, EXISTS_UNIQUE_DEF, EXTENSION, FINITE_DIVISORS,
        FINITE_SPECIAL_DIVISORS, FORALL_PAIR_THM, IMP_IMP, INDEX_EQ_0, INDEX_EXP,
        INDEX_MUL, INDEX_REFL, INDUCT_COPRIME_STRONG, IN_ELIM_PAIR_THM, IN_ELIM_THM,
        IN_INTER, MONO_FORALL, MULT_AC, MULT_CLAUSES, MULT_EQ_0, MULT_EQ_1, MULT_SYM, .. } := D.core1
  let { NOT_IN_EMPTY, NPRODUCT_CLAUSES, NPRODUCT_EQ, NPRODUCT_SING, NPRODUCT_UNION,
        NSUM_EQ_GENERAL, NSUM_LMUL, NSUM_NSUM_PRODUCT, NSUM_SING, PAIR_EQ, PRIME_0,
        PRIME_1, PRIME_DIVEXP_EQ, PRIME_DIVPROD_EQ, SING_GSPEC, divides, .. } := D.core2
  -- @@SCOPE END

  let multiplicative ← new_definition
   r"multiplicative f <=>
       f(1) = 1 /\ !m n. coprime(m,n) ==> f(m * n) = f(m) * f(n)"

  let MULTIPLICATIVE_1 ← prove
   r"!f. multiplicative f ==> f(1) = 1"
   (SIMP_TAC [multiplicative])

  /- --------------------------------------------------------------------- -/
  /- We can really ignore the value at zero.                               -/
  /- --------------------------------------------------------------------- -/

  let MULTIPLICATIVE ← prove
   r"multiplicative f <=>
          f(1) = 1 /\
          !m n. ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) ==> f(m * n) = f(m) * f(n)"
   (REWRITE_TAC [multiplicative] THEN EQ_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC [] THEN
    MAP_EVERY X_GEN_TAC [← q "m:num", ← q "n:num"] THEN
    ASM_CASES_TAC (← q r"n = 0") THEN ASM_SIMP_TAC [MULT_CLAUSES] THEN
    ONCE_REWRITE_TAC [COPRIME_SYM] THEN
    ASM_CASES_TAC (← q r"m = 0") THEN ASM_SIMP_TAC [MULT_CLAUSES] THEN
    ASM_MESON_TAC [COPRIME_SYM, COPRIME_0, DIVIDES_ONE, MULT_CLAUSES])

  let MULTIPLICATIVE_IGNOREZERO ← prove
   r"!f g. (!n. ~(n = 0) ==> g(n) = f(n)) /\ multiplicative f
           ==> multiplicative g"
   (REPEAT GEN_TAC THEN SIMP_TAC [MULTIPLICATIVE, ARITH_EQ] THEN
    REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REPEAT (MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
    DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [MULT_EQ_0])

  /- --------------------------------------------------------------------- -/
  /- Expanding a multiplicative function in terms of values on prime powers. -/
  /- --------------------------------------------------------------------- -/

  let MULTIPLICATIVE_EXPAND ← prove
   r"!f n.
         multiplicative f /\ ~(n = 0)
         ==> f n = nproduct {p | prime p /\ p divides n}
                            (\p. f(p EXP index p n))"
   (← do
    let a7 ← ARITH_RULE (← q r"p <= 1 <=> p = 0 \/ p = 1")
    let m8 ← MESON [PRIME_DIVEXP_EQ, DIVIDES_PRIME_PRIME]
      (← q r"prime p ==> (prime q /\ q divides p EXP k <=> q = p /\ ~(k = 0))")
    let a6 ← ARITH_RULE (← q r"1 < p ==> ~(p = 0)")
    let a3 ← ARITH_RULE (← q r"1 < p ==> ~(p = 0)")
    let s5 ← SET_RULE (← q r"{x | P x \/ Q x} = {x | P x} UNION {x | Q x}")
    let m4 ← MESON [PRIME_DIVPROD_EQ]
      (← q r"prime p /\ p divides a * b <=>
             prime p /\ p divides a \/ prime p /\ p divides b")
    let a2 ← ARITH_RULE (← q r"~(n = 0) /\ ~(n = 1) <=> 1 < n")
    let m1 ← MESON [PRIME_1, DIVIDES_ONE]
      (← q r"~(prime p /\ p divides 1)")
    pure (REWRITE_TAC [multiplicative] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC (← q r"n = 1") THENL
     [ASM_REWRITE_TAC [m1] THEN
      ASM_REWRITE_TAC [EMPTY_GSPEC, NPRODUCT_CLAUSES],
      MAP_EVERY UNDISCH_TAC [← q r"~(n = 1)", ← q r"~(n = 0)"] THEN
      REWRITE_TAC [IMP_IMP, a2]] THEN
    SPEC_TAC (← q "n:num", ← q "n:num") THEN
    MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [← q "a:num", ← q "b:num"] THEN ASM_SIMP_TAC [] THEN
      REPLICATE_TAC 3 (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
      DISCH_THEN (CONJUNCTS_THEN SUBST1_TAC) THEN
      REWRITE_TAC [m4] THEN
      REWRITE_TAC [s5] THEN
      W (MP_TAC o PART_MATCH (fun c => do lhand (← rand c)) NPRODUCT_UNION o rand o snd) THEN
      ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS, a6] THEN
      ANTS_TAC THENL
       [REWRITE_TAC [DISJOINT, EXTENSION, IN_ELIM_THM,
                    IN_INTER, NOT_IN_EMPTY] THEN
        ASM_MESON_TAC [COPRIME_PRIME_EQ],
        DISCH_THEN SUBST1_TAC] THEN
      BINOP_TAC THEN MATCH_MP_TAC NPRODUCT_EQ THEN
      X_GEN_TAC (← q "p:num") THEN REWRITE_TAC [IN_ELIM_THM] THEN STRIP_TAC THEN
      AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
      ASM_SIMP_TAC [INDEX_MUL, a3] THEN
      REWRITE_TAC [EQ_ADD_LCANCEL_0, EQ_ADD_RCANCEL_0] THEN
      REWRITE_TAC [INDEX_EQ_0] THEN ASM_MESON_TAC [COPRIME_PRIME_EQ],
      SIMP_TAC [m8] THEN
      REWRITE_TAC [SING_GSPEC, NPRODUCT_SING] THEN
      SIMP_TAC [INDEX_EXP, INDEX_REFL] THEN
      REWRITE_TAC [a7] THEN
      ASM_MESON_TAC [PRIME_0, PRIME_1, MULT_CLAUSES]]))

  /- --------------------------------------------------------------------- -/
  /- A key "building block" theorem.                                       -/
  /- --------------------------------------------------------------------- -/

  let MULTIPLICATIVE_CONVOLUTION ← prove
   r"!f g. multiplicative f /\ multiplicative g
           ==> multiplicative (\n. nsum {d | d divides n}
                                        (\d. f(d) * g(n DIV d)))"
   (← do
    let n1 ← NUMBER_RULE
      (← q r"coprime(a * b:num,c * d) ==> coprime(c,a) /\ coprime(d,b)")
    let ac2 ← AC MULT_AC
      (← q r"(e * e') * d * d':num = (d * e) * (d' * e')")
    pure (REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [multiplicative] THEN
    REWRITE_TAC [MULTIPLICATIVE, ← GSYM NSUM_LMUL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC [DIVIDES_ONE, DIV_1, SING_GSPEC, NSUM_SING, MULT_CLAUSES] THEN
    MAP_EVERY X_GEN_TAC [← q "m:num", ← q "n:num"] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [MULT_SYM] THEN
    ASM_SIMP_TAC [← GSYM NSUM_LMUL, NSUM_NSUM_PRODUCT, FINITE_DIVISORS] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_EQ_GENERAL THEN
    EXISTS_TAC (← q r"\(a:num,b). a * b") THEN REWRITE_TAC [EXISTS_UNIQUE_DEF] THEN
    REWRITE_TAC [FORALL_PAIR_THM, EXISTS_PAIR_THM, IN_ELIM_PAIR_THM] THEN
    CONV_TAC (ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC [IN_ELIM_THM] THEN
    REWRITE_TAC [PAIR_EQ] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN (ASSUME_TAC o MATCH_MP DIVISION_DECOMP) THEN
      CONJ_TAC THENL [ASM_MESON_TAC [MULT_SYM], ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [← q "a1:num", ← q "b1:num", ← q "a2:num", ← q "b2:num"] THEN
      STRIP_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC [← GSYM DIVIDES_ANTISYM] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC COPRIME_DIVPROD THENL
       (List.map EXISTS_TAC [← q "b2:num", ← q "b1:num", ← q "a2:num", ← q "a1:num"]) THEN
      ASM_MESON_TAC [COPRIME_DIVISORS, DIVIDES_REFL,
                    DIVIDES_RMUL, COPRIME_SYM, MULT_SYM],
      MAP_EVERY X_GEN_TAC [← q "d:num", ← q "e:num"] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC [DIVIDES_MUL2, MULT_SYM], ALL_TAC] THEN
      MP_TAC (← REWRITE_RULE [divides] (← ASSUME (← q r"(d:num) divides n"))) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "d':num") SUBST_ALL_TAC) THEN
      MP_TAC (← REWRITE_RULE [divides] (← ASSUME (← q r"(e:num) divides m"))) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "e':num") SUBST_ALL_TAC) THEN
      RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0, DE_MORGAN_THM]) THEN
      ONCE_REWRITE_TAC [ac2] THEN
      ASM_SIMP_TAC [DIV_MULT, MULT_EQ_0] THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP n1) THEN
      ASM_SIMP_TAC [] THEN ARITH_TAC]))

  let MULTIPLICATIVE_CONST ← prove
   r"!c. multiplicative(\n. c) <=> c = 1"
   (GEN_TAC THEN REWRITE_TAC [multiplicative] THEN
    ASM_CASES_TAC (← q r"c = 1") THEN ASM_REWRITE_TAC [MULT_CLAUSES])

  let MULTIPLICATIVE_DELTA ← prove
   r"multiplicative(\n. if n = 1 then 1 else 0)"
   (REWRITE_TAC [MULTIPLICATIVE, MULT_EQ_1] THEN ARITH_TAC)

  let MULTIPLICATIVE_DIVISORSUM ← prove
   r"!f. multiplicative f ==> multiplicative (\n. nsum {d | d divides n} f)"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"f:num->num", ← q r"\n:num. 1"] MULTIPLICATIVE_CONVOLUTION) THEN
    ASM_REWRITE_TAC [MULT_CLAUSES, MULTIPLICATIVE_CONST, ETA_AX])

  -- @@RETURN BEGIN
  return { multiplicative, MULTIPLICATIVE_1, MULTIPLICATIVE, MULTIPLICATIVE_IGNOREZERO,
           MULTIPLICATIVE_EXPAND, MULTIPLICATIVE_CONVOLUTION, MULTIPLICATIVE_CONST,
           MULTIPLICATIVE_DELTA, MULTIPLICATIVE_DIVISORSUM }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Some particular multiplicative functions.  (multiplicative.ml 150-236)    -/
/- ------------------------------------------------------------------------- -/

structure Particular where
  -- @@FIELDS
  MULTIPLICATIVE_ID : thm
  MULTIPLICATIVE_POWERSUM : thm
  sigma : thm
  tau : thm
  MULTIPLICATIVE_SIGMA : thm
  MULTIPLICATIVE_TAU : thm
  MULTIPLICATIVE_PHI : thm
  MULTIPLICATIVE_GCD : thm
  PHI_EXPAND : thm
  MULTIPLICATIVE_LCM_GCD : thm
  PHI_LCM_GCD : thm
  MULTIPLICATIVE_UNIQUE : thm
  PHI_DIVISORSUM : thm
  deriving Inhabited

@[nospecialize]
def setupParticular [HolBase] (D : MultiplicativeDeps) (BBasics : Basics) :
    ExceptT String IO Particular := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, MESON_TAC, NUMBER_RULE,
        NUMBER_TAC, SET_RULE, new_definition, .. } := D
  let { DIVIDES_ANTISYM, DIVIDES_PRIMEPOW, DIVIDES_TRANS, EQ_PRIMEPOW, ETA_AX, EXP,
        EXP_1, EXP_ONE, FINITE_DIVISORS, FINITE_NUMSEG_LE, FINITE_SPECIAL_DIVISORS,
        GCD_1, GCD_SYM, GCD_ZERO, IMP_IMP, INDEX_EQ_0, INDEX_GCD, INDEX_LCM,
        INDEX_ZERO, INDUCT_COPRIME_STRONG, IN_ELIM_THM, LCM_0, LCM_DIVIDES, LCM_ZERO,
        LE, LE_EXP, MAX, MIN, MULT_CLAUSES, MULT_EQ_0, MULT_EXP, MULT_SYM, .. } := D.core1
  let { NOT_SUC, NPRODUCT_EQ, NPRODUCT_MUL, NPRODUCT_SUPERSET, NSUM_CLAUSES,
        NSUM_CONST, NSUM_IMAGE, NSUM_SING, PHI_0, PHI_1, PHI_MULTIPLICATIVE,
        PHI_PRIMEPOW, PHI_PRIMEPOW_ALT, PRIME_1, PRIME_IMP_NZ, RIGHT_FORALL_IMP_THM,
        SUBSET, SUC_SUB1, num_WF, o_DEF, .. } := D.core2
  let { MULTIPLICATIVE, MULTIPLICATIVE_DIVISORSUM, MULTIPLICATIVE_EXPAND,
        MULTIPLICATIVE_IGNOREZERO, multiplicative, .. } := BBasics
  -- @@SCOPE END

  let MULTIPLICATIVE_ID ← prove
   r"multiplicative(\n. n)"
   (REWRITE_TAC [multiplicative])

  let MULTIPLICATIVE_POWERSUM ← prove
   r"!k. multiplicative(\n. nsum {d | d divides n} (\d. d EXP k))"
   (GEN_TAC THEN MATCH_MP_TAC MULTIPLICATIVE_DIVISORSUM THEN
    REWRITE_TAC [MULTIPLICATIVE, EXP_ONE, MULT_EXP])

  let sigma ← new_definition
   r"sigma(n) = if n = 0 then 0 else nsum {d | d divides n} (\i. i)"

  let tau ← new_definition
   r"tau(n) = if n = 0 then 0 else CARD {d | d divides n}"

  let MULTIPLICATIVE_SIGMA ← prove
   r"multiplicative(sigma)"
   (MP_TAC (← SPEC (← q "1") MULTIPLICATIVE_POWERSUM) THEN
    MATCH_MP_TAC (← REWRITE_RULE [← GSYM IMP_IMP] MULTIPLICATIVE_IGNOREZERO) THEN
    SIMP_TAC [sigma, EXP_1])

  let MULTIPLICATIVE_TAU ← prove
   r"multiplicative(tau)"
   (MP_TAC (← SPEC (← q "0") MULTIPLICATIVE_POWERSUM) THEN
    MATCH_MP_TAC (← REWRITE_RULE [← GSYM IMP_IMP] MULTIPLICATIVE_IGNOREZERO) THEN
    SIMP_TAC [tau, EXP, NSUM_CONST, MULT_CLAUSES, FINITE_DIVISORS])

  let MULTIPLICATIVE_PHI ← prove
   r"multiplicative(phi)"
   (REWRITE_TAC [multiplicative, PHI_MULTIPLICATIVE, PHI_1])

  let MULTIPLICATIVE_GCD ← prove
   r"!n. multiplicative(\m. gcd(n,m))"
   (REWRITE_TAC [multiplicative, ← ONCE_REWRITE_RULE [GCD_SYM] GCD_1] THEN
    ONCE_REWRITE_TAC [← GSYM DIVIDES_ANTISYM] THEN NUMBER_TAC)

  let PHI_EXPAND ← prove
   r"!n. phi n = if n = 0 then 0
                 else nproduct {p | prime p /\ p divides n}
                               (\p. p EXP (index p n - 1) * (p - 1))"
   (GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC [PHI_0] THEN
    MP_TAC (← SPECL [← q r"phi", ← q "n:num"] MULTIPLICATIVE_EXPAND) THEN
    ASM_REWRITE_TAC [MULTIPLICATIVE_PHI] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NPRODUCT_EQ THEN SIMP_TAC [IN_ELIM_THM, PHI_PRIMEPOW_ALT] THEN
    ASM_SIMP_TAC [INDEX_EQ_0] THEN MESON_TAC [PRIME_1])

  /- --------------------------------------------------------------------- -/
  /- Values at the lcm and the gcd.                                        -/
  /- --------------------------------------------------------------------- -/

  let MULTIPLICATIVE_LCM_GCD ← prove
   r"!f m n.
        multiplicative f /\ ~(m = 0) /\ ~(n = 0)
        ==> f m * f n = f(lcm(m,n)) * f(gcd(m,n))"
   (REPEAT STRIP_TAC THEN
    ABBREV_TAC (← q r"P = {p | prime p /\ p divides (m * n)}") THEN
    SUBGOAL_THEN (← q r"FINITE(P:num->bool)") ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN MATCH_MP_TAC FINITE_SPECIAL_DIVISORS THEN
      ASM_REWRITE_TAC [MULT_EQ_0],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!N. ~(N = 0) /\ N divides (m * n)
          ==> (f:num->num) N = nproduct P (\p. f(p EXP index p N))")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"f:num->num", ← q r"N:num"] MULTIPLICATIVE_EXPAND) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC NPRODUCT_SUPERSET THEN
      EXPAND_TAC "P" THEN REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN
      CONJ_TAC THENL [ASM_MESON_TAC [DIVIDES_TRANS], ALL_TAC] THEN
      X_GEN_TAC (← q r"p:num") THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"index p N = 0") SUBST1_TAC THENL
       [MATCH_MP_TAC INDEX_ZERO THEN ASM_MESON_TAC [], ALL_TAC] THEN
      REWRITE_TAC [EXP] THEN ASM_MESON_TAC [multiplicative],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"~(lcm(m,n) = 0) /\ lcm(m,n) divides (m * n) /\
      ~(gcd(m,n) = 0) /\ gcd(m,n) divides (m * n) /\
      m divides (m * n) /\ n divides (m * n)")
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC [LCM_ZERO, GCD_ZERO] THEN
      REWRITE_TAC [LCM_DIVIDES] THEN CONV_TAC NUMBER_RULE,
      ALL_TAC] THEN
    ASM_SIMP_TAC [] THEN ASM_SIMP_TAC [← GSYM NPRODUCT_MUL] THEN
    MATCH_MP_TAC NPRODUCT_EQ THEN
    X_GEN_TAC (← q r"p:num") THEN EXPAND_TAC "P" THEN REWRITE_TAC [IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_SIMP_TAC [INDEX_LCM, INDEX_GCD] THEN
    REWRITE_TAC [MAX, MIN] THEN COND_CASES_TAC THEN
    REWRITE_TAC [MULT_SYM])

  let PHI_LCM_GCD ← prove
   r"!m n. phi m * phi n = phi(lcm(m,n)) * phi(gcd(m,n))"
   (REPEAT GEN_TAC THEN
    ASM_CASES_TAC (← q r"m = 0") THEN ASM_REWRITE_TAC [PHI_0, LCM_0, MULT_CLAUSES] THEN
    ASM_CASES_TAC (← q r"n = 0") THEN ASM_REWRITE_TAC [PHI_0, LCM_0, MULT_CLAUSES] THEN
    MATCH_MP_TAC MULTIPLICATIVE_LCM_GCD THEN
    ASM_REWRITE_TAC [MULTIPLICATIVE_PHI])

  /- --------------------------------------------------------------------- -/
  /- Uniqueness of multiplicative functions if equal on prime powers.      -/
  /- --------------------------------------------------------------------- -/

  let MULTIPLICATIVE_UNIQUE ← prove
   r"!f g. multiplicative f /\ multiplicative g /\
           (!p k. prime p ==> f(p EXP k) = g(p EXP k))
           ==> !n. ~(n = 0) ==> f n = g n"
   (← do
    let a1 ← ARITH_RULE (← q r"~(n = 0) ==> n = 1 \/ 1 < n")
    pure (REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN
    X_GEN_TAC (← q "n:num") THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM (DISJ_CASES_THEN2 ASSUME_TAC MP_TAC o MATCH_MP a1)
    THENL [ASM_MESON_TAC [multiplicative], ALL_TAC] THEN
    SPEC_TAC (← q "n:num", ← q "n:num") THEN MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN
    ASM_MESON_TAC [multiplicative]))

  /- --------------------------------------------------------------------- -/
  /- Derive the divisor-sum identity for phi from this.                    -/
  /- --------------------------------------------------------------------- -/

  let PHI_DIVISORSUM ← prove
   r"!n. ~(n = 0) ==> nsum {d | d divides n} (\d. phi(d)) = n"
   (← do
    let a5 ← ARITH_RULE (← q r"a:num <= b ==> b - a + a = b")
    let a4 ← ARITH_RULE (← q r"~(SUC k <= k)")
    let s3 ← SET_RULE (← q r"{i:num | i = a \/ i <= b} = a INSERT {i | i <= b}")
    let s2 ← SET_RULE (← q r"{x | x = 0} = {0}")
    let s1 ← SET_RULE
      (← q r"{d | ?i. i <= k /\ d = p EXP i} = IMAGE (\i. p EXP i) {i | i <= k}")
    pure (MATCH_MP_TAC MULTIPLICATIVE_UNIQUE THEN REWRITE_TAC [MULTIPLICATIVE_ID] THEN
    SIMP_TAC [MULTIPLICATIVE_DIVISORSUM, ETA_AX, MULTIPLICATIVE_PHI] THEN
    SIMP_TAC [DIVIDES_PRIMEPOW, s1] THEN
    SIMP_TAC [NSUM_IMAGE, EQ_PRIMEPOW, o_DEF, PHI_PRIMEPOW] THEN
    REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    INDUCT_TAC THEN REWRITE_TAC [LE, NOT_SUC] THEN
    REWRITE_TAC [← CONJUNCT1 EXP, s2, NSUM_SING] THEN
    REWRITE_TAC [s3] THEN
    ASM_SIMP_TAC [NSUM_CLAUSES, FINITE_NUMSEG_LE, NOT_SUC] THEN
    REWRITE_TAC [IN_ELIM_THM, SUC_SUB1, a4] THEN
    MATCH_MP_TAC a5 THEN
    ASM_SIMP_TAC [LE_EXP, PRIME_IMP_NZ] THEN ARITH_TAC))

  -- @@RETURN BEGIN
  return { MULTIPLICATIVE_ID, MULTIPLICATIVE_POWERSUM, sigma, tau, MULTIPLICATIVE_SIGMA,
           MULTIPLICATIVE_TAU, MULTIPLICATIVE_PHI, MULTIPLICATIVE_GCD, PHI_EXPAND,
           MULTIPLICATIVE_LCM_GCD, PHI_LCM_GCD, MULTIPLICATIVE_UNIQUE, PHI_DIVISORSUM }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Now the real analog.  (multiplicative.ml 237-322)                         -/
/- ------------------------------------------------------------------------- -/

structure Real where
  -- @@FIELDS
  real_multiplicative : thm
  REAL_MULTIPLICATIVE : thm
  REAL_MULTIPLICATIVE_CONST : thm
  REAL_MULTIPLICATIVE_DELTA : thm
  REAL_MULTIPLICATIVE_IGNOREZERO : thm
  REAL_MULTIPLICATIVE_CONVOLUTION : thm
  REAL_MULTIPLICATIVE_DIVISORSUM : thm
  deriving Inhabited

@[nospecialize]
def setupReal [HolBase] (D : MultiplicativeDeps) :
    ExceptT String IO Real := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, NUMBER_RULE, REAL_ARITH_TAC, new_definition, .. } := D
  let { ARITH_EQ, COPRIME_0, COPRIME_DIVISORS, COPRIME_DIVPROD, COPRIME_SYM,
        DE_MORGAN_THM, DIVIDES_ANTISYM, DIVIDES_MUL2, DIVIDES_ONE, DIVIDES_REFL,
        DIVIDES_RMUL, DIVISION_DECOMP, DIV_1, DIV_MULT, ETA_AX, EXISTS_PAIR_THM,
        EXISTS_UNIQUE_DEF, FINITE_DIVISORS, FORALL_PAIR_THM, IN_ELIM_PAIR_THM,
        IN_ELIM_THM, MONO_FORALL, MULT_AC, MULT_CLAUSES, MULT_EQ_0, MULT_EQ_1,
        MULT_SYM, .. } := D.core1
  let { PAIR_EQ, REAL_MUL_LID, REAL_MUL_RID, REAL_MUL_SYM, SING_GSPEC, SUM_EQ_GENERAL,
        SUM_LMUL, SUM_SING, SUM_SUM_PRODUCT, divides, .. } := D.core2
  -- @@SCOPE END

  let real_multiplicative ← new_definition
   r"real_multiplicative (f:num->real) <=>
       f(1) = &1 /\ !m n. coprime(m,n) ==> f(m * n) = f(m) * f(n)"

  let REAL_MULTIPLICATIVE ← prove
   r"real_multiplicative f <=>
          f(1) = &1 /\
          !m n. ~(m = 0) /\ ~(n = 0) /\ coprime(m,n) ==> f(m * n) = f(m) * f(n)"
   (REWRITE_TAC [real_multiplicative] THEN EQ_TAC THEN
    STRIP_TAC THEN ASM_SIMP_TAC [] THEN
    MAP_EVERY X_GEN_TAC [← q "m:num", ← q "n:num"] THEN
    ASM_CASES_TAC (← q r"n = 0") THEN
    ASM_SIMP_TAC [COPRIME_0, MULT_CLAUSES, REAL_MUL_LID] THEN
    ONCE_REWRITE_TAC [COPRIME_SYM] THEN
    ASM_CASES_TAC (← q r"m = 0") THEN
    ASM_SIMP_TAC [COPRIME_0, MULT_CLAUSES, REAL_MUL_RID] THEN
    ASM_MESON_TAC [COPRIME_SYM, COPRIME_0, DIVIDES_ONE, MULT_CLAUSES])

  let REAL_MULTIPLICATIVE_CONST ← prove
   r"!c. real_multiplicative(\n. c) <=> c = &1"
   (GEN_TAC THEN REWRITE_TAC [real_multiplicative] THEN
    ASM_CASES_TAC (← q r"c:real = &1") THEN ASM_REWRITE_TAC [REAL_MUL_LID])

  let REAL_MULTIPLICATIVE_DELTA ← prove
   r"real_multiplicative(\n. if n = 1 then &1 else &0)"
   (REWRITE_TAC [REAL_MULTIPLICATIVE, MULT_EQ_1] THEN REAL_ARITH_TAC)

  let REAL_MULTIPLICATIVE_IGNOREZERO ← prove
   r"!f g. (!n. ~(n = 0) ==> g(n) = f(n)) /\ real_multiplicative f
           ==> real_multiplicative g"
   (REPEAT GEN_TAC THEN SIMP_TAC [REAL_MULTIPLICATIVE, ARITH_EQ] THEN
    REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    REPEAT (MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
    DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC [] THEN ASM_MESON_TAC [MULT_EQ_0])

  let REAL_MULTIPLICATIVE_CONVOLUTION ← prove
   r"!f g. real_multiplicative f /\ real_multiplicative g
           ==> real_multiplicative (\n. sum {d | d divides n}
                                            (\d. f(d) * g(n DIV d)))"
   (← do
    let n1 ← NUMBER_RULE
      (← q r"coprime(a * b:num,c * d) ==> coprime(c,a) /\ coprime(d,b)")
    let ac2 ← AC MULT_AC
      (← q r"(e * e') * d * d':num = (d * e) * (d' * e')")
    pure (REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [real_multiplicative] THEN
    REWRITE_TAC [REAL_MULTIPLICATIVE, ← GSYM SUM_LMUL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC [DIVIDES_ONE, DIV_1, SING_GSPEC, SUM_SING, REAL_MUL_LID] THEN
    MAP_EVERY X_GEN_TAC [← q "m:num", ← q "n:num"] THEN STRIP_TAC THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC [← GSYM SUM_LMUL, SUM_SUM_PRODUCT, FINITE_DIVISORS] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_EQ_GENERAL THEN
    EXISTS_TAC (← q r"\(a:num,b). a * b") THEN REWRITE_TAC [EXISTS_UNIQUE_DEF] THEN
    REWRITE_TAC [FORALL_PAIR_THM, EXISTS_PAIR_THM, IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC [IN_ELIM_THM, PAIR_EQ] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN (ASSUME_TAC o MATCH_MP DIVISION_DECOMP) THEN
      CONJ_TAC THENL [ASM_MESON_TAC [MULT_SYM], ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [← q "a1:num", ← q "b1:num", ← q "a2:num", ← q "b2:num"] THEN
      STRIP_TAC THEN FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC [← GSYM DIVIDES_ANTISYM] THEN REPEAT CONJ_TAC THEN
      MATCH_MP_TAC COPRIME_DIVPROD THENL
       (List.map EXISTS_TAC [← q "b2:num", ← q "b1:num", ← q "a2:num", ← q "a1:num"]) THEN
      ASM_MESON_TAC [COPRIME_DIVISORS, DIVIDES_REFL,
                    DIVIDES_RMUL, COPRIME_SYM, MULT_SYM],
      MAP_EVERY X_GEN_TAC [← q "d:num", ← q "e:num"] THEN STRIP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC [DIVIDES_MUL2, MULT_SYM], ALL_TAC] THEN
      MP_TAC (← REWRITE_RULE [divides] (← ASSUME (← q r"(d:num) divides n"))) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "d':num") SUBST_ALL_TAC) THEN
      MP_TAC (← REWRITE_RULE [divides] (← ASSUME (← q r"(e:num) divides m"))) THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "e':num") SUBST_ALL_TAC) THEN
      RULE_ASSUM_TAC (REWRITE_RULE [MULT_EQ_0, DE_MORGAN_THM]) THEN
      ONCE_REWRITE_TAC [ac2] THEN
      ASM_SIMP_TAC [DIV_MULT, MULT_EQ_0] THEN
      FIRST_ASSUM (ASSUME_TAC o MATCH_MP n1) THEN
      ASM_SIMP_TAC [] THEN REAL_ARITH_TAC]))

  let REAL_MULTIPLICATIVE_DIVISORSUM ← prove
   r"!f. real_multiplicative f
         ==> real_multiplicative (\n. sum {d | d divides n} f)"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"f:num->real", ← q r"(\n. &1):num->real"]
       REAL_MULTIPLICATIVE_CONVOLUTION) THEN
    ASM_REWRITE_TAC [REAL_MUL_RID, REAL_MULTIPLICATIVE_CONST, ETA_AX])

  -- @@RETURN BEGIN
  return { real_multiplicative, REAL_MULTIPLICATIVE, REAL_MULTIPLICATIVE_CONST,
           REAL_MULTIPLICATIVE_DELTA, REAL_MULTIPLICATIVE_IGNOREZERO,
           REAL_MULTIPLICATIVE_CONVOLUTION, REAL_MULTIPLICATIVE_DIVISORSUM }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The Mobius function (into the reals).  (multiplicative.ml 323-448)         -/
/- ------------------------------------------------------------------------- -/

structure Mobius where
  -- @@FIELDS
  mobius : thm
  MOBIUS_ALT : thm
  MOBIUS_0 : thm
  MOBIUS_1 : thm
  REAL_ABS_MOBIUS : thm
  MOBIUS_MULT : thm
  REAL_MULTIPLICATIVE_MOBIUS : thm
  MOBIUS_PRIME : thm
  MOBIUS_PRIMEPOW : thm
  DIVISORSUM_MOBIUS : thm
  MOBIUS_INVERSION : thm
  CHINESE_REMAINDER_FAMILY : thm
  CONG_CHINESE_FAMILY_EQ : thm
  divisor_sum : thm
  DIVISOR_SUM_0 : thm
  DIVISOR_SUM_1 : thm
  MULTIPLICATIVE_DIVISOR_SUM : thm
  DIVISOR_SUM_PRIME : thm
  DIVISOR_SUM_PRIMEPOW : thm
  DIVISOR_SUM_SIGMA : thm
  DIVISOR_SUM_TAU : thm
  DIVISOR_SUM_LE : thm
  DIVISOR_SUM_GE : thm
  DIVISOR_SUM_EQ_0 : thm
  REAL_OF_NUM_DIVISOR_SUM : thm
  DIVISOR_SUM_MUL : thm
  deriving Inhabited

@[nospecialize]
def setupMobius [HolBase] (D : MultiplicativeDeps) (BParticular : Particular) (BReal : Real) :
    ExceptT String IO Mobius := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, MESON, MESON_TAC, NUMBER_RULE,
        REAL_RAT_REDUCE_CONV, SET_RULE, SET_TAC, new_definition, prioritize_real, .. } := D
  let { ADD_CLAUSES, ADD_SUB, CARD_CLAUSES, CARD_SING, CARD_UNION_EQ,
        CHINESE_REMAINDER_USUAL, COND_SWAP, CONG_CHINESE_EQ, CONG_DIVIDES_MODULUS,
        CONG_MOD_1, CONG_TRANS, CONTRAPOS_THM, COPRIME_GCD, COPRIME_NPRODUCT,
        COPRIME_PRIME, DE_MORGAN_THM, DIVIDES_0, DIVIDES_1, DIVIDES_DIVIDES_DIV,
        DIVIDES_DIV_MULT, DIVIDES_LE, DIVIDES_LMUL2_EQ, DIVIDES_ONE, DIVIDES_PRIMEPOW,
        DIVIDES_PRIME_PRIME, DIVIDES_REFL, DIVIDES_ZERO, DIV_0, DIV_EQ_0, DIV_MULT,
        DIV_REFL, EQ_EXP, EQ_TRANS, ETA_AX, EXP, EXP_1, EXP_ADD, EXP_EQ_0, EXP_EXP,
        EXP_MONO_LE_IMP, EXP_ONE, EXTENSION, FINITE_COMMON_DIVISORS_EQ, FINITE_DELETE,
        FINITE_DIVISORS, FINITE_EMPTY, FINITE_INDUCT_STRONG, FINITE_INSERT,
        FINITE_NUMSEG, FINITE_RULES, FINITE_SPECIAL_DIVISORS, FINITE_SUBSET,
        FORALL_IN_INSERT, FORALL_PAIR_THM, GCD_COPRIME_EXISTS, GCD_LMUL, GCD_ZERO,
        IMP_CONJ, INDUCT_COPRIME_STRONG, INFINITE, IN_DELETE, IN_ELIM_PAIR_THM,
        IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_NUMSEG, IN_SING, IN_UNIV, LE_0, LE_1,
        LE_REFL, LE_TRANS, MONO_EXISTS, MULT_AC, MULT_ASSOC, MULT_CLAUSES, MULT_EQ_0,
        MULT_EXP, MULT_SYM, .. } := D.core1
  let { NEUTRAL_ADD, NOT_IN_EMPTY, NOT_LT, NPRODUCT_CLAUSES, NPRODUCT_DELETE, NSUM_0,
        NSUM_CLAUSES, NSUM_CONST, NSUM_CONST_NUMSEG, NSUM_EQ_GENERAL_INVERSES,
        NSUM_IMAGE, NSUM_LE_NUMSEG, NSUM_LMUL, NSUM_NSUM_PRODUCT, NSUM_RMUL, NSUM_SING,
        NSUM_SUBSET_SIMPLE, PAIRWISE_INSERT, PAIR_EQ, PRIME_0, PRIME_1,
        PRIME_DIVPROD_EQ, PRIME_IMP_SQUAREFREE, REAL_ABS_NEG, REAL_ABS_NUM,
        REAL_ABS_POW, REAL_ADD_RID, REAL_ADD_RINV, REAL_MUL_LZERO, REAL_MUL_RID,
        REAL_MUL_RZERO, REAL_MUL_SYM, REAL_OF_NUM_POW, REAL_OF_NUM_SUM, REAL_POW_ADD,
        REAL_POW_ONE, SING_GSPEC, SING_SUBSET, SQUAREFREE_0, SQUAREFREE_1,
        SQUAREFREE_EXP, SQUAREFREE_MUL, SQUAREFREE_PRIME, SUBSET, SUM_CLAUSES,
        SUM_EQ_GENERAL_INVERSES, SUM_LMUL, SUM_SING, SUM_SUM_PRODUCT, SUM_SUPERSET,
        divides, iterate, nsum, num_INFINITE, o_DEF, prime, real_pow, support, .. } := D.core2
  let { MULTIPLICATIVE_POWERSUM, sigma, tau, .. } := BParticular
  let { REAL_MULTIPLICATIVE_DIVISORSUM, real_multiplicative, .. } := BReal
  -- @@SCOPE END

  prioritize_real

  let mobius ← new_definition
   r"mobius(n) = if squarefree n then --(&1) pow CARD {p | prime p /\ p divides n}
                else &0:real"

  let MOBIUS_ALT ← prove
   r"!n. mobius(n) = if ?p. prime p /\ (p EXP 2) divides n then &0
                     else --(&1) pow CARD {p | prime p /\ p divides n}"
   (← do
    let m1 ← MESON [] (← q r"~(?x. P x /\ Q x) <=> !x. P x ==> ~Q x")
    pure (ONCE_REWRITE_TAC [← GSYM COND_SWAP] THEN
    REWRITE_TAC [m1] THEN
    REWRITE_TAC [← GSYM SQUAREFREE_PRIME, ← GSYM mobius]))

  let MOBIUS_0 ← prove
   r"mobius 0 = &0"
   (REWRITE_TAC [mobius, SQUAREFREE_0])

  let MOBIUS_1 ← prove
   r"mobius 1 = &1"
   (REWRITE_TAC [mobius, SQUAREFREE_1, DIVIDES_ONE] THEN
    SUBGOAL_THEN (← q r"{p | prime p /\ p = 1} = {}")
     (fun th => SIMP_TAC [th, CARD_CLAUSES, real_pow]) THEN SET_TAC [PRIME_1])

  let REAL_ABS_MOBIUS ← prove
   r"!n. abs(mobius n) <= &1"
   (GEN_TAC THEN REWRITE_TAC [mobius] THEN COND_CASES_TAC THEN
    REWRITE_TAC [REAL_ABS_POW, REAL_ABS_NEG, REAL_POW_ONE, REAL_ABS_NUM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV)

  let MOBIUS_MULT ← prove
   r"!a b. coprime(a,b) ==> mobius(a * b) = mobius a * mobius b"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [mobius, SQUAREFREE_MUL] THEN
    MAP_EVERY ASM_CASES_TAC [← q r"squarefree a", ← q r"squarefree b"] THEN
    ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO] THEN
    REWRITE_TAC [← GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN
    ASM_CASES_TAC (← q r"a = 0") THENL [ASM_MESON_TAC [SQUAREFREE_0], ALL_TAC] THEN
    ASM_CASES_TAC (← q r"b = 0") THENL [ASM_MESON_TAC [SQUAREFREE_0], ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_UNION_EQ THEN
    ASM_SIMP_TAC [FINITE_SPECIAL_DIVISORS, MULT_EQ_0] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o MATCH_MP COPRIME_PRIME) THEN SET_TAC [],
      MP_TAC PRIME_DIVPROD_EQ THEN ASM SET_TAC []])

  let REAL_MULTIPLICATIVE_MOBIUS ← prove
   r"real_multiplicative mobius"
   (SIMP_TAC [real_multiplicative, MOBIUS_1, MOBIUS_MULT])

  let MOBIUS_PRIME ← prove
   r"!p. prime p ==> mobius(p) = -- &1"
   (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [mobius, PRIME_IMP_SQUAREFREE] THEN
    SUBGOAL_THEN (← q r"{q | prime q /\ q divides p} = {p}") SUBST1_TAC THENL
     [ASM SET_TAC [DIVIDES_PRIME_PRIME], ALL_TAC] THEN
    REWRITE_TAC [CARD_SING] THEN CONV_TAC REAL_RAT_REDUCE_CONV)

  let MOBIUS_PRIMEPOW ← prove
   r"!p k. prime p ==> mobius(p EXP k) = if k = 0 then &1
                                         else if k = 1 then -- &1
                                         else &0"
   (REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [MOBIUS_1, EXP] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC [MOBIUS_PRIME, EXP_1] THEN
    ASM_REWRITE_TAC [mobius, SQUAREFREE_EXP] THEN ASM_MESON_TAC [PRIME_1])

  let DIVISORSUM_MOBIUS ← prove
   r"!n. 1 <= n
         ==> sum {d | d divides n} (\d. mobius d) = if n = 1 then &1 else &0"
   (← do
    let a4 ← ARITH_RULE (← q r"1 < n ==> ~(n = 1)")
    let s3 ← SET_RULE (← q r"{x | x = a} = {a}")
    let t2 ← TAUT (← q r"(a \/ b ==> c) <=> (a ==> c) /\ (b ==> c)")
    let a1 ← ARITH_RULE (← q r"1 <= n <=> n = 1 \/ 1 < n")
    pure (REWRITE_TAC [a1] THEN
    REWRITE_TAC [t2] THEN
    SIMP_TAC [DIVIDES_ONE, s3, SUM_SING, MOBIUS_1] THEN
    SIMP_TAC [a4] THEN
    MATCH_MP_TAC INDUCT_COPRIME_STRONG THEN CONJ_TAC THENL
     [MP_TAC (← MATCH_MP REAL_MULTIPLICATIVE_DIVISORSUM
                      REAL_MULTIPLICATIVE_MOBIUS) THEN
      SIMP_TAC [real_multiplicative, ETA_AX, REAL_MUL_LZERO],
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [← q "p:num", ← q "k:num"] THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC (← q r"sum {1,p} (\d. mobius d)") THEN
    CONJ_TAC THENL
     [ALL_TAC,
      ASM_SIMP_TAC [SUM_CLAUSES, FINITE_RULES, NOT_IN_EMPTY, IN_SING,
                   MOBIUS_PRIME, MOBIUS_1, REAL_ADD_RID, REAL_ADD_RINV] THEN
      ASM_MESON_TAC [PRIME_1]] THEN
    MATCH_MP_TAC SUM_SUPERSET THEN ASM_SIMP_TAC [DIVIDES_PRIMEPOW] THEN
    REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_INSERT, NOT_IN_EMPTY, DE_MORGAN_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [] THENL
     [ASM_MESON_TAC [EXP, LE_0],
      ASM_MESON_TAC [EXP_1, LE_1],
      ASM_SIMP_TAC [MOBIUS_PRIMEPOW] THEN ASM_MESON_TAC [EXP, EXP_1]]))

  let MOBIUS_INVERSION ← prove
   r"!f g. (!n. 1 <= n ==> g(n) = sum {d | d divides n} f)
           ==> !n. 1 <= n
                   ==> f(n) = sum {d | d divides n} (\d. mobius(d) * g(n DIV d))"
   (← do
    let n2 ← NUMBER_RULE (← q r"(a * b:num) divides c ==> b divides c")
    pure (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"!d. d divides n ==> ~(n DIV d = 0)") ASSUME_TAC THENL
     [GEN_TAC THEN ASM_CASES_TAC (← q r"d = 0") THEN
      ASM_SIMP_TAC [DIVIDES_ZERO, LE_1] THEN
      DISCH_THEN (MP_TAC o MATCH_MP DIVIDES_LE) THEN
      ASM_SIMP_TAC [LE_1, NOT_LT, DIV_EQ_0],
      ALL_TAC] THEN
    ASM_SIMP_TAC [LE_1] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC
     (← q r"sum {d | d divides n} (\d. f(d) * (if n DIV d = 1 then &1 else &0))") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC (← q r"sum {n} (\d. f(d) * (if n DIV d = 1 then &1 else &0))") THEN
      CONJ_TAC THENL
       [ASM_SIMP_TAC [SUM_SING, DIV_REFL, LE_1, REAL_MUL_RID], ALL_TAC] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SUM_SUPERSET THEN
      SIMP_TAC [SUBSET, IN_SING, IN_ELIM_THM, DIVIDES_REFL] THEN
      X_GEN_TAC (← q "d:num") THEN REWRITE_TAC [DIVIDES_DIV_MULT] THEN
      DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC [MULT_CLAUSES, REAL_MUL_RZERO],
      ASM_SIMP_TAC [← GSYM DIVISORSUM_MOBIUS, LE_1] THEN
      REWRITE_TAC [← GSYM SUM_LMUL] THEN
      ASM_SIMP_TAC [SUM_SUM_PRODUCT, FINITE_DIVISORS, LE_1, IN_ELIM_THM] THEN
      MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
      REPEAT (EXISTS_TAC (← q r"\(m:num,n:num). (n,m)")) THEN
      REWRITE_TAC [FORALL_PAIR_THM, IN_ELIM_PAIR_THM] THEN
      CONJ_TAC THEN REPEAT GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      REWRITE_TAC [REAL_MUL_SYM] THEN
      ASM_MESON_TAC [DIVIDES_DIVIDES_DIV, MULT_SYM, n2]]))

  /- --------------------------------------------------------------------- -/
  /- The Chinese remainder theorem for a finite family of pairwise coprime -/
  /- moduli: existence, and uniqueness modulo the product.                 -/
  /- --------------------------------------------------------------------- -/

  let CHINESE_REMAINDER_FAMILY ← prove
   r"!s (m:A->num) b.
        FINITE s /\ pairwise (\i j. coprime(m i,m j)) s
        ==> ?x. !i. i IN s ==> (x == b i) (mod m i)"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN
    SPEC_TAC (← q r"s:A->bool", ← q r"s:A->bool") THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC [NOT_IN_EMPTY, PAIRWISE_INSERT, FORALL_IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [← q r"a:A", ← q r"s:A->bool"] THEN
    DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q r"y:num")) STRIP_ASSUME_TAC) THEN
    MP_TAC (← SPECL [← q r"(m:A->num) a", ← q r"nproduct s (m:A->num)", ← q r"(b:A->num) a",
                    ← q r"y:num"] CHINESE_REMAINDER_USUAL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC COPRIME_NPRODUCT THEN ASM_MESON_TAC [], ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"x:num") THEN STRIP_TAC THEN
    ASM_REWRITE_TAC [] THEN X_GEN_TAC (← q r"i:A") THEN DISCH_TAC THEN
    MATCH_MP_TAC CONG_TRANS THEN EXISTS_TAC (← q r"y:num") THEN ASM_SIMP_TAC [] THEN
    MATCH_MP_TAC CONG_DIVIDES_MODULUS THEN
    EXISTS_TAC (← q r"nproduct s (m:A->num)") THEN ASM_REWRITE_TAC [] THEN
    MP_TAC (← ISPECL [← q r"m:A->num", ← q r"s:A->bool", ← q r"i:A"] NPRODUCT_DELETE) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    CONV_TAC NUMBER_RULE))

  let CONG_CHINESE_FAMILY_EQ ← prove
   r"!s (m:A->num) x y.
        FINITE s /\ pairwise (\i j. coprime(m i,m j)) s
        ==> ((x == y) (mod (nproduct s m)) <=>
             !i. i IN s ==> (x == y) (mod m i))"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN
    SPEC_TAC (← q r"s:A->bool", ← q r"s:A->bool") THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC [NPRODUCT_CLAUSES, NOT_IN_EMPTY, CONG_MOD_1, PAIRWISE_INSERT,
             FORALL_IN_INSERT] THEN
    MAP_EVERY X_GEN_TAC [← q r"a:A", ← q r"s:A->bool"] THEN
    DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC CONG_CHINESE_EQ THEN MATCH_MP_TAC COPRIME_NPRODUCT THEN
    ASM_MESON_TAC []))

  /- --------------------------------------------------------------------- -/
  /- The divisor power sums sigma_k(n), the sum of the k-th powers of the  -/
  /- divisors of n. Here divisor_sum 1 is sigma and divisor_sum 0 is tau,  -/
  /- also at n = 0, where all of them are 0.                               -/
  /- --------------------------------------------------------------------- -/

  let divisor_sum ← new_definition
   r"divisor_sum k n = nsum {d | d divides n} (\d. d EXP k)"

  let DIVISOR_SUM_0 ← prove
   r"!k. divisor_sum k 0 = 0"
   (← do
    pure (GEN_TAC THEN REWRITE_TAC [divisor_sum, DIVIDES_0, nsum, iterate] THEN
    COND_CASES_TAC THEN REWRITE_TAC [NEUTRAL_ADD] THEN
    FIRST_X_ASSUM (MP_TAC o MATCH_MP (← REWRITE_RULE [IMP_CONJ] FINITE_SUBSET)) THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"(:num) DELETE 0")) THEN
    REWRITE_TAC [FINITE_DELETE, (← REWRITE_RULE [INFINITE] num_INFINITE)] THEN
    REWRITE_TAC [SUBSET, support, IN_DELETE, IN_UNIV, IN_ELIM_THM, NEUTRAL_ADD,
                EXP_EQ_0] THEN
    MATCH_MP_TAC (← TAUT (← q r"p ==> ~p ==> q")) THEN SIMP_TAC []))

  let DIVISOR_SUM_1 ← prove
   r"!k. divisor_sum k 1 = 1"
   (REWRITE_TAC [divisor_sum, DIVIDES_ONE, SING_GSPEC, NSUM_SING, EXP_ONE])

  let MULTIPLICATIVE_DIVISOR_SUM ← prove
   r"!k. multiplicative(divisor_sum k)"
   (← do
    pure (GEN_TAC THEN MP_TAC (← SPEC (← q r"k:num") MULTIPLICATIVE_POWERSUM) THEN
    REWRITE_TAC [← GSYM divisor_sum, ETA_AX]))

  let DIVISOR_SUM_PRIME ← prove
   r"!k p. prime p ==> divisor_sum k p = 1 + p EXP k"
   (← do
    pure (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"{d | d divides p} = {1,p}") ASSUME_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_INSERT, NOT_IN_EMPTY] THEN
      ASM_MESON_TAC [prime, DIVIDES_1, DIVIDES_REFL],
      ASM_REWRITE_TAC [divisor_sum] THEN
      SIMP_TAC [NSUM_CLAUSES, FINITE_INSERT, FINITE_EMPTY, IN_SING,
               NOT_IN_EMPTY] THEN
      COND_CASES_TAC THENL [ASM_MESON_TAC [PRIME_1], ALL_TAC] THEN
      REWRITE_TAC [EXP_ONE, ADD_CLAUSES]]))

  let DIVISOR_SUM_PRIMEPOW ← prove
   r"!k p e. prime p
           ==> divisor_sum k (p EXP e) = nsum (0..e) (\i. p EXP (i * k))"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [divisor_sum] THEN
    SUBGOAL_THEN (← q r"{d | d divides p EXP e} = IMAGE (\i. p EXP i) (0..e)")
    SUBST1_TAC THENL
     [ASM_SIMP_TAC [DIVIDES_PRIMEPOW, EXTENSION, IN_ELIM_THM, IN_IMAGE,
                   IN_NUMSEG, LE_0] THEN
      MESON_TAC [],
      ALL_TAC] THEN
    W (MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o lhand o snd) THEN
    REWRITE_TAC [EQ_EXP, o_DEF, EXP_EXP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC [PRIME_0, PRIME_1]))

  let DIVISOR_SUM_SIGMA ← prove
   r"!n. divisor_sum 1 n = sigma n"
   (GEN_TAC THEN REWRITE_TAC [sigma] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC [DIVISOR_SUM_0] THEN REWRITE_TAC [divisor_sum, EXP_1])

  let DIVISOR_SUM_TAU ← prove
   r"!n. divisor_sum 0 n = tau n"
   (GEN_TAC THEN REWRITE_TAC [tau] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC [DIVISOR_SUM_0] THEN
    ASM_SIMP_TAC [divisor_sum, EXP, NSUM_CONST, FINITE_DIVISORS,
                 MULT_CLAUSES])

  let DIVISOR_SUM_LE ← prove
   r"!k n. divisor_sum k n <= n EXP (k + 1)"
   (← do
    pure (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"n = 0") THEN
    ASM_REWRITE_TAC [DIVISOR_SUM_0, LE_0] THEN REWRITE_TAC [divisor_sum] THEN
    TRANS_TAC LE_TRANS (← q r"nsum (1..n) (\d. n EXP k)") THEN CONJ_TAC THENL
     [TRANS_TAC LE_TRANS (← q r"nsum (1..n) (\d. d EXP k)") THEN CONJ_TAC THENL
       [MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN REWRITE_TAC [FINITE_NUMSEG] THEN
        REWRITE_TAC [SUBSET, IN_ELIM_THM, IN_NUMSEG] THEN
        X_GEN_TAC (← q r"d:num") THEN DISCH_TAC THEN
        FIRST_ASSUM (MP_TAC o MATCH_MP DIVIDES_LE) THEN
        ASM_CASES_TAC (← q r"d = 0") THENL
         [ASM_MESON_TAC [DIVIDES_ZERO], ASM_ARITH_TAC],
        MATCH_MP_TAC NSUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN
        REWRITE_TAC [] THEN MATCH_MP_TAC EXP_MONO_LE_IMP THEN
        ASM_REWRITE_TAC []],
      REWRITE_TAC [NSUM_CONST_NUMSEG, ADD_SUB, EXP_ADD, EXP_1] THEN
      REWRITE_TAC [MULT_SYM, LE_REFL]]))

  let DIVISOR_SUM_GE ← prove
   r"!k n. ~(n = 0) ==> n EXP k <= divisor_sum k n"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [divisor_sum] THEN
    TRANS_TAC LE_TRANS (← q r"nsum {n} (\d. d EXP k)") THEN CONJ_TAC THENL
     [REWRITE_TAC [NSUM_SING, LE_REFL],
      MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN
      ASM_SIMP_TAC [FINITE_DIVISORS, SING_SUBSET, IN_ELIM_THM,
                   DIVIDES_REFL]]))

  let DIVISOR_SUM_EQ_0 ← prove
   r"!k n. divisor_sum k n = 0 <=> n = 0"
   (← do
    pure (REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC [DIVISOR_SUM_0] THEN
    ONCE_REWRITE_TAC [← GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"k:num") o MATCH_MP DIVISOR_SUM_GE) THEN
    MATCH_MP_TAC (← ARITH_RULE (← q r"~(a = 0) ==> a <= b ==> ~(b = 0)")) THEN
    ASM_REWRITE_TAC [EXP_EQ_0]))

  let REAL_OF_NUM_DIVISOR_SUM ← prove
   r"!k n. ~(n = 0)
         ==> &(divisor_sum k n) = sum {d | d divides n} (\d. &d pow k)"
   (SIMP_TAC [divisor_sum, REAL_OF_NUM_SUM, FINITE_DIVISORS,
             REAL_OF_NUM_POW])

  /- --------------------------------------------------------------------- -/
  /- The product formula for the divisor sums: divisor_sum j m times       -/
  /- divisor_sum j n is the sum over the common divisors d of m and n of   -/
  /- d^j divisor_sum j ((m DIV d) * (n DIV d)), also if m or n is 0, when  -/
  /- all terms are 0. Both sides are sums of the (a b)^j = (d c)^j over    -/
  /- pairs, and the pairs (a,b) of divisors of m and n correspond to the   -/
  /- pairs (d,c) of a common divisor d and a divisor c of (m DIV d) *      -/
  /- (n DIV d) by d = gcd(a,n DIV b), c = (a * b) DIV d and, in the other  -/
  /- direction, b = gcd(c,n DIV d), a = (d * c) DIV b.                     -/
  /- --------------------------------------------------------------------- -/

  let DIVISOR_SUM_MUL ← prove
   r"!j m n.
        divisor_sum j m * divisor_sum j n =
        nsum {d | d divides m /\ d divides n}
             (\d. d EXP j * divisor_sum j ((m DIV d) * (n DIV d)))"
   (← do
    let lemma0 ← prove
     r"!m d. ~(m = 0) /\ d divides m
           ==> ~(d = 0) /\ ~(m DIV d = 0) /\ m = d * m DIV d"
     (← do
      pure (REPEAT GEN_TAC THEN REWRITE_TAC [divides] THEN
      DISCH_THEN (CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN (← q r"q:num") SUBST1_TAC)) THEN
      REWRITE_TAC [MULT_EQ_0, DE_MORGAN_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC [DIV_MULT]))
    let lemma1 ← prove
     r"!x y. ~(y = 0)
           ==> ?x1 y1. ~(gcd(x,y) = 0) /\ x = gcd(x,y) * x1 /\
                       y = gcd(x,y) * y1 /\ coprime(x1,y1)"
     (← do
      pure (REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"x:num", ← q r"y:num"] GCD_COPRIME_EXISTS) THEN
      REPEAT (MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
      ASM_REWRITE_TAC [GCD_ZERO] THEN MESON_TAC [MULT_SYM]))
    let lemma2 ← prove
     r"!m n a b.
          ~(m = 0) /\ ~(n = 0) /\ a divides m /\ b divides n
          ==> ((gcd(a,n DIV b) divides m /\ gcd(a,n DIV b) divides n) /\
               (a * b) DIV gcd(a,n DIV b) divides
               m DIV gcd(a,n DIV b) * n DIV gcd(a,n DIV b)) /\
              (gcd(a,n DIV b) * (a * b) DIV gcd(a,n DIV b)) DIV
              gcd((a * b) DIV gcd(a,n DIV b),n DIV gcd(a,n DIV b)) = a /\
              gcd((a * b) DIV gcd(a,n DIV b),n DIV gcd(a,n DIV b)) = b"
     (← do
      pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"n:num", ← q r"b:num"] lemma0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      ABBREV_TAC (← q r"b' = n DIV b") THEN STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"a:num", ← q r"b':num"] lemma1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      ABBREV_TAC (← q r"g = gcd(a:num,b')") THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"x:num") (X_CHOOSE_THEN (← q r"y:num")
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN (← q r"?t. m = a * t:num") (X_CHOOSE_TAC (← q r"t:num")) THENL
       [ASM_REWRITE_TAC [← GSYM divides], ALL_TAC] THEN
      SUBGOAL_THEN (← q r"(a * b) DIV g = x * b") SUBST1_TAC THENL
       [ASM_REWRITE_TAC [← GSYM MULT_ASSOC] THEN ASM_SIMP_TAC [DIV_MULT],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"m DIV g = x * t") SUBST1_TAC THENL
       [ASM_REWRITE_TAC [← GSYM MULT_ASSOC] THEN ASM_SIMP_TAC [DIV_MULT],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"n DIV g = b * y") SUBST1_TAC THENL
       [SUBGOAL_THEN (← q r"n:num = g * b * y") SUBST1_TAC THENL
         [ASM_REWRITE_TAC [] THEN REWRITE_TAC [MULT_AC],
          ASM_SIMP_TAC [DIV_MULT]],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"gcd(x * b,b * y) = b:num") SUBST1_TAC THENL
       [MATCH_MP_TAC (← NUMBER_RULE
         (← q r"!x y b:num. coprime(x,y) ==> gcd(x * b,b * y) = b")) THEN
        ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"g * x * b = b * a:num") SUBST1_TAC THENL
       [ASM_REWRITE_TAC [] THEN REWRITE_TAC [MULT_AC], ALL_TAC] THEN
      SIMP_TAC [DIV_MULT, (← ASSUME (← q r"~(b = 0)"))] THEN
      SUBGOAL_THEN (← q r"m:num = g * x * t /\ n:num = b * g * y")
       (CONJUNCTS_THEN SUBST1_TAC)
      THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [MULT_AC], ALL_TAC] THEN
      REWRITE_TAC [(← NUMBER_RULE (← q r"!g x t:num. g divides g * x * t")),
                  (← NUMBER_RULE (← q r"!g b y:num. g divides b * g * y")),
                  (← NUMBER_RULE
                   (← q r"!x t b y:num. x * b divides (x * t) * (b * y)"))]))
    let lemma3 ← prove
     r"!j m n d c.
          ~(m = 0) /\ ~(n = 0) /\ (d divides m /\ d divides n) /\
          c divides m DIV d * n DIV d
          ==> ((d * c) DIV gcd(c,n DIV d) divides m /\
               gcd(c,n DIV d) divides n) /\
              (gcd((d * c) DIV gcd(c,n DIV d),n DIV gcd(c,n DIV d)) = d /\
               ((d * c) DIV gcd(c,n DIV d) * gcd(c,n DIV d)) DIV
               gcd((d * c) DIV gcd(c,n DIV d),n DIV gcd(c,n DIV d)) = c) /\
              ((d * c) DIV gcd(c,n DIV d) * gcd(c,n DIV d)) EXP j =
              (d * c) EXP j"
     (← do
      pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
      MP_TAC (← SPECL [← q r"m:num", ← q r"d:num"] lemma0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      MP_TAC (← SPECL [← q r"n:num", ← q r"d:num"] lemma0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      UNDISCH_TAC (← q r"c divides m DIV d * n DIV d") THEN
      ABBREV_TAC (← q r"m1 = m DIV d") THEN ABBREV_TAC (← q r"n1 = n DIV d") THEN
      REPEAT (DISCH_THEN STRIP_ASSUME_TAC) THEN
      MP_TAC (← SPECL [← q r"c:num", ← q r"n1:num"] lemma1) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [], ALL_TAC] THEN
      ABBREV_TAC (← q r"b = gcd(c:num,n1)") THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"c1:num") (X_CHOOSE_THEN (← q r"n2:num")
        STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN (← q r"(c1:num) divides m1") MP_TAC THENL
       [UNDISCH_TAC (← q r"(c:num) divides m1 * n1") THEN ASM_REWRITE_TAC [] THEN
        SUBGOAL_THEN (← q r"m1 * b * n2 = b * m1 * n2:num") SUBST1_TAC THENL
         [REWRITE_TAC [MULT_AC], ALL_TAC] THEN
        ASM_SIMP_TAC [DIVIDES_LMUL2_EQ] THEN
        MATCH_MP_TAC (← NUMBER_RULE
         (← q r"!c1 n2 m1:num.
            coprime(c1,n2) ==> c1 divides m1 * n2 ==> c1 divides m1")) THEN
        ASM_REWRITE_TAC [],
        DISCH_THEN (X_CHOOSE_TAC (← q r"u:num") o REWRITE_RULE [divides])] THEN
      SUBGOAL_THEN (← q r"(d * c) DIV b = d * c1") SUBST1_TAC THENL
       [SUBGOAL_THEN (← q r"d * c = b * d * c1:num") SUBST1_TAC THENL
         [ASM_REWRITE_TAC [] THEN REWRITE_TAC [MULT_AC],
          ASM_SIMP_TAC [DIV_MULT]],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"n DIV b = d * n2") SUBST1_TAC THENL
       [SUBGOAL_THEN (← q r"n:num = b * d * n2") SUBST1_TAC THENL
         [ASM_REWRITE_TAC [] THEN REWRITE_TAC [MULT_AC],
          ASM_SIMP_TAC [DIV_MULT]],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"gcd(d * c1,d * n2) = d:num") SUBST1_TAC THENL
       [REWRITE_TAC [GCD_LMUL] THEN
        UNDISCH_TAC (← q r"coprime(c1:num,n2)") THEN
        SIMP_TAC [COPRIME_GCD, MULT_CLAUSES],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"(d * c1) * b = d * c:num") SUBST1_TAC THENL
       [ASM_REWRITE_TAC [] THEN REWRITE_TAC [MULT_AC], ALL_TAC] THEN
      SIMP_TAC [DIV_MULT, (← ASSUME (← q r"~(d = 0)"))] THEN
      SUBGOAL_THEN (← q r"m:num = d * c1 * u /\ n:num = d * b * n2")
       (CONJUNCTS_THEN SUBST1_TAC)
      THENL [ASM_REWRITE_TAC [] THEN REWRITE_TAC [MULT_AC], ALL_TAC] THEN
      REWRITE_TAC [(← NUMBER_RULE (← q r"!d c1 u:num. d * c1 divides d * c1 * u")),
                  (← NUMBER_RULE (← q r"!b d n2:num. b divides d * b * n2"))]))
    pure (REPEAT GEN_TAC THEN
    ASM_CASES_TAC (← q r"m = 0") THENL
     [ASM_REWRITE_TAC [DIV_0, MULT_CLAUSES, DIVISOR_SUM_0, NSUM_0],
      ALL_TAC] THEN
    ASM_CASES_TAC (← q r"n = 0") THENL
     [ASM_REWRITE_TAC [DIV_0, MULT_CLAUSES, DIVISOR_SUM_0, NSUM_0],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"divisor_sum j m * divisor_sum j n =
      nsum {a | a divides m}
           (\a. nsum {b | b divides n} (\b. (a * b) EXP j))")
    SUBST1_TAC THENL
     [REWRITE_TAC [divisor_sum, MULT_EXP, NSUM_LMUL, NSUM_RMUL], ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!d. d EXP j * divisor_sum j ((m DIV d) * (n DIV d)) =
          nsum {c | c divides (m DIV d) * (n DIV d)} (\c. (d * c) EXP j)")
    (fun th => REWRITE_TAC [th]) THENL
     [REWRITE_TAC [divisor_sum, MULT_EXP, NSUM_LMUL], ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    W (MP_TAC o PART_MATCH (lhs o rand) NSUM_NSUM_PRODUCT o lhs o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [FINITE_COMMON_DIVISORS_EQ, IN_ELIM_THM] THEN
      X_GEN_TAC (← q r"d:num") THEN STRIP_TAC THEN
      MATCH_MP_TAC FINITE_DIVISORS THEN
      ASM_MESON_TAC [lemma0, MULT_EQ_0],
      DISCH_THEN SUBST1_TAC] THEN
    W (MP_TAC o PART_MATCH (lhs o rand) NSUM_NSUM_PRODUCT o rhs o snd) THEN
    ASM_SIMP_TAC [FINITE_DIVISORS] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSUM_EQ_GENERAL_INVERSES THEN
    EXISTS_TAC (← q r"\(d,c). (d * c) DIV gcd(c,n DIV d),gcd(c,n DIV d)") THEN
    EXISTS_TAC (← q r"\(a,b). gcd(a,n DIV b),(a * b) DIV gcd(a,n DIV b)") THEN
    REWRITE_TAC [FORALL_PAIR_THM] THEN REWRITE_TAC [IN_ELIM_PAIR_THM] THEN
    REWRITE_TAC [IN_ELIM_THM, PAIR_EQ] THEN
    CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [MATCH_MP_TAC lemma2, MATCH_MP_TAC lemma3] THEN
    ASM_REWRITE_TAC []))

  -- @@RETURN BEGIN
  return { mobius, MOBIUS_ALT, MOBIUS_0, MOBIUS_1, REAL_ABS_MOBIUS, MOBIUS_MULT,
           REAL_MULTIPLICATIVE_MOBIUS, MOBIUS_PRIME, MOBIUS_PRIMEPOW, DIVISORSUM_MOBIUS,
           MOBIUS_INVERSION, CHINESE_REMAINDER_FAMILY, CONG_CHINESE_FAMILY_EQ, divisor_sum, DIVISOR_SUM_0, DIVISOR_SUM_1, MULTIPLICATIVE_DIVISOR_SUM, DIVISOR_SUM_PRIME, DIVISOR_SUM_PRIMEPOW, DIVISOR_SUM_SIGMA, DIVISOR_SUM_TAU, DIVISOR_SUM_LE, DIVISOR_SUM_GE, DIVISOR_SUM_EQ_0, REAL_OF_NUM_DIVISOR_SUM, DIVISOR_SUM_MUL }
  -- @@RETURN END

end HolLibrary.Multiplicative

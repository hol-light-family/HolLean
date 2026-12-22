/- ========================================================================= -/
/- Dedekind sums: the sawtooth function, the Dedekind sum s(h,k), its        -/
/- reciprocity law, congruences, the Jacobi symbol modulo 8, and             -/
/- Rademacher's function.                                                    -/
/- ========================================================================= -/
/- File: HolLibrary/DedekindSums.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Library/dedekind_sums.ml`, by hand, in file
  order, in the style of HolLibrary/Pythagorean.lean (see there and
  HolMath/Base.lean for the conventions).  dedekind_sums.ml begins with
  `needs` of floor.ml, prime.ml, pocklington.ml and jacobi.ml, then
  `prioritize_num()` and `prioritize_real()` (run at the start of the first
  bundle); the theorems it uses from those files and from the core library
  are supplied via the CoreThms structures (SessionLibrary.DedekindSums fills
  them).  Each section is a bundle (a `structure`) built by a `setup`
  function; SessionLibrary/DedekindSums.lean builds the bundles in order and
  exports every name under its HOL Light name.
-/

import HolLibrary.Floor
import HolLibrary.Jacobi

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolLibrary.DedekindSums

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD1 ADD_CLAUSES ARITH CARD_NUMSEG_1 COND_RAND CONG CONG_COPRIME CONG_IMP_EQ
   CONG_MOD_LT CONG_MULT CONG_MULT_LCANCEL CONG_REFL COPRIME_0 COPRIME_1
   COPRIME_2 COPRIME_DIVPROD COPRIME_GCD COPRIME_LMOD COPRIME_RMUL COPRIME_SYM
   DIVIDES_GCD_LEFT DIVIDES_LE DIVIDES_MOD DIVIDES_ONE DIVISION EMPTY_GSPEC
   EQ_IMP EQ_TRANS ETA_AX EVEN_EXISTS EXTENSION FERMAT_LITTLE_PRIME
   FINITE_NUMSEG FINITE_NUMSEG_LT FINITE_RESTRICT FLOOR FLOOR_FRAC FRAC_FLOOR
   FRAC_NEG FRAC_NUM FRAC_UNIQUE GCD GCD_1 IMP_CONJ IMP_IMP INTEGER_CLOSED
   INTEGER_NEG INTEGER_REAL_OF_INT INT_ABS_NUM INT_CONG_0_DIVIDES INT_CONG_ADD
   INT_CONG_MUL INT_CONG_NUM_EXISTS INT_CONG_POW INT_CONG_REFL INT_CONG_RREM
   INT_CONG_SUB INT_DIVISION INT_JACOBI_CASES INT_JACOBI_CONG INT_JACOBI_EQ_0
   INT_JACOBI_NUMS INT_MUL_EQ_1 INT_OF_NUM_ADD INT_OF_NUM_EQ INT_OF_NUM_LT
   INT_OF_NUM_MUL INT_OF_NUM_OF_INT INT_OF_NUM_POW INT_OF_NUM_SUB INT_POW
   INT_REM_EQ INT_REM_MOD_SELF INT_SUB_REFL IN_ELIM_THM IN_NUMSEG JACOBI_1
   JACOBI_CASES JACOBI_CONG JACOBI_EQ_0 JACOBI_LMUL JACOBI_MINUS1 JACOBI_MOD
   JACOBI_RECIPROCITY LE_0 LE_1 : thm)
  deriving Inhabited

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms2 where
  (LE_RDIV_EQ LT LT_IMP_LE LT_MULT LT_MULT_LCANCEL LT_NZ MOD_0 MOD_LT_EQ
   MOD_MULT_RMOD MOD_ZERO MULT_AC MULT_CLAUSES MULT_SYM NOT_ODD ODD ODD_EXISTS
   ODD_MULT ODD_SUB PRIME_COPRIME_EQ RDIV_LT_EQ REAL_ADD_LID REAL_ADD_RID
   REAL_ADD_SYM REAL_DIV_1 REAL_FRAC_EQ REAL_FRAC_EQ_0 REAL_FRAC_ZERO REAL_INV_0
   REAL_LT_DIV REAL_LT_LDIV_EQ REAL_MUL_ASSOC REAL_MUL_LID REAL_MUL_LNEG
   REAL_MUL_LZERO REAL_MUL_RNEG REAL_MUL_RZERO REAL_MUL_SYM REAL_NEG_0
   REAL_NEG_NEG REAL_OF_NUM_ADD REAL_OF_NUM_EQ REAL_OF_NUM_LT REAL_OF_NUM_MUL
   REAL_OF_NUM_SUB REAL_OF_NUM_SUC REAL_OF_NUM_SUM_NUMSEG REAL_POS
   RIGHT_FORALL_IMP_THM SING_GSPEC SUB_ADD SUM_0 SUM_ADD_NUMSEG SUM_CLAUSES
   SUM_CLAUSES_LEFT SUM_CLAUSES_NUMSEG SUM_COMBINE_R SUM_CONST SUM_CONST_NUMSEG
   SUM_EQ SUM_EQ_0_NUMSEG SUM_EQ_GENERAL_INVERSES SUM_EQ_NUMSEG SUM_INJECTION
   SUM_LMUL SUM_NEG SUM_RESTRICT_SET SUM_SING SUM_SUB_NUMSEG SUM_SWAP_NUMSEG
   divides int_add_th int_congruent int_coprime int_divides int_eq int_mul_th
   int_neg_th int_of_num_th int_pow_th int_sub_th num_WF num_congruent
   num_coprime num_divides o_DEF real_div : thm)
  deriving Inhabited

/-- What dedekind_sums.ml uses from Session besides theorems. -/
structure DedekindSumsDeps where
  new_definition : String → ExceptT String IO thm
  prioritize_num : IO Unit  -- prioritize_num ()
  prioritize_real : IO Unit  -- prioritize_real ()
  ARITH_RULE : term → ExceptT String IO thm
  ARITH_TAC : tactic
  ASM_ARITH_TAC : tactic
  MESON : List thm → term → ExceptT String IO thm
  MESON_TAC : List thm → tactic
  ASM_MESON_TAC : List thm → tactic
  TAUT : term → ExceptT String IO thm
  INDUCT_TAC : tactic
  NUMBER_RULE : term → ExceptT String IO thm
  INTEGER_RULE : term → ExceptT String IO thm  -- int.ml's INTEGER_RULE
  INT_ARITH : term → ExceptT String IO thm
  INT_ARITH_TAC : tactic
  INT_RING : term → ExceptT String IO thm
  REAL_ARITH : term → ExceptT String IO thm  -- calc_rat.ml's final REAL_ARITH
  REAL_ARITH_TAC : tactic  -- calc_rat.ml's final REAL_ARITH_TAC
  ASM_REAL_ARITH_TAC : tactic
  REAL_FIELD : term → ExceptT String IO thm
  REAL_RING : term → ExceptT String IO thm
  NUM_REDUCE_CONV : ioconv  -- calc_num.ml's NUM_REDUCE_CONV
  INT_REDUCE_CONV : ioconv  -- int.ml's INT_REDUCE_CONV
  REAL_RAT_REDUCE_CONV : ioconv  -- calc_rat.ml's REAL_RAT_REDUCE_CONV
  EXPAND_CASES_CONV : ioconv  -- calc_num.ml's EXPAND_CASES_CONV
  mk_small_numeral : Int → Except String term
  PRIME_CONV : term → ExceptT String IO thm  -- pocklington.ml's PRIME_CONV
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

/- ------------------------------------------------------------------------- -/
/- The sawtooth function.  (dedekind_sums.ml 79-165)                         -/
/- ------------------------------------------------------------------------- -/

structure Sawtooth where
  -- @@FIELDS
  dedekind_saw : thm
  DEDEKIND_SAW_OF_FRAC_EQ_0 : thm
  DEDEKIND_SAW_OF_FRAC_NE_0 : thm
  DEDEKIND_SAW_INT : thm
  DEDEKIND_SAW_NUM : thm
  DEDEKIND_SAW_0 : thm
  DEDEKIND_SAW_1 : thm
  DEDEKIND_SAW_ADD_INT : thm
  DEDEKIND_SAW_INT_ADD : thm
  DEDEKIND_SAW_ADD_NUM : thm
  DEDEKIND_SAW_NUM_ADD : thm
  DEDEKIND_SAW_NEG : thm
  REAL_ABS_DEDEKIND_SAW_LT_HALF : thm
  DEDEKIND_SAW_HALF : thm
  DEDEKIND_SAW_NUM_DIV : thm
  deriving Inhabited

@[nospecialize]
def setupSawtooth [HolBase] (D : DedekindSumsDeps) :
    ExceptT String IO Sawtooth := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_REAL_ARITH_TAC, REAL_ARITH, REAL_ARITH_TAC,
        REAL_RAT_REDUCE_CONV, new_definition, prioritize_num, prioritize_real, .. } := D
  let { FLOOR, FLOOR_FRAC, FRAC_FLOOR, FRAC_NEG, FRAC_NUM, FRAC_UNIQUE, INTEGER_CLOSED,
        INTEGER_NEG, INTEGER_REAL_OF_INT, .. } := D.core1
  let { REAL_ADD_SYM, REAL_FRAC_EQ, REAL_FRAC_EQ_0, REAL_FRAC_ZERO, REAL_LT_DIV,
        REAL_LT_LDIV_EQ, REAL_MUL_LID, REAL_NEG_0, REAL_OF_NUM_LT, int_of_num_th, .. } := D.core2
  -- @@SCOPE END

  prioritize_num
  prioritize_real

  let dedekind_saw ← new_definition
   r"dedekind_saw x = if frac x = &0 then &0 else frac x - &1 / &2"

  let DEDEKIND_SAW_OF_FRAC_EQ_0 ← prove
   r"!x. frac x = &0 ==> dedekind_saw x = &0"
   (SIMP_TAC [dedekind_saw])

  let DEDEKIND_SAW_OF_FRAC_NE_0 ← prove
   r"!x. ~(frac x = &0) ==> dedekind_saw x = frac x - &1 / &2"
   (SIMP_TAC [dedekind_saw])

  let DEDEKIND_SAW_INT ← prove
   r"!n. dedekind_saw(real_of_int n) = &0"
   (SIMP_TAC [dedekind_saw, REAL_FRAC_ZERO, INTEGER_REAL_OF_INT])

  let DEDEKIND_SAW_NUM ← prove
   r"!n. dedekind_saw(&n) = &0"
   (REWRITE_TAC [dedekind_saw, FRAC_NUM])

  let DEDEKIND_SAW_0 ← prove
   r"dedekind_saw(&0) = &0"
   (REWRITE_TAC [DEDEKIND_SAW_NUM])

  let DEDEKIND_SAW_1 ← prove
   r"dedekind_saw(&1) = &0"
   (REWRITE_TAC [DEDEKIND_SAW_NUM])

  let DEDEKIND_SAW_ADD_INT ← prove
   r"!x n. dedekind_saw(x + real_of_int n) = dedekind_saw x"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [dedekind_saw] THEN
      SUBGOAL_THEN (← q r"frac(x + real_of_int n) = frac x") SUBST1_TAC THEN
      REWRITE_TAC [] THEN ONCE_REWRITE_TAC [← GSYM FRAC_UNIQUE] THEN
      REWRITE_TAC [FRAC_FLOOR, ← REAL_ARITH (← q r"(x + n) - (x - f):real = f + n")] THEN
      MP_TAC (← SPEC (← q "x:real") FLOOR) THEN
      SIMP_TAC [INTEGER_CLOSED, INTEGER_REAL_OF_INT] THEN REAL_ARITH_TAC))

  let DEDEKIND_SAW_INT_ADD ← prove
   r"!n x. dedekind_saw(real_of_int n + x) = dedekind_saw x"
   (ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN REWRITE_TAC [DEDEKIND_SAW_ADD_INT])

  let DEDEKIND_SAW_ADD_NUM ← prove
   r"!x n. dedekind_saw(x + &n) = dedekind_saw x"
   (← do
    pure (REPEAT GEN_TAC THEN
      MP_TAC (← SPECL [← q "x:real", ← q "&n:int"] DEDEKIND_SAW_ADD_INT) THEN
      REWRITE_TAC [int_of_num_th]))

  let DEDEKIND_SAW_NUM_ADD ← prove
   r"!n x. dedekind_saw(&n + x) = dedekind_saw x"
   (ONCE_REWRITE_TAC [REAL_ADD_SYM] THEN REWRITE_TAC [DEDEKIND_SAW_ADD_NUM])

  let DEDEKIND_SAW_NEG ← prove
   r"!x. dedekind_saw(--x) = --dedekind_saw x"
   (GEN_TAC THEN REWRITE_TAC [dedekind_saw, REAL_FRAC_EQ_0, INTEGER_NEG] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [REAL_NEG_0, FRAC_NEG] THEN
    REAL_ARITH_TAC)

  let REAL_ABS_DEDEKIND_SAW_LT_HALF ← prove
   r"!x. abs(dedekind_saw x) < &1 / &2"
   (← do
    pure (GEN_TAC THEN REWRITE_TAC [dedekind_saw] THEN COND_CASES_TAC THEN
      POP_ASSUM MP_TAC THEN MP_TAC (← SPEC (← q "x:real") FLOOR_FRAC) THEN
      REAL_ARITH_TAC))

  let DEDEKIND_SAW_HALF ← prove
   r"dedekind_saw(&1 / &2) = &0"
   (← do
    pure (SUBGOAL_THEN (← q r"frac(&1 / &2) = &1 / &2")
       (fun th => REWRITE_TAC [dedekind_saw, th]) THENL
       [REWRITE_TAC [REAL_FRAC_EQ] THEN REAL_ARITH_TAC,
        CONV_TAC REAL_RAT_REDUCE_CONV]))

  let DEDEKIND_SAW_NUM_DIV ← prove
   r"!r k. 0 < r /\ r < k ==> dedekind_saw(&r / &k) = &r / &k - &1 / &2"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"&0 < &k:real") ASSUME_TAC THENL
       [REWRITE_TAC [REAL_OF_NUM_LT] THEN ASM_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&0 < &r / &k:real /\ &r / &k:real < &1") STRIP_ASSUME_TAC THENL
       [ASM_SIMP_TAC [REAL_LT_DIV, REAL_LT_LDIV_EQ, REAL_MUL_LID, REAL_OF_NUM_LT],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"frac(&r / &k) = &r / &k") ASSUME_TAC THENL
       [REWRITE_TAC [REAL_FRAC_EQ] THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      ASM_REWRITE_TAC [dedekind_saw] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC))

  -- @@RETURN BEGIN
  return { dedekind_saw, DEDEKIND_SAW_OF_FRAC_EQ_0, DEDEKIND_SAW_OF_FRAC_NE_0,
           DEDEKIND_SAW_INT, DEDEKIND_SAW_NUM, DEDEKIND_SAW_0, DEDEKIND_SAW_1,
           DEDEKIND_SAW_ADD_INT, DEDEKIND_SAW_INT_ADD, DEDEKIND_SAW_ADD_NUM,
           DEDEKIND_SAW_NUM_ADD, DEDEKIND_SAW_NEG, REAL_ABS_DEDEKIND_SAW_LT_HALF,
           DEDEKIND_SAW_HALF, DEDEKIND_SAW_NUM_DIV }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- The Dedekind sum: values at 0 and 1, oddness and periodicity in h, and    -/
/- the sum over 1 <= r <= k - 1.  (dedekind_sums.ml 167-241)                 -/
/- ------------------------------------------------------------------------- -/

structure DSum where
  -- @@FIELDS
  dedekind_sum : thm
  DEDEKIND_SUM_0_RIGHT : thm
  DEDEKIND_SUM_1_RIGHT : thm
  DEDEKIND_SUM_0_LEFT : thm
  DEDEKIND_SUM_NEG : thm
  DEDEKIND_SUM_ADD_MUL : thm
  DEDEKIND_SUM_CONG : thm
  DEDEKIND_SUM_REM : thm
  DEDEKIND_SUM_EQ_SUM_NUMSEG : thm
  deriving Inhabited

@[nospecialize]
def setupDSum [HolBase] (D : DedekindSumsDeps) (BSawtooth : Sawtooth) :
    ExceptT String IO DSum := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, INT_ARITH, NUM_REDUCE_CONV, REAL_ARITH, REAL_FIELD,
        new_definition, .. } := D
  let { ADD_CLAUSES, EMPTY_GSPEC, EXTENSION, INT_REM_MOD_SELF, IN_ELIM_THM, IN_NUMSEG,
        LE_0, .. } := D.core1
  let { LT, REAL_ADD_LID, REAL_MUL_LNEG, REAL_MUL_LZERO, REAL_MUL_RNEG, REAL_MUL_RZERO,
        REAL_OF_NUM_EQ, SING_GSPEC, SUM_0, SUM_CLAUSES, SUM_CLAUSES_LEFT,
        SUM_CLAUSES_NUMSEG, SUM_EQ, SUM_EQ_NUMSEG, SUM_NEG, SUM_SING, int_add_th,
        int_congruent, int_mul_th, int_neg_th, int_of_num_th, real_div, .. } := D.core2
  let { DEDEKIND_SAW_0, DEDEKIND_SAW_ADD_INT, DEDEKIND_SAW_NEG, DEDEKIND_SAW_NUM_DIV, .. } := BSawtooth
  -- @@SCOPE END

  let dedekind_sum ← new_definition
   r"dedekind_sum (h:int) (k:num) =
    sum {r | r < k}
        (\r. dedekind_saw(&r / &k) * dedekind_saw(real_of_int h * &r / &k))"

  let DEDEKIND_SUM_0_RIGHT ← prove
   r"!h. dedekind_sum h 0 = &0"
   (REWRITE_TAC [dedekind_sum, LT, EMPTY_GSPEC, SUM_CLAUSES])

  let DEDEKIND_SUM_1_RIGHT ← prove
   r"!h. dedekind_sum h 1 = &0"
   (REWRITE_TAC [dedekind_sum, ← ARITH_RULE (← q r"r < 1 <=> r = 0"), SING_GSPEC,
                 SUM_SING, REAL_MUL_RZERO, real_div, REAL_MUL_LZERO,
                 DEDEKIND_SAW_0])

  let DEDEKIND_SUM_0_LEFT ← prove
   r"!k. dedekind_sum (&0) k = &0"
   (REWRITE_TAC [dedekind_sum, int_of_num_th, REAL_MUL_LZERO, real_div,
                 DEDEKIND_SAW_0, REAL_MUL_RZERO, SUM_0])

  let DEDEKIND_SUM_NEG ← prove
   r"!h k. dedekind_sum (--h) k = --dedekind_sum h k"
   (REWRITE_TAC [dedekind_sum, int_neg_th, real_div, REAL_MUL_LNEG,
                 DEDEKIND_SAW_NEG, REAL_MUL_RNEG, SUM_NEG])

  let DEDEKIND_SUM_ADD_MUL ← prove
   r"!h m k. dedekind_sum (h + m * &k) k = dedekind_sum h k"
   (← do
    pure (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"k = 0") THEN
      ASM_REWRITE_TAC [DEDEKIND_SUM_0_RIGHT] THEN
      REWRITE_TAC [dedekind_sum] THEN MATCH_MP_TAC SUM_EQ THEN
      X_GEN_TAC (← q "r:num") THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       (← q r"real_of_int(h + m * &k) * &r / &k =
        real_of_int h * &r / &k + real_of_int(m * &r)")
      SUBST1_TAC THENL
       [REWRITE_TAC [int_add_th, int_mul_th, int_of_num_th] THEN
        UNDISCH_TAC (← q r"~(k = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [DEDEKIND_SAW_ADD_INT]]))

  let DEDEKIND_SUM_CONG ← prove
   r"!h h' k. (h == h') (mod &k) ==> dedekind_sum h k = dedekind_sum h' k"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [int_congruent] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "m:int") (SUBST1_TAC o MATCH_MP
       (← INT_ARITH (← q r"h - h':int = k * m ==> h = h' + m * k")))) THEN
      REWRITE_TAC [DEDEKIND_SUM_ADD_MUL]))

  let DEDEKIND_SUM_REM ← prove
   r"!h k. dedekind_sum (h rem &k) k = dedekind_sum h k"
   (REPEAT GEN_TAC THEN MATCH_MP_TAC DEDEKIND_SUM_CONG THEN
    REWRITE_TAC [INT_REM_MOD_SELF])

  let DEDEKIND_SUM_EQ_SUM_NUMSEG ← prove
   r"!h k. dedekind_sum h k =
         sum(1..k-1) (\r. (&r / &k - &1 / &2) *
                          dedekind_saw(real_of_int h * &r / &k))"
   (← do
    pure (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"k = 0") THENL
       [ASM_REWRITE_TAC [DEDEKIND_SUM_0_RIGHT] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV,
        ALL_TAC] THEN
      REWRITE_TAC [dedekind_sum] THEN
      SUBGOAL_THEN (← q r"{r | r < k} = 0..k-1") SUBST1_TAC THENL
       [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_NUMSEG] THEN ASM_ARITH_TAC,
        ALL_TAC] THEN
      SIMP_TAC [SUM_CLAUSES_LEFT, LE_0, ADD_CLAUSES] THEN BETA_TAC THEN
      REWRITE_TAC [REAL_MUL_RZERO, DEDEKIND_SAW_0, REAL_MUL_LZERO, REAL_ADD_LID,
                   ← REAL_ARITH (← q r"&0 / x = &0")] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q "r:num") THEN STRIP_TAC THEN
      BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC DEDEKIND_SAW_NUM_DIV THEN ASM_ARITH_TAC))

  -- @@RETURN BEGIN
  return { dedekind_sum, DEDEKIND_SUM_0_RIGHT, DEDEKIND_SUM_1_RIGHT, DEDEKIND_SUM_0_LEFT,
           DEDEKIND_SUM_NEG, DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_CONG, DEDEKIND_SUM_REM,
           DEDEKIND_SUM_EQ_SUM_NUMSEG }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- The inverse law: s(h',k) = s(h,k) if h h' == 1 (mod k), since             -/
/- multiplication by h permutes the residues modulo k. Hence s(h,k) = 0 if   -/
/- h^2 == -1 (mod k).  (dedekind_sums.ml 243-335)                            -/
/- ------------------------------------------------------------------------- -/

structure Inverse where
  -- @@FIELDS
  SUM_MUL_MOD_PERMUTE : thm
  DEDEKIND_SAW_DIV_MOD : thm
  DEDEKIND_SUM_NUM_MOD : thm
  DEDEKIND_SUM_INVERSE_EQ : thm
  DEDEKIND_SUM_INVERSE : thm
  DEDEKIND_SUM_EQ_0 : thm
  deriving Inhabited

@[nospecialize]
def setupInverse [HolBase] (D : DedekindSumsDeps) (BSawtooth : Sawtooth) (BDSum : DSum) :
    ExceptT String IO Inverse := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, INTEGER_RULE, MESON_TAC, REAL_ARITH_TAC, REAL_FIELD, .. } := D
  let { CONG, CONG_COPRIME, CONG_IMP_EQ, CONG_MOD_LT, CONG_MULT, CONG_MULT_LCANCEL,
        CONG_REFL, COPRIME_1, COPRIME_RMUL, COPRIME_SYM, DIVISION, EQ_IMP,
        FINITE_NUMSEG_LT, INT_CONG_NUM_EXISTS, INT_OF_NUM_EQ, INT_OF_NUM_MUL,
        IN_ELIM_THM, .. } := D.core1
  let { MOD_LT_EQ, MOD_MULT_RMOD, MOD_ZERO, MULT_AC, MULT_CLAUSES, REAL_MUL_ASSOC,
        REAL_MUL_SYM, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_MUL, SUM_EQ,
        SUM_INJECTION, int_of_num_th, num_congruent, o_DEF, real_div, .. } := D.core2
  let { DEDEKIND_SAW_ADD_NUM, .. } := BSawtooth
  let { DEDEKIND_SUM_0_RIGHT, DEDEKIND_SUM_CONG, DEDEKIND_SUM_NEG, dedekind_sum, .. } := BDSum
  -- @@SCOPE END

  let SUM_MUL_MOD_PERMUTE ← prove
   r"!f h k. coprime(h,k)
           ==> sum {r | r < k} (\r. f((h * r) MOD k)) = sum {r | r < k} f"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL [← q "f:num->real", ← q r"\r. (h * r) MOD k", ← q r"{r:num | r < k}"]
             SUM_INJECTION) THEN
      REWRITE_TAC [o_DEF, FINITE_NUMSEG_LT, IN_ELIM_THM] THEN
      DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [REWRITE_TAC [MOD_LT_EQ] THEN ARITH_TAC,
        MAP_EVERY X_GEN_TAC [← q "x:num", ← q "y:num"] THEN STRIP_TAC THEN
        MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC (← q "k:num") THEN
        ASM_REWRITE_TAC [] THEN MATCH_MP_TAC CONG_MULT_LCANCEL THEN
        EXISTS_TAC (← q "h:num") THEN ASM_REWRITE_TAC [CONG]]))

  let DEDEKIND_SAW_DIV_MOD ← prove
   r"!m n. dedekind_saw(&m / &n) = dedekind_saw(&(m MOD n) / &n)"
   (← do
    pure (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"n = 0") THEN
      ASM_REWRITE_TAC [MOD_ZERO] THEN
      SUBGOAL_THEN (← q r"&m / &n = &(m MOD n) / &n + &(m DIV n)") SUBST1_TAC THENL
       [MP_TAC (← SPECL [← q "m:num", ← q "n:num"] DIVISION) THEN ASM_REWRITE_TAC [] THEN
        DISCH_THEN (fun th => tactic_of do
          pure (GEN_REWRITE_TAC
            (LAND_CONV o LAND_CONV o RAND_CONV) [← CONJUNCT1 th])) THEN
        REWRITE_TAC [← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
        UNDISCH_TAC (← q r"~(n = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [DEDEKIND_SAW_ADD_NUM]]))

  let DEDEKIND_SUM_NUM_MOD ← prove
   r"!h k. dedekind_sum (&h) k =
         sum {r | r < k}
             (\r. dedekind_saw(&r / &k) *
                  dedekind_saw(&((h * r) MOD k) / &k))"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [dedekind_sum, int_of_num_th] THEN
      MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_ELIM_THM] THEN
      X_GEN_TAC (← q "r:num") THEN DISCH_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [← GSYM DEDEKIND_SAW_DIV_MOD] THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_MUL, real_div, REAL_MUL_ASSOC]))

  let DEDEKIND_SUM_INVERSE_EQ ← prove
   r"!h h' k. (h * h' == 1) (mod k)
           ==> dedekind_sum (&h') k = dedekind_sum (&h) k"
   (← do
    pure (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"k = 0") THEN
      ASM_REWRITE_TAC [DEDEKIND_SUM_0_RIGHT] THEN
      SUBGOAL_THEN (← q r"coprime(h:num,k)") ASSUME_TAC THENL
       [MP_TAC (← SPECL [← q r"h * h':num", ← q "1", ← q "k:num"] CONG_COPRIME) THEN
        ASM_REWRITE_TAC [COPRIME_1, COPRIME_RMUL] THEN MESON_TAC [COPRIME_SYM],
        ALL_TAC] THEN
      REWRITE_TAC [DEDEKIND_SUM_NUM_MOD] THEN
      FIRST_ASSUM (fun th => tactic_of do
        pure (GEN_REWRITE_TAC LAND_CONV
          [← GSYM (← MATCH_MP SUM_MUL_MOD_PERMUTE th)])) THEN
      MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [IN_ELIM_THM] THEN
      X_GEN_TAC (← q "t:num") THEN DISCH_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN (← q r"(h' * (h * t) MOD k) MOD k = t") SUBST1_TAC THENL
       [REWRITE_TAC [MOD_MULT_RMOD] THEN ASM_SIMP_TAC [← GEN_ALL CONG_MOD_LT] THEN
        SUBGOAL_THEN (← q r"((h * h') * t == 1 * t) (mod k)") MP_TAC THENL
         [MATCH_MP_TAC CONG_MULT THEN ASM_REWRITE_TAC [CONG_REFL],
          REWRITE_TAC [MULT_CLAUSES, MULT_AC]],
        REWRITE_TAC [REAL_MUL_SYM]]))

  let DEDEKIND_SUM_INVERSE ← prove
   r"!h h' k. (h * h' == &1) (mod &k)
            ==> dedekind_sum h' k = dedekind_sum h k"
   (← do
    pure (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"k = 0") THEN
      ASM_REWRITE_TAC [DEDEKIND_SUM_0_RIGHT] THEN
      MP_TAC (← SPECL [← q "h:int", ← q "&k:int"] INT_CONG_NUM_EXISTS) THEN
      MP_TAC (← SPECL [← q "h':int", ← q "&k:int"] INT_CONG_NUM_EXISTS) THEN
      ASM_REWRITE_TAC [INT_OF_NUM_EQ] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q "n':num")) THEN DISCH_THEN (X_CHOOSE_TAC (← q "n:num")) THEN
      MP_TAC (← SPECL [← q "n:num", ← q "n':num", ← q "k:num"] DEDEKIND_SUM_INVERSE_EQ) THEN
      ANTS_TAC THENL
       [REWRITE_TAC [num_congruent, ← GSYM INT_OF_NUM_MUL] THEN
        MATCH_MP_TAC (← INTEGER_RULE
         (← q r"!h h' a a' n:int.
              (h * h' == &1) (mod n) /\ (a == h) (mod n) /\ (a' == h') (mod n)
              ==> (a * a' == &1) (mod n)")) THEN
        MAP_EVERY EXISTS_TAC [← q "h:int", ← q "h':int"] THEN ASM_REWRITE_TAC [],
        MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
        MATCH_MP_TAC DEDEKIND_SUM_CONG THEN ASM_REWRITE_TAC []]))

  let DEDEKIND_SUM_EQ_0 ← prove
   r"!h k. (h pow 2 == -- &1) (mod &k) ==> dedekind_sum h k = &0"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q "h:int", ← q "--h:int", ← q "k:num"] DEDEKIND_SUM_INVERSE) THEN
      ANTS_TAC THENL
       [POP_ASSUM MP_TAC THEN SPEC_TAC (← q "&k:int", ← q "n:int") THEN
        CONV_TAC INTEGER_RULE,
        REWRITE_TAC [DEDEKIND_SUM_NEG] THEN REAL_ARITH_TAC]))

  -- @@RETURN BEGIN
  return { SUM_MUL_MOD_PERMUTE, DEDEKIND_SAW_DIV_MOD, DEDEKIND_SUM_NUM_MOD,
           DEDEKIND_SUM_INVERSE_EQ, DEDEKIND_SUM_INVERSE, DEDEKIND_SUM_EQ_0 }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- The values s(k - 1,k) = -s(1,k) and s(1,k) = (k - 1) (k - 2) / (12 k).    -/
/- (dedekind_sums.ml 337-374)                                                -/
/- ------------------------------------------------------------------------- -/

structure OneLeft where
  -- @@FIELDS
  DEDEKIND_SUM_NUM_SUB_1 : thm
  DEDEKIND_SUM_1_LEFT : thm
  deriving Inhabited

@[nospecialize]
def setupOneLeft [HolBase] (D : DedekindSumsDeps) (BSawtooth : Sawtooth) (BDSum : DSum) :
    ExceptT String IO OneLeft := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, INDUCT_TAC, INT_ARITH, NUM_REDUCE_CONV, REAL_FIELD, .. } := D
  let { LE_1, .. } := D.core1
  let { REAL_INV_0, REAL_MUL_LID, REAL_MUL_RZERO, REAL_OF_NUM_EQ, REAL_OF_NUM_SUB,
        REAL_OF_NUM_SUC, SUM_CLAUSES_NUMSEG, SUM_EQ_NUMSEG, int_of_num_th, real_div, .. } := D.core2
  let { DEDEKIND_SAW_NUM_DIV, .. } := BSawtooth
  let { DEDEKIND_SUM_0_RIGHT, DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_EQ_SUM_NUMSEG,
        DEDEKIND_SUM_NEG, .. } := BDSum
  -- @@SCOPE END

  let DEDEKIND_SUM_NUM_SUB_1 ← prove
   r"!k. dedekind_sum (&k - &1) k = --dedekind_sum (&1) k"
   (← do
    pure (GEN_TAC THEN SUBST1_TAC (← INT_ARITH (← q r"&k - &1:int = --(&1) + &1 * &k")) THEN
      REWRITE_TAC [DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_NEG]))

  let DEDEKIND_SUM_1_LEFT ← prove
   r"!k. dedekind_sum (&1) k = (&k - &1) * (&k - &2) / (&12 * &k)"
   (← do
    pure (GEN_TAC THEN ASM_CASES_TAC (← q r"k = 0") THENL
       [ASM_REWRITE_TAC [DEDEKIND_SUM_0_RIGHT, REAL_MUL_RZERO, real_div,
                         REAL_INV_0],
        ALL_TAC] THEN
      REWRITE_TAC [DEDEKIND_SUM_EQ_SUM_NUMSEG, int_of_num_th, REAL_MUL_LID] THEN
      SUBGOAL_THEN
       (← q r"sum(1..k-1) (\r. (&r / &k - &1 / &2) * dedekind_saw(&r / &k)) =
        sum(1..k-1) (\r. (&r / &k - &1 / &2) * (&r / &k - &1 / &2))")
      SUBST1_TAC THENL
       [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q "r:num") THEN STRIP_TAC THEN
        BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC DEDEKIND_SAW_NUM_DIV THEN
        ASM_ARITH_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!n. sum(1..n) (\r. (&r / &k - &1 / &2) * (&r / &k - &1 / &2)) =
            &n * (&n + &1) * (&2 * &n + &1) / (&6 * &k * &k) -
            &n * (&n + &1) / (&2 * &k) + &n / &4")
      (fun th => REWRITE_TAC [th]) THENL
       [INDUCT_TAC THENL
         [REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
          CONV_TAC REAL_FIELD,
          ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG, ← ARITH_RULE (← q r"1 <= SUC n")] THEN
          REWRITE_TAC [← GSYM REAL_OF_NUM_SUC] THEN UNDISCH_TAC (← q r"~(k = 0)") THEN
          REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD],
        ALL_TAC] THEN
      ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, LE_1] THEN UNDISCH_TAC (← q r"~(k = 0)") THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD))

  -- @@RETURN BEGIN
  return { DEDEKIND_SUM_NUM_SUB_1, DEDEKIND_SUM_1_LEFT }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The Dedekind sum as a sum of r [h r / k]: 6 k s(h,k) is an integer.       -/
/- (dedekind_sums.ml 376-478)                                                -/
/- ------------------------------------------------------------------------- -/

structure Floor6K where
  -- @@FIELDS
  DEDEKIND_SAW_SUM_MUL : thm
  DEDEKIND_SAW_MUL_NUM_DIV : thm
  DEDEKIND_SUM_6K_FLOOR : thm
  DEDEKIND_SUM_6K_INTEGER : thm
  deriving Inhabited

@[nospecialize]
def setupFloor6K [HolBase] (D : DedekindSumsDeps) (BSawtooth : Sawtooth) (BDSum : DSum) :
    ExceptT String IO Floor6K := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ASM_ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, NUM_REDUCE_CONV,
        REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, REAL_RING, .. } := D
  let { COND_RAND, DIVISION, IN_NUMSEG, LE_1, .. } := D.core1
  let { MOD_LT_EQ, REAL_MUL_LZERO, REAL_NEG_NEG, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ,
        REAL_OF_NUM_MUL, REAL_OF_NUM_SUB, REAL_OF_NUM_SUC, REAL_OF_NUM_SUM_NUMSEG,
        SUM_ADD_NUMSEG, SUM_CLAUSES_NUMSEG, SUM_EQ_GENERAL_INVERSES, SUM_EQ_NUMSEG,
        SUM_LMUL, SUM_NEG, SUM_SUB_NUMSEG, int_add_th, int_mul_th, int_of_num_th,
        int_sub_th, real_div, .. } := D.core2
  let { DEDEKIND_SAW_0, DEDEKIND_SAW_ADD_NUM, DEDEKIND_SAW_NEG, DEDEKIND_SAW_NUM_DIV, .. } := BSawtooth
  let { DEDEKIND_SUM_EQ_SUM_NUMSEG, .. } := BDSum
  -- @@SCOPE END

  let DEDEKIND_SAW_SUM_MUL ← prove
   r"!h k. sum(1..k-1) (\r. dedekind_saw(&h * &r / &k)) = &0"
   (← do
    pure (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"k = 0") THENL
       [ASM_REWRITE_TAC [] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV,
        ALL_TAC] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"x:real = --x ==> x = &0")) THEN
      GEN_REWRITE_TAC RAND_CONV [← GSYM SUM_NEG] THEN
      MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
      MAP_EVERY EXISTS_TAC [← q r"\r:num. k - r", ← q r"\r:num. k - r"] THEN
      REWRITE_TAC [IN_NUMSEG] THEN CONJ_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
      X_GEN_TAC (← q "x:num") THEN STRIP_TAC THEN
      BETA_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&h * &(k - x) / &k = --(&h * &x / &k) + &h") SUBST1_TAC THENL
       [ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB,
                      ← ARITH_RULE (← q r"x <= k - 1 ==> x <= k")] THEN
        UNDISCH_TAC (← q r"~(k = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        REWRITE_TAC [DEDEKIND_SAW_ADD_NUM, DEDEKIND_SAW_NEG, REAL_NEG_NEG]]))

  let DEDEKIND_SAW_MUL_NUM_DIV ← prove
   r"!h r k. ~(k = 0)
           ==> dedekind_saw(&h * &r / &k) =
               &h * &r / &k - &((h * r) DIV k) - &1 / &2 +
               (if (h * r) MOD k = 0 then &1 / &2 else &0)"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"&h * &r = &((h * r) DIV k) * &k + &((h * r) MOD k):real")
      ASSUME_TAC THENL
       [REWRITE_TAC [REAL_OF_NUM_MUL, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ] THEN
        ASM_MESON_TAC [DIVISION],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"&h * &r / &k = &((h * r) MOD k) / &k + &((h * r) DIV k)")
      SUBST1_TAC THENL
       [POP_ASSUM MP_TAC THEN UNDISCH_TAC (← q r"~(k = 0)") THEN
        REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD,
        ALL_TAC] THEN
      REWRITE_TAC [DEDEKIND_SAW_ADD_NUM] THEN
      ASM_CASES_TAC (← q r"(h * r) MOD k = 0") THEN ASM_REWRITE_TAC [] THENL
       [REWRITE_TAC [real_div, REAL_MUL_LZERO, DEDEKIND_SAW_0] THEN
        REAL_ARITH_TAC,
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q r"(h * r) MOD k", ← q "k:num"] DEDEKIND_SAW_NUM_DIV) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [MOD_LT_EQ] THEN ASM_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC))

  let DEDEKIND_SUM_6K_FLOOR ← prove
   r"!h k. ~(k = 0)
         ==> &6 * &k * dedekind_sum (&h) k =
             &h * (&k - &1) * (&2 * &k - &1) -
             &6 * sum(1..k-1) (\i. &i * &((h * i) DIV k)) -
             &3 * sum(1..k-1) (\i. &i) +
             &3 * sum(1..k-1) (\i. if (h * i) MOD k = 0 then &i else &0)"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       (← q r"!n. sum(1..n) (\r. &6 * &h * &r * &r / &k) =
            &h * &n * (&n + &1) * (&2 * &n + &1) / &k")
      ASSUME_TAC THENL
       [INDUCT_TAC THENL
         [REWRITE_TAC [SUM_CLAUSES_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV,
          ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG, ← ARITH_RULE (← q r"1 <= SUC n")] THEN
          REWRITE_TAC [← GSYM REAL_OF_NUM_SUC]] THEN
        UNDISCH_TAC (← q r"~(k = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"&h * (&k - &1) * (&2 * &k - &1) =
        sum(1..k-1) (\r. &6 * &h * &r * &r / &k)")
      SUBST1_TAC THENL
       [ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, LE_1] THEN
        UNDISCH_TAC (← q r"~(k = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
        CONV_TAC REAL_FIELD,
        ALL_TAC] THEN
      REWRITE_TAC [DEDEKIND_SUM_EQ_SUM_NUMSEG, int_of_num_th] THEN
      MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SAW_SUM_MUL) THEN
      MATCH_MP_TAC (← REAL_RING
       (← q r"x:real = y - &3 * &k * s ==> s = &0 ==> x = y")) THEN
      REWRITE_TAC [← GSYM SUM_LMUL, ← GSYM SUM_SUB_NUMSEG, ← GSYM SUM_ADD_NUMSEG] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q "r:num") THEN STRIP_TAC THEN
      BETA_TAC THEN ASM_SIMP_TAC [DEDEKIND_SAW_MUL_NUM_DIV] THEN
      COND_CASES_TAC THEN
      UNDISCH_TAC (← q r"~(k = 0)") THEN REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN
      CONV_TAC REAL_FIELD))

  let DEDEKIND_SUM_6K_INTEGER ← prove
   r"!h k. 0 < k ==> ?z. real_of_int z = &6 * &k * dedekind_sum (&h) k"
   (← do
    pure (REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC [DEDEKIND_SUM_6K_FLOOR, LE_1] THEN
      EXISTS_TAC
       (← q r"&(h * (k - 1) * (2 * k - 1)) -
        &6 * &(nsum(1..k-1) (\i. i * (h * i) DIV k)) -
        &3 * &(nsum(1..k-1) (\i. i)) +
        &3 * &(nsum(1..k-1) (\i. if (h * i) MOD k = 0 then i else 0)):int") THEN
      REWRITE_TAC [int_sub_th, int_add_th, int_mul_th, int_of_num_th,
                   REAL_OF_NUM_SUM_NUMSEG] THEN
      BETA_TAC THEN REWRITE_TAC [COND_RAND] THEN
      ASM_SIMP_TAC [← GSYM REAL_OF_NUM_MUL, ← GSYM REAL_OF_NUM_SUB, LE_1,
                    ← ARITH_RULE (← q r"0 < k ==> 1 <= 2 * k")] THEN
      REAL_ARITH_TAC))

  -- @@RETURN BEGIN
  return { DEDEKIND_SAW_SUM_MUL, DEDEKIND_SAW_MUL_NUM_DIV, DEDEKIND_SUM_6K_FLOOR,
           DEDEKIND_SUM_6K_INTEGER }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- The reciprocity law, by the lattice point count for the floor sums.       -/
/- (dedekind_sums.ml 481-665)                                                -/
/- ------------------------------------------------------------------------- -/

structure Reciprocity where
  -- @@FIELDS
  DEDEKIND_SUM_SWAP_COUNT : thm
  DEDEKIND_SUM_FLOOR_MOMENTS : thm
  DEDEKIND_SUM_RECIPROCITY : thm
  DEDEKIND_SUM_RECIPROCITY_ALT : thm
  deriving Inhabited

@[nospecialize]
def setupReciprocity [HolBase] (D : DedekindSumsDeps) (BInverse : Inverse) (BFloor6K : Floor6K) :
    ExceptT String IO Reciprocity := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC,
        NUM_REDUCE_CONV, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD, REAL_RING, .. } := D
  let { ADD_CLAUSES, CARD_NUMSEG_1, COPRIME_DIVPROD, COPRIME_SYM, DIVIDES_LE,
        DIVIDES_MOD, DIVISION, ETA_AX, EXTENSION, FINITE_NUMSEG, FINITE_RESTRICT,
        IN_ELIM_THM, IN_NUMSEG, LE_0, LE_1, .. } := D.core1
  let { LE_RDIV_EQ, LT_MULT_LCANCEL, MOD_0, MULT_CLAUSES, MULT_SYM, RDIV_LT_EQ,
        REAL_ADD_LID, REAL_MUL_LZERO, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ, REAL_OF_NUM_MUL,
        REAL_OF_NUM_SUB, REAL_OF_NUM_SUC, SUM_ADD_NUMSEG, SUM_CLAUSES_LEFT,
        SUM_CLAUSES_NUMSEG, SUM_COMBINE_R, SUM_CONST, SUM_CONST_NUMSEG,
        SUM_EQ_0_NUMSEG, SUM_EQ_NUMSEG, SUM_LMUL, SUM_RESTRICT_SET, SUM_SUB_NUMSEG,
        SUM_SWAP_NUMSEG, divides, .. } := D.core2
  let { SUM_MUL_MOD_PERMUTE, .. } := BInverse
  let { DEDEKIND_SUM_6K_FLOOR, .. } := BFloor6K
  -- @@SCOPE END

  let DEDEKIND_SUM_SWAP_COUNT ← prove
   r"!h k. 0 < h /\ 0 < k /\ coprime(h,k)
         ==> &2 * sum(1..k-1) (\i. &i * &((h * i) DIV k)) =
             (&h - &1) * &k * (&k - &1) -
             sum(1..h-1) (\j. &((k * j) DIV h) * &((k * j) DIV h)) -
             sum(1..h-1) (\j. &((k * j) DIV h))"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"~(h = 0) /\ ~(k = 0)") STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN (← q r"!n. sum(1..n) (\i. &i) = &n * (&n + &1) / &2") ASSUME_TAC THENL
       [INDUCT_TAC THEN
        ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG, ← ARITH_RULE (← q r"1 <= SUC n")] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [← GSYM REAL_OF_NUM_SUC] THEN
        CONV_TAC REAL_FIELD,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"sum(1..k-1) (\i. &i * &((h * i) DIV k)) =
        sum(1..k-1)
            (\i. sum(1..h-1) (\j. if j <= (h * i) DIV k then &i else &0))")
      SUBST1_TAC THENL
       [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q "i:num") THEN STRIP_TAC THEN
        BETA_TAC THEN REWRITE_TAC [← GSYM SUM_RESTRICT_SET] THEN
        SIMP_TAC [SUM_CONST, FINITE_RESTRICT, FINITE_NUMSEG] THEN
        SUBGOAL_THEN
         (← q r"{j | j IN 1..h-1 /\ j <= (h * i) DIV k} = 1..((h * i) DIV k)")
        SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_NUMSEG] THEN
          X_GEN_TAC (← q "j:num") THEN
          SUBGOAL_THEN (← q r"(h * i) DIV k < h") MP_TAC THENL
           [ASM_SIMP_TAC [RDIV_LT_EQ] THEN
            GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
            ASM_REWRITE_TAC [LT_MULT_LCANCEL] THEN ASM_ARITH_TAC,
            ARITH_TAC],
          REWRITE_TAC [CARD_NUMSEG_1] THEN REAL_ARITH_TAC],
        ALL_TAC] THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [SUM_SWAP_NUMSEG] THEN BETA_TAC THEN
      SUBGOAL_THEN
       (← q r"(&h - &1) * &k * (&k - &1) = sum(1..h-1) (\j. &k * (&k - &1))")
      SUBST1_TAC THENL
       [REWRITE_TAC [SUM_CONST_NUMSEG] THEN
        ASM_SIMP_TAC [← ARITH_RULE (← q r"~(h = 0) ==> (h - 1 + 1) - 1 = h - 1")] THEN
        ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, LE_1] THEN CONV_TAC REAL_RING,
        ALL_TAC] THEN
      REWRITE_TAC [← GSYM SUM_SUB_NUMSEG] THEN
      GEN_REWRITE_TAC LAND_CONV [← GSYM SUM_LMUL] THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q "j:num") THEN STRIP_TAC THEN
      BETA_TAC THEN REWRITE_TAC [← GSYM SUM_RESTRICT_SET] THEN
      SUBGOAL_THEN
       (← q r"{i | i IN 1..k-1 /\ j <= (h * i) DIV k} = ((k * j) DIV h + 1)..(k-1)")
      SUBST1_TAC THENL
       [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_NUMSEG] THEN X_GEN_TAC (← q "i:num") THEN
        ASM_SIMP_TAC [LE_RDIV_EQ, ← ARITH_RULE (← q r"a + 1 <= b <=> a < b"),
                      RDIV_LT_EQ] THEN
        SUBGOAL_THEN (← q r"~(k * j = h * i:num)") MP_TAC THENL
         [DISCH_TAC THEN SUBGOAL_THEN (← q r"(h:num) divides j") MP_TAC THENL
           [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC (← q "k:num") THEN
            ASM_REWRITE_TAC [divides] THEN EXISTS_TAC (← q "i:num") THEN
            ASM_REWRITE_TAC [],
            DISCH_THEN (MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC],
          ALL_TAC] THEN
        ASM_CASES_TAC (← q r"i = 0") THEN ASM_REWRITE_TAC [MULT_CLAUSES] THEN
        ASM_ARITH_TAC,
        ALL_TAC] THEN
      RULE_ASSUM_TAC (REWRITE_RULE [ETA_AX]) THEN
      MP_TAC (← ISPECL [← q r"(&):num->real", ← q "1", ← q r"(k * j) DIV h", ← q r"k - 1"]
        SUM_COMBINE_R) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ARITH_TAC, ALL_TAC] THEN
        ASM_SIMP_TAC [← ARITH_RULE (← q r"~(k = 0) ==> (q <= k - 1 <=> q < k)"),
                      RDIV_LT_EQ] THEN
        GEN_REWRITE_TAC RAND_CONV [MULT_SYM] THEN
        ASM_REWRITE_TAC [LT_MULT_LCANCEL] THEN ASM_ARITH_TAC,
        ALL_TAC] THEN
      ASM_REWRITE_TAC [] THEN ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, LE_1] THEN
      CONV_TAC REAL_FIELD))

  let DEDEKIND_SUM_FLOOR_MOMENTS ← prove
   r"!h k. 0 < h /\ coprime(h,k)
         ==> &h * sum(1..h-1) (\j. &((k * j) DIV h)) =
             (&k - &1) * sum(1..h-1) (\j. &j) /\
             &h * &h *
             sum(1..h-1) (\j. &((k * j) DIV h) * &((k * j) DIV h)) =
             (&1 - &k * &k) * sum(1..h-1) (\j. &j * &j) +
             &2 * &h * &k * sum(1..h-1) (\i. &i * &((k * i) DIV h))"
   (← do
    pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
      SUBGOAL_THEN (← q r"~(h = 0)") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!f. f 0 = &0 ==> sum(1..h-1) (\j. f((k * j) MOD h)) = sum(1..h-1) f")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        MP_TAC (← ISPECL [← q "f:num->real", ← q "k:num", ← q "h:num"] SUM_MUL_MOD_PERMUTE) THEN
        ANTS_TAC THENL [ASM_MESON_TAC [COPRIME_SYM], ALL_TAC] THEN
        SUBGOAL_THEN (← q r"{r | r < h} = 0..h-1") SUBST1_TAC THENL
         [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_NUMSEG] THEN ASM_ARITH_TAC,
          ALL_TAC] THEN
        SIMP_TAC [SUM_CLAUSES_LEFT, LE_0] THEN
        ASM_REWRITE_TAC [MULT_CLAUSES, MOD_0, REAL_ADD_LID, ADD_CLAUSES] THEN
        DISCH_THEN ACCEPT_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!j. &k * &j = &((k * j) DIV h) * &h + &((k * j) MOD h):real")
      ASSUME_TAC THENL
       [GEN_TAC THEN
        REWRITE_TAC [REAL_OF_NUM_MUL, REAL_OF_NUM_ADD, REAL_OF_NUM_EQ] THEN
        ASM_MESON_TAC [DIVISION],
        ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC (← SPEC (← q r"sum(1..h-1) (\j. &((k * j) MOD h))") (← REAL_ARITH
         (← q r"!r. a:real = k * s - r /\ r = s ==> a = (k - &1) * s"))) THEN
        CONJ_TAC THENL
         [REWRITE_TAC [← GSYM SUM_LMUL, ← GSYM SUM_SUB_NUMSEG] THEN
          MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q "j:num") THEN STRIP_TAC THEN
          BETA_TAC THEN FIRST_ASSUM (MP_TAC o SPEC (← q "j:num")) THEN REAL_ARITH_TAC,
          FIRST_ASSUM (MP_TAC o BETA_RULE o SPEC (← q r"\j:num. &j:real")) THEN
          REWRITE_TAC []],
        MATCH_MP_TAC (← SPEC (← q r"sum(1..h-1) (\j. &((k * j) MOD h) * &((k * j) MOD h))")
         (← REAL_ARITH
         (← q r"!r. a:real = --(k * k) * s + b + r /\ r = s
              ==> a = (&1 - k * k) * s + b"))) THEN
        CONJ_TAC THENL
         [REWRITE_TAC [← GSYM SUM_LMUL, ← GSYM SUM_ADD_NUMSEG] THEN
          MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC (← q "j:num") THEN STRIP_TAC THEN
          BETA_TAC THEN FIRST_ASSUM (MP_TAC o SPEC (← q "j:num")) THEN
          CONV_TAC REAL_RING,
          FIRST_ASSUM (MP_TAC o BETA_RULE o SPEC (← q r"\j:num. &j * &j:real")) THEN
          REWRITE_TAC [REAL_MUL_LZERO]]]))

  let DEDEKIND_SUM_RECIPROCITY ← prove
   r"!h k. 0 < h /\ 0 < k /\ coprime(h,k)
         ==> dedekind_sum (&h) k + dedekind_sum (&k) h =
             (&h / &k + &k / &h + &1 / (&h * &k)) / &12 - &1 / &4"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"~(h = 0) /\ ~(k = 0)") STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC, ALL_TAC] THEN
      SUBGOAL_THEN (← q r"coprime(k:num,h)") ASSUME_TAC THENL
       [ASM_MESON_TAC [COPRIME_SYM], ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!a b. coprime(a,b)
              ==> sum(1..b-1) (\i. if (a * i) MOD b = 0 then &i else &0) = &0")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
        X_GEN_TAC (← q "i:num") THEN STRIP_TAC THEN BETA_TAC THEN
        COND_CASES_TAC THEN REWRITE_TAC [] THEN
        SUBGOAL_THEN (← q r"~(b = 0)") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
        SUBGOAL_THEN (← q r"(b:num) divides i") MP_TAC THENL
         [MATCH_MP_TAC COPRIME_DIVPROD THEN EXISTS_TAC (← q "a:num") THEN
          ASM_SIMP_TAC [DIVIDES_MOD] THEN ASM_MESON_TAC [COPRIME_SYM],
          DISCH_THEN (MP_TAC o MATCH_MP DIVIDES_LE) THEN ASM_ARITH_TAC],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"!n. sum(1..n) (\i. &i) = &n * (&n + &1) / &2") ASSUME_TAC THENL
       [INDUCT_TAC THEN
        ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG, ← ARITH_RULE (← q r"1 <= SUC n")] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [← GSYM REAL_OF_NUM_SUC] THEN
        CONV_TAC REAL_FIELD,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!n. sum(1..n) (\i. &i * &i) = &n * (&n + &1) * (&2 * &n + &1) / &6")
      ASSUME_TAC THENL
       [INDUCT_TAC THEN
        ASM_REWRITE_TAC [SUM_CLAUSES_NUMSEG, ← ARITH_RULE (← q r"1 <= SUC n")] THEN
        CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [← GSYM REAL_OF_NUM_SUC] THEN
        CONV_TAC REAL_FIELD,
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_6K_FLOOR) THEN
      MP_TAC (← SPECL [← q "k:num", ← q "h:num"] DEDEKIND_SUM_6K_FLOOR) THEN
      MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_SWAP_COUNT) THEN
      MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_FLOOR_MOMENTS) THEN
      ASM_SIMP_TAC [] THEN
      ASM_SIMP_TAC [← GSYM REAL_OF_NUM_SUB, LE_1] THEN
      UNDISCH_TAC (← q r"~(h = 0)") THEN UNDISCH_TAC (← q r"~(k = 0)") THEN
      REWRITE_TAC [← GSYM REAL_OF_NUM_EQ] THEN CONV_TAC REAL_FIELD))

  let DEDEKIND_SUM_RECIPROCITY_ALT ← prove
   r"!h k. 0 < h /\ 0 < k /\ coprime(h,k)
         ==> &12 * &h * &k * (dedekind_sum (&h) k + dedekind_sum (&k) h) =
             &h pow 2 + &k pow 2 - &3 * &h * &k + &1"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_RECIPROCITY) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN (← q r"~(&h:real = &0) /\ ~(&k:real = &0)") MP_TAC THENL
       [REWRITE_TAC [REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC, CONV_TAC REAL_FIELD]))

  -- @@RETURN BEGIN
  return { DEDEKIND_SUM_SWAP_COUNT, DEDEKIND_SUM_FLOOR_MOMENTS, DEDEKIND_SUM_RECIPROCITY,
           DEDEKIND_SUM_RECIPROCITY_ALT }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The value s(2,k) for odd k, and some small values.                        -/
/- (dedekind_sums.ml 667-713)                                                -/
/- ------------------------------------------------------------------------- -/

structure SmallValues where
  -- @@FIELDS
  DEDEKIND_SUM_2_LEFT : thm
  DEDEKIND_SUM_1_2 : thm
  DEDEKIND_SUM_1_3 : thm
  DEDEKIND_SUM_2_5 : thm
  DEDEKIND_SUM_2_7 : thm
  DEDEKIND_SUM_3_5 : thm
  deriving Inhabited

@[nospecialize]
def setupSmallValues [HolBase] (D : DedekindSumsDeps) (BDSum : DSum) (BOneLeft : OneLeft) (BReciprocity : Reciprocity) :
    ExceptT String IO SmallValues := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, INT_ARITH, INT_REDUCE_CONV, REAL_ARITH_TAC, REAL_FIELD,
        REAL_RAT_REDUCE_CONV, .. } := D
  let { ADD1, ARITH, COPRIME_2, INT_OF_NUM_ADD, INT_OF_NUM_MUL, .. } := D.core1
  let { LT_NZ, ODD, ODD_EXISTS, REAL_ADD_RID, REAL_OF_NUM_EQ, .. } := D.core2
  let { DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_NEG, .. } := BDSum
  let { DEDEKIND_SUM_1_LEFT, .. } := BOneLeft
  let { DEDEKIND_SUM_RECIPROCITY, .. } := BReciprocity
  -- @@SCOPE END

  let DEDEKIND_SUM_2_LEFT ← prove
   r"!k. ODD k ==> dedekind_sum (&2) k = (&k - &1) * (&k - &5) / (&24 * &k)"
   (← do
    pure (GEN_TAC THEN DISCH_TAC THEN
      MP_TAC (← SPECL [← q "2", ← q "k:num"] DEDEKIND_SUM_RECIPROCITY) THEN
      ASM_REWRITE_TAC [COPRIME_2, ARITH] THEN
      SUBGOAL_THEN (← q r"0 < k") ASSUME_TAC THENL
       [REWRITE_TAC [LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC [ODD],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"dedekind_sum (&k) 2 = &0") SUBST1_TAC THENL
       [UNDISCH_TAC (← q r"ODD k") THEN REWRITE_TAC [ODD_EXISTS, ADD1] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "m:num") SUBST1_TAC) THEN
        REWRITE_TAC [← GSYM INT_OF_NUM_ADD, ← GSYM INT_OF_NUM_MUL] THEN
        SUBST1_TAC (← INT_ARITH (← q r"&2 * &m + &1:int = &1 + &m * &2")) THEN
        REWRITE_TAC [DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_1_LEFT] THEN
        CONV_TAC REAL_RAT_REDUCE_CONV,
        ASM_REWRITE_TAC [REAL_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN
        SUBGOAL_THEN (← q r"~(&k:real = &0)") MP_TAC THENL
         [REWRITE_TAC [REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC,
          CONV_TAC REAL_FIELD]]))

  let DEDEKIND_SUM_1_2 ← prove
   r"dedekind_sum (&1) 2 = &0"
   (REWRITE_TAC [DEDEKIND_SUM_1_LEFT] THEN CONV_TAC REAL_RAT_REDUCE_CONV)

  let DEDEKIND_SUM_1_3 ← prove
   r"dedekind_sum (&1) 3 = &1 / &18"
   (REWRITE_TAC [DEDEKIND_SUM_1_LEFT] THEN CONV_TAC REAL_RAT_REDUCE_CONV)

  let DEDEKIND_SUM_2_5 ← prove
   r"dedekind_sum (&2) 5 = &0"
   (SIMP_TAC [DEDEKIND_SUM_2_LEFT, ARITH] THEN CONV_TAC REAL_RAT_REDUCE_CONV)

  let DEDEKIND_SUM_2_7 ← prove
   r"dedekind_sum (&2) 7 = &1 / &14"
   (SIMP_TAC [DEDEKIND_SUM_2_LEFT, ARITH] THEN CONV_TAC REAL_RAT_REDUCE_CONV)

  let DEDEKIND_SUM_3_5 ← prove
   r"dedekind_sum (&3) 5 = &0"
   (← do
    pure (MP_TAC (← SPECL [← q "--(&2):int", ← q "&1:int", ← q "5"] DEDEKIND_SUM_ADD_MUL) THEN
      CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [DEDEKIND_SUM_NEG, DEDEKIND_SUM_2_5] THEN REAL_ARITH_TAC))

  -- @@RETURN BEGIN
  return { DEDEKIND_SUM_2_LEFT, DEDEKIND_SUM_1_2, DEDEKIND_SUM_1_3, DEDEKIND_SUM_2_5,
           DEDEKIND_SUM_2_7, DEDEKIND_SUM_3_5 }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- A tactic for congruences between polynomials in integer variables:        -/
/- INT_CONG_RESIDUE_TAC n proves                                             -/
/-   !x1 ... xm:int. (H == h0) (mod &n) ==> (E == e0) (mod &n)               -/
/- for numerals h0 and e0 and polynomials H and E, by running through the    -/
/- residues of x1, ..., xm modulo n.  (dedekind_sums.ml 715-797)             -/
/- ------------------------------------------------------------------------- -/

/-- INT_CONG_RESIDUE_TAC's local `cong_poly` (dedekind_sums.ml 750-763), a
    recursive OCaml function, lifted out with the theorems it uses as
    parameters.  OCaml evaluates the arguments of `CONJ` and `MATCH_MP`
    right to left; so does this. -/
partial def congPoly [HolBase] (INT_CONG_ADD INT_CONG_SUB INT_CONG_MUL INT_CONG_POW
    CONG_NEG_LEMMA CONG_REFL_LEMMA : thm) (nn : term) (cths : List (term × thm))
    (tm : term) : ExceptT String IO thm := do
  let go := congPoly INT_CONG_ADD INT_CONG_SUB INT_CONG_MUL INT_CONG_POW
    CONG_NEG_LEMMA CONG_REFL_LEMMA nn cths
  match assoc tm cths with
  | .ok th => pure th
  | .error _ =>
    match tm with
    | .Comb (.Comb (.Const op _) l) r =>
      if op == "int_add" || op == "int_sub" || op == "int_mul" then
        let lem := if op == "int_add" then INT_CONG_ADD
                   else if op == "int_sub" then INT_CONG_SUB
                   else INT_CONG_MUL
        let thr ← go r
        let thl ← go l
        MATCH_MP lem (← CONJ thl thr)
      else if op == "int_pow" then
        let thl ← go l
        MATCH_MP (← ISPECL [nn, r] INT_CONG_POW) thl
      else ISPECL [nn, tm] CONG_REFL_LEMMA
    | .Comb (.Const "int_neg" _) l =>
      MATCH_MP CONG_NEG_LEMMA (← go l)
    | _ => ISPECL [nn, tm] CONG_REFL_LEMMA

structure ResidueTac where
  -- @@FIELDS
  INT_CONG_RESIDUE_TAC : Int → tactic
  deriving Inhabited

@[nospecialize]
def setupResidueTac [HolBase] (D : DedekindSumsDeps) :
    ExceptT String IO ResidueTac := do
  -- @@SCOPE BEGIN
  let { EXPAND_CASES_CONV, INTEGER_RULE, INT_REDUCE_CONV, NUM_REDUCE_CONV,
        mk_small_numeral, .. } := D
  let { IMP_CONJ, INT_ABS_NUM, INT_CONG_ADD, INT_CONG_MUL, INT_CONG_POW, INT_CONG_REFL,
        INT_CONG_RREM, INT_CONG_SUB, INT_DIVISION, INT_OF_NUM_EQ, INT_OF_NUM_LT,
        INT_OF_NUM_OF_INT, INT_REM_EQ, .. } := D.core1
  let { RIGHT_FORALL_IMP_THM, .. } := D.core2
  -- @@SCOPE END

  let INT_CONG_RESIDUE_TAC : Int → tactic ← do
    let CONG_NEG_LEMMA ← INTEGER_RULE
      (← q r"!n x x':int. (x == x') (mod n) ==> (--x == --x') (mod n)")
    let CONG_REFL_LEMMA ← INTEGER_RULE (← q r"!n x:int. (x == x) (mod n)")
    let CONG_IFF_LEMMA ← INTEGER_RULE
      (← q r"!n x x':int.
        (x == x') (mod n)
        ==> !y. ((x == y) (mod n) <=> (x' == y) (mod n))")
    let RESIDUE_LEMMA ← prove
     r"!n. ~(n = 0) ==> !x:int. ?k. k < n /\ (x == &k) (mod &n)"
     (← do
      pure (REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"num_of_int(x rem &n)") THEN
        MP_TAC (← SPECL [← q "x:int", ← q "&n:int"] INT_DIVISION) THEN
        ASM_REWRITE_TAC [INT_OF_NUM_EQ, INT_ABS_NUM] THEN
        DISCH_THEN (STRIP_ASSUME_TAC o CONJUNCT2) THEN
        ASM_SIMP_TAC [← GSYM INT_OF_NUM_LT, INT_OF_NUM_OF_INT, INT_CONG_RREM,
                      INT_CONG_REFL]))
    let cong_parts (tm : term) : ExceptT String IO (term × term × term) := do
      let i ← term_match [] (← q r"((x:int) == y) (mod (n:int))") tm
      let nt ← liftExcept (HolCore.Drule.instantiate i (← q "n:int"))
      let yt ← liftExcept (HolCore.Drule.instantiate i (← q "y:int"))
      let xt ← liftExcept (HolCore.Drule.instantiate i (← q "x:int"))
      pure (xt, yt, nt)
    let cong_poly := congPoly INT_CONG_ADD INT_CONG_SUB INT_CONG_MUL INT_CONG_POW
      CONG_NEG_LEMMA CONG_REFL_LEMMA
    pure (fun n => tactic_of do
      let nt ← liftExcept (mk_small_numeral n)
      let nn ← liftExcept (mk_comb (← q r"(&):num->int") nt)
      let mkEq ← ExceptT.mk (mk_eq : IO _)
      let nz ← ExceptT.mk (NUM_REDUCE_CONV
        (← liftExcept (HolCore.Bool.mk_neg (← mkEq (nt, ← q "0")))))
      let resth ← MP (← SPEC nt RESIDUE_LEMMA) (← EQT_ELIM nz)
      let intTy ← qty "int"
      let numTy ← qty "num"
      pure (REPEAT GEN_TAC THEN
        fun g => tactic_of (do
          let (asl, w) := g
          let vs := (frees w).filter (fun v => type_of v == intTy)
          let rec fresh (avoid : List term) : List term → ExceptT String IO (List term)
            | [] => pure []
            | v :: ovs => do
                let k ← liftExcept (do
                  let (s, _) ← dest_var v
                  variant avoid (mk_var ("k_" ++ s) numTy))
                pure (k :: (← fresh (k :: avoid) ovs))
          let ks ← fresh (itlist (fun (a : String × thm) acc => HolCore.Lib.union (thm_frees a.2) acc)
                            asl (frees w)) vs
          pure (MAP_EVERY (fun (vk : term × term) => tactic_of do
                    pure (X_CHOOSE_THEN vk.2 (CONJUNCTS_THEN ASSUME_TAC)
                      (← SPEC vk.1 resth)))
                  (← liftExcept (zip vs ks)) THEN
                (fun g => tactic_of (do
                  let (asl, w) := g
                  let isv (v : term) (th : thm) : IO Bool := do
                    match ← (cong_parts (concl th)).run with
                    | .ok (x, _, _) => pure (x == v)
                    | .error _ => pure false
                  let cths ← vs.mapM (fun v => do
                    match ← (asl.map Prod.snd).findM? (fun th => (isv v th : IO Bool)) with
                    | some th => pure (v, th)
                    | none => throw "find")
                  let (ant, con) ← liftExcept (dest_imp w)
                  let (h, _, _) ← cong_parts ant
                  let (e, _, _) ← cong_parts con
                  let thh ← cong_poly nn cths h
                  let the ← cong_poly nn cths e
                  pure (REWRITE_TAC [← MATCH_MP CONG_IFF_LEMMA thh,
                                     ← MATCH_MP CONG_IFF_LEMMA the])) g) THEN
                (fun g => tactic_of (do
                  let (_, w) := g
                  let lt ← q r"(<):num->num->bool"
                  let lts ← ks.mapM (fun k => liftExcept (do mk_comb (← mk_comb lt k) nt))
                  let rt ← liftExcept (do HolCore.Bool.list_mk_forall ks (← HolCore.Bool.mk_imp (← HolCore.Bool.list_mk_conj lts) w))
                  let rth ← ExceptT.mk (HolCore.Tactics.prove HolLight.HolBase.B rt
                    (REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM, ← GSYM INT_REM_EQ] THEN
                     CONV_TAC (DEPTH_CONV EXPAND_CASES_CONV) THEN
                     CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC []))
                  pure (MATCH_MP_TAC rth THEN ASM_REWRITE_TAC [])) g))) g))

  -- @@RETURN BEGIN
  return { INT_CONG_RESIDUE_TAC }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- Congruences modulo 3 (Apostol, Theorem 3.8). For k > 0,                   -/
/- 12 k s(h,k) == h (k^2 - 1) (mod 3) by DEDEKIND_SUM_6K_FLOOR. So           -/
/- 12 k s(h,k) is divisible by 3 if and only if 3 does not divide k or 3     -/
/- divides h; with g = gcd(3,k), the reciprocity law gives                   -/
/- 12 h k s(h,k) == h^2 + 1 (mod g k) for h coprime to k; and 2 g k s(h,k)   -/
/- is an integer. Here h is any integer.  (dedekind_sums.ml 799-1004)        -/
/- ------------------------------------------------------------------------- -/

structure Mod3 where
  -- @@FIELDS
  DEDEKIND_SUM_12K_MOD_3 : thm
  DEDEKIND_SUM_12K_DIVISIBLE_3 : thm
  DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME : thm
  DEDEKIND_SUM_12HK_MOD : thm
  DEDEKIND_SUM_2GK_INTEGER : thm
  deriving Inhabited

@[nospecialize]
def setupMod3 [HolBase] (D : DedekindSumsDeps) (BDSum : DSum) (BFloor6K : Floor6K) (BReciprocity : Reciprocity) (BResidueTac : ResidueTac) :
    ExceptT String IO Mod3 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, ASM_MESON_TAC, INTEGER_RULE, INT_ARITH, NUM_REDUCE_CONV,
        PRIME_CONV, REAL_ARITH_TAC, REAL_RING, TAUT, .. } := D
  let { COND_RAND, COPRIME_0, COPRIME_GCD, COPRIME_SYM, DIVIDES_GCD_LEFT, DIVIDES_ONE,
        FERMAT_LITTLE_PRIME, GCD_1, IMP_IMP, INT_CONG_0_DIVIDES, INT_CONG_NUM_EXISTS,
        INT_CONG_REFL, INT_OF_NUM_EQ, INT_OF_NUM_POW, INT_SUB_REFL, .. } := D.core1
  let { LT_NZ, MULT_CLAUSES, PRIME_COPRIME_EQ, REAL_OF_NUM_MUL, REAL_OF_NUM_SUM_NUMSEG,
        divides, int_add_th, int_congruent, int_divides, int_eq, int_mul_th,
        int_neg_th, int_of_num_th, int_pow_th, int_sub_th, num_congruent, num_coprime,
        num_divides, .. } := D.core2
  let { DEDEKIND_SUM_0_RIGHT, DEDEKIND_SUM_1_RIGHT, DEDEKIND_SUM_CONG, .. } := BDSum
  let { DEDEKIND_SUM_6K_FLOOR, DEDEKIND_SUM_6K_INTEGER, .. } := BFloor6K
  let { DEDEKIND_SUM_RECIPROCITY_ALT, .. } := BReciprocity
  let { INT_CONG_RESIDUE_TAC, .. } := BResidueTac
  -- @@SCOPE END

  let DEDEKIND_SUM_12K_MOD_3 ← prove
   r"!h k. 0 < k
         ==> ?t. &12 * &k * dedekind_sum h k =
                 real_of_int h * (&k pow 2 - &1) + &3 * real_of_int t"
   (← do
    -- `let lemma1 = prove ... and lemma2 = prove ... in`, left to right
    let lemma1 ← prove
     r"!h k. 0 < k
           ==> ?t. &12 * &k * dedekind_sum (&h) k =
                   &h * (&k pow 2 - &1) + &3 * real_of_int t"
     (← do
      pure (REPEAT STRIP_TAC THEN
        MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_6K_FLOOR) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC, DISCH_TAC] THEN
        EXISTS_TAC
         (← q r"&h * (&k - &1) pow 2 -
          &4 * &(nsum(1..k-1) (\i. i * (h * i) DIV k)) -
          &2 * &(nsum(1..k-1) (\i. i)) +
          &2 * &(nsum(1..k-1) (\i. if (h * i) MOD k = 0 then i else 0)):int") THEN
        REWRITE_TAC [int_sub_th, int_add_th, int_mul_th, int_pow_th,
                     int_of_num_th, REAL_OF_NUM_SUM_NUMSEG] THEN
        BETA_TAC THEN REWRITE_TAC [COND_RAND, ← GSYM REAL_OF_NUM_MUL] THEN
        POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING))
    let lemma2 ← prove
     r"!k:int. (k - k == &0) (mod &3)
             ==> (k * (k pow 2 - &1) == &0) (mod &3)"
     (INT_CONG_RESIDUE_TAC 3)
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q "h:int", ← q "&k:int"] INT_CONG_NUM_EXISTS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC [INT_OF_NUM_EQ] THEN ASM_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q "n:num")) THEN
      FIRST_ASSUM (SUBST1_TAC o SYM o MATCH_MP DEDEKIND_SUM_CONG) THEN
      MP_TAC (← SPECL [← q "n:num", ← q "k:num"] lemma1) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "t:int") SUBST1_TAC) THEN
      FIRST_X_ASSUM (X_CHOOSE_TAC (← q "d:int") o GEN_REWRITE_RULE I [int_congruent]) THEN
      MP_TAC (← SPEC (← q "&k:int") lemma2) THEN
      REWRITE_TAC [INT_SUB_REFL, INT_CONG_REFL] THEN
      REWRITE_TAC [INT_CONG_0_DIVIDES, int_divides] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q "u:int")) THEN
      EXISTS_TAC (← q r"t + d * u:int") THEN
      REPEAT (FIRST_X_ASSUM (MP_TAC o AP_TERM (← q "real_of_int"))) THEN
      REWRITE_TAC [int_add_th, int_sub_th, int_mul_th, int_pow_th,
                   int_of_num_th] THEN
      CONV_TAC REAL_RING))

  let DEDEKIND_SUM_12K_DIVISIBLE_3 ← prove
   r"!h k. 0 < k
         ==> ((?t. &12 * &k * dedekind_sum h k = &3 * real_of_int t) <=>
              ~(3 divides k) \/ &3 divides h)"
   (← do
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q "h:int", ← q "k:num"] DEDEKIND_SUM_12K_MOD_3) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_THEN (← q "u:int") SUBST1_TAC) THEN
      REWRITE_TAC [← GSYM int_of_num_th, ← GSYM int_pow_th, ← GSYM int_sub_th,
                   ← GSYM int_mul_th, ← GSYM int_add_th, ← GSYM int_eq] THEN
      ASM_CASES_TAC (← q r"3 divides k") THEN ASM_REWRITE_TAC [] THENL
       [FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [num_divides]) THEN
        SPEC_TAC (← q "&k:int", ← q "y:int") THEN SPEC_TAC (← q "h:int", ← q "x:int") THEN
        SPEC_TAC (← q "&3:int", ← q "d:int") THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
        EQ_TAC THENL
         [DISCH_THEN (X_CHOOSE_THEN (← q "t:int") MP_TAC), ALL_TAC] THEN
        POP_ASSUM MP_TAC THEN REWRITE_TAC [IMP_IMP] THEN CONV_TAC INTEGER_RULE,
        MP_TAC (← SPECL [← q "3", ← q "k:num"] PRIME_COPRIME_EQ) THEN
        CONV_TAC (ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC [] THEN
        DISCH_THEN (ASSUME_TAC o ONCE_REWRITE_RULE [COPRIME_SYM]) THEN
        MP_TAC (← SPECL [← q "k:num", ← q "3"] FERMAT_LITTLE_PRIME) THEN
        CONV_TAC (ONCE_DEPTH_CONV PRIME_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_REWRITE_TAC [num_congruent, ← GSYM INT_OF_NUM_POW] THEN
        SPEC_TAC (← q "&k:int", ← q "y:int") THEN SPEC_TAC (← q "h:int", ← q "x:int") THEN
        SPEC_TAC (← q "&3:int", ← q "d:int") THEN CONV_TAC INTEGER_RULE]))

  let DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME ← prove
   r"!h k. 0 < k /\ coprime(h,&k)
         ==> ((?t. &12 * &k * dedekind_sum h k = &3 * real_of_int t) <=>
              ~(3 divides k))"
   (← do
    pure (REPEAT STRIP_TAC THEN ASM_SIMP_TAC [DEDEKIND_SUM_12K_DIVISIBLE_3] THEN
      MATCH_MP_TAC (← TAUT (← q r"(q ==> p) ==> (p \/ q <=> p)")) THEN
      REPEAT DISCH_TAC THEN
      SUBGOAL_THEN (← q r"(&3:int) divides &1") MP_TAC THENL
       [MATCH_MP_TAC (← INTEGER_RULE
         (← q r"!h k d:int. coprime(h,k) /\ d divides h /\ d divides k
                      ==> d divides &1")) THEN
        MAP_EVERY EXISTS_TAC [← q "h:int", ← q "&k:int"] THEN
        ASM_REWRITE_TAC [← GSYM num_divides],
        REWRITE_TAC [← GSYM num_divides, DIVIDES_ONE] THEN
        CONV_TAC NUM_REDUCE_CONV]))

  let DEDEKIND_SUM_12HK_MOD ← prove
   r"!h k. 0 < k /\ coprime(h,&k)
         ==> ?t. &12 * real_of_int h * &k * dedekind_sum h k =
                 real_of_int h pow 2 + &1 +
                 &(gcd(3,k) * k) * real_of_int t"
   (← do
    let lemma ← prove
     r"!h k. 0 < k /\ coprime(h,k)
           ==> ?t. &12 * &h * &k * dedekind_sum (&h) k =
                   &h pow 2 + &1 + &(gcd(3,k) * k) * real_of_int t"
     (← do
      pure (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"h = 0") THENL
         [ASM_REWRITE_TAC [COPRIME_0] THEN STRIP_TAC THEN
          EXISTS_TAC (← q r"-- &1:int") THEN
          ASM_REWRITE_TAC [DEDEKIND_SUM_1_RIGHT, GCD_1, int_neg_th,
                           int_of_num_th] THEN
          CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC,
          ALL_TAC] THEN
        STRIP_TAC THEN
        SUBGOAL_THEN (← q r"0 < h /\ coprime(k:num,h)") STRIP_ASSUME_TAC THENL
         [ASM_REWRITE_TAC [LT_NZ] THEN ASM_MESON_TAC [COPRIME_SYM], ALL_TAC] THEN
        MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_RECIPROCITY_ALT) THEN
        ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
        ASM_CASES_TAC (← q r"3 divides k") THENL
         [MP_TAC (← SPECL [← q "&k:int", ← q "h:num"] DEDEKIND_SUM_12K_DIVISIBLE_3) THEN
          ASM_REWRITE_TAC [← GSYM num_divides] THEN
          DISCH_THEN (X_CHOOSE_TAC (← q "u:int")) THEN
          FIRST_ASSUM (SUBST1_TAC o GEN_REWRITE_RULE I [DIVIDES_GCD_LEFT]) THEN
          FIRST_X_ASSUM (X_CHOOSE_THEN (← q "m:num") SUBST_ALL_TAC o
            GEN_REWRITE_RULE I [divides]) THEN
          EXISTS_TAC (← q r"&m - &h - u:int") THEN
          REWRITE_TAC [int_sub_th, int_of_num_th, ← GSYM REAL_OF_NUM_MUL] THEN
          REPEAT (POP_ASSUM MP_TAC) THEN
          REWRITE_TAC [← GSYM REAL_OF_NUM_MUL] THEN CONV_TAC REAL_RING,
          MP_TAC (← SPECL [← q "k:num", ← q "h:num"] DEDEKIND_SUM_6K_INTEGER) THEN
          ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q "z:int")) THEN
          SUBGOAL_THEN (← q r"gcd(3,k) = 1") SUBST1_TAC THENL
           [REWRITE_TAC [← GSYM COPRIME_GCD] THEN
            MP_TAC (← SPECL [← q "3", ← q "k:num"] PRIME_COPRIME_EQ) THEN
            CONV_TAC (ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC [],
            ALL_TAC] THEN
          EXISTS_TAC (← q r"&k - &3 * &h - &2 * z:int") THEN
          REWRITE_TAC [int_sub_th, int_mul_th, int_of_num_th, MULT_CLAUSES] THEN
          REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING]))
    pure (REPEAT STRIP_TAC THEN
      MP_TAC (← SPECL [← q "h:int", ← q "&k:int"] INT_CONG_NUM_EXISTS) THEN
      ANTS_TAC THENL
       [REWRITE_TAC [INT_OF_NUM_EQ] THEN ASM_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q "n:num")) THEN
      SUBGOAL_THEN (← q r"coprime(n:num,k)") ASSUME_TAC THENL
       [REWRITE_TAC [num_coprime] THEN
        MATCH_MP_TAC (← INTEGER_RULE
         (← q r"!h n k:int. (n == h) (mod k) /\ coprime(h,k) ==> coprime(n,k)")) THEN
        EXISTS_TAC (← q "h:int") THEN ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      FIRST_ASSUM (SUBST1_TAC o SYM o MATCH_MP DEDEKIND_SUM_CONG) THEN
      MP_TAC (← SPECL [← q "n:num", ← q "k:num"] lemma) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q "t:int")) THEN
      MP_TAC (← SPECL [← q "&n:int", ← q "k:num"] DEDEKIND_SUM_12K_MOD_3) THEN
      ASM_REWRITE_TAC [int_of_num_th] THEN DISCH_THEN (X_CHOOSE_TAC (← q "u:int")) THEN
      FIRST_X_ASSUM (X_CHOOSE_THEN (← q "d:int") (SUBST_ALL_TAC o MATCH_MP (← INT_ARITH
       (← q r"n - h:int = k * d ==> h = n - k * d"))) o
       GEN_REWRITE_RULE I [int_congruent]) THEN
      ASM_CASES_TAC (← q r"3 divides k") THENL
       [SUBGOAL_THEN (← q r"gcd(3,k) = 3") SUBST_ALL_TAC THENL
         [ASM_REWRITE_TAC [← GSYM DIVIDES_GCD_LEFT], ALL_TAC] THEN
        FIRST_X_ASSUM (X_CHOOSE_THEN (← q "m:num") SUBST_ALL_TAC o
          GEN_REWRITE_RULE I [divides]) THEN
        EXISTS_TAC
         (← q r"(t:int) - &3 * d * &n * &m pow 2 + d * &n - d * u - &m * d pow 2"),
        SUBGOAL_THEN (← q r"gcd(3,k) = 1") SUBST_ALL_TAC THENL
         [REWRITE_TAC [← GSYM COPRIME_GCD] THEN
          MP_TAC (← SPECL [← q "3", ← q "k:num"] PRIME_COPRIME_EQ) THEN
          CONV_TAC (ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC [],
          ALL_TAC] THEN
        EXISTS_TAC
         (← q r"(t:int) - d * &n * &k pow 2 + &3 * d * &n - &3 * d * u -
          &k * d pow 2")] THEN
      REPEAT (POP_ASSUM MP_TAC) THEN
      REWRITE_TAC [int_add_th, int_sub_th, int_mul_th, int_pow_th, int_of_num_th,
                   ← GSYM REAL_OF_NUM_MUL, MULT_CLAUSES] THEN
      CONV_TAC REAL_RING))

  let DEDEKIND_SUM_2GK_INTEGER ← prove
   r"!h k. ?z. real_of_int z = &2 * &(gcd(3,k)) * &k * dedekind_sum h k"
   (← do
    let lemma ← prove
     r"!h k. 0 < k
           ==> ?z. real_of_int z =
                   &2 * &(gcd(3,k)) * &k * dedekind_sum (&h) k"
     (← do
      pure (REPEAT STRIP_TAC THEN
        MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_6K_INTEGER) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q "z:int")) THEN
        ASM_CASES_TAC (← q r"3 divides k") THENL
         [FIRST_X_ASSUM (SUBST1_TAC o GEN_REWRITE_RULE I [DIVIDES_GCD_LEFT]) THEN
          EXISTS_TAC (← q "z:int") THEN ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC,
          MP_TAC (← SPECL [← q "&h:int", ← q "k:num"] DEDEKIND_SUM_12K_DIVISIBLE_3) THEN
          ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q "t:int")) THEN
          SUBGOAL_THEN (← q r"gcd(3,k) = 1") SUBST1_TAC THENL
           [REWRITE_TAC [← GSYM COPRIME_GCD] THEN
            MP_TAC (← SPECL [← q "3", ← q "k:num"] PRIME_COPRIME_EQ) THEN
            CONV_TAC (ONCE_DEPTH_CONV PRIME_CONV) THEN ASM_REWRITE_TAC [],
            ALL_TAC] THEN
          EXISTS_TAC (← q r"z - t:int") THEN REWRITE_TAC [int_sub_th] THEN
          REPEAT (POP_ASSUM MP_TAC) THEN REAL_ARITH_TAC]))
    pure (REPEAT GEN_TAC THEN ASM_CASES_TAC (← q r"k = 0") THENL
       [EXISTS_TAC (← q r"&0:int") THEN
        ASM_REWRITE_TAC [DEDEKIND_SUM_0_RIGHT, int_of_num_th] THEN
        REAL_ARITH_TAC,
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "h:int", ← q "&k:int"] INT_CONG_NUM_EXISTS) THEN
      ASM_REWRITE_TAC [INT_OF_NUM_EQ] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "n:num") (SUBST1_TAC o SYM o
        MATCH_MP DEDEKIND_SUM_CONG)) THEN
      MATCH_MP_TAC lemma THEN ASM_ARITH_TAC))

  -- @@RETURN BEGIN
  return { DEDEKIND_SUM_12K_MOD_3, DEDEKIND_SUM_12K_DIVISIBLE_3,
           DEDEKIND_SUM_12K_DIVISIBLE_3_COPRIME, DEDEKIND_SUM_12HK_MOD,
           DEDEKIND_SUM_2GK_INTEGER }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- The Dedekind sum modulo 8 and the Jacobi symbol: for odd k and h coprime  -/
/- to k, 12 k s(h,k) == k + 1 - 2 jacobi(h,k) (mod 8). By induction on k:    -/
/- for odd h < k the reciprocity laws of the Dedekind sums and of the Jacobi -/
/- symbol reduce the claim for (h,k) to the claim for (k,h), and an even h   -/
/- is replaced by k - h.  (dedekind_sums.ml 1006-1246)                       -/
/- ------------------------------------------------------------------------- -/

structure JacobiMod8 where
  -- @@FIELDS
  DEDEKIND_SUM_JACOBI_MOD_8 : thm
  DEDEKIND_SUM_INT_JACOBI_MOD_8 : thm
  deriving Inhabited

@[nospecialize]
def setupJacobiMod8 [HolBase] (D : DedekindSumsDeps) (BDSum : DSum) (BFloor6K : Floor6K) (BReciprocity : Reciprocity) (BResidueTac : ResidueTac) :
    ExceptT String IO JacobiMod8 := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, INTEGER_RULE,
        INT_ARITH, INT_ARITH_TAC, INT_REDUCE_CONV, INT_RING, NUMBER_RULE,
        REAL_ARITH_TAC, .. } := D
  let { ADD1, COPRIME_0, COPRIME_LMOD, COPRIME_SYM, DIVISION, EQ_TRANS, IMP_IMP,
        INT_CONG_NUM_EXISTS, INT_CONG_REFL, INT_JACOBI_CONG, INT_JACOBI_NUMS,
        INT_OF_NUM_ADD, INT_OF_NUM_EQ, INT_OF_NUM_MUL, INT_OF_NUM_SUB, INT_POW,
        JACOBI_1, JACOBI_CASES, JACOBI_CONG, JACOBI_EQ_0, JACOBI_LMUL, JACOBI_MINUS1,
        JACOBI_MOD, JACOBI_RECIPROCITY, .. } := D.core1
  let { LT_IMP_LE, LT_NZ, MOD_LT_EQ, ODD, ODD_EXISTS, ODD_SUB, SUB_ADD, int_add_th,
        int_congruent, int_eq, int_mul_th, int_neg_th, int_of_num_th, int_pow_th,
        int_sub_th, num_WF, num_congruent, num_coprime, .. } := D.core2
  let { DEDEKIND_SUM_1_RIGHT, DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_CONG,
        DEDEKIND_SUM_NEG, .. } := BDSum
  let { DEDEKIND_SUM_6K_INTEGER, .. } := BFloor6K
  let { DEDEKIND_SUM_RECIPROCITY_ALT, .. } := BReciprocity
  let { INT_CONG_RESIDUE_TAC, .. } := BResidueTac
  -- @@SCOPE END

  let DEDEKIND_SUM_JACOBI_MOD_8 ← do
    let NEG1_POW_MOD8 ← prove
     r"!n. (&2 * --(&1:int) pow n == &2 - &4 * &n) (mod &8)"
     (← do
      pure (INDUCT_TAC THEN REWRITE_TAC [INT_POW, int_congruent] THEN
        REWRITE_TAC [ADD1, ← GSYM INT_OF_NUM_ADD] THENL
         [EXISTS_TAC (← q r"&0:int") THEN INT_ARITH_TAC,
          FIRST_X_ASSUM (X_CHOOSE_TAC (← q "d:int") o REWRITE_RULE [int_congruent]) THEN
          EXISTS_TAC (← q r"&n - d:int") THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC]))
    let CLOSURE_ODD ← prove
     r"!a b c e:int.
        ((&2 * a + &1) * c +
         (&2 * b + &1) * ((&2 * a + &1) + &1 - &2 * (&2 * e + &1)) -
         ((&2 * a + &1) pow 2 + (&2 * b + &1) pow 2 + &1 -
          &3 * (&2 * a + &1) * (&2 * b + &1)) == &0) (mod &8)
        ==> (c - ((&2 * b + &1) + &1 - (&2 - &4 * a * b) * (&2 * e + &1)) ==
             &0) (mod &8)"
     (INT_CONG_RESIDUE_TAC 8)
    let CLOSURE_EVEN ← prove
     r"!a b e:int.
        (a - ((&2 * b + &1) + &1 - (&2 - &4 * b) * (&2 * e + &1)) == &0)
        (mod &8)
        ==> (--a - ((&2 * b + &1) + &1 - &2 * (&2 * e + &1)) == &0)
            (mod &8)"
     (INT_CONG_RESIDUE_TAC 8)
    let GLUE1 ← INTEGER_RULE
     (← q r"!n x y z u c r:int.
        x * z + y * u = r /\ (u == c) (mod n)
        ==> (x * z + y * c - r == &0) (mod n)")
    let GLUE2 ← INTEGER_RULE
     (← q r"!n z y w q p j:int.
        (&2 * p == q) (mod n) /\ (z - (y + w - q * j) == &0) (mod n)
        ==> (z == y + w - &2 * (p * j)) (mod n)")
    let GLUE3 ← INTEGER_RULE
     (← q r"!n z y w q p j:int.
        (&2 * p == q) (mod n) /\ (z == y + w - &2 * (p * j)) (mod n)
        ==> (z - (y + w - q * j) == &0) (mod n)")
    let JACOBI_ODD ← prove
     r"!h k. ODD k /\ coprime(h,k) ==> ?e. jacobi(h,k) = &2 * e + &1"
     (← do
      pure (REPEAT STRIP_TAC THEN
        MP_TAC (← SPECL [← q "h:num", ← q "k:num"] JACOBI_CASES) THEN
        ASM_REWRITE_TAC [JACOBI_EQ_0] THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THENL
         [EXISTS_TAC (← q r"-- &1:int"), EXISTS_TAC (← q r"&0:int")] THEN
        INT_ARITH_TAC))
    let STEP_ODD ← prove
     r"!k h B. ODD k /\ ODD h /\ coprime(h,k) /\
             real_of_int B = &12 * &h * dedekind_sum (&k) h /\
             (B == &h + &1 - &2 * jacobi(k,h)) (mod &8)
             ==> ?A. real_of_int A = &12 * &k * dedekind_sum (&h) k /\
                     (A == &k + &1 - &2 * jacobi(h,k)) (mod &8)"
     (← do
      pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
        SUBGOAL_THEN (← q r"0 < h /\ 0 < k") STRIP_ASSUME_TAC THENL
         [REWRITE_TAC [LT_NZ] THEN ASM_MESON_TAC [ODD], ALL_TAC] THEN
        SUBGOAL_THEN (← q r"coprime(k:num,h:num)") ASSUME_TAC THENL
         [ASM_MESON_TAC [COPRIME_SYM], ALL_TAC] THEN
        MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_6K_INTEGER) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q "z:int")) THEN
        EXISTS_TAC (← q r"&2 * z:int") THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC [int_mul_th, int_of_num_th] THEN REAL_ARITH_TAC,
          ALL_TAC] THEN
        SUBGOAL_THEN
         (← q r"&h * (&2 * z) + &k * B:int = &h pow 2 + &k pow 2 + &1 - &3 * &h * &k")
        ASSUME_TAC THENL
         [REWRITE_TAC [int_eq, int_add_th, int_mul_th, int_sub_th, int_pow_th,
                       int_of_num_th] THEN
          ASM_REWRITE_TAC [] THEN
          MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DEDEKIND_SUM_RECIPROCITY_ALT) THEN
          ASM_REWRITE_TAC [] THEN REAL_ARITH_TAC,
          ALL_TAC] THEN
        MP_TAC (← SPECL [← q "k:num", ← q "h:num"] JACOBI_RECIPROCITY) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC (← SPECL [← q "k:num", ← q "h:num"] JACOBI_ODD) THEN ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_TAC (← q "e:int")) THEN
        MP_TAC (← MATCH_MP GLUE1 (← CONJ
         (← ASSUME (← q r"&h * (&2 * z) + &k * B:int =
                  &h pow 2 + &k pow 2 + &1 - &3 * &h * &k"))
         (← ASSUME (← q r"(B == &h + &1 - &2 * jacobi(k,h)) (mod &8)")))) THEN
        ASM_REWRITE_TAC [] THEN
        MP_TAC (← ASSUME (← q r"ODD h")) THEN MP_TAC (← ASSUME (← q r"ODD k")) THEN
        REWRITE_TAC [ODD_EXISTS, ADD1] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "b:num") SUBST_ALL_TAC) THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "a:num") SUBST_ALL_TAC) THEN
        REWRITE_TAC [← ARITH_RULE (← q r"((2 * n + 1) - 1) DIV 2 = n"),
                     ← GSYM INT_OF_NUM_ADD, ← GSYM INT_OF_NUM_MUL] THEN
        DISCH_THEN (MP_TAC o MATCH_MP CLOSURE_ODD) THEN
        MP_TAC (← SPEC (← q r"b * a:num") NEG1_POW_MOD8) THEN
        REWRITE_TAC [← GSYM INT_OF_NUM_MUL,
                     ← INT_RING (← q r"&2 - &4 * &b * &a:int = &2 - &4 * &a * &b")] THEN
        REWRITE_TAC [IMP_IMP] THEN DISCH_THEN (MP_TAC o MATCH_MP GLUE2) THEN
        REWRITE_TAC []))
    let STEP_EVEN ← prove
     r"!k h A. ODD k /\ h < k /\ coprime(h,k) /\
             real_of_int A = &12 * &k * dedekind_sum (&(k - h)) k /\
             (A == &k + &1 - &2 * jacobi(k - h,k)) (mod &8)
             ==> ?A'. real_of_int A' = &12 * &k * dedekind_sum (&h) k /\
                      (A' == &k + &1 - &2 * jacobi(h,k)) (mod &8)"
     (← do
      pure (REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC (← q r"--A:int") THEN
        SUBGOAL_THEN (← q r"1 <= k") ASSUME_TAC THENL [ASM_ARITH_TAC, ALL_TAC] THEN
        SUBGOAL_THEN (← q r"dedekind_sum (&(k - h)) k = --dedekind_sum (&h) k")
        ASSUME_TAC THENL
         [ASM_SIMP_TAC [← GSYM INT_OF_NUM_SUB, LT_IMP_LE] THEN
          MP_TAC (← SPECL [← q r"--(&h):int", ← q r"&1:int", ← q "k:num"]
            DEDEKIND_SUM_ADD_MUL) THEN
          REWRITE_TAC [DEDEKIND_SUM_NEG,
                       ← INT_ARITH (← q r"--x + &1 * y:int = y - x")] THEN
          DISCH_THEN ACCEPT_TAC,
          ALL_TAC] THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC [int_neg_th] THEN REAL_ARITH_TAC, ALL_TAC] THEN
        MP_TAC (← ASSUME (← q r"(A == &k + &1 - &2 * jacobi(k - h,k)) (mod &8)")) THEN
        SUBGOAL_THEN
         (← q r"jacobi(k - h,k) = --(&1) pow ((k - 1) DIV 2) * jacobi(h,k)")
        SUBST1_TAC THENL
         [ASM_SIMP_TAC [← GSYM JACOBI_MINUS1, ← GSYM JACOBI_LMUL] THEN
          MATCH_MP_TAC JACOBI_CONG THEN
          ASM_SIMP_TAC [num_congruent, ← GSYM INT_OF_NUM_SUB, ← GSYM INT_OF_NUM_MUL,
                        LT_IMP_LE] THEN
          REWRITE_TAC [← INTEGER_RULE
           (← q r"!k h:int. (k - h == (k - &1) * h) (mod k)")],
          ALL_TAC] THEN
        MP_TAC (← SPECL [← q "h:num", ← q "k:num"] JACOBI_ODD) THEN ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_TAC (← q "e:int")) THEN ASM_REWRITE_TAC [] THEN
        MP_TAC (← ASSUME (← q r"ODD k")) THEN REWRITE_TAC [ODD_EXISTS, ADD1] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "b:num") SUBST_ALL_TAC) THEN
        REWRITE_TAC [← ARITH_RULE (← q r"((2 * n + 1) - 1) DIV 2 = n"),
                     ← GSYM INT_OF_NUM_ADD, ← GSYM INT_OF_NUM_MUL] THEN
        MP_TAC (← SPEC (← q "b:num") NEG1_POW_MOD8) THEN REWRITE_TAC [IMP_IMP] THEN
        DISCH_THEN (MP_TAC o MATCH_MP GLUE3) THEN
        DISCH_THEN (MP_TAC o MATCH_MP CLOSURE_EVEN) THEN
        REWRITE_TAC [← INTEGER_RULE
         (← q r"!n x y:int. (x - y == &0) (mod n) <=> (x == y) (mod n)")]))
    let JACOBI8_KEY ← prove
     r"!k. ODD k
         ==> !h. coprime(h,k)
                 ==> ?A. real_of_int A = &12 * &k * dedekind_sum (&h) k /\
                         (A == &k + &1 - &2 * jacobi(h,k)) (mod &8)"
     (← do
      pure (MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q "k:num") THEN DISCH_TAC THEN
        DISCH_TAC THEN X_GEN_TAC (← q "h:num") THEN DISCH_TAC THEN
        ASM_CASES_TAC (← q r"k = 1") THENL
         [ASM_REWRITE_TAC [DEDEKIND_SUM_1_RIGHT, JACOBI_1] THEN
          EXISTS_TAC (← q r"&0:int") THEN REWRITE_TAC [int_of_num_th] THEN
          CONJ_TAC THENL
           [REAL_ARITH_TAC,
            CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC [INT_CONG_REFL]],
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"~(k = 0)") ASSUME_TAC THENL
         [ASM_MESON_TAC [ODD], ALL_TAC] THEN
        SUBGOAL_THEN
         (← q r"dedekind_sum (&h) k = dedekind_sum (&(h MOD k)) k /\
          jacobi(h,k) = jacobi(h MOD k,k)")
        (CONJUNCTS_THEN SUBST1_TAC) THENL
         [REWRITE_TAC [JACOBI_MOD] THEN
          MP_TAC (← SPECL [← q r"&(h MOD k):int", ← q r"&(h DIV k):int", ← q "k:num"]
            DEDEKIND_SUM_ADD_MUL) THEN
          REWRITE_TAC [INT_OF_NUM_MUL, INT_OF_NUM_ADD] THEN
          SUBGOAL_THEN (← q r"h MOD k + h DIV k * k = h")
           (fun th => REWRITE_TAC [th]) THEN
          MP_TAC (← SPECL [← q "h:num", ← q "k:num"] DIVISION) THEN ASM_REWRITE_TAC [] THEN
          ARITH_TAC,
          ALL_TAC] THEN
        SUBGOAL_THEN (← q r"h MOD k < k /\ coprime(h MOD k,k)") MP_TAC THENL
         [ASM_REWRITE_TAC [COPRIME_LMOD, MOD_LT_EQ], ALL_TAC] THEN
        SPEC_TAC (← q r"h MOD k", ← q "h0:num") THEN X_GEN_TAC (← q "h0:num") THEN STRIP_TAC THEN
        SUBGOAL_THEN (← q r"0 < h0") ASSUME_TAC THENL
         [REWRITE_TAC [LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
          ASM_MESON_TAC [COPRIME_0],
          ALL_TAC] THEN
        SUBGOAL_THEN
         (← q r"!h1. h1 < k /\ ODD h1 /\ coprime(h1,k)
               ==> ?A. real_of_int A = &12 * &k * dedekind_sum (&h1) k /\
                       (A == &k + &1 - &2 * jacobi(h1,k)) (mod &8)")
        ASSUME_TAC THENL
         [REPEAT STRIP_TAC THEN MATCH_MP_TAC STEP_ODD THEN
          FIRST_X_ASSUM (MP_TAC o SPEC (← q "h1:num")) THEN ASM_REWRITE_TAC [] THEN
          DISCH_THEN (MP_TAC o SPEC (← q "k:num")) THEN ANTS_TAC THENL
           [ASM_MESON_TAC [COPRIME_SYM], ALL_TAC] THEN
          STRIP_TAC THEN EXISTS_TAC (← q "A:int") THEN ASM_REWRITE_TAC [],
          ALL_TAC] THEN
        ASM_CASES_TAC (← q r"ODD h0") THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [], ALL_TAC] THEN
        MATCH_MP_TAC STEP_EVEN THEN ASM_REWRITE_TAC [] THEN
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"k - h0:num")) THEN ANTS_TAC THENL
         [REPEAT CONJ_TAC THENL
           [ASM_ARITH_TAC,
            ASM_SIMP_TAC [ODD_SUB],
            MATCH_MP_TAC (← NUMBER_RULE
             (← q r"!a b k:num. a + b = k /\ coprime(b,k) ==> coprime(a,k)")) THEN
            EXISTS_TAC (← q "h0:num") THEN ASM_SIMP_TAC [SUB_ADD, LT_IMP_LE]],
          STRIP_TAC THEN EXISTS_TAC (← q "A:int") THEN ASM_REWRITE_TAC []]))
    prove
     r"!h k. ODD k /\ coprime(h,k)
           ==> ?t:int. &12 * &k * dedekind_sum (&h) k =
                       &k + &1 - &2 * real_of_int(jacobi(h,k)) +
                       &8 * real_of_int t"
     (← do
      pure (REPEAT STRIP_TAC THEN MP_TAC (← SPEC (← q "k:num") JACOBI8_KEY) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN (MP_TAC o SPEC (← q "h:num")) THEN
        ASM_REWRITE_TAC [int_congruent] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "A:int")
         (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (X_CHOOSE_TAC (← q "t:int")))) THEN
        EXISTS_TAC (← q "t:int") THEN
        FIRST_X_ASSUM (MP_TAC o AP_TERM (← q "real_of_int")) THEN
        REWRITE_TAC [int_sub_th, int_add_th, int_mul_th, int_of_num_th] THEN
        REAL_ARITH_TAC))

  let DEDEKIND_SUM_INT_JACOBI_MOD_8 ← prove
   r"!h k. ODD k /\ coprime(h,&k)
         ==> ?t. &12 * &k * dedekind_sum h k =
                 &k + &1 - &2 * real_of_int(int_jacobi(h,&k)) +
                 &8 * real_of_int t"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"~(k = 0)") ASSUME_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC (← q r"ODD 0") THEN
        REWRITE_TAC [ODD],
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "h:int", ← q "&k:int"] INT_CONG_NUM_EXISTS) THEN
      ASM_REWRITE_TAC [INT_OF_NUM_EQ] THEN DISCH_THEN (X_CHOOSE_TAC (← q "n:num")) THEN
      SUBGOAL_THEN (← q r"coprime(n:num,k)") ASSUME_TAC THENL
       [REWRITE_TAC [num_coprime] THEN
        MATCH_MP_TAC (← INTEGER_RULE
         (← q r"!h n k:int. (n == h) (mod k) /\ coprime(h,k) ==> coprime(n,k)")) THEN
        EXISTS_TAC (← q "h:int") THEN ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"int_jacobi(h,&k) = jacobi(n,k) /\
        dedekind_sum h k = dedekind_sum (&n) k")
      (CONJUNCTS_THEN SUBST1_TAC) THENL
       [CONJ_TAC THENL
         [TRANS_TAC EQ_TRANS (← q r"int_jacobi(&n,&k)") THEN CONJ_TAC THENL
           [MATCH_MP_TAC INT_JACOBI_CONG THEN
            ONCE_REWRITE_TAC [← INTEGER_RULE
             (← q r"(x:int == y) (mod n) <=> (y == x) (mod n)")] THEN
            ASM_REWRITE_TAC [],
            ASM_REWRITE_TAC [INT_JACOBI_NUMS]],
          CONV_TAC SYM_CONV THEN MATCH_MP_TAC DEDEKIND_SUM_CONG THEN
          ASM_REWRITE_TAC []],
        MATCH_MP_TAC DEDEKIND_SUM_JACOBI_MOD_8 THEN ASM_REWRITE_TAC []]))

  -- @@RETURN BEGIN
  return { DEDEKIND_SUM_JACOBI_MOD_8, DEDEKIND_SUM_INT_JACOBI_MOD_8 }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- Rademacher's function Phi = (a + d) / c - 12 s(d,c) of the integers a, b, -/
/- c, d with a d - b c = 1 and c > 0: the step formula (from the reciprocity -/
/- law), the value for c = 1, and the induction principle that they give.    -/
/- (dedekind_sums.ml 1248-1334)                                              -/
/- ------------------------------------------------------------------------- -/

structure RademacherStep where
  -- @@FIELDS
  RADEMACHER_PHI_STEP : thm
  RADEMACHER_PHI_BASE : thm
  RADEMACHER_PHI_INDUCT : thm
  deriving Inhabited

@[nospecialize]
def setupRademacherStep [HolBase] (D : DedekindSumsDeps) (BDSum : DSum) (BReciprocity : Reciprocity) :
    ExceptT String IO RademacherStep := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, INT_ARITH, INT_ARITH_TAC, INT_RING, REAL_ARITH_TAC, REAL_FIELD, .. } := D
  let { INT_ABS_NUM, INT_DIVISION, INT_MUL_EQ_1, INT_OF_NUM_EQ, INT_OF_NUM_LT,
        INT_OF_NUM_OF_INT, .. } := D.core1
  let { REAL_DIV_1, REAL_OF_NUM_EQ, int_add_th, int_coprime, int_eq, int_mul_th,
        int_of_num_th, int_sub_th, num_WF, num_coprime, .. } := D.core2
  let { DEDEKIND_SUM_1_RIGHT, DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_NEG, .. } := BDSum
  let { DEDEKIND_SUM_RECIPROCITY, .. } := BReciprocity
  -- @@SCOPE END

  let RADEMACHER_PHI_STEP ← prove
   r"!c r a b d q.
        0 < c /\ 0 < r /\ &r = q * &c - d /\ a * d - b * &c = &1
        ==> real_of_int(a + d) / &c - &12 * dedekind_sum d c =
            real_of_int(q * a - b + &c) / &r - &12 * dedekind_sum (&c) r +
            real_of_int q - &3"
   (← do
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"dedekind_sum d c = --dedekind_sum (&r) c") SUBST1_TAC THENL
       [SUBGOAL_THEN (← q r"d = --(&r) + q * &c:int") SUBST1_TAC THENL
         [ASM_REWRITE_TAC [] THEN INT_ARITH_TAC,
          REWRITE_TAC [DEDEKIND_SUM_ADD_MUL, DEDEKIND_SUM_NEG]],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"coprime(r:num,c)") ASSUME_TAC THENL
       [REWRITE_TAC [num_coprime, int_coprime] THEN
        MAP_EVERY EXISTS_TAC [← q r"--a:int", ← q r"a * q - b:int"] THEN
        UNDISCH_TAC (← q r"&r = q * &c - d:int") THEN
        UNDISCH_TAC (← q r"a * d - b * &c = &1:int") THEN
        CONV_TAC INT_RING,
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "r:num", ← q "c:num"] DEDEKIND_SUM_RECIPROCITY) THEN
      ASM_REWRITE_TAC [] THEN
      SUBGOAL_THEN (← q r"~(&c = &0:real) /\ ~(&r = &0:real)") MP_TAC THENL
       [REWRITE_TAC [REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC, ALL_TAC] THEN
      UNDISCH_TAC (← q r"&r = q * &c - d:int") THEN
      UNDISCH_TAC (← q r"a * d - b * &c = &1:int") THEN
      REWRITE_TAC [int_eq, int_sub_th, int_add_th, int_mul_th, int_of_num_th] THEN
      CONV_TAC REAL_FIELD))

  let RADEMACHER_PHI_BASE ← prove
   r"!a d. real_of_int(a + d) / &1 - &12 * dedekind_sum d 1 =
         real_of_int a + real_of_int d"
   (REWRITE_TAC [DEDEKIND_SUM_1_RIGHT, int_add_th, REAL_DIV_1] THEN
    REAL_ARITH_TAC)

  let RADEMACHER_PHI_INDUCT ← prove
   r"!P:num->int->int->int->bool.
        (!a b d. a * d - b * &1 = &1 ==> P 1 a b d) /\
        (!c r a b d q.
              0 < r /\ r < c /\ &r = q * &c - d /\ a * d - b * &c = &1 /\
              P r (q * a - b) a (&c)
              ==> P c a b d)
        ==> !c a b d. 0 < c /\ a * d - b * &c = &1 ==> P c a b d"
   (← do
    pure (GEN_TAC THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "base") (LABEL_TAC "step")) THEN
      MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q "c:num") THEN
      DISCH_THEN (LABEL_TAC "ih") THEN
      MAP_EVERY X_GEN_TAC [← q "a:int", ← q "b:int", ← q "d:int"] THEN STRIP_TAC THEN
      ASM_CASES_TAC (← q r"c = 1") THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN USE_THEN "base" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC [],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"?q r. 0 < r /\ r < c /\ &r:int = q * &c - d")
      STRIP_ASSUME_TAC THENL
       [MP_TAC (← SPECL [← q r"--d:int", ← q r"&c:int"] INT_DIVISION) THEN ANTS_TAC THENL
         [REWRITE_TAC [INT_OF_NUM_EQ] THEN ASM_ARITH_TAC, ALL_TAC] THEN
        REWRITE_TAC [INT_ABS_NUM] THEN
        ABBREV_TAC (← q r"t = --d div &c") THEN ABBREV_TAC (← q r"s = --d rem &c") THEN
        STRIP_TAC THEN
        MAP_EVERY EXISTS_TAC [← q r"--t:int", ← q r"num_of_int s"] THEN
        SUBGOAL_THEN (← q r"&(num_of_int s):int = s") ASSUME_TAC THENL
         [ASM_SIMP_TAC [INT_OF_NUM_OF_INT], ALL_TAC] THEN
        ASM_REWRITE_TAC [← GSYM INT_OF_NUM_LT] THEN CONJ_TAC THENL
         [ALL_TAC, UNDISCH_TAC (← q r"--d = t * &c + s:int") THEN INT_ARITH_TAC] THEN
        MATCH_MP_TAC (← INT_ARITH (← q r"&0 <= s /\ ~(s = &0) ==> &0 < s:int")) THEN
        ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST_ALL_TAC THEN
        SUBGOAL_THEN (← q r"(--(a * t) - b) * &c:int = &1") MP_TAC THENL
         [MAP_EVERY UNDISCH_TAC
           [← q r"--d = t * &c + &0:int", ← q r"a * d - b * &c:int = &1"] THEN
          CONV_TAC INT_RING,
          REWRITE_TAC [INT_MUL_EQ_1, INT_OF_NUM_EQ] THEN
          ASM_REWRITE_TAC [] THEN INT_ARITH_TAC],
        ALL_TAC] THEN
      USE_THEN "step" (MATCH_MP_TAC o
        SPECL [← q "c:num", ← q "r:num", ← q "a:int", ← q "b:int", ← q "d:int", ← q "q:int"]) THEN
      REPEAT (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ALL_TAC]) THEN
      USE_THEN "ih" (MP_TAC o SPEC (← q "r:num")) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC, DISCH_THEN MATCH_MP_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC, ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC
       [← q r"&r:int = q * &c - d", ← q r"a * d - b * &c:int = &1"] THEN
      CONV_TAC INT_RING))

  -- @@RETURN BEGIN
  return { RADEMACHER_PHI_STEP, RADEMACHER_PHI_BASE, RADEMACHER_PHI_INDUCT }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- Rademacher's function is an integer, with congruences modulo 3 and 4,     -/
/- and modulo 8 for odd c, where the Jacobi symbol of d modulo c comes in.   -/
/- (dedekind_sums.ml 1336-1578)                                              -/
/- ------------------------------------------------------------------------- -/

structure RademacherCong where
  -- @@FIELDS
  RADEMACHER_PHI_INTEGER : thm
  RADEMACHER_PHI_CONG_3 : thm
  RADEMACHER_PHI_CONG_4 : thm
  deriving Inhabited

@[nospecialize]
def setupRademacherCong [HolBase] (D : DedekindSumsDeps) (BResidueTac : ResidueTac) (BRademacherStep : RademacherStep) :
    ExceptT String IO RademacherCong := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, ASM_ARITH_TAC, INTEGER_RULE, INT_ARITH, INT_RING, NUM_REDUCE_CONV,
        REAL_ARITH_TAC, .. } := D
  let { ADD1, DIVIDES_ONE, EVEN_EXISTS, INT_CONG_0_DIVIDES, INT_CONG_REFL,
        INT_OF_NUM_ADD, INT_OF_NUM_MUL, .. } := D.core1
  let { NOT_ODD, ODD_EXISTS, int_add_th, int_divides, int_of_num_th, int_sub_th,
        num_divides, .. } := D.core2
  let { INT_CONG_RESIDUE_TAC, .. } := BResidueTac
  let { RADEMACHER_PHI_BASE, RADEMACHER_PHI_INDUCT, RADEMACHER_PHI_STEP, .. } := BRademacherStep
  -- @@SCOPE END

  let RADEMACHER_PHI_INTEGER ← prove
   r"!c a b d.
        0 < c /\ a * d - b * &c = &1
        ==> ?m. real_of_int(a + d) / &c - &12 * dedekind_sum d c =
                real_of_int m"
   (← do
    pure (MATCH_MP_TAC RADEMACHER_PHI_INDUCT THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"a + d:int") THEN
        REWRITE_TAC [RADEMACHER_PHI_BASE, int_add_th],
        REPEAT GEN_TAC THEN
        DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
        MP_TAC (← SPECL [← q "c:num", ← q "r:num", ← q "a:int", ← q "b:int", ← q "d:int", ← q "q:int"]
          RADEMACHER_PHI_STEP) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ALL_TAC] THEN
        DISCH_THEN SUBST1_TAC THEN
        FIRST_X_ASSUM (X_CHOOSE_THEN (← q "m:int") SUBST1_TAC) THEN
        EXISTS_TAC (← q r"m + q - &3:int") THEN
        REWRITE_TAC [int_add_th, int_sub_th, int_of_num_th] THEN
        REAL_ARITH_TAC]))

  let RADEMACHER_PHI_CONG_3 ← prove
   r"!c a b d.
        0 < c /\ a * d - b * &c = &1
        ==> ?m. real_of_int(a + d) / &c - &12 * dedekind_sum d c =
                real_of_int((a + d) * &c - b * d * (&c pow 2 - &1) +
                            &3 * m)"
   (← do
    let lemma ← prove
     r"!a b c q r:int.
        ((q * a - b) * c - a * r == &1) (mod &3)
        ==> (((a + (q * c - r)) * c - b * (q * c - r) * (c pow 2 - &1)) -
             (((q * a - b) + c) * r - a * c * (r pow 2 - &1)) - q + &3 ==
             &0) (mod &3)"
     (INT_CONG_RESIDUE_TAC 3)
    pure (MATCH_MP_TAC RADEMACHER_PHI_INDUCT THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"&0:int") THEN
        REWRITE_TAC [RADEMACHER_PHI_BASE, ← GSYM int_add_th] THEN AP_TERM_TAC THEN
        CONV_TAC INT_RING,
        ALL_TAC] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      MP_TAC (← SPECL [← q "c:num", ← q "r:num", ← q "a:int", ← q "b:int", ← q "d:int", ← q "q:int"]
        RADEMACHER_PHI_STEP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM (X_CHOOSE_THEN (← q "m0:int") SUBST1_TAC) THEN
      FIRST_X_ASSUM (SUBST_ALL_TAC o MATCH_MP (← INT_ARITH
       (← q r"r:int = q * c - d ==> d = q * c - r"))) THEN
      MP_TAC (← SPECL [← q "a:int", ← q "b:int", ← q "&c:int", ← q "q:int", ← q "&r:int"] lemma) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC (← INTEGER_RULE
         (← q r"!x n:int. x = &1 ==> (x == &1) (mod n)")) THEN
        POP_ASSUM MP_TAC THEN CONV_TAC INT_RING,
        ALL_TAC] THEN
      REWRITE_TAC [INT_CONG_0_DIVIDES, int_divides] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q "j:int")) THEN
      EXISTS_TAC (← q r"m0 - j:int") THEN
      REWRITE_TAC [← GSYM int_of_num_th, ← GSYM int_add_th, ← GSYM int_sub_th] THEN
      AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING))

  let RADEMACHER_PHI_CONG_4 ← prove
   r"!c a b d.
        0 < c /\ a * d - b * &c = &1
        ==> ?m. real_of_int(a + d) / &c - &12 * dedekind_sum d c =
                real_of_int((a + d) * &c - b * d * (&c pow 2 - &1) +
                            (if ODD c then &3 - &3 * &c
                             else &3 * d - &3 * &c * d) +
                            &4 * m)"
   (← do
    -- `let lemma = ... and ODD_INT_LEMMA = ... and EVEN_INT_LEMMA = ... and
    -- DET_EVEN_EVEN = ... in`, left to right
    let lemma ← prove
     r"(!a b q t u:int.
        ((q * a - b) * (&2 * t + &1) - a * (&2 * u + &1) == &1) (mod &4)
        ==> ((((a + (q * (&2 * t + &1) - (&2 * u + &1))) * (&2 * t + &1) -
               b * (q * (&2 * t + &1) - (&2 * u + &1)) *
               ((&2 * t + &1) pow 2 - &1)) +
              (&3 - &3 * (&2 * t + &1))) -
             ((((q * a - b) + (&2 * t + &1)) * (&2 * u + &1) -
               a * (&2 * t + &1) * ((&2 * u + &1) pow 2 - &1)) +
              (&3 - &3 * (&2 * u + &1))) - q + &3 == &0) (mod &4)) /\
     (!a b q t u:int.
        ((q * a - b) * (&2 * t + &1) - a * (&2 * u) == &1) (mod &4)
        ==> ((((a + (q * (&2 * t + &1) - (&2 * u))) * (&2 * t + &1) -
               b * (q * (&2 * t + &1) - (&2 * u)) *
               ((&2 * t + &1) pow 2 - &1)) +
              (&3 - &3 * (&2 * t + &1))) -
             ((((q * a - b) + (&2 * t + &1)) * (&2 * u) -
               a * (&2 * t + &1) * ((&2 * u) pow 2 - &1)) +
              (&3 * (&2 * t + &1) - &3 * (&2 * u) * (&2 * t + &1))) -
             q + &3 == &0) (mod &4)) /\
     (!a b q t u:int.
        ((q * a - b) * (&2 * t) - a * (&2 * u + &1) == &1) (mod &4)
        ==> ((((a + (q * (&2 * t) - (&2 * u + &1))) * (&2 * t) -
               b * (q * (&2 * t) - (&2 * u + &1)) *
               ((&2 * t) pow 2 - &1)) +
              (&3 * (q * (&2 * t) - (&2 * u + &1)) -
               &3 * (&2 * t) * (q * (&2 * t) - (&2 * u + &1)))) -
             ((((q * a - b) + (&2 * t)) * (&2 * u + &1) -
               a * (&2 * t) * ((&2 * u + &1) pow 2 - &1)) +
              (&3 - &3 * (&2 * u + &1))) - q + &3 == &0) (mod &4))"
     (REPEAT CONJ_TAC THEN INT_CONG_RESIDUE_TAC 4)
    let ODD_INT_LEMMA ← prove
     r"!n. ODD n ==> ?t. &n:int = &2 * &t + &1"
     (← do
      pure (GEN_TAC THEN REWRITE_TAC [ODD_EXISTS] THEN STRIP_TAC THEN
        EXISTS_TAC (← q "m:num") THEN
        ASM_REWRITE_TAC [ADD1, ← GSYM INT_OF_NUM_ADD, ← GSYM INT_OF_NUM_MUL]))
    let EVEN_INT_LEMMA ← prove
     r"!n. ~ODD n ==> ?t. &n:int = &2 * &t"
     (← do
      pure (GEN_TAC THEN REWRITE_TAC [NOT_ODD, EVEN_EXISTS] THEN STRIP_TAC THEN
        EXISTS_TAC (← q "m:num") THEN ASM_REWRITE_TAC [← GSYM INT_OF_NUM_MUL]))
    let DET_EVEN_EVEN ← prove
     r"!x y t u:int. ~(x * (&2 * t) - y * (&2 * u) = &1)"
     (← do
      pure (REPEAT GEN_TAC THEN
        DISCH_THEN (MP_TAC o MATCH_MP (← INTEGER_RULE
         (← q r"!n x y t u:int. x * (n * t) - y * (n * u) = &1 ==> n divides &1"))) THEN
        REWRITE_TAC [← GSYM num_divides, DIVIDES_ONE] THEN ARITH_TAC))
    let case4 (cl lc lr ca ra : thm) : ExceptT String IO tactic := do
      pure (X_CHOOSE_THEN (← q "t:num") (fun tc => tactic_of do
          pure (X_CHOOSE_THEN (← q "u:num") (fun tu => tactic_of do
            pure (MP_TAC (← REWRITE_RULE [← GSYM tc, ← GSYM tu]
              (← SPECL [← q "a:int", ← q "b:int", ← q "q:int", ← q "&t:int", ← q "&u:int"] cl))))
            (← MATCH_MP lr ra)))
          (← MATCH_MP lc ca) THEN
        ASM_REWRITE_TAC [INT_CONG_REFL] THEN
        REWRITE_TAC [INT_CONG_0_DIVIDES, int_divides] THEN
        DISCH_THEN (X_CHOOSE_TAC (← q "j:int")) THEN
        EXISTS_TAC (← q r"m0 - j:int") THEN
        REWRITE_TAC [← GSYM int_of_num_th, ← GSYM int_add_th, ← GSYM int_sub_th] THEN
        AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC INT_RING)
    pure (MATCH_MP_TAC RADEMACHER_PHI_INDUCT THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN EXISTS_TAC (← q r"&0:int") THEN
        CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC [RADEMACHER_PHI_BASE, ← GSYM int_add_th] THEN AP_TERM_TAC THEN
        CONV_TAC INT_RING,
        ALL_TAC] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      MP_TAC (← SPECL [← q "c:num", ← q "r:num", ← q "a:int", ← q "b:int", ← q "d:int", ← q "q:int"]
        RADEMACHER_PHI_STEP) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC [] THEN ASM_ARITH_TAC, ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM (X_CHOOSE_THEN (← q "m0:int") SUBST1_TAC) THEN
      FIRST_X_ASSUM (SUBST_ALL_TAC o MATCH_MP (← INT_ARITH
       (← q r"r:int = q * c - d ==> d = q * c - r"))) THEN
      SUBGOAL_THEN (← q r"(q * a - b) * &c - a * &r:int = &1") ASSUME_TAC THENL
       [UNDISCH_TAC (← q r"a * (q * &c - &r) - b * &c:int = &1") THEN
        CONV_TAC INT_RING,
        ALL_TAC] THEN
      ASM_CASES_TAC (← q r"ODD c") THEN ASM_CASES_TAC (← q r"ODD r") THEN
      ASM_REWRITE_TAC [] THENL
       [← case4 (← CONJUNCT1 lemma) ODD_INT_LEMMA ODD_INT_LEMMA
          (← ASSUME (← q r"ODD c")) (← ASSUME (← q r"ODD r")),
        ← case4 (← CONJUNCT1 (← CONJUNCT2 lemma)) ODD_INT_LEMMA EVEN_INT_LEMMA
          (← ASSUME (← q r"ODD c")) (← ASSUME (← q r"~ODD r")),
        ← case4 (← CONJUNCT2 (← CONJUNCT2 lemma)) EVEN_INT_LEMMA ODD_INT_LEMMA
          (← ASSUME (← q r"~ODD c")) (← ASSUME (← q r"ODD r")),
        X_CHOOSE_THEN (← q "t:num") (fun tc => tactic_of do
          pure (X_CHOOSE_THEN (← q "u:num") (fun tu => tactic_of do
             pure (UNDISCH_TAC (← q r"(q * a - b) * &c - a * &r:int = &1") THEN
               REWRITE_TAC [tc, tu, DET_EVEN_EVEN]))
           (← MATCH_MP EVEN_INT_LEMMA (← ASSUME (← q r"~ODD r")))))
          (← MATCH_MP EVEN_INT_LEMMA (← ASSUME (← q r"~ODD c")))]))

  -- @@RETURN BEGIN
  return { RADEMACHER_PHI_INTEGER, RADEMACHER_PHI_CONG_3, RADEMACHER_PHI_CONG_4 }
  -- @@RETURN END


/- RADEMACHER_PHI_CONG_8 (dedekind_sums.ml 1497-1572), continuing the       -/
/- section above in a bundle of its own.                                     -/

structure RademacherCong8 where
  -- @@FIELDS
  RADEMACHER_PHI_CONG_8 : thm
  deriving Inhabited

@[nospecialize]
def setupRademacherCong8 [HolBase] (D : DedekindSumsDeps) (BResidueTac : ResidueTac) (BJacobiMod8 : JacobiMod8) (BRademacherCong : RademacherCong) :
    ExceptT String IO RademacherCong8 := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, INTEGER_RULE, INT_ARITH_TAC, INT_RING, REAL_ARITH, REAL_FIELD,
        TAUT, .. } := D
  let { ADD1, INT_CONG_0_DIVIDES, INT_CONG_REFL, INT_JACOBI_CASES, INT_JACOBI_EQ_0,
        INT_OF_NUM_ADD, INT_OF_NUM_EQ, INT_OF_NUM_MUL, INT_SUB_REFL, .. } := D.core1
  let { LT_NZ, ODD, ODD_EXISTS, REAL_OF_NUM_ADD, REAL_OF_NUM_MUL, REAL_POS, int_add_th,
        int_divides, int_eq, int_mul_th, int_of_num_th, int_sub_th, .. } := D.core2
  let { INT_CONG_RESIDUE_TAC, .. } := BResidueTac
  let { DEDEKIND_SUM_INT_JACOBI_MOD_8, .. } := BJacobiMod8
  let { RADEMACHER_PHI_INTEGER, .. } := BRademacherCong
  -- @@SCOPE END

  let RADEMACHER_PHI_CONG_8 ← prove
   r"!c a b d.
        ODD c /\ a * d - b * &c = &1
        ==> ?m. real_of_int(a + d) / &c - &12 * dedekind_sum d c =
                real_of_int((a + d) * &c - b * d * (&c pow 2 - &1) +
                            &3 - &3 * &c + &2 - &2 * int_jacobi(d,&c) +
                            &8 * m)"
   (← do
    -- `let lemma1 = ... and lemma2 = ... in`, left to right
    let lemma1 ← prove
     r"!k x p e:int.
        ((&2 * k + &1) * p -
         (x - (&2 * k + &1) - &1 + &2 * (&2 * e + &1)) == &0) (mod &8)
        ==> (p - (x * (&2 * k + &1) + &3 - &3 * (&2 * k + &1) + &2 -
                  &2 * (&2 * e + &1)) == &0) (mod &8)"
     (INT_CONG_RESIDUE_TAC 8)
    let lemma2 ← prove
     r"!k y:int.
        (k - k == &0) (mod &8)
        ==> (y * ((&2 * k + &1) pow 2 - &1) == &0) (mod &8)"
     (INT_CONG_RESIDUE_TAC 8)
    -- the `:real` of the `check` below (parsed once here)
    let realTy ← qty "real"
    pure (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"0 < c") ASSUME_TAC THENL
       [REWRITE_TAC [LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
        UNDISCH_TAC (← q r"ODD 0") THEN REWRITE_TAC [ODD],
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "c:num", ← q "a:int", ← q "b:int", ← q "d:int"]
        RADEMACHER_PHI_INTEGER) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q "p:int")) THEN
      SUBGOAL_THEN (← q r"coprime(d:int,&c)") ASSUME_TAC THENL
       [UNDISCH_TAC (← q r"a * d - b * &c:int = &1") THEN
        SPEC_TAC (← q "&c:int", ← q "n:int") THEN CONV_TAC INTEGER_RULE,
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "d:int", ← q "c:num"] DEDEKIND_SUM_INT_JACOBI_MOD_8) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q "t:int")) THEN
      SUBGOAL_THEN (← q r"?e. int_jacobi(d,&c) = &2 * e + &1")
       (X_CHOOSE_TAC (← q "e:int"))
      THENL
       [MP_TAC (← SPECL [← q "d:int", ← q "&c:int"] INT_JACOBI_CASES) THEN
        MATCH_MP_TAC (← TAUT
         (← q r"~q /\ (p \/ r ==> s) ==> p \/ q \/ r ==> s")) THEN
        CONJ_TAC THENL
         [ASM_REWRITE_TAC [INT_JACOBI_EQ_0, INT_OF_NUM_EQ] THEN ASM_ARITH_TAC,
          STRIP_TAC THEN ASM_REWRITE_TAC [] THENL
           [EXISTS_TAC (← q r"-- &1:int"), EXISTS_TAC (← q r"&0:int")] THEN
          INT_ARITH_TAC],
        ALL_TAC] THEN
      UNDISCH_TAC (← q r"ODD c") THEN REWRITE_TAC [ODD_EXISTS, ADD1] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q "k:num") SUBST_ALL_TAC) THEN
      SUBGOAL_THEN
       (← q r"(&2 * &k + &1) * p:int =
        (a + d) - (&2 * &k + &1) - &1 + &2 * (&2 * e + &1) - &8 * t")
      ASSUME_TAC THENL
       [REWRITE_TAC [int_eq, int_add_th, int_sub_th, int_mul_th,
                     int_of_num_th] THEN
        REPEAT (FIRST_X_ASSUM (MP_TAC o check (fun th =>
          is_eq (concl th) &&
            (match lhs (concl th) with
             | .ok l => type_of l == realTy
             | .error _ => false)))) THEN
        ASM_REWRITE_TAC [int_add_th, int_mul_th, int_of_num_th,
                         ← GSYM REAL_OF_NUM_ADD, ← GSYM REAL_OF_NUM_MUL] THEN
        SUBGOAL_THEN (← q r"&0 < &2 * &k + &1:real") MP_TAC THENL
         [MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x ==> &0 < &2 * x + &1")) THEN
          REWRITE_TAC [REAL_POS],
          CONV_TAC REAL_FIELD],
        ALL_TAC] THEN
      MP_TAC (← SPECL [← q "&k:int", ← q r"a + d:int", ← q "p:int", ← q "e:int"] lemma1) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [] THEN CONV_TAC INTEGER_RULE, ALL_TAC] THEN
      MP_TAC (← SPECL [← q "&k:int", ← q r"b * d:int"] lemma2) THEN
      REWRITE_TAC [INT_SUB_REFL, INT_CONG_REFL] THEN
      REWRITE_TAC [INT_CONG_0_DIVIDES, int_divides] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q "u:int")) THEN DISCH_THEN (X_CHOOSE_TAC (← q "j:int")) THEN
      EXISTS_TAC (← q r"j + u:int") THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC [← GSYM INT_OF_NUM_ADD, ← GSYM INT_OF_NUM_MUL] THEN
      MAP_EVERY UNDISCH_TAC
       [← q r"p - ((a + d) * (&2 * &k + &1) + &3 - &3 * (&2 * &k + &1) + &2 -
              &2 * (&2 * e + &1)):int = &8 * j",
        ← q r"(b * d) * ((&2 * &k + &1) pow 2 - &1):int = &8 * u"] THEN
      CONV_TAC INT_RING))

  -- @@RETURN BEGIN
  return { RADEMACHER_PHI_CONG_8 }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- The level congruence for Rademacher's function: if a d == 1 (mod l c)     -/
/- then Phi for the lower row (l c,d) and Phi for the lower row (c,d)        -/
/- differ by an integer multiple of gcd(l - 1,12).                           -/
/- (dedekind_sums.ml 1574-1690)                                              -/
/- ------------------------------------------------------------------------- -/

structure Level where
  -- @@FIELDS
  RADEMACHER_PHI_LEVEL_CONGRUENCE : thm
  deriving Inhabited

@[nospecialize]
def setupLevel [HolBase] (D : DedekindSumsDeps) (BDSum : DSum) (BRademacherCong : RademacherCong) :
    ExceptT String IO Level := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, INTEGER_RULE, INT_ARITH_TAC, INT_RING, REAL_ARITH_TAC,
        REAL_FIELD, .. } := D
  let { EVEN_EXISTS, GCD, INT_OF_NUM_MUL, INT_OF_NUM_SUB, .. } := D.core1
  let { LT_MULT, MULT_CLAUSES, NOT_ODD, ODD_MULT, REAL_INV_0, REAL_MUL_RZERO,
        REAL_OF_NUM_EQ, REAL_OF_NUM_MUL, int_divides, int_eq, int_mul_th,
        int_of_num_th, int_sub_th, num_divides, real_div, .. } := D.core2
  let { DEDEKIND_SUM_0_RIGHT, .. } := BDSum
  let { RADEMACHER_PHI_CONG_3, RADEMACHER_PHI_CONG_4, .. } := BRademacherCong
  -- @@SCOPE END

  let RADEMACHER_PHI_LEVEL_CONGRUENCE ← do
    -- `let DIV_34_LEMMA = ... and DIV_3_LEMMA = ... and EVEN_INT_LEMMA = ...
    -- in`, left to right
    let DIV_34_LEMMA ← prove
     r"!k l1 x y y' m m':int.
        k divides l1 /\ k divides &12 /\
        x = l1 * y + &3 * m /\ x = l1 * y' + &4 * m'
        ==> k divides x"
     (← do
      pure (REPEAT GEN_TAC THEN REWRITE_TAC [int_divides] THEN
        DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q "p:int"))
          (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q "s:int")) STRIP_ASSUME_TAC)) THEN
        EXISTS_TAC (← q r"p * (&4 * y - &3 * y') + s * (m - m'):int") THEN
        REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING))
    let DIV_3_LEMMA ← prove
     r"!k t x y m:int.
        k divides (&2 * t + &1) /\ k divides &12 /\
        x = (&2 * t + &1) * y + &3 * m
        ==> k divides x"
     (← do
      pure (REPEAT GEN_TAC THEN REWRITE_TAC [int_divides] THEN
        DISCH_THEN (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q "p:int"))
          (CONJUNCTS_THEN2 (X_CHOOSE_TAC (← q "s:int")) ASSUME_TAC)) THEN
        EXISTS_TAC (← q r"p * y + (&3 * k * p pow 2 - s * (t pow 2 + t)) * m:int") THEN
        REPEAT (POP_ASSUM MP_TAC) THEN CONV_TAC INT_RING))
    let EVEN_INT_LEMMA ← prove
     r"!n. ~ODD n ==> ?t. &n:int = &2 * &t"
     (← do
      pure (GEN_TAC THEN REWRITE_TAC [NOT_ODD, EVEN_EXISTS] THEN STRIP_TAC THEN
        EXISTS_TAC (← q "m:num") THEN ASM_REWRITE_TAC [← GSYM INT_OF_NUM_MUL]))
    prove
     r"!l c a d:int.
        1 <= l /\ (a * d == &1) (mod &(l * c))
        ==> ?z. &12 * (real_of_int(a + d) * (&1 - &l) / (&12 * &(l * c)) +
                       dedekind_sum d c - dedekind_sum d (l * c)) =
                &(gcd(l - 1,12)) * real_of_int z"
     (← do
      pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
        ASM_CASES_TAC (← q r"c = 0") THENL
         [EXISTS_TAC (← q r"&0:int") THEN
          ASM_REWRITE_TAC [MULT_CLAUSES, REAL_MUL_RZERO, real_div, REAL_INV_0,
                           DEDEKIND_SUM_0_RIGHT, int_of_num_th] THEN
          REAL_ARITH_TAC,
          ALL_TAC] THEN
        SUBGOAL_THEN
         (← q r"0 < c /\ 0 < l * c /\ ~(&l:real = &0) /\ ~(&c:real = &0)")
        STRIP_ASSUME_TAC THENL
         [REWRITE_TAC [REAL_OF_NUM_EQ, LT_MULT] THEN ASM_ARITH_TAC, ALL_TAC] THEN
        FIRST_X_ASSUM (MP_TAC o MATCH_MP (← INTEGER_RULE
         (← q r"!n x y:int. (x == y) (mod n) ==> n divides (x - y)"))) THEN
        REWRITE_TAC [int_divides, ← GSYM INT_OF_NUM_MUL] THEN
        DISCH_THEN (X_CHOOSE_TAC (← q "e:int")) THEN
        SUBGOAL_THEN
         (← q r"a * d - (e * &l) * &c:int = &1 /\ a * d - e * &(l * c):int = &1")
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN REWRITE_TAC [← GSYM INT_OF_NUM_MUL] THEN
          POP_ASSUM MP_TAC THEN CONV_TAC INT_RING,
          ALL_TAC] THEN
        MP_TAC (← SPECL [← q r"l * c:num", ← q "a:int", ← q "e:int", ← q "d:int"]
          RADEMACHER_PHI_CONG_3) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "m3:int") (LABEL_TAC "m3")) THEN
        MP_TAC (← SPECL [← q "c:num", ← q "a:int", ← q r"e * &l:int", ← q "d:int"]
          RADEMACHER_PHI_CONG_3) THEN
        ASM_REWRITE_TAC [] THEN
        DISCH_THEN (X_CHOOSE_THEN (← q "m3':int") (LABEL_TAC "m3'")) THEN
        SUBGOAL_THEN
         (← q r"&12 * (real_of_int(a + d) * (&1 - &l) / (&12 * &(l * c)) +
                 dedekind_sum d c - dedekind_sum d (l * c)) =
          (real_of_int(a + d) / &(l * c) - &12 * dedekind_sum d (l * c)) -
          (real_of_int(a + d) / &c - &12 * dedekind_sum d c)")
        SUBST1_TAC THENL
         [REWRITE_TAC [← GSYM REAL_OF_NUM_MUL] THEN
          MAP_EVERY UNDISCH_TAC [← q r"~(&l:real = &0)", ← q r"~(&c:real = &0)"] THEN
          CONV_TAC REAL_FIELD,
          ALL_TAC] THEN
        USE_THEN "m3" SUBST1_TAC THEN USE_THEN "m3'" SUBST1_TAC THEN
        REWRITE_TAC [← GSYM int_sub_th, ← GSYM int_of_num_th, ← GSYM int_mul_th,
                     ← GSYM int_eq] THEN
        REWRITE_TAC [← GSYM int_divides] THEN
        SUBGOAL_THEN
         (← q r"&(gcd(l - 1,12)) divides (&l - &1:int) /\
          &(gcd(l - 1,12)) divides (&12:int)")
        STRIP_ASSUME_TAC THENL
         [ASM_SIMP_TAC [INT_OF_NUM_SUB, ← GSYM num_divides, GCD], ALL_TAC] THEN
        ASM_CASES_TAC (← q r"ODD l") THENL
         [MP_TAC (← SPECL [← q r"l * c:num", ← q "a:int", ← q "e:int", ← q "d:int"]
            RADEMACHER_PHI_CONG_4) THEN
          MP_TAC (← SPECL [← q "c:num", ← q "a:int", ← q r"e * &l:int", ← q "d:int"]
            RADEMACHER_PHI_CONG_4) THEN
          ASM_REWRITE_TAC [ODD_MULT, ← GSYM int_eq] THEN
          DISCH_THEN (X_CHOOSE_TAC (← q "m4':int")) THEN
          DISCH_THEN (X_CHOOSE_TAC (← q "m4:int")) THEN
          MATCH_MP_TAC DIV_34_LEMMA THEN EXISTS_TAC (← q r"&l - &1:int") THEN
          ASM_CASES_TAC (← q r"ODD c") THENL
           [MAP_EVERY EXISTS_TAC
             [← q r"(a + d) * &c - e * d * (&l * &c pow 2 + &1):int",
              ← q r"(a + d) * &c - e * d * (&l * &c pow 2 + &1) - &3 * &c:int",
              ← q r"m3 - m3':int", ← q r"m4 - m4':int"],
            MAP_EVERY EXISTS_TAC
             [← q r"(a + d) * &c - e * d * (&l * &c pow 2 + &1):int",
              ← q r"(a + d) * &c - e * d * (&l * &c pow 2 + &1) - &3 * d * &c:int",
              ← q r"m3 - m3':int", ← q r"m4 - m4':int"]] THEN
          ASM_REWRITE_TAC [] THEN
          REPEAT (FIRST_X_ASSUM (MP_TAC o check (is_eq o concl))) THEN
          ASM_REWRITE_TAC [← GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING,
          MATCH_MP_TAC DIV_3_LEMMA THEN
          X_CHOOSE_THEN (← q "s:num") (fun th => tactic_of do
            pure (EXISTS_TAC (← q r"&s - &1:int") THEN
              SUBGOAL_THEN (← q r"&2 * (&s - &1) + &1 = &l - &1:int") SUBST1_TAC THENL
               [REWRITE_TAC [th] THEN INT_ARITH_TAC, ALL_TAC]))
           (← MATCH_MP EVEN_INT_LEMMA (← ASSUME (← q r"~ODD l"))) THEN
          MAP_EVERY EXISTS_TAC
           [← q r"(a + d) * &c - e * d * (&l * &c pow 2 + &1):int",
            ← q r"m3 - m3':int"] THEN
          ASM_REWRITE_TAC [] THEN
          REWRITE_TAC [← GSYM INT_OF_NUM_MUL] THEN CONV_TAC INT_RING]))

  -- @@RETURN BEGIN
  return { RADEMACHER_PHI_LEVEL_CONGRUENCE }
  -- @@RETURN END

end HolLibrary.DedekindSums

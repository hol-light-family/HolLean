/- ========================================================================= -/
/- The Montgomery ladder on X coordinates, over integers modulo p.         -/
/- ========================================================================= -/
/- File: HolEC/XLadder.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `EC/xladder.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/integer.ml, Library/isum.ml, Library/binomial.ml, Library/products.ml, Library/multiplicative.ml, Library/primitive.ml, Library/frag.ml, Library/wo.ml, Library/card.ml, Library/grouptheory.ml, Library/ringtheory.ml, EC/misc.ml, EC/montgomery.ml, EC/xzprojective.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionEC.XLadder fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left, so in a proof the rules nearer the end are
  evaluated first.  Where one proof applies two or more rules that print or
  use counters (MESON, ARITH_RULE, INT_ARITH, TAUT, SET_RULE, ...) they are
  bound first, in OCaml's order.
-/

import HolLibrary.Iter
import HolLibrary.Prime
import HolLibrary.Pocklington
import HolLibrary.Integer
import HolLibrary.Isum
import HolLibrary.Binomial
import HolLibrary.Products
import HolLibrary.Multiplicative
import HolLibrary.Primitive
import HolLibrary.Frag
import HolLibrary.Wo
import HolLibrary.Card
import HolLibrary.GroupTheory
import HolLibrary.RingTheory
import HolEC.Misc
import HolEC.Montgomery
import HolEC.XZProjective

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolEC.XLadder

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES ARITH_EQ DIVIDES_MOD EQ_IMP FIELD_NONTRIVIAL FORALL_OPTION_THM
   FORALL_PAIR_THM GROUP_POW_1 GROUP_POW_ID GROUP_POW_MONTGOMERY_TORSION
   INTEGER_MOD_RING_CLAUSES INT_CONG_LMUL INT_CONG_REFL INT_CONG_RREM
   INT_CONG_TRANS INT_OF_NUM_CLAUSES INT_OF_NUM_EQ INT_OF_NUM_OF_INT INT_REM_EQ
   INT_REM_EQ_0 INT_REM_POS_EQ INT_REM_REM INVERSE_MOD_LMUL_EQ MOD_LT_EQ_LT
   MONTGOMERY_GROUP MONTGOMERY_XZDIFFADD_GROUP MONTGOMERY_XZDOUBLE_GROUP PAIR_EQ
   PRIME_COPRIME_EQ PRIME_IMP_NZ RIGHT_FORALL_IMP_THM RING_1 RING_DIV_1
   RING_LINV_UNIQUE RING_OF_INT RING_OF_INT_CLAUSES RING_OF_INT_EQ
   RING_OF_INT_EQ_0 RING_OF_INT_OF_NUM RING_OF_INT_REM RING_OF_NUM RING_OF_NUM_0
   RING_OF_NUM_EQ_0 RING_OF_NUM_MOD RING_OF_NUM_MUL group_pow montgomery_curve
   montgomery_xmap montgomery_xz montgomery_xzdiffadd montgomery_xzdouble num_WF
   num_congruent num_divides ring_div : thm)
  deriving Inhabited

/-- What xladder.ml uses from Session besides theorems. -/
structure XLadderDeps where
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
  PRIME_CONV : term → ExceptT String IO thm  -- pocklington.ml's PRIME_CONV
  PRIME_RULE : List String → term → ExceptT String IO thm  -- pocklington.ml's PRIME_RULE
  RING_RULE : term → ExceptT String IO thm  -- ringtheory.ml's RING_RULE
  INTEGRAL_DOMAIN_RULE : term → ExceptT String IO thm
  FIELD_TAC : tactic  -- ringtheory.ml's FIELD_TAC
  RING_CARRIER_TAC : tactic
  RING_TAC : tactic
  RING_PULL_DIV_TAC : tactic
  LET_TAC : tactic
  GROUP_RULE : term → ExceptT String IO thm  -- grouptheory.ml's GROUP_RULE
  basic_ss : List thm → IO (Except String HolCore.Simp.simpset)
  INTEGER_MOD_RING_RED_CONV : ioconv
  NUM_SUB_CONV : ioconv
  NUM_EQ_CONV : ioconv
  NUM_DIV_CONV : ioconv
  EXP_MOD_CONV : ioconv
  EXPAND_CASES_CONV : ioconv
  DIVIDES_CONV : ioconv  -- prime.ml's DIVIDES_CONV
  COPRIME_CONV : ioconv
  NOT_RING_CHAR_DIVIDES_TAC : tactic  -- misc.ml's NOT_RING_CHAR_DIVIDES_TAC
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
/- The Montgomery ladder on X coordinates, computing over integers modulo p  -/
/- the X coordinate of a multiple of a point over any field of char p: the   -/
/- ladder step and the ladder, the pure X coordinate function, correctness   -/
/- of the ladder, recovery of the affine X coordinate.  (xladder.ml 1-262)   -/
/- ------------------------------------------------------------------------- -/

structure XLadder where
  -- @@FIELDS
  montgomery_xladderstep : thm
  montgomery_xladder : thm
  montgomery_purex : thm
  MONTGOMERY_XLADDER : thm
  MONTGOMERY_PUREX_BOUND : thm
  MONTGOMERY_PUREX : thm
  deriving Inhabited

@[nospecialize]
def setupXLadder [HolBase] (D : XLadderDeps) :
    ExceptT String IO XLadder := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, FIELD_TAC,
        INT_REM_DOWN_CONV, LET_TAC, SET_RULE, define, let_CONV, .. } := D
  let { ADD_CLAUSES, ARITH_EQ, DIVIDES_MOD, EQ_IMP, FIELD_NONTRIVIAL,
        FORALL_OPTION_THM, FORALL_PAIR_THM, GROUP_POW_1, GROUP_POW_ID,
        GROUP_POW_MONTGOMERY_TORSION, INTEGER_MOD_RING_CLAUSES, INT_CONG_LMUL,
        INT_CONG_REFL, INT_CONG_RREM, INT_CONG_TRANS, INT_OF_NUM_CLAUSES,
        INT_OF_NUM_EQ, INT_OF_NUM_OF_INT, INT_REM_EQ, INT_REM_EQ_0, INT_REM_POS_EQ,
        INT_REM_REM, INVERSE_MOD_LMUL_EQ, MOD_LT_EQ_LT, MONTGOMERY_GROUP,
        MONTGOMERY_XZDIFFADD_GROUP, MONTGOMERY_XZDOUBLE_GROUP, PAIR_EQ,
        PRIME_COPRIME_EQ, PRIME_IMP_NZ, RIGHT_FORALL_IMP_THM, RING_1, RING_DIV_1,
        RING_LINV_UNIQUE, RING_OF_INT, RING_OF_INT_CLAUSES, RING_OF_INT_EQ,
        RING_OF_INT_EQ_0, RING_OF_INT_OF_NUM, RING_OF_INT_REM, RING_OF_NUM,
        RING_OF_NUM_0, RING_OF_NUM_EQ_0, RING_OF_NUM_MOD, RING_OF_NUM_MUL, group_pow,
        montgomery_curve, montgomery_xmap, montgomery_xz, montgomery_xzdiffadd,
        montgomery_xzdouble, num_WF, num_congruent, num_divides, ring_div, .. } := D.core1
  -- @@SCOPE END

  /- The ladder step and the ladder for a Montgomery curve C, which in the
     intended use has integer_mod_ring p as its field, the start values (1,0)
     being integers. The ladder for n from P = (X,Z) gives a pair of
     XZ-projective representations of n * P and (n + 1) * P; see the theorem
     MONTGOMERY_XLADDER below. This is used for x25519 and x448. -/

  let montgomery_xladderstep ← define
   r"montgomery_xladderstep C b P (P0,P1) =
        if b then (montgomery_xzdiffadd C P P1 P0,
                   montgomery_xzdouble C P1)
        else (montgomery_xzdouble C P0,
              montgomery_xzdiffadd C P P1 P0)"

  let montgomery_xladder ← define
   r"montgomery_xladder (C:int ring#int#int) n P =
    if n = 0 then ((&1,&0),P)
    else montgomery_xladderstep C (n MOD 2 = 1) P
          (montgomery_xladder C (n DIV 2) P)"

  /- The pure X coordinate function of the curve with coefficient a modulo p,
     i.e. the X coordinate of n times a point with X coordinate q (zero for
     the point at infinity), computed by the ladder over integer_mod_ring p.
     The "pure" means that n and q are not prenormalized, although q is in
     effect reduced modulo p. -/

  let montgomery_purex ← define
   r"montgomery_purex (p,a) (n,q) =
        if q MOD p = 0 then 0 else
        let (X,Z) =
          FST(montgomery_xladder (integer_mod_ring p,&a,&1) n (&q,&1)) in
        let x = num_of_int(X rem &p)
        and z = num_of_int(Z rem &p) in
        if z = 0 then 0 else
        (x * inverse_mod p z) MOD p"

  /- Correctness of the ladder over integers modulo p, giving the result over
     any field f of characteristic p via the canonical map, as ring_of_int f. -/

  let MONTGOMERY_XLADDER ← prove
   r"!p a (f:A ring) x y n.
        field f /\ ring_char f = p /\ ~(p = 2) /\ ~(p = 3) /\
        montgomery_nonsingular(f,ring_of_num f a,ring_of_num f 1) /\
        SOME(ring_of_num f x,y) IN
        group_carrier (montgomery_group(f,ring_of_num f a,ring_of_num f 1)) /\
        ~(ring_of_num f x = ring_0 f)
        ==> let (X,Z),(X',Z') =
                montgomery_xladder (integer_mod_ring p,&a,&1) n (&x,&1) in
            montgomery_xz f
             (group_pow (montgomery_group(f,ring_of_num f a,ring_of_num f 1))
                        (SOME(ring_of_num f x,y)) n)
             (ring_of_int f X,ring_of_int f Z) /\
            montgomery_xz f
             (group_pow (montgomery_group(f,ring_of_num f a,ring_of_num f 1))
                        (SOME(ring_of_num f x,y)) (n+1))
             (ring_of_int f X',ring_of_int f Z')"
   (← do
    -- right to left: the ARITH_RULEs from the last
    let a3 ← ARITH_RULE (← q r"2 * (m + 1) = (2 * m + 1) + 1")
    let a2 ← ARITH_RULE (← q r"n MOD 2 = b ==> b = 1 \/ b = 0")
    let a1 ← ARITH_RULE (← q r"n DIV 2 < n <=> ~(n = 0)")
    pure (REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_of_num f a:A", ← q r"ring_of_num f 1:A"]
      MONTGOMERY_GROUP) THEN
    ASM_REWRITE_TAC [RING_OF_NUM] THEN DISCH_TAC THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC [montgomery_xladder] THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC [group_pow, GROUP_POW_1, ADD_CLAUSES] THEN
      ASM_REWRITE_TAC [] THEN
      CONV_TAC let_CONV THEN REWRITE_TAC [montgomery_xz] THEN
      REWRITE_TAC [RING_OF_INT] THEN
      REWRITE_TAC [← GSYM RING_OF_INT_CLAUSES] THEN
      ASM_SIMP_TAC [FIELD_NONTRIVIAL, RING_DIV_1, RING_OF_INT] THEN
      REWRITE_TAC [RING_OF_INT_OF_NUM],
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n DIV 2"))] THEN
    ASM_REWRITE_TAC [a1] THEN
    ABBREV_TAC
     (← q r"P = montgomery_xladder (integer_mod_ring p,&a,&1) (n DIV 2) (&x,&1)") THEN
    POP_ASSUM MP_TAC THEN
    SPEC_TAC (← q r"P:(int#int)#(int#int)", ← q r"P:(int#int)#(int#int)") THEN
    REWRITE_TAC [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [← q r"Xn:int", ← q r"Zn:int", ← q r"Xm:int", ← q r"Zm:int"] THEN
    DISCH_THEN SUBST1_TAC THEN
    CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV let_CONV)) THEN
    ABBREV_TAC (← q r"m = n DIV 2") THEN
    ABBREV_TAC (← q r"b = n MOD 2") THEN
    SUBGOAL_THEN (← q r"n = 2 * m + b") SUBST_ALL_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m", "b"] THEN ARITH_TAC, STRIP_TAC] THEN
    SUBGOAL_THEN
     (← q r"montgomery_xz (f:A ring)
                    (SOME (ring_of_num f x,y)) (ring_of_num f x,ring_1 f)")
    ASSUME_TAC THENL
     [REWRITE_TAC [montgomery_xz] THEN
      ASM_SIMP_TAC [RING_DIV_1, RING_OF_NUM, RING_1, FIELD_NONTRIVIAL],
      ALL_TAC] THEN
    FIRST_X_ASSUM (DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP a2) THEN
    REWRITE_TAC [ARITH_EQ, montgomery_xladderstep] THEN
    LET_TAC THEN CONJ_TAC THENL
     [MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_of_num f a:A", ← q r"ring_of_num f 1:A",
                        ← q r"SOME(ring_of_num f x,y):(A#A)option", ← q r"m:num",
                        ← q r"(ring_of_num f x:A,ring_1 f)",
                        ← q r"ring_of_int f Xm:A,ring_of_int f Zm",
                        ← q r"ring_of_int f Xn:A,ring_of_int f Zn"]
          MONTGOMERY_XZDIFFADD_GROUP),
      MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_of_num f a:A", ← q r"ring_of_num f 1:A",
                        ← q r"SOME(ring_of_num f x,y):(A#A)option", ← q r"m + 1",
                        ← q r"ring_of_int f Xm:A,ring_of_int f Zm"]
          MONTGOMERY_XZDOUBLE_GROUP) THEN
      REWRITE_TAC [a3],
      MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_of_num f a:A", ← q r"ring_of_num f 1:A",
                        ← q r"SOME(ring_of_num f x,y):(A#A)option", ← q r"m:num",
                        ← q r"ring_of_int f Xn:A,ring_of_int f Zn"]
          MONTGOMERY_XZDOUBLE_GROUP) THEN
      REWRITE_TAC [ADD_CLAUSES],
      MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_of_num f a:A", ← q r"ring_of_num f 1:A",
                        ← q r"SOME(ring_of_num f x,y):(A#A)option", ← q r"m:num",
                        ← q r"(ring_of_num f x:A,ring_1 f)",
                        ← q r"ring_of_int f Xm:A,ring_of_int f Zm",
                        ← q r"ring_of_int f Xn:A,ring_of_int f Zn"]
          MONTGOMERY_XZDIFFADD_GROUP) THEN
      REWRITE_TAC [ADD_CLAUSES]] THEN
    ASM_REWRITE_TAC [] THEN
    ASM_SIMP_TAC [RING_OF_NUM, FIELD_NONTRIVIAL] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE I [PAIR_EQ]) THEN
    REWRITE_TAC [montgomery_xzdiffadd, montgomery_xzdouble] THEN
    REWRITE_TAC [PAIR_EQ] THEN
    DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC [RING_OF_INT_CLAUSES, ← GSYM RING_OF_INT_OF_NUM] THEN
    REWRITE_TAC [INTEGER_MOD_RING_CLAUSES, RING_OF_INT_EQ] THEN
    ASM_REWRITE_TAC [← GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
    ASM_REWRITE_TAC []))

  /- Recovery of the affine X coordinate, and the X coordinate function. -/

  let MONTGOMERY_PUREX_BOUND ← prove
   r"!p a n q. ~(p = 0) ==> montgomery_purex (p,a) (n,q) < p"
   (← do
    pure (REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [montgomery_purex] THEN
    LET_TAC THEN CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN
    REPEAT (COND_CASES_TAC THEN ASM_REWRITE_TAC []) THEN
    ASM_REWRITE_TAC [MOD_LT_EQ_LT] THEN ASM_ARITH_TAC))

  let MONTGOMERY_PUREX ← prove
   r"!p a (f:A ring) n q Q.
        prime p /\ ~(p = 2) /\ ~(p = 3) /\
        field f /\ ring_char f = p /\
        montgomery_nonsingular(f,ring_of_num f a,ring_of_num f 1) /\
        Q IN
        group_carrier(montgomery_group(f,ring_of_num f a,ring_of_num f 1)) /\
        montgomery_xmap f Q = ring_of_num f q
        ==> montgomery_xmap f
             (group_pow (montgomery_group(f,ring_of_num f a,ring_of_num f 1))
                        Q n) =
            ring_of_num f (montgomery_purex (p,a) (n,q))"
   (← do
    let s1 ← SET_RULE
     (← q r"(x:(A#A)option) IN montgomery_curve(C:A ring#A#A) <=>
        montgomery_curve C x")
    pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_of_num f a:A", ← q r"ring_of_num f 1:A"]
      MONTGOMERY_GROUP) THEN
    ASM_REWRITE_TAC [RING_OF_NUM] THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"~(p = 0)") ASSUME_TAC THENL
     [ASM_MESON_TAC [PRIME_IMP_NZ], ALL_TAC] THEN
    UNDISCH_TAC (← q r"montgomery_xmap f Q = ring_of_num (f:A ring) q") THEN
    UNDISCH_TAC (← q r"Q IN group_carrier
     (montgomery_group(f,ring_of_num f a,ring_of_num (f:A ring) 1))") THEN
    SPEC_TAC (← q r"Q:(A#A)option", ← q r"Q:(A#A)option") THEN
    REWRITE_TAC [FORALL_OPTION_THM] THEN CONJ_TAC THENL
     [DISCH_TAC THEN
      MP_TAC (← ISPEC
       (← q r"montgomery_group(f,ring_of_num f a,ring_of_num (f:A ring) 1)")
       (← GEN_ALL GROUP_POW_ID)) THEN
      ASM_REWRITE_TAC [] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
      REWRITE_TAC [montgomery_xmap] THEN DISCH_THEN (MP_TAC o SYM) THEN
      ASM_SIMP_TAC [RING_OF_NUM_EQ_0, DIVIDES_MOD, RING_OF_NUM_0,
                    montgomery_purex],
      ALL_TAC] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [← q r"x:A", ← q r"y:A"] THEN
    REWRITE_TAC [montgomery_xmap] THEN DISCH_TAC THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    ASM_CASES_TAC (← q r"ring_of_num f q:A = ring_0 f") THENL
     [SUBGOAL_THEN (← q r"y:A = ring_0 f") ASSUME_TAC THENL
       [UNDISCH_TAC
         (← q r"SOME(ring_of_num f q:A,y) IN
          group_carrier(montgomery_group(f,ring_of_num f a,ring_of_num f 1))")
        THEN
        ASM_REWRITE_TAC [] THEN
        REWRITE_TAC [s1] THEN
        REWRITE_TAC [montgomery_curve] THEN
        REPEAT (FIRST_X_ASSUM (fun th => tactic_of do
          let c ← q r"field(f:A ring)"
          if concl th == c then throw "check"
          pure ALL_TAC)) THEN
        FIELD_TAC,
        ALL_TAC] THEN
      ASM_REWRITE_TAC [] THEN
      MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_of_num f a:A", ← q r"ring_of_num f 1:A",
                        ← q r"NONE:(A#A)option", ← q r"n:num"]
          GROUP_POW_MONTGOMERY_TORSION) THEN
      ASM_REWRITE_TAC [RING_OF_NUM] THEN DISCH_THEN SUBST1_TAC THEN
      FIRST_X_ASSUM (fun th => tactic_of do
        let c ← q r"ring_of_num f q = ring_0 (f:A ring)"
        if !(concl th == c) then throw "check"
        pure ((MP_TAC o GEN_REWRITE_RULE I [RING_OF_NUM_EQ_0]) th)) THEN
      ASM_SIMP_TAC [DIVIDES_MOD, montgomery_purex, RING_OF_NUM_0] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC [montgomery_xmap],
      ALL_TAC] THEN
    FIRST_X_ASSUM (fun th => tactic_of do
      let c ← q r"~(ring_of_num f q = ring_0 (f:A ring))"
      if !(concl th == c) then throw "check"
      pure ((MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING_OF_NUM_EQ_0]) th)) THEN
    ASM_SIMP_TAC [DIVIDES_MOD, montgomery_purex, RING_OF_NUM_0] THEN
    DISCH_TAC THEN
    MP_TAC (← ISPECL [← q r"p:num", ← q r"a:num", ← q r"f:A ring", ← q r"q:num",
                      ← q r"y:A", ← q r"n:num"]
          MONTGOMERY_XLADDER) THEN
    ASM_REWRITE_TAC [RING_OF_NUM_EQ_0, DIVIDES_MOD, RING_OF_NUM_0] THEN
    ABBREV_TAC
     (← q r"P = montgomery_xladder (integer_mod_ring p,&a,&1) n (&q,&1)") THEN
    POP_ASSUM MP_TAC THEN
    SPEC_TAC (← q r"P:(int#int)#(int#int)", ← q r"P:(int#int)#(int#int)") THEN
    REWRITE_TAC [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [← q r"Xn:int", ← q r"Zn:int", ← q r"Xm:int", ← q r"Zm:int"] THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN
    DISCH_THEN (MP_TAC o CONJUNCT1) THEN
    SPEC_TAC (← q r"group_pow (montgomery_group(f,ring_of_num f a,ring_of_num f 1))
                        (SOME (ring_of_num f q,y:A)) n",
              ← q r"Q:(A#A)option") THEN
    REWRITE_TAC [FORALL_OPTION_THM, FORALL_PAIR_THM] THEN
    REWRITE_TAC [montgomery_xz, montgomery_xmap] THEN
    SUBGOAL_THEN
     (← q r"&(num_of_int(Xn rem &p)) = Xn rem &p /\
      &(num_of_int(Zn rem &p)) = Zn rem &p")
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
      ASM_SIMP_TAC [INT_REM_POS_EQ, INT_OF_NUM_EQ],
      ALL_TAC] THEN
    ASM_REWRITE_TAC [← GSYM INT_OF_NUM_EQ] THEN
    ASM_SIMP_TAC [RING_OF_INT_EQ_0, ← GSYM INT_REM_EQ_0, RING_OF_NUM_0] THEN
    GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
    MP_TAC (← ISPEC (← q r"f:A ring") RING_OF_NUM_MOD) THEN ASM_SIMP_TAC [] THEN
    DISCH_THEN (K ALL_TAC : thm → tactic) THEN REWRITE_TAC [ring_div, RING_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC [← GSYM RING_OF_INT_OF_NUM] THEN
    MP_TAC (← ISPEC (← q r"f:A ring") RING_OF_INT_REM) THEN ASM_SIMP_TAC [] THEN
    DISCH_THEN (K ALL_TAC : thm → tactic) THEN AP_TERM_TAC THEN
    MATCH_MP_TAC RING_LINV_UNIQUE THEN
    REWRITE_TAC [← GSYM RING_OF_INT_OF_NUM, RING_OF_INT] THEN
    ASM_REWRITE_TAC [RING_OF_INT_CLAUSES, RING_OF_INT_EQ] THEN
    MATCH_MP_TAC INT_CONG_TRANS THEN
    EXISTS_TAC
     (← q r"&(inverse_mod p (num_of_int (Zn rem &p))) *
      &(num_of_int (Zn rem &p)):int") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INT_CONG_LMUL THEN
      ASM_REWRITE_TAC [INT_CONG_RREM, INT_CONG_REFL],
      REWRITE_TAC [INT_OF_NUM_CLAUSES, ← GSYM num_congruent] THEN
      REWRITE_TAC [INVERSE_MOD_LMUL_EQ]] THEN
    ASM_SIMP_TAC [PRIME_COPRIME_EQ] THEN
    ASM_REWRITE_TAC [num_divides, ← GSYM INT_REM_EQ_0, INT_REM_REM]))

  -- @@RETURN BEGIN
  return { montgomery_xladderstep, montgomery_xladder, montgomery_purex,
           MONTGOMERY_XLADDER, MONTGOMERY_PUREX_BOUND, MONTGOMERY_PUREX }
  -- @@RETURN END

end HolEC.XLadder

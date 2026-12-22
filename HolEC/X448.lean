/- ========================================================================= -/
/- The x448 function, and curve448 over extensions of the prime field.     -/
/- ========================================================================= -/
/- File: HolEC/X448.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `EC/x448.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/integer.ml, Library/isum.ml, Library/binomial.ml, Library/products.ml, Library/multiplicative.ml, Library/primitive.ml, Library/frag.ml, Library/wo.ml, Library/card.ml, Library/grouptheory.ml, Library/ringtheory.ml, EC/misc.ml, EC/montgomery.ml, EC/excluderoots.ml, EC/computegroup.ml, EC/curve448.ml, EC/xzprojective.ml, EC/quadext.ml, EC/xladder.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionEC.X448 fills them).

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
import HolEC.ExcludeRoots
import HolEC.ComputeGroup
import HolEC.Curve448
import HolEC.XZProjective
import HolEC.QuadExt
import HolEC.XLadder

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolEC.X448

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES ARITH_EQ ARITH_EVEN ARITH_LE ARITH_LT A_448 COND_SWAP CONG
   CONG_SQUARE_1_PRIME_POWER CONTRAPOS_THM COPRIME_SYM CURVE448_GROUP C_448
   DIVIDES_ONE DIVIDES_REFL EQ_MULT_LCANCEL EULER_CRITERION EVEN
   EXISTS_OPTION_THM EXISTS_OR_THM EXISTS_PAIR_THM EXP_1 EXP_2 EXP_EXP
   FERMAT_LITTLE_PRIME FIELD_CHAR_NOT2 FIELD_IMP_INTEGRAL_DOMAIN
   FIELD_INTEGER_MOD_RING FIELD_QUADRATIC_EXTENSION FORALL_IN_GSPEC
   FORALL_OPTION_THM FORALL_PAIR_THM GENERATOR_IN_GROUP_CARRIER_CURVE448
   GROUP_ELEMENT_ORDER_CURVE448_C448 GROUP_POW GROUP_POW_2
   GROUP_POW_ELEMENT_ORDER GROUP_POW_EQ_ID GROUP_POW_ID
   GROUP_POW_MONTGOMERY_TORSION GROUP_POW_POW IMP_CONJ IN INTEGER_MOD_RING_CHAR
   INTEGER_MOD_RING_CLAUSES INTEGER_MOD_RING_OF_NUM INTEGER_MOD_RING_ROOT_EXISTS
   INTEGRAL_DOMAIN_CHAR INT_CONG INT_LT_REM_EQ INT_OF_NUM_CLAUSES INT_OF_NUM_EQ
   INT_OF_NUM_REM INT_POS INT_REM_POS_EQ INVERSE_MOD_RMUL_EQ IN_CROSS IN_INSERT
   IN_INTEGER_MOD_RING_CARRIER LEFT_IMP_EXISTS_THM LET_DEF LET_END_DEF MOD_0
   MOD_LT MOD_MOD_EXP_MIN MOD_MULT_ADD MOD_MULT_MOD2 MONTGOMERY_GROUP
   MONTGOMERY_NONSINGULAR_CURVE448 MONTGOMERY_PUREX MONTGOMERY_PUREX_BOUND
   MONTGOMERY_XLADDER MONTGOMERY_XMAP_EQ_0 MULT_CLAUSES MULT_EXP MULT_SYM
   NOT_EXISTS_THM NOT_IMP NOT_IN_EMPTY PAIR_EQ PRIME_1 PRIME_COPRIME_EQ
   PRIME_DIVEXP_EQ PRIME_DIVPROD_EQ PRIME_P448 QUADRATIC_EXTENSION
   RIGHT_FORALL_IMP_THM RING_CHAR_QUADRATIC_EXTENSION RING_MUL_LID
   RING_OF_INT_CLAUSES RING_OF_INT_EQ RING_OF_INT_EQ_0 RING_OF_INT_NEG
   RING_OF_INT_OF_NUM RING_OF_NUM RING_OF_NUM_0 RING_OF_NUM_1 RING_OF_NUM_EQ
   RING_OF_NUM_EXP RING_OF_NUM_MOD RING_OF_NUM_QUADRATIC_EXTENSION RING_POW
   RING_POW_2 SELECT_UNIQUE SUB_0 curve448 curve448_group divides group_pow
   montgomery_add montgomery_curve montgomery_nonsingular montgomery_purex
   montgomery_xladder montgomery_xladderstep montgomery_xmap n_448 num_WF
   num_congruent num_divides option_DISTINCT option_INJ p_448 : thm)
  deriving Inhabited

/-- What x448.ml uses from Session besides theorems. -/
structure X448Deps where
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
  EXCLUDE_MODULAR_CUBIC_ROOTS_TAC : thm → List thm → ExceptT String IO tactic  -- excluderoots.ml's EXCLUDE_MODULAR_CUBIC_ROOTS_TAC
  add_curve : thm → IO Unit  -- computegroup.ml's add_curve
  add_curvezero : thm → IO Unit
  add_curveneg : thm → IO Unit
  add_curveadd : thm → IO Unit
  add_ecgroup : List thm → thm → ExceptT String IO Unit
  ECGROUP_CARRIER_CONV : ioconv
  ECGROUP_ID_CONV : ioconv
  ECGROUP_INV_CONV : ioconv
  ECGROUP_MUL_CONV : ioconv
  ECGROUP_POW_CONV : ioconv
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
/- The generalization of curve448 to any field, nonsingularity (in          -/
/- particular over extensions of the curve448 prime field), a substitute    -/
/- for strong nonsingularity for an X coordinate in the prime subfield, and -/
/- the curve group over the general field.  (x448.ml 1-153)                 -/
/- ------------------------------------------------------------------------- -/

structure X448Curve where
  -- @@FIELDS
  curve448x : thm
  curve448x_curve448 : thm
  MONTGOMERY_NONSINGULAR_CURVE448X_GEN : thm
  MONTGOMERY_NONSINGULAR_CURVE448X : thm
  SPECIALLY_NONSINGULAR_CURVE448X : thm
  curve448x_group : thm
  CURVE448X_CURVE448_GROUP : thm
  CURVE448X_GROUP_GEN : thm
  CURVE448X_GROUP : thm
  GROUP_POW_CURVE448X_TORSION : thm
  deriving Inhabited

@[nospecialize]
def setupX448Curve [HolBase] (D : X448Deps) :
    ExceptT String IO X448Curve := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, DIVIDES_CONV, EXP_MOD_CONV, FIELD_TAC, INDUCT_TAC,
        INTEGER_MOD_RING_RED_CONV, INTEGRAL_DOMAIN_RULE, INT_REDUCE_CONV, MESON,
        NUM_DIV_CONV, NUM_EQ_CONV, NUM_REDUCE_CONV, NUM_SUB_CONV, TAUT, define, .. } := D
  let { ARITH_EQ, A_448, COND_SWAP, CONG, CONTRAPOS_THM, DIVIDES_ONE, EULER_CRITERION,
        EVEN, FIELD_IMP_INTEGRAL_DOMAIN, INTEGRAL_DOMAIN_CHAR, INT_CONG,
        INT_OF_NUM_CLAUSES, MONTGOMERY_GROUP, PAIR_EQ, PRIME_1, PRIME_DIVEXP_EQ,
        PRIME_DIVPROD_EQ, PRIME_P448, RIGHT_FORALL_IMP_THM, RING_OF_INT_CLAUSES,
        RING_OF_INT_EQ, RING_OF_INT_EQ_0, RING_OF_INT_NEG, RING_OF_INT_OF_NUM,
        RING_OF_NUM, RING_OF_NUM_1, curve448, curve448_group, group_pow,
        montgomery_add, montgomery_curve, montgomery_nonsingular, num_congruent,
        num_divides, p_448, .. } := D.core1
  -- @@SCOPE END

  /- The generalization of curve448 to any field. -/

  let curve448x ← define
   r"curve448x (f:A ring) = (f,ring_of_num f A_448,ring_of_num f 1)"

  let curve448x_curve448 ← prove
   r"curve448x (integer_mod_ring p_448) = curve448"
   (← do
    pure (REWRITE_TAC [curve448, curve448x, PAIR_EQ, p_448, A_448] THEN
    CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC []))

  /- Nonsingularity, in particular over extensions of curve448 prime field. -/

  let MONTGOMERY_NONSINGULAR_CURVE448X_GEN ← prove
   r"!f:A ring.
        field f /\
        ~(ring_char f divides 1527363642)
        ==> montgomery_nonsingular(curve448x f)"
   (← do
    -- right to left: the three ARITH_RULEs from the last, the MESON, then
    -- the INTEGRAL_DOMAIN_RULE (`CONV_TAC TAUT` runs later, as a conversion)
    let a45 ← ARITH_RULE (← q r"156328 = 2 EXP 3 * 19541")
    let a44 ← ARITH_RULE (← q r"156324 = 2 EXP 2 * 3 * 7 * 1861")
    let a43 ← ARITH_RULE (← q r"1527363642 = 2 * 3 * 7 * 1861 * 19541")
    let m42 ← MESON [PRIME_1] (← q r"prime p ==> ~(p = 1)")
    let i30 ← INTEGRAL_DOMAIN_RULE
     (← q r"ring_pow f x 2 = ring_of_num f 4 <=>
      x = ring_of_num f 2 \/ x = ring_neg f (ring_of_num f 2)")
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [montgomery_nonsingular, curve448x] THEN
    ASM_SIMP_TAC [FIELD_IMP_INTEGRAL_DOMAIN, RING_OF_NUM, i30] THEN
    REWRITE_TAC [← GSYM RING_OF_INT_NEG, ← GSYM RING_OF_INT_OF_NUM] THEN
    REWRITE_TAC [RING_OF_INT_EQ, RING_OF_INT_EQ_0] THEN REWRITE_TAC [INT_CONG] THEN
    REWRITE_TAC [A_448] THEN CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC [← GSYM num_divides, DIVIDES_ONE] THEN POP_ASSUM MP_TAC THEN
    POP_ASSUM (MP_TAC o MATCH_MP INTEGRAL_DOMAIN_CHAR o
          MATCH_MP FIELD_IMP_INTEGRAL_DOMAIN) THEN
    SPEC_TAC (← q r"ring_char (f:A ring)", ← q r"p:num") THEN GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [ARITH_EQ] THEN
    CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC [] THEN
    ASM_SIMP_TAC [m42] THEN
    REWRITE_TAC [a43,
                 a44,
                 a45] THEN
    ASM_SIMP_TAC [PRIME_DIVPROD_EQ, PRIME_DIVEXP_EQ] THEN
    CONV_TAC (ONCE_DEPTH_CONV NUM_EQ_CONV) THEN CONV_TAC (fun t => (TAUT t).run)))

  let MONTGOMERY_NONSINGULAR_CURVE448X ← prove
   r"!f:A ring.
        field f /\ ring_char f = p_448
        ==> montgomery_nonsingular(curve448x f)"
   (← do
    pure (REPEAT STRIP_TAC THEN
    MATCH_MP_TAC MONTGOMERY_NONSINGULAR_CURVE448X_GEN THEN
    ASM_REWRITE_TAC [p_448] THEN
    CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC []))

  /- We don't have strong nonsingularity in general but we do have this
     analogous property for an X coordinate belonging to the prime (sub)field. -/

  let SPECIALLY_NONSINGULAR_CURVE448X ← prove
   r"!f X y:A.
        field f /\ ring_char f = p_448 /\
        montgomery_curve (curve448x f) (SOME(ring_of_num f X,y))
        ==> (y = ring_0 f <=> ring_of_num f X = ring_0 f)"
   (← do
    -- `let lemma = prove ... in` first, then the main tactic's MESON
    let lemma ← prove
     r"!f:A ring.
            field f /\
            A IN ring_carrier f /\
            x IN ring_carrier f /\
            y IN ring_carrier f /\
            ~(ring_pow f (ring_add f (ring_mul f (ring_of_num f 2) x) A) 2 =
              ring_sub f (ring_pow f A 2) (ring_of_num f 4))
            ==> ring_mul f (ring_1 f) (ring_pow f y 2) =
                ring_add f (ring_pow f x 3)
                (ring_add f (ring_mul f A (ring_pow f x 2)) x)
            ==> (y = ring_0 f <=> x = ring_0 f)"
     (← do
      pure FIELD_TAC)
    let m89 ← MESON []
     (← q r"(z EXP 2 == a) (mod p) ==> ?x:num. (x EXP 2 == a) (mod p)")
    pure (REPEAT GEN_TAC THEN
    REWRITE_TAC [montgomery_curve, curve448x, RING_OF_NUM_1] THEN
    REPEAT (DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    MATCH_MP_TAC lemma THEN ASM_REWRITE_TAC [RING_OF_NUM] THEN
    REWRITE_TAC [← GSYM RING_OF_INT_OF_NUM, RING_OF_INT_CLAUSES] THEN
    ASM_REWRITE_TAC [RING_OF_INT_EQ, A_448, p_448] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REWRITE_TAC [← GSYM num_congruent, INT_OF_NUM_CLAUSES] THEN
    DISCH_THEN (MP_TAC o MATCH_MP m89) THEN
    SIMP_TAC [EULER_CRITERION, ← REWRITE_RULE [p_448] PRIME_P448] THEN
    CONV_TAC (DEPTH_CONV
     (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
    REWRITE_TAC [CONG] THEN CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV))

  /- Definition of the curve group over the general field. -/

  let curve448x_group ← define
   r"curve448x_group (f:A ring) = montgomery_group(curve448x f)"

  let CURVE448X_CURVE448_GROUP ← prove
   r"curve448x_group (integer_mod_ring p_448) = curve448_group"
   (← do
    pure (REWRITE_TAC [curve448_group, curve448x_group, curve448x] THEN
    REWRITE_TAC [p_448, A_448] THEN
    CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC []))

  let CURVE448X_GROUP_GEN ← prove
   r"!f:A ring.
        field f /\ ~(ring_char f divides 1527363642)
        ==> group_carrier (curve448x_group f) =
              montgomery_curve (curve448x f) /\
            group_id (curve448x_group f) =
              NONE /\
            group_inv (curve448x_group f) =
              montgomery_neg (curve448x f) /\
            group_mul (curve448x_group f) =
              montgomery_add (curve448x f)"
   (← do
    pure (GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC [curve448x_group, curve448x] THEN
    MATCH_MP_TAC MONTGOMERY_GROUP THEN ASM_REWRITE_TAC [RING_OF_NUM] THEN
    REWRITE_TAC [← GSYM curve448x] THEN
    ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE448X_GEN] THEN
    POP_ASSUM MP_TAC THEN SIMP_TAC [CONTRAPOS_THM] THEN
    CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC []))

  let CURVE448X_GROUP ← prove
   r"!f:A ring.
        field f /\ ring_char f = p_448
        ==> group_carrier (curve448x_group f) =
              montgomery_curve (curve448x f) /\
            group_id (curve448x_group f) =
              NONE /\
            group_inv (curve448x_group f) =
              montgomery_neg (curve448x f) /\
            group_mul (curve448x_group f) =
              montgomery_add (curve448x f)"
   (← do
    pure (GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC CURVE448X_GROUP_GEN THEN
    ASM_REWRITE_TAC [p_448] THEN
    CONV_TAC (DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC []))

  let GROUP_POW_CURVE448X_TORSION ← prove
   r"!(f:A ring) n.
        field f /\ ring_char f = p_448
        ==> group_pow (curve448x_group f) (SOME(ring_0 f,ring_0 f)) n =
            if EVEN n then NONE else SOME(ring_0 f,ring_0 f)"
   (← do
    pure (REWRITE_TAC [RIGHT_FORALL_IMP_THM] THEN GEN_TAC THEN DISCH_TAC THEN
    INDUCT_TAC THEN
    ASM_SIMP_TAC [group_pow, EVEN, CURVE448X_GROUP, COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [montgomery_add, curve448x]))

  -- @@RETURN BEGIN
  return { curve448x, curve448x_curve448, MONTGOMERY_NONSINGULAR_CURVE448X_GEN,
           MONTGOMERY_NONSINGULAR_CURVE448X, SPECIALLY_NONSINGULAR_CURVE448X,
           curve448x_group, CURVE448X_CURVE448_GROUP, CURVE448X_GROUP_GEN,
           CURVE448X_GROUP, GROUP_POW_CURVE448X_TORSION }
  -- @@RETURN END



/- ------------------------------------------------------------------------- -/
/- Construction of a quadratic extension (Z/p_448)/sqrt(7), so that every    -/
/- element of the prime field Z/p_448 becomes a square (7 is the least       -/
/- nonsquare modulo p_448). This is a field of characteristic p_448 where    -/
/- all u-coordinates in the prime field, including those of points of the    -/
/- quadratic twist of curve448, are u-coordinates of points on curve448.     -/
/- (x448.ml 155-235)                                                         -/
/- ------------------------------------------------------------------------- -/

structure X448Quadratic where
  -- @@FIELDS
  sqintmod448_field : thm
  FIELD_SQINTMOD448_FIELD : thm
  RING_CHAR_SQINTMOD448_FIELD : thm
  SQUARE_ROOTS_SQINTMOD448_FIELD : thm
  deriving Inhabited

@[nospecialize]
def setupX448Quadratic [HolBase] (D : X448Deps) :
    ExceptT String IO X448Quadratic := do
  -- @@SCOPE BEGIN
  let { ARITH_TAC, COPRIME_CONV, DIVIDES_CONV, EXP_MOD_CONV, INT_ARITH,
        INT_REM_DOWN_CONV, MESON, NUMBER_RULE, NUM_DIV_CONV, NUM_REDUCE_CONV,
        NUM_SUB_CONV, TAUT, new_definition, .. } := D
  let { ADD_CLAUSES, ARITH_EQ, ARITH_LE, ARITH_LT, CONG, CONG_SQUARE_1_PRIME_POWER,
        COPRIME_SYM, EULER_CRITERION, EXISTS_OR_THM, EXISTS_PAIR_THM, EXP_1, EXP_2,
        EXP_EXP, FERMAT_LITTLE_PRIME, FIELD_INTEGER_MOD_RING,
        FIELD_QUADRATIC_EXTENSION, INTEGER_MOD_RING_CHAR, INTEGER_MOD_RING_CLAUSES,
        INTEGER_MOD_RING_ROOT_EXISTS, INT_LT_REM_EQ, INT_OF_NUM_CLAUSES,
        INT_OF_NUM_REM, INT_POS, INT_REM_POS_EQ, INVERSE_MOD_RMUL_EQ, IN_CROSS,
        IN_INTEGER_MOD_RING_CARRIER, MOD_0, MOD_LT, MOD_MULT_MOD2, MULT_CLAUSES,
        MULT_EXP, NOT_EXISTS_THM, NOT_IMP, PAIR_EQ, PRIME_COPRIME_EQ, PRIME_DIVPROD_EQ,
        PRIME_P448, QUADRATIC_EXTENSION, RING_CHAR_QUADRATIC_EXTENSION,
        RING_OF_NUM_QUADRATIC_EXTENSION, RING_POW_2, p_448, .. } := D.core1
  -- @@SCOPE END

  let sqintmod448_field ← new_definition
   r"sqintmod448_field = quadratic_extension (integer_mod_ring p_448) 7"

  let FIELD_SQINTMOD448_FIELD ← prove
   r"field sqintmod448_field"
   (← do
    let t1 ← TAUT (← q r"p ==> ~q <=> ~(p /\ q)")
    pure (REWRITE_TAC [sqintmod448_field] THEN MATCH_MP_TAC FIELD_QUADRATIC_EXTENSION THEN
    REWRITE_TAC [t1, ← GSYM NOT_EXISTS_THM] THEN
    REWRITE_TAC [INTEGER_MOD_RING_ROOT_EXISTS] THEN
    REWRITE_TAC [← liftExcept (el 9 (CONJUNCTS INTEGER_MOD_RING_CLAUSES))] THEN
    REWRITE_TAC [INT_OF_NUM_REM, INTEGER_MOD_RING_ROOT_EXISTS] THEN
    SIMP_TAC [FIELD_INTEGER_MOD_RING, PRIME_P448, EULER_CRITERION] THEN
    DISCH_THEN (MP_TAC o CONJUNCT2) THEN
    SIMP_TAC [p_448, MOD_LT, ARITH_LE, ARITH_LT] THEN
    CONV_TAC (DEPTH_CONV
     (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
    REWRITE_TAC [CONG] THEN CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV))

  let RING_CHAR_SQINTMOD448_FIELD ← prove
   r"ring_char sqintmod448_field = p_448"
   (← do
    pure (REWRITE_TAC [sqintmod448_field, RING_CHAR_QUADRATIC_EXTENSION] THEN
    REWRITE_TAC [INTEGER_MOD_RING_CHAR]))

  let SQUARE_ROOTS_SQINTMOD448_FIELD ← prove
   r"!n. ?x. x IN ring_carrier sqintmod448_field /\
           ring_pow sqintmod448_field x 2 = ring_of_num sqintmod448_field n"
   (← do
    -- `let lemma = prove ... in` first (with its TAUT); then the main
    -- tactic, right to left: NUMBER_RULE, the INT_ARITHs, MESON, TAUT
    let lemma ← prove
     r"!a. ?x. (x EXP 2 == a) (mod p_448) \/ (x EXP 2 == 7 * a) (mod p_448)"
     (← do
      let t1 ← TAUT (← q r"(q ==> q') ==> p \/ q ==> p \/ r \/ q'")
      pure (SIMP_TAC [EXISTS_OR_THM, EULER_CRITERION,
                      PRIME_P448, PRIME_DIVPROD_EQ] THEN
      GEN_TAC THEN
      MP_TAC (← SPECL [← q r"p_448", ← q r"1", ← q r"a EXP ((p_448 - 1) DIV 2)"]
        CONG_SQUARE_1_PRIME_POWER) THEN
      MP_TAC (← ONCE_REWRITE_RULE [COPRIME_SYM]
       (← SPECL [← q r"a:num", ← q r"p_448"] FERMAT_LITTLE_PRIME)) THEN
      MP_TAC (← SPECL [← q r"p_448", ← q r"a:num"] PRIME_COPRIME_EQ) THEN
      REWRITE_TAC [PRIME_P448] THEN
      ASM_CASES_TAC (← q r"p_448 divides a") THEN ASM_REWRITE_TAC [] THEN
      DISCH_TAC THEN ASM_REWRITE_TAC [EXP_1, EXP_EXP] THEN DISCH_TAC THEN
      ANTS_TAC THENL [REWRITE_TAC [p_448, ARITH_EQ], ALL_TAC] THEN
      SUBGOAL_THEN (← q r"(p_448 - 1) DIV 2 * 2 = p_448 - 1") SUBST1_TAC THENL
       [REWRITE_TAC [p_448] THEN ARITH_TAC, ASM_REWRITE_TAC []] THEN
      MATCH_MP_TAC t1 THEN
      REWRITE_TAC [MULT_EXP, CONG] THEN ONCE_REWRITE_TAC [← GSYM MOD_MULT_MOD2] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [p_448] THEN
      CONV_TAC (DEPTH_CONV
       (NUM_SUB_CONV ORELSEC NUM_DIV_CONV ORELSEC DIVIDES_CONV)) THEN
      CONV_TAC (ONCE_DEPTH_CONV EXP_MOD_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV))
    let n323 ← ExceptT.mk (NUMBER_RULE
     (← q r"(m EXP 2 == t * n) (mod p) /\ (t * i == 1) (mod p)
      ==> (t * (m * i) EXP 2 == n) (mod p)"))
    let i314 ← INT_ARITH (← q r"&p:int = &0 \/ &0:int < &p")
    let i313 ← INT_ARITH (← q r"~(&p:int < &0)")
    let m310 ← MESON []
     (← q r"!p. (?x y. P (&x rem p) (&y rem p)) ==> (?x y. P x y)")
    let t305 ← TAUT (← q r"p /\ q <=> ~(p ==> ~q)")
    pure (GEN_TAC THEN ONCE_REWRITE_TAC [t305] THEN
    SIMP_TAC [RING_POW_2] THEN REWRITE_TAC [NOT_IMP] THEN
    REWRITE_TAC [sqintmod448_field, QUADRATIC_EXTENSION] THEN
    REWRITE_TAC [RING_OF_NUM_QUADRATIC_EXTENSION, EXISTS_PAIR_THM, IN_CROSS] THEN
    REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER, INTEGER_MOD_RING_CLAUSES] THEN
    MATCH_MP_TAC m310 THEN
    EXISTS_TAC (← q r"&p_448:int") THEN REWRITE_TAC [INT_LT_REM_EQ, PAIR_EQ] THEN
    SIMP_TAC [i313, INT_POS, INT_REM_POS_EQ] THEN
    REWRITE_TAC [i314] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC [INT_OF_NUM_CLAUSES, INT_OF_NUM_REM] THEN
    MP_TAC (← SPEC (← q r"n:num") lemma) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"m:num") STRIP_ASSUME_TAC) THENL
     [MAP_EVERY EXISTS_TAC [← q r"m:num", ← q r"0"],
      MAP_EVERY EXISTS_TAC [← q r"0", ← q r"m * inverse_mod p_448 7"]] THEN
    REWRITE_TAC [ADD_CLAUSES, MULT_CLAUSES, MOD_0] THEN
    ASM_REWRITE_TAC [← GSYM EXP_2, ← GSYM CONG] THEN
    MATCH_MP_TAC n323 THEN
    ASM_REWRITE_TAC [INVERSE_MOD_RMUL_EQ] THEN
    REWRITE_TAC [p_448] THEN CONV_TAC COPRIME_CONV))

  -- @@RETURN BEGIN
  return { sqintmod448_field, FIELD_SQINTMOD448_FIELD, RING_CHAR_SQINTMOD448_FIELD,
           SQUARE_ROOTS_SQINTMOD448_FIELD }
  -- @@RETURN END



/- ------------------------------------------------------------------------- -/
/- An explicitly computational definition of the pure x448 function as       -/
/- "purex448_def" and then an equivalent "purex448" giving it as a function  -/
/- of the u (or x) coordinate alone, the analog for curve448 of Bernstein's  -/
/- Theorem 2.1 for curve25519 in the curve25519 paper. The "pure" means it   -/
/- does not prenormalize n and q, although it does automatically/implicitly  -/
/- reduce the q input modulo p_448.  (x448.ml 237-404)                       -/
/- ------------------------------------------------------------------------- -/

structure X448Pure where
  -- @@FIELDS
  x448_ladderstep : thm
  x448_ladder : thm
  purex448_def : thm
  X448_LADDERSTEP_MONTGOMERY : thm
  X448_LADDER_MONTGOMERY : thm
  PUREX448_MONTGOMERY : thm
  PUREX448_LADDER : thm
  PUREX448_BOUND : thm
  PUREX448 : thm
  PUREX448_UNIQUE : thm
  purex448 : thm
  PUREX448_MOD : thm
  PUREX448_UNIQUE_IMP : thm
  deriving Inhabited

@[nospecialize]
def setupX448Pure [HolBase] (D : X448Deps) (BX448Curve : X448Curve) (BX448Quadratic : X448Quadratic) :
    ExceptT String IO X448Pure := do
  -- @@SCOPE BEGIN
  let { ASM_ARITH_TAC, MESON_TAC, NUM_REDUCE_CONV, TAUT, define, .. } := D
  let { ARITH_EQ, CONG, EXISTS_OPTION_THM, EXISTS_PAIR_THM, FORALL_PAIR_THM, IN,
        INT_OF_NUM_CLAUSES, MOD_LT, MONTGOMERY_PUREX, MONTGOMERY_PUREX_BOUND,
        MONTGOMERY_XLADDER, NOT_IMP, PRIME_P448, RING_MUL_LID, RING_OF_INT_CLAUSES,
        RING_OF_INT_OF_NUM, RING_OF_NUM, RING_OF_NUM_1, RING_OF_NUM_EQ,
        RING_OF_NUM_MOD, RING_POW, SELECT_UNIQUE, curve448, montgomery_curve,
        montgomery_purex, montgomery_xladder, montgomery_xladderstep, montgomery_xmap,
        num_WF, p_448, .. } := D.core1
  let { CURVE448X_GROUP, MONTGOMERY_NONSINGULAR_CURVE448X, curve448x, curve448x_group, .. } := BX448Curve
  let { FIELD_SQINTMOD448_FIELD, RING_CHAR_SQINTMOD448_FIELD,
        SQUARE_ROOTS_SQINTMOD448_FIELD, .. } := BX448Quadratic
  -- @@SCOPE END

  let x448_ladderstep ← define
   r"x448_ladderstep b P (P0,P1) =
        if b then (montgomery_xzdiffadd curve448 P P1 P0,
                   montgomery_xzdouble curve448 P1)
        else (montgomery_xzdouble curve448 P0,
              montgomery_xzdiffadd curve448 P P1 P0)"

  let x448_ladder ← define
   r"x448_ladder n P =
    if n = 0 then ((&1,&0),P)
    else x448_ladderstep (n MOD 2 = 1) P (x448_ladder (n DIV 2) P)"

  let purex448_def ← define
   r"purex448(n,q) =
        if q MOD p_448 = 0 then 0 else
        let (X,Z) = FST(x448_ladder n (&q,&1)) in
        let x = num_of_int(X rem &p_448)
        and z = num_of_int(Z rem &p_448) in
        if z = 0 then 0 else
        (x * inverse_mod p_448 z) MOD p_448"

  /- These are instances of the general ladder and X coordinate function in
     "EC/xladder.ml", from which their main properties are derived. -/

  let X448_LADDERSTEP_MONTGOMERY ← prove
   r"!b P Q. x448_ladderstep b P Q = montgomery_xladderstep curve448 b P Q"
   (← do
    pure (REWRITE_TAC [FORALL_PAIR_THM, x448_ladderstep, montgomery_xladderstep]))

  let X448_LADDER_MONTGOMERY ← prove
   r"!n P. x448_ladder n P = montgomery_xladder curve448 n P"
   (← do
    pure (MATCH_MP_TAC num_WF THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"P:int#int") THEN
    ONCE_REWRITE_TAC [x448_ladder, montgomery_xladder] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [X448_LADDERSTEP_MONTGOMERY] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"n DIV 2")) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC, SIMP_TAC []]))

  let PUREX448_MONTGOMERY ← prove
   r"!n q. purex448(n,q) = montgomery_purex (p_448,A_448) (n,q)"
   (← do
    pure (REWRITE_TAC [purex448_def, montgomery_purex, X448_LADDER_MONTGOMERY,
                curve448]))

  let PUREX448_LADDER ← prove
   r"!(f:A ring) x y n.
        field f /\ ring_char f = p_448 /\
        SOME(ring_of_num f x,y) IN group_carrier (curve448x_group f) /\
        ~(ring_of_num f x = ring_0 f)
        ==> let (X,Z),(X',Z') = x448_ladder n (&x,&1) in
            montgomery_xz f (group_pow (curve448x_group f)
                                       (SOME(ring_of_num f x,y)) n)
                            (ring_of_int f X,ring_of_int f Z) /\
            montgomery_xz f (group_pow (curve448x_group f)
                                       (SOME(ring_of_num f x,y)) (n+1))
                            (ring_of_int f X',ring_of_int f Z')"
   (← do
    pure (REPEAT STRIP_TAC THEN
    REWRITE_TAC [X448_LADDER_MONTGOMERY, curve448,
                curve448x_group, curve448x] THEN
    MATCH_MP_TAC MONTGOMERY_XLADDER THEN
    ASM_REWRITE_TAC [← GSYM curve448x, ← GSYM curve448x_group] THEN
    ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE448X] THEN
    REWRITE_TAC [p_448] THEN CONV_TAC NUM_REDUCE_CONV))

  let PUREX448_BOUND ← prove
   r"!n q. purex448(n,q) < p_448"
   (← do
    pure (REWRITE_TAC [PUREX448_MONTGOMERY] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC MONTGOMERY_PUREX_BOUND THEN REWRITE_TAC [p_448, ARITH_EQ]))

  let PUREX448 ← prove
   r"!(f:A ring) n q Q.
        field f /\ ring_char f = p_448 /\
        Q IN group_carrier(curve448x_group f) /\
        montgomery_xmap f Q = ring_of_num f q
        ==> montgomery_xmap f (group_pow (curve448x_group f) Q n) =
            ring_of_num f (purex448(n,q))"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [PUREX448_MONTGOMERY] THEN
    REWRITE_TAC [curve448x_group, curve448x] THEN
    MATCH_MP_TAC MONTGOMERY_PUREX THEN
    ASM_REWRITE_TAC [← GSYM curve448x, ← GSYM curve448x_group] THEN
    ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE448X, PRIME_P448] THEN
    REWRITE_TAC [p_448] THEN CONV_TAC NUM_REDUCE_CONV))

  let PUREX448_UNIQUE ← prove
   r"!n q s. purex448(n,q) = s <=>
           s < p_448 /\
           !Q. Q IN group_carrier(curve448x_group sqintmod448_field) /\
               montgomery_xmap sqintmod448_field Q =
               ring_of_num sqintmod448_field q
               ==> montgomery_xmap sqintmod448_field
                     (group_pow (curve448x_group sqintmod448_field) Q n) =
                   ring_of_num sqintmod448_field s"
   (← do
    let t2 ← TAUT (← q r"p /\ q <=> ~(p ==> ~q)")
    pure (REPEAT GEN_TAC THEN EQ_TAC THENL
     [DISCH_THEN (SUBST1_TAC o SYM) THEN REWRITE_TAC [PUREX448_BOUND] THEN
      SIMP_TAC [PUREX448, FIELD_SQINTMOD448_FIELD, RING_CHAR_SQINTMOD448_FIELD],
      STRIP_TAC] THEN
    SUBGOAL_THEN
     (← q r"ring_of_num sqintmod448_field s =
      ring_of_num sqintmod448_field (purex448(n,q))")
    MP_TAC THENL
     [ALL_TAC,
      ASM_SIMP_TAC [RING_OF_NUM_EQ, PUREX448_BOUND, MOD_LT, CONG,
                    RING_CHAR_SQINTMOD448_FIELD]] THEN
    SUBGOAL_THEN
     (← q r"?Q. Q IN group_carrier (curve448x_group sqintmod448_field) /\
          montgomery_xmap sqintmod448_field Q =
          ring_of_num sqintmod448_field q")
    STRIP_ASSUME_TAC THENL
     [ALL_TAC,
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"Q:((int#int)#(int#int))option")) THEN
      MP_TAC (← ISPECL [← q r"sqintmod448_field", ← q r"n:num", ← q r"q:num",
                        ← q r"Q:((int#int)#(int#int))option"] PUREX448) THEN
      ASM_SIMP_TAC [FIELD_SQINTMOD448_FIELD, RING_CHAR_SQINTMOD448_FIELD]] THEN
    ASM_SIMP_TAC [FIELD_SQINTMOD448_FIELD, RING_CHAR_SQINTMOD448_FIELD,
                  CURVE448X_GROUP] THEN
    REWRITE_TAC [IN] THEN REWRITE_TAC [EXISTS_OPTION_THM] THEN
    REWRITE_TAC [montgomery_curve, curve448x] THEN
    ASM_CASES_TAC
     (← q r"ring_of_num sqintmod448_field q = ring_0 sqintmod448_field") THEN
    ASM_REWRITE_TAC [montgomery_xmap] THEN ONCE_REWRITE_TAC [EXISTS_PAIR_THM] THEN
    REWRITE_TAC [montgomery_curve] THEN
    EXISTS_TAC (← q r"ring_of_num sqintmod448_field q") THEN
    ASM_REWRITE_TAC [montgomery_xmap, RING_OF_NUM] THEN
    ONCE_REWRITE_TAC [t2] THEN
    SIMP_TAC [RING_OF_NUM_1, RING_MUL_LID, RING_POW] THEN
    REWRITE_TAC [NOT_IMP, ← GSYM RING_OF_INT_OF_NUM] THEN
    REWRITE_TAC [RING_OF_INT_CLAUSES] THEN
    REWRITE_TAC [INT_OF_NUM_CLAUSES, RING_OF_INT_OF_NUM] THEN
    REWRITE_TAC [SQUARE_ROOTS_SQINTMOD448_FIELD]))

  let purex448 ← prove
   r"!n q. purex448(n,q) =
         @s. s < p_448 /\
             !Q. Q IN group_carrier(curve448x_group sqintmod448_field) /\
                 montgomery_xmap sqintmod448_field Q =
                 ring_of_num sqintmod448_field q
                 ==> montgomery_xmap sqintmod448_field
                       (group_pow (curve448x_group sqintmod448_field) Q n) =
                     ring_of_num sqintmod448_field s"
   (← do
    pure (REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SELECT_UNIQUE THEN
    REWRITE_TAC [← GSYM PUREX448_UNIQUE] THEN MESON_TAC []))

  let PUREX448_MOD ← prove
   r"!n q. purex448(n,q MOD p_448) = purex448(n,q)"
   (← do
    pure (REWRITE_TAC [purex448, ← GSYM RING_CHAR_SQINTMOD448_FIELD, RING_OF_NUM_MOD]))

  let PUREX448_UNIQUE_IMP ← prove
   r"!n q s. s < p_448 /\
           (!(f:(int#int)ring) Q.
                field f /\ ring_char f = p_448 /\
                Q IN group_carrier(curve448x_group f) /\
                montgomery_xmap f Q = ring_of_num f q
                ==> montgomery_xmap f (group_pow (curve448x_group f) Q n) =
                    ring_of_num f s)
           ==> purex448(n,q) = s"
   (← do
    pure (REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [PUREX448_UNIQUE] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC [FIELD_SQINTMOD448_FIELD, RING_CHAR_SQINTMOD448_FIELD]))

  -- @@RETURN BEGIN
  return { x448_ladderstep, x448_ladder, purex448_def, X448_LADDERSTEP_MONTGOMERY,
           X448_LADDER_MONTGOMERY, PUREX448_MONTGOMERY, PUREX448_LADDER, PUREX448_BOUND,
           PUREX448, PUREX448_UNIQUE, purex448, PUREX448_MOD, PUREX448_UNIQUE_IMP }
  -- @@RETURN END



/- ------------------------------------------------------------------------- -/
/- The final version "rfcx448" includes the prenormalization of n and q as   -/
/- in https://www.rfc-editor.org/rfc/rfc7748, i.e. decodeScalar448 (clear    -/
/- the two low bits and set bit 447 of the 56-byte scalar) and the decoding  -/
/- of the 56-byte u-coordinate, which unlike X25519 does not mask any bits   -/
/- and only implicitly reduces the number modulo p_448; the basepoint and    -/
/- low-order theorems.  (x448.ml 406-617)                                    -/
/- ------------------------------------------------------------------------- -/

structure X448Rfc where
  -- @@FIELDS
  rfcx448 : thm
  RFCX448_PUREX448 : thm
  PUREX448_BASE_EQ_0 : thm
  RFCX448_BASE_EQ_0 : thm
  PUREX448_LOW_ORDER : thm
  RFCX448_LOW_ORDER : thm
  deriving Inhabited

@[nospecialize]
def setupX448Rfc [HolBase] (D : X448Deps) (BX448Curve : X448Curve) (BX448Pure : X448Pure) :
    ExceptT String IO X448Rfc := do
  -- @@SCOPE BEGIN
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, COPRIME_CONV, FIELD_TAC,
        INT_REDUCE_CONV, NOT_RING_CHAR_DIVIDES_TAC, NUMBER_RULE, NUM_REDUCE_CONV,
        define, .. } := D
  let { ARITH_EQ, ARITH_EVEN, A_448, CONG, CURVE448_GROUP, C_448, DIVIDES_REFL,
        EQ_MULT_LCANCEL, FIELD_CHAR_NOT2, FIELD_INTEGER_MOD_RING, FORALL_IN_GSPEC,
        FORALL_OPTION_THM, FORALL_PAIR_THM, GENERATOR_IN_GROUP_CARRIER_CURVE448,
        GROUP_ELEMENT_ORDER_CURVE448_C448, GROUP_POW, GROUP_POW_2,
        GROUP_POW_ELEMENT_ORDER, GROUP_POW_EQ_ID, GROUP_POW_ID,
        GROUP_POW_MONTGOMERY_TORSION, GROUP_POW_POW, IMP_CONJ, IN,
        INTEGER_MOD_RING_CHAR, INTEGER_MOD_RING_CLAUSES, INTEGER_MOD_RING_OF_NUM,
        INT_OF_NUM_EQ, INT_OF_NUM_REM, IN_INSERT, IN_INTEGER_MOD_RING_CARRIER,
        LEFT_IMP_EXISTS_THM, LET_DEF, LET_END_DEF, MOD_LT, MOD_MOD_EXP_MIN,
        MOD_MULT_ADD, MONTGOMERY_NONSINGULAR_CURVE448, MONTGOMERY_XMAP_EQ_0,
        MULT_CLAUSES, MULT_SYM, NOT_IN_EMPTY, PAIR_EQ, PRIME_P448,
        RIGHT_FORALL_IMP_THM, RING_OF_NUM, RING_OF_NUM_0, RING_OF_NUM_1,
        RING_OF_NUM_EQ, RING_OF_NUM_EXP, RING_OF_NUM_MOD, SUB_0, curve448,
        curve448_group, divides, montgomery_add, montgomery_curve,
        montgomery_nonsingular, montgomery_xmap, n_448, option_DISTINCT, option_INJ,
        p_448, .. } := D.core1
  let { CURVE448X_CURVE448_GROUP, CURVE448X_GROUP, GROUP_POW_CURVE448X_TORSION,
        MONTGOMERY_NONSINGULAR_CURVE448X, SPECIALLY_NONSINGULAR_CURVE448X, curve448x, .. } := BX448Curve
  let { PUREX448, PUREX448_BOUND, PUREX448_UNIQUE_IMP, .. } := BX448Pure
  -- @@SCOPE END

  let rfcx448 ← define
   r"rfcx448(n,q) =
    purex448(2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4),
             q MOD 2 EXP 448)"

  let RFCX448_PUREX448 ← prove
   r"!n q. n IN {2 EXP 447 + 4 * i | i < 2 EXP 445} /\ q < 2 EXP 448
         ==> rfcx448(n,q) = purex448(n,q)"
   (← do
    let a1 ← ARITH_RULE (← q r"a + 4 * i = 1 * a + 4 * i")
    pure (REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM, FORALL_IN_GSPEC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC [rfcx448] THEN
    AP_TERM_TAC THEN BINOP_TAC THEN ASM_SIMP_TAC [MOD_LT] THEN
    ONCE_REWRITE_TAC [a1] THEN
    REWRITE_TAC [MOD_MULT_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC [SUB_0] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC))

  /- Unlike x25519 on its standard basepoint, the overall function can give
     zero on the standard basepoint u = 5, for exactly one clamped scalar,
     namely 4 * n_448, which lies between 2^447 and 2^448. -/

  let PUREX448_BASE_EQ_0 ← prove
   r"!m. purex448(m,5) = 0 <=> n_448 divides m"
   (← do
    pure (GEN_TAC THEN
    MP_TAC (← ISPECL [← q r"integer_mod_ring p_448", ← q r"m:num", ← q r"5", ← q r"C_448"]
      PUREX448) THEN
    REWRITE_TAC [CURVE448X_CURVE448_GROUP,
                 GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
    REWRITE_TAC [FIELD_INTEGER_MOD_RING, PRIME_P448, INTEGER_MOD_RING_CHAR] THEN
    ANTS_TAC THENL
     [REWRITE_TAC [montgomery_xmap, C_448, INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC [p_448] THEN CONV_TAC INT_REDUCE_CONV,
      REWRITE_TAC [INTEGER_MOD_RING_OF_NUM, INT_OF_NUM_REM]] THEN
    SIMP_TAC [MOD_LT, PUREX448_BOUND] THEN
    DISCH_THEN (MP_TAC o AP_TERM (← q r"\x:int. x = &0")) THEN
    REWRITE_TAC [INT_OF_NUM_EQ] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    MP_TAC (← ISPECL
     [← q r"integer_mod_ring p_448", ← q r"&A_448:int", ← q r"&1:int",
      ← q r"group_pow curve448_group C_448 m"]
     MONTGOMERY_XMAP_EQ_0) THEN
    REWRITE_TAC [← GSYM curve448_group] THEN
    SIMP_TAC [GROUP_POW, GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
    REWRITE_TAC [← REWRITE_RULE [curve448] MONTGOMERY_NONSINGULAR_CURVE448] THEN
    ANTS_TAC THENL
     [REWRITE_TAC [FIELD_INTEGER_MOD_RING, PRIME_P448] THEN
      REWRITE_TAC [INTEGER_MOD_RING_CHAR, IN_INTEGER_MOD_RING_CARRIER] THEN
      REWRITE_TAC [A_448, p_448, ← GSYM INT_OF_NUM_EQ] THEN
      CONV_TAC INT_REDUCE_CONV,
      REWRITE_TAC [INTEGER_MOD_RING_CLAUSES] THEN DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN (← q r"~(group_pow curve448_group C_448 m = SOME(&0,&0))")
     (fun th => REWRITE_TAC [th]) THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN
       (← q r"group_pow curve448_group (group_pow curve448_group C_448 m) n_448 = NONE")
      MP_TAC THENL
       [SIMP_TAC [GROUP_POW_POW, GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
        ONCE_REWRITE_TAC [MULT_SYM] THEN
        SIMP_TAC [← GSYM GROUP_POW_POW, GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
        REWRITE_TAC [← GSYM GROUP_ELEMENT_ORDER_CURVE448_C448] THEN
        SIMP_TAC [GROUP_POW_ELEMENT_ORDER,
                  GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
        REWRITE_TAC [GROUP_POW_ID, CURVE448_GROUP],
        ASM_REWRITE_TAC []] THEN
      MP_TAC (← ISPECL [← q r"integer_mod_ring p_448", ← q r"&A_448:int", ← q r"&1:int",
                        ← q r"NONE:(int#int)option", ← q r"n_448"]
       GROUP_POW_MONTGOMERY_TORSION) THEN
      REWRITE_TAC [← GSYM curve448_group, INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC [← REWRITE_RULE [curve448] MONTGOMERY_NONSINGULAR_CURVE448] THEN
      ANTS_TAC THENL
       [REWRITE_TAC [FIELD_INTEGER_MOD_RING, PRIME_P448] THEN
        REWRITE_TAC [INTEGER_MOD_RING_CHAR, IN_INTEGER_MOD_RING_CARRIER] THEN
        REWRITE_TAC [A_448, p_448, ← GSYM INT_OF_NUM_EQ] THEN
        CONV_TAC INT_REDUCE_CONV,
        DISCH_THEN SUBST1_TAC] THEN
      REWRITE_TAC [n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
      REWRITE_TAC [option_DISTINCT],
      SIMP_TAC [← GSYM (← liftExcept (el 1 (CONJUNCTS CURVE448_GROUP))), GROUP_POW_EQ_ID,
                GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
      REWRITE_TAC [GROUP_ELEMENT_ORDER_CURVE448_C448]]))

  let RFCX448_BASE_EQ_0 ← prove
   r"!n. rfcx448(n,5) = 0 <=>
       2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4) = 4 * n_448"
   (← do
    pure (GEN_TAC THEN REWRITE_TAC [rfcx448] THEN
    SUBGOAL_THEN (← q r"5 MOD 2 EXP 448 = 5") SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV, REWRITE_TAC [PUREX448_BASE_EQ_0]] THEN
    SUBGOAL_THEN (← q r"n MOD 4 = n MOD 2 EXP 447 MOD 2 EXP 2") SUBST1_TAC THENL
     [REWRITE_TAC [MOD_MOD_EXP_MIN] THEN ARITH_TAC, ALL_TAC] THEN
    MP_TAC (← ARITH_RULE (← q r"n MOD 2 EXP 447 < 2 EXP 447")) THEN
    SPEC_TAC (← q r"n MOD 2 EXP 447", ← q r"n:num") THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [← ARITH_RULE
     (← q r"2 EXP 447 + n - n MOD 2 EXP 2 = 4 * (2 EXP 445 + n DIV 4)")] THEN
    ABBREV_TAC (← q r"k = 2 EXP 445 + n DIV 4") THEN
    SUBGOAL_THEN (← q r"2 EXP 445 <= k /\ k < 2 EXP 446") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN ASM_ARITH_TAC, ALL_TAC] THEN
    REWRITE_TAC [EQ_MULT_LCANCEL, ARITH_EQ] THEN
    MP_TAC (← SPECL [← q r"n_448", ← q r"4", ← q r"k:num"] (← ExceptT.mk (NUMBER_RULE
     (← q r"!n a k. coprime(n,a) ==> (n divides a * k <=> n divides k)")))) THEN
    ANTS_TAC THENL [REWRITE_TAC [n_448] THEN CONV_TAC COPRIME_CONV,
                    DISCH_THEN SUBST1_TAC] THEN
    EQ_TAC THENL [ALL_TAC, SIMP_TAC [DIVIDES_REFL]] THEN
    REWRITE_TAC [divides, LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC (← q r"j:num") THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC
     (← ARITH_RULE (← q r"j = 0 \/ j = 1 \/ 2 <= j")) THEN
    ASM_REWRITE_TAC [MULT_CLAUSES] THEN
    RULE_ASSUM_TAC (REWRITE_RULE [MULT_CLAUSES]) THEN
    REPEAT (POP_ASSUM MP_TAC) THEN REWRITE_TAC [n_448] THEN ARITH_TAC))

  /- Inputs u = 0, 1 and -1 are the u coordinates of points of order dividing
     4 (on curve448 itself or over the quadratic extension, i.e. on the twist)
     so give zero for any scalar that is a multiple of 4, as all clamped ones
     are. This is the all-zero output case discussed in the RFC. -/

  let PUREX448_LOW_ORDER ← prove
   r"!n q. 4 divides n /\
         (q MOD p_448 = 0 \/ q MOD p_448 = 1 \/ q MOD p_448 = p_448 - 1)
         ==> purex448(n,q) = 0"
   (← do
    -- `let lemma = prove ... in` first; then the main tactic
    let lemma ← prove
     r"!f (a:A) b x y.
          field f /\ ~(ring_char f = 2) /\
          a IN ring_carrier f /\ b IN ring_carrier f /\
          montgomery_nonsingular(f,a,b) /\
          montgomery_curve(f,a,b) (SOME(x,y)) /\
          ring_pow f x 2 = ring_1 f
          ==> montgomery_add(f,a,b) (SOME(x,y)) (SOME(x,y)) =
              SOME(ring_0 f,ring_0 f)"
     (← do
      pure (REWRITE_TAC [FIELD_CHAR_NOT2, montgomery_nonsingular, montgomery_curve] THEN
      REPEAT STRIP_TAC THEN
      REWRITE_TAC [montgomery_add, LET_DEF, LET_END_DEF] THEN
      COND_CASES_TAC THEN REWRITE_TAC [option_DISTINCT, option_INJ, PAIR_EQ] THEN
      FIELD_TAC THEN NOT_RING_CHAR_DIVIDES_TAC))
    pure (REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC PUREX448_UNIQUE_IMP THEN
    CONJ_TAC THENL [REWRITE_TAC [p_448] THEN ARITH_TAC, ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [← q r"f:(int#int)ring", ← q r"Q:((int#int)#(int#int))option"] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"k:num") SUBST1_TAC o
      GEN_REWRITE_RULE I [divides]) THEN
    ASM_SIMP_TAC [← GSYM GROUP_POW_POW] THEN
    SUBGOAL_THEN
     (← q r"group_pow (curve448x_group f) Q 4 = NONE:((int#int)#(int#int))option")
    SUBST1_TAC THENL
     [ALL_TAC,
      ASM_SIMP_TAC [← GSYM CURVE448X_GROUP, GROUP_POW_ID] THEN
      ASM_SIMP_TAC [CURVE448X_GROUP, montgomery_xmap, RING_OF_NUM_0]] THEN
    SUBGOAL_THEN
     (← q r"group_pow (curve448x_group f) Q 2 = NONE \/
      group_pow (curve448x_group f) Q 2 =
      SOME(ring_0 f,ring_0 (f:(int#int)ring))")
    MP_TAC THENL
     [ALL_TAC,
      REWRITE_TAC [← ARITH_RULE (← q r"4 = 2 * 2")] THEN
      ASM_SIMP_TAC [← GSYM GROUP_POW_POW] THEN
      STRIP_TAC THEN ASM_SIMP_TAC [GROUP_POW_CURVE448X_TORSION, ARITH_EVEN] THEN
      ASM_SIMP_TAC [← GSYM CURVE448X_GROUP, GROUP_POW_ID]] THEN
    UNDISCH_TAC (← q r"Q IN group_carrier (curve448x_group (f:(int#int)ring))") THEN
    UNDISCH_TAC (← q r"montgomery_xmap f Q = ring_of_num (f:(int#int)ring) q") THEN
    ONCE_REWRITE_TAC [← GSYM RING_OF_NUM_MOD] THEN ASM_REWRITE_TAC [] THEN
    SPEC_TAC (← q r"Q:((int#int)#(int#int))option",
              ← q r"Q:((int#int)#(int#int))option") THEN
    REWRITE_TAC [FORALL_OPTION_THM, montgomery_xmap] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC [← GSYM CURVE448X_GROUP, GROUP_POW_ID], ALL_TAC] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REWRITE_TAC [montgomery_xmap] THEN
    MAP_EVERY X_GEN_TAC [← q r"x:int#int", ← q r"y:int#int"] THEN
    DISCH_THEN SUBST1_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"montgomery_curve (curve448x f)
                   (SOME (ring_of_num (f:(int#int)ring) (q MOD p_448),y))")
    MP_TAC THENL [ASM_MESON_TAC [CURVE448X_GROUP, IN], ALL_TAC] THEN
    FIRST_X_ASSUM (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o
      check (is_disj o concl)) THEN
    DISCH_TAC THENL
     [DISJ1_TAC THEN
      MP_TAC (← ISPECL [← q r"f:(int#int)ring", ← q r"0", ← q r"y:int#int"]
        SPECIALLY_NONSINGULAR_CURVE448X) THEN
      ASM_REWRITE_TAC [RING_OF_NUM_0] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC [GROUP_POW_CURVE448X_TORSION, ARITH_EVEN],
      ALL_TAC,
      ALL_TAC] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC [GROUP_POW_2, CURVE448X_GROUP] THEN
    REWRITE_TAC [curve448x] THEN MATCH_MP_TAC lemma THEN
    ASM_REWRITE_TAC [RING_OF_NUM, ← GSYM curve448x] THEN
    ASM_SIMP_TAC [MONTGOMERY_NONSINGULAR_CURVE448X] THEN
    (CONJ_TAC THENL
      [REWRITE_TAC [p_448] THEN CONV_TAC NUM_REDUCE_CONV, ALL_TAC]) THEN
    REWRITE_TAC [← GSYM RING_OF_NUM_EXP, ← GSYM RING_OF_NUM_1, RING_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC [p_448, CONG] THEN CONV_TAC NUM_REDUCE_CONV))

  let RFCX448_LOW_ORDER ← prove
   r"!n q. (q MOD 2 EXP 448) MOD p_448 IN {0, 1, p_448 - 1}
         ==> rfcx448(n,q) = 0"
   (← do
    pure (REWRITE_TAC [IN_INSERT, NOT_IN_EMPTY, rfcx448] THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN MATCH_MP_TAC PUREX448_LOW_ORDER THEN ASM_REWRITE_TAC [] THEN
    SUBGOAL_THEN (← q r"n MOD 4 = n MOD 2 EXP 447 MOD 2 EXP 2") SUBST1_TAC THENL
     [REWRITE_TAC [MOD_MOD_EXP_MIN] THEN ARITH_TAC, ALL_TAC] THEN
    MP_TAC (← ARITH_RULE (← q r"n MOD 2 EXP 447 < 2 EXP 447")) THEN
    SPEC_TAC (← q r"n MOD 2 EXP 447", ← q r"n:num") THEN
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [← ARITH_RULE
     (← q r"2 EXP 447 + n - n MOD 2 EXP 2 = 4 * (2 EXP 445 + n DIV 4)")] THEN
    CONV_TAC NUMBER_RULE))

  -- @@RETURN BEGIN
  return { rfcx448, RFCX448_PUREX448, PUREX448_BASE_EQ_0, RFCX448_BASE_EQ_0,
           PUREX448_LOW_ORDER, RFCX448_LOW_ORDER }
  -- @@RETURN END

end HolEC.X448

/- ========================================================================= -/
/- edwards448 and curve448 related via the 4-isogeny of RFC 7748.          -/
/- ========================================================================= -/
/- File: HolEC/Family448.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `EC/family448.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/integer.ml, Library/isum.ml, Library/binomial.ml, Library/products.ml, Library/multiplicative.ml, Library/primitive.ml, Library/frag.ml, Library/wo.ml, Library/card.ml, Library/grouptheory.ml, Library/ringtheory.ml, EC/misc.ml, EC/edwards.ml, EC/montgomery.ml, EC/xzprojective.ml, EC/edmont4.ml, EC/excluderoots.ml, EC/computegroup.ml, EC/edwards448.ml, EC/curve448.ml, EC/quadext.ml, EC/xladder.ml, EC/x448.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionEC.Family448 fills them).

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
import HolEC.Edwards
import HolEC.Montgomery
import HolEC.XZProjective
import HolEC.Edmont4
import HolEC.ExcludeRoots
import HolEC.ComputeGroup
import HolEC.Edwards448
import HolEC.Curve448
import HolEC.QuadExt
import HolEC.XLadder
import HolEC.X448

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolEC.Family448

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (A_448 CC_448 CURVE448X_CURVE448_GROUP C_448 EDWARDS448_GROUP
   EDWARDS_MONTGOMERY_ISOGENY_KERNEL EDWARDS_MONTGOMERY_ISOGENY_XMAP
   EDWARDS_NONSINGULAR_448 EE_448 E_448 FIELD_INTEGER_MOD_RING F_448
   GENERATOR_IN_GROUP_CARRIER_CURVE448 GENERATOR_IN_GROUP_CARRIER_F448
   GROUP_HOMOMORPHISM GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY
   GROUP_HOMOMORPHISM_POW GROUP_POW IN INTEGER_MOD_RING_CHAR
   INTEGER_MOD_RING_CLAUSES INTEGER_MOD_RING_OF_NUM INT_OF_NUM_REM
   IN_INTEGER_MOD_RING_CARRIER MOD_LT PRIME_P448 PUREX448 PUREX448_BOUND
   curve448_group d_448 e_448 edwards448_group edwards_curve
   edwards_montgomery_isogeny montgomery_xmap p_448 rfcx448 : thm)
  deriving Inhabited

/-- What family448.ml uses from Session besides theorems. -/
structure Family448Deps where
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
/- edwards448 and curve448 related via the 4-isogeny of RFC 7748, i.e.       -/
/-                                                                           -/
/-      (x,y) |-> (y^2 / x^2, (2 - x^2 - y^2) * y / x^3)                     -/
/-                                                                           -/
/- with the two points (0,1) and (0,-1) of the kernel going to infinity.     -/
/- It maps the RFC 8032 base point F_448 to the standard curve448 base point -/
/- C_448 with u = 5, but the base point E_448 from Hamburg's paper to 2 * C; -/
/- the images of the base points, the kernel, and the x448 function on the   -/
/- basepoint computed via edwards448.  (family448.ml 1-185)                  -/
/- ------------------------------------------------------------------------- -/

structure Family448Maps where
  -- @@FIELDS
  curve448_of_edwards448 : thm
  EDWARDS448_GROUP_ALT : thm
  CURVE448_GROUP_ALT : thm
  GROUP_HOMOMORPHISM_EDWARDS448_CURVE448 : thm
  CURVE448_OF_EDWARDS448_ADD : thm
  CURVE448_OF_EDWARDS448_POW : thm
  CURVE448_OF_EDWARDS448_F448 : thm
  CURVE448_OF_EDWARDS448_E448 : thm
  CURVE448_OF_EDWARDS448_EE448 : thm
  CURVE448_OF_EDWARDS448_F448_POW : thm
  CURVE448_OF_EDWARDS448_EQ_NONE : thm
  MONTGOMERY_XMAP_CURVE448_OF_EDWARDS448 : thm
  PUREX448_BASE_EDWARDS448 : thm
  RFCX448_BASE_EDWARDS448 : thm
  deriving Inhabited

@[nospecialize]
def setupFamily448Maps [HolBase] (D : Family448Deps) :
    ExceptT String IO Family448Maps := do
  -- @@SCOPE BEGIN
  let { ECGROUP_POW_CONV, INTEGER_MOD_RING_RED_CONV, INT_REDUCE_CONV, MESON_TAC,
        NUM_REDUCE_CONV, SET_RULE, define, .. } := D
  let { A_448, CC_448, CURVE448X_CURVE448_GROUP, C_448, EDWARDS448_GROUP,
        EDWARDS_MONTGOMERY_ISOGENY_KERNEL, EDWARDS_MONTGOMERY_ISOGENY_XMAP,
        EDWARDS_NONSINGULAR_448, EE_448, E_448, FIELD_INTEGER_MOD_RING, F_448,
        GENERATOR_IN_GROUP_CARRIER_CURVE448, GENERATOR_IN_GROUP_CARRIER_F448,
        GROUP_HOMOMORPHISM, GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY,
        GROUP_HOMOMORPHISM_POW, GROUP_POW, IN, INTEGER_MOD_RING_CHAR,
        INTEGER_MOD_RING_CLAUSES, INTEGER_MOD_RING_OF_NUM, INT_OF_NUM_REM,
        IN_INTEGER_MOD_RING_CARRIER, MOD_LT, PRIME_P448, PUREX448, PUREX448_BOUND,
        curve448_group, d_448, e_448, edwards448_group, edwards_curve,
        edwards_montgomery_isogeny, montgomery_xmap, p_448, rfcx448, .. } := D.core1
  -- @@SCOPE END

  let curve448_of_edwards448 ← define
   r"curve448_of_edwards448 =
        edwards_montgomery_isogeny (integer_mod_ring p_448)"

  let EDWARDS448_GROUP_ALT ← prove
   r"edwards448_group =
   edwards_group(integer_mod_ring p_448,ring_1(integer_mod_ring p_448),
                 &d_448)"
   (← do
    pure (REWRITE_TAC [edwards448_group, e_448, p_448] THEN
    CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC []))

  let CURVE448_GROUP_ALT ← prove
   r"curve448_group =
   montgomery_group
    (integer_mod_ring p_448,
     ring_sub (integer_mod_ring p_448)
      (ring_of_num (integer_mod_ring p_448) 2)
      (ring_mul (integer_mod_ring p_448)
        (ring_of_num (integer_mod_ring p_448) 4) (&d_448)),
     ring_1 (integer_mod_ring p_448))"
   (← do
    pure (REWRITE_TAC [curve448_group, A_448, d_448, p_448] THEN
    CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN REWRITE_TAC []))

  let GROUP_HOMOMORPHISM_EDWARDS448_CURVE448 ← prove
   r"group_homomorphism (edwards448_group,curve448_group)
                      curve448_of_edwards448"
   (← do
    pure (REWRITE_TAC [EDWARDS448_GROUP_ALT, CURVE448_GROUP_ALT] THEN
    REWRITE_TAC [curve448_of_edwards448] THEN
    MATCH_MP_TAC GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY THEN
    REWRITE_TAC [FIELD_INTEGER_MOD_RING, PRIME_P448, INTEGER_MOD_RING_CHAR] THEN
    MP_TAC EDWARDS_NONSINGULAR_448 THEN
    REWRITE_TAC [e_448, d_448, p_448, IN_INTEGER_MOD_RING_CARRIER] THEN
    CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
    CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC []))

  let CURVE448_OF_EDWARDS448_ADD ← prove
   r"!p q. p IN group_carrier edwards448_group /\
         q IN group_carrier edwards448_group
         ==> curve448_of_edwards448 (group_mul edwards448_group p q) =
             group_mul curve448_group
              (curve448_of_edwards448 p) (curve448_of_edwards448 q)"
   (← do
    pure (MP_TAC GROUP_HOMOMORPHISM_EDWARDS448_CURVE448 THEN
    SIMP_TAC [GROUP_HOMOMORPHISM]))

  let CURVE448_OF_EDWARDS448_POW ← prove
   r"!p n. p IN group_carrier edwards448_group
         ==> curve448_of_edwards448 (group_pow edwards448_group p n) =
             group_pow curve448_group (curve448_of_edwards448 p) n"
   (← do
    pure (MP_TAC GROUP_HOMOMORPHISM_EDWARDS448_CURVE448 THEN
    MESON_TAC [GROUP_HOMOMORPHISM_POW]))

  /- The images of the various base points and generators. -/

  let CURVE448_OF_EDWARDS448_F448 ← prove
   r"curve448_of_edwards448 F_448 = C_448"
   (← do
    pure (REWRITE_TAC [curve448_of_edwards448, edwards_montgomery_isogeny,
                 F_448, C_448, p_448] THEN
    CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
    CONV_TAC INT_REDUCE_CONV))

  let CURVE448_OF_EDWARDS448_E448 ← prove
   r"curve448_of_edwards448 E_448 = group_pow curve448_group C_448 2"
   (← do
    pure (CONV_TAC (RAND_CONV (REWRITE_CONV [C_448] THENC ECGROUP_POW_CONV)) THEN
    REWRITE_TAC [curve448_of_edwards448, edwards_montgomery_isogeny,
                 E_448, p_448] THEN
    CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
    CONV_TAC INT_REDUCE_CONV))

  let CURVE448_OF_EDWARDS448_EE448 ← prove
   r"curve448_of_edwards448 EE_448 = group_pow curve448_group CC_448 2"
   (← do
    pure (CONV_TAC (RAND_CONV (REWRITE_CONV [CC_448] THENC ECGROUP_POW_CONV)) THEN
    REWRITE_TAC [curve448_of_edwards448, edwards_montgomery_isogeny,
                 EE_448, p_448] THEN
    CONV_TAC (DEPTH_CONV INTEGER_MOD_RING_RED_CONV) THEN
    CONV_TAC INT_REDUCE_CONV))

  let CURVE448_OF_EDWARDS448_F448_POW ← prove
   r"!n. curve448_of_edwards448 (group_pow edwards448_group F_448 n) =
       group_pow curve448_group C_448 n"
   (← do
    pure (SIMP_TAC [CURVE448_OF_EDWARDS448_POW, GENERATOR_IN_GROUP_CARRIER_F448] THEN
    REWRITE_TAC [CURVE448_OF_EDWARDS448_F448]))

  /- The kernel, and the u coordinate of the image as a function on points. -/

  let CURVE448_OF_EDWARDS448_EQ_NONE ← prove
   r"!p. p IN group_carrier edwards448_group
       ==> (curve448_of_edwards448 p = NONE <=>
            p = (&0,&1) \/ p = (&0,&p_448 - &1))"
   (← do
    pure (GEN_TAC THEN REWRITE_TAC [EDWARDS448_GROUP] THEN
    REWRITE_TAC [← SET_RULE
     (← q r"x IN edwards_curve(C:int ring#int#int) <=> edwards_curve C x")] THEN
    DISCH_TAC THEN REWRITE_TAC [curve448_of_edwards448] THEN
    MP_TAC (← ISPECL [← q r"integer_mod_ring p_448", ← q r"&d_448:int", ← q r"p:int#int"]
      EDWARDS_MONTGOMERY_ISOGENY_KERNEL) THEN
    SUBGOAL_THEN (← q r"ring_1(integer_mod_ring p_448) = &e_448") SUBST1_TAC THENL
     [REWRITE_TAC [INTEGER_MOD_RING_CLAUSES, e_448, p_448] THEN
      CONV_TAC INT_REDUCE_CONV,
      ASM_REWRITE_TAC [FIELD_INTEGER_MOD_RING, PRIME_P448]] THEN
    ANTS_TAC THENL
     [REWRITE_TAC [IN_INTEGER_MOD_RING_CARRIER, d_448, p_448] THEN
      CONV_TAC INT_REDUCE_CONV,
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [INTEGER_MOD_RING_CLAUSES, e_448, p_448] THEN
    CONV_TAC INT_REDUCE_CONV))

  let MONTGOMERY_XMAP_CURVE448_OF_EDWARDS448 ← prove
   r"!x y. (x,y) IN group_carrier edwards448_group
         ==> montgomery_xmap (integer_mod_ring p_448)
                             (curve448_of_edwards448 (x,y)) =
             ring_div (integer_mod_ring p_448)
                      (ring_pow (integer_mod_ring p_448) y 2)
                      (ring_pow (integer_mod_ring p_448) x 2)"
   (← do
    pure (REWRITE_TAC [EDWARDS448_GROUP, IN] THEN REWRITE_TAC [edwards_curve] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC [curve448_of_edwards448] THEN
    MATCH_MP_TAC EDWARDS_MONTGOMERY_ISOGENY_XMAP THEN
    ASM_REWRITE_TAC [FIELD_INTEGER_MOD_RING, PRIME_P448]))

  /- Hence the x448 function on the basepoint can be computed via edwards448,
     e.g. using a fixed-base comb on F_448, as u = y^2 / x^2, which also gives
     the right answer (zero) in the degenerate case x = 0 since the inverse of
     zero is zero in the HOL Light ring theory. -/

  let PUREX448_BASE_EDWARDS448 ← prove
   r"!n x y.
        group_pow edwards448_group F_448 n = (x,y)
        ==> &(purex448(n,5)) =
            ring_div (integer_mod_ring p_448)
                     (ring_pow (integer_mod_ring p_448) y 2)
                     (ring_pow (integer_mod_ring p_448) x 2)"
   (← do
    pure (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"integer_mod_ring p_448", ← q r"n:num", ← q r"5", ← q r"C_448"]
      PUREX448) THEN
    REWRITE_TAC [CURVE448X_CURVE448_GROUP,
                 GENERATOR_IN_GROUP_CARRIER_CURVE448] THEN
    REWRITE_TAC [FIELD_INTEGER_MOD_RING, PRIME_P448, INTEGER_MOD_RING_CHAR] THEN
    ANTS_TAC THENL
     [REWRITE_TAC [montgomery_xmap, C_448, INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC [p_448] THEN CONV_TAC INT_REDUCE_CONV,
      REWRITE_TAC [INTEGER_MOD_RING_OF_NUM, INT_OF_NUM_REM]] THEN
    SIMP_TAC [MOD_LT, PUREX448_BOUND] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    REWRITE_TAC [← GSYM CURVE448_OF_EDWARDS448_F448_POW] THEN
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC MONTGOMERY_XMAP_CURVE448_OF_EDWARDS448 THEN
    FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
    SIMP_TAC [GROUP_POW, GENERATOR_IN_GROUP_CARRIER_F448]))

  let RFCX448_BASE_EDWARDS448 ← prove
   r"!n x y.
        group_pow edwards448_group F_448
                  (2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)) = (x,y)
        ==> &(rfcx448(n,5)) =
            ring_div (integer_mod_ring p_448)
                     (ring_pow (integer_mod_ring p_448) y 2)
                     (ring_pow (integer_mod_ring p_448) x 2)"
   (← do
    pure (REPEAT GEN_TAC THEN
    DISCH_THEN (MP_TAC o MATCH_MP PUREX448_BASE_EDWARDS448) THEN
    REWRITE_TAC [rfcx448] THEN
    SUBGOAL_THEN (← q r"5 MOD 2 EXP 448 = 5") SUBST1_TAC THENL
     [CONV_TAC NUM_REDUCE_CONV, REWRITE_TAC []]))

  -- @@RETURN BEGIN
  return { curve448_of_edwards448, EDWARDS448_GROUP_ALT, CURVE448_GROUP_ALT,
           GROUP_HOMOMORPHISM_EDWARDS448_CURVE448, CURVE448_OF_EDWARDS448_ADD,
           CURVE448_OF_EDWARDS448_POW, CURVE448_OF_EDWARDS448_F448,
           CURVE448_OF_EDWARDS448_E448, CURVE448_OF_EDWARDS448_EE448,
           CURVE448_OF_EDWARDS448_F448_POW, CURVE448_OF_EDWARDS448_EQ_NONE,
           MONTGOMERY_XMAP_CURVE448_OF_EDWARDS448, PUREX448_BASE_EDWARDS448,
           RFCX448_BASE_EDWARDS448 }
  -- @@RETURN END

end HolEC.Family448

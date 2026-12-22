/- ========================================================================= -/
/- Quadratic extensions of rings, as used to define x25519 and x448.       -/
/- ========================================================================= -/
/- File: HolEC/QuadExt.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `EC/quadext.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/integer.ml, Library/isum.ml, Library/binomial.ml, Library/products.ml, Library/multiplicative.ml, Library/primitive.ml, Library/frag.ml, Library/wo.ml, Library/card.ml, Library/grouptheory.ml, Library/ringtheory.ml, EC/misc.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionEC.QuadExt fills them).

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

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolEC.QuadExt

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (AND_FORALL_THM EXISTS_PAIR_THM FIELD_NONTRIVIAL FORALL_INT_CASES
   FORALL_IN_IMAGE FORALL_PAIR_THM IN_CROSS PAIR_EQ RING_CHAR_MONOMORPHIC_IMAGE
   RING_DIV RING_HOMOMORPHISM RING_MONOMORPHISM_ALT RING_NEG_0 RING_OF_INT_NEG
   RING_OF_INT_OF_NUM SUBSET field ring_0 ring_1 ring_add ring_carrier ring_mul
   ring_neg ring_of_num ring_tybij : thm)
  deriving Inhabited

/-- What quadext.ml uses from Session besides theorems. -/
structure QuadExtDeps where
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
/- The quadratic extension r[sqrt(a)] of a ring r, for a numeral a. This is  -/
/- used in "EC/x25519.ml" and "EC/x448.ml" to get a field over which every   -/
/- element of the prime field is a square (as in Bernstein's original paper  -/
/- https://cr.yp.to/ecdh/curve25519-20060209.pdf). It could be further       -/
/- subsumed by a general algebraic extension construction.                   -/
/- (quadext.ml 1-109)                                                        -/
/- ------------------------------------------------------------------------- -/

structure QuadExt where
  -- @@FIELDS
  quadratic_extension : thm
  QUADRATIC_EXTENSION : thm
  RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION : thm
  RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION : thm
  RING_OF_NUM_QUADRATIC_EXTENSION : thm
  RING_OF_INT_QUADRATIC_EXTENSION : thm
  RING_CHAR_QUADRATIC_EXTENSION : thm
  FIELD_QUADRATIC_EXTENSION : thm
  deriving Inhabited

@[nospecialize]
def setupQuadExt [HolBase] (D : QuadExtDeps) :
    ExceptT String IO QuadExt := do
  -- @@SCOPE BEGIN
  let { FIELD_TAC, INDUCT_TAC, MESON_TAC, RING_CARRIER_TAC, RING_TAC, new_definition, .. } := D
  let { AND_FORALL_THM, EXISTS_PAIR_THM, FIELD_NONTRIVIAL, FORALL_INT_CASES,
        FORALL_IN_IMAGE, FORALL_PAIR_THM, IN_CROSS, PAIR_EQ,
        RING_CHAR_MONOMORPHIC_IMAGE, RING_DIV, RING_HOMOMORPHISM,
        RING_MONOMORPHISM_ALT, RING_NEG_0, RING_OF_INT_NEG, RING_OF_INT_OF_NUM, SUBSET,
        field, ring_0, ring_1, ring_add, ring_carrier, ring_mul, ring_neg, ring_of_num,
        ring_tybij, .. } := D.core1
  -- @@SCOPE END

  let quadratic_extension ← new_definition
   r"quadratic_extension (r:A ring) a =
        ring((ring_carrier r CROSS ring_carrier r),
             (ring_0 r,ring_0 r),
             (ring_1 r,ring_0 r),
             (\(x,y). ring_neg r x,ring_neg r y),
             (\(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2),
             (\(x1,y1) (x2,y2).
                ring_add r (ring_mul r x1 x2)
                           (ring_mul r (ring_of_num r a) (ring_mul r y1 y2)),
                ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1)))"

  let QUADRATIC_EXTENSION ← prove
   r"(!(r:A ring) a. ring_carrier(quadratic_extension r a) =
                   ring_carrier r CROSS ring_carrier r) /\
   (!(r:A ring) a. ring_0 (quadratic_extension r a) =
                   (ring_0 r,ring_0 r)) /\
   (!(r:A ring) a. ring_1 (quadratic_extension r a) =
                   (ring_1 r,ring_0 r)) /\
   (!(r:A ring) a. ring_neg (quadratic_extension r a) =
                   \(x,y). ring_neg r x,ring_neg r y) /\
   (!(r:A ring) a. ring_add (quadratic_extension r a) =
                   \(x1,y1) (x2,y2). ring_add r x1 x2,ring_add r y1 y2) /\
   (!(r:A ring) a. ring_mul (quadratic_extension r a) =
                   \(x1,y1) (x2,y2).
                     ring_add r (ring_mul r x1 x2)
                                (ring_mul r (ring_of_num r a)
                                            (ring_mul r y1 y2)),
                     ring_add r (ring_mul r x1 y2) (ring_mul r x2 y1))"
   (← do
    -- `rand(rand(snd(strip_forall(concl quadratic_extension))))`
    let qtm ← liftExcept (do
      rand (← rand (strip_forall (concl quadratic_extension)).2))
    pure (REWRITE_TAC [AND_FORALL_THM] THEN REPEAT GEN_TAC THEN
    MP_TAC (← EQ_IMP_RULE
     (← ISPEC qtm
     (← CONJUNCT2 ring_tybij))).1 THEN
    REWRITE_TAC [← GSYM quadratic_extension] THEN ANTS_TAC THENL
     [REWRITE_TAC [FORALL_PAIR_THM, IN_CROSS, PAIR_EQ] THEN
      REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC,
      DISCH_TAC THEN
      ASM_REWRITE_TAC [ring_carrier, ring_0, ring_1, ring_neg,
                       ring_add, ring_mul]]))

  let RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION ← prove
   r"!(r:A ring) a.
    ring_homomorphism (r,quadratic_extension r a) (\x. (x,ring_0 r))"
   (← do
    pure (REWRITE_TAC [RING_HOMOMORPHISM, QUADRATIC_EXTENSION, PAIR_EQ] THEN
    REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, FORALL_PAIR_THM, IN_CROSS] THEN
    REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC))

  let RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION ← prove
   r"!(r:A ring) a.
    ring_monomorphism (r,quadratic_extension r a) (\x. (x,ring_0 r))"
   (← do
    pure (REWRITE_TAC [RING_MONOMORPHISM_ALT] THEN
    REWRITE_TAC [RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION] THEN
    SIMP_TAC [QUADRATIC_EXTENSION, PAIR_EQ]))

  let RING_OF_NUM_QUADRATIC_EXTENSION ← prove
   r"!(r:A ring) a n.
        ring_of_num (quadratic_extension r a) n = (ring_of_num r n,ring_0 r)"
   (← do
    pure (GEN_TAC THEN GEN_TAC THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC [ring_of_num, QUADRATIC_EXTENSION] THEN
    REWRITE_TAC [PAIR_EQ] THEN RING_TAC))

  let RING_OF_INT_QUADRATIC_EXTENSION ← prove
   r"!(r:A ring) a n.
        ring_of_int (quadratic_extension r a) n = (ring_of_int r n,ring_0 r)"
   (← do
    pure (REWRITE_TAC [FORALL_INT_CASES, RING_OF_INT_NEG, RING_OF_INT_OF_NUM] THEN
    REWRITE_TAC [RING_OF_NUM_QUADRATIC_EXTENSION, QUADRATIC_EXTENSION] THEN
    REWRITE_TAC [RING_NEG_0]))

  let RING_CHAR_QUADRATIC_EXTENSION ← prove
   r"!(r:A ring) a. ring_char (quadratic_extension r a) = ring_char r"
   (← do
    pure (REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC RING_CHAR_MONOMORPHIC_IMAGE THEN
    MESON_TAC [RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION]))

  let FIELD_QUADRATIC_EXTENSION ← prove
   r"!(r:A ring) a.
        field r /\
        (!d. d IN ring_carrier r ==> ~(ring_pow r d 2 = ring_of_num r a))
        ==> field(quadratic_extension r a)"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [field, QUADRATIC_EXTENSION] THEN
    REWRITE_TAC [FORALL_PAIR_THM, EXISTS_PAIR_THM, IN_CROSS, PAIR_EQ] THEN
    ASM_SIMP_TAC [FIELD_NONTRIVIAL] THEN
    MAP_EVERY X_GEN_TAC [← q r"x:A", ← q r"y:A"] THEN STRIP_TAC THEN
    ABBREV_TAC (← q r"d:A = ring_sub r (ring_pow r x 2)
                                 (ring_mul r (ring_of_num r a)
                                             (ring_pow r y 2))") THEN
    SUBGOAL_THEN (← q r"~(d:A = ring_0 r)") ASSUME_TAC THENL
     [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"ring_div r x y:A")) THEN
      ASM_SIMP_TAC [RING_DIV] THEN
      POP_ASSUM (SUBST_ALL_TAC o SYM) THEN FIELD_TAC,
      MAP_EVERY EXISTS_TAC
       [← q r"ring_div r x d:A", ← q r"ring_div r (ring_neg r y) d:A"] THEN
      FIRST_X_ASSUM (SUBST_ALL_TAC o SYM) THEN
      REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN
      FIRST_X_ASSUM ((fun (ocq1 : _) => fun th => tactic_of do
        let _ ← SPEC ocq1 th; pure ALL_TAC) (← q r"x:A")) THEN FIELD_TAC]))

  -- @@RETURN BEGIN
  return { quadratic_extension, QUADRATIC_EXTENSION,
           RING_HOMOMORPHISM_INTO_QUADRATIC_EXTENSION,
           RING_MONOMORPHISM_INTO_QUADRATIC_EXTENSION, RING_OF_NUM_QUADRATIC_EXTENSION,
           RING_OF_INT_QUADRATIC_EXTENSION, RING_CHAR_QUADRATIC_EXTENSION,
           FIELD_QUADRATIC_EXTENSION }
  -- @@RETURN END

end HolEC.QuadExt

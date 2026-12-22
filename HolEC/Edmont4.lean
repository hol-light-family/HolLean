/- ========================================================================= -/
/- A 4-isogeny from Edwards curves with a = 1 to Montgomery curves.        -/
/- ========================================================================= -/
/- File: HolEC/Edmont4.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `EC/edmont4.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/iter.ml, Library/prime.ml, Library/pocklington.ml, Library/integer.ml, Library/isum.ml, Library/binomial.ml, Library/products.ml, Library/multiplicative.ml, Library/primitive.ml, Library/frag.ml, Library/wo.ml, Library/card.ml, Library/grouptheory.ml, Library/ringtheory.ml, EC/misc.ml, EC/edwards.ml, EC/montgomery.ml, EC/xzprojective.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionEC.Edmont4 fills them).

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

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolEC.Edmont4

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ARITH_EQ CONTRAPOS_THM DE_MORGAN_THM EDWARDS_GROUP
   EDWARDS_NONSINGULAR_DENOMINATORS FIELD_CHAR_NOT2 FIELD_DIV_EQ_0
   FIELD_MUL_EQ_0 FIELD_POW_EQ_0 FORALL_IN_IMAGE FORALL_OPTION_THM
   FORALL_PAIR_THM GROUP_HOMOMORPHISM GROUP_HOMOMORPHISM_POW MONTGOMERY_GROUP
   NOT_EXISTS_THM PAIR_EQ PRIME_2 RING_1 RING_ADD_LZERO RING_ADD_RZERO
   RING_CHAR_DIVIDES_PRIME RING_INV RING_MUL RING_MUL_LID RING_MUL_LZERO
   RING_MUL_RZERO RING_NEG_EQ_0 RING_OF_NUM_EQ_0 RING_POW RING_SUB_EQ_0 SUBSET
   edwards_add edwards_curve edwards_neg edwards_nonsingular montgomery_add
   montgomery_curve montgomery_neg montgomery_nonsingular montgomery_point
   montgomery_xmap option_DISTINCT option_INJ : thm)
  deriving Inhabited

/-- What edmont4.ml uses from Session besides theorems. -/
structure Edmont4Deps where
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
  RING_CARRIER_RULE : List thm → term → ExceptT String IO thm  -- ringtheory.ml's RING_CARRIER_RULE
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

/-- lib.ml's `tryfind` for a function with effects: the first element on
    which `f` succeeds, in list order; a `Failure` moves on to the next. -/
def tryfindT {α β : Type} (f : α → ExceptT String IO β) : List α → ExceptT String IO β
  | [] => throw "tryfind"
  | h :: t => HolLibrary.RingTheory.tryF (f h) fun _ => tryfindT f t

/-- The local `sideprove` of `ring_sideprove asm` in edmont4.ml's
    EDWARDS_MONTGOMERY_ISOGENY_ADD (`let rec sideprove t = ..`): an
    assumption, else RING_CARRIER_RULE, else the first of the `siders` whose
    side conditions are proved in turn (`map` is left to right). -/
partial def ringSideprove [HolBase] (rcr : List thm → term → ExceptT String IO thm)
    (siders : List (term → ExceptT String IO thm)) (asm : List thm) (t : term) :
    ExceptT String IO thm :=
  HolLibrary.RingTheory.tryF (liftExcept (find (fun a => concl a == t) asm)) fun _ =>
  HolLibrary.RingTheory.tryF (rcr asm t) fun _ =>
  tryfindT (fun sfn => do
    let th ← sfn t
    let scs := conjuncts (← liftExcept (dest_imp (concl th))).1
    MP th (← HolLight.end_itlist CONJ (← scs.mapM (ringSideprove rcr siders asm))))
    siders



/- ------------------------------------------------------------------------- -/
/- The map from Edwards(1,d) to Montgomery(2 - 4 * d,1) defined by           -/
/-                                                                           -/
/-      (x,y) |-> (y^2 / x^2, (2 - x^2 - y^2) * y / x^3)                     -/
/-                                                                           -/
/- sending the points (0,1) and (0,-1) with x = 0 to the point at infinity,  -/
/- and its basic properties: mapping into the curve, the u coordinate,       -/
/- negation.  (edmont4.ml 1-104)                                             -/
/- ------------------------------------------------------------------------- -/

structure Edmont4Basic where
  -- @@FIELDS
  edwards_montgomery_isogeny : thm
  EDWARDS_MONTGOMERY_ISOGENY_POINT : thm
  EDWARDS_MONTGOMERY_ISOGENY : thm
  EDWARDS_MONTGOMERY_ISOGENY_XMAP : thm
  EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE : thm
  EDWARDS_MONTGOMERY_ISOGENY_NEG : thm
  EDWARDS_MONTGOMERY_ISOGENY_NEG2 : thm
  deriving Inhabited

@[nospecialize]
def setupEdmont4Basic [HolBase] (D : Edmont4Deps) :
    ExceptT String IO Edmont4Basic := do
  -- @@SCOPE BEGIN
  let { FIELD_TAC, RING_CARRIER_TAC, define, .. } := D
  let { FORALL_PAIR_THM, PAIR_EQ, RING_NEG_EQ_0, edwards_curve, edwards_neg,
        montgomery_curve, montgomery_neg, montgomery_point, montgomery_xmap,
        option_DISTINCT, option_INJ, .. } := D.core1
  -- @@SCOPE END

  /- This generalizes the 4-isogeny from edwards448 to curve448 in RFC 7748.
     When d is a nonsquare it is a group homomorphism whose kernel consists of
     (0,1) and (0,-1), the other two points of the kernel over an extension
     field being points at infinity of the Edwards curve. In general it is not
     the composite of doubling with the Edwards-to-Montgomery birational map
     of EC/edmont.ml, whose Montgomery curve has A = 2 * (1 + d) / (1 - d):
     the two values of A agree only for d = 2 (a nonsquare modulo 5, for
     example), and for edwards448 the two Montgomery curves even have
     different j-invariants. -/

  let edwards_montgomery_isogeny ← define
   r"edwards_montgomery_isogeny (f:A ring) (x,y) =
        if x = ring_0 f then NONE
        else SOME(ring_div f (ring_pow f y 2) (ring_pow f x 2),
                  ring_div f
                   (ring_mul f (ring_sub f (ring_of_num f 2)
                                  (ring_add f (ring_pow f x 2)
                                              (ring_pow f y 2))) y)
                   (ring_pow f x 3))"

  let EDWARDS_MONTGOMERY_ISOGENY_POINT ← prove
   r"!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> montgomery_point f (edwards_montgomery_isogeny f (x,y))"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [edwards_montgomery_isogeny] THEN
    COND_CASES_TAC THEN REWRITE_TAC [montgomery_point] THEN
    CONJ_TAC THEN RING_CARRIER_TAC))

  let EDWARDS_MONTGOMERY_ISOGENY ← prove
   r"!f (d:A) p.
        field f /\ d IN ring_carrier f /\ edwards_curve(f,ring_1 f,d) p
        ==> montgomery_curve
             (f,ring_sub f (ring_of_num f 2) (ring_mul f (ring_of_num f 4) d),
              ring_1 f)
             (edwards_montgomery_isogeny f p)"
   (← do
    pure (REWRITE_TAC [FORALL_PAIR_THM, edwards_curve, edwards_montgomery_isogeny] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC [montgomery_curve] THEN
    REPEAT CONJ_TAC THEN TRY RING_CARRIER_TAC THEN FIELD_TAC))

  let EDWARDS_MONTGOMERY_ISOGENY_XMAP ← prove
   r"!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> montgomery_xmap f (edwards_montgomery_isogeny f (x,y)) =
            ring_div f (ring_pow f y 2) (ring_pow f x 2)"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [edwards_montgomery_isogeny] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [montgomery_xmap] THEN FIELD_TAC))

  let EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE ← prove
   r"!f x y:A.
        edwards_montgomery_isogeny f (x,y) = NONE <=> x = ring_0 f"
   (← do
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [edwards_montgomery_isogeny] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC [option_DISTINCT]))

  let EDWARDS_MONTGOMERY_ISOGENY_NEG ← prove
   r"!f (a:A) b d p.
        field f /\ d IN ring_carrier f /\ edwards_curve(f,ring_1 f,d) p
        ==> edwards_montgomery_isogeny f (edwards_neg(f,ring_1 f,d) p) =
            montgomery_neg (f,a,b) (edwards_montgomery_isogeny f p)"
   (← do
    pure (REWRITE_TAC [FORALL_PAIR_THM, edwards_curve, edwards_neg] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC [edwards_montgomery_isogeny] THEN
    ASM_SIMP_TAC [RING_NEG_EQ_0] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC [montgomery_neg, option_INJ, PAIR_EQ] THEN
    CONJ_TAC THEN FIELD_TAC))

  let EDWARDS_MONTGOMERY_ISOGENY_NEG2 ← prove
   r"!f x y:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f
        ==> edwards_montgomery_isogeny f (ring_neg f x,ring_neg f y) =
            edwards_montgomery_isogeny f (x,y)"
   (← do
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [edwards_montgomery_isogeny] THEN
    ASM_SIMP_TAC [RING_NEG_EQ_0] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC [option_INJ, PAIR_EQ] THEN
    CONJ_TAC THEN FIELD_TAC))

  -- @@RETURN BEGIN
  return { edwards_montgomery_isogeny, EDWARDS_MONTGOMERY_ISOGENY_POINT,
           EDWARDS_MONTGOMERY_ISOGENY, EDWARDS_MONTGOMERY_ISOGENY_XMAP,
           EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE, EDWARDS_MONTGOMERY_ISOGENY_NEG,
           EDWARDS_MONTGOMERY_ISOGENY_NEG2 }
  -- @@RETURN END



/- ------------------------------------------------------------------------- -/
/- The key fact that the map respects addition. The generic case where the   -/
/- two images have distinct u coordinates, and the doubling case, are both   -/
/- reduced to polynomial identities modulo the curve equations, after the    -/
/- rational functions are brought into a canonical form by a conditional     -/
/- rewriting tactic proving ring carrier and nonzeroness side conditions.    -/
/- The remaining cases are those involving the kernel {(0,1),(0,-1)}, those  -/
/- where the two images are negatives of each other, and that where the      -/
/- second point is the first translated by the kernel element (0,-1).        -/
/- (edmont4.ml 89-603; the recursive `sideprove` is `ringSideprove` above.) -/
/- ------------------------------------------------------------------------- -/

structure Edmont4Add where
  -- @@FIELDS
  EDWARDS_MONTGOMERY_ISOGENY_ADD : thm
  deriving Inhabited

@[nospecialize]
def setupEdmont4Add [HolBase] (D : Edmont4Deps) (BEdmont4Basic : Edmont4Basic) :
    ExceptT String IO Edmont4Add := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, FIELD_TAC, MESON, RING_CARRIER_RULE, RING_TAC, TAUT, let_CONV, .. } := D
  let { ARITH_EQ, CONTRAPOS_THM, DE_MORGAN_THM, EDWARDS_NONSINGULAR_DENOMINATORS,
        FIELD_CHAR_NOT2, FIELD_DIV_EQ_0, FIELD_MUL_EQ_0, FIELD_POW_EQ_0,
        FORALL_OPTION_THM, FORALL_PAIR_THM, PAIR_EQ, RING_1, RING_ADD_LZERO,
        RING_ADD_RZERO, RING_INV, RING_MUL, RING_MUL_LID, RING_MUL_LZERO,
        RING_MUL_RZERO, RING_NEG_EQ_0, RING_OF_NUM_EQ_0, RING_POW, RING_SUB_EQ_0,
        edwards_add, edwards_curve, edwards_nonsingular, montgomery_add,
        montgomery_neg, montgomery_point, option_DISTINCT, option_INJ, .. } := D.core1
  let { EDWARDS_MONTGOMERY_ISOGENY_NEG2, EDWARDS_MONTGOMERY_ISOGENY_POINT,
        edwards_montgomery_isogeny, .. } := BEdmont4Basic
  -- @@SCOPE END

  -- `let ring_sideprove = .. in let SIDE_TAC .. and COND_REWRITE_TAC .. in
  -- let slope_lemma = .. and .. and zerox_lemma = .. in let generic_lemma =
  -- .. and double_lemma = .. in prove ..`; each `and` group left to right
  let EDWARDS_MONTGOMERY_ISOGENY_ADD ← do
    let ring_sideprove : List thm → term → ExceptT String IO thm ← do
      let mul_th ← prove
       r"!f x y:A. field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
                 ~(x = ring_0 f) /\ ~(y = ring_0 f)
                 ==> ~(ring_mul f x y = ring_0 f)"
       (← do
        pure (SIMP_TAC [FIELD_MUL_EQ_0]))
      let pow_th ← prove
       r"!f (x:A) n. field f /\ x IN ring_carrier f /\ ~(x = ring_0 f)
                   ==> ~(ring_pow f x n = ring_0 f)"
       (← do
        pure (SIMP_TAC [FIELD_POW_EQ_0]))
      let siders := [mul_th, pow_th].map (PART_MATCH rand)
      pure (fun asm => ringSideprove RING_CARRIER_RULE siders asm)
    let SIDE_TAC : tactic := fun (asl, w) => ExceptT.run do
      ExceptT.mk (ACCEPT_TAC (← ring_sideprove (asl.map Prod.snd) w) (asl, w))
    let COND_REWRITE_TAC (lemmas : List thm) : tactic := fun (asl, w) => ExceptT.run do
      let sideprove := ring_sideprove (asl.map Prod.snd)
      let simpers := lemmas.map (PART_MATCH (fun t => do lhand (← rand t)))
      let conv : ioconv := fun tm =>
        (tryfindT (fun sfn => do
                     let th ← sfn tm
                     let scs := conjuncts (← liftExcept (dest_imp (concl th))).1
                     MP th (← HolLight.end_itlist CONJ (← scs.mapM sideprove)))
                  simpers).run
      ExceptT.mk (CONV_TAC (TOP_DEPTH_CONV conv) (asl, w))
    let slope_lemma ← prove
     r"!f x1 x2 b1 b2 c1 c2:A.
          field f /\
          x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
          b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
          c1 IN ring_carrier f /\ c2 IN ring_carrier f /\
          ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\
          ~(ring_mul f (ring_pow f x1 2) b2 = ring_mul f (ring_pow f x2 2) b1)
          ==> ring_div f
               (ring_sub f (ring_div f c2 (ring_pow f x2 3))
                           (ring_div f c1 (ring_pow f x1 3)))
               (ring_sub f (ring_div f b2 (ring_pow f x2 2))
                           (ring_div f b1 (ring_pow f x1 2))) =
              ring_div f
               (ring_sub f (ring_mul f c2 (ring_pow f x1 3))
                           (ring_mul f c1 (ring_pow f x2 3)))
               (ring_mul f x1 (ring_mul f x2
                 (ring_sub f (ring_mul f (ring_pow f x1 2) b2)
                             (ring_mul f (ring_pow f x2 2) b1))))"
     (← do
      pure (FIELD_TAC))
    let xsum_lemma ← prove
     r"!f nl dl a x1 x2 b1 b2:A.
          field f /\
          nl IN ring_carrier f /\ dl IN ring_carrier f /\
          a IN ring_carrier f /\
          x1 IN ring_carrier f /\ x2 IN ring_carrier f /\
          b1 IN ring_carrier f /\ b2 IN ring_carrier f /\
          ~(dl = ring_0 f) /\ ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f)
          ==> ring_sub f
               (ring_sub f
                 (ring_mul f (ring_1 f) (ring_pow f (ring_div f nl dl) 2)) a)
               (ring_add f (ring_div f b1 (ring_pow f x1 2))
                           (ring_div f b2 (ring_pow f x2 2))) =
              ring_div f
               (ring_sub f
                 (ring_sub f
                   (ring_sub f
                     (ring_mul f (ring_pow f x1 2)
                       (ring_mul f (ring_pow f x2 2) (ring_pow f nl 2)))
                     (ring_mul f a
                       (ring_mul f (ring_pow f x1 2)
                         (ring_mul f (ring_pow f x2 2) (ring_pow f dl 2)))))
                   (ring_mul f b1
                     (ring_mul f (ring_pow f x2 2) (ring_pow f dl 2))))
                 (ring_mul f b2
                   (ring_mul f (ring_pow f x1 2) (ring_pow f dl 2))))
               (ring_mul f (ring_pow f x1 2)
                 (ring_mul f (ring_pow f x2 2) (ring_pow f dl 2)))"
     (← do
      pure (FIELD_TAC))
    let dslope_lemma ← prove
     r"!f a x1 b1 c1:A.
          field f /\ ~(ring_char f divides 2) /\
          a IN ring_carrier f /\ x1 IN ring_carrier f /\
          b1 IN ring_carrier f /\ c1 IN ring_carrier f /\
          ~(x1 = ring_0 f) /\ ~(c1 = ring_0 f)
          ==> ring_div f
               (ring_add f
                 (ring_mul f (ring_of_num f 3)
                    (ring_pow f (ring_div f b1 (ring_pow f x1 2)) 2))
                 (ring_add f
                    (ring_mul f (ring_of_num f 2)
                       (ring_mul f a (ring_div f b1 (ring_pow f x1 2))))
                    (ring_of_num f 1)))
               (ring_mul f (ring_of_num f 2)
                  (ring_mul f (ring_1 f) (ring_div f c1 (ring_pow f x1 3)))) =
              ring_div f
               (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f b1 2))
                 (ring_add f
                    (ring_mul f (ring_of_num f 2)
                       (ring_mul f a (ring_mul f b1 (ring_pow f x1 2))))
                    (ring_pow f x1 4)))
               (ring_mul f (ring_of_num f 2) (ring_mul f c1 x1))"
     (← do
      pure (FIELD_TAC))
    let dxsum_lemma ← prove
     r"!f nl dl a x1 b1:A.
          field f /\
          nl IN ring_carrier f /\ dl IN ring_carrier f /\
          a IN ring_carrier f /\ x1 IN ring_carrier f /\
          b1 IN ring_carrier f /\
          ~(dl = ring_0 f) /\ ~(x1 = ring_0 f)
          ==> ring_sub f
               (ring_sub f
                 (ring_mul f (ring_1 f) (ring_pow f (ring_div f nl dl) 2)) a)
               (ring_mul f (ring_of_num f 2)
                  (ring_div f b1 (ring_pow f x1 2))) =
              ring_div f
               (ring_sub f
                 (ring_sub f
                   (ring_mul f (ring_pow f nl 2) (ring_pow f x1 2))
                   (ring_mul f a (ring_mul f (ring_pow f dl 2)
                                             (ring_pow f x1 2))))
                 (ring_mul f (ring_of_num f 2)
                    (ring_mul f b1 (ring_pow f dl 2))))
               (ring_mul f (ring_pow f dl 2) (ring_pow f x1 2))"
     (← do
      pure (FIELD_TAC))
    let u3_lemma ← prove
     r"!f xn yn p m:A.
          field f /\
          xn IN ring_carrier f /\ yn IN ring_carrier f /\
          p IN ring_carrier f /\ m IN ring_carrier f /\
          ~(xn = ring_0 f) /\ ~(p = ring_0 f) /\ ~(m = ring_0 f)
          ==> ring_div f (ring_pow f (ring_div f yn m) 2)
                         (ring_pow f (ring_div f xn p) 2) =
              ring_div f (ring_mul f (ring_pow f yn 2) (ring_pow f p 2))
                         (ring_mul f (ring_pow f xn 2) (ring_pow f m 2))"
     (← do
      pure (FIELD_TAC))
    let v3_lemma ← prove
     r"!f xn yn p m:A.
          field f /\
          xn IN ring_carrier f /\ yn IN ring_carrier f /\
          p IN ring_carrier f /\ m IN ring_carrier f /\
          ~(xn = ring_0 f) /\ ~(p = ring_0 f) /\ ~(m = ring_0 f)
          ==> ring_div f
               (ring_mul f
                 (ring_sub f (ring_of_num f 2)
                   (ring_add f (ring_pow f (ring_div f xn p) 2)
                               (ring_pow f (ring_div f yn m) 2)))
                 (ring_div f yn m))
               (ring_pow f (ring_div f xn p) 3) =
              ring_div f
               (ring_mul f
                 (ring_sub f (ring_sub f
                    (ring_mul f (ring_of_num f 2)
                      (ring_mul f (ring_pow f p 2) (ring_pow f m 2)))
                    (ring_mul f (ring_pow f xn 2) (ring_pow f m 2)))
                    (ring_mul f (ring_pow f yn 2) (ring_pow f p 2)))
                 (ring_mul f yn p))
               (ring_mul f (ring_mul f xn m)
                  (ring_mul f (ring_pow f xn 2) (ring_pow f m 2)))"
     (← do
      pure (FIELD_TAC))
    let vsum_lemma ← prove
     r"!f nl dl x1 b1 c1 uu ww:A.
          field f /\
          nl IN ring_carrier f /\ dl IN ring_carrier f /\
          x1 IN ring_carrier f /\ b1 IN ring_carrier f /\
          c1 IN ring_carrier f /\
          uu IN ring_carrier f /\ ww IN ring_carrier f /\
          ~(dl = ring_0 f) /\ ~(x1 = ring_0 f) /\ ~(ww = ring_0 f)
          ==> ring_sub f
               (ring_mul f (ring_div f nl dl)
                 (ring_sub f (ring_div f b1 (ring_pow f x1 2))
                             (ring_div f uu ww)))
               (ring_div f c1 (ring_pow f x1 3)) =
              ring_div f
               (ring_sub f
                 (ring_mul f
                   (ring_mul f nl
                     (ring_sub f (ring_mul f b1 ww)
                                 (ring_mul f (ring_pow f x1 2) uu)))
                   x1)
                 (ring_mul f c1 (ring_mul f dl ww)))
               (ring_mul f (ring_mul f dl (ring_pow f x1 3)) ww)"
     (← do
      pure (FIELD_TAC))
    let diveq_lemma ← prove
     r"!f a b c e:A.
          field f /\
          a IN ring_carrier f /\ b IN ring_carrier f /\
          c IN ring_carrier f /\ e IN ring_carrier f /\
          ~(b = ring_0 f) /\ ~(e = ring_0 f) /\
          ring_mul f a e = ring_mul f c b
          ==> ring_div f a b = ring_div f c e"
     (← do
      pure (FIELD_TAC))
    let diveq_cancel_lemma ← prove
     r"!f a b c e k:A.
          field f /\
          a IN ring_carrier f /\ b IN ring_carrier f /\
          c IN ring_carrier f /\ e IN ring_carrier f /\ k IN ring_carrier f /\
          ~(b = ring_0 f) /\ ~(e = ring_0 f) /\ ~(k = ring_0 f) /\
          ring_mul f a e = ring_mul f c b
          ==> ring_div f a (ring_mul f b k) = ring_div f c (ring_mul f e k)"
     (← do
      pure (FIELD_TAC))
    let neg_x_lemma ← prove
     r"!f (a:A) b x y.
          field f /\ x IN ring_carrier f /\ y IN ring_carrier f
          ==> edwards_montgomery_isogeny f (ring_neg f x,y) =
              montgomery_neg (f,a,b) (edwards_montgomery_isogeny f (x,y))"
     (← do
      pure (REPEAT STRIP_TAC THEN REWRITE_TAC [edwards_montgomery_isogeny] THEN
      ASM_SIMP_TAC [RING_NEG_EQ_0] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC [montgomery_neg, option_INJ, PAIR_EQ] THEN
      CONJ_TAC THEN FIELD_TAC))
    let neg_y_lemma ← prove
     r"!f (a:A) b x y.
          field f /\ x IN ring_carrier f /\ y IN ring_carrier f
          ==> edwards_montgomery_isogeny f (x,ring_neg f y) =
              montgomery_neg (f,a,b) (edwards_montgomery_isogeny f (x,y))"
     (← do
      pure (REPEAT STRIP_TAC THEN REWRITE_TAC [edwards_montgomery_isogeny] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC [montgomery_neg, option_INJ, PAIR_EQ] THEN
      CONJ_TAC THEN FIELD_TAC))
    let add_neg_lemma ← prove
     r"!f (a:A) b a' b' p.
          field f /\ ~(ring_char f = 2) /\ montgomery_point f p
          ==> montgomery_add (f,a,b) p (montgomery_neg (f,a',b') p) = NONE"
     (← do
      let m1 ← MESON [] (← q r"~p ==> (if p then x else y:B) = y")
      pure (REWRITE_TAC [FIELD_CHAR_NOT2] THEN
      REWRITE_TAC [FORALL_OPTION_THM, FORALL_PAIR_THM, montgomery_point] THEN
      REWRITE_TAC [montgomery_neg, montgomery_add] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC m1 THEN
      FIELD_TAC))
    let add_neg2_lemma ← prove
     r"!f (d:A) x1 y1 x2 y2.
          field f /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          x2 IN ring_carrier f /\ y2 IN ring_carrier f
          ==> edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (x1,y1)
                            (ring_neg f x2,ring_neg f y2)) =
              edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (x1,y1) (x2,y2))"
     (← do
      pure (REPEAT STRIP_TAC THEN
      REWRITE_TAC [edwards_add, edwards_montgomery_isogeny] THEN
      REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC [option_DISTINCT, option_INJ, PAIR_EQ] THEN
      TRY CONJ_TAC THEN FIELD_TAC))
    let kernel1_lemma ← prove
     r"!f (d:A) y1 x2 y2.
          field f /\ d IN ring_carrier f /\
          y1 IN ring_carrier f /\ x2 IN ring_carrier f /\
          y2 IN ring_carrier f /\ ring_pow f y1 2 = ring_1 f
          ==> edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (ring_0 f,y1) (x2,y2)) =
              edwards_montgomery_isogeny f (x2,y2)"
     (← do
      pure (REPEAT STRIP_TAC THEN
      REWRITE_TAC [edwards_add, edwards_montgomery_isogeny] THEN
      REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC [option_DISTINCT, option_INJ, PAIR_EQ] THEN
      TRY CONJ_TAC THEN FIELD_TAC))
    let kernel2_lemma ← prove
     r"!f (d:A) x1 y1 y2.
          field f /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          y2 IN ring_carrier f /\ ring_pow f y2 2 = ring_1 f
          ==> edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (x1,y1) (ring_0 f,y2)) =
              edwards_montgomery_isogeny f (x1,y1)"
     (← do
      pure (REPEAT STRIP_TAC THEN
      REWRITE_TAC [edwards_add, edwards_montgomery_isogeny] THEN
      REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC [option_DISTINCT, option_INJ, PAIR_EQ] THEN
      TRY CONJ_TAC THEN FIELD_TAC))
    let ueq_lemma ← prove
     r"!f d x1 y1 x2 y2:A.
          field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
          (!c. c IN ring_carrier f ==> ~(ring_pow f c 2 = d)) /\
          ring_add f (ring_pow f x1 2) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) /\
          ring_add f (ring_pow f x2 2) (ring_pow f y2 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) /\
          ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\
          ring_mul f (ring_pow f x1 2) (ring_pow f y2 2) =
          ring_mul f (ring_pow f x2 2) (ring_pow f y1 2)
          ==> (x2 = x1 \/ x2 = ring_neg f x1) /\
              (y2 = y1 \/ y2 = ring_neg f y1)"
     (← do
      pure (REWRITE_TAC [FIELD_CHAR_NOT2] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"ring_inv f (ring_mul f x2 y1):A")) THEN
      ASM_SIMP_TAC [RING_INV, RING_MUL] THEN FIELD_TAC))
    let zerox_lemma ← prove
     r"!f d x1 y1 x2 y2:A.
          field f /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
          ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2) = ring_0 f
          ==> edwards_montgomery_isogeny f
                (edwards_add(f,ring_1 f,d) (x1,y1) (x2,y2)) = NONE"
     (← do
      pure (REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC [edwards_add, edwards_montgomery_isogeny] THEN
      COND_REWRITE_TAC [FIELD_DIV_EQ_0] THEN REWRITE_TAC []))
    let generic_lemma ← prove
     r"!f d x1 y1 x2 y2:A.
          field f /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
          ring_add f (ring_pow f x1 2) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) /\
          ring_add f (ring_pow f x2 2) (ring_pow f y2 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x2 2) (ring_pow f y2 2))) /\
          ~(x1 = ring_0 f) /\ ~(x2 = ring_0 f) /\
          ~(ring_add f (ring_1 f)
             (ring_mul f d
               (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
            ring_0 f) /\
          ~(ring_sub f (ring_1 f)
             (ring_mul f d
               (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2)))) =
            ring_0 f) /\
          ~(ring_mul f (ring_pow f x1 2) (ring_pow f y2 2) =
            ring_mul f (ring_pow f x2 2) (ring_pow f y1 2))
          ==> edwards_montgomery_isogeny f
               (edwards_add(f,ring_1 f,d) (x1,y1) (x2,y2)) =
              montgomery_add
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f)
               (edwards_montgomery_isogeny f (x1,y1))
               (edwards_montgomery_isogeny f (x2,y2))"
     (← do
      let t1 ← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")
      pure (REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC [edwards_add, edwards_montgomery_isogeny] THEN
      SUBGOAL_THEN
       (← q r"~(ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2):A = ring_0 f) /\
        ~(ring_div f (ring_pow f y1 2) (ring_pow f x1 2):A =
          ring_div f (ring_pow f y2 2) (ring_pow f x2 2))")
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC (← q r"~(ring_mul f (ring_pow f x1 2) (ring_pow f y2 2):A =
                       ring_mul f (ring_pow f x2 2) (ring_pow f y1 2))") THEN
        REPEAT (FIRST_X_ASSUM ((fun (_ : thm) => ALL_TAC) o check (is_eq o concl))) THEN
        REWRITE_TAC [← GSYM DE_MORGAN_THM, CONTRAPOS_THM] THEN FIELD_TAC,
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"~(ring_sub f (ring_mul f (ring_pow f x1 2) (ring_pow f y2 2))
                     (ring_mul f (ring_pow f x2 2) (ring_pow f y1 2)):A =
          ring_0 f)")
      ASSUME_TAC THENL
       [ASM_SIMP_TAC [RING_SUB_EQ_0, RING_MUL, RING_POW], ALL_TAC] THEN
      ASM_REWRITE_TAC [montgomery_add] THEN
      COND_REWRITE_TAC [FIELD_DIV_EQ_0] THEN ASM_REWRITE_TAC [] THEN
      CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN
      REWRITE_TAC [option_INJ, PAIR_EQ] THEN
      MATCH_MP_TAC t1 THEN CONJ_TAC THENL
       [COND_REWRITE_TAC [u3_lemma, slope_lemma] THEN
        COND_REWRITE_TAC [xsum_lemma] THEN
        MATCH_MP_TAC diveq_lemma THEN REPEAT CONJ_TAC THEN
        TRY SIDE_TAC THEN RING_TAC,
        DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [← GSYM th])) THEN
        COND_REWRITE_TAC [u3_lemma, v3_lemma, slope_lemma] THEN
        COND_REWRITE_TAC [vsum_lemma] THEN
        MATCH_MP_TAC diveq_cancel_lemma THEN REPEAT CONJ_TAC THEN
        TRY SIDE_TAC THEN RING_TAC]))
    let double_lemma ← prove
     r"!f d x1 y1:A.
          field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
          x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
          ring_add f (ring_pow f x1 2) (ring_pow f y1 2) =
          ring_add f (ring_1 f)
            (ring_mul f d (ring_mul f (ring_pow f x1 2) (ring_pow f y1 2))) /\
          ~(x1 = ring_0 f) /\
          ~(ring_add f (ring_1 f)
             (ring_mul f d
               (ring_mul f x1 (ring_mul f y1 (ring_mul f x1 y1)))) =
            ring_0 f) /\
          ~(ring_sub f (ring_1 f)
             (ring_mul f d
               (ring_mul f x1 (ring_mul f y1 (ring_mul f x1 y1)))) =
            ring_0 f)
          ==> edwards_montgomery_isogeny f
               (edwards_add(f,ring_1 f,d) (x1,y1) (x1,y1)) =
              montgomery_add
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f)
               (edwards_montgomery_isogeny f (x1,y1))
               (edwards_montgomery_isogeny f (x1,y1))"
     (← do
      let t1 ← TAUT (← q r"p /\ (p ==> q) ==> p /\ q")
      pure (REWRITE_TAC [FIELD_CHAR_NOT2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      REWRITE_TAC [edwards_add, edwards_montgomery_isogeny] THEN
      ASM_REWRITE_TAC [montgomery_add] THEN
      CONV_TAC (TOP_DEPTH_CONV let_CONV) THEN
      SUBGOAL_THEN (← q r"~(ring_of_num f 2:A = ring_0 f)") ASSUME_TAC THENL
       [ASM_REWRITE_TAC [RING_OF_NUM_EQ_0], ALL_TAC] THEN
      ASM_CASES_TAC (← q r"y1:A = ring_0 f") THENL
       [ASM_REWRITE_TAC [] THEN COND_REWRITE_TAC [FIELD_DIV_EQ_0] THEN
        COND_REWRITE_TAC [RING_MUL_RZERO, RING_MUL_LZERO, RING_ADD_LZERO,
                          RING_ADD_RZERO] THEN
        ASM_REWRITE_TAC [] THEN COND_REWRITE_TAC [FIELD_POW_EQ_0] THEN
        ASM_REWRITE_TAC [ARITH_EQ],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"~(ring_add f (ring_mul f x1 y1) (ring_mul f y1 x1):A = ring_0 f) /\
        ~(ring_mul f
           (ring_sub f (ring_of_num f 2)
             (ring_add f (ring_1 f)
               (ring_mul f d (ring_mul f (ring_pow f x1 2)
                                         (ring_pow f y1 2)))))
           y1 = ring_0 f)")
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [REPEAT (FIRST_X_ASSUM ((fun (_ : thm) => ALL_TAC) o check (is_eq o concl))) THEN
          FIELD_TAC,
          UNDISCH_TAC
           (← q r"~(ring_sub f (ring_1 f)
              (ring_mul f d
                (ring_mul f x1 (ring_mul f y1 (ring_mul f x1 y1)))) =
              ring_0 (f:A ring))") THEN
          REPEAT (FIRST_X_ASSUM ((fun (_ : thm) => ALL_TAC) o check (is_eq o concl))) THEN
          FIELD_TAC],
        ALL_TAC] THEN
      COND_REWRITE_TAC [FIELD_DIV_EQ_0] THEN ASM_REWRITE_TAC [] THEN
      COND_REWRITE_TAC [FIELD_POW_EQ_0] THEN ASM_REWRITE_TAC [] THEN
      REWRITE_TAC [option_INJ, PAIR_EQ] THEN
      MATCH_MP_TAC t1 THEN CONJ_TAC THENL
       [COND_REWRITE_TAC [u3_lemma, dslope_lemma] THEN
        COND_REWRITE_TAC [dxsum_lemma] THEN
        MATCH_MP_TAC diveq_lemma THEN REPEAT CONJ_TAC THEN
        TRY SIDE_TAC THEN RING_TAC,
        DISCH_THEN (fun th => tactic_of do pure (REWRITE_TAC [← GSYM th])) THEN
        COND_REWRITE_TAC [u3_lemma, v3_lemma, dslope_lemma] THEN
        COND_REWRITE_TAC [vsum_lemma] THEN
        MATCH_MP_TAC diveq_cancel_lemma THEN REPEAT CONJ_TAC THEN
        TRY SIDE_TAC THEN RING_TAC]))
    prove
     r"!f (d:A) p q.
          field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
          edwards_nonsingular(f,ring_1 f,d) /\ ~(d = ring_0 f) /\
          edwards_curve(f,ring_1 f,d) p /\ edwards_curve(f,ring_1 f,d) q
          ==> edwards_montgomery_isogeny f (edwards_add(f,ring_1 f,d) p q) =
              montgomery_add
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f)
               (edwards_montgomery_isogeny f p)
               (edwards_montgomery_isogeny f q)"
     (← do
      pure (REWRITE_TAC [FORALL_PAIR_THM] THEN
      MAP_EVERY X_GEN_TAC
       [← q r"f:A ring", ← q r"d:A", ← q r"x1:A", ← q r"y1:A", ← q r"x2:A", ← q r"y2:A"] THEN
      STRIP_TAC THEN
      MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_1 f:A", ← q r"d:A", ← q r"x1:A", ← q r"y1:A",
                        ← q r"x2:A", ← q r"y2:A"] EDWARDS_NONSINGULAR_DENOMINATORS) THEN
      MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_1 f:A", ← q r"d:A", ← q r"x1:A", ← q r"y1:A",
                        ← q r"x1:A", ← q r"y1:A"] EDWARDS_NONSINGULAR_DENOMINATORS) THEN
      ASM_REWRITE_TAC [RING_1] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"!c:A. c IN ring_carrier f ==> ~(ring_pow f c 2 = d)")
      ASSUME_TAC THENL
       [RULE_ASSUM_TAC (REWRITE_RULE [edwards_nonsingular]) THEN ASM_MESON_TAC [],
        ALL_TAC] THEN
      RULE_ASSUM_TAC (REWRITE_RULE [edwards_curve]) THEN
      REPEAT (FIRST_X_ASSUM (STRIP_ASSUME_TAC o check (is_conj o concl))) THEN
      REPEAT (FIRST_X_ASSUM (MP_TAC o check (fun th => is_eq (concl th)))) THEN
      ASM_SIMP_TAC [RING_MUL_LID, RING_POW] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN
       (← q r"montgomery_point f (edwards_montgomery_isogeny f (x1:A,y1))")
      ASSUME_TAC THENL
       [ASM_SIMP_TAC [EDWARDS_MONTGOMERY_ISOGENY_POINT], ALL_TAC] THEN
      ASM_CASES_TAC (← q r"x1:A = ring_0 f") THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN (← q r"ring_pow f y1 2:A = ring_1 f") ASSUME_TAC THENL
         [RING_TAC,
          ASM_SIMP_TAC [kernel1_lemma] THEN
          REWRITE_TAC [edwards_montgomery_isogeny, montgomery_add]],
        ALL_TAC] THEN
      ASM_CASES_TAC (← q r"x2:A = ring_0 f") THENL
       [FIRST_X_ASSUM SUBST_ALL_TAC THEN
        SUBGOAL_THEN (← q r"ring_pow f y2 2:A = ring_1 f") ASSUME_TAC THENL
         [RING_TAC,
          ASM_SIMP_TAC [kernel2_lemma] THEN
          REWRITE_TAC [edwards_montgomery_isogeny, montgomery_add]],
        ALL_TAC] THEN
      ASM_CASES_TAC
       (← q r"ring_mul f (ring_pow f x1 2) (ring_pow f y2 2):A =
        ring_mul f (ring_pow f x2 2) (ring_pow f y1 2)") THENL
       [ALL_TAC, MATCH_MP_TAC generic_lemma THEN ASM_REWRITE_TAC []] THEN
      MP_TAC (← ISPECL [← q r"f:A ring", ← q r"d:A", ← q r"x1:A", ← q r"y1:A", ← q r"x2:A", ← q r"y2:A"]
        ueq_lemma) THEN
      ASM_REWRITE_TAC [] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST_ALL_TAC)
                                  (DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
      FIRST
       [MATCH_MP_TAC double_lemma THEN ASM_REWRITE_TAC [] THEN NO_TAC,
        COND_REWRITE_TAC [add_neg2_lemma, EDWARDS_MONTGOMERY_ISOGENY_NEG2] THEN
        MATCH_MP_TAC double_lemma THEN ASM_REWRITE_TAC [] THEN NO_TAC,
        COND_REWRITE_TAC [neg_x_lemma, neg_y_lemma] THEN
        COND_REWRITE_TAC [add_neg_lemma] THEN
        MATCH_MP_TAC zerox_lemma THEN ASM_REWRITE_TAC [] THEN RING_TAC]))

  -- @@RETURN BEGIN
  return { EDWARDS_MONTGOMERY_ISOGENY_ADD }
  -- @@RETURN END



/- ------------------------------------------------------------------------- -/
/- Hence the map is a group homomorphism; its kernel consists of the         -/
/- identity and the point (0,-1) of order 2.  (edmont4.ml 604-678)           -/
/- ------------------------------------------------------------------------- -/

structure Edmont4Hom where
  -- @@FIELDS
  GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY : thm
  EDWARDS_MONTGOMERY_ISOGENY_POW : thm
  EDWARDS_MONTGOMERY_ISOGENY_KERNEL : thm
  deriving Inhabited

@[nospecialize]
def setupEdmont4Hom [HolBase] (D : Edmont4Deps) (BEdmont4Basic : Edmont4Basic) (BEdmont4Add : Edmont4Add) :
    ExceptT String IO Edmont4Hom := do
  -- @@SCOPE BEGIN
  let { FIELD_TAC, NOT_RING_CHAR_DIVIDES_TAC, RING_CARRIER_TAC, SET_RULE, .. } := D
  let { EDWARDS_GROUP, FORALL_IN_IMAGE, FORALL_PAIR_THM, GROUP_HOMOMORPHISM,
        GROUP_HOMOMORPHISM_POW, MONTGOMERY_GROUP, NOT_EXISTS_THM, PAIR_EQ, PRIME_2,
        RING_1, RING_CHAR_DIVIDES_PRIME, SUBSET, edwards_curve, edwards_nonsingular,
        montgomery_nonsingular, .. } := D.core1
  let { EDWARDS_MONTGOMERY_ISOGENY, EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE, .. } := BEdmont4Basic
  let { EDWARDS_MONTGOMERY_ISOGENY_ADD, .. } := BEdmont4Add
  -- @@SCOPE END

  let GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY ← prove
   r"!f (d:A).
        field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
        edwards_nonsingular(f,ring_1 f,d) /\ ~(d = ring_0 f)
        ==> group_homomorphism
             (edwards_group(f,ring_1 f,d),
              montgomery_group
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f))
             (edwards_montgomery_isogeny f)"
   (← do
    let s2 ← SET_RULE
     (← q r"(x:(A#A)option) IN montgomery_curve(C:A ring#A#A) <=>
      montgomery_curve C x")
    let s1 ← SET_RULE
     (← q r"x IN edwards_curve(C:A ring#A#A) <=> edwards_curve C x")
    pure (REPEAT STRIP_TAC THEN REWRITE_TAC [GROUP_HOMOMORPHISM] THEN
    MP_TAC (← ISPECL [← q r"f:A ring", ← q r"ring_1 f:A", ← q r"d:A"] EDWARDS_GROUP) THEN
    ASM_REWRITE_TAC [RING_1] THEN DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
    MP_TAC (← ISPECL
     [← q r"f:A ring",
      ← q r"ring_sub f (ring_of_num f 2) (ring_mul f (ring_of_num f 4) d):A",
      ← q r"ring_1 f:A"] MONTGOMERY_GROUP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [RING_1] THEN
      CONJ_TAC THENL [RING_CARRIER_TAC, ALL_TAC] THEN
      REWRITE_TAC [montgomery_nonsingular] THEN
      UNDISCH_TAC (← q r"edwards_nonsingular(f,ring_1 f,d:A)") THEN
      ASM_REWRITE_TAC [edwards_nonsingular, NOT_EXISTS_THM] THEN
      DISCH_THEN (MP_TAC o SPEC (← q r"ring_1 f:A") o CONJUNCT2) THEN
      REWRITE_TAC [RING_1] THEN
      UNDISCH_TAC (← q r"~(ring_char(f:A ring) = 2)") THEN
      ASM_SIMP_TAC [← GSYM RING_CHAR_DIVIDES_PRIME, PRIME_2] THEN
      REPEAT STRIP_TAC THEN FIELD_TAC THEN NOT_RING_CHAR_DIVIDES_TAC,
      DISCH_THEN (fun th => REWRITE_TAC [th])] THEN
    REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN
    REWRITE_TAC [s1] THEN
    REWRITE_TAC [s2] THEN
    ASM_SIMP_TAC [EDWARDS_MONTGOMERY_ISOGENY, EDWARDS_MONTGOMERY_ISOGENY_ADD]))

  let EDWARDS_MONTGOMERY_ISOGENY_POW ← prove
   r"!f (d:A) p n.
        field f /\ ~(ring_char f = 2) /\ d IN ring_carrier f /\
        edwards_nonsingular(f,ring_1 f,d) /\ ~(d = ring_0 f) /\
        p IN group_carrier(edwards_group(f,ring_1 f,d))
        ==> edwards_montgomery_isogeny f
             (group_pow (edwards_group(f,ring_1 f,d)) p n) =
            group_pow
             (montgomery_group
               (f,ring_sub f (ring_of_num f 2)
                             (ring_mul f (ring_of_num f 4) d),
                ring_1 f))
             (edwards_montgomery_isogeny f p) n"
   (← do
    pure (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"f:A ring", ← q r"d:A"]
      GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (MP_TAC o MATCH_MP GROUP_HOMOMORPHISM_POW) THEN
    ASM_SIMP_TAC []))

  let EDWARDS_MONTGOMERY_ISOGENY_KERNEL ← prove
   r"!f (d:A) p.
        field f /\ d IN ring_carrier f /\ edwards_curve(f,ring_1 f,d) p
        ==> (edwards_montgomery_isogeny f p = NONE <=>
             p = (ring_0 f,ring_1 f) \/ p = (ring_0 f,ring_neg f (ring_1 f)))"
   (← do
    pure (REWRITE_TAC [FORALL_PAIR_THM, EDWARDS_MONTGOMERY_ISOGENY_EQ_NONE] THEN
    REWRITE_TAC [edwards_curve, PAIR_EQ] THEN REPEAT STRIP_TAC THEN
    ASM_CASES_TAC (← q r"p1:A = ring_0 f") THEN ASM_REWRITE_TAC [] THEN
    FIELD_TAC))

  -- @@RETURN BEGIN
  return { GROUP_HOMOMORPHISM_EDWARDS_MONTGOMERY_ISOGENY, EDWARDS_MONTGOMERY_ISOGENY_POW,
           EDWARDS_MONTGOMERY_ISOGENY_KERNEL }
  -- @@RETURN END

end HolEC.Edmont4

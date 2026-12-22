/- ========================================================================= -/
/- Basic definitions and properties of complex numbers.                    -/
/- ========================================================================= -/
/- File: HolComplex/ComplexNumbers.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Complex/complexnumbers.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/analysis.ml, Library/transc.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionComplex.ComplexNumbers fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left, so in a proof the rules nearer the end are
  evaluated first.  Where one proof applies two or more rules that print or
  use counters (MESON, ARITH_RULE, INT_ARITH, TAUT, SET_RULE, ...) they are
  bound first, in OCaml's order.
-/

import HolLibrary.Analysis
import HolLibrary.Transc

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolComplex.ComplexNumbers

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ADD_CLAUSES EVEN EXISTS_SIMP FORALL_SIMP MULT_CLAUSES NOT_SUC PAIR_EQ
   POW_2_SQRT_ABS REAL_ABS_NUM REAL_ABS_NZ REAL_ADD_LID REAL_ADD_RID REAL_DIV_1
   REAL_ENTIRE REAL_EQ_NEG2 REAL_INV_0 REAL_INV_MUL REAL_LE_ADD REAL_LE_INV_EQ
   REAL_LE_MUL REAL_LE_SQUARE REAL_LE_SQUARE_ABS REAL_LE_SUB_RADD REAL_MUL_AC
   REAL_MUL_ASSOC REAL_MUL_LID REAL_MUL_LNEG REAL_MUL_LZERO REAL_MUL_RINV
   REAL_MUL_RINV_UNIQ REAL_MUL_RNEG REAL_MUL_RZERO REAL_NEG_0 REAL_NEG_ADD
   REAL_NEG_NEG REAL_POS REAL_POW_2 REAL_POW_INV REAL_SOS_EQ_0 REAL_SUB_RZERO
   SQRT_0 SQRT_1 SQRT_INJ SQRT_MUL SQRT_POS_LE SQRT_POW_2 TRUTH num_RECURSION
   real_abs real_div real_pow real_sub : thm)
  deriving Inhabited

/-- What complexnumbers.ml uses from Session besides theorems. -/
structure ComplexNumbersDeps where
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
  new_type_definition : String → String × String → thm → ExceptT String IO thm
  new_recursive_definition : thm → String → ExceptT String IO thm
  prioritize_real : IO Unit
  prioritize_overload : hol_type → IO Unit
  make_overloadable : String → hol_type → ExceptT String IO Unit
  overload_interface : String → term → ExceptT String IO Unit
  REAL_ARITH : term → ExceptT String IO thm
  REAL_ARITH_TAC : tactic
  REAL_RING : term → ExceptT String IO thm
  REAL_FIELD : term → ExceptT String IO thm
  REAL_RAT_REDUCE_CONV : ioconv
  REAL_RAT_ADD_CONV : ioconv
  REAL_RAT_MUL_CONV : ioconv
  REAL_RAT_EQ_CONV : ioconv
  REAL_RAT_INV_CONV : ioconv
  NNF_CONV : ioconv
  NNFC_CONV : ioconv
  PRENEX_CONV : ioconv
  WEAK_CNF_CONV : ioconv
  CONJ_CANON_CONV : ioconv
  CONDS_CELIM_CONV : ioconv
  ratSyntax : HolMath.CalcInt.RatSyntax  -- calc_int.ml's syntax record
  SEMIRING_NORMALIZERS_CONV : thm → thm → (term → Bool) → ioconv → ioconv → ioconv →
    (term → term → Bool) → ExceptT String IO HolMath.Normalizer.PolynomialConvs  -- normalizer.ml's
  RING_AND_IDEAL_CONV : HolMath.Grobner.RingParms →
    ExceptT String IO ((term → IO (Except String thm)) ×
                       (List term → term → IO (Except String (List term))))  -- grobner.ml's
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
/- Definition of the complex number type; real and imaginary parts; the      -/
/- overloading; modulus, imaginary unit, injection from reals, arithmetic    -/
/- operations; handy rewrites; the crude tactic SIMPLE_COMPLEX_ARITH_TAC.    -/
/- (complexnumbers.ml 1-126)                                                 -/
/- ------------------------------------------------------------------------- -/

structure CNDefs where
  -- @@FIELDS
  complex_tybij_raw : thm
  complex_tybij : thm
  RE_DEF : thm
  IM_DEF : thm
  prioritize_complex : ExceptT String IO Unit
  complex_norm : thm
  ii : thm
  CX_DEF : thm
  complex_neg : thm
  complex_add : thm
  complex_sub : thm
  complex_mul : thm
  complex_inv : thm
  complex_div : thm
  complex_pow : thm
  RE : thm
  IM : thm
  COMPLEX : thm
  COMPLEX_EQ : thm
  SIMPLE_COMPLEX_ARITH_TAC : tactic
  SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm
  deriving Inhabited

@[nospecialize]
def setupCNDefs [HolBase] (D : ComplexNumbersDeps) :
    ExceptT String IO CNDefs := do
  -- @@SCOPE BEGIN
  let { MESON_TAC, REAL_ARITH_TAC, make_overloadable, new_definition,
        new_recursive_definition, new_type_definition, overload_interface,
        prioritize_overload, prioritize_real, .. } := D
  let { PAIR_EQ, num_RECURSION, .. } := D.core1
  -- @@SCOPE END

  prioritize_real

  -- Definition of complex number type.

  let complex_tybij_raw ← do
    let th ← prove
     r"?x:real#real. T"
     (REWRITE_TAC [])
    new_type_definition "complex" ("complex", "coords") th

  let complex_tybij ← REWRITE_RULE [] complex_tybij_raw

  -- Real and imaginary parts of a number.

  let RE_DEF ← new_definition
   r"Re(z) = FST(coords(z))"

  let IM_DEF ← new_definition
   r"Im(z) = SND(coords(z))"

  -- Set up overloading.

  [("+", ← q r"complex_add:complex->complex->complex"),
   ("-", ← q r"complex_sub:complex->complex->complex"),
   ("*", ← q r"complex_mul:complex->complex->complex"),
   ("/", ← q r"complex_div:complex->complex->complex"),
   ("--", ← q r"complex_neg:complex->complex"),
   ("pow", ← q r"complex_pow:complex->num->complex"),
   ("inv", ← q r"complex_inv:complex->complex")].forM (fun (s, t) => overload_interface s t)

  let prioritize_complex : ExceptT String IO Unit ← pure (do
    prioritize_overload (← ExceptT.mk (mk_type "complex" [])))

  -- Complex absolute value (modulus).

  make_overloadable "norm" (← qty "A->real")
  overload_interface "norm" (← q r"complex_norm:complex->real")

  let complex_norm ← new_definition
   r"norm(z) = sqrt(Re(z) pow 2 + Im(z) pow 2)"

  -- Imaginary unit (too inconvenient to use "i"!)

  let ii ← new_definition
   r"ii = complex(&0,&1)"

  -- Injection from reals.

  let CX_DEF ← new_definition
   r"Cx(a) = complex(a,&0)"

  -- Arithmetic operations.

  let complex_neg ← new_definition
   r"--z = complex(--(Re(z)),--(Im(z)))"

  let complex_add ← new_definition
   r"w + z = complex(Re(w) + Re(z),Im(w) + Im(z))"

  let complex_sub ← new_definition
   r"w - z = w + --z"

  let complex_mul ← new_definition
   r"w * z = complex(Re(w) * Re(z) - Im(w) * Im(z),
                   Re(w) * Im(z) + Im(w) * Re(z))"

  let complex_inv ← new_definition
   r"inv(z) = complex(Re(z) / (Re(z) pow 2 + Im(z) pow 2),
                    --(Im(z)) / (Re(z) pow 2 + Im(z) pow 2))"

  let complex_div ← new_definition
   r"w / z = w * inv(z)"

  let complex_pow ← new_recursive_definition num_RECURSION
   r"(x pow 0 = Cx(&1)) /\
   (!n. x pow (SUC n) = x * x pow n)"

  -- Various handy rewrites.

  let RE ← prove
   r"(Re(complex(x,y)) = x)"
   (REWRITE_TAC [RE_DEF, complex_tybij])

  let IM ← prove
   r"Im(complex(x,y)) = y"
   (REWRITE_TAC [IM_DEF, complex_tybij])

  let COMPLEX ← prove
   r"complex(Re(z),Im(z)) = z"
   (REWRITE_TAC [IM_DEF, RE_DEF, complex_tybij])

  let COMPLEX_EQ ← prove
   r"!w z. (w = z) <=> (Re(w) = Re(z)) /\ (Im(w) = Im(z))"
   (REWRITE_TAC [RE_DEF, IM_DEF, ← GSYM PAIR_EQ] THEN MESON_TAC [complex_tybij])

  -- Crude tactic to automate very simple algebraic equivalences.

  let SIMPLE_COMPLEX_ARITH_TAC : tactic ← pure (
    REWRITE_TAC [COMPLEX_EQ, RE, IM, CX_DEF,
                 complex_add, complex_neg, complex_sub, complex_mul] THEN
    REAL_ARITH_TAC)

  let SIMPLE_COMPLEX_ARITH : term → ExceptT String IO thm ← pure (fun tm =>
    ExceptT.mk (HolCore.Tactics.prove HolBase.B tm SIMPLE_COMPLEX_ARITH_TAC))

  -- @@RETURN BEGIN
  return { complex_tybij_raw, complex_tybij, RE_DEF, IM_DEF, prioritize_complex,
           complex_norm, ii, CX_DEF, complex_neg, complex_add, complex_sub, complex_mul,
           complex_inv, complex_div, complex_pow, RE, IM, COMPLEX, COMPLEX_EQ,
           SIMPLE_COMPLEX_ARITH_TAC, SIMPLE_COMPLEX_ARITH }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- Basic algebraic properties that can be proved automatically by            -/
/- SIMPLE_COMPLEX_ARITH_TAC.  (complexnumbers.ml 127-353)                    -/
/- ------------------------------------------------------------------------- -/

structure CNArith where
  -- @@FIELDS
  COMPLEX_ADD_SYM : thm
  COMPLEX_ADD_ASSOC : thm
  COMPLEX_ADD_LID : thm
  COMPLEX_ADD_LINV : thm
  COMPLEX_MUL_SYM : thm
  COMPLEX_MUL_ASSOC : thm
  COMPLEX_MUL_LID : thm
  COMPLEX_ADD_LDISTRIB : thm
  COMPLEX_ADD_AC : thm
  COMPLEX_MUL_AC : thm
  COMPLEX_ADD_RID : thm
  COMPLEX_MUL_RID : thm
  COMPLEX_ADD_RINV : thm
  COMPLEX_ADD_RDISTRIB : thm
  COMPLEX_EQ_ADD_LCANCEL : thm
  COMPLEX_EQ_ADD_RCANCEL : thm
  COMPLEX_MUL_RZERO : thm
  COMPLEX_MUL_LZERO : thm
  COMPLEX_NEG_NEG : thm
  COMPLEX_MUL_RNEG : thm
  COMPLEX_MUL_LNEG : thm
  COMPLEX_NEG_ADD : thm
  COMPLEX_NEG_0 : thm
  COMPLEX_EQ_ADD_LCANCEL_0 : thm
  COMPLEX_EQ_ADD_RCANCEL_0 : thm
  COMPLEX_LNEG_UNIQ : thm
  COMPLEX_RNEG_UNIQ : thm
  COMPLEX_NEG_LMUL : thm
  COMPLEX_NEG_RMUL : thm
  COMPLEX_NEG_MUL2 : thm
  COMPLEX_SUB_ADD : thm
  COMPLEX_SUB_ADD2 : thm
  COMPLEX_SUB_REFL : thm
  COMPLEX_SUB_0 : thm
  COMPLEX_NEG_EQ_0 : thm
  COMPLEX_NEG_SUB : thm
  COMPLEX_ADD_SUB : thm
  COMPLEX_NEG_EQ : thm
  COMPLEX_NEG_MINUS1 : thm
  COMPLEX_SUB_SUB : thm
  COMPLEX_ADD2_SUB2 : thm
  COMPLEX_SUB_LZERO : thm
  COMPLEX_SUB_RZERO : thm
  COMPLEX_SUB_LNEG : thm
  COMPLEX_SUB_RNEG : thm
  COMPLEX_SUB_NEG2 : thm
  COMPLEX_SUB_TRIANGLE : thm
  COMPLEX_EQ_SUB_LADD : thm
  COMPLEX_EQ_SUB_RADD : thm
  COMPLEX_SUB_SUB2 : thm
  COMPLEX_ADD_SUB2 : thm
  COMPLEX_DIFFSQ : thm
  COMPLEX_EQ_NEG2 : thm
  COMPLEX_SUB_LDISTRIB : thm
  COMPLEX_SUB_RDISTRIB : thm
  COMPLEX_MUL_2 : thm
  deriving Inhabited

@[nospecialize]
def setupCNArith [HolBase] (D : ComplexNumbersDeps) (BCNDefs : CNDefs) :
    ExceptT String IO CNArith := do
  -- @@SCOPE BEGIN
  let { SIMPLE_COMPLEX_ARITH_TAC, .. } := BCNDefs
  let _ := D
  -- @@SCOPE END

  -- Basic algebraic properties that can be proved automatically by this.

  let COMPLEX_ADD_SYM ← prove
   r"!x y. x + y = y + x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_ASSOC ← prove
   r"!x y z. x + y + z = (x + y) + z"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_LID ← prove
   r"!x. Cx(&0) + x = x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_LINV ← prove
   r"!x. --x + x = Cx(&0)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_SYM ← prove
   r"!x y. x * y = y * x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_ASSOC ← prove
   r"!x y z. x * y * z = (x * y) * z"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_LID ← prove
   r"!x. Cx(&1) * x = x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_LDISTRIB ← prove
   r"!x y z. x * (y + z) = x * y + x * z"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_AC ← prove
   r"(m + n = n + m) /\ ((m + n) + p = m + n + p) /\ (m + n + p = n + m + p)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_AC ← prove
   r"(m * n = n * m) /\ ((m * n) * p = m * n * p) /\ (m * n * p = n * m * p)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_RID ← prove
   r"!x. x + Cx(&0) = x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_RID ← prove
   r"!x. x * Cx(&1) = x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_RINV ← prove
   r"!x. x + --x = Cx(&0)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_RDISTRIB ← prove
   r"!x y z. (x + y) * z = x * z + y * z"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_EQ_ADD_LCANCEL ← prove
   r"!x y z. (x + y = x + z) <=> (y = z)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_EQ_ADD_RCANCEL ← prove
   r"!x y z. (x + z = y + z) <=> (x = y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_RZERO ← prove
   r"!x. x * Cx(&0) = Cx(&0)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_LZERO ← prove
   r"!x. Cx(&0) * x = Cx(&0)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_NEG ← prove
   r"!x. --(--x) = x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_RNEG ← prove
   r"!x y. x * --y = --(x * y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_LNEG ← prove
   r"!x y. --x * y = --(x * y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_ADD ← prove
   r"!x y. --(x + y) = --x + --y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_0 ← prove
   r"--Cx(&0) = Cx(&0)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_EQ_ADD_LCANCEL_0 ← prove
   r"!x y. (x + y = x) <=> (y = Cx(&0))"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_EQ_ADD_RCANCEL_0 ← prove
   r"!x y. (x + y = y) <=> (x = Cx(&0))"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_LNEG_UNIQ ← prove
   r"!x y. (x + y = Cx(&0)) <=> (x = --y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_RNEG_UNIQ ← prove
   r"!x y. (x + y = Cx(&0)) <=> (y = --x)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_LMUL ← prove
   r"!x y. --(x * y) = --x * y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_RMUL ← prove
   r"!x y. --(x * y) = x * --y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_MUL2 ← prove
   r"!x y. --x * --y = x * y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_ADD ← prove
   r"!x y. x - y + y = x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_ADD2 ← prove
   r"!x y. y + x - y = x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_REFL ← prove
   r"!x. x - x = Cx(&0)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_0 ← prove
   r"!x y. (x - y = Cx(&0)) <=> (x = y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_EQ_0 ← prove
   r"!x. (--x = Cx(&0)) <=> (x = Cx(&0))"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_SUB ← prove
   r"!x y. --(x - y) = y - x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_SUB ← prove
   r"!x y. (x + y) - x = y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_EQ ← prove
   r"!x y. (--x = y) <=> (x = --y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_NEG_MINUS1 ← prove
   r"!x. --x = --Cx(&1) * x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_SUB ← prove
   r"!x y. x - y - x = --y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD2_SUB2 ← prove
   r"!a b c d. (a + b) - (c + d) = a - c + b - d"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_LZERO ← prove
   r"!x. Cx(&0) - x = --x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_RZERO ← prove
   r"!x. x - Cx(&0) = x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_LNEG ← prove
   r"!x y. --x - y = --(x + y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_RNEG ← prove
   r"!x y. x - --y = x + y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_NEG2 ← prove
   r"!x y. --x - --y = y - x"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_TRIANGLE ← prove
   r"!a b c. a - b + b - c = a - c"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_EQ_SUB_LADD ← prove
   r"!x y z. (x = y - z) <=> (x + z = y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_EQ_SUB_RADD ← prove
   r"!x y z. (x - y = z) <=> (x = z + y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_SUB2 ← prove
   r"!x y. x - (x - y) = y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_ADD_SUB2 ← prove
   r"!x y. x - (x + y) = --y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_DIFFSQ ← prove
   r"!x y. (x + y) * (x - y) = x * x - y * y"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_EQ_NEG2 ← prove
   r"!x y. (--x = --y) <=> (x = y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_LDISTRIB ← prove
   r"!x y z. x * (y - z) = x * y - x * z"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_SUB_RDISTRIB ← prove
   r"!x y z. (x - y) * z = x * z - y * z"
   SIMPLE_COMPLEX_ARITH_TAC

  let COMPLEX_MUL_2 ← prove
   r"!x. &2 * x = x + x"
   SIMPLE_COMPLEX_ARITH_TAC

  -- @@RETURN BEGIN
  return { COMPLEX_ADD_SYM, COMPLEX_ADD_ASSOC, COMPLEX_ADD_LID, COMPLEX_ADD_LINV,
           COMPLEX_MUL_SYM, COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID, COMPLEX_ADD_LDISTRIB,
           COMPLEX_ADD_AC, COMPLEX_MUL_AC, COMPLEX_ADD_RID, COMPLEX_MUL_RID,
           COMPLEX_ADD_RINV, COMPLEX_ADD_RDISTRIB, COMPLEX_EQ_ADD_LCANCEL,
           COMPLEX_EQ_ADD_RCANCEL, COMPLEX_MUL_RZERO, COMPLEX_MUL_LZERO, COMPLEX_NEG_NEG,
           COMPLEX_MUL_RNEG, COMPLEX_MUL_LNEG, COMPLEX_NEG_ADD, COMPLEX_NEG_0,
           COMPLEX_EQ_ADD_LCANCEL_0, COMPLEX_EQ_ADD_RCANCEL_0, COMPLEX_LNEG_UNIQ,
           COMPLEX_RNEG_UNIQ, COMPLEX_NEG_LMUL, COMPLEX_NEG_RMUL, COMPLEX_NEG_MUL2,
           COMPLEX_SUB_ADD, COMPLEX_SUB_ADD2, COMPLEX_SUB_REFL, COMPLEX_SUB_0,
           COMPLEX_NEG_EQ_0, COMPLEX_NEG_SUB, COMPLEX_ADD_SUB, COMPLEX_NEG_EQ,
           COMPLEX_NEG_MINUS1, COMPLEX_SUB_SUB, COMPLEX_ADD2_SUB2, COMPLEX_SUB_LZERO,
           COMPLEX_SUB_RZERO, COMPLEX_SUB_LNEG, COMPLEX_SUB_RNEG, COMPLEX_SUB_NEG2,
           COMPLEX_SUB_TRIANGLE, COMPLEX_EQ_SUB_LADD, COMPLEX_EQ_SUB_RADD,
           COMPLEX_SUB_SUB2, COMPLEX_ADD_SUB2, COMPLEX_DIFFSQ, COMPLEX_EQ_NEG2,
           COMPLEX_SUB_LDISTRIB, COMPLEX_SUB_RDISTRIB, COMPLEX_MUL_2 }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- Homomorphic embedding properties for Cx; a convenient lemma; powers;      -/
/- norms (aka "moduli"); complex conjugate, an automorphism.                 -/
/- (complexnumbers.ml 355-645)                                               -/
/- ------------------------------------------------------------------------- -/

structure CNNorm where
  -- @@FIELDS
  CX_INJ : thm
  CX_NEG : thm
  CX_INV : thm
  CX_ADD : thm
  CX_SUB : thm
  CX_MUL : thm
  CX_DIV : thm
  CX_POW : thm
  CX_ABS : thm
  COMPLEX_NORM_CX : thm
  COMPLEX_ENTIRE : thm
  COMPLEX_POW_ADD : thm
  COMPLEX_POW_POW : thm
  COMPLEX_POW_1 : thm
  COMPLEX_POW_2 : thm
  COMPLEX_POW_NEG : thm
  COMPLEX_POW_ONE : thm
  COMPLEX_POW_MUL : thm
  COMPLEX_POW_II_2 : thm
  COMPLEX_POW_EQ_0 : thm
  COMPLEX_NORM_POS : thm
  COMPLEX_ABS_NORM : thm
  COMPLEX_NORM_ZERO : thm
  COMPLEX_NORM_NUM : thm
  COMPLEX_NORM_0 : thm
  COMPLEX_NORM_NZ : thm
  COMPLEX_NORM_NEG : thm
  COMPLEX_NORM_MUL : thm
  COMPLEX_NORM_POW : thm
  COMPLEX_NORM_INV : thm
  COMPLEX_NORM_DIV : thm
  COMPLEX_NORM_TRIANGLE : thm
  COMPLEX_NORM_TRIANGLE_SUB : thm
  COMPLEX_NORM_ABS_NORM : thm
  cnj : thm
  CNJ_INJ : thm
  CNJ_CNJ : thm
  CNJ_CX : thm
  COMPLEX_NORM_CNJ : thm
  CNJ_NEG : thm
  CNJ_INV : thm
  CNJ_ADD : thm
  CNJ_SUB : thm
  CNJ_MUL : thm
  CNJ_DIV : thm
  CNJ_POW : thm
  deriving Inhabited

@[nospecialize]
def setupCNNorm [HolBase] (D : ComplexNumbersDeps) (BCNDefs : CNDefs) (BCNArith : CNArith) :
    ExceptT String IO CNNorm := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC,
        REAL_RAT_REDUCE_CONV, REAL_RING, TAUT, new_definition, num_CONV, .. } := D
  let { ADD_CLAUSES, EVEN, MULT_CLAUSES, NOT_SUC, POW_2_SQRT_ABS, REAL_ABS_NUM,
        REAL_ABS_NZ, REAL_ADD_LID, REAL_ADD_RID, REAL_ENTIRE, REAL_EQ_NEG2, REAL_INV_0,
        REAL_INV_MUL, REAL_LE_ADD, REAL_LE_INV_EQ, REAL_LE_MUL, REAL_LE_SQUARE,
        REAL_LE_SQUARE_ABS, REAL_LE_SUB_RADD, REAL_MUL_AC, REAL_MUL_ASSOC,
        REAL_MUL_LID, REAL_MUL_LNEG, REAL_MUL_LZERO, REAL_MUL_RINV, REAL_MUL_RINV_UNIQ,
        REAL_MUL_RNEG, REAL_MUL_RZERO, REAL_NEG_0, REAL_NEG_ADD, REAL_NEG_NEG,
        REAL_POS, REAL_POW_2, REAL_SOS_EQ_0, REAL_SUB_RZERO, SQRT_0, SQRT_1, SQRT_INJ,
        SQRT_MUL, SQRT_POS_LE, SQRT_POW_2, real_abs, real_div, real_pow, real_sub, .. } := D.core1
  let { COMPLEX_EQ, CX_DEF, IM, RE, SIMPLE_COMPLEX_ARITH_TAC, complex_add, complex_div,
        complex_inv, complex_mul, complex_neg, complex_norm, complex_pow, complex_sub,
        ii, .. } := BCNDefs
  let { COMPLEX_ADD_ASSOC, COMPLEX_ADD_RID, COMPLEX_ADD_RINV, COMPLEX_MUL_AC,
        COMPLEX_MUL_ASSOC, COMPLEX_MUL_LID, COMPLEX_MUL_LNEG, COMPLEX_MUL_RID,
        COMPLEX_MUL_RNEG, COMPLEX_NEG_NEG, COMPLEX_NEG_SUB, .. } := BCNArith
  -- @@SCOPE END

  -- Homomorphic embedding properties for Cx mapping.

  let CX_INJ ← prove
   r"!x y. (Cx(x) = Cx(y)) <=> (x = y)"
   (REWRITE_TAC [CX_DEF, COMPLEX_EQ, RE, IM])

  let CX_NEG ← prove
   r"!x. Cx(--x) = --(Cx(x))"
   (REWRITE_TAC [CX_DEF, complex_neg, RE, IM, REAL_NEG_0])

  let CX_INV ← prove
   r"!x. Cx(inv x) = inv(Cx x)"
   (← do
    pure (GEN_TAC THEN
    REWRITE_TAC [CX_DEF, complex_inv, RE, IM] THEN
    REWRITE_TAC [real_div, REAL_NEG_0, REAL_MUL_LZERO] THEN
    REWRITE_TAC [COMPLEX_EQ, REAL_POW_2, REAL_MUL_RZERO, RE, IM] THEN
    REWRITE_TAC [REAL_ADD_RID, REAL_INV_MUL] THEN
    ASM_CASES_TAC (← q r"x = &0") THEN
    ASM_REWRITE_TAC [REAL_INV_0, REAL_MUL_LZERO] THEN
    REWRITE_TAC [REAL_MUL_ASSOC] THEN
    GEN_REWRITE_TAC LAND_CONV [← GSYM REAL_MUL_LID] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC [REAL_MUL_RINV]))

  let CX_ADD ← prove
   r"!x y. Cx(x + y) = Cx(x) + Cx(y)"
   (REWRITE_TAC [CX_DEF, complex_add, RE, IM, REAL_ADD_LID])

  let CX_SUB ← prove
   r"!x y. Cx(x - y) = Cx(x) - Cx(y)"
   (REWRITE_TAC [complex_sub, real_sub, CX_ADD, CX_NEG])

  let CX_MUL ← prove
   r"!x y. Cx(x * y) = Cx(x) * Cx(y)"
   (REWRITE_TAC [CX_DEF, complex_mul, RE, IM, REAL_MUL_LZERO, REAL_MUL_RZERO] THEN
    REWRITE_TAC [REAL_SUB_RZERO, REAL_ADD_RID])

  let CX_DIV ← prove
   r"!x y. Cx(x / y) = Cx(x) / Cx(y)"
   (REWRITE_TAC [complex_div, real_div, CX_MUL, CX_INV])

  let CX_POW ← prove
   r"!x n. Cx(x pow n) = Cx(x) pow n"
   (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [complex_pow, real_pow, CX_MUL])

  let CX_ABS ← prove
   r"!x. Cx(abs x) = Cx(norm(Cx(x)))"
   (REWRITE_TAC [CX_DEF, complex_norm, COMPLEX_EQ, RE, IM] THEN
    REWRITE_TAC [REAL_POW_2, REAL_MUL_LZERO, REAL_ADD_RID] THEN
    REWRITE_TAC [← GSYM REAL_POW_2, POW_2_SQRT_ABS])

  let COMPLEX_NORM_CX ← prove
   r"!x. norm(Cx(x)) = abs(x)"
   (REWRITE_TAC [← GSYM CX_INJ, CX_ABS])
  -- (rebound at .ml 475, as in the .ml)
  let _ := COMPLEX_NORM_CX

  -- A convenient lemma that we need a few times below.

  let COMPLEX_ENTIRE ← prove
   r"!x y. (x * y = Cx(&0)) <=> (x = Cx(&0)) \/ (y = Cx(&0))"
   (REWRITE_TAC [COMPLEX_EQ, complex_mul, RE, IM, CX_DEF, ← GSYM REAL_SOS_EQ_0] THEN
    CONV_TAC REAL_RING)

  -- Powers.

  let COMPLEX_POW_ADD ← prove
   r"!x m n. x pow (m + n) = x pow m * x pow n"
   (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [ADD_CLAUSES, complex_pow,
                     COMPLEX_MUL_LID, COMPLEX_MUL_ASSOC])

  let COMPLEX_POW_POW ← prove
   r"!x m n. (x pow m) pow n = x pow (m * n)"
   (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [complex_pow, MULT_CLAUSES, COMPLEX_POW_ADD])

  let COMPLEX_POW_1 ← prove
   r"!x. x pow 1 = x"
   (← do
    pure (REWRITE_TAC [← ExceptT.mk (num_CONV (← q r"1"))] THEN
    REWRITE_TAC [complex_pow, COMPLEX_MUL_RID]))

  let COMPLEX_POW_2 ← prove
   r"!x. x pow 2 = x * x"
   (← do
    pure (REWRITE_TAC [← ExceptT.mk (num_CONV (← q r"2"))] THEN
    REWRITE_TAC [complex_pow, COMPLEX_POW_1]))

  let COMPLEX_POW_NEG ← prove
   r"!x n. (--x) pow n = if EVEN n then x pow n else --(x pow n)"
   (← do
    pure (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [complex_pow, EVEN] THEN
    ASM_CASES_TAC (← q r"EVEN n") THEN
    ASM_REWRITE_TAC [COMPLEX_MUL_RNEG, COMPLEX_MUL_LNEG, COMPLEX_NEG_NEG]))

  let COMPLEX_POW_ONE ← prove
   r"!n. Cx(&1) pow n = Cx(&1)"
   (INDUCT_TAC THEN ASM_REWRITE_TAC [complex_pow, COMPLEX_MUL_LID])

  let COMPLEX_POW_MUL ← prove
   r"!x y n. (x * y) pow n = (x pow n) * (y pow n)"
   (GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [complex_pow, COMPLEX_MUL_LID, COMPLEX_MUL_AC])

  let COMPLEX_POW_II_2 ← prove
   r"ii pow 2 = --Cx(&1)"
   (REWRITE_TAC [ii, COMPLEX_POW_2, complex_mul, CX_DEF, RE, IM, complex_neg] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV)

  let COMPLEX_POW_EQ_0 ← prove
   r"!x n. (x pow n = Cx(&0)) <=> (x = Cx(&0)) /\ ~(n = 0)"
   (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [NOT_SUC, complex_pow, COMPLEX_ENTIRE] THENL
     [SIMPLE_COMPLEX_ARITH_TAC, CONV_TAC TAUT])

  -- Norms (aka "moduli").

  let COMPLEX_NORM_CX ← prove
   r"!x. norm(Cx x) = abs(x)"
   (GEN_TAC THEN REWRITE_TAC [complex_norm, CX_DEF, RE, IM] THEN
    REWRITE_TAC [REAL_POW_2, REAL_MUL_LZERO, REAL_ADD_RID] THEN
    REWRITE_TAC [← GSYM REAL_POW_2, POW_2_SQRT_ABS])

  let COMPLEX_NORM_POS ← prove
   r"!z. &0 <= norm(z)"
   (SIMP_TAC [complex_norm, SQRT_POS_LE, REAL_POW_2,
              REAL_LE_SQUARE, REAL_LE_ADD])

  let COMPLEX_ABS_NORM ← prove
   r"!z. abs(norm z) = norm z"
   (REWRITE_TAC [real_abs, COMPLEX_NORM_POS])

  let COMPLEX_NORM_ZERO ← prove
   r"!z. (norm z = &0) <=> (z = Cx(&0))"
   (← do
    pure (GEN_TAC THEN REWRITE_TAC [complex_norm] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [← GSYM SQRT_0] THEN
    SIMP_TAC [REAL_POW_2, REAL_LE_SQUARE, REAL_LE_ADD, REAL_POS, SQRT_INJ] THEN
    REWRITE_TAC [COMPLEX_EQ, RE, IM, CX_DEF] THEN
    SIMP_TAC [REAL_LE_SQUARE, ← REAL_ARITH
     (← q r"&0 <= x /\ &0 <= y ==> ((x + y = &0) <=> (x = &0) /\ (y = &0))")] THEN
    REWRITE_TAC [REAL_ENTIRE]))

  let COMPLEX_NORM_NUM ← prove
   r"norm(Cx(&n)) = &n"
   (REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NUM])

  let COMPLEX_NORM_0 ← prove
   r"norm(Cx(&0)) = &0"
   (MESON_TAC [COMPLEX_NORM_ZERO])

  let COMPLEX_NORM_NZ ← prove
   r"!z. &0 < norm(z) <=> ~(z = Cx(&0))"
   (MESON_TAC [COMPLEX_NORM_ZERO, COMPLEX_ABS_NORM, REAL_ABS_NZ])

  let COMPLEX_NORM_NEG ← prove
   r"!z. norm(--z) = norm(z)"
   (REWRITE_TAC [complex_neg, complex_norm, REAL_POW_2, RE, IM] THEN
    GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC)

  let COMPLEX_NORM_MUL ← prove
   r"!w z. norm(w * z) = norm(w) * norm(z)"
   (REPEAT GEN_TAC THEN
    REWRITE_TAC [complex_norm, complex_mul, RE, IM] THEN
    SIMP_TAC [← GSYM SQRT_MUL, REAL_POW_2, REAL_LE_ADD, REAL_LE_SQUARE] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC)

  let COMPLEX_NORM_POW ← prove
   r"!z n. norm(z pow n) = norm(z) pow n"
   (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [complex_pow, real_pow, COMPLEX_NORM_NUM, COMPLEX_NORM_MUL])

  let COMPLEX_NORM_INV ← prove
   r"!z. norm(inv z) = inv(norm z)"
   (← do
    -- right to left: the AC, then the ASM_CASES_TAC quotation, the REAL_ARITH
    let ac ← AC REAL_MUL_AC (← q r"a * a * b * b:real = (a * b) * (a * b)")
    let c0 ← q r"Re z * Re z + Im z * Im z = &0"
    let r0 ← REAL_ARITH (← q r"(r * d) * r * d + (--i * d) * --i * d =
                          (r * r + i * i) * d * d:real")
    pure (GEN_TAC THEN REWRITE_TAC [complex_norm, complex_inv, RE, IM] THEN
    REWRITE_TAC [REAL_POW_2, real_div] THEN
    REWRITE_TAC [r0] THEN
    ASM_CASES_TAC c0 THENL
     [ASM_REWRITE_TAC [REAL_INV_0, SQRT_0, REAL_MUL_LZERO], ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_MUL_RINV_UNIQ THEN
    SIMP_TAC [← GSYM SQRT_MUL, REAL_LE_MUL, REAL_LE_INV_EQ, REAL_LE_ADD,
              REAL_LE_SQUARE] THEN
    ONCE_REWRITE_TAC [ac] THEN
    ASM_SIMP_TAC [REAL_MUL_RINV, REAL_MUL_LID, SQRT_1]))

  let COMPLEX_NORM_DIV ← prove
   r"!w z. norm(w / z) = norm(w) / norm(z)"
   (REWRITE_TAC [complex_div, real_div, COMPLEX_NORM_INV, COMPLEX_NORM_MUL])

  let COMPLEX_NORM_TRIANGLE ← prove
   r"!w z. norm(w + z) <= norm(w) + norm(z)"
   (← do
    -- right to left: the REAL_ARITHs from the last
    let r5 ← REAL_ARITH
     (← q r"(rw * rz + iw * iz) * (rw * rz + iw * iz) <=
      (rw * rw + iw * iw) * (rz * rz + iz * iz) <=>
      &0 <= (rw * iz - rz * iw) * (rw * iz - rz * iw)")
    let r4 ← REAL_ARITH (← q r"&0 <= y /\ abs(x) <= abs(y) ==> x <= y")
    let r3 ← REAL_ARITH
     (← q r"(rw + rz) * (rw + rz) + (iw + iz) * (iw + iz) <=
      (rw * rw + iw * iw) + (rz * rz + iz * iz) + &2 * other <=>
      rw * rz + iw * iz <= other")
    let r2 ← REAL_ARITH
      (← q r"(a + b) * (a + b) = a * a + b * b + &2 * a * b")
    let r1 ← REAL_ARITH (← q r"&0 <= y /\ abs(x) <= abs(y) ==> x <= y")
    pure (REPEAT GEN_TAC THEN REWRITE_TAC [complex_norm, complex_add, RE, IM] THEN
    MATCH_MP_TAC r1 THEN
    SIMP_TAC [SQRT_POS_LE, REAL_POW_2, REAL_LE_ADD, REAL_LE_SQUARE,
              REAL_LE_SQUARE_ABS, SQRT_POW_2] THEN
    GEN_REWRITE_TAC RAND_CONV [r2] THEN
    REWRITE_TAC [← GSYM REAL_POW_2] THEN
    SIMP_TAC [SQRT_POW_2, REAL_POW_2, REAL_LE_ADD, REAL_LE_SQUARE] THEN
    REWRITE_TAC [r3] THEN
    SIMP_TAC [← GSYM SQRT_MUL, REAL_POW_2, REAL_LE_ADD, REAL_LE_SQUARE] THEN
    MATCH_MP_TAC r4 THEN
    SIMP_TAC [SQRT_POS_LE, REAL_POW_2, REAL_LE_ADD, REAL_LE_SQUARE,
              REAL_LE_SQUARE_ABS, SQRT_POW_2, REAL_LE_MUL] THEN
    REWRITE_TAC [r5] THEN
    REWRITE_TAC [REAL_LE_SQUARE]))

  let COMPLEX_NORM_TRIANGLE_SUB ← prove
   r"!w z. norm(w) <= norm(w + z) + norm(z)"
   (MESON_TAC [COMPLEX_NORM_TRIANGLE, COMPLEX_NORM_NEG, COMPLEX_ADD_ASSOC,
               COMPLEX_ADD_RINV, COMPLEX_ADD_RID])

  let COMPLEX_NORM_ABS_NORM ← prove
   r"!w z. abs(norm w - norm z) <= norm(w - z)"
   (← do
    pure (REPEAT GEN_TAC THEN
    MATCH_MP_TAC (← REAL_ARITH
     (← q r"a - b <= x /\ b - a <= x ==> abs(a - b) <= x:real")) THEN
    MESON_TAC [COMPLEX_NEG_SUB, COMPLEX_NORM_NEG, REAL_LE_SUB_RADD, complex_sub,
               COMPLEX_NORM_TRIANGLE_SUB]))

  -- Complex conjugate.

  let cnj ← new_definition
   r"cnj(z) = complex(Re(z),--(Im(z)))"

  -- Conjugation is an automorphism.

  let CNJ_INJ ← prove
   r"!w z. (cnj(w) = cnj(z)) <=> (w = z)"
   (REWRITE_TAC [cnj, COMPLEX_EQ, RE, IM, REAL_EQ_NEG2])

  let CNJ_CNJ ← prove
   r"!z. cnj(cnj z) = z"
   (REWRITE_TAC [cnj, COMPLEX_EQ, RE, IM, REAL_NEG_NEG])

  let CNJ_CX ← prove
   r"!x. cnj(Cx x) = Cx x"
   (REWRITE_TAC [cnj, COMPLEX_EQ, CX_DEF, REAL_NEG_0, RE, IM])

  let COMPLEX_NORM_CNJ ← prove
   r"!z. norm(cnj z) = norm(z)"
   (REWRITE_TAC [complex_norm, cnj, REAL_POW_2] THEN
    REWRITE_TAC [REAL_MUL_LNEG, REAL_MUL_RNEG, RE, IM, REAL_NEG_NEG])

  let CNJ_NEG ← prove
   r"!z. cnj(--z) = --(cnj z)"
   (REWRITE_TAC [cnj, complex_neg, COMPLEX_EQ, RE, IM])

  let CNJ_INV ← prove
   r"!z. cnj(inv z) = inv(cnj z)"
   (REWRITE_TAC [cnj, complex_inv, COMPLEX_EQ, RE, IM] THEN
    REWRITE_TAC [real_div, REAL_NEG_NEG, REAL_POW_2,
                 REAL_MUL_LNEG, REAL_MUL_RNEG])

  let CNJ_ADD ← prove
   r"!w z. cnj(w + z) = cnj(w) + cnj(z)"
   (REWRITE_TAC [cnj, complex_add, COMPLEX_EQ, RE, IM] THEN
    REWRITE_TAC [REAL_NEG_ADD, REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG])

  let CNJ_SUB ← prove
   r"!w z. cnj(w - z) = cnj(w) - cnj(z)"
   (REWRITE_TAC [complex_sub, CNJ_ADD, CNJ_NEG])

  let CNJ_MUL ← prove
   r"!w z. cnj(w * z) = cnj(w) * cnj(z)"
   (REWRITE_TAC [cnj, complex_mul, COMPLEX_EQ, RE, IM] THEN
    REWRITE_TAC [REAL_NEG_ADD, REAL_MUL_LNEG, REAL_MUL_RNEG, REAL_NEG_NEG])

  let CNJ_DIV ← prove
   r"!w z. cnj(w / z) = cnj(w) / cnj(z)"
   (REWRITE_TAC [complex_div, CNJ_MUL, CNJ_INV])

  let CNJ_POW ← prove
   r"!z n. cnj(z pow n) = cnj(z) pow n"
   (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [complex_pow, CNJ_MUL, CNJ_CX])

  -- @@RETURN BEGIN
  return { CX_INJ, CX_NEG, CX_INV, CX_ADD, CX_SUB, CX_MUL, CX_DIV, CX_POW, CX_ABS,
           COMPLEX_NORM_CX, COMPLEX_ENTIRE, COMPLEX_POW_ADD, COMPLEX_POW_POW,
           COMPLEX_POW_1, COMPLEX_POW_2, COMPLEX_POW_NEG, COMPLEX_POW_ONE,
           COMPLEX_POW_MUL, COMPLEX_POW_II_2, COMPLEX_POW_EQ_0, COMPLEX_NORM_POS,
           COMPLEX_ABS_NORM, COMPLEX_NORM_ZERO, COMPLEX_NORM_NUM, COMPLEX_NORM_0,
           COMPLEX_NORM_NZ, COMPLEX_NORM_NEG, COMPLEX_NORM_MUL, COMPLEX_NORM_POW,
           COMPLEX_NORM_INV, COMPLEX_NORM_DIV, COMPLEX_NORM_TRIANGLE,
           COMPLEX_NORM_TRIANGLE_SUB, COMPLEX_NORM_ABS_NORM, cnj, CNJ_INJ, CNJ_CNJ,
           CNJ_CX, COMPLEX_NORM_CNJ, CNJ_NEG, CNJ_INV, CNJ_ADD, CNJ_SUB, CNJ_MUL,
           CNJ_DIV, CNJ_POW }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- Complex rational constants; conversions on them; the polynomial           -/
/- normalizer; the complex ring procedure; basic properties of inverses; the -/
/- complex field procedure; properties of inverses and division.             -/
/- (complexnumbers.ml 646-912)                                               -/
/- ------------------------------------------------------------------------- -/

/-- What `COMPLEX_POLY_CONV` (complexnumbers.ml 725) binds before its
    `let rec`, with the conversions it calls. -/
structure CnPolyConvEnv where
  neg_tm : term
  inv_tm : term
  add_tm : term
  sub_tm : term
  mul_tm : term
  div_tm : term
  pow_tm : term
  div_conv : ioconv
  is_complex_const : term → Bool
  COMPLEX_POLY_NEG_CONV : ioconv
  COMPLEX_POLY_ADD_CONV : ioconv
  COMPLEX_POLY_SUB_CONV : ioconv
  COMPLEX_POLY_MUL_CONV : ioconv
  COMPLEX_POLY_POW_CONV : ioconv
  COMPLEX_RAT_INV_CONV : ioconv

/-- The `let rec COMPLEX_POLY_CONV tm` of complexnumbers.ml 734-759.  In the
    `MK_COMB` case OCaml evaluates the pair right to left: `r` first. -/
partial def COMPLEX_POLY_CONV_rec [HolBase] (E : CnPolyConvEnv) : ioconv :=
  fun tm => ExceptT.run do
  let COMPLEX_POLY_CONV := COMPLEX_POLY_CONV_rec E
  if !(is_comb tm) || E.is_complex_const tm then return REFL tm
  let (lop, r) ← liftExcept (dest_comb tm)
  if lop == E.neg_tm then
    let th1 ← AP_TERM lop (← ExceptT.mk (COMPLEX_POLY_CONV r))
    HolLight.TRANS th1 (← ExceptT.mk (E.COMPLEX_POLY_NEG_CONV (← liftExcept (rand (concl th1)))))
  else if lop == E.inv_tm then
    let th1 ← AP_TERM lop (← ExceptT.mk (COMPLEX_POLY_CONV r))
    HolLight.TRANS th1 (← ExceptT.mk (TRY_CONV E.COMPLEX_RAT_INV_CONV (← liftExcept (rand (concl th1)))))
  else if !(is_comb lop) then return REFL tm
  else
  let (op, l) ← liftExcept (dest_comb lop)
  if op == E.pow_tm then
    let th1 ← AP_THM (← AP_TERM op (← ExceptT.mk (COMPLEX_POLY_CONV l))) r
    HolLight.TRANS th1 (← ExceptT.mk (TRY_CONV E.COMPLEX_POLY_POW_CONV (← liftExcept (rand (concl th1)))))
  else if op == E.add_tm || op == E.mul_tm || op == E.sub_tm then
    let thr ← ExceptT.mk (COMPLEX_POLY_CONV r)
    let th1 ← MK_COMB (← AP_TERM op (← ExceptT.mk (COMPLEX_POLY_CONV l)), thr)
    let fn := if op == E.add_tm then E.COMPLEX_POLY_ADD_CONV
              else if op == E.mul_tm then E.COMPLEX_POLY_MUL_CONV
              else E.COMPLEX_POLY_SUB_CONV
    HolLight.TRANS th1 (← ExceptT.mk (fn (← liftExcept (rand (concl th1)))))
  else if op == E.div_tm then
    let th1 ← ExceptT.mk (E.div_conv tm)
    HolLight.TRANS th1 (← ExceptT.mk (COMPLEX_POLY_CONV (← liftExcept (rand (concl th1)))))
  else return REFL tm

structure CNRing where
  -- @@FIELDS
  is_complex_const : term → Bool
  dest_complex_const : term → Except String Rat
  mk_complex_const : Rat → Except String term
  COMPLEX_RAT_MUL_CONV : ioconv
  COMPLEX_RAT_ADD_CONV : ioconv
  COMPLEX_RAT_EQ_CONV : ioconv
  COMPLEX_RAT_POW_CONV : ioconv
  COMPLEX_POLY_CLAUSES : thm
  COMPLEX_POLY_NEG_CLAUSES : thm
  COMPLEX_POLY_NEG_CONV : ioconv
  COMPLEX_POLY_ADD_CONV : ioconv
  COMPLEX_POLY_SUB_CONV : ioconv
  COMPLEX_POLY_MUL_CONV : ioconv
  COMPLEX_POLY_POW_CONV : ioconv
  COMPLEX_POLY_CONV : ioconv
  COMPLEX_RAT_INV_CONV : ioconv
  COMPLEX_MUL_LINV : thm
  COMPLEX_MUL_RINV : thm
  COMPLEX_RING : (term → IO (Except String thm))
  complex_ideal_cofactors : (List term → term → IO (Except String (List term)))
  COMPLEX_INV_0 : thm
  COMPLEX_INV_MUL : thm
  COMPLEX_INV_1 : thm
  COMPLEX_POW_INV : thm
  COMPLEX_INV_INV : thm
  COMPLEX_FIELD : term → IO (Except String thm)
  COMPLEX_POW_DIV : thm
  COMPLEX_DIV_REFL : thm
  COMPLEX_EQ_MUL_LCANCEL : thm
  COMPLEX_EQ_MUL_RCANCEL : thm
  COMPLEX_MUL_RINV_UNIQ : thm
  COMPLEX_MUL_LINV_UNIQ : thm
  COMPLEX_DIV_LMUL : thm
  COMPLEX_DIV_RMUL : thm
  deriving Inhabited

@[nospecialize]
def setupCNRing [HolBase] (D : ComplexNumbersDeps) (BCNDefs : CNDefs) (BCNArith : CNArith) (BCNNorm : CNNorm) :
    ExceptT String IO CNRing := do
  -- @@SCOPE BEGIN
  let { CONDS_CELIM_CONV, CONJ_CANON_CONV, INDUCT_TAC, MESON, MESON_TAC, NNFC_CONV,
        NNF_CONV, PRENEX_CONV, REAL_FIELD, REAL_RAT_ADD_CONV, REAL_RAT_EQ_CONV,
        REAL_RAT_INV_CONV, REAL_RAT_MUL_CONV, REAL_RAT_REDUCE_CONV,
        RING_AND_IDEAL_CONV, SEMIRING_NORMALIZERS_CONV, TAUT, WEAK_CNF_CONV, ratSyntax, .. } := D
  let { EXISTS_SIMP, FORALL_SIMP, REAL_DIV_1, REAL_MUL_LZERO, REAL_NEG_0, REAL_POW_INV,
        REAL_SOS_EQ_0, TRUTH, real_div, .. } := D.core1
  let { COMPLEX_EQ, CX_DEF, IM, RE, SIMPLE_COMPLEX_ARITH, SIMPLE_COMPLEX_ARITH_TAC,
        complex_div, complex_inv, complex_mul, complex_pow, .. } := BCNDefs
  let { COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO, COMPLEX_MUL_SYM, COMPLEX_SUB_0, .. } := BCNArith
  let { COMPLEX_ENTIRE, COMPLEX_POW_MUL, CX_ADD, CX_INJ, CX_INV, CX_MUL, CX_POW, .. } := BCNNorm
  -- @@SCOPE END

  -- Conversion of (complex-type) rational constant to ML rational number.

  let is_complex_const : term → Bool ← do
    let cx_tm ← q r"Cx"
    pure (fun (tm : term) =>
      is_comb tm &&
      match dest_comb tm with
      | .ok (l, r) => l == cx_tm && HolMath.CalcInt.is_ratconst r
      | .error _ => false)

  let dest_complex_const : term → Except String Rat ← do
    let cx_tm ← q r"Cx"
    pure (fun (tm : term) => do
      let (l, r) ← dest_comb tm
      if l == cx_tm then HolMath.CalcInt.rat_of_term r
      else throw "dest_complex_const")

  let mk_complex_const : Rat → Except String term ← do
    let cx_tm ← q r"Cx"
    pure (fun (r : Rat) => do
      mk_comb cx_tm (← HolMath.CalcInt.term_of_rat ratSyntax r))

  -- Conversions to perform operations if coefficients are rational constants.

  let COMPLEX_RAT_MUL_CONV : ioconv ← pure (
    (← GEN_REWRITE_CONV_NET id [← GSYM CX_MUL]) THENC RAND_CONV REAL_RAT_MUL_CONV)

  let COMPLEX_RAT_ADD_CONV : ioconv ← pure (
    (← GEN_REWRITE_CONV_NET id [← GSYM CX_ADD]) THENC RAND_CONV REAL_RAT_ADD_CONV)

  let COMPLEX_RAT_EQ_CONV : ioconv ← pure (
    (← GEN_REWRITE_CONV_NET id [CX_INJ]) THENC REAL_RAT_EQ_CONV)

  let COMPLEX_RAT_POW_CONV : ioconv ← do
    let x_tm ← q r"x:real"
    let n_tm ← q r"n:num"
    let pth ← SYM (← SPECL [x_tm, n_tm] CX_POW)
    pure (fun tm => ExceptT.run do
      let (lop, r) ← liftExcept (dest_comb tm)
      let (_op, bod) ← liftExcept (dest_comb lop)
      let th1 ← INST [(← liftExcept (rand bod), x_tm), (r, n_tm)] pth
      let (tm1, tm2) ← liftExcept (dest_comb (concl th1))
      if (← liftExcept (rand tm1)) != tm then throw "COMPLEX_RAT_POW_CONV" else
      let (tm3, tm4) ← liftExcept (dest_comb tm2)
      HolLight.TRANS th1 (← AP_TERM tm3 (← ExceptT.mk (REAL_RAT_REDUCE_CONV tm4))))

  -- Instantiate polynomial normalizer.
  -- (`let A = prove ... and B = prove ...`: left to right.)

  let COMPLEX_POLY_CLAUSES ← prove
   r"(!x y z. x + (y + z) = (x + y) + z) /\
   (!x y. x + y = y + x) /\
   (!x. Cx(&0) + x = x) /\
   (!x y z. x * (y * z) = (x * y) * z) /\
   (!x y. x * y = y * x) /\
   (!x. Cx(&1) * x = x) /\
   (!x. Cx(&0) * x = Cx(&0)) /\
   (!x y z. x * (y + z) = x * y + x * z) /\
   (!x. x pow 0 = Cx(&1)) /\
   (!x n. x pow (SUC n) = x * x pow n)"
   (REWRITE_TAC [complex_pow] THEN SIMPLE_COMPLEX_ARITH_TAC)

  let COMPLEX_POLY_NEG_CLAUSES ← prove
   r"(!x. --x = Cx(-- &1) * x) /\
   (!x y. x - y = x + Cx(-- &1) * y)"
   SIMPLE_COMPLEX_ARITH_TAC

  let (COMPLEX_POLY_NEG_CONV, COMPLEX_POLY_ADD_CONV, COMPLEX_POLY_SUB_CONV, COMPLEX_POLY_MUL_CONV, COMPLEX_POLY_POW_CONV, COMPLEX_POLY_CONV) : ioconv × ioconv × ioconv × ioconv × ioconv × ioconv ← do
    let P ← SEMIRING_NORMALIZERS_CONV COMPLEX_POLY_CLAUSES COMPLEX_POLY_NEG_CLAUSES
      is_complex_const COMPLEX_RAT_ADD_CONV COMPLEX_RAT_MUL_CONV COMPLEX_RAT_POW_CONV
      HolMath.RealArith.term_lt
    pure (P.POLYNOMIAL_NEG_CONV, P.POLYNOMIAL_ADD_CONV, P.POLYNOMIAL_SUB_CONV,
          P.POLYNOMIAL_MUL_CONV, P.POLYNOMIAL_POW_CONV, P.POLYNOMIAL_CONV)
  -- (this COMPLEX_POLY_CONV is redefined below, as in the .ml)
  let _ := COMPLEX_POLY_CONV

  let COMPLEX_RAT_INV_CONV : ioconv ← pure (
    (← GEN_REWRITE_CONV_NET id [← GSYM CX_INV]) THENC RAND_CONV REAL_RAT_INV_CONV)

  let COMPLEX_POLY_CONV : ioconv ← do
    let neg_tm ← q r"(--):complex->complex"
    let inv_tm ← q r"inv:complex->complex"
    let add_tm ← q r"(+):complex->complex->complex"
    let sub_tm ← q r"(-):complex->complex->complex"
    let mul_tm ← q r"(*):complex->complex->complex"
    let div_tm ← q r"(/):complex->complex->complex"
    let pow_tm ← q r"(pow):complex->num->complex"
    let div_conv := REWR_CONV complex_div
    let E : CnPolyConvEnv :=
      { neg_tm, inv_tm, add_tm, sub_tm, mul_tm, div_tm, pow_tm, div_conv, is_complex_const,
        COMPLEX_POLY_NEG_CONV, COMPLEX_POLY_ADD_CONV, COMPLEX_POLY_SUB_CONV,
        COMPLEX_POLY_MUL_CONV, COMPLEX_POLY_POW_CONV, COMPLEX_RAT_INV_CONV }
    pure (COMPLEX_POLY_CONV_rec E)

  -- Complex number version of usual ring procedure.

  let COMPLEX_MUL_LINV ← prove
   r"!z. ~(z = Cx(&0)) ==> (inv(z) * z = Cx(&1))"
   (REWRITE_TAC [complex_mul, complex_inv, RE, IM, COMPLEX_EQ, CX_DEF] THEN
    REWRITE_TAC [← GSYM REAL_SOS_EQ_0] THEN CONV_TAC REAL_FIELD)

  let COMPLEX_MUL_RINV ← prove
   r"!z. ~(z = Cx(&0)) ==> (z * inv(z) = Cx(&1))"
   (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN REWRITE_TAC [COMPLEX_MUL_LINV])

  let (COMPLEX_RING, complex_ideal_cofactors) : (term → IO (Except String thm)) × (List term → term → IO (Except String (List term))) ← do
    -- `let ... and ...`: left to right
    let ring_pow_tm ← q r"(pow):complex->num->complex"
    let _ := ring_pow_tm
    let COMPLEX_INTEGRAL ← prove
     r"(!x. Cx(&0) * x = Cx(&0)) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))"
     (← do
      pure (REWRITE_TAC [COMPLEX_ENTIRE, ← SIMPLE_COMPLEX_ARITH
       (← q r"(w * y + x * z = w * z + x * y) <=>
        (w - x) * (y - z) = Cx(&0)")] THEN
      SIMPLE_COMPLEX_ARITH_TAC))
    let COMPLEX_RABINOWITSCH ← prove
     r"!x y:complex. ~(x = y) <=> ?z. (x - y) * z = Cx(&1)"
     (← do
      pure (REPEAT GEN_TAC THEN
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [← GSYM COMPLEX_SUB_0] THEN
      MESON_TAC [COMPLEX_MUL_RINV, COMPLEX_MUL_LZERO,
                 ← SIMPLE_COMPLEX_ARITH (← q r"~(Cx(&1) = Cx(&0))")]))
    let init : ioconv := ALL_CONV
    -- the record's fields right to left: the quotations from the last
    let (pure_, ideal) ← RING_AND_IDEAL_CONV
      { ring_dest_const := dest_complex_const
        ring_mk_const := mk_complex_const
        RING_EQ_CONV := COMPLEX_RAT_EQ_CONV
        ring_neg_tm := ← q r"(--):complex->complex"
        ring_add_tm := ← q r"(+):complex->complex->complex"
        ring_sub_tm := ← q r"(-):complex->complex->complex"
        ring_inv_tm := ← q r"(inv):complex->complex"
        ring_mul_tm := ← q r"(*):complex->complex->complex"
        ring_div_tm := ← q r"(/):complex->complex->complex"
        ring_pow_tm := ← q r"(pow):complex->num->complex"
        RING_INTEGRAL := COMPLEX_INTEGRAL
        RABINOWITSCH_THM := COMPLEX_RABINOWITSCH
        RING_NORMALIZE_CONV := COMPLEX_POLY_CONV }
    let ring : term → IO (Except String thm) := fun tm => ExceptT.run do
      let th ← ExceptT.mk (init tm)
      HolLight.EQ_MP (← SYM th) (← ExceptT.mk (pure_ (← liftExcept (rand (concl th)))))
    pure (ring, ideal)

  -- Most basic properties of inverses.

  let COMPLEX_INV_0 ← prove
   r"inv(Cx(&0)) = Cx(&0)"
   (REWRITE_TAC [complex_inv, CX_DEF, RE, IM, real_div, REAL_MUL_LZERO,
                 REAL_NEG_0])

  let COMPLEX_INV_MUL ← prove
   r"!w z. inv(w * z) = inv(w) * inv(z)"
   (← do
    pure (REPEAT GEN_TAC THEN
    MAP_EVERY ASM_CASES_TAC [← q r"w = Cx(&0)", ← q r"z = Cx(&0)"] THEN
    ASM_REWRITE_TAC [COMPLEX_INV_0, COMPLEX_MUL_LZERO, COMPLEX_MUL_RZERO] THEN
    REPEAT (POP_ASSUM MP_TAC) THEN
    REWRITE_TAC [complex_mul, complex_inv, RE, IM, COMPLEX_EQ, CX_DEF] THEN
    REWRITE_TAC [← GSYM REAL_SOS_EQ_0] THEN CONV_TAC REAL_FIELD))

  let COMPLEX_INV_1 ← prove
   r"inv(Cx(&1)) = Cx(&1)"
   (REWRITE_TAC [complex_inv, CX_DEF, RE, IM] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC [REAL_DIV_1])

  let COMPLEX_POW_INV ← prove
   r"!x n. (inv x) pow n = inv(x pow n)"
   (GEN_TAC THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC [complex_pow, COMPLEX_INV_1, COMPLEX_INV_MUL])

  let COMPLEX_INV_INV ← prove
   r"!x:complex. inv(inv x) = x"
   (← do
    pure (GEN_TAC THEN ASM_CASES_TAC (← q r"x = Cx(&0)") THEN
    ASM_REWRITE_TAC [COMPLEX_INV_0] THEN
    POP_ASSUM MP_TAC THEN
    MAP_EVERY (MP_TAC o C SPEC COMPLEX_MUL_RINV)
     [← q r"x:complex", ← q r"inv(x):complex"] THEN
    CONV_TAC COMPLEX_RING))

  -- And also field procedure.

  let COMPLEX_FIELD : term → IO (Except String thm) ← do
    -- `let prenex_conv = ... and setup_conv = ... and is_inv = ... and
    -- lemma_inv = MESON ... and dcases = ...`: left to right
    let prenex_conv : ioconv :=
      TOP_DEPTH_CONV BETA_CONV THENC
      PURE_REWRITE_CONV [FORALL_SIMP, EXISTS_SIMP, complex_div,
                         COMPLEX_INV_INV, COMPLEX_INV_MUL, ← GSYM REAL_POW_INV] THENC
      NNFC_CONV THENC DEPTH_BINOP_CONV (← q r"(/\)") CONDS_CELIM_CONV THENC
      PRENEX_CONV
    let setup_conv : ioconv := NNF_CONV THENC WEAK_CNF_CONV THENC CONJ_CANON_CONV
    let is_inv ← do
      let inv_tm ← q r"inv:complex->complex"
      let is_div := HolCore.Basics.is_binop (← q r"(/):complex->complex->complex")
      pure (fun (tm : term) =>
        (is_div tm ||
          (is_comb tm && (match rator tm with | .ok r => r == inv_tm | .error _ => false)))
        && (match rand tm with
            | .ok r => !(is_complex_const r) | .error _ => false))
    let lemma_inv ← MESON [COMPLEX_MUL_RINV]
      (← q r"!x. x = Cx(&0) \/ x * inv(x) = Cx(&1)")
    let dcases_th ← TAUT (← q r"(p \/ q) /\ (r \/ s) ==> (p \/ r) \/ q /\ s")
    let dcases (th : thm) : ExceptT String IO thm := MATCH_MP dcases_th th
    let cases_rule (th1 th2 : thm) : ExceptT String IO thm := do dcases (← CONJ th1 th2)
    let BASIC_COMPLEX_FIELD (tm : term) : ExceptT String IO thm := do
      let is_freeinv (t : term) : Bool := is_inv t && HolCore.Basics.free_in t tm
      let itms := setify (← liftExcept ((HolCore.Basics.find_terms is_freeinv tm).mapM rand))
      let dth ← if itms.isEmpty then pure TRUTH
                else HolLight.end_itlist cases_rule (← itms.mapM (fun t => SPEC t lemma_inv))
      let tm' ← liftExcept (HolCore.Bool.mk_imp (concl dth) tm)
      let th1 ← ExceptT.mk (setup_conv tm')
      let ths ← (HolCore.Basics.conjuncts (← liftExcept (rand (concl th1)))).mapM
        (fun c => ExceptT.mk (COMPLEX_RING c))
      let _th2 ← HolLight.EQ_MP (← SYM th1) (← HolLight.end_itlist CONJ ths)
      MP (← HolLight.EQ_MP (← SYM th1) (← HolLight.end_itlist CONJ ths)) dth
    pure (fun tm => ExceptT.run do
      let th0 ← ExceptT.mk (prenex_conv tm)
      let tm0 ← liftExcept (rand (concl th0))
      let (avs, bod) := HolCore.Basics.strip_forall tm0
      let th1 ← ExceptT.mk (setup_conv bod)
      let ths ← (HolCore.Basics.conjuncts (← liftExcept (rand (concl th1)))).mapM
        BASIC_COMPLEX_FIELD
      HolLight.EQ_MP (← SYM th0)
        (← GENL avs (← HolLight.EQ_MP (← SYM th1) (← HolLight.end_itlist CONJ ths))))

  -- Properties of inverses, divisions are now mostly automatic.

  let COMPLEX_POW_DIV ← prove
   r"!x y n. (x / y) pow n = (x pow n) / (y pow n)"
   (REWRITE_TAC [complex_div, COMPLEX_POW_MUL, COMPLEX_POW_INV])

  let COMPLEX_DIV_REFL ← prove
   r"!x. ~(x = Cx(&0)) ==> (x / x = Cx(&1))"
   (CONV_TAC COMPLEX_FIELD)

  let COMPLEX_EQ_MUL_LCANCEL ← prove
   r"!x y z. (x * y = x * z) <=> (x = Cx(&0)) \/ (y = z)"
   (CONV_TAC COMPLEX_FIELD)

  let COMPLEX_EQ_MUL_RCANCEL ← prove
   r"!x y z. (x * z = y * z) <=> (x = y) \/ (z = Cx(&0))"
   (CONV_TAC COMPLEX_FIELD)

  let COMPLEX_MUL_RINV_UNIQ ← prove
   r"!w z. w * z = Cx(&1) ==> inv w = z"
   (CONV_TAC COMPLEX_FIELD)

  let COMPLEX_MUL_LINV_UNIQ ← prove
   r"!w z. w * z = Cx(&1) ==> inv z = w"
   (CONV_TAC COMPLEX_FIELD)

  let COMPLEX_DIV_LMUL ← prove
   r"!w z. ~(z = Cx(&0)) ==> z * w / z = w"
   (CONV_TAC COMPLEX_FIELD)

  let COMPLEX_DIV_RMUL ← prove
   r"!w z. ~(z = Cx(&0)) ==> w / z * z = w"
   (CONV_TAC COMPLEX_FIELD)

  -- @@RETURN BEGIN
  return { is_complex_const, dest_complex_const, mk_complex_const, COMPLEX_RAT_MUL_CONV,
           COMPLEX_RAT_ADD_CONV, COMPLEX_RAT_EQ_CONV, COMPLEX_RAT_POW_CONV,
           COMPLEX_POLY_CLAUSES, COMPLEX_POLY_NEG_CLAUSES, COMPLEX_POLY_NEG_CONV,
           COMPLEX_POLY_ADD_CONV, COMPLEX_POLY_SUB_CONV, COMPLEX_POLY_MUL_CONV,
           COMPLEX_POLY_POW_CONV, COMPLEX_POLY_CONV, COMPLEX_RAT_INV_CONV,
           COMPLEX_MUL_LINV, COMPLEX_MUL_RINV, COMPLEX_RING, complex_ideal_cofactors,
           COMPLEX_INV_0, COMPLEX_INV_MUL, COMPLEX_INV_1, COMPLEX_POW_INV,
           COMPLEX_INV_INV, COMPLEX_FIELD, COMPLEX_POW_DIV, COMPLEX_DIV_REFL,
           COMPLEX_EQ_MUL_LCANCEL, COMPLEX_EQ_MUL_RCANCEL, COMPLEX_MUL_RINV_UNIQ,
           COMPLEX_MUL_LINV_UNIQ, COMPLEX_DIV_LMUL, COMPLEX_DIV_RMUL }
  -- @@RETURN END

end HolComplex.ComplexNumbers

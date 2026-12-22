/- ========================================================================= -/
/- Complex transcendental functions.                                       -/
/- ========================================================================= -/
/- File: HolComplex/ComplexTransc.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Complex/complex_transc.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is Library/analysis.ml, Library/transc.ml, Library/floor.ml, Complex/complexnumbers.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionComplex.ComplexTransc fills them).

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

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax
open HolLibrary.Analysis (SELECT_CONV)

namespace HolComplex.ComplexTransc

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (ARITH CIRCLE_SINCOS COMPLEX COMPLEX_ABS_NORM COMPLEX_ADD_LDISTRIB
   COMPLEX_ADD_LINV COMPLEX_ADD_RDISTRIB COMPLEX_ADD_RINV COMPLEX_DIV_LMUL
   COMPLEX_ENTIRE COMPLEX_EQ COMPLEX_MUL_AC COMPLEX_MUL_ASSOC COMPLEX_MUL_LID
   COMPLEX_MUL_LINV_UNIQ COMPLEX_MUL_LNEG COMPLEX_MUL_LZERO COMPLEX_MUL_RNEG
   COMPLEX_NEG_NEG COMPLEX_NORM_CX COMPLEX_NORM_DIV COMPLEX_NORM_NZ
   COMPLEX_NORM_ZERO COMPLEX_POW_2 COMPLEX_POW_II_2 COS_0 COS_ADD COS_DOUBLE
   COS_NEG COS_NPI CX_ADD CX_DEF CX_INJ CX_MUL FLOOR_FRAC FRAC_FLOOR IM
   MONO_EXISTS MULT_SYM PI_POS POW_2_SQRT_ABS RE REAL_ABS_INV REAL_ABS_MUL
   REAL_ABS_NUM REAL_ABS_ZERO REAL_ADD_LID REAL_ADD_RID REAL_ADD_SUB REAL_DIFFSQ
   REAL_DIV_LMUL REAL_DIV_REFL REAL_ENTIRE REAL_EXP_0 REAL_EXP_ADD REAL_EXP_LN
   REAL_EXP_NZ REAL_LE_ADD REAL_LE_ADDL REAL_LE_ADDR REAL_LE_DIV REAL_LE_LMUL_EQ
   REAL_LE_SQUARE REAL_LT_IMP_NZ REAL_LT_LMUL_EQ REAL_LT_MUL REAL_MUL_2
   REAL_MUL_AC REAL_MUL_ASSOC REAL_MUL_LID REAL_MUL_LNEG REAL_MUL_LZERO
   REAL_MUL_RID REAL_MUL_RNEG REAL_MUL_RZERO REAL_NEG_0 REAL_NEG_EQ
   REAL_OF_NUM_EQ REAL_OF_NUM_LT REAL_OF_NUM_SUC REAL_POS REAL_POW2_ABS
   REAL_POW_2 REAL_POW_DIV REAL_POW_EQ_0 REAL_POW_MUL REAL_POW_ONE REAL_POW_POW
   REAL_SUB_LDISTRIB REAL_SUB_LZERO REAL_SUB_RDISTRIB REAL_SUB_REFL
   REAL_SUB_RNEG REAL_SUB_RZERO SIN_0 SIN_ADD SIN_CIRCLE SIN_DOUBLE SIN_NEG
   SIN_NPI SQRT_MONO_LE SQRT_MUL SQRT_POW_2 complex_add complex_div complex_inv
   complex_mul complex_neg complex_norm complex_pow complex_sub ii integer
   real_div real_sub : thm)
  deriving Inhabited

/-- What complex_transc.ml uses from Session besides theorems. -/
structure ComplexTranscDeps where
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
  unparse_as_infix : String → IO Unit
  remove_interface : String → IO Unit
  REAL_ARITH : term → ExceptT String IO thm
  REAL_ARITH_TAC : tactic
  REAL_RING : term → ExceptT String IO thm
  REAL_RAT_REDUCE_CONV : ioconv
  COMPLEX_RING : term → IO (Except String thm)  -- complexnumbers.ml's COMPLEX_RING
  COMPLEX_FIELD : term → IO (Except String thm)  -- complexnumbers.ml's COMPLEX_FIELD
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
/- Complex square roots; complex exponential; complex trig functions.        -/
/- (complex_transc.ml 1-191)                                                 -/
/- ------------------------------------------------------------------------- -/

structure CTTrig where
  -- @@FIELDS
  csqrt : thm
  COMPLEX_NORM_GE_RE_IM : thm
  CSQRT : thm
  cexp : thm
  CX_CEXP : thm
  CEXP_0 : thm
  CEXP_ADD : thm
  CEXP_MUL : thm
  CEXP_NONZERO : thm
  CEXP_NEG_LMUL : thm
  CEXP_NEG_RMUL : thm
  CEXP_NEG : thm
  CEXP_SUB : thm
  ccos : thm
  csin : thm
  CX_CSIN : thm
  CX_CCOS : thm
  CSIN_0 : thm
  CCOS_0 : thm
  CSIN_CIRCLE : thm
  CSIN_ADD : thm
  CCOS_ADD : thm
  CSIN_NEG : thm
  CCOS_NEG : thm
  CSIN_DOUBLE : thm
  CCOS_DOUBLE : thm
  deriving Inhabited

@[nospecialize]
def setupCTTrig [HolBase] (D : ComplexTranscDeps) :
    ExceptT String IO CTTrig := do
  -- @@SCOPE BEGIN
  let { COMPLEX_FIELD, COMPLEX_RING, INDUCT_TAC, MESON_TAC, REAL_ARITH, REAL_ARITH_TAC,
        REAL_RAT_REDUCE_CONV, REAL_RING, new_definition, remove_interface,
        unparse_as_infix, .. } := D
  let { COMPLEX_ADD_LDISTRIB, COMPLEX_ADD_LINV, COMPLEX_ADD_RDISTRIB, COMPLEX_ADD_RINV,
        COMPLEX_ENTIRE, COMPLEX_EQ, COMPLEX_MUL_AC, COMPLEX_MUL_LID,
        COMPLEX_MUL_LINV_UNIQ, COMPLEX_MUL_LNEG, COMPLEX_MUL_LZERO, COMPLEX_MUL_RNEG,
        COMPLEX_NEG_NEG, COMPLEX_POW_2, COMPLEX_POW_II_2, COS_0, COS_ADD, COS_NEG,
        CX_ADD, CX_DEF, CX_INJ, CX_MUL, IM, POW_2_SQRT_ABS, RE, REAL_ABS_INV,
        REAL_ABS_MUL, REAL_ABS_NUM, REAL_ABS_ZERO, REAL_ADD_LID, REAL_ADD_RID,
        REAL_ADD_SUB, REAL_DIFFSQ, REAL_DIV_REFL, REAL_EXP_0, REAL_EXP_ADD,
        REAL_EXP_NZ, REAL_LE_ADD, REAL_LE_ADDL, REAL_LE_ADDR, REAL_LE_DIV,
        REAL_LE_SQUARE, REAL_MUL_2, REAL_MUL_AC, REAL_MUL_ASSOC, REAL_MUL_LID,
        REAL_MUL_LNEG, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO, REAL_NEG_0,
        REAL_NEG_EQ, REAL_OF_NUM_SUC, REAL_POS, REAL_POW2_ABS, REAL_POW_2,
        REAL_POW_DIV, REAL_POW_EQ_0, REAL_POW_MUL, REAL_SUB_LZERO, REAL_SUB_RDISTRIB,
        REAL_SUB_REFL, REAL_SUB_RNEG, REAL_SUB_RZERO, SIN_0, SIN_ADD, SIN_CIRCLE,
        SIN_NEG, SQRT_MONO_LE, SQRT_MUL, SQRT_POW_2, complex_add, complex_div,
        complex_inv, complex_mul, complex_neg, complex_norm, complex_pow, complex_sub,
        ii, real_div, real_sub, .. } := D.core1
  -- @@SCOPE END

  unparse_as_infix "exp"
  remove_interface "exp"

  -- Complex square roots.

  let csqrt ← new_definition
   r"csqrt(z) = if Im(z) = &0 then
                if &0 <= Re(z) then complex(sqrt(Re(z)),&0)
                else complex(&0,sqrt(--Re(z)))
              else complex(sqrt((norm(z) + Re(z)) / &2),
                           (Im(z) / abs(Im(z))) *
                           sqrt((norm(z) - Re(z)) / &2))"

  let COMPLEX_NORM_GE_RE_IM ← prove
   r"!z. abs(Re(z)) <= norm(z) /\ abs(Im(z)) <= norm(z)"
   (GEN_TAC THEN ONCE_REWRITE_TAC [← GSYM POW_2_SQRT_ABS] THEN
    REWRITE_TAC [complex_norm] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC SQRT_MONO_LE THEN
    ASM_SIMP_TAC [REAL_LE_ADDR, REAL_LE_ADDL, REAL_POW_2, REAL_LE_SQUARE])

  let CSQRT ← prove
   r"!z. csqrt(z) pow 2 = z"
   (← do
    -- right to left: the last ACs and rules first
    let ac2 ← AC REAL_MUL_AC (← q r"&2 * (i * a') * a * h = i * (&2 * h) * a * a'")
    let rr ← REWRITE_RULE [← GSYM REAL_POW_2] REAL_LE_SQUARE
    let ac1 ← AC REAL_MUL_AC (← q r"(a * b) * a' * b = (a * a') * (b * b:real)")
    let r3 ← REAL_ARITH (← q r"(m + r) - (m - r) = r * &2")
    let gz ← SPEC (← q r"z:complex") COMPLEX_NORM_GE_RE_IM
    let sg ← q r"&0 <= norm(z) + Re(z) /\ &0 <= norm(z) - Re(z)"
    let r2 ← REAL_ARITH
     (← q r"(s * s - (i * s') * (i * s') = s * s - (i * i) * (s' * s')) /\
      (s * i * s' + (i * s')* s = &2 * i * s * s')")
    let r1 ← REAL_ARITH (← q r"~(&0 <= x) ==> &0 <= --x")
    pure (GEN_TAC THEN REWRITE_TAC [COMPLEX_POW_2, csqrt] THEN COND_CASES_TAC THENL
     [COND_CASES_TAC THEN
      ASM_REWRITE_TAC [CX_DEF, complex_mul, RE, IM, REAL_MUL_RZERO, REAL_MUL_LZERO,
        REAL_SUB_LZERO, REAL_SUB_RZERO, REAL_ADD_LID, COMPLEX_EQ] THEN
      REWRITE_TAC [REAL_NEG_EQ, ← GSYM REAL_POW_2] THEN
      ASM_SIMP_TAC [SQRT_POW_2, r1],
      ALL_TAC] THEN
    REWRITE_TAC [complex_mul, RE, IM] THEN
    ONCE_REWRITE_TAC [r2] THEN
    REWRITE_TAC [← GSYM REAL_POW_2] THEN
    SUBGOAL_THEN sg
    STRIP_ASSUME_TAC THENL
     [MP_TAC gz THEN REAL_ARITH_TAC,
      ALL_TAC] THEN
    ASM_SIMP_TAC [REAL_LE_DIV, REAL_POS, ← GSYM SQRT_MUL, SQRT_POW_2] THEN
    REWRITE_TAC [COMPLEX_EQ, RE, IM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC [REAL_POW_DIV, REAL_POW2_ABS,
                    REAL_POW_EQ_0, REAL_DIV_REFL] THEN
      REWRITE_TAC [real_div, REAL_MUL_LID, ← GSYM REAL_SUB_RDISTRIB] THEN
      REWRITE_TAC [r3] THEN
      REWRITE_TAC [← GSYM REAL_MUL_ASSOC] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [REAL_MUL_RID], ALL_TAC] THEN
    REWRITE_TAC [real_div] THEN
    ONCE_REWRITE_TAC [ac1] THEN
    REWRITE_TAC [REAL_DIFFSQ] THEN
    REWRITE_TAC [complex_norm, ← GSYM REAL_POW_2] THEN
    SIMP_TAC [SQRT_POW_2, REAL_LE_ADD,
              rr] THEN
    REWRITE_TAC [REAL_ADD_SUB, ← GSYM REAL_POW_MUL] THEN
    REWRITE_TAC [POW_2_SQRT_ABS] THEN
    REWRITE_TAC [REAL_ABS_MUL, REAL_ABS_INV, REAL_ABS_NUM] THEN
    ONCE_REWRITE_TAC [ac2] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC [REAL_MUL_LID, ← GSYM real_div] THEN
    ASM_SIMP_TAC [REAL_DIV_REFL, REAL_ABS_ZERO, REAL_MUL_RID]))

  -- Complex exponential.

  let cexp ← new_definition
   r"cexp z = Cx(exp(Re z)) * complex(cos(Im z),sin(Im z))"

  let CX_CEXP ← prove
   r"!x. Cx(exp x) = cexp(Cx x)"
   (REWRITE_TAC [cexp, CX_DEF, RE, IM, SIN_0, COS_0] THEN
    REWRITE_TAC [← GSYM CX_DEF, ← GSYM CX_MUL, REAL_MUL_RID])

  let CEXP_0 ← prove
   r"cexp(Cx(&0)) = Cx(&1)"
   (REWRITE_TAC [← GSYM CX_CEXP, REAL_EXP_0])

  let CEXP_ADD ← prove
   r"!w z. cexp(w + z) = cexp(w) * cexp(z)"
   (REWRITE_TAC [COMPLEX_EQ, cexp, complex_mul, complex_add, RE, IM, CX_DEF] THEN
    REWRITE_TAC [REAL_EXP_ADD, SIN_ADD, COS_ADD] THEN CONV_TAC REAL_RING)

  let CEXP_MUL ← prove
   r"!n z. cexp(Cx(&n) * z) = cexp(z) pow n"
   (INDUCT_TAC THEN REWRITE_TAC [complex_pow] THEN
    REWRITE_TAC [COMPLEX_MUL_LZERO, CEXP_0] THEN
    REWRITE_TAC [← GSYM REAL_OF_NUM_SUC, COMPLEX_ADD_RDISTRIB, CX_ADD] THEN
    ASM_REWRITE_TAC [CEXP_ADD, COMPLEX_MUL_LID] THEN
    REWRITE_TAC [COMPLEX_MUL_AC])

  let CEXP_NONZERO ← prove
   r"!z. ~(cexp z = Cx(&0))"
   (← do
    pure (GEN_TAC THEN REWRITE_TAC [cexp, COMPLEX_ENTIRE, CX_INJ, REAL_EXP_NZ] THEN
    REWRITE_TAC [CX_DEF, RE, IM, COMPLEX_EQ] THEN
    MP_TAC (← SPEC (← q r"Im z") SIN_CIRCLE) THEN CONV_TAC REAL_RING))

  let CEXP_NEG_LMUL ← prove
   r"!z. cexp(--z) * cexp(z) = Cx(&1)"
   (REWRITE_TAC [← GSYM CEXP_ADD, COMPLEX_ADD_LINV, CEXP_0])

  let CEXP_NEG_RMUL ← prove
   r"!z. cexp(z) * cexp(--z) = Cx(&1)"
   (REWRITE_TAC [← GSYM CEXP_ADD, COMPLEX_ADD_RINV, CEXP_0])

  let CEXP_NEG ← prove
   r"!z. cexp(--z) = inv(cexp z)"
   (MESON_TAC [CEXP_NEG_LMUL, COMPLEX_MUL_LINV_UNIQ])

  let CEXP_SUB ← prove
   r"!w z. cexp(w - z) = cexp(w) / cexp(z)"
   (REWRITE_TAC [complex_sub, complex_div, CEXP_NEG, CEXP_ADD])

  -- Complex trig functions.

  let ccos ← new_definition
   r"ccos z = (cexp(ii * z) + cexp(--ii * z)) / Cx(&2)"

  let csin ← new_definition
   r"csin z = (cexp(ii * z) - cexp(--ii * z)) / (Cx(&2) * ii)"

  let (CX_CSIN, CX_CCOS) ← do
    let th ← prove
     r"(!x. Cx(sin x) = csin(Cx x)) /\ (!x. Cx(cos x) = ccos(Cx x))"
     (REWRITE_TAC [csin, ccos, cexp, CX_DEF, ii, RE, IM, complex_mul, complex_add,
                   REAL_MUL_RZERO, REAL_MUL_LZERO, REAL_SUB_RZERO,
                   REAL_MUL_LID, complex_neg, REAL_EXP_0, REAL_ADD_LID,
                   REAL_MUL_LNEG, REAL_NEG_0, REAL_ADD_RID, complex_sub,
                   SIN_NEG, COS_NEG, ← GSYM REAL_MUL_2, ← GSYM real_sub,
                   complex_div, REAL_SUB_REFL, complex_inv, REAL_SUB_RNEG] THEN
      CONJ_TAC THEN GEN_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      REWRITE_TAC [REAL_MUL_RZERO] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING)
    CONJ_PAIR th

  let CSIN_0 ← prove
   r"csin(Cx(&0)) = Cx(&0)"
   (REWRITE_TAC [← GSYM CX_CSIN, SIN_0])

  let CCOS_0 ← prove
   r"ccos(Cx(&0)) = Cx(&1)"
   (REWRITE_TAC [← GSYM CX_CCOS, COS_0])

  let CSIN_CIRCLE ← prove
   r"!z. csin(z) pow 2 + ccos(z) pow 2 = Cx(&1)"
   (← do
    pure (GEN_TAC THEN REWRITE_TAC [csin, ccos] THEN
    MP_TAC (← SPEC (← q r"ii * z") CEXP_NEG_LMUL) THEN
    MP_TAC COMPLEX_POW_II_2 THEN REWRITE_TAC [COMPLEX_MUL_LNEG] THEN
    CONV_TAC COMPLEX_FIELD))

  let CSIN_ADD ← prove
   r"!w z. csin(w + z) = csin(w) * ccos(z) + ccos(w) * csin(z)"
   (REPEAT GEN_TAC THEN
    REWRITE_TAC [csin, ccos, COMPLEX_ADD_LDISTRIB, CEXP_ADD] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD)

  let CCOS_ADD ← prove
   r"!w z. ccos(w + z) = ccos(w) * ccos(z) - csin(w) * csin(z)"
   (REPEAT GEN_TAC THEN
    REWRITE_TAC [csin, ccos, COMPLEX_ADD_LDISTRIB, CEXP_ADD] THEN
    MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_FIELD)

  let CSIN_NEG ← prove
   r"!z. csin(--z) = --(csin(z))"
   (REWRITE_TAC [csin, COMPLEX_MUL_LNEG, COMPLEX_MUL_RNEG, COMPLEX_NEG_NEG] THEN
    GEN_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD)

  let CCOS_NEG ← prove
   r"!z. ccos(--z) = ccos(z)"
   (REWRITE_TAC [ccos, COMPLEX_MUL_LNEG, COMPLEX_MUL_RNEG, COMPLEX_NEG_NEG] THEN
    GEN_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD)

  let CSIN_DOUBLE ← prove
   r"!z. csin(Cx(&2) * z) = Cx(&2) * csin(z) * ccos(z)"
   (← do
    pure (REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx(&2) * x = x + x")), CSIN_ADD] THEN
    CONV_TAC COMPLEX_RING))

  let CCOS_DOUBLE ← prove
   r"!z. ccos(Cx(&2) * z) = (ccos(z) pow 2) - (csin(z) pow 2)"
   (← do
    pure (REWRITE_TAC [← ExceptT.mk (COMPLEX_RING (← q r"Cx(&2) * x = x + x")), CCOS_ADD] THEN
    CONV_TAC COMPLEX_RING))

  -- @@RETURN BEGIN
  return { csqrt, COMPLEX_NORM_GE_RE_IM, CSQRT, cexp, CX_CEXP, CEXP_0, CEXP_ADD,
           CEXP_MUL, CEXP_NONZERO, CEXP_NEG_LMUL, CEXP_NEG_RMUL, CEXP_NEG, CEXP_SUB,
           ccos, csin, CX_CSIN, CX_CCOS, CSIN_0, CCOS_0, CSIN_CIRCLE, CSIN_ADD, CCOS_ADD,
           CSIN_NEG, CCOS_NEG, CSIN_DOUBLE, CCOS_DOUBLE }
  -- @@RETURN END


/- ------------------------------------------------------------------------- -/
/- Euler and de Moivre formulas; some lemmas; complex logarithms (the        -/
/- conventional principal value); the unwinding number and an example        -/
/- identity with it.  (complex_transc.ml 192-321)                            -/
/- ------------------------------------------------------------------------- -/

structure CTLog where
  -- @@FIELDS
  CEXP_EULER : thm
  DEMOIVRE : thm
  EXISTS_COMPLEX : thm
  COMPLEX_UNIMODULAR_POLAR : thm
  SIN_INTEGER_2PI : thm
  COS_INTEGER_2PI : thm
  SINCOS_PRINCIPAL_VALUE : thm
  clog : thm
  CLOG_WORKS : thm
  CEXP_CLOG : thm
  unwinding : thm
  COMPLEX_II_NZ : thm
  UNWINDING_2PI : thm
  CLOG_MUL : thm
  deriving Inhabited

@[nospecialize]
def setupCTLog [HolBase] (D : ComplexTranscDeps) (BCTTrig : CTTrig) :
    ExceptT String IO CTLog := do
  -- @@SCOPE BEGIN
  let { ASM_MESON_TAC, COMPLEX_FIELD, COMPLEX_RING, MESON_TAC, REAL_ARITH,
        REAL_ARITH_TAC, REAL_RAT_REDUCE_CONV, REAL_RING, new_definition, .. } := D
  let { ARITH, CIRCLE_SINCOS, COMPLEX, COMPLEX_ABS_NORM, COMPLEX_DIV_LMUL,
        COMPLEX_ENTIRE, COMPLEX_EQ, COMPLEX_MUL_AC, COMPLEX_MUL_ASSOC, COMPLEX_NORM_CX,
        COMPLEX_NORM_DIV, COMPLEX_NORM_NZ, COMPLEX_NORM_ZERO, COMPLEX_POW_II_2,
        COS_ADD, COS_DOUBLE, COS_NEG, COS_NPI, CX_INJ, FLOOR_FRAC, FRAC_FLOOR, IM,
        MONO_EXISTS, MULT_SYM, PI_POS, RE, REAL_DIV_LMUL, REAL_DIV_REFL, REAL_ENTIRE,
        REAL_EXP_LN, REAL_LE_ADD, REAL_LE_LMUL_EQ, REAL_LE_SQUARE, REAL_LT_IMP_NZ,
        REAL_LT_LMUL_EQ, REAL_LT_MUL, REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LZERO,
        REAL_MUL_RNEG, REAL_MUL_RZERO, REAL_NEG_0, REAL_OF_NUM_EQ, REAL_OF_NUM_LT,
        REAL_POW_2, REAL_POW_ONE, REAL_POW_POW, REAL_SUB_LDISTRIB, REAL_SUB_RZERO,
        SIN_ADD, SIN_DOUBLE, SIN_NEG, SIN_NPI, SQRT_POW_2, complex_norm, integer, .. } := D.core1
  let { CEXP_ADD, CEXP_MUL, ccos, cexp, csin, .. } := BCTTrig
  -- @@SCOPE END

  -- Euler and de Moivre formulas.

  let CEXP_EULER ← prove
   r"!z. cexp(ii * z) = ccos(z) + ii * csin(z)"
   (REWRITE_TAC [ccos, csin] THEN MP_TAC COMPLEX_POW_II_2 THEN
    CONV_TAC COMPLEX_FIELD)

  let DEMOIVRE ← prove
   r"!z n. (ccos z + ii * csin z) pow n =
         ccos(Cx(&n) * z) + ii * csin(Cx(&n) * z)"
   (REWRITE_TAC [← GSYM CEXP_EULER, ← GSYM CEXP_MUL] THEN
    REWRITE_TAC [COMPLEX_MUL_AC])

  -- Some lemmas.

  let EXISTS_COMPLEX ← prove
   r"!P. (?z. P (Re z) (Im z)) <=> ?x y. P x y"
   (MESON_TAC [RE, IM, COMPLEX])

  let COMPLEX_UNIMODULAR_POLAR ← prove
   r"!z. (norm z = &1) ==> ?x. z = complex(cos(x),sin(x))"
   (← do
    pure (GEN_TAC THEN
    DISCH_THEN (MP_TAC o C AP_THM (← q r"2") o AP_TERM (← q r"(pow):real->num->real")) THEN
    REWRITE_TAC [complex_norm] THEN
    SIMP_TAC [REAL_POW_2, ← REWRITE_RULE [REAL_POW_2] SQRT_POW_2,
              REAL_LE_SQUARE, REAL_LE_ADD] THEN
    REWRITE_TAC [← GSYM REAL_POW_2, REAL_MUL_LID] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"t:real") o MATCH_MP CIRCLE_SINCOS) THEN
    EXISTS_TAC (← q r"t:real") THEN ASM_REWRITE_TAC [COMPLEX_EQ, RE, IM]))

  let SIN_INTEGER_2PI ← prove
   r"!n. integer n ==> sin((&2 * pi) * n) = &0"
   (← do
    pure (REWRITE_TAC [integer, ← REAL_ARITH (← q r"abs(x) = &n <=> x = &n \/ x = -- &n")] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RNEG, SIN_NEG] THEN
    REWRITE_TAC [← GSYM REAL_MUL_ASSOC, SIN_DOUBLE] THEN
    REWRITE_TAC [← REAL_ARITH (← q r"pi * &n = &n * pi"), SIN_NPI] THEN
    REWRITE_TAC [REAL_MUL_LZERO, REAL_MUL_RZERO, REAL_NEG_0]))

  let COS_INTEGER_2PI ← prove
   r"!n. integer n ==> cos((&2 * pi) * n) = &1"
   (← do
    pure (REWRITE_TAC [integer, ← REAL_ARITH (← q r"abs(x) = &n <=> x = &n \/ x = -- &n")] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC [REAL_MUL_RNEG, COS_NEG] THEN
    REWRITE_TAC [← GSYM REAL_MUL_ASSOC, COS_DOUBLE] THEN
    REWRITE_TAC [← REAL_ARITH (← q r"pi * &n = &n * pi"), SIN_NPI, COS_NPI] THEN
    REWRITE_TAC [REAL_POW_POW] THEN ONCE_REWRITE_TAC [MULT_SYM] THEN
    REWRITE_TAC [← GSYM REAL_POW_POW, REAL_POW_2] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    REWRITE_TAC [REAL_POW_ONE, REAL_SUB_RZERO]))

  let SINCOS_PRINCIPAL_VALUE ← prove
   r"!x. ?y. (--pi < y /\ y <= pi) /\ (sin(y) = sin(x) /\ cos(y) = cos(x))"
   (← do
    pure (GEN_TAC THEN EXISTS_TAC (← q r"pi - (&2 * pi) * frac((pi - x) / (&2 * pi))") THEN
    CONJ_TAC THENL
     [SIMP_TAC [← REAL_ARITH (← q r"--p < p - x <=> x < (&2 * p) * &1"),
                ← REAL_ARITH (← q r"p - x <= p <=> (&2 * p) * &0 <= x"),
                REAL_LT_LMUL_EQ, REAL_LE_LMUL_EQ, REAL_LT_MUL,
                PI_POS, REAL_OF_NUM_LT, ARITH, FLOOR_FRAC],
      REWRITE_TAC [FRAC_FLOOR, REAL_SUB_LDISTRIB] THEN
      SIMP_TAC [REAL_DIV_LMUL, REAL_ENTIRE, REAL_OF_NUM_EQ, ARITH, REAL_LT_IMP_NZ,
       PI_POS, ← REAL_ARITH (← q r"a - (a - b - c):real = b + c"), SIN_ADD, COS_ADD] THEN
      SIMP_TAC [FLOOR_FRAC, SIN_INTEGER_2PI, COS_INTEGER_2PI] THEN
      CONV_TAC REAL_RING]))

  -- Complex logarithms (the conventional principal value).

  let clog ← new_definition
   r"clog z = @w. cexp(w) = z /\ --pi < Im(w) /\ Im(w) <= pi"

  let CLOG_WORKS ← prove
   r"!z. ~(z = Cx(&0))
       ==> cexp(clog z) = z /\ --pi < Im(clog z) /\ Im(clog z) <= pi"
   (← do
    pure (GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC [clog] THEN CONV_TAC SELECT_CONV THEN
    REWRITE_TAC [cexp, EXISTS_COMPLEX] THEN
    EXISTS_TAC (← q r"ln(norm(z:complex))") THEN
    SUBGOAL_THEN (← q r"exp(ln(norm(z:complex))) = norm(z)") SUBST1_TAC THENL
     [ASM_MESON_TAC [REAL_EXP_LN, COMPLEX_NORM_NZ], ALL_TAC] THEN
    MP_TAC (← SPEC (← q r"z / Cx(norm z)") COMPLEX_UNIMODULAR_POLAR) THEN ANTS_TAC THENL
     [ASM_SIMP_TAC [COMPLEX_NORM_DIV, COMPLEX_NORM_CX] THEN
      ASM_SIMP_TAC [COMPLEX_ABS_NORM, REAL_DIV_REFL, COMPLEX_NORM_ZERO],
      ALL_TAC] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"x:real") STRIP_ASSUME_TAC) THEN
    MP_TAC (← SPEC (← q r"x:real") SINCOS_PRINCIPAL_VALUE) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"y:real") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    ASM_MESON_TAC [CX_INJ, COMPLEX_DIV_LMUL, COMPLEX_NORM_ZERO]))

  let CEXP_CLOG ← prove
   r"!z. ~(z = Cx(&0)) ==> cexp(clog z) = z"
   (SIMP_TAC [CLOG_WORKS])

  -- Unwinding number.

  let unwinding ← new_definition
   r"unwinding(z) = (z - clog(cexp z)) / (Cx(&2 * pi) * ii)"

  let COMPLEX_II_NZ ← prove
   r"~(ii = Cx(&0))"
   (MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING)

  let UNWINDING_2PI ← prove
   r"Cx(&2 * pi) * ii * unwinding(z) = z - clog(cexp z)"
   (REWRITE_TAC [unwinding, COMPLEX_MUL_ASSOC] THEN
    MATCH_MP_TAC COMPLEX_DIV_LMUL THEN
    REWRITE_TAC [COMPLEX_ENTIRE, CX_INJ, COMPLEX_II_NZ] THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC)

  -- An example of how to get nice identities with unwinding number.

  let CLOG_MUL ← prove
   r"!w z. ~(w = Cx(&0)) /\ ~(z = Cx(&0))
           ==> clog(w * z) =
               clog(w) + clog(z) -
               Cx(&2 * pi) * ii * unwinding(clog w + clog z)"
   (← do
    pure (REWRITE_TAC [UNWINDING_2PI,
      ← ExceptT.mk (COMPLEX_RING (← q r"w + z - ((w + z) - c) = c:complex"))] THEN
    ASM_SIMP_TAC [CEXP_ADD, CEXP_CLOG]))

  -- @@RETURN BEGIN
  return { CEXP_EULER, DEMOIVRE, EXISTS_COMPLEX, COMPLEX_UNIMODULAR_POLAR,
           SIN_INTEGER_2PI, COS_INTEGER_2PI, SINCOS_PRINCIPAL_VALUE, clog, CLOG_WORKS,
           CEXP_CLOG, unwinding, COMPLEX_II_NZ, UNWINDING_2PI, CLOG_MUL }
  -- @@RETURN END

end HolComplex.ComplexTransc

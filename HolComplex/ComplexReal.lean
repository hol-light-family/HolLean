/- ========================================================================= -/
/- Trivial restriction of complex Groebner bases to reals.                 -/
/- ========================================================================= -/
/- File: HolComplex/ComplexReal.lean

  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Complex/complex_real.ml` (fefc2bf), by hand, in file order,
  in the style of HolLibrary/Galois.lean (see there and HolMath/Base.lean for
  the conventions).  Its `needs` closure is (by Complex/make.ml's order) Library/analysis.ml, Library/transc.ml, Complex/complexnumbers.ml, Library/floor.ml, Complex/complex_transc.ml, Complex/cpoly.ml, Complex/fundamental.ml, Complex/quelim.ml, Complex/complex_grobner.ml; the theorems it uses from
  them and from the core library are supplied via the CoreThms structures
  (SessionComplex.ComplexReal fills them).

  EVALUATION ORDER.  OCaml evaluates function arguments, tuples and list
  literals right to left, so in a proof the rules nearer the end are
  evaluated first.  Where one proof applies two or more rules that print or
  use counters (MESON, ARITH_RULE, INT_ARITH, TAUT, SET_RULE, ...) they are
  bound first, in OCaml's order.
-/

import HolLibrary.Analysis
import HolLibrary.Transc
import HolComplex.ComplexNumbers
import HolLibrary.Floor
import HolComplex.ComplexTransc
import HolComplex.CPoly
import HolComplex.Fundamental
import HolComplex.Quelim
import HolComplex.ComplexGrobner

open HolCore HolCore.Lib HolCore.Basics
open HolCore.Kernel hiding ASSUME INST TRANS MK_COMB EQ_MP
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal goalstate justification)
open HolLight HolLight.Syntax

namespace HolComplex.ComplexReal

/-- Theorems used from the core library and the parent Library files. -/
structure CoreThms1 where
  (CX_ADD CX_INJ CX_MUL CX_NEG CX_POW CX_SUB : thm)
  deriving Inhabited

/-- What complex_real.ml uses from Session besides theorems. -/
structure ComplexRealDeps where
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
  COMPLEX_ARITH : term → ExceptT String IO thm  -- complex_grobner.ml's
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
/- Trivial restriction of complex Groebner bases to reals.                   -/
/- (complex_real.ml 1-9)                                                     -/
/- ------------------------------------------------------------------------- -/

structure CReal where
  -- @@FIELDS
  GROBNER_REAL_ARITH : term → ExceptT String IO thm
  deriving Inhabited

@[nospecialize]
def setupCReal [HolBase] (D : ComplexRealDeps) :
    ExceptT String IO CReal := do
  -- @@SCOPE BEGIN
  let { COMPLEX_ARITH, .. } := D
  let { CX_ADD, CX_INJ, CX_MUL, CX_NEG, CX_POW, CX_SUB, .. } := D.core1
  -- @@SCOPE END

  let GROBNER_REAL_ARITH : term → ExceptT String IO thm ← do
    let loc_trans_conv ← GEN_REWRITE_CONV_NET TOP_SWEEP_CONV
     [← GSYM CX_INJ, CX_POW, CX_MUL, CX_ADD, CX_NEG, CX_SUB]
    pure (fun tm => do
      let th ← ExceptT.mk (loc_trans_conv tm)
      -- arguments right to left: COMPLEX_ARITH first
      let th2 ← COMPLEX_ARITH (← liftExcept (rand (concl th)))
      EQ_MP (← SYM th) th2)

  -- @@RETURN BEGIN
  return { GROBNER_REAL_ARITH }
  -- @@RETURN END

end HolComplex.ComplexReal

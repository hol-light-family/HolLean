/- ========================================================================= -/
/- Sums and products of families over arbitrary index sets (unordered sums   -/
/- and products), and sums over pairs of integers (family_sums.ml).          -/
/- ========================================================================= -/
/- File: HolMultiLib/FamilySums.lean

  Original (c) Copyright, John Harrison (see family_sums.ml).
  Lean4 translation by Chris Walton 2026

  A translation of HOL Light's `Multivariate/family_sums.ml`, in the style of
  HolMultiLib/Geom.lean: pure, the proofs translated by hand, one `let`
  per OCaml `let`, in file order.  The load-time effects are at their file
  positions.  What family_sums.ml uses from earlier files is passed in
  `FamilySumsDeps`.  SessionMultiLib/FamilySums.lean supplies it.
-/

import HolMultiLib.RealAnalysis

open HolCore HolCore.Lib
open HolCore.Kernel hiding ASSUME INST
open HolCore.Equal (ioconv lhs rhs lhand)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal)
open HolLight HolLight.Syntax

namespace HolMultiLib.FamilySums

/- The theorems family_sums.ml uses that the deps chain does not carry, grouped
   by the file that proves them. -/

structure QSessionThms where
  (CARD_CROSS EXISTS_UNIQUE_THM FINITE_IMAGE_INJ_GENERAL FINITE_INT_SEG INT_ABS_BOUNDS
   INT_ABS_NEG INT_ABS_POS int_abs_th INT_EQ_NEG2 INT_IMAGE int_max_th INT_NEG_NEG
   INT_OF_NUM_OF_INT LE_ADDR : thm)
  deriving Inhabited

structure QTopologyThms where
  (SERIES_0 SERIES_ADD SERIES_LIFT_ABSCONV_IMP_CONV SUMMABLE_FROM_ELSEWHERE_EQ SUMS_OFFSET : thm)
  deriving Inhabited

structure QComplexAlgebraThms where
  (CPRODUCT_IMAGE_GEN : thm)
  deriving Inhabited

structure QProductsThms where
  (PRODUCT_SUPERSET_LE : thm)
  deriving Inhabited


structure FamilySumsDeps where
  INT_RING : term → ExceptT String IO thm
  NUM_RING : term → ExceptT String IO thm
  ra : HolMultiLib.RealAnalysis.RealAnalysisDeps
  rza : HolMultiLib.RealAnalysis.RZA
  rzb : HolMultiLib.RealAnalysis.RZB
  rzc : HolMultiLib.RealAnalysis.RZC
  rzd : HolMultiLib.RealAnalysis.RZD
  rze : HolMultiLib.RealAnalysis.RZE
  rzf : HolMultiLib.RealAnalysis.RZF
  rzg : HolMultiLib.RealAnalysis.RZG
  rzh : HolMultiLib.RealAnalysis.RZH
  rzi : HolMultiLib.RealAnalysis.RZI
  rzj : HolMultiLib.RealAnalysis.RZJ
  rzk : HolMultiLib.RealAnalysis.RZK
  rzl : HolMultiLib.RealAnalysis.RZL
  rzm : HolMultiLib.RealAnalysis.RZM
  rzn : HolMultiLib.RealAnalysis.RZN
  rzo : HolMultiLib.RealAnalysis.RZO
  rzp : HolMultiLib.RealAnalysis.RZP
  rzq : HolMultiLib.RealAnalysis.RZQ
  rzr : HolMultiLib.RealAnalysis.RZR
  rzs : HolMultiLib.RealAnalysis.RZS
  rzt : HolMultiLib.RealAnalysis.RZT
  rzu : HolMultiLib.RealAnalysis.RZU
  rzv : HolMultiLib.RealAnalysis.RZV
  rzw : HolMultiLib.RealAnalysis.RZW
  rzx : HolMultiLib.RealAnalysis.RZX
  rzy : HolMultiLib.RealAnalysis.RZY
  rzz : HolMultiLib.RealAnalysis.RZZ
  rzaa : HolMultiLib.RealAnalysis.RZAA
  rzab : HolMultiLib.RealAnalysis.RZAB
  rzac : HolMultiLib.RealAnalysis.RZAC
  rzad : HolMultiLib.RealAnalysis.RZAD
  rzae : HolMultiLib.RealAnalysis.RZAE
  rzaf : HolMultiLib.RealAnalysis.RZAF
  rzag : HolMultiLib.RealAnalysis.RZAG
  rzah : HolMultiLib.RealAnalysis.RZAH
  rzai : HolMultiLib.RealAnalysis.RZAI
  rzaj : HolMultiLib.RealAnalysis.RZAJ
  rzak : HolMultiLib.RealAnalysis.RZAK
  rzal : HolMultiLib.RealAnalysis.RZAL
  rzam : HolMultiLib.RealAnalysis.RZAM
  rzan : HolMultiLib.RealAnalysis.RZAN
  rzao : HolMultiLib.RealAnalysis.RZAO
  rzap : HolMultiLib.RealAnalysis.RZAP
  rzaq : HolMultiLib.RealAnalysis.RZAQ
  rzar : HolMultiLib.RealAnalysis.RZAR
  rzas : HolMultiLib.RealAnalysis.RZAS
  rzat : HolMultiLib.RealAnalysis.RZAT
  rzau : HolMultiLib.RealAnalysis.RZAU
  rzav : HolMultiLib.RealAnalysis.RZAV
  rzaw : HolMultiLib.RealAnalysis.RZAW
  rzax : HolMultiLib.RealAnalysis.RZAX
  rzay : HolMultiLib.RealAnalysis.RZAY
  rzaz : HolMultiLib.RealAnalysis.RZAZ
  rzba : HolMultiLib.RealAnalysis.RZBA
  rzbb : HolMultiLib.RealAnalysis.RZBB
  rzbc : HolMultiLib.RealAnalysis.RZBC
  rzbd : HolMultiLib.RealAnalysis.RZBD
  rzbe : HolMultiLib.RealAnalysis.RZBE
  rzbf : HolMultiLib.RealAnalysis.RZBF
  rzbg : HolMultiLib.RealAnalysis.RZBG
  rzbh : HolMultiLib.RealAnalysis.RZBH
  rzbi : HolMultiLib.RealAnalysis.RZBI
  rzbj : HolMultiLib.RealAnalysis.RZBJ
  rzbk : HolMultiLib.RealAnalysis.RZBK
  rzbl : HolMultiLib.RealAnalysis.RZBL
  rzbm : HolMultiLib.RealAnalysis.RZBM
  rzbn : HolMultiLib.RealAnalysis.RZBN
  rzbo : HolMultiLib.RealAnalysis.RZBO
  rzbp : HolMultiLib.RealAnalysis.RZBP
  rzbq : HolMultiLib.RealAnalysis.RZBQ
  rzbr : HolMultiLib.RealAnalysis.RZBR
  rzbs : HolMultiLib.RealAnalysis.RZBS
  rzbt : HolMultiLib.RealAnalysis.RZBT
  rzbu : HolMultiLib.RealAnalysis.RZBU
  rzbv : HolMultiLib.RealAnalysis.RZBV
  rzbw : HolMultiLib.RealAnalysis.RZBW
  rzbx : HolMultiLib.RealAnalysis.RZBX
  rzby : HolMultiLib.RealAnalysis.RZBY
  rzbz : HolMultiLib.RealAnalysis.RZBZ
  rzca : HolMultiLib.RealAnalysis.RZCA
  rzcb : HolMultiLib.RealAnalysis.RZCB
  rzcc : HolMultiLib.RealAnalysis.RZCC
  rzcd : HolMultiLib.RealAnalysis.RZCD
  -- theorems
  qsession : QSessionThms
  qtopology : QTopologyThms
  qcomplexalgebra : QComplexAlgebraThms
  qproducts : QProductsThms

/- ------------------------------------------------------------------------- -/
/- prioritize_complex(); the definitions; uniqueness; finite index sets,     -/
/- congruence, the zero family; terms that vanish outside a subset.          -/
/- (family_sums.ml 1-356)                                                    -/
/- ------------------------------------------------------------------------- -/

structure FSA where
  -- @@FIELDS
  family_sums : thm
  family_sum : thm
  family_summable : thm
  FAMILY_SUMS_UNIQUE : thm
  FAMILY_SUM_UNIQUE : thm
  FAMILY_SUMS_SUMMABLE : thm
  FAMILY_SUMS_FAMILY_SUM : thm
  FAMILY_SUMS_FINITE : thm
  FAMILY_SUMS_FINITE_EQ : thm
  FAMILY_SUM_FINITE : thm
  FAMILY_SUMMABLE_FINITE : thm
  FAMILY_SUMS_TRIVIAL : thm
  FAMILY_SUM_TRIVIAL : thm
  FAMILY_SUMMABLE_TRIVIAL : thm
  FAMILY_SUMS_SING : thm
  FAMILY_SUM_SING : thm
  FAMILY_SUMMABLE_SING : thm
  FAMILY_SUMS_EQ : thm
  FAMILY_SUMS_IFF : thm
  FAMILY_SUM_EQ : thm
  FAMILY_SUMMABLE_IFF : thm
  FAMILY_SUMMABLE_EQ : thm
  FAMILY_SUMS_0 : thm
  FAMILY_SUM_0 : thm
  FAMILY_SUMMABLE_0 : thm
  FAMILY_SUMS_EQ_0 : thm
  FAMILY_SUM_EQ_0 : thm
  FAMILY_SUMMABLE_EQ_0 : thm
  FAMILY_SUMS_SUPERSET : thm
  FAMILY_SUM_SUPERSET : thm
  FAMILY_SUMMABLE_SUPERSET : thm
  FAMILY_SUMS_FINITE_SUPPORT : thm
  FAMILY_SUM_FINITE_SUPPORT : thm
  FAMILY_SUMMABLE_FINITE_SUPPORT : thm
  FAMILY_SUMS_RESTRICT : thm
  FAMILY_SUM_RESTRICT : thm
  FAMILY_SUMMABLE_RESTRICT : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSA [HolBase] (D : FamilySumsDeps) :
    ExceptT String IO FSA := do
  -- @@SCOPE BEGIN
  let { prioritize_complex, .. } := D.ra.ts.cn.cxa
  let { MESON, MESON_TAC, new_definition, NORM_ARITH, parse_as_infix, REAL_ARITH,
        SELECT_CONV, SET_TAC, .. } := D.ra.ts.cn.cx.cvx
  let { EMPTY_SUBSET, FINITE_EMPTY, FINITE_INTER, FINITE_SING, FINITE_UNION,
        .. } := D.ra.ts.cn.cx.cvx.core1
  let { INTER_SUBSET, .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_UNIV, MONO_EXISTS, .. } := D.ra.ts.cn.cx.cvx.core3
  let { SUBSET_REFL, SUBSET_UNION, .. } := D.ra.ts.cn.cx.cvx.core5
  let { SUBSET_UNIV, UNION_SUBSET, .. } := D.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.ra.ts.cn.cx.cvx.misc
  let { DIST_EQ_0, DIST_POS_LE, DIST_REFL, .. } := D.ra.ts.cn.cx.cvx.vec1
  let { VSUM_0, VSUM_CLAUSES, VSUM_EQ, VSUM_SING, VSUM_SUPERSET,
        .. } := D.ra.ts.cn.cx.cvx.vec4
  -- @@SCOPE END

  prioritize_complex

  -- The definitions.

  parse_as_infix ("family_sums", (12, "right"))

  let family_sums ← new_definition
   r"((f:A->real^N) family_sums l) s <=>
        !e. &0 < e
            ==> ?t. FINITE t /\ t SUBSET s /\
                    !u. FINITE u /\ t SUBSET u /\ u SUBSET s
                        ==> dist(vsum u f,l) < e"

  let family_sum ← new_definition
   r"family_sum s (f:A->real^N) = @l. (f family_sums l) s"

  let family_summable ← new_definition
   r"family_summable s (f:A->real^N) <=> ?l. (f family_sums l) s"

  -- Uniqueness of the limit, and the relation between the three notions.

  let FAMILY_SUMS_UNIQUE ← prove
   r"!s f:A->real^N l l'.
        (f family_sums l) s /\ (f family_sums l') s ==> l = l'"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_sums] THEN STRIP_TAC THEN
    REWRITE_TAC [← GSYM DIST_EQ_0] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x /\ ~(&0 < x) ==> x = &0")) THEN
    REWRITE_TAC [DIST_POS_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"dist(l:real^N,l') / &2")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"dist(l:real^N,l') / &2")) THEN
    ASM_REWRITE_TAC [REAL_HALF] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t1:A->bool") STRIP_ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t2:A->bool") STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t1 UNION t2:A->bool")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t1 UNION t2:A->bool")) THEN
    ASM_REWRITE_TAC [FINITE_UNION, UNION_SUBSET, SUBSET_UNION] THEN
    CONV_TAC (fun t => NORM_ARITH t))

  let FAMILY_SUM_UNIQUE ← prove
   r"!s f:A->real^N l. (f family_sums l) s ==> family_sum s f = l"
   (REWRITE_TAC [family_sum] THEN MESON_TAC [FAMILY_SUMS_UNIQUE])

  let FAMILY_SUMS_SUMMABLE ← prove
   r"!s f:A->real^N l. (f family_sums l) s ==> family_summable s f"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [])

  let FAMILY_SUMS_FAMILY_SUM ← prove
   r"!s f:A->real^N.
        (f family_sums (family_sum s f)) s <=> family_summable s f"
   (REWRITE_TAC [family_sum, family_summable] THEN
    CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV) THEN REWRITE_TAC [])

  -- Finite index sets, congruence, the zero family.

  let FAMILY_SUMS_FINITE ← prove
   r"!s f:A->real^N. FINITE s ==> (f family_sums (vsum s f)) s"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_sums] THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    EXISTS_TAC (← q r"s:A->bool") THEN ASM_REWRITE_TAC [SUBSET_REFL] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"u:A->bool = s") SUBST1_TAC THENL
     [ASM SET_TAC [], ASM_REWRITE_TAC [DIST_REFL]])

  let FAMILY_SUMS_FINITE_EQ ← prove
   r"!s f:A->real^N l. FINITE s ==> ((f family_sums l) s <=> vsum s f = l)"
   (MESON_TAC [FAMILY_SUMS_FINITE, FAMILY_SUMS_UNIQUE])

  let FAMILY_SUM_FINITE ← prove
   r"!s f:A->real^N. FINITE s ==> family_sum s f = vsum s f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_SIMP_TAC [FAMILY_SUMS_FINITE])

  let FAMILY_SUMMABLE_FINITE ← prove
   r"!s f:A->real^N. FINITE s ==> family_summable s f"
   (MESON_TAC [FAMILY_SUMS_FINITE, FAMILY_SUMS_SUMMABLE])

  let FAMILY_SUMS_TRIVIAL ← prove
   r"!f:A->real^N. (f family_sums vec 0) {}"
   (SIMP_TAC [FAMILY_SUMS_FINITE_EQ, FINITE_EMPTY, VSUM_CLAUSES])

  let FAMILY_SUM_TRIVIAL ← prove
   r"!f:A->real^N. family_sum {} f = vec 0"
   (SIMP_TAC [FAMILY_SUM_FINITE, FINITE_EMPTY, VSUM_CLAUSES])

  let FAMILY_SUMMABLE_TRIVIAL ← prove
   r"!f:A->real^N. family_summable {} f"
   (SIMP_TAC [FAMILY_SUMMABLE_FINITE, FINITE_EMPTY])

  let FAMILY_SUMS_SING ← prove
   r"!f:A->real^N a. (f family_sums f a) {a}"
   (SIMP_TAC [FAMILY_SUMS_FINITE_EQ, FINITE_SING, VSUM_SING])

  let FAMILY_SUM_SING ← prove
   r"!f:A->real^N a. family_sum {a} f = f a"
   (SIMP_TAC [FAMILY_SUM_FINITE, FINITE_SING, VSUM_SING])

  let FAMILY_SUMMABLE_SING ← prove
   r"!f:A->real^N a. family_summable {a} f"
   (SIMP_TAC [FAMILY_SUMMABLE_FINITE, FINITE_SING])

  let FAMILY_SUMS_EQ ← prove
   r"!s f g:A->real^N l.
        (!x. x IN s ==> f x = g x) /\ (f family_sums l) s
        ==> (g family_sums l) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_sums] THEN STRIP_TAC THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"vsum u (g:A->real^N) = vsum u f") SUBST1_TAC THENL
     [MATCH_MP_TAC VSUM_EQ THEN ASM SET_TAC [], ASM_SIMP_TAC []])

  let FAMILY_SUMS_IFF ← prove
   r"!s f g:A->real^N l.
        (!x. x IN s ==> f x = g x)
        ==> ((f family_sums l) s <=> (g family_sums l) s)"
   (MESON_TAC [FAMILY_SUMS_EQ])

  let FAMILY_SUM_EQ ← prove
   r"!s f g:A->real^N.
        (!x. x IN s ==> f x = g x) ==> family_sum s f = family_sum s g"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_sum] THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_IFF THEN
    ASM_REWRITE_TAC [])

  let FAMILY_SUMMABLE_IFF ← prove
   r"!s f g:A->real^N.
        (!x. x IN s ==> f x = g x)
        ==> (family_summable s f <=> family_summable s g)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_summable] THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_IFF THEN
    ASM_REWRITE_TAC [])

  let FAMILY_SUMMABLE_EQ ← prove
   r"!s f g:A->real^N.
        (!x. x IN s ==> f x = g x) /\ family_summable s f
        ==> family_summable s g"
   (MESON_TAC [FAMILY_SUMMABLE_IFF])

  let FAMILY_SUMS_0 ← prove
   r"!s:A->bool. ((\x. vec 0) family_sums (vec 0:real^N)) s"
   (REWRITE_TAC [family_sums, VSUM_0, DIST_REFL] THEN
    MESON_TAC [FINITE_EMPTY, EMPTY_SUBSET])

  let FAMILY_SUM_0 ← prove
   r"!s:A->bool. family_sum s (\x. vec 0) = (vec 0:real^N)"
   (GEN_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    REWRITE_TAC [FAMILY_SUMS_0])

  let FAMILY_SUMMABLE_0 ← prove
   r"!s:A->bool. family_summable s (\x. vec 0:real^N)"
   (MESON_TAC [FAMILY_SUMS_0, FAMILY_SUMS_SUMMABLE])

  let FAMILY_SUMS_EQ_0 ← prove
   r"!s f:A->real^N.
        (!x. x IN s ==> f x = vec 0) ==> (f family_sums vec 0) s"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_EQ THEN
    EXISTS_TAC (← q r"(\x. vec 0):A->real^N") THEN
    ASM_SIMP_TAC [FAMILY_SUMS_0])

  let FAMILY_SUM_EQ_0 ← prove
   r"!s f:A->real^N.
        (!x. x IN s ==> f x = vec 0) ==> family_sum s f = vec 0"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_SIMP_TAC [FAMILY_SUMS_EQ_0])

  let FAMILY_SUMMABLE_EQ_0 ← prove
   r"!s f:A->real^N.
        (!x. x IN s ==> f x = vec 0) ==> family_summable s f"
   (MESON_TAC [FAMILY_SUMS_EQ_0, FAMILY_SUMS_SUMMABLE])

  -- Terms that vanish outside a subset of the index set.

  let FAMILY_SUMS_SUPERSET ← prove
   r"!s t f:A->real^N l.
        t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> ((f family_sums l) s <=> (f family_sums l) t)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_sums] THEN EQ_TAC THEN
    DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t0:A->bool") STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC (← q r"t0 INTER t:A->bool") THEN
      ASM_SIMP_TAC [FINITE_INTER, INTER_SUBSET] THEN
      X_GEN_TAC (← q r"v:A->bool") THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"v UNION t0:A->bool")) THEN
      ASM_REWRITE_TAC [FINITE_UNION, SUBSET_UNION, UNION_SUBSET] THEN
      ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
      MATCH_MP_TAC (← MESON []
       (← q r"(a:real^N) = b ==> dist(a,l) < e ==> dist(b,l) < e")) THEN
      MATCH_MP_TAC VSUM_SUPERSET THEN ASM SET_TAC [],
      EXISTS_TAC (← q r"t0:A->bool") THEN ASM_REWRITE_TAC [] THEN
      CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
      X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u INTER t:A->bool")) THEN
      ASM_SIMP_TAC [FINITE_INTER, INTER_SUBSET] THEN
      ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
      MATCH_MP_TAC (← MESON []
       (← q r"(a:real^N) = b ==> dist(a,l) < e ==> dist(b,l) < e")) THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN ASM SET_TAC []])

  let FAMILY_SUM_SUPERSET ← prove
   r"!s t f:A->real^N.
        t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> family_sum s f = family_sum t f"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_sum] THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_SUPERSET THEN
    ASM_REWRITE_TAC [])

  let FAMILY_SUMMABLE_SUPERSET ← prove
   r"!s t f:A->real^N.
        t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> (family_summable s f <=> family_summable t f)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_summable] THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_SUPERSET THEN
    ASM_REWRITE_TAC [])

  let FAMILY_SUMS_FINITE_SUPPORT ← prove
   r"!s t f:A->real^N.
        FINITE t /\ t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> (f family_sums (vsum t f)) s"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"t:A->bool", ← q r"f:A->real^N",
                      ← q r"vsum t (f:A->real^N)"] FAMILY_SUMS_SUPERSET) THEN
    ASM_SIMP_TAC [FAMILY_SUMS_FINITE])

  let FAMILY_SUM_FINITE_SUPPORT ← prove
   r"!s t f:A->real^N.
        FINITE t /\ t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> family_sum s f = vsum t f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_SIMP_TAC [FAMILY_SUMS_FINITE_SUPPORT])

  let FAMILY_SUMMABLE_FINITE_SUPPORT ← prove
   r"!s t f:A->real^N.
        FINITE t /\ t SUBSET s /\ (!x. x IN s /\ ~(x IN t) ==> f x = vec 0)
        ==> family_summable s f"
   (MESON_TAC [FAMILY_SUMS_FINITE_SUPPORT, FAMILY_SUMS_SUMMABLE])

  let FAMILY_SUMS_RESTRICT ← prove
   r"!s f:A->real^N l.
        ((\x. if x IN s then f x else vec 0) family_sums l) (:A) <=>
        (f family_sums l) s"
   (REPEAT GEN_TAC THEN
    MP_TAC (← ISPECL
     [← q r"(:A)", ← q r"s:A->bool", ← q r"\x. if x IN s then (f:A->real^N) x else vec 0",
      ← q r"l:real^N"] FAMILY_SUMS_SUPERSET) THEN
    SIMP_TAC [SUBSET_UNIV, IN_UNIV] THEN DISCH_THEN (K ALL_TAC) THEN
    MATCH_MP_TAC FAMILY_SUMS_IFF THEN SIMP_TAC [])

  let FAMILY_SUM_RESTRICT ← prove
   r"!s f:A->real^N.
        family_sum (:A) (\x. if x IN s then f x else vec 0) = family_sum s f"
   (REWRITE_TAC [family_sum, FAMILY_SUMS_RESTRICT])

  let FAMILY_SUMMABLE_RESTRICT ← prove
   r"!s f:A->real^N.
        family_summable (:A) (\x. if x IN s then f x else vec 0) <=>
        family_summable s f"
   (REWRITE_TAC [family_summable, FAMILY_SUMS_RESTRICT])

  -- @@RETURN BEGIN
  pure { family_sums, family_sum, family_summable, FAMILY_SUMS_UNIQUE, FAMILY_SUM_UNIQUE,
         FAMILY_SUMS_SUMMABLE, FAMILY_SUMS_FAMILY_SUM, FAMILY_SUMS_FINITE,
         FAMILY_SUMS_FINITE_EQ, FAMILY_SUM_FINITE, FAMILY_SUMMABLE_FINITE,
         FAMILY_SUMS_TRIVIAL, FAMILY_SUM_TRIVIAL, FAMILY_SUMMABLE_TRIVIAL,
         FAMILY_SUMS_SING, FAMILY_SUM_SING, FAMILY_SUMMABLE_SING, FAMILY_SUMS_EQ,
         FAMILY_SUMS_IFF, FAMILY_SUM_EQ, FAMILY_SUMMABLE_IFF, FAMILY_SUMMABLE_EQ,
         FAMILY_SUMS_0, FAMILY_SUM_0, FAMILY_SUMMABLE_0, FAMILY_SUMS_EQ_0, FAMILY_SUM_EQ_0,
         FAMILY_SUMMABLE_EQ_0, FAMILY_SUMS_SUPERSET, FAMILY_SUM_SUPERSET,
         FAMILY_SUMMABLE_SUPERSET, FAMILY_SUMS_FINITE_SUPPORT, FAMILY_SUM_FINITE_SUPPORT,
         FAMILY_SUMMABLE_FINITE_SUPPORT, FAMILY_SUMS_RESTRICT, FAMILY_SUM_RESTRICT,
         FAMILY_SUMMABLE_RESTRICT }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The sum lies in closed sets containing the partial sums; linearity;       -/
/- complex-valued families.                                                  -/
/- (family_sums.ml 358-708)                                                  -/
/- ------------------------------------------------------------------------- -/

structure FSB where
  -- @@FIELDS
  FAMILY_SUMS_IN_CLOSED_SET : thm
  FAMILY_SUMS_DIST_LE : thm
  FAMILY_SUMS_ADD : thm
  FAMILY_SUMS_LINEAR : thm
  FAMILY_SUMS_CMUL : thm
  FAMILY_SUMS_NEG : thm
  FAMILY_SUMS_SUB : thm
  FAMILY_SUMS_VSUM : thm
  FAMILY_SUMMABLE_ADD : thm
  FAMILY_SUMMABLE_LINEAR : thm
  FAMILY_SUMMABLE_CMUL : thm
  FAMILY_SUMMABLE_NEG : thm
  FAMILY_SUMMABLE_SUB : thm
  FAMILY_SUMMABLE_VSUM : thm
  FAMILY_SUM_ADD : thm
  FAMILY_SUM_LINEAR : thm
  FAMILY_SUM_CMUL : thm
  FAMILY_SUM_NEG : thm
  FAMILY_SUM_SUB : thm
  FAMILY_SUM_VSUM : thm
  FAMILY_SUMS_COMPLEX_LMUL : thm
  FAMILY_SUMS_COMPLEX_RMUL : thm
  FAMILY_SUMS_COMPLEX_DIV : thm
  FAMILY_SUMS_CNJ : thm
  FAMILY_SUMS_RE : thm
  FAMILY_SUMS_IM : thm
  FAMILY_SUMS_CX : thm
  FAMILY_SUMS_REAL : thm
  FAMILY_SUMMABLE_COMPLEX_LMUL : thm
  FAMILY_SUMMABLE_COMPLEX_RMUL : thm
  FAMILY_SUMMABLE_COMPLEX_DIV : thm
  FAMILY_SUMMABLE_CNJ : thm
  FAMILY_SUMMABLE_RE : thm
  FAMILY_SUMMABLE_IM : thm
  FAMILY_SUM_COMPLEX_LMUL : thm
  FAMILY_SUM_COMPLEX_RMUL : thm
  FAMILY_SUM_COMPLEX_DIV : thm
  FAMILY_SUM_CNJ : thm
  FAMILY_SUM_RE : thm
  FAMILY_SUM_IM : thm
  FAMILY_SUM_CX : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSB [HolBase] (D : FamilySumsDeps) (BFSA : FSA) :
    ExceptT String IO FSB := do
  -- @@SCOPE BEGIN
  let { FAMILY_SUM_UNIQUE, family_summable, family_sums, FAMILY_SUMS_0, FAMILY_SUMS_EQ_0,
        FAMILY_SUMS_FAMILY_SUM, FAMILY_SUMS_SUMMABLE, FAMILY_SUMS_UNIQUE, .. } := BFSA
  let { complex_div, .. } := D.ra.ts.cn.cxa
  let { COMPLEX_MUL_SYM, .. } := D.ra.ts.cn.cxb
  let { COMPLEX_CMUL, CX_ADD, CX_MUL, IM_ADD, IM_CMUL, RE_ADD, RE_CMUL, RE_CX,
        .. } := D.ra.ts.cn.cxc
  let { CNJ_CNJ, .. } := D.ra.ts.cn.cxg
  let { LINEAR_CNJ, LINEAR_COMPLEX_MUL, .. } := D.ra.ts.cn.cxh
  let { real, .. } := D.ra.ts.cn.cxi
  let { MESON_TAC, NORM_ARITH, .. } := D.ra.ts.cn.cx.cvx
  let { ETA_AX, FINITE_INDUCT_STRONG, FINITE_UNION, .. } := D.ra.ts.cn.cx.cvx.core1
  let { IMP_CONJ, .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_INSERT, MONO_EXISTS, .. } := D.ra.ts.cn.cx.cvx.core3
  let { REAL_LET_TRANS, REAL_LT_DIV, REAL_LT_RDIV_EQ, .. } := D.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_SYM, SUBSET_UNION, .. } := D.ra.ts.cn.cx.cvx.core5
  let { o_DEF, UNION_SUBSET, .. } := D.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.ra.ts.cn.cx.cvx.misc
  let { DIST_SYM, .. } := D.ra.ts.cn.cx.cvx.vec1
  let { DROP_ADD, DROP_CMUL, LIFT_ADD, LIFT_CMUL, LIFT_DROP, LIFT_EQ, LIFT_NUM,
        LINEAR_SCALING, LINEAR_SUB, LINEAR_VSUM, .. } := D.ra.ts.cn.cx.cvx.vec2
  let { dist, linear, VECTOR_SUB, VSUM_ADD, VSUM_CLAUSES, VSUM_NEG,
        .. } := D.ra.ts.cn.cx.cvx.vec4
  let { CLOSED_APPROACHABLE, CLOSED_CBALL, .. } := D.ra.ts.cn.cx.cvx.top1
  let { IN_CBALL, .. } := D.ra.ts.cn.cx.cvx.top4
  let { LINEAR_BOUNDED_POS, .. } := D.ra.ts.cn.ms.ig.dv.qvec
  -- @@SCOPE END

  -- The sum lies in every closed set that contains the finite partial sums
  -- from some finite set on.

  let FAMILY_SUMS_IN_CLOSED_SET ← prove
   r"!s f:A->real^N l t c.
        (f family_sums l) s /\ closed c /\ FINITE t /\ t SUBSET s /\
        (!u. FINITE u /\ t SUBSET u /\ u SUBSET s ==> vsum u f IN c)
        ==> l IN c"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_sums] THEN STRIP_TAC THEN
    FIRST_ASSUM (fun th => tactic_of do
      pure (GEN_REWRITE_TAC I [← GSYM (← MATCH_MP CLOSED_APPROACHABLE th)])) THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t1:A->bool") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"vsum (t UNION t1) (f:A->real^N)") THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC [FINITE_UNION, UNION_SUBSET, SUBSET_UNION])

  let FAMILY_SUMS_DIST_LE ← prove
   r"!s f:A->real^N l t a b.
        (f family_sums l) s /\ FINITE t /\ t SUBSET s /\
        (!u. FINITE u /\ t SUBSET u /\ u SUBSET s ==> dist(vsum u f,a) <= b)
        ==> dist(l,a) <= b"
   (REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC [DIST_SYM] THEN
    REWRITE_TAC [← GSYM IN_CBALL] THEN
    MATCH_MP_TAC FAMILY_SUMS_IN_CLOSED_SET THEN
    MAP_EVERY EXISTS_TAC [← q r"s:A->bool", ← q r"f:A->real^N", ← q r"t:A->bool"] THEN
    ASM_REWRITE_TAC [CLOSED_CBALL, IN_CBALL] THEN
    ONCE_REWRITE_TAC [DIST_SYM] THEN ASM_REWRITE_TAC [])

  -- Linearity.

  let FAMILY_SUMS_ADD ← prove
   r"!s f g:A->real^N l m.
        (f family_sums l) s /\ (g family_sums m) s
        ==> ((\x. f x + g x) family_sums (l + m)) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_sums] THEN STRIP_TAC THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t1:A->bool") STRIP_ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t2:A->bool") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"t1 UNION t2:A->bool") THEN
    ASM_REWRITE_TAC [FINITE_UNION, UNION_SUBSET] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN ASM_SIMP_TAC [VSUM_ADD] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:A->bool")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:A->bool")) THEN
    ASM_REWRITE_TAC [] THEN CONV_TAC (fun t => NORM_ARITH t))

  let FAMILY_SUMS_LINEAR ← prove
   r"!s f:A->real^M h:real^M->real^N l.
        (f family_sums l) s /\ linear h
        ==> ((\x. h(f x)) family_sums h l) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_sums] THEN STRIP_TAC THEN
    FIRST_ASSUM (X_CHOOSE_THEN (← q r"B:real") STRIP_ASSUME_TAC o
      MATCH_MP LINEAR_BOUNDED_POS) THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / B:real")) THEN
    ASM_SIMP_TAC [REAL_LT_DIV] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:A->bool")) THEN ASM_REWRITE_TAC [] THEN
    ASM_SIMP_TAC [← GSYM (← REWRITE_RULE [o_DEF] LINEAR_VSUM)] THEN
    REWRITE_TAC [dist] THEN ASM_SIMP_TAC [← GSYM LINEAR_SUB] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC (← q r"B * norm(vsum u (f:A->real^M) - l)") THEN
    ASM_REWRITE_TAC [] THEN ONCE_REWRITE_TAC [REAL_MUL_SYM] THEN
    ASM_SIMP_TAC [← GSYM REAL_LT_RDIV_EQ])

  let FAMILY_SUMS_CMUL ← prove
   r"!s f:A->real^N l c.
        (f family_sums l) s ==> ((\x. c % f x) family_sums (c % l)) s"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"f:A->real^N", ← q r"\x:real^N. c % x",
                      ← q r"l:real^N"]
      FAMILY_SUMS_LINEAR) THEN
    ASM_REWRITE_TAC [LINEAR_SCALING])

  let FAMILY_SUMS_NEG ← prove
   r"!s f:A->real^N l.
        (f family_sums l) s ==> ((\x. --(f x)) family_sums (--l)) s"
   (REWRITE_TAC [family_sums, VSUM_NEG,
                 ← NORM_ARITH (← q r"dist(--x:real^N,--y) = dist(x,y)")])

  let FAMILY_SUMS_SUB ← prove
   r"!s f g:A->real^N l m.
        (f family_sums l) s /\ (g family_sums m) s
        ==> ((\x. f x - g x) family_sums (l - m)) s"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [VECTOR_SUB] THEN
    MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_SIMP_TAC [FAMILY_SUMS_NEG])

  let FAMILY_SUMS_VSUM ← prove
   r"!s k f:B->A->real^N l.
        FINITE k /\ (!i. i IN k ==> ((f i) family_sums (l i)) s)
        ==> ((\x. vsum k (\i. f i x)) family_sums (vsum k l)) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN
    SPEC_TAC (← q r"k:B->bool", ← q r"k:B->bool") THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC [VSUM_CLAUSES, FAMILY_SUMS_0, IN_INSERT] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_ADD THEN
    ASM_SIMP_TAC [ETA_AX])

  let FAMILY_SUMMABLE_ADD ← prove
   r"!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_summable s (\x. f x + g x)"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_ADD])

  let FAMILY_SUMMABLE_LINEAR ← prove
   r"!s f:A->real^M h:real^M->real^N.
        family_summable s f /\ linear h ==> family_summable s (\x. h(f x))"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_LINEAR])

  let FAMILY_SUMMABLE_CMUL ← prove
   r"!s f:A->real^N c.
        family_summable s f ==> family_summable s (\x. c % f x)"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_CMUL])

  let FAMILY_SUMMABLE_NEG ← prove
   r"!s f:A->real^N.
        family_summable s f ==> family_summable s (\x. --(f x))"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_NEG])

  let FAMILY_SUMMABLE_SUB ← prove
   r"!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_summable s (\x. f x - g x)"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_SUB])

  let FAMILY_SUMMABLE_VSUM ← prove
   r"!s k f:B->A->real^N.
        FINITE k /\ (!i. i IN k ==> family_summable s (f i))
        ==> family_summable s (\x. vsum k (\i. f i x))"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN
    EXISTS_TAC (← q r"vsum k (\i:B. family_sum s ((f:B->A->real^N) i))") THEN
    MATCH_MP_TAC FAMILY_SUMS_VSUM THEN
    ASM_SIMP_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_ADD ← prove
   r"!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_sum s (\x. f x + g x) = family_sum s f + family_sum s g"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_ADD THEN ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_LINEAR ← prove
   r"!s f:A->real^M h:real^M->real^N.
        family_summable s f /\ linear h
        ==> family_sum s (\x. h(f x)) = h(family_sum s f)"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_LINEAR THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_CMUL ← prove
   r"!s f:A->real^N c.
        family_summable s f
        ==> family_sum s (\x. c % f x) = c % family_sum s f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_CMUL THEN ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_NEG ← prove
   r"!s f:A->real^N.
        family_summable s f
        ==> family_sum s (\x. --(f x)) = --(family_sum s f)"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_NEG THEN ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_SUB ← prove
   r"!s f g:A->real^N.
        family_summable s f /\ family_summable s g
        ==> family_sum s (\x. f x - g x) = family_sum s f - family_sum s g"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_SUB THEN ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_VSUM ← prove
   r"!s k f:B->A->real^N.
        FINITE k /\ (!i. i IN k ==> family_summable s (f i))
        ==> family_sum s (\x. vsum k (\i. f i x)) =
            vsum k (\i. family_sum s (f i))"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_VSUM THEN
    ASM_SIMP_TAC [FAMILY_SUMS_FAMILY_SUM])

  -- Complex-valued families: multiplication by a constant, conjugation, real
  -- and imaginary parts. The real-valued families Re o f and Im o f are taken
  -- with values in real^1; FAMILY_SUMS_CX relates such families to families
  -- of real complex numbers.

  let FAMILY_SUMS_COMPLEX_LMUL ← prove
   r"!s f:A->complex l c.
        (f family_sums l) s ==> ((\x. c * f x) family_sums (c * l)) s"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"f:A->complex", ← q r"\z:complex. c * z",
                      ← q r"l:complex"]
      FAMILY_SUMS_LINEAR) THEN
    ASM_REWRITE_TAC [LINEAR_COMPLEX_MUL])

  let FAMILY_SUMS_COMPLEX_RMUL ← prove
   r"!s f:A->complex l c.
        (f family_sums l) s ==> ((\x. f x * c) family_sums (l * c)) s"
   (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN
    REWRITE_TAC [FAMILY_SUMS_COMPLEX_LMUL])

  let FAMILY_SUMS_COMPLEX_DIV ← prove
   r"!s f:A->complex l c.
        (f family_sums l) s ==> ((\x. f x / c) family_sums (l / c)) s"
   (REWRITE_TAC [complex_div, FAMILY_SUMS_COMPLEX_RMUL])

  let FAMILY_SUMS_CNJ ← prove
   r"!s f:A->complex l.
        ((\x. cnj(f x)) family_sums cnj l) s <=> (f family_sums l) s"
   (SUBGOAL_THEN
     (← q r"!s f:A->complex l.
        (f family_sums l) s ==> ((\x. cnj(f x)) family_sums cnj l) s")
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_LINEAR THEN
      ASM_REWRITE_TAC [LINEAR_CNJ],
      REPEAT GEN_TAC THEN EQ_TAC THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (ANTE_RES_THEN MP_TAC) THEN
      REWRITE_TAC [CNJ_CNJ, ETA_AX]])

  let FAMILY_SUMS_RE ← prove
   r"!s f:A->complex l.
        (f family_sums l) s
        ==> ((\x. lift(Re(f x))) family_sums lift(Re l)) s"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"f:A->complex", ← q r"\z:complex. lift(Re z)",
                      ← q r"l:complex"] FAMILY_SUMS_LINEAR) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC [linear, RE_ADD, RE_CMUL, LIFT_ADD, LIFT_CMUL])

  let FAMILY_SUMS_IM ← prove
   r"!s f:A->complex l.
        (f family_sums l) s
        ==> ((\x. lift(Im(f x))) family_sums lift(Im l)) s"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"f:A->complex", ← q r"\z:complex. lift(Im z)",
                      ← q r"l:complex"] FAMILY_SUMS_LINEAR) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC [linear, IM_ADD, IM_CMUL, LIFT_ADD, LIFT_CMUL])

  let FAMILY_SUMS_CX ← prove
   r"!s f:A->real l.
        ((\x. Cx(f x)) family_sums Cx l) s <=>
        ((\x. lift(f x)) family_sums lift l) s"
   (REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THENL
     [FIRST_ASSUM (MP_TAC o MATCH_MP FAMILY_SUMS_RE) THEN
      REWRITE_TAC [RE_CX],
      MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"\x:A. lift(f x)", ← q r"\v:real^1. Cx(drop v)",
                        ← q r"lift l"] FAMILY_SUMS_LINEAR) THEN
      ASM_REWRITE_TAC [LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC [linear, DROP_ADD, DROP_CMUL, CX_ADD, COMPLEX_CMUL, CX_MUL]])

  let FAMILY_SUMS_REAL ← prove
   r"!s f:A->complex l.
        (f family_sums l) s /\ (!x. x IN s ==> real(f x)) ==> real l"
   (REPEAT GEN_TAC THEN REWRITE_TAC [real] THEN STRIP_TAC THEN
    REWRITE_TAC [← GSYM LIFT_EQ, LIFT_NUM] THEN
    MATCH_MP_TAC FAMILY_SUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [← q r"s:A->bool", ← q r"\x:A. lift(Im((f:A->complex) x))"] THEN
    ASM_SIMP_TAC [FAMILY_SUMS_IM] THEN MATCH_MP_TAC FAMILY_SUMS_EQ_0 THEN
    ASM_SIMP_TAC [LIFT_NUM])

  let FAMILY_SUMMABLE_COMPLEX_LMUL ← prove
   r"!s f:A->complex c.
        family_summable s f ==> family_summable s (\x. c * f x)"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_COMPLEX_LMUL])

  let FAMILY_SUMMABLE_COMPLEX_RMUL ← prove
   r"!s f:A->complex c.
        family_summable s f ==> family_summable s (\x. f x * c)"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_COMPLEX_RMUL])

  let FAMILY_SUMMABLE_COMPLEX_DIV ← prove
   r"!s f:A->complex c.
        family_summable s f ==> family_summable s (\x. f x / c)"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_COMPLEX_DIV])

  let FAMILY_SUMMABLE_CNJ ← prove
   r"!s f:A->complex.
        family_summable s (\x. cnj(f x)) <=> family_summable s f"
   (REWRITE_TAC [family_summable] THEN
    MESON_TAC [FAMILY_SUMS_CNJ, CNJ_CNJ])

  let FAMILY_SUMMABLE_RE ← prove
   r"!s f:A->complex.
        family_summable s f ==> family_summable s (\x. lift(Re(f x)))"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_RE])

  let FAMILY_SUMMABLE_IM ← prove
   r"!s f:A->complex.
        family_summable s f ==> family_summable s (\x. lift(Im(f x)))"
   (REWRITE_TAC [family_summable] THEN MESON_TAC [FAMILY_SUMS_IM])

  let FAMILY_SUM_COMPLEX_LMUL ← prove
   r"!s f:A->complex c.
        family_summable s f
        ==> family_sum s (\x. c * f x) = c * family_sum s f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_LMUL THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_COMPLEX_RMUL ← prove
   r"!s f:A->complex c.
        family_summable s f
        ==> family_sum s (\x. f x * c) = family_sum s f * c"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_RMUL THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_COMPLEX_DIV ← prove
   r"!s f:A->complex c.
        family_summable s f
        ==> family_sum s (\x. f x / c) = family_sum s f / c"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_DIV THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_CNJ ← prove
   r"!s f:A->complex.
        family_summable s f
        ==> family_sum s (\x. cnj(f x)) = cnj(family_sum s f)"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_CNJ, FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_RE ← prove
   r"!s f:A->complex.
        family_summable s f
        ==> family_sum s (\x. lift(Re(f x))) = lift(Re(family_sum s f))"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_RE THEN ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_IM ← prove
   r"!s f:A->complex.
        family_summable s f
        ==> family_sum s (\x. lift(Im(f x))) = lift(Im(family_sum s f))"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_IM THEN ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUM_CX ← prove
   r"!s f:A->real.
        family_summable s (\x. lift(f x))
        ==> family_sum s (\x. Cx(f x)) =
            Cx(drop(family_sum s (\x. lift(f x))))"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_CX, LIFT_DROP, FAMILY_SUMS_FAMILY_SUM])

  -- @@RETURN BEGIN
  pure { FAMILY_SUMS_IN_CLOSED_SET, FAMILY_SUMS_DIST_LE, FAMILY_SUMS_ADD,
         FAMILY_SUMS_LINEAR, FAMILY_SUMS_CMUL, FAMILY_SUMS_NEG, FAMILY_SUMS_SUB,
         FAMILY_SUMS_VSUM, FAMILY_SUMMABLE_ADD, FAMILY_SUMMABLE_LINEAR,
         FAMILY_SUMMABLE_CMUL, FAMILY_SUMMABLE_NEG, FAMILY_SUMMABLE_SUB,
         FAMILY_SUMMABLE_VSUM, FAMILY_SUM_ADD, FAMILY_SUM_LINEAR, FAMILY_SUM_CMUL,
         FAMILY_SUM_NEG, FAMILY_SUM_SUB, FAMILY_SUM_VSUM, FAMILY_SUMS_COMPLEX_LMUL,
         FAMILY_SUMS_COMPLEX_RMUL, FAMILY_SUMS_COMPLEX_DIV, FAMILY_SUMS_CNJ,
         FAMILY_SUMS_RE, FAMILY_SUMS_IM, FAMILY_SUMS_CX, FAMILY_SUMS_REAL,
         FAMILY_SUMMABLE_COMPLEX_LMUL, FAMILY_SUMMABLE_COMPLEX_RMUL,
         FAMILY_SUMMABLE_COMPLEX_DIV, FAMILY_SUMMABLE_CNJ, FAMILY_SUMMABLE_RE,
         FAMILY_SUMMABLE_IM, FAMILY_SUM_COMPLEX_LMUL, FAMILY_SUM_COMPLEX_RMUL,
         FAMILY_SUM_COMPLEX_DIV, FAMILY_SUM_CNJ, FAMILY_SUM_RE, FAMILY_SUM_IM, FAMILY_SUM_CX }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- The Cauchy criterion and boundedness; order properties of real-valued     -/
/- families and bounds for the norm; finitely many large terms, countable    -/
/- support.                                                                  -/
/- (family_sums.ml 710-1057)                                                 -/
/- ------------------------------------------------------------------------- -/

structure FSC where
  -- @@FIELDS
  FAMILY_SUMMABLE_CAUCHY : thm
  FAMILY_SUMMABLE_BOUNDED : thm
  FAMILY_SUMMABLE_SUBSET : thm
  FAMILY_SUMMABLE_NORM : thm
  FAMILY_SUMMABLE_CX : thm
  FAMILY_SUMMABLE_COMPARISON : thm
  FAMILY_SUMS_DROP_POS : thm
  FAMILY_SUMS_DROP_LE : thm
  FAMILY_SUMS_DROP_PARTIAL_LE : thm
  FAMILY_SUMMABLE_POS : thm
  FAMILY_SUM_POS_SUP : thm
  FAMILY_SUMS_BOUND : thm
  FAMILY_SUM_NORM : thm
  FAMILY_SUM_NORM_LE : thm
  FAMILY_SUMMABLE_FINITE_NORM_GE : thm
  FAMILY_SUMMABLE_COUNTABLE_SUPPORT : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSC [HolBase] (D : FamilySumsDeps) (BFSA : FSA) (BFSB : FSB) :
    ExceptT String IO FSC := do
  -- @@SCOPE BEGIN
  let { family_summable, family_sums, FAMILY_SUMS_EQ, FAMILY_SUMS_FAMILY_SUM,
        FAMILY_SUMS_FINITE, FAMILY_SUMS_SUPERSET, .. } := BFSA
  let { FAMILY_SUMS_DIST_LE, FAMILY_SUMS_IN_CLOSED_SET, FAMILY_SUMS_SUB, .. } := BFSB
  let { COMPLEX_NORM_CX, .. } := D.ra.ts.cn.cxc
  let { NUM_COUNTABLE, .. } := D.ra.ts.cn.ms.qcard
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON_TAC,
        NORM_ARITH, REAL_ARITH, REAL_ARITH_TAC, SET_TAC, .. } := D.ra.ts.cn.cx.cvx
  let { VSUM_NORM, VSUM_NORM_LE, .. } := D.ra.ts.cn.cx.cpx
  let { COUNTABLE_SUBSET, COUNTABLE_UNIONS, .. } := D.ra.ts.cn.ms.ig.qcard
  let { REAL_SUP_UNIQUE, .. } := D.ra.ts.cn.ms.ig.qsession
  let { DIST_REAL, VSUM_NORM_ALLSUBSETS_BOUND, .. } := D.ra.ts.cn.ms.ig.qvec
  let { EMPTY_SUBSET, ETA_AX, EXISTS_IN_GSPEC, FINITE_DIFF, FINITE_EMPTY, FINITE_SING,
        FINITE_SUBSET, FINITE_UNION, FORALL_AND_THM, FORALL_IN_GSPEC,
        .. } := D.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, GE, .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_UNIV, LEFT_IMP_EXISTS_THM, MEMBER_NOT_EMPTY, MONO_EXISTS,
        MONO_FORALL, NOT_FORALL_THM, NOT_IMP, REAL_ABS_REFL, REAL_ARCH_INV,
        .. } := D.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_INV2, REAL_LE_REFL, REAL_LE_TRANS, REAL_LET_TRANS, REAL_LT_01,
        REAL_LT_IMP_LE, REAL_LT_INV_EQ, .. } := D.ra.ts.cn.cx.cvx.core4
  let { REAL_NOT_LE, REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_SUB_LE,
        REAL_SUB_LT, SING_SUBSET, SKOLEM_THM, SUBSET, SUBSET_DIFF, SUBSET_REFL,
        SUBSET_TRANS, SUBSET_UNION, .. } := D.ra.ts.cn.cx.cvx.core5
  let { o_DEF, o_THM, SUM_CLAUSES, SUM_EQ, SUM_LE, SUM_POS_LE, SUM_SUBSET_SIMPLE,
        SUM_UNION, SUP, UNION_SUBSET, UNIONS_IMAGE, .. } := D.ra.ts.cn.cx.cvx.core6
  let { COUNTABLE_IMAGE, .. } := D.ra.ts.cn.cx.cvx.lib
  let { REAL_HALF, .. } := D.ra.ts.cn.cx.cvx.misc
  let { DIST_0, .. } := D.ra.ts.cn.cx.cvx.vec1
  let { DROP_SUB, DROP_VEC, DROP_VSUM, LIFT_DROP, NORM_1, .. } := D.ra.ts.cn.cx.cvx.vec2
  let { NORM_LIFT, NORM_POS_LE, NORM_POS_LT, REAL_ABS_NORM, .. } := D.ra.ts.cn.cx.cvx.vec3
  let { dist, drop, VSUM_DIFF, VSUM_SING, VSUM_UNION, .. } := D.ra.ts.cn.cx.cvx.vec4
  let { CLOSED_HALFSPACE_COMPONENT_GE, .. } := D.ra.ts.cn.cx.cvx.top1
  let { LIM_SEQUENTIALLY, .. } := D.ra.ts.cn.cx.cvx.top4
  let { CONVERGENT_EQ_CAUCHY, .. } := D.ra.ts.cn.ms.ig.dv.qtopology1
  let { cauchy, .. } := D.ra.ts.cn.ms.ig.dv.qtopology2
  let { REAL_LT_TRANS, .. } := D.ra.ts.cn.ms.ig.dv.dg.qsession
  let { FINITE_IMP_COUNTABLE, .. } := D.ra.ts.cn.ms.ig.dv.dg.pt.qcard
  -- @@SCOPE END

  -- The Cauchy criterion, and summability as boundedness of the finite sums
  -- of norms: in real^N every summable family is absolutely summable.

  let FAMILY_SUMMABLE_CAUCHY ← (do
    let lemma ← prove
     r"!e. &0 < e ==> ?N. !n. N <= n ==> inv(&n + &1) < e"
     (GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN STRIP_TAC THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(&N)") THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC)
    prove
     r"!s f:A->real^N.
          family_summable s f <=>
          !e. &0 < e
              ==> ?t. FINITE t /\ t SUBSET s /\
                      !u. FINITE u /\ u SUBSET s /\ DISJOINT t u
                          ==> norm(vsum u f) < e"
     (REPEAT GEN_TAC THEN REWRITE_TAC [family_summable] THEN EQ_TAC THENL
       [REWRITE_TAC [family_sums] THEN
        DISCH_THEN (X_CHOOSE_TAC (← q r"l:real^N")) THEN
        X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
        STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
        X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
        FIRST_X_ASSUM (fun th => tactic_of do
          pure (MP_TAC (← SPEC (← q r"t UNION u:A->bool") th) THEN
                MP_TAC (← SPEC (← q r"t:A->bool") th))) THEN
        ASM_SIMP_TAC [FINITE_UNION, SUBSET_REFL, SUBSET_UNION, UNION_SUBSET,
                      VSUM_UNION] THEN
        CONV_TAC (fun t => NORM_ARITH t),
        ALL_TAC] THEN
      DISCH_THEN (fun th => tactic_of do
        pure (MP_TAC (← GEN (← q r"n:num") (← SPEC (← q r"inv(&n + &1)") th)))) THEN
      REWRITE_TAC [REAL_LT_INV_EQ, ← REAL_ARITH (← q r"&0 < &n + &1")] THEN
      REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM, FORALL_AND_THM] THEN
      X_GEN_TAC (← q r"t:num->A->bool") THEN STRIP_TAC THEN
      SUBGOAL_THEN
       (← q r"!n u. FINITE u /\ (t:num->A->bool) n SUBSET u /\ u SUBSET s
              ==> dist(vsum u (f:A->real^N),vsum (t n) f) < inv(&n + &1)")
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN REWRITE_TAC [dist] THEN
        ASM_SIMP_TAC [← GSYM VSUM_DIFF] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_SIMP_TAC [FINITE_DIFF] THEN ASM SET_TAC [],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"?l. ((\n. vsum ((t:num->A->bool) n) (f:A->real^N)) --> l) sequentially")
      MP_TAC THENL
       [REWRITE_TAC [CONVERGENT_EQ_CAUCHY, cauchy] THEN
        X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        MP_TAC (← SPEC (← q r"e / &2") lemma) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
        MAP_EVERY X_GEN_TAC [← q r"m:num", ← q r"n:num"] THEN REWRITE_TAC [GE] THEN
        STRIP_TAC THEN
        MATCH_MP_TAC (← NORM_ARITH
         (← q r"!x y z:real^N.
            dist(z,x) < e / &2 /\ dist(z,y) < e / &2 ==> dist(x,y) < e")) THEN
        EXISTS_TAC (← q r"vsum ((t:num->A->bool) m UNION t n) (f:A->real^N)") THEN
        CONJ_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THENL
         [EXISTS_TAC (← q r"inv(&m + &1)"), EXISTS_TAC (← q r"inv(&n + &1)")] THEN
        ASM_SIMP_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC [FINITE_UNION, UNION_SUBSET, SUBSET_UNION],
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"l:real^N") THEN
      REWRITE_TAC [LIM_SEQUENTIALLY, family_sums] THEN DISCH_TAC THEN
      X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN
      MP_TAC (← SPEC (← q r"e / &2") lemma) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"N2:num")) THEN
      EXISTS_TAC (← q r"(t:num->A->bool) (N1 + N2)") THEN ASM_REWRITE_TAC [] THEN
      X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
      MATCH_MP_TAC (← NORM_ARITH
       (← q r"!x y l:real^N.
            dist(x,y) < e / &2 /\ dist(y,l) < e / &2 ==> dist(x,l) < e")) THEN
      EXISTS_TAC (← q r"vsum ((t:num->A->bool) (N1 + N2)) (f:A->real^N)") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"inv(&(N1 + N2) + &1)") THEN
        ASM_SIMP_TAC [← ARITH_RULE (← q r"(N2:num) <= N1 + N2")],
        FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]))

  let FAMILY_SUMMABLE_BOUNDED ← prove
   r"!s f:A->real^N.
        family_summable s f <=>
        ?B. !t. FINITE t /\ t SUBSET s ==> sum t (\x. norm(f x)) <= B"
   (REPEAT GEN_TAC THEN EQ_TAC THENL
     [REWRITE_TAC [family_summable, family_sums] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"l:real^N") (MP_TAC o SPEC (← q r"&1"))) THEN
      REWRITE_TAC [REAL_LT_01] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"t0:A->bool") STRIP_ASSUME_TAC) THEN
      EXISTS_TAC
       (← q r"&2 * &(dimindex(:N)) *
        (norm(l:real^N) + &1 + sum t0 (\x. norm((f:A->real^N) x)))") THEN
      X_GEN_TAC (← q r"t:A->bool") THEN STRIP_TAC THEN
      MATCH_MP_TAC VSUM_NORM_ALLSUBSETS_BOUND THEN ASM_REWRITE_TAC [] THEN
      X_GEN_TAC (← q r"q:A->bool") THEN DISCH_TAC THEN
      SUBGOAL_THEN (← q r"FINITE(q:A->bool) /\ q SUBSET s") STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC [FINITE_SUBSET, SUBSET_TRANS], ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"q UNION t0:A->bool")) THEN
      ASM_REWRITE_TAC [FINITE_UNION, SUBSET_UNION, UNION_SUBSET] THEN
      SUBGOAL_THEN
       (← q r"vsum (q UNION t0) (f:A->real^N) = vsum q f + vsum (t0 DIFF q) f")
      SUBST1_TAC THENL
       [SUBGOAL_THEN (← q r"q UNION t0:A->bool = q UNION (t0 DIFF q)") SUBST1_TAC THENL
         [SET_TAC [], ALL_TAC] THEN
        MATCH_MP_TAC VSUM_UNION THEN ASM_SIMP_TAC [FINITE_DIFF] THEN SET_TAC [],
        ALL_TAC] THEN
      MP_TAC (← ISPECL [← q r"f:A->real^N", ← q r"t0 DIFF q:A->bool"] VSUM_NORM) THEN
      MP_TAC (← ISPECL [← q r"t0 DIFF q:A->bool", ← q r"t0:A->bool",
                        ← q r"\x. norm((f:A->real^N) x)"] SUM_SUBSET_SIMPLE) THEN
      ASM_SIMP_TAC [FINITE_DIFF, NORM_POS_LE, SUBSET_DIFF] THEN
      CONV_TAC (fun t => NORM_ARITH t),
      DISCH_TAC THEN REWRITE_TAC [FAMILY_SUMMABLE_CAUCHY] THEN
      X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
      MP_TAC (← ISPEC
       (← q r"{sum t (\x. norm((f:A->real^N) x)) | FINITE t /\ t SUBSET s}") SUP) THEN
      ASM_REWRITE_TAC [FORALL_IN_GSPEC] THEN
      ABBREV_TAC
       (← q r"M = sup {sum t (\x. norm((f:A->real^N) x)) |
                 FINITE t /\ t SUBSET s}") THEN
      ANTS_TAC THENL
       [REWRITE_TAC [← GSYM MEMBER_NOT_EMPTY, IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [← q r"&0", ← q r"{}:A->bool"] THEN
        REWRITE_TAC [SUM_CLAUSES, FINITE_EMPTY, EMPTY_SUBSET],
        ALL_TAC] THEN
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC (← q r"M - e:real"))) THEN
      ASM_REWRITE_TAC [← REAL_ARITH (← q r"M <= M - e <=> ~(&0 < e)")] THEN
      REWRITE_TAC [NOT_FORALL_THM, NOT_IMP, REAL_NOT_LE] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC (← q r"sum u (\x. norm((f:A->real^N) x))") THEN
      ASM_SIMP_TAC [VSUM_NORM] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t UNION u:A->bool")) THEN
      ASM_SIMP_TAC [FINITE_UNION, UNION_SUBSET, SUM_UNION] THEN
      ASM_REAL_ARITH_TAC])

  let FAMILY_SUMMABLE_SUBSET ← prove
   r"!s t f:A->real^N.
        family_summable s f /\ t SUBSET s ==> family_summable t f"
   (REWRITE_TAC [FAMILY_SUMMABLE_BOUNDED] THEN MESON_TAC [SUBSET_TRANS])

  let FAMILY_SUMMABLE_NORM ← prove
   r"!s f:A->real^N.
        family_summable s (\x. lift(norm(f x))) <=> family_summable s f"
   (REWRITE_TAC [FAMILY_SUMMABLE_BOUNDED, NORM_LIFT, REAL_ABS_NORM])

  let FAMILY_SUMMABLE_CX ← prove
   r"!s f:A->real.
        family_summable s (\x. Cx(f x)) <=> family_summable s (\x. lift(f x))"
   (REWRITE_TAC [FAMILY_SUMMABLE_BOUNDED, COMPLEX_NORM_CX, NORM_LIFT])

  let FAMILY_SUMMABLE_COMPARISON ← prove
   r"!s f:A->real^N g.
        family_summable s (\x. lift(g x)) /\
        (!x. x IN s ==> norm(f x) <= g x)
        ==> family_summable s f"
   (REPEAT GEN_TAC THEN REWRITE_TAC [FAMILY_SUMMABLE_BOUNDED, NORM_LIFT] THEN
    DISCH_THEN (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"B:real") THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"t:A->bool") THEN
    DISCH_THEN (fun th => STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"a <= b ==> b <= B ==> a <= B")) THEN
    MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC [] THEN
    X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"x <= y ==> x <= abs y")) THEN ASM SET_TAC [])

  -- Order properties of real-valued families (a nonnegative family is
  -- summable iff its finite partial sums are bounded, and then its sum is
  -- their supremum), and bounds for the norm of the sum.

  let FAMILY_SUMS_DROP_POS ← prove
   r"!s f:A->real^1 l.
        (f family_sums l) s /\ (!x. x IN s ==> &0 <= drop(f x))
        ==> &0 <= drop l"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"s:A->bool", ← q r"f:A->real^1", ← q r"l:real^1", ← q r"{}:A->bool",
      ← q r"{y:real^1 | &0 <= drop y}"] FAMILY_SUMS_IN_CLOSED_SET) THEN
    ASM_REWRITE_TAC [IN_ELIM_THM, FINITE_EMPTY, EMPTY_SUBSET] THEN
    DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC [drop, ← REAL_ARITH (← q r"&0 <= x <=> x >= &0"),
                   CLOSED_HALFSPACE_COMPONENT_GE],
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC [DROP_VSUM] THEN
      MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC [o_THM] THEN ASM SET_TAC []])

  let FAMILY_SUMS_DROP_LE ← prove
   r"!s f g:A->real^1 l m.
        (f family_sums l) s /\ (g family_sums m) s /\
        (!x. x IN s ==> drop(f x) <= drop(g x))
        ==> drop l <= drop m"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"\x. (g:A->real^1) x - f x", ← q r"m - l:real^1"]
      FAMILY_SUMS_DROP_POS) THEN
    ASM_SIMP_TAC [FAMILY_SUMS_SUB, DROP_SUB, REAL_SUB_LE])

  let FAMILY_SUMS_DROP_PARTIAL_LE ← prove
   r"!s f:A->real^1 l t.
        (f family_sums l) s /\ (!x. x IN s ==> &0 <= drop(f x)) /\
        FINITE t /\ t SUBSET s
        ==> drop(vsum t f) <= drop l"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_DROP_LE THEN
    MAP_EVERY EXISTS_TAC
     [← q r"s:A->bool", ← q r"\x. if x IN t then (f:A->real^1) x else vec 0",
      ← q r"f:A->real^1"] THEN
    ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
     [MP_TAC (← ISPECL
       [← q r"s:A->bool", ← q r"t:A->bool",
        ← q r"\x. if x IN t then (f:A->real^1) x else vec 0",
        ← q r"vsum t (f:A->real^1)"] FAMILY_SUMS_SUPERSET) THEN
      ASM_SIMP_TAC [] THEN DISCH_THEN (K ALL_TAC) THEN
      MATCH_MP_TAC FAMILY_SUMS_EQ THEN EXISTS_TAC (← q r"f:A->real^1") THEN
      ASM_SIMP_TAC [FAMILY_SUMS_FINITE],
      X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC [REAL_LE_REFL, DROP_VEC]])

  let FAMILY_SUMMABLE_POS ← prove
   r"!s f:A->real^1.
        (!x. x IN s ==> &0 <= drop(f x))
        ==> (family_summable s f <=>
             ?b. !t. FINITE t /\ t SUBSET s ==> drop(vsum t f) <= b)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [FAMILY_SUMMABLE_BOUNDED] THEN
    SUBGOAL_THEN
     (← q r"!t. FINITE t /\ t SUBSET s
          ==> sum t (\x. norm((f:A->real^1) x)) = drop(vsum t f)")
     (fun th => SIMP_TAC [th]) THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC [DROP_VSUM, o_DEF] THEN
    MATCH_MP_TAC SUM_EQ THEN REWRITE_TAC [NORM_1, REAL_ABS_REFL] THEN
    ASM SET_TAC [])

  let FAMILY_SUM_POS_SUP ← prove
   r"!s f:A->real^1.
        (!x. x IN s ==> &0 <= drop(f x)) /\ family_summable s f
        ==> drop(family_sum s f) =
            sup {drop(vsum t f) | FINITE t /\ t SUBSET s}"
   (REPEAT GEN_TAC THEN REWRITE_TAC [← GSYM FAMILY_SUMS_FAMILY_SUM] THEN
    ABBREV_TAC (← q r"l = family_sum s (f:A->real^1)") THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_SUP_UNIQUE THEN
    REWRITE_TAC [FORALL_IN_GSPEC, EXISTS_IN_GSPEC] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_DROP_PARTIAL_LE THEN
      EXISTS_TAC (← q r"s:A->bool") THEN ASM_REWRITE_TAC [],
      X_GEN_TAC (← q r"b:real") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"drop l - b") o
        GEN_REWRITE_RULE id [family_sums]) THEN
      ASM_REWRITE_TAC [REAL_SUB_LT] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t:A->bool")) THEN
      ASM_REWRITE_TAC [SUBSET_REFL, DIST_REAL, ← GSYM drop] THEN
      REAL_ARITH_TAC])

  let FAMILY_SUMS_BOUND ← prove
   r"!s f:A->real^N g l b.
        (f family_sums l) s /\ ((\x. lift(g x)) family_sums lift b) s /\
        (!x. x IN s ==> norm(f x) <= g x)
        ==> norm l <= b"
   (REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC [← NORM_ARITH (← q r"norm(x:real^N) = dist(x,vec 0)")] THEN
    MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
    MAP_EVERY EXISTS_TAC [← q r"s:A->bool", ← q r"f:A->real^N", ← q r"{}:A->bool"] THEN
    ASM_REWRITE_TAC [FINITE_EMPTY, EMPTY_SUBSET, DIST_0] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum u (g:A->real)") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_REWRITE_TAC [] THEN ASM SET_TAC [],
      MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"\x:A. lift(g x)", ← q r"lift b",
                        ← q r"u:A->bool"]
        FAMILY_SUMS_DROP_PARTIAL_LE) THEN
      ASM_SIMP_TAC [DROP_VSUM, o_DEF, LIFT_DROP, ETA_AX] THEN
      DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC (← q r"norm((f:A->real^N) x)") THEN
      ASM_SIMP_TAC [NORM_POS_LE]])

  let FAMILY_SUM_NORM ← prove
   r"!s f:A->real^N.
        family_summable s f
        ==> norm(family_sum s f) <=
            drop(family_sum s (\x. lift(norm(f x))))"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUMS_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [← q r"s:A->bool", ← q r"f:A->real^N", ← q r"\x. norm((f:A->real^N) x)"] THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM, LIFT_DROP, REAL_LE_REFL,
                     FAMILY_SUMMABLE_NORM])

  let FAMILY_SUM_NORM_LE ← prove
   r"!s f:A->real^N b.
        (!t. FINITE t /\ t SUBSET s ==> sum t (\x. norm(f x)) <= b)
        ==> norm(family_sum s f) <= b"
   (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"family_summable s (f:A->real^N)") MP_TAC THENL
     [REWRITE_TAC [FAMILY_SUMMABLE_BOUNDED] THEN ASM_MESON_TAC [], ALL_TAC] THEN
    REWRITE_TAC [← GSYM FAMILY_SUMS_FAMILY_SUM] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC [← NORM_ARITH (← q r"norm(x:real^N) = dist(x,vec 0)")] THEN
    MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
    MAP_EVERY EXISTS_TAC [← q r"s:A->bool", ← q r"f:A->real^N", ← q r"{}:A->bool"] THEN
    ASM_REWRITE_TAC [FINITE_EMPTY, EMPTY_SUBSET, DIST_0] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"sum u (\x. norm((f:A->real^N) x))") THEN
    ASM_SIMP_TAC [VSUM_NORM])

  -- Only finitely many terms of a summable family are large, and only
  -- countably many are nonzero.

  let FAMILY_SUMMABLE_FINITE_NORM_GE ← prove
   r"!s f:A->real^N e.
        family_summable s f /\ &0 < e
        ==> FINITE {x | x IN s /\ e <= norm(f x)}"
   (REPEAT GEN_TAC THEN REWRITE_TAC [FAMILY_SUMMABLE_CAUCHY] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (MP_TAC o SPEC (← q r"e:real")) ASSUME_TAC) THEN
    ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"t:A->bool") THEN
    ASM_REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN X_GEN_TAC (← q r"x:A") THEN
    STRIP_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"{x:A}")) THEN
    ASM_REWRITE_TAC [FINITE_SING, SING_SUBSET, VSUM_SING, ← GSYM REAL_NOT_LE] THEN
    SET_TAC [])

  let FAMILY_SUMMABLE_COUNTABLE_SUPPORT ← prove
   r"!s f:A->real^N.
        family_summable s f ==> COUNTABLE {x | x IN s /\ ~(f x = vec 0)}"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC COUNTABLE_SUBSET THEN
    EXISTS_TAC
     (← q r"UNIONS (IMAGE (\n. {x | x IN s /\ inv(&n + &1) <= norm((f:A->real^N) x)})
                    (:num))") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC COUNTABLE_UNIONS THEN
      SIMP_TAC [COUNTABLE_IMAGE, NUM_COUNTABLE, FORALL_IN_IMAGE, IN_UNIV] THEN
      X_GEN_TAC (← q r"n:num") THEN MATCH_MP_TAC FINITE_IMP_COUNTABLE THEN
      MATCH_MP_TAC FAMILY_SUMMABLE_FINITE_NORM_GE THEN
      ASM_REWRITE_TAC [REAL_LT_INV_EQ] THEN REAL_ARITH_TAC,
      REWRITE_TAC [SUBSET, UNIONS_IMAGE, IN_ELIM_THM, IN_UNIV] THEN
      X_GEN_TAC (← q r"x:A") THEN STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      MP_TAC (← SPEC (← q r"norm((f:A->real^N) x)") REAL_ARCH_INV) THEN
      ASM_REWRITE_TAC [NORM_POS_LT] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"n:num") THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"inv(&n)") THEN
      ASM_SIMP_TAC [REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC])

  -- @@RETURN BEGIN
  pure { FAMILY_SUMMABLE_CAUCHY, FAMILY_SUMMABLE_BOUNDED, FAMILY_SUMMABLE_SUBSET,
         FAMILY_SUMMABLE_NORM, FAMILY_SUMMABLE_CX, FAMILY_SUMMABLE_COMPARISON,
         FAMILY_SUMS_DROP_POS, FAMILY_SUMS_DROP_LE, FAMILY_SUMS_DROP_PARTIAL_LE,
         FAMILY_SUMMABLE_POS, FAMILY_SUM_POS_SUP, FAMILY_SUMS_BOUND, FAMILY_SUM_NORM,
         FAMILY_SUM_NORM_LE, FAMILY_SUMMABLE_FINITE_NORM_GE,
         FAMILY_SUMMABLE_COUNTABLE_SUPPORT }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Families depending on a parameter (M-test, dominated convergence);        -/
/- reindexing; unions, differences, insertion and deletion of a point.       -/
/- (family_sums.ml 1059-1402)                                                -/
/- ------------------------------------------------------------------------- -/

structure FSD where
  -- @@FIELDS
  FAMILY_SUM_COMPARISON_UNIFORM : thm
  FAMILY_SUM_DOMINATED_CONVERGENCE : thm
  FAMILY_SUMS_REINDEX : thm
  FAMILY_SUM_REINDEX : thm
  FAMILY_SUMMABLE_REINDEX : thm
  FAMILY_SUMS_BIJECTION : thm
  FAMILY_SUM_BIJECTION : thm
  FAMILY_SUMMABLE_BIJECTION : thm
  FAMILY_SUMS_UNION : thm
  FAMILY_SUMMABLE_UNION : thm
  FAMILY_SUM_UNION : thm
  FAMILY_SUMS_UNIONS : thm
  FAMILY_SUMMABLE_UNIONS : thm
  FAMILY_SUM_UNIONS : thm
  FAMILY_SUMS_DIFF : thm
  FAMILY_SUM_DIFF : thm
  FAMILY_SUMS_INSERT : thm
  FAMILY_SUMMABLE_INSERT : thm
  FAMILY_SUM_INSERT : thm
  FAMILY_SUMS_DELETE : thm
  FAMILY_SUMMABLE_DELETE : thm
  FAMILY_SUM_DELETE : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSD [HolBase] (D : FamilySumsDeps) (BFSA : FSA) (BFSB : FSB) (BFSC : FSC) :
    ExceptT String IO FSD := do
  -- @@SCOPE BEGIN
  let { family_sum, FAMILY_SUM_UNIQUE, family_summable, FAMILY_SUMMABLE_FINITE,
        FAMILY_SUMMABLE_TRIVIAL, family_sums, FAMILY_SUMS_FAMILY_SUM, FAMILY_SUMS_SING,
        FAMILY_SUMS_SUMMABLE, FAMILY_SUMS_TRIVIAL, FAMILY_SUMS_UNIQUE, .. } := BFSA
  let { FAMILY_SUMS_DIST_LE, .. } := BFSB
  let { FAMILY_SUMMABLE_BOUNDED, FAMILY_SUMMABLE_CAUCHY, FAMILY_SUMMABLE_COMPARISON,
        FAMILY_SUMMABLE_SUBSET, .. } := BFSC
  let { FINITE_IMAGE_INJ_GENERAL, .. } := D.qsession
  let { ASM_MESON_TAC, MESON, MESON_TAC, NORM_ARITH, REAL_ARITH, REAL_ARITH_TAC, SET_RULE,
        SET_TAC, VECTOR_ARITH, .. } := D.ra.ts.cn.cx.cvx
  let { VSUM_NORM_LE, .. } := D.ra.ts.cn.cx.cpx
  let { LIM_VSUM, .. } := D.ra.ts.cn.ms.ig.qtopology
  let { ETA_AX, EXTENSION, FINITE_DIFF, FINITE_IMAGE, FINITE_INDUCT_STRONG, FINITE_INTER,
        FINITE_SING, FINITE_UNION, .. } := D.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_INSERT, IMAGE_SUBSET, IMP_CONJ, .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_IMAGE, LEFT_IMP_EXISTS_THM, MONO_EXISTS, PAIRWISE_INSERT,
        .. } := D.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_ADD2, REAL_LE_TRANS, .. } := D.ra.ts.cn.cx.cvx.core4
  let { RIGHT_FORALL_IMP_THM, SING_SUBSET, SUBSET_DIFF, SUBSET_REFL, SUBSET_UNION,
        .. } := D.ra.ts.cn.cx.cvx.core5
  let { o_DEF, SUM_UNION, UNIONS_0, UNIONS_INSERT, .. } := D.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.ra.ts.cn.cx.cvx.misc
  let { DIST_SYM, .. } := D.ra.ts.cn.cx.cvx.vec1
  let { DROP_VSUM, LIFT_DROP, NORM_1, .. } := D.ra.ts.cn.cx.cvx.vec2
  let { dist, VSUM_CLAUSES, VSUM_DIFF, VSUM_IMAGE, VSUM_UNION,
        .. } := D.ra.ts.cn.cx.cvx.vec4
  let { EVENTUALLY_MONO, .. } := D.ra.ts.cn.cx.cvx.met
  let { LIM_NORM_UBOUND, LIM_TRIVIAL, .. } := D.ra.ts.cn.ms.ig.dv.qtopology2
  let { EVENTUALLY_AND, .. } := D.ra.ts.cn.ms.ig.dv.dg.qmetric
  let { tendsto, .. } := D.ra.ts.cn.ms.ig.dv.dg.qtopology2
  let { DELETE_SUBSET, .. } := D.ra.ts.cn.ms.ig.dv.dg.pt.qses
  -- @@SCOPE END

  -- Families f z depending on a parameter z: the finite partial sums converge
  -- uniformly for all z at which the family is dominated by a fixed summable
  -- real family (the Weierstrass M-test), and the sum is the limit of the
  -- sums along a net if the terms converge and are eventually dominated
  -- (dominated convergence).

  let FAMILY_SUM_COMPARISON_UNIFORM ← prove
   r"!s f:B->A->real^N g e.
        family_summable s (\x. lift(g x)) /\ &0 < e
        ==> ?t. FINITE t /\ t SUBSET s /\
                !z u. (!x. x IN s ==> norm(f z x) <= g x) /\
                      FINITE u /\ t SUBSET u /\ u SUBSET s
                      ==> dist(vsum u (f z),family_sum s (f z)) < e"
   (REPEAT STRIP_TAC THEN
    FIRST_ASSUM (MP_TAC o SPEC (← q r"e / &2") o
      GEN_REWRITE_RULE id [FAMILY_SUMMABLE_CAUCHY]) THEN
    ASM_REWRITE_TAC [REAL_HALF] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    MAP_EVERY X_GEN_TAC [← q r"z:B", ← q r"u:A->bool"] THEN STRIP_TAC THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"&0 < e /\ x <= e / &2 ==> x < e")) THEN
    ASM_REWRITE_TAC [] THEN ONCE_REWRITE_TAC [DIST_SYM] THEN
    MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
    MAP_EVERY EXISTS_TAC
     [← q r"s:A->bool", ← q r"(f:B->A->real^N) z", ← q r"u:A->bool"] THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_COMPARISON THEN
      EXISTS_TAC (← q r"g:A->real") THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    X_GEN_TAC (← q r"v:A->bool") THEN STRIP_TAC THEN
    REWRITE_TAC [dist] THEN ASM_SIMP_TAC [← GSYM VSUM_DIFF] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC (← q r"sum (v DIFF u) (g:A->real)") THEN CONJ_TAC THENL
     [MATCH_MP_TAC VSUM_NORM_LE THEN ASM_SIMP_TAC [FINITE_DIFF] THEN
      ASM SET_TAC [],
      ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"v DIFF u:A->bool")) THEN
    ASM_SIMP_TAC [FINITE_DIFF, NORM_1, DROP_VSUM, o_DEF, LIFT_DROP, ETA_AX] THEN
    ANTS_TAC THENL [ASM SET_TAC [], REAL_ARITH_TAC])

  let FAMILY_SUM_DOMINATED_CONVERGENCE ← prove
   r"!net:B net s f:B->A->real^N g h.
        family_summable s (\x. lift(h x)) /\
        eventually (\z. !x. x IN s ==> norm(f z x) <= h x) net /\
        (!x. x IN s ==> ((\z. f z x) --> g x) net)
        ==> ((\z. family_sum s (f z)) --> family_sum s g) net"
   (REPEAT STRIP_TAC THEN
    ASM_CASES_TAC (← q r"trivial_limit(net:B net)") THEN ASM_SIMP_TAC [LIM_TRIVIAL] THEN
    SUBGOAL_THEN (← q r"!x. x IN s ==> norm((g:A->real^N) x) <= h x") ASSUME_TAC THENL
     [X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN
      MATCH_MP_TAC (← ISPEC (← q r"net:B net") LIM_NORM_UBOUND) THEN
      EXISTS_TAC (← q r"\z:B. (f:B->A->real^N) z x") THEN ASM_SIMP_TAC [] THEN
      MATCH_MP_TAC EVENTUALLY_MONO THEN
      EXISTS_TAC (← q r"\z:B. !x. x IN s ==> norm((f:B->A->real^N) z x) <= h x") THEN
      ASM_SIMP_TAC [],
      ALL_TAC] THEN
    REWRITE_TAC [tendsto] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"\k:A->real^N. k", ← q r"h:A->real",
                      ← q r"e / &3"]
      FAMILY_SUM_COMPARISON_UNIFORM) THEN
    ASM_REWRITE_TAC [← REAL_ARITH (← q r"&0 < e / &3 <=> &0 < e")] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") STRIP_ASSUME_TAC) THEN
    MP_TAC (← ISPECL
     [← q r"net:B net", ← q r"\x:A z:B. (f:B->A->real^N) z x", ← q r"g:A->real^N",
      ← q r"t:A->bool"] LIM_VSUM) THEN
    ASM_REWRITE_TAC [ETA_AX] THEN
    ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
    REWRITE_TAC [tendsto] THEN DISCH_THEN (MP_TAC o SPEC (← q r"e / &3")) THEN
    ASM_REWRITE_TAC [← REAL_ARITH (← q r"&0 < e / &3 <=> &0 < e")] THEN DISCH_TAC THEN
    MATCH_MP_TAC EVENTUALLY_MONO THEN
    EXISTS_TAC
     (← q r"\z:B. (!x. x IN s ==> norm((f:B->A->real^N) z x) <= h x) /\
            dist(vsum t (f z),vsum t (g:A->real^N)) < e / &3") THEN
    ASM_REWRITE_TAC [EVENTUALLY_AND] THEN
    X_GEN_TAC (← q r"z:B") THEN REWRITE_TAC [] THEN STRIP_TAC THEN
    FIRST_X_ASSUM (fun th => tactic_of do
      pure (MP_TAC (← SPECL [← q r"(f:B->A->real^N) z", ← q r"t:A->bool"] th) THEN
            MP_TAC (← SPECL [← q r"g:A->real^N", ← q r"t:A->bool"] th))) THEN
    ASM_REWRITE_TAC [SUBSET_REFL] THEN
    UNDISCH_TAC
     (← q r"dist(vsum t ((f:B->A->real^N) z),vsum t (g:A->real^N)) < e / &3") THEN
    CONV_TAC (fun t => NORM_ARITH t))

  -- Reindexing along an injective map, and along a bijection of the index set
  -- onto itself.

  let FAMILY_SUMS_REINDEX ← prove
   r"!g:A->B s f:B->real^N l.
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y)
        ==> ((f family_sums l) (IMAGE g s) <=> ((f o g) family_sums l) s)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_sums] THEN EQ_TAC THEN
    DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THENL
     [DISCH_THEN (X_CHOOSE_THEN (← q r"t:B->bool") STRIP_ASSUME_TAC) THEN
      EXISTS_TAC (← q r"{x | x IN s /\ (g:A->B) x IN t}") THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC [],
        SET_TAC [],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"IMAGE (g:A->B) u")) THEN
      ASM_SIMP_TAC [FINITE_IMAGE] THEN
      ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
      MATCH_MP_TAC (← MESON []
       (← q r"(a:real^N) = b ==> dist(a,l) < e ==> dist(b,l) < e")) THEN
      MATCH_MP_TAC VSUM_IMAGE THEN ASM SET_TAC [],
      DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") STRIP_ASSUME_TAC) THEN
      EXISTS_TAC (← q r"IMAGE (g:A->B) t") THEN
      ASM_SIMP_TAC [FINITE_IMAGE, IMAGE_SUBSET] THEN
      X_GEN_TAC (← q r"v:B->bool") THEN STRIP_TAC THEN
      ABBREV_TAC (← q r"u = {x | x IN s /\ (g:A->B) x IN v}") THEN
      SUBGOAL_THEN
       (← q r"FINITE(u:A->bool) /\ t SUBSET u /\ u SUBSET s /\ IMAGE (g:A->B) u = v")
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "u" THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC [],
          ASM SET_TAC [],
          SET_TAC [],
          ASM SET_TAC []],
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:A->bool")) THEN ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC (← MESON []
       (← q r"(a:real^N) = b ==> dist(a,l) < e ==> dist(b,l) < e")) THEN
      FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC VSUM_IMAGE THEN ASM SET_TAC []])

  let FAMILY_SUM_REINDEX ← prove
   r"!g:A->B s f:B->real^N.
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y)
        ==> family_sum (IMAGE g s) f = family_sum s (f o g)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_sum] THEN AP_TERM_TAC THEN
    ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_REINDEX THEN ASM_REWRITE_TAC [])

  let FAMILY_SUMMABLE_REINDEX ← prove
   r"!g:A->B s f:B->real^N.
        (!x y. x IN s /\ y IN s /\ g x = g y ==> x = y)
        ==> (family_summable (IMAGE g s) f <=> family_summable s (f o g))"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_summable] THEN AP_TERM_TAC THEN
    ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_REINDEX THEN ASM_REWRITE_TAC [])

  let FAMILY_SUMS_BIJECTION ← prove
   r"!p:A->A s f:A->real^N l.
        (!x. x IN s ==> p x IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p x = y)
        ==> (((f o p) family_sums l) s <=> (f family_sums l) s)"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"p:A->A", ← q r"s:A->bool", ← q r"f:A->real^N", ← q r"l:real^N"]
      FAMILY_SUMS_REINDEX) THEN
    ANTS_TAC THENL [ASM_MESON_TAC [], DISCH_THEN (SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN REWRITE_TAC [EXTENSION, IN_IMAGE] THEN ASM_MESON_TAC [])

  let FAMILY_SUM_BIJECTION ← prove
   r"!p:A->A s f:A->real^N.
        (!x. x IN s ==> p x IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p x = y)
        ==> family_sum s (f o p) = family_sum s f"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_sum] THEN AP_TERM_TAC THEN
    ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_BIJECTION THEN ASM_REWRITE_TAC [])

  let FAMILY_SUMMABLE_BIJECTION ← prove
   r"!p:A->A s f:A->real^N.
        (!x. x IN s ==> p x IN s) /\
        (!y. y IN s ==> ?!x. x IN s /\ p x = y)
        ==> (family_summable s (f o p) <=> family_summable s f)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_summable] THEN AP_TERM_TAC THEN
    ABS_TAC THEN MATCH_MP_TAC FAMILY_SUMS_BIJECTION THEN ASM_REWRITE_TAC [])

  -- Unions, differences, insertion and deletion of a point.

  let FAMILY_SUMS_UNION ← prove
   r"!s t f:A->real^N l m.
        (f family_sums l) s /\ (f family_sums m) t /\ DISJOINT s t
        ==> (f family_sums (l + m)) (s UNION t)"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_sums] THEN STRIP_TAC THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t1:A->bool") STRIP_ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t2:A->bool") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"t1 UNION t2:A->bool") THEN
    ASM_REWRITE_TAC [FINITE_UNION] THEN CONJ_TAC THENL
     [ASM SET_TAC [], ALL_TAC] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (← q r"vsum u (f:A->real^N) = vsum (u INTER s) f + vsum (u INTER t) f")
    SUBST1_TAC THENL
     [SUBGOAL_THEN (← q r"u:A->bool = (u INTER s) UNION (u INTER t)")
       (fun th => GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th])
      THENL [ASM SET_TAC [], ALL_TAC] THEN
      MATCH_MP_TAC VSUM_UNION THEN ASM_SIMP_TAC [FINITE_INTER] THEN
      ASM SET_TAC [],
      ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u INTER t:A->bool")) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC [FINITE_INTER] THEN ASM SET_TAC [], ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u INTER s:A->bool")) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC [FINITE_INTER] THEN ASM SET_TAC [], ALL_TAC] THEN
    CONV_TAC (fun t => NORM_ARITH t))

  let FAMILY_SUMMABLE_UNION ← prove
   r"!s t f:A->real^N.
        family_summable (s UNION t) f <=>
        family_summable s f /\ family_summable t f"
   (REPEAT GEN_TAC THEN EQ_TAC THENL
     [MESON_TAC [FAMILY_SUMMABLE_SUBSET, SUBSET_UNION], ALL_TAC] THEN
    REWRITE_TAC [FAMILY_SUMMABLE_BOUNDED] THEN
    DISCH_THEN (CONJUNCTS_THEN2
     (X_CHOOSE_TAC (← q r"B1:real")) (X_CHOOSE_TAC (← q r"B2:real"))) THEN
    EXISTS_TAC (← q r"B1 + B2:real") THEN X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"u:A->bool = (u INTER s) UNION (u DIFF s)") SUBST1_TAC THENL
     [SET_TAC [], ALL_TAC] THEN
    W (MP_TAC o PART_MATCH (lhand o rand) SUM_UNION o lhand o snd) THEN
    ASM_SIMP_TAC [FINITE_INTER, FINITE_DIFF] THEN
    ANTS_TAC THENL [SET_TAC [], DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC [FINITE_INTER, FINITE_DIFF] THEN ASM SET_TAC [])

  let FAMILY_SUM_UNION ← prove
   r"!s t f:A->real^N.
        family_summable s f /\ family_summable t f /\ DISJOINT s t
        ==> family_sum (s UNION t) f = family_sum s f + family_sum t f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_UNION THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUMS_UNIONS ← prove
   r"!k f:A->real^N l.
        FINITE k /\ (!s. s IN k ==> (f family_sums l s) s) /\
        pairwise DISJOINT k
        ==> (f family_sums (vsum k l)) (UNIONS k)"
   (REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    REWRITE_TAC [UNIONS_0, VSUM_CLAUSES, FAMILY_SUMS_TRIVIAL] THEN
    MAP_EVERY X_GEN_TAC [← q r"s:A->bool", ← q r"k:(A->bool)->bool"] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [← q r"f:A->real^N", ← q r"l:(A->bool)->real^N"] THEN
    REWRITE_TAC [FORALL_IN_INSERT, PAIRWISE_INSERT] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC [VSUM_CLAUSES, UNIONS_INSERT] THEN
    MATCH_MP_TAC FAMILY_SUMS_UNION THEN ASM_SIMP_TAC [] THEN
    REWRITE_TAC [← SET_RULE
     (← q r"DISJOINT (s:A->bool) (UNIONS k) <=> !t. t IN k ==> DISJOINT s t")] THEN
    ASM_MESON_TAC [])

  let FAMILY_SUMMABLE_UNIONS ← prove
   r"!k f:A->real^N.
        FINITE k /\ (!s. s IN k ==> family_summable s f)
        ==> family_summable (UNIONS k) f"
   (REWRITE_TAC [IMP_CONJ, RIGHT_FORALL_IMP_THM] THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
    SIMP_TAC [UNIONS_0, UNIONS_INSERT, FAMILY_SUMMABLE_TRIVIAL,
              FAMILY_SUMMABLE_UNION, FORALL_IN_INSERT])

  let FAMILY_SUM_UNIONS ← prove
   r"!k f:A->real^N.
        FINITE k /\ (!s. s IN k ==> family_summable s f) /\
        pairwise DISJOINT k
        ==> family_sum (UNIONS k) f = vsum k (\s. family_sum s f)"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_UNIONS THEN
    ASM_SIMP_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUMS_DIFF ← prove
   r"!s t f:A->real^N l m.
        (f family_sums l) s /\ (f family_sums m) t /\ t SUBSET s
        ==> (f family_sums (l - m)) (s DIFF t)"
   (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"family_summable (s DIFF t) (f:A->real^N)") MP_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN EXISTS_TAC (← q r"s:A->bool") THEN
      REWRITE_TAC [SUBSET_DIFF] THEN ASM_MESON_TAC [FAMILY_SUMS_SUMMABLE],
      ALL_TAC] THEN
    REWRITE_TAC [family_summable, LEFT_IMP_EXISTS_THM] THEN
    X_GEN_TAC (← q r"k:real^N") THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"l - m:real^N = k") (fun th => ASM_REWRITE_TAC [th]) THEN
    MATCH_MP_TAC (← VECTOR_ARITH (← q r"l:real^N = k + m ==> l - m = k")) THEN
    MATCH_MP_TAC FAMILY_SUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [← q r"s:A->bool", ← q r"f:A->real^N"] THEN
    ASM_REWRITE_TAC [] THEN
    SUBGOAL_THEN (← q r"s:A->bool = (s DIFF t) UNION t") SUBST1_TAC THENL
     [ASM SET_TAC [], ALL_TAC] THEN
    MATCH_MP_TAC FAMILY_SUMS_UNION THEN ASM_REWRITE_TAC [] THEN SET_TAC [])

  let FAMILY_SUM_DIFF ← prove
   r"!s t f:A->real^N.
        family_summable s f /\ t SUBSET s
        ==> family_sum (s DIFF t) f = family_sum s f - family_sum t f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_DIFF THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM] THEN
    ASM_MESON_TAC [FAMILY_SUMMABLE_SUBSET])

  let FAMILY_SUMS_INSERT ← prove
   r"!s f:A->real^N l a.
        (f family_sums l) s /\ ~(a IN s)
        ==> (f family_sums (f a + l)) (a INSERT s)"
   (REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC [← SET_RULE (← q r"(a:A) INSERT s = {a} UNION s")] THEN
    MATCH_MP_TAC FAMILY_SUMS_UNION THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_SING] THEN ASM SET_TAC [])

  let FAMILY_SUMMABLE_INSERT ← prove
   r"!s f:A->real^N a.
        family_summable (a INSERT s) f <=> family_summable s f"
   (ONCE_REWRITE_TAC [← SET_RULE (← q r"(a:A) INSERT s = {a} UNION s")] THEN
    SIMP_TAC [FAMILY_SUMMABLE_UNION, FAMILY_SUMMABLE_FINITE, FINITE_SING])

  let FAMILY_SUM_INSERT ← prove
   r"!s f:A->real^N a.
        family_summable s f
        ==> family_sum (a INSERT s) f =
            if a IN s then family_sum s f else f a + family_sum s f"
   (REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC [← SET_RULE (← q r"(a:A) IN s ==> a INSERT s = s")],
      MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_INSERT THEN
      ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM]])

  let FAMILY_SUMS_DELETE ← prove
   r"!s f:A->real^N l a.
        (f family_sums l) s /\ a IN s
        ==> (f family_sums (l - f a)) (s DELETE a)"
   (REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC [← SET_RULE (← q r"s DELETE (a:A) = s DIFF {a}")] THEN
    MATCH_MP_TAC FAMILY_SUMS_DIFF THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_SING, SING_SUBSET])

  let FAMILY_SUMMABLE_DELETE ← prove
   r"!s f:A->real^N a.
        family_summable (s DELETE a) f <=> family_summable s f"
   (REPEAT GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
      EXISTS_TAC (← q r"(a:A) INSERT (s DELETE a)") THEN
      ASM_REWRITE_TAC [FAMILY_SUMMABLE_INSERT] THEN SET_TAC [],
      MESON_TAC [FAMILY_SUMMABLE_SUBSET, DELETE_SUBSET]])

  let FAMILY_SUM_DELETE ← prove
   r"!s f:A->real^N a.
        family_summable s f /\ a IN s
        ==> family_sum (s DELETE a) f = family_sum s f - f a"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_DELETE THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  -- @@RETURN BEGIN
  pure { FAMILY_SUM_COMPARISON_UNIFORM, FAMILY_SUM_DOMINATED_CONVERGENCE,
         FAMILY_SUMS_REINDEX, FAMILY_SUM_REINDEX, FAMILY_SUMMABLE_REINDEX,
         FAMILY_SUMS_BIJECTION, FAMILY_SUM_BIJECTION, FAMILY_SUMMABLE_BIJECTION,
         FAMILY_SUMS_UNION, FAMILY_SUMMABLE_UNION, FAMILY_SUM_UNION, FAMILY_SUMS_UNIONS,
         FAMILY_SUMMABLE_UNIONS, FAMILY_SUM_UNIONS, FAMILY_SUMS_DIFF, FAMILY_SUM_DIFF,
         FAMILY_SUMS_INSERT, FAMILY_SUMMABLE_INSERT, FAMILY_SUM_INSERT, FAMILY_SUMS_DELETE,
         FAMILY_SUMMABLE_DELETE, FAMILY_SUM_DELETE }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Grouping the terms by the fibres of a map; products of index sets.        -/
/- (family_sums.ml 1403-1808)                                                -/
/- ------------------------------------------------------------------------- -/

structure FSE where
  -- @@FIELDS
  FAMILY_SUMS_FIBRES_FINITE : thm
  FAMILY_SUMS_PARTITION : thm
  FAMILY_SUM_PARTITION : thm
  FAMILY_SUMMABLE_PARTITION : thm
  FAMILY_SUMMABLE_PARTITION_EQ : thm
  FAMILY_SUM_FIBRE_FST : thm
  FAMILY_SUM_FIBRE_SND : thm
  FAMILY_SUMS_FST : thm
  FAMILY_SUMS_SND : thm
  FAMILY_SUM_FST : thm
  FAMILY_SUM_SND : thm
  FAMILY_SUM_SWAP : thm
  FAMILY_SUMMABLE_ROW : thm
  FAMILY_SUMMABLE_COLUMN : thm
  FAMILY_SUMMABLE_PRODUCT : thm
  FAMILY_SUMMABLE_PRODUCT_EQ : thm
  FAMILY_SUMS_BILINEAR : thm
  FAMILY_SUMS_COMPLEX_MUL : thm
  FAMILY_SUMMABLE_COMPLEX_MUL : thm
  FAMILY_SUM_COMPLEX_MUL : thm
  FAMILY_SUMS_MUL : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSE [HolBase] (D : FamilySumsDeps) (BFSA : FSA) (BFSB : FSB) (BFSC : FSC) (BFSD : FSD) :
    ExceptT String IO FSE := do
  -- @@SCOPE BEGIN
  let { FAMILY_SUM_UNIQUE, family_summable, family_sums, FAMILY_SUMS_EQ,
        FAMILY_SUMS_FAMILY_SUM, FAMILY_SUMS_SUMMABLE, FAMILY_SUMS_TRIVIAL,
        FAMILY_SUMS_UNIQUE, .. } := BFSA
  let { FAMILY_SUMS_DIST_LE, FAMILY_SUMS_LINEAR, .. } := BFSB
  let { FAMILY_SUMMABLE_BOUNDED, FAMILY_SUMMABLE_NORM, FAMILY_SUMMABLE_SUBSET,
        FAMILY_SUMS_DROP_PARTIAL_LE, .. } := BFSC
  let { FAMILY_SUM_REINDEX, FAMILY_SUMMABLE_REINDEX, FAMILY_SUMS_UNION, .. } := BFSD
  let { BILINEAR_COMPLEX_MUL, .. } := D.ra.ts.cn.cxh
  let { REAL_ABS_LE, .. } := D.ra.ts.cn.ms.qsession
  let { ASM_MESON_TAC, MESON_TAC, REAL_ARITH, SET_TAC, .. } := D.ra.ts.cn.cx.cvx
  let { IN_CROSS, SUM_GROUP, .. } := D.ra.ts.cn.ms.ig.qsession
  let { DISJOINT, EMPTY_GSPEC, EMPTY_SUBSET, ETA_AX, EXTENSION, FINITE_EMPTY, FINITE_IMAGE,
        FINITE_INDUCT_STRONG, FINITE_RESTRICT, .. } := D.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, FORALL_PAIR_THM, IMP_CONJ, .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_INTER, IN_UNION, LEFT_IMP_EXISTS_THM,
        NOT_IN_EMPTY, PAIR_EQ, .. } := D.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_RMUL, REAL_LE_TRANS, REAL_LT_IMP_LE,
        .. } := D.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, SUBSET, SUBSET_REFL, .. } := D.ra.ts.cn.cx.cvx.core5
  let { o_DEF, o_THM, SUM_CLAUSES, SUM_EQ, SUM_IMAGE, SUM_LE, SUM_LMUL, SUM_RMUL,
        .. } := D.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.ra.ts.cn.cx.cvx.misc
  let { DROP_VSUM, LIFT_DROP, NORM_1, .. } := D.ra.ts.cn.cx.cvx.vec2
  let { NORM_POS_LE, .. } := D.ra.ts.cn.cx.cvx.vec3
  let { bilinear, VSUM_CLAUSES, .. } := D.ra.ts.cn.cx.cvx.vec4
  let { BILINEAR_BOUNDED_POS, BILINEAR_DROP_MUL, .. } := D.ra.ts.cn.ms.ig.dv.qvec
  -- @@SCOPE END

  -- Grouping the terms by the fibres of a map p:A->B: the sum over s is the
  -- sum over the fibres of the sums over each fibre, and a criterion for
  -- summability in terms of the fibres.

  let FAMILY_SUMS_FIBRES_FINITE ← prove
   r"!p:A->B s f:A->real^N k.
        family_summable s f /\ FINITE k
        ==> (f family_sums
             (vsum k (\i. family_sum {x | x IN s /\ p x = i} f)))
            {x | x IN s /\ p x IN k}"
   (REPEAT GEN_TAC THEN REWRITE_TAC [IMP_CONJ] THEN DISCH_TAC THEN
    SPEC_TAC (← q r"k:B->bool", ← q r"k:B->bool") THEN
    MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
     [REWRITE_TAC [NOT_IN_EMPTY, EMPTY_GSPEC, VSUM_CLAUSES, FAMILY_SUMS_TRIVIAL],
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [← q r"a:B", ← q r"k:B->bool"] THEN STRIP_TAC THEN
    ASM_SIMP_TAC [VSUM_CLAUSES] THEN
    SUBGOAL_THEN
     (← q r"{x | x IN s /\ (p:A->B) x IN a INSERT k} =
      {x | x IN s /\ p x = a} UNION {x | x IN s /\ p x IN k}")
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_UNION, IN_INSERT] THEN MESON_TAC [],
      ALL_TAC] THEN
    MATCH_MP_TAC FAMILY_SUMS_UNION THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
      EXISTS_TAC (← q r"s:A->bool") THEN ASM_REWRITE_TAC [] THEN SET_TAC [],
      REWRITE_TAC [DISJOINT, EXTENSION, IN_INTER, IN_ELIM_THM, NOT_IN_EMPTY] THEN
      ASM_SMT_TAC []])

  let FAMILY_SUMS_PARTITION ← prove
   r"!p:A->B s k f:A->real^N.
        family_summable s f /\ (!x. x IN s ==> p x IN k)
        ==> ((\i. family_sum {x | x IN s /\ p x = i} f) family_sums
             (family_sum s f)) k"
   (REPEAT STRIP_TAC THEN
    FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE id [← GSYM FAMILY_SUMS_FAMILY_SUM]) THEN
    ABBREV_TAC (← q r"l = family_sum s (f:A->real^N)") THEN
    REWRITE_TAC [family_sums] THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t0:A->bool") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"IMAGE (p:A->B) t0") THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN
    CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
    X_GEN_TAC (← q r"j:B->bool") THEN STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"p:A->B", ← q r"s:A->bool", ← q r"f:A->real^N", ← q r"j:B->bool"]
      FAMILY_SUMS_FIBRES_FINITE) THEN
    ASM_REWRITE_TAC [] THEN DISCH_TAC THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"x <= e / &2 /\ &0 < e ==> x < e")) THEN
    ASM_REWRITE_TAC [] THEN MATCH_MP_TAC FAMILY_SUMS_DIST_LE THEN
    MAP_EVERY EXISTS_TAC
     [← q r"{x | x IN s /\ (p:A->B) x IN j}", ← q r"f:A->real^N", ← q r"t0:A->bool"] THEN
    ASM_REWRITE_TAC [] THEN CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC [] THEN ASM SET_TAC [])

  let FAMILY_SUM_PARTITION ← prove
   r"!p:A->B s k f:A->real^N.
        family_summable s f /\ (!x. x IN s ==> p x IN k)
        ==> family_sum k (\i. family_sum {x | x IN s /\ p x = i} f) =
            family_sum s f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_PARTITION THEN ASM_REWRITE_TAC [])

  let FAMILY_SUMMABLE_PARTITION ← prove
   r"!p:A->B s k f:A->real^N g b.
        (!x. x IN s ==> p x IN k) /\
        (!i t. i IN k /\ FINITE t /\ t SUBSET {x | x IN s /\ p x = i}
               ==> sum t (\x. norm(f x)) <= g i) /\
        (!j. FINITE j /\ j SUBSET k ==> sum j g <= b)
        ==> family_summable s f"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [FAMILY_SUMMABLE_BOUNDED] THEN
    EXISTS_TAC (← q r"b:real") THEN X_GEN_TAC (← q r"t:A->bool") THEN STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"p:A->B", ← q r"\x. norm((f:A->real^N) x)", ← q r"t:A->bool",
                      ← q r"IMAGE (p:A->B) t"] SUM_GROUP) THEN
    ASM_SIMP_TAC [SUBSET_REFL] THEN DISCH_THEN (SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"sum (IMAGE (p:A->B) t) g") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_LE THEN ASM_SIMP_TAC [FINITE_IMAGE, FORALL_IN_IMAGE] THEN
      X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC [FINITE_RESTRICT] THEN ASM SET_TAC [],
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN
      ASM SET_TAC []])

  let FAMILY_SUMMABLE_PARTITION_EQ ← prove
   r"!p:A->B s k f:A->real^N.
        (!x. x IN s ==> p x IN k)
        ==> (family_summable s f <=>
             (!i. i IN k ==> family_summable {x | x IN s /\ p x = i} f) /\
             family_summable k
              (\i. family_sum {x | x IN s /\ p x = i}
                              (\x. lift(norm(f x)))))"
   (REPEAT STRIP_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [X_GEN_TAC (← q r"i:B") THEN DISCH_TAC THEN
        MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
        EXISTS_TAC (← q r"s:A->bool") THEN ASM_REWRITE_TAC [] THEN SET_TAC [],
        MATCH_MP_TAC FAMILY_SUMS_SUMMABLE THEN
        EXISTS_TAC (← q r"family_sum s (\x. lift(norm((f:A->real^N) x)))") THEN
        MATCH_MP_TAC FAMILY_SUMS_PARTITION THEN
        ASM_REWRITE_TAC [FAMILY_SUMMABLE_NORM]],
      STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE id [FAMILY_SUMMABLE_BOUNDED]) THEN
      REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC (← q r"b:real") THEN
      DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_PARTITION THEN
      MAP_EVERY EXISTS_TAC
       [← q r"p:A->B", ← q r"k:B->bool",
        ← q r"\i. drop(family_sum {x | x IN s /\ (p:A->B) x = i}
                             (\x. lift(norm((f:A->real^N) x))))",
        ← q r"b:real"] THEN
      ASM_REWRITE_TAC [] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [← q r"i:B", ← q r"t:A->bool"] THEN STRIP_TAC THEN
        MP_TAC (← ISPECL
         [← q r"{x | x IN s /\ (p:A->B) x = i}",
          ← q r"\x. lift(norm((f:A->real^N) x))",
          ← q r"family_sum {x | x IN s /\ (p:A->B) x = i}
                      (\x. lift(norm((f:A->real^N) x)))",
          ← q r"t:A->bool"] FAMILY_SUMS_DROP_PARTIAL_LE) THEN
        ASM_SIMP_TAC [FAMILY_SUMS_FAMILY_SUM, FAMILY_SUMMABLE_NORM, LIFT_DROP,
                      NORM_POS_LE, DROP_VSUM, o_DEF],
        X_GEN_TAC (← q r"j:B->bool") THEN STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"sum j (\i. norm(family_sum {x | x IN s /\ (p:A->B) x = i}
                                     (\x. lift(norm((f:A->real^N) x)))))") THEN
        ASM_SIMP_TAC [] THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC [] THEN
        REWRITE_TAC [NORM_1, REAL_ABS_LE]]])

  -- Products of index sets: the sum over s CROSS t as an iterated sum in
  -- either order, summability of rows and columns, and criteria for
  -- summability on a product.

  let FAMILY_SUM_FIBRE_FST ← prove
   r"!s t f:A#B->real^N i.
        i IN s
        ==> family_sum {x | x IN s CROSS t /\ FST x = i} f =
            family_sum t (\j. f(i,j))"
   (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"{x | x IN s CROSS t /\ FST x = i} = IMAGE (\j. (i:A),(j:B)) t")
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_IMAGE, FORALL_PAIR_THM, IN_CROSS,
                   PAIR_EQ] THEN ASM_MESON_TAC [],
      ALL_TAC] THEN
    W (MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_REINDEX o lhand o snd) THEN
    ANTS_TAC THENL [SIMP_TAC [PAIR_EQ], DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [o_DEF])

  let FAMILY_SUM_FIBRE_SND ← prove
   r"!s t f:A#B->real^N j.
        j IN t
        ==> family_sum {x | x IN s CROSS t /\ SND x = j} f =
            family_sum s (\i. f(i,j))"
   (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"{x | x IN s CROSS t /\ SND x = j} = IMAGE (\i. (i:A),(j:B)) s")
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_IMAGE, FORALL_PAIR_THM, IN_CROSS,
                   PAIR_EQ] THEN ASM_MESON_TAC [],
      ALL_TAC] THEN
    W (MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_REINDEX o lhand o snd) THEN
    ANTS_TAC THENL [SIMP_TAC [PAIR_EQ], DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC [o_DEF])

  let FAMILY_SUMS_FST ← prove
   r"!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> ((\i. family_sum t (\j. f(i,j))) family_sums
             (family_sum (s CROSS t) f)) s"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"FST:A#B->A", ← q r"(s:A->bool) CROSS (t:B->bool)",
                      ← q r"s:A->bool", ← q r"f:A#B->real^N"] FAMILY_SUMS_PARTITION) THEN
    ASM_SIMP_TAC [FORALL_PAIR_THM, IN_CROSS] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] FAMILY_SUMS_EQ) THEN
    SIMP_TAC [FAMILY_SUM_FIBRE_FST])

  let FAMILY_SUMS_SND ← prove
   r"!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> ((\j. family_sum s (\i. f(i,j))) family_sums
             (family_sum (s CROSS t) f)) t"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"SND:A#B->B", ← q r"(s:A->bool) CROSS (t:B->bool)",
                      ← q r"t:B->bool", ← q r"f:A#B->real^N"] FAMILY_SUMS_PARTITION) THEN
    ASM_SIMP_TAC [FORALL_PAIR_THM, IN_CROSS] THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] FAMILY_SUMS_EQ) THEN
    SIMP_TAC [FAMILY_SUM_FIBRE_SND])

  let FAMILY_SUM_FST ← prove
   r"!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> family_sum s (\i. family_sum t (\j. f(i,j))) =
            family_sum (s CROSS t) f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_SIMP_TAC [FAMILY_SUMS_FST])

  let FAMILY_SUM_SND ← prove
   r"!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> family_sum t (\j. family_sum s (\i. f(i,j))) =
            family_sum (s CROSS t) f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    ASM_SIMP_TAC [FAMILY_SUMS_SND])

  let FAMILY_SUM_SWAP ← prove
   r"!s t f:A#B->real^N.
        family_summable (s CROSS t) f
        ==> family_sum s (\i. family_sum t (\j. f(i,j))) =
            family_sum t (\j. family_sum s (\i. f(i,j)))"
   (SIMP_TAC [FAMILY_SUM_FST, FAMILY_SUM_SND])

  let FAMILY_SUMMABLE_ROW ← prove
   r"!s t f:A#B->real^N i.
        family_summable (s CROSS t) f /\ i IN s
        ==> family_summable t (\j. f(i,j))"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\j:B. (i:A),j", ← q r"t:B->bool", ← q r"f:A#B->real^N"]
      FAMILY_SUMMABLE_REINDEX) THEN
    ANTS_TAC THENL [SIMP_TAC [PAIR_EQ], REWRITE_TAC [o_DEF]] THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC (← q r"(s:A->bool) CROSS (t:B->bool)") THEN
    ASM_REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_CROSS])

  let FAMILY_SUMMABLE_COLUMN ← prove
   r"!s t f:A#B->real^N j.
        family_summable (s CROSS t) f /\ j IN t
        ==> family_summable s (\i. f(i,j))"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL [← q r"\i:A. i,(j:B)", ← q r"s:A->bool", ← q r"f:A#B->real^N"]
      FAMILY_SUMMABLE_REINDEX) THEN
    ANTS_TAC THENL [SIMP_TAC [PAIR_EQ], REWRITE_TAC [o_DEF]] THEN
    DISCH_THEN (SUBST1_TAC o SYM) THEN MATCH_MP_TAC FAMILY_SUMMABLE_SUBSET THEN
    EXISTS_TAC (← q r"(s:A->bool) CROSS (t:B->bool)") THEN
    ASM_REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_CROSS])

  let FAMILY_SUMMABLE_PRODUCT ← prove
   r"!s t f:A#B->real^N g b.
        (!i u. i IN s /\ FINITE u /\ u SUBSET t
               ==> sum u (\j. norm(f(i,j))) <= g i) /\
        (!j. FINITE j /\ j SUBSET s ==> sum j g <= b)
        ==> family_summable (s CROSS t) f"
   (REPEAT STRIP_TAC THEN
    MATCH_MP_TAC (← ISPEC (← q r"FST:A#B->A") FAMILY_SUMMABLE_PARTITION) THEN
    MAP_EVERY EXISTS_TAC [← q r"s:A->bool", ← q r"g:A->real", ← q r"b:real"] THEN
    ASM_SIMP_TAC [FORALL_PAIR_THM, IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [← q r"i:A", ← q r"u:A#B->bool"] THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"!x. x IN u ==> x = (i:A),SND(x:A#B) /\ SND x IN t")
    ASSUME_TAC THENL
     [REWRITE_TAC [FORALL_PAIR_THM, PAIR_EQ] THEN
      UNDISCH_TAC
       (← q r"u SUBSET {x | x IN (s:A->bool) CROSS (t:B->bool) /\ FST x = i}") THEN
      REWRITE_TAC [SUBSET, FORALL_PAIR_THM, IN_ELIM_THM, IN_CROSS] THEN
      MESON_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"sum u (\x. norm((f:A#B->real^N) x)) =
      sum (IMAGE SND u) (\j. norm(f(i:A,j:B)))")
    SUBST1_TAC THENL
     [W (MP_TAC o PART_MATCH (lhand o rand) SUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC [], DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC (← q r"x:A#B") THEN DISCH_TAC THEN
      REWRITE_TAC [o_THM] THEN ASM_SMT_TAC [],
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN
      REWRITE_TAC [SUBSET, FORALL_IN_IMAGE] THEN ASM_MESON_TAC []])

  let FAMILY_SUMMABLE_PRODUCT_EQ ← prove
   r"!s t f:A#B->real^N.
        family_summable (s CROSS t) f <=>
        (!i. i IN s ==> family_summable t (\j. f(i,j))) /\
        family_summable s (\i. family_sum t (\j. lift(norm(f(i,j)))))"
   (REPEAT GEN_TAC THEN EQ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC [FAMILY_SUMMABLE_ROW],
        MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"t:B->bool",
                          ← q r"\x. lift(norm((f:A#B->real^N) x))"] FAMILY_SUMS_FST) THEN
        ASM_REWRITE_TAC [FAMILY_SUMMABLE_NORM] THEN
        MESON_TAC [FAMILY_SUMS_SUMMABLE]],
      STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE id [FAMILY_SUMMABLE_BOUNDED]) THEN
      REWRITE_TAC [LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC (← q r"b:real") THEN
      DISCH_TAC THEN MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
      MAP_EVERY EXISTS_TAC
       [← q r"\i. drop(family_sum t (\j. lift(norm((f:A#B->real^N)(i,j)))))",
        ← q r"b:real"] THEN
      CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [← q r"i:A", ← q r"u:B->bool"] THEN STRIP_TAC THEN
        MP_TAC (← ISPECL
         [← q r"t:B->bool", ← q r"\j. lift(norm((f:A#B->real^N)(i,j)))",
          ← q r"family_sum t (\j. lift(norm((f:A#B->real^N)(i,j))))",
          ← q r"u:B->bool"] FAMILY_SUMS_DROP_PARTIAL_LE) THEN
        ASM_SIMP_TAC [FAMILY_SUMS_FAMILY_SUM, FAMILY_SUMMABLE_NORM, LIFT_DROP,
                      NORM_POS_LE, DROP_VSUM, o_DEF],
        X_GEN_TAC (← q r"j:A->bool") THEN STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"sum j (\i. norm(family_sum t
                           (\j. lift(norm((f:A#B->real^N)(i,j))))))") THEN
        ASM_SIMP_TAC [] THEN MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC [] THEN
        REWRITE_TAC [NORM_1, REAL_ABS_LE]]])

  -- The product of two summable families under a bilinear map, in particular
  -- the product of two complex families and of a real and a vector family.

  let FAMILY_SUMS_BILINEAR ← prove
   r"!h:real^M->real^N->real^P s t f:A->real^M g:B->real^N a b.
        bilinear h /\ (f family_sums a) s /\ (g family_sums b) t
        ==> ((\(x,y). h (f x) (g y)) family_sums (h a b)) (s CROSS t)"
   (REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2
     (fun th => tactic_of do
        pure (ASSUME_TAC th THEN
              STRIP_ASSUME_TAC (← REWRITE_RULE [bilinear, ETA_AX] th)))
     STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN
     (← q r"family_summable (s CROSS t)
       (\(x:A,y:B). (h:real^M->real^N->real^P) (f x) (g y))")
    ASSUME_TAC THENL
     [FIRST_ASSUM (X_CHOOSE_THEN (← q r"B:real") STRIP_ASSUME_TAC o
        MATCH_MP BILINEAR_BOUNDED_POS) THEN
      SUBGOAL_THEN
       (← q r"family_summable s (f:A->real^M) /\ family_summable t (g:B->real^N)")
      MP_TAC THENL [ASM_MESON_TAC [FAMILY_SUMS_SUMMABLE], ALL_TAC] THEN
      GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
       [FAMILY_SUMMABLE_BOUNDED] THEN
      DISCH_THEN (CONJUNCTS_THEN2
       (X_CHOOSE_TAC (← q r"B1:real")) (X_CHOOSE_TAC (← q r"B2:real"))) THEN
      MATCH_MP_TAC FAMILY_SUMMABLE_PRODUCT THEN
      MAP_EVERY EXISTS_TAC
       [← q r"\i. (B * norm((f:A->real^M) i)) * B2", ← q r"(B * B1) * B2:real"] THEN
      REWRITE_TAC [] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [← q r"i:A", ← q r"u:B->bool"] THEN STRIP_TAC THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"sum u (\j. (B * norm((f:A->real^M) i)) * norm((g:B->real^N) j))") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUM_LE THEN ASM_REWRITE_TAC [← GSYM REAL_MUL_ASSOC],
          REWRITE_TAC [SUM_LMUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
          ASM_SIMP_TAC [REAL_LE_MUL, REAL_LT_IMP_LE, NORM_POS_LE]],
        X_GEN_TAC (← q r"j:A->bool") THEN STRIP_TAC THEN
        REWRITE_TAC [SUM_LMUL, SUM_RMUL] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC [REAL_LT_IMP_LE],
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"{}:B->bool")) THEN
          REWRITE_TAC [FINITE_EMPTY, EMPTY_SUBSET, SUM_CLAUSES]]],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"family_sum (s CROSS t)
       (\(x:A,y:B). (h:real^M->real^N->real^P) (f x) (g y)) = h a b")
     (fun th => ASM_SMT_TAC [th, FAMILY_SUMS_FAMILY_SUM]) THEN
    MATCH_MP_TAC FAMILY_SUMS_UNIQUE THEN
    MAP_EVERY EXISTS_TAC
     [← q r"s:A->bool", ← q r"\i:A. (h:real^M->real^N->real^P) (f i) b"] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM (MP_TAC o MATCH_MP FAMILY_SUMS_FST) THEN REWRITE_TAC [] THEN
      MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] FAMILY_SUMS_EQ) THEN
      X_GEN_TAC (← q r"i:A") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
      MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
      MP_TAC (← ISPECL
       [← q r"t:B->bool", ← q r"g:B->real^N", ← q r"(h:real^M->real^N->real^P) (f(i:A))",
        ← q r"b:real^N"] FAMILY_SUMS_LINEAR) THEN
      ASM_REWRITE_TAC [],
      MP_TAC (← ISPECL
       [← q r"s:A->bool", ← q r"f:A->real^M", ← q r"\x. (h:real^M->real^N->real^P) x b",
        ← q r"a:real^M"] FAMILY_SUMS_LINEAR) THEN
      ASM_REWRITE_TAC []])

  let FAMILY_SUMS_COMPLEX_MUL ← prove
   r"!s t f:A->complex g:B->complex a b.
        (f family_sums a) s /\ (g family_sums b) t
        ==> ((\(x,y). f x * g y) family_sums (a * b)) (s CROSS t)"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"( * ):complex->complex->complex", ← q r"s:A->bool", ← q r"t:B->bool",
      ← q r"f:A->complex", ← q r"g:B->complex", ← q r"a:complex", ← q r"b:complex"]
     FAMILY_SUMS_BILINEAR) THEN
    ASM_REWRITE_TAC [BILINEAR_COMPLEX_MUL])

  let FAMILY_SUMMABLE_COMPLEX_MUL ← prove
   r"!s t f:A->complex g:B->complex.
        family_summable s f /\ family_summable t g
        ==> family_summable (s CROSS t) (\(x,y). f x * g y)"
   (REWRITE_TAC [family_summable] THEN SMT_TAC [FAMILY_SUMS_COMPLEX_MUL])

  let FAMILY_SUM_COMPLEX_MUL ← prove
   r"!s t f:A->complex g:B->complex.
        family_summable s f /\ family_summable t g
        ==> family_sum (s CROSS t) (\(x,y). f x * g y) =
            family_sum s f * family_sum t g"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_COMPLEX_MUL THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUMS_MUL ← prove
   r"!s t c:A->real g:B->real^N a b.
        ((\x. lift(c x)) family_sums lift a) s /\ (g family_sums b) t
        ==> ((\(x,y). c x % g y) family_sums (a % b)) (s CROSS t)"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\x y:real^N. drop x % y", ← q r"s:A->bool", ← q r"t:B->bool",
      ← q r"\x:A. lift(c x)", ← q r"g:B->real^N", ← q r"lift a", ← q r"b:real^N"]
     FAMILY_SUMS_BILINEAR) THEN
    ASM_REWRITE_TAC [BILINEAR_DROP_MUL, LIFT_DROP])

  -- @@RETURN BEGIN
  pure { FAMILY_SUMS_FIBRES_FINITE, FAMILY_SUMS_PARTITION, FAMILY_SUM_PARTITION,
         FAMILY_SUMMABLE_PARTITION, FAMILY_SUMMABLE_PARTITION_EQ, FAMILY_SUM_FIBRE_FST,
         FAMILY_SUM_FIBRE_SND, FAMILY_SUMS_FST, FAMILY_SUMS_SND, FAMILY_SUM_FST,
         FAMILY_SUM_SND, FAMILY_SUM_SWAP, FAMILY_SUMMABLE_ROW, FAMILY_SUMMABLE_COLUMN,
         FAMILY_SUMMABLE_PRODUCT, FAMILY_SUMMABLE_PRODUCT_EQ, FAMILY_SUMS_BILINEAR,
         FAMILY_SUMS_COMPLEX_MUL, FAMILY_SUMMABLE_COMPLEX_MUL, FAMILY_SUM_COMPLEX_MUL,
         FAMILY_SUMS_MUL }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Families indexed by natural numbers and series; by the integers and       -/
/- two-sided series; sums over sets of integers in symmetric order.          -/
/- (family_sums.ml 1809-2244)                                                -/
/- ------------------------------------------------------------------------- -/

structure FSF where
  -- @@FIELDS
  FAMILY_SUMS_SERIES : thm
  FAMILY_SUMMABLE_SERIES : thm
  FAMILY_SUMMABLE_COMPARISON_SERIES : thm
  FAMILY_SUMS_SERIES_EQ : thm
  FAMILY_SUM_INFSUM : thm
  FAMILY_SUMMABLE_INT : thm
  FAMILY_SUM_INT : thm
  FAMILY_SUMS_INT : thm
  FAMILY_SUMS_INT_SERIES : thm
  symmetric_sums : thm
  symmetric_sum : thm
  symmetric_summable : thm
  FINITE_INT_ABS_LE : thm
  FINITE_INT_ABS_LE_RESTRICT : thm
  FINITE_INT_BOUNDED : thm
  SYMMETRIC_SUMS_UNIQUE : thm
  SYMMETRIC_SUM_UNIQUE : thm
  SYMMETRIC_SUMS_SUMMABLE : thm
  SYMMETRIC_SUMS_SYMMETRIC_SUM : thm
  SYMMETRIC_SUMS_EQ : thm
  SYMMETRIC_SUMS_RESTRICT : thm
  SYMMETRIC_SUMS_0 : thm
  SYMMETRIC_SUMS_LINEAR : thm
  SYMMETRIC_SUMS_ADD : thm
  SYMMETRIC_SUMS_SUB : thm
  SYMMETRIC_SUMS_NEG : thm
  SYMMETRIC_SUMS_CMUL : thm
  SYMMETRIC_SUMS_COMPLEX_LMUL : thm
  SYMMETRIC_SUMS_COMPLEX_RMUL : thm
  SYMMETRIC_SUMS_COMPLEX_DIV : thm
  SYMMETRIC_SUMS_REFLECT : thm
  SYMMETRIC_SUMS_REFLECT_UNIV : thm
  FAMILY_SUMS_IMP_SYMMETRIC_SUMS : thm
  FAMILY_SUM_SYMMETRIC_SUM : thm
  FAMILY_SUMS_SYMMETRIC_SUMS_EQ : thm
  SYMMETRIC_SUMS_FINITE : thm
  VSUM_INT_ABS_LE : thm
  SYMMETRIC_SUMS_SERIES : thm
  SYMMETRIC_SUMS_SERIES_ALT : thm
  SYMMETRIC_SUMS_TELESCOPE : thm
  SERIES_IMP_SYMMETRIC_SUMS : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSF [HolBase] (D : FamilySumsDeps) (BFSA : FSA) (BFSC : FSC) (BFSD : FSD) :
    ExceptT String IO FSF := do
  -- @@SCOPE BEGIN
  let { FAMILY_SUM_UNIQUE, family_summable, family_sums, FAMILY_SUMS_FAMILY_SUM,
        FAMILY_SUMS_FINITE, FAMILY_SUMS_SUMMABLE, .. } := BFSA
  let { FAMILY_SUMMABLE_BOUNDED, FAMILY_SUMMABLE_NORM, .. } := BFSC
  let { FAMILY_SUM_REINDEX, FAMILY_SUM_UNION, FAMILY_SUMMABLE_REINDEX,
        FAMILY_SUMMABLE_UNION, .. } := BFSD
  let { FINITE_INT_SEG, INT_ABS_BOUNDS, INT_ABS_NEG, INT_ABS_POS, INT_EQ_NEG2, INT_IMAGE,
        INT_NEG_NEG, INT_OF_NUM_OF_INT, .. } := D.qsession
  let { SERIES_ADD, SERIES_LIFT_ABSCONV_IMP_CONV, SUMMABLE_FROM_ELSEWHERE_EQ, SUMS_OFFSET,
        .. } := D.qtopology
  let { SUMMABLE_COMPARISON, .. } := D.ra.qtopology
  let { num_FINITE, .. } := D.ra.qsession
  let { IN_FROM, .. } := D.ra.ts.qmisc
  let { complex_div, .. } := D.ra.ts.cn.cxa
  let { COMPLEX_MUL_SYM, .. } := D.ra.ts.cn.cxb
  let { LINEAR_COMPLEX_MUL, .. } := D.ra.ts.cn.cxh
  let { INFSUM_UNIQUE, summable, SUMS_INFSUM, .. } := D.ra.ts.cn.qtopology
  let { VSUM_SING_NUMSEG, .. } := D.ra.ts.cn.qvectors
  let { FROM_0, FROM_INTER_NUMSEG, .. } := D.ra.ts.cn.ms.qmisc
  let { SERIES_UNIQUE, .. } := D.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_MESON_TAC, INDUCT_TAC, INT_ARITH, INT_ARITH_TAC,
        MESON_TAC, new_definition, parse_as_infix, REAL_ARITH, SELECT_CONV, SET_RULE,
        SET_TAC, VECTOR_ARITH, .. } := D.ra.ts.cn.cx.cvx
  let { ADD_CLAUSES, INT_NEG_0, LE_0, NOT_SUC, SUB_REFL, VSUM_CLAUSES_LEFT,
        .. } := D.ra.ts.cn.cx.cpx
  let { CONVERGENT_IMP_BOUNDED, LIM_NEG, .. } := D.ra.ts.cn.ms.ig.qtopology
  let { ARITH, CONJ_SYM, EQ_IMP, ETA_AX, EXTENSION, FINITE_IMAGE, FINITE_INSERT,
        FINITE_SUBSET, .. } := D.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, FUN_EQ_THM, INT_LE_TRANS, INT_OF_NUM_ADD, INT_OF_NUM_EQ,
        INT_OF_NUM_LE, INT_OF_NUM_SUC, INT_POS, INTER_SUBSET,
        .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_IMAGE, IN_INSERT, IN_NUMSEG, IN_UNION, IN_UNIV, LE_1, LE_TRANS,
        LEFT_IMP_EXISTS_THM, MONO_EXISTS, MONO_FORALL, .. } := D.ra.ts.cn.cx.cvx.core3
  let { SUBSET, SUBSET_INTER, .. } := D.ra.ts.cn.cx.cvx.core5
  let { o_DEF, SUM_SUBSET_SIMPLE, SURJECTIVE_IMAGE_EQ, .. } := D.ra.ts.cn.cx.cvx.core6
  let { DROP_VSUM, LIFT_DROP, LINEAR_VSUM, NORM_1, .. } := D.ra.ts.cn.cx.cvx.vec2
  let { NORM_LIFT, NORM_POS_LE, REAL_ABS_NORM, VECTOR_ADD_AC, .. } := D.ra.ts.cn.cx.cvx.vec3
  let { VSUM_0, VSUM_ADD, VSUM_CLAUSES, VSUM_CLAUSES_NUMSEG, VSUM_EQ, VSUM_IMAGE,
        VSUM_LMUL, VSUM_NEG, VSUM_RESTRICT_SET, VSUM_SING, VSUM_SUB,
        .. } := D.ra.ts.cn.cx.cvx.vec4
  let { TRIVIAL_LIMIT_SEQUENTIALLY, .. } := D.ra.ts.cn.cx.cvx.met
  let { LIM_ADD, LIM_CMUL, LIM_CONST, LIM_SEQUENTIALLY, LIM_SUB, LIM_UNIQUE,
        .. } := D.ra.ts.cn.cx.cvx.top4
  let { bounded, .. } := D.ra.ts.cn.cx.cvx.top5
  let { FINITE_INTER_NUMSEG, .. } := D.ra.ts.cn.ms.ig.dv.qmisc
  let { LIM_LINEAR, LIM_NULL, sums, .. } := D.ra.ts.cn.ms.ig.dv.qtopology2
  let { SING_GSPEC, .. } := D.ra.ts.cn.ms.ig.dv.dg.pt.qses
  -- @@SCOPE END

  -- Families indexed by natural numbers and series: a summable family is an
  -- absolutely convergent series, with the same sum.

  let FAMILY_SUMS_SERIES ← prove
   r"!s f:num->real^N l. (f family_sums l) s ==> (f sums l) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_sums, sums, LIM_SEQUENTIALLY] THEN
    DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:num->bool") STRIP_ASSUME_TAC) THEN
    MP_TAC (← ISPEC (← q r"t:num->bool") num_FINITE) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_TAC (← q r"N:num")) THEN EXISTS_TAC (← q r"N:num") THEN
    X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC [FINITE_INTER_NUMSEG, INTER_SUBSET, SUBSET_INTER] THEN
    ASM_REWRITE_TAC [] THEN REWRITE_TAC [SUBSET, IN_NUMSEG, LE_0] THEN
    ASM_MESON_TAC [LE_TRANS])

  let FAMILY_SUMMABLE_SERIES ← prove
   r"!s f:num->real^N.
        family_summable s f <=> summable s (\n. lift(norm(f n)))"
   (REPEAT GEN_TAC THEN EQ_TAC THENL
     [ONCE_REWRITE_TAC [← GSYM FAMILY_SUMMABLE_NORM] THEN
      REWRITE_TAC [family_summable, summable] THEN
      MESON_TAC [FAMILY_SUMS_SERIES],
      REWRITE_TAC [summable, sums, LEFT_IMP_EXISTS_THM] THEN
      X_GEN_TAC (← q r"l:real^1") THEN
      DISCH_THEN (MP_TAC o MATCH_MP CONVERGENT_IMP_BOUNDED) THEN
      REWRITE_TAC [bounded, FORALL_IN_IMAGE, IN_UNIV,
                   FAMILY_SUMMABLE_BOUNDED] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"B:real") THEN DISCH_TAC THEN
      X_GEN_TAC (← q r"t:num->bool") THEN STRIP_TAC THEN
      MP_TAC (← ISPEC (← q r"t:num->bool") num_FINITE) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"N:num") (fun th => tactic_of do
        pure (FIRST_X_ASSUM (MP_TAC o SPEC (← q r"N:num")) THEN ASSUME_TAC th))) THEN
      SIMP_TAC [NORM_1, DROP_VSUM, FINITE_INTER_NUMSEG, o_DEF, LIFT_DROP] THEN
      MATCH_MP_TAC (← REAL_ARITH (← q r"a <= b ==> abs b <= B ==> a <= B")) THEN
      MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
      REWRITE_TAC [FINITE_INTER_NUMSEG, NORM_POS_LE, SUBSET_INTER] THEN
      ASM_REWRITE_TAC [SUBSET, IN_NUMSEG, LE_0]])

  let FAMILY_SUMMABLE_COMPARISON_SERIES ← prove
   r"!s f:num->real^N g.
        summable s (\n. lift(g n)) /\ (!n. n IN s ==> norm(f n) <= g n)
        ==> family_summable s f"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [FAMILY_SUMMABLE_SERIES] THEN
    MATCH_MP_TAC SUMMABLE_COMPARISON THEN EXISTS_TAC (← q r"g:num->real") THEN
    ASM_REWRITE_TAC [o_DEF, NORM_LIFT, REAL_ABS_NORM] THEN
    EXISTS_TAC (← q r"0") THEN ASM_SIMP_TAC [])

  let FAMILY_SUMS_SERIES_EQ ← prove
   r"!s f:num->real^N l.
        summable s (\n. lift(norm(f n)))
        ==> ((f family_sums l) s <=> (f sums l) s)"
   (REPEAT GEN_TAC THEN REWRITE_TAC [← GSYM FAMILY_SUMMABLE_SERIES] THEN
    REWRITE_TAC [← GSYM FAMILY_SUMS_FAMILY_SUM] THEN DISCH_TAC THEN
    EQ_TAC THEN REWRITE_TAC [FAMILY_SUMS_SERIES] THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"l = family_sum s (f:num->real^N)")
     (fun th => ASM_REWRITE_TAC [th]) THEN
    MATCH_MP_TAC SERIES_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [← q r"f:num->real^N", ← q r"s:num->bool"] THEN
    ASM_SIMP_TAC [FAMILY_SUMS_SERIES])

  let FAMILY_SUM_INFSUM ← prove
   r"!s f:num->real^N. family_summable s f ==> family_sum s f = infsum s f"
   (REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC INFSUM_UNIQUE THEN MATCH_MP_TAC FAMILY_SUMS_SERIES THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  -- Families indexed by the integers and two-sided series.

  let FAMILY_SUMMABLE_INT ← prove
   r"!f:int->real^N m n.
        family_summable (:int) f <=>
        summable (from m) (\k. lift(norm(f(&k)))) /\
        summable (from n) (\k. lift(norm(f(--(&k)))))"
   (REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     (← q r"(:int) = IMAGE (\k. &k) (:num) UNION IMAGE (\k. --(&k)) (:num)")
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_UNION, IN_IMAGE, IN_UNIV] THEN
      MESON_TAC [INT_IMAGE],
      ALL_TAC] THEN
    REWRITE_TAC [FAMILY_SUMMABLE_UNION] THEN
    SIMP_TAC [FAMILY_SUMMABLE_REINDEX, INT_OF_NUM_EQ, INT_EQ_NEG2] THEN
    REWRITE_TAC [FAMILY_SUMMABLE_SERIES, o_DEF, ← GSYM FROM_0] THEN
    BINOP_TAC THEN MATCH_ACCEPT_TAC SUMMABLE_FROM_ELSEWHERE_EQ)

  let FAMILY_SUM_INT ← prove
   r"!f:int->real^N.
        family_summable (:int) f
        ==> family_sum (:int) f =
            infsum (from 0) (\n. f(&n)) + infsum (from 1) (\n. f(--(&n)))"
   (GEN_TAC THEN
    SUBGOAL_THEN
     (← q r"(:int) = IMAGE (\n. &n) (from 0) UNION IMAGE (\n. --(&n)) (from 1)")
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_UNION, IN_IMAGE, IN_UNIV, IN_FROM, LE_0] THEN
      X_GEN_TAC (← q r"x:int") THEN
      DISJ_CASES_TAC (← SPEC (← q r"x:int") INT_IMAGE) THENL
       [ASM_MESON_TAC [], ALL_TAC] THEN
      FIRST_X_ASSUM (X_CHOOSE_THEN (← q r"n:num") SUBST1_TAC) THEN
      ASM_CASES_TAC (← q r"n = 0") THENL
       [DISJ1_TAC THEN EXISTS_TAC (← q r"0") THEN ASM_REWRITE_TAC [INT_NEG_0],
        DISJ2_TAC THEN EXISTS_TAC (← q r"n:num") THEN ASM_SIMP_TAC [LE_1]],
      ALL_TAC] THEN
    REWRITE_TAC [FAMILY_SUMMABLE_UNION] THEN STRIP_TAC THEN
    W (MP_TAC o PART_MATCH (lhand o rand) FAMILY_SUM_UNION o lhand o snd) THEN
    ASM_REWRITE_TAC [] THEN ANTS_TAC THENL
     [REWRITE_TAC [← SET_RULE
       (← q r"DISJOINT (IMAGE (f:num->int) s) (IMAGE (g:num->int) t) <=>
        !x y. x IN s /\ y IN t ==> ~(f x = g y)")] THEN
      REWRITE_TAC [IN_FROM, ← INT_ARITH (← q r"x:int = --y <=> x + y = &0"),
                   INT_OF_NUM_ADD, INT_OF_NUM_EQ] THEN
      ARITH_TAC,
      DISCH_THEN SUBST1_TAC] THEN
    REPEAT (POP_ASSUM MP_TAC) THEN
    SIMP_TAC [FAMILY_SUMMABLE_REINDEX, FAMILY_SUM_REINDEX, INT_OF_NUM_EQ,
              INT_EQ_NEG2, o_DEF, FAMILY_SUM_INFSUM])

  let FAMILY_SUMS_INT ← prove
   r"!f:int->real^N a b.
        family_summable (:int) f /\
        ((\n. f(&n)) sums a) (from 0) /\ ((\n. f(--(&n))) sums b) (from 1)
        ==> (f family_sums (a + b)) (:int)"
   (REPEAT STRIP_TAC THEN
    SUBGOAL_THEN (← q r"a + b = family_sum (:int) (f:int->real^N)") SUBST1_TAC THENL
     [ASM_SIMP_TAC [FAMILY_SUM_INT] THEN BINOP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_REWRITE_TAC [],
      ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM]])

  let FAMILY_SUMS_INT_SERIES ← prove
   r"!f:int->real^N l.
        (f family_sums l) (:int)
        ==> ((\n. f(&n) + f(--(&n))) sums (l - f(&0))) (from 1)"
   (REPEAT STRIP_TAC THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
    FIRST_X_ASSUM (SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
    ASM_SIMP_TAC [FAMILY_SUM_INT] THEN
    FIRST_X_ASSUM (MP_TAC o GEN_REWRITE_RULE id
     [← SPECL [← q r"f:int->real^N", ← q r"0", ← q r"1"] FAMILY_SUMMABLE_INT]) THEN
    DISCH_THEN (CONJUNCTS_THEN
     (MP_TAC o MATCH_MP SERIES_LIFT_ABSCONV_IMP_CONV)) THEN
    REWRITE_TAC [← GSYM SUMS_INFSUM] THEN
    DISCH_THEN (fun th1 => DISCH_THEN (fun th2 => tactic_of do
      pure (MP_TAC (← MATCH_MP SERIES_ADD (← CONJ
       (← MATCH_MP SUMS_OFFSET (← CONJ th2 (← ARITH_RULE (← q r"0 < 1 /\ 0 <= 1"))))
       th1))))) THEN
    REWRITE_TAC [SUB_REFL, VSUM_SING_NUMSEG,
                 ← VECTOR_ARITH (← q r"(a - c) + b:real^N = (a + b) - c")])

  -- Sums over sets of integers in symmetric order: the limit of the sums over
  -- the i in s with abs i <= n as n tends to infinity. A summable family
  -- indexed by integers has the same symmetric sum, but symmetric sums also
  -- exist for conditionally convergent two-sided series, such as the partial
  -- fractions of the cotangent ("Eisenstein summation").

  parse_as_infix ("symmetric_sums", (12, "right"))

  let symmetric_sums ← new_definition
   r"((f:int->real^N) symmetric_sums l) s <=>
        ((\n. vsum {i | i IN s /\ abs i <= &n} f) --> l) sequentially"

  let symmetric_sum ← new_definition
   r"symmetric_sum s (f:int->real^N) = @l. (f symmetric_sums l) s"

  let symmetric_summable ← new_definition
   r"symmetric_summable s (f:int->real^N) <=> ?l. (f symmetric_sums l) s"

  let FINITE_INT_ABS_LE ← prove
   r"!n. FINITE {i:int | abs i <= &n}"
   (REWRITE_TAC [INT_ABS_BOUNDS, FINITE_INT_SEG])

  let FINITE_INT_ABS_LE_RESTRICT ← prove
   r"!s n. FINITE {i:int | i IN s /\ abs i <= &n}"
   (REPEAT GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC (← q r"{i:int | abs i <= &n}") THEN
    REWRITE_TAC [FINITE_INT_ABS_LE] THEN SET_TAC [])

  let FINITE_INT_BOUNDED ← prove
   r"!t:int->bool. FINITE t ==> ?N. !i. i IN t ==> abs i <= &N"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPEC (← q r"IMAGE (\i:int. num_of_int(abs i)) t") num_FINITE) THEN
    ASM_SIMP_TAC [FINITE_IMAGE, FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"i:int") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"i:int")) THEN ASM_REWRITE_TAC [] THEN
    REWRITE_TAC [← GSYM INT_OF_NUM_LE] THEN
    SIMP_TAC [INT_OF_NUM_OF_INT, INT_ABS_POS])

  let SYMMETRIC_SUMS_UNIQUE ← prove
   r"!s f:int->real^N l l'.
        (f symmetric_sums l) s /\ (f symmetric_sums l') s ==> l = l'"
   (REWRITE_TAC [symmetric_sums] THEN
    MESON_TAC [LIM_UNIQUE, TRIVIAL_LIMIT_SEQUENTIALLY])

  let SYMMETRIC_SUM_UNIQUE ← prove
   r"!s f:int->real^N l. (f symmetric_sums l) s ==> symmetric_sum s f = l"
   (REWRITE_TAC [symmetric_sum] THEN MESON_TAC [SYMMETRIC_SUMS_UNIQUE])

  let SYMMETRIC_SUMS_SUMMABLE ← prove
   r"!s f:int->real^N l. (f symmetric_sums l) s ==> symmetric_summable s f"
   (REWRITE_TAC [symmetric_summable] THEN MESON_TAC [])

  let SYMMETRIC_SUMS_SYMMETRIC_SUM ← prove
   r"!s f:int->real^N.
        (f symmetric_sums (symmetric_sum s f)) s <=> symmetric_summable s f"
   (REWRITE_TAC [symmetric_sum, symmetric_summable] THEN
    CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV) THEN REWRITE_TAC [])

  let SYMMETRIC_SUMS_EQ ← prove
   r"!s f g:int->real^N l.
        (!i. i IN s ==> f i = g i) /\ (f symmetric_sums l) s
        ==> (g symmetric_sums l) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums] THEN
    DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
    ASM_SIMP_TAC [IN_ELIM_THM])

  let SYMMETRIC_SUMS_RESTRICT ← prove
   r"!s f:int->real^N l.
        ((\i. if i IN s then f i else vec 0) symmetric_sums l) (:int) <=>
        (f symmetric_sums l) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums, IN_UNIV] THEN
    REWRITE_TAC [← GSYM VSUM_RESTRICT_SET, IN_ELIM_THM] THEN
    GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [CONJ_SYM] THEN
    REWRITE_TAC [])

  let SYMMETRIC_SUMS_0 ← prove
   r"!s. ((\i. vec 0:real^N) symmetric_sums vec 0) s"
   (REWRITE_TAC [symmetric_sums, VSUM_0, LIM_CONST])

  let SYMMETRIC_SUMS_LINEAR ← prove
   r"!s f:int->real^M h:real^M->real^N l.
        (f symmetric_sums l) s /\ linear h
        ==> ((\i. h(f i)) symmetric_sums h l) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums] THEN
    DISCH_THEN (fun th => tactic_of do
      pure (MP_TAC (← MATCH_MP LIM_LINEAR th) THEN
            ASSUME_TAC (← CONJUNCT2 th))) THEN
    ASM_SIMP_TAC [LINEAR_VSUM, FINITE_INT_ABS_LE_RESTRICT, o_DEF])

  let SYMMETRIC_SUMS_ADD ← prove
   r"!s f g:int->real^N a b.
        (f symmetric_sums a) s /\ (g symmetric_sums b) s
        ==> ((\i. f i + g i) symmetric_sums (a + b)) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums] THEN
    SIMP_TAC [VSUM_ADD, FINITE_INT_ABS_LE_RESTRICT] THEN
    MATCH_ACCEPT_TAC LIM_ADD)

  let SYMMETRIC_SUMS_SUB ← prove
   r"!s f g:int->real^N a b.
        (f symmetric_sums a) s /\ (g symmetric_sums b) s
        ==> ((\i. f i - g i) symmetric_sums (a - b)) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums] THEN
    SIMP_TAC [VSUM_SUB, FINITE_INT_ABS_LE_RESTRICT] THEN
    MATCH_ACCEPT_TAC LIM_SUB)

  let SYMMETRIC_SUMS_NEG ← prove
   r"!s f:int->real^N l.
        (f symmetric_sums l) s ==> ((\i. --(f i)) symmetric_sums (--l)) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums, VSUM_NEG] THEN
    MATCH_ACCEPT_TAC LIM_NEG)

  let SYMMETRIC_SUMS_CMUL ← prove
   r"!s f:int->real^N c l.
        (f symmetric_sums l) s ==> ((\i. c % f i) symmetric_sums (c % l)) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums, VSUM_LMUL] THEN
    MATCH_ACCEPT_TAC LIM_CMUL)

  let SYMMETRIC_SUMS_COMPLEX_LMUL ← prove
   r"!s f:int->complex c l.
        (f symmetric_sums l) s ==> ((\i. c * f i) symmetric_sums (c * l)) s"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"s:int->bool", ← q r"f:int->complex", ← q r"\z:complex. c * z", ← q r"l:complex"]
     SYMMETRIC_SUMS_LINEAR) THEN
    ASM_REWRITE_TAC [LINEAR_COMPLEX_MUL])

  let SYMMETRIC_SUMS_COMPLEX_RMUL ← prove
   r"!s f:int->complex c l.
        (f symmetric_sums l) s ==> ((\i. f i * c) symmetric_sums (l * c)) s"
   (ONCE_REWRITE_TAC [COMPLEX_MUL_SYM] THEN
    REWRITE_TAC [SYMMETRIC_SUMS_COMPLEX_LMUL])

  let SYMMETRIC_SUMS_COMPLEX_DIV ← prove
   r"!s f:int->complex c l.
        (f symmetric_sums l) s ==> ((\i. f i / c) symmetric_sums (l / c)) s"
   (REWRITE_TAC [complex_div, SYMMETRIC_SUMS_COMPLEX_RMUL])

  let SYMMETRIC_SUMS_REFLECT ← prove
   r"!s f:int->real^N l.
        ((\i. f(--i)) symmetric_sums l) (IMAGE (--) s) <=>
        (f symmetric_sums l) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM] THEN X_GEN_TAC (← q r"n:num") THEN
    SUBGOAL_THEN
     (← q r"{i:int | i IN IMAGE (--) s /\ abs i <= &n} =
      IMAGE (--) {i | i IN s /\ abs i <= &n}")
    SUBST1_TAC THENL
     [REWRITE_TAC [EXTENSION, IN_IMAGE, IN_ELIM_THM] THEN
      MESON_TAC [INT_ABS_NEG],
      ALL_TAC] THEN
    W (MP_TAC o PART_MATCH (lhand o rand) VSUM_IMAGE o lhand o snd) THEN
    SIMP_TAC [INT_EQ_NEG2, FINITE_INT_ABS_LE_RESTRICT] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC [o_DEF, INT_NEG_NEG, ETA_AX])

  let SYMMETRIC_SUMS_REFLECT_UNIV ← prove
   r"!f:int->real^N l.
        ((\i. f(--i)) symmetric_sums l) (:int) <=>
        (f symmetric_sums l) (:int)"
   (REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [← GSYM SYMMETRIC_SUMS_REFLECT] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
    REWRITE_TAC [IN_UNIV] THEN MESON_TAC [INT_NEG_NEG])

  let FAMILY_SUMS_IMP_SYMMETRIC_SUMS ← prove
   r"!s f:int->real^N l. (f family_sums l) s ==> (f symmetric_sums l) s"
   (REPEAT GEN_TAC THEN
    REWRITE_TAC [family_sums, symmetric_sums, LIM_SEQUENTIALLY] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"e:real") THEN
    ASM_CASES_TAC (← q r"&0 < e") THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:int->bool") STRIP_ASSUME_TAC) THEN
    FIRST_ASSUM (X_CHOOSE_TAC (← q r"N:num") o MATCH_MP FINITE_INT_BOUNDED) THEN
    EXISTS_TAC (← q r"N:num") THEN X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC [FINITE_INT_ABS_LE_RESTRICT, SUBSET, IN_ELIM_THM] THEN
    CONJ_TAC THENL [ALL_TAC, SIMP_TAC []] THEN
    X_GEN_TAC (← q r"i:int") THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS (← q r"&N:int") THEN
    ASM_SIMP_TAC [INT_OF_NUM_LE])

  let FAMILY_SUM_SYMMETRIC_SUM ← prove
   r"!s f:int->real^N.
        family_summable s f ==> symmetric_sum s f = family_sum s f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC SYMMETRIC_SUM_UNIQUE THEN
    MATCH_MP_TAC FAMILY_SUMS_IMP_SYMMETRIC_SUMS THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  let FAMILY_SUMS_SYMMETRIC_SUMS_EQ ← prove
   r"!s f:int->real^N l.
        family_summable s f
        ==> ((f family_sums l) s <=> (f symmetric_sums l) s)"
   (REPEAT STRIP_TAC THEN EQ_TAC THEN
    REWRITE_TAC [FAMILY_SUMS_IMP_SYMMETRIC_SUMS] THEN DISCH_TAC THEN
    SUBGOAL_THEN (← q r"l:real^N = family_sum s (f:int->real^N)") SUBST1_TAC THENL
     [MATCH_MP_TAC SYMMETRIC_SUMS_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [← q r"s:int->bool", ← q r"f:int->real^N"] THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC FAMILY_SUMS_IMP_SYMMETRIC_SUMS THEN
      ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM],
      ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM]])

  let SYMMETRIC_SUMS_FINITE ← prove
   r"!s f:int->real^N. FINITE s ==> (f symmetric_sums vsum s f) s"
   (SIMP_TAC [FAMILY_SUMS_IMP_SYMMETRIC_SUMS, FAMILY_SUMS_FINITE])

  let VSUM_INT_ABS_LE ← prove
   r"!f:int->real^N n.
        vsum {i | abs i <= &n} f =
        vsum (0..n) (\k. if k = 0 then f(&0) else f(&k) + f(--(&k)))"
   (GEN_TAC THEN INDUCT_TAC THENL
     [REWRITE_TAC [VSUM_CLAUSES_NUMSEG, SING_GSPEC, VSUM_SING,
                   ← INT_ARITH (← q r"abs i <= &0 <=> i:int = &0")],
      REWRITE_TAC [VSUM_CLAUSES_NUMSEG, LE_0, NOT_SUC] THEN
      FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN
      SUBGOAL_THEN
       (← q r"{i:int | abs i <= &(SUC n)} =
        &(SUC n) INSERT (--(&(SUC n))) INSERT {i | abs i <= &n}")
      SUBST1_TAC THENL
       [REWRITE_TAC [EXTENSION, IN_INSERT, IN_ELIM_THM,
                     ← GSYM INT_OF_NUM_SUC] THEN
        INT_ARITH_TAC,
        ALL_TAC] THEN
      SIMP_TAC [VSUM_CLAUSES, FINITE_INSERT, FINITE_INT_ABS_LE] THEN
      REWRITE_TAC [IN_INSERT, IN_ELIM_THM, ← GSYM INT_OF_NUM_SUC] THEN
      MP_TAC (← SPEC (← q r"n:num") INT_POS) THEN
      SIMP_TAC [← INT_ARITH
       (← q r"&0 <= n ==> ~(n + &1:int = --(n + &1) \/ abs(n + &1) <= n) /\
                    ~(abs(--(n + &1)) <= n)")] THEN
      DISCH_THEN (K ALL_TAC) THEN REWRITE_TAC [VECTOR_ADD_AC]])

  let SYMMETRIC_SUMS_SERIES ← prove
   r"!f:int->real^N l.
        (f symmetric_sums l) (:int) <=>
        ((\k. if k = 0 then f(&0) else f(&k) + f(--(&k))) sums l) (from 0)"
   (REWRITE_TAC [symmetric_sums, sums, FROM_INTER_NUMSEG, IN_UNIV,
                 VSUM_INT_ABS_LE])

  let SYMMETRIC_SUMS_SERIES_ALT ← prove
   r"!f:int->real^N l.
        (f symmetric_sums l) (:int) <=>
        ((\k. f(&k) + f(--(&k))) sums (l - f(&0))) (from 1)"
   (REPEAT GEN_TAC THEN
    REWRITE_TAC [SYMMETRIC_SUMS_SERIES, sums, FROM_INTER_NUMSEG] THEN
    SIMP_TAC [VSUM_CLAUSES_LEFT, LE_0] THEN
    SUBGOAL_THEN
     (← q r"!n. vsum (0 + 1..n)
               (\k. if k = 0 then (f:int->real^N)(&0) else f(&k) + f(--(&k))) =
          vsum (1..n) (\k. f(&k) + f(--(&k)))")
     (fun th => REWRITE_TAC [th])
    THENL
     [GEN_TAC THEN REWRITE_TAC [ADD_CLAUSES] THEN MATCH_MP_TAC VSUM_EQ THEN
      REWRITE_TAC [IN_NUMSEG] THEN
      SIMP_TAC [← ARITH_RULE (← q r"1 <= k /\ k <= n ==> ~(k = 0)")],
      GEN_REWRITE_TAC BINOP_CONV [LIM_NULL] THEN
      REWRITE_TAC [← VECTOR_ARITH (← q r"(a + s) - l:real^N = s - (l - a)")]])

  let SYMMETRIC_SUMS_TELESCOPE ← prove
   r"!f:int->real^N l.
        ((\i. f i - f(i + &1)) symmetric_sums l) (:int) <=>
        ((\n. f(--(&n)) - f(&n + &1)) --> l) sequentially"
   (REPEAT GEN_TAC THEN REWRITE_TAC [symmetric_sums, IN_UNIV] THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC [FUN_EQ_THM, VSUM_INT_ABS_LE] THEN
    INDUCT_TAC THEN
    ASM_REWRITE_TAC [VSUM_CLAUSES_NUMSEG, LE_0, NOT_SUC, INT_NEG_0] THEN
    REWRITE_TAC [← GSYM INT_OF_NUM_SUC,
                 ← INT_ARITH (← q r"--(x + &1) + &1:int = --x")] THEN
    CONV_TAC (fun t => VECTOR_ARITH t))

  let SERIES_IMP_SYMMETRIC_SUMS ← prove
   r"!f:int->real^N a b.
        ((\n. f(&n)) sums a) (from 0) /\ ((\n. f(--(&n))) sums b) (from 1)
        ==> (f symmetric_sums (a + b)) (:int)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [SYMMETRIC_SUMS_SERIES_ALT] THEN
    REWRITE_TAC [← VECTOR_ARITH (← q r"(a + b) - c:real^N = (a - c) + b")] THEN
    MATCH_MP_TAC SERIES_ADD THEN ASM_REWRITE_TAC [] THEN
    MP_TAC (← ISPECL [← q r"\n. (f:int->real^N)(&n)", ← q r"a:real^N", ← q r"0", ← q r"1"]
      SUMS_OFFSET) THEN
    ASM_REWRITE_TAC [ARITH, VSUM_SING_NUMSEG])

  -- @@RETURN BEGIN
  pure { FAMILY_SUMS_SERIES, FAMILY_SUMMABLE_SERIES, FAMILY_SUMMABLE_COMPARISON_SERIES,
         FAMILY_SUMS_SERIES_EQ, FAMILY_SUM_INFSUM, FAMILY_SUMMABLE_INT, FAMILY_SUM_INT,
         FAMILY_SUMS_INT, FAMILY_SUMS_INT_SERIES, symmetric_sums, symmetric_sum,
         symmetric_summable, FINITE_INT_ABS_LE, FINITE_INT_ABS_LE_RESTRICT,
         FINITE_INT_BOUNDED, SYMMETRIC_SUMS_UNIQUE, SYMMETRIC_SUM_UNIQUE,
         SYMMETRIC_SUMS_SUMMABLE, SYMMETRIC_SUMS_SYMMETRIC_SUM, SYMMETRIC_SUMS_EQ,
         SYMMETRIC_SUMS_RESTRICT, SYMMETRIC_SUMS_0, SYMMETRIC_SUMS_LINEAR,
         SYMMETRIC_SUMS_ADD, SYMMETRIC_SUMS_SUB, SYMMETRIC_SUMS_NEG, SYMMETRIC_SUMS_CMUL,
         SYMMETRIC_SUMS_COMPLEX_LMUL, SYMMETRIC_SUMS_COMPLEX_RMUL,
         SYMMETRIC_SUMS_COMPLEX_DIV, SYMMETRIC_SUMS_REFLECT, SYMMETRIC_SUMS_REFLECT_UNIV,
         FAMILY_SUMS_IMP_SYMMETRIC_SUMS, FAMILY_SUM_SYMMETRIC_SUM,
         FAMILY_SUMS_SYMMETRIC_SUMS_EQ, SYMMETRIC_SUMS_FINITE, VSUM_INT_ABS_LE,
         SYMMETRIC_SUMS_SERIES, SYMMETRIC_SUMS_SERIES_ALT, SYMMETRIC_SUMS_TELESCOPE,
         SERIES_IMP_SYMMETRIC_SUMS }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- More on sums over the integers; products of families of complex numbers  -/
/- over arbitrary index sets: definitions, uniqueness, finite index sets,    -/
/- congruence, the constant family 1, a zero factor.                         -/
/- (family_sums.ml 2248-2723)                                                -/
/- ------------------------------------------------------------------------- -/

structure FSG where
  -- @@FIELDS
  SYMMETRIC_SUMS_ODD : thm
  FAMILY_SUMS_REFLECT : thm
  FAMILY_SUMS_REFLECT_UNIV : thm
  FAMILY_SUMS_FST_SYMMETRIC_SUMS : thm
  FAMILY_SUMS_SND_SYMMETRIC_SUMS : thm
  family_products : thm
  family_product : thm
  family_multipliable : thm
  FAMILY_PRODUCTS_UNIQUE : thm
  FAMILY_PRODUCT_UNIQUE : thm
  FAMILY_PRODUCTS_MULTIPLIABLE : thm
  FAMILY_PRODUCTS_FAMILY_PRODUCT : thm
  FAMILY_PRODUCTS_FINITE : thm
  FAMILY_PRODUCTS_FINITE_EQ : thm
  FAMILY_PRODUCT_FINITE : thm
  FAMILY_MULTIPLIABLE_FINITE : thm
  FAMILY_PRODUCTS_EQ : thm
  FAMILY_PRODUCTS_IFF : thm
  FAMILY_PRODUCT_EQ : thm
  FAMILY_MULTIPLIABLE_IFF : thm
  FAMILY_MULTIPLIABLE_EQ : thm
  FAMILY_PRODUCTS_1 : thm
  FAMILY_PRODUCT_1 : thm
  FAMILY_MULTIPLIABLE_1 : thm
  FAMILY_PRODUCTS_ZERO_FACTOR : thm
  FAMILY_PRODUCTS_MUL : thm
  FAMILY_MULTIPLIABLE_MUL : thm
  FAMILY_PRODUCT_MUL : thm
  FAMILY_PRODUCTS_CEXP : thm
  FAMILY_MULTIPLIABLE_CEXP : thm
  FAMILY_PRODUCT_CEXP : thm
  FAMILY_MULTIPLIABLE_CAUCHY : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSG [HolBase] (D : FamilySumsDeps) (BFSA : FSA) (BFSD : FSD) (BFSE : FSE) (BFSF : FSF) :
    ExceptT String IO FSG := do
  -- @@SCOPE BEGIN
  let { FAMILY_SUM_UNIQUE, family_summable, family_sums, FAMILY_SUMS_EQ,
        FAMILY_SUMS_FAMILY_SUM, FAMILY_SUMS_SUMMABLE, .. } := BFSA
  let { FAMILY_SUMS_REINDEX, .. } := BFSD
  let { FAMILY_SUMMABLE_COLUMN, FAMILY_SUMMABLE_ROW, FAMILY_SUMS_FST, FAMILY_SUMS_SND,
        .. } := BFSE
  let { FAMILY_SUMS_SYMMETRIC_SUMS_EQ, SYMMETRIC_SUMS_RESTRICT, SYMMETRIC_SUMS_SERIES,
        .. } := BFSF
  let { INT_EQ_NEG2, INT_NEG_NEG, .. } := D.qsession
  let { SERIES_0, .. } := D.qtopology
  let { CEXP_VSUM, CONTINUOUS_AT_CEXP, .. } := D.ra.tsa
  let { COMPLEX_RING, .. } := D.ra.ts.cn.cxd
  let { COMPLEX_NORM_MUL, .. } := D.ra.ts.cn.cxf
  let { CPRODUCT_1, CPRODUCT_EQ, CPRODUCT_EQ_0, CPRODUCT_MUL, .. } := D.ra.ts.cn.cxk
  let { SUMS_EQ, .. } := D.ra.ts.cn.ms.qtopology2
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_REAL_ARITH_TAC, MESON_TAC,
        new_definition, NORM_ARITH, parse_as_infix, REAL_ARITH, REAL_FIELD, SELECT_CONV,
        SET_TAC, VECTOR_ARITH, .. } := D.ra.ts.cn.cx.cvx
  let { INT_NEG_0, .. } := D.ra.ts.cn.cx.cpx
  let { EMPTY_SUBSET, ETA_AX, FINITE_EMPTY, FINITE_SING, FINITE_UNION, FORALL_AND_THM,
        .. } := D.ra.ts.cn.cx.cvx.core1
  let { GE, IMP_CONJ, .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_UNIV, LEFT_IMP_EXISTS_THM, MONO_EXISTS, REAL_ARCH_INV,
        .. } := D.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_INV2, REAL_LE_LMUL, REAL_LE_MUL2, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LE_TRANS, REAL_LET_TRANS, REAL_LT_01, REAL_LT_DIV, REAL_LT_IMP_LE,
        REAL_LT_INV_EQ, REAL_LT_MIN, REAL_MIN_LE, .. } := D.ra.ts.cn.cx.cvx.core4
  let { REAL_OF_NUM_ADD, REAL_OF_NUM_LE, REAL_OF_NUM_LT, SING_SUBSET, SKOLEM_THM,
        SUBSET_REFL, SUBSET_UNION, .. } := D.ra.ts.cn.cx.cvx.core5
  let { o_DEF, SURJECTIVE_IMAGE_EQ, UNION_SUBSET, .. } := D.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.ra.ts.cn.cx.cvx.misc
  let { DIST_EQ_0, DIST_POS_LE, DIST_REFL, .. } := D.ra.ts.cn.cx.cvx.vec1
  let { NORM_POS_LE, NORM_TRIANGLE, .. } := D.ra.ts.cn.cx.cvx.vec3
  let { dist, .. } := D.ra.ts.cn.cx.cvx.vec4
  let { LIM_SEQUENTIALLY, .. } := D.ra.ts.cn.cx.cvx.top4
  let { continuous_at, .. } := D.ra.ts.cn.cx.cvx.top5
  let { CONVERGENT_EQ_CAUCHY, .. } := D.ra.ts.cn.ms.ig.dv.qtopology1
  let { cauchy, .. } := D.ra.ts.cn.ms.ig.dv.qtopology2
  let { REAL_LT_TRANS, .. } := D.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  -- More on sums over the integers: an odd family has the symmetric sum 0,
  -- sums of families over the integers are invariant under i |-> -i, and the
  -- inner sums of a summable family over pairs of integers can be taken in
  -- symmetric order.

  let SYMMETRIC_SUMS_ODD ← prove
   r"!s f:int->real^N.
        (!i. i IN s ==> --i IN s /\ f(--i) = --(f i))
        ==> (f symmetric_sums vec 0) s"
   (REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC [← GSYM SYMMETRIC_SUMS_RESTRICT] THEN
    REWRITE_TAC [SYMMETRIC_SUMS_SERIES] THEN
    MATCH_MP_TAC SUMS_EQ THEN EXISTS_TAC (← q r"\k:num. vec 0:real^N") THEN
    REWRITE_TAC [SERIES_0] THEN X_GEN_TAC (← q r"k:num") THEN
    DISCH_THEN (K ALL_TAC) THEN
    ASM_CASES_TAC (← q r"k = 0") THEN ASM_REWRITE_TAC [] THENL
     [COND_CASES_TAC THEN REWRITE_TAC [] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"&0:int")) THEN
      ASM_REWRITE_TAC [INT_NEG_0] THEN CONV_TAC (fun t => VECTOR_ARITH t),
      FIRST_ASSUM (MP_TAC o SPEC (← q r"&k:int")) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"--(&k):int")) THEN
      REWRITE_TAC [INT_NEG_NEG] THEN
      ASM_CASES_TAC (← q r"(&k:int) IN s") THEN ASM_CASES_TAC (← q r"--(&k:int) IN s") THEN
      ASM_REWRITE_TAC [] THEN CONV_TAC (fun t => VECTOR_ARITH t)])

  let FAMILY_SUMS_REFLECT ← prove
   r"!s f:int->real^N l.
        ((\i. f(--i)) family_sums l) (IMAGE (--) s) <=> (f family_sums l) s"
   (REPEAT GEN_TAC THEN
    MP_TAC (← ISPECL
     [← q r"(--):int->int", ← q r"s:int->bool", ← q r"\i:int. (f:int->real^N)(--i)",
      ← q r"l:real^N"] FAMILY_SUMS_REINDEX) THEN
    REWRITE_TAC [INT_EQ_NEG2, o_DEF, INT_NEG_NEG, ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC [])

  let FAMILY_SUMS_REFLECT_UNIV ← prove
   r"!f:int->real^N l.
        ((\i. f(--i)) family_sums l) (:int) <=> (f family_sums l) (:int)"
   (REPEAT GEN_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [← GSYM FAMILY_SUMS_REFLECT] THEN
    AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC SURJECTIVE_IMAGE_EQ THEN
    REWRITE_TAC [IN_UNIV] THEN MESON_TAC [INT_NEG_NEG])

  let FAMILY_SUMS_FST_SYMMETRIC_SUMS ← prove
   r"!s f:A#int->real^N g l.
        (f family_sums l) (s CROSS (:int)) /\
        (!i. i IN s ==> ((\j. f(i,j)) symmetric_sums g i) (:int))
        ==> (g family_sums l) s"
   (REPEAT STRIP_TAC THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
    FIRST_X_ASSUM (SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
    FIRST_ASSUM (MP_TAC o MATCH_MP FAMILY_SUMS_FST) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] FAMILY_SUMS_EQ) THEN
    X_GEN_TAC (← q r"i:A") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"(:int)", ← q r"f:A#int->real^N", ← q r"i:A"]
      FAMILY_SUMMABLE_ROW) THEN
    ASM_SIMP_TAC [FAMILY_SUMS_SYMMETRIC_SUMS_EQ])

  let FAMILY_SUMS_SND_SYMMETRIC_SUMS ← prove
   r"!t f:int#B->real^N g l.
        (f family_sums l) ((:int) CROSS t) /\
        (!j. j IN t ==> ((\i. f(i,j)) symmetric_sums g j) (:int))
        ==> (g family_sums l) t"
   (REPEAT STRIP_TAC THEN
    FIRST_ASSUM (ASSUME_TAC o MATCH_MP FAMILY_SUMS_SUMMABLE) THEN
    FIRST_X_ASSUM (SUBST1_TAC o SYM o MATCH_MP FAMILY_SUM_UNIQUE) THEN
    FIRST_ASSUM (MP_TAC o MATCH_MP FAMILY_SUMS_SND) THEN
    MATCH_MP_TAC (← REWRITE_RULE [IMP_CONJ] FAMILY_SUMS_EQ) THEN
    X_GEN_TAC (← q r"j:B") THEN DISCH_TAC THEN REWRITE_TAC [] THEN
    MATCH_MP_TAC FAMILY_SUM_UNIQUE THEN
    MP_TAC (← ISPECL [← q r"(:int)", ← q r"t:B->bool", ← q r"f:int#B->real^N", ← q r"j:B"]
      FAMILY_SUMMABLE_COLUMN) THEN
    ASM_SIMP_TAC [FAMILY_SUMS_SYMMETRIC_SUMS_EQ])

  -- Products of families of complex numbers over arbitrary index sets
  -- (unordered products): (f family_products z) s, family_product s f and
  -- family_multipliable s f, the multiplicative analogues of family_sums,
  -- family_sum and family_summable (see family_sums.ml for the full comment).

  -- The definitions.

  parse_as_infix ("family_products", (12, "right"))

  let family_products ← new_definition
   r"((f:A->complex) family_products z) s <=>
        !e. &0 < e
            ==> ?t. FINITE t /\ t SUBSET s /\
                    !u. FINITE u /\ t SUBSET u /\ u SUBSET s
                        ==> dist(cproduct u f,z) < e"

  let family_product ← new_definition
   r"family_product s (f:A->complex) = @z. (f family_products z) s"

  let family_multipliable ← new_definition
   r"family_multipliable s (f:A->complex) <=> ?z. (f family_products z) s"

  -- Uniqueness of the limit, and the relation between the three notions.

  let FAMILY_PRODUCTS_UNIQUE ← prove
   r"!s (f:A->complex) z z'.
        (f family_products z) s /\ (f family_products z') s ==> z = z'"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_products] THEN STRIP_TAC THEN
    REWRITE_TAC [← GSYM DIST_EQ_0] THEN
    MATCH_MP_TAC (← REAL_ARITH (← q r"&0 <= x /\ ~(&0 < x) ==> x = &0")) THEN
    REWRITE_TAC [DIST_POS_LE] THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"dist(z:complex,z') / &2")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"dist(z:complex,z') / &2")) THEN
    ASM_REWRITE_TAC [REAL_HALF] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t1:A->bool") STRIP_ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t2:A->bool") STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t1 UNION t2:A->bool")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t1 UNION t2:A->bool")) THEN
    ASM_REWRITE_TAC [FINITE_UNION, UNION_SUBSET, SUBSET_UNION] THEN
    CONV_TAC (fun t => NORM_ARITH t))

  let FAMILY_PRODUCT_UNIQUE ← prove
   r"!s (f:A->complex) z.
        (f family_products z) s ==> family_product s f = z"
   (REWRITE_TAC [family_product] THEN MESON_TAC [FAMILY_PRODUCTS_UNIQUE])

  let FAMILY_PRODUCTS_MULTIPLIABLE ← prove
   r"!s (f:A->complex) z.
        (f family_products z) s ==> family_multipliable s f"
   (REWRITE_TAC [family_multipliable] THEN MESON_TAC [])

  let FAMILY_PRODUCTS_FAMILY_PRODUCT ← prove
   r"!s (f:A->complex).
        (f family_products (family_product s f)) s <=>
        family_multipliable s f"
   (REWRITE_TAC [family_product, family_multipliable] THEN
    CONV_TAC (ONCE_DEPTH_CONV SELECT_CONV) THEN REWRITE_TAC [])

  -- Finite index sets, congruence, the constant family 1, a family with a
  -- zero factor.

  let FAMILY_PRODUCTS_FINITE ← prove
   r"!s (f:A->complex). FINITE s ==> (f family_products cproduct s f) s"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_products] THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    EXISTS_TAC (← q r"s:A->bool") THEN ASM_REWRITE_TAC [SUBSET_REFL] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"u:A->bool = s") SUBST1_TAC THENL
     [ASM SET_TAC [], ASM_REWRITE_TAC [DIST_REFL]])

  let FAMILY_PRODUCTS_FINITE_EQ ← prove
   r"!s (f:A->complex) z.
        FINITE s ==> ((f family_products z) s <=> cproduct s f = z)"
   (MESON_TAC [FAMILY_PRODUCTS_FINITE, FAMILY_PRODUCTS_UNIQUE])

  let FAMILY_PRODUCT_FINITE ← prove
   r"!s (f:A->complex). FINITE s ==> family_product s f = cproduct s f"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
    ASM_SIMP_TAC [FAMILY_PRODUCTS_FINITE])

  let FAMILY_MULTIPLIABLE_FINITE ← prove
   r"!s (f:A->complex). FINITE s ==> family_multipliable s f"
   (MESON_TAC [FAMILY_PRODUCTS_FINITE, FAMILY_PRODUCTS_MULTIPLIABLE])

  let FAMILY_PRODUCTS_EQ ← prove
   r"!s (f:A->complex) h z.
        (!x. x IN s ==> f x = h x) /\ (f family_products z) s
        ==> (h family_products z) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_products] THEN STRIP_TAC THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"cproduct u (h:A->complex) = cproduct u f") SUBST1_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN ASM SET_TAC [], ASM_SIMP_TAC []])

  let FAMILY_PRODUCTS_IFF ← prove
   r"!s (f:A->complex) h z.
        (!x. x IN s ==> f x = h x)
        ==> ((f family_products z) s <=> (h family_products z) s)"
   (MESON_TAC [FAMILY_PRODUCTS_EQ])

  let FAMILY_PRODUCT_EQ ← prove
   r"!s (f:A->complex) h.
        (!x. x IN s ==> f x = h x)
        ==> family_product s f = family_product s h"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_product] THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_PRODUCTS_IFF THEN
    ASM_REWRITE_TAC [])

  let FAMILY_MULTIPLIABLE_IFF ← prove
   r"!s (f:A->complex) h.
        (!x. x IN s ==> f x = h x)
        ==> (family_multipliable s f <=> family_multipliable s h)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_multipliable] THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_PRODUCTS_IFF THEN
    ASM_REWRITE_TAC [])

  let FAMILY_MULTIPLIABLE_EQ ← prove
   r"!s (f:A->complex) h.
        (!x. x IN s ==> f x = h x) /\ family_multipliable s f
        ==> family_multipliable s h"
   (MESON_TAC [FAMILY_MULTIPLIABLE_IFF])

  let FAMILY_PRODUCTS_1 ← prove
   r"!s:A->bool. ((\x. Cx(&1)) family_products Cx(&1)) s"
   (REWRITE_TAC [family_products, CPRODUCT_1, DIST_REFL] THEN
    MESON_TAC [FINITE_EMPTY, EMPTY_SUBSET])

  let FAMILY_PRODUCT_1 ← prove
   r"!s:A->bool. family_product s (\x. Cx(&1)) = Cx(&1)"
   (GEN_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
    REWRITE_TAC [FAMILY_PRODUCTS_1])

  let FAMILY_MULTIPLIABLE_1 ← prove
   r"!s:A->bool. family_multipliable s (\x. Cx(&1))"
   (MESON_TAC [FAMILY_PRODUCTS_1, FAMILY_PRODUCTS_MULTIPLIABLE])

  let FAMILY_PRODUCTS_ZERO_FACTOR ← prove
   r"!s (f:A->complex) a.
        a IN s /\ f a = Cx(&0) ==> (f family_products Cx(&0)) s"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_products] THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    EXISTS_TAC (← q r"{a:A}") THEN
    ASM_REWRITE_TAC [FINITE_SING, SING_SUBSET] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"cproduct u (f:A->complex) = Cx(&0)") SUBST1_TAC THENL
     [ASM_SIMP_TAC [CPRODUCT_EQ_0] THEN EXISTS_TAC (← q r"a:A") THEN
      ASM_REWRITE_TAC [],
      ASM_REWRITE_TAC [DIST_REFL]])

  -- The product of two families, and the exponential of a summable family.

  let FAMILY_PRODUCTS_MUL ← prove
   r"!s (f:A->complex) h z1 z2.
        (f family_products z1) s /\ (h family_products z2) s
        ==> ((\x. f x * h x) family_products z1 * z2) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_products] THEN STRIP_TAC THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    ABBREV_TAC (← q r"n = norm(z1:complex) + norm(z2:complex) + &1") THEN
    SUBGOAL_THEN (← q r"&1 <= n") ASSUME_TAC THENL
     [EXPAND_TAC "n" THEN CONV_TAC (fun t => NORM_ARITH t), ALL_TAC] THEN
    ABBREV_TAC (← q r"d = min (&1) (e / (&2 * n))") THEN
    SUBGOAL_THEN (← q r"&0 < d /\ d <= &1 /\ d * n < e") STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "d" THEN
      REWRITE_TAC [REAL_LT_MIN, REAL_MIN_LE, REAL_LT_01, REAL_LE_REFL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC, ALL_TAC] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"e / (&2 * n) * n") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC [REAL_MIN_LE, REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC,
        SUBGOAL_THEN (← q r"e / (&2 * n) * n = e / &2") SUBST1_TAC THENL
         [SUBGOAL_THEN (← q r"~(n = &0)") MP_TAC THENL
           [ASM_REAL_ARITH_TAC, CONV_TAC (fun t => REAL_FIELD t)],
          ASM_REAL_ARITH_TAC]],
      ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"d:real")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"d:real")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t1:A->bool") STRIP_ASSUME_TAC) THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t2:A->bool") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"t1 UNION t2:A->bool") THEN
    ASM_REWRITE_TAC [FINITE_UNION, UNION_SUBSET] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN ASM_SIMP_TAC [CPRODUCT_MUL] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:A->bool")) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:A->bool")) THEN
    ASM_REWRITE_TAC [] THEN
    SPEC_TAC (← q r"cproduct u (h:A->complex)", ← q r"b:complex") THEN GEN_TAC THEN
    SPEC_TAC (← q r"cproduct u (f:A->complex)", ← q r"a:complex") THEN GEN_TAC THEN
    REWRITE_TAC [dist] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     (← q r"a * b - z1 * z2:complex = (a - z1) * b + z1 * (b - z2)")
    SUBST1_TAC THENL [CONV_TAC (fun t => COMPLEX_RING t), ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"d * n:real") THEN
    ASM_REWRITE_TAC [] THEN EXPAND_TAC "n" THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC
     (← q r"norm((a - z1) * b:complex) + norm(z1 * (b - z2):complex)") THEN
    REWRITE_TAC [NORM_TRIANGLE] THEN REWRITE_TAC [COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC (← REAL_ARITH
     (← q r"x <= d * (n2 + &1) /\ y <= n1 * d
      ==> x + y <= d * (n1 + n2 + &1)")) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [NORM_POS_LE] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC [REAL_LT_IMP_LE], ALL_TAC] THEN
      UNDISCH_TAC (← q r"norm(b - z2:complex) < d") THEN
      UNDISCH_TAC (← q r"d <= &1") THEN CONV_TAC (fun t => NORM_ARITH t),
      MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_SIMP_TAC [NORM_POS_LE, REAL_LT_IMP_LE]])

  let FAMILY_MULTIPLIABLE_MUL ← prove
   r"!s (f:A->complex) h.
        family_multipliable s f /\ family_multipliable s h
        ==> family_multipliable s (\x. f x * h x)"
   (REWRITE_TAC [family_multipliable] THEN MESON_TAC [FAMILY_PRODUCTS_MUL])

  let FAMILY_PRODUCT_MUL ← prove
   r"!s (f:A->complex) h.
        family_multipliable s f /\ family_multipliable s h
        ==> family_product s (\x. f x * h x) =
            family_product s f * family_product s h"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_MUL THEN
    ASM_REWRITE_TAC [FAMILY_PRODUCTS_FAMILY_PRODUCT])

  let FAMILY_PRODUCTS_CEXP ← prove
   r"!s (f:A->complex) l.
        (f family_sums l) s ==> ((\x. cexp(f x)) family_products cexp l) s"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_sums, family_products] THEN
    DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    MP_TAC (← SPEC (← q r"l:complex") CONTINUOUS_AT_CEXP) THEN
    REWRITE_TAC [continuous_at] THEN
    DISCH_THEN (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"d:real") STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"d:real")) THEN ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    ASM_SIMP_TAC [← GSYM CEXP_VSUM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC [])

  let FAMILY_MULTIPLIABLE_CEXP ← prove
   r"!s (f:A->complex).
        family_summable s f ==> family_multipliable s (\x. cexp(f x))"
   (REWRITE_TAC [family_summable, family_multipliable] THEN
    MESON_TAC [FAMILY_PRODUCTS_CEXP])

  let FAMILY_PRODUCT_CEXP ← prove
   r"!s (f:A->complex).
        family_summable s f
        ==> family_product s (\x. cexp(f x)) = cexp(family_sum s f)"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_CEXP THEN
    ASM_REWRITE_TAC [FAMILY_SUMS_FAMILY_SUM])

  -- The Cauchy criterion: the partial products over the finite sets between
  -- a finite set t and s stay close to the product over t.

  let FAMILY_MULTIPLIABLE_CAUCHY ← (do
    let lemma ← prove
     r"!e. &0 < e ==> ?N. !n. N <= n ==> inv(&n + &1) < e"
     (GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [REAL_ARCH_INV] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN STRIP_TAC THEN
      X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"inv(&N)") THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      REWRITE_TAC [REAL_OF_NUM_ADD, REAL_OF_NUM_LT, REAL_OF_NUM_LE] THEN
      ASM_ARITH_TAC)
    prove
     r"!s (f:A->complex).
          family_multipliable s f <=>
          !e. &0 < e
              ==> ?t. FINITE t /\ t SUBSET s /\
                      !u. FINITE u /\ t SUBSET u /\ u SUBSET s
                          ==> dist(cproduct u f,cproduct t f) < e"
     (REPEAT GEN_TAC THEN REWRITE_TAC [family_multipliable] THEN EQ_TAC THENL
       [REWRITE_TAC [family_products] THEN
        DISCH_THEN (X_CHOOSE_TAC (← q r"z:complex")) THEN
        X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN
        ASM_REWRITE_TAC [REAL_HALF] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
        STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
        X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
        FIRST_X_ASSUM (fun th => tactic_of do
          pure (MP_TAC (← SPEC (← q r"u:A->bool") th) THEN
                MP_TAC (← SPEC (← q r"t:A->bool") th))) THEN
        ASM_REWRITE_TAC [SUBSET_REFL] THEN
        CONV_TAC (fun t => NORM_ARITH t),
        ALL_TAC] THEN
      DISCH_THEN (fun th => tactic_of do
        pure (MP_TAC (← GEN (← q r"n:num") (← SPEC (← q r"inv(&n + &1)") th)))) THEN
      REWRITE_TAC [REAL_LT_INV_EQ, ← REAL_ARITH (← q r"&0 < &n + &1")] THEN
      REWRITE_TAC [SKOLEM_THM, LEFT_IMP_EXISTS_THM, FORALL_AND_THM] THEN
      X_GEN_TAC (← q r"t:num->A->bool") THEN STRIP_TAC THEN
      SUBGOAL_THEN
       (← q r"?z. ((\n. cproduct ((t:num->A->bool) n) (f:A->complex)) --> z)
            sequentially")
      MP_TAC THENL
       [REWRITE_TAC [CONVERGENT_EQ_CAUCHY, cauchy] THEN
        X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        MP_TAC (← SPEC (← q r"e / &2") lemma) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"N:num") THEN DISCH_TAC THEN
        MAP_EVERY X_GEN_TAC [← q r"m:num", ← q r"n:num"] THEN REWRITE_TAC [GE] THEN
        STRIP_TAC THEN
        MATCH_MP_TAC (← NORM_ARITH
         (← q r"!x y z:complex.
            dist(z,x) < e / &2 /\ dist(z,y) < e / &2 ==> dist(x,y) < e")) THEN
        EXISTS_TAC (← q r"cproduct ((t:num->A->bool) m UNION t n) (f:A->complex)") THEN
        CONJ_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THENL
         [EXISTS_TAC (← q r"inv(&m + &1)"), EXISTS_TAC (← q r"inv(&n + &1)")] THEN
        ASM_SIMP_TAC [] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC [FINITE_UNION, UNION_SUBSET, SUBSET_UNION],
        ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"z:complex") THEN
      REWRITE_TAC [LIM_SEQUENTIALLY, family_products] THEN DISCH_TAC THEN
      X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e / &2")) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"N1:num")) THEN
      MP_TAC (← SPEC (← q r"e / &2") lemma) THEN ASM_REWRITE_TAC [REAL_HALF] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"N2:num")) THEN
      EXISTS_TAC (← q r"(t:num->A->bool) (N1 + N2)") THEN ASM_REWRITE_TAC [] THEN
      X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
      MATCH_MP_TAC (← NORM_ARITH
       (← q r"!x y l:complex.
            dist(x,y) < e / &2 /\ dist(y,l) < e / &2 ==> dist(x,l) < e")) THEN
      EXISTS_TAC (← q r"cproduct ((t:num->A->bool) (N1 + N2)) (f:A->complex)") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC (← q r"inv(&(N1 + N2) + &1)") THEN
        ASM_SIMP_TAC [← ARITH_RULE (← q r"(N2:num) <= N1 + N2")],
        FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]))

  -- @@RETURN BEGIN
  pure { SYMMETRIC_SUMS_ODD, FAMILY_SUMS_REFLECT, FAMILY_SUMS_REFLECT_UNIV,
         FAMILY_SUMS_FST_SYMMETRIC_SUMS, FAMILY_SUMS_SND_SYMMETRIC_SUMS, family_products,
         family_product, family_multipliable, FAMILY_PRODUCTS_UNIQUE,
         FAMILY_PRODUCT_UNIQUE, FAMILY_PRODUCTS_MULTIPLIABLE,
         FAMILY_PRODUCTS_FAMILY_PRODUCT, FAMILY_PRODUCTS_FINITE, FAMILY_PRODUCTS_FINITE_EQ,
         FAMILY_PRODUCT_FINITE, FAMILY_MULTIPLIABLE_FINITE, FAMILY_PRODUCTS_EQ,
         FAMILY_PRODUCTS_IFF, FAMILY_PRODUCT_EQ, FAMILY_MULTIPLIABLE_IFF,
         FAMILY_MULTIPLIABLE_EQ, FAMILY_PRODUCTS_1, FAMILY_PRODUCT_1,
         FAMILY_MULTIPLIABLE_1, FAMILY_PRODUCTS_ZERO_FACTOR, FAMILY_PRODUCTS_MUL,
         FAMILY_MULTIPLIABLE_MUL, FAMILY_PRODUCT_MUL, FAMILY_PRODUCTS_CEXP,
         FAMILY_MULTIPLIABLE_CEXP, FAMILY_PRODUCT_CEXP, FAMILY_MULTIPLIABLE_CAUCHY }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Products: absolute convergence; reindexing along an injective map.        -/
/- (family_sums.ml 2725-3007)                                                -/
/- ------------------------------------------------------------------------- -/

structure FSH where
  -- @@FIELDS
  FAMILY_PRODUCTS_ABSCONV : thm
  FAMILY_MULTIPLIABLE_ABSCONV : thm
  FAMILY_PRODUCTS_REINDEX : thm
  FAMILY_PRODUCT_REINDEX : thm
  FAMILY_MULTIPLIABLE_REINDEX : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSH [HolBase] (D : FamilySumsDeps) (BFSC : FSC) (BFSG : FSG) :
    ExceptT String IO FSH := do
  -- @@SCOPE BEGIN
  let { FAMILY_SUMMABLE_BOUNDED, FAMILY_SUMMABLE_CAUCHY, FAMILY_SUMMABLE_NORM, .. } := BFSC
  let { family_multipliable, FAMILY_MULTIPLIABLE_CAUCHY, family_product, family_products,
        FAMILY_PRODUCTS_UNIQUE, FAMILY_PRODUCTS_ZERO_FACTOR, .. } := BFSG
  let { FINITE_IMAGE_INJ_GENERAL, .. } := D.qsession
  let { REAL_EXP_0, REAL_EXP_ADD, REAL_EXP_BOUND_LEMMA, REAL_EXP_LE_X, REAL_EXP_MONO_LE,
        REAL_EXP_NZ, REAL_EXP_POS_LE, REAL_EXP_POS_LT, .. } := D.ra.tsb
  let { COMPLEX_SUB_REFL, COMPLEX_SUB_RZERO, .. } := D.ra.ts.cn.cxb
  let { COMPLEX_NORM_CX, .. } := D.ra.ts.cn.cxc
  let { COMPLEX_RING, .. } := D.ra.ts.cn.cxd
  let { COMPLEX_NORM_0, COMPLEX_NORM_MUL, COMPLEX_NORM_NZ, .. } := D.ra.ts.cn.cxf
  let { CPRODUCT_CLAUSES, CPRODUCT_EQ_0, CPRODUCT_IMAGE, CPRODUCT_UNION,
        .. } := D.ra.ts.cn.cxk
  let { ASM_REAL_ARITH_TAC, MESON, REAL_ARITH, REAL_ARITH_TAC, REAL_FIELD,
        REAL_RAT_REDUCE_CONV, SET_RULE, SET_TAC, .. } := D.ra.ts.cn.cx.cvx
  let { CONTRAPOS_THM, ETA_AX, FINITE_DIFF, FINITE_IMAGE, FINITE_INDUCT_STRONG,
        FINITE_UNION, .. } := D.ra.ts.cn.cx.cvx.core1
  let { IMAGE_SUBSET, .. } := D.ra.ts.cn.cx.cvx.core2
  let { MONO_EXISTS, MONO_FORALL, NOT_EXISTS_THM, REAL_ABS_NUM,
        .. } := D.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_ADD2, REAL_LE_LMUL, REAL_LE_MUL2, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LE_TRANS, REAL_LET_TRANS, REAL_LT_DIV, REAL_LT_MIN, REAL_LT_MUL,
        .. } := D.ra.ts.cn.cx.cvx.core4
  let { REAL_NOT_LT, REAL_SUB_REFL, SUBSET_UNION, .. } := D.ra.ts.cn.cx.cvx.core5
  let { o_DEF, SUM_CLAUSES, SUM_POS_LE, UNION_SUBSET, .. } := D.ra.ts.cn.cx.cvx.core6
  let { REAL_HALF, .. } := D.ra.ts.cn.cx.cvx.misc
  let { DROP_VSUM, LIFT_DROP, NORM_1, .. } := D.ra.ts.cn.cx.cvx.vec2
  let { NORM_POS_LE, NORM_SUB, NORM_TRIANGLE, .. } := D.ra.ts.cn.cx.cvx.vec3
  let { dist, .. } := D.ra.ts.cn.cx.cvx.vec4
  let { NORM_TRIANGLE_SUB, .. } := D.ra.ts.cn.ms.ig.dv.qvec
  -- @@SCOPE END

  -- Absolute convergence: if the family of the f x - 1 is summable then the
  -- product exists, and it is 0 only if some factor is 0.

  let FAMILY_PRODUCTS_ABSCONV ← (do
    let lemma1 ← prove
     r"!(f:A->complex) u.
          FINITE u
          ==> norm(cproduct u f - Cx(&1)) <=
              exp(sum u (\x. norm(f x - Cx(&1)))) - &1"
     (GEN_TAC THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
      SIMP_TAC [CPRODUCT_CLAUSES, SUM_CLAUSES] THEN
      REWRITE_TAC [COMPLEX_SUB_REFL, COMPLEX_NORM_0, REAL_EXP_0,
                   REAL_SUB_REFL, REAL_LE_REFL] THEN
      MAP_EVERY X_GEN_TAC [← q r"a:A", ← q r"u:A->bool"] THEN STRIP_TAC THEN
      ABBREV_TAC (← q r"p = cproduct u (f:A->complex)") THEN
      ABBREV_TAC (← q r"q = sum u (\x. norm((f:A->complex) x - Cx(&1)))") THEN
      REWRITE_TAC [REAL_EXP_ADD] THEN
      SUBGOAL_THEN
       (← q r"(f:A->complex) a * p - Cx(&1) =
        (f a - Cx(&1)) * p + (p - Cx(&1))")
      SUBST1_TAC THENL [CONV_TAC (fun t => COMPLEX_RING t), ALL_TAC] THEN
      SUBGOAL_THEN (← q r"norm(p:complex) <= exp q") ASSUME_TAC THENL
       [MP_TAC (← ISPECL [← q r"p - Cx(&1)", ← q r"Cx(&1)"] NORM_TRIANGLE) THEN
        REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NUM,
                     ← COMPLEX_RING (← q r"p - Cx(&1) + Cx(&1) = p")] THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       (← q r"norm((f:A->complex) a - Cx(&1)) * exp q + (exp q - &1)") THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"norm(((f:A->complex) a - Cx(&1)) * p) + norm(p - Cx(&1))") THEN
        REWRITE_TAC [NORM_TRIANGLE] THEN REWRITE_TAC [COMPLEX_NORM_MUL] THEN
        MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [NORM_POS_LE],
        MATCH_MP_TAC (← REAL_ARITH
         (← q r"(&1 + a) * e <= ea * e ==> a * e + (e - &1) <= ea * e - &1")) THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN
        REWRITE_TAC [REAL_EXP_LE_X, REAL_EXP_POS_LE]])
    let lemma2 ← prove
     r"!(f:A->complex) u.
          FINITE u
          ==> norm(cproduct u f) <= exp(sum u (\x. norm(f x - Cx(&1))))"
     (REPEAT STRIP_TAC THEN
      FIRST_ASSUM (MP_TAC o SPEC (← q r"f:A->complex") o MATCH_MP lemma1) THEN
      MP_TAC (← ISPECL [← q r"cproduct u (f:A->complex) - Cx(&1)", ← q r"Cx(&1)"]
        NORM_TRIANGLE) THEN
      REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NUM,
                   ← COMPLEX_RING (← q r"p - Cx(&1) + Cx(&1) = p")] THEN
      REAL_ARITH_TAC)
    let lemma3 ← prove
     r"!s (h:A->real).
          family_summable s (\x. lift(h x))
          ==> !e. &0 < e
                  ==> ?t. FINITE t /\ t SUBSET s /\
                          !u. FINITE u /\ u SUBSET s /\ DISJOINT t u
                              ==> sum u h < e"
     (REPEAT GEN_TAC THEN REWRITE_TAC [FAMILY_SUMMABLE_CAUCHY] THEN
      MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC (← q r"e:real") THEN
      DISCH_THEN (fun th => DISCH_TAC THEN MP_TAC th) THEN
      ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
      X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:A->bool")) THEN
      ASM_SIMP_TAC [NORM_1, DROP_VSUM, o_DEF, LIFT_DROP, ETA_AX] THEN
      REAL_ARITH_TAC)
    prove
     r"!s (f:A->complex).
          family_summable s (\x. f x - Cx(&1))
          ==> ?z. (f family_products z) s /\
                  (z = Cx(&0) <=> ?x. x IN s /\ f x = Cx(&0))"
     (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       (← q r"?b. !t. FINITE t /\ t SUBSET s
                ==> sum t (\x. norm((f:A->complex) x - Cx(&1))) <= b")
      (X_CHOOSE_THEN (← q r"b:real") (LABEL_TAC "bound")) THENL
       [FIRST_ASSUM (MP_TAC o GEN_REWRITE_RULE id [FAMILY_SUMMABLE_BOUNDED]) THEN
        REWRITE_TAC [],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"!e. &0 < e
            ==> ?t. FINITE t /\ t SUBSET s /\
                    !u. FINITE u /\ u SUBSET s /\ DISJOINT t u
                        ==> sum u (\x. norm((f:A->complex) x - Cx(&1))) < e")
      (LABEL_TAC "tail") THENL
       [MATCH_MP_TAC lemma3 THEN ASM_REWRITE_TAC [FAMILY_SUMMABLE_NORM],
        ALL_TAC] THEN
      SUBGOAL_THEN (← q r"family_multipliable s (f:A->complex)") MP_TAC THENL
       [REWRITE_TAC [FAMILY_MULTIPLIABLE_CAUCHY] THEN
        X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
        ABBREV_TAC (← q r"c = e / (&4 * exp b)") THEN
        SUBGOAL_THEN (← q r"&0 < c /\ exp b * &2 * c < e") STRIP_ASSUME_TAC THENL
         [EXPAND_TAC "c" THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC [] THEN
            MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC [REAL_EXP_POS_LT] THEN
            REAL_ARITH_TAC,
            SUBGOAL_THEN (← q r"exp b * &2 * e / (&4 * exp b) = e / &2")
            SUBST1_TAC THENL
             [MP_TAC (← SPEC (← q r"b:real") REAL_EXP_NZ) THEN
              CONV_TAC (fun t => REAL_FIELD t),
              ASM_REAL_ARITH_TAC]],
          ALL_TAC] THEN
        USE_THEN "tail" (MP_TAC o SPEC (← q r"min (inv(&2)) c")) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC [REAL_LT_MIN] THEN CONV_TAC REAL_RAT_REDUCE_CONV,
          ALL_TAC] THEN
        MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t:A->bool") THEN
        STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
        X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
        MP_TAC (← ISPECL [← q r"f:A->complex", ← q r"t:A->bool", ← q r"u DIFF t:A->bool"]
          CPRODUCT_UNION) THEN
        ASM_SIMP_TAC [FINITE_DIFF,
                      ← SET_RULE (← q r"DISJOINT (t:A->bool) (u DIFF t)")] THEN
        SUBGOAL_THEN (← q r"t UNION (u DIFF t):A->bool = u") SUBST1_TAC THENL
         [UNDISCH_TAC (← q r"(t:A->bool) SUBSET u") THEN SET_TAC [],
          DISCH_THEN SUBST1_TAC] THEN
        REWRITE_TAC [dist] THEN
        REWRITE_TAC [← COMPLEX_RING (← q r"p * q - p:complex = p * (q - Cx(&1))")] THEN
        REWRITE_TAC [COMPLEX_NORM_MUL] THEN
        MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC (← q r"exp b * &2 * c") THEN
        ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC [NORM_POS_LE] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_TRANS THEN
          EXISTS_TAC (← q r"exp(sum t (\x. norm((f:A->complex) x - Cx(&1))))") THEN
          ASM_SIMP_TAC [lemma2, REAL_EXP_MONO_LE] THEN
          TRY (REMOVE_THEN "bound" MATCH_MP_TAC THEN ASM_REWRITE_TAC []),
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC
         (← q r"exp(sum (u DIFF t) (\x. norm((f:A->complex) x - Cx(&1)))) - &1") THEN
        ASM_SIMP_TAC [lemma1, FINITE_DIFF] THEN
        SUBGOAL_THEN
         (← q r"&0 <= sum (u DIFF t) (\x. norm((f:A->complex) x - Cx(&1)))")
        MP_TAC THENL
         [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC [NORM_POS_LE], ALL_TAC] THEN
        FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u DIFF t:A->bool")) THEN
        ASM_SIMP_TAC [FINITE_DIFF] THEN
        ANTS_TAC THENL
         [CONJ_TAC THENL
           [UNDISCH_TAC (← q r"(u:A->bool) SUBSET s") THEN SET_TAC [], SET_TAC []],
          ALL_TAC] THEN
        SPEC_TAC (← q r"sum (u DIFF t) (\x. norm((f:A->complex) x - Cx(&1)))",
                  ← q r"r:real") THEN
        GEN_TAC THEN REWRITE_TAC [REAL_LT_MIN] THEN REPEAT STRIP_TAC THEN
        MP_TAC (← SPEC (← q r"r:real") REAL_EXP_BOUND_LEMMA) THEN ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      REWRITE_TAC [family_multipliable] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"z:complex") THEN
      DISCH_THEN (LABEL_TAC "prod") THEN ASM_REWRITE_TAC [] THEN
      EQ_TAC THENL
       [ALL_TAC,
        DISCH_THEN (X_CHOOSE_THEN (← q r"a:A") STRIP_ASSUME_TAC) THEN
        MATCH_MP_TAC FAMILY_PRODUCTS_UNIQUE THEN
        MAP_EVERY EXISTS_TAC [← q r"s:A->bool", ← q r"f:A->complex"] THEN
        ASM_REWRITE_TAC [] THEN
        MATCH_MP_TAC FAMILY_PRODUCTS_ZERO_FACTOR THEN EXISTS_TAC (← q r"a:A") THEN
        ASM_REWRITE_TAC []] THEN
      GEN_REWRITE_TAC I [← GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC [NOT_EXISTS_THM, ← TAUT (← q r"~(p /\ q) <=> p ==> ~q")] THEN
      DISCH_TAC THEN
      USE_THEN "tail" (MP_TAC o SPEC (← q r"inv(&4)")) THEN
      CONV_TAC (LAND_CONV (LAND_CONV REAL_RAT_REDUCE_CONV)) THEN
      REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"t0:A->bool") STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN (← q r"~(cproduct t0 (f:A->complex) = Cx(&0))") ASSUME_TAC THENL
       [ASM_SIMP_TAC [CPRODUCT_EQ_0, NOT_EXISTS_THM] THEN X_GEN_TAC (← q r"x:A") THEN
        REWRITE_TAC [← TAUT (← q r"~(p /\ q) <=> p ==> ~q")] THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC (← q r"(x:A) IN t0") THEN UNDISCH_TAC (← q r"(t0:A->bool) SUBSET s") THEN
        SET_TAC [],
        ALL_TAC] THEN
      ABBREV_TAC (← q r"p0 = cproduct t0 (f:A->complex)") THEN
      USE_THEN "prod" (MP_TAC o SPEC (← q r"norm(p0:complex) / &2") o
        GEN_REWRITE_RULE id [family_products]) THEN
      ASM_REWRITE_TAC [REAL_HALF, COMPLEX_NORM_NZ] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"t1:A->bool") STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t0 UNION t1:A->bool")) THEN
      ASM_REWRITE_TAC [FINITE_UNION, UNION_SUBSET, SUBSET_UNION] THEN
      SUBGOAL_THEN
       (← q r"cproduct (t0 UNION t1) (f:A->complex) = p0 * cproduct (t1 DIFF t0) f")
      SUBST1_TAC THENL
       [EXPAND_TAC "p0" THEN
        SUBGOAL_THEN (← q r"t0 UNION t1:A->bool = t0 UNION (t1 DIFF t0)")
        SUBST1_TAC THENL [SET_TAC [], ALL_TAC] THEN
        MATCH_MP_TAC CPRODUCT_UNION THEN ASM_SIMP_TAC [FINITE_DIFF] THEN
        SET_TAC [],
        ALL_TAC] THEN
      SUBGOAL_THEN
       (← q r"&0 <= sum (t1 DIFF t0) (\x. norm((f:A->complex) x - Cx(&1)))")
      MP_TAC THENL
       [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC [NORM_POS_LE], ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t1 DIFF t0:A->bool")) THEN
      ASM_SIMP_TAC [FINITE_DIFF] THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC (← q r"(t1:A->bool) SUBSET s") THEN SET_TAC [], SET_TAC []],
        ALL_TAC] THEN
      MP_TAC (← ISPECL [← q r"f:A->complex", ← q r"t1 DIFF t0:A->bool"] lemma1) THEN
      ASM_SIMP_TAC [FINITE_DIFF] THEN
      SPEC_TAC (← q r"sum (t1 DIFF t0) (\x. norm((f:A->complex) x - Cx(&1)))",
                ← q r"r:real") THEN
      GEN_TAC THEN
      SPEC_TAC (← q r"cproduct (t1 DIFF t0) (f:A->complex)", ← q r"q:complex") THEN
      GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
      GEN_REWRITE_TAC I [← GSYM CONTRAPOS_THM] THEN REWRITE_TAC [] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC [dist, COMPLEX_SUB_RZERO, COMPLEX_NORM_MUL, REAL_NOT_LT] THEN
      SUBGOAL_THEN (← q r"inv(&2) <= norm(q:complex)") ASSUME_TAC THENL
       [MP_TAC (← ISPECL [← q r"Cx(&1)", ← q r"q:complex"] NORM_TRIANGLE_SUB) THEN
        REWRITE_TAC [COMPLEX_NORM_CX, REAL_ABS_NUM] THEN
        REWRITE_TAC [← ISPECL [← q r"Cx(&1)", ← q r"q:complex"] NORM_SUB] THEN
        MP_TAC (← SPEC (← q r"r:real") REAL_EXP_BOUND_LEMMA) THEN
        ASM_REAL_ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC (← q r"norm(p0:complex) * inv(&2)") THEN
      CONJ_TAC THENL
       [REAL_ARITH_TAC,
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC [NORM_POS_LE]]))

  let FAMILY_MULTIPLIABLE_ABSCONV ← prove
   r"!s (f:A->complex).
        family_summable s (\x. f x - Cx(&1)) ==> family_multipliable s f"
   (REPEAT GEN_TAC THEN
    DISCH_THEN (MP_TAC o MATCH_MP FAMILY_PRODUCTS_ABSCONV) THEN
    REWRITE_TAC [family_multipliable] THEN MATCH_MP_TAC MONO_EXISTS THEN
    SIMP_TAC [])

  -- Reindexing along an injective map, regrouping along a map with finite
  -- fibres, and removal of finitely many nonzero factors.

  let FAMILY_PRODUCTS_REINDEX ← prove
   r"!(p:A->B) s (f:B->complex) z.
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> ((f family_products z) (IMAGE p s) <=>
             ((f o p) family_products z) s)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_products] THEN EQ_TAC THEN
    DISCH_TAC THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THENL
     [DISCH_THEN (X_CHOOSE_THEN (← q r"t:B->bool") STRIP_ASSUME_TAC) THEN
      EXISTS_TAC (← q r"{x | x IN s /\ (p:A->B) x IN t}") THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC [],
        SET_TAC [],
        ALL_TAC] THEN
      X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"IMAGE (p:A->B) u")) THEN
      ASM_SIMP_TAC [FINITE_IMAGE] THEN
      ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
      MATCH_MP_TAC (← MESON []
       (← q r"(a:complex) = b ==> dist(a,l) < e ==> dist(b,l) < e")) THEN
      MATCH_MP_TAC CPRODUCT_IMAGE THEN ASM SET_TAC [],
      DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") STRIP_ASSUME_TAC) THEN
      EXISTS_TAC (← q r"IMAGE (p:A->B) t") THEN
      ASM_SIMP_TAC [FINITE_IMAGE, IMAGE_SUBSET] THEN
      X_GEN_TAC (← q r"v:B->bool") THEN STRIP_TAC THEN
      ABBREV_TAC (← q r"u = {x | x IN s /\ (p:A->B) x IN v}") THEN
      SUBGOAL_THEN
       (← q r"FINITE(u:A->bool) /\ t SUBSET u /\ u SUBSET s /\ IMAGE (p:A->B) u = v")
      STRIP_ASSUME_TAC THENL
       [EXPAND_TAC "u" THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC FINITE_IMAGE_INJ_GENERAL THEN ASM_REWRITE_TAC [],
          ASM SET_TAC [],
          SET_TAC [],
          ASM SET_TAC []],
        ALL_TAC] THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u:A->bool")) THEN ASM_REWRITE_TAC [] THEN
      MATCH_MP_TAC (← MESON []
       (← q r"(a:complex) = b ==> dist(a,l) < e ==> dist(b,l) < e")) THEN
      FIRST_X_ASSUM (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CPRODUCT_IMAGE THEN ASM SET_TAC []])

  let FAMILY_PRODUCT_REINDEX ← prove
   r"!(p:A->B) s (f:B->complex).
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> family_product (IMAGE p s) f = family_product s (f o p)"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_product] THEN AP_TERM_TAC THEN
    ABS_TAC THEN MATCH_MP_TAC FAMILY_PRODUCTS_REINDEX THEN ASM_REWRITE_TAC [])

  let FAMILY_MULTIPLIABLE_REINDEX ← prove
   r"!(p:A->B) s (f:B->complex).
        (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y)
        ==> (family_multipliable (IMAGE p s) f <=>
             family_multipliable s (f o p))"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_multipliable] THEN
    AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC FAMILY_PRODUCTS_REINDEX THEN
    ASM_REWRITE_TAC [])

  -- @@RETURN BEGIN
  pure { FAMILY_PRODUCTS_ABSCONV, FAMILY_MULTIPLIABLE_ABSCONV, FAMILY_PRODUCTS_REINDEX,
         FAMILY_PRODUCT_REINDEX, FAMILY_MULTIPLIABLE_REINDEX }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Products: regrouping along a map with finite fibres, removal of finitely  -/
/- many nonzero factors; real factors >= 1; limits along exhausting sequences-/
/- (family_sums.ml 3008-3262)                                                -/
/- ------------------------------------------------------------------------- -/

structure FSI where
  -- @@FIELDS
  FAMILY_PRODUCTS_FIBRES_FINITE : thm
  FAMILY_PRODUCTS_DIFF_FINITE : thm
  FAMILY_PRODUCTS_POS_SUP : thm
  FAMILY_MULTIPLIABLE_POS : thm
  FAMILY_PRODUCT_POS_SUP : thm
  FAMILY_PRODUCTS_POS_PARTIAL_LE : thm
  FAMILY_PRODUCTS_SEQUENTIALLY : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSI [HolBase] (D : FamilySumsDeps) (BFSG : FSG) :
    ExceptT String IO FSI := do
  -- @@SCOPE BEGIN
  let { family_multipliable, FAMILY_PRODUCT_UNIQUE, family_products,
        FAMILY_PRODUCTS_UNIQUE, .. } := BFSG
  let { LE_ADDR, .. } := D.qsession
  let { CPRODUCT_IMAGE_GEN, .. } := D.qcomplexalgebra
  let { PRODUCT_SUPERSET_LE, .. } := D.qproducts
  let { COMPLEX_NORM_CX, DIST_CX, RE_CX, .. } := D.ra.ts.cn.cxc
  let { COMPLEX_FIELD, .. } := D.ra.ts.cn.cxe
  let { COMPLEX_NORM_DIV, COMPLEX_NORM_NZ, .. } := D.ra.ts.cn.cxf
  let { REAL_CX, .. } := D.ra.ts.cn.cxi
  let { CPRODUCT_CLAUSES, CPRODUCT_EQ, CPRODUCT_EQ_0, CPRODUCT_SUPERSET, CPRODUCT_UNION,
        CX_PRODUCT, .. } := D.ra.ts.cn.cxk
  let { ELEMENT_LE_SUP, .. } := D.ra.ts.cn.ms.qsession
  let { ASM_MESON_TAC, ASM_REAL_ARITH_TAC, MESON, NORM_ARITH, REAL_ARITH, SET_TAC,
        .. } := D.ra.ts.cn.cx.cvx
  let { PRODUCT_CLAUSES, .. } := D.ra.ts.cn.cx.cpx
  let { ADD1, EMPTY_SUBSET, EQ_TRANS, EXTENSION, FINITE_DIFF, FINITE_EMPTY, FINITE_IMAGE,
        FINITE_INDUCT_STRONG, FINITE_UNION, FINITE_UNIONS, FORALL_AND_THM, FORALL_IN_GSPEC,
        .. } := D.ra.ts.cn.cx.cvx.core1
  let { FORALL_IN_IMAGE, INSERT_SUBSET, .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, LE_ADD, MEMBER_NOT_EMPTY, MONO_EXISTS, NOT_FORALL_THM, NOT_IMP,
        .. } := D.ra.ts.cn.cx.cvx.core3
  let { REAL_LE_TRANS, REAL_LT_01, REAL_LT_LDIV_EQ, REAL_LT_MUL,
        .. } := D.ra.ts.cn.cx.cvx.core4
  let { REAL_NOT_LE, SUBSET, SUBSET_REFL, SUBSET_UNION, .. } := D.ra.ts.cn.cx.cvx.core5
  let { SUP, UNION_SUBSET, UNIONS_IMAGE, .. } := D.ra.ts.cn.cx.cvx.core6
  let { dist, .. } := D.ra.ts.cn.cx.cvx.vec4
  let { LIM_SEQUENTIALLY, .. } := D.ra.ts.cn.cx.cvx.top4
  let { TRANSITIVE_STEPWISE_LE, .. } := D.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END

  let FAMILY_PRODUCTS_FIBRES_FINITE ← prove
   r"!(p:A->B) s t (f:A->complex) z.
        (!x. x IN s ==> p x IN t) /\
        (!y. y IN t ==> FINITE {x | x IN s /\ p x = y}) /\
        (f family_products z) s
        ==> ((\y. cproduct {x | x IN s /\ p x = y} f) family_products z) t"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_products] THEN STRIP_TAC THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t0:A->bool") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"IMAGE (p:A->B) t0") THEN ASM_SIMP_TAC [FINITE_IMAGE] THEN
    CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
    X_GEN_TAC (← q r"v:B->bool") THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"FINITE {x | x IN s /\ (p:A->B) x IN v}") ASSUME_TAC THENL
     [SUBGOAL_THEN
       (← q r"{x | x IN s /\ (p:A->B) x IN v} =
        UNIONS (IMAGE (\y. {x | x IN s /\ p x = y}) v)")
      SUBST1_TAC THENL
       [REWRITE_TAC [UNIONS_IMAGE] THEN SET_TAC [], ALL_TAC] THEN
      ASM_SIMP_TAC [FINITE_UNIONS, FINITE_IMAGE, FORALL_IN_IMAGE] THEN
      X_GEN_TAC (← q r"y:B") THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC (← q r"(y:B) IN v") THEN UNDISCH_TAC (← q r"(v:B->bool) SUBSET t") THEN
      SET_TAC [],
      ALL_TAC] THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"{x | x IN s /\ (p:A->B) x IN v}")) THEN
    ASM_REWRITE_TAC [] THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ASM SET_TAC [], SET_TAC []], ALL_TAC] THEN
    MATCH_MP_TAC (← MESON []
     (← q r"(a:complex) = b ==> dist(a,l) < e ==> dist(b,l) < e")) THEN
    MP_TAC (← ISPECL
     [← q r"p:A->B", ← q r"f:A->complex", ← q r"{x | x IN s /\ (p:A->B) x IN v}"]
     CPRODUCT_IMAGE_GEN) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     (← q r"cproduct (IMAGE (p:A->B) {x | x IN s /\ p x IN v})
               (\y. cproduct {x | x IN s /\ p x = y} (f:A->complex))") THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CPRODUCT_EQ THEN
      REWRITE_TAC [FORALL_IN_IMAGE, IN_ELIM_THM] THEN
      X_GEN_TAC (← q r"a:A") THEN STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [EXTENSION, IN_ELIM_THM] THEN GEN_TAC THEN EQ_TAC THEN
      STRIP_TAC THEN ASM_REWRITE_TAC [],
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC CPRODUCT_SUPERSET THEN
      REWRITE_TAC [] THEN CONJ_TAC THENL
       [REWRITE_TAC [SUBSET, FORALL_IN_IMAGE, IN_ELIM_THM] THEN SIMP_TAC [],
        X_GEN_TAC (← q r"y:B") THEN STRIP_TAC THEN
        SUBGOAL_THEN (← q r"{x | x IN s /\ (p:A->B) x = y} = {}") SUBST1_TAC THENL
         [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN SET_TAC [],
          REWRITE_TAC [CPRODUCT_CLAUSES]]]])

  let FAMILY_PRODUCTS_DIFF_FINITE ← prove
   r"!s t (f:A->complex) z.
        (f family_products z) s /\ FINITE t /\ t SUBSET s /\
        (!x. x IN t ==> ~(f x = Cx(&0)))
        ==> (f family_products z / cproduct t f) (s DIFF t)"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_products] THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"~(cproduct t (f:A->complex) = Cx(&0))") ASSUME_TAC THENL
     [ASM_SIMP_TAC [CPRODUCT_EQ_0] THEN ASM_MESON_TAC [], ALL_TAC] THEN
    ABBREV_TAC (← q r"c = cproduct t (f:A->complex)") THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e * norm(c:complex)")) THEN
    ASM_SIMP_TAC [REAL_LT_MUL, COMPLEX_NORM_NZ] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t0:A->bool") STRIP_ASSUME_TAC) THEN
    EXISTS_TAC (← q r"t0 DIFF t:A->bool") THEN ASM_SIMP_TAC [FINITE_DIFF] THEN
    CONJ_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"u UNION t:A->bool")) THEN
    ASM_REWRITE_TAC [FINITE_UNION] THEN
    ANTS_TAC THENL [ASM SET_TAC [], ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"cproduct (u UNION t) (f:A->complex) = cproduct u f * c")
    SUBST1_TAC THENL
     [EXPAND_TAC "c" THEN MATCH_MP_TAC CPRODUCT_UNION THEN
      ASM_REWRITE_TAC [] THEN ASM SET_TAC [],
      ALL_TAC] THEN
    SPEC_TAC (← q r"cproduct u (f:A->complex)", ← q r"w:complex") THEN GEN_TAC THEN
    REWRITE_TAC [dist] THEN
    SUBGOAL_THEN (← q r"w - z / c:complex = (w * c - z) / c") SUBST1_TAC THENL
     [UNDISCH_TAC (← q r"~(c = Cx(&0))") THEN CONV_TAC (fun t => COMPLEX_FIELD t),
      ALL_TAC] THEN
    ASM_SIMP_TAC [COMPLEX_NORM_DIV, REAL_LT_LDIV_EQ, COMPLEX_NORM_NZ])

  -- Real factors >= 1: the finite partial products increase with the set, so
  -- the product exists iff they are bounded, and it is their supremum.

  let FAMILY_PRODUCTS_POS_SUP ← prove
   r"!s (f:A->real) b.
        (!x. x IN s ==> &1 <= f x) /\
        (!t. FINITE t /\ t SUBSET s ==> product t f <= b)
        ==> ((\x. Cx(f x)) family_products
             Cx(sup {product t f | FINITE t /\ t SUBSET s})) s"
   (REPEAT STRIP_TAC THEN REWRITE_TAC [family_products] THEN
    MP_TAC (← ISPEC (← q r"{product t (f:A->real) | FINITE t /\ t SUBSET s}") SUP) THEN
    REWRITE_TAC [FORALL_IN_GSPEC] THEN
    ABBREV_TAC (← q r"l = sup {product t (f:A->real) | FINITE t /\ t SUBSET s}") THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC [← GSYM MEMBER_NOT_EMPTY, IN_ELIM_THM] THEN
        MAP_EVERY EXISTS_TAC [← q r"&1", ← q r"{}:A->bool"] THEN
        REWRITE_TAC [PRODUCT_CLAUSES, FINITE_EMPTY, EMPTY_SUBSET],
        EXISTS_TAC (← q r"b:real") THEN ASM_REWRITE_TAC []],
      ALL_TAC] THEN
    DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ub") (LABEL_TAC "lub")) THEN
    X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    REMOVE_THEN "lub" (MP_TAC o SPEC (← q r"l - e:real")) THEN
    ASM_REWRITE_TAC [← REAL_ARITH (← q r"l <= l - e <=> ~(&0 < e)")] THEN
    REWRITE_TAC [NOT_FORALL_THM, NOT_IMP, REAL_NOT_LE] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"t0:A->bool") THEN
    STRIP_TAC THEN ASM_REWRITE_TAC [] THEN
    X_GEN_TAC (← q r"u:A->bool") THEN STRIP_TAC THEN
    ASM_SIMP_TAC [← GSYM CX_PRODUCT, DIST_CX] THEN
    MP_TAC (← ISPECL [← q r"f:A->real", ← q r"t0:A->bool", ← q r"u:A->bool"]
      PRODUCT_SUPERSET_LE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC [] THEN CONJ_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THENL
       [MATCH_MP_TAC (← REAL_ARITH (← q r"&1 <= y ==> &0 <= y")) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC (← q r"(x:A) IN t0") THEN
        UNDISCH_TAC (← q r"(t0:A->bool) SUBSET s") THEN SET_TAC [],
        FIRST_X_ASSUM MATCH_MP_TAC THEN
        UNDISCH_TAC (← q r"(x:A) IN u DIFF t0") THEN
        UNDISCH_TAC (← q r"(u:A->bool) SUBSET s") THEN SET_TAC []],
      ALL_TAC] THEN
    REMOVE_THEN "ub" (MP_TAC o SPEC (← q r"u:A->bool")) THEN
    ASM_REWRITE_TAC [] THEN ASM_REAL_ARITH_TAC)

  let FAMILY_MULTIPLIABLE_POS ← prove
   r"!s (f:A->real).
        (!x. x IN s ==> &1 <= f x)
        ==> (family_multipliable s (\x. Cx(f x)) <=>
             ?b. !t. FINITE t /\ t SUBSET s ==> product t f <= b)"
   (REPEAT STRIP_TAC THEN EQ_TAC THENL
     [REWRITE_TAC [family_multipliable, family_products] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"z:complex") (MP_TAC o SPEC (← q r"&1"))) THEN
      REWRITE_TAC [REAL_LT_01] THEN
      DISCH_THEN (X_CHOOSE_THEN (← q r"t0:A->bool") STRIP_ASSUME_TAC) THEN
      EXISTS_TAC (← q r"norm(z:complex) + &1") THEN
      X_GEN_TAC (← q r"t:A->bool") THEN STRIP_TAC THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"t UNION t0:A->bool")) THEN
      ASM_REWRITE_TAC [FINITE_UNION, SUBSET_UNION, UNION_SUBSET] THEN
      ASM_SIMP_TAC [← GSYM CX_PRODUCT, FINITE_UNION] THEN
      MP_TAC (← ISPECL [← q r"f:A->real", ← q r"t:A->bool", ← q r"t UNION t0:A->bool"]
        PRODUCT_SUPERSET_LE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC [FINITE_UNION, SUBSET_UNION] THEN
        CONJ_TAC THEN X_GEN_TAC (← q r"x:A") THEN DISCH_TAC THENL
         [MATCH_MP_TAC (← REAL_ARITH (← q r"&1 <= y ==> &0 <= y")) THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
          UNDISCH_TAC (← q r"(t:A->bool) SUBSET s") THEN SET_TAC [],
          FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
          UNDISCH_TAC (← q r"(t0:A->bool) SUBSET s") THEN SET_TAC []],
        ALL_TAC] THEN
      SPEC_TAC (← q r"product (t UNION t0) (f:A->real)", ← q r"p:real") THEN GEN_TAC THEN
      DISCH_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC (← q r"norm(Cx p)") THEN
      CONJ_TAC THENL
       [REWRITE_TAC [COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC,
        UNDISCH_TAC (← q r"dist(Cx p,z) < &1") THEN CONV_TAC (fun t => NORM_ARITH t)],
      DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN
      REWRITE_TAC [family_multipliable] THEN
      EXISTS_TAC
       (← q r"Cx(sup {product t (f:A->real) | FINITE t /\ t SUBSET s})") THEN
      MATCH_MP_TAC FAMILY_PRODUCTS_POS_SUP THEN
      EXISTS_TAC (← q r"b:real") THEN ASM_REWRITE_TAC []])

  let FAMILY_PRODUCT_POS_SUP ← prove
   r"!s (f:A->real).
        (!x. x IN s ==> &1 <= f x) /\ family_multipliable s (\x. Cx(f x))
        ==> family_product s (\x. Cx(f x)) =
            Cx(sup {product t f | FINITE t /\ t SUBSET s})"
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC FAMILY_PRODUCT_UNIQUE THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"f:A->real"] FAMILY_MULTIPLIABLE_POS) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN
    MATCH_MP_TAC FAMILY_PRODUCTS_POS_SUP THEN EXISTS_TAC (← q r"b:real") THEN
    ASM_REWRITE_TAC [])

  let FAMILY_PRODUCTS_POS_PARTIAL_LE ← prove
   r"!s (f:A->real) z t.
        (!x. x IN s ==> &1 <= f x) /\ ((\x. Cx(f x)) family_products z) s /\
        FINITE t /\ t SUBSET s
        ==> real z /\ product t f <= Re z"
   (REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN (← q r"family_multipliable s (\x:A. Cx(f x))") ASSUME_TAC THENL
     [REWRITE_TAC [family_multipliable] THEN EXISTS_TAC (← q r"z:complex") THEN
      ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    MP_TAC (← ISPECL [← q r"s:A->bool", ← q r"f:A->real"] FAMILY_MULTIPLIABLE_POS) THEN
    ASM_REWRITE_TAC [] THEN DISCH_THEN (X_CHOOSE_TAC (← q r"b:real")) THEN
    SUBGOAL_THEN
     (← q r"z = Cx(sup {product t (f:A->real) | FINITE t /\ t SUBSET s})")
    SUBST1_TAC THENL
     [MATCH_MP_TAC FAMILY_PRODUCTS_UNIQUE THEN
      MAP_EVERY EXISTS_TAC [← q r"s:A->bool", ← q r"\x:A. Cx(f x)"] THEN
      ASM_REWRITE_TAC [] THEN MATCH_MP_TAC FAMILY_PRODUCTS_POS_SUP THEN
      EXISTS_TAC (← q r"b:real") THEN ASM_REWRITE_TAC [],
      ALL_TAC] THEN
    REWRITE_TAC [REAL_CX, RE_CX] THEN
    MATCH_MP_TAC ELEMENT_LE_SUP THEN REWRITE_TAC [FORALL_IN_GSPEC] THEN
    CONJ_TAC THENL [EXISTS_TAC (← q r"b:real") THEN ASM_REWRITE_TAC [], ALL_TAC] THEN
    REWRITE_TAC [IN_ELIM_THM] THEN EXISTS_TAC (← q r"t:A->bool") THEN
    ASM_REWRITE_TAC [])

  -- The product is the limit of the products over any increasing sequence of
  -- finite sets that exhausts the index set.

  let FAMILY_PRODUCTS_SEQUENTIALLY ← prove
   r"!s (f:A->complex) z (u:num->A->bool).
        (f family_products z) s /\
        (!n. FINITE(u n) /\ u n SUBSET s /\ u n SUBSET u(n + 1)) /\
        (!x. x IN s ==> ?n. x IN u n)
        ==> ((\n. cproduct (u n) f) --> z) sequentially"
   (REPEAT GEN_TAC THEN REWRITE_TAC [family_products, FORALL_AND_THM] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN (← q r"!m n. m <= n ==> (u:num->A->bool) m SUBSET u n")
    (LABEL_TAC "mono") THENL
     [MATCH_MP_TAC TRANSITIVE_STEPWISE_LE THEN
      ASM_REWRITE_TAC [ADD1, SUBSET_REFL] THEN SET_TAC [],
      ALL_TAC] THEN
    SUBGOAL_THEN
     (← q r"!t. FINITE t ==> t SUBSET s ==> ?n. t SUBSET (u:num->A->bool) n")
    (LABEL_TAC "cover") THENL
     [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
      REWRITE_TAC [EMPTY_SUBSET, INSERT_SUBSET] THEN
      MAP_EVERY X_GEN_TAC [← q r"x:A", ← q r"t:A->bool"] THEN
      DISCH_THEN (CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
      STRIP_TAC THEN
      REMOVE_THEN "ih" MP_TAC THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"n1:num")) THEN
      FIRST_X_ASSUM (MP_TAC o SPEC (← q r"x:A")) THEN ASM_REWRITE_TAC [] THEN
      DISCH_THEN (X_CHOOSE_TAC (← q r"n2:num")) THEN
      EXISTS_TAC (← q r"n1 + n2:num") THEN
      USE_THEN "mono" (MP_TAC o SPECL [← q r"n1:num", ← q r"n1 + n2:num"]) THEN
      USE_THEN "mono" (MP_TAC o SPECL [← q r"n2:num", ← q r"n1 + n2:num"]) THEN
      REWRITE_TAC [LE_ADD, LE_ADDR] THEN
      UNDISCH_TAC (← q r"(x:A) IN u(n2:num)") THEN
      UNDISCH_TAC (← q r"(t:A->bool) SUBSET u(n1:num)") THEN SET_TAC [],
      ALL_TAC] THEN
    REWRITE_TAC [LIM_SEQUENTIALLY] THEN X_GEN_TAC (← q r"e:real") THEN DISCH_TAC THEN
    FIRST_X_ASSUM (MP_TAC o SPEC (← q r"e:real")) THEN ASM_REWRITE_TAC [] THEN
    DISCH_THEN (X_CHOOSE_THEN (← q r"t:A->bool") STRIP_ASSUME_TAC) THEN
    REMOVE_THEN "cover" (MP_TAC o SPEC (← q r"t:A->bool")) THEN
    ASM_REWRITE_TAC [] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC (← q r"n0:num") THEN DISCH_TAC THEN
    X_GEN_TAC (← q r"n:num") THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC [] THEN
    REMOVE_THEN "mono" (MP_TAC o SPECL [← q r"n0:num", ← q r"n:num"]) THEN
    ASM_REWRITE_TAC [] THEN
    UNDISCH_TAC (← q r"(t:A->bool) SUBSET u(n0:num)") THEN SET_TAC [])

  -- @@RETURN BEGIN
  pure { FAMILY_PRODUCTS_FIBRES_FINITE, FAMILY_PRODUCTS_DIFF_FINITE,
         FAMILY_PRODUCTS_POS_SUP, FAMILY_MULTIPLIABLE_POS, FAMILY_PRODUCT_POS_SUP,
         FAMILY_PRODUCTS_POS_PARTIAL_LE, FAMILY_PRODUCTS_SEQUENTIALLY }
  -- @@RETURN END

/- ------------------------------------------------------------------------- -/
/- Sums over pairs of integers (lattice sums): square shells, summability    -/
/- from a bound by max(|c|,|d|)^-k, lower bound for |c z + d|, unimodular    -/
/- substitutions.  (family_sums.ml 3264-3546)                                -/
/- ------------------------------------------------------------------------- -/

structure FSJ where
  -- @@FIELDS
  INT_ABS_LE_SUC_INSERT : thm
  CARD_INT_ABS_LE : thm
  INT_SHELL : thm
  FINITE_INT_SHELL : thm
  CARD_INT_SHELL : thm
  NUM_POW_INV_BOUND : thm
  FAMILY_SUMMABLE_INT_PAIRS : thm
  NORM_LATTICE_POINT_LOWER_BOUND : thm
  FAMILY_SUMS_INT_PAIRS_UNIMODULAR : thm
  FAMILY_SUM_INT_PAIRS_UNIMODULAR : thm
  FAMILY_SUMMABLE_INT_PAIRS_UNIMODULAR : thm
  deriving Inhabited

set_option maxHeartbeats 64000000 in
set_option maxRecDepth 16384 in
@[nospecialize]
def setupFSJ [HolBase] (D : FamilySumsDeps) (BFSA : FSA) (BFSD : FSD) (BFSE : FSE) (BFSF : FSF) :
    ExceptT String IO FSJ := do
  -- @@SCOPE BEGIN
  let { family_sum, family_summable, FAMILY_SUMMABLE_IFF, .. } := BFSA
  let { FAMILY_SUMMABLE_DELETE, FAMILY_SUMS_BIJECTION, .. } := BFSD
  let { FAMILY_SUMMABLE_PARTITION, .. } := BFSE
  let { FINITE_INT_ABS_LE, .. } := BFSF
  let { REAL_PARTIAL_SUMS_LE_INFSUM_GEN, .. } := D.rzc
  let { REAL_SUMMABLE_ZETA_INTEGER, .. } := D.rze
  let { CARD_CROSS, EXISTS_UNIQUE_THM, int_abs_th, int_max_th, INT_OF_NUM_OF_INT,
        .. } := D.qsession
  let { IN_FROM, .. } := D.ra.ts.qmisc
  let { COMPLEX_NORM_CX, IM_ADD, IM_CX, IM_MUL_CX, .. } := D.ra.ts.cn.cxc
  let { COMPLEX_NORM_MUL, .. } := D.ra.ts.cn.cxf
  let { COMPLEX_NORM_GE_RE_IM, .. } := D.ra.ts.cn.cxg
  let { REAL_POW_ZERO, .. } := D.ra.ts.cn.ms.qsession
  let { ARITH_RULE, ARITH_TAC, ASM_ARITH_TAC, ASM_REAL_ARITH_TAC, INDUCT_TAC, INT_ARITH,
        INT_ARITH_TAC, NORM_ARITH, REAL_ARITH, REAL_ARITH_TAC, SET_TAC,
        .. } := D.ra.ts.cn.cx.cvx
  let { LE_0, REAL_POW_1, REAL_POW_ADD, REAL_POW_MONO, .. } := D.ra.ts.cn.cx.cpx
  let { FINITE_CROSS, IN_CROSS, .. } := D.ra.ts.cn.ms.ig.qsession
  let { ADD1, ARITH_EQ, CARD_CLAUSES, CARD_DIFF, CARD_SING, CARD_SUBSET, EQ_IMP,
        EXISTS_PAIR_THM, EXTENSION, FINITE_DIFF, FINITE_INSERT, FINITE_SING, FINITE_SUBSET,
        .. } := D.ra.ts.cn.cx.cvx.core1
  let { FORALL_PAIR_THM, FUN_EQ_THM, IN_DELETE, IN_DIFF, INT_OF_NUM_SUC,
        .. } := D.ra.ts.cn.cx.cvx.core2
  let { IN_ELIM_THM, IN_INSERT, IN_SING, IN_UNIV, LE_1, LE_REFL, PAIR_EQ, REAL_ABS_MUL,
        REAL_ABS_NUM, REAL_ABS_POS, REAL_ADD_RID, .. } := D.ra.ts.cn.cx.cvx.core3
  let { REAL_INV_0, REAL_INV_1, REAL_INV_MUL, REAL_LE_INV_EQ, REAL_LE_LDIV_EQ,
        REAL_LE_LMUL, REAL_LE_MUL, REAL_LE_POW_2, REAL_LE_REFL, REAL_LE_RMUL,
        REAL_LE_TRANS, .. } := D.ra.ts.cn.cx.cvx.core4
  let { REAL_MUL_ASSOC, REAL_MUL_LID, REAL_MUL_LZERO, REAL_MUL_RID, REAL_MUL_RZERO,
        REAL_OF_NUM_LE, REAL_OF_NUM_LT, REAL_OF_NUM_MUL, REAL_POS, REAL_POW_LE,
        REAL_POW_LT, REAL_POW_ONE, SUBSET, .. } := D.ra.ts.cn.cx.cvx.core5
  let { o_THM, real_div, real_max, SUBSET_UNIV, SUM_BOUND, SUM_LMUL,
        .. } := D.ra.ts.cn.cx.cvx.core6
  let { NORM_0, .. } := D.ra.ts.cn.cx.cvx.vec2
  let { NORM_POS_LE, .. } := D.ra.ts.cn.cx.cvx.vec3
  let { int_of_num_th, .. } := D.ra.ts.cn.ms.ig.dv.dg.qsession
  -- @@SCOPE END
  let INT_RING := D.INT_RING
  let NUM_RING := D.NUM_RING

  -- The square shells max(|c|,|d|) = n have 8 n points.

  let INT_ABS_LE_SUC_INSERT ← prove
   r"!n. {i:int | abs i <= &(SUC n)} =
       &(SUC n) INSERT --(&(SUC n)) INSERT {i | abs i <= &n}"
   (GEN_TAC THEN
    REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_INSERT, ← GSYM INT_OF_NUM_SUC] THEN
    INT_ARITH_TAC)

  let CARD_INT_ABS_LE ← prove
   r"!n. CARD {i:int | abs i <= &n} = 2 * n + 1"
   (INDUCT_TAC THENL
     [SUBGOAL_THEN (← q r"{i:int | abs i <= &0} = {&0}") SUBST1_TAC THENL
       [REWRITE_TAC [EXTENSION, IN_ELIM_THM, IN_SING] THEN INT_ARITH_TAC,
        REWRITE_TAC [CARD_SING] THEN ARITH_TAC],
      ALL_TAC] THEN
    REWRITE_TAC [INT_ABS_LE_SUC_INSERT] THEN
    SIMP_TAC [CARD_CLAUSES, FINITE_INSERT, FINITE_INT_ABS_LE] THEN
    REWRITE_TAC [IN_INSERT, IN_ELIM_THM, ← GSYM INT_OF_NUM_SUC] THEN
    REWRITE_TAC [← INT_ARITH (← q r"~(&n + &1:int = --(&n + &1))"),
                 ← INT_ARITH (← q r"~(abs(&n + &1:int) <= &n)"),
                 ← INT_ARITH (← q r"~(abs(--(&n + &1):int) <= &n)")] THEN
    ASM_REWRITE_TAC [] THEN ARITH_TAC)

  let INT_SHELL ← prove
   r"!N. {x:int#int | max (abs(FST x)) (abs(SND x)) = &(SUC N)} =
       ({i | abs i <= &(SUC N)} CROSS {i | abs i <= &(SUC N)}) DIFF
       ({i | abs i <= &N} CROSS {i | abs i <= &N})"
   (GEN_TAC THEN
    REWRITE_TAC [EXTENSION, FORALL_PAIR_THM, IN_ELIM_THM, IN_DIFF, IN_CROSS] THEN
    REWRITE_TAC [← GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC)

  let FINITE_INT_SHELL ← prove
   r"!N. FINITE {x:int#int | max (abs(FST x)) (abs(SND x)) = &N}"
   (INDUCT_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC (← q r"{(&0:int,&0:int)}") THEN
      REWRITE_TAC [FINITE_SING, SUBSET, FORALL_PAIR_THM, IN_ELIM_THM, IN_SING,
                   PAIR_EQ] THEN INT_ARITH_TAC,
      REWRITE_TAC [INT_SHELL] THEN
      SIMP_TAC [FINITE_DIFF, FINITE_CROSS, FINITE_INT_ABS_LE]])

  let CARD_INT_SHELL ← prove
   r"!N. CARD {x:int#int | max (abs(FST x)) (abs(SND x)) = &(SUC N)} =
       8 * SUC N"
   (GEN_TAC THEN REWRITE_TAC [INT_SHELL] THEN
    W (MP_TAC o PART_MATCH (lhand o rand) CARD_DIFF o lhand o snd) THEN
    ANTS_TAC THENL
     [SIMP_TAC [FINITE_CROSS, FINITE_INT_ABS_LE] THEN
      REWRITE_TAC [SUBSET, FORALL_PAIR_THM, IN_CROSS, IN_ELIM_THM,
                   ← GSYM INT_OF_NUM_SUC] THEN INT_ARITH_TAC,
      DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC [CARD_CROSS, FINITE_INT_ABS_LE, CARD_INT_ABS_LE] THEN
    MATCH_MP_TAC (← ARITH_RULE (← q r"a:num = b + c ==> a - b = c")) THEN
    REWRITE_TAC [ADD1] THEN CONV_TAC NUM_RING)

  -- Summability from a bound by max(|c|,|d|)^-k with k >= 3.

  let NUM_POW_INV_BOUND ← prove
   r"!i k. 3 <= k ==> &i * inv(&i pow k) <= inv(&i pow 2)"
   (REPEAT STRIP_TAC THEN ASM_CASES_TAC (← q r"i = 0") THENL
     [ASM_REWRITE_TAC [REAL_MUL_LZERO, REAL_LE_INV_EQ,
                       REAL_LE_POW_2], ALL_TAC] THEN
    SUBGOAL_THEN (← q r"&i pow k = &i pow 2 * &i pow (k - 2)") SUBST1_TAC THENL
     [REWRITE_TAC [← GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC,
      ALL_TAC] THEN
    REWRITE_TAC [REAL_INV_MUL] THEN
    ONCE_REWRITE_TAC [← REAL_ARITH (← q r"a * b * c:real = b * (a * c)")] THEN
    GEN_REWRITE_TAC RAND_CONV [← GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC [REAL_LE_INV_EQ, REAL_LE_POW_2] THEN
    SUBGOAL_THEN (← q r"&0 < &i pow (k - 2)") ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_SIMP_TAC [REAL_OF_NUM_LT, LE_1],
      ALL_TAC] THEN
    REWRITE_TAC [← GSYM real_div] THEN ASM_SIMP_TAC [REAL_LE_LDIV_EQ] THEN
    REWRITE_TAC [REAL_MUL_LID] THEN
    GEN_REWRITE_TAC LAND_CONV [← GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN
    REWRITE_TAC [REAL_OF_NUM_LE] THEN ASM_ARITH_TAC)

  let FAMILY_SUMMABLE_INT_PAIRS ← (do
    let lemma ← prove
     r"!f:int#int->real^N B k.
          3 <= k /\
          (!x. norm(f x) <=
               B * inv(max (abs(real_of_int(FST x)))
                           (abs(real_of_int(SND x))) pow k))
          ==> family_summable (:int#int) f"
     (REPEAT STRIP_TAC THEN
      SUBGOAL_THEN (← q r"&0 <= B") ASSUME_TAC THENL
       [FIRST_X_ASSUM (MP_TAC o SPEC (← q r"(&1:int,&0:int)")) THEN
        REWRITE_TAC [int_of_num_th, REAL_ABS_NUM] THEN
        REWRITE_TAC [← REAL_ARITH (← q r"max (&1) (&0) = &1"), REAL_POW_ONE, REAL_INV_1,
                     REAL_MUL_RID] THEN
        MP_TAC (← ISPEC (← q r"(f:int#int->real^N)(&1,&0)") NORM_POS_LE) THEN
        REAL_ARITH_TAC,
        ALL_TAC] THEN
      MATCH_MP_TAC (← ISPEC
       (← q r"\x:int#int. num_of_int(max (abs(FST x)) (abs(SND x)))")
       FAMILY_SUMMABLE_PARTITION) THEN
      MAP_EVERY EXISTS_TAC
       [← q r"(:num)", ← q r"\i. &8 * B * inv(&i pow 2)",
        ← q r"&8 * B * real_infsum (from 0) (\i. inv(&i pow 2))"] THEN
      REWRITE_TAC [IN_UNIV, SUBSET_UNIV] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [← q r"i:num", ← q r"t:int#int->bool"] THEN STRIP_TAC THEN
        SUBGOAL_THEN
         (← q r"!x:int#int. x IN t ==> max (abs(FST x)) (abs(SND x)) = &i")
        ASSUME_TAC THENL
         [X_GEN_TAC (← q r"x:int#int") THEN DISCH_TAC THEN
          UNDISCH_TAC
           (← q r"t SUBSET {x:int#int | num_of_int(max (abs(FST x))
               (abs(SND x))) = i}") THEN
          REWRITE_TAC [SUBSET, IN_ELIM_THM] THEN
          DISCH_THEN (MP_TAC o SPEC (← q r"x:int#int")) THEN ASM_REWRITE_TAC [] THEN
          DISCH_THEN (SUBST1_TAC o SYM) THEN CONV_TAC SYM_CONV THEN
          MATCH_MP_TAC INT_OF_NUM_OF_INT THEN INT_ARITH_TAC,
          ALL_TAC] THEN
        SUBGOAL_THEN
         (← q r"!x. x IN t ==> norm((f:int#int->real^N) x) <= B * inv(&i pow k)")
        ASSUME_TAC THENL
         [X_GEN_TAC (← q r"x:int#int") THEN DISCH_TAC THEN
          FIRST_X_ASSUM (MP_TAC o SPEC (← q r"x:int#int")) THEN ASM_REWRITE_TAC [] THEN
          DISCH_TAC THEN FIRST_X_ASSUM (MP_TAC o SPEC (← q r"x:int#int")) THEN
          REWRITE_TAC [← GSYM int_abs_th, ← GSYM int_max_th] THEN
          ASM_REWRITE_TAC [int_of_num_th],
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"&(CARD(t:int#int->bool)) * B * inv(&i pow k)") THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC [], ALL_TAC] THEN
        ASM_CASES_TAC (← q r"i = 0") THENL
         [ASM_REWRITE_TAC [REAL_POW_ZERO, ARITH_EQ, REAL_INV_0,
                           REAL_MUL_RZERO] THEN
          COND_CASES_TAC THENL [ASM_ARITH_TAC, REAL_ARITH_TAC],
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC (← q r"&8 * B * &i * inv(&i pow k)") THEN CONJ_TAC THENL
         [REWRITE_TAC [REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
          SIMP_TAC [REAL_LE_INV_EQ, REAL_POW_LE, REAL_POS] THEN
          ONCE_REWRITE_TAC [← REAL_ARITH (← q r"(a * b) * c:real = (a * c) * b")] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC [] THEN
          REWRITE_TAC [REAL_OF_NUM_MUL, REAL_OF_NUM_LE] THEN
          FIRST_X_ASSUM (SUBST_ALL_TAC o
            MATCH_MP (← ARITH_RULE (← q r"~(i = 0) ==> i = SUC(i - 1)"))) THEN
          REWRITE_TAC [← GSYM CARD_INT_SHELL] THEN MATCH_MP_TAC CARD_SUBSET THEN
          REWRITE_TAC [FINITE_INT_SHELL] THEN ASM SET_TAC [],
          REPEAT (MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
            [ASM_REAL_ARITH_TAC, ALL_TAC]) THEN
          MATCH_MP_TAC NUM_POW_INV_BOUND THEN ASM_REWRITE_TAC []],
        X_GEN_TAC (← q r"j:num->bool") THEN DISCH_TAC THEN
        ASM_SIMP_TAC [SUM_LMUL] THEN
        REPEAT (MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
          [ASM_REAL_ARITH_TAC, ALL_TAC]) THEN
        MATCH_MP_TAC REAL_PARTIAL_SUMS_LE_INFSUM_GEN THEN
        ASM_SIMP_TAC [SUBSET, IN_FROM, LE_0, REAL_LE_INV_EQ, REAL_LE_POW_2,
                      REAL_SUMMABLE_ZETA_INTEGER, LE_REFL]])
    prove
     r"!f:int#int->real^N B k.
          3 <= k /\
          (!c d. ~(c = &0 /\ d = &0)
                 ==> norm(f(c,d)) <=
                     B * inv(max (abs(real_of_int c)) (abs(real_of_int d))
                             pow k))
          ==> family_summable (:int#int) f"
     (REPEAT STRIP_TAC THEN
      MP_TAC (← ISPECL
       [← q r"\x:int#int. if x = (&0,&0) then vec 0 else (f:int#int->real^N) x",
        ← q r"B:real", ← q r"k:num"] lemma) THEN
      ASM_REWRITE_TAC [FORALL_PAIR_THM, PAIR_EQ] THEN ANTS_TAC THENL
       [MAP_EVERY X_GEN_TAC [← q r"c:int", ← q r"d:int"] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC [] THEN
        REWRITE_TAC [NORM_0, int_of_num_th, REAL_ABS_NUM,
                     ← REAL_ARITH (← q r"max (&0) (&0) = &0")] THEN
        ASM_SIMP_TAC [REAL_POW_ZERO, ← ARITH_RULE (← q r"3 <= k ==> ~(k = 0)"),
                      REAL_INV_0, REAL_MUL_RZERO, REAL_LE_REFL],
        ONCE_REWRITE_TAC [← GSYM (← ISPECL
         [← q r"(:int#int)", ← q r"g:int#int->real^N", ← q r"(&0:int,&0:int)"]
         FAMILY_SUMMABLE_DELETE)] THEN
        MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC FAMILY_SUMMABLE_IFF THEN
        SIMP_TAC [IN_DELETE, IN_UNIV]]))

  -- A lower bound for the norm of c z + d by max(|c|,|d|), for real c and d,
  -- and the invariance of sums over all pairs of integers under unimodular
  -- substitutions.

  let NORM_LATTICE_POINT_LOWER_BOUND ← prove
   r"!z c d. abs(Im z) * max (abs c) (abs d) <=
           (&1 + &2 * norm z) * norm(Cx c * z + Cx d)"
   (REPEAT GEN_TAC THEN
    SUBGOAL_THEN
     (← q r"abs(Im z) * abs c <= norm(Cx c * z + Cx d) /\
      abs d <= norm(Cx c * z + Cx d) + abs c * norm z /\
      abs(Im z) <= norm z")
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC (← SPEC (← q r"Cx c * z + Cx d") COMPLEX_NORM_GE_RE_IM) THEN
        REWRITE_TAC [IM_ADD, IM_MUL_CX, IM_CX, REAL_ADD_RID, REAL_ABS_MUL] THEN
        REAL_ARITH_TAC,
        MP_TAC (← ISPECL [← q r"Cx c * z", ← q r"Cx d"]
         (← NORM_ARITH (← q r"!a d:complex. norm d <= norm(a + d) + norm a"))) THEN
        REWRITE_TAC [COMPLEX_NORM_MUL, COMPLEX_NORM_CX],
        REWRITE_TAC [COMPLEX_NORM_GE_RE_IM]],
      ALL_TAC] THEN
    MP_TAC (← ISPECL
     [← q r"abs(Im z)", ← q r"abs(d:real)",
      ← q r"norm(Cx c * z + Cx d) + abs c * norm z"]
     REAL_LE_LMUL) THEN
    MP_TAC (← ISPECL
     [← q r"abs(Im z)", ← q r"norm(z:complex)", ← q r"norm(Cx c * z + Cx d)"]
     REAL_LE_RMUL) THEN
    MP_TAC (← ISPECL
     [← q r"abs(Im z) * abs(c:real)", ← q r"norm(Cx c * z + Cx d)", ← q r"norm(z:complex)"]
     REAL_LE_RMUL) THEN
    MP_TAC (← ISPECL [← q r"norm(z:complex)", ← q r"norm(Cx c * z + Cx d)"]
     REAL_LE_MUL) THEN
    ASM_REWRITE_TAC [NORM_POS_LE, REAL_ABS_POS] THEN
    MP_TAC (← ISPEC (← q r"Cx c * z + Cx d") NORM_POS_LE) THEN
    REWRITE_TAC [real_max] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC)

  let FAMILY_SUMS_INT_PAIRS_UNIMODULAR ← prove
   r"!f:int#int->real^N a b c d l.
        a * d - b * c = &1
        ==> (((\(m,n). f(m * a + n * c,m * b + n * d)) family_sums l)
             (:int#int) <=>
             (f family_sums l) (:int#int))"
   (REPEAT STRIP_TAC THEN
    MP_TAC (← ISPECL
     [← q r"\(m:int,n:int). (m * a + n * c:int,m * b + n * d:int)",
      ← q r"(:int#int)", ← q r"f:int#int->real^N", ← q r"l:real^N"]
     FAMILY_SUMS_BIJECTION) THEN
    REWRITE_TAC [IN_UNIV] THEN ANTS_TAC THENL
     [REWRITE_TAC [EXISTS_UNIQUE_THM, FORALL_PAIR_THM, EXISTS_PAIR_THM,
                   PAIR_EQ] THEN
      MAP_EVERY X_GEN_TAC [← q r"p:int", ← q r"q:int"] THEN CONJ_TAC THENL
       [MAP_EVERY EXISTS_TAC [← q r"p * d - q * c:int", ← q r"q * a - p * b:int"] THEN
        UNDISCH_TAC (← q r"a * d - b * c:int = &1") THEN CONV_TAC INT_RING,
        REPEAT GEN_TAC THEN UNDISCH_TAC (← q r"a * d - b * c:int = &1") THEN
        CONV_TAC INT_RING],
      DISCH_THEN (SUBST1_TAC o SYM) THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC [FUN_EQ_THM, FORALL_PAIR_THM, o_THM]])

  let FAMILY_SUM_INT_PAIRS_UNIMODULAR ← prove
   r"!f:int#int->real^N a b c d.
        a * d - b * c = &1
        ==> family_sum (:int#int)
              (\(m,n). f(m * a + n * c,m * b + n * d)) =
            family_sum (:int#int) f"
   (SIMP_TAC [family_sum, FAMILY_SUMS_INT_PAIRS_UNIMODULAR])

  let FAMILY_SUMMABLE_INT_PAIRS_UNIMODULAR ← prove
   r"!f:int#int->real^N a b c d.
        a * d - b * c = &1
        ==> (family_summable (:int#int)
               (\(m,n). f(m * a + n * c,m * b + n * d)) <=>
             family_summable (:int#int) f)"
   (SIMP_TAC [family_summable, FAMILY_SUMS_INT_PAIRS_UNIMODULAR])

  -- @@RETURN BEGIN
  pure { INT_ABS_LE_SUC_INSERT, CARD_INT_ABS_LE, INT_SHELL, FINITE_INT_SHELL,
         CARD_INT_SHELL, NUM_POW_INV_BOUND, FAMILY_SUMMABLE_INT_PAIRS,
         NORM_LATTICE_POINT_LOWER_BOUND, FAMILY_SUMS_INT_PAIRS_UNIMODULAR,
         FAMILY_SUM_INT_PAIRS_UNIMODULAR, FAMILY_SUMMABLE_INT_PAIRS_UNIMODULAR }
  -- @@RETURN END

end HolMultiLib.FamilySums

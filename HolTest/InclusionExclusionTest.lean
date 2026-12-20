/- File: HolTest/InclusionExclusionTest.lean
Runtime test suite: 100/inclusion_exclusion.ml (HolLibrary/InclusionExclusion.lean, wired by
SessionLibrary/InclusionExclusion.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "100/inclusion_exclusion.ml"`, then `string_of_thm`, newlines joined).
tools/inclusionexclusiondiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 14 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionLibrary.InclusionExclusion

open HolCore.Kernel HolTest.CommonTest

#eval SessionLibrary.InclusionExclusion.ensureInclusionExclusion

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "SUBSET_INSERT_EXISTS" SessionLibrary.InclusionExclusion.«SUBSET_INSERT_EXISTS»
  "|- forall s x t.        s SUBSET x INSERT t <=>        s SUBSET t \\/ (exists u. u SUBSET t /\\ s = x INSERT u)"
#eval thm' "FINITE_SUBSETS_RESTRICT" SessionLibrary.InclusionExclusion.«FINITE_SUBSETS_RESTRICT»
  "|- forall s p. FINITE s ==> FINITE {t | t SUBSET s /\\ p t}"
#eval thm' "INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED" SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION_REAL_RESTRICTED_INDEXED»
  "|- forall P f A x.        (forall s t. P s /\\ P t /\\ DISJOINT s t ==> f (s UNION t) = f s + f t) /\\        P {} /\\        (forall s t.             P s /\\ P t ==> P (s INTER t) /\\ P (s UNION t) /\\ P (s DIFF t)) /\\        FINITE A /\\        (forall a. a IN A ==> P (x a))        ==> f (UNIONS (IMAGE x A)) =            sum {B | B SUBSET A /\\ ~(B = {})}            (\\B. -- &1 pow (CARD B + 1) * f (INTERS (IMAGE x B)))"
#eval thm' "INCLUSION_EXCLUSION_REAL_RESTRICTED" SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION_REAL_RESTRICTED»
  "|- forall P f A.        (forall s t. P s /\\ P t /\\ DISJOINT s t ==> f (s UNION t) = f s + f t) /\\        P {} /\\        (forall s t.             P s /\\ P t ==> P (s INTER t) /\\ P (s UNION t) /\\ P (s DIFF t)) /\\        FINITE A /\\        (forall a. a IN A ==> P a)        ==> f (UNIONS A) =            sum {B | B SUBSET A /\\ ~(B = {})}            (\\B. -- &1 pow (CARD B + 1) * f (INTERS B))"
#eval thm' "INCLUSION_EXCLUSION_REAL_INDEXED" SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION_REAL_INDEXED»
  "|- forall f A x.        (forall s t. DISJOINT s t ==> f (s UNION t) = f s + f t) /\\ FINITE A        ==> f (UNIONS (IMAGE x A)) =            sum {B | B SUBSET A /\\ ~(B = {})}            (\\B. -- &1 pow (CARD B + 1) * f (INTERS (IMAGE x B)))"
#eval thm' "INCLUSION_EXCLUSION_REAL" SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION_REAL»
  "|- forall f A.        (forall s t. DISJOINT s t ==> f (s UNION t) = f s + f t) /\\ FINITE A        ==> f (UNIONS A) =            sum {B | B SUBSET A /\\ ~(B = {})}            (\\B. -- &1 pow (CARD B + 1) * f (INTERS B))"
#eval thm' "INCLUSION_EXCLUSION" SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION»
  "|- forall s.        FINITE s /\\ (forall k. k IN s ==> FINITE k)        ==> &(CARD (UNIONS s)) =            sum {t | t SUBSET s /\\ ~(t = {})}            (\\t. -- &1 pow (CARD t + 1) * &(CARD (INTERS t)))"
#eval thm' "INCLUSION_EXCLUSION_USUAL" SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION_USUAL»
  "|- forall s.        FINITE s /\\ (forall k. k IN s ==> FINITE k)        ==> &(CARD (UNIONS s)) =            sum (1..CARD s)            (\\n.                 -- &1 pow (n + 1) *                 sum {t | t SUBSET s /\\ t HAS_SIZE n} (\\t. &(CARD (INTERS t))))"
#eval thm' "CARD_ADJUST_LEMMA" SessionLibrary.InclusionExclusion.«CARD_ADJUST_LEMMA»
  "|- forall f s x y.        FINITE s /\\        (forall x y. x IN s /\\ y IN s /\\ f x = f y ==> x = y) /\\        x = y + CARD (IMAGE f s)        ==> x = y + CARD s"
#eval thm' "CARD_SUBSETS_STEP" SessionLibrary.InclusionExclusion.«CARD_SUBSETS_STEP»
  "|- forall x s.        FINITE s /\\ ~(x IN s) /\\ u SUBSET s        ==> CARD {t | t SUBSET x INSERT s /\\ u SUBSET t /\\ ODD (CARD t)} =            CARD {t | t SUBSET s /\\ u SUBSET t /\\ ODD (CARD t)} +            CARD {t | t SUBSET s /\\ u SUBSET t /\\ EVEN (CARD t)} /\\            CARD {t | t SUBSET x INSERT s /\\ u SUBSET t /\\ EVEN (CARD t)} =            CARD {t | t SUBSET s /\\ u SUBSET t /\\ EVEN (CARD t)} +            CARD {t | t SUBSET s /\\ u SUBSET t /\\ ODD (CARD t)}"
#eval thm' "CARD_SUBSUPERSETS_EVEN_ODD" SessionLibrary.InclusionExclusion.«CARD_SUBSUPERSETS_EVEN_ODD»
  "|- forall s u.        FINITE u /\\ s PSUBSET u        ==> CARD {t | s SUBSET t /\\ t SUBSET u /\\ EVEN (CARD t)} =            CARD {t | s SUBSET t /\\ t SUBSET u /\\ ODD (CARD t)}"
#eval thm' "SUM_ALTERNATING_CANCELS" SessionLibrary.InclusionExclusion.«SUM_ALTERNATING_CANCELS»
  "|- forall s f.        FINITE s /\\        CARD {x | x IN s /\\ EVEN (f x)} = CARD {x | x IN s /\\ ODD (f x)}        ==> sum s (\\x. -- &1 pow f x) = &0"
#eval thm' "INCLUSION_EXCLUSION_SYMMETRIC" SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION_SYMMETRIC»
  "|- forall f g.        (forall s.             FINITE s             ==> g s = sum {t | t SUBSET s} (\\t. -- &1 pow CARD t * f t))        ==> (forall s.                 FINITE s                 ==> f s = sum {t | t SUBSET s} (\\t. -- &1 pow CARD t * g t))"
#eval thm' "INCLUSION_EXCLUSION_MOBIUS" SessionLibrary.InclusionExclusion.«INCLUSION_EXCLUSION_MOBIUS»
  "|- forall f g.        (forall s. FINITE s ==> g s = sum {t | t SUBSET s} f)        ==> (forall s.                 FINITE s                 ==> f s =                     sum {t | t SUBSET s}                     (\\t. -- &1 pow (CARD s - CARD t) * g t))"

end T

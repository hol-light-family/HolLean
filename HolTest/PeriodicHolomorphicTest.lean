/- File: HolTest/PeriodicHolomorphicTest.lean
Runtime test suite: Multivariate/periodic_holomorphic.ml (HolMultiLib/PeriodicHolomorphic.lean, wired by
SessionMultiLib/PeriodicHolomorphic.lean).
Part of the Lean4 translation of HOL Light by Chris Walton 2026.

FAITHFULNESS BASIS.  Every expected value below was printed by real HOL Light
(`needs "Multivariate/periodic_holomorphic.ml"`, then `string_of_thm`, newlines joined).
tools/periodicholomorphicdiff compares every theorem of the file with HOL Light, structurally
and as printed.  The 20 theorems here are spread evenly over the file;
theorems that print with `?NNN` invented type variables are left out. -/

import HolTest.CommonTest
import SessionMultiLib.PeriodicHolomorphic

open HolCore.Kernel HolTest.CommonTest

#eval SessionMultiLib.PeriodicHolomorphic.ensurePeriodicHolomorphic

/-- Strip spaces and newlines, so line breaking does not matter. -/
private def squash (s : String) : String := (s.replace "\n" "").replace " " ""

private unsafe def thm' (lbl : String) (th : thm) (expected : String) : IO Unit := do
  let got := squash (← HolCore.Printer.string_of_thm th)
  if got == squash expected then IO.println s!"{lbl} -> OK"
  else IO.println s!"{lbl} -> MISMATCH got={got}"

namespace T

#eval thm' "at_im_posinfinity" SessionMultiLib.PeriodicHolomorphic.«at_im_posinfinity»
  "|- at_im_posinfinity = mk_net ({{z | b <= Im z} | b IN (:real)},{})"
#eval thm' "TRIVIAL_LIMIT_AT_IM_POSINFINITY" SessionMultiLib.PeriodicHolomorphic.«TRIVIAL_LIMIT_AT_IM_POSINFINITY»
  "|- ~trivial_limit at_im_posinfinity"
#eval thm' "NOME_ADD" SessionMultiLib.PeriodicHolomorphic.«NOME_ADD»
  "|- forall h w z. nome h (w + z) = nome h w * nome h z"
#eval thm' "NOME_EQ" SessionMultiLib.PeriodicHolomorphic.«NOME_EQ»
  "|- forall h w z.        ~(h = &0)        ==> (nome h w = nome h z <=>             (exists n. integer n /\\ w = z + Cx (n * h)))"
#eval thm' "COMPLEX_DIFFERENTIABLE_AT_NOME" SessionMultiLib.PeriodicHolomorphic.«COMPLEX_DIFFERENTIABLE_AT_NOME»
  "|- forall h z. nome h complex_differentiable at z"
#eval thm' "NORM_NOME_LE" SessionMultiLib.PeriodicHolomorphic.«NORM_NOME_LE»
  "|- forall h b z.        &0 < h        ==> (norm (nome h z) <= exp (--(&2 * pi * b / h)) <=> b <= Im z)"
#eval thm' "IMAGE_NOME_HALFPLANE" SessionMultiLib.PeriodicHolomorphic.«IMAGE_NOME_HALFPLANE»
  "|- forall h b.        &0 < h        ==> IMAGE (nome h) {z | b < Im z} =            ball (Cx (&0),exp (--(&2 * pi * b / h))) DELETE Cx (&0)"
#eval thm' "PERIODIC_INTEGER_MULTIPLE_HALFPLANE" SessionMultiLib.PeriodicHolomorphic.«PERIODIC_INTEGER_MULTIPLE_HALFPLANE»
  "|- forall f h b.        (forall z. b < Im z ==> f (z + Cx h) = f z)        ==> (forall n z. integer n /\\ b < Im z ==> f (z + Cx (n * h)) = f z)"
#eval thm' "QSERIES_UNIQUE" SessionMultiLib.PeriodicHolomorphic.«QSERIES_UNIQUE»
  "|- forall h f a a' b b'.        &0 < h /\\        (forall z.             b < Im z ==> ((\\n. a n * nome h z pow n) sums f z) (from 0)) /\\        (forall z.             b' < Im z ==> ((\\n. a' n * nome h z pow n) sums f z) (from 0))        ==> a = a'"
#eval thm' "QSERIES_LIMIT" SessionMultiLib.PeriodicHolomorphic.«QSERIES_LIMIT»
  "|- forall h f a b.        &0 < h /\\        (forall z.             b < Im z ==> ((\\n. a n * nome h z pow n) sums f z) (from 0))        ==> (f --> a 0) at_im_posinfinity"
#eval thm' "QSERIES_QCOEFFICIENT_EQ" SessionMultiLib.PeriodicHolomorphic.«QSERIES_QCOEFFICIENT_EQ»
  "|- forall h f b.        &0 < h        ==> ((forall z.                  b < Im z                  ==> ((\\n. qcoefficient h f n * nome h z pow n) sums f z)                      (from 0)) <=>             f holomorphic_on {z | b < Im z} /\\             (forall z. b < Im z ==> f (z + Cx h) = f z) /\\             (exists B. eventually (\\z. norm (f z) <= B) at_im_posinfinity))"
#eval thm' "QSERIES_CONST" SessionMultiLib.PeriodicHolomorphic.«QSERIES_CONST»
  "|- forall h c z.        ((\\n. (if n = 0 then c else Cx (&0)) * nome h z pow n) sums c)        (from 0)"
#eval thm' "QCOEFFICIENT_SUB" SessionMultiLib.PeriodicHolomorphic.«QCOEFFICIENT_SUB»
  "|- forall h f g a a' b b'.        &0 < h /\\        (forall z.             b < Im z ==> ((\\n. a n * nome h z pow n) sums f z) (from 0)) /\\        (forall z.             b' < Im z ==> ((\\n. a' n * nome h z pow n) sums g z) (from 0))        ==> (forall n.                 qcoefficient h (\\z. f z - g z) n =                 qcoefficient h f n - qcoefficient h g n)"
#eval thm' "QCOEFFICIENT_TRANSLATION" SessionMultiLib.PeriodicHolomorphic.«QCOEFFICIENT_TRANSLATION»
  "|- forall h f a b x.        &0 < h /\\        (forall z.             b < Im z ==> ((\\n. a n * nome h z pow n) sums f z) (from 0))        ==> (forall n.                 qcoefficient h (\\z. f (z + Cx x)) n =                 qcoefficient h f n * nome h (Cx x) pow n)"
#eval thm' "LIM_AT_IM_POSINFINITY_COMPOSE" SessionMultiLib.PeriodicHolomorphic.«LIM_AT_IM_POSINFINITY_COMPOSE»
  "|- forall net f g l.        (f --> l) at_im_posinfinity /\\        (forall b. eventually (\\x. b <= Im (g x)) net)        ==> ((\\x. f (g x)) --> l) net"
#eval thm' "LIM_AT_IM_POSINFINITY_AFFINE" SessionMultiLib.PeriodicHolomorphic.«LIM_AT_IM_POSINFINITY_AFFINE»
  "|- forall f l a b.        &0 < a        ==> (((\\z. f (Cx a * z + b)) --> l) at_im_posinfinity <=>             (f --> l) at_im_posinfinity)"
#eval thm' "INTEGER_QSERIES_CONST" SessionMultiLib.PeriodicHolomorphic.«INTEGER_QSERIES_CONST»
  "|- forall h b c.        integer c        ==> (exists a.                 (forall n. integer (a n)) /\\                 (forall z.                      b < Im z                      ==> ((\\n. Cx (a n) * nome h z pow n) sums Cx c) (from 0)))"
#eval thm' "INTEGER_QSERIES_POW" SessionMultiLib.PeriodicHolomorphic.«INTEGER_QSERIES_POW»
  "|- forall h f b m.        &0 < h /\\        (exists a.             (forall n. integer (a n)) /\\             (forall z.                  b < Im z                  ==> ((\\n. Cx (a n) * nome h z pow n) sums f z) (from 0)))        ==> (exists a.                 (forall n. integer (a n)) /\\                 (forall z.                      b < Im z                      ==> ((\\n. Cx (a n) * nome h z pow n) sums f z pow m)                          (from 0)))"
#eval thm' "LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY" SessionMultiLib.PeriodicHolomorphic.«LIM_COMPLEX_DERIVATIVE_AT_IM_POSINFINITY»
  "|- forall f b.        f holomorphic_on {z | b < Im z} /\\        (exists B. eventually (\\z. norm (f z) <= B) at_im_posinfinity)        ==> (complex_derivative f --> Cx (&0)) at_im_posinfinity"
#eval thm' "QCOEFFICIENT_NUM_DILATION" SessionMultiLib.PeriodicHolomorphic.«QCOEFFICIENT_NUM_DILATION»
  "|- forall h f a b d.        &0 < h /\\        ~(d = 0) /\\        (forall z.             b < Im z ==> ((\\n. a n * nome h z pow n) sums f z) (from 0))        ==> (forall n.                 qcoefficient h (\\z. f (Cx (&d) * z)) n =                 (if d divides n then qcoefficient h f (n DIV d) else Cx (&0)))"

end T

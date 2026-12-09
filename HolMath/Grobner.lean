/- File: Grobner.lean
Generic Grobner basis algorithm.

Whatever the instantiation, it basically solves the universal theory of
the complex numbers, or equivalently something like the theory of all
commutative cancellation semirings with no nilpotent elements and having
characteristic zero.  We could do "all rings" by a more elaborate integer
version of Grobner bases, but I don't have any useful applications.

Original (c) Copyright, John Harrison 1998-2007
Lean4 translation by Chris Walton 2026 -/

import HolCore.Bool
import HolCore.Equal
import HolCore.Drule
import HolCore.Tactics
import HolCore.Itab
import HolCore.Simp
import HolCore.Parser
import HolCore.Printer
import HolCore.Nets
import HolCore.Theorems
import HolCore.IndDefs
import HolCore.Classic
import HolCore.Canon
import HolCore.Meson
import Std.Data.HashMap
import HolMath.Pair
import HolMath.Nums
import HolMath.Recursion
import HolMath.Arith
import HolMath.Wf
import HolMath.CalcNum
import HolMath.Normalizer
import HolMath.Base


namespace HolMath.Grobner

section Polynomials

open HolCore HolCore.Kernel HolCore.Basics HolCore.Lib HolCore.Bool HolCore.Equal
     HolCore.Drule HolCore.Tactics HolCore.Itab HolCore.Simp HolCore.Parser
     HolCore.Theorems HolCore.IndDefs HolCore.Classic HolCore.Canon


/- ---------------------------------------------------------------------- -/
/- Type for recording history, i.e. how a polynomial was obtained. The    -/
/- polynomials put in a basis are numbered: "Step(n,h)" is number n, with -/
/- history h, so that what is worked out from a history can be kept for   -/
/- each of them and used wherever it occurs.                              -/
/- ---------------------------------------------------------------------- -/

/-- `type history = Start of int | Mmul of (num * (int list)) * history
    | Add of history * history | Step of int * history` (grobner.ml 22-26). -/
inductive history where
  | Start : Int → history
  | Mmul  : (Rat × List Int) → history → history
  | Add   : history → history → history
  | Step  : Int → history → history
  deriving Inhabited, Repr

/-- A monomial: a coefficient paired with an exponent vector, whose first
    entry is the total degree.  The OCaml uses the bare pair type
    `num * int list`. -/
abbrev mon := Rat × List Int

/-- A canonical polynomial: a list of monomials in descending monomial order.
    The OCaml uses the bare list type `(num * int list) list`. -/
abbrev poly := List mon

/-- A polynomial paired with the history recording how it was derived.  The
    OCaml writes this pair inline as `(pol,hist)`. -/
abbrev polyh := poly × history

/-- A critical pair: the LCM of the two head monomials, and the two
    polynomials.  The OCaml writes it inline as `(l,(p1,p2))`. -/
abbrev cpair := mon × (polyh × polyh)

/- ---------------------------------------------------------------------- -/
/- Overall function; everything else is local.                            -/
/- ---------------------------------------------------------------------- -/
-- (`RING_AND_IDEAL_CONV` is the whole parametrized closure; this port
-- decomposes its local `let`s into the top-level defs that follow.)

/- ---------------------------------------------------------------------- -/
/- Monomial ordering. A monomial is the list of its total degree and then -/
/- the exponents of the variables, so that this need not add them up.     -/
/- The second function gives the monomial with all exponents zero.        -/
/- ---------------------------------------------------------------------- -/

/-- OCaml's polymorphic `<` on `int list`: lexicographic, with a proper
    prefix smaller. -/
def intListLt : List Int → List Int → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x1 :: o1, x2 :: o2 =>
      if x1 < x2 then true
      else if x1 == x2 then intListLt o1 o2
      else false

/-- `morder_lt m1 m2` (grobner.ml 40-42): total degree (the head of the
    list) first, then `tl m1 > tl m2` with OCaml's polymorphic comparison
    (`intListLt` with the arguments swapped).  `hd` fails on an empty list,
    so this is an `Except`. -/
def morder_lt (m1 m2 : List Int) : Except String Bool := do
  let n1 ← hd m1
  let n2 ← hd m2
  return n1 < n2 || n1 == n2 && intListLt (m2.drop 1) (m1.drop 1)

/-- `mconst vars = 0::map (fun v -> 0) vars` (grobner.ml 44). -/
def mconst (vars : List α) : List Int := 0 :: vars.map (fun _ => (0 : Int))

/- ---------------------------------------------------------------------- -/
/- Arithmetic on canonical polynomials.                                  -/
/- ---------------------------------------------------------------------- -/

/-- `grob_neg = map (fun (c,m) -> (minus_num c,m))` (grobner.ml 50). -/
def grob_neg (l : poly) : poly := l.map (fun (c, m) => (-c, m))

/-- `grob_add` (grobner.ml 52-61): merge two ordered polynomials, cancelling
    monomials whose coefficients sum to zero. -/
partial def grob_add : poly → poly → Except String poly
  | [], l2 => .ok l2
  | l1, [] => .ok l1
  | l1@(((c1, m1)) :: o1), l2@(((c2, m2)) :: o2) => do
      if m1 == m2 then
        let c := c1 + c2
        let rest ← grob_add o1 o2
        if c == num_0 then return rest else return (c, m1) :: rest
      else if ← morder_lt m2 m1 then
        return (c1, m1) :: (← grob_add o1 l2)
      else
        return (c2, m2) :: (← grob_add l1 o2)

/-- `grob_sub l1 l2 = grob_add l1 (grob_neg l2)` (grobner.ml 63). -/
def grob_sub (l1 l2 : poly) : Except String poly := grob_add l1 (grob_neg l2)

/-- `grob_mmul (c1,m1) (c2,m2) = (c1*/c2, map2 (+) m1 m2)` (grobner.ml 65).
    `map2` raises on length mismatch, so this is an `Except`. -/
def grob_mmul : mon → mon → Except String mon
  | (c1, m1), (c2, m2) => do
      let m ← map2 (· + ·) m1 m2
      return (c1 * c2, m)

/-- `grob_cmul cm pol = map (grob_mmul cm) pol` (grobner.ml 67). -/
def grob_cmul (cm : mon) (pol : poly) : Except String poly :=
  pol.mapM (fun m => grob_mmul cm m)

/-- `grob_mul` (grobner.ml 69-72). -/
partial def grob_mul : poly → poly → Except String poly
  | [], _ => .ok []
  | h1 :: t1, l2 => do grob_add (← grob_cmul h1 l2) (← grob_mul t1 l2)

/-- `grob_inv` (grobner.ml 74-79). -/
def grob_inv : poly → Except String poly
  | [(c, vs)] =>
      if vs.all (fun x => x == 0) then
        if c == num_0 then .error "grob_inv: division by zero"
        else .ok [(num_1 / c, vs)]
      else .error "grob_inv: non-constant divisor polynomial"
  | _ => .error "grob_inv: non-constant divisor polynomial"

/-- `grob_div` (grobner.ml 81-86). -/
def grob_div (l1 : poly) : poly → Except String poly
  | [(c, l)] =>
      if l.all (fun x => x == 0) then
        if c == num_0 then .error "grob_div: division by zero"
        else grob_cmul (num_1 / c, l) l1
      else .error "grob_div: non-constant divisor polynomial"
  | _ => .error "grob_div: non-constant divisor polynomial"

/-- `grob_pow` (grobner.ml 88-91). -/
partial def grob_pow (vars : List α) (l : poly) (n : Int) : Except String poly :=
  if n < 0 then .error "grob_pow: negative power"
  else if n == 0 then .ok [(num_1, mconst vars)]
  else do grob_mul l (← grob_pow vars l (n - 1))

/- ---------------------------------------------------------------------- -/
/- Monomial division operation.                                          -/
/- ---------------------------------------------------------------------- -/

/-- `mdiv` (grobner.ml 97-99).  Fails (`failwith "mdiv"`) if any exponent of
    the divisor exceeds the corresponding exponent of the dividend. -/
def mdiv : mon → mon → Except String mon
  | (c1, m1), (c2, m2) => do
      let m ← map2 (fun n1 n2 => (n1, n2)) m1 m2
      let es ← m.mapM (fun (n1, n2) =>
        if n1 < n2 then (.error "mdiv" : Except String Int) else .ok (n1 - n2))
      return (c1 / c2, es)

/- ---------------------------------------------------------------------- -/
/- Lowest common multiple of two monomials.                              -/
/- ---------------------------------------------------------------------- -/

/-- `mlcm (c1,m1) (c2,m2)` (grobner.ml 105-106): the maximum of the
    exponents, with their sum (the degree) put in front.  The coefficients
    are DISCARDED - the result always has coefficient 1. -/
def mlcm : mon → mon → Except String mon
  | (_, m1), (_, m2) => do
      let m ← map2 (fun a b => max a b) (← tl m1) (← tl m2)
      return (num_1, itlist (· + ·) m 0 :: m)

/- ---------------------------------------------------------------------- -/
/- Test if one monomial divides another.                                  -/
/- ---------------------------------------------------------------------- -/

/-- `mdivides m1 m2` (grobner.ml 112-115); true once either list runs out. -/
def mdivides : List Int → List Int → Bool
  | x1 :: o1, x2 :: o2 => x1 <= x2 && mdivides o1 o2
  | _, _ => true

/- ---------------------------------------------------------------------- -/
/- Reduce monomial cm by the first polynomial in a basis whose head       -/
/- monomial divides it, returning replacement for cm.                     -/
/- ---------------------------------------------------------------------- -/

/-- `reduceb cm basis` (grobner.ml 122-126).  `find` fails when no head
    monomial divides `cm`; `reduce` catches that. -/
def reduceb (cm : mon) (basis : List polyh) : Except String polyh := do
  let (pol, hpol) ← find (fun (ph : polyh) =>
      match ph.1 with
      | (_, m) :: _ => mdivides m cm.2
      | [] => false) basis
  let (c, m) ← mdiv cm (← hd pol)
  return (← grob_cmul (-c, m) (← tl pol), .Mmul (-c, m) hpol)

/- ---------------------------------------------------------------------- -/
/- Reduction of a polynomial (always picking largest monomial possible).  -/
/- ---------------------------------------------------------------------- -/

/-- `reduce basis (pol,hist)` (grobner.ml 132-139).  The OCaml uses
    `try ... with Failure _` as control flow: if `reduceb` fails on the leading
    monomial it recurses on the tail and conses the monomial back on; rendered
    here as a `match` on the `reduceb` result. -/
partial def reduce (basis : List polyh) : polyh → Except String polyh
  | ([], hist) => .ok ([], hist)
  | (cm :: ptl, hist) =>
      match reduceb cm basis with
      | .ok (q, hnew) => do
          reduce basis (← grob_add q ptl, .Add hnew hist)
      | .error _ => do
          let (q, hist') ← reduce basis (ptl, hist)
          return (cm :: q, hist')

/- ---------------------------------------------------------------------- -/
/- Check for orthogonality w.r.t. LCM.                                    -/
/- ---------------------------------------------------------------------- -/

/-- `orthogonal l p1 p2 = snd l = snd(grob_mmul (hd p1) (hd p2))`
    (grobner.ml 145-146). -/
def orthogonal (l : mon) (p1 p2 : poly) : Except String Bool := do
  let h1 ← hd p1
  let h2 ← hd p2
  let (_, m) ← grob_mmul h1 h2
  return l.2 == m

/- ---------------------------------------------------------------------- -/
/- Compute S-polynomial of two polynomials.                               -/
/- ---------------------------------------------------------------------- -/

/-- `spoly cm ph1 ph2` (grobner.ml 152-160): the S-polynomial of two
    polynomials, with its history record. -/
def spoly (cm : mon) : polyh → polyh → Except String polyh
  | ([], h), _ => .ok ([], h)
  | _, ([], h) => .ok ([], h)
  | (cm1 :: ptl1, his1), (cm2 :: ptl2, his2) => do
      let d1 ← mdiv cm cm1
      let d2 ← mdiv cm cm2
      let a ← grob_cmul d1 ptl1
      let b ← grob_cmul d2 ptl2
      let p ← grob_sub a b
      let d2h ← mdiv (-cm.1, cm.2) cm2
      return (p, .Add (.Mmul d1 his1) (.Mmul d2h his2))

/- ---------------------------------------------------------------------- -/
/- Make a polynomial monic.                                               -/
/- ---------------------------------------------------------------------- -/

/-- `monic (pol,hist)` (grobner.ml 166-170): scale a polynomial to make its
    leading coefficient 1, recording the scaling in the history. -/
def monic : polyh → Except String polyh
  | ([], hist) => .ok ([], hist)
  | (pol@((c', m') :: _), hist) => do
      let p := pol.map (fun (c, m) => (c / c', m))
      return (p, .Mmul (num_1 / c', m'.map (K 0)) hist)

/- ---------------------------------------------------------------------- -/
/- The most popular heuristic is to order critical pairs by LCM monomial. -/
/- ---------------------------------------------------------------------- -/

/-- `forder ((c1,m1),_) ((c2,m2),_) = morder_lt m1 m2` (grobner.ml 176).
    Since the port's `morder_lt` returns `Except String Bool` but `merge`
    and `mergesort` require a pure `Bool` comparator, we collapse an error
    (an empty monomial, which cannot occur: every monomial starts with its
    degree) to `false`. -/
def forder (a b : mon × β) : Bool :=
  match morder_lt a.1.2 b.1.2 with
  | .ok r => r
  | .error _ => false

/- ---------------------------------------------------------------------- -/
/- Test for hitting constant polynomial.                                  -/
/- ---------------------------------------------------------------------- -/

/-- `constant_poly p = length p = 1 && forall ((=) 0) (snd(hd p))`
    (grobner.ml 182-183). -/
def constant_poly (p : poly) : Bool :=
  match p with
  | [(_, m)] => m.all (fun x => x == 0)
  | _ => false

/- ---------------------------------------------------------------------- -/
/- Add a polynomial to a basis and its critical pairs to the list of the  -/
/- others, in the way of Gebauer and Moeller. A new pair is left out if   -/
/- the LCM of another new pair divides its LCM (they are taken in order,  -/
/- so it is enough to look at those kept so far, and of several with the  -/
/- same LCM just one is kept), and then so are those with orthogonal head -/
/- monomials. An old pair is left out if the new head monomial divides    -/
/- its LCM, unless that is also the LCM of the new polynomial with one of -/
/- its two. The polynomials whose head monomials the new one divides      -/
/- leave the basis: reduction would never use them again anyway, since it -/
/- takes the first polynomial that will do.                               -/
/- ---------------------------------------------------------------------- -/

/-- `update (basis,pairs) (p,_ as ph)` (grobner.ml 198-212).  The OCaml
    `orthogonal` test inside `partition` can raise (`hd`), so the flags are
    worked out first (left to right, as `partition` would test them) and the
    pairs then split by them; the `||` chain of the `oldcps` filter is
    short-circuited as in OCaml. -/
def update (bp : List polyh × List cpair) (ph : polyh) :
    Except String (List polyh × List cpair) := do
  let (basis, pairs) := bp
  let p := ph.1
  let hp ← hd p
  let m := hp.2
  let raw ← basis.mapM (fun (q : polyh) => do
    return ((← mlcm (← hd q.1) hp), (q, ph)))
  let flagged ← raw.mapM (fun (cp : cpair) => do
    return (← orthogonal cp.1 cp.2.1.1 p, cp))
  let (orthF, restF) := partition (fun (x : Bool × cpair) => x.1) flagged
  let orth := orthF.map (fun x => x.2)
  let rest := restF.map (fun x => x.2)
  let cps := rev_itlist (fun (cp : cpair) (cps : List cpair) =>
      if exists' (fun (cp' : cpair) => mdivides cp'.1.2 cp.1.2) cps then cps
      else cp :: cps) (mergesort forder rest) orth
  let newcps := rev (← chop_list (length cps - length orth) cps).1
  let oldcps ← pairs.filterM (fun (cp : cpair) => do
    let (l, (q1, q2)) := cp
    if !(mdivides m l.2) then return true
    if (← mlcm (← hd q1.1) hp).2 == l.2 then return true
    return (← mlcm (← hd q2.1) hp).2 == l.2)
  let basis' ← basis.filterM (fun (q : polyh) => do
    return !(mdivides m (← hd q.1).2))
  return (ph :: basis', merge forder oldcps newcps)

/- ---------------------------------------------------------------------- -/
/- Grobner basis algorithm; n is the number for the next new polynomial.  -/
/- ---------------------------------------------------------------------- -/


/-- grobner.ml prints its progress (`N basis elements and M critical pairs`,
    `Generating HOL version of proof`, `Translating certificate to HOL
    inferences`) unconditionally.  This flag, not in the OCaml, lets it be
    switched off; it defaults to `true`, HOL Light's behaviour.  The test suite
    sets it to `false` (HolTest/CommonTest.lean). -/
initialize grobner_messages : IO.Ref Bool ← IO.mkRef true

/-- `grobner_basis n (basis,pairs)` (grobner.ml 217-228).  Self-recursive.
    The OCaml prints diagnostic progress, which forces this into `IO`
    (wrapped in `Except` for the failing sub-operations). -/
partial def grobner_basis (n : Int) (bp : List polyh × List cpair) :
    ExceptT String IO (List polyh) := do
  let (basis, pairs) := bp
  -- OCaml diagnostic output.
  if ← grobner_messages.get then
    IO.print (s!"{length basis} basis elements and " ++
              s!"{length pairs} critical pairs")
    IO.println ""
  match pairs with
  | [] => return basis
  | (l, (p1, p2)) :: opairs =>
      let (sp, hist) ← liftExcept (do
        let sp1 ← spoly l p1 p2
        let sp2 ← reduce basis sp1
        monic sp2)
      if sp == [] then grobner_basis n (basis, opairs)
      else do
        let sph : polyh := (sp, .Step n hist)
        if constant_poly sp then return sph :: basis
        else do grobner_basis (n + 1) (← liftExcept (update (basis, opairs) sph))

/- ---------------------------------------------------------------------- -/
/- Interreduce initial polynomials.                                       -/
/- ---------------------------------------------------------------------- -/

/-- `grobner_interreduce rpols ipols` (grobner.ml 234-239).  Self-recursive.
    On the empty `ipols` it returns `map monic (rev rpols)`. -/
partial def grobner_interreduce (rpols ipols : List polyh) :
    Except String (List polyh) :=
  match ipols with
  | [] => (rev rpols).mapM monic
  | p :: ps => do
      let p' ← reduce (rpols ++ ps) p
      if p'.1 == [] then grobner_interreduce rpols ps
      else grobner_interreduce (p' :: rpols) ps

/- ---------------------------------------------------------------------- -/
/- Overall function. The initial polynomials keep their order in the      -/
/- basis (the last one is added to it first).                             -/
/- ---------------------------------------------------------------------- -/

/-- `grobner pols` (grobner.ml 246-251).  `map2 (fun p n -> p,Start n) pols
    (0--(length pols - 1))` pairs each polynomial with a `Start` history
    indexed by its position; the interreduced polynomials are numbered with
    `Step`, and `itlist (C update) bas ([],[])` adds them to the basis, the
    last one first. -/
def grobner (pols : List poly) : ExceptT String IO (List polyh) := do
  let (nbas, bp) ← liftExcept (do
    let idxs := upto 0 (Int.ofNat (length pols) - 1)
    let npols ← map2 (fun p n => (p, history.Start n)) pols idxs
    let phists := filter (fun (x : polyh) => x.1 != []) npols
    let bas0 ← grobner_interreduce [] (← phists.mapM monic)
    let bas ← map2 (fun (ph : polyh) k => (ph.1, history.Step k ph.2)) bas0
      (upto 0 (Int.ofNat (length bas0) - 1))
    let bp ← itlistM (fun (ph : polyh) acc => update acc ph) bas ([], [])
    return (length bas, bp))
  grobner_basis (Int.ofNat nbas) bp

/- ---------------------------------------------------------------------- -/
/- Get proof of contradiction from Grobner basis.                         -/
/- ---------------------------------------------------------------------- -/

/-- `grobner_refute pols` (grobner.ml 257-259): run `grobner`, then
    `snd(find (fun (p,h) -> length p = 1 && forall ((=)0) (snd(hd p))) gb)`,
    i.e. the history of the constant polynomial witnessing contradiction. -/
def grobner_refute (pols : List poly) : ExceptT String IO history := do
  let gb ← grobner pols
  let (_, h) ← liftExcept (find (fun (ph : polyh) => constant_poly ph.1) gb)
  return h

/- ---------------------------------------------------------------------- -/
/- Turn proof into a certificate as sum of multipliers. Those for each    -/
/- numbered polynomial are worked out once, however often it is used.     -/
/- ---------------------------------------------------------------------- -/

/-- The cache of `resolve_proof`: the certificate worked out for each
    numbered polynomial (the OCaml `Hashtbl`). -/
abbrev ResolveCache := Std.HashMap Int (List (Int × poly))

/-- The local `resolve` of `resolve_proof` (grobner.ml 268-286).
    `Start(-1)` is a SENTINEL (the negated goal) yielding the empty
    certificate; `Start m` yields `[m,[num_1,mconst vars]]`; `Step(k,lin)` is
    looked up in the cache, and worked out and added to it if absent.  The
    `Add` case unions the domains via `setify(union (map fst lis1) (map fst
    lis2))`, looking each key up with `try assoc n lis1 with Failure _ -> []`.
    `vars` is a `List term` - only its LENGTH is used.  OCaml leaves the
    order of `let lis1 = .. and lis2 = ..` open; it only decides the order
    in which the cache is filled, not any result. -/
partial def resolve (vars : List term) :
    history → StateT ResolveCache (Except String) (List (Int × poly))
  | .Start (-1) => pure []
  | .Start m => pure [(m, [(num_1, mconst vars)])]
  | .Step k lin => do
      match (← get).get? k with
      | some lis => pure lis
      | none =>
          let lis ← resolve vars lin
          modify (fun c => c.insert k lis)
          pure lis
  | .Mmul pol lin => do
      let lis ← resolve vars lin
      StateT.lift (lis.mapM (fun (n, p) => do return (n, ← grob_cmul pol p)) : Except String _)
  | .Add lin1 lin2 => do
      let lis1 ← resolve vars lin1
      let lis2 ← resolve vars lin2
      let dom := setify (union (lis1.map (fun x => x.1)) (lis2.map (fun x => x.1)))
      StateT.lift (dom.mapM (fun n => do
        let a := match assoc n lis1 with | .ok v => v | .error _ => []
        let b := match assoc n lis2 with | .ok v => v | .error _ => []
        return (n, ← grob_add a b)) : Except String _)

/-- `resolve_proof vars prf` (grobner.ml 266-287): `resolve` with a fresh
    cache. -/
def resolve_proof (vars : List term) (prf : history) :
    Except String (List (Int × poly)) :=
  (resolve vars prf).run' {}

/- ---------------------------------------------------------------------- -/
/- Run the procedure and produce Weak Nullstellensatz certificate.        -/
/- ---------------------------------------------------------------------- -/

/-- `grobner_weak vars pols` (grobner.ml 291-295).  `l = itlist (itlist
    (lcm_num o denominator o fst) o snd) cert num_1` clears denominators.
    Note: `denominator` returns `Int` while `lcm_num` takes `Rat`, so the
    denominator is converted to `Rat` (via `Rat.ofInt`) before the lcm; the
    composition `lcm_num o denominator o fst` is written as an explicit
    lambda. -/
def grobner_weak (vars : List term) (pols : List poly) :
    ExceptT String IO (Rat × List (Int × poly)) := do
  let prf ← grobner_refute pols
  let cert ← liftExcept (resolve_proof vars prf)
  let l : Rat :=
    itlist (fun (ip : Int × poly) acc =>
      itlist (fun (dm : mon) a =>
        lcm_num (Rat.ofInt (denominator dm.1)) a) ip.2 acc) cert num_1
  let out := cert.map (fun (i, p) => (i, p.map (fun (d, m) => (l * d, m))))
  return (l, out)

/- ---------------------------------------------------------------------- -/
/- Prove polynomial is in ideal generated by others, using Grobner basis. -/
/- ---------------------------------------------------------------------- -/

/-- `grobner_ideal vars pols pol` (grobner.ml 301-304): reduce `grob_neg pol`
    (with the `Start(-1)` sentinel history) by the Grobner basis of `pols`;
    if the residue is non-empty the polynomial is NOT in the ideal (failure
    `"grobner_ideal: not in the ideal"`), otherwise resolve the history into a
    certificate. -/
def grobner_ideal (vars : List term) (pols : List poly) (pol : poly) :
    ExceptT String IO (List (Int × poly)) := do
  let gb ← grobner pols
  let (pol', h) ← liftExcept (reduce gb (grob_neg pol, history.Start (-1)))
  if pol' != [] then throw "grobner_ideal: not in the ideal"
  else liftExcept (resolve_proof vars h)

/- ---------------------------------------------------------------------- -/
/- Produce Strong Nullstellensatz certificate for a power of pol.         -/
/- ---------------------------------------------------------------------- -/

/-- `grobner_strong vars pols pol` (grobner.ml 310-327).  `vars' = (concl
    TRUTH)::vars` uses the TERM `T` (`concl TRUTH`, passed in as `truth`) as a
    dummy extra variable, so only its presence in the length of `vars'`
    matters; its exponent is the second entry of a monomial, after the
    degree.  Transcribes `grob_z`, `grob_1`, `augment`, `pols'`/`pol'`,
    `allpols`, the `d` computation, `transform_monomial`,
    `transform_polynomial`, and the `cert'` filter
    (`filter (fun (k,_) -> k <> 0)` then `c-1`).  The `o` compositions
    (`max o hd o tl o snd`, `grob_add o transform_monomial`) are written as
    explicit lambdas. -/
def grobner_strong (truth : term) (vars : List term) (pols : List poly)
    (pol : poly) : ExceptT String IO (Int × Rat × List (Int × poly)) := do
  if pol == [] then return (1, num_1, [])
  else
    let vars' := truth :: vars
    let grob_z : poly := [(num_1, (1 : Int) :: (1 : Int) :: vars.map (K 0))]
    let grob_1 : poly := [(num_1, mconst vars')]
    let augment : poly → Except String poly := fun p =>
      p.mapM (fun (c, m) => do return (c, (← hd m) :: (0 : Int) :: (← tl m)))
    let (pols', pol') ← liftExcept (do
      return (← pols.mapM augment, ← augment pol))
    let allpols ← liftExcept (do
      let zp ← grob_mul grob_z pol'
      let allpols0 ← grob_sub zp grob_1
      return allpols0 :: pols')
    let (l, cert) ← grobner_weak vars' allpols
    -- d = itlist (itlist (max o hd o tl o snd) o snd) cert 0
    let d : Int ← liftExcept (
      itlistM (fun (ip : Int × poly) acc =>
        itlistM (fun (dm : mon) a => do
          return max (← hd (← tl dm.2)) a) ip.2 acc) cert 0)
    -- transform_monomial (c,m) = let k = hd(tl m) in
    --   grob_cmul (c,(hd m - k)::tl(tl m)) (grob_pow vars pol (d - k))
    let transform_monomial : mon → Except String poly := fun (c, m) => do
      let k ← hd (← tl m)
      let gp ← grob_pow vars pol (d - k)
      grob_cmul (c, ((← hd m) - k) :: (← tl (← tl m))) gp
    -- transform_polynomial q = itlist (grob_add o transform_monomial) q []
    let transform_polynomial : poly → Except String poly := fun q =>
      q.foldr (fun (m : mon) acc => do grob_add (← transform_monomial m) (← acc))
        (.ok [])
    let cert' ← liftExcept (do
      let filtered := filter (fun (kp : Int × poly) => kp.1 != 0) cert
      filtered.mapM (fun (c, q) => do
        return (c - 1, ← transform_polynomial q)))
    return (d, l, cert')

/- ---------------------------------------------------------------------- -/
/- Overall parametrized universal procedure for (semi)rings.              -/
/- We return an IDEAL_CONV and the actual ring prover.                    -/
/- ---------------------------------------------------------------------- -/

end Polynomials

section

open HolCore HolCore.Basics
open HolCore.Lib hiding rev end_itlist F_F
open HolCore.Kernel hiding ASSUME INST INST_TYPE TRANS EQ_MP MK_COMB
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Bool (BoolThms mk_neg mk_conj mk_disj mk_imp list_mk_forall list_mk_conj is_iff mk_exists)
open HolCore.Classic (ClassThms)
open HolCore.Theorems (TheoremThms DSLThms)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal THEN)
open HolCore.Parser (parse_term)
open HolLight HolLight.Syntax

/-- `pth_step` (grobner.ml 336-352). -/
def pth_step [HolBase] (DE_MORGAN_THM CONTRAPOS_THM : thm) :
    ExceptT String IO thm := do
  prove
   r"!(add:A->A->A) (mul:A->A->A) (n0:A).
          (!x. mul n0 x = n0) /\
          (!x y z. (add x y = add x z) <=> (y = z)) /\
          (!w x y z. (add (mul w y) (mul x z) = add (mul w z) (mul x y)) <=>
                     (w = x) \/ (y = z))
          ==> (!a b c d. ~(a = b) /\ ~(c = d) <=>
                         ~(add (mul a c) (mul b d) =
                           add (mul a d) (mul b c))) /\
              (!n a b c d. ~(n = n0)
                           ==> (a = b) /\ ~(c = d)
                               ==> ~(add a (mul n c) = add b (mul n d)))"
   (← do
    -- `SPECL [`n0:A`; `n:A`; `d:A`; `c:A`]` is built once, with the tactic
    -- (the list right to left), not for each assumption FIRST_X_ASSUM tries.
    let c ← q r"c:A"
    let d ← q r"d:A"
    let n ← q r"n:A"
    let n0 ← q r"n0:A"
    pure
     (REPEAT GEN_TAC THEN STRIP_TAC THEN
      ASM_REWRITE_TAC [← GSYM DE_MORGAN_THM] THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM (fun th => tactic_of do
        pure (MP_TAC (← SPECL [n0, n, d, c] th))) THEN
      ONCE_REWRITE_TAC [← GSYM CONTRAPOS_THM] THEN ASM_SIMP_TAC []))

end

section

open HolCore HolCore.Basics
open HolCore.Lib hiding rev end_itlist F_F
open HolCore.Kernel hiding ASSUME INST INST_TYPE TRANS EQ_MP MK_COMB
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Bool (BoolThms mk_neg mk_conj mk_disj mk_imp list_mk_forall list_mk_conj is_iff mk_exists)
open HolCore.Classic (ClassThms)
open HolCore.Theorems (TheoremThms DSLThms)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal THEN)
open HolCore.Parser (parse_term)
open HolLight HolLight.Syntax


/-- The parameter-independent values `RING_AND_IDEAL_CONV` builds once, before
    `fun parms -> ...` (grobner.ml 334-352): `pth_step`, `FINAL_RULE` and
    `false_tm`. -/
structure GrobnerGlobals where
  pth_step   : thm
  FINAL_RULE : thm → IO (Except String thm)
  false_tm   : term

instance : Inhabited GrobnerGlobals := ⟨⟨default, fun _ => pure (.error ""), default⟩⟩

/-- Build `GrobnerGlobals` (grobner.ml 334-352), in the `let ... and ...`
    order. -/
@[nospecialize]
def setupGrobnerGlobals [HolBase] (DE_MORGAN_THM CONTRAPOS_THM : thm) :
    ExceptT String IO GrobnerGlobals := do
  let pth_step ← pth_step DE_MORGAN_THM CONTRAPOS_THM
  let finalTaut ← TAUT (← q r"(p ==> F) ==> (~q = p) ==> q")
  let FINAL_RULE : thm → IO (Except String thm) := fun th => (MATCH_MP finalTaut th).run
  let false_tm ← q r"F"
  return { pth_step, FINAL_RULE, false_tm }

/-- `refute_disj rfn tm` (grobner.ml 353-357).  OCaml evaluates
    `DISJ_CASES (ASSUME tm) (refute_disj rfn l) (refute_disj rfn r)` right to
    left. -/
partial def refute_disj [HolBase] (rfn : ioconv) : ioconv
  | tm@(.Comb (.Comb (.Const "\\/" _) l) r) => ExceptT.run do
      let rth ← ExceptT.mk (refute_disj rfn r)
      let lth ← ExceptT.mk (refute_disj rfn l)
      DISJ_CASES (← ASSUME tm) lth rth
  | tm => rfn tm

/- ---------------------------------------------------------------------- -/
/- The 13-component parameter tuple (grobner.ml 358-361).                 -/
/- ---------------------------------------------------------------------- -/

/-- The `fun (ring_dest_const,ring_mk_const,RING_EQ_CONV, ring_neg_tm,
    ring_add_tm,ring_sub_tm, ring_inv_tm,ring_mul_tm,ring_div_tm,ring_pow_tm,
    RING_INTEGRAL,RABINOWITSCH_THM,RING_NORMALIZE_CONV) -> ...` parameter tuple
    (grobner.ml 358-361), fields in the OCaml order. -/
structure RingParms where
  ring_dest_const     : term → Except String Rat
  ring_mk_const       : Rat → Except String term
  RING_EQ_CONV        : ioconv
  ring_neg_tm         : term
  ring_add_tm         : term
  ring_sub_tm         : term
  ring_inv_tm         : term
  ring_mul_tm         : term
  ring_div_tm         : term
  ring_pow_tm         : term
  RING_INTEGRAL       : thm
  RABINOWITSCH_THM    : thm
  RING_NORMALIZE_CONV : ioconv
  deriving Inhabited

/-- `INITIAL_CONV` (grobner.ml 362-379).  Both rewrite nets are built here,
    once per parameter tuple. -/
def INITIAL_CONV [HolBase] (K : RingParms)
    (PRESIMP_CONV CONDS_ELIM_CONV NNF_CONV : ioconv)
    (AND_FORALL_THM LEFT_AND_FORALL_THM RIGHT_AND_FORALL_THM
     LEFT_OR_FORALL_THM RIGHT_OR_FORALL_THM OR_EXISTS_THM
     LEFT_OR_EXISTS_THM RIGHT_OR_EXISTS_THM LEFT_AND_EXISTS_THM
     RIGHT_AND_EXISTS_THM : thm) : ExceptT String IO ioconv := do
  let finalLink ← GEN_REWRITE_CONV_NET REDEPTH_CONV
      [AND_FORALL_THM, LEFT_AND_FORALL_THM, RIGHT_AND_FORALL_THM,
       LEFT_OR_FORALL_THM, RIGHT_OR_FORALL_THM, OR_EXISTS_THM,
       LEFT_OR_EXISTS_THM, RIGHT_OR_EXISTS_THM, LEFT_AND_EXISTS_THM,
       RIGHT_AND_EXISTS_THM]
  let rabLink ←
    if is_iff (strip_forall (concl K.RABINOWITSCH_THM)).2
    then GEN_REWRITE_CONV_NET ONCE_DEPTH_CONV [K.RABINOWITSCH_THM]
    else pure ALL_CONV
  return TOP_DEPTH_CONV BETA_CONV THENC
         PRESIMP_CONV THENC
         CONDS_ELIM_CONV THENC
         NNF_CONV THENC
         rabLink THENC
         finalLink

/- ---------------------------------------------------------------------- -/
/- The ring destructors and constructors (grobner.ml 381-394).            -/
/- ---------------------------------------------------------------------- -/

/-- `ring_dest_neg` (grobner.ml 381-383). -/
def ring_dest_neg (K : RingParms) (t : term) : Except String term := do
  let (l, r) ← dest_comb t
  if l == K.ring_neg_tm then .ok r else failwith "ring_dest_neg"

/-- `ring_dest_inv` (grobner.ml 384-386). -/
def ring_dest_inv (K : RingParms) (t : term) : Except String term := do
  let (l, r) ← dest_comb t
  if l == K.ring_inv_tm then .ok r else failwith "ring_dest_inv"

/-- `ring_dest_add = dest_binop ring_add_tm` (grobner.ml 387). -/
def ring_dest_add (K : RingParms) : term → Except String (term × term) :=
  dest_binop K.ring_add_tm

/-- `ring_dest_sub = dest_binop ring_sub_tm` (grobner.ml 389). -/
def ring_dest_sub (K : RingParms) : term → Except String (term × term) :=
  dest_binop K.ring_sub_tm

/-- `ring_dest_mul = dest_binop ring_mul_tm` (grobner.ml 390). -/
def ring_dest_mul (K : RingParms) : term → Except String (term × term) :=
  dest_binop K.ring_mul_tm

/-- `ring_dest_div = dest_binop ring_div_tm` (grobner.ml 392). -/
def ring_dest_div (K : RingParms) : term → Except String (term × term) :=
  dest_binop K.ring_div_tm

/-- `ring_dest_pow = dest_binop ring_pow_tm` (grobner.ml 393). -/
def ring_dest_pow (K : RingParms) : term → Except String (term × term) :=
  dest_binop K.ring_pow_tm

/-- `ring_mk_add = mk_binop ring_add_tm` (grobner.ml 388). -/
def ring_mk_add (K : RingParms) (a b : term) : Except String term := do
  (← mk_binop K.ring_add_tm a) b

/-- `ring_mk_mul = mk_binop ring_mul_tm` (grobner.ml 391). -/
def ring_mk_mul (K : RingParms) (a b : term) : Except String term := do
  (← mk_binop K.ring_mul_tm a) b

/-- `ring_mk_pow = mk_binop ring_pow_tm` (grobner.ml 394). -/
def ring_mk_pow (K : RingParms) (a b : term) : Except String term := do
  (← mk_binop K.ring_pow_tm a) b

/- ---------------------------------------------------------------------- -/
/- grobvars, grobify_term, grobify_equation(s) (grobner.ml 395-447).      -/
/- ---------------------------------------------------------------------- -/

/-- `grobvars tm acc` (grobner.ml 395-410). -/
partial def grobvars (K : RingParms) (tm : term) (acc : List term) : List term :=
  let rnd := match rand tm with | .ok r => r | .error _ => tm
  let lhd := match lhand tm with | .ok l => l | .error _ => tm
  if can K.ring_dest_const tm then acc
  else if can (ring_dest_neg K) tm then grobvars K rnd acc
  else if can (ring_dest_pow K) tm && HolMath.Nums.is_numeral rnd then grobvars K lhd acc
  else if can (ring_dest_add K) tm || can (ring_dest_sub K) tm ||
          can (ring_dest_mul K) tm then
    grobvars K lhd (grobvars K rnd acc)
  else if can (ring_dest_inv K) tm then
    let gvs := grobvars K rnd []
    if gvs == [] then acc else tm :: acc
  else if can (ring_dest_div K) tm then
    let lvs := grobvars K lhd acc
    let gvs := grobvars K rnd []
    if gvs == [] then lvs else tm :: acc
  else tm :: acc

/-- `grobify_term vars tm` (grobner.ml 411-437).  Each OCaml `try` covers
    the whole level, including the recursive calls, so any failure in a
    level falls through to the next one. -/
partial def grobify_term (K : RingParms) (vars : List term) (tm : term) :
    Except String poly :=
  let orElse (a : Except String poly) (b : Unit → Except String poly) : Except String poly :=
    match a with | .ok p => .ok p | .error _ => b ()
  orElse (if mem tm vars then .ok [(num_1, 1 :: vars.map (fun i => if i == tm then (1 : Int) else 0))]
          else failwith "") fun _ =>
  orElse (do let x ← K.ring_dest_const tm
             if x == num_0 then .ok [] else .ok [(x, mconst vars)]) fun _ =>
  orElse (do return grob_neg (← grobify_term K vars (← ring_dest_neg K tm))) fun _ =>
  orElse (do grob_inv (← grobify_term K vars (← ring_dest_inv K tm))) fun _ =>
  orElse (do let (l, r) ← ring_dest_add K tm
             grob_add (← grobify_term K vars l) (← grobify_term K vars r)) fun _ =>
  orElse (do let (l, r) ← ring_dest_sub K tm
             grob_sub (← grobify_term K vars l) (← grobify_term K vars r)) fun _ =>
  orElse (do let (l, r) ← ring_dest_mul K tm
             grob_mul (← grobify_term K vars l) (← grobify_term K vars r)) fun _ =>
  orElse (do let (l, r) ← ring_dest_div K tm
             grob_div (← grobify_term K vars l) (← grobify_term K vars r)) fun _ =>
  orElse (do let (l, r) ← ring_dest_pow K tm
             grob_pow vars (← grobify_term K vars l) (← HolMath.Nums.dest_small_numeral r)) fun _ =>
  failwith "grobify_term: unknown or invalid term"

/-- `grobify_equation vars tm` (grobner.ml 438-440). -/
def grobify_equation (K : RingParms) (vars : List term) (tm : term) :
    Except String poly := do
  let (l, r) ← dest_eq tm
  grob_sub (← grobify_term K vars l) (← grobify_term K vars r)

/-- `grobify_equations tm` (grobner.ml 441-447).  `x < y` is OCaml's
    polymorphic `<` on terms (see `Normalizer.variable_order`). -/
def grobify_equations (K : RingParms) (tm : term) :
    Except String (List term × List poly) := do
  let cjs := conjuncts tm
  let rawvars := itlist (fun eq a =>
      grobvars K (match lhand eq with | .ok l => l | .error _ => eq)
        (grobvars K (match rand eq with | .ok r => r | .error _ => eq) a))
    cjs []
  let vars := sort (fun x y => compare x y == Ordering.lt) (setify rawvars)
  return (vars, ← cjs.mapM (grobify_equation K vars))

/-- `holify_polynomial` (grobner.ml 448-459). -/
def holify_polynomial (K : RingParms) (Nm : HolMath.Nums.NumeralConsts)
    (vars : List term) (p : poly) : Except String term := do
  let holify_varpow : term × Int → Except String term := fun (v, n) =>
    if n == 1 then .ok v
    else do ring_mk_pow K v (← HolMath.Nums.mk_small_numeral Nm n)
  let holify_monomial : mon → Except String term := fun (c, m) => do
    let xps ← (filter (fun (vn : term × Int) => vn.2 != 0) (← zip vars (← tl m))).mapM holify_varpow
    end_itlistM (ring_mk_mul K) ((← K.ring_mk_const c) :: xps)
  if p == [] then K.ring_mk_const num_0
  else end_itlistM (ring_mk_add K) (← p.mapM holify_monomial)

/-- What `RING_AND_IDEAL_CONV` builds from the parameter tuple before
    `execute_proof` (grobner.ml 362-465): `INITIAL_CONV`, `pth_idom`,
    `pth_ine`, `NOT_EQ_01`, plus the inputs the procedures read. -/
structure RingCtx where
  K            : RingParms
  Nm           : HolMath.Nums.NumeralConsts
  G            : GrobnerGlobals
  truth        : term
  WEAK_DNF_CONV : ioconv
  INITIAL_CONV : ioconv
  pth_idom     : thm
  pth_ine      : thm
  NOT_EQ_01    : thm
  deriving Inhabited

/-- `PROVE_NZ n = EQF_ELIM(RING_EQ_CONV (mk_eq(ring_mk_const n,ring_mk_const
    num_0)))` (grobner.ml 461-462).  OCaml evaluates `mk_eq`'s pair right to
    left. -/
def PROVE_NZ [HolBase] (K : RingParms) (n : Rat) : ExceptT String IO thm := do
  let c0 ← liftExcept (K.ring_mk_const num_0)
  let cn ← liftExcept (K.ring_mk_const n)
  EQF_ELIM (← ExceptT.mk (K.RING_EQ_CONV (safe_mk_eq cn c0)))

/-- Build the `RingCtx` (grobner.ml 362-465), in OCaml order:
    `INITIAL_CONV`, then `CONJ_PAIR(MATCH_MP pth_step RING_INTEGRAL)`, then
    `NOT_EQ_01 = PROVE_NZ num_1`. -/
@[nospecialize]
def setupRingCtx [HolBase] (G : GrobnerGlobals) (Nm : HolMath.Nums.NumeralConsts)
    (truth : term) (PRESIMP_CONV CONDS_ELIM_CONV NNF_CONV WEAK_DNF_CONV : ioconv)
    (AND_FORALL_THM LEFT_AND_FORALL_THM RIGHT_AND_FORALL_THM
     LEFT_OR_FORALL_THM RIGHT_OR_FORALL_THM OR_EXISTS_THM
     LEFT_OR_EXISTS_THM RIGHT_OR_EXISTS_THM LEFT_AND_EXISTS_THM
     RIGHT_AND_EXISTS_THM : thm) (K : RingParms) : ExceptT String IO RingCtx := do
  let INITIAL_CONV ← INITIAL_CONV K PRESIMP_CONV CONDS_ELIM_CONV NNF_CONV
    AND_FORALL_THM LEFT_AND_FORALL_THM RIGHT_AND_FORALL_THM
    LEFT_OR_FORALL_THM RIGHT_OR_FORALL_THM OR_EXISTS_THM
    LEFT_OR_EXISTS_THM RIGHT_OR_EXISTS_THM LEFT_AND_EXISTS_THM RIGHT_AND_EXISTS_THM
  let (pth_idom, pth_ine) ← CONJ_PAIR (← MATCH_MP G.pth_step K.RING_INTEGRAL)
  let NOT_EQ_01 ← PROVE_NZ K num_1
  return { K, Nm, G, truth, WEAK_DNF_CONV, INITIAL_CONV, pth_idom, pth_ine, NOT_EQ_01 }

/-- `IDOM_RULE = CONV_RULE(REWR_CONV pth_idom)` (grobner.ml 460). -/
def IDOM_RULE [HolBase] (R : RingCtx) : thm → ExceptT String IO thm :=
  CONV_RULE (REWR_CONV R.pth_idom)

/-- `INE_RULE n = MATCH_MP(MATCH_MP pth_ine (PROVE_NZ n))` (grobner.ml 464). -/
def INE_RULE [HolBase] (R : RingCtx) (n : Rat) (th : thm) : ExceptT String IO thm := do
  MATCH_MP (← MATCH_MP R.pth_ine (← PROVE_NZ R.K n)) th

/-- `MK_ADD th1 th2 = MK_COMB(AP_TERM ring_add_tm th1,th2)` (grobner.ml 465). -/
def MK_ADD [HolBase] (K : RingParms) (th1 th2 : thm) : ExceptT String IO thm := do
  MK_COMB (← AP_TERM K.ring_add_tm th1, th2)

/-- `MK_SUM ths` (grobner.ml 468-473): the sum of equations, as a balanced
    tree so that normalizing it adds up polynomials of similar sizes.  OCaml
    evaluates `MK_ADD (MK_SUM ths1) (MK_SUM ths2)` right to left. -/
partial def MK_SUM [HolBase] (K : RingParms) : List thm → ExceptT String IO thm
  | [] => do return REFL (← liftExcept (K.ring_mk_const num_0))
  | [th] => pure th
  | ths => do
      let (ths1, ths2) ← liftExcept (chop_list (length ths / 2) ths)
      let s2 ← MK_SUM K ths2
      let s1 ← MK_SUM K ths1
      MK_ADD K s1 s2

/- ---------------------------------------------------------------------- -/
/- execute_proof (grobner.ml 474-512).  HOL proof along a derivation.     -/
/- Each numbered polynomial is proved zero once, by normalizing the sum   -/
/- of the monomial multiples of earlier ones that its history gives. The  -/
/- multipliers are made integers, so what is proved zero is the           -/
/- polynomial times the number kept with the theorem. An equation is      -/
/- normalized only if the derivation uses it.                             -/
/- ---------------------------------------------------------------------- -/

/-- `linearize cm prf acc` (grobner.ml 490-494), local to `execute_proof`:
    the monomial multiples of numbered (or initial) polynomials that a
    history adds up, the multipliers multiplied out. -/
partial def linearize (cm : mon) : history → List (mon × history) →
    Except String (List (mon × history))
  | .Add p1 p2, acc => do linearize cm p2 (← linearize cm p1 acc)
  | .Mmul cm' p, acc => do linearize (← grob_mmul cm cm') p acc
  | prf, acc => .ok ((cm, prf) :: acc)

mutual

/-- `run_proof prf` (grobner.ml 496-502), local to `execute_proof`.
    `initpol m` is `Lazy.force(el m initpols)`; `cache` is the OCaml
    `Hashtbl` from the number of a polynomial to its scale and theorem. -/
partial def run_proof [HolBase] (R : RingCtx) (vars : List term)
    (initpol : Int → ExceptT String IO thm)
    (cache : IO.Ref (Std.HashMap Int (Rat × thm))) :
    history → ExceptT String IO (Rat × thm)
  | .Start m => do return (num_1, ← initpol m)
  | .Step k p => do
      match (← cache.get).get? k with
      | some dth => return dth
      | none =>
          let dth ← run_step R vars initpol cache p
          cache.modify (fun c => c.insert k dth)
          return dth
  | prf => run_step R vars initpol cache prf

/-- `run_step prf` (grobner.ml 503-511), local to `execute_proof`.  `map`
    runs left to right, as HOL Light's `map` does. -/
partial def run_step [HolBase] (R : RingCtx) (vars : List term)
    (initpol : Int → ExceptT String IO thm)
    (cache : IO.Ref (Std.HashMap Int (Rat × thm))) (prf : history) :
    ExceptT String IO (Rat × thm) := do
  let K := R.K
  let lin0 ← liftExcept (linearize (num_1, mconst vars) prf [])
  let lin ← lin0.mapM (fun (x : mon × history) => do
    let ((c, m), p) := x
    let (d, th) ← run_proof R vars initpol cache p
    return (((c / d, m) : mon), th))
  let d : Rat := itlist (fun (x : mon × thm) a =>
    lcm_num (Rat.ofInt (denominator x.1.1)) a) lin num_1
  let MUL_RULE : mon × thm → ExceptT String IO thm := fun ((c, m), th) => do
    AP_TERM (← liftExcept (mk_comb K.ring_mul_tm
      (← liftExcept (holify_polynomial K R.Nm vars [(c * d, m)])))) th
  return (d, ← CONV_RULE (BINOP_CONV K.RING_NORMALIZE_CONV)
                (← MK_SUM K (← lin.mapM MUL_RULE)))

end

/-- `execute_proof vars eths prf` (grobner.ml 479-512).  The `lazy`
    normalizations of the equations are kept in a cache by index, filled
    the first time an equation is used. -/
def execute_proof [HolBase] (R : RingCtx) (vars : List term) (eths : List thm)
    (prf : history) : ExceptT String IO thm := do
  let K := R.K
  let (x, th1) ← (SPEC_VAR (← CONJUNCT1 (← CONJUNCT2 K.RING_INTEGRAL)))
  let (_y, th2) ← (SPEC_VAR th1)
  let (z, th3) ← (SPEC_VAR th2)
  let SUB_EQ_RULE := GEN_REWRITE_RULE id
    [← SYM (← INST [(← liftExcept (mk_comb K.ring_neg_tm z), x)] th3)]
  let initcache ← IO.mkRef ({} : Std.HashMap Int thm)
  let initpol (m : Int) : ExceptT String IO thm := do
    -- `el` of a negative index fails in OCaml (it runs off the list).
    if m < 0 then throw "tl"
    let th ← liftExcept (Lib.el m.toNat eths)
    match (← initcache.get).get? m with
    | some th' => return th'
    | none =>
        let th' ← CONV_RULE (BINOP_CONV K.RING_NORMALIZE_CONV) (← SUB_EQ_RULE th)
        initcache.modify (fun c => c.insert m th')
        return th'
  if ← grobner_messages.get then IO.println "Generating HOL version of proof"
  let cache ← IO.mkRef ({} : Std.HashMap Int (Rat × thm))
  let (_, th) ← run_proof R vars initpol cache prf
  CONV_RULE K.RING_EQ_CONV th

/-- `end_itlist` with a monadic step. -/
partial def endItlistM {α : Type} (f : α → α → ExceptT String IO α) :
    List α → ExceptT String IO α
  | [] => throw "end_itlist"
  | [x] => pure x
  | x :: xs => do f x (← endItlistM f xs)

/-- `REFUTE tm` (grobner.ml 513-567).  The OCaml rebinds `l` at the end
    (`let l,r = dest_eq(rand(concl th4))`); the certificate multiplier is
    `certL` here and the new left-hand side `l`. -/
def REFUTE [HolBase] (R : RingCtx) : ioconv := fun tm => ExceptT.run do
  let K := R.K
  if tm == R.G.false_tm then return ← ASSUME tm
  let (nths0, eths0) := partition (is_neg o concl) (CONJUNCTS (← ASSUME tm))
  let nths := filter (fun th => match rand (concl th) with
                                | .ok r => is_eq r | .error _ => false) nths0
  let eths := filter (is_eq o concl) eths0
  if eths == [] then
    let th1 ← endItlistM (fun th1 th2 => do IDOM_RULE R (← CONJ th1 th2)) nths
    let th2 ← CONV_RULE (RAND_CONV (BINOP_CONV K.RING_NORMALIZE_CONV)) th1
    let (l, _r) ← liftExcept (do dest_eq (← rand (concl th2)))
    EQ_MP (← EQF_INTRO th2) (REFL l)
  else if nths == [] && !(is_var K.ring_neg_tm) then
    let (vars, pols) ← liftExcept (grobify_equations K (← liftExcept (list_mk_conj (eths.map concl))))
    execute_proof R vars eths (← grobner_refute pols)
  else
    let (vars, certL, cert, noteqth) ←
      if nths == [] then do
        let (vars, pols) ← liftExcept (grobify_equations K (← liftExcept (list_mk_conj (eths.map concl))))
        let (l, cert) ← grobner_weak vars pols
        pure (vars, l, cert, R.NOT_EQ_01)
      else do
        let nth ← endItlistM (fun th1 th2 => do IDOM_RULE R (← CONJ th1 th2)) nths
        let (vars, polAll) ← liftExcept (grobify_equations K
          (← liftExcept (list_mk_conj ((← liftExcept (rand (concl nth))) :: eths.map concl))))
        let (pol, pols) ← match polAll with
          | p :: ps => pure (p, ps)
          | [] => throw "REFUTE: empty grobified equations"
        let (deg, l, cert) ← grobner_strong R.truth vars pols pol
        let th1 ← CONV_RULE (RAND_CONV (BINOP_CONV K.RING_NORMALIZE_CONV)) nth
        let mut th2 := R.NOT_EQ_01
        for _ in [0:deg.toNat] do
          th2 ← IDOM_RULE R (← CONJ th1 th2)
        pure (vars, l, cert, th2)
    if ← grobner_messages.get then IO.println "Translating certificate to HOL inferences"
    -- The monomials of the cofactors are put in the order that the
    -- normalizers use (by degree and then lexicographically), so that these
    -- have little to do with them: `m1 > m2` is OCaml's polymorphic
    -- comparison on int lists.
    let cert := cert.map (fun (i, p) =>
      (i, mergesort (fun (a b : mon) => intListLt b.2 a.2) p))
    let cert_pos := cert.map (fun (i, p) => (i, filter (fun (c, _m) => c > num_0) p))
    let cert_neg := cert.map (fun (i, p) =>
      (i, (filter (fun (c, _m) => c < num_0) p).map (fun (c, m) => (-c, m))))
    let herts_pos ← liftExcept (cert_pos.mapM (fun (i, p) => do
      return (i, ← holify_polynomial K R.Nm vars p)))
    let herts_neg ← liftExcept (cert_neg.mapM (fun (i, p) => do
      return (i, ← holify_polynomial K R.Nm vars p)))
    let thm_fn (pols : List (Int × term)) : ExceptT String IO thm := do
      MK_SUM K (← pols.mapM (fun (i, p) => do
        AP_TERM (← liftExcept (mk_comb K.ring_mul_tm p)) (← liftExcept (Lib.el i.toNat eths))))
    let th1 ← thm_fn herts_pos
    let th2 ← thm_fn herts_neg
    let th3 ← CONJ (← MK_ADD K (← SYM th1) th2) noteqth
    let th4 ← CONV_RULE (RAND_CONV (BINOP_CONV K.RING_NORMALIZE_CONV)) (← INE_RULE R certL th3)
    let (l, _r) ← liftExcept (do dest_eq (← rand (concl th4)))
    EQ_MP (← EQF_INTRO th4) (REFL l)

/-- The inner `CHOOSES` of `RING` (grobner.ml 578-582). -/
partial def RING_CHOOSES [HolBase] :
    List term → term × thm → ExceptT String IO (term × thm)
  | [], (etm, th) => pure (etm, th)
  | ev :: oevs, (etm, th) => do
      let (etm', th') ← RING_CHOOSES oevs (etm, th)
      let ex ← liftExcept (mk_exists ev etm')
      return (ex, ← CHOOSE (ev, ← ASSUME ex) th')

/-- `RING tm` (grobner.ml 568-585). -/
def RING [HolBase] (R : RingCtx) : ioconv := fun tm => ExceptT.run do
  let th1 ← ExceptT.mk (R.INITIAL_CONV (← liftExcept (mk_neg tm)))
  let (evs, bod) := strip_exists (← liftExcept (rand (concl th1)))
  if is_forall bod then throw "RING: non-universal formula"
  let th1a ← ExceptT.mk (R.WEAK_DNF_CONV bod)
  let boda ← liftExcept (rand (concl th1a))
  let th2a ← ExceptT.mk (refute_disj (REFUTE R) boda)
  let th2b ← TRANS th1a (← EQF_INTRO (← NOT_INTRO (← DISCH boda th2a)))
  let th2 ← UNDISCH (← NOT_ELIM (← EQF_ELIM th2b))
  let (finbod, th3) ← RING_CHOOSES evs (bod, th2)
  MATCH_MP (← ExceptT.mk (R.G.FINAL_RULE (← DISCH finbod th3))) th1

/-- `ideal tms tm` (grobner.ml 586-593). -/
def ideal (R : RingCtx) (tms : List term) (tm : term) : ExceptT String IO (List term) := do
  let K := R.K
  let rawvars := itlist (grobvars K) (tm :: tms) []
  let vars := sort (fun x y => compare x y == Ordering.lt) (setify rawvars)
  let pols ← liftExcept (tms.mapM (grobify_term K vars))
  let pol ← liftExcept (grobify_term K vars tm)
  let cert ← grobner_ideal vars pols pol
  liftExcept ((upto 0 (Int.ofNat (length pols) - 1)).mapM (fun n =>
    holify_polynomial K R.Nm vars (assocd n cert [])))
/- ---------------------------------------------------------------------- -/
/- Separate out the cases.                                                -/
/- ---------------------------------------------------------------------- -/

/-- `RING parms = fst(RING_AND_IDEAL_CONV parms)` (grobner.ml 599). -/
def RING' [HolBase] (R : RingCtx) : ioconv := RING R

/-- `ideal_cofactors parms = snd(RING_AND_IDEAL_CONV parms)` (grobner.ml 601). -/
def ideal_cofactors (R : RingCtx) (tms : List term) (tm : term) :
    IO (Except String (List term)) :=
  (ideal R tms tm).run

end

section

open HolCore HolCore.Basics
open HolCore.Lib hiding rev end_itlist F_F
open HolCore.Kernel hiding ASSUME INST INST_TYPE TRANS EQ_MP MK_COMB
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Bool (BoolThms mk_neg mk_conj mk_disj mk_imp list_mk_forall list_mk_conj is_iff mk_exists)
open HolCore.Classic (ClassThms)
open HolCore.Theorems (TheoremThms DSLThms)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal THEN)
open HolCore.Parser (parse_term)
open HolLight HolLight.Syntax

/-- `pth_evenodd` (grobner.ml 630-636), part of `NUM_SIMPLIFY_CONV`. -/
def pth_evenodd [HolBase]
    (NOT_EXISTS_THM EVEN_EXISTS ODD_EXISTS NOT_EVEN NOT_ODD : thm) :
    ExceptT String IO thm := do
  prove
   r"(EVEN(x) <=> (!y. ~(x = SUC(2 * y)))) /\
     (ODD(x) <=> (!y. ~(x = 2 * y))) /\
     (~EVEN(x) <=> (!y. ~(x = 2 * y))) /\
     (~ODD(x) <=> (!y. ~(x = SUC(2 * y))))"
   (REWRITE_TAC [← GSYM NOT_EXISTS_THM, ← GSYM EVEN_EXISTS, ← GSYM ODD_EXISTS] THEN
    REWRITE_TAC [NOT_EVEN, NOT_ODD])

end

section

open HolCore HolCore.Basics
open HolCore.Lib hiding rev end_itlist F_F
open HolCore.Kernel hiding ASSUME INST INST_TYPE TRANS EQ_MP MK_COMB
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Bool (BoolThms mk_neg mk_conj mk_disj mk_imp list_mk_forall list_mk_conj is_iff mk_exists)
open HolCore.Classic (ClassThms)
open HolCore.Theorems (TheoremThms DSLThms)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal THEN)
open HolCore.Parser (parse_term)
open HolLight HolLight.Syntax


/-- The values `NUM_SIMPLIFY_CONV` builds before its recursive
    `NUM_MULTIPLY_CONV` (grobner.ml 613-636).  The OCaml quotes `PRE`,
    `(DIV)`, `(MOD)` and `(-)` directly; here they are read off the
    elimination theorems, since at this point in the load some of those
    quotations would parse as variables. -/
structure NumSimplifyConsts where
  pre_tm : term
  div_tm : term
  mod_tm : term
  sub_tm : term
  p_tm   : term
  n_tm   : term
  m_tm   : term
  q_tm   : term
  a_tm   : term
  b_tm   : term
  PRE_ELIM_THM''    : thm
  SUB_ELIM_THM''    : thm
  DIVMOD_ELIM_THM'' : thm
  PRE_ELIM_THM'     : thm
  SUB_ELIM_THM'     : thm
  DIVMOD_ELIM_THM'  : thm
  pth_evenodd       : thm
  deriving Inhabited

/-- Build `NumSimplifyConsts` (grobner.ml 613-636). -/
@[nospecialize]
def setupNumSimplifyConsts [HolBase] (NNF_CONV : ioconv)
    (PRE_ELIM_THM SUB_ELIM_THM DIVMOD_ELIM_THM
     PRE_ELIM_THM' SUB_ELIM_THM' DIVMOD_ELIM_THM'
     NOT_EXISTS_THM EVEN_EXISTS ODD_EXISTS NOT_EVEN NOT_ODD : thm) :
    ExceptT String IO NumSimplifyConsts := do
  -- grobner.ml 614-620, in order (Session builds this at grobner.ml's
  -- position, where these constants are declared).
  let pre_tm ← q r"PRE"
  let div_tm ← q r"(DIV):num->num->num"
  let mod_tm ← q r"(MOD):num->num->num"
  let p_tm ← q r"P:num->bool"
  let n_tm ← q r"n:num"
  let m_tm ← q r"m:num"
  let q_tm ← q r"P:num->num->bool"
  let a_tm ← q r"a:num"
  let b_tm ← q r"b:num"
  let sub_tm ← q r"(-):num->num->num"
  let PRE_ELIM_THM'' ← CONV_RULE (RAND_CONV NNF_CONV) PRE_ELIM_THM
  let SUB_ELIM_THM'' ← CONV_RULE (RAND_CONV NNF_CONV) SUB_ELIM_THM
  let DIVMOD_ELIM_THM'' ← CONV_RULE (RAND_CONV NNF_CONV) DIVMOD_ELIM_THM
  let pth_evenodd ← pth_evenodd NOT_EXISTS_THM EVEN_EXISTS ODD_EXISTS NOT_EVEN NOT_ODD
  return {
    pre_tm, div_tm, mod_tm, sub_tm, p_tm, n_tm, m_tm, q_tm, a_tm, b_tm,
    PRE_ELIM_THM'', SUB_ELIM_THM'', DIVMOD_ELIM_THM'',
    PRE_ELIM_THM', SUB_ELIM_THM', DIVMOD_ELIM_THM', pth_evenodd }

/-- `is_pre tm = is_comb tm && rator tm = pre_tm` (grobner.ml 619). -/
def is_pre (C : NumSimplifyConsts) (tm : term) : Bool :=
  is_comb tm && (match rator tm with | .ok r => r == C.pre_tm | .error _ => false)

/-- `is_sub = is_binop `(-):num->num->num`` (grobner.ml 620). -/
def is_sub (C : NumSimplifyConsts) (tm : term) : Bool := is_binop C.sub_tm tm

/-- `is_divmod` (grobner.ml 621-623). -/
def is_divmod (C : NumSimplifyConsts) (tm : term) : Bool :=
  is_binop C.div_tm tm || is_binop C.mod_tm tm

/-- `contains_quantifier` (grobner.ml 624-625). -/
def contains_quantifier (tm : term) : Bool :=
  can (find_term (fun t => is_forall t || is_exists t || is_uexists t)) tm

/-- `BETA2_CONV = RATOR_CONV BETA_CONV THENC BETA_CONV` (grobner.ml 626). -/
def BETA2_CONV [HolBase] : ioconv := RATOR_CONV BETA_CONV THENC BETA_CONV

/-- `NUM_MULTIPLY_CONV pos tm` (grobner.ml 637-682).  Each `try` covers its
    whole block, so any failure in it falls through to the next. -/
partial def numMultiplyConv [HolBase] (C : NumSimplifyConsts) (pos : Bool) : ioconv :=
  fun tm => ExceptT.run do
  let NUM_MULTIPLY_CONV := numMultiplyConv C
  if is_forall tm || is_exists tm || is_uexists tm then
    ExceptT.mk (BINDER_CONV (NUM_MULTIPLY_CONV pos) tm)
  else if is_imp tm && contains_quantifier tm then
    ExceptT.mk (COMB2_CONV (RAND_CONV (NUM_MULTIPLY_CONV (!pos))) (NUM_MULTIPLY_CONV pos) tm)
  else if (is_conj tm || is_disj tm || is_iff tm) && contains_quantifier tm then
    ExceptT.mk (BINOP_CONV (NUM_MULTIPLY_CONV pos) tm)
  else if is_neg tm && !pos && contains_quantifier tm then
    ExceptT.mk (RAND_CONV (NUM_MULTIPLY_CONV (!pos)) tm)
  else
  tryWith (do
    let t ← liftExcept (find_term (fun t => is_pre C t && free_in t tm) tm)
    let v := mk_genvar (genvar_index [tm]) (type_of t)
    let p ← liftExcept (mk_abs v (← ExceptT.mk ((← ExceptT.mk (subst [(v, t)])) tm)))
    let th0 := if pos then C.PRE_ELIM_THM'' else C.PRE_ELIM_THM'
    let th1 ← INST [(p, C.p_tm), (← liftExcept (rand t), C.n_tm)] th0
    let th2 ← CONV_RULE (COMB2_CONV (RAND_CONV BETA_CONV) (BINDER_CONV (RAND_CONV BETA_CONV))) th1
    CONV_RULE (RAND_CONV (NUM_MULTIPLY_CONV pos)) th2) <|
  tryWith (do
    let t ← liftExcept (find_term (fun t => is_sub C t && free_in t tm) tm)
    let v := mk_genvar (genvar_index [tm]) (type_of t)
    let p ← liftExcept (mk_abs v (← ExceptT.mk ((← ExceptT.mk (subst [(v, t)])) tm)))
    let th0 := if pos then C.SUB_ELIM_THM'' else C.SUB_ELIM_THM'
    let th1 ← INST [(p, C.p_tm), (← liftExcept (lhand t), C.a_tm), (← liftExcept (rand t), C.b_tm)] th0
    let th2 ← CONV_RULE (COMB2_CONV (RAND_CONV BETA_CONV) (BINDER_CONV (RAND_CONV BETA_CONV))) th1
    CONV_RULE (RAND_CONV (NUM_MULTIPLY_CONV pos)) th2) <|
  tryWith (do
    let t ← liftExcept (find_term (fun t => is_divmod C t && free_in t tm) tm)
    let x ← liftExcept (lhand t)
    let y ← liftExcept (rand t)
    let dtm ← liftExcept (do mk_comb (← mk_comb C.div_tm x) y)
    let mtm ← liftExcept (do mk_comb (← mk_comb C.mod_tm x) y)
    let n := genvar_index [tm]
    let vd := mk_genvar n (type_of dtm)
    let vm := mk_genvar (n + 1) (type_of mtm)
    let p ← liftExcept (list_mk_abs [vd, vm] (← ExceptT.mk ((← ExceptT.mk (subst [(vd, dtm), (vm, mtm)])) tm)))
    let th0 := if pos then C.DIVMOD_ELIM_THM'' else C.DIVMOD_ELIM_THM'
    let th1 ← INST [(p, C.q_tm), (x, C.m_tm), (y, C.n_tm)] th0
    let th2 ← CONV_RULE (COMB2_CONV (RAND_CONV BETA2_CONV)
                (BINDER_CONV (BINDER_CONV (RAND_CONV BETA2_CONV)))) th1
    CONV_RULE (RAND_CONV (NUM_MULTIPLY_CONV pos)) th2) <|
  pure (REFL tm)
/- ---------------------------------------------------------------------- -/
/- Simplify a natural number assertion to eliminate conditionals, DIV,    -/
/- MOD, PRE, cutoff subtraction, EVEN and ODD. Try to do it in a way that -/
/- makes new quantifiers universal. At the moment we don't split "<=>"    -/
/- which would make this quantifier selection work there too; better to   -/
/- do NNF first if you care. This also applies to EVEN and ODD. The       -/
/- variables abstracted over here do not occur in the term, free or       -/
/- bound, so nothing is captured or renamed, and they disappear again in  -/
/- the beta-reductions.                                                   -/
/- ---------------------------------------------------------------------- -/

/-- `NUM_SIMPLIFY_CONV` (grobner.ml 613-688).  The `pth_evenodd` net is
    built here, once. -/
def NUM_SIMPLIFY_CONV [HolBase] (C : NumSimplifyConsts)
    (NUM_REDUCE_CONV CONDS_CELIM_CONV NNF_CONV : ioconv) : ExceptT String IO ioconv := do
  let evenodd ← GEN_REWRITE_CONV_NET ONCE_DEPTH_CONV [C.pth_evenodd]
  return NUM_REDUCE_CONV THENC
         CONDS_CELIM_CONV THENC
         NNF_CONV THENC
         numMultiplyConv C true THENC
         NUM_REDUCE_CONV THENC
         evenodd

end

section

open HolCore HolCore.Basics
open HolCore.Lib hiding rev end_itlist F_F
open HolCore.Kernel hiding ASSUME INST INST_TYPE TRANS EQ_MP MK_COMB
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Bool (BoolThms mk_neg mk_conj mk_disj mk_imp list_mk_forall list_mk_conj is_iff mk_exists)
open HolCore.Classic (ClassThms)
open HolCore.Theorems (TheoremThms DSLThms)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal THEN)
open HolCore.Parser (parse_term)
open HolLight HolLight.Syntax

/-- `NUM_INTEGRAL_LEMMA` (grobner.ml 695-702), local to `NUM_RING`. -/
def NUM_INTEGRAL_LEMMA [HolBase]
    (ADD_AC LEFT_ADD_DISTRIB RIGHT_ADD_DISTRIB ADD_ASSOC
     EQ_ADD_LCANCEL EQ_ADD_LCANCEL_0 MULT_EQ_0 : thm) :
    ExceptT String IO thm := do
  prove
   r"(w = x + d) /\ (y = z + e)
     ==> ((w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))"
   (DISCH_THEN (fun th => REWRITE_TAC [th]) THEN
    REWRITE_TAC [LEFT_ADD_DISTRIB, RIGHT_ADD_DISTRIB, ← GSYM ADD_ASSOC] THEN
    ONCE_REWRITE_TAC [← AC ADD_AC
     (← q r"a + b + c + d + e = a + c + e + b + d")] THEN
    REWRITE_TAC [EQ_ADD_LCANCEL, EQ_ADD_LCANCEL_0, MULT_EQ_0])

/-- `NUM_INTEGRAL` (grobner.ml 703-713), local to `NUM_RING`. -/
def NUM_INTEGRAL [HolBase]
    (ASM_MESON_TAC : List thm → tactic)
    (NUM_INTEGRAL_LEMMA MULT_CLAUSES EQ_ADD_LCANCEL LE_CASES LE_EXISTS
     ADD_SYM MULT_SYM : thm) :
    ExceptT String IO thm := do
  prove
   r"(!x. 0 * x = 0) /\
     (!x y z. (x + y = x + z) <=> (y = z)) /\
     (!w x y z. (w * y + x * z = w * z + x * y) <=> (w = x) \/ (y = z))"
   (REWRITE_TAC [MULT_CLAUSES, EQ_ADD_LCANCEL] THEN
    REPEAT GEN_TAC THEN
    DISJ_CASES_TAC (← SPECL [← q r"w:num", ← q r"x:num"] LE_CASES) THEN
    DISJ_CASES_TAC (← SPECL [← q r"y:num", ← q r"z:num"] LE_CASES) THEN
    REPEAT (FIRST_X_ASSUM
     (fun th => tactic_of do
        pure ((CHOOSE_THEN SUBST1_TAC) (← REWRITE_RULE [LE_EXISTS] th)))) THEN
    ASM_MESON_TAC [NUM_INTEGRAL_LEMMA, ADD_SYM, MULT_SYM])

end

section

open HolCore HolCore.Basics
open HolCore.Lib hiding rev end_itlist F_F
open HolCore.Kernel hiding ASSUME INST INST_TYPE TRANS EQ_MP MK_COMB
open HolCore.Equal (ioconv lhs lhand rhs)
open HolCore.Bool (BoolThms mk_neg mk_conj mk_disj mk_imp list_mk_forall list_mk_conj is_iff mk_exists)
open HolCore.Classic (ClassThms)
open HolCore.Theorems (TheoremThms DSLThms)
open HolCore.Tactics (tactic thm_tactic thm_tactical goal THEN)
open HolCore.Parser (parse_term)
open HolLight HolLight.Syntax


/-- The natural-number parameter tuple passed to `RING` (grobner.ml 716-723):
    `dest_numeral, mk_numeral, NUM_EQ_CONV, nop_tm, (+), nop_tm, nop_tm, (*),
    nop_tm, (EXP), NUM_INTEGRAL, TRUTH, NUM_NORMALIZE_CONV`.  A boolean
    variable stands for each missing operation: not being a function, it
    never matches the operator of a term (grobner.ml 713-716).  The `num`
    constants are passed in. -/
def numRingParms (Nm : HolMath.Nums.NumeralConsts)
    (NUM_EQ_CONV NUM_NORMALIZE_CONV : ioconv)
    (add_tm mul_tm exp_tm : term)
    (NUM_INTEGRAL TRUTH : thm) : IO RingParms := do
  let nop_tm := mk_var "nop" bool_ty
  let div_dummy := nop_tm
  let inv_dummy := nop_tm
  let sub_dummy := nop_tm
  let neg_dummy := nop_tm
  return {
    ring_dest_const     := dest_numeral
    ring_mk_const       := HolMath.Nums.mk_numeral Nm
    RING_EQ_CONV        := NUM_EQ_CONV
    ring_neg_tm         := neg_dummy
    ring_add_tm         := add_tm
    ring_sub_tm         := sub_dummy
    ring_inv_tm         := inv_dummy
    ring_mul_tm         := mul_tm
    ring_div_tm         := div_dummy
    ring_pow_tm         := exp_tm
    RING_INTEGRAL       := NUM_INTEGRAL
    RABINOWITSCH_THM    := TRUTH
    RING_NORMALIZE_CONV := NUM_NORMALIZE_CONV }
/- ---------------------------------------------------------------------- -/
/- Natural number version of ring procedure with this normalization.      -/
/- ---------------------------------------------------------------------- -/

/-- `NUM_RING` (grobner.ml 694-727): builds `initconv` (and its `ADD1` net)
    once and returns the procedure.  `rawring` is `RING` at the
    natural-number parameters. -/
def NUM_RING [HolBase] (NUM_SIMPLIFY_CONV : ioconv) (ADD1 : thm)
    (rawring : ioconv) : ExceptT String IO ioconv := do
  let initconv := NUM_SIMPLIFY_CONV THENC (← GEN_REWRITE_CONV_NET DEPTH_CONV [ADD1])
  let t_tm ← q r"T"
  return fun tm => ExceptT.run do
    let th ← ExceptT.mk (initconv tm)
    let r ← liftExcept (rand (concl th))
    if r == t_tm then pure th
    else EQ_MP (← SYM th) (← ExceptT.mk (rawring r))

end

end HolMath.Grobner

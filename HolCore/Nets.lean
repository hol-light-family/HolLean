/- File: Nets.lean
Term nets: reasonably fast lookup based on term matchability.
Original: John Harrison, University of Cambridge Computer Laboratory
Original: (c) Copyright, University of Cambridge 1998
Original: (c) Copyright, John Harrison 1998-2007
Lean4 translation by Chris Walton 2026 -/

import HolCore.Lib
import HolCore.Basics
import HolCore.Fusion

open HolCore.Kernel HolCore.Basics HolCore.Lib

namespace HolCore.Nets

/- ---------------------------------------------------------------------- -/
/- Term nets are a finitely branching tree structure; at each level we    -/
/- have a set of branches and a set of "values". Linearization is         -/
/- performed from the left of a combination; even in iterated             -/
/- combinations we look at the head first. This is probably fastest, and  -/
/- anyway it's useful to allow our restricted second order matches: if    -/
/- the head is a variable then then whole term is treated as a variable.  -/
/- ---------------------------------------------------------------------- -/

/-- The key of a (local) constant edge: the name and arity, with the name's
    hash.  Keys are ordered by hash first, so that finding a key among a
    node's edges mostly compares integers rather than names; the order of
    the edges is not observable (lookup follows one edge per label, and
    merging unions them). -/
structure Sikey where
  h : UInt64
  name : String
  arity : Int
  deriving BEq, Repr, Inhabited

/-- The key of name `s` with `n` arguments. -/
@[inline] def Sikey.mk' (s : String) (n : Int) : Sikey := ⟨hash s, s, n⟩

instance : Ord Sikey where
  compare a b := (compare a.h b.h).then ((compare a.name b.name).then (compare a.arity b.arity))

inductive term_label where
  | Vnet                          -- variable (instantiable)
  | Lcnet (nk : Sikey)            -- local constant
  | Cnet  (nk : Sikey)            -- constant
  | Lnet  (n : Int)               -- lambda term (abstraction)
  deriving BEq, Repr, Inhabited

/- ---------------------------------------------------------------------- -/
/- Edges out of a net node are split by label kind. The Vnet edge is      -/
/- unique (a direct Option field); the others are association lists kept  -/
/- sorted by Sikey (name hash, name, arity) or int key.                   -/
/- ---------------------------------------------------------------------- -/

@[reducible] def Intkey := Int
instance : Ord Intkey := (inferInstance : Ord Int)
mutual
  structure netnode_data (α : Type) where
    vnet   : Option (net α)
    cnets  : List (Sikey × net α)
    lcnets : List (Sikey × net α)
    lnets  : List (Intkey × net α)
    tips   : List α
  inductive net (α : Type) where
    | Netnode (data : netnode_data α)
end

/- ---------------------------------------------------------------------- -/
/- The empty net.                                                         -/
/- ---------------------------------------------------------------------- -/

def empty_net : net α :=
  .Netnode {
    vnet   := none
    cnets  := []
    lcnets := []
    lnets  := []
    tips   := [] }

/-- A net is always inhabited by the empty net (needed for `IO.Ref` state). -/
instance : Inhabited (net α) := ⟨empty_net⟩

/- ---------------------------------------------------------------------- -/
/- Insert a new element into a net.                                       -/
/- ---------------------------------------------------------------------- -/

private def amFind [Ord κ] (k : κ) : List (κ × ν) → Option ν
  | [] => none
  | (k', v) :: t =>
    match compare k k' with
    | .eq => some v
    | .lt => none
    | .gt => amFind k t

private def amAdd [Ord κ] (k : κ) (v : ν) : List (κ × ν) → List (κ × ν)
  | [] => [(k, v)]
  | (k', v') :: t =>
    match compare k k' with
    | .eq => (k, v) :: t
    | .lt => (k, v) :: (k', v') :: t
    | .gt => (k', v') :: amAdd k v t

private def label_to_store (lconsts : List term) (tm : term) :
    ExceptT String IO (term_label × List term) := do
  let (op, args) := strip_comb tm
  let n : Int := length args
  match op with
  | .Const nm _ => return (.Cnet (Sikey.mk' nm n), args)
  | .Abs bv bod =>
    let bod' ←
      if mem bv lconsts then do
        -- nets.ml 78: `vsubst [variant lconsts bv,bv] bod`
        let g ← liftExcept (variant lconsts bv)
        let sub ← liftExcept (vsubst [(g, bv)])
        pure (sub bod)
      else pure bod
    return (.Lnet n, bod' :: args)
  | .Var nm _ =>
    if mem op lconsts then return (.Lcnet (Sikey.mk' nm n), args)
    else return (.Vnet, [])
  | .Comb _ _ => return (.Vnet, [])  -- unreachable: `op` heads a strip_comb

/-- `enter` with nets.ml's `canon_eq`/`canon_lt` passed in.  OCaml uses
    polymorphic `compare`, catching `Invalid_argument` (raised on functional
    values) as `false`; `enter` gives them for an `Ord` type, `enter'` for
    elements that are functions, and `Simp.enter_gconv` for `(priority, conv)`
    pairs. -/
partial def enterBy (canon_eq canon_lt : α → α → Bool) (lconsts : List term)
    (tmelem : term × α) (nt : net α) : IO (Except String (net α)) :=
  let (tm, elem) := tmelem
  let rec sinsert (x : α) : List α → Option (List α)
    | [] => some [x]
    | h :: t =>
      if canon_eq h x then none
      else if canon_lt x h then some (x :: h :: t)
      else (sinsert x t).map (h :: ·)
  let set_insert (x : α) (l : List α) : List α := (sinsert x l).getD l
  let rec net_update (elem : α) (tms : List term) (nt : net α) :
      ExceptT String IO (net α) := do
    let (.Netnode r) := nt
    match tms with
    | [] => return .Netnode { r with tips := set_insert elem r.tips }
    | tm :: rtms => do
        let (label, ntms) ← label_to_store lconsts tm
        let rest := ntms ++ rtms
        match label with
        | .Vnet =>
            let child ← net_update elem rest ((r.vnet).getD empty_net)
            return .Netnode { r with vnet := some child }
        | .Cnet k =>
            let child ← net_update elem rest ((amFind k r.cnets).getD empty_net)
            return .Netnode { r with cnets := amAdd k child r.cnets }
        | .Lcnet k =>
            let child ← net_update elem rest ((amFind k r.lcnets).getD empty_net)
            return .Netnode { r with lcnets := amAdd k child r.lcnets }
        | .Lnet k =>
            let child ← net_update elem rest ((amFind k r.lnets).getD empty_net)
            return .Netnode { r with lnets := amAdd k child r.lnets }
  (net_update elem [tm] nt).run

/-- Insert a new element into a net. -/
def enter [Ord α] (lconsts : List term) (tmelem : term × α) (nt : net α) :
    IO (Except String (net α)) :=
  enterBy (fun x y => compare x y == .eq) (fun x y => compare x y == .lt) lconsts tmelem nt

/-- `enter` for elements that are functions: OCaml's `compare` raises on
    them, so `canon_eq` and `canon_lt` are both `false` and the element goes
    at the end of the tips. -/
def enter' (lconsts : List term) (tmelem : term × α) (nt : net α) :
    IO (Except String (net α)) :=
  enterBy (fun _ _ => false) (fun _ _ => false) lconsts tmelem nt

/- ---------------------------------------------------------------------- -/
/- Look up a term in a net and return possible matches.                   -/
/- ---------------------------------------------------------------------- -/

/-- lookup's `head tm n`: the operator and the number of operands. -/
private def lookupHead : term → Int → term × Int
  | .Comb l _, n => lookupHead l (n + 1)
  | tm, n => (tm, n)

/-- lookup's `operands tm n acc`: the n operands of tm, before acc. -/
private def lookupOperands : term → Int → List term → List term
  | .Comb l r, n, acc => if n > 0 then lookupOperands l (n - 1) (r :: acc) else acc
  | _, _, acc => acc

/-- nets.ml a4e3638 125-155.  The operator and the number of operands give
    the edge to follow, and the list of operands is made only if there is
    such an edge. -/
partial def lookup (tm : term) (nt : net α) : List α :=
  let rec follow (tms : List term) (nt : net α) : List α :=
    let (.Netnode r) := nt
    match tms with
    | [] => r.tips
    | tm :: rtms =>
        let (op, n) := lookupHead tm 0
        let child : Option (net α) :=
          match op with
          | .Const s _ => amFind (Sikey.mk' s n) r.cnets
          | .Var s _ => amFind (Sikey.mk' s n) r.lcnets
          | _ => amFind n r.lnets
        let collection : List α :=
          match child with
          | none => []
          | some c =>
            let ntms := lookupOperands tm n rtms
            follow (match op with | .Abs _ bod => bod :: ntms | _ => ntms) c
        match r.vnet with
        | none => collection
        | some vchild => collection ++ follow rtms vchild
  follow [tm] nt

/- ---------------------------------------------------------------------- -/
/- Function to merge two nets (code from Don Syme's hol-lite).            -/
/- ---------------------------------------------------------------------- -/

private def amUnion [Ord κ] (f : ν → ν → ν) : List (κ × ν) → List (κ × ν) → List (κ × ν)
  | [], m2 => m2
  | m1, [] => m1
  | (k1, v1) :: t1, (k2, v2) :: t2 =>
    match compare k1 k2 with
    | .eq => (k1, f v1 v2) :: amUnion f t1 t2
    | .lt => (k1, v1) :: amUnion f t1 ((k2, v2) :: t2)
    | .gt => (k2, v2) :: amUnion f ((k1, v1) :: t1) t2
  termination_by m1 m2 => m1.length + m2.length

private def set_merge [Ord α] : List α → List α → List α
  | [], l2 => l2
  | l1, [] => l1
  | h1 :: t1, h2 :: t2 =>
    match compare h1 h2 with
    | .eq => h1 :: set_merge t1 t2
    | .lt => h1 :: set_merge t1 (h2 :: t2)
    | .gt => h2 :: set_merge (h1 :: t1) t2
  termination_by l1 l2 => l1.length + l2.length

partial def merge_nets [Ord α] (n1 n2 : net α) : net α :=
  let (.Netnode r1) := n1
  let (.Netnode r2) := n2
  let merge_opt (a b : Option (net α)) : Option (net α) :=
    match a, b with
    | some x, some y => some (merge_nets x y)
    | some _, none   => a
    | none,   _      => b
  .Netnode {
    vnet   := merge_opt r1.vnet r2.vnet
    cnets  := amUnion merge_nets r1.cnets r2.cnets
    lcnets := amUnion merge_nets r1.lcnets r2.lcnets
    lnets  := amUnion merge_nets r1.lnets r2.lnets
    tips   := set_merge r1.tips r2.tips }

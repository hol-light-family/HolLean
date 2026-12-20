/- File: Fusion.lean
Complete HOL kernel of types, terms, and theorems.
John Harrison, University of Cambridge Computer Laboratory
Original (c) Copyright, University of Cambridge 1998
Original (c) Copyright, John Harrison 1998-2007
Lean4 translation by Chris Walton 2026
-/

import HolCore.Lib
open HolCore.Lib

namespace HolCore.Kernel

/- This is the implementation of those primitives. -/

/- ---------------------------------------------------------------------- -/
/- The types of HOL types, terms, and theorems.                           -/
/- ---------------------------------------------------------------------- -/

/-- HOL types: type variables and (applied) type constructors. -/
inductive hol_type where
  | Tyvar (v : String)
  | Tyapp (v : String) (args : List hol_type)
  deriving Ord, Repr, Inhabited, Hashable

/- Equality of types and terms.  OCaml's `compare` and `orda`'s `tm1 == tm2`
   (fusion.ml 442) stop at once when both sides are the same object; a derived
   `BEq` would walk the whole structure every time.  Each node first asks
   `withPtrEqDecEq` (Lean core, safe) whether the two sides are the same
   object.  The answer is the same relation as structural equality: the
   shortcut can only say "equal" for values that are equal, and the type
   checker verifies that. -/
mutual
/-- Decidable equality on types, with the same-object shortcut at each node. -/
def hol_type.decEq (a b : hol_type) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .Tyvar x, .Tyvar y =>
      if h : x = y then isTrue (h ▸ rfl) else isFalse (fun e => by cases e; exact h rfl)
    | .Tyapp x l1, .Tyapp y l2 =>
      if h : x = y then
        match hol_type.decEqList l1 l2 with
        | isTrue h2 => isTrue (by subst h; subst h2; rfl)
        | isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
      else isFalse (fun e => by cases e; exact h rfl)
    | .Tyvar _, .Tyapp _ _ => isFalse (fun e => by cases e)
    | .Tyapp _ _, .Tyvar _ => isFalse (fun e => by cases e)
/-- `hol_type.decEq` on argument lists. -/
def hol_type.decEqList (l1 l2 : List hol_type) : Decidable (l1 = l2) :=
  match l1, l2 with
  | [], [] => isTrue rfl
  | a :: as, b :: bs =>
    match hol_type.decEq a b with
    | isTrue h1 =>
      match hol_type.decEqList as bs with
      | isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
    | isFalse h1 => isFalse (fun e => by cases e; exact h1 rfl)
  | [], _ :: _ => isFalse (fun e => by cases e)
  | _ :: _, [] => isFalse (fun e => by cases e)
end

instance : DecidableEq hol_type := hol_type.decEq

/-- HOL terms: variables, constants, applications, abstractions. -/
inductive term where
  | Var (v : String) (t : hol_type)
  | Const (c : String) (t : hol_type)
  | Comb (t1 : term) (t2 : term)
  | Abs (t1 : term) (t2 : term)
  deriving Ord, Repr, Inhabited, Hashable

/-- Decidable equality on terms, with the same-object shortcut at each node
    (see `hol_type.decEq`). -/
def term.decEq (a b : term) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .Var x t, .Var y u =>
      if h : x = y then
        if h2 : t = u then isTrue (by subst h; subst h2; rfl)
        else isFalse (fun e => by cases e; exact h2 rfl)
      else isFalse (fun e => by cases e; exact h rfl)
    | .Const x t, .Const y u =>
      if h : x = y then
        if h2 : t = u then isTrue (by subst h; subst h2; rfl)
        else isFalse (fun e => by cases e; exact h2 rfl)
      else isFalse (fun e => by cases e; exact h rfl)
    | .Comb f x, .Comb g y =>
      match term.decEq f g with
      | isTrue h1 =>
        match term.decEq x y with
        | isTrue h2 => isTrue (by subst h1; subst h2; rfl)
        | isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
      | isFalse h1 => isFalse (fun e => by cases e; exact h1 rfl)
    | .Abs v x, .Abs w y =>
      match term.decEq v w with
      | isTrue h1 =>
        match term.decEq x y with
        | isTrue h2 => isTrue (by subst h1; subst h2; rfl)
        | isFalse h2 => isFalse (fun e => by cases e; exact h2 rfl)
      | isFalse h1 => isFalse (fun e => by cases e; exact h1 rfl)
    | .Var _ _, .Const _ _ | .Var _ _, .Comb _ _ | .Var _ _, .Abs _ _
    | .Const _ _, .Var _ _ | .Const _ _, .Comb _ _ | .Const _ _, .Abs _ _
    | .Comb _ _, .Var _ _ | .Comb _ _, .Const _ _ | .Comb _ _, .Abs _ _
    | .Abs _ _, .Var _ _ | .Abs _ _, .Const _ _ | .Abs _ _, .Comb _ _ =>
      isFalse (fun e => by cases e)

instance : DecidableEq term := term.decEq

/-- A theorem is a sequent `hyps ⊢ concl`. The constructor `mk` and fields are
    `private`, so the ONLY way to obtain a `thm` outside this file is via the
    exported inference rules. -/
structure thm where
  private mk ::
    private hyps : List term
    private concl : term
  deriving Repr, BEq, Ord

/- ---------------------------------------------------------------------- -/
/- Type constants.                                                        -/
/- ---------------------------------------------------------------------- -/

/-- List of current type constants with their arities.

    Initially we just have the boolean type and the function space
    constructor. Later on we add as primitive the type of individuals.
    All other new types result from definitional extension. -/
private initialize theTypeConstants : IO.Ref (List (String × Int)) ←
  IO.mkRef [("bool", 0), ("fun", 2)]

/-- Return all the defined types. -/
def types : IO (List (String × Int)) := theTypeConstants.get

/-- Lookup function for type constants. Returns arity if it succeeds. -/
def get_type_arity (s : String) : IO (Except String Int) := do
  let tbl ← theTypeConstants.get
  return assoc s tbl

/-- Declare a new type. -/
def new_type (name : String) (arity : Int) : IO (Except String Unit) := do
  let tbl ← theTypeConstants.get
  if tbl.any (fun (n, _) => n == name) then
    return failwith s!"new_type: type {name} has already been declared"
  else
    theTypeConstants.set ((name, arity) :: tbl)
    return .ok ()

/- ---------------------------------------------------------------------- -/
/- Basic type constructors.                                               -/
/- ---------------------------------------------------------------------- -/

/- The types that `mk_type` has made, so that equal types made by it (by the
   parser, `mk_finty`, ...) are one object: the same-object shortcuts of
   `hol_type.decEq`, `orda` and `compare` then answer at once instead of
   walking two copies of a type such as `:(64)word` to its leaves.  Only the
   sharing changes, which no result can observe (equality and order are
   structural).  4096 buckets, each its own `IO.Ref`, so that adding a type
   copies nothing. -/
private def typeTableSize : Nat := 4096

/-- The buckets of `mk_type`'s types. -/
private initialize theTypeTable : Array (IO.Ref (List hol_type)) ←
  (List.range typeTableSize).toArray.mapM fun _ => IO.mkRef []

/-- `ty`, or the equal type already in `theTypeTable` (adding `ty` if there is
    none). -/
private def shareType (ty : hol_type) : IO hol_type := do
  match theTypeTable[(hash ty).toNat % typeTableSize]? with
  | none => return ty
  | some r =>
    match (← r.get).find? (· == ty) with
    | some u => return u
    | none => do r.modify (ty :: ·); return ty

/- Kernel-built types (`type_subst'`, `safe_mk_eq`, `type_of`) do not go
   through `mk_type`, so each call builds a fresh copy of a type such as
   `:num->num->bool`.  Long hypothesis sets (mldsa_pointwise_acc_l7) then
   compare hundreds of millions of same-named constants whose types are
   equal but separate objects, walking both to the leaves.  `shareTy`
   returns the type built last time from the same constructor name and the
   same child objects, so such types become one object and the same-object
   shortcuts of `decEq` and `orda` answer at once.

   The cache is direct-mapped (one slot per hash, replaced on a miss) and
   keyed by object addresses, so a lookup is O(1) and never walks a type.
   That needs `ptrAddrUnsafe`, `ptrEq` and `unsafeBaseIO`, so `shareTyImpl`
   is the one `unsafe` declaration in the pure libraries (allowed by name in
   the Makefile's purity gate).  Logically `shareTy` is the identity, as in
   fusion.ml: only the sharing changes, which no result can observe. -/
private def tyCacheSize : Nat := 65536

/-- The slots of `shareTy`'s cache. -/
private initialize theTyCache : Array (IO.Ref hol_type) ←
  (List.range tyCacheSize).toArray.mapM fun _ => IO.mkRef (.Tyvar "")

/-- The implementation of `shareTy`: the cached type if it has `t`'s
    constructor name and the same child objects, else `t` (which replaces
    the slot). -/
@[noinline] private unsafe def shareTyImpl (t : hol_type) : hol_type :=
  let rec key : List hol_type → UInt64 → UInt64
    | [], h => h
    | a :: r, h => key r (mixHash h (ptrAddrUnsafe a).toUInt64)
  let rec same : List hol_type → List hol_type → Bool
    | [], [] => true
    | a :: r, b :: q => ptrEq a b && same r q
    | _, _ => false
  match t with
  | .Tyvar _ => t
  | .Tyapp c args =>
    match theTyCache[((key args (hash c)) >>> 16).toNat % tyCacheSize]? with
    | none => t
    | some r =>
      unsafeBaseIO do
        match ← r.get with
        | u@(.Tyapp c' args') =>
            if c' == c && same args args' then return u
            else do r.set t; return t
        | _ => do r.set t; return t

/-- `t`, possibly as an equal object built earlier (see above). -/
@[implemented_by shareTyImpl] def shareTy (t : hol_type) : hol_type := t

/-- Construct a type from a type operator name and argument list. -/
def mk_type (tyop : String) (args : List hol_type) : IO (Except String hol_type) := do
  match ← get_type_arity tyop with
  | .error _ =>
      return failwith s!"mk_type: type {tyop} has not been defined"
  | .ok arity =>
      if arity == (length args : Int) then
        return .ok (← shareType (.Tyapp tyop args))
      else
        return failwith s!"mk_type: wrong number of arguments to {tyop}"

/-- Construct a type variable. -/
def mk_vartype (v :String) : hol_type := .Tyvar v

/- ---------------------------------------------------------------------- -/
/- Basic type destructors.                                                -/
/- ---------------------------------------------------------------------- -/

/-- Break apart a type constructor into its name and arguments. -/
@[inline] def dest_type : hol_type → Except String (String × List hol_type)
  | .Tyapp v args => .ok (v, args)
  | .Tyvar _ => failwith "dest_type: type variable not a constructor"

/-- Break apart a type variable, returning its name. -/
@[inline] def dest_vartype : hol_type → Except String String
  | .Tyapp _ _ => failwith "dest_vartype: type constructor not a variable"
  | .Tyvar v => .ok v

/- ---------------------------------------------------------------------- -/
/- Basic type discriminators.                                             -/
/- ---------------------------------------------------------------------- -/

/-- Is this a type constructor application? -/
def is_type := can dest_type
/-- Is this a type variable? -/
def is_vartype := can dest_vartype

/- ---------------------------------------------------------------------- -/
/- Return the type variables in a type and in a list of types.            -/
/- ---------------------------------------------------------------------- -/

/-- Return the type variables in a type. -/
def tyvars : hol_type → List hol_type
  | .Tyapp _ args => args.foldr (fun a acc => union (tyvars a) acc) []
  | .Tyvar v => [.Tyvar v]

/- Substitute types for type variables.
   NB: non-variables in subst list are just ignored (a check would be
   repeated many times), as are repetitions (first possibility is taken). -/
mutual
/-- `type_subst i ty`, or `none` when it is unchanged.  fusion.ml 189-193
    returns `ty` itself when `qmap` returned the argument list itself
    (`args' == args`, physical); `none` says that in O(1), so unchanged
    types keep their sharing, which the same-object shortcuts in `decEq` and
    `orda` use.  An unchanged subtype allocates nothing (`none` is not a
    heap object; a pair was). -/
def type_subst' (i : List (hol_type × hol_type)) : hol_type → Option hol_type
  | .Tyapp tycon args =>
      match type_subst_list' i args with
      | some args' => some (shareTy (.Tyapp tycon args'))
      | none => none
  | ty =>
      let ty' := rev_assocd ty i ty
      if ty' == ty then none else some ty'
/-- `qmap (type_subst i)` on argument lists, `none` when unchanged. -/
def type_subst_list' (i : List (hol_type × hol_type)) : List hol_type → Option (List hol_type)
  | h :: t =>
      match type_subst' i h, type_subst_list' i t with
      | none, none => none
      | some h', none => some (h' :: t)
      | none, some t' => some (h :: t')
      | some h', some t' => some (h' :: t')
  | [] => none
end
/-- Type substitution (fusion.ml 189). -/
def type_subst (i : List (hol_type × hol_type)) (ty : hol_type) : hol_type :=
  (type_subst' i ty).getD ty

/-- The boolean type. -/
def bool_ty := hol_type.Tyapp "bool" []
/-- The generic type variable `A`. -/
def aty := hol_type.Tyvar "A"

/- ---------------------------------------------------------------------- -/
/- Term constants.                                                        -/
/- ---------------------------------------------------------------------- -/

/-- List of term constants and their types.

    We begin with just equality (over all types). Later, the Hilbert choice
    operator is added. All other new constants are defined. -/
private initialize theTermConstants : IO.Ref (List (String × hol_type)) ←
  IO.mkRef [("=", .Tyapp "fun" [aty, .Tyapp "fun" [aty, bool_ty]])]

/-- Return all the defined constants with generic types. -/
def constants : IO (List (String × hol_type)) := theTermConstants.get

/- An index of `theTermConstants` by name hash: 4096 buckets, each its own
   `IO.Ref`, holding the same (name, type) pairs.  Names are unique (only
   `new_constant` adds, and it refuses a declared name), so a bucket's
   `assoc` gives what `assoc` on the whole list gives. -/
private def constIndexSize : Nat := 4096

private initialize theConstIndex : Array (IO.Ref (List (String × hol_type))) ← do
  let a ← (List.range constIndexSize).toArray.mapM fun _ => IO.mkRef []
  for (n, ty) in ← theTermConstants.get do
    if let some r := a[(hash n).toNat % constIndexSize]? then r.modify ((n, ty) :: ·)
  return a

/-- Gets type of constant if it succeeds. -/
def get_const_type (s : String) : IO (Except String hol_type) := do
  match theConstIndex[(hash s).toNat % constIndexSize]? with
  | some r => return assoc s (← r.get)
  | none => return assoc s (← theTermConstants.get)

/-- The table's own (name, type) entry for a constant name.  `mk_const`
    builds its term with the table's name string, so constant terms made by
    `mk_const` share one name object, and comparing two of them (`==`,
    `ordaS`, a string-literal match) stops at the pointer test instead of
    calling `memcmp`.  The name is equal to the argument, so terms are the
    same as before. -/
private def get_const_entry (s : String) : IO (Option (String × hol_type)) := do
  let l ← match theConstIndex[(hash s).toNat % constIndexSize]? with
    | some r => r.get
    | none => theTermConstants.get
  return l.find? (·.1 == s)

/-- Declare a new constant. -/
def new_constant (name : String) (ty : hol_type) : IO (Except String Unit) := do
  match ← get_const_type name with
  | .ok _ =>
      return failwith s!"new_constant: constant {name} has already been declared"
  | .error _ => do
      theTermConstants.modify (fun tbl => (name, ty) :: tbl)
      if let some r := theConstIndex[(hash name).toNat % constIndexSize]? then
        r.modify ((name, ty) :: ·)
      return .ok ()

/- ---------------------------------------------------------------------- -/
/- Type of a term, and primitive term discriminators.                     -/
/- ---------------------------------------------------------------------- -/

/-- `ty` with `n` argument types dropped (`n` ranges of `fun`), panicking as
    `type_of` does at the first that is not a function type. -/
private def type_of_drop (ty : @& hol_type) : Nat → hol_type
  | 0 => ty
  | n + 1 =>
    match ty with
    | .Tyapp "fun" [_, rty] => type_of_drop rty n
    | _ => panic! "type_of: Comb of non-function"

/-- `type_of tm` with `n` more argument types dropped.  The term is
    borrowed and the combination spine is walked to its head, so only the
    result is retained (no reference counting on the way). -/
private def type_of_go (tm : @& term) (n : Nat) : hol_type :=
  match tm with
  | .Var _ ty   => type_of_drop ty n
  | .Const _ ty => type_of_drop ty n
  | .Comb s _ => type_of_go s (n + 1)
  | .Abs (.Var _ ty) t => type_of_drop (shareTy (.Tyapp "fun" [ty, type_of_go t 0])) n
  | .Abs _ _ => panic! "type_of: Abs with non-variable bound var"

/-- Finds the type of a term (assumes it is well-typed). -/
def type_of (tm : @& term) : hol_type := type_of_go tm 0

/- ---------------------------------------------------------------------- -/
/- Primitive discriminators.                                              -/
/- ---------------------------------------------------------------------- -/

/-- Is this a variable? -/
def is_var : term → Bool
  | .Var _ _ => true
  | _ => false
/-- Is this a constant? -/
def is_const : term → Bool
  | .Const _ _ => true
  | _ => false
/-- Is this an abstraction? -/
def is_abs : term → Bool
  | .Abs _ _ => true
  | _ => false
/-- Is this a combination (application)? -/
def is_comb : term → Bool
  | .Comb _ _ => true
  | _ => false

/- ---------------------------------------------------------------------- -/
/- Primitive constructors.                                                -/
/- ---------------------------------------------------------------------- -/

/-- Construct a variable term. -/
def mk_var v t := term.Var v t

/-- Construct a constant, instantiating its generic type. -/
def mk_const (name : String) (theta : List (hol_type × hol_type)) :
      IO (Except String term) := do
  match ← get_const_entry name with
  | none => return failwith "mk_const: not a constant name"
  | some (n, uty) => return .ok (.Const n (type_subst theta uty))

/-- Construct an abstraction `\bvar. bod`. -/
def mk_abs (bvar : term) (bod : term) : Except String term :=
  match bvar with
  | .Var _ _ => .ok (term.Abs bvar bod)
  | _ => failwith "mk_abs: not a variable"

/-- Construct an application `f a`, checking types agree. -/
def mk_comb (f a : term) : Except String term :=
  match type_of f with
  | .Tyapp "fun" [ty, _] =>
      if ty == type_of a then pure (.Comb f a)
      else failwith "mk_comb: types do not agree"
  | _ => failwith "mk_comb: types do not agree"

/- ---------------------------------------------------------------------- -/
/- Primitive destructors.                                                 -/
/- ---------------------------------------------------------------------- -/

/-- Break apart a variable into its name and type. -/
@[inline] def dest_var : term → Except String (String × hol_type)
| .Var s ty => .ok (s, ty)
| _ => failwith "dest_var: not a variable"
/-- Break apart a constant into its name and type. -/
@[inline] def dest_const : term → Except String (String × hol_type)
| .Const s ty => .ok (s, ty)
| _ => failwith "dest_const: not a constant"
/-- Break apart an application into function and argument. -/
@[inline] def dest_comb : term → Except String (term × term)
| .Comb f x => .ok (f, x)
| _ => failwith "dest_comb: not a combination"
/-- Break apart an abstraction into bound variable and body. -/
@[inline] def dest_abs : term → Except String (term × term)
| .Abs v b => .ok (v, b)
| _ => failwith "dest_abs: not an abstraction"

/- ---------------------------------------------------------------------- -/
/- Finds the variables free in a term (list of terms).                    -/
/- ---------------------------------------------------------------------- -/

/-- Finds the variables free in a term. -/
def frees (tm : @& term) : List term :=
  match tm with
  | .Var _ _ => [tm]
  | .Const _ _ => []
  | .Abs bv bod => subtract (frees bod) [bv]
  | .Comb s t => union (frees s) (frees t)
/-- Finds the variables free in a list of terms. -/
def freesl (tml : List term) := itlist (union o frees) tml []

/-- Whether all free variables in a term appear in a list. -/
def freesin (acc : List term) (tm : @& term) : Bool :=
  match tm with
  | .Var _ _ => mem tm acc
  | .Const _ _ => true
  | .Abs bv bod => freesin (bv::acc) bod
  | .Comb s t => freesin acc s && freesin acc t

/-- Whether a variable (or constant in fact) is free in a term. -/
def vfree_in (v : @& term) (tm : @& term) : Bool :=
  match tm with
  | .Abs bv bod => v != bv && vfree_in v bod
  | .Comb s t => vfree_in v s || vfree_in v t
  | _ => tm == v

/-- Finds the type variables (free) in a term. -/
def type_vars_in_term (tm : @& term) : List hol_type :=
  match tm with
  | .Var _ ty => tyvars ty
  | .Const _ ty => tyvars ty
  | .Comb s t => union (type_vars_in_term s) (type_vars_in_term t)
  | .Abs (.Var _ ty) t => union (tyvars ty) (type_vars_in_term t)
  | .Abs _ t => type_vars_in_term t  -- unreachable for well-formed terms

/- ---------------------------------------------------------------------- -/
/- Variant renaming, and the substitution / instantiation primitives.     -/
/- ---------------------------------------------------------------------- -/

/-- Rename a variable (appending primes) to avoid clashing with a term list.
    For name-carrying syntax, we need this early. -/
partial def variant (avoid : List term) (v : term) : Except String term :=
  if !(exists' (fun t => vfree_in v t) avoid) then pure v
  else
    match v with
    | .Var s ty => variant avoid (.Var (s ++ "'") ty)
    | _ => failwith "variant: not a variable"

/-- Result of `vsubst'` on a subterm: unchanged (`same`, not a heap object),
    or the new term.  `new` has two fields, like `term.Comb`, so that Lean's
    reset/reuse turns a child's result cell into the parent's new `Comb` (and
    the other child's cell into the parent's result): a changed node then
    costs no allocation beyond OCaml's.  The `Unit` field is only padding. -/
inductive VsRes where
  | same
  | new (tm : term) (pad : Unit)
  deriving Inhabited

/-- Substitution primitive (substitution for variables only!). -/
partial def vsubst (theta : List (term × term)) : Except String (term → term) :=
  -- The result, or `same` when unchanged: OCaml's `s' == s` (physical) tests
  -- whether the recursive call returned its argument; `same` says so in O(1),
  -- and an unchanged subterm allocates nothing.
  let rec vsubst' (ilist : @& List (term × term)) (tm : @& term) : VsRes :=
    match tm with
    | .Var _ _ => let tm' := rev_assocd tm ilist tm; if tm' == tm then .same else .new tm' ()
    | .Const _ _ => .same
    | .Comb s t =>
        match vsubst' ilist s, vsubst' ilist t with
        | .same, .same => .same
        | .new s' _, .same => .new (.Comb s' t) ()
        | .same, .new t' _ => .new (.Comb s t') ()
        | .new s' _, .new t' _ => .new (.Comb s' t') ()
    | .Abs v s =>
        let ilist' := filter (fun (_, x) => x != v) ilist
        if ilist' == [] then .same
        else
          match vsubst' ilist' s with
          | .same => .same
          | .new s' _ =>
            let captures := exists' (fun (t, x) => vfree_in v t && vfree_in x s) ilist'
            if !captures then .new (.Abs v s') ()
            else match variant [s'] v with
                  | .ok v' =>
                    match vsubst' ((v', v) :: ilist') s with
                    | .same => .new (.Abs v' s) ()
                    | .new s'' _ => .new (.Abs v' s'') ()
                  | .error _ => .new (.Abs v s') () -- unreachable
  let wellTyped : term × term → Bool
    | (t, .Var _ y) => type_of t == y
    | _             => false
  if theta == [] then .ok id
  else if forall' wellTyped theta then
    .ok (fun tm => match vsubst' theta tm with | .same => tm | .new tm' _ => tm')
  else failwith "vsubst: Bad substitution list"

/-- Result of `inst'` on a subterm: unchanged (`same`, which is not a heap
    object, so an unchanged subterm allocates nothing), a new term, a hard
    failure, or a variable capture clash to be resolved by renaming
    (OCaml's `Clash` exception). -/
inductive InstRes where
  | same
  | new   (tm : term)
  | fail  (msg : String)
  | clash (tm : term)
  deriving Inhabited

/-- Type instantiation primitive. -/
partial def inst (tyin : List (hol_type × hol_type)) (tm : term) : term :=
  -- OCaml's physical `==` tests of the recursive results (as in `vsubst`
  -- above) are the `same` results.
  let rec inst' (env : List (term × term)) (tm : term) : InstRes :=
    match tm with
    | .Var n ty =>
        match type_subst' tyin ty with
        | none => if rev_assocd tm env tm == tm then .same else .clash tm
        | some ty' =>
          let tm' := term.Var n ty'
          if rev_assocd tm' env tm == tm then .new tm' else .clash tm'
    | .Const c ty =>
        match type_subst' tyin ty with
        | none => .same
        | some ty' => .new (.Const c ty')
    | .Comb f x =>
        match inst' env f with
        | .fail m => .fail m
        | .clash w => .clash w
        | rf =>
          match inst' env x with
          | .fail m => .fail m
          | .clash w => .clash w
          | rx =>
            match rf, rx with
            | .new f', .new x' => .new (.Comb f' x')
            | .new f', _ => .new (.Comb f' x)
            | _, .new x' => .new (.Comb f x')
            | _, _ => .same
    | .Abs y t =>
        match inst' [] y with
        | .fail m => .fail m
        | .clash w => .clash w
        | ry =>
          let y' := match ry with | .new y' => y' | _ => y
          let env' := (y, y') :: env
          match inst' env' t with
          | .fail m => .fail m
          | .same => match ry with | .new _ => .new (.Abs y' t) | _ => .same
          | .new t' => .new (.Abs y' t')
          | .clash w' =>
            if w' != y' then .clash w'
            else
              let ifreesR : Except InstRes (List term) := (frees t).mapM (fun v =>
                match inst' [] v with
                | .same => Except.ok v
                | .new v' => Except.ok v'
                | .fail m => Except.error (InstRes.fail m)
                | .clash w => Except.error (InstRes.clash w))
              match ifreesR with
              | .error e => e
              | .ok ifrees =>
                match variant ifrees y' with
                | .error _ => .fail "inst: variant failed"
                | .ok y'' =>
                  match dest_var y'', dest_var y with
                  | .ok (nm, _), .ok (_, ty0) =>
                      let z := term.Var nm ty0
                      match vsubst [(z, y)] with
                      -- a new term: never the original (OCaml's `==` is false)
                      | .ok sub =>
                        let t1 := term.Abs z (sub t)
                        match inst' env t1 with
                        | .same => .new t1
                        | r => r
                      | .error _ => .fail "inst: vsubst failed"
                  | _, _ => .fail "inst: dest_var failed"
  if tyin == [] then tm
  else
    match inst' [] tm with
    | .same      => tm
    | .new t     => t
    | .fail msg  => panic! s!"inst: {msg}"
    | .clash _   => panic! "inst: unexpected clash"

/- ---------------------------------------------------------------------- -/
/- A few bits of general derived syntax.                                  -/
/- ---------------------------------------------------------------------- -/

/-- The operator (function) of a combination. -/
@[inline] def rator (tm : term) : Except String term :=
  match tm with
  | .Comb l _ => .ok l
  | _ => failwith "rator: Not a combination"
/-- The operand (argument) of a combination. -/
@[inline] def rand (tm : term) : Except String term :=
  match tm with
  | .Comb _ r => .ok r
  | _ => failwith "rand: Not a combination"

/- ---------------------------------------------------------------------- -/
/- Syntax operations for equations.                                       -/
/- ---------------------------------------------------------------------- -/

/-- `(=):bool->bool->bool`, one shared object. -/
private def eq_bool_const : term :=
  .Const "=" (.Tyapp "fun" [bool_ty, .Tyapp "fun" [bool_ty, bool_ty]])

/-- Build an equation `l = r` (assuming `l`, `r` well-typed and same type).
    On `bool` (DEDUCT_ANTISYM_RULE's equations, half of all calls) the
    constant is the shared `eq_bool_const`, the same term fusion.ml builds,
    without building it again. -/
def safe_mk_eq (l : term) (r : term) : term :=
  let ty := type_of l
  let equalc := match ty with
    | .Tyapp s [] => if s == "bool" then eq_bool_const
                     else .Const "=" (shareTy (.Tyapp "fun" [ty, shareTy (.Tyapp "fun" [ty, bool_ty])]))
    | _ => .Const "=" (shareTy (.Tyapp "fun" [ty, shareTy (.Tyapp "fun" [ty, bool_ty])]))
  .Comb (.Comb equalc l) r
/-- Break apart an equation into its two sides. -/
@[inline] def dest_eq (tm: term) : Except String (term × term) :=
  match tm with
  | .Comb (.Comb (.Const "=" _) l) r => .ok (l, r)
  | _ => failwith "dest_eq"

/- ---------------------------------------------------------------------- -/
/- Useful to have term union modulo alpha-conversion for assumption lists.-/
/- ---------------------------------------------------------------------- -/

/-- Order two variables in the context of a bound-variable environment. -/
def ordav (env : List (term × term)) (x1 x2 : term) : Ordering :=
  match env with
  | [] => if x1 == x2 then .eq else compare x1 x2
  | (t1, t2) :: oenv =>
      if x1 == t1 then
        if x2 == t2 then .eq else .lt
      else if x2 == t2 then .gt
      else ordav oenv x1 x2
/-- `ordav env x x = .eq` when `env` pairs each variable with itself. -/
theorem ordav_refl : ∀ (env : List (term × term)), (∀ p ∈ env, p.1 = p.2) →
    ∀ x, ordav env x x = .eq
  | [], _, x => by simp [ordav]
  | (t1, t2) :: oenv, h, x => by
    have h12 : t1 = t2 := h (t1, t2) (by simp)
    have ho : ∀ p ∈ oenv, p.1 = p.2 := fun p hp => h p (by simp [hp])
    subst h12
    by_cases hx : x = t1
    · subst hx; simp [ordav]
    · simp [ordav, hx, ordav_refl oenv ho x]

mutual
/-- `orda env tm1 tm2` (fusion.ml 441), with OCaml's shortcut: when `tm1` and
    `tm2` are the same object and `env` pairs each variable with itself, the
    answer is 0 at once.  OCaml tests `tm1 == tm2` (physical, O(1)); a
    structural test here would walk both terms at every node, which costs about
    size times depth on terms that differ deep down.  `withPtrEq` (Lean core,
    safe) answers "same object" in O(1) and otherwise runs the full comparison;
    it needs a proof that the full comparison gives `.eq` on equal terms, so
    the result carries that fact (`ordaP`'s subtype, erased at run time).
    `hid` is true only if `env` pairs each variable with itself (`hinv`); it is
    tracked as the recursion goes under binders.  The answer is the same as
    without the shortcut. -/
def ordaP (env : @& List (term × term)) (hid : Bool)
    (hinv : hid = true → ∀ p ∈ env, p.1 = p.2) (tm1 tm2 : @& term) :
    {c : Ordering // hid = true → tm1 = tm2 → c = .eq} :=
  if h : hid = true then
    -- `f ()` is both the test's fallback and the answer.  Lean's compiler
    -- inlines `withPtrEq` and evaluates `f ()` once, only when the two terms
    -- are different objects (no closure or thunk is made; a `Thunk` here
    -- cost several times the comparison itself).
    let f := fun (_ : Unit) => ordaS env hid hinv tm1 tm2
    if withPtrEq tm1 tm2 (fun _ => (f ()).val.isEq)
        (fun he => by simp [(f ()).property h he]) then
      ⟨.eq, fun _ _ => rfl⟩
    else f ()
  else ordaS env hid hinv tm1 tm2
termination_by (sizeOf tm1, 1)

/-- `ordaP`'s comparison of the two terms' outermost constructors, recursing
    through `ordaP` for the subterms. -/
def ordaS (env : @& List (term × term)) (hid : Bool)
    (hinv : hid = true → ∀ p ∈ env, p.1 = p.2) (tm1 tm2 : @& term) :
    {c : Ordering // hid = true → tm1 = tm2 → c = .eq} :=
  match (generalizing := false) h1 : tm1, h2 : tm2 with
  | .Var _ _, .Var _ _ =>
      ⟨ordav env tm1 tm2, fun h he => by rw [h1, h2, he]; exact ordav_refl env (hinv h) _⟩
  | .Const _ _, .Const _ _ =>
      ⟨if tm1 == tm2 then .eq else compare tm1 tm2, fun _ he => by rw [h1, h2, he]; simp⟩
  | .Comb s1 t1, .Comb s2 t2 =>
      let c := ordaP env hid hinv s1 s2
      if hc : !c.val.isEq then ⟨c.val, fun h he => by
        have := c.property h (term.Comb.inj he).1; simp [this] at hc⟩
      else
        let d := ordaP env hid hinv t1 t2
        ⟨d.val, fun h he => d.property h (term.Comb.inj he).2⟩
  | .Abs x1 t1, .Abs x2 t2 =>
      match (generalizing := false) hx1 : x1, hx2 : x2 with
      | .Var _ ty1, .Var _ ty2 =>
          let c := if ty1 == ty2 then Ordering.eq else compare ty1 ty2
          if hc : !c.isEq then ⟨c, fun _ he => by
            have := (term.Var.inj (term.Abs.inj he).1).2; simp [c, this] at hc⟩
          else
            let hid' := hid && x1 == x2
            let d := ordaP ((x1, x2) :: env) hid'
              (fun h p hp => by
                simp only [hid', Bool.and_eq_true, beq_iff_eq] at h
                simp only [List.mem_cons] at hp
                rcases hp with hp | hp
                · subst hp; exact h.2
                · exact hinv h.1 p hp) t1 t2
            ⟨d.val, fun h he => d.property
              (by have hx := (term.Abs.inj he).1; rw [← hx1, ← hx2] at hx; simp [hid', h, hx])
              (term.Abs.inj he).2⟩
      | _, _ =>
          @panic _ ⟨⟨.eq, fun _ _ => rfl⟩⟩ "orda: Abs with non-variable bound variable"
  | .Const _ _, .Var _ _ => ⟨.lt, fun _ he => by cases he⟩
  | .Const _ _, .Comb _ _ => ⟨.lt, fun _ he => by cases he⟩
  | .Const _ _, .Abs _ _ => ⟨.lt, fun _ he => by cases he⟩
  | .Var _ _, .Const _ _ => ⟨.gt, fun _ he => by cases he⟩
  | .Comb _ _, .Const _ _ => ⟨.gt, fun _ he => by cases he⟩
  | .Abs _ _, .Const _ _ => ⟨.gt, fun _ he => by cases he⟩
  | .Var _ _, .Comb _ _ => ⟨.lt, fun _ he => by cases he⟩
  | .Var _ _, .Abs _ _ => ⟨.lt, fun _ he => by cases he⟩
  | .Comb _ _, .Var _ _ => ⟨.gt, fun _ he => by cases he⟩
  | .Abs _ _, .Var _ _ => ⟨.gt, fun _ he => by cases he⟩
  | .Comb _ _, .Abs _ _ => ⟨.lt, fun _ he => by cases he⟩
  | .Abs _ _, .Comb _ _ => ⟨.gt, fun _ he => by cases he⟩
termination_by (sizeOf tm1, 0)
decreasing_by all_goals (subst_vars; first | (apply Prod.Lex.left; simp; omega) | (apply Prod.Lex.left; simp_wf; omega) | skip)
end

/-- `forall (fun (x,y) -> x = y) env` implies that each pair is equal. -/
theorem forall_pair_eq : ∀ (env : List (term × term)),
    forall' (fun p => p.1 == p.2) env = true → ∀ p ∈ env, p.1 = p.2
  | [], _, _, hp => by simp at hp
  | q :: env, h, p, hp => by
    simp only [forall', Bool.and_eq_true, beq_iff_eq] at h
    simp only [List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp; exact h.1
    · exact forall_pair_eq env h.2 p hp

/-- Alpha-respecting order on terms, relative to a bound-variable environment. -/
def orda (env : List (term × term)) (tm1 tm2 : term) : Ordering :=
  (ordaP env (forall' (fun p => p.1 == p.2) env) (forall_pair_eq env) tm1 tm2).val
/-- Alpha-respecting order on closed terms. -/
def alphaorder : term → term → Ordering := orda []
/-- Union of two (alpha-sorted) term lists, modulo alpha-conversion. -/
def term_union : List term → List term → List term
  | [], l2 => l2
  | l1, [] => l1
  | h1 :: t1, h2 :: t2 =>
      match alphaorder h1 h2 with
      | .eq => h1 :: term_union t1 t2
      | .lt => h1 :: term_union t1 (h2 :: t2)
      | .gt => h2 :: term_union (h1 :: t1) t2
  termination_by l1 l2 => l1.length + l2.length
/-- `term_remove t l`, and whether anything was removed.  OCaml's
    `if ss' == ss then l else s::ss'` tests by physical equality whether the
    recursive call returned its argument, which happens exactly when nothing
    was removed; the flag says that in O(1) and the unchanged list is returned
    itself, as in OCaml. -/
def term_remove' (t : term) : List term → List term × Bool
  | l@(s :: ss) =>
      match alphaorder t s with
      | .gt =>
          let (ss', removed) := term_remove' t ss
          if removed then (s :: ss', true) else (l, false)
      | .eq => (ss, true)
      | .lt => (l, false)
  | [] => ([], false)
/-- Remove a term from a list, modulo alpha-conversion. -/
def term_remove (t : term) (l : List term) : List term := (term_remove' t l).1
/-- `term_image f l`, and whether it changed.  OCaml's
    `if h' == h && t' == t then l else term_union [h'] t'`: the tail test is
    the recursive call's flag (O(1)); the head test is `==`, which answers at
    once when `f` returned `h` itself.  Either branch gives the same list. -/
def term_image' (f : term → term) : List term → List term × Bool
  | l@(h :: t) =>
      let h' := f h
      let (t', changed) := term_image' f t
      if !changed && h' == h then (l, false) else (term_union [h'] t', true)
  | [] => ([], false)
/-- Apply a function to each term of a list, unioning results (modulo alpha). -/
def term_image (f : term → term) (l : List term) : List term := (term_image' f l).1

/- ---------------------------------------------------------------------- -/
/- Basic theorem destructors.                                             -/
/- ---------------------------------------------------------------------- -/

/-- The hypotheses and conclusion of a theorem. -/
def dest_thm (th : thm) : List term × term := (th.hyps, th.concl)
/-- The hypotheses of a theorem. -/
def hyp (th : thm) : List term := th.hyps
/-- The conclusion of a theorem. -/
def concl (th : thm) : term := th.concl

/- ---------------------------------------------------------------------- -/
/- Basic equality properties; TRANS is derivable but included for         -/
/- efficiency                                                             -/
/- ---------------------------------------------------------------------- -/

/-- Reflexivity: `|- t = t`. -/
def REFL tm :=
  thm.mk [] (safe_mk_eq tm tm)

/-- `thm` does not `deriving Inhabited`: a derived instance would let code
    outside the kernel fabricate `thm.mk default default`, a "theorem" with an
    arbitrary conclusion.  Downstream code needs an instance (theorem-bundle
    records derive `Inhabited` for `Session`'s lazy bootstrap), so we supply the
    genuine theorem `|- x = x` by `REFL`, keeping every fabricable theorem true. -/
instance : Inhabited thm := ⟨REFL default⟩

/-- Transitivity (derivable, but primitive for efficiency). -/
def TRANS (th1 th2 : thm) : Except String thm :=
  match th1.concl, th2.concl with
  | .Comb (eql@(.Comb (.Const "=" _) _)) m1, .Comb (.Comb (.Const "=" _) m2) r =>
      if alphaorder m1 m2 == .eq then
        pure (thm.mk (term_union th1.hyps th2.hyps) (.Comb eql r))
      else failwith "TRANS"
  | _, _ => failwith "TRANS"
/- ---------------------------------------------------------------------- -/
/- Congruence properties of equality.                                     -/
/- ---------------------------------------------------------------------- -/

/-- Congruence: from `|- f = g` and `|- x = y` derive `|- f x = g y`. -/
def MK_COMB (th1 th2 : thm) : Except String thm :=
  match th1.concl, th2.concl with
  | .Comb (.Comb (.Const "=" _) l1) r1, .Comb (.Comb (.Const "=" _) l2) r2 =>
      match type_of r1 with
      | .Tyapp "fun" [ty, _] =>
          if ty == type_of r2 then
            pure (thm.mk (term_union th1.hyps th2.hyps)
                    (safe_mk_eq (.Comb l1 l2) (.Comb r1 r2)))
          else failwith "MK_COMB: types do not agree"
      | _ => failwith "MK_COMB: types do not agree"
  | _, _ => failwith "MK_COMB: not both equations"
/-- Abstraction: from `|- l = r` derive `|- (\v. l) = (\v. r)`. -/
def ABS (v : term) (th : thm) : Except String thm :=
  match v, th.concl with
  | .Var _ _, .Comb (.Comb (.Const "=" _) l) r =>
      if !(exists' (fun a => vfree_in v a) th.hyps) then
        pure (thm.mk th.hyps (safe_mk_eq (.Abs v l) (.Abs v r)))
      else failwith "ABS"
  | _, _ => failwith "ABS"
/- ---------------------------------------------------------------------- -/
/- Trivial case of lambda calculus beta-conversion.                       -/
/- ---------------------------------------------------------------------- -/

/-- Beta-conversion (trivial case): `|- (\v. bod) v = bod`. -/
def BETA (tm : term) : Except String thm :=
  match tm with
  | .Comb (.Abs v bod) arg =>
      if arg == v then pure (thm.mk [] (safe_mk_eq tm bod))
      else failwith "BETA: not a trivial beta-redex"
  | _ => failwith "BETA: not a trivial beta-redex"

/- ---------------------------------------------------------------------- -/
/- Rules connected with deduction.                                        -/
/- ---------------------------------------------------------------------- -/

/-- Assume a proposition: `p |- p`. -/
def ASSUME (tm : term) : Except String thm :=
  if (type_of tm) == bool_ty then pure (thm.mk [tm] tm)
  else failwith "ASSUME: not a proposition"
/-- Equality modus ponens: from `|- p = q` and `|- p` derive `|- q`. -/
def EQ_MP (th1 th2 : thm) : Except String thm :=
  match th1.concl with
  | .Comb (.Comb (.Const "=" _) l) r =>
      if alphaorder l th2.concl == .eq then pure (thm.mk (term_union th1.hyps th2.hyps) r)
      else failwith "EQ_MP"
  | _ => failwith "EQ_MP"
/-- Deduction antisymmetry: mutual assumption gives `|- p = q`. -/
def DEDUCT_ANTISYM_RULE (th1 th2 : thm) : thm :=
  let asl1' := term_remove th2.concl th1.hyps
  let asl2' := term_remove th1.concl th2.hyps
  thm.mk (term_union asl1' asl2') (safe_mk_eq th1.concl th2.concl)

/- ---------------------------------------------------------------------- -/
/- Type and term instantiation.                                           -/
/- ---------------------------------------------------------------------- -/

/-- Instantiate type variables throughout a theorem. -/
def INST_TYPE (theta : List (hol_type × hol_type)) (th : thm) : Except String thm :=
  let inst_fn := inst theta
  .ok (thm.mk (term_image inst_fn th.hyps) (inst_fn th.concl))
/-- Instantiate (term) variables throughout a theorem. -/
def INST (theta : List (term × term)) (th : thm) : Except String thm :=
  match vsubst theta with
  | .ok inst_fun => .ok (thm.mk (term_image inst_fun th.hyps) (inst_fun th.concl))
  | .error e     => .error e

/- ---------------------------------------------------------------------- -/
/- Handling of axioms.                                                    -/
/- ---------------------------------------------------------------------- -/

private initialize theAxioms : IO.Ref (List thm) ← IO.mkRef []
/-- Return the current axioms. -/
def axioms : IO (List thm) := theAxioms.get
/-- Assert a new axiom. -/
def new_axiom (tm : term) : IO (Except String thm) := do
  if type_of tm == bool_ty then
    let th := thm.mk [] tm
    theAxioms.modify (fun axs => th :: axs)
    return .ok th
  else
    return failwith "new_axiom: Not a proposition"

/- ---------------------------------------------------------------------- -/
/- Handling of (term) definitions.                                        -/
/- ---------------------------------------------------------------------- -/

private initialize theDefinitions : IO.Ref (List thm) ← IO.mkRef []
/-- Return the current definitions. -/
def definitions : IO (List thm) := theDefinitions.get

/-- Introduce a new defined constant from an equation `c = r`. -/
def new_basic_definition (tm : term) : IO (Except String thm) := do
    match tm with
    | .Comb (.Comb (.Const "=" _) (.Var cname ty)) r =>
        if !(freesin [] r) then
          let names := (frees r).map (fun v =>
            match v with | .Var name _ => name | _ => "?")
          let nameStr := String.intercalate ", " names
          return failwith s!"new_definition: term not closed: {nameStr}"
        else if !(subset (type_vars_in_term r) (tyvars ty)) then
          return failwith "new_definition: Type variables not reflected in constant"
        else
          match ← new_constant cname ty with
          | .error e => return failwith e
          | .ok () =>
              let c := term.Const cname ty
              let dth := thm.mk [] (safe_mk_eq c r)
              theDefinitions.modify (fun defs => dth :: defs)
              return .ok dth
    | .Comb (.Comb (.Const "=" _) (.Const cname _)) _ =>
        return failwith s!"new_basic_definition: '{cname}' is already defined"
    | _ =>
        return failwith "new_basic_definition"

/- ---------------------------------------------------------------------- -/
/- Handling of type definitions.                                          -/
/-                                                                        -/
/- This function now involves no logical constants beyond equality.       -/
/-                                                                        -/
/-             |- P t                                                     -/
/-    ---------------------------                                         -/
/-        |- abs(rep a) = a                                               -/
/-     |- P r = (rep(abs r) = r)                                          -/
/-                                                                        -/
/- Where "abs" and "rep" are new constants with the nominated names.      -/
/- ---------------------------------------------------------------------- -/

/-- Introduce a new type defined by a predicate. From `|- P t` obtain the
    abstraction/representation bijection theorems:
      `|- abs (rep a) = a`  and  `|- P r = (rep (abs r) = r)`. -/
def new_basic_type_definition (tyname : String) (absname repname : String)
      (th : thm) : IO (Except String (thm × thm)) := do
    let absUsed  := (← get_const_type absname).toOption.isSome
    let repUsed  := (← get_const_type repname).toOption.isSome
    if absUsed || repUsed then
      return failwith "new_basic_type_definition: Constant(s) already in use"
    else if !th.hyps.isEmpty then
      return failwith "new_basic_type_definition: Assumptions in theorem"
    else
      match dest_comb th.concl with
      | .error _ => return failwith "new_basic_type_definition: Not a combination"
      | .ok (P, x) =>
          if !(freesin [] P) then
            return failwith "new_basic_type_definition: Predicate is not closed"
          else
            let tyvars := sort (fun a b => (compare a b).isLE) (type_vars_in_term P)
            match ← new_type tyname (tyvars.length : Int) with
            | .error _ =>
                return failwith "new_basic_type_definition: Type already defined"
            | .ok () =>
                let aty := hol_type.Tyapp tyname tyvars
                let rty := type_of x
                let absty := hol_type.Tyapp "fun" [rty, aty]
                let repty := hol_type.Tyapp "fun" [aty, rty]
                -- `let abs = (new_constant(absname,absty); Const(absname,absty))
                --  and rep = (new_constant(repname,repty); Const(repname,repty))`
                -- (fusion.ml 634-635): `new_constant` raises if the name is
                -- taken, so its failure must end the definition here.  The
                -- guard above checks each name against the existing constants
                -- but not against the other, so with `absname = repname` the
                -- second `new_constant` is what rejects it, as in HOL Light
                -- (which also leaves the type and the first constant declared).
                match ← new_constant absname absty with
                | .error e => return .error e
                | .ok () =>
                let abs := term.Const absname absty
                match ← new_constant repname repty with
                | .error e => return .error e
                | .ok () =>
                let rep := term.Const repname repty
                let a := term.Var "a" aty
                let r := term.Var "r" rty
                match mk_comb rep a with
                | .error e => return .error e
                | .ok repA =>
                    let th1 := thm.mk [] (safe_mk_eq (.Comb abs repA) a)
                    match mk_comb abs r with
                    | .error e => return .error e
                    | .ok absR =>
                        match mk_comb rep absR with
                        | .error e => return .error e
                        | .ok repAbsR =>
                            let th2 := thm.mk []
                              (safe_mk_eq (.Comb P r) (safe_mk_eq repAbsR r))
                            return .ok (th1, th2)

end HolCore.Kernel

open HolCore.Kernel

/- ---------------------------------------------------------------------- -/
/- Stuff that didn't seem worth putting in.                               -/
/- (Placed outside the kernel namespace.)                                 -/
/- ---------------------------------------------------------------------- -/

/-- Construct a function type `ty1 -> ty2`. -/
def mk_fun_ty (ty1 ty2 : hol_type) := mk_type "fun" [ty1, ty2]
/-- The generic type variable `B`. -/
def bty := mk_vartype "B"
/-- Is this term an equation? -/
def is_eq (tm : term) : Bool :=
  match tm with
  | (.Comb (.Comb (.Const "=" _) _) _) => true
  | _ => false
/-- Build an equation `l = r` via the `=` constant (IO factory form). -/
def mk_eq : IO (Except String ((term × term) → Except String term)) := do
  match ← mk_const "=" [] with
  | .error e => return .error e
  | .ok eq =>
    return .ok fun (l, r) =>
      let ty := type_of l
      let eq_tm := inst [(ty, aty)] eq
      match mk_comb eq_tm l with
      | .error _ => failwith "mk_eq"
      | .ok inner =>
        match mk_comb inner r with
        | .error _ => failwith "mk_eq"
        | .ok res => .ok res

/- ---------------------------------------------------------------------- -/
/- Tests for alpha-convertibility (equality ignoring names in             -/
/- abstractions).                                                         -/
/- ---------------------------------------------------------------------- -/

/-- Alpha-convertibility (equality ignoring bound-variable names). -/
def aconv (s t : term) : Bool := alphaorder s t == .eq

/-- Comparison function on theorems. Currently the same as equality, but
    it's useful to separate because in the proof-recording version it isn't. -/
def equals_thm (th th' : thm) : Bool := dest_thm th == dest_thm th'

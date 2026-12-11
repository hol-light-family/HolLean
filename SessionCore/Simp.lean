/- File: SessionCore/Simp.lean
simp.ml: rewriting and simplification, as top-level names closed over the
bool.ml bundle `B`.
-/
import SessionCore.Itab
import HolCore.Simp

open HolCore HolCore.Parser HolCore.Bool HolCore.Kernel HolCore.Equal HolCore.Drule
open HolCore.Tactics HolCore.Itab HolCore.Simp HolCore.Theorems HolCore.Classic
open HolCore.Trivia HolCore.Printer

namespace Session

/- Simp: rewriting and simplification. B-closed aliases. -/
def REWR_CONV := Simp.REWR_CONV B
def IMP_REWR_CONV := Simp.IMP_REWR_CONV B
def net_of_thm := Simp.net_of_thm B
def net_of_cong := Simp.net_of_cong B
def mk_rewrites := Simp.mk_rewrites B
/- Rewrite conversions with their nets kept.  OCaml's `GEN_REWRITE_CONV c
   ths` builds its net once, when the partial application is evaluated, and
   proofs apply it at every subterm (`DEPTH_CONV (GEN_REWRITE_CONV I [th])`).
   `Simp.GEN_REWRITE_CONV' B c ths` takes the term as its last argument, so a
   partial application runs nothing and the net is rebuilt at every
   application.  Here the conversions made are kept (recent ones), keyed by the
   very objects they were made from (the functional and the theorem list,
   compared by address; `B` is the session's).  The cache holds those
   objects, so an address cannot be reused while its entry is kept.  A hit
   is the conversion a rebuild would make: GEN_REWRITE_CONV and
   PURE_REWRITE_CONV depend only on their arguments (not on the basic net),
   and building them has no other effect.  The logical model is
   `Simp.GEN_REWRITE_CONV'` / `Simp.PURE_REWRITE_CONV'`. -/

/- The kept values are in tables of `keptSlots` slots, each its own
   `IO.Ref` (a value stored in an `IO.Ref` is marked multi-threaded, and
   such arrays are copied on every update, so the table itself is never
   updated).  The slot pair is chosen from the key objects' addresses; a
   key is looked for in both slots of its pair, and a new entry goes in
   the first, moving that one's entry to the second.  A hit writes
   nothing. -/

private def keptSlots : Nat := 512

/-- A table of empty slots. -/
private def keptTable (α : Type) : IO (Array (IO.Ref (Option α))) :=
  (List.range keptSlots).toArray.mapM fun _ => IO.mkRef none

/-- The first slot of the pair for address hash `h` (Fibonacci hashing). -/
@[inline] private def keptSlot (h : USize) : Nat :=
  (((h * 11400714819323198485) >>> 55).toNat % keptSlots) &&& (keptSlots - 2)

/- A value stored in an `IO.Ref` is marked multi-threaded, with all it
   reaches (a walk of the whole theorem or net), and its reference counts
   are atomic from then on.  So an entry is kept only for a key seen
   before: the first time, the key's address hash is noted in `keptSeen`
   (a scalar) and the value is built and used without being kept. -/

/-- The address hashes last seen per slot pair. -/
private initialize keptSeen : Array (IO.Ref USize) ←
  (List.range keptSlots).toArray.mapM fun _ => IO.mkRef 0

/-- The value kept in `t` for key `k` (pair from `h`, compared by `same`),
    built by `build` if there is none, and then kept if `h` was seen. -/
private unsafe def keptGet {κ α : Type} (t : Array (IO.Ref (Option (κ × α))))
    (same : κ → κ → Bool) (h : USize) (k : κ) (build : Unit → IO α) : IO α := do
  let i := keptSlot h
  let (some r0, some r1, some sr) := (t[i]?, t[i + 1]?, keptSeen[i]?) | build ()
  let e0 ← r0.get
  if let some (k', v) := e0 then if same k k' then return v
  if let some (k', v) := ← r1.get then if same k k' then return v
  let v ← build ()
  if (← sr.get) == h then
    r1.set e0
    r0.set (some (k, v))
  else sr.set h
  pure v

/-- The kept conversions, keyed by (gen?, functional, theorems). -/
private initialize keptRewrites :
    Array (IO.Ref (Option ((Bool × (ioconv → ioconv) × List thm) × Except String ioconv))) ←
  keptTable _

private unsafe def keptRewriteConvImpl (gen : Bool) (c : ioconv → ioconv) (ths : List thm) :
    ioconv := fun tm => do
  let h := ptrAddrUnsafe ths ^^^ (if gen then ptrAddrUnsafe c else 0)
  let r ← keptGet keptRewrites
    (fun (g, f, t) (g', f', t') => g == g' && (!g || ptrEq f f') && ptrEq t t') h (gen, c, ths)
    (fun _ => if gen then Simp.GEN_REWRITE_CONV B c ths else Simp.PURE_REWRITE_CONV B ths)
  match r with
  | .ok cnv => cnv tm
  | .error e => return .error e

/-- `GEN_REWRITE_CONV c ths` (`gen`) or `PURE_REWRITE_CONV ths`, with the
    net kept for the same `c` and `ths` objects (see above). -/
@[implemented_by keptRewriteConvImpl]
opaque keptRewriteConv (gen : Bool) (c : ioconv → ioconv) (ths : List thm) : ioconv :=
  fun tm => if gen then Simp.GEN_REWRITE_CONV' B c ths tm else Simp.PURE_REWRITE_CONV' B ths tm

def GEN_REWRITE_CONV (c : ioconv → ioconv) (ths : List thm) : ioconv := keptRewriteConv true c ths

/- The same for the theorem-only work of REWR_CONV, PART_MATCH, MATCH_MP_TAC
   and MATCH_ACCEPT_TAC (drule.ml 459-465, tactics.ml 556-566): OCaml does it
   when `REWR_CONV th` etc. is evaluated, and proofs keep the result
   (`DEPTH_CONV (REWR_CONV th)`, a step tactic built once); the HolCore
   definitions redo it at every application.  Here the staged forms
   (`*_STAGED`, whose building has no effects) are kept for recent
   theorem objects (and selector objects for PART_MATCH), as above. -/


private initialize keptRewrRef : Array (IO.Ref (Option (thm × ioconv))) ← keptTable _
private initialize keptPartMatchRef :
    Array (IO.Ref (Option (((term → Except String term) × thm) × ioconv))) ← keptTable _
private initialize keptMatchMpRef : Array (IO.Ref (Option (thm × tactic))) ← keptTable _
private initialize keptMatchAcceptRef : Array (IO.Ref (Option (thm × tactic))) ← keptTable _

private unsafe def keptRewrConvImpl (th : thm) : ioconv := fun tm => do
  let c ← keptGet keptRewrRef (fun a b => ptrEq a b) (ptrAddrUnsafe th) th
    (fun _ => Simp.REWR_CONV_STAGED B th)
  c tm
/-- `REWR_CONV th`, its PART_MATCH set-up kept for the `th` object. -/
@[implemented_by keptRewrConvImpl]
opaque keptRewrConv (th : thm) : ioconv := Simp.REWR_CONV B th

private unsafe def keptPartMatchImpl (f : term → Except String term) (th : thm) :
    term → IO (Except String thm) := fun tm => do
  let c ← keptGet keptPartMatchRef (fun a b => ptrEq a.1 b.1 && ptrEq a.2 b.2)
    (ptrAddrUnsafe th ^^^ ptrAddrUnsafe f) (f, th)
    (fun _ => Drule.PART_MATCH_STAGED B f th)
  c tm
/-- `PART_MATCH f th`, its set-up kept for the `f` and `th` objects. -/
@[implemented_by keptPartMatchImpl]
opaque keptPartMatch (f : term → Except String term) (th : thm) :
    term → IO (Except String thm) := Drule.PART_MATCH B f th

private unsafe def keptMatchMpTacImpl (th : thm) : tactic := fun g => do
  let t ← keptGet keptMatchMpRef (fun a b => ptrEq a b) (ptrAddrUnsafe th) th
    (fun _ => Tactics.MATCH_MP_TAC_STAGED B th)
  t g
/-- `MATCH_MP_TAC th`, its work on `th` kept for the `th` object. -/
@[implemented_by keptMatchMpTacImpl]
opaque keptMatchMpTac (th : thm) : tactic := Tactics.MATCH_MP_TAC B th

private unsafe def keptMatchAcceptTacImpl (th : thm) : tactic := fun g => do
  let t ← keptGet keptMatchAcceptRef (fun a b => ptrEq a b) (ptrAddrUnsafe th) th
    (fun _ => Tactics.MATCH_ACCEPT_TAC_STAGED B th)
  t g
/-- `MATCH_ACCEPT_TAC th`, its PART_MATCH set-up kept for the `th` object. -/
@[implemented_by keptMatchAcceptTacImpl]
opaque keptMatchAcceptTac (th : thm) : tactic := Tactics.MATCH_ACCEPT_TAC B th
def PURE_REWRITE_CONV (ths : List thm) : ioconv := keptRewriteConv false id ths
def REWRITE_CONV := Simp.REWRITE_CONV' B
/-- `ORDERED_REWR_CONV ord th` (simp.ml 31): `REWR_CONV th`, failing unless
    the result `l = r` has `ord l r`. -/
def ORDERED_REWR_CONV := Simp.ORDERED_REWR_CONV B
def PURE_ONCE_REWRITE_CONV := Simp.PURE_ONCE_REWRITE_CONV' B
def ONCE_REWRITE_CONV := Simp.ONCE_REWRITE_CONV' B
def REWRITE_RULE := Simp.REWRITE_RULE B
def PURE_REWRITE_RULE := Simp.PURE_REWRITE_RULE B
def GEN_REWRITE_RULE := Simp.GEN_REWRITE_RULE B
def ONCE_REWRITE_RULE := Simp.ONCE_REWRITE_RULE B
def PURE_ONCE_REWRITE_RULE := Simp.PURE_ONCE_REWRITE_RULE B
def ASM_REWRITE_RULE := Simp.ASM_REWRITE_RULE B
def PURE_ASM_REWRITE_RULE := Simp.PURE_ASM_REWRITE_RULE B
def PURE_ONCE_ASM_REWRITE_RULE := Simp.PURE_ONCE_ASM_REWRITE_RULE B
def ONCE_ASM_REWRITE_RULE := Simp.ONCE_ASM_REWRITE_RULE B
def REWRITE_TAC := Simp.REWRITE_TAC B
def PURE_REWRITE_TAC := Simp.PURE_REWRITE_TAC B
def ONCE_REWRITE_TAC := Simp.ONCE_REWRITE_TAC B
def GEN_REWRITE_TAC := Simp.GEN_REWRITE_TAC B
def PURE_ONCE_REWRITE_TAC := Simp.PURE_ONCE_REWRITE_TAC B
def ASM_REWRITE_TAC := Simp.ASM_REWRITE_TAC B
def PURE_ASM_REWRITE_TAC := Simp.PURE_ASM_REWRITE_TAC B
def ONCE_ASM_REWRITE_TAC := Simp.ONCE_ASM_REWRITE_TAC B
def SIMP_CONV := Simp.SIMP_CONV' B
def PURE_SIMP_CONV := Simp.PURE_SIMP_CONV' B
def ONCE_SIMP_CONV := Simp.ONCE_SIMP_CONV' B
def SIMP_RULE := Simp.SIMP_RULE B
def PURE_SIMP_RULE := Simp.PURE_SIMP_RULE B
def ONCE_SIMP_RULE := Simp.ONCE_SIMP_RULE B
def SIMP_TAC := Simp.SIMP_TAC B
def PURE_SIMP_TAC := Simp.PURE_SIMP_TAC B
def ONCE_SIMP_TAC := Simp.ONCE_SIMP_TAC B
def ASM_SIMP_TAC := Simp.ASM_SIMP_TAC B
def PURE_ASM_SIMP_TAC := Simp.PURE_ASM_SIMP_TAC B
def ONCE_ASM_SIMP_TAC := Simp.ONCE_ASM_SIMP_TAC B
def empty_ss := Simp.empty_ss B
/-- `ss_of_thms thms ss` (simp.ml 240): add rewrites to a simpset. -/
def ss_of_thms := Simp.ss_of_thms B
/-- `ss_of_conv keytm conv ss` (simp.ml 245): add a conversion to a simpset. -/
def ss_of_conv := Simp.ss_of_conv
def basic_ss := Simp.basic_ss B
def set_basic_rewrites := Simp.set_basic_rewrites B
def extend_basic_rewrites := Simp.extend_basic_rewrites B
def basic_rewrites := Simp.basic_rewrites
def set_basic_convs := Simp.set_basic_convs B
def extend_basic_convs := Simp.extend_basic_convs B
def basic_convs := Simp.basic_convs
def basic_net := Simp.basic_net
def set_basic_congs := Simp.set_basic_congs
def extend_basic_congs := Simp.extend_basic_congs
def basic_congs := Simp.basic_congs
def AUGMENT_SIMPSET := Simp.AUGMENT_SIMPSET B
def ABBREV_TAC := Simp.ABBREV_TAC B
def EXPAND_TAC := Simp.EXPAND_TAC B
export Simp (gconv term_order REWRITES_CONV net_of_conv ss_of_thms ss_of_conv
  ss_of_congs ss_of_prover ss_of_provers ss_of_maker mk_prover augment apply_prover
  ONCE_DEPTH_SQCONV DEPTH_SQCONV REDEPTH_SQCONV TOP_DEPTH_SQCONV TOP_SWEEP_SQCONV)

/-- simp.ml 147-153: `mk_rewrites`' two `ITAUT` lemmas are proved where
    simp.ml defines `mk_rewrites`, not at its first use. -/
initialize simpMkRewritesLayer : Unit ← do
  match ← Simp.mkRewritesLemmas B with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"mk_rewrites lemmas: {e}")

/-- simp.ml 218: satisfy_prover's `t_tm = \`T\``, parsed once, here. -/
initialize simpSatisfyTLayer : Unit ← do
  match ← HolCore.Parser.parse_term "T" with
  | .ok t => Simp.theSatisfyTTm.set (some t)
  | .error e => throw (IO.userError s!"satisfy_prover T: {e}")

end Session

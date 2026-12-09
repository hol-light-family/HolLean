/- File: SessionCore/Smt.lean
smt.ml: the SMT-style prover.  When this module is imported, `smtLayer`
runs smt.ml's load-time actions in its order: the theorems it proves by
tactics, its load-time values (put in `HolCore.Smt.smtThms`), the first
simplification rules, the "functions" theory solver and the first lemmas.
It also installs GEN_SMT and SMT in HolMath/Base.lean's `genSmtRef` and
`smtRef`, for the pure modules.  This is the last file of SessionCore:
pair.ml, the first of SessionMath, comes next in hol_lib.ml.
-/
import SessionCore.Sat
import HolCore.Smt
import HolMath.Base

open HolCore HolCore.Kernel HolCore.Tactics HolCore.Simp

namespace Session

private def ioOkS {α : Type} (what : String) (x : IO (Except String α)) : IO α := do
  match ← x with
  | .ok v => pure v
  | .error e => throw (IO.userError s!"{what}: {e}")

/-- `prove(`goal`, tac)`: the tactic is built first, then the goal parsed. -/
private def proveS (goal : String) (tac : tactic) : ExceptT String IO thm := do
  let g ← ExceptT.mk (HolCore.Parser.parse_term goal)
  ExceptT.mk (Tactics.prove B g tac)

/-- smt.ml's load-time actions, in its order. -/
private def bootSmt : ExceptT String IO Unit := do
  let gsymEta ← liftExcept (Equal.GSYM ETA_AX)
  -- SMT_WITNESS (670-680)
  let witnessPthEx ← proveS "!P:A->bool. ?y. (?) P ==> P y"
    (THEN (THEN GEN_TAC
      (GEN_REWRITE_TAC (fun c => binderConvIO (landConvIO (randConvIO c))) [gsymEta]))
      (MESON_TAC []))
  let witnessPthAll ← proveS "!P:A->bool. ?y. ~((!) P) ==> ~P y"
    (THEN (THEN GEN_TAC
      (GEN_REWRITE_TAC (fun c => binderConvIO (landConvIO (randConvIO (randConvIO c))))
        [gsymEta]))
      (MESON_TAC []))
  -- SMT_SKOLEM (740-744)
  let skolemPthEx ← proveS "!P:A->bool. (?) P <=> P((@) P)"
    (THEN (THEN GEN_TAC (GEN_REWRITE_TAC (fun c => landConvIO (randConvIO c)) [gsymEta]))
      (MESON_TAC [C.SELECT_AX]))
  let skolemPthAll ← proveS "!P:A->bool. (!x. P x) <=> ~(?x. ~P x)" (MESON_TAC [])
  Smt.setupSmt B C T CONDS_ELIM_CONV { witnessPthEx, witnessPthAll, skolemPthEx, skolemPthAll }
  -- SMT_FUNCTIONS (1925-1927), smt_theories (1937)
  let fpth ← proveS "!f g:A->B. ~(f = g) ==> ?x. ~(f x = g x)"
    (REWRITE_TAC [C.FUN_EQ_THM, C.NOT_FORALL_THM])
  Smt.addFunctionsTheory B C fpth
  -- extend_smt_lemmas (1944-1949): OCaml evaluates the list right to left
  let lem2 ← proveS "!P:A->bool. (?x. P x) ==> P((@) P)" (MESON_TAC [C.SELECT_AX])
  let lem1 ← proveS ("!b (x:A) y. (b ==> (if b then x else y) = x) /\\\n" ++
                     "                     (~b ==> (if b then x else y) = y)")
    (THEN (THEN (REPEAT GEN_TAC) (BOOL_CASES_TAC (mk_var "b" bool_ty))) (REWRITE_TAC []))
  Smt.extend_smt_lemmas B [lem1, lem2]
  -- GEN_SMT and SMT for the pure modules (HolMath/Base.lean)
  HolLight.genSmtRef.set (fun lim ths tm => (Smt.GEN_SMT B lim ths tm).run)
  HolLight.smtRef.set (fun ths tm => (Smt.SMT B ths tm).run)

/-- smt.ml's load (see above). -/
initialize smtLayer : Unit ← ioOkS "setupSmt" bootSmt.run

/- -- The rules and tactics ------------------------------------------------- -/

/-- `GEN_SMT limit ths tm`. -/
def GEN_SMT (limit : Int) (ths : List thm) (tm : term) : IO (Except String thm) :=
  (Smt.GEN_SMT B limit ths tm).run
/-- `SMT ths tm = GEN_SMT (!smt_max_instances) ths tm`. -/
def SMT (ths : List thm) (tm : term) : IO (Except String thm) := (Smt.SMT B ths tm).run
/-- `SMT_TAC ths`. -/
def SMT_TAC (ths : List thm) : tactic := Smt.SMT_TAC B ths
/-- `ASM_SMT_TAC ths`. -/
def ASM_SMT_TAC (ths : List thm) : tactic := Smt.ASM_SMT_TAC B ths
/-- sets.ml's local `SMT_QUICK_TAC (asl,w) = ACCEPT_TAC (GEN_SMT 300 [] w) (asl,w)`
    (in OCaml local to SET_TAC; provided here for convenience). -/
def SMT_QUICK_TAC : tactic := fun (asl, w) => do
  match ← GEN_SMT 300 [] w with
  | .error e => return .error e
  | .ok th => Tactics.ACCEPT_TAC B th (asl, w)

/- -- Settings and tables ---------------------------------------------------- -/

abbrev smt_verbose := Smt.smt_verbose
abbrev smt_trace := Smt.smt_trace
abbrev smt_max_instances := Smt.smt_max_instances
abbrev smt_depth := Smt.smt_depth
abbrev smt_max_branches := Smt.smt_max_branches
abbrev smt_branches := Smt.smt_branches
abbrev smt_interpreted := Smt.smt_interpreted
abbrev smt_commutative := Smt.smt_commutative
abbrev smt_values := Smt.smt_values
abbrev smt_simp_net := Smt.smt_simp_net
abbrev smt_simp_heads := Smt.smt_simp_heads
abbrev smt_simp_ops := Smt.smt_simp_ops
abbrev smt_theories := Smt.smt_theories
abbrev smt_lemmas := Smt.smt_lemmas
abbrev smt_lemma_index := Smt.smt_lemma_index
abbrev smt_times := Smt.smt_times

/- -- Extension functions and conversions ------------------------------------ -/

/-- `extend_smt_convs convs`. -/
def extend_smt_convs (convs : List (term × HolCore.Equal.ioconv)) : IO (Except String Unit) :=
  (Smt.extend_smt_convs convs).run
/-- `extend_smt_rewrites ths`. -/
def extend_smt_rewrites (ths : List thm) : IO (Except String Unit) :=
  (Smt.extend_smt_rewrites B ths).run
/-- `extend_smt_values recognizer convs`. -/
def extend_smt_values (recognizer : term → Bool) (convs : List (term × HolCore.Equal.ioconv)) :
    IO (Except String Unit) := (Smt.extend_smt_values recognizer convs).run
/-- `extend_smt_lemmas ths`. -/
def extend_smt_lemmas (ths : List thm) : IO (Except String Unit) :=
  (Smt.extend_smt_lemmas B ths).run
/-- `smt_value tm`. -/
def smt_value (tm : term) : IO Bool := Smt.smt_value tm
/-- `SMT_SIMP_CONV`. -/
def SMT_SIMP_CONV : HolCore.Equal.ioconv := Smt.SMT_SIMP_CONV
/-- `SMT_SIMP_AT_CONV tms`. -/
def SMT_SIMP_AT_CONV (tms : List term) : HolCore.Equal.ioconv := Smt.SMT_SIMP_AT_CONV tms
/-- `SMT_PRESIMP_CONV`. -/
def SMT_PRESIMP_CONV : HolCore.Equal.ioconv := fun tm => do
  match ← Smt.smtThms.get with
  | some S => Smt.SMT_PRESIMP_CONV S tm
  | none => return .error "SMT: smt.ml not loaded"

end Session

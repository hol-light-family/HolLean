/- File: HolTest/UnitSmtTest.lean
Runtime test suite: the tests of HOL Light's UnitTests/smt_tests.ml that need
only the core (up to smt.ml), in file order, with the labels of the OCaml
driver ~/gxwork/upd11/smt/smt_core_tests.ml.  Each test prints `-> OK` or
`-> MISMATCH`; the SMT calls also print smt.ml's statistics (smt_verbose),
which match HOL Light's line for line when the translation is faithful.
The module imports SessionCore.Smt only, so that no later theory (pair.ml
to sets.ml) has extended the SMT tables: the results are those of HOL Light
loaded up to smt.ml.  The tests that need later theories are listed in
~/gxwork/upd11/smt_api.md.
Part of the Lean4 translation of HOL Light by Chris Walton 2026. -/

import SessionCore.Smt

open HolCore HolCore.Kernel HolCore.Bool HolCore.Tactics

namespace HolTest.UnitSmtTest
open Session

private def pt (s : String) : IO term := do
  match ← HolCore.Parser.parse_term s with
  | .ok t => pure t
  | .error e => throw (IO.userError s!"parse `{s}`: {e}")

private def ex {α : Type} (x : Except String α) : IO α :=
  match x with
  | .ok v => pure v
  | .error e => throw (IO.userError e)

/-- Run a test; an exception is a MISMATCH.  Prints the time as `TIME`. -/
private def run (lbl : String) (act : IO Bool) : IO Unit := do
  let t0 ← IO.monoNanosNow
  try
    IO.println (if ← act then s!"{lbl} -> OK" else s!"{lbl} -> MISMATCH")
  catch e => IO.println s!"{lbl} -> MISMATCH {e}"
  let t1 ← IO.monoNanosNow
  IO.println s!"TIME {lbl} {(Float.ofNat (t1 - t0)) / 1.0e9}"

/-- `sat_test tm` (smt_tests.ml 9-12). -/
private def satTest (lbl : String) (tm : IO term) : IO Unit := run lbl do
  let tm ← tm
  let th ← ex (← SAT_RULE tm)
  pure (concl th == tm && hyp th == [])

/-- `smt_test ths tm` (smt_tests.ml 42-45). -/
private def smtTest (lbl : String) (ths : List thm) (tm : IO term) : IO Unit := run lbl do
  let tm ← tm
  let th ← ex (← SMT ths tm)
  pure (concl th == tm && Lib.subset (hyp th) (Lib.unions (ths.map hyp)))

/-- `smt_test_fails ths tm` (smt_tests.ml 47-49). -/
private def smtFails (lbl : String) (ths : List thm) (tm : IO term) : IO Unit := run lbl do
  match ← SMT ths (← tm) with
  | .ok _ => pure false
  | .error _ => pure true

private def genSmt (lbl : String) (n : Int) (tm : IO term) : IO Unit := run lbl do
  let tm ← tm
  let th ← ex (← GEN_SMT n [] tm)
  pure (concl th == tm && hyp th == [])

private def genSmtFails (lbl : String) (n : Int) (tm : IO term) : IO Unit := run lbl do
  match ← GEN_SMT n [] (← tm) with
  | .ok _ => pure false
  | .error _ => pure true

private def bvar (s : String) : term := mk_var s bool_ty

private def upto (a b : Nat) : List Nat := (List.range (b + 1)).filter (· >= a)

-- SAT_RULE (smt_tests.ml 14-31).
#eval (do
  satTest "sat 1" (pt "(p ==> q) <=> (~q ==> ~p)")
  satTest "sat 3" (pt "(if p then q else r) <=> (p /\\ q) \\/ (~p /\\ r)")
  satTest "sat 4" (pt "~(~(a <=> b) <=> F) <=> ~(~(b <=> a) <=> F)")
  satTest "sat 5" (pt "T /\\ (p \\/ ~p) /\\ ~F")
  run "sat fails" do
    let a ← SAT_RULE (← pt "p ==> q")
    let b ← SAT_RULE (← pt "p /\\ F")
    pure (!(a matches .ok _) && !(b matches .ok _))
  satTest "sat alpha 1" (pt "(!x:A. P x) ==> (!y:A. P y)")
  satTest "sat alpha 2" (pt "(\\x:A. x) = f /\\ q \\/ r ==> r \\/ q /\\ (\\y:A. y) = f")
  run "SAT_TAC" do
    let _ ← ex (← prove (← pt "p /\\ (p ==> q) /\\ (q ==> r) ==> r") SAT_TAC)
    pure true
  run "ASM_SAT_TAC" do
    let _ ← ex (← prove (← pt "p /\\ (p ==> q) ==> (q ==> r) ==> r")
      (THEN (REPEAT (Tactics.STRIP_TAC B)) ASM_SAT_TAC))
    pure true
  : IO Unit)

-- Propositional logic (smt_tests.ml 55-120).
#eval (do
  smt_verbose.set true
  smtTest "prop 1" [] (pt "p \\/ ~p")
  smtTest "prop 2" [] (pt "(p ==> q) <=> (~q ==> ~p)")
  smtTest "prop 3" [] (pt "((p <=> q) <=> r) <=> (p <=> (q <=> r))")
  smtTest "prop 4" [] (pt "(if p then q else r) <=> (p ==> q) /\\ (~p ==> r)")
  smtTest "prop 5" [] (pt "p /\\ (q ==> r) ==> s <=> (~p \\/ q \\/ s) /\\ (~p \\/ ~r \\/ s)")
  smtTest "prop 6" [] (pt "(p <=> T) <=> p")
  smtTest "prop 7" [] (pt "~ ~ ~p <=> ~p")
  smtTest "prop 8" [] (pt "T")
  smtTest "prop 9" [] (pt "F ==> p")
  smtFails "prop fails 1" [] (pt "p ==> q")
  smtFails "prop fails 2" [] (pt "F")
  smtTest "chain" [] (do
    let x (i : Nat) := bvar ("x" ++ toString i)
    let rec chain : List term → Except String term
      | [a] => pure a
      | a :: r => do mk_iff a (← chain r)
      | [] => throw ""
    ex (do mk_iff (← chain ((upto 1 30).map x)) (← chain ((upto 1 30).reverse.map x))))
  smtTest "pigeonhole" [] (do
    let p (i j : Nat) := bvar ("p_" ++ toString i ++ "_" ++ toString j)
    ex (do
      let hyps ← (upto 1 6).mapM (fun i => list_mk_disj ((upto 1 5).map (p i)))
      let concs ← (upto 1 5).mapM (fun j => do
        let l ← (upto 1 5).mapM (fun i => (upto (i + 1) 6).mapM (fun i' => mk_conj (p i j) (p i' j)))
        pure (Lib.flat l))
      mk_imp (← list_mk_conj hyps) (← list_mk_disj (Lib.flat concs))))
  smtTest "truth 1" [] (pt "~(~(a <=> b) <=> F) <=> ~(~(b <=> a) <=> F)")
  smtTest "truth 2" [] (pt "(if p then F else q) <=> ~(p \\/ ~(q /\\ T))")
  smtTest "adders" [] (do
    let a (i : Nat) := bvar ("a" ++ toString i)
    let b (i : Nat) := bvar ("b" ++ toString i)
    let xor (p q : term) : Except String term := do mk_neg (← mk_iff p q)
    let rec sums (x y : Nat → term) (i : Nat) (c : term) (fuel : Nat) : Except String (List term) :=
      match fuel with
      | 0 => pure []
      | f + 1 =>
        if i == 16 then pure [] else do
          let s ← xor (← xor (x i) (y i)) c
          let c' ← mk_disj (← mk_conj (x i) (y i)) (← mk_conj c (← xor (x i) (y i)))
          pure (s :: (← sums x y (i + 1) c' f))
    let fT ← pt "F"
    ex (do
      let l1 ← sums a b 0 fT 17
      let l2 ← sums b a 0 fT 17
      list_mk_conj (← (l1.zip l2).mapM (fun (u, v) => mk_iff u v))))
  : IO Unit)

-- Equality and uninterpreted functions (smt_tests.ml 126-151, 290-297).
#eval (do
  smt_verbose.set true
  smtTest "euf 1" [] (pt "(f(f(f(f(f(x:A))))) = x) /\\ (f(f(f(x))) = x) ==> (f(x) = x)")
  smtTest "euf 2" [] (pt "(f a = (a:A)) ==> (f(f a) = a)")
  smtTest "euf 3" [] (pt "((a:A) = f a) /\\ ((g b (f a)) = (f (f a))) /\\ ((g a b) = (f (g b a)))
  ==> (g a b = a)")
  smtTest "euf 4" [] (pt "((u:A) = v) ==> (P u <=> P v)")
  smtTest "euf 5" [] (pt "(((a:A) = b) \\/ (c = d)) /\\ ((a = c) \\/ (b = d)) ==> (a = d) \\/ (b = c)")
  smtTest "euf 6" [] (pt "(f(f(f(f(a:A)))) = a) /\\ (f(f(f(f(f(f(a)))))) = a) /\\
  something(irrelevant:B) /\\
  (f(f(f(f(b)))) = f(f(f(f(f(f(f(f(f(f(c))))))))))) /\\
  ~(otherthing) /\\ ~(f(a) = a) /\\ ~(f(b) = b) /\\
  P(f(f(f(a)))) ==> P(f(a))")
  smtTest "euf 7" [] (pt "(if p then (x:A) = y else x = z) /\\ y = z ==> f x = (f z:B)")
  let h1 ← ex (ASSUME (← pt "(a:A) = b"))
  let h2 ← ex (ASSUME (← pt "(b:A) = c"))
  smtTest "euf assume" [h1, h2] (pt "(f:A->B) a = f c")
  smtTest "euf bool 1" [] (pt "(f:bool->A) (p <=> q) = f (q <=> p)")
  smtTest "euf bool 2" [] (pt "(f:bool->A) (~p) = a /\\ f (p ==> F) = b ==> a = b")
  smtTest "euf bool 3" [] (pt "(f:bool->A) ((x:B) = y) = f (y = x)")
  smtFails "euf fails" [] (pt "(f:A->A) x = f y ==> x = y")
  smtTest "diamond" [] (do
    let aty ← HolCore.Parser.parse_type "A" >>= IO.ofExcept
    let v (s : String) (i : Nat) := mk_var (s ++ toString i) aty
    let eq (l r : term) := safe_mk_eq l r
    ex (do
      let steps ← (upto 0 29).mapM (fun i => do
        mk_disj (← mk_conj (eq (v "x" i) (v "y" i)) (eq (v "y" i) (v "x" (i + 1))))
                (← mk_conj (eq (v "x" i) (v "z" i)) (eq (v "z" i) (v "x" (i + 1)))))
      mk_imp (← list_mk_conj steps) (eq (v "x" 0) (v "x" 30))))
  : IO Unit)

-- Quantifiers (smt_tests.ml 300-410).
#eval (do
  smt_verbose.set true
  smtTest "quant 2" [] (pt "(!x:A. P x ==> Q x) /\\ P a ==> Q a")
  smtTest "quant 3" [] (pt "(!x:A y. R x y ==> R y x) /\\ R a b ==> R b a")
  smtTest "quant 4" [] (pt "(!x:A y z. R x y /\\ R y z ==> R x z) /\\ R a b /\\ R b c /\\ R c d ==> R a d")
  smtTest "quant 5" [] (pt "(?x:A. !y:B. R x y) ==> !y. ?x. R x y")
  smtTest "quant 8" [] (pt "~(!x:A. P x) <=> ?x. ~P x")
  smtTest "quant 9" [] (pt "?x:A. P x ==> !y. P y")
  smtTest "quant bool" [] (pt "(!b. P b) <=> P T /\\ P F")
  smtTest "quant unique" [] (pt "(?!x:A. P x) /\\ P a /\\ P b ==> a = b")
  smtTest "match 2" [] (pt "(!x:A. f(f x) = x) ==> f(f(f a)) = f a")
  smtTest "match 4" [] (pt "(!x:A. ?y:A. R x y) ==> ?z. R a z")
  smtTest "one-point 3" [] (pt "(!y:B. (?x:A. y = f x /\\ P x) ==> Q y) /\\ (!y. Q y ==> R y) /\\ P a
  ==> R (f a)")
  smtTest "last resort select" [] (pt "(y:A) = (@x. P x) /\\ (?x. P x) ==> P y")
  smtTest "unify" [] (pt "(!a:A. P (\\i:B. a) ==> Q a) /\\ (!a:B->A. P a) ==> !b. Q b")
  smtTest "skolem 1" [] (pt "(!x:A. ?y:B. R x y) ==> ?f. !x. R x (f x)")
  smtTest "skolem 2" [] (pt "!f:A->B. (!y. ?x. f x = y) <=> (?g. !y. f (g y) = y)")
  smtTest "skolem 3" [] (pt "(!x:A. P x <=> ?y:B. R x y) ==> ?f. !x. P x ==> R x (f x)")
  smtTest "skolem 5" [] (pt "(!x:A. ?y:B. R x y) /\\ a = b ==> ?u v. R a u /\\ R b v /\\ u = v")
  smtFails "quant fails" [] (pt "(!x:A. P x ==> Q x) ==> !x. Q x")
  : IO Unit)

-- Functions given by abstractions; names of bound variables
-- (smt_tests.ml 416-437).
#eval (do
  smt_verbose.set true
  smtTest "fun 2" [] (pt "(!x. f x = g x) ==> (\\y. f y) = (\\y:A. g y:B)")
  smtTest "fun proper" [] (pt "(!R:A->A->bool. proper R = (\\x y. R x y /\\ ~(x = y))) /\\ proper l a b
  ==> l a b /\\ ~(a = b)")
  let aty ← HolCore.Parser.parse_type "A" >>= IO.ofExcept
  let name (s : String) : IO term := do
    let t ← pt s
    ex (do let f ← vsubst [(mk_var "%0" aty, mk_var "a" aty)]; pure (f t))
  smtTest "names 1" [] (name "(\\v:A. a:A) = (\\v. v) ==> P (\\v:A. a:A) ==> (P:(A->A)->bool) (\\v. v)")
  smtFails "names 2" [] (name "P (\\v:A. a:A) ==> (P:(A->A)->bool) (\\v. v)")
  : IO Unit)

-- GEN_SMT and its limit (smt_tests.ml 453-468).
#eval (do
  smt_verbose.set true
  genSmt "GEN_SMT 1" 1 (pt "(!x:A. P x ==> Q x) /\\ P a ==> Q a")
  genSmtFails "GEN_SMT 0 fails" 0 (pt "(!x:A. P x ==> Q x) /\\ P a ==> Q a")
  genSmt "GEN_SMT 1 cong" 1 (pt "x:A = y ==> (f:A->B) x = f y")
  genSmt "GEN_SMT 0 prop" 0 (pt "p /\\ (p ==> q) ==> q")
  genSmtFails "GEN_SMT 0 cong fails" 0 (pt "x:A = y ==> (f:A->B) x = f y")
  smt_verbose.set false
  : IO Unit)

-- Extra core tests (not in smt_tests.ml): theorems with type variables given
-- to SMT, conditionals, quantifier splitting.
#eval (do
  smt_verbose.set true
  smtTest "extra I_THM" [I_THM] (pt "I (f (I (x:A))) = (f x:B)")
  smtTest "extra EQ_SYM_EQ" [EQ_SYM_EQ] (pt "(!x:A. P x ==> x = a) /\\ P b ==> a = b")
  smtTest "extra SELECT_UNIQUE" [C.SELECT_UNIQUE] (pt "(!y:A. P y <=> y = b) ==> (@x. P x) = b")
  smtTest "extra COND_RAND" [] (pt "(f:A->B) (if b then x else y) = (if b then f x else f y)")
  smtTest "extra forall and" [] (pt "(!x:A. P x /\\ Q x) <=> (!x. P x) /\\ (!x. Q x)")
  smtFails "extra fails" [I_THM] (pt "(f:A->A) x = x")
  smt_verbose.set false
  : IO Unit)

end HolTest.UnitSmtTest

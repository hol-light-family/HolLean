/- File: HolTest/UnitBasicTest.lean
Runtime test suite: HOL Light's own UnitTests/basic_tests.ml, translated
assertion by assertion, in file order.  Each OCaml `assert` becomes one
`-> OK` / `-> MISMATCH` line; a toplevel command that must merely succeed
(`define`, `prove`, `top_thm`, ...) becomes an assertion that it succeeds.
Every assertion passes in real HOL Light (checked at a4e3638).

Not translated: the "pa_j preprocessor" block (basic_tests.ml 655-666), which
tests OCaml's camlp5 lexer (`unset_jrh_lexer`, an OCaml `function` over
`Unix.sockaddr`), not HOL Light.
Part of the Lean4 translation of HOL Light by Chris Walton 2026. -/

import HolTest.CommonTest

open HolCore.Kernel HolTest.CommonTest

namespace HolTest.UnitBasicTest
open Session HolLight.Syntax
open HolCore.Equal (lhs rhs)
open HolCore.Basics (genvar_index genvars genvar_index_goal)

private def ok (lbl : String) (b : Bool) : IO Unit :=
  IO.println (if b then s!"{lbl} -> OK" else s!"{lbl} -> MISMATCH")

private def pt (s : String) : IO term := do
  match ← HolCore.Parser.parse_term s with
  | .ok t => pure t
  | .error e => throw (IO.userError s!"parse `{s}`: {e}")

/-- Run an assertion; an exception is a MISMATCH. -/
private def run (lbl : String) (act : IO Bool) : IO Unit := do
  try ok lbl (← act) catch e => IO.println s!"{lbl} -> MISMATCH {e}"

/-- `rhs (concl (conv tm)) = expected`. -/
private def rhsIs (conv : term → IO (Except String thm)) (tm want : String) : IO Bool := do
  match ← conv (← pt tm) with
  | .ok th => pure ((← IO.ofExcept (rhs (concl th))) == (← pt want))
  | .error e => throw (IO.userError e)

/-- `assert_conv conv tm tm'` (basic_tests.ml 5-7). -/
private def assertConv (conv : term → IO (Except String thm)) (tm want : String) : IO Bool := do
  let t ← pt tm; let t' ← pt want
  match ← conv t with
  | .ok th =>
    let etm := concl th
    pure (hyp th == [] && is_eq etm &&
          (lhs etm |>.toOption) == some t && (rhs etm |>.toOption) == some t')
  | .error e => throw (IO.userError e)

/-- A command that must succeed. -/
private def succeeds (act : IO (Except String α)) : IO Bool := do
  match ← act with
  | .ok _ => pure true
  | .error e => throw (IO.userError e)

private def ex (x : Except String α) : IO α := IO.ofExcept x

private def pty (s : String) : IO hol_type := do ex (← HolCore.Parser.parse_type s)

/-- OCaml's `subst ilist tm`. -/
private def substT (il : List (term × term)) (tm : term) : IO term := do
  let f ← ex (← HolCore.Basics.subst il)
  ex (← f tm)

private def mkEqT (l r : term) : IO term := do ex ((← ex (← mk_eq)) (l, r))

/-- `concl (rule tm) = tm` (the `ok rule tm` of basic_tests.ml 365 etc.). -/
private def okRule (rule : term → IO (Except String thm)) (tm : term) : IO Bool := do
  match ← rule tm with
  | .ok th => pure (concl th == tm)
  | .error e => throw (IO.userError e)

/-- `can rule tm`. -/
private def canRule (rule : term → IO (Except String thm)) (tm : term) : IO Bool := do
  match ← rule tm with
  | .ok _ => pure true
  | .error _ => pure false

-- Verbose descriptive names for quantifiers/logical consts (13-17).
#eval (do
  for (a, b) in [("T", "true"), ("F", "false"), ("!(x:A). P x", "forall (x:A). P x"),
                 ("?(x:A). P x", "exists (x:A). P x"),
                 ("?!(x:A). P x", "existsunique (x:A). P x")] do
    run s!"`{a}` = `{b}`" (do pure ((← pt a) == (← pt b)))
  : IO Unit)

-- COMPUTE_CONVs (23-33).
#eval (do
  ensureHolPrefixThroughInt
  run "NUM_COMPUTE_CONV if x" (rhsIs NUM_COMPUTE_CONV
    "if x then 1 + 2 else 3 + 4" "if x then 1 + 2 else 3 + 4")
  run "NUM_COMPUTE_CONV if true" (rhsIs NUM_COMPUTE_CONV
    "if true then 1 + 2 else 3 + 4" "3")
  run "NUM_COMPUTE_CONV lambda" (rhsIs NUM_COMPUTE_CONV
    "\\x. x + (1 + 2)" "\\x. x + (1 + 2)")
  run "NUM_COMPUTE_CONV beta" (rhsIs NUM_COMPUTE_CONV
    "(\\x. x + (1 + 2)) (3 + 4)" "10")
  run "NUM_COMPUTE_CONV unknown_fn" (rhsIs NUM_COMPUTE_CONV
    "(unknown_fn:num->num) (1+2)" "(unknown_fn:num->num) 3")
  : IO Unit)

-- List-specific evaluation conversions (39-46).
#eval (do
  ensureHolPrefixThroughInt
  run "LIST_OF_SEQ_CONV" (assertConv LIST_OF_SEQ_CONV
    "list_of_seq (\\i. f(i + 17):B) 3" "[f (0 + 17):B; f (1 + 17); f (2 + 17)]")
  run "EL_CONV" (assertConv EL_CONV "EL 1 [0;1;2;3;4]" "1")
  run "LENGTH_CONV" (assertConv LENGTH_CONV "LENGTH[1;2;3;4;5]" "5")
  run "REVERSE_CONV" (assertConv REVERSE_CONV "REVERSE[a:X;b;c;d]" "[d:X;c;b;a]")
  : IO Unit)

-- basic_compset (52-83).
#eval (do
  ensureHolPrefixThroughInt
  match ← basic_compset with
  | .error e => IO.println s!"basic_compset -> MISMATCH {e}"
  | .ok cs =>
    let cv := CBV_CONV cs
    let wcv := WEAK_CBV_CONV cs
    run "WEAK_CBV_CONV gabs" (rhsIs wcv
      "(\\((x,y),(z,w)). x + y + z + w) ((1,2),(3,4))" "1 + 2 + 3 + 4")
    run "CBV_CONV gabs" (rhsIs cv
      "(\\((x,y),(z,w)). x + y + z + w) ((1,2),(3,4))" "1 + 2 + 3 + 4")
    run "WEAK_CBV_CONV body not reduced" (rhsIs wcv
      "(\\((x,y),(z,w)):(num#num)#(num#num). true /\\ true)"
      "(\\((x,y),(z,w)):(num#num)#(num#num). true /\\ true)")
    run "CBV_CONV body reduced" (rhsIs cv
      "(\\((x,y),(z,w)):(num#num)#(num#num). true /\\ true)"
      "(\\((x,y),(z,w)):(num#num)#(num#num). true)")
    run "WEAK_CBV_CONV match" (rhsIs wcv
      "match [1;2;3;4;5] with [] -> [] | CONS x (CONS y z) -> z" "[3; 4; 5]")
    run "CBV_CONV match" (rhsIs cv
      "match [1;2;3;4;5] with [] -> [] | CONS x (CONS y z) -> z" "[3; 4; 5]")
    run "WEAK_CBV_CONV let" (rhsIs wcv "let x = 1 in x + 2" "1 + 2")
    run "CBV_CONV let" (rhsIs cv "let x = 1 in x + 2" "1 + 2")
  : IO Unit)

-- Benign redefinition with a polymorphic type (90-93), and of an inductive
-- definition (100-107): each command run twice, both must succeed.
#eval (do
  ensureDefine
  let d := "(h_benign:A list -> num) [] = 0 /\\ h_benign (CONS _ t) = 1 + h_benign t"
  run "define h_benign" (do succeeds (define (← pt d)))
  run "define h_benign again (benign)" (do succeeds (define (← pt d)))
  let i := "(forall s. steps (step:S->S->bool) 0 (s:S) (s:S)) /\\ " ++
           "(forall s s'' n. (exists s'. step s s' /\\ steps step n s' s'') " ++
           "==> steps step (n+1) s s'')"
  run "new_inductive_definition steps" (do succeeds (new_inductive_definition (← pt i)))
  run "new_inductive_definition steps again (benign)"
    (do succeeds (new_inductive_definition (← pt i)))
  : IO Unit)

-- Benign redefinition of a coinductive definition (113-118).
#eval (do
  ensureHolPrefixThroughInt
  let c := "forall s s'. step s s' /\\ diverges (step:S->S->bool) s' " ++
           "==> diverges step s"
  run "new_coinductive_definition diverges"
    (do succeeds (new_coinductive_definition (← pt c)))
  run "new_coinductive_definition diverges again (benign)"
    (do succeeds (new_coinductive_definition (← pt c)))
  : IO Unit)

/-- A goalstack command that must succeed. -/
private def step (act : IO α) : IO Bool := do let _ ← act; pure true

-- The `er` command of the subgoal package (126-179): each case's proof in
-- THEN form, then in g-e(er) form ending in top_thm.
#eval (do
  ensureHolPrefixThroughInt
  -- case 1: er rotates 1 subgoal
  run "er case 1 (prove)" (succeeds (HolLight.prove r"x + 1 = 1 + x /\ 1 + 1 = 2"
    (CONJ_TAC THENL [ALL_TAC, ARITH_TAC] THEN REWRITE_TAC [ADD_SYM])).run)
  run "er case 1 (g/e/er)" (do
    let _ ← g (← pt "x + 1 = 1 + x /\\ 1 + 1 = 2")
    let _ ← e CONJ_TAC
    let _ ← er ALL_TAC
    let _ ← e ARITH_TAC
    let _ ← e (REWRITE_TAC [ADD_SYM])
    step top_thm)
  -- case 2: er rotates 2 subgoals
  let c2 := "(x + 1 = 1 + x /\\ (x + y) + z = x + (y + z)) /\\ 1 + 1 = 2"
  run "er case 2 (prove)" (succeeds
    (HolLight.prove r"(x + 1 = 1 + x /\ (x + y) + z = x + (y + z)) /\ 1 + 1 = 2"
      (CONJ_TAC THENL [CONJ_TAC, ARITH_TAC] THEN REWRITE_TAC [ADD_AC])).run)
  run "er case 2 (g/e/er)" (do
    let _ ← g (← pt c2)
    let _ ← e CONJ_TAC
    let _ ← er CONJ_TAC
    let _ ← e ARITH_TAC
    let _ ← e (REWRITE_TAC [ADD_AC])
    let _ ← e (REWRITE_TAC [ADD_AC])
    step top_thm)
  -- case 2': as case 2, with a b() after the er
  run "er case 2' (prove)" (succeeds
    (HolLight.prove r"(x + 1 = 1 + x /\ (x + y) + z = x + (y + z)) /\ 1 + 1 = 2"
      (CONJ_TAC THENL [CONJ_TAC, ARITH_TAC] THEN REWRITE_TAC [ADD_AC])).run)
  run "er case 2' (g/e/er/b)" (do
    let _ ← g (← pt c2)
    let _ ← e CONJ_TAC
    let _ ← er CONJ_TAC
    let _ ← b
    let _ ← er CONJ_TAC
    let _ ← e ARITH_TAC
    let _ ← e (REWRITE_TAC [ADD_AC])
    let _ ← e (REWRITE_TAC [ADD_AC])
    step top_thm)
  -- case 3: er rotates no subgoal (ARITH_TAC discharges it)
  run "er case 3 (prove)" (succeeds (HolLight.prove r"x + 1 = 1 + x /\ 1 + 1 = 2"
    (CONJ_TAC THENL [ARITH_TAC, ARITH_TAC])).run)
  run "er case 3 (g/e/er)" (do
    let _ ← g (← pt "x + 1 = 1 + x /\\ 1 + 1 = 2")
    let _ ← e CONJ_TAC
    let _ ← er ARITH_TAC
    let _ ← e ARITH_TAC
    step top_thm)
  : IO Unit)

-- Functions in lib (186-189).
#eval (do
  ok "find_index ((=) 10) [0;10;20] = Some 1"
    (HolCore.Lib.find_index (· == 10) [0, 10, 20] == some 1)
  ok "find_index ((=) 99) [0;10;20] = None"
    (HolCore.Lib.find_index (· == 99) [0, 10, 20] == none)
  ok "index 10 [0;10;20] = 1"
    (match HolCore.Lib.index 10 [0, 10, 20] with | .ok n => n == 1 | .error _ => false)
  ok "not (can (index 99) [0;10;20])"
    (match HolCore.Lib.index 99 [0, 10, 20] with | .ok _ => false | .error _ => true)
  : IO Unit)

-- bignum (198-212): `num n` is the Rat `n`, `//` is division.
#eval (do
  ok "power_num (num 0) (num 0) = num 1" (HolCore.Lib.power_num 0 0 == 1)
  ok "pow (num 0) 0 = num 1" (HolCore.Lib.pow 0 0 == 1)
  ok "power_num (num 2) (num 3) = num 8" (HolCore.Lib.power_num 2 3 == 8)
  ok "power_num (1/2) (num 3) = 1/8" (HolCore.Lib.power_num (1/2) 3 == 1/8)
  ok "power_num (1/2) (num 4) = 1/16" (HolCore.Lib.power_num (1/2) 4 == 1/16)
  ok "power_num (1/2) (num (-3)) = num 8" (HolCore.Lib.power_num (1/2) (-3) == 8)
  ok "power_num (1/2) (num (-4)) = num 16" (HolCore.Lib.power_num (1/2) (-4) == 16)
  ok "power_num (1/2) (num 0) = num 1" (HolCore.Lib.power_num (1/2) 0 == 1)
  ok "pow (num 2) 3 = num 8" (HolCore.Lib.pow 2 3 == 8)
  ok "pow (1/2) 3 = 1/8" (HolCore.Lib.pow (1/2) 3 == 1/8)
  ok "pow (1/2) 4 = 1/16" (HolCore.Lib.pow (1/2) 4 == 1/16)
  ok "pow (1/2) (-3) = num 8" (HolCore.Lib.pow (1/2) (-3) == 8)
  ok "pow (1/2) (-4) = num 16" (HolCore.Lib.pow (1/2) (-4) == 16)
  ok "pow (1/2) 0 = num 1" (HolCore.Lib.pow (1/2) 0 == 1)
  : IO Unit)

-- UNIFY_REFL_TAC (218-222).
#eval (do
  ensureHolPrefixThroughInt
  run "UNIFY_REFL_TAC_TEST" (succeeds
    (HolLight.prove r"?x. 1 = x" (META_EXISTS_TAC THEN UNIFY_REFL_TAC)).run)
  run "UNIFY_REFL_TAC_TEST2" (succeeds
    (HolLight.prove r"?f. y + z = f y z" (META_EXISTS_TAC THEN UNIFY_REFL_TAC)).run)
  run "UNIFY_REFL_TAC_TEST3" (succeeds
    (HolLight.prove r"?f. y + 1 = f y 0" (META_EXISTS_TAC THEN UNIFY_REFL_TAC)).run)
  : IO Unit)

-- ITAUT_TAC with metavariables of the goal from META_EXISTS_TAC inside THEN,
-- that it returns no metavariables of its own, and that the results of
-- ITAUT_TAC and UNIFY_REFL_TAC do not depend on earlier calls of genvar
-- (224-242).
#eval (do
  ensureHolPrefixThroughInt
  let tm1 ← pt "?x:A. (P x ==> P x) /\\ ((!y:B. Q y) ==> Q b)"
  let tm2 ← pt "?x:A. (P x ==> P x) /\\ (Q x ==> Q x)"
  let tm3 ← pt "(!x:A. P x) ==> P a /\\ P b"
  let tm4 ← pt "y + 1 = (f:num->num->num) y 0"
  let tac := META_EXISTS_TAC THEN CONJ_TAC THEN ITAUT_TAC
  run "ITAUT_TAC with META_EXISTS_TAC metavariables" (do
    let th1 ← ex (← prove tm1 tac)
    if !(concl th1 == tm1) then return false
    let th2 ← ex (← prove tm2 tac)
    pure (concl th2 == tm2))
  run "ITAUT_TAC returns no metavariables or goals" (do
    let ((mvs, _), gls, _) ← ex (← ITAUT_TAC ([], tm3))
    pure (mvs.isEmpty && gls.isEmpty))
  run "UNIFY_REFL_TAC instantiation independent of genvar" (do
    let inst : IO HolCore.Drule.instantiation := do
      let ((_, i), _, _) ← ex (← UNIFY_REFL_TAC ([], tm4)); pure i
    let i1 ← inst
    let _ ← HolCore.Basics.genvar (← pty "num")
    pure ((← inst) == i1))
  : IO Unit)

/-- `simp_test conv thl tm` (250-253): the conversion's theorem has `tm` on
the left and only hypotheses of `thl`; its right side. -/
private def simpTest (conv : List thm → term → IO (Except String thm))
    (thl : List thm) (tm : term) : IO term := do
  let th ← IO.ofExcept (← conv thl tm)
  let l ← IO.ofExcept (lhs (concl th))
  unless l == tm && HolCore.Lib.subset (hyp th)
      (HolCore.Lib.itlist (fun t acc => HolCore.Lib.union (hyp t) acc) thl []) do
    throw (IO.userError "simp_test: assertion failed")
  IO.ofExcept (rhs (concl th))

private def asm (s : String) : IO thm := do IO.ofExcept (ASSUME (← pt s))

-- Instantiation of variables in the conditions of conditional rewrites that
-- are not determined by the LHS (find_witnesses and satisfy_prover) (255-305).
#eval (do
  ensureHolPrefixThroughInt
  let rule ← asm "!s:B x:A. P s x ==> f x = x"
  let rrule ← asm "!s:B x:A. P s x ==> (f:A->A) x = g s x"
  let fact ← asm "(P:B->A->bool) c q"
  let tm ← pt "(f:A->A) q"
  let q ← pt "q:A"
  run "SIMP_CONV [rule; fact]" (do pure ((← simpTest SIMP_CONV [rule, fact] tm) == q))
  run "PURE_SIMP_CONV [rule; fact]"
    (do pure ((← simpTest PURE_SIMP_CONV [rule, fact] tm) == q))
  run "ONCE_SIMP_CONV [rule; fact]"
    (do pure ((← simpTest ONCE_SIMP_CONV [rule, fact] tm) == q))
  run "SIMP_CONV [rrule; fact]"
    (do pure ((← simpTest SIMP_CONV [rrule, fact] tm) == (← pt "(g:B->A->A) c q")))
  run "SIMP_CONV [rule] no change" (do pure ((← simpTest SIMP_CONV [rule] tm) == tm))
  run "SIMP_CONV [rule; P c z] no change"
    (do pure ((← simpTest SIMP_CONV [rule, ← asm "(P:B->A->bool) c z"] tm) == tm))
  run "SIMP_CONV [rule; P c T] no change"
    (do pure ((← simpTest SIMP_CONV [rule, ← asm "(P:B->bool->bool) c T"] tm) == tm))
  run "REWRITE_CONV [rule; fact] no change"
    (do pure ((← IO.ofExcept (rhs (concl (← IO.ofExcept (← REWRITE_CONV [rule, fact] tm)))))
              == tm))
  : IO Unit)

#eval (do
  ensureHolPrefixThroughInt
  let rule ← asm "!s:B x:A. P s x /\\ Q s x ==> f x = x"
  let tm ← pt "(f:A->A) q"
  run "SIMP_CONV backtracks over facts" (do
    pure ((← simpTest SIMP_CONV
      [rule, ← asm "(P:B->A->bool) c q", ← asm "(P:B->A->bool) d q",
       ← asm "(Q:B->A->bool) d q"] tm) == (← pt "q:A")))
  run "SIMP_CONV conjuncts disagree: no change" (do
    pure ((← simpTest SIMP_CONV
      [rule, ← asm "(P:B->A->bool) c q", ← asm "(Q:B->A->bool) d q"] tm) == tm))
  let rule' ← asm "!s:B t:C x:A. P s x /\\ R t x ==> (f:A->A) x = g s x"
  run "SIMP_CONV existential and RHS variables" (do
    pure ((← simpTest SIMP_CONV
      [rule', ← asm "(P:B->A->bool) c q", ← asm "(R:C->A->bool) d q"] tm)
      == (← pt "(g:B->A->A) c q")))
  : IO Unit)

#eval (do
  ensureHolPrefixThroughInt
  let rule ← asm "!s:B x:A. P s x ==> f x = x"
  run "SIMP_CONV fact from antecedent" (do
    pure ((← simpTest SIMP_CONV [rule] (← pt "(P:B->A->bool) c q ==> (f:A->A) q = q"))
          == (← pt "T")))
  run "ASM_SIMP_TAC fact from assumptions" (succeeds
    (HolLight.prove r"(!s:B x:A. P s x ==> f x = x) /\ P c q ==> f q = q"
      (STRIP_TAC THEN ASM_SIMP_TAC [])).run)
  : IO Unit)

#eval (do
  ensureHolPrefixThroughInt
  let rule ← asm "!s:A x:A. P s x ==> (f:A->A) x = g s x"
  let fq ← pt "(f:A->A) q"
  run "SIMP_CONV LHS inside RHS: not used" (do
    pure ((← simpTest SIMP_CONV [rule, ← asm "(P:A->A->bool) (f q) q"] fq) == fq))
  let rule ← asm "!x:A y:A. R x y ==> (f:A->A) x = f y"
  let facts := [← asm "(R:A->A->bool) a b", ← asm "(R:A->A->bool) b a"]
  for s in ["(f:A->A) a", "(f:A->A) b"] do
    run s!"SIMP_CONV permutative decreases: {s}" (do
      let tm ← pt s
      let tm' ← simpTest SIMP_CONV (rule :: facts) tm
      pure (tm' == tm || HolCore.Simp.term_order tm tm'))
  : IO Unit)

-- MESON on unapplied and partially applied equalities with a variable in
-- head position (307-314).
#eval (do
  ensureHolPrefixThroughInt
  run "MESON ALL2 (=)" (succeeds
    (MESON [] (← pt "ALL2 (=) (l:num list) m /\\ (!f:num->bool. f 1) ==> ALL2 (=) l m")))
  run "MESON P (=)" (succeeds
    (MESON [] (← pt "(!g:num->num->bool. P g ==> Q (g 1)) /\\ P (=) ==> Q ((=) 1)")))
  : IO Unit)

-- The variables made by MESON avoid variables of the goal named like them,
-- free or bound, and its equality axioms work when the goal has variables
-- named like theirs (316-331).
#eval (do
  ensureHolPrefixThroughInt
  let num ← pty "num"
  let v1 := mk_var "_v1" num
  let v2 := mk_var "_v2" num
  let tm1 ← substT [(v1, ← pt "a:num"), (v2, ← pt "b:num")]
              (← pt r"(!x. P x a ==> Q x b) /\ P b a ==> Q b b")
  let tm2 ← ex (HolCore.Bool.mk_imp
              (← ex (HolCore.Bool.mk_forall v1 (← ex (HolCore.Bool.mk_imp
                  (← ex (mk_comb (← pt "P:num->bool") v1))
                  (← ex (mk_comb (← pt "Q:num->bool") v1))))))
              (← pt "P (a:num) ==> Q a"))
  run "MESON avoids _v1/_v2 of the goal" (do
    if !(← okRule (MESON []) tm1) then return false
    okRule (MESON []) tm2)
  run "MESON equality axioms with x0 y0 x y" (succeeds
    (MESON [] (← pt r"x0 = y0 /\ x = y /\ P (f (x0:num) (x:bool)) ==> P (f y0 y)")))
  run "MESON R x0 y0" (succeeds
    (MESON [] (← pt "(!x y. R x (y:num)) ==> R (x0:num) (y0:num)")))
  : IO Unit)

-- The variables abstracted over by NUM_SIMPLIFY_CONV avoid the variables of
-- the term named like them, free or bound (333-344).
#eval (do
  ensureHolPrefixThroughInt
  let num ← pty "num"
  let v1 := mk_var "_v1" num
  let v2 := mk_var "_v2" num
  run "NUM_SIMPLIFY_CONV keeps the term on the left" (do
    let c1 ← substT [(v1, ← pt "a:num"), (v2, ← pt "b:num")]
               (← pt "PRE a + (b - a) + a DIV 3 = b")
    let c2 ← ex (HolCore.Bool.mk_forall v1
               (← mkEqT v1 (← ex ((← ex (HolCore.Basics.mk_binop (← pt "(+):num->num->num") v1)) (← pt "0")))))
    let tm ← ex (HolCore.Bool.mk_conj c1 c2)
    let th ← ex (← NUM_SIMPLIFY_CONV tm)
    pure ((← ex (lhs (concl th))) == tm))
  : IO Unit)

-- REAL_ARITH's elimination of abs, max and min on a term with a variable
-- named like the one it abstracts over (346-354).
#eval (do
  ensureHolPrefixThroughInt
  run "REAL_ARITH abs/max/min with _v1" (do
    let tm ← substT [(mk_var "_v1" (← pty "real"), ← pt "z:real")]
               (← pt r"abs(z - x) >= &0 /\ max z x >= z /\ min z x <= x")
    okRule REAL_ARITH tm)
  : IO Unit)

/-- `cases ty mk` (basic_tests.ml 366-368): the conjunction of `mk a_i b_i`
for i = 1..30. -/
private def casesT (ty : hol_type) (mk : term → term → IO term) : IO term := do
  let vars (s : String) := (List.range 30).map (fun i => mk_var s!"{s}{i+1}" ty)
  ex (HolCore.Bool.list_mk_conj (← ((vars "a").zip (vars "b")).mapM (fun (a, b) => mk a b)))

-- The linear arithmetic procedures split into cases only where a refutation
-- uses the assumption of a case, and abs, max and min are still eliminated
-- where that is needed (356-388).
#eval (do
  ensureHolPrefixThroughInt
  let neqs (ty : String) : IO term := do
    casesT (← pty ty) (fun a b => do ex (HolCore.Bool.mk_neg (← mkEqT a b)))
  run "ARITH_RULE 30 disequations" (do
    okRule ARITH_RULE (← ex (HolCore.Bool.mk_imp (← neqs "num")
      (← pt r"x < y /\ y < z ==> x + 1 < z"))))
  run "INT_ARITH 30 disequations" (do
    okRule INT_ARITH (← ex (HolCore.Bool.mk_imp (← neqs "int")
      (← pt r"x:int < y /\ y < z ==> x + &1 < z"))))
  run "REAL_ARITH 30 abs/max atoms" (do
    let cs ← casesT (← pty "real") (fun a b => do
      substT [(a, ← pt "a:real"), (b, ← pt "b:real")] (← pt "abs(a - b) >= max a b"))
    okRule REAL_ARITH (← ex (HolCore.Bool.mk_imp cs (← pt r"x:real < y /\ y < z ==> x < z"))))
  run "REAL_ARITH abs triangle" (do
    okRule REAL_ARITH (← pt r"abs(x - y) < e /\ abs(y - z) < e ==> abs(x - z) < &2 * e"))
  run "REAL_ARITH nested abs max" (do
    okRule REAL_ARITH (← pt "abs(max x y - max z w) <= max (abs(x - z)) (abs(y - w))"))
  run "REAL_ARITH abs/min/max in several atoms" (do
    okRule REAL_ARITH (← pt r"&0 <= abs x /\ (abs x = &0 <=> x = &0) /\ min x y <= max x y"))
  run "REAL_ARITH under a quantifier" (do
    okRule REAL_ARITH (← pt r"(?x. y < x /\ x < &0) ==> y < &0"))
  run "INT_ARITH abs" (do
    okRule INT_ARITH (← pt r"abs(x - y) <= &1 /\ abs(y - z) <= &1 ==> abs(x - z:int) <= &2"))
  run "REAL_ARITH fails on abs x < &1 ==> x < &0" (do
    pure !(← canRule REAL_ARITH (← pt "abs x < &1 ==> x < &0")))
  : IO Unit)

-- The linear arithmetic procedures on goals where an existential under a
-- universal is Skolemized after the atoms have been normalized (390-411).
#eval (do
  ensureHolPrefixThroughInt
  run "REAL_ARITH Skolemized" (do
    okRule REAL_ARITH (← pt r"(!i:real. ?d. i = d + &1 /\ i <= &0 /\ &0 <= d \/ x < y)
    ==> x:real < y"))
  run "INT_ARITH Skolemized" (do
    okRule INT_ARITH (← pt r"(!i:int. ?d. i = d + &1 /\ i <= &0 /\ &0 <= d \/ x < y)
    ==> x:int < y"))
  run "ARITH_RULE f (i - 1)" (do
    okRule ARITH_RULE (← pt r"(!i. 1 <= i ==> &0 < (f:num->real) (i - 1))
    ==> 1 <= i ==> ~(i = j) ==> 1 <= i /\ ~(i = j)"))
  run "ARITH_RULE one linear combination" (do
    okRule ARITH_RULE (← pt r"z + z < x - 1 ==> (!j. ?i. ~ ~(y >= z - j))
    ==> z + z < x - 1 \/ z + 2 >= z - 2"))
  : IO Unit)

-- ARITH_RULE and INTEGER_RULE on goals with variables named like the ones
-- they make, and existential variables named like free variables (414-423).
#eval (do
  ensureHolPrefixThroughInt
  run "ARITH_RULE and INTEGER_RULE with _v1" (do
    let tm1 ← substT [(mk_var "_v1" (← pty "num"), ← pt "a:num")]
                (← pt r"PRE a <= a /\ a - b <= a")
    let tm2 ← substT [(mk_var "_v1" (← pty "int"), ← pt "a:int")]
                (← pt "!x:int. a divides x ==> a divides (x * y)")
    if !(← okRule ARITH_RULE tm1) then return false
    okRule INTEGER_RULE tm2)
  : IO Unit)

-- The ring procedures (425-451).
#eval (do
  ensureHolPrefixThroughInt
  run "REAL_RING rational coefficients" (do
    okRule REAL_RING (← pt r"!x y z:real. x / &2 + y = &3 /\ x - y / &3 = z ==> &7 * x = &6 * z + &6"))
  run "REAL_RING linear system" (do
    okRule REAL_RING (← pt r"&3 * x + &5 * y = &1 /\ &7 * x - &2 * y = &4 ==> &41 * x = &22"))
  run "REAL_RING other type and inner quantifier" (do
    okRule REAL_RING (← pt r"(f:A->real) a * x = y /\ f a = &2 ==> !z. z * y = &2 * x * z"))
  run "REAL_FIELD" (do
    okRule REAL_FIELD (← pt "~(x = y) ==> (x pow 2 - y pow 2) / (x - y) = x + y"))
  run "INT_RING needed disequation" (do
    okRule INT_RING (← pt r"!x y z:int. x * y = x * z /\ ~(x = &0) ==> y = z"))
  run "INT_RING pow" (do
    okRule INT_RING (← pt r"!x y:int. x pow 2 = y /\ x * y = &8 ==> x pow 6 = &64 /\ y pow 3 = &64"))
  run "INT_RING unneeded disequation" (do
    okRule INT_RING (← pt r"!x y:int. x + y = &1 /\ x - y = &1 /\ ~(x = &2) ==> y pow 2 = x - &1"))
  run "NUM_RING negation" (do
    okRule NUM_RING (← pt r"!x y:num. ~(x * y = 1 + x /\ y = 1)"))
  run "NUM_RING disequation" (do
    okRule NUM_RING (← pt r"!m n:num. m * n = 0 /\ ~(m = 0) ==> n EXP 3 = 0"))
  run "NUMBER_RULE" (do
    okRule NUMBER_RULE (← pt "(p == 2) (mod p) <=> p divides 2 EXP 1"))
  run "INTEGER_RULE integer cofactors" (do
    okRule INTEGER_RULE (← pt r"!a b n:int. coprime(a,n) /\ (a * b == a) (mod n) ==> (b == &1) (mod n)"))
  : IO Unit)

-- The conversions for rational constants (453-477): `rand (concl (conv tm))`.
#eval (do
  ensureHolPrefixThroughInt
  let check (name : String) (conv : HolCore.Equal.ioconv) (tm res : String) : IO Unit :=
    run s!"{name} `{tm}` = `{res}`" (do
      let th ← ex (← conv (← pt tm))
      pure ((← ex (rand (concl th))) == (← pt res)))
  check "REAL_RAT_ADD_CONV" REAL_RAT_ADD_CONV "-- &7 + &3" "-- &4"
  check "REAL_RAT_ADD_CONV" REAL_RAT_ADD_CONV "&1 / &2 + &1 / &2" "&1"
  check "REAL_RAT_ADD_CONV" REAL_RAT_ADD_CONV "&3 + -- &1 / &2" "&5 / &2"
  check "REAL_RAT_SUB_CONV" REAL_RAT_SUB_CONV "&2 - &5" "-- &3"
  check "REAL_RAT_SUB_CONV" REAL_RAT_SUB_CONV "#1.5 - &1" "&1 / &2"
  check "REAL_RAT_MUL_CONV" REAL_RAT_MUL_CONV "-- &6 * &7" "-- &42"
  check "REAL_RAT_MUL_CONV" REAL_RAT_MUL_CONV "&0 * -- &7" "&0"
  check "REAL_RAT_MUL_CONV" REAL_RAT_MUL_CONV "&2 / &3 * &3" "&2"
  check "REAL_RAT_LE_CONV" REAL_RAT_LE_CONV "-- &2 <= -- &3" "F"
  check "REAL_RAT_LT_CONV" REAL_RAT_LT_CONV "-- &0 < &1 / &2" "T"
  check "REAL_RAT_EQ_CONV" REAL_RAT_EQ_CONV "&4 / &2 = &2" "T"
  check "REAL_RAT_EQ_CONV" REAL_RAT_EQ_CONV "&3 = -- &3" "F"
  check "REAL_RAT_GE_CONV" REAL_RAT_GE_CONV "&3 >= &3" "T"
  check "REAL_RAT_GT_CONV" REAL_RAT_GT_CONV "&2 > &5 / &2" "F"
  check "REAL_RAT_REDUCE_CONV" REAL_RAT_REDUCE_CONV
    "&2 * (&3 + &4) - &1 / &2 <= &27 / &2" "T"
  run "REAL_RAT_MUL_CONV fails on `&0 * &n`" (do
    pure !(← canRule REAL_RAT_MUL_CONV (← pt "&0 * &n")))
  run "REAL_RAT_LE_CONV fails on `-- &m <= &n`" (do
    pure !(← canRule REAL_RAT_LE_CONV (← pt "-- &m <= &n")))
  : IO Unit)

-- A failure message of the arithmetic rules shows the term when it is small,
-- and not when it is big (479-499).
#eval (do
  ensureHolPrefixThroughInt
  let starts (s : String) (rule : term → IO (Except String thm)) (tm : term) : IO Bool := do
    match ← rule tm with
    | .ok _ => pure false
    | .error m => pure (m.startsWith s)
  let num ← pty "num"
  let zero ← pt "0"
  let big ← ex (HolCore.Bool.list_mk_conj
    (← (List.range 40).mapM (fun i => mkEqT (mk_var s!"x{i+1}" num) zero)))
  run "string_of_small_term `x + 1`" (do
    pure ((← HolCore.Printer.string_of_small_term (← pt "x + 1")) == "`x + 1`"))
  run "string_of_small_term big" (do
    pure ((← HolCore.Printer.string_of_small_term big) == "`...`"))
  run "ARITH_RULE `1 = 0` message" (do
    starts "ARITH_RULE `1 = 0`: " ARITH_RULE (← pt "1 = 0"))
  run "ARITH_RULE big message" (do
    starts "ARITH_RULE `...`: " ARITH_RULE (← ex (HolCore.Bool.mk_imp big (← pt "1 = 0"))))
  run "INT_ARITH message" (do
    starts "INT_ARITH `x < y`: " INT_ARITH (← pt "x:int < y"))
  run "REAL_ARITH message" (do
    starts "REAL_ARITH `x < y`: " REAL_ARITH (← pt "x:real < y"))
  run "TAUT message" (do
    starts "TAUT `p ==> q`: " TAUT (← pt "p ==> q"))
  : IO Unit)

-- X_CHOOSE_TAC rejects a variable free in the hypotheses of an assumption
-- (501-512).
#eval (do
  ensureHolPrefixThroughInt
  let th := ADD_ASSUM (← pt "x = 0") TRUTH
  let gl : HolCore.Tactics.goal := ([("", th)], ← pt "T")
  let xth ← asm "?x. x = 1"
  run "X_CHOOSE_TAC `x` fails" (do
    match ← X_CHOOSE_TAC (← pt "x:num") xth gl with
    | .ok _ => pure false
    | .error _ => pure true)
  run "X_CHOOSE_TAC `y` then ACCEPT_TAC" (succeeds
    (TAC_PROOF gl (X_CHOOSE_TAC (← pt "y:num") xth THEN ACCEPT_TAC th)))
  : IO Unit)

-- The simplifier keeps simplifying where a congruence rule may apply
-- (513-524).
#eval (do
  ensureHolPrefixThroughInt
  let simp (thl : List thm) (tm : String) : IO term := do
    IO.ofExcept (rhs (concl (← IO.ofExcept (← SIMP_CONV thl (← pt tm)))))
  run "SIMP_CONV nsum range after body" (do
    pure ((← simp [ADD_CLAUSES] "nsum(0..n+0) (\\i. i + 0)") == (← pt "nsum(0..n) (\\i. i)")))
  run "SIMP_CONV nsum range then congruence" (do
    pure ((← simp [ADD_CLAUSES] "nsum(0..n+0) (\\i. if i <= n then 1 else 0)")
          == (← pt "nsum(0..n) (\\i. 1)")))
  run "SIMP_CONV becomes an implication" (do
    pure ((← simp [] "(if T then (==>) else (\\/)) p (p /\\ r)") == (← pt "p ==> r")))
  : IO Unit)

-- Facts about free variables kept off bound variables of the same names,
-- under many binders and under a congruence rule (526-543).
#eval (do
  ensureHolPrefixThroughInt
  let mkEq ← IO.ofExcept (← mk_eq)
  let num ← IO.ofExcept (← HolCore.Parser.parse_type "num")
  let vs := (List.range 30).map (fun i => mk_var s!"x{i+1}" num)
  let mut fty := num
  for _ in vs do fty ← IO.ofExcept (← mk_fun_ty num fty)
  let f := mk_var "f" fty
  let g := mk_var "g" fty
  let facts ← vs.mapM (fun v => do IO.ofExcept (ASSUME (← IO.ofExcept (mkEq (v, ← pt "0")))))
  let eqn (l r : term) : IO term := do IO.ofExcept (HolCore.Bool.list_mk_forall vs (← IO.ofExcept (mkEq (l, r))))
  let fvs ← IO.ofExcept (HolCore.Basics.list_mk_comb f vs)
  let gvs ← IO.ofExcept (HolCore.Basics.list_mk_comb g vs)
  let tm ← eqn (← IO.ofExcept (HolCore.Basics.list_mk_comb (← pt "(+):num->num->num") [fvs, ← pt "0"])) gvs
  run "SIMP_CONV facts off 30 bound variables" (do
    let th ← IO.ofExcept (← SIMP_CONV (ADD_CLAUSES :: facts) tm)
    pure ((← IO.ofExcept (rhs (concl th))) == (← eqn fvs gvs)))
  run "SIMP_CONV fact off congruence bound variable" (do
    let th ← IO.ofExcept (← SIMP_CONV [ADD_CLAUSES, ← asm "i = 5"] (← pt "nsum(0..n) (\\i. i + 0)"))
    pure (aconv (← IO.ofExcept (rhs (concl th))) (← pt "nsum(0..n) (\\i. i)")))
  : IO Unit)

-- Rewriting keeps facts about free variables off bound variables of the
-- same names under many such binders, with each kind of depth conversion,
-- and a fact that applies under a binder of a variable free in it has the
-- bound variable renamed (545-563).
#eval (do
  ensureHolPrefixThroughInt
  let num ← pty "num"
  let vs := (List.range 30).map (fun i => mk_var s!"x{i+1}" num)
  let P ← pt "P:num->bool"
  let ps ← vs.mapM (fun v => ex (mk_comb P v))
  let psc ← ex (HolCore.Bool.list_mk_conj ps)
  let tm ← ex (HolCore.Bool.list_mk_forall vs (← ex (HolCore.Bool.mk_conj psc (← pt "Q(0 + 0):bool"))))
  let ths := ADD_CLAUSES :: (← ps.mapM (fun p => ex (ASSUME p)))
  let res ← ex (HolCore.Bool.list_mk_forall vs (← ex (HolCore.Bool.mk_conj psc (← pt "Q 0:bool"))))
  for (name, conv) in [("ONCE_DEPTH_CONV", HolCore.Simp.onceDepthConvIO),
                       ("DEPTH_CONV", HolCore.Simp.depthConvIO),
                       ("REDEPTH_CONV", HolCore.Simp.redepthConvIO),
                       ("TOP_DEPTH_CONV", HolCore.Simp.topDepthConvIO),
                       ("TOP_SWEEP_CONV", HolCore.Simp.topSweepConvIO)] do
    run s!"GEN_REWRITE_CONV {name} facts off 30 bound variables" (do
      let th ← ex (← GEN_REWRITE_CONV conv ths tm)
      pure ((← ex (rhs (concl th))) == res))
  run "REWRITE_CONV renames the bound variable" (do
    let th ← ex (← REWRITE_CONV [← asm "(f:num->num) a = g(x:num)", ← asm "P(x:num):bool"]
                     (← pt r"!x:num. P x /\ R (f(a:num):num) x"))
    pure ((← ex (rhs (concl th))) == (← pt r"!x':num. P x' /\ R ((g:num->num) x) x'")))
  : IO Unit)

-- ASM_ARITH_TAC and ASM_REAL_ARITH_TAC with many irrelevant assumptions, and
-- with assumptions that only the fallback to all of them can use (565-579).
#eval (do
  ensureHolPrefixThroughInt
  let asms (tms : List String) : IO (List (String × thm)) :=
    tms.mapM (fun t => do pure ("", ← asm t))
  let ys := (List.range 40).map (fun i => s!"y{i+1}:num = {i+1}")
  run "ASM_ARITH_TAC 40 irrelevant" (succeeds
    (TAC_PROOF (← asms ("x < 2" :: ys), ← pt "x + 1 <= 2") ASM_ARITH_TAC))
  run "ASM_ARITH_TAC non-arith conjunct" (succeeds
    (TAC_PROOF (← asms ["x < 2 /\\ P(x:num)"], ← pt "x < 3") ASM_ARITH_TAC))
  run "ASM_ARITH_TAC F assumption" (succeeds
    (TAC_PROOF (← asms ["F", "y = 1"], ← pt "x < 3") ASM_ARITH_TAC))
  run "ASM_REAL_ARITH_TAC x / &2" (succeeds
    (TAC_PROOF (← asms ["&0 < x", "y = &1"], ← pt "&0 <= x / &2") ASM_REAL_ARITH_TAC))
  run "ASM_REAL_ARITH_TAC x + y" (succeeds
    (TAC_PROOF (← asms ["&0 < x", "y = &1"], ← pt "&0 <= x + y") ASM_REAL_ARITH_TAC))
  : IO Unit)

-- genvar_index and genvars: the variables avoid every variable named like
-- them in the terms, free or bound, whatever its type, never have the names
-- of genvar, and the results depend only on the arguments (581-614).
#eval (do
  ensureHolPrefixThroughInt
  let num ← pty "num"
  let bool ← pty "bool"
  let v (s : String) (ty : hol_type) := mk_var s ty
  let tm1 ← ex (mk_abs (v "_v3" num) (← mkEqT (v "_v1" num) (v "x" num)))
  let tm2 ← mkEqT (v "_v10" bool) (v "_v007" bool)
  let tm3 ← mkEqT (v "_v12'" bool) (← mkEqT (v "_v" bool) (v "_20" bool))
  let tys := [num, bool, num]
  let call1 := fun (_ : Unit) => (genvar_index [tm1, tm2, tm3], genvars [tm1, tm2, tm3] tys)
  let call2 := fun (_ : Unit) => (genvar_index [tm1], genvars [tm3] tys)
  let r1 : Int × List term := (11, [v "_v11" num, v "_v12" bool, v "_v13" num])
  let r2 : Int × List term := (4, [v "_v1" num, v "_v2" bool, v "_v3" num])
  run "genvar_index [] = 1 && genvars [tm1] [] = []" (do
    pure (genvar_index [] == 1 && genvars [tm1] [] == []))
  run "genvar_index [0; _v0] = 1 && genvars [0] [:num] = [_v1]" (do
    pure (genvar_index [← pt "0", v "_v0" num] == 1 &&
          genvars [← pt "0"] [num] == [v "_v1" num]))
  run "call1() = r1" (do pure (call1 () == r1))
  run "call2() = r2" (do pure (call2 () == r2))
  let _ ← tys.mapM HolCore.Basics.genvar
  run "call2() = r2 && call1() = r1 && call2() = r2 after genvar" (do
    pure (call2 () == r2 && call1 () == r1 && call2 () == r2))
  run "genvars never give the names of genvar" (do
    let g1 ← HolCore.Basics.genvar num
    let gvs := genvars [g1] [num, num]
    let g2 ← HolCore.Basics.genvar num
    pure (gvs == [v "_v1" num, v "_v2" num] && !gvs.contains g1 && !gvs.contains g2))
  run "genvar_index_goal" (do
    let asl : List (String × thm) :=
      [("", ← ex (ASSUME (← mkEqT (v "_v5" num) (v "_v2" num)))),
       ("", ADD_ASSUM (← mkEqT (v "_v7" bool) (← pt "T")) (← asm "x = 1"))]
    pure (genvar_index_goal [] tm3 == 1 &&
          genvar_index_goal asl tm1 == 8 &&
          genvar_index_goal asl.tail tm2 == 11))
  : IO Unit)

-- ABS_CONV and the simplifier rename a bound variable that is free in a fact
-- of the context apart from the context, even when the context has a
-- variable named like the first choice (616-625).
#eval (do
  ensureHolPrefixThroughInt
  let ths := [← asm "x = 1", ← asm "_v1 = 2", ADD_CLAUSES]
  run "REWRITE_CONV `\\x. x + 0`" (do
    let th ← ex (← REWRITE_CONV ths (← pt r"\x. x + 0"))
    pure ((← ex (rhs (concl th))) == (← pt r"\x:num. x")))
  run "SIMP_CONV `\\x. x + 0`" (do
    let th ← ex (← SIMP_CONV ths (← pt r"\x. x + 0"))
    pure ((← ex (rhs (concl th))) == (← pt r"\x:num. x")))
  : IO Unit)

-- new_definition keeps the user's variables in the underlying definition
-- (627-635).
#eval (do
  ensureHolPrefixThroughInt
  run "new_definition genvar_test_def" (do
    let _ ← ex (← new_definition (← pt "genvar_test_def (f:num->num) (x,y) = f x + y"))
    let some d := (← definitions).head? | return false
    pure (concl d == (← pt r"genvar_test_def = \(f:num->num) (p:num#num). f (FST p) + SND p")))
  : IO Unit)

-- GEN_BETA_CONV gives the term itself as the left-hand side (637-643).
#eval (do
  ensureHolPrefixThroughInt
  run "GEN_BETA_CONV lhs" (do
    let tm ← pt r"(\(x,y). x + y) (1,2)"
    let th ← ex (← GEN_BETA_CONV tm)
    pure ((← ex (lhs (concl th))) == tm))
  : IO Unit)

-- The parser names its bound variables repeatably and alpha-equivalent set
-- comprehensions are identical (645-653).
#eval (do
  ensureHolPrefixThroughInt
  run "rand `P {x | x < 2}` = `{x | x < 2}`" (do
    pure ((← ex (rand (← pt "P {x | x < 2}:bool"))) == (← pt "{x | x < 2}")))
  run "parse_term {x | ?y. y IN {z | z < x}} repeatable" (do
    pure ((← pt "{x | ?y. y IN {z | z < x}}") == (← pt "{x | ?y. y IN {z | z < x}}")))
  : IO Unit)

-- check_axioms (668-676): after `new_axiom`, check_axioms must fail.  Last,
-- because the new axiom stays in `the_axioms` for the rest of the process.
#eval (do
  ensureHolPrefixThroughInt
  run "new_axiom `k = 1`" (do succeeds (HolCore.Kernel.new_axiom (← pt "k = 1")))
  run "check_axioms raises Failure" (do
    match ← check_axioms with
    | .ok _ => pure false
    | .error _ => pure true)
  : IO Unit)

end HolTest.UnitBasicTest

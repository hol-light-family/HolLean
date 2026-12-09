/- File: SessionCore/Sat.lean
sat.ml: the SAT solver as a derived rule.  Its load-time values (`satLayer`)
are made by `initialize` when this module is imported and put in
`HolCore.Sat.satThms`, which the rules read; SAT_RULE, SAT_TAC and
ASM_SAT_TAC are bound over the session's `B`.
-/
import SessionCore.ImpConv
import HolCore.Sat

open HolCore HolCore.Kernel HolCore.Tactics

namespace Session

/-- sat.ml's load-time values (sat.ml 40-630). -/
initialize satLayer : Sat.SatThms ← do
  match ← (Sat.setupSat B C).run with
  | .ok S => Sat.satThms.set (some S); pure S
  | .error e => throw (IO.userError s!"setupSat failed: {e}")

/-- `sat_max_conflicts`: limit on conflicts in a search (200000). -/
abbrev sat_max_conflicts := Sat.sat_max_conflicts

/-- `SAT_TRUTH_CLAUSES` (sat.ml 592). -/
def SAT_TRUTH_CLAUSES : thm := satLayer.SAT_TRUTH_CLAUSES

/-- `SAT_RULE tm`. -/
def SAT_RULE (tm : term) : IO (Except String thm) := (Sat.SAT_RULE B tm).run

/-- `SAT_TAC`. -/
def SAT_TAC : tactic := Sat.SAT_TAC B

/-- `ASM_SAT_TAC`. -/
def ASM_SAT_TAC : tactic := Sat.ASM_SAT_TAC B

/-- `sat_alpha tm` (sat.ml 565). -/
def sat_alpha (tm : term) : term := Sat.sat_alpha tm

/-- `sat_disjuncts tm` (sat.ml 75). -/
def sat_disjuncts (tm : term) : List term := Sat.sat_disjuncts tm

end Session

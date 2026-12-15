module

public import GameTheoryLib.Dynamic.FeedbackNash
public import GameTheoryLib.NormalForm.TwoPlayer

import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.FinCases

/-!
# Backup power for two users

Either user can prevent an outage for 1. If both skip maintenance, either
can restore power for 2. An unresolved outage costs each user 4. The users
act simultaneously at each of the two decisions.

The open-loop plan assigns maintenance to Row and schedules no repair.
Feedback agrees on the resulting path but tells Row to restore power if
the first decision leaves both users in the dark.
-/

namespace GameTheoryLib.Examples.BackupPower

@[expose] public section

open DynamicGame

/-- The public state is `true` during an outage. A `true` action means
paying for maintenance at time zero or for a repair at time one. -/
def game : DynamicGame 2 Bool (TwoPlayer → Bool) (TwoPlayer → ℕ) where
  transition t x a := (t == 0 || x) && !(a .row || a .col)
  stageCost t _ a i := if a i then (if t = 0 then 1 else 2) else 0
  terminalCost x _ := if x then 4 else 0

/-- The users start with power and no past moves. -/
def start : History Bool (TwoPlayer → Bool) 0 := ⟨Fin.elim0, false⟩

/-- Both users skip maintenance, so a repair is needed at the second decision. -/
def outage : History Bool (TwoPlayer → Bool) 1 :=
  game.nextHistory 0 start (fun _ => false)

/-- Row alone maintains. Neither user schedules a repair. -/
def plan (i : TwoPlayer) (t : Fin 2) (_ : Unit) : Bool :=
  decide (i = .row ∧ t = 0)

/-- Column already pays zero. Row pays one, and skipping maintenance would
cost at least two even if Row also changed the scheduled repair. -/
theorem plan_nash : (game.subgame openLoop 0 start).IsNashEquilibrium plan := by
  intro i d
  change Fin 2 → Unit → Bool at d
  have hd : d = fun t _ => if t = 0 then d 0 () else d 1 () := by
    funext t u
    fin_cases t <;> rfl
  rw [hd]
  cases i <;> cases d 0 () <;> cases d 1 () <;> decide

/-- The outage is reachable, but following the plan prevents it. -/
theorem outage_off_path :
    outage.state ≠ (game.trajectory start.state (profileRule openLoop plan) 1).state := by
  decide

/-- After skipped maintenance, Row can unilaterally replace a loss of four
by a repair costing two. -/
theorem repair_improves :
    game.costToGo (profileRule openLoop plan) 1 outage .row = 4 ∧
      game.costToGo (profileRule openLoop (Function.update plan .row (fun _ _ => true)))
        1 outage .row = 2 := by
  decide

/-- Even a time-only change is profitable in the off-path subgame. -/
theorem plan_not_nash_at_outage :
    ¬ (game.subgame openLoop 1 outage).IsNashEquilibrium plan := by
  intro hn
  have h := hn .row (fun _ _ => true)
  change game.costToGo (profileRule openLoop plan) 1 outage .row ≤
    game.costToGo (profileRule openLoop (Function.update plan .row (fun _ _ => true)))
      1 outage .row at h
  rw [repair_improves.1, repair_improves.2] at h
  contradiction

/-- Row maintains and, if necessary, restores power. Column never pays. -/
def feedback (t : Fin 2) (x : Bool) (i : TwoPlayer) : Bool :=
  decide (i = .row) && (t == 0 || x)

/-- Before the deadline only Row incurs a cost, paying one for prevention
or two for a needed repair. At the deadline the terminal charge applies. -/
def value (s : Fin 3) (x : Bool) (i : TwoPlayer) : ℕ :=
  if s = 2 then game.terminalCost x i
  else if i = .col then 0 else if s = 0 then 1 else if x then 2 else 0

private theorem value_step (t : Fin 2) (x : Bool) :
    game.stageCost t x (feedback t x) + value t.succ (game.transition t x (feedback t x)) =
      value t.castSucc x := by
  funext i
  fin_cases t <;> cases x <;> cases i <;> decide

/-- Following feedback realizes the proposed costs even after an outage. -/
theorem feedback_cost (s : Fin 3) (h : History Bool (TwoPlayer → Bool) s) :
    game.costToGo (fun t k => feedback t k.state) s h = value s h.state :=
  game.costToGo_eq_of_feedback (V := value) (p := feedback) rfl value_step s h

/-- The two feedback policies are Nash initially and after every first move,
even against deviations that use the entire past. -/
theorem feedback_nash : game.IsFeedbackNash feedback := by
  refine game.isFeedbackNash_of_stageNash (V := value) rfl ?_ value_step
  intro t x i a
  change Bool at a
  fin_cases t <;> cases x <;> cases i <;> cases a <;> decide

end

end GameTheoryLib.Examples.BackupPower

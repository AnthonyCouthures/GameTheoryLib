import GameTheoryLib.Dynamic.FeedbackNash
import GameTheoryLib.NormalForm.TwoPlayer
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.FinCases

/-!
# Tutorial 5: Verify a feedback Nash equilibrium in a dynamic game

Two operators manage a shared server over two periods (`t = 0, 1`). The state
`x : Bool` records whether the server is vulnerable (`true`). Patching at `t = 0`
costs `1`; emergency patching at `t = 1` costs `2`; leaving it vulnerable at
the terminal stage costs each operator `5`.

Using `DynamicGame.costToGo_eq_of_feedback` and `DynamicGame.isFeedbackNash_of_stageNash`,
we verify a state-feedback policy and its exact value function against all
history-dependent deviations — including off-path states.
-/

open GameTheoryLib DynamicGame

namespace Formalize.DynamicFeedbackNash

/-- State `x = true` means vulnerable; action `true` means patch.
The vulnerability appears at `t = 0`, so `t == 0 || x` treats the server as vulnerable
in the first period whatever its initial state. If nobody patches then, it is still
vulnerable at `t = 1`. -/
def serverGame : DynamicGame 2 Bool (TwoPlayer → Bool) (TwoPlayer → ℕ) where
  transition t x a := (t == 0 || x) && !(a .row || a .col)
  stageCost t _ a i := if a i then (if t = 0 then 1 else 2) else 0
  terminalCost x _ := if x then 5 else 0

/-- State-feedback policy: Row patches proactively at `t = 0`, and patches at
`t = 1` if the server is still vulnerable; Column free-rides. -/
def policy (t : Fin 2) (x : Bool) (i : TwoPlayer) : Bool :=
  decide (i = .row) && (t == 0 || x)

/-- Proposed cost-to-go value function for each stage `s ∈ {0, 1, 2}` and state `x`. -/
def value (s : Fin 3) (x : Bool) (i : TwoPlayer) : ℕ :=
  if s = 2 then serverGame.terminalCost x i
  else if i = .col then 0
  else if s = 0 then 1
  else if x then 2 else 0

/-- One-step Bellman recursion along the feedback policy. -/
theorem value_step (t : Fin 2) (x : Bool) :
    serverGame.stageCost t x (policy t x) +
      value t.succ (serverGame.transition t x (policy t x)) = value t.castSucc x := by
  funext i
  fin_cases t <;> cases x <;> cases i <;> decide

/-- Following `policy` realizes `value` from every history (on- and off-path). -/
theorem policy_costToGo (s : Fin 3) (h : History Bool (TwoPlayer → Bool) s) :
    serverGame.costToGo (fun t k => policy t k.state) s h = value s h.state :=
  serverGame.costToGo_eq_of_feedback (V := value) (p := policy) rfl value_step s h

/-- `policy` is a feedback Nash equilibrium: no operator can lower their cost-to-go
from any stage or state, even with arbitrary history-dependent deviations. -/
theorem policy_isFeedbackNash : serverGame.IsFeedbackNash policy := by
  refine serverGame.isFeedbackNash_of_stageNash (V := value) rfl ?_ value_step
  intro t x i a
  change Bool at a
  fin_cases t <;> cases x <;> cases i <;> cases a <;> decide

end Formalize.DynamicFeedbackNash

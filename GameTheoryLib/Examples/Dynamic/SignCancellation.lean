module

public import GameTheoryLib.Dynamic.Guarantees
public import GameTheoryLib.Examples.NormalForm.MatchingPennies
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option

import Mathlib.Algebra.BigOperators.Fin

/-!
# Cancelling an unknown sign

The first disturbance sets the state to one of two signs. On the second
move the opposite control cancels it. In both games the disturbance uses
a time-only plan and moves simultaneously with the controller. Only the
controller's observation changes.
-/

namespace GameTheoryLib.Examples.SignCancellation

@[expose] public section

open DynamicGame

/-- `none` denotes zero and `some b` a nonzero residual of sign `b`.
The first control and the second disturbance have no effect. A residual
at the terminal time costs one. -/
def game : DynamicGame 2 (Option Bool) (Bool × Bool) ℕ where
  transition t x a :=
    if t = 0 then some a.2 else if x = some a.1 then x else none
  stageCost _ _ _ := 0
  terminalCost x := if x.isSome then 1 else 0

/-- Both players fix their signs in advance. -/
abbrev openLoopGame := game.policyGame none openLoop (simultaneous openLoop)

/-- The controller sees the state before each move. -/
abbrev feedbackGame := game.policyGame none stateFeedback (simultaneous openLoop)

private theorem cost_eq (play : JointRule 2 (Option Bool) (Bool × Bool)) :
    game.totalCost none play = (MatchingPennies.game ℕ).cost
      (play 1 (game.trajectory none play 1)).1 (play 0 (game.trajectory none play 0)).2 := by
  rw [totalCost, Fin.sum_univ_two]
  let u := (play 1 (game.trajectory none play 1)).1
  let w := (play 0 (game.trajectory none play 0)).2
  change 0 + 0 + (if (if some w = some u then some w else none).isSome then 1 else 0) =
    (MatchingPennies.game ℕ).cost u w
  cases u <;> cases w <;> decide

/-- An open-loop plan plays matching pennies with its second control
against the first disturbance. -/
theorem openLoop_cost (p q : Fin 2 → Unit → Bool) :
    openLoopGame.cost p q = (MatchingPennies.game ℕ).cost (p 1 ()) (q 0 ()) :=
  cost_eq (jointAction openLoop (simultaneous openLoop) p q)

/-- For each fixed plan the first disturbance can match the controller's
second sign, leaving a nonzero residual. -/
theorem openLoop_forced (p : Fin 2 → Unit → Bool) : ∃ q, openLoopGame.cost p q = 1 := by
  refine ⟨fun _ _ => p 1 (), ?_⟩
  rw [openLoop_cost]
  simp [MatchingPennies.game]

/-- The least worst-case cost without observing the sign is one. -/
theorem openLoop_upperValue : openLoopGame.upperValue = 1 := by
  apply le_antisymm
  · refine openLoopGame.upperValue_le_iff.mpr ⟨fun _ _ => false, fun q => ?_⟩
    rw [openLoop_cost]
    cases q 0 () <;> decide
  · obtain ⟨p, hp⟩ := openLoopGame.exists_cost_le_upperValue
    obtain ⟨q, hq⟩ := openLoop_forced p
    exact hq.ge.trans (hp q)

/-- Choose the opposite of any observed sign. The action at zero is arbitrary. -/
def cancel : Fin 2 → Option Bool → Bool := fun _ x => !(x.getD false)

/-- The same feedback law cancels either first disturbance. -/
theorem cancel_cost (q : Fin 2 → Unit → Bool) : feedbackGame.cost cancel q = 0 := by
  refine (cost_eq (jointAction stateFeedback (simultaneous openLoop) cancel q)).trans ?_
  change (MatchingPennies.game ℕ).cost (!(q 0 ())) (q 0 ()) = 0
  cases q 0 () <;> decide

/-- Observing the state permits a worst-case cost of zero. -/
theorem feedback_upperValue : feedbackGame.upperValue = 0 :=
  Nat.eq_zero_of_le_zero (feedbackGame.upperValue_le_iff.mpr ⟨cancel, fun q => (cancel_cost q).le⟩)

/-- State feedback strictly improves the optimal worst-case cost. -/
theorem feedback_lt_openLoop : feedbackGame.upperValue < openLoopGame.upperValue := by
  rw [feedback_upperValue, openLoop_upperValue]
  exact Nat.zero_lt_one

end

end GameTheoryLib.Examples.SignCancellation

module

public import GameTheoryLib.Dynamic.Minimax
public import GameTheoryLib.Examples.NormalForm.MatchingPennies
public import Mathlib.Algebra.Order.Group.Synonym

/-!
# Who moves first in matching pennies?

Each move writes the cost of matching pennies into the state. Only the
final state is charged. With no moves the initial state is the bill. With
one move the second player can force a match or a mismatch.
-/

namespace GameTheoryLib.Examples.Minimax

@[expose] public section

open DynamicGame OrderDual

/-- The controller picks a sign and the disturbance observes it. -/
def controllerLeads (T : ℕ) : DynamicGame T ℕ (Bool × Bool) ℕ where
  transition _ _ a := (MatchingPennies.game ℕ).cost a.1 a.2
  stageCost _ _ _ := 0
  terminalCost := id

/-- With no moves, every initial cost survives unchanged. -/
theorem zero_stage (x : ℕ) : (controllerLeads 0).minimaxValue 0 x = x :=
  congrFun (controllerLeads 0).minimaxValue_last x

/-- At horizon one, the disturbance can match either control. The recursion
recovers the upper security value of the original matrix game. -/
theorem controllerLeads_value (x : ℕ) :
    (controllerLeads 1).minimaxValue 0 x = (MatchingPennies.game ℕ).upperValue := by
  rw [minimaxValue_one]
  simp only [controllerLeads, continuationGame, id_eq, zero_add]

/-- Now the disturbance moves first. Swapping the actions keeps the
physical transition unchanged. Reversing the cost order makes the first
player maximize the original cost and the second player minimize it. -/
def disturbanceLeads : DynamicGame 1 ℕ (Bool × Bool) ℕᵒᵈ where
  transition t x a := (controllerLeads 1).transition t x a.swap
  stageCost _ _ _ := 0
  terminalCost := toDual

/-- The controller sees the disturbance and can take the opposite sign.
In the original cost order the result is the lower security value. -/
theorem disturbanceLeads_value (x : ℕ) :
    ofDual (disturbanceLeads.minimaxValue 0 x) = (MatchingPennies.game ℕ).lowerValue := by
  rw [minimaxValue_one]
  simp only [disturbanceLeads, controllerLeads, continuationGame, Prod.swap, zero_add]
  rfl

/-- Moving second reduces the controller's worst-case cost from one to zero. -/
theorem move_order_gap (x : ℕ) :
    ofDual (disturbanceLeads.minimaxValue 0 x) < (controllerLeads 1).minimaxValue 0 x := by
  rw [disturbanceLeads_value, controllerLeads_value, MatchingPennies.lowerValue_eq_zero,
    MatchingPennies.upperValue_eq_one]
  exact Nat.zero_lt_one

end

end GameTheoryLib.Examples.Minimax

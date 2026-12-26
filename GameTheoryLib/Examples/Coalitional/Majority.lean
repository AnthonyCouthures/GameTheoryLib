module

public import GameTheoryLib.Coalitional.Convex
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Three-player majority game

Three players share one unit, and any two of them can obtain all of it. The unit can be
shared so that nobody receives less than they are worth alone, but every such division gives
some pair less than one. The core is empty.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 18.6.
-/

namespace GameTheoryLib.Examples.Majority

@[expose] public section

variable {U : Type*} [CommRing U]

/-- A coalition is worth `1` if it has at least two of the three players, and `0` otherwise. -/
def game : CoalitionalGame (Fin 3) U where
  worth S := if 2 ≤ S.card then 1 else 0
  worth_empty := by simp

variable [LinearOrder U] [IsStrictOrderedRing U]

/-- The three players can share the unit without anyone receiving a negative amount. -/
theorem imputations_nonempty : (game (U := U)).imputations.Nonempty := by
  rw [CoalitionalGame.imputations_nonempty_iff]
  simp [game]

/-- The three pairs together would need three halves of the unit, so the core is empty. -/
theorem core_eq_empty : (game (U := U)).core = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨hx, h⟩ => ?_
  have h₀₁ := h {0, 1}
  have h₀₂ := h {0, 2}
  have h₁₂ := h {1, 2}
  simp [game, Fin.sum_univ_three] at hx h₀₁ h₀₂ h₁₂
  linarith

/-- The game is not convex, because its core is empty. The third player adds one to a single other
player, but nothing to both together. -/
theorem not_isConvex : ¬ (game (U := U)).IsConvex := fun h =>
  h.core_nonempty.ne_empty core_eq_empty

end

end GameTheoryLib.Examples.Majority

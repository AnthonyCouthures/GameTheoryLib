module

public import GameTheoryLib.NormalForm.ZeroSum.SaddlePoint
public import Mathlib.Algebra.Order.ZeroLEOne

/-!
# Matching pennies in cost form

The minimizer wants opposite signs and the maximizer wants equal signs.
If the second player observes the first move, the second player can force
the preferred outcome. The cost type is a parameter so the same game can
be played with real costs.
-/

namespace GameTheoryLib.Examples.MatchingPennies

@[expose] public section

variable (C : Type*) [Zero C] [One C]

/-- Two Boolean signs cost one if they match and zero otherwise. -/
def game : ZeroSumGame Bool Bool C where
  cost u w := if u = w then 1 else 0

variable [LinearOrder C] [ZeroLEOneClass C]

/-- Every column contains a zero because the minimizer can choose the opposite sign. -/
theorem lowerValue_eq_zero : (game C).lowerValue = 0 := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := (game C).exists_lowerValue_le_cost
    simpa [game] using hw (!w)
  · refine (game C).le_lowerValue_iff.mpr ⟨false, fun u => ?_⟩
    cases u <;> simp [game]

/-- Every row contains a one because the maximizer can match the sign. -/
theorem upperValue_eq_one : (game C).upperValue = 1 := by
  apply le_antisymm
  · refine (game C).upperValue_le_iff.mpr ⟨false, fun w => ?_⟩
    cases w <;> simp [game]
  · obtain ⟨u, hu⟩ := (game C).exists_cost_le_upperValue
    simpa [game] using hu u

/-- Distinct costs give a strict value gap, so no pure saddle exists. -/
theorem no_pure_saddle [NeZero (1 : C)] : ¬ ∃ u w, (game C).IsSaddlePoint u w := by
  rw [← (game C).lowerValue_eq_upperValue_iff, lowerValue_eq_zero, upperValue_eq_one]
  exact NeZero.ne' 1

end

end GameTheoryLib.Examples.MatchingPennies

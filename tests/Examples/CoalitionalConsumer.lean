import GameTheoryLib
import GameTheoryLib.Examples.Coalitional
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section Glove

-- An equal division of the unit is not in the core of the glove game.
example : (fun _ => 1 / 3 : Fin 3 → ℚ) ∉ Glove.game.core := by
  rw [Glove.core_eq_singleton, Set.mem_singleton_iff]
  intro h
  have := congrFun h 1
  norm_num at this

-- The owner of the left glove receives four times as much as each other player.
example : Glove.game.shapleyValue 0 = 4 * Glove.game.shapleyValue (K := ℚ) 1 := by
  rw [Glove.shapleyValue_eq]
  norm_num

end Glove

section Majority

-- Dividing the unit equally is an imputation, and any two players would do better alone.
example : (fun _ => 1 / 3 : Fin 3 → ℚ) ∈ Majority.game.imputations := by
  refine ⟨by norm_num [Majority.game], fun i => ?_⟩
  simp [Majority.game]

example (x : Fin 3 → ℝ) : x ∉ Majority.game.core := by
  simp [Majority.core_eq_empty]

end Majority

section Undominated

-- The core can be smaller than the set of undominated imputations.
example : ∃ x ∈ Undominated.game.imputations, x ∉ (Undominated.game (U := ℚ)).core ∧
    ∀ y ∈ Undominated.game.imputations, ¬Undominated.game.Dominates y x :=
  ⟨_, Undominated.undominated.1, by simp [Undominated.core_eq_empty], Undominated.undominated.2⟩

end Undominated

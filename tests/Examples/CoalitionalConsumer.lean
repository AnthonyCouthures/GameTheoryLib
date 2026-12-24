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

end Glove

section Majority

-- Dividing the unit equally is an imputation, and any two players would do better alone.
example : (fun _ => 1 / 3 : Fin 3 → ℚ) ∈ Majority.game.imputations := by
  refine ⟨by norm_num [Majority.game], fun i => ?_⟩
  simp [Majority.game]

example (x : Fin 3 → ℝ) : x ∉ Majority.game.core := by
  simp [Majority.core_eq_empty]

end Majority

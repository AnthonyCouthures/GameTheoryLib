import GameTheoryLib.Coalitional
import GameTheoryLib.Examples.Coalitional
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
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

section Investment

-- Two players who invest one unit each, at no cost, receive one half each.
example (i : Fin 2) :
    (Investment.coalitionGame (fun _ _ => 0) fun _ => (1 : ℚ)).shapleyValue i = 1 / 2 := by
  rw [Investment.shapleyValue_eq]
  fin_cases i <;> simp [Investment.investmentGame, Finset.univ_fin2]

end Investment

section Majority

-- Dividing the unit equally is an imputation, and any two players would do better alone.
example : (fun _ => 1 / 3 : Fin 3 → ℚ) ∈ Majority.game.imputations := by
  refine ⟨by norm_num [Majority.game], fun i => ?_⟩
  simp [Majority.game]

example (x : Fin 3 → ℝ) : x ∉ Majority.game.core := by
  simp [Majority.core_eq_empty]

end Majority

section PairGame

-- The majority game is the case in which every pair obtains everything.
example : ¬ (PairGame.game (1 : ℝ) 1 1).IsBalanced := by
  rw [PairGame.isBalanced_iff]
  norm_num

-- A pair can have a negative worth.
example : (PairGame.game (1 : ℚ) 1 (-5)).core.Nonempty := by
  rw [PairGame.core_nonempty_iff]
  norm_num

-- For this game, the vector `(2, -1, 0)` from Shapley's formula is not in the core.
example : ![2, -1, 0] ∉ (PairGame.game (0 : ℚ) 0 (-1)).core := by
  have h := PairGame.notMem_core_of_neg (a := (0 : ℚ)) (b := 0) (c := -1) (by norm_num)
  norm_num at h
  exact h

end PairGame

section SquareGame

-- With equal weights, the vector depends on the order, and its average is (3, 3, 3).
example : (SquareGame.game fun _ : Fin 3 => (1 : ℚ)).marginalVector id = ![1, 3, 5] := by
  funext i
  rw [SquareGame.marginalVector_eq _ Function.injective_id]
  rw [Finset.sum_filter, Fin.sum_univ_three]
  fin_cases i <;> simp <;> norm_num

example (i : Fin 3) : (SquareGame.game fun _ : Fin 3 => (1 : ℚ)).shapleyValue i = 3 := by
  rw [SquareGame.shapleyValue_eq]
  simp

-- The four weights of Shapley's figure.
example : (fun i => ![1, 2, 3, 4] i * 10) ∈ (SquareGame.game ![1, 2, 3, (4 : ℚ)]).core := by
  have h := SquareGame.proportional_mem_core (m := ![1, 2, 3, (4 : ℚ)])
    fun i => by fin_cases i <;> simp
  convert h using 3
  simp [Fin.sum_univ_four]
  norm_num

-- Shapley's figure shows a strictly convex game: here for the coalitions `{0, 1}` and `{1, 2}`.
example : (SquareGame.game ![1, 2, 3, (4 : ℚ)]).worth {0, 1} +
    (SquareGame.game ![1, 2, 3, 4]).worth {1, 2} <
      (SquareGame.game ![1, 2, 3, 4]).worth ({0, 1} ∪ {1, 2}) +
        (SquareGame.game ![1, 2, 3, 4]).worth ({0, 1} ∩ {1, 2}) :=
  SquareGame.worth_add_worth_lt (fun i => by fin_cases i <;> simp) (by decide) (by decide)

end SquareGame

section Undominated

-- The core can be smaller than the set of undominated imputations.
example : ∃ x ∈ Undominated.game.imputations, x ∉ (Undominated.game (U := ℚ)).core ∧
    ∀ y ∈ Undominated.game.imputations, ¬Undominated.game.Dominates y x :=
  ⟨_, Undominated.undominated.1, by simp [Undominated.core_eq_empty], Undominated.undominated.2⟩

end Undominated

module

public import GameTheoryLib.Coalitional.Domination
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Undominated imputations outside the core

Players `0` and `1` can obtain one unit together, and player `2` can obtain half a unit alone.
All three together obtain only one unit. The core is empty. But players `0` and `1` cannot
receive the whole unit in an imputation, because player `2` receives at least one half. So some
imputations are undominated.
-/

namespace GameTheoryLib.Examples.Undominated

@[expose] public section

variable {U : Type*} [Field U]

/-- A coalition is worth `1` if it contains players `0` and `1`. Otherwise it is worth `1 / 2` if
it contains player `2`, and `0` if not. -/
def game : CoalitionalGame (Fin 3) U where
  worth S := if 0 ∈ S ∧ 1 ∈ S then 1 else if 2 ∈ S then 1 / 2 else 0
  worth_empty := by simp

variable [LinearOrder U] [IsStrictOrderedRing U]

/-- Every worth lies between `0` and the worth of all players. -/
theorem worth_mem_Icc (S : Finset (Fin 3)) :
    (game (U := U)).worth S ∈ Set.Icc 0 (game.worth Finset.univ) := by
  simp only [game, Set.mem_Icc]
  split_ifs <;> norm_num at *

/-- Players `0` and `1` must receive the whole unit, and player `2` at least half a unit. -/
theorem core_eq_empty : (game (U := U)).core = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x ⟨hx, h⟩ => ?_
  have h₀₁ := h {0, 1}
  have h₂ := h {2}
  simp [game, Fin.sum_univ_three] at hx h₀₁ h₂
  linarith

/-- The vector `(1/4, 1/4, 1/2)` is an imputation, and no imputation dominates it. So the core is
not the set of undominated imputations here. -/
theorem undominated : ![1 / 4, 1 / 4, 1 / 2] ∈ (game (U := U)).imputations ∧
    ∀ y ∈ (game (U := U)).imputations, ¬game.Dominates y ![1 / 4, 1 / 4, 1 / 2] := by
  refine ⟨⟨by norm_num [game, Fin.sum_univ_three], fun i => ?_⟩, fun y ⟨hy, h⟩ => ?_⟩
  · fin_cases i <;> norm_num [game]
  · rintro ⟨S, ⟨i, hi⟩, hle, hlt⟩
    have h₀ := h 0
    have h₁ := h 1
    have h₂ := h 2
    simp [game, Fin.sum_univ_three] at hy h₀ h₁ h₂
    have hnonneg (j : Fin 3) : 0 ≤ y j := by fin_cases j <;> simp <;> linarith
    have hsingle (j : Fin 3) (hj : j ∈ S) : y j ≤ game.worth S :=
      (Finset.single_le_sum (fun k _ => hnonneg k) hj).trans hle
    by_cases h₀₁ : 0 ∈ S ∧ 1 ∈ S
    · have l₀ := hlt 0 h₀₁.1
      have l₁ := hlt 1 h₀₁.2
      simp at l₀ l₁
      linarith
    by_cases hS : 2 ∈ S
    · have l₂ := hlt 2 hS
      have := hsingle 2 hS
      simp [game, h₀₁, hS] at l₂ this
      linarith
    · have l := hlt i hi
      have := hsingle i hi
      simp only [game, h₀₁, hS, ite_false] at this
      fin_cases i <;> norm_num at l this <;> linarith

end

end GameTheoryLib.Examples.Undominated

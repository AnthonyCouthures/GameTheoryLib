module

public import GameTheoryLib.Coalitional.Core
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Glove game

Player `0` owns a left glove, and players `1` and `2` own a right glove each. Only a pair of
gloves has a worth. The two right gloves compete, and in the only payoff vector of the core
the owner of the left glove receives everything.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 18.5, where player `3`
owns the left glove.
-/

namespace GameTheoryLib.Examples.Glove

@[expose] public section

variable {U : Type*} [CommRing U]

/-- A coalition is worth `1` if it owns a pair of gloves, and `0` otherwise. -/
def game : CoalitionalGame (Fin 3) U where
  worth S := if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0
  worth_empty := by simp

variable [LinearOrder U] [IsStrictOrderedRing U]

/-- The core consists of one payoff vector, which gives the whole unit to player `0`. -/
theorem core_eq_singleton : (game (U := U)).core = {![1, 0, 0]} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    have h₁ := h {1}
    have h₂ := h {2}
    have h₀₁ := h {0, 1}
    have h₀₂ := h {0, 2}
    simp [game, Fin.sum_univ_three] at hx h₁ h₂ h₀₁ h₀₂
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨by simp [game, Fin.sum_univ_three], fun S => ?_⟩
    have hS : ∑ i ∈ S, (![1, 0, 0] : Fin 3 → U) i = if 0 ∈ S then 1 else 0 := by
      rw [← Finset.sum_ite_eq' S (0 : Fin 3) fun _ => (1 : U)]
      refine Finset.sum_congr rfl fun i _ => ?_
      fin_cases i <;> simp
    rw [hS]
    by_cases h₀ : 0 ∈ S <;> by_cases h : 1 ∈ S ∨ 2 ∈ S <;> simp [game, h₀, h]

end

end GameTheoryLib.Examples.Glove

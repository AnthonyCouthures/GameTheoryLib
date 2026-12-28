module

public import GameTheoryLib.Coalitional.Core
public import GameTheoryLib.Coalitional.ShapleyAxioms
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Glove game

Player `0` owns a left glove, and players `1` and `2` own a right glove each. Only a pair of
gloves has a worth. The two right gloves compete, and in the only payoff vector of the core
the owner of the left glove receives everything. The Shapley value also pays the owners of the
right gloves, so it is not in the core.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Examples 18.5 and 19.24, where
player `3` owns the left glove.
-/

namespace GameTheoryLib.Examples.Glove

@[expose] public section

variable {U : Type*} [CommRing U]

/-- A coalition is worth `1` if it owns a pair of gloves, and `0` otherwise. -/
def game : CoalitionalGame (Fin 3) U where
  worth S := if 0 ∈ S ∧ (1 ∈ S ∨ 2 ∈ S) then 1 else 0
  worth_empty := by simp

open CoalitionalGame in
/-- Each pair of gloves adds one unit. All three players together have only one left glove, so one
of these units is taken back. -/
theorem game_eq : game (U := U) =
    unanimityGame {0, 1} + unanimityGame {0, 2} + (-1 : U) • unanimityGame {0, 1, 2} := by
  ext S
  by_cases h₀ : 0 ∈ S <;> by_cases h₁ : 1 ∈ S <;> by_cases h₂ : 2 ∈ S <;>
    simp [game, unanimityGame, Finset.insert_subset_iff, h₀, h₁, h₂]

open CoalitionalGame in
/-- The Shapley value of the glove game gives each owner of a right glove one sixth. -/
theorem shapleyValue_eq {K : Type*} [Field K] [CharZero K] :
    (game (U := K)).shapleyValue = ![2 / 3, 1 / 6, 1 / 6] := by
  have h := satisfiesShapleyAxioms_shapleyValue (N := Fin 3) (K := K)
  have hR (R : Finset (Fin 3)) (i : Fin 3) :
      (unanimityGame R : CoalitionalGame (Fin 3) K).shapleyValue i =
        if i ∈ R then 1 / (R.card : K) else 0 := by
    simpa only [one_smul] using h.smul_unanimityGame 1 R i
  ext i
  rw [game_eq, h.map_add, h.map_add, Pi.add_apply, Pi.add_apply, hR, hR, h.smul_unanimityGame]
  fin_cases i <;> norm_num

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

/-- The Shapley value of the glove game is not in the core. -/
theorem shapleyValue_notMem_core {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (game (U := K)).shapleyValue ∉ (game (U := K)).core := by
  rw [core_eq_singleton, shapleyValue_eq, Set.mem_singleton_iff]
  intro h
  have h₁ := congrFun h 1
  norm_num at h₁

end

end GameTheoryLib.Examples.Glove

module

public import GameTheoryLib.Population.Stability

import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every group of mutants fails, but there is no common barrier

There are three actions with the payoffs `0`, `-4 * x₁ ^ 3` and `5 * x₁ ^ 2 - x₂` in the state `x`.
Everybody uses the action `0`. Every group of mutants earns less than the others if it is small
enough. But the bound on its size depends on the mix of the actions `1` and `2` in the group, and it
can be arbitrarily small. In the states `(1 - s - 2 * s ^ 2, s, 2 * s ^ 2)` the average payoff is
positive. So the state is not evolutionarily stable.

This cannot happen in random matching with finitely many actions, where payoffs are linear in the
state. There, both notions of stability agree
(`PopulationGame.isEvolutionarilyStable_matching_iff`).
-/

namespace GameTheoryLib.Examples.NoCommonBarrier

@[expose] public section

open Convexity MathlibExtras PopulationGame Set

/-- The payoffs are polynomials in the shares of the actions. -/
noncomputable def game : PopulationGame (Fin 3) where
  payoff x := ![0, -4 * x.weights 1 ^ 3, 5 * x.weights 1 ^ 2 - x.weights 2]

/-- Everybody uses the action `0`. -/
noncomputable def state : MixedStrategy (Fin 3) := .single 0

private theorem groupPayoff_eq (y x : MixedStrategy (Fin 3)) : game.groupPayoff y x =
    y.weights 1 * (-4 * x.weights 1 ^ 3) + y.weights 2 * (5 * x.weights 1 ^ 2 - x.weights 2) := by
  rw [groupPayoff_eq_sum, Fin.sum_univ_three]
  change y.weights 0 * 0 + y.weights 1 * (-4 * x.weights 1 ^ 3) +
    y.weights 2 * (5 * x.weights 1 ^ 2 - x.weights 2) = _
  ring

private theorem state_weights : state.weights 1 = 0 ∧ state.weights 2 = 0 := by
  simp [state]

/-- Every group of mutants earns less than the others if its share is small enough. -/
theorem resistsMutants_state : game.ResistsMutants state := by
  intro y hy
  have hy₁ := y.weights_nonneg 1
  have hy₂ := y.weights_nonneg 2
  -- The payoff of the group in the mixture with share `ε`.
  have key {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) : game.groupPayoff y (mix state y ε) =
      ε * (5 * ε * y.weights 1 ^ 2 * y.weights 2 - y.weights 2 ^ 2 -
        4 * ε ^ 2 * y.weights 1 ^ 4) := by
    rw [groupPayoff_eq, weights_mix _ _ hε, weights_mix _ _ hε, state_weights.1, state_weights.2]
    ring
  have hzero (z : MixedStrategy (Fin 3)) : game.groupPayoff state z = 0 := by
    rw [groupPayoff_eq, state_weights.1, state_weights.2]
    ring
  rcases hy₂.eq_or_lt with h₂ | h₂
  · -- Only the actions `0` and `1` are used.
    have h₁ : y.weights 1 ≠ 0 := by
      intro h₁
      refine hy (StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_))
      have h₀ := StdSimplex.total_of_fintype y
      rw [Fin.sum_univ_three, h₁, ← h₂] at h₀
      fin_cases i
      · change y.weights 0 = state.weights 0
        simpa [state] using h₀
      · exact h₁.trans state_weights.1.symm
      · exact h₂.symm.trans state_weights.2.symm
    refine ⟨1, ⟨one_pos, le_rfl⟩, fun ε hε => ?_⟩
    rw [key (Ioo_subset_Icc_self hε), hzero, ← h₂]
    have : 0 < ε * (4 * ε ^ 2 * y.weights 1 ^ 4) := by
      have := hε.1
      positivity
    linarith
  · refine ⟨min 1 (y.weights 2 / 5), ⟨by positivity, min_le_left _ _⟩, fun ε hε => ?_⟩
    have hε₁ : ε ≤ 1 := (hε.2.trans_le (min_le_left _ _)).le
    have hε₂ : 5 * ε < y.weights 2 := by linarith [hε.2.trans_le (min_le_right _ _)]
    rw [key ⟨hε.1.le, hε₁⟩, hzero]
    refine mul_neg_of_pos_of_neg hε.1 ?_
    have h₁ : y.weights 1 ^ 2 ≤ 1 := pow_le_one₀ hy₁ (y.weights_apply_le_one 1)
    have h₃ : 5 * ε * y.weights 1 ^ 2 ≤ 5 * ε := mul_le_of_le_one_right (by linarith [hε.1]) h₁
    have h₄ : 5 * ε * y.weights 1 ^ 2 * y.weights 2 < y.weights 2 * y.weights 2 :=
      mul_lt_mul_of_pos_right (h₃.trans_lt hε₂) h₂
    have h₅ : 0 ≤ 4 * ε ^ 2 * y.weights 1 ^ 4 := by positivity
    linarith [sq (y.weights 2)]

/-- The state is not evolutionarily stable. In the state `(1 - s - 2 * s ^ 2, s, 2 * s ^ 2)`, the
average payoff is `2 * s ^ 4`, and the action `0` yields nothing. -/
theorem not_isEvolutionarilyStable_state : ¬ game.IsEvolutionarilyStable state := by
  intro h
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff] at h
  obtain ⟨δ, hδ, h⟩ := (nhds_basis_weights state).eventually_iff.mp h
  let s : ℝ := min (δ / 4) (1 / 4)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hs₁ : s ≤ 1 / 4 := min_le_right _ _
  have hs₂ : s ≤ δ / 4 := min_le_left _ _
  have hs₃ : 2 * s ^ 2 ≤ s := by nlinarith
  let y : MixedStrategy (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm ![1 - s - 2 * s ^ 2, s, 2 * s ^ 2]
      nonneg := fun i => by
        fin_cases i
        · change 0 ≤ 1 - s - 2 * s ^ 2
          linarith
        · exact hs.le
        · change 0 ≤ 2 * s ^ 2
          positivity
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three]
        change 1 - s - 2 * s ^ 2 + s + 2 * s ^ 2 = 1
        ring }
  have y₀ : y.weights 0 = 1 - s - 2 * s ^ 2 := rfl
  have y₁ : y.weights 1 = s := rfl
  have y₂ : y.weights 2 = 2 * s ^ 2 := rfl
  have hy : y ≠ state := fun hy => hs.ne' (y₁.symm.trans (hy ▸ state_weights.1))
  have h₁ := h (x := y) (fun i => ?_) hy
  · rw [groupPayoff_eq, groupPayoff_eq, state_weights.1, state_weights.2, y₁, y₂] at h₁
    have h₂ : 0 < 2 * s ^ 4 := by positivity
    linarith
  · fin_cases i
    · change |y.weights 0 - state.weights 0| < δ
      rw [y₀, abs_lt]
      constructor <;> simp [state] <;> nlinarith
    · change |y.weights 1 - state.weights 1| < δ
      rw [y₁, state_weights.1, sub_zero, abs_of_pos hs]
      linarith
    · change |y.weights 2 - state.weights 2| < δ
      rw [y₂, state_weights.2, sub_zero, abs_of_nonneg (by positivity)]
      linarith

end

end GameTheoryLib.Examples.NoCommonBarrier

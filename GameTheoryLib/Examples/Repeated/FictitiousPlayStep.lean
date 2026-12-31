module

public import GameTheoryLib.Repeated.Learning.FictitiousPlay.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The second-order error in one step of fictitious play

Three players share the payoff `1 / 8` if exactly one of them chooses `true`, and `-1 / 8`
otherwise. They all start with `false`. Then `true` is the only best response of each
player, and all switch at once. The expected payoff rises by `3 / 32` only.

The proof of Monderer & Shapley bounds this rise from below by the total gain of the three
players, divided by two, minus `1 / 4`. This is `1 / 8`, so the bound is false. With another
constant for the second-order term their proof is correct. See `plans/MS96b-errata.md`.
-/

namespace GameTheoryLib.Examples.FictitiousPlayStep

@[expose] public section

open Convexity MathlibExtras StrategicGame

/-- All players receive `1 / 8` if exactly one of them chooses `true`, and `-1 / 8` otherwise. -/
noncomputable abbrev game : StrategicGame (Fin 3) ℝ where
  strategy _ := Bool
  payoff σ _ := if ∑ j, (σ j).toNat = 1 then 1 / 8 else -1 / 8

/-- The payoffs are at most `2 ^ (-3)` in absolute value, as the source assumes. -/
theorem abs_payoff_le (σ : game.Profile) (i : Fin 3) : |game.payoff σ i| ≤ 1 / 2 ^ 3 := by
  change |if ∑ j, (σ j).toNat = 1 then (1 / 8 : ℝ) else -1 / 8| ≤ _
  split_ifs <;> norm_num [abs_le]

/-- The expected payoff in terms of the probabilities of `true`. -/
theorem expectedPayoff_eq (μ : game.mixedExtension.Profile) (i : Fin 3) :
    game.expectedPayoff μ i = -1 / 8 + 1 / 4 *
      ((μ 0).weights true * (1 - (μ 1).weights true) * (1 - (μ 2).weights true) +
        (1 - (μ 0).weights true) * (μ 1).weights true * (1 - (μ 2).weights true) +
        (1 - (μ 0).weights true) * (1 - (μ 1).weights true) * (μ 2).weights true) := by
  have h (j : Fin 3) : (μ j).weights false = 1 - (μ j).weights true := by
    have := (μ j).total_of_fintype
    rw [Fintype.sum_bool] at this
    linarith only [this]
  have he : Function.Bijective fun p : Bool × Bool × Bool => ![p.1, p.2.1, p.2.2] := by decide
  rw [game.expectedPayoff_eq_sum]
  refine (Fintype.sum_bijective _ he _ _ fun _ => rfl).symm.trans ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.prod_univ_three, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.toNat_true,
    Bool.toNat_false, h]
  norm_num
  ring

private theorem beliefs_zero {s : ℕ → game.Profile} (h₀ : s 0 = fun _ => false) (j : Fin 3) :
    (game.beliefs s 0 j).weights true = 0 := by
  rw [← iConvexComb_weights_single, beliefs, NoRegret.iConvexComb_empirical]
  simp [h₀]

private theorem weights_update {s : ℕ → game.Profile} (h₀ : s 0 = fun _ => false) (i j : Fin 3)
    (a : Bool) : (Function.update (game.beliefs s 0) i (.single a) j).weights true =
      if j = i ∧ a = true then 1 else 0 := by
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]
    simp [Finsupp.single_apply]
  · rw [Function.update_of_ne hj, beliefs_zero h₀]
    simp [hj]

/-- In a fictitious play that starts with `false` for everybody, all players choose `true` in the
second round. -/
theorem second_round {s : ℕ → game.Profile} (hs : game.IsFictitiousPlay s)
    (h₀ : s 0 = fun _ => false) (i : Fin 3) : s 1 i = true := by
  have h := isFictitiousPlay_iff.mp hs 0 i true
  by_contra hi
  rw [zero_add, Bool.eq_false_of_not_eq_true hi] at h
  simp only [deviate, expectedPayoff_eq, weights_update h₀] at h
  fin_cases i <;> norm_num at h

/-- The expected payoff rises by less than the bound (1.6) of the source after the first round. Here
the gain of player `j` is computed with their action of the second round, which is a best
response. The first round of the source is round `0` here, so its factor `1 / (t + 1)` is `1 / 2`.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, equation (1.6). -/
theorem rise_lt {s : ℕ → game.Profile} (hs : game.IsFictitiousPlay s)
    (h₀ : s 0 = fun _ => false) (i : Fin 3) :
    game.expectedPayoff (game.beliefs s 1) i - game.expectedPayoff (game.beliefs s 0) i <
      1 / 2 * ∑ j, (game.expectedPayoff (deviate (game.beliefs s 0) j (.single (s 1 j))) j -
        game.expectedPayoff (game.beliefs s 0) j) - (1 / 2) ^ 2 := by
  have hb := beliefs_zero h₀
  have h₁ (j : Fin 3) : (game.beliefs s 1 j).weights true = 1 / 2 := by
    rw [← iConvexComb_weights_single, iConvexComb_beliefs_succ, iConvexComb_weights_single, hb,
      zero_add, second_round hs h₀ j, StdSimplex.weights_single, Finsupp.single_eq_same]
    norm_num
  simp only [second_round hs h₀, deviate, expectedPayoff_eq, weights_update h₀, hb, h₁,
    Fin.sum_univ_three]
  norm_num

/-- The bound (1.6) of the source fails for some fictitious play of this game. -/
theorem exists_isFictitiousPlay_rise_lt : ∃ s, game.IsFictitiousPlay s ∧ ∀ i,
    game.expectedPayoff (game.beliefs s 1) i - game.expectedPayoff (game.beliefs s 0) i <
      1 / 2 * ∑ j, (game.expectedPayoff (deviate (game.beliefs s 0) j (.single (s 1 j))) j -
        game.expectedPayoff (game.beliefs s 0) j) - (1 / 2) ^ 2 := by
  obtain ⟨s, h₀, hs⟩ := exists_isFictitiousPlay (G := game) fun _ => false
  exact ⟨s, hs, rise_lt hs h₀⟩

end

end GameTheoryLib.Examples.FictitiousPlayStep

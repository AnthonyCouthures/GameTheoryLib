module

public import GameTheoryLib.Repeated.NoRegret.DualAveraging
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating payoffs on an interval

A learner picks a point of `[-1, 1]` and the payoff per unit alternates between `1` and
`-1`. Euclidean dual averaging with constant step `η ≤ 1` is always one round late and
loses `η` every two rounds, while every fixed point breaks even. The general regret bound
exceeds the exact regret by at most `1 / (2 * η)` after every even number of rounds.
-/

namespace GameTheoryLib.Examples.OnlineLinear

@[expose] public section

open Finset MathlibExtras NoRegret Set
open scoped RealInnerProductSpace

/-- The payoff per unit is `1` in even rounds and `-1` in odd rounds. -/
def payoff (k : ℕ) : ℝ := (-1) ^ k

/-- The score returns to zero after every second round. -/
theorem score_payoff (η : ℝ) (T : ℕ) :
    score (fun _ => η) payoff 0 (2 * T) = 0 ∧ score (fun _ => η) payoff 0 (2 * T + 1) = η := by
  have h : score (fun _ => η) payoff 0 (2 * T) = 0 := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Nat.mul_succ, score_succ, score_succ, ih]
      simp [payoff, pow_succ, pow_mul]
  refine ⟨h, ?_⟩
  rw [score_succ, h]
  simp [payoff, pow_mul]

variable {Q : ℝ → ℝ} {η : ℝ}

/-- Mirroring with half the square does not move points of the interval. -/
theorem mirror_eq_self (hQ : IsMirrorMap (Set.Icc (-1) 1) (fun x : ℝ => ‖x‖ ^ 2 / 2) Q) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) : Q y = y := by
  have h := isMaxOn_iff.mp (hQ y).2 y hy
  simp only [Real.inner_apply, Real.norm_eq_abs, sq_abs] at h
  have : (Q y - y) ^ 2 ≤ 0 := by linarith only [h]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _)))

/-- After `2 * T` rounds the learner is exactly `T * η` behind every fixed point. -/
theorem regret_eq (hQ : IsMirrorMap (Set.Icc (-1) 1) (fun x : ℝ => ‖x‖ ^ 2 / 2) Q)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) (p : ℝ) (T : ℕ) :
    ∑ k ∈ range (2 * T), payoff k * (p - Q (score (fun _ => η) payoff 0 k)) = T * η := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, (score_payoff η T).1,
      (score_payoff η T).2, mirror_eq_self hQ (by simp), mirror_eq_self hQ ⟨by linarith, hη₁⟩]
    simp only [payoff, pow_succ, pow_mul]
    push_cast
    norm_num
    ring

/-- The general regret bound for this sequence, which exceeds the exact regret by at most
`1 / (2 * η)`. -/
theorem regret_le (hQ : IsMirrorMap (Set.Icc (-1) 1) (fun x : ℝ => ‖x‖ ^ 2 / 2) Q)
    (hη : 0 < η) {p : ℝ} (hp : p ∈ Set.Icc (-1 : ℝ) 1) (T : ℕ) :
    ∑ k ∈ range (2 * T), payoff k * (p - Q (score (fun _ => η) payoff 0 k)) ≤
      1 / (2 * η) + T * η := by
  have h := sum_inner_le_fenchelCoupling hQ
    (strongConvexOn_half_sq_norm (convex_Icc (-1 : ℝ) 1)) one_pos (fun _ => η) payoff 0 hp (2 * T)
  have hsq (k : ℕ) : payoff k ^ 2 = 1 := by simp [payoff, ← pow_mul, pow_mul']
  simp only [fenchelCoupling, mirror_eq_self hQ (show (0 : ℝ) ∈ Set.Icc (-1) 1 by simp),
    Real.inner_apply, Real.norm_eq_abs, sq_abs, hsq, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul] at h
  have hp₂ : p ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg p) (abs_le.mpr hp)
  rw [← mul_le_mul_iff_right₀ hη]
  refine h.trans ?_
  have : η * (1 / (2 * η) + T * η) = 1 / 2 + T * η ^ 2 := by
    field_simp
  rw [this]
  push_cast
  linarith only [hp₂]

end

end GameTheoryLib.Examples.OnlineLinear

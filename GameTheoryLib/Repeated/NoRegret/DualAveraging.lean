module

public import GameTheoryLib.MathlibExtras.MirrorMap
public import Mathlib.Algebra.BigOperators.Intervals

import Mathlib.Tactic.Linarith

/-!
# Regret of dual averaging

Dual averaging adds each payoff vector, scaled by a step size, to a score and plays
the mirrored score. The payoff vectors are arbitrary, so the bound holds against any
opponent and for any horizon. The learner maximizes payoff.

Mertikopoulos & Zhou (2019) allow any norm on the actions and measure payoff vectors in
the dual norm. Here one inner-product norm measures both.
-/

namespace GameTheoryLib.NoRegret

public section

open Finset MathlibExtras
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The score after `n` rounds: the initial score plus the weighted payoff vectors so far.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), §3, equation (DA). -/
@[expose] def score (γ : ℕ → ℝ) (v : ℕ → E) (y₀ : E) (n : ℕ) : E :=
  y₀ + ∑ k ∈ range n, γ k • v k

@[simp]
theorem score_zero (γ : ℕ → ℝ) (v : ℕ → E) (y₀ : E) : score γ v y₀ 0 = y₀ := by
  simp [score]

/-- Each round adds one weighted payoff vector to the score. -/
theorem score_succ (γ : ℕ → ℝ) (v : ℕ → E) (y₀ : E) (n : ℕ) :
    score γ v y₀ (n + 1) = score γ v y₀ n + γ n • v n := by
  rw [score, sum_range_succ, ← add_assoc, score]

variable {K : Set E} {h : E → ℝ} {Q : E → E} {m : ℝ} {p : E}

/-- The energy inequality of dual averaging: weighted linear regret against `p` plus the
final Fenchel coupling is at most the initial coupling plus the accumulated squares.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), equation (4.29). -/
theorem sum_inner_add_fenchelCoupling_le (hQ : IsMirrorMap K h Q) (hh : StrongConvexOn K m h)
    (hm : 0 < m) (γ : ℕ → ℝ) (v : ℕ → E) (y₀ p : E) (n : ℕ) :
    ∑ k ∈ range n, γ k * ⟪v k, p - Q (score γ v y₀ k)⟫ + fenchelCoupling h Q p (score γ v y₀ n) ≤
      fenchelCoupling h Q p y₀ + (∑ k ∈ range n, γ k ^ 2 * ‖v k‖ ^ 2) / (2 * m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := hQ.fenchelCoupling_le hh hm p (score γ v y₀ n) (score γ v y₀ (n + 1))
    rw [score_succ, add_sub_cancel_left, real_inner_smul_left, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, ← neg_sub p, inner_neg_right] at hstep
    rw [sum_range_succ, sum_range_succ, add_div, score_succ]
    linarith only [ih, hstep]

/-- Weighted linear regret of dual averaging against any feasible point.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), equation (4.29). -/
theorem sum_inner_le_fenchelCoupling (hQ : IsMirrorMap K h Q) (hh : StrongConvexOn K m h)
    (hm : 0 < m) (γ : ℕ → ℝ) (v : ℕ → E) (y₀ : E) (hp : p ∈ K) (n : ℕ) :
    ∑ k ∈ range n, γ k * ⟪v k, p - Q (score γ v y₀ k)⟫ ≤
      fenchelCoupling h Q p y₀ + (∑ k ∈ range n, γ k ^ 2 * ‖v k‖ ^ 2) / (2 * m) :=
  (le_add_of_nonneg_right (hQ.fenchelCoupling_nonneg hp _)).trans
    (sum_inner_add_fenchelCoupling_le hQ hh hm γ v y₀ p n)

end

end GameTheoryLib.NoRegret

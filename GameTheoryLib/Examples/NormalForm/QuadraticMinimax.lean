module

public import GameTheoryLib.NormalForm.ZeroSum.SaddlePoint
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic

import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic game on the unit box

The controller can cancel any fixed disturbance by choosing its negative.
The disturbance can choose either endpoint. These deviations rule out every
saddle when the penalty is too small. At the threshold the disturbance's
quadratic term vanishes and the origin is still a saddle.
-/

namespace GameTheoryLib.Examples.QuadraticMinimax

@[expose] public section

open Set

/-- The controller minimizes the squared output and the disturbance pays a
quadratic penalty. Both actions are restricted to `[-1, 1]` below. -/
noncomputable def game (γ : ℝ) : ZeroSumGame ℝ ℝ ℝ where
  cost u w := (u + w) ^ 2 - γ ^ 2 * w ^ 2

variable {γ : ℝ}

/-- A saddle exists on the box exactly when the disturbance penalty makes
the cost concave in the disturbance. -/
theorem exists_saddle_iff :
    (∃ u ∈ Icc (-1 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
      IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1) (game γ).cost u w) ↔ 1 ≤ γ ^ 2 := by
  constructor
  · rintro ⟨u, _, w, hw, h⟩
    have hn : -w ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc] at hw ⊢
      constructor <;> linarith
    have h₁ := h (-w) hn 1 (by norm_num)
    have h₂ := h (-w) hn (-1) (by norm_num)
    norm_num [game] at h₁ h₂
    nlinarith only [h₁, h₂, sq_nonneg u, mul_nonneg (sq_nonneg γ) (sq_nonneg w)]
  · intro hγ
    have hs : ConvexOn ℝ (Icc (-1) 1) (fun x : ℝ => x ^ 2) :=
      even_two.convexOn_pow.subset (subset_univ _) (convex_Icc _ _)
    have hne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
    refine (game γ).exists_isSaddlePointOn hne isCompact_Icc hne isCompact_Icc
      (fun w _ => by unfold game; fun_prop) (fun u _ => by unfold game; fun_prop) ?_ ?_
    · intro w _
      have hl := ((2 * w) • LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn hs.1
      apply ((hs.add hl).add_const ((1 - γ ^ 2) * w ^ 2)).congr
      intro u _
      change u ^ 2 + 2 * w * u + (1 - γ ^ 2) * w ^ 2 = (u + w) ^ 2 - γ ^ 2 * w ^ 2
      ring
    · intro u _
      have hl := ((2 * u) • LinearMap.id : ℝ →ₗ[ℝ] ℝ).concaveOn hs.1
      apply ((hl.add_const (u ^ 2)).sub (hs.smul (sub_nonneg.mpr hγ))).congr
      intro w _
      change 2 * u * w + u ^ 2 - (γ ^ 2 - 1) * w ^ 2 = (u + w) ^ 2 - γ ^ 2 * w ^ 2
      ring

/-- For a nonnegative penalty parameter, the origin is a saddle exactly
when `γ ≥ 1`. Equality is allowed because the maximizer then faces a flat row. -/
theorem zero_saddle_iff (hγ : 0 ≤ γ) :
    IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1) (game γ).cost 0 0 ↔ 1 ≤ γ := by
  rw [← one_le_sq_iff₀ hγ]
  constructor
  · intro h
    have hw := h 0 (by norm_num) 1 (by norm_num)
    simpa [game, sub_nonpos] using hw
  · intro h u _ w _
    simp only [game, zero_add, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
    exact (sub_nonpos.mpr (le_mul_of_one_le_left (sq_nonneg w) h)).trans (sq_nonneg u)

end

end GameTheoryLib.Examples.QuadraticMinimax

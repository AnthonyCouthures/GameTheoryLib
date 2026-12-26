module

public import GameTheoryLib.MathlibExtras.FrankWolfe

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Frank–Wolfe run that zigzags around the maximizer

Maximize `-(x - 1/2)²` on `[0, 1]` from the point `0`. The linear model always
points to the far endpoint, so the iterates `0, 1, 1/3, 2/3, 2/5, 3/5, …` jump
from one side of `1/2` to the other and never reach it. Every gap of this run
is larger than `1 / (2 * (k + 1))`, so its gap decreases no faster than `1 / k`.
-/

namespace GameTheoryLib.Examples.FrankWolfeZigzag

@[expose] public section

open MathlibExtras Set

/-- A concave objective with maximizer `1 / 2`. -/
noncomputable def objective (x : ℝ) : ℝ := -(x - 1 / 2) ^ 2

/-- The derivative of the objective. -/
noncomputable def slope (x : ℝ) : ℝ →ₗ[ℝ] ℝ := (1 - 2 * x) • LinearMap.id

@[simp] theorem slope_apply (x v : ℝ) : slope x v = (1 - 2 * x) * v := rfl

/-- The curvature is at most `2`, the Lipschitz constant of the derivative. -/
theorem hasCurvatureBound : HasCurvatureBound (Icc (0 : ℝ) 1) objective slope 2 := by
  intro x hx y hy γ _
  have h : (y - x) ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
    (abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)
  simp only [objective, slope_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg γ)]

/-- The slope is a supergradient, because the objective is concave. -/
theorem sub_le_slope (x y : ℝ) : objective y - objective x ≤ slope x (y - x) := by
  simp only [objective, slope_apply]
  linarith [sq_nonneg (y - x)]

/-- The points `0, 1, 1/3, 2/3, 2/5, 3/5, …`. -/
noncomputable def iterate (k : ℕ) : ℝ :=
  if Even k then k / (2 * (k + 1)) else (k + 1) / (2 * k)

/-- The targets alternate between the two endpoints. -/
noncomputable def target (k : ℕ) : ℝ := if Even k then 1 else 0

/-- These points and targets are the Frank–Wolfe run from `0` with steps `2 / (k + 2)`. -/
theorem isFrankWolfe :
    IsFrankWolfe (Icc (0 : ℝ) 1) slope (fun k => 2 / (k + 2)) iterate target where
  start_mem := by simp [iterate]
  target_mem k := by unfold target; split_ifs <;> simp
  isMaxOn k := by
    intro y hy
    change slope _ y ≤ slope _ _
    simp only [slope_apply, target, iterate]
    split_ifs with h
    · have : (1 : ℝ) - 2 * (k / (2 * (k + 1))) = 1 / (k + 1) := by field_simp; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hy.2 (by positivity)
    · have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.not_even_iff_odd.mp h).pos
      have : (1 : ℝ) - 2 * ((k + 1) / (2 * k)) = -(1 / k) := by field_simp; ring
      rw [this, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hy.1
  step k := by
    simp only [iterate, target, Nat.even_add_one, smul_eq_mul]
    split_ifs with h
    · push_cast
      field_simp
      ring
    · have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.not_even_iff_odd.mp h).pos
      push_cast
      field_simp
      ring

/-- No iterate is the maximizer. -/
theorem iterate_ne (k : ℕ) : iterate k ≠ 1 / 2 := by
  unfold iterate
  split_ifs with h
  · intro h'
    field_simp at h'
    linarith
  · have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.not_even_iff_odd.mp h).pos
    intro h'
    field_simp at h'
    linarith

/-- The gap of the run stays above `1 / (2 * (k + 1))`. -/
theorem lt_gap (k : ℕ) : 1 / (2 * ((k : ℝ) + 1)) < slope (iterate k) (target k - iterate k) := by
  simp only [slope_apply, target, iterate]
  split_ifs with h
  · have : (1 - 2 * ((k : ℝ) / (2 * (k + 1)))) * (1 - k / (2 * (k + 1))) =
        1 / (2 * (k + 1)) + 1 / (2 * (k + 1) ^ 2) := by field_simp; ring
    rw [this]
    exact lt_add_of_pos_right _ (by positivity)
  · have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.not_even_iff_odd.mp h).pos
    have : (1 - 2 * (((k : ℝ) + 1) / (2 * k))) * (0 - (k + 1) / (2 * k)) =
        1 / (2 * (k + 1)) + (2 * k + 1) / (2 * k ^ 2 * (k + 1)) := by field_simp; ring
    rw [this]
    exact lt_add_of_pos_right _ (by positivity)

end

end GameTheoryLib.Examples.FrankWolfeZigzag

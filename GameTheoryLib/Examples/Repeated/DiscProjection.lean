module

public import GameTheoryLib.MathlibExtras.MirrorMap
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projections to a disc

Dual averaging with half the squared norm plays the point of the disc that is closest to the score.
Take scores that are long and point almost in the direction of a boundary point `p`. Then the points
that are played converge to `p`, but the Fenchel coupling between `p` and the scores stays at
least one.

So the converse of the bound of the squared distance by the coupling fails. Mertikopoulos & Zhou,
*Learning in games with continuous action sets and unknown payoff functions* (arXiv:1608.07310v2),
call this converse (H3) and say on p. 16 that projections to compact convex sets satisfy it.
-/

namespace GameTheoryLib.Examples.DiscProjection

@[expose] public section

open Filter MathlibExtras Metric Topology
open scoped RealInnerProductSpace

/-- A long score in the direction of a unit vector `q` is mapped to `q`. This holds in the unit ball
of every inner product space. -/
theorem mirror_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Q : E → E}
    (hQ : IsMirrorMap (closedBall 0 1) (fun x => ‖x‖ ^ 2 / 2) Q) {q : E} (hq : ‖q‖ = 1) {c : ℝ}
    (hc : 1 ≤ c) : Q (c • q) = q := by
  obtain ⟨hz, hmax⟩ := hQ (c • q)
  have h := isMaxOn_iff.mp hmax q (by simp [hq])
  have hz' : ‖Q (c • q)‖ ≤ 1 := by simpa using hz
  have hle : ⟪q, Q (c • q)⟫ ≤ 1 :=
    (real_inner_le_norm _ _).trans (by rw [hq, one_mul]; exact hz')
  simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hq] at h
  have h₁ : ‖q - Q (c • q)‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hq]
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hle)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp
    (le_antisymm h₁ (sq_nonneg _))))).symm

/-- A point on the unit circle. It is close to `(1, 0)` if `s` is small. -/
noncomputable def direction (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 - s ^ 2) / (1 + s ^ 2), 2 * s / (1 + s ^ 2)]

/-- The boundary point `(1, 0)`. -/
noncomputable def limit : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]

private theorem norm_limit : ‖limit‖ = 1 := by simp [limit, EuclideanSpace.norm_eq]

private theorem norm_direction (s : ℝ) : ‖direction s‖ = 1 := by
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq]
  simp only [direction, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp
  field_simp
  ring

private theorem inner_direction (s : ℝ) : ⟪direction s, limit⟫ = 1 - 2 * s ^ 2 / (1 + s ^ 2) := by
  have hs : 1 + s ^ 2 ≠ 0 := by positivity
  simp [direction, limit, PiLp.inner_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- For the projection to the unit disc, some scores are mapped to points that converge to `(1, 0)`,
but their Fenchel coupling with `(1, 0)` is at least one.

This refutes (H3) in Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (arXiv:1608.07310v2), p. 16, for their Example 3.1 on a disc. -/
theorem exists_tendsto_one_le_fenchelCoupling
    {Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQ : IsMirrorMap (closedBall 0 1) (fun x => ‖x‖ ^ 2 / 2) Q) :
    ∃ y : ℕ → EuclideanSpace ℝ (Fin 2), Tendsto (fun n => Q (y n)) atTop (𝓝 limit) ∧
      ∀ n, 1 ≤ fenchelCoupling (fun x => ‖x‖ ^ 2 / 2) Q limit (y n) := by
  let s (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hs₀ (n : ℕ) : 0 < s n := by positivity
  have hs₁ (n : ℕ) : s n ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc (n : ℕ) : 1 ≤ 1 / s n ^ 2 := by
    rw [le_div_iff₀ (pow_pos (hs₀ n) 2), one_mul]
    exact pow_le_one₀ (hs₀ n).le (hs₁ n)
  have hy (n : ℕ) : Q ((1 / s n ^ 2) • direction (s n)) = direction (s n) :=
    mirror_smul_eq hQ (norm_direction _) (hc n)
  refine ⟨fun n => (1 / s n ^ 2) • direction (s n), ?_, fun n => ?_⟩
  · simp only [hy]
    have hlim : Tendsto (fun n => 2 * s n) atTop (𝓝 0) := by
      simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim)
    refine abs_le_of_sq_le_sq' ?_ (by linarith [hs₀ n]) |>.2
    rw [norm_sub_sq_real, norm_direction, norm_limit, inner_direction]
    have : 2 * s n ^ 2 / (1 + s n ^ 2) ≤ 2 * s n ^ 2 :=
      div_le_self (by positivity) (by linarith [sq_nonneg (s n)])
    linarith only [this]
  · have hne := (hs₀ n).ne'
    simp only [fenchelCoupling, hy, norm_direction, norm_limit, inner_sub_right,
      real_inner_smul_left, inner_direction, real_inner_self_eq_norm_sq]
    have : 1 / s n ^ 2 * (2 * s n ^ 2 / (1 + s n ^ 2)) = 2 / (1 + s n ^ 2) := by field_simp
    have h₂ : 1 ≤ 2 / (1 + s n ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [pow_le_one₀ (n := 2) (hs₀ n).le (hs₁ n)]
    linarith only [this, h₂]

end

end GameTheoryLib.Examples.DiscProjection

module

public import GameTheoryLib.Repeated.Learning.Convergence

import GameTheoryLib.MathlibExtras.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monotone fields for which learning does not converge

In the zero-sum game with payoff `x * y` on a square, the field is monotone but not
strictly. Dual averaging does not converge to the equilibrium at the origin, for any steps
and any continuous strongly convex regularizer, unless it starts there.
-/

namespace GameTheoryLib.Examples.BilinearDualAveraging

@[expose] public section

open Filter MathlibExtras Set Topology
open scoped RealInnerProductSpace

/-- The square `[-1, 1]²`. -/
def square : Set (EuclideanSpace ℝ Bool) := {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

/-- The field `(y, -x)` of the zero-sum game in which the first player minimizes `x * y`. -/
noncomputable def rotation (x : EuclideanSpace ℝ Bool) : EuclideanSpace ℝ Bool :=
  WithLp.toLp 2 fun i => if i then -x false else x true

/-- The field is orthogonal to the position, so it is monotone but not strictly. -/
theorem inner_rotation_self (x : EuclideanSpace ℝ Bool) : ⟪rotation x, x⟫ = 0 := by
  simp only [PiLp.inner_apply, Fintype.sum_bool, Real.inner_apply, rotation]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

/-- The origin solves the variational inequality, since the field vanishes there. -/
theorem solvesVI_zero : SolvesVI square rotation ⟨0, fun _ => by simp⟩ := by
  intro y _
  have : rotation 0 = 0 := by
    ext i
    cases i <;> simp [rotation]
  rw [this, inner_zero_left]

/-- For any strongly convex regularizer that is continuous at the origin, dual averaging does
not converge to the equilibrium of the bilinear game unless it starts there. The Fenchel
coupling to the origin never decreases, for any steps. -/
theorem not_tendsto_zero {h : EuclideanSpace ℝ Bool → ℝ}
    {Q : EuclideanSpace ℝ Bool → EuclideanSpace ℝ Bool} {m : ℝ} {γ : ℕ → ℝ}
    {Y : ℕ → EuclideanSpace ℝ Bool} (hY : IsDualAveraging rotation Q γ Y)
    (hQ : IsMirrorMap square h Q) (hh : StrongConvexOn square m h) (hm : 0 < m)
    (hc : ContinuousWithinAt h square 0) (h0 : Q (Y 0) ≠ 0) :
    ¬ Tendsto (fun n => Q (Y n)) atTop (𝓝 0) := by
  intro hlim
  have hmem : (0 : EuclideanSpace ℝ Bool) ∈ square := fun _ => by simp
  let f := fenchelCoupling h Q 0
  have hmono (n : ℕ) : f (Y 0) ≤ f (Y n) := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h := hQ.add_inner_le_fenchelCoupling 0 (Y n) (Y (n + 1))
      rw [hY n, sub_sub_cancel_left, sub_zero, inner_neg_left, real_inner_smul_left,
        inner_rotation_self, mul_zero, neg_zero, add_zero, ← hY n] at h
      exact ih.trans h
  have hpos : 0 < f (Y 0) := by
    refine lt_of_lt_of_le ?_ (hQ.sq_norm_sub_le_fenchelCoupling hh hmem (Y 0))
    have : 0 < ‖0 - Q (Y 0)‖ := norm_pos_iff.mpr (by simpa using h0)
    positivity
  -- Testing the mirror map at twice the mirrored point bounds the coupling near the origin.
  have hlim₂ : Tendsto (fun n => (2 : ℝ) • Q (Y n)) atTop (𝓝 0) := by
    simpa using hlim.const_smul (2 : ℝ)
  have hsquare : ∀ᶠ n in atTop, (2 : ℝ) • Q (Y n) ∈ square := by
    have hnorm : Tendsto (fun n => ‖(2 : ℝ) • Q (Y n)‖) atTop (𝓝 0) := by simpa using hlim₂.norm
    filter_upwards [hnorm.eventually_le_const one_pos] with n hn i
    exact abs_le.mp ((PiLp.norm_apply_le ((2 : ℝ) • Q (Y n)) i).trans hn)
  have hbound : ∀ᶠ n in atTop, f (Y 0) ≤ h 0 - 2 * h (Q (Y n)) + h ((2 : ℝ) • Q (Y n)) := by
    filter_upwards [hsquare] with n hn
    have h₁ := isMaxOn_iff.mp (hQ (Y n)).2 _ hn
    have h₂ := hmono n
    rw [real_inner_smul_right] at h₁
    simp only [f, fenchelCoupling, zero_sub, inner_neg_right] at h₂ ⊢
    linarith only [h₁, h₂]
  have h₁ : Tendsto (fun n => h (Q (Y n))) atTop (𝓝 (h 0)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (hQ _).1⟩)
  have h₂ : Tendsto (fun n => h ((2 : ℝ) • Q (Y n))) atTop (𝓝 (h 0)) :=
    hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim₂, hsquare⟩)
  have := ge_of_tendsto ((tendsto_const_nhds.sub (h₁.const_mul 2)).add h₂) hbound
  linarith only [hpos, this]

end

end GameTheoryLib.Examples.BilinearDualAveraging

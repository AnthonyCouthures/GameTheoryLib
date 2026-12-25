module

public import GameTheoryLib.Repeated.Learning.Decentralized

import GameTheoryLib.MathlibExtras.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability that needs player weights

On the square `[-1, 1]²`, two players share a concave objective but measure it on scales
`100` and `1`. The origin is variationally stable for the gradients scaled by the inverse
weights and not for the players' own gradients. Players who follow their own gradients
still converge to the origin.
-/

namespace GameTheoryLib.Examples.WeightedLearning

@[expose] public section

open Filter MathlibExtras Set Topology WithLp
open scoped RealInnerProductSpace

/-- The payoff scales of the two players. -/
def weight (i : Bool) : ℝ := if i then 1 else 100

/-- Each player maximizes `-(x + y)² / 2 - (x² + y²) / 4` on their own scale. -/
noncomputable def game : ConstrainedGame Bool (fun _ => ℝ) ℝ where
  actions _ := Icc (-1) 1
  payoff x i := weight i *
    (-(x false + x true) ^ 2 / 2 - (x false ^ 2 + x true ^ 2) / 4)

/-- The weighted gradients of the players. -/
theorem weightedGradient_apply (r : Bool → ℝ) (x : EuclideanSpace ℝ Bool) (i : Bool) :
    game.weightedGradient r x i = r i * weight i * (x false + x true + x i / 2) := by
  have h : HasDerivAt (game.ownPayoff x i) (-weight i * (x false + x true + x i / 2)) (x i) := by
    have hpay : game.ownPayoff x i = fun t => weight i *
        (-(t + x (!i)) ^ 2 / 2 - (t ^ 2 + x (!i) ^ 2) / 4) := by
      funext t
      cases i
      · rfl
      · change weight true * (-(x false + t) ^ 2 / 2 - (x false ^ 2 + t ^ 2) / 4) =
          weight true * (-(t + x false) ^ 2 / 2 - (t ^ 2 + x false ^ 2) / 4)
        ring
    rw [hpay]
    have h₁ := (((hasDerivAt_id (x i)).add_const (x (!i))).pow 2).neg.div_const 2
    have h₂ := ((hasDerivAt_pow 2 (x i)).add_const (x (!i) ^ 2)).div_const 4
    refine ((h₁.sub h₂).const_mul (weight i)).congr_deriv ?_
    cases i <;> simp <;> ring
  have hg := h.hasGradientAt'.gradient
  simp only [ConstrainedGame.weightedGradient, hg, smul_eq_mul]
  ring

/-- For the players' own gradients the origin is not variationally stable. -/
theorem not_isVariationallyStable :
    ¬ IsVariationallyStable game.feasible (game.weightedGradient fun _ => 1) {0} := by
  intro h
  let x : EuclideanSpace ℝ Bool := toLp 2 fun i => if i then 1 else -1 / 2
  have hx : x ∈ game.feasible := by
    intro i
    cases i <;> norm_num [x, game]
  have := h.nonneg 0 rfl x hx
  rw [sub_zero, PiLp.inner_apply, Fintype.sum_bool] at this
  simp only [weightedGradient_apply, Real.inner_apply] at this
  norm_num [x, weight] at this

/-- With the inverse weights the origin is variationally stable. -/
theorem isVariationallyStable :
    IsVariationallyStable game.feasible (game.weightedGradient fun i => (weight i)⁻¹) {0} := by
  have hw (i : Bool) : (weight i)⁻¹ * weight i = 1 := by
    cases i <;> norm_num [weight]
  have hinner (x : EuclideanSpace ℝ Bool) :
      ⟪game.weightedGradient (fun i => (weight i)⁻¹) x, x - 0⟫ =
        (x false + x true) ^ 2 + (x false ^ 2 + x true ^ 2) / 2 := by
    rw [sub_zero, PiLp.inner_apply, Fintype.sum_bool]
    simp only [weightedGradient_apply, Real.inner_apply, hw]
    ring
  refine ⟨singleton_nonempty 0, ?_, ?_, ?_⟩
  · rintro _ rfl i
    simp [game]
  · rintro _ rfl x _
    rw [hinner]
    positivity
  · rintro _ rfl x _
    rw [hinner, mem_singleton_iff]
    constructor
    · intro h
      have h₀ : x false ^ 2 = 0 := by
        linarith only [h, sq_nonneg (x false + x true), sq_nonneg (x false), sq_nonneg (x true)]
      have h₁ : x true ^ 2 = 0 := by
        linarith only [h, sq_nonneg (x false + x true), sq_nonneg (x false), sq_nonneg (x true)]
      ext i
      cases i
      · exact sq_eq_zero_iff.mp h₀
      · exact sq_eq_zero_iff.mp h₁
    · rintro rfl
      simp

/-- Players who follow their own gradients converge to the origin without knowing the
weights, whatever strongly convex regularizers they use. -/
theorem tendsto_dualAveraging {Q : Bool → ℝ → ℝ} {h : Bool → ℝ → ℝ} {m : Bool → ℝ} {γ : ℕ → ℝ}
    {Y : ℕ → EuclideanSpace ℝ Bool}
    (hY : IsDualAveraging (game.weightedGradient fun _ => 1)
      (fun y => toLp 2 fun i => Q i (y i)) γ Y)
    (hQ : ∀ i, IsMirrorMap (Icc (-1) 1) (h i) (Q i))
    (hh : ∀ i, StrongConvexOn (Icc (-1) 1) (m i) (h i)) (hm : ∀ i, 0 < m i)
    (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) (i : Bool) :
    Tendsto (fun n => Q i (Y n i)) atTop (𝓝 0) := by
  have hK : IsCompact game.feasible := by
    have : game.feasible =
        (PiLp.homeomorph 2 fun _ : Bool => ℝ) ⁻¹' univ.pi fun _ => Icc (-1) 1 := by
      ext x
      exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
    rw [this]
    exact (Homeomorph.isCompact_preimage _).mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hF : Continuous (game.weightedGradient fun i => (weight i)⁻¹) := by
    refine (PiLp.continuous_toLp 2 fun _ : Bool => ℝ).comp (continuous_pi fun i => ?_)
    have hq (j : Bool) : Continuous fun q : EuclideanSpace ℝ Bool => q j :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ Bool →L[ℝ] ℝ).continuous
    have hc : Continuous fun q : EuclideanSpace ℝ Bool =>
        (weight i)⁻¹ * weight i * (q false + q true + q i / 2) :=
      continuous_const.mul (((hq false).add (hq true)).add ((hq i).div_const 2))
    exact hc.congr fun x => (weightedGradient_apply (fun i => (weight i)⁻¹) x i).symm
  have hw (i : Bool) : 0 < (weight i)⁻¹ := by
    cases i <;> norm_num [weight]
  have hlim := ConstrainedGame.tendsto_infDist_of_isVariationallyStable hY hQ hh hm hw hK
    hF.continuousOn hγ hdiv hsq isVariationallyStable
  simp only [Metric.infDist_singleton] at hlim
  exact ((PiLp.continuous_apply 2 (fun _ : Bool => ℝ) i).tendsto _).comp
    (tendsto_iff_dist_tendsto_zero.mpr hlim)

end

end GameTheoryLib.Examples.WeightedLearning

module

public import GameTheoryLib.Examples.NormalForm.Cournot
public import GameTheoryLib.Repeated.Learning.Potential
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Learning in Cournot competition

Each firm follows dual averaging on its own marginal profit. With linear demand and convex
continuously differentiable costs, quantities converge to the unique equilibrium for any
square-summable steps with infinite sum and any strongly convex regularizer.
-/

namespace GameTheoryLib.Examples.Cournot

@[expose] public section

open Filter MathlibExtras Set Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {a b : ℝ} {C : N → ℝ → ℝ} {capacity : N → ℝ}

/-- The marginal profit is the price minus the firm's effect on revenue and its marginal cost. -/
theorem hasDerivAt_ownPayoff (hC : ∀ i, Differentiable ℝ (C i)) (q : EuclideanSpace ℝ N)
    (i : N) : HasDerivAt ((game a b C capacity).ownPayoff q i)
      (a - b * (∑ j, q j + q i) - deriv (C i) (q i)) (q i) := by
  have hpay : (game a b C capacity).ownPayoff q i =
      fun t => (a - b * (∑ j, q j + (t - q i))) * t - C i t := by
    funext t
    have hsum : ∑ j, Function.update q.ofLp i t j = ∑ j, q j + (t - q i) := by
      rw [Finset.sum_update_of_mem (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      ring
    simp only [ConstrainedGame.ownPayoff, game, hsum, Function.update_self]
  rw [hpay]
  have h₁ : HasDerivAt (fun t => a - b * (∑ j, q j + (t - q i))) (-(b * 1)) (q i) :=
    ((((hasDerivAt_id (q i)).sub_const (q i)).const_add _).const_mul b).const_sub a
  refine ((h₁.mul (hasDerivAt_id (q i))).sub (hC i (q i)).hasDerivAt).congr_deriv ?_
  simp only [id]
  ring

/-- Dual averaging on the marginal profits converges to the equilibrium quantities. -/
theorem tendsto_dualAveraging (hb : 0 < b) (hC : ∀ i, ConvexOn ℝ (Icc 0 (capacity i)) (C i))
    (hd : ∀ i, ContDiff ℝ 1 (C i)) (hcap : ∀ i, 0 ≤ capacity i)
    {σ : (game a b C capacity).toStrategicGame.Profile}
    (hσ : (game a b C capacity).toStrategicGame.IsNashEquilibrium σ)
    {h : EuclideanSpace ℝ N → ℝ} {Q : EuclideanSpace ℝ N → EuclideanSpace ℝ N} {m : ℝ}
    {γ : ℕ → ℝ} {Y : ℕ → EuclideanSpace ℝ N}
    (hY : IsDualAveraging ((game a b C capacity).weightedGradient fun _ => 1) Q γ Y)
    (hQ : IsMirrorMap (game a b C capacity).feasible h Q)
    (hh : StrongConvexOn (game a b C capacity).feasible m h) (hm : 0 < m)
    (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Q (Y n)) atTop (𝓝 ((game a b C capacity).profileEquiv σ)) := by
  let G := game a b C capacity
  have hd' (i : N) : Differentiable ℝ (C i) := (hd i).differentiable one_ne_zero
  have hdon (i : N) : DifferentiableOn ℝ (C i) (Icc 0 (capacity i)) := (hd' i).differentiableOn
  have hK : IsCompact G.feasible := by
    have : G.feasible = (PiLp.homeomorph 2 fun _ : N => ℝ) ⁻¹'
        univ.pi fun i => Icc 0 (capacity i) := by
      ext x
      exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
    rw [this]
    exact (Homeomorph.isCompact_preimage _).mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have hF : Continuous (G.weightedGradient fun _ => 1) := by
    refine (PiLp.continuous_toLp 2 fun _ : N => ℝ).comp (continuous_pi fun i => ?_)
    have hg (q : EuclideanSpace ℝ N) : gradient (G.ownPayoff q i) (q i) =
        a - b * (∑ j, q j + q i) - deriv (C i) (q i) :=
      (hasDerivAt_ownPayoff hd' q i).hasGradientAt'.gradient
    simp only [hg]
    have hq (j : N) : Continuous fun q : EuclideanSpace ℝ N => q j :=
      (EuclideanSpace.proj j : EuclideanSpace ℝ N →L[ℝ] ℝ).continuous
    have hcost := ((hd i).continuous_deriv le_rfl).comp (hq i)
    exact ((continuous_const.sub (continuous_const.mul
      ((continuous_finsetSum _ fun j _ => hq j).add (hq i)))).sub hcost).const_smul (-1 : ℝ)
  have hP : G.toStrategicGame.IsWeightedPotential (fun _ => (1 : ℝ))
      fun σ => (fun q : EuclideanSpace ℝ N => potential a b C q.ofLp) (G.profileEquiv σ) :=
    StrategicGame.isWeightedPotential_one_iff.mpr isExactPotential
  have hlim := ConstrainedGame.tendsto_infDist_isNashEquilibrium (fun _ => one_pos) hP
    (strictConcaveOn_potential hb hC).concaveOn (differentiableOn_potential hdon)
    (fun x _ i => (hasDerivAt_ownPayoff hd' x i).differentiableAt)
    (by simpa only [inv_one] using hY) hQ hh hm hγ
    ⟨G.profileEquiv σ, (G.profileEquiv σ).property⟩ hK
    (by simpa only [inv_one] using hF.continuousOn) hdiv hsq
  have hset : {τ | G.toStrategicGame.IsNashEquilibrium τ} = {σ} :=
    eq_singleton_iff_unique_mem.mpr ⟨hσ, fun τ hτ =>
      (existsUnique_isNashEquilibrium hb hC hdon hcap).unique hτ hσ⟩
  rw [hset, image_singleton] at hlim
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Metric.infDist_singleton] using hlim)

end

end GameTheoryLib.Examples.Cournot

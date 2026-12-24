module

public import GameTheoryLib.NormalForm.ConcaveVI

import GameTheoryLib.MathlibExtras.PiL2
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# Variational stability in games

A variationally stable set for the weighted payoff gradients consists of the pure Nash
equilibria, also when payoffs are not concave. Strict monotonicity makes the unique
equilibrium stable.
-/

namespace GameTheoryLib.ConstrainedGame

public section

open MathlibExtras Set
open scoped RealInnerProductSpace

variable {N : Type*} [Fintype N] [DecidableEq N] {V : N → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] [∀ i, CompleteSpace (V i)] {G : ConstrainedGame N V ℝ}
  {r : N → ℝ} {T : Set (PiLp 2 V)}

/-- A pure Nash equilibrium of a game with convex action sets solves the variational
inequality for the weighted payoff gradients. The payoffs need not be concave.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 2.1. -/
theorem solvesVI_of_isNashEquilibrium (hr : ∀ i, 0 < r i) (hv : ∀ i, Convex ℝ (G.actions i))
    {σ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hd : ∀ i, DifferentiableAt ℝ (G.ownPayoff (G.profileEquiv σ).val i) (σ i).val) :
    SolvesVI G.feasible (G.weightedGradient r) (G.profileEquiv σ) := by
  let x := G.profileEquiv σ
  refine (inner_sub_nonneg_on_pi_iff x.property (G.weightedGradient r x)).mpr fun i a ha => ?_
  have h := ((G.isNashEquilibrium_iff_isMaxOn σ).mp hσ i).isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hd i).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((hv i).segment_subset (σ i).property ha))
  change 0 ≤ ⟪(-r i) • gradient (G.ownPayoff x.val i) (σ i).val, a - (σ i).val⟫
  rw [real_inner_smul_left, inner_gradient_left, neg_mul, ← mul_neg]
  exact mul_nonneg (hr i).le (neg_nonneg.mpr h)

/-- A stable set for the weighted payoff gradients consists of exactly the pure Nash
equilibria. The payoffs need not be concave and the gradients need not be continuous.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 2.7(c). -/
theorem isNashEquilibrium_iff_mem_of_isVariationallyStable (hr : ∀ i, 0 < r i)
    (hv : ∀ i, Convex ℝ (G.actions i))
    (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))
    (hT : IsVariationallyStable G.feasible (G.weightedGradient r) T)
    (σ : G.toStrategicGame.Profile) :
    G.toStrategicGame.IsNashEquilibrium σ ↔ (G.profileEquiv σ : PiLp 2 V) ∈ T := by
  refine ⟨fun hσ => hT.mem_of_solvesVI (solvesVI_of_isNashEquilibrium hr hv hσ
    (hd _ (G.profileEquiv σ).property)), fun hσ => ?_⟩
  refine (G.isNashEquilibrium_iff_isMaxOn σ).mpr fun i => isMaxOn_iff.mpr fun a ha => ?_
  let p : PiLp 2 V := G.profileEquiv σ
  -- Along the segment from `p i` to `a`, the payoff of player `i` never increases.
  let c : ℝ → V i := fun t => p i + t • (a - p i)
  let z : ℝ → PiLp 2 V := fun t => WithLp.toLp 2 (Function.update p.ofLp i (c t))
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ G.feasible :=
    (Function.forall_update_iff p.ofLp fun j b => b ∈ G.actions j).mpr
      ⟨(hv i).add_smul_sub_mem (σ i).property ha ht, fun j _ => (σ j).property⟩
  have hzi (t : ℝ) : z t i = c t := by simp [z]
  have hown (t : ℝ) : G.ownPayoff (z t) i = G.ownPayoff p i := by
    funext b
    simp [ownPayoff, z]
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t => G.ownPayoff p i (c t))
      (fderiv ℝ (G.ownPayoff p i) (c t) (a - p i)) t := by
    have h := hd _ (hz t ht) i
    rw [hown, hzi] at h
    have hc : HasDerivAt c (a - p i) t := by
      simpa [c] using ((hasDerivAt_id t).smul_const (a - p i)).const_add (p i)
    exact h.hasFDerivAt.comp_hasDerivAt t hc
  have hanti : AntitoneOn (fun t => G.ownPayoff p i (c t)) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
    all_goals rw [interior_Icc]
    · exact fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h := hT.nonneg p hσ _ (hz t (Ioo_subset_Icc_self ht))
      rw [PiLp.inner_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        fun j _ hj => by simp [z, hj]] at h
      change 0 ≤ ⟪(-r i) • gradient (G.ownPayoff (z t) i) (z t i), z t i - p i⟫ at h
      rw [hown, hzi, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_right,
        inner_gradient_left] at h
      rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
      by_contra! hpos
      linarith only [h, mul_pos (hr i) (mul_pos ht.1 hpos)]
  change G.ownPayoff p i a ≤ G.ownPayoff p i (p i)
  have h := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [c, zero_smul, add_zero, one_smul, add_sub_cancel] using h

/-- If the weighted payoff gradients are strictly monotone, the pure Nash equilibrium is
variationally stable.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Corollary 2.4. -/
theorem isVariationallyStable_of_strictlyMonotoneOn (hr : ∀ i, 0 < r i)
    (hv : ∀ i, Convex ℝ (G.actions i)) {σ : G.toStrategicGame.Profile}
    (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hd : ∀ i, DifferentiableAt ℝ (G.ownPayoff (G.profileEquiv σ).val i) (σ i).val)
    (hmono : StrictlyMonotoneOn G.feasible (G.weightedGradient r)) :
    IsVariationallyStable G.feasible (G.weightedGradient r) {(G.profileEquiv σ : PiLp 2 V)} :=
  (solvesVI_of_isNashEquilibrium hr hv hσ hd).isVariationallyStable hmono

end

end GameTheoryLib.ConstrainedGame

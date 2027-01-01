module

public import GameTheoryLib.Repeated.Discounted.Convexification
public import GameTheoryLib.Repeated.PublicMonitoring.Compact

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import GameTheoryLib.Repeated.Discounted.MixedMinmax
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-!
# Feasibility and decreasing iteration of the public operator

All publicly correlated equilibrium payoffs lie in the feasible hull.
Starting there, repeated decomposition gives decreasing outer bounds
whose intersection is the ordinary perfect public equilibrium payoff set.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame

variable {N Y Ω W : Type*} [Fintype N] [DecidableEq N] {G : PublicGame N Y}

open Set

variable (D : PublicGame N Y)

private theorem eval_vector (α : D.game.stage.mixedExtension.Profile) (γ : Y → N → ℝ) :
    D.eval α γ = (1 - D.game.discount) • D.game.stage.expectedPayoff α +
      D.game.discount • (fun i => (D.signalLaw α).iConvexComb fun y => γ y i) := rfl

variable [∀ j, Finite (D.game.stage.strategy j)]

/-- Decomposition on feasible promises preserves feasibility. -/
theorem B_feasiblePayoffs_subset :
    D.B D.game.stage.feasiblePayoffs ⊆ D.game.stage.feasiblePayoffs := by
  rintro _ ⟨α, γ, hγ, he⟩
  rw [← ((D.enforces_iff _ _ _).mp he).1, D.eval_vector]
  have hc : Convex ℝ D.game.stage.feasiblePayoffs := convex_convexHull _ _
  have hm := average_mem_convexHull (D.signalLaw α) hγ
  rw [hc.convexHull_eq] at hm
  exact hc (D.game.stage.expectedPayoff_mem_feasiblePayoffs α) hm
    (sub_nonneg.mpr D.game.discount_lt_one.le) D.game.discount_nonneg (sub_add_cancel _ _)

variable [Finite Y]

/-- Every public equilibrium payoff, even with public lotteries, is feasible.
A separating functional at its maximum cannot improve on its stage maximum. -/
theorem correlatedPayoffs_subset_feasiblePayoffs :
    D.correlatedPayoffs ⊆ D.game.stage.feasiblePayoffs := by
  intro v hv
  by_contra hn
  have hc : Convex ℝ D.game.stage.feasiblePayoffs := convex_convexHull _ _
  have hk : IsCompact D.game.stage.feasiblePayoffs :=
    isCompact_convexHull (finite_range _).isCompact
  obtain ⟨f, r, hr, hfv⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hn
  obtain ⟨w, hw, hmax⟩ := D.isCompact_correlatedPayoffs.exists_isMaxOn
    ⟨v, hv⟩ f.continuous.continuousOn
  have hs : D.B D.correlatedPayoffs ⊆
      {z | f z ≤ (1 - D.game.discount) * r + D.game.discount * f w} := by
    rintro z ⟨α, γ, hγ, he⟩
    change f z ≤ _
    rw [← ((D.enforces_iff _ _ _).mp he).1, D.eval_vector, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    have hm := average_mem_convexHull (D.signalLaw α) hγ
    rw [D.convex_correlatedPayoffs.convexHull_eq] at hm
    exact add_le_add (mul_le_mul_of_nonneg_left
      (hr _ (D.game.stage.expectedPayoff_mem_feasiblePayoffs α)).le
      (sub_nonneg.mpr D.game.discount_lt_one.le))
      (mul_le_mul_of_nonneg_left (hmax hm) D.game.discount_nonneg)
  have he : f w ≤ (1 - D.game.discount) * r + D.game.discount * f w :=
    convexHull_min hs (convex_halfSpace_le f.isLinear _) (D.correlatedPayoffs_eq.subset hw)
  linarith only [he, mul_pos (sub_pos.mpr D.game.discount_lt_one)
    (sub_pos.mpr (hfv.trans_le (hmax hv)))]

omit [Finite Y] in
/-- The successive outer approximations decrease from the feasible hull. -/
theorem antitone_iterate_B : Antitone fun n : ℕ => D.B^[n] D.game.stage.feasiblePayoffs := by
  apply antitone_nat_of_succ_le
  intro n
  rw [Function.iterate_succ_apply]
  exact (D.monotone_B.iterate n) D.B_feasiblePayoffs_subset

/-- Decreasing iteration from the feasible hull computes exactly the PPE payoff set.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 7.3.3. -/
theorem iInter_iterate_B :
    (⋂ n : ℕ, D.B^[n] D.game.stage.feasiblePayoffs) = D.ppePayoffs := by
  let K (n : ℕ) := D.B^[n] D.game.stage.feasiblePayoffs
  have hf : IsCompact D.game.stage.feasiblePayoffs :=
    isCompact_convexHull (finite_range _).isCompact
  have hc (n) : IsCompact (K n) := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      rw [show K (n + 1) = D.B (K n) from Function.iterate_succ_apply' _ _ _]
      exact D.isCompact_B ih
  have hs : (⋂ n, K n) ⊆ D.B (⋂ n, K n) := by
    rw [D.B_iInter hc D.antitone_iterate_B]
    refine subset_iInter fun n => ?_
    rw [← show K (n + 1) = D.B (K n) from Function.iterate_succ_apply' _ _ _]
    exact iInter_subset K _
  have hb (i : N) : ∃ M, ∀ v ∈ ⋂ n, K n, |v i| ≤ M := by
    obtain ⟨M, hM⟩ := (hf.image (continuous_apply i).abs).bddAbove
    exact ⟨M, fun v hv => hM ⟨v, mem_iInter.mp hv 0, rfl⟩⟩
  refine Subset.antisymm (hs.trans (D.selfGeneration_B hb hs)) (subset_iInter fun n => ?_)
  induction n with
  | zero =>
    exact (D.payoffs_subset_correlatedPayoffs Unit).trans D.correlatedPayoffs_subset_feasiblePayoffs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact D.ppePayoffs_eq.subset.trans (D.monotone_B ih)

end

end GameTheoryLib.PublicGame

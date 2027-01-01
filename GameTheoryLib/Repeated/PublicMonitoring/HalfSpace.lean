module

public import GameTheoryLib.Repeated.Discounted.MixedMinmax
public import GameTheoryLib.Repeated.PublicMonitoring.Compact
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Half-space bounds for perfect public equilibrium

A transfer is the discounted change in the promise, in units of current
payoff. Its incentive constraints are independent of the discount. The
maximal score takes a supremum over all prescriptions, including mixtures.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame Set

variable {N Y : Type*} [Fintype N] [DecidableEq N] (D : PublicGame N Y)
  {α : D.game.stage.mixedExtension.Profile} {x γ : Y → N → ℝ} {v l : N → ℝ}

/-- The transfer delivers the payoff and deters every pure deviation.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (8.1.2)–(8.1.3). -/
structure EnforcesTransfer (α : D.game.stage.mixedExtension.Profile) (x : Y → N → ℝ)
    (v : N → ℝ) : Prop where
  /-- The expected transfer is added to the prescribed stage payoff. -/
  delivery : ∀ i, D.game.stage.expectedPayoff α i +
    (D.signalLaw α).iConvexComb (fun y => x y i) = v i
  /-- Each unilateral deviation also changes the law of the transfer. -/
  incentive : ∀ i a, D.game.stage.expectedPayoff (deviate α i (.single a)) i +
    (D.signalLaw (deviate α i (.single a))).iConvexComb (fun y => x y i) ≤ v i

/-- A payoff can be enforced with all transfers in the lower half-space.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §8.1. -/
@[expose] def scorable (l : N → ℝ) : Set (N → ℝ) :=
  {v | ∃ α x, D.EnforcesTransfer α x v ∧ ∀ y, l ⬝ᵥ x y ≤ 0}

/-- The supremal score, with value negative infinity for an empty program.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §8.1. -/
@[expose] noncomputable def maxScore (l : N → ℝ) : EReal :=
  ⨆ v ∈ D.scorable l, ((l ⬝ᵥ v : ℝ) : EReal)

/-- The intersection of maximal half-spaces, denoted by `M`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 8.1.1. -/
@[expose] def boundingSet : Set (N → ℝ) :=
  {v | ∀ l, ((l ⬝ᵥ v : ℝ) : EReal) ≤ D.maxScore l}

/-- Discounted and normalized returns have the same ordering relative to
the delivered payoff whenever the changes in promises have the given scale. -/
theorem enforces_iff_transfer
    (h : ∀ y, D.game.discount • (γ y - v) = (1 - D.game.discount) • x y) :
    D.Enforces α γ v ↔ D.EnforcesTransfer α x v := by
  have he (β : D.game.stage.mixedExtension.Profile) (i : N) :
      D.eval β γ i - v i = (1 - D.game.discount) *
        (D.game.stage.expectedPayoff β i + (D.signalLaw β).iConvexComb (fun y => x y i) - v i) := by
    have H := congrArg (fun f => (D.signalLaw β).iConvexComb f)
      (show (fun y => D.game.discount * (γ y i - v i)) =
        fun y => (1 - D.game.discount) * x y i from funext fun y => congrFun (h y) i)
    simp only [iConvexComb_const_mul, iConvexComb_sub, iConvexComb_const] at H
    unfold eval
    linear_combination H
  have hp := sub_pos.mpr D.game.discount_lt_one
  rw [enforces_iff, funext_iff]
  have hle (z : ℝ) : (1 - D.game.discount) * z ≤ 0 ↔ z ≤ 0 := by
    simpa using (mul_le_mul_iff_right₀ hp (b := z) (c := 0))
  simp_rw [← sub_eq_zero (a := D.eval _ _ _), he, mul_eq_zero, hp.ne', false_or, sub_eq_zero,
    ← sub_nonpos (a := D.eval _ _ _), he, hle, sub_nonpos]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.delivery, h.incentive⟩⟩

variable {D}

/-- Translate a transfer by a signal-independent vector to deliver any target. -/
theorem EnforcesTransfer.translate (h : D.EnforcesTransfer α x v) (w : N → ℝ) :
    D.EnforcesTransfer α (fun y => x y + (w - v)) w := by
  constructor
  · intro i
    simp only [Pi.add_apply, Pi.sub_apply, iConvexComb_add_const]
    linarith only [h.delivery i]
  · intro i a
    simp only [Pi.add_apply, Pi.sub_apply, iConvexComb_add_const]
    linarith only [h.incentive i a]

/-- At positive discount every enforcing transfer gives actual promises. -/
theorem EnforcesTransfer.enforces (h : D.EnforcesTransfer α x v) (hd : 0 < D.game.discount) :
    D.Enforces α (fun y => v + ((1 - D.game.discount) / D.game.discount) • x y) v := by
  refine (D.enforces_iff_transfer ?_).mpr h
  intro y
  rw [add_sub_cancel_left, smul_smul, mul_div_cancel₀ _ hd.ne']

variable (D)

/-- Decomposition on a supporting half-space gives a score even at discount zero. -/
theorem scorable_of_mem_B (h : v ∈ D.B {w | l ⬝ᵥ w ≤ l ⬝ᵥ v}) : v ∈ D.scorable l := by
  obtain ⟨α, γ, hγ, he⟩ := h
  have hp := sub_pos.mpr D.game.discount_lt_one
  refine ⟨α, fun y => (D.game.discount / (1 - D.game.discount)) • (γ y - v),
    (D.enforces_iff_transfer ?_).mp he, fun y => ?_⟩
  · intro y
    rw [smul_smul, mul_div_cancel₀ _ hp.ne']
  · rw [dotProduct_smul, smul_eq_mul, dotProduct_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg D.game.discount_nonneg hp.le)
      (sub_nonpos.mpr (hγ y))

/-- The normalized half-space test is exact at every positive discount.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 8.1.1. -/
theorem mem_B_halfSpace_iff (hd : 0 < D.game.discount) :
    v ∈ D.B {w | l ⬝ᵥ w ≤ l ⬝ᵥ v} ↔ v ∈ D.scorable l := by
  refine ⟨D.scorable_of_mem_B, ?_⟩
  rintro ⟨α, x, he, hx⟩
  refine ⟨α, _, fun y => ?_, he.enforces hd⟩
  simp only [mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul, add_le_iff_nonpos_right]
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (sub_nonneg.mpr D.game.discount_lt_one.le) hd.le) (hx y)

/-- Any attainable score is a lower bound for the supremum. -/
theorem le_maxScore (h : v ∈ D.scorable l) : ((l ⬝ᵥ v : ℝ) : EReal) ≤ D.maxScore l :=
  le_iSup_of_le v (le_iSup_of_le h le_rfl)

/-- To bound the supremum it suffices to bound each enforcing transfer. -/
theorem maxScore_le_iff {b : ℝ} :
    D.maxScore l ≤ b ↔ ∀ v ∈ D.scorable l, l ⬝ᵥ v ≤ b := by
  simp only [maxScore, iSup_le_iff, EReal.coe_le_coe_iff]

/-- Test membership using only real upper bounds on attainable scores. -/
theorem mem_boundingSet_iff : v ∈ D.boundingSet ↔
    ∀ l b, (∀ w ∈ D.scorable l, l ⬝ᵥ w ≤ b) → l ⬝ᵥ v ≤ b := by
  constructor
  · intro h l b hb
    exact EReal.coe_le_coe_iff.mp ((h l).trans (D.maxScore_le_iff.mpr hb))
  · intro h l
    by_contra! hlt
    obtain ⟨b, hb, hv⟩ := EReal.exists_between_coe_real hlt
    exact (EReal.coe_lt_coe_iff.mp hv).not_ge (h l b (D.maxScore_le_iff.mp hb.le))

private theorem boundingSet_eq :
    D.boundingSet = ⋂ l, ⋂ b, ⋂ (_ : ∀ w ∈ D.scorable l, l ⬝ᵥ w ≤ b), {v | l ⬝ᵥ v ≤ b} := by
  ext
  simp only [mem_boundingSet_iff, mem_iInter, mem_ofPred_eq]

/-- The score bounds are closed even if their suprema are not attained. -/
theorem isClosed_boundingSet : IsClosed D.boundingSet := by
  rw [D.boundingSet_eq]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.dotProduct continuous_id) continuous_const

/-- The bounding set is convex at every monitoring structure. -/
theorem convex_boundingSet : Convex ℝ D.boundingSet := by
  rw [D.boundingSet_eq]
  exact convex_iInter fun l => convex_iInter fun b => convex_iInter fun _ =>
    convex_halfSpace_le (dotProductEquiv ℝ N l).isLinear b

variable {D}

/-- The score splits into its stage part and the expected directional transfer. -/
theorem EnforcesTransfer.score (h : D.EnforcesTransfer α x v) (l : N → ℝ) :
    l ⬝ᵥ v = l ⬝ᵥ D.game.stage.expectedPayoff α +
      (D.signalLaw α).iConvexComb (fun y => l ⬝ᵥ x y) := by
  simp only [dotProduct, iConvexComb_finsetSum, iConvexComb_const_mul, ← Finset.sum_add_distrib,
    ← mul_add, h.delivery]

/-- Average the directional stage payoff and transfer over the realized
pure profiles. This permits pointwise score bounds on the support. -/
theorem EnforcesTransfer.score_eq_average (h : D.EnforcesTransfer α x v) (l : N → ℝ) :
    l ⬝ᵥ v = (independentProduct α).iConvexComb (fun a =>
      l ⬝ᵥ D.game.stage.payoff a + (D.signal a).iConvexComb (fun y => l ⬝ᵥ x y)) := by
  rw [h.score l, iConvexComb_add, signalLaw, ← iConvexComb_assoc]
  simp only [dotProduct, iConvexComb_finsetSum, iConvexComb_const_mul,
    iConvexComb_independentProduct, expectedPayoff]

/-- Every score is bounded by the stage payoff in the same direction.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 8.1.1. -/
theorem EnforcesTransfer.score_le (h : D.EnforcesTransfer α x v) (hx : ∀ y, l ⬝ᵥ x y ≤ 0) :
    l ⬝ᵥ v ≤ l ⬝ᵥ D.game.stage.expectedPayoff α := by
  rw [h.score l, add_le_iff_nonpos_right]
  exact (iConvexComb_mono (g := fun _ => 0) fun y _ => hx y).trans_eq (iConvexComb_const _ _)

variable (D) [∀ j, Finite (D.game.stage.strategy j)]

/-- Separation by a linear functional excludes every infeasible payoff. -/
theorem boundingSet_subset_feasiblePayoffs : D.boundingSet ⊆ D.game.stage.feasiblePayoffs := by
  intro v hv
  by_contra hn
  have hc : Convex ℝ D.game.stage.feasiblePayoffs := convex_convexHull _ _
  have hk : IsCompact D.game.stage.feasiblePayoffs :=
    isCompact_convexHull (finite_range _).isCompact
  obtain ⟨f, r, hr, hfv⟩ := geometric_hahn_banach_closed_point hc hk.isClosed hn
  obtain ⟨l, hl⟩ := (dotProductEquiv ℝ N).surjective f.toLinearMap
  have he (z) : l ⬝ᵥ z = f z := LinearMap.congr_fun hl z
  apply hfv.not_ge
  rw [← he]
  apply D.mem_boundingSet_iff.mp hv
  rintro w ⟨α, x, h, hx⟩
  exact (h.score_le hx).trans ((he _).trans_le
    (hr _ (D.game.stage.expectedPayoff_mem_feasiblePayoffs α)).le)

/-- Negative coordinate tests give the independent mixed minmax lower bounds.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 8.1.2. -/
theorem mixedMinmax_le_of_mem_boundingSet (hv : v ∈ D.boundingSet) (i : N) :
    D.game.stage.mixedMinmax i ≤ v i := by
  have h := D.mem_boundingSet_iff.mp hv (-Pi.single i 1) (-D.game.stage.mixedMinmax i)
  simp only [neg_dotProduct, single_dotProduct, one_mul, neg_le_neg_iff] at h
  apply h
  rintro w ⟨α, x, he, hx⟩
  simp only [neg_dotProduct, single_dotProduct, one_mul, neg_nonpos] at hx
  apply D.game.stage.mixedMinmax_le α
  intro a
  refine le_trans (le_add_of_nonneg_right ?_) (he.incentive i a)
  exact (iConvexComb_const _ (0 : ℝ)).symm.trans_le (iConvexComb_mono fun y _ => hx y)

/-- The score bounds imply feasibility and weak individual rationality.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 8.1.1. -/
theorem boundingSet_subset_weakMixedIR : D.boundingSet ⊆ D.game.stage.weakMixedIR :=
  fun _ hv => ⟨D.boundingSet_subset_feasiblePayoffs hv, D.mixedMinmax_le_of_mem_boundingSet hv⟩

/-- The bounding set is compact, including when it is empty. -/
theorem isCompact_boundingSet : IsCompact D.boundingSet :=
  (isCompact_convexHull (finite_range D.game.stage.payoff).isCompact).of_isClosed_subset
    D.isClosed_boundingSet D.boundingSet_subset_feasiblePayoffs

variable [Finite Y]

/-- Maximize the direction over decompositions before taking their convex
hull. This retains a single prescription and its signal promises.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 8.1.1. -/
theorem correlatedPayoffs_subset_boundingSet : D.correlatedPayoffs ⊆ D.boundingSet := by
  intro v hv l
  have hv' := D.correlatedPayoffs_eq.subset hv
  obtain ⟨w, hw, hmax⟩ := (D.isCompact_B D.isCompact_correlatedPayoffs).exists_isMaxOn
    (convexHull_nonempty_iff.mp ⟨v, hv'⟩)
    (show Continuous (fun z => l ⬝ᵥ z) from continuous_const.dotProduct continuous_id).continuousOn
  have hs : D.correlatedPayoffs ⊆ {z | l ⬝ᵥ z ≤ l ⬝ᵥ w} :=
    D.correlatedPayoffs_eq.subset.trans
      (convexHull_min (fun _ hz => hmax hz)
        (convex_halfSpace_le (dotProductEquiv ℝ N l).isLinear _))
  exact (EReal.coe_le_coe_iff.mpr (hs hv)).trans
    (D.le_maxScore (D.scorable_of_mem_B (D.monotone_B hs hw)))

/-- The same outer bound applies without public randomization. -/
theorem ppePayoffs_subset_boundingSet : D.ppePayoffs ⊆ D.boundingSet :=
  (D.payoffs_subset_correlatedPayoffs Unit).trans D.correlatedPayoffs_subset_boundingSet

end

end GameTheoryLib.PublicGame

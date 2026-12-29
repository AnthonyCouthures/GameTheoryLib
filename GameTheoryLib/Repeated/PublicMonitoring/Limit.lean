module

public import GameTheoryLib.Repeated.PublicMonitoring.HalfSpace
public import GameTheoryLib.Repeated.PublicMonitoring.Discount
public import GameTheoryLib.MathlibExtras.ConvexApproximation

import Mathlib.Tactic.Linarith

/-!
# The limit of public equilibrium payoff sets

A strict score at a supporting normal gives transfers pointing into a
Euclidean ball. Nearby targets use the same prescription at one common
discount. The resulting inner approximation needs no public lottery.
-/

namespace GameTheoryLib.PublicGame

public section

open Set Filter MathlibExtras Metric
open scoped Topology

variable {N Y : Type*} [Fintype N] [DecidableEq N] (D : PublicGame N Y)
  {w c : N → ℝ} {K : Set (N → ℝ)}

/-- Normalized incentives are independent of the discount. -/
@[simp]
theorem atDiscount_enforcesTransfer_iff {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d < 1)
    {α : D.game.stage.mixedExtension.Profile} {x : Y → N → ℝ} :
    (D.atDiscount d h₀ h₁).EnforcesTransfer α x w ↔ D.EnforcesTransfer α x w :=
  ⟨fun h => ⟨h.delivery, h.incentive⟩, fun h => ⟨h.delivery, h.incentive⟩⟩

/-- The set of attainable scores in a direction is independent of the discount. -/
@[simp]
theorem atDiscount_scorable {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d < 1) (l : N → ℝ) :
    (D.atDiscount d h₀ h₁).scorable l = D.scorable l := by
  simp only [scorable, atDiscount_enforcesTransfer_iff]

/-- All admissible discounts have the same bounding set. -/
@[simp]
theorem atDiscount_boundingSet {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d < 1) :
    (D.atDiscount d h₀ h₁).boundingSet = D.boundingSet := by
  simp only [boundingSet, maxScore, atDiscount_scorable]

/-- An interior point admits a strictly higher score in every nonzero
direction. A maximizing prescription need not exist. -/
theorem exists_higher_score (hw : w ∈ interior D.boundingSet) {l : N → ℝ} (hl : l ≠ 0) :
    ∃ v ∈ D.scorable l, l ⬝ᵥ w < l ⬝ᵥ v := by
  have ht : Tendsto (fun t : ℝ => w + t • l) (𝓝[>] 0) (𝓝 w) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => w + t • l) by
      fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0)
  obtain ⟨t, htw, ht0⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hw)).and
    self_mem_nhdsWithin).exists
  have hpos : 0 < l ⬝ᵥ l :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (l i))
      (Ne.symm (mt dotProduct_self_eq_zero.mp hl))
  by_contra! h
  have hle := D.mem_boundingSet_iff.mp htw l (l ⬝ᵥ w) h
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
  exact (lt_add_of_pos_right _ (mul_pos ht0 hpos)).not_ge hle

private theorem exists_inward_transfer (hw : w ∈ interior D.boundingSet) (c : N → ℝ) :
    ∃ α x v, D.EnforcesTransfer α x v ∧
      ∀ y, w ≠ c → (w - c) ⬝ᵥ (x y + (w - v)) < 0 := by
  by_cases he : w = c
  · have hn : (D.scorable 0).Nonempty := by
      by_contra h
      have hh := D.mem_boundingSet_iff.mp (interior_subset hw) 0 (-1)
        (fun v hv => (h ⟨v, hv⟩).elim)
      norm_num at hh
    obtain ⟨v, α, x, h, _⟩ := hn
    exact ⟨α, x, v, h, fun _ hne => (hne he).elim⟩
  obtain ⟨v, ⟨α, x, h, hx⟩, hlt⟩ := D.exists_higher_score hw (sub_ne_zero.mpr he)
  refine ⟨α, x, v, h, fun y _ => ?_⟩
  rw [dotProduct_add, dotProduct_sub]
  exact add_neg_of_nonpos_of_neg (hx y) (sub_neg.mpr hlt)

variable [Finite Y]

/-- Every positive-radius closed Euclidean ball in the interior of the
bounding set is locally self-generating. The neighborhood is uniform in
the discount near one and covers even signals off the equilibrium path.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 9.1.2. -/
theorem locallySelfGenerating_ball {r : ℝ} (hr : 0 < r)
    (hK : euclideanClosedBall c r ⊆ interior D.boundingSet) :
    D.LocallySelfGenerating (euclideanClosedBall c r) := by
  intro w hw
  obtain ⟨α, x, v, he, hin⟩ := D.exists_inward_transfer (hK hw) c
  have hu : ∀ᶠ p : (N → ℝ) × ℝ in 𝓝 (w, 0), ∀ y, p.1 ∈ euclideanClosedBall c r →
      0 ≤ p.2 → p.1 + p.2 • (x y + (p.1 - v)) ∈ euclideanClosedBall c r :=
    eventually_all.mpr fun y => eventually_mem_euclideanClosedBall hr
      (f := fun z => x y + (z - v)) (by fun_prop) (hin y)
  rw [nhds_prod_eq] at hu
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp hu
  obtain ⟨U, hU, ho, hwU⟩ := _root_.mem_nhds_iff.mp hP
  have ht : Tendsto (fun d : ℝ => (1 - d) / d) (𝓝[<] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun d : ℝ => (1 - d) / d) 1 := by fun_prop (disch := norm_num)
    simpa [ContinuousWithinAt] using hc.continuousWithinAt (s := Iio 1)
  obtain ⟨d, hd, h₀, h₁⟩ := ((ht.eventually hQ).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  refine ⟨d, h₀.le, h₁, U, ho, hwU, ?_⟩
  rintro z ⟨hz, hzK⟩
  let G := D.atDiscount d h₀.le h₁
  have h : G.EnforcesTransfer α x v := (D.atDiscount_enforcesTransfer_iff h₀.le h₁).mpr he
  refine ⟨α, _, fun y => ?_, (h.translate z).enforces h₀⟩
  exact hPQ (hU hz) hd y hzK (div_nonneg (sub_nonneg.mpr h₁.le) h₀.le)

variable [∀ j, Finite (D.game.stage.strategy j)]

/-- A single discount threshold suffices for every target in a compact
subset of the interior, without any convexity requirement on the subset.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §9.1. -/
theorem eventually_subset_ppePayoffs (hk : IsCompact K) (hi : K ⊆ interior D.boundingSet) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      K ⊆ (D.atDiscount d h₀ h₁).ppePayoffs := by
  choose r hr hs using fun w : K =>
    exists_euclideanClosedBall_subset (isOpen_interior.mem_nhds (hi w.property))
  let C (w : K) := euclideanClosedBall w.val (r w)
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover (fun w => interior (C w))
    (fun _ => isOpen_interior) (fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩,
      mem_interior_iff_mem_nhds.mpr (euclideanClosedBall_mem_nhds _ (hr _))⟩)
  have he : ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ w ∈ t, ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      C w ⊆ (D.atDiscount d h₀ h₁).ppePayoffs := by
    refine (eventually_all_finset t).mpr fun w _ => ?_
    filter_upwards [D.eventually_selfGeneration (isCompact_euclideanClosedBall _ _)
      (convex_euclideanClosedBall _ _) (D.locallySelfGenerating_ball (hr w) (hs w))]
      with d hd h₀ h₁
    exact (hd h₀ h₁).1.trans (hd h₀ h₁).2
  filter_upwards [he] with d hd h₀ h₁ z hz
  obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.mp (ht hz)
  exact hd w hw h₀ h₁ (interior_subset hzw)

/-- Every interior target is an ordinary PPE payoff for all sufficiently
patient players, independently of any rank condition.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 9.1.1. -/
theorem eventually_mem_ppePayoffs (hw : w ∈ interior D.boundingSet) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      w ∈ (D.atDiscount d h₀ h₁).ppePayoffs := by
  simpa only [singleton_subset_iff] using
    D.eventually_subset_ppePayoffs isCompact_singleton (singleton_subset_iff.mpr hw)

/-- Any nonempty lottery alphabet can implement deterministic public plans. -/
theorem ppePayoffs_subset_payoffs (Ω : Type*) [Finite Ω] [Nonempty Ω] :
    D.ppePayoffs ⊆ D.payoffs Ω := by
  have hs := D.ppePayoffs_eq.subset.trans (D.B_subset_generated Ω _)
  exact hs.trans (D.selfGeneration (D.payoffs_bounded Unit) hs)

variable (Ω : Type*) [Finite Ω] [Nonempty Ω]

/-- Hausdorff convergence for every fixed nonempty finite lottery alphabet,
including `Unit` and `Labels N`. The order filter on admissible discounts
approaches one from below.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 9.1.1. -/
theorem tendsto_hausdorffDist_boundingSet (hi : (interior D.boundingSet).Nonempty) :
    Tendsto (fun d : Ico (0 : ℝ) 1 =>
      hausdorffDist ((D.atDiscount d d.2.1 d.2.2).payoffs Ω) D.boundingSet) atTop (𝓝 0) := by
  refine tendsto_hausdorffDist_of_interior D.isCompact_boundingSet D.convex_boundingSet hi
    (.of_forall fun d => ?_) ?_
  · let G := D.atDiscount d d.2.1 d.2.2
    rw [← D.atDiscount_boundingSet d.2.1 d.2.2]
    exact (G.payoffs_subset_correlatedPayoffs Ω).trans G.correlatedPayoffs_subset_boundingSet
  intro C hc hs
  obtain ⟨b, hb, h⟩ := (nhdsLT_basis_of_exists_lt (exists_lt (1 : ℝ))).eventually_iff.mp
    (D.eventually_subset_ppePayoffs hc hs)
  obtain ⟨a, ha, ha'⟩ := exists_between (max_lt hb zero_lt_one)
  filter_upwards [eventually_ge_atTop (⟨a, (le_max_right _ _).trans ha.le, ha'⟩ :
    Ico (0 : ℝ) 1)] with d hd
  exact (h ⟨(le_max_left _ _).trans_lt (ha.trans_le hd), d.2.2⟩ d.2.1 d.2.2).trans
    ((D.atDiscount d d.2.1 d.2.2).ppePayoffs_subset_payoffs Ω)

end

end GameTheoryLib.PublicGame

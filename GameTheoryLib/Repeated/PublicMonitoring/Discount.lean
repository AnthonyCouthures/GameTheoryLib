module

public import GameTheoryLib.Repeated.PublicMonitoring.SelfGeneration

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Discount comparisons for public equilibrium

Moving continuation promises toward the current payoff preserves a
decomposition at higher discounts. A finite subcover turns local
self-generation of a compact convex set into a uniform conclusion.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame

variable {N Y Ω W : Type*} [Fintype N] [DecidableEq N] {G : PublicGame N Y}

open Set Filter
open scoped Topology

variable (D : PublicGame N Y) {d : ℝ} {K : Set (N → ℝ)}

/-- Change only the common discount. -/
abbrev atDiscount (d : ℝ) (h₀ : 0 ≤ d) (h₁ : d < 1) : PublicGame N Y :=
  ⟨D.game.stage.repeated d h₀ h₁, D.signal⟩

/-- Raising the discount preserves the prescription and its payoff when
promises may be moved along segments toward that payoff. Discount zero is
allowed at the starting point.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 7.3.4. -/
theorem enforce_higher_discount (hd : D.game.discount < d) (h₁ : d < 1)
    {α : D.game.stage.mixedExtension.Profile} {γ : Y → N → ℝ} {v : N → ℝ}
    (he : D.Enforces α γ v) (hv : v ∈ K) (hγ : ∀ y, γ y ∈ K) :
    ∃ f : Y → N → ℝ, (∀ y, f y ∈ convexHull ℝ K) ∧
      (D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁).Enforces α f v := by
  have hd0 := D.game.discount_nonneg.trans_lt hd
  have hδ := sub_pos.mpr D.game.discount_lt_one
  let a := (1 - d) / (1 - D.game.discount)
  let t := a * D.game.discount / d
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr h₁.le) hδ.le
  have hle : a ≤ 1 := (div_le_one hδ).mpr (sub_le_sub_left hd.le _)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg ha D.game.discount_nonneg) hd0.le
  have ht' : t ≤ 1 := (div_le_one hd0).mpr
    ((mul_le_of_le_one_left D.game.discount_nonneg hle).trans hd.le)
  let f (y : Y) := t • γ y + (1 - t) • v
  let D' := D.atDiscount d hd0.le h₁
  have hval (β : D.game.stage.mixedExtension.Profile) (i : N) :
      D'.eval β f i = a * D.eval β γ i + (1 - a) * v i := by
    change (1 - d) * D.game.stage.expectedPayoff β i +
      d * (D.signalLaw β).iConvexComb (fun y => f y i) = _
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, iConvexComb_add_const,
      iConvexComb_const_mul, eval]
    have h₁' : a * (1 - D.game.discount) = 1 - d := div_mul_cancel₀ _ hδ.ne'
    have h₂' : d * t = a * D.game.discount := mul_div_cancel₀ _ hd0.ne'
    linear_combination
      (v i - D.game.stage.expectedPayoff β i) * h₁' +
      ((D.signalLaw β).iConvexComb (fun y => γ y i) - v i) * h₂'
  refine ⟨f, fun y => (convex_convexHull ℝ K) (subset_convexHull ℝ K (hγ y))
    (subset_convexHull ℝ K hv) ht (sub_nonneg.mpr ht') (add_sub_cancel _ _), ?_⟩
  obtain ⟨heq, hi⟩ := (D.enforces_iff _ _ _).mp he
  refine (D'.enforces_iff _ _ _).mpr ⟨?_, ?_⟩
  · funext i
    rw [hval, heq]
    ring
  · intro i x
    rw [hval]
    linarith only [mul_le_mul_of_nonneg_left (hi i x) ha]

/-- Every point of a convex menu decomposable at one discount remains
decomposable on that menu at each higher discount. -/
theorem mem_B_higher_discount (hd : D.game.discount < d) (h₁ : d < 1)
    (hc : Convex ℝ K) {v : N → ℝ} (hv : v ∈ K) (h : v ∈ D.B K) :
    v ∈ (D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁).B K := by
  obtain ⟨α, γ, hγ, he⟩ := h
  obtain ⟨f, hf, he'⟩ := D.enforce_higher_discount hd h₁ he hv hγ
  rw [hc.convexHull_eq] at hf
  exact ⟨α, f, hf, he'⟩

variable [Finite Y] [∀ j, Finite (D.game.stage.strategy j)]

/-- A convex bounded self-generating set remains sustainable at all higher discounts.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Corollary 7.3.2. -/
theorem subset_ppePayoffs_higher_discount (hd : D.game.discount < d) (h₁ : d < 1)
    (hc : Convex ℝ K) (hb : ∀ i, ∃ M, ∀ v ∈ K, |v i| ≤ M) (h : K ⊆ D.B K) :
    K ⊆ (D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁).ppePayoffs := by
  let D' := D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁
  have hs : K ⊆ D'.B K := fun _ hv => D.mem_B_higher_discount hd h₁ hc hv (h hv)
  exact hs.trans (D'.selfGeneration_B hb hs)

/-- When the ordinary PPE payoff set is convex, it also increases with patience. -/
theorem ppePayoffs_higher_discount (hd : D.game.discount < d) (h₁ : d < 1)
    (hc : Convex ℝ D.ppePayoffs) :
    D.ppePayoffs ⊆ (D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁).ppePayoffs :=
  D.subset_ppePayoffs_higher_discount hd h₁ hc (D.payoffs_bounded Unit) D.ppePayoffs_eq.subset

/-- Correlated PPE payoffs are monotone in the discount. -/
theorem correlatedPayoffs_higher_discount (hd : D.game.discount < d) (h₁ : d < 1) :
    D.correlatedPayoffs ⊆
      (D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁).correlatedPayoffs := by
  let D' := D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁
  have hs : D.correlatedPayoffs ⊆ convexHull ℝ (D'.B D.correlatedPayoffs) := by
    refine D.correlatedPayoffs_eq.subset.trans (convexHull_mono fun v hv => ?_)
    exact D.mem_B_higher_discount hd h₁ D.convex_correlatedPayoffs
      (D.correlatedPayoffs_eq.symm.subset (subset_convexHull _ _ hv)) hv
  exact hs.trans (D'.selfGeneration_convexHull (D.payoffs_bounded _) hs)

/-- Each point has a neighborhood decomposable at one common local discount.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 7.3.5. -/
@[expose] def LocallySelfGenerating (K : Set (N → ℝ)) : Prop :=
  ∀ v ∈ K, ∃ (d : ℝ) (h₀ : 0 ≤ d) (h₁ : d < 1) (U : Set (N → ℝ)),
    IsOpen U ∧ v ∈ U ∧ U ∩ K ⊆ (D.atDiscount d h₀ h₁).B K

/-- A finite subcover turns local decompositions into one uniform patient-player result.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Corollary 7.3.3. -/
theorem eventually_selfGeneration (hk : IsCompact K) (hc : Convex ℝ K)
    (hl : D.LocallySelfGenerating K) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      K ⊆ (D.atDiscount d h₀ h₁).B K ∧
        (D.atDiscount d h₀ h₁).B K ⊆ (D.atDiscount d h₀ h₁).ppePayoffs := by
  choose δ hδ hδ' U ho hv hs using fun v : K => hl v v.property
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover U ho
    (fun v h => mem_iUnion.mpr ⟨⟨v, h⟩, hv _⟩)
  have he : ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ v ∈ t, δ v < d :=
    (eventually_all_finset t).mpr fun v _ =>
      (lt_mem_nhds (hδ' v)).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with d hd h₀ h₁
  have H : K ⊆ (D.atDiscount d h₀ h₁).B K := by
    intro w hw
    obtain ⟨v, hv, hu⟩ := mem_iUnion₂.mp (ht hw)
    exact (D.atDiscount (δ v) (hδ v) (hδ' v)).mem_B_higher_discount
      (hd v hv) h₁ hc hw (hs v ⟨hu, hw⟩)
  refine ⟨H, (D.atDiscount d h₀ h₁).selfGeneration_B ?_ H⟩
  intro i
  obtain ⟨M, hM⟩ := (hk.image (continuous_apply i).abs).bddAbove
  exact ⟨M, fun v h => hM ⟨v, h, rfl⟩⟩

end

end GameTheoryLib.PublicGame

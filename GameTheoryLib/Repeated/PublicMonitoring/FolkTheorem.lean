module

public import GameTheoryLib.Repeated.PublicMonitoring.Limit
public import GameTheoryLib.Repeated.PublicMonitoring.Rank
public import Mathlib.Analysis.Convex.Extreme

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The public monitoring folk theorem

Pairwise rank at the extreme feasible payoffs covers noncoordinate
directions and positive coordinates. Only the negative coordinates
require a further hypothesis. Stage Nash and independent mixed minmax
threats give two versions of the theorem.
-/

namespace GameTheoryLib.PublicGame

public section

open Set Filter Metric MathlibExtras StrategicGame
open scoped Topology

variable {N Y : Type*} [Fintype N] [DecidableEq N] (D : PublicGame N Y)
  {v : N → ℝ} {α : D.game.stage.mixedExtension.Profile}

/-- Each extreme feasible payoff has at least one prescription of pairwise
full rank. Other prescriptions with the same payoff need not have full rank.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Corollary 9.2.1. -/
@[expose] def FullRankAtExtremes : Prop :=
  ∀ w ∈ D.game.stage.feasiblePayoffs.extremePoints ℝ,
    ∃ α, D.game.stage.expectedPayoff α = w ∧ ∀ i j, i ≠ j → D.PairwiseFullRank α i j

/-- Each player has an independent minmax profile at which every opponent
has individual full rank. A strategy of the mixed extension is a distribution,
so the target may mix among best replies.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 9.2.1. -/
@[expose] def FullRankAtMinmax : Prop :=
  ∀ i, ∃ α, D.game.stage.mixedExtension.IsPureMinmax i α ∧
    ∀ j, j ≠ i → D.IndividualFullRank α j

/-- It suffices to check pure action profiles yielding extreme payoffs. -/
theorem fullRankAtExtremes_of_pure
    (h : ∀ a, D.game.stage.payoff a ∈ D.game.stage.feasiblePayoffs.extremePoints ℝ →
      ∀ i j, i ≠ j → D.PairwiseFullRank (fun k => .single (a k)) i j) :
    D.FullRankAtExtremes := by
  intro w hw
  obtain ⟨a, rfl⟩ := extremePoints_convexHull_subset hw
  exact ⟨_, funext (D.game.stage.expectedPayoff_single a), h a hw⟩

variable [∀ j, Finite (D.game.stage.strategy j)]

private theorem exists_maximizing_profile (h : D.FullRankAtExtremes)
    (hv : v ∈ D.game.stage.feasiblePayoffs) (l : N → ℝ) :
    ∃ α, (∀ i j, i ≠ j → D.PairwiseFullRank α i j) ∧
      ∀ z ∈ D.game.stage.feasiblePayoffs, l ⬝ᵥ z ≤ l ⬝ᵥ D.game.stage.expectedPayoff α := by
  let F := D.game.stage.feasiblePayoffs
  have hk : IsCompact F := isCompact_convexHull (finite_range _).isCompact
  let f := (dotProductEquiv ℝ N l).toContinuousLinearMap
  have he : IsExposed ℝ F {w ∈ F | ∀ z ∈ F, f z ≤ f w} := fun _ => ⟨f, rfl⟩
  obtain ⟨z, hz, hm⟩ := hk.exists_isMaxOn ⟨v, hv⟩ f.continuous.continuousOn
  obtain ⟨w, hw⟩ := (he.isCompact hk).extremePoints_nonempty ⟨z, hz, hm⟩
  obtain ⟨α, ha, hr⟩ := h w (he.isExtreme.extremePoints_subset_extremePoints hw)
  exact ⟨α, hr, by rw [ha]; exact hw.1.2⟩

variable [Nontrivial N] [Finite Y]

/-- Pairwise full rank at the extremes leaves only the negative coordinate
tests. Each player needs just one threat in direction `-eᵢ`. -/
theorem mem_boundingSet_of_threats (hr : D.FullRankAtExtremes)
    (hv : v ∈ D.game.stage.feasiblePayoffs)
    (ht : ∀ i, ∃ α, D.game.stage.expectedPayoff α i ≤ v i ∧
      D.OrthogonallyEnforceable α (-Pi.single i 1)) :
    v ∈ D.boundingSet := by
  apply D.mem_boundingSet_iff.mpr
  intro l b hb
  obtain ⟨α, hα, hm⟩ := D.exists_maximizing_profile hr hv l
  obtain ⟨x, hx⟩ := D.exists_enforcesTransfer_of_individualFullRank
    (individualFullRank_of_pairwise hα) (D.game.stage.expectedPayoff α)
  by_cases hn : ∃ i, l i ≠ 0
  · obtain ⟨i, hi⟩ := hn
    by_cases hj : ∃ j, i ≠ j ∧ l j ≠ 0
    · obtain ⟨j, hij, hj⟩ := hj
      exact (hm v hv).trans (hb _ ((hα i j hij).orthogonallyEnforceable hi hj hx).mem_scorable)
    have hl : l = Pi.single i (l i) := by
      funext j
      by_cases he : j = i
      · simp [he]
      · rw [Pi.single_eq_of_ne he]
        exact by_contra fun h => hj ⟨j, Ne.symm he, h⟩
    rw [hl] at hb hm ⊢
    rcases lt_or_gt_of_ne hi with hneg | hpos
    · obtain ⟨β, hβ, he⟩ := ht i
      have he' : D.OrthogonallyEnforceable β (Pi.single i (l i)) := by
        simpa only [smul_neg, neg_smul, neg_neg, ← Pi.single_smul', smul_eq_mul, mul_one]
          using he.smul (-l i)
      refine le_trans ?_ (hb _ he'.mem_scorable)
      rw [single_dotProduct, single_dotProduct]
      exact mul_le_mul_of_nonpos_left hβ hneg.le
    · refine (hm v hv).trans (hb _ ((hx.orthogonallyEnforceable_single_iff i hi).mpr
        (fun a => ?_)).mem_scorable)
      have hd := hm _ (D.game.stage.expectedPayoff_mem_feasiblePayoffs (deviate α i (.single a)))
      rwa [single_dotProduct, single_dotProduct, mul_le_mul_iff_right₀ hpos] at hd
  · have hl : l = 0 := funext fun i => by_contra fun hi => hn ⟨i, hi⟩
    exact (hm v hv).trans (hb _ ⟨α, x, hx, fun y => by simp [hl]⟩)

/-- The Nash-threat folk theorem. All targets interior to the feasible
region weakly dominating the stage equilibrium are eventually sustainable.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 9.2.1 (1). -/
theorem publicFolk_of_nash (hr : D.FullRankAtExtremes)
    (hn : D.game.stage.mixedExtension.IsNashEquilibrium α)
    (hv : v ∈ interior {w ∈ D.game.stage.feasiblePayoffs | D.game.stage.expectedPayoff α ≤ w}) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      v ∈ (D.atDiscount d h₀ h₁).ppePayoffs := by
  refine D.eventually_mem_ppePayoffs (interior_mono ?_ hv)
  exact fun _ hw => D.mem_boundingSet_of_threats hr hw.1 fun i =>
    ⟨α, hw.2 i, D.orthogonallyEnforceable_of_nash hn _⟩

/-- With full rank at extremes and minmax threats, the bounding set is
exactly the feasible, weakly individually rational region. No interior
assumption is needed for this identity.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 9.2.1 (2). -/
theorem boundingSet_eq_weakMixedIR (hr : D.FullRankAtExtremes) (hm : D.FullRankAtMinmax) :
    D.boundingSet = D.game.stage.weakMixedIR := by
  refine Subset.antisymm D.boundingSet_subset_weakMixedIR fun w hw =>
    D.mem_boundingSet_of_threats hr hw.1 fun i => ?_
  obtain ⟨α, ha, hα⟩ := hm i
  obtain ⟨he, hb⟩ := (D.game.stage.isPureMinmax_mixedExtension_iff i α).mp ha
  refine ⟨α, he.trans_le (hw.2 i), ?_⟩
  rw [← Pi.single_neg]
  exact D.orthogonallyEnforceable_single_of_individualFullRank i _
    (fun a => (hb a).trans_eq he.symm) hα

/-- The imperfect public monitoring folk theorem. Every interior target is
an ordinary PPE payoff for all sufficiently high discounts.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 9.2.1 (2). -/
theorem publicFolk (hr : D.FullRankAtExtremes) (hm : D.FullRankAtMinmax)
    (hv : v ∈ interior D.game.stage.weakMixedIR) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      v ∈ (D.atDiscount d h₀ h₁).ppePayoffs := by
  rw [← D.boundingSet_eq_weakMixedIR hr hm] at hv
  exact D.eventually_mem_ppePayoffs hv

/-- The full-rank limit with any finite nonempty lottery alphabet. Nonempty
interior of the weakly individually rational region is required here.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §§9.1–9.2. -/
theorem tendsto_hausdorffDist_weakMixedIR (Ω : Type*) [Finite Ω] [Nonempty Ω]
    (hr : D.FullRankAtExtremes) (hm : D.FullRankAtMinmax)
    (hi : (interior D.game.stage.weakMixedIR).Nonempty) :
    Tendsto (fun d : Ico (0 : ℝ) 1 =>
      hausdorffDist ((D.atDiscount d d.2.1 d.2.2).payoffs Ω) D.game.stage.weakMixedIR)
      atTop (𝓝 0) := by
  rw [← D.boundingSet_eq_weakMixedIR hr hm] at hi ⊢
  exact D.tendsto_hausdorffDist_boundingSet Ω hi

end

end GameTheoryLib.PublicGame

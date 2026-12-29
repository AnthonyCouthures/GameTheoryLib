module

public import GameTheoryLib.Repeated.Discounted.Automaton
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Self-generation and compactness of pure equilibrium payoffs

Any bounded, self-generating set can serve as the states of an automaton.
For compact actions and continuous payoffs even the closure of the equilibrium
payoffs generates itself. We need only compactness of actions and payoff vectors.
-/

namespace GameTheoryLib

public section

open MathlibExtras Set

variable {N : Type*}

/-- Compact actions and continuous payoffs provide all needed stage bounds. -/
theorem StrategicGame.boundedPayoff_of_continuous (S : StrategicGame N ℝ)
    [∀ i, TopologicalSpace (S.strategy i)] [∀ i, CompactSpace (S.strategy i)]
    (hc : Continuous S.payoff) (i : N) : S.BoundedPayoff i := by
  obtain ⟨M, hM⟩ := (isCompact_range ((continuous_apply i).comp hc).abs).bddAbove
  exact ⟨M, fun a => hM ⟨a, rfl⟩⟩

namespace RepeatedGame

variable (G : RepeatedGame N)

/-- Use the designated response if exactly one player changes action.
Stay on the schedule for no change or simultaneous changes. -/
@[expose] noncomputable def respond {W : Type*} (a b : G.stage.Profile) (w : W) (p : N → W) :
    W := by
  classical
  exact if h : ∃! i, b i ≠ a i then p h.exists.choose else w

@[simp]
theorem respond_self {W : Type*} (a : G.stage.Profile) (w : W) (p : N → W) :
    G.respond a a w p = w := by simp [respond]

variable [DecidableEq N]

/-- A genuine unilateral change selects exactly the changing player's response. -/
theorem respond_deviate {W : Type*} (a : G.stage.Profile) (w : W) (p : N → W)
    {i : N} {x : G.stage.strategy i} (hx : x ≠ a i) :
    G.respond a (StrategicGame.deviate a i x) w p = p i := by
  have hi : StrategicGame.deviate a i x i ≠ a i := by simpa
  have h : ∃! j, StrategicGame.deviate a i x j ≠ a j := by
    refine ⟨i, hi, fun j hj => ?_⟩
    exact of_not_not fun hji => hj (Function.update_of_ne hji _ _)
  rw [respond, dite_eq_left h, h.unique h.exists.choose_spec hi]

/-- Payoff vectors realized by pure subgame-perfect profiles. -/
@[expose] def spePayoffs : Set (N → ℝ) :=
  {v | ∃ σ, G.IsSubgamePerfect σ ∧ G.payoffAt G.discount σ = v}

/-- A one-period prescription and promises in `W` deliver `v` and deter every deviation.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definitions 2.5.1–2. -/
@[expose] def Decomposable (W : Set (N → ℝ)) (v : N → ℝ) : Prop :=
  ∃ (a : G.stage.Profile) (γ : G.stage.Profile → W),
    (∀ i, (1 - G.discount) * G.stage.payoff a i + G.discount * (γ a).val i = v i) ∧
    ∀ i (x : G.stage.strategy i), let b := StrategicGame.deviate a i x
      (1 - G.discount) * G.stage.payoff b i + G.discount * (γ b).val i ≤ v i

/-- Decompose a perfect profile into its first move and credible continuation promises. -/
theorem decomposable_of_mem_spePayoffs (hb : ∀ i, G.BoundedPayoff i)
    {v : N → ℝ} (hv : v ∈ G.spePayoffs) : G.Decomposable G.spePayoffs v := by
  obtain ⟨σ, hσ, rfl⟩ := hv
  refine ⟨G.outcome σ 0, fun a => ⟨_, G.after σ a, hσ.after a, rfl⟩,
    fun i => (G.payoffAt_eq G.discount_nonneg G.discount_lt_one (hb i) σ).symm, ?_⟩
  intro i x
  have h := (G.isSubgamePerfect_iff_noOneShotGain hb σ).mp hσ i 0 Fin.elim0 x
  simp only [continuation_snoc, continuation_empty] at h
  exact h

/-- A bounded set of promises that decomposes on itself consists of pure SPE payoffs.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 2.5.1. -/
theorem selfGeneration (hb : ∀ i, G.BoundedPayoff i) {W : Set (N → ℝ)}
    (hw : ∀ i, ∃ M : ℝ, ∀ v ∈ W, |v i| ≤ M) (h : ∀ v ∈ W, G.Decomposable W v) :
    W ⊆ G.spePayoffs := by
  choose a γ hrec hic using fun v : W => h v v.property
  let A : G.Automaton W := ⟨a, γ⟩
  have he (v : W) (i : N) : G.payoffAt G.discount (A.profile v) i = v.val i := by
    obtain ⟨M, hM⟩ := hb i
    obtain ⟨B, hB⟩ := hw i
    unfold payoffAt pathPayoff
    apply discountedAverage_eq_of_rec (w := fun n => (A.run v n).val i) (B := B)
      G.discount_nonneg G.discount_lt_one (fun n => hM _) (fun n => hB _ (A.run v n).property)
    intro n
    rw [A.outcome_profile, Automaton.run]
    exact hrec (A.run v n) i
  intro v hv
  refine ⟨A.profile ⟨v, hv⟩, (A.isSubgamePerfect_iff _ hb).mpr ?_, funext (he _)⟩
  intro z _ i x
  dsimp only
  rw [he, he]
  exact hic z i x

section Compact

variable [∀ i, TopologicalSpace (G.stage.strategy i)] [∀ i, CompactSpace (G.stage.strategy i)]

/-- Compactness of the pure SPE payoff set, including when it is empty.
Minimizing promises on its closure allow closed incentive constraints on
the first move and the compliant continuation alone.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.6.1. -/
theorem isCompact_spePayoffs (hc : Continuous G.stage.payoff) : IsCompact G.spePayoffs := by
  let W := closure G.spePayoffs
  have hb := G.stage.boundedPayoff_of_continuous hc
  choose M hM using G.stage.boundedPayoff_of_continuous hc
  have hbox : W ⊆ Icc (-M) M := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨σ, _, rfl⟩
    have h (i : N) := abs_le.mp (G.abs_payoffAt_le G.discount_nonneg G.discount_lt_one (hM i) σ)
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  have hW : IsCompact W := isCompact_Icc.of_isClosed_subset isClosed_closure hbox
  rcases G.spePayoffs.eq_empty_or_nonempty with h | h
  · rw [h]
    exact isCompact_empty
  choose p hp hmin using fun i : N =>
    hW.exists_isMinOn h.closure (continuous_apply i).continuousOn
  let f (z : G.stage.Profile × (N → ℝ)) (i : N) :=
    (1 - G.discount) * G.stage.payoff z.1 i + G.discount * z.2 i
  have hf : Continuous f := by unfold f; fun_prop
  let C := {z : G.stage.Profile × (N → ℝ) | ∀ i (x : G.stage.strategy i),
    (1 - G.discount) * G.stage.payoff (StrategicGame.deviate z.1 i x) i +
      G.discount * p i i ≤ f z i}
  have hC : IsClosed C := by
    simp only [C, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun x =>
      isClosed_le (by unfold StrategicGame.deviate; fun_prop) ((continuous_apply i).comp hf)
  have hsub : W ⊆ f '' ((univ ×ˢ W) ∩ C) := by
    refine closure_minimal ?_ (((isCompact_univ.prod hW).inter_right hC).image hf).isClosed
    intro v hv
    obtain ⟨a, γ, he, hi⟩ := G.decomposable_of_mem_spePayoffs hb hv
    refine ⟨(a, (γ a).val), ⟨⟨trivial, subset_closure (γ a).property⟩, ?_⟩, funext he⟩
    intro i x
    change _ ≤ (1 - G.discount) * G.stage.payoff a i + G.discount * (γ a).val i
    rw [he]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hmin i (subset_closure (γ (StrategicGame.deviate a i x)).property)) G.discount_nonneg))
      (hi i x)
  suffices W ⊆ G.spePayoffs from (Subset.antisymm this subset_closure) ▸ hW
  refine G.selfGeneration hb (fun i => ⟨M i, fun v hv =>
    abs_le.mpr ⟨(hbox hv).1 i, (hbox hv).2 i⟩⟩) ?_
  intro v hv
  obtain ⟨⟨a, w⟩, ⟨⟨_, hw⟩, hi⟩, rfl⟩ := hsub hv
  refine ⟨a, fun b => G.respond a b (⟨w, hw⟩ : W) (fun i => ⟨p i, hp i⟩), ?_, ?_⟩
  · intro i
    simp only [respond_self, f]
  · intro i x
    dsimp only
    by_cases hx : x = a i
    · subst x
      rw [StrategicGame.deviate_eq_self, respond_self]
    rw [respond_deviate _ _ _ _ hx]
    exact hi i x

end Compact

end RepeatedGame

end

end GameTheoryLib

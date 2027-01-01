module

public import GameTheoryLib.Repeated.PublicMonitoring.Compact

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import Mathlib.Tactic.Linarith

/-!
# Blackwell improvements of public monitoring

Averaging promises through a garbling kernel preserves incentives and
payoffs. Public correlation supplies the convexity needed to compare
equilibrium payoff sets across experiments.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame

variable {N Y Ω W : Type*} [Fintype N] [DecidableEq N] {G : PublicGame N Y}

variable {Z : Type*} (H : RepeatedGame N) {P : Experiment H.stage.Profile Y}
  {Q : Experiment H.stage.Profile Z} {K : Set (N → ℝ)}

/-- Averaging each promise through the garbling kernel preserves the return
at every action profile. The averaged vectors lie in the convex hull of
the original menu.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 7.4.1. -/
theorem enforce_of_garbling (h : Q.IsGarblingOf P)
    {α : H.stage.mixedExtension.Profile} {γ : Z → N → ℝ} {v : N → ℝ}
    (he : (PublicGame.mk H Q).Enforces α γ v) (hγ : ∀ z, γ z ∈ K) :
    ∃ f : Y → N → ℝ, (∀ y, f y ∈ convexHull ℝ K) ∧ (PublicGame.mk H P).Enforces α f v := by
  obtain ⟨L, rfl⟩ := h
  let f (y : Y) (i : N) := (L y).iConvexComb fun z => γ z i
  have eq : (PublicGame.mk H P).promise f = (PublicGame.mk H (P.postprocess L)).promise γ := by
    funext a i
    exact iConvexComb_assoc (P a) L fun z => γ z i
  refine ⟨f, fun y => average_mem_convexHull (L y) hγ, ?_⟩
  rw [Enforces, eq]
  exact he

/-- Every decomposition survives a Blackwell improvement if the continuation
menu may be convexified. -/
theorem B_subset_of_garbling (h : Q.IsGarblingOf P) :
    (PublicGame.mk H Q).B K ⊆ (PublicGame.mk H P).B (convexHull ℝ K) := by
  rintro v ⟨α, γ, hγ, he⟩
  exact ⟨α, enforce_of_garbling H h he hγ⟩

/-- Convex continuation sets need no enlargement after a Blackwell improvement. -/
theorem B_subset_of_garbling_of_convex (h : Q.IsGarblingOf P) (hc : Convex ℝ K) :
    (PublicGame.mk H Q).B K ⊆ (PublicGame.mk H P).B K := by
  simpa only [hc.convexHull_eq] using B_subset_of_garbling H (K := K) h

/-- If the original PPE payoff set is convex, the comparison also holds
without a public randomization device. -/
theorem ppePayoffs_subset_of_garbling [Finite Y] [Finite Z]
    [∀ j, Finite (H.stage.strategy j)] (h : Q.IsGarblingOf P)
    (hc : Convex ℝ (PublicGame.mk H Q).ppePayoffs) :
    (PublicGame.mk H Q).ppePayoffs ⊆ (PublicGame.mk H P).ppePayoffs := by
  let D := PublicGame.mk H Q
  have hs := D.ppePayoffs_eq.subset.trans (B_subset_of_garbling_of_convex H h hc)
  exact hs.trans ((PublicGame.mk H P).selfGeneration_B (D.payoffs_bounded Unit) hs)

/-- More informative public signals weakly enlarge correlated PPE payoff sets.

Reference: Kandori, *The Use of Information in Repeated Games with Imperfect Monitoring*
(1992), weak monotonicity, in the finite-signal formulation of Mailath & Samuelson,
*Repeated Games and Reputations* (2006), Proposition 7.4.1. -/
theorem correlatedPayoffs_subset_of_garbling [Finite Y] [Finite Z]
    [∀ j, Finite (H.stage.strategy j)] (h : Q.IsGarblingOf P) :
    (PublicGame.mk H Q).correlatedPayoffs ⊆ (PublicGame.mk H P).correlatedPayoffs := by
  let D := PublicGame.mk H Q
  have hs := D.correlatedPayoffs_eq.subset.trans
    (convexHull_mono (𝕜 := ℝ) (B_subset_of_garbling_of_convex H h D.convex_correlatedPayoffs))
  exact hs.trans ((PublicGame.mk H P).selfGeneration_convexHull (D.payoffs_bounded (Labels N)) hs)

variable (D : PublicGame N Y) {μ : MixedStrategy Y}

/-- When signals are independent of actions, all enforceable actions are
mixed Nash equilibria of the stage game. -/
theorem nash_of_constant (hp : ∀ a, D.signal a = μ)
    {α : D.game.stage.mixedExtension.Profile} {γ : Y → N → ℝ} {v : N → ℝ}
    (he : D.Enforces α γ v) : D.game.stage.mixedExtension.IsNashEquilibrium α := by
  obtain ⟨rfl, hi⟩ := (D.enforces_iff _ _ _).mp he
  intro i p
  change D.game.stage.expectedPayoff (deviate α i p) i ≤ D.game.stage.expectedPayoff α i
  rw [expectedPayoff_update]
  refine (iConvexComb_mono (g := fun _ => D.game.stage.expectedPayoff α i) ?_).trans_eq
    (iConvexComb_const _ _)
  intro x _
  have hx := hi i x
  simp only [eval, signalLaw, funext hp, iConvexComb_const, add_le_add_iff_right] at hx
  exact le_of_mul_le_mul_left hx (sub_pos.mpr D.game.discount_lt_one)

/-- Under a completely uninformative channel, a bound on all mixed stage
Nash payoffs remains a bound with arbitrary public randomization. -/
theorem correlatedPayoff_le_of_constant [Finite Y] [∀ j, Finite (D.game.stage.strategy j)]
    (hp : ∀ a, D.signal a = μ) (i : N) {b : ℝ}
    (hb : ∀ α, D.game.stage.mixedExtension.IsNashEquilibrium α →
      D.game.stage.expectedPayoff α i ≤ b)
    {v : N → ℝ} (hv : v ∈ D.correlatedPayoffs) : v i ≤ b := by
  obtain ⟨w, hw, hmax⟩ := D.isCompact_correlatedPayoffs.exists_isMaxOn
    ⟨v, hv⟩ (continuous_apply i).continuousOn
  have hs : D.B D.correlatedPayoffs ⊆
      {z | z i ≤ (1 - D.game.discount) * b + D.game.discount * w i} := by
    rintro z ⟨α, γ, hγ, he⟩
    change z i ≤ _
    rw [← ((D.enforces_iff _ _ _).mp he).1, eval]
    exact add_le_add (mul_le_mul_of_nonneg_left (hb _ (D.nash_of_constant hp he))
      (sub_nonneg.mpr D.game.discount_lt_one.le)) (mul_le_mul_of_nonneg_left
        ((iConvexComb_mono (g := fun _ => w i) (fun y _ => hmax (hγ y))).trans_eq
          (iConvexComb_const _ _)) D.game.discount_nonneg)
  have he : w i ≤ (1 - D.game.discount) * b + D.game.discount * w i :=
    convexHull_min hs (convex_halfSpace_le (f := fun z : N → ℝ => z i)
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩ _) (D.correlatedPayoffs_eq.subset hw)
  refine (hmax hv).trans (le_of_mul_le_mul_left ?_ (sub_pos.mpr D.game.discount_lt_one))
  linarith only [he]

end

end GameTheoryLib.PublicGame

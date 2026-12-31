module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Algebra.Order.Group.Defs

import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Approximate Nash equilibria

A profile is an `ε`-equilibrium if no player can gain more than `ε` by deviating alone.
Uniform and player-specific payoff perturbations give bounds on deviations in both
the pure game and its mixed extension.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*} [DecidableEq N]

/-- No player can gain more than `ε` by a unilateral deviation.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Definition 2.9. -/
def IsApproxNashEquilibrium [Add U] [LE U] (G : StrategicGame N U) (ε : U)
    (σ : G.Profile) : Prop :=
  ∀ i (a : G.strategy i), G.payoff (deviate σ i a) i ≤ G.payoff σ i + ε

/-- A single player can switch from `σ` to `τ` and gain more than `ε`.

Reference: Monderer & Shapley, *Potential Games* (1996), §4. -/
def ImprovesBy [Add U] [LT U] (G : StrategicGame N U) (ε : U) (σ τ : G.Profile) : Prop :=
  ∃ (i : N) (a : G.strategy i), τ = deviate σ i a ∧ G.payoff σ i + ε < G.payoff τ i

/-- The `ε`-equilibria are precisely the profiles at which no move gains more than `ε`. -/
theorem isApproxNashEquilibrium_iff_no_improvement [Add U] [LinearOrder U]
    {G : StrategicGame N U} {ε : U} {σ : G.Profile} :
    G.IsApproxNashEquilibrium ε σ ↔ ¬ ∃ τ, G.ImprovesBy ε σ τ := by
  constructor
  · rintro h ⟨τ, i, a, rfl, hlt⟩
    exact (h i a).not_gt hlt
  · intro h i a
    exact le_of_not_gt fun hlt => h ⟨deviate σ i a, i, a, rfl, hlt⟩

/-- A pure Nash equilibrium is a `0`-equilibrium. -/
@[simp]
theorem isApproxNashEquilibrium_zero_iff [AddZeroClass U] [LE U] {G : StrategicGame N U}
    {σ : G.Profile} : G.IsApproxNashEquilibrium 0 σ ↔ G.IsNashEquilibrium σ := by
  simp only [IsApproxNashEquilibrium, IsNashEquilibrium, add_zero]

variable [AddCommGroup U] [LinearOrder U] [IsOrderedAddMonoid U] {G : StrategicGame N U}
  {ε : U} {σ : G.Profile} {v : G.Profile → N → U}

/-- A player whose payoff changes by at most `δ i` can gain at most twice
that error in addition to the original equilibrium tolerance.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 2.1. -/
theorem IsApproxNashEquilibrium.perturb_player (h : G.IsApproxNashEquilibrium ε σ)
    {δ : N → U} (hd : ∀ p i, |v p i - G.payoff p i| ≤ δ i) (i : N) (a : G.strategy i) :
    v (deviate σ i a) i ≤ v σ i + (2 • δ i + ε) := by
  have h₁ := sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hd (deviate σ i a) i)).1
  have h₂ := sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hd σ i)).2
  refine h₁.trans ((add_le_add_left ((h i a).trans (add_le_add_left h₂ ε)) _).trans_eq ?_)
  rw [two_nsmul]
  abel

/-- A uniform payoff perturbation of size `δ` costs at most `2δ` in tolerance.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 2.1. -/
theorem IsApproxNashEquilibrium.perturb (h : G.IsApproxNashEquilibrium ε σ)
    {δ : U} (hd : ∀ p i, |v p i - G.payoff p i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxNashEquilibrium (2 • δ + ε) σ :=
  h.perturb_player (δ := fun _ => δ) hd

variable [Fintype N] {H : StrategicGame N ℝ} {w : H.Profile → N → ℝ}
  {μ : H.mixedExtension.Profile} {η : ℝ}

/-- Player-specific stability against arbitrary mixed deviations.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 2.1 applied to mixed extensions. -/
theorem IsApproxNashEquilibrium.perturb_mixed_player
    (h : H.mixedExtension.IsApproxNashEquilibrium η μ)
    {δ : N → ℝ} (hd : ∀ p i, |w p i - H.payoff p i| ≤ δ i) (i : N)
    (a : MixedStrategy (H.strategy i)) :
    (StrategicGame.mk H.strategy w).expectedPayoff (deviate μ i a) i ≤
      (StrategicGame.mk H.strategy w).expectedPayoff μ i + (2 * δ i + η) := by
  simpa only [two_nsmul, two_mul] using h.perturb_player
    (v := (StrategicGame.mk H.strategy w).expectedPayoff) (abs_expectedPayoff_sub_le hd) i a

/-- The uniform perturbation bound for independent mixed profiles.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 2.1 applied to mixed extensions. -/
theorem IsApproxNashEquilibrium.perturb_mixed
    (h : H.mixedExtension.IsApproxNashEquilibrium η μ)
    {δ : ℝ} (hd : ∀ p i, |w p i - H.payoff p i| ≤ δ) :
    (StrategicGame.mk H.strategy w).mixedExtension.IsApproxNashEquilibrium (2 * δ + η) μ :=
  perturb_mixed_player (H := H) h (δ := fun _ => δ) hd

end

end GameTheoryLib.StrategicGame

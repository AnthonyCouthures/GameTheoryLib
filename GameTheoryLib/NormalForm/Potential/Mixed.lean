module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.NormalForm.Potential.Weighted

import Mathlib.Tactic.Linarith

/-!
# Potentials of mixed extensions

The expected value of a weighted or exact potential under independent mixed strategies
is a potential of the mixed extension, with the same weights. Conversely, a potential of the
mixed extension restricts to a potential of the game. Action sets can be infinite because
mixed strategies have finite support. Ordinal potentials do not extend this way.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity MathlibExtras

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ} {w : N → ℝ}
  {Φ : G.Profile → ℝ}

/-- The expected value of a function of the pure profile under independent mixed strategies. -/
@[expose] noncomputable def expectedValue (G : StrategicGame N ℝ) (Φ : G.Profile → ℝ)
    (μ : G.mixedExtension.Profile) : ℝ :=
  (independentProduct μ).iConvexComb Φ

/-- Expected payoffs are expected values of the payoff function. -/
theorem expectedPayoff_eq_expectedValue (G : StrategicGame N ℝ) (μ : G.mixedExtension.Profile)
    (i : N) : G.expectedPayoff μ i = G.expectedValue (fun σ => G.payoff σ i) μ :=
  (iConvexComb_independentProduct μ _).symm

/-- The expected value is an average over any single player's mixed strategy. -/
theorem expectedValue_update (G : StrategicGame N ℝ) (Φ : G.Profile → ℝ)
    (μ : G.mixedExtension.Profile) (i : N) (p : MixedStrategy (G.strategy i)) :
    G.expectedValue Φ (Function.update μ i p) =
      p.iConvexComb fun a => G.expectedValue Φ (Function.update μ i (.single a)) := by
  let H : StrategicGame N ℝ := ⟨G.strategy, fun σ _ => Φ σ⟩
  have h := H.expectedPayoff_update μ i p
  simp only [H.expectedPayoff_eq_expectedValue] at h
  exact h

/-- The expected value of a weighted potential is a potential of the mixed extension with
the same weights. The converse is `isWeightedPotential_of_mixedExtension`.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.10. -/
theorem IsWeightedPotential.mixedExtension (hΦ : G.IsWeightedPotential w Φ) :
    G.mixedExtension.IsWeightedPotential w (G.expectedValue Φ) := by
  intro μ i q
  -- The payoff minus the weighted potential ignores player `i`'s own action.
  let D : G.Profile → ℝ := fun σ => G.payoff σ i - w i * Φ σ
  have hD (σ : G.Profile) (a : G.strategy i) : D (Function.update σ i a) = D σ := by
    have h := hΦ σ i a
    simp only [smul_eq_mul] at h
    simp only [D]
    linarith only [h]
  have hE (ν : G.mixedExtension.Profile) :
      G.expectedValue D ν = G.expectedPayoff ν i - w i * G.expectedValue Φ ν := by
    rw [G.expectedPayoff_eq_expectedValue]
    simp only [expectedValue, D, iConvexComb_sub, iConvexComb_const_mul]
  have h : G.expectedValue D (deviate μ i q) = G.expectedValue D μ := by
    let H : StrategicGame N ℝ := ⟨G.strategy, fun σ _ => D σ⟩
    have h := H.expectedPayoff_update μ i q
    simp only [← H.iConvexComb_independentProduct_deviate, H, deviate, hD,
      iConvexComb_const] at h
    rwa [H.expectedPayoff_eq_expectedValue] at h
  rw [hE, hE] at h
  simp only [smul_eq_mul]
  linarith only [h]

/-- A weighted potential of the mixed extension, restricted to pure actions, is a weighted
potential of the game with the same weights.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.10. -/
theorem isWeightedPotential_of_mixedExtension {U : G.mixedExtension.Profile → ℝ}
    (hU : G.mixedExtension.IsWeightedPotential w U) :
    G.IsWeightedPotential w fun σ => U fun i => .single (σ i) := by
  intro σ i a
  have h := hU (fun j => .single (σ j)) i (.single a)
  have hu : Function.update (fun j => (.single (σ j) : MixedStrategy (G.strategy j))) i
      (.single a) = fun j => .single (Function.update σ i a j) :=
    (funext (Function.apply_update
      (fun j (b : G.strategy j) => (.single b : MixedStrategy (G.strategy j))) σ i a)).symm
  simpa only [deviate, hu, mixedExtension_payoff, expectedPayoff_single] using h

/-- The expected value of an exact potential is an exact potential of the mixed extension.
The converse is `isExactPotential_of_mixedExtension`.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.10. -/
theorem IsExactPotential.mixedExtension (hΦ : G.IsExactPotential Φ) :
    G.mixedExtension.IsExactPotential (G.expectedValue Φ) :=
  isWeightedPotential_one_iff.mp (isWeightedPotential_one_iff.mpr hΦ).mixedExtension

/-- An exact potential of the mixed extension, restricted to pure actions, is an exact
potential of the game.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.10. -/
theorem isExactPotential_of_mixedExtension {U : G.mixedExtension.Profile → ℝ}
    (hU : G.mixedExtension.IsExactPotential U) :
    G.IsExactPotential fun σ => U fun i => .single (σ i) :=
  isWeightedPotential_one_iff.mp
    (isWeightedPotential_of_mixedExtension (isWeightedPotential_one_iff.mpr hU))

/-- The mixed extension has a weighted potential if and only if the game has one with the
same weights.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.10. -/
theorem exists_isWeightedPotential_mixedExtension_iff :
    (∃ U, G.mixedExtension.IsWeightedPotential w U) ↔ ∃ Φ, G.IsWeightedPotential w Φ :=
  ⟨fun ⟨_, hU⟩ => ⟨_, isWeightedPotential_of_mixedExtension hU⟩,
    fun ⟨_, hΦ⟩ => ⟨_, hΦ.mixedExtension⟩⟩

/-- The mixed extension is an exact potential game if and only if the game is one.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.10. -/
theorem isExactPotentialGame_mixedExtension_iff :
    G.mixedExtension.IsExactPotentialGame ↔ G.IsExactPotentialGame :=
  ⟨fun ⟨_, hU⟩ => ⟨_, isExactPotential_of_mixedExtension hU⟩,
    fun ⟨_, hΦ⟩ => ⟨_, hΦ.mixedExtension⟩⟩

end

end GameTheoryLib.StrategicGame

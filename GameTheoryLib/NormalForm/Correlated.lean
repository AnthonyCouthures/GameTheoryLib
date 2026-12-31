module

public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.NormalForm.Potential.Approximate

import Mathlib.Tactic.Linarith

/-!
# Correlated and coarse correlated equilibria

A joint distribution over pure profiles is an approximate coarse correlated
equilibrium when no player can gain more than `ε` in expectation by committing
to a single pure action before seeing the profile. Correlated equilibrium also
permits a deviation depending on the recommended action. Under independent play
both conditions are equivalent to an `ε`-equilibrium of the mixed extension.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

open Convexity MathlibExtras

variable {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ)

/-- No player gains more than `ε` in expectation by committing to a single
action before seeing the profile. At zero this is the Hannan set condition.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.4. -/
def IsApproxCCE (μ : StdSimplex ℝ G.Profile) (ε : ℝ) : Prop :=
  ∀ i (a : G.strategy i),
    (μ.iConvexComb fun s => G.payoff (deviate s i a) i) ≤
      (μ.iConvexComb fun s => G.payoff s i) + ε

/-- Independent mixed strategies form an `ε`-coarse correlated equilibrium if and only if
they form an `ε`-equilibrium of the mixed extension.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §3.1,
for the coarse equilibrium condition at zero tolerance. -/
theorem isApproxCCE_independentProduct_iff [Fintype N] (p : G.mixedExtension.Profile)
    (ε : ℝ) :
    G.IsApproxCCE (independentProduct p) ε ↔ G.mixedExtension.IsApproxNashEquilibrium ε p := by
  refine forall_congr' fun i => ?_
  simp only [iConvexComb_independentProduct_deviate]
  simp only [iConvexComb_independentProduct]
  constructor
  · intro h q
    rw [expectedPayoff_update, ← iConvexComb_const q (G.expectedPayoff p i)]
    exact iConvexComb_le_add q fun a _ => h a
  · exact fun h a => h (.single a)

/-- A player can condition a deviation on their own recommendation. The
tolerance bounds the expected gain of the entire departure function.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §8.2, Definitions 8.4
and 8.6. Here we allow a tolerance `ε` in the obedience condition. -/
def IsApproxCE (μ : StdSimplex ℝ G.Profile) (ε : ℝ) : Prop :=
  ∀ i (f : G.strategy i → G.strategy i),
    (μ.iConvexComb fun s => G.payoff (deviate s i (f (s i))) i) ≤
      (μ.iConvexComb fun s => G.payoff s i) + ε

/-- Aumann correlated equilibrium of a finitely supported joint law.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §8.2, Definition 8.6. -/
def IsCorrelatedEquilibrium (μ : StdSimplex ℝ G.Profile) : Prop := G.IsApproxCE μ 0

/-- A constant departure function ignores the recommendation. -/
theorem IsApproxCE.isApproxCCE {G : StrategicGame N ℝ} {μ : StdSimplex ℝ G.Profile} {ε : ℝ}
    (h : G.IsApproxCE μ ε) : G.IsApproxCCE μ ε :=
  fun i a => h i (fun _ => a)

/-- Resampling the recommendation independently of the opponents makes
each departure function a mixture of fixed deviations.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §3.1,
for the product-law equivalence at zero tolerance. -/
theorem isApproxCE_independentProduct_iff [Fintype N] (p : G.mixedExtension.Profile)
    (ε : ℝ) :
    G.IsApproxCE (independentProduct p) ε ↔ G.mixedExtension.IsApproxNashEquilibrium ε p := by
  rw [← isApproxCCE_independentProduct_iff]
  refine ⟨IsApproxCE.isApproxCCE, fun h i f => ?_⟩
  rw [← iConvexComb_independentProduct_resample p i
    (fun s => G.payoff (deviate s i (f (s i))) i),
    ← iConvexComb_const (p i) ((independentProduct p).iConvexComb fun s => G.payoff s i)]
  simp only [deviate, Function.update_self, Function.update_idem]
  exact iConvexComb_le_add (p i) fun a _ => h i (f a)

/-- A product law is correlated exactly at mixed Nash equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §8.2, Theorem 8.7
for the implication from mixed Nash to correlated equilibrium. Roughgarden,
*Intrinsic Robustness of the Price of Anarchy* (2015), §3.1, gives both directions. -/
theorem isCorrelatedEquilibrium_independentProduct_iff [Fintype N]
    (p : G.mixedExtension.Profile) :
    G.IsCorrelatedEquilibrium (independentProduct p) ↔ G.mixedExtension.IsNashEquilibrium p := by
  rw [IsCorrelatedEquilibrium, isApproxCE_independentProduct_iff, isApproxNashEquilibrium_zero_iff]

/-- At zero tolerance one can test the switch from each single recommendation
to each alternative separately. Zero-probability recommendations contribute zero.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §8.2, Theorem 8.5
and equation (8.9). -/
theorem isCorrelatedEquilibrium_iff (μ : StdSimplex ℝ G.Profile) :
    G.IsCorrelatedEquilibrium μ ↔ ∀ i (a b : G.strategy i),
      0 ≤ μ.iConvexComb ({s : G.Profile | s i = a}.indicator fun s =>
        G.payoff s i - G.payoff (deviate s i b) i) := by
  classical
  have he : G.IsCorrelatedEquilibrium μ ↔ ∀ i (f : G.strategy i → G.strategy i),
      0 ≤ μ.iConvexComb (fun s => G.payoff s i - G.payoff (deviate s i (f (s i))) i) := by
    simp only [IsCorrelatedEquilibrium, IsApproxCE, add_zero, iConvexComb_sub, sub_nonneg]
  rw [he]
  constructor
  · intro h i a b
    refine le_trans (h i (Function.update id a b)) (le_of_eq ?_)
    refine iConvexComb_congr fun s _ => ?_
    by_cases hs : s i = a
    · simp [Set.indicator, hs]
    · simp [Set.indicator, hs]
  · intro h i f
    rw [iConvexComb_eq_sum, Finsupp.sum,
      ← Finset.sum_fiberwise_of_maps_to
        (fun s hs => Finset.mem_image_of_mem (fun s : G.Profile => s i) hs)]
    refine Finset.sum_nonneg fun a _ => ?_
    have ha := h i a (f a)
    rw [iConvexComb_indicator] at ha
    refine ha.trans_eq (Finset.sum_congr rfl fun s hs => ?_)
    have he : s i = a := (Finset.mem_filter.mp hs).2
    rw [he, smul_eq_mul]

section Stability

variable {G : StrategicGame N ℝ} {μ : StdSimplex ℝ G.Profile}
  {v : G.Profile → N → ℝ} {ε δ : ℝ}

private theorem departure_bound (i : N) (f : G.Profile → G.strategy i)
    (h : (μ.iConvexComb fun s => G.payoff (deviate s i (f s)) i) ≤
      (μ.iConvexComb fun s => G.payoff s i) + ε)
    (hd : ∀ s ∈ μ.weights.support, ∀ j (a : G.strategy j),
      v (deviate s j a) j - v s j ≤ G.payoff (deviate s j a) j - G.payoff s j + δ) :
    (μ.iConvexComb fun s => v (deviate s i (f s)) i) ≤
      (μ.iConvexComb fun s => v s i) + (ε + δ) := by
  have he := iConvexComb_le_add μ (f := fun s => v (deviate s i (f s)) i - v s i)
    (g := fun s => G.payoff (deviate s i (f s)) i - G.payoff s i)
    (c := δ) fun s hs => hd s hs i (f s)
  rw [iConvexComb_sub, iConvexComb_sub] at he
  linarith

/-- An upper bound on the change of unilateral gains on the support
transfers the departure-function inequalities to a new payoff array. -/
theorem IsApproxCE.of_gain_le (h : G.IsApproxCE μ ε)
    (hd : ∀ s ∈ μ.weights.support, ∀ i (a : G.strategy i),
      v (deviate s i a) i - v s i ≤ G.payoff (deviate s i a) i - G.payoff s i + δ) :
    (StrategicGame.mk G.strategy v).IsApproxCE μ (ε + δ) :=
  fun i f => departure_bound (G := G) i (fun s => f (s i)) (h i f) hd

/-- The same gain bound transfers coarse correlated equilibria. -/
theorem IsApproxCCE.of_gain_le (h : G.IsApproxCCE μ ε)
    (hd : ∀ s ∈ μ.weights.support, ∀ i (a : G.strategy i),
      v (deviate s i a) i - v s i ≤ G.payoff (deviate s i a) i - G.payoff s i + δ) :
    (StrategicGame.mk G.strategy v).IsApproxCCE μ (ε + δ) :=
  fun i a => departure_bound (G := G) i (fun _ => a) (h i a) hd

private theorem gain_le_of_abs (hd : ∀ s i, |v s i - G.payoff s i| ≤ δ)
    (s : G.Profile) (i : N) (a : G.strategy i) :
    v (deviate s i a) i - v s i ≤ G.payoff (deviate s i a) i - G.payoff s i + 2 * δ := by
  linarith [(abs_le.mp (hd s i)).1, (abs_le.mp (hd (deviate s i a) i)).2]

/-- A uniform payoff perturbation of size `δ` costs at most `2δ` in CE tolerance. -/
theorem IsApproxCE.perturb (h : G.IsApproxCE μ ε) (hd : ∀ s i, |v s i - G.payoff s i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxCE μ (ε + 2 * δ) :=
  h.of_gain_le fun s _ => gain_le_of_abs hd s

/-- A uniform payoff perturbation of size `δ` costs at most `2δ` in CCE tolerance. -/
theorem IsApproxCCE.perturb (h : G.IsApproxCCE μ ε) (hd : ∀ s i, |v s i - G.payoff s i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxCCE μ (ε + 2 * δ) :=
  h.of_gain_le fun s _ => gain_le_of_abs hd s

end Stability

end

end GameTheoryLib.StrategicGame

module

public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.NormalForm.Potential.Approximate

/-!
# Correlated and coarse correlated equilibria

A joint distribution over pure profiles is an approximate coarse correlated
equilibrium when no player can gain more than `ε` in expectation by committing
to a single pure action before seeing the profile. For independent mixed strategies
this is the same as an `ε`-equilibrium of the mixed extension.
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

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §3.1. -/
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

end

end GameTheoryLib.StrategicGame

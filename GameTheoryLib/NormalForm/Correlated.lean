module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

/-!
# Correlated and coarse correlated equilibria

A joint distribution over pure profiles is an approximate coarse correlated
equilibrium when no player can gain more than `ε` in expectation by committing
to a single pure action before seeing the profile.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

open Convexity

variable {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ)

/-- No player gains more than `ε` in expectation by committing to a single
action before seeing the profile. At zero this is the Hannan set condition.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.4. -/
def IsApproxCCE (μ : StdSimplex ℝ G.Profile) (ε : ℝ) : Prop :=
  ∀ i (a : G.strategy i),
    (μ.iConvexComb fun s => G.payoff (deviate s i a) i) ≤
      (μ.iConvexComb fun s => G.payoff s i) + ε

end

end GameTheoryLib.StrategicGame

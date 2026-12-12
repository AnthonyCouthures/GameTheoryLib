module

public import Lean4Games.Dynamics.Improvement
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Defs

/-!
# Potentials, improvement paths and congestion games

A potential assigns a single value to a profile. Exactness concerns the size of
each unilateral payoff change. For convergence it suffices to track the direction
of strict improvements. None of the definitions requires finite action types.
-/

namespace Lean4Games

@[expose] public section

namespace StrategicGame

variable {N U V : Type*} [DecidableEq N] (G : StrategicGame N U)

/-- Every unilateral payoff change equals the change in the potential.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, equation (2.2) with unit weights. -/
def IsExactPotential [AddGroup U] (Φ : G.Profile → U) : Prop :=
  ∀ (σ : G.Profile) (i : N) (a : G.strategy i),
    Φ (deviate σ i a) - Φ σ = G.payoff (deviate σ i a) i - G.payoff σ i

/-- An exact potential game admits a potential on its payoff scale. -/
def IsExactPotentialGame [AddGroup U] : Prop :=
  ∃ Φ, G.IsExactPotential Φ

/-- A unilateral deviation raises the player's payoff exactly when it raises
the potential. The two quantities may use different scales.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, equation (2.1). -/
def IsOrdinalPotential [LT U] [LT V] (Φ : G.Profile → V) : Prop :=
  ∀ (σ : G.Profile) (i : N) (a : G.strategy i),
    G.payoff σ i < G.payoff (deviate σ i a) i ↔ Φ σ < Φ (deviate σ i a)

/-- An ordinal potential game admits an ordinal potential with values in `V`. -/
def IsOrdinalPotentialGame [LT U] (V : Type*) [LT V] : Prop :=
  ∃ Φ : G.Profile → V, G.IsOrdinalPotential Φ

/-- A generalized ordinal potential strictly increases along every improvement
edge. It may also increase on a move that leaves the deviator indifferent.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, equation (2.3). -/
def IsGeneralizedOrdinalPotential [Preorder U] [LT V] (Φ : G.Profile → V) : Prop :=
  ∀ ⦃σ τ⦄, G.Improves σ τ → Φ σ < Φ τ

/-- A maximal path takes a strict improvement whenever one is available.
Represent a finite path by repeating its last profile forever. -/
def IsMaximalImprovementPath [Preorder U] (p : ℕ → G.Profile) : Prop :=
  ∀ n, G.Improves (p n) (p (n + 1)) ∨
    (¬ ∃ τ, G.Improves (p n) τ) ∧ p (n + 1) = p n

end StrategicGame

/-- An unweighted congestion game. Each action selects a set of resources,
and each user of a resource pays the same cost at a given load.

Reference: Rosenthal, *A Class of Games Possessing Pure-Strategy Nash Equilibria* (1973), §1. -/
structure CongestionGame (N R C : Type*) where
  /-- Available actions for each player. -/
  strategy : N → Type*
  /-- Resources used by the chosen action, each counted once. -/
  resources : ∀ i, strategy i → Finset R
  /-- Cost to one user of a resource as a function of its load. -/
  cost : R → ℕ → C

end

end Lean4Games

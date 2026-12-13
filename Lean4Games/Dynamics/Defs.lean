module

public import Lean4Games.Core.StrategicGame
public import Mathlib.Algebra.Group.Defs

/-!
# Improvement edges, paths and potentials

A directed edge records a strictly profitable unilateral move. A potential
assigns a single value to each profile: exactness matches unilateral payoff
differences, ordinality matches strict gains, and convergence needs only
strict increase along improvement edges. None of the definitions requires
finite action types.
-/

namespace Lean4Games.StrategicGame

@[expose] public section

variable {N U V : Type*} [DecidableEq N] (G : StrategicGame N U)

/-- A single player can unilaterally switch from `σ` to `τ` and strictly
increase their payoff. -/
def Improves [LT U] (σ τ : G.Profile) : Prop :=
  ∃ (i : N) (a : G.strategy i), τ = deviate σ i a ∧ G.payoff σ i < G.payoff τ i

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
def IsGeneralizedOrdinalPotential [LT U] [LT V] (Φ : G.Profile → V) : Prop :=
  ∀ ⦃σ τ⦄, G.Improves σ τ → Φ σ < Φ τ

/-- A maximal path takes a strict improvement whenever one is available.
Represent a finite path by repeating its last profile forever. -/
def IsMaximalImprovementPath [LT U] (p : ℕ → G.Profile) : Prop :=
  ∀ n, G.Improves (p n) (p (n + 1)) ∨
    (¬ ∃ τ, G.Improves (p n) τ) ∧ p (n + 1) = p n

end

end Lean4Games.StrategicGame

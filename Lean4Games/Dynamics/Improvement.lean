module

public import Lean4Games.Core.StrategicGame
public import Mathlib.Order.Defs.LinearOrder

/-!
# Unilateral improvement dynamics

A directed edge records a strictly profitable unilateral move. Players may
choose any strictly profitable action, even when another action pays more.
-/

namespace Lean4Games

@[expose] public section

open StrategicGame

variable {N U : Type*} [DecidableEq N]

/-- A single player can unilaterally switch from `σ` to `τ` and strictly
increase their payoff. -/
def StrategicGame.Improves [LT U] (G : StrategicGame N U) (σ τ : G.Profile) : Prop :=
  ∃ (i : N) (a : G.strategy i), τ = deviate σ i a ∧ G.payoff σ i < G.payoff τ i

/-- With linearly ordered payoffs, pure Nash equilibria are precisely the
strategy profiles with no outgoing unilateral improvement edge. -/
theorem isNash_iff_no_improvement [LinearOrder U] {G : StrategicGame N U} {σ : G.Profile} :
    G.IsNashEquilibrium σ ↔ ¬ ∃ τ, G.Improves σ τ := by
  constructor
  · rintro h ⟨τ, i, a, rfl, hlt⟩
    exact (not_lt_of_ge (h i a)) hlt
  · intro h i a
    exact le_of_not_gt fun hlt => h ⟨deviate σ i a, i, a, rfl, hlt⟩

end

end Lean4Games

module

public import Lean4Games.StrategicGame

/-!
# Unilateral improvement

An edge records a strictly profitable unilateral move. Players may choose
any profitable action, even when another action would pay more.
-/

@[expose] public section

namespace Lean4Games

open StrategicGame

variable {N U : Type*} [DecidableEq N]

/-- A single player can get from `σ` to `τ` and strictly increase their payoff. -/
def Improves [Preorder U] (G : StrategicGame N U) (σ τ : G.Profile) : Prop :=
  ∃ (i : N) (a : G.strategy i), τ = deviate σ i a ∧ G.payoff σ i < G.payoff τ i

/-- With comparable payoffs, equilibrium profiles are exactly the vertices
without an outgoing improvement edge. -/
theorem isNash_iff_no_improvement [LinearOrder U] {G : StrategicGame N U} {σ : G.Profile} :
    IsNashEquilibrium G σ ↔ ¬ ∃ τ, Improves G σ τ := by
  constructor
  · rintro h ⟨τ, i, a, rfl, hlt⟩
    exact (not_lt_of_ge (h i a)) hlt
  · intro h i a
    exact le_of_not_gt fun hlt => h ⟨deviate σ i a, i, a, rfl, hlt⟩

end Lean4Games

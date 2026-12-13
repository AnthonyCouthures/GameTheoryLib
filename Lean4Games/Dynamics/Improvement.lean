module

public import Lean4Games.Dynamics.Defs
public import Mathlib.Order.Defs.LinearOrder

/-!
# Unilateral improvement dynamics

A directed edge records a strictly profitable unilateral move. For linearly
ordered payoffs, pure Nash equilibria are precisely the sink profiles with no
outgoing improvement edge.
-/

namespace Lean4Games.StrategicGame

@[expose] public section

variable {N U : Type*} [DecidableEq N]

/-- With linearly ordered payoffs, pure Nash equilibria are precisely the
strategy profiles with no outgoing unilateral improvement edge. -/
theorem isNashEquilibrium_iff_no_improvement [LinearOrder U]
    {G : StrategicGame N U} {σ : G.Profile} :
    G.IsNashEquilibrium σ ↔ ¬ ∃ τ, G.Improves σ τ := by
  constructor
  · rintro h ⟨τ, i, a, rfl, hlt⟩
    exact (not_lt_of_ge (h i a)) hlt
  · intro h i a
    exact le_of_not_gt fun hlt => h ⟨deviate σ i a, i, a, rfl, hlt⟩

end

end Lean4Games.StrategicGame

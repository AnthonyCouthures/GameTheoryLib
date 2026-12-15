module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Data.Nat.Notation
public import Mathlib.Order.Defs.LinearOrder

/-!
# Unilateral improvement dynamics

A directed edge records a strictly profitable unilateral move, and a maximal
improvement path continues taking strict improvements whenever one is available.
For linearly ordered payoffs, pure Nash equilibria are precisely the sink
profiles with no outgoing improvement edge. None of the definitions requires
finite action types.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*} [DecidableEq N]

/-- A single player can unilaterally switch from `σ` to `τ` and strictly
increase their payoff. -/
def Improves [LT U] (G : StrategicGame N U) (σ τ : G.Profile) : Prop :=
  ∃ (i : N) (a : G.strategy i), τ = deviate σ i a ∧ G.payoff σ i < G.payoff τ i

/-- A maximal path takes a strict improvement whenever one is available.
Represent a finite path by repeating its last profile forever. -/
def IsMaximalImprovementPath [LT U] (G : StrategicGame N U) (p : ℕ → G.Profile) : Prop :=
  ∀ n, G.Improves (p n) (p (n + 1)) ∨
    (¬ ∃ τ, G.Improves (p n) τ) ∧ p (n + 1) = p n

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

/-- Starting from any profile, one can always continue improving until no
move is available. The path may be infinite in a general game. -/
theorem exists_maximalImprovementPath [LT U] (G : StrategicGame N U) (σ : G.Profile) :
    ∃ p, p 0 = σ ∧ G.IsMaximalImprovementPath p := by
  have step (s : G.Profile) : ∃ t, G.Improves s t ∨ (¬ ∃ τ, G.Improves s τ) ∧ t = s := by
    by_cases h : ∃ τ, G.Improves s τ
    · obtain ⟨t, ht⟩ := h
      exact ⟨t, .inl ht⟩
    · exact ⟨s, .inr ⟨h, rfl⟩⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice step
  exact ⟨fun n => Nat.rec σ (fun _ s => f s) n, rfl, fun _ => hf _⟩

end

end GameTheoryLib.StrategicGame

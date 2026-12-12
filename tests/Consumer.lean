import Lean4Games

open Lean4Games

example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Fintype (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, Lean4Games.Improves G σ τ := by
  simpa only [Lean4Games.isNash_iff_no_improvement] using
    Lean4Games.existsUnique_nash_of_dominanceSolvable h

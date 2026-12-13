import Lean4Games.Dynamics.Congestion
import Lean4Games.Dynamics.Dominance
import Lean4Games.Dynamics.Improvement
import Lean4Games.Dynamics.Potential

open Lean4Games

example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Fintype (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable h

section Potential

variable {N U V : Type*} [DecidableEq N] {G : StrategicGame N U} {Φ : G.Profile → V}

example [AddGroup U] [LT U] [AddRightStrictMono U] (h : G.IsExactPotentialGame) :
    G.IsOrdinalPotentialGame U :=
  h.isOrdinalPotentialGame

example [LinearOrder U] [LinearOrder V] (h : G.IsOrdinalPotential Φ)
    {σ : G.Profile} (hmax : ∀ τ, Φ τ ≤ Φ σ) : G.IsNashEquilibrium σ :=
  (h.isNashEquilibrium_iff σ).mpr fun _ _ => hmax _

variable [Finite G.Profile] [Preorder V]

example [LT U] (h : G.IsOrdinalPotential Φ) {n : ℕ} (p : Fin (n + 1) → G.Profile)
    (hp : ∀ i : Fin n, G.Improves (p i.castSucc) (p i.succ)) : n < Nat.card G.Profile :=
  h.isGeneralizedOrdinalPotential.length_lt_card p hp

example [LT U] (h : G.IsGeneralizedOrdinalPotential Φ) (p : ℕ → G.Profile) :
    ¬ ∀ n, G.Improves (p n) (p (n + 1)) :=
  fun hp => h.no_infinite_improvement_path ⟨p, hp⟩

variable [LinearOrder U]

-- A path from a specified start reaches equilibrium by the last possible move.
example (h : G.IsOrdinalPotential Φ) (σ : G.Profile) :
    ∃ p, p 0 = σ ∧ G.IsMaximalImprovementPath p ∧
      G.IsNashEquilibrium (p (Nat.card G.Profile - 1)) := by
  obtain ⟨p, hstart, hp⟩ := G.exists_maximalImprovementPath σ
  obtain ⟨n, hn, hne, htail⟩ := h.isGeneralizedOrdinalPotential.converges hp
  exact ⟨p, hstart, hp, (htail _ (Nat.le_sub_one_of_lt hn)).symm ▸ hne⟩

example [Nonempty G.Profile] (h : G.IsOrdinalPotentialGame V) :
    ∃ σ, G.IsNashEquilibrium σ := by
  obtain ⟨Φ, hΦ⟩ := h
  exact hΦ.isGeneralizedOrdinalPotential.exists_isNashEquilibrium

end Potential

section Congestion

variable {N R C : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] [AddCommGroup C]
    (G : CongestionGame N R C)

-- Potential gain is the player's saving, without assuming a finite resource type.
example (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) :
    G.rosenthalPotential (Function.update σ i a) - G.rosenthalPotential σ =
      G.playerCost σ i - G.playerCost (Function.update σ i a) i :=
  (G.isExactPotential_rosenthalPotential σ i a).trans (neg_sub_neg _ _)

example [LinearOrder C] [AddRightStrictMono C]
    [Finite G.toStrategicGame.Profile] [Nonempty G.toStrategicGame.Profile] :
    ∃ σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using G.exists_isNashEquilibrium

end Congestion

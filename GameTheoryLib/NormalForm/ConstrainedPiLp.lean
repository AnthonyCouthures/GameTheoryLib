module

public import GameTheoryLib.NormalForm.Constrained
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Constrained games in `L²` product spaces

Equipping the ambient product of a constrained game with the `PiLp 2`
structure packages feasibility as a single set and identifies strategic
profiles with points of that product set.
-/

namespace GameTheoryLib.ConstrainedGame

@[expose] public section

open WithLp

variable {N U : Type*} {E : N → Type*}

/-- The product constraint in the ambient space with the `L²` norm. -/
def feasible (G : ConstrainedGame N E U) : Set (PiLp 2 E) :=
  {x | ∀ i, x i ∈ G.actions i}

/-- A strategic profile records feasibility in each coordinate. A point of
the feasible set records the same information for the whole vector. -/
def profileEquiv (G : ConstrainedGame N E U) : G.toStrategicGame.Profile ≃ G.feasible where
  toFun σ := ⟨toLp 2 (fun i => (σ i).val), fun i => (σ i).property⟩
  invFun x i := ⟨x.val i, x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq N]

/-- Nash optimality in the restricted game is maximization of each ambient
payoff slice over its feasible set. -/
theorem isNashEquilibrium_iff_isMaxOn [Preorder U] (G : ConstrainedGame N E U)
    (σ : G.toStrategicGame.Profile) :
    G.toStrategicGame.IsNashEquilibrium σ ↔
      ∀ i, IsMaxOn (G.ownPayoff (G.profileEquiv σ).val i) (G.actions i) (σ i).val := by
  have h (i : N) (a : G.actions i) :
      G.toStrategicGame.payoff (Function.update σ i a) i =
        G.ownPayoff (G.profileEquiv σ).val i a := by
    have hu := funext (Function.apply_update (fun j (b : G.actions j) => b.val) σ i a)
    exact congrArg (fun x => G.payoff x i) hu
  rw [StrategicGame.isNashEquilibrium_iff_isBestResponse]
  refine forall_congr' fun i => ?_
  rw [isMaxOn_iff]
  constructor
  · intro hn a ha
    rw [← h i ⟨a, ha⟩, ← h i (σ i)]
    exact hn ⟨a, ha⟩
  · intro hm a
    rw [h i a, h i (σ i)]
    exact hm a.val a.property

end

end GameTheoryLib.ConstrainedGame

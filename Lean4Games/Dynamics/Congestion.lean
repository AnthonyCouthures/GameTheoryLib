module

public import Lean4Games.Dynamics.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic

import Lean4Games.Dynamics.Potential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rosenthal's potential for unweighted congestion games

Players maximize the negative of their total cost. The potential therefore
counts the negative cost of adding users one at a time to each resource.
The exact potential identity needs no order or monotonicity on costs.
-/

namespace Lean4Games.CongestionGame

@[expose] public section

open Finset

variable {N R C : Type*} (G : CongestionGame N R C) [Fintype N] [DecidableEq R]

/-- Number of players using resource `r` under the profile `σ`. -/
def load (σ : ∀ i, G.strategy i) (r : R) : ℕ :=
  ∑ i, if r ∈ G.resources i (σ i) then 1 else 0

/-- The player's total cost at the prevailing loads on their chosen resources. -/
def playerCost [AddCommMonoid C] (σ : ∀ i, G.strategy i) (i : N) : C :=
  ∑ r ∈ G.resources i (σ i), G.cost r (G.load σ r)

/-- The induced strategic game assigns the negative of each player's cost as payoff. -/
def toStrategicGame [AddCommMonoid C] [Neg C] : StrategicGame N C where
  strategy := G.strategy
  payoff σ i := -G.playerCost σ i

/-- Sum the negative costs of the first through the last user of each resource.
An unused resource contributes zero regardless of its cost at load zero.

Reference: Rosenthal, *A Class of Games Possessing Pure-Strategy Nash Equilibria* (1973), §2. -/
def rosenthalPotential [Fintype R] [AddCommMonoid C] [Neg C] (σ : G.toStrategicGame.Profile) : C :=
  -∑ r, ∑ k ∈ range (G.load σ r), G.cost r (k + 1)

variable [DecidableEq N]

private def otherLoad (σ : ∀ i, G.strategy i) (i : N) (r : R) : ℕ :=
  ∑ j ∈ univ.erase i, if r ∈ G.resources j (σ j) then 1 else 0

private theorem load_update (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) (r : R) :
    G.load (Function.update σ i a) r =
      G.otherLoad σ i r + if r ∈ G.resources i a then 1 else 0 := by
  unfold load otherLoad
  rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

variable [AddCommGroup C]

section Potential

variable [Fintype R]

-- After removing player i, the first sum is independent of their action.
private theorem rosenthalPotential_update (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) :
    G.rosenthalPotential (Function.update σ i a) =
      -(∑ r, ∑ k ∈ range (G.otherLoad σ i r), G.cost r (k + 1)) +
        G.toStrategicGame.payoff (Function.update σ i a) i := by
  change -_ = -_ + -G.playerCost (Function.update σ i a) i
  unfold playerCost
  rw [← neg_add, ← sum_ite_mem_eq (G.resources i _), ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  erw [G.load_update σ i a r, Function.update_self]
  by_cases hr : r ∈ G.resources i a
  · simp only [ite_eq_left hr, sum_range_succ]
  · simp only [ite_eq_right hr, add_zero]

/-- Rosenthal's potential reproduces the deviator's payoff change, including
when the old and new actions share resources.

Reference: Rosenthal, *A Class of Games Possessing Pure-Strategy Nash Equilibria* (1973), §2. -/
theorem isExactPotential_rosenthalPotential :
    G.toStrategicGame.IsExactPotential G.rosenthalPotential := by
  intro σ i a
  have old := G.rosenthalPotential_update σ i (σ i)
  rw [Function.update_eq_self] at old
  erw [G.rosenthalPotential_update σ i a, old, add_sub_add_left_eq_sub]

end Potential

/-- Every unweighted congestion game with a finite nonempty profile space
and linearly ordered costs has a pure Nash equilibrium.

Reference: Rosenthal, *A Class of Games Possessing Pure-Strategy Nash Equilibria* (1973), §2. -/
theorem exists_isNashEquilibrium [Finite R] [LinearOrder C] [AddRightStrictMono C]
    [Finite G.toStrategicGame.Profile] [Nonempty G.toStrategicGame.Profile] :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  let := Fintype.ofFinite R
  have h := G.isExactPotential_rosenthalPotential.isOrdinalPotential
  exact h.isGeneralizedOrdinalPotential.exists_isNashEquilibrium

end

end Lean4Games.CongestionGame

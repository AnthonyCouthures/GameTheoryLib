module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Rosenthal's potential for unweighted congestion games

Although `CongestionGame` lives under `NormalForm/`, resource latencies are
naturally costs (lower is better), so the structure is kept cost-native via its
`cost` field and bridges to payoff-maximizing `StrategicGame` through
`toStrategicGame`, which assigns each player the negative of their total cost.
Rosenthal's potential therefore counts the negative cost of adding users one at
a time to each used resource. The exact potential identity needs no order,
monotonicity, or finiteness on the ambient resource type.
-/

namespace GameTheoryLib

@[expose] public section

open Finset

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

namespace CongestionGame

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

/-- Resources used by at least one player under the profile `σ`. -/
def usedResources (σ : ∀ i, G.strategy i) : Finset R :=
  univ.biUnion fun i => G.resources i (σ i)

/-- Sum the negative costs of the first through the last user of each used resource.
An unused resource contributes zero regardless of its cost at load zero.

Reference: Rosenthal, *A Class of Games Possessing Pure-Strategy Nash Equilibria* (1973), §2. -/
def rosenthalPotential [AddCommMonoid C] [Neg C] (σ : ∀ i, G.strategy i) : C :=
  -∑ r ∈ G.usedResources σ, ∑ k ∈ range (G.load σ r), G.cost r (k + 1)

variable [DecidableEq N]

private def otherLoad (σ : ∀ i, G.strategy i) (i : N) (r : R) : ℕ :=
  ∑ j ∈ univ.erase i, if r ∈ G.resources j (σ j) then 1 else 0

private def otherResources (σ : ∀ i, G.strategy i) (i : N) : Finset R :=
  (univ.erase i).biUnion fun j => G.resources j (σ j)

private theorem load_update (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) (r : R) :
    G.load (Function.update σ i a) r =
      G.otherLoad σ i r + if r ∈ G.resources i a then 1 else 0 := by
  unfold load otherLoad
  rw [← sum_erase_add _ _ (mem_univ i), Function.update_self]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (mem_erase.mp hj).1]

private theorem usedResources_update (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) :
    G.usedResources (Function.update σ i a) = G.otherResources σ i ∪ G.resources i a := by
  ext r
  simp only [usedResources, otherResources, mem_biUnion, mem_univ, true_and, mem_union, mem_erase]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self] at hj
      exact Or.inr hj
    · rw [Function.update_of_ne hji] at hj
      exact Or.inl ⟨j, ⟨hji, trivial⟩, hj⟩
  · rintro (⟨j, ⟨hji, _⟩, hj⟩ | hr)
    · exact ⟨j, by rwa [Function.update_of_ne hji]⟩
    · exact ⟨i, by rwa [Function.update_self]⟩

private theorem otherLoad_eq_zero_of_not_mem (σ : ∀ i, G.strategy i) (i : N) {r : R}
    (hr : r ∉ G.otherResources σ i) : G.otherLoad σ i r = 0 := by
  refine sum_eq_zero fun j hj => ?_
  have hnot : r ∉ G.resources j (σ j) := fun h => hr (mem_biUnion.mpr ⟨j, hj, h⟩)
  simp [hnot]

variable [AddCommGroup C]

-- After removing player i, the first sum is independent of their action.
private theorem rosenthalPotential_update (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) :
    G.rosenthalPotential (Function.update σ i a) =
      -(∑ r ∈ G.otherResources σ i, ∑ k ∈ range (G.otherLoad σ i r), G.cost r (k + 1)) +
        -G.playerCost (Function.update σ i a) i := by
  let S := G.otherResources σ i ∪ G.resources i a
  have hother :
      ∑ r ∈ G.otherResources σ i, ∑ k ∈ range (G.otherLoad σ i r), G.cost r (k + 1) =
        ∑ r ∈ S, ∑ k ∈ range (G.otherLoad σ i r), G.cost r (k + 1) :=
    sum_subset subset_union_left fun r _ hr => by
      rw [G.otherLoad_eq_zero_of_not_mem σ i hr, range_zero, sum_empty]
  have hcost :
      G.playerCost (Function.update σ i a) i =
        ∑ r ∈ S, if r ∈ G.resources i a then
          G.cost r (G.load (Function.update σ i a) r) else 0 := by
    unfold playerCost
    rw [Function.update_self, ← sum_filter]
    congr 1
    ext r
    simp [S]
  rw [rosenthalPotential, usedResources_update, hother, hcost, ← neg_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [G.load_update σ i a r]
  by_cases hr : r ∈ G.resources i a
  · simp only [ite_eq_left hr, sum_range_succ]
  · simp only [ite_eq_right hr, add_zero]

/-- Rosenthal's potential reproduces the deviator's payoff change, including
when the old and new actions share resources.

Reference: Rosenthal, *A Class of Games Possessing Pure-Strategy Nash Equilibria* (1973), §2. -/
theorem isExactPotential_rosenthalPotential :
    G.toStrategicGame.IsExactPotential G.rosenthalPotential := by
  intro σ i a
  change ∀ j, G.strategy j at σ
  change G.strategy i at a
  change G.rosenthalPotential (Function.update σ i a) - G.rosenthalPotential σ =
    -G.playerCost (Function.update σ i a) i - -G.playerCost σ i
  have old := G.rosenthalPotential_update σ i (σ i)
  rw [Function.update_eq_self] at old
  rw [G.rosenthalPotential_update σ i a, old, add_sub_add_left_eq_sub]

/-- Every unweighted congestion game with a finite nonempty profile space
and linearly ordered costs has a pure Nash equilibrium.

Reference: Rosenthal, *A Class of Games Possessing Pure-Strategy Nash Equilibria* (1973), §2. -/
theorem exists_isNashEquilibrium [LinearOrder C] [AddRightStrictMono C]
    [Finite G.toStrategicGame.Profile] [Nonempty G.toStrategicGame.Profile] :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  have h := G.isExactPotential_rosenthalPotential.isOrdinalPotential
  exact h.isGeneralizedOrdinalPotential.exists_isNashEquilibrium

end CongestionGame

end

end GameTheoryLib

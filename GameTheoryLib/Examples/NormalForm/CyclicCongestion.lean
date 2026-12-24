module

public import GameTheoryLib.NormalForm.Potential.AffineCongestion

import Mathlib.Tactic.Linarith

/-!
# A congestion game with price of anarchy 5/2

Three players and six resources are arranged in a cycle, and every resource costs its
load. Each player chooses between two resources of their own and three resources of
their neighbours. Both unanimous choices are equilibria, and the second one costs
`5/2` times as much as the first, which is optimal.
-/

namespace GameTheoryLib.Examples.CyclicCongestion

@[expose] public section

/-- The resources are `h i = inl i` and `g i = inr i`. Player `i` uses `h i` and `g i`, or
else `g (i + 1)`, `h (i - 1)` and `h (i + 1)`. The source has such a game for every number
`N ≥ 3` of players, and this is the case `N = 3`.

Reference: Christodoulou & Koutsoupias, *The Price of Anarchy of Finite Congestion Games*
(2005), Theorem 2. -/
def network : CongestionGame (Fin 3) (Fin 3 ⊕ Fin 3) ℚ where
  strategy _ := Bool
  resources i own := if own then {.inl i, .inr i} else {.inr (i + 1), .inl (i - 1), .inl (i + 1)}
  cost _ n := n

/-- Each cost equals the load. -/
theorem hasAffineCosts : network.HasAffineCosts := fun _ =>
  ⟨1, 0, zero_le_one, le_rfl, fun n => by simp [network]⟩

/-- When every player uses their own resources, all loads are one. -/
theorem socialCost_own : network.socialCost (fun _ => true) = 6 := by
  decide +kernel

/-- When every player uses their neighbours' resources, each pays `1 + 2 + 2`. -/
theorem socialCost_neighbours : network.socialCost (fun _ => false) = 15 := by
  decide +kernel

/-- Leaving one's own resources raises the cost from two to `2 + 2 + 2`. -/
theorem isNashEquilibrium_own : network.toStrategicGame.IsNashEquilibrium (fun _ => true) := by
  intro i a
  change Bool at a
  revert i a
  decide +kernel

/-- Returning to one's own resources also costs `3 + 2`, so nobody gains from it.

Reference: Christodoulou & Koutsoupias, *The Price of Anarchy of Finite Congestion Games*
(2005), Theorem 2. -/
theorem isNashEquilibrium_neighbours :
    network.toStrategicGame.IsNashEquilibrium (fun _ => false) := by
  intro i a
  change Bool at a
  revert i a
  decide +kernel

/-- Using one's own resources is optimal. This follows from the `5/2` bound itself. -/
theorem socialCost_own_le (σ : Fin 3 → Bool) :
    network.socialCost (fun _ => true) ≤ network.socialCost σ := by
  have h := hasAffineCosts.socialCost_le_of_isNashEquilibrium isNashEquilibrium_neighbours σ
  rw [socialCost_neighbours] at h
  rw [socialCost_own]
  linarith

/-- The equilibrium costs exactly `5/2` times the optimum, so the bound for affine
congestion games cannot be improved. -/
theorem socialCost_neighbours_eq :
    network.socialCost (fun _ => false) = 5 / 2 * network.socialCost (fun _ => true) := by
  rw [socialCost_neighbours, socialCost_own]
  norm_num

end

end GameTheoryLib.Examples.CyclicCongestion

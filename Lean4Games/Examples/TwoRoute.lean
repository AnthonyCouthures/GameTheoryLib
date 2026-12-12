module

public import Lean4Games.Dynamics.Congestion
public import Mathlib.Algebra.Order.Group.Int

import Lean4Games.Dynamics.Potential
import Mathlib.Data.Fintype.BigOperators

/-!
# Two drivers on parallel roads

Both drivers travel between the same endpoints. Each chooses one of two
roads and pays one unit per driver on that road. We use `Bool` to index the
drivers and also to name the two roads.
-/

namespace Lean4Games.Examples.TwoRoute

@[expose] public section

/-- Each route consists of one road whose cost equals its load. -/
def network : CongestionGame Bool Bool ℤ where
  strategy _ := Bool
  resources _ road := {road}
  cost _ n := n

/-- Each driver maximizes the negative of their travel cost. -/
abbrev game := network.toStrategicGame

/-- The network inherits Rosenthal's exact potential. -/
theorem isExactPotential : game.IsExactPotential network.rosenthalPotential :=
  network.isExactPotential_rosenthalPotential

/-- Sharing a road gives potential `-(1 + 2)`. Splitting gives `-(1 + 1)`. -/
theorem potential_eq (σ : Bool → Bool) :
    network.rosenthalPotential σ = if σ false = σ true then -3 else -2 := by
  simp only [CongestionGame.rosenthalPotential, CongestionGame.load, Fintype.sum_bool,
    network, Finset.mem_singleton]
  cases σ false <;> cases σ true <;> decide

/-- From a shared road, the second driver can strictly improve by switching. -/
theorem switch_improves : game.Improves (fun _ => false) (fun i => i) := by
  refine ⟨true, true, ?_, ?_⟩
  · funext i
    cases i <;> rfl
  · decide

/-- The two profiles that split the drivers across the roads are exactly the
pure Nash equilibria. -/
theorem isNashEquilibrium_iff (σ : Bool → Bool) :
    game.IsNashEquilibrium σ ↔ σ false ≠ σ true := by
  erw [isExactPotential.isOrdinalPotential.isNashEquilibrium_iff σ]
  constructor
  · intro h heq
    have hle := h false (!σ true)
    erw [potential_eq, potential_eq, ite_eq_left heq] at hle
    change (if (!σ true) = σ true then (-3 : ℤ) else -2) ≤ -3 at hle
    cases hroad : σ true <;> rw [hroad] at hle <;> contradiction
  · intro h i a
    erw [potential_eq, potential_eq, ite_eq_right h]
    split <;> decide

end

end Lean4Games.Examples.TwoRoute

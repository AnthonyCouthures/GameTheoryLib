module

public import GameTheoryLib.NormalForm.Potential.Constructions
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The max-cut game

Every player joins one of two sides and collects the weights of their links to the
other side. Links are symmetric pairwise interactions, so the total weight across
the cut is an exact potential. A cut is an equilibrium exactly when every player has
at least half of their total link weight across it.
-/

namespace GameTheoryLib.Examples.MaxCut

@[expose] public section

variable {N U : Type*} [Fintype N]

/-- Player `i` collects `c i j` from every other player `j` on the opposite side. -/
def game [DecidableEq N] [AddCommMonoid U] (c : N → N → U) : StrategicGame N U where
  strategy _ := Bool
  payoff σ i := ∑ j ∈ Finset.univ.erase i, if σ i = σ j then 0 else c i j

/-- The total weight of the links between the two sides. -/
def cutWeight [LinearOrder N] [AddCommMonoid U] (c : N → N → U) (σ : N → Bool) : U :=
  ∑ i, ∑ j with j < i, if σ i = σ j then 0 else c i j

/-- With symmetric weights, the weight of the cut is an exact potential. -/
theorem isExactPotential [LinearOrder N] [AddCommGroup U] {c : N → N → U}
    (hc : ∀ i j, c i j = c j i) : (game c).IsExactPotential (cutWeight c) := by
  have h := StrategicGame.isExactPotential_of_symmetric_interactions (G := game c)
    (fun i j (x y : Bool) => if x = y then 0 else c i j) (fun _ _ => 0)
    (fun i j _ (x y : Bool) => by rw [hc i j]; cases x <;> cases y <;> rfl)
    (fun σ i => (add_zero _).symm)
  simp only [Finset.sum_const_zero, add_zero] at h
  exact h

/-- Every symmetric weighting has a cut that no single player wants to change. The
weights can be negative. -/
theorem exists_isNashEquilibrium [LinearOrder N] [AddCommGroup U] [LinearOrder U]
    [IsOrderedAddMonoid U] {c : N → N → U} (hc : ∀ i j, c i j = c j i) :
    ∃ σ, (game c).IsNashEquilibrium σ := by
  have : Finite (game c).Profile := inferInstanceAs (Finite (N → Bool))
  have : Nonempty (game c).Profile := inferInstanceAs (Nonempty (N → Bool))
  exact (isExactPotential hc).isOrdinalPotential.isGeneralizedOrdinalPotential
    |>.exists_isNashEquilibrium

/-- A cut is an equilibrium if and only if every player has at least half of their
total link weight across it. Symmetry is not needed here. -/
theorem isNashEquilibrium_iff [DecidableEq N] [AddCommGroup U] [LinearOrder U]
    [IsOrderedAddMonoid U] (c : N → N → U) (σ : N → Bool) :
    (game c).IsNashEquilibrium σ ↔
      ∀ i, ∑ j ∈ Finset.univ.erase i, c i j ≤ 2 • (game c).payoff σ i := by
  have hflip (i : N) : (game c).payoff (Function.update σ i (!σ i)) i =
      ∑ j ∈ Finset.univ.erase i, c i j - (game c).payoff σ i := by
    change (∑ j ∈ Finset.univ.erase i,
      if Function.update σ i (!σ i) i = Function.update σ i (!σ i) j then 0 else c i j) =
        _ - ∑ j ∈ Finset.univ.erase i, if σ i = σ j then 0 else c i j
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    cases σ i <;> cases σ j <;> simp
  have hiff (i : N) : (game c).payoff (Function.update σ i (!σ i)) i ≤ (game c).payoff σ i ↔
      ∑ j ∈ Finset.univ.erase i, c i j ≤ 2 • (game c).payoff σ i := by
    rw [hflip, sub_le_iff_le_add, ← two_nsmul]
  refine ⟨fun h i => (hiff i).mp (h i (!σ i)), fun h i a => ?_⟩
  change Bool at a
  change (game c).payoff (Function.update σ i a) i ≤ (game c).payoff σ i
  by_cases ha : a = σ i
  · rw [ha]
    exact (congrArg (fun τ => (game c).payoff τ i) (Function.update_eq_self i σ)).le
  · rw [Bool.eq_not.mpr ha]
    exact (hiff i).mpr (h i)

end

end GameTheoryLib.Examples.MaxCut

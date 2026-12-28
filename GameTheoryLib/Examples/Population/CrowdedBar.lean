module

public import GameTheoryLib.Population.Defs

import Mathlib.Tactic.Linarith

/-!
# A population game without an equilibrium

Everybody chooses between a bar, action `true`, and staying at home, action `false`. The bar is
better than staying at home if at most half of the population goes there. Otherwise, staying at home
is better. This payoff is not continuous in the state, and the game has no Nash equilibrium. If at
most half of the population goes, everybody wants to go. If more people go, nobody wants to.
-/

namespace GameTheoryLib.Examples.CrowdedBar

@[expose] public section

open Convexity

open Classical in
/-- The bar pays `1` if at most half of the population goes there, and `-1` otherwise. Staying at
home pays `0`. -/
noncomputable def game : PopulationGame Bool where
  payoff x
    | true => if x.weights true ≤ 1 / 2 then 1 else -1
    | false => 0

/-- Without continuous payoffs, a population game with two actions need not have a Nash
equilibrium. -/
theorem not_isNashEquilibrium (x : StdSimplex ℝ Bool) : ¬ game.IsNashEquilibrium x := by
  intro h
  rw [PopulationGame.isNashEquilibrium_iff_forall_mem_support] at h
  have htotal : x.weights true + x.weights false = 1 := by
    simpa [Finsupp.sum_fintype] using x.total
  by_cases hx : x.weights true ≤ 1 / 2
  · have h₁ := h false (Finsupp.mem_support_iff.mpr (by linarith)) true
    simp only [game, hx, ite_true] at h₁
    linarith
  · have h₁ := h true (Finsupp.mem_support_iff.mpr (by linarith)) false
    simp only [game, hx, ite_false] at h₁
    linarith

end

end GameTheoryLib.Examples.CrowdedBar

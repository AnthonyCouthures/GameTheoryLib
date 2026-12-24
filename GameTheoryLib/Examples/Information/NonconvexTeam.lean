module

public import GameTheoryLib.Information.Teams.Radner

import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.LinearCombination

/-!
# A smooth team with a profitable joint move

For the cost `(ab - 1)²`, either agent acting alone against zero pays one.
Moving together to one eliminates the loss despite separate convexity.
-/

namespace GameTheoryLib.Examples.NonconvexTeam

@[expose] public section

open Convexity

/-- Two agents without information choose real actions in one deterministic state. -/
noncomputable def team : StaticTeam Bool Unit (fun _ => Unit) (fun _ => ℝ) where
  prior := .single ()
  signal _ := id
  admissible _ := Set.univ
  cost _ x := (x false * x true - 1) ^ 2

@[simp]
theorem expectedCost (γ : Bool → Unit → ℝ) :
    team.expectedCost γ = (γ false () * γ true () - 1) ^ 2 := by
  simp [StaticTeam.expectedCost, StaticTeam.actionsAt, team]

/-- With the other rule fixed, either agent faces a convex quadratic. -/
theorem convexOn_unilateral (γ : Bool → Unit → ℝ) (i : Bool) :
    ConvexOn ℝ Set.univ (fun δ => team.expectedCost (Function.update γ i δ)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hs (c : ℝ) :
      ((a * x () + b * y ()) * c - 1) ^ 2 ≤
        a * (x () * c - 1) ^ 2 + b * (y () * c - 1) ^ 2 := by
    rw [show (a * x () + b * y ()) * c - 1 =
      a * (x () * c - 1) + b * (y () * c - 1) by linear_combination hab]
    exact even_two.convexOn_pow.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  cases i
  · simpa only [expectedCost, Function.update_self, Function.update_of_ne
      (Ne.symm Bool.false_ne_true), Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hs (γ true ())
  · simpa only [expectedCost, Function.update_self, Function.update_of_ne Bool.false_ne_true,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (γ false ())] using hs (γ false ())

/-- Smoothness holds everywhere, including at the bad profile. -/
theorem differentiable_expectedCost : Differentiable ℝ team.expectedCost := by
  intro γ
  apply team.differentiableAt_expectedCost
  intro ω _
  simp only [team]
  fun_prop

/-- A unilateral deviation from zero leaves the cost equal to one. -/
theorem zero_isPersonByPersonOptimal : team.IsPersonByPersonOptimal 0 := by
  refine ⟨fun _ => Set.mem_univ _, fun i δ _ => ?_⟩
  cases i <;> simp

/-- Both agents switching to one lowers the cost from one to zero. -/
theorem joint_improvement : team.expectedCost 1 < team.expectedCost 0 := by
  simp

/-- The origin fails global optimality. -/
theorem zero_not_isTeamOptimal : ¬ team.IsTeamOptimal 0 :=
  fun h => joint_improvement.not_ge (isMinOn_iff.mp h.2 1 (fun _ => Set.mem_univ _))

/-- Radner's criterion would rule out this joint improvement under joint convexity. -/
theorem not_convexOn_expectedCost : ¬ ConvexOn ℝ team.feasible team.expectedCost := by
  intro hc
  exact zero_not_isTeamOptimal ((team.isPersonByPersonOptimal_iff_isTeamOptimal hc
    (differentiable_expectedCost 0).differentiableWithinAt).mp zero_isPersonByPersonOptimal)

end

end GameTheoryLib.Examples.NonconvexTeam

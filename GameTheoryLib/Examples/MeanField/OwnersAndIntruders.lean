module

public import GameTheoryLib.Examples.Population.HawkDove
public import GameTheoryLib.MeanField.Population

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hawks and doves that know who came first

Two animals fight over a territory, with the payoffs of the first game in
`GameTheoryLib.Examples.Population.HawkDove`. Without more information, the only equilibrium has
one dove for every four hawks, and the average payoff is `12 / 5`.

Now one animal is the owner and the other is the intruder. Each animal is in both roles equally
often, and it knows its role. This is a mean field game with one decision time and two initial
states. Suppose that everybody follows a plan in which owners and intruders behave differently. For
example, owners fight and intruders give way. This plan is evolutionarily stable, and the average
payoff is `5`. The opposite plan is stable too, so the roles only have to break the symmetry.

The idea is due to Maynard Smith & Parker, *The Logic of Asymmetric Contests* (1976), who call the
first plan "bourgeois". The statements here were not compared with their paper.
-/

namespace GameTheoryLib.Examples.OwnersAndIntruders

@[expose] public section

open Convexity MathlibExtras MeanFieldGame PopulationGame HawkDove

/-- Without roles, a policy is an equilibrium if and only if it plays dove with probability
`1 / 5`. -/
theorem isEquilibrium_without_roles_iff {π : Policy 0 Unit (Fin 2)} :
    (matching descendants).toMeanFieldGame.IsEquilibrium π ↔ π 0 () = balance := by
  rw [isEquilibrium_toMeanFieldGame_iff]
  refine ⟨isGloballyEvolutionarilyStable_balance.eq_of_isNashEquilibrium, fun h => ?_⟩
  rw [h]
  exact isNashEquilibrium_balance

/-- Without roles, the average payoff in equilibrium is `12 / 5`. -/
theorem groupPayoff_balance : (matching descendants).groupPayoff balance balance = 12 / 5 := by
  simp only [groupPayoff, matching, iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  simp [balance, StdSimplex.duple, descendants]
  norm_num

/-- The game with roles. The state is `true` for owners and `false` for intruders, and an animal
meets an opponent in the other role. Half of the population is in this role, which explains the
factor `2`. -/
noncomputable def game : MeanFieldGame 0 Bool (Fin 2) where
  initial := .duple true false (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  transition t := t.elim0
  payoff _ role a ν := 2 * ∑ b, ν.weights (!role, b) * descendants a b

private theorem initial_weights (role : Bool) : game.initial.weights role = 1 / 2 := by
  cases role <;> simp [game, StdSimplex.duple]

/-- The payoff of the plan `f` if everybody else uses the plan `g`. -/
theorem payoff_single (f g : Bool → Fin 2) : game.toPopulationGame.payoff (.single g) f =
    (descendants (f true) (g false) + descendants (f false) (g true)) / 2 := by
  have h (role : Bool) (a : Fin 2) :
      game.payoff 0 role a (game.flow (planPolicy (.single g)) 0) = descendants a (g !role) := by
    change 2 * ∑ b, (game.flow (planPolicy (.single g)) 0).weights (!role, b) * _ = _
    simp only [flow_zero, planPolicy_single, joint_weights, initial_weights]
    simp [Finsupp.single_apply]
  simp only [toPopulationGame, h, iConvexComb_eq_univ_sum, initial_weights, Fintype.sum_bool,
    Bool.not_true, Bool.not_false]
  ring

private theorem continuous_payoff (f : Bool → Fin 2) :
    Continuous fun y => game.toPopulationGame.payoff y f :=
  continuous_payoff_toPopulationGame (fun role _ => continuous_const.mul
    (continuous_finsetSum _ fun b _ =>
      (StdSimplex.continuous_weights_apply ℝ (!role, b)).mul continuous_const)) f

/-- If owners and intruders behave differently, no other plan is as good against the plan that
everybody uses. So this state is evolutionarily stable. -/
theorem isEvolutionarilyStable_of_ne {g : Bool → Fin 2} (hg : g true ≠ g false) :
    game.toPopulationGame.IsEvolutionarilyStable (.single g) := by
  refine isEvolutionarilyStable_single continuous_payoff fun f hf => ?_
  rw [payoff_single, payoff_single]
  have hne : f true ≠ g true ∨ f false ≠ g false := by
    by_contra! h
    exact hf (funext fun role => by cases role <;> simp [h])
  revert hg hne
  generalize f true = a, f false = b, g true = c, g false = d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [descendants]

/-- If owners and intruders behave differently, the plan that everybody uses is an equilibrium of
the mean field game. -/
theorem isEquilibrium_of_ne {g : Bool → Fin 2} (hg : g true ≠ g false) :
    game.IsEquilibrium fun _ role => .single (g role) := by
  rw [← planPolicy_single, ← isNashEquilibrium_toPopulationGame_iff]
  exact (isEvolutionarilyStable_of_ne hg).isNashEquilibrium continuous_payoff

/-- If owners and intruders behave differently, the average payoff is `5`. -/
theorem groupPayoff_of_ne {g : Bool → Fin 2} (hg : g true ≠ g false) :
    game.toPopulationGame.groupPayoff (.single g) (.single g) = 5 := by
  rw [groupPayoff_single, payoff_single]
  revert hg
  generalize g true = c, g false = d
  fin_cases c <;> fin_cases d <;> norm_num [descendants]

end

end GameTheoryLib.Examples.OwnersAndIntruders

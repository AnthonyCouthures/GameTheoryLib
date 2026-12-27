module

public import GameTheoryLib.Population.Convergence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Doves and hawks

Two animals meet and fight over a territory. A dove, action `0`, gives way to a hawk, action `1`.
The payoffs are the expected numbers of descendants.

In the first game, two hawks hurt each other. One dove for every four hawks is the only state that
is a Nash equilibrium, and it is globally evolutionarily stable. In the second game, a dove earns
more against a dove, and all other payoffs are the same. Then a population of hawks is a Nash
equilibrium, but it is not evolutionarily stable.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Examples 5.61, 5.62 and 5.67. The
source shows that the mixture is an evolutionarily stable strategy. Global stability and the
convergence of the replicator dynamics are added here.
-/

namespace GameTheoryLib.Examples.HawkDove

@[expose] public section

open Convexity MathlibExtras PopulationGame

private theorem total (x : MixedStrategy (Fin 2)) : x.weights 0 + x.weights 1 = 1 := by
  simp [← Fin.sum_univ_two]

private theorem ext_zero {x y : MixedStrategy (Fin 2)} (h : x.weights 0 = y.weights 0) :
    x = y := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  fin_cases i
  · exact h
  · change x.weights 1 = y.weights 1
    linarith [total x, total y]

private theorem groupPayoff_eq (u : Fin 2 → Fin 2 → ℝ) (y x : MixedStrategy (Fin 2)) :
    (matching u).groupPayoff y x =
      y.weights 0 * (x.weights 0 * u 0 0 + x.weights 1 * u 0 1) +
        y.weights 1 * (x.weights 0 * u 1 0 + x.weights 1 * u 1 1) := by
  simp only [groupPayoff, matching, iConvexComb_eq_univ_sum, Fin.sum_univ_two]

/-- The number of descendants of an animal, given both types. -/
def descendants : Fin 2 → Fin 2 → ℝ := ![![4, 2], ![8, 1]]

/-- One dove for every four hawks. -/
noncomputable def balance : MixedStrategy (Fin 2) :=
  .duple 0 1 (s := 1 / 5) (t := 4 / 5) (by norm_num) (by norm_num) (by norm_num)

private theorem balance_weights : balance.weights 0 = 1 / 5 ∧ balance.weights 1 = 4 / 5 := by
  simp [balance, StdSimplex.duple]

/-- One dove for every four hawks is globally evolutionarily stable. In the state `y`, a group with
these shares earns `(5 * y₀ - 1) ^ 2 / 5` more than the population. -/
theorem isGloballyEvolutionarilyStable_balance :
    (matching descendants).IsGloballyEvolutionarilyStable balance := by
  intro y hy
  have h₀ : y.weights 0 ≠ 1 / 5 := fun h => hy (ext_zero (h.trans balance_weights.1.symm))
  have h₁ : y.weights 1 = 1 - y.weights 0 := by linarith [total y]
  rw [groupPayoff_eq, groupPayoff_eq, balance_weights.1, balance_weights.2, h₁]
  simp only [descendants, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h₀)]

/-- One dove for every four hawks is a Nash equilibrium. -/
theorem isNashEquilibrium_balance : (matching descendants).IsNashEquilibrium balance :=
  isGloballyEvolutionarilyStable_balance.isEvolutionarilyStable.isNashEquilibrium
    (continuous_payoff_matching _)

/-- If there are doves and hawks at time `0`, then the replicator dynamics lead to one dove for
every four hawks. -/
theorem tendsto_balance {x : ℝ → MixedStrategy (Fin 2)}
    (hx : (matching descendants).IsReplicatorSolution x) (h₀ : ∀ a, 0 < (x 0).weights a) :
    Filter.Tendsto x Filter.atTop (nhds balance) :=
  isGloballyEvolutionarilyStable_balance.tendsto (continuous_payoff_matching _) hx
    fun a _ => h₀ a

/-- Doves earn more when they meet each other, and all other payoffs are the same. -/
def friendly : Fin 2 → Fin 2 → ℝ := ![![4, 2], ![2, 2]]

/-- A population of hawks is a Nash equilibrium of the second game. -/
theorem isNashEquilibrium_hawks : (matching friendly).IsNashEquilibrium (.single 1) := by
  intro y
  rw [groupPayoff_eq, groupPayoff_eq]
  simp [friendly]
  linarith [total y]

/-- A population of hawks is not evolutionarily stable in the second game. A few doves earn more
than the hawks. -/
theorem not_isEvolutionarilyStable_hawks :
    ¬ (matching friendly).IsEvolutionarilyStable (.single 1) := by
  rw [isEvolutionarilyStable_matching_iff, resistsMutants_matching_iff]
  rintro ⟨-, h⟩
  have h₁ := h (.single 0) (fun h => by simpa using StdSimplex.single_injective h) ?_
  · rw [groupPayoff_eq, groupPayoff_eq] at h₁
    norm_num [friendly] at h₁
  · rw [groupPayoff_eq, groupPayoff_eq]
    norm_num [friendly]

end

end GameTheoryLib.Examples.HawkDove

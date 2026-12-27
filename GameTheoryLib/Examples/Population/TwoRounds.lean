module

public import GameTheoryLib.Population.Dominance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Elimination in two rounds

The action `1` always earns more than the action `0`. The action `2` earns more than the action `1`
only against the actions `1` and `2`. So the action `1` is dominated only after the action `0` has
been removed. If all actions are in use at time `0`, the replicator dynamics lead to a population
that only uses the action `2`.
-/

namespace GameTheoryLib.Examples.TwoRounds

@[expose] public section

open Convexity Filter MathlibExtras PopulationGame Set
open scoped Topology

/-- The payoff of the first action against the second one. -/
def payoffs : Fin 3 → Fin 3 → ℝ := ![![0, 0, 0], ![3, 1, 1], ![0, 2, 2]]

private theorem payoff_eq (x : MixedStrategy (Fin 3)) (a : Fin 3) :
    (matching payoffs).payoff x a = x.weights 0 * payoffs a 0 + x.weights 1 * payoffs a 1 +
      x.weights 2 * payoffs a 2 := by
  simp only [matching, iConvexComb_eq_univ_sum, Fin.sum_univ_three]

private theorem total (x : MixedStrategy (Fin 3)) :
    x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
  simp [← Fin.sum_univ_three]

/-- Iterated elimination removes all actions except `2`. -/
theorem isEliminated_compl : (matching payoffs).IsEliminated {2}ᶜ := by
  have h₀ : (matching payoffs).IsEliminated {0} := by
    rw [← insert_empty_eq]
    refine .insert (.single 1) .empty fun y _ => ?_
    rw [groupPayoff_single, payoff_eq, payoff_eq]
    norm_num [payoffs]
    linarith [total y, y.weights_nonneg 0]
  have h₁ : (matching payoffs).IsEliminated {1, 0} := by
    refine .insert (.single 2) h₀ fun y hy => ?_
    have hy₀ : y.weights 0 = 0 := hy 0 (mem_singleton 0)
    rw [groupPayoff_single, payoff_eq, payoff_eq, hy₀]
    norm_num [payoffs]
    linarith [total y]
  convert h₁ using 1
  ext a
  fin_cases a <;> simp

/-- Without elimination, the action `1` is not dominated. It is the only best reply to `0`. -/
theorem payoff_lt_one (a : Fin 3) (ha : a ≠ 1) :
    (matching payoffs).payoff (.single 0) a < (matching payoffs).payoff (.single 0) 1 := by
  rw [payoff_eq, payoff_eq]
  fin_cases a
  · norm_num [payoffs]
  · exact absurd rfl ha
  · norm_num [payoffs]

/-- If all actions are in use at time `0`, then in the long run everybody uses the action `2`. -/
theorem tendsto_two {x : ℝ → MixedStrategy (Fin 3)}
    (hx : (matching payoffs).IsReplicatorSolution x) (h₀ : ∀ a, 0 < (x 0).weights a) :
    Tendsto x atTop (𝓝 (.single 2)) :=
  hx.tendsto_single (continuous_payoff_matching _) h₀ isEliminated_compl

end

end GameTheoryLib.Examples.TwoRounds

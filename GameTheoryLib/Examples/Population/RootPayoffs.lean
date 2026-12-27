module

public import GameTheoryLib.Population.Stability

import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A stable equilibrium that can be invaded

There are three actions with the payoffs `0`, `3 * √x₂ - x₁` and `-1` in the state `x`. If everybody
uses the action `0`, this is a Nash equilibrium. The only alternative best replies mix the actions
`0` and `1`, and they lose against the action `0`. But in a state close to the equilibrium, a small
share of the agents can also use the action `2`. This raises the payoff of the action `1` so much
that the average payoff exceeds the payoff of the action `0`. So the equilibrium is not
evolutionarily stable.

The payoffs are continuous, but not Lipschitz. Sandholm (2015), Theorem 13.8, says that the
conditions (13.34) and (13.36) are equivalent for population games, which have continuous payoffs
there. The example shows that this needs a stronger assumption, such as Lipschitz payoffs.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.8.
-/

namespace GameTheoryLib.Examples.RootPayoffs

@[expose] public section

open Convexity MathlibExtras PopulationGame
open scoped Topology

/-- The action `2` helps the action `1`, with an infinite slope at `0`. -/
noncomputable def game : PopulationGame (Fin 3) where
  payoff x := ![0, 3 * √(x.weights 2) - x.weights 1, -1]

/-- The payoffs are continuous in the state. -/
theorem continuous_payoff (a : Fin 3) : Continuous fun x => game.payoff x a := by
  have h (i : Fin 3) := StdSimplex.continuous_weights_apply ℝ i
  fin_cases a
  · exact continuous_const
  · exact (continuous_const.mul (h 2).sqrt).sub (h 1)
  · exact continuous_const

private theorem groupPayoff_eq (y x : MixedStrategy (Fin 3)) : game.groupPayoff y x =
    y.weights 1 * (3 * √(x.weights 2) - x.weights 1) - y.weights 2 := by
  rw [groupPayoff_eq_sum, Fin.sum_univ_three]
  change y.weights 0 * 0 + y.weights 1 * (3 * √(x.weights 2) - x.weights 1) + y.weights 2 * -1 = _
  ring

/-- Everybody uses the action `0`. -/
noncomputable def state : MixedStrategy (Fin 3) := .single 0

private theorem state_weights : state.weights 1 = 0 ∧ state.weights 2 = 0 := by
  simp [state]

/-- The state is a Nash equilibrium. -/
theorem isNashEquilibrium_state : game.IsNashEquilibrium state := by
  intro y
  rw [groupPayoff_eq, groupPayoff_eq, state_weights.1, state_weights.2]
  simp

/-- The state beats every alternative best reply `y` in the state `y`. -/
theorem groupPayoff_lt_of_eq {y : MixedStrategy (Fin 3)} (hy : y ≠ state)
    (h : game.groupPayoff y state = game.groupPayoff state state) :
    game.groupPayoff y y < game.groupPayoff state y := by
  rw [groupPayoff_eq, groupPayoff_eq, state_weights.1, state_weights.2] at h ⊢
  have h₂ : y.weights 2 = 0 := by simpa using h
  have h₁ : y.weights 1 ≠ 0 := by
    intro h₁
    refine hy (StdSimplex.support_weights_eq_singleton.mp ?_)
    refine (Finsupp.support_eq_singleton.mpr ⟨?_, ?_⟩)
    · intro h₀
      have := StdSimplex.total_of_fintype y
      rw [Fin.sum_univ_three, h₀, h₁, h₂] at this
      norm_num at this
    · ext i
      fin_cases i <;> simp [h₁, h₂]
  rw [h₂, Real.sqrt_zero]
  nlinarith [sq_pos_of_ne_zero h₁]

/-- The state is not evolutionarily stable. In the state `(1 - s - s², s, s²)`, the average payoff
is `s²`, and the action `0` yields nothing. -/
theorem not_isEvolutionarilyStable_state : ¬ game.IsEvolutionarilyStable state := by
  intro h
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff] at h
  obtain ⟨δ, hδ, h⟩ := (nhds_basis_weights state).eventually_iff.mp h
  let s : ℝ := min (δ / 3) (1 / 2)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hs₁ : s ≤ 1 / 2 := min_le_right _ _
  have hs₂ : s ≤ δ / 3 := min_le_left _ _
  have hs₃ : s ^ 2 ≤ s := by nlinarith
  let y : MixedStrategy (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm ![1 - s - s ^ 2, s, s ^ 2]
      nonneg := fun i => by
        fin_cases i
        · change 0 ≤ 1 - s - s ^ 2
          nlinarith
        · exact hs.le
        · exact sq_nonneg s
      total := by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_three]
        change 1 - s - s ^ 2 + s + s ^ 2 = 1
        ring }
  have y₀ : y.weights 0 = 1 - s - s ^ 2 := rfl
  have y₁ : y.weights 1 = s := rfl
  have y₂ : y.weights 2 = s ^ 2 := rfl
  have hy : y ≠ state := fun hy => hs.ne' (y₁.symm.trans (hy ▸ state_weights.1))
  have h₁ := h (x := y) (fun i => ?_) hy
  · rw [groupPayoff_eq, groupPayoff_eq, state_weights.1, state_weights.2, y₁, y₂,
      Real.sqrt_sq hs.le] at h₁
    nlinarith
  · fin_cases i
    · change |y.weights 0 - state.weights 0| < δ
      rw [y₀, abs_lt]
      constructor <;> simp [state] <;> nlinarith
    · change |y.weights 1 - state.weights 1| < δ
      rw [y₁, state_weights.1, sub_zero, abs_of_pos hs]
      linarith
    · change |y.weights 2 - state.weights 2| < δ
      rw [y₂, state_weights.2, sub_zero, abs_of_nonneg (sq_nonneg s)]
      linarith

end

end GameTheoryLib.Examples.RootPayoffs

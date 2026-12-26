module

public import GameTheoryLib.NormalForm.MixedStrategy

/-!
# Discounted stochastic games with any number of players

All players observe the current state and act simultaneously. Each player has
their own payoff, which they maximize. The actions decide together how the
state moves. Everyone discounts at the same rate, and the discounted sum is
unnormalized. The zero-sum model `ZeroSumStochasticGame` has costs instead.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity

/-- Payoffs, a conditional distribution of the next state and a discount factor
in `[0, 1)`. Finiteness is imposed by the results that need it.

The source fixes a distribution of the first state and bounds payoffs by one.
Here the first state is a parameter of each value and payoffs are arbitrary.
A player has the same actions in every state.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), §2. -/
structure StochasticGame (N S : Type*) (A : N → Type*) where
  /-- Payoff of each player at one stage. -/
  payoff : S → (∀ i, A i) → N → ℝ
  /-- State distribution given the current state and all actions. -/
  transition : S → (∀ i, A i) → StdSimplex ℝ S
  /-- Weight applied to each successive continuation. -/
  discount : ℝ
  /-- The discount preserves the direction of payoff comparisons. -/
  discount_nonneg : 0 ≤ discount
  /-- The discount is strictly less than one. -/
  discount_lt_one : discount < 1

namespace StochasticGame

variable {N S : Type*} {A : N → Type*}

/-- One stationary policy per player: a mixed action in each state, whatever
the date and the past. -/
abbrev Policy (S : Type*) (A : N → Type*) := ∀ i, S → MixedStrategy (A i)

variable (G : StochasticGame N S A)

/-- The one-stage game played at a state, without any continuation. -/
def stateGame (s : S) : StrategicGame N ℝ where
  strategy := A
  payoff := G.payoff s

/-- One-stage game in which player `i` also receives the discounted expected
continuation `v · i`. It plays the role of `ZeroSumStochasticGame.auxiliary`. -/
noncomputable def auxiliary (v : S → N → ℝ) (s : S) : StrategicGame N ℝ where
  strategy := A
  payoff a i := G.payoff s a i + G.discount * (G.transition s a).iConvexComb fun y => v y i

/-- The discount factor has absolute value less than one, as the series lemmas require. -/
theorem abs_discount_lt_one : |G.discount| < 1 := by
  rw [abs_of_nonneg G.discount_nonneg]
  exact G.discount_lt_one

end StochasticGame

end

end GameTheoryLib

module

public import GameTheoryLib.MathlibExtras.DiscountedSum
public import GameTheoryLib.Repeated.Stochastic.NPlayer.Defs

import Mathlib.Tactic.Ring

/-!
# Values of stationary policies

Stationary policies turn the state into a Markov chain. A player's value is the
discounted sum of their expected stage payoffs along this chain. The values
are the only solution of the one-step equations, so a candidate can be
verified state by state. Action sets may be infinite.
-/

namespace GameTheoryLib.StochasticGame

public section

open Convexity MathlibExtras

variable {N S : Type*} {A : N → Type*} [Fintype N] [DecidableEq N]
  (G : StochasticGame N S A) (π : Policy S A)

/-- Distribution of the next state when all players draw their actions independently. -/
@[expose] noncomputable def nextState (s : S) : StdSimplex ℝ S :=
  (independentProduct fun j => π j s).iConvexComb (G.transition s)

/-- Player `i`'s expected discounted payoff from state `s` under stationary policies.

The source defines it as an expectation over paths. See `discountedPayoff_stationary`.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), §2, equation (1). -/
@[expose] noncomputable def value (s : S) (i : N) : ℝ :=
  discountedSum (G.nextState π) G.discount
    (fun y => (G.stateGame y).expectedPayoff (fun j => π j y) i) s

/-- Expected payoff with a continuation: stage payoff now, discounted mean of `v` afterwards. -/
theorem expectedPayoff_auxiliary (v : S → N → ℝ) (s : S) (i : N) :
    (G.auxiliary v s).expectedPayoff (fun j => π j s) i =
      (G.stateGame s).expectedPayoff (fun j => π j s) i +
        G.discount * (G.nextState π s).iConvexComb fun y => v y i := by
  rw [nextState, ← iConvexComb_assoc, iConvexComb_independentProduct]
  simp only [StrategicGame.expectedPayoff, auxiliary, stateGame, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

/-- Payoffs bounded by `R` give values bounded by `R / (1 - β)`. -/
theorem abs_value_le {R : ℝ} (hR : ∀ s a i, |G.payoff s a i| ≤ R) (s : S) (i : N) :
    |G.value π s i| ≤ R / (1 - G.discount) := by
  have h := abs_discountedSum_le (P := G.nextState π) G.abs_discount_lt_one
    (f := fun y => (G.stateGame y).expectedPayoff (fun j => π j y) i) (C := R) (fun y => ?_) s
  · rwa [abs_of_nonneg G.discount_nonneg] at h
  let p := independentProduct fun j => π j y
  have he : (G.stateGame y).expectedPayoff (fun j => π j y) i =
      p.iConvexComb fun a => G.payoff y a i := (iConvexComb_independentProduct _ _).symm
  rw [he, abs_le]
  constructor
  · have h := iConvexComb_le_add p (f := fun _ => -R) (g := fun a => G.payoff y a i) (c := 0)
      fun a _ => by simpa only [add_zero] using (abs_le.mp (hR y a i)).1
    simpa only [add_zero, iConvexComb_const] using h
  · have h := iConvexComb_le_add p (f := fun a => G.payoff y a i) (g := fun _ => R) (c := 0)
      fun a _ => by simpa only [add_zero] using (abs_le.mp (hR y a i)).2
    simpa only [add_zero, iConvexComb_const] using h

variable [Finite S]

/-- A player's value is their expected payoff now plus the discounted value of the next state.

Reference: Shapley, *Stochastic Games* (1953), for the zero-sum case. -/
theorem value_eq (s : S) (i : N) :
    G.value π s i = (G.auxiliary (G.value π) s).expectedPayoff (fun j => π j s) i := by
  rw [expectedPayoff_auxiliary]
  exact discountedSum_eq G.abs_discount_lt_one _ s

/-- To identify the values, it suffices to check the one-step equations. -/
theorem value_eq_of_auxiliary_eq {v : S → N → ℝ}
    (h : ∀ s i, (G.auxiliary v s).expectedPayoff (fun j => π j s) i = v s i) :
    G.value π = v := by
  funext s i
  refine (congrFun
    (eq_discountedSum (v := fun y => v y i) G.abs_discount_lt_one fun y => ?_) s).symm
  rw [← h y i, expectedPayoff_auxiliary]

end

end GameTheoryLib.StochasticGame

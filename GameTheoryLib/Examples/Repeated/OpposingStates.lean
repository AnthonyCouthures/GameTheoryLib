module

public import GameTheoryLib.Repeated.Stochastic.NPlayer.Value

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two players who prefer opposite states

Players and states are both `false` and `true`. Player `i` earns two in state
`i` and nothing in the other state, whatever the actions. The state changes
exactly when the two actions differ. A player who mixes equally in every state
makes the next state a fair coin flip, and the other player cannot change any value.
-/

namespace GameTheoryLib.Examples.OpposingStates

public section

open Convexity MathlibExtras StochasticGame

variable (b : Set.Ico (0 : ℝ) 1)

/-- Payoffs ignore the actions, which only move the state.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Example 1. -/
@[expose] noncomputable def game : StochasticGame Bool Bool (fun _ => Bool) where
  payoff s _ i := if s = i then 2 else 0
  transition s a := .single (s ^^ (a false ^^ a true))
  discount := b.val
  discount_nonneg := b.property.1
  discount_lt_one := b.property.2

/-- Both players always choose `false`, so the state never changes. -/
@[expose] noncomputable def stay : Policy Bool (fun _ : Bool => Bool) := fun _ _ => .single false

private theorem mean_nextState (π : Policy Bool (fun _ : Bool => Bool)) (s : Bool) (f : Bool → ℝ) :
    ((game b).nextState π s).iConvexComb f =
      ∑ x, ∑ y, (π false s).weights x * (π true s).weights y * f (s ^^ (x ^^ y)) := by
  rw [nextState, ← iConvexComb_assoc]
  simp only [game, iConvexComb_single]
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp),
    ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp [Equiv.boolArrowEquivProd, mul_comm]

private theorem auxiliary_eq (π : Policy Bool (fun _ : Bool => Bool)) (v : Bool → Bool → ℝ)
    (s i : Bool) :
    ((game b).auxiliary v s).expectedPayoff (fun j => π j s) i = (if s = i then 2 else 0) +
      b.val * ∑ x, ∑ y, (π false s).weights x * (π true s).weights y * v (s ^^ (x ^^ y)) i := by
  rw [expectedPayoff_auxiliary, mean_nextState]
  congr 1
  exact (iConvexComb_independentProduct (fun j => π j s)
    fun _ => if s = i then (2 : ℝ) else 0).symm.trans (iConvexComb_const _ _)

/-- If the state never changes, a player collects two forever or nothing at all. -/
theorem value_stay (s i : Bool) :
    (game b).value stay s i = if s = i then 2 / (1 - b.val) else 0 := by
  have hb : 1 - b.val ≠ 0 := (sub_pos.mpr b.property.2).ne'
  refine congrFun (congrFun ((game b).value_eq_of_auxiliary_eq stay
    (v := fun s i => if s = i then 2 / (1 - b.val) else 0) fun s i => ?_) s) i
  rw [auxiliary_eq]
  cases s <;> cases i <;> simp [stay, Finsupp.single_apply] <;> field_simp <;> ring

/-- One player who mixes equally in every state fixes all values. Player `i` earns
the current payoff and then two in half of the remaining periods on average. -/
theorem value_of_fair {π : Policy Bool (fun _ : Bool => Bool)} {k : Bool}
    (hk : ∀ s, π k s = .barycenter) (s i : Bool) :
    (game b).value π s i = (if s = i then 2 else 0) + b.val / (1 - b.val) := by
  have hb : 1 - b.val ≠ 0 := (sub_pos.mpr b.property.2).ne'
  refine congrFun (congrFun ((game b).value_eq_of_auxiliary_eq π
    (v := fun s i => (if s = i then 2 else 0) + b.val / (1 - b.val)) fun s i => ?_) s) i
  rw [auxiliary_eq]
  have ht (j : Bool) : (π j s).weights false = 1 - (π j s).weights true := by
    have h := (π j s).total_of_fintype
    rw [Fintype.sum_bool] at h
    linarith
  have hf (x : Bool) : (π k s).weights x = 1 / 2 := by
    rw [hk s, StdSimplex.weights_barycenter_apply]
    norm_num
  cases k <;> cases s <;> cases i <;> simp [ht, hf] <;> field_simp <;> ring

end

end GameTheoryLib.Examples.OpposingStates

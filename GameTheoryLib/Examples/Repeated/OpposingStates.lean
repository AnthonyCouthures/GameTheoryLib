module

public import GameTheoryLib.Repeated.Stochastic.NPlayer.MarkovPotential

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two players who prefer opposite states

Players and states are both `false` and `true`. Player `i` earns two in state
`i` and nothing in the other state, whatever the actions. The state changes
exactly when the two actions differ. A player who mixes equally in every state
makes the next state a fair coin flip, and the other player cannot change any value.

Payoffs ignore the actions, so the game at each state has a constant potential.
With a positive discount factor, the players still disagree on the next state. No
deterministic policy is a Nash policy, so there is no Markov potential.
-/

namespace GameTheoryLib.Examples.OpposingStates

public section

open Convexity MathlibExtras StochasticGame

variable (b : Set.Ico (0 : ℝ) 1)

/-- Payoffs ignore the actions, which only move the state. The payoff of two is above the bound
of one that the source sets for all payoffs.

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

/-- If both players mix equally in every state, neither can gain. -/
theorem isNashPolicy_fair : (game b).IsNashPolicy fun _ _ => .barycenter := by
  intro s i (q : Bool → MixedStrategy Bool)
  change (game b).value (Function.update (fun _ _ => .barycenter) i q) s i ≤
    (game b).value (fun _ _ => .barycenter) s i
  exact ((value_of_fair b (k := !i) (fun _ => by
    rw [Function.update_of_ne (Bool.not_ne_self i)]) s i).trans
      (value_of_fair b (π := fun _ _ => .barycenter) (k := i) (fun _ => rfl) s i).symm).le

/-- At each state, the game without continuation has a constant potential. -/
theorem isExactPotential_stateGame (s : Bool) :
    ((game b).stateGame s).IsExactPotential fun _ => 0 := by
  intro σ i a
  simp only [stateGame, game, sub_self]

/-- If the discount factor is zero, only the first state counts and a constant is a Markov
potential. The source does not exclude this case in Example 1. -/
theorem isMarkovPotential_of_discount_eq_zero (hb : b.val = 0) :
    (game b).IsMarkovPotential fun _ _ => 0 := by
  have hv (π : Policy Bool (fun _ : Bool => Bool)) (s i : Bool) :
      (game b).value π s i = if s = i then 2 else 0 := by
    rw [value_eq, auxiliary_eq, hb, zero_mul, add_zero]
  intro s (π : Policy Bool (fun _ : Bool => Bool)) i (q : Bool → MixedStrategy Bool)
  change (0 : ℝ) - 0 = (game b).value (Function.update π i q) s i - (game b).value π s i
  rw [hv, hv, sub_self, sub_self]

/-- With a positive discount factor, no deterministic policy is a Nash policy. From any state,
each player alone can choose the next state, and they want opposite ones.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Example 1, which
does not say that the discount factor must be positive. -/
theorem not_isNashPolicy_single (hb : 0 < b.val) (d : Bool → Bool → Bool) :
    ¬ (game b).IsNashPolicy fun i s => .single (d i s) := by
  intro h
  rw [isNashPolicy_iff_actionValue_le] at h
  let π : Policy Bool (fun _ : Bool => Bool) := fun i s => .single (d i s)
  let V := (game b).value π
  have haux (s i : Bool) (a : Bool → Bool) :
      ((game b).auxiliary V s).expectedPayoff (fun j => .single (a j)) i =
        (if s = i then 2 else 0) + b.val * V (s ^^ (a false ^^ a true)) i := by
    refine (((game b).auxiliary V s).expectedPayoff_single a i).trans ?_
    simp only [auxiliary, game, iConvexComb_single]
  have hV (s i : Bool) : V s i =
      (if s = i then 2 else 0) + b.val * V (s ^^ (d false s ^^ d true s)) i :=
    ((game b).value_eq π s i).trans (haux s i fun j => d j s)
  -- Player `i` can move to state `i` from anywhere.
  have hmove (s i : Bool) : (if s = i then 2 else 0) + b.val * V i i ≤ V s i := by
    let a := s ^^ (i ^^ d (!i) s)
    have ha := h i s a
    have hu : Function.update (fun j => (.single (d j s) : MixedStrategy Bool)) i (.single a) =
        fun j => .single (Function.update (fun j => d j s) i a j) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have hnext : (s ^^ (Function.update (fun j => d j s) i a false ^^
        Function.update (fun j => d j s) i a true)) = i := by
      have e₁ (x y z : Bool) : (x ^^ ((x ^^ (y ^^ z)) ^^ z)) = y := by
        cases x <;> cases y <;> cases z <;> rfl
      have e₂ (x y z : Bool) : (x ^^ (z ^^ (x ^^ (y ^^ z)))) = y := by
        cases x <;> cases y <;> cases z <;> rfl
      cases i
      · rw [Function.update_self, Function.update_of_ne (by decide)]
        exact e₁ s false (d true s)
      · rw [Function.update_of_ne (by decide), Function.update_self]
        exact e₂ s true (d false s)
    have hval : (game b).actionValue π i s a = (if s = i then 2 else 0) + b.val * V i i := by
      refine (congrArg (fun μ => ((game b).auxiliary V s).expectedPayoff μ i) hu).trans
        ((haux s i _).trans ?_)
      rw [hnext]
    exact hval.symm.trans_le ha
  -- Hence the next state is at least as good for player `i` as state `i`.
  have hle (s i : Bool) : V i i ≤ V (s ^^ (d false s ^^ d true s)) i := by
    have h₁ := hmove s i
    rw [hV s i] at h₁
    exact le_of_mul_le_mul_left (by linarith only [h₁]) hb
  -- From state `false`, the next state is the one that some player `i` dislikes.
  obtain ⟨i, hi⟩ : ∃ i, V i i ≤ V (!i) i := by
    refine ⟨!(false ^^ (d false false ^^ d true false)), ?_⟩
    rw [Bool.not_not]
    exact hle false _
  have h₁ := hmove i i
  have h₂ := hV (!i) i
  rw [ite_eq_left rfl] at h₁
  rw [ite_eq_right (Bool.not_ne_self i), zero_add] at h₂
  have h₃ : V ((!i) ^^ (d false (!i) ^^ d true (!i))) i ≤ V (!i) i := by
    rcases Bool.eq_or_eq_not ((!i) ^^ (d false (!i) ^^ d true (!i))) i with he | he <;> rw [he]
    exact hi
  have h₄ := mul_le_mul_of_nonneg_left h₃ hb.le
  have h₅ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr b.property.2.le)
  linarith only [h₁, h₂, h₄, h₅]

/-- With a positive discount factor, the game is not a Markov potential game, although each
state has a potential.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Example 1. -/
theorem not_exists_isMarkovPotential (hb : 0 < b.val) :
    ¬ ∃ Φ, (game b).IsMarkovPotential Φ := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨d, hd⟩ := hΦ.exists_deterministic_nash
  exact not_isNashPolicy_single b hb d hd

end

end GameTheoryLib.Examples.OpposingStates

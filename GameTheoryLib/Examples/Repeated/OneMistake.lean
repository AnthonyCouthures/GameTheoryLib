module

public import GameTheoryLib.Repeated.Stochastic.NPlayer.PolicyGradient

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A policy with one mistake

Both players earn one if the first player chooses `true`, and nothing otherwise. The state
never changes and only the first date counts. The first player is wrong at one state `s₀`
and right at all others. They lose exactly one from `s₀`.

This game tests the bound for stationary policies. With one state, the factor `√(2 * |S|)` in
`IsUnitBallStationary.isApproxNashPolicy` is attained and `√|S|` is not enough. With more
states, the linearized gain is small if `s₀` is unlikely as first state. The visits from a
random first state do not show this. With two equally likely states, their coefficient gives a
false bound even with `√(2 * |S|)`, so the mismatch bound must cover every first state.
-/

namespace GameTheoryLib.Examples.OneMistake

public section

open Convexity MathlibExtras StochasticGame

variable (S : Type*)

/-- The first player alone decides the common payoff, zero or one. The state never changes. -/
@[expose] noncomputable def game : StochasticGame Bool S (fun _ => Bool) where
  payoff _ a _ := if a false = true then 1 else 0
  transition s _ := .single s
  discount := 0
  discount_nonneg := le_rfl
  discount_lt_one := zero_lt_one

variable {S}

/-- The first player is wrong at `s₀` and right everywhere else. The other player's action does
not matter. -/
@[expose] noncomputable def mistake [DecidableEq S] (s₀ : S) : Policy S (fun _ : Bool => Bool) :=
  fun _ s => .single (decide (s ≠ s₀))

private theorem expectedPayoff_eq (v : S → Bool → ℝ) (i : Bool)
    (π : Policy S (fun _ : Bool => Bool)) (y : S) :
    ((game S).auxiliary v y).expectedPayoff (fun j => π j y) i = (π false y).weights true := by
  refine (iConvexComb_independentProduct (fun j => π j y) _).symm.trans ?_
  simp only [auxiliary, game, zero_mul, add_zero]
  rw [iConvexComb_independentProduct_apply (fun j => π j y) false
    fun b => if b = true then (1 : ℝ) else 0, ← iConvexComb_weights_single]
  exact iConvexComb_congr fun b _ => by simp [Finsupp.single_apply]

/-- The value is the probability that the first player is right. -/
theorem value_eq [Finite S] (π : Policy S (fun _ : Bool => Bool)) (s : S) (i : Bool) :
    (game S).value π s i = (π false s).weights true :=
  ((game S).value_eq π s i).trans (expectedPayoff_eq _ i π s)

private theorem actionValue_eq [Finite S] (π : Policy S (fun _ : Bool => Bool)) (i : Bool) (s : S)
    (a : Bool) : (game S).actionValue π i s a =
      (Function.update π i (fun _ => .single a) false s).weights true := by
  rw [← expectedPayoff_eq ((game S).value π) i]
  have hu : Function.update (fun j => π j s) i (.single a) =
      fun j => Function.update π i (fun _ => .single a) j s := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  exact congrArg (fun μ => ((game S).auxiliary ((game S).value π) s).expectedPayoff μ i) hu

variable [DecidableEq S] {μ : StdSimplex ℝ S} {s₀ : S} {ε : ℝ}

private theorem visits_eq_weights [Finite S] (π : Policy S (fun _ : Bool => Bool)) (y : S) :
    (game S).visits μ π y = μ.weights y := by
  have h (s : S) : occupancy ((game S).nextState π) (game S).discount s y =
      (StdSimplex.single (R := ℝ) s).weights y := by
    have hd : (game S).discount = 0 := rfl
    rw [occupancy, discountedSum_eq (game S).abs_discount_lt_one, hd, zero_mul, add_zero,
      StdSimplex.weights_single, Finsupp.single_apply, Pi.single_apply]
  simp only [visits, h, iConvexComb_weights_single]

/-- If the first state has law `μ`, then the normalized law of the visits is `μ` for every
policy. The coefficient of the source is therefore one, whatever `μ` is.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Definition 3. -/
theorem visits_eq [Finite S] (π : Policy S (fun _ : Bool => Bool)) (y : S) :
    (1 - (game S).discount) * (game S).visits μ π y = 1 * μ.weights y := by
  have hd : (game S).discount = 0 := rfl
  rw [visits_eq_weights, hd, sub_zero]

/-- The first player gains exactly one by correcting the mistake. -/
theorem isApproxNashPolicy_iff [Finite S] :
    (game S).IsApproxNashPolicy ε (mistake s₀) ↔ 1 ≤ ε := by
  constructor
  · intro h
    have h₁ : (game S).value (Function.update (mistake s₀) false fun _ => .single true) s₀ false ≤
        (game S).value (mistake s₀) s₀ false + ε := h s₀ false _
    simpa [value_eq, mistake, Finsupp.single_apply] using h₁
  · intro h s i (q : S → MixedStrategy Bool)
    change (game S).value (Function.update (mistake s₀) i q) s i ≤
      (game S).value (mistake s₀) s i + ε
    rw [value_eq, value_eq]
    have h₁ := (Function.update (mistake s₀) i q false s).weights_apply_le_one true
    have h₂ := (mistake s₀ false s).weights_nonneg true
    linarith only [h, h₁, h₂]

variable [Fintype S]

private theorem linearGain_false (π : Policy S (fun _ : Bool => Bool))
    (q : S → MixedStrategy Bool) : (game S).linearGain μ π false q =
      ∑ s, μ.weights s * ((q s).weights true - (π false s).weights true) := by
  rw [linearGain_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [visits_eq_weights, value_eq, ← iConvexComb_weights_single (q s)]
  simp only [funext (actionValue_eq π false s), Function.update_self]

private theorem linearGain_true (π : Policy S (fun _ : Bool => Bool))
    (q : S → MixedStrategy Bool) : (game S).linearGain μ π true q = 0 := by
  rw [linearGain_eq_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [funext (actionValue_eq π true s), Function.update_of_ne Bool.false_ne_true,
    iConvexComb_const, value_eq, sub_self, mul_zero]

/-- In the unit ball, the linearized gain is at most the probability of `s₀` divided by `√2`. -/
theorem isUnitBallStationary :
    (game S).IsUnitBallStationary μ (μ.weights s₀ / √2) (mistake s₀) := by
  intro π' hπ'
  let x := (π' false s₀).weights true
  have hx : 2 * x ^ 2 ≤ 1 := by
    have h₁ := Finset.single_le_sum (f := fun s => ∑ a, ((π' false s).weights a -
      (mistake s₀ false s).weights a) ^ 2) (fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _)
      (Finset.mem_univ s₀)
    have h₂ : 0 ≤ ∑ s, ∑ a, ((π' true s).weights a - (mistake s₀ true s).weights a) ^ 2 :=
      Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _
    rw [sqDist, Fintype.sum_bool] at hπ'
    have h₃ : ∑ a, ((π' false s₀).weights a - (mistake s₀ false s₀).weights a) ^ 2 ≤ 1 := by
      linarith only [h₁, h₂, hπ']
    have h₄ := (π' false s₀).total_of_fintype
    rw [Fintype.sum_bool] at h₃ h₄
    have h₅ : (π' false s₀).weights false = 1 - x := by linarith only [h₄]
    have hm : mistake s₀ false s₀ = .single false := by simp [mistake]
    rw [h₅, hm] at h₃
    simp only [StdSimplex.weights_single, Finsupp.single_apply, Bool.false_eq_true, ite_true,
      ite_false] at h₃
    change (x - 0) ^ 2 + (1 - x - 1) ^ 2 ≤ 1 at h₃
    linarith only [h₃]
  have hx' : x ≤ 1 / √2 := by
    rw [le_div_iff₀ (by positivity)]
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    linarith only [hx]
  rw [Fintype.sum_bool, linearGain_true, linearGain_false, zero_add]
  calc _ ≤ ∑ s, if s = s₀ then μ.weights s₀ * x else 0 := by
        refine Finset.sum_le_sum fun s _ => ?_
        split_ifs with hs
        · subst hs
          simp [mistake, x]
        · refine mul_nonpos_of_nonneg_of_nonpos (μ.weights_nonneg s) ?_
          simp [mistake, hs]
    _ = μ.weights s₀ * x := by simp
    _ ≤ μ.weights s₀ * (1 / √2) := mul_le_mul_of_nonneg_left hx' (μ.weights_nonneg s₀)
    _ = _ := mul_one_div _ _

/-- The bound of the source, with `√|S|` and with its coefficient one, is false for this policy
if `μ s₀ < √(2 / |S|)`. This holds with one state. It also holds with two states if the other
state is a possible first state.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Lemma 4.2. -/
theorem not_isApproxNashPolicy (h : √(Fintype.card S) * μ.weights s₀ < √2) :
    ¬ (game S).IsApproxNashPolicy
      (√(Fintype.card S) * 1 * (μ.weights s₀ / √2) / (1 - (game S).discount)) (mistake s₀) := by
  have hd : (game S).discount = 0 := rfl
  rw [isApproxNashPolicy_iff, not_le, hd, sub_zero, div_one, mul_one, ← mul_div_assoc,
    div_lt_one (by positivity)]
  exact h

/-- With the coefficient one of the source, the bound is false for this policy even with the
factor `√(2 * |S|)`, if `μ s₀ < 1 / √|S|`. This holds with two equally likely states. -/
theorem not_isApproxNashPolicy_corrected (h : √(Fintype.card S) * μ.weights s₀ < 1) :
    ¬ (game S).IsApproxNashPolicy
      (√(2 * Fintype.card S) * 1 * (μ.weights s₀ / √2) / (1 - (game S).discount))
      (mistake s₀) := by
  have hd : (game S).discount = 0 := rfl
  have he : √(2 * Fintype.card S) * (μ.weights s₀ / √2) = √(Fintype.card S) * μ.weights s₀ := by
    rw [Real.sqrt_mul zero_le_two]
    field_simp
  rwa [isApproxNashPolicy_iff, not_le, hd, sub_zero, div_one, mul_one, he]

omit [DecidableEq S] in
/-- With one state, the factor `√(2 * |S|)` gives the exact loss, which is one. -/
theorem bound_eq_one [Unique S] (μ : StdSimplex ℝ S) :
    √(2 * Fintype.card S) * 1 * (μ.weights default / √2) / (1 - (game S).discount) = 1 := by
  have hd : (game S).discount = 0 := rfl
  have hμ : μ.weights default = 1 := by simp
  rw [hd, hμ, Fintype.card_unique, Nat.cast_one, sub_zero]
  field_simp

end

end GameTheoryLib.Examples.OneMistake

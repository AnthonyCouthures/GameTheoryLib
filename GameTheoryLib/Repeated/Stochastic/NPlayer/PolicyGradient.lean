module

public import GameTheoryLib.MathlibExtras.Mixture
public import GameTheoryLib.Repeated.Stochastic.NPlayer.MarkovPotential
public import Mathlib.Analysis.Real.Sqrt

import GameTheoryLib.MathlibExtras.ProductLaw
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Policy gradients and stationary policies

The policy gradient of a player lists, for each state and action, the expected discounted
number of visits to the state times the value of the action. It is the derivative of the
player's value, and of any Markov potential, along segments of policies.

A policy is `ε`-stationary if no player's linearized gain exceeds `ε`. Such a policy is a
`(D * ε / (1 - β))`-Nash policy in every stochastic game. The constant `D` compares the visits
from every first state with the law of the first state, and can be large.
-/

namespace GameTheoryLib.StochasticGame

public section

open Convexity Filter Function MathlibExtras Set

variable {N S : Type*} {A : N → Type*} [Fintype N] [DecidableEq N]

section Defs

variable [DecidableEq S] (G : StochasticGame N S A)

/-- Expected discounted number of visits to `y` under `π`, when the first state is drawn from
`μ`. The source multiplies it by `1 - β` to obtain a law. -/
@[expose] noncomputable def visits (μ : StdSimplex ℝ S) (π : Policy S A) (y : S) : ℝ :=
  μ.iConvexComb fun s => occupancy (G.nextState π) G.discount s y

/-- Player `i`'s policy gradient at state `s` and action `a`: visits times action value.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), Lemma 3. -/
@[expose] noncomputable def policyGradient (μ : StdSimplex ℝ S) (π : Policy S A) (i : N) (s : S)
    (a : A i) : ℝ :=
  G.visits μ π s * G.actionValue π i s a

/-- The discounted visits from every first state are at most `D / (1 - β)` times the law `μ`,
under every policy.

The source bounds only the visits from a first state drawn from `μ`. Its Nash policies are
defined from every first state, and then this is not enough. See
`Examples/Repeated/OneMistake.lean`. It is enough for the average gain over first states drawn
from `μ`.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Definition 3. -/
@[expose] def HasMismatchBound (μ : StdSimplex ℝ S) (D : ℝ) : Prop :=
  ∀ (π : Policy S A) (s y : S),
    (1 - G.discount) * occupancy (G.nextState π) G.discount s y ≤ D * μ.weights y

variable [Fintype S] [∀ i, Fintype (A i)]

/-- First-order change of player `i`'s value when they move from `π i` toward `q`. See
`hasDerivWithinAt_value`. -/
@[expose] noncomputable def linearGain (μ : StdSimplex ℝ S) (π : Policy S A) (i : N)
    (q : S → MixedStrategy (A i)) : ℝ :=
  ∑ s, ∑ a, G.policyGradient μ π i s a * ((q s).weights a - (π i s).weights a)

/-- No player's linearized gain exceeds `ε`, for any policy of this player. -/
@[expose] def IsApproxStationary (μ : StdSimplex ℝ S) (ε : ℝ) (π : Policy S A) : Prop :=
  ∀ i (q : S → MixedStrategy (A i)), G.linearGain μ π i q ≤ ε

/-- Sum of the squared differences of all action probabilities of two policies. -/
@[expose] noncomputable def sqDist (π' π : Policy S A) : ℝ :=
  ∑ i, ∑ s, ∑ a, ((π' i s).weights a - (π i s).weights a) ^ 2

/-- No policy at a Euclidean distance of at most one has a total linearized gain above `ε`.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Definition 4. -/
@[expose] def IsUnitBallStationary (μ : StdSimplex ℝ S) (ε : ℝ) (π : Policy S A) : Prop :=
  ∀ π' : Policy S A, sqDist π' π ≤ 1 → ∑ i, G.linearGain μ π i (π' i) ≤ ε

end Defs

private theorem average_eq_sum {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) (f : ι → ℝ) :
    p.iConvexComb f = ∑ i, p.weights i * f i := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

variable {G : StochasticGame N S A} {μ : StdSimplex ℝ S} {π : Policy S A} {i : N} {D ε : ℝ}

section Visits

variable [DecidableEq S]

/-- The average over the first state of a discounted sum weights each state by its visits. -/
theorem iConvexComb_discountedSum [Fintype S] (G : StochasticGame N S A) (μ : StdSimplex ℝ S)
    (π : Policy S A) (f : S → ℝ) :
    (μ.iConvexComb fun s => discountedSum (G.nextState π) G.discount f s) =
      ∑ y, G.visits μ π y * f y := by
  simp only [discountedSum_eq_sum_occupancy G.abs_discount_lt_one, iConvexComb_finsetSum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [visits, average_eq_sum, Finset.sum_mul, mul_assoc]

/-- The first date alone gives as many expected visits as the law of the first state. -/
theorem weights_le_visits [Finite S] (G : StochasticGame N S A) (μ : StdSimplex ℝ S)
    (π : Policy S A) (y : S) : μ.weights y ≤ G.visits μ π y := by
  have h₀ := G.discount_nonneg
  have h₁ := G.discount_lt_one
  let := Fintype.ofFinite S
  rw [visits, average_eq_sum]
  calc μ.weights y ≤ μ.weights y * occupancy (G.nextState π) G.discount y y :=
        le_mul_of_one_le_right (μ.weights_nonneg y) (one_le_occupancy_self h₀ h₁ y)
    _ ≤ _ := Finset.single_le_sum (f := fun s => μ.weights s *
        occupancy (G.nextState π) G.discount s y) (fun s _ => mul_nonneg (μ.weights_nonneg s)
          (occupancy_nonneg h₀ h₁ s y)) (Finset.mem_univ y)

/-- Expected visits are nonnegative. -/
theorem visits_nonneg [Finite S] (G : StochasticGame N S A) (μ : StdSimplex ℝ S)
    (π : Policy S A) (y : S) : 0 ≤ G.visits μ π y :=
  (μ.weights_nonneg y).trans (G.weights_le_visits μ π y)

/-- The expected visits of all states add up to `1 / (1 - β)`. -/
theorem sum_visits [Fintype S] (G : StochasticGame N S A) (μ : StdSimplex ℝ S) (π : Policy S A) :
    ∑ y, G.visits μ π y = 1 / (1 - G.discount) := by
  have h := G.iConvexComb_discountedSum μ π fun _ => 1
  rw [discountedSum_const G.abs_discount_lt_one, iConvexComb_const] at h
  simpa only [mul_one] using h.symm

/-- A mismatch bound is at least one. -/
theorem HasMismatchBound.one_le [Finite S] (hD : G.HasMismatchBound μ D)
    (π : Policy S A) : 1 ≤ D := by
  let := Fintype.ofFinite S
  obtain ⟨s⟩ := μ.nonempty
  have h := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hD π s y
  rwa [← Finset.mul_sum, ← Finset.mul_sum, sum_occupancy G.abs_discount_lt_one,
    μ.total_of_fintype, mul_one_div_cancel (sub_pos.mpr G.discount_lt_one).ne', mul_one] at h

/-- If every first state has probability at least `m`, then `1 / m` is a mismatch bound.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), the text after Theorem 3, for
another coefficient, which is larger by the factor `1 / (1 - β)`. -/
theorem hasMismatchBound_of_le [Finite S] (G : StochasticGame N S A) {m : ℝ} (hm : 0 < m)
    (h : ∀ y, m ≤ μ.weights y) : G.HasMismatchBound μ (1 / m) := by
  intro π s y
  let := Fintype.ofFinite S
  have h₁ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hle : occupancy (G.nextState π) G.discount s y ≤ 1 / (1 - G.discount) := by
    rw [← sum_occupancy (P := G.nextState π) G.abs_discount_lt_one s]
    exact Finset.single_le_sum (fun y _ => occupancy_nonneg G.discount_nonneg
      G.discount_lt_one s y) (Finset.mem_univ y)
  calc _ ≤ (1 - G.discount) * (1 / (1 - G.discount)) := mul_le_mul_of_nonneg_left hle h₁.le
    _ = 1 / m * m := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h y) (by positivity)

end Visits

section Stationary

variable [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)]

/-- The linearized gain adds up the one-step gains, weighted by the visits. -/
theorem linearGain_eq_sum (G : StochasticGame N S A) (μ : StdSimplex ℝ S) (π : Policy S A) (i : N)
    (q : S → MixedStrategy (A i)) : G.linearGain μ π i q =
      ∑ s, G.visits μ π s * ((q s).iConvexComb (G.actionValue π i s) - G.value π s i) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [G.value_eq_iConvexComb_actionValue, average_eq_sum, average_eq_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [policyGradient]; ring

/-- The linearized gain is the discounted sum of the one-step gains along the old chain. By
`value_update_sub`, the exact gain is the same sum along the new chain. -/
theorem linearGain_eq_iConvexComb (G : StochasticGame N S A) (μ : StdSimplex ℝ S)
    (π : Policy S A) (i : N) (q : S → MixedStrategy (A i)) :
    G.linearGain μ π i q = μ.iConvexComb fun s => discountedSum (G.nextState π) G.discount
      (fun y => (q y).iConvexComb (G.actionValue π i y) - G.value π y i) s := by
  rw [linearGain_eq_sum, iConvexComb_discountedSum]

/-- If no policy of player `i` has a linearized gain above `ε`, then player `i` gains at most
`D * ε / (1 - β)` from any policy and any first state.

Reference: Agarwal, Kakade, Lee & Mahajan, *On the Theory of Policy Gradient Methods* (2021),
Lemma 4.1, for one player and a random first state. For many players, see Lemma 4.3 of Leonardos
et al. (arXiv:2106.01969v4) and Lemma 4 of Zhang, Ren & Li (arXiv:2106.00198v5). -/
theorem value_update_sub_le (hD : G.HasMismatchBound μ D)
    (h : ∀ q, G.linearGain μ π i q ≤ ε) (q : S → MixedStrategy (A i)) (s : S) :
    G.value (update π i q) s i - G.value π s i ≤ D * ε / (1 - G.discount) := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hD₀ : 0 ≤ D := zero_le_one.trans (hD.one_le π)
  have : Nonempty (A i) := (π i s).nonempty
  choose d hd using fun y => Finite.exists_max (G.actionValue π i y)
  let b (y : S) : ℝ := G.actionValue π i y (d y) - G.value π y i
  have hle (p : S → MixedStrategy (A i)) (y : S) :
      (p y).iConvexComb (G.actionValue π i y) ≤ G.actionValue π i y (d y) :=
    (iConvexComb_mono fun a _ => hd y a).trans_eq (iConvexComb_const _ _)
  have hb (y : S) : 0 ≤ b y :=
    sub_nonneg.mpr ((G.value_eq_iConvexComb_actionValue π y i).trans_le (hle (π i) y))
  have hgain := h fun y => .single (d y)
  rw [linearGain_eq_sum] at hgain
  simp only [iConvexComb_single] at hgain
  rw [value_update_sub, mul_div_right_comm]
  refine (discountedSum_mono G.discount_nonneg G.discount_lt_one
    (show _ ≤ b from fun y => sub_le_sub_right (hle q y) _) s).trans ?_
  rw [discountedSum_eq_sum_occupancy G.abs_discount_lt_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgain (div_nonneg hD₀ hβ.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (hb y)
  rw [div_mul_eq_mul_div, le_div_iff₀ hβ, mul_comm]
  exact (hD _ s y).trans (mul_le_mul_of_nonneg_left (G.weights_le_visits μ π y) hD₀)

/-- An `ε`-stationary policy is a `(D * ε / (1 - β))`-Nash policy. No potential is needed.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Lemma 4.2, with
another definition of `ε`. For the definition of the source see
`IsUnitBallStationary.isApproxNashPolicy`. -/
theorem IsApproxStationary.isApproxNashPolicy (hD : G.HasMismatchBound μ D)
    (h : G.IsApproxStationary μ ε π) : G.IsApproxNashPolicy (D * ε / (1 - G.discount)) π :=
  fun s i (q : S → MixedStrategy (A i)) =>
    sub_le_iff_le_add'.mp (value_update_sub_le hD (h i) q s)

/-- If every state is a possible first state, the Nash policies are exactly the policies
without a positive linearized gain.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), Theorem 1. The source assumes only
that every policy visits every state, and its Nash policies are for a random first state. -/
theorem isApproxStationary_zero_iff (hμ : ∀ s, 0 < μ.weights s) :
    G.IsApproxStationary μ 0 π ↔ G.IsNashPolicy π := by
  constructor
  · intro h
    have := μ.nonempty
    obtain ⟨s, hs⟩ := Finite.exists_min fun s => μ.weights s
    have := h.isApproxNashPolicy (G.hasMismatchBound_of_le (hμ s) hs)
    rwa [mul_zero, zero_div, isApproxNashPolicy_zero_iff] at this
  · intro h i q
    rw [linearGain_eq_sum]
    refine Finset.sum_nonpos fun s _ => mul_nonpos_of_nonneg_of_nonpos (G.visits_nonneg μ π s)
      (sub_nonpos.mpr ?_)
    exact (iConvexComb_mono fun a _ => isNashPolicy_iff_actionValue_le.mp h i s a).trans_eq
      (iConvexComb_const _ _)

omit [Fintype N] [DecidableEq N] [DecidableEq S] in
/-- Two policies of one player are at a squared Euclidean distance of at most `2 * |S|`. -/
theorem sum_sq_sub_le (q p : S → MixedStrategy (A i)) :
    ∑ s, ∑ a, ((q s).weights a - (p s).weights a) ^ 2 ≤ 2 * Fintype.card S := by
  have h (s : S) : ∑ a, ((q s).weights a - (p s).weights a) ^ 2 ≤ 2 := by
    refine (Finset.sum_le_sum fun a _ => ?_).trans (l1Dist_le_two (q s) (p s))
    have hq := (q s).weights_nonneg a
    have hp := (p s).weights_nonneg a
    have hq₁ := (q s).weights_apply_le_one a
    have hp₁ := (p s).weights_apply_le_one a
    rw [← sq_abs]
    have : |(q s).weights a - (p s).weights a| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hq, hp₁], by linarith only [hp, hq₁]⟩
    nlinarith only [this, abs_nonneg ((q s).weights a - (p s).weights a)]
  refine (Finset.sum_le_sum fun s _ => h s).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- Moving a fraction `t` of the way to `q` gives `t` times the linearized gain. -/
theorem linearGain_mix (G : StochasticGame N S A) (μ : StdSimplex ℝ S) (π : Policy S A) (i : N)
    (q : S → MixedStrategy (A i)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    G.linearGain μ π i (fun s => mix (π i s) (q s) t) = t * G.linearGain μ π i q := by
  simp only [linearGain, Finset.mul_sum, weights_mix _ _ ht]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring

/-- Stationarity in the unit ball gives stationarity over all policies, up to the factor
`√(2 * |S|)`. -/
theorem IsUnitBallStationary.isApproxStationary (h : G.IsUnitBallStationary μ ε π) :
    G.IsApproxStationary μ (√(2 * Fintype.card S) * ε) π := by
  intro i q
  have := μ.nonempty
  have hS : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
  set r := √(2 * Fintype.card S : ℝ) with hr
  have hr₁ : 1 ≤ r := Real.one_le_sqrt.mpr (by linarith only [hS])
  have hr₀ : 0 < r := zero_lt_one.trans_le hr₁
  have hr₂ : r ^ 2 = 2 * Fintype.card S := Real.sq_sqrt (by positivity)
  have ht : 1 / r ∈ Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hr₀).mpr hr₁⟩
  let p (s : S) : MixedStrategy (A i) := mix (π i s) (q s) (1 / r)
  have hdist : sqDist (update π i p) π ≤ 1 := by
    rw [sqDist, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [update_self, p, weights_mix _ _ ht]
      calc _ = (1 / r) ^ 2 * ∑ s, ∑ a, ((q s).weights a - (π i s).weights a) ^ 2 := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
        _ ≤ (1 / r) ^ 2 * (2 * Fintype.card S) :=
            mul_le_mul_of_nonneg_left (sum_sq_sub_le _ _) (by positivity)
        _ = 1 := by rw [← hr₂]; field_simp
    · intro j _ hj
      simp [update_of_ne hj]
  have hgain := h _ hdist
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), update_self, G.linearGain_mix μ π i q ht,
    one_div_mul_eq_div, div_le_iff₀ hr₀, mul_comm] at hgain
  · exact hgain
  · intro j _ hj
    simp [linearGain, update_of_ne hj]

/-- With the unit ball of the source, an `ε`-stationary policy is a
`(√(2 * |S|) * D * ε / (1 - β))`-Nash policy.

The source has `√|S|` instead of `√(2 * |S|)`. Two policies of one player can be at a distance of
`√(2 * |S|)`. The policy in `Examples/Repeated/OneMistake.lean` attains the bound with one state.
The source also takes a smaller `D`, see `HasMismatchBound`.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Lemma 4.2. -/
theorem IsUnitBallStationary.isApproxNashPolicy (hD : G.HasMismatchBound μ D)
    (h : G.IsUnitBallStationary μ ε π) :
    G.IsApproxNashPolicy (√(2 * Fintype.card S) * D * ε / (1 - G.discount)) π := by
  have := h.isApproxStationary.isApproxNashPolicy hD
  rwa [← mul_assoc, mul_comm D] at this

end Stationary

section Derivative

/-- To average over the next state after player `i` changes to `q`, draw their action from `q`
and the other actions from the old policy. -/
theorem iConvexComb_nextState_update (G : StochasticGame N S A) (π : Policy S A) (i : N)
    (q : S → MixedStrategy (A i)) (s : S) (v : S → ℝ) :
    (G.nextState (update π i q) s).iConvexComb v = (q s).iConvexComb fun a =>
      (independentProduct fun j => π j s).iConvexComb fun x =>
        (G.transition s (update x i a)).iConvexComb v := by
  have hu : (fun j => update π i q j s) = update (fun j => π j s) i (q s) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj]
  rw [nextState, ← iConvexComb_assoc, hu]
  exact iConvexComb_independentProduct_update (fun j => π j s) i (q s) _

private theorem hasDerivWithinAt_value_state [Finite S] (G : StochasticGame N S A)
    (π : Policy S A) (i : N) (q : S → MixedStrategy (A i)) (s : S) :
    HasDerivWithinAt (fun t => G.value (update π i fun y => mix (π i y) (q y) t) s i)
      (discountedSum (G.nextState π) G.discount
        (fun y => (q y).iConvexComb (G.actionValue π i y) - G.value π y i) s) (Icc 0 1) 0 := by
  let g (y : S) : ℝ := (q y).iConvexComb (G.actionValue π i y) - G.value π y i
  let v := discountedSum (G.nextState π) G.discount g
  let p (t : ℝ) : Policy S A := update π i fun y => mix (π i y) (q y) t
  let h (y : S) (a : A i) : ℝ := (independentProduct fun j => π j y).iConvexComb fun x =>
    (G.transition y (update x i a)).iConvexComb v
  let c (y : S) : ℝ := (q y).iConvexComb (h y) - (π i y).iConvexComb (h y)
  have hp₀ : p 0 = π := by simp only [p, mix_zero, update_eq_self]
  have hval {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : G.value (p t) s i - G.value π s i =
      t * discountedSum (G.nextState (p t)) G.discount g s := by
    have hg : (fun y => (mix (π i y) (q y) t).iConvexComb (G.actionValue π i y) -
        G.value π y i) = t • g := by
      funext y
      rw [iConvexComb_mix _ _ ht, ← G.value_eq_iConvexComb_actionValue]
      simp only [Pi.smul_apply, smul_eq_mul, g]
      ring
    rw [value_update_sub, hg, discountedSum_smul G.abs_discount_lt_one]
    rfl
  obtain ⟨C, hC⟩ := (Set.finite_range fun y => |c y|).bddAbove
  have hnext {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (y : S) :
      |(G.nextState (p t) y).iConvexComb v - (G.nextState π y).iConvexComb v| ≤ t * C := by
    have h₀ : (G.nextState π y).iConvexComb v = (π i y).iConvexComb (h y) := by
      have := G.iConvexComb_nextState_update π i (π i) y v
      rwa [update_eq_self] at this
    rw [h₀, iConvexComb_nextState_update, iConvexComb_mix _ _ ht]
    have : (1 - t) * (π i y).iConvexComb (h y) + t * (q y).iConvexComb (h y) -
        (π i y).iConvexComb (h y) = t * c y := by ring
    change |(1 - t) * (π i y).iConvexComb (h y) + t * (q y).iConvexComb (h y) -
        (π i y).iConvexComb (h y)| ≤ _
    rw [this, abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (hC ⟨y, rfl⟩) ht.1
  rw [hasDerivWithinAt_iff_tendsto_slope, Icc_sdiff_left]
  have hlim : Tendsto (fun t : ℝ => |G.discount| * (t * C) / (1 - |G.discount|))
      (nhdsWithin 0 (Ioc 0 1)) (nhds 0) := by
    have : Continuous fun t : ℝ => |G.discount| * (t * C) / (1 - |G.discount|) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht => ?_) hlim)
  have ht' := Ioc_subset_Icc_self ht
  have hslope : slope (fun t => G.value (p t) s i) 0 t =
      discountedSum (G.nextState (p t)) G.discount g s := by
    rw [slope_def_field, hp₀, hval ht', sub_zero, mul_div_cancel_left₀ _ ht.1.ne']
  change ‖slope (fun t => G.value (p t) s i) 0 t - v s‖ ≤ _
  rw [hslope, Real.norm_eq_abs]
  exact abs_discountedSum_sub_discountedSum_le G.abs_discount_lt_one (hnext ht') s

/-- The linearized gain is the derivative of player `i`'s expected value when they start to
move from `π i` toward `q`.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), Lemma 3, along segments inside the simplex. -/
theorem hasDerivWithinAt_value [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)]
    (G : StochasticGame N S A) (μ : StdSimplex ℝ S) (π : Policy S A) (i : N)
    (q : S → MixedStrategy (A i)) :
    HasDerivWithinAt
      (fun t => μ.iConvexComb fun s => G.value (update π i fun y => mix (π i y) (q y) t) s i)
      (G.linearGain μ π i q) (Icc 0 1) 0 := by
  rw [linearGain_eq_iConvexComb]
  simp only [average_eq_sum μ]
  exact HasDerivWithinAt.fun_sum fun s _ =>
    (G.hasDerivWithinAt_value_state π i q s).const_mul (μ.weights s)

/-- In a Markov potential game, the linearized gain of each player is also the derivative of the
potential. The policy gradients of all players together are therefore the gradient of one
function.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Proposition B.1,
part P2. -/
theorem IsMarkovPotential.hasDerivWithinAt [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)]
    {Φ : S → Policy S A → ℝ} (hΦ : G.IsMarkovPotential Φ) (μ : StdSimplex ℝ S) (π : Policy S A)
    (i : N) (q : S → MixedStrategy (A i)) :
    HasDerivWithinAt
      (fun t => μ.iConvexComb fun s => Φ s (update π i fun y => mix (π i y) (q y) t))
      (G.linearGain μ π i q) (Icc 0 1) 0 := by
  have h (t : ℝ) : (μ.iConvexComb fun s => Φ s (update π i fun y => mix (π i y) (q y) t)) =
      (μ.iConvexComb fun s => G.value (update π i fun y => mix (π i y) (q y) t) s i) +
        ((μ.iConvexComb fun s => Φ s π) - μ.iConvexComb fun s => G.value π s i) := by
    have hs (s : S) : Φ s (update π i fun y => mix (π i y) (q y) t) - Φ s π =
        G.value (update π i fun y => mix (π i y) (q y) t) s i - G.value π s i :=
      hΦ s π i _
    have := congrArg μ.iConvexComb (funext hs)
    rw [iConvexComb_sub, iConvexComb_sub] at this
    linarith only [this]
  simp only [h]
  exact (G.hasDerivWithinAt_value μ π i q).add_const _

end Derivative

end

end GameTheoryLib.StochasticGame

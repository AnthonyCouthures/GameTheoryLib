module

public import GameTheoryLib.Repeated.NoRegret.DualAveraging
public import GameTheoryLib.Repeated.NoRegret.Hedge
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hedge as dual averaging with entropy

The mirror map of negative entropy on the probability simplex is the softmax function.
Hedge is therefore dual averaging from the zero score with a constant step size, where the
payoff of an action is its negative loss. Negative entropy is `1`-strongly convex for the
Euclidean norm, so the general results on dual averaging apply to it.
-/

namespace GameTheoryLib.NoRegret

public section

open Finset MathlibExtras Real
open scoped RealInnerProductSpace

variable {A : Type*} [Fintype A]

/-- Probability vectors as points of Euclidean space. -/
@[expose] def probabilitySimplex (A : Type*) [Fintype A] : Set (EuclideanSpace ℝ A) :=
  {x | (∀ a, 0 ≤ x a) ∧ ∑ a, x a = 1}

/-- The sum of `x a * log (x a)`, which is minus the Shannon entropy. -/
@[expose] noncomputable def negEntropy (x : EuclideanSpace ℝ A) : ℝ :=
  ∑ a, x a * log (x a)

/-- Exponential weights of a score vector, normalized to sum to one. -/
@[expose] noncomputable def softmax (y : EuclideanSpace ℝ A) : EuclideanSpace ℝ A :=
  WithLp.toLp 2 fun a => exp (y a) / ∑ b, exp (y b)

/-- The probability simplex is convex. -/
theorem convex_probabilitySimplex : Convex ℝ (probabilitySimplex A) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hx.2,
      hy.2, mul_one, hab]

private theorem convexOn_mul_log_sub_sq :
    ConvexOn ℝ (Set.Icc 0 1) fun x : ℝ => x * log x - x ^ 2 / 2 := by
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1)
    (continuous_mul_log.sub (by fun_prop)).continuousOn ?_ ?_
  all_goals rw [interior_Icc]
  · exact fun x hx => ((hasDerivAt_mul_log hx.1.ne').sub
      ((hasDerivAt_pow 2 x).div_const 2)).differentiableAt.differentiableWithinAt
  · have hderiv (x : ℝ) (hx : 0 < x) :
        deriv (fun x : ℝ => x * log x - x ^ 2 / 2) x = log x + 1 - x := by
      have h : HasDerivAt (fun x : ℝ => x * log x - x ^ 2 / 2)
          (log x + 1 - (2 : ℕ) * x ^ (2 - 1) / 2) x :=
        (hasDerivAt_mul_log hx.ne').sub ((hasDerivAt_pow 2 x).div_const 2)
      rw [h.deriv]
      norm_num
    intro x hx y hy hxy
    rw [hderiv x hx.1, hderiv y hy.1]
    have h₁ := log_le_sub_one_of_pos (div_pos hx.1 hy.1)
    rw [log_div hx.1.ne' hy.1.ne'] at h₁
    have h₂ : x / y - 1 ≤ x - y := by
      rw [div_sub_one hy.1.ne', div_le_iff₀ hy.1]
      nlinarith only [hxy, hy.2]
    linarith only [h₁, h₂]

/-- Negative entropy is `1`-strongly convex on the probability simplex for the Euclidean norm.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and unknown
payoff functions* (2019), Example 3.2, which uses the larger `ℓ¹` norm. -/
theorem strongConvexOn_negEntropy : StrongConvexOn (probabilitySimplex A) 1 negEntropy := by
  rw [strongConvexOn_iff_convex]
  have hle (x : EuclideanSpace ℝ A) (hx : x ∈ probabilitySimplex A) (i : A) :
      x i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hx.1 i, hx.2 ▸ single_le_sum (fun j _ => hx.1 j) (mem_univ i)⟩
  refine ⟨convex_probabilitySimplex, fun x hx y hy a b ha hb hab => ?_⟩
  have hsum (z : EuclideanSpace ℝ A) :
      negEntropy z - 1 / 2 * ‖z‖ ^ 2 = ∑ i, (z i * log (z i) - z i ^ 2 / 2) := by
    rw [EuclideanSpace.real_norm_sq_eq, negEntropy, sum_sub_distrib, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  simp only [hsum, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ => convexOn_mul_log_sub_sq.2 (hle x hx i) (hle y hy i) ha hb hab

variable [Nonempty A]

/-- The softmax function is the mirror map of negative entropy on the probability simplex.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and unknown
payoff functions* (2019), Example 3.2. -/
theorem isMirrorMap_softmax : IsMirrorMap (probabilitySimplex A) negEntropy softmax := by
  intro y
  let Z := ∑ b, exp (y b)
  have hZ : 0 < Z := sum_pos (fun _ _ => exp_pos _) univ_nonempty
  have hq (a : A) : softmax y a = exp (y a) / Z := rfl
  have hpos (a : A) : 0 < softmax y a := div_pos (exp_pos _) hZ
  have hone : ∑ a, softmax y a = 1 := by
    simp only [hq, ← sum_div]
    exact div_self hZ.ne'
  have hlog (a : A) : y a = log (softmax y a) + log Z := by
    rw [hq, log_div (exp_pos _).ne' hZ.ne', log_exp, sub_add_cancel]
  have hval (x : EuclideanSpace ℝ A) (hx : ∑ a, x a = 1) : ⟪y, x⟫ - negEntropy x =
      ∑ a, x a * (log (softmax y a) - log (x a)) + log Z := by
    have : log Z = ∑ a, x a * log Z := by rw [← sum_mul, hx, one_mul]
    rw [this, PiLp.inner_apply, negEntropy, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [Real.inner_apply]
    conv_lhs => rw [hlog a]
    ring
  refine ⟨⟨fun a => (hpos a).le, hone⟩, isMaxOn_iff.mpr fun x hx => ?_⟩
  rw [hval x hx.2, hval _ hone]
  simp only [sub_self, mul_zero, sum_const_zero, zero_add]
  suffices ∑ a, x a * (log (softmax y a) - log (x a)) ≤ ∑ a, (softmax y a - x a) by
    rw [sum_sub_distrib, hone, hx.2, sub_self] at this
    linarith only [this]
  refine sum_le_sum fun a _ => ?_
  rcases (hx.1 a).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, sub_zero]
    exact (hpos a).le
  · rw [← log_div (hpos a).ne' h0.ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (hpos a) h0)) h0.le).trans
      (le_of_eq ?_)
    field_simp

/-- Hedge plays the softmax of the score of dual averaging from zero with constant step
size `η`, where each action's payoff is its negative loss. -/
theorem toLp_hedge_weights (η : ℝ) (loss : ℕ → A → ℝ) (t : ℕ) :
    WithLp.toLp 2 (fun a => (hedge η loss t).weights a) =
      softmax (score (fun _ => η) (fun k => WithLp.toLp 2 fun a => -loss k a) 0 t) := by
  have hscore (a : A) :
      score (fun _ => η) (fun k => WithLp.toLp 2 fun a => -loss k a) 0 t a =
        -η * ∑ s ∈ range t, loss s a := by
    simp [score, WithLp.ofLp_sum, mul_sum]
  ext a
  simp only [softmax, hscore, hedge_weights]

end

end GameTheoryLib.NoRegret

module

public import GameTheoryLib.Repeated.NoRegret.EntropicHedge

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Hedge with two actions

With two actions, the softmax is the logistic function of the score difference. Hedge
therefore plays the first action with a probability that depends only on the difference
between the two cumulative losses.
-/

namespace GameTheoryLib.Examples.LogisticHedge

@[expose] public section

open Finset MathlibExtras NoRegret Real

/-- With two actions, the softmax is the logistic function of the score difference. -/
theorem softmax_true (y : EuclideanSpace ℝ Bool) :
    softmax y true = 1 / (1 + exp (y false - y true)) := by
  simp only [softmax, Fintype.sum_bool, exp_sub]
  field_simp

/-- Hedge plays an action with the logistic probability of its advantage in past losses. -/
theorem hedge_weights_true (η : ℝ) (loss : ℕ → Bool → ℝ) (t : ℕ) :
    (hedge η loss t).weights true =
      1 / (1 + exp (η * ∑ s ∈ range t, (loss s true - loss s false))) := by
  have h := congrArg (fun x : EuclideanSpace ℝ Bool => x true) (toLp_hedge_weights η loss t)
  refine h.trans ((softmax_true _).trans ?_)
  congr 3
  simp only [score, PiLp.add_apply, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, sum_sub_distrib, sum_neg_distrib, ← mul_sum]
  ring

end

end GameTheoryLib.Examples.LogisticHedge

module

public import GameTheoryLib.MathlibExtras.RelativeEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gibbs distributions on a finite set

The Gibbs distribution of the values `u` at the temperature `η` gives the outcome `a` a weight
proportional to `exp (u a / η)`. It is the only distribution that maximizes the average value plus
`η` times the entropy.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Finset Real

variable {A : Type*} [Fintype A]

/-- The Shannon entropy of a finite distribution, in nats. -/
@[expose] noncomputable def entropy (p : StdSimplex ℝ A) : ℝ := ∑ a, negMulLog (p.weights a)

/-- The entropy is not negative. -/
theorem entropy_nonneg (p : StdSimplex ℝ A) : 0 ≤ entropy p :=
  sum_nonneg fun a _ => negMulLog_nonneg (p.weights_nonneg a) (p.weights_apply_le_one a)

variable [Nonempty A]

/-- The normalization of the exponential weights. -/
@[expose] noncomputable def partitionFunction (η : ℝ) (u : A → ℝ) : ℝ := ∑ a, exp (u a / η)

theorem partitionFunction_pos (η : ℝ) (u : A → ℝ) : 0 < partitionFunction η u :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- The Gibbs distribution of the values `u` at the temperature `η`. -/
@[expose] noncomputable def gibbs (η : ℝ) (u : A → ℝ) : StdSimplex ℝ A where
  weights := Finsupp.equivFunOnFinite.symm fun a => exp (u a / η) / partitionFunction η u
  nonneg a := div_nonneg (exp_pos _).le (partitionFunction_pos η u).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, exp (u a / η) / partitionFunction η u = 1
    rw [← sum_div]
    exact div_self (partitionFunction_pos η u).ne'

@[simp]
theorem gibbs_weights (η : ℝ) (u : A → ℝ) (a : A) :
    (gibbs η u).weights a = exp (u a / η) / partitionFunction η u := rfl

theorem gibbs_weights_pos (η : ℝ) (u : A → ℝ) (a : A) : 0 < (gibbs η u).weights a :=
  div_pos (exp_pos _) (partitionFunction_pos η u)

/-- The Gibbs distribution is continuous in the values. -/
theorem continuous_gibbs (η : ℝ) : Continuous (gibbs η : (A → ℝ) → StdSimplex ℝ A) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ A).continuous_iff]
  refine continuous_pi fun a => Continuous.div (by fun_prop) ?_ fun u =>
    (partitionFunction_pos η u).ne'
  exact continuous_finsetSum _ fun b _ => by fun_prop

/-- The average value plus `η` times the entropy falls short of `η * log Z` by `η` times the
relative entropy with respect to the Gibbs distribution. -/
theorem iConvexComb_add_entropy {η : ℝ} (hη : η ≠ 0) (u : A → ℝ) (p : StdSimplex ℝ A) :
    p.iConvexComb u + η * entropy p =
      η * log (partitionFunction η u) - η * relEntropy p (gibbs η u) := by
  have hZ := partitionFunction_pos η u
  have h1 : log (partitionFunction η u) = ∑ a, p.weights a * log (partitionFunction η u) := by
    rw [← sum_mul, p.total_of_fintype, one_mul]
  rw [h1, iConvexComb_eq_univ_sum, entropy, relEntropy, mul_sum, mul_sum, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rcases (p.weights_nonneg a).eq_or_lt with h | h
  · simp [← h]
  · rw [log_div h.ne' (gibbs_weights_pos η u a).ne', gibbs_weights, log_div (exp_pos _).ne' hZ.ne',
      log_exp, negMulLog]
    field_simp
    ring

/-- The **Gibbs variational principle**: the Gibbs distribution maximizes the average value plus
`η` times the entropy. -/
theorem iConvexComb_add_entropy_le {η : ℝ} (hη : 0 < η) (u : A → ℝ) (p : StdSimplex ℝ A) :
    p.iConvexComb u + η * entropy p ≤ (gibbs η u).iConvexComb u + η * entropy (gibbs η u) := by
  rw [iConvexComb_add_entropy hη.ne', iConvexComb_add_entropy hη.ne', relEntropy_self]
  have := mul_nonneg hη.le (relEntropy_nonneg (p := p) fun a _ => gibbs_weights_pos η u a)
  linarith

/-- Only the Gibbs distribution attains the maximum. -/
theorem eq_gibbs_of_le {η : ℝ} (hη : 0 < η) {u : A → ℝ} {p : StdSimplex ℝ A}
    (h : (gibbs η u).iConvexComb u + η * entropy (gibbs η u) ≤ p.iConvexComb u + η * entropy p) :
    p = gibbs η u := by
  rw [iConvexComb_add_entropy hη.ne', iConvexComb_add_entropy hη.ne', relEntropy_self] at h
  have h0 : relEntropy p (gibbs η u) ≤ 0 := by
    by_contra! hpos
    linarith [mul_pos hη hpos]
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  have ha := sq_weights_sub_le_relEntropy (p := p) (fun a _ => gibbs_weights_pos η u a) a
  have : (p.weights a - (gibbs η u).weights a) ^ 2 = 0 :=
    le_antisymm (by linarith) (sq_nonneg _)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

/-- The entropy is at most the logarithm of the number of outcomes. -/
theorem entropy_le_log_card (p : StdSimplex ℝ A) : entropy p ≤ log (Fintype.card A) := by
  have h := iConvexComb_add_entropy one_ne_zero (fun _ => 0) p
  have hnn := relEntropy_nonneg (p := p) fun a _ => gibbs_weights_pos 1 (fun _ : A => 0) a
  rw [iConvexComb_const] at h
  simp only [partitionFunction, zero_div, exp_zero, sum_const, card_univ, nsmul_eq_mul, mul_one,
    one_mul, zero_add] at h
  linarith

/-- The uniform distribution attains the largest entropy. -/
theorem entropy_barycenter :
    entropy (StdSimplex.barycenter : StdSimplex ℝ A) = log (Fintype.card A) := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [entropy, StdSimplex.weights_barycenter_apply, negMulLog, log_inv, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp

end

end GameTheoryLib.MathlibExtras

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative entropy of finite distributions

The relative entropy of `p` with respect to `x` is the sum of `p i * log (p i / x i)`. It is not
negative if `x` gives weight to every outcome of `p`, and it is small only if `x` is close to `p`.

Mathlib defines `InformationTheory.klDiv` for measures, with values in `ℝ≥0∞`. Here the values are
real numbers, because the relative entropy is differentiated along paths in the simplex.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Real

variable {ι : Type*} [Fintype ι]

/-- The relative entropy, or Kullback–Leibler divergence, of `p` with respect to `x`. It has its
usual meaning only if `x` gives weight to every outcome of `p`. -/
@[expose] noncomputable def relEntropy (p x : StdSimplex ℝ ι) : ℝ :=
  ∑ i, p.weights i * log (p.weights i / x.weights i)

variable {p x : StdSimplex ℝ ι}

@[simp]
theorem relEntropy_self (p : StdSimplex ℝ ι) : relEntropy p p = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : p.weights i = 0
  · rw [hi, zero_mul]
  · rw [div_self hi, log_one, mul_zero]

/-- The relative entropy is at least the squared Hellinger distance. -/
theorem sum_sq_sqrt_sub_sqrt_le_relEntropy (h : ∀ i, 0 < p.weights i → 0 < x.weights i) :
    ∑ i, (√(p.weights i) - √(x.weights i)) ^ 2 ≤ relEntropy p x := by
  have key (i : ι) : 2 * p.weights i - 2 * (√(p.weights i) * √(x.weights i)) ≤
      p.weights i * log (p.weights i / x.weights i) := by
    rcases (p.weights_nonneg i).eq_or_lt with hi | hi
    · rw [← hi]
      simp
    · have ha := sqrt_pos.mpr hi
      have hb := sqrt_pos.mpr (h i hi)
      have hlog : 1 - √(x.weights i) / √(p.weights i) ≤ log (√(p.weights i) / √(x.weights i)) := by
        rw [← inv_div (√(x.weights i)), log_inv]
        linarith [log_le_sub_one_of_pos (div_pos hb ha)]
      have hsq : log (p.weights i / x.weights i) = 2 * log (√(p.weights i) / √(x.weights i)) := by
        rw [← sqrt_div hi.le, log_sqrt (div_pos hi (h i hi)).le]
        ring
      have h₁ := mul_le_mul_of_nonneg_left hlog (mul_pos two_pos hi).le
      have h₂ : 2 * p.weights i * (1 - √(x.weights i) / √(p.weights i)) =
          2 * p.weights i - 2 * (√(p.weights i) * √(x.weights i)) := by
        have h₃ : p.weights i = √(p.weights i) * √(p.weights i) := (mul_self_sqrt hi.le).symm
        have h₄ : p.weights i * (√(x.weights i) / √(p.weights i)) =
            √(p.weights i) * √(x.weights i) := by
          nth_rw 1 [h₃]
          field_simp
        linarith
      rw [hsq]
      linarith
  have hsum : ∑ i, (√(p.weights i) - √(x.weights i)) ^ 2 =
      ∑ i, (2 * p.weights i - 2 * (√(p.weights i) * √(x.weights i))) := by
    have h₁ : ∑ i, (√(p.weights i) - √(x.weights i)) ^ 2 -
        ∑ i, (2 * p.weights i - 2 * (√(p.weights i) * √(x.weights i))) =
          ∑ i, x.weights i - ∑ i, p.weights i := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination sq_sqrt (p.weights_nonneg i) + sq_sqrt (x.weights_nonneg i)
    rw [StdSimplex.total_of_fintype, StdSimplex.total_of_fintype, sub_self] at h₁
    exact sub_eq_zero.mp h₁
  rw [hsum]
  exact Finset.sum_le_sum fun i _ => key i

/-- The relative entropy is not negative. -/
theorem relEntropy_nonneg (h : ∀ i, 0 < p.weights i → 0 < x.weights i) : 0 ≤ relEntropy p x :=
  (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans (sum_sq_sqrt_sub_sqrt_le_relEntropy h)

/-- If the relative entropy is small, then all weights are close. -/
theorem sq_weights_sub_le_relEntropy (h : ∀ i, 0 < p.weights i → 0 < x.weights i) (i : ι) :
    (p.weights i - x.weights i) ^ 2 ≤ 4 * relEntropy p x := by
  have h₁ : (√(p.weights i) - √(x.weights i)) ^ 2 ≤ relEntropy p x :=
    (Finset.single_le_sum (f := fun i => (√(p.weights i) - √(x.weights i)) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (sum_sq_sqrt_sub_sqrt_le_relEntropy h)
  have hp : √(p.weights i) ≤ 1 := sqrt_le_one.mpr (p.weights_apply_le_one i)
  have hx : √(x.weights i) ≤ 1 := sqrt_le_one.mpr (x.weights_apply_le_one i)
  have h₂ : (√(p.weights i) + √(x.weights i)) ^ 2 ≤ 4 := by
    nlinarith [sqrt_nonneg (p.weights i), sqrt_nonneg (x.weights i)]
  calc (p.weights i - x.weights i) ^ 2
      = (√(p.weights i) + √(x.weights i)) ^ 2 * (√(p.weights i) - √(x.weights i)) ^ 2 := by
        rw [← mul_pow, ← sq_sub_sq, sq_sqrt (p.weights_nonneg i), sq_sqrt (x.weights_nonneg i)]
    _ ≤ 4 * relEntropy p x := mul_le_mul h₂ h₁ (sq_nonneg _) (by norm_num)

/-- The relative entropy is continuous in its second argument, at every distribution that gives
weight to every outcome of `p`. -/
theorem continuousAt_relEntropy (h : ∀ i, 0 < p.weights i → 0 < x.weights i) :
    ContinuousAt (relEntropy p) x := by
  refine tendsto_finsetSum _ fun i _ => ?_
  rcases (p.weights_nonneg i).eq_or_lt with hi | hi
  · simp only [← hi, zero_mul]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.mul (Filter.Tendsto.log ?_ (div_pos hi (h i hi)).ne')
    exact tendsto_const_nhds.div (StdSimplex.continuous_weights_apply ℝ i).continuousAt
      (h i hi).ne'

end

end GameTheoryLib.MathlibExtras

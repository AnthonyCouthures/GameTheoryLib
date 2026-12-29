module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Normalized discounted streams

Geometric weights give a uniform tail estimate for bounded streams. A bounded
sequence satisfying a Bellman inequality bounds the entire discounted sum.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Finset
open scoped Topology

/-- Discounted average with weight `1 - δ` on the first observation. -/
@[expose] noncomputable def discountedAverage (δ : ℝ) (r : ℕ → ℝ) : ℝ :=
  (1 - δ) * ∑' t : ℕ, δ ^ t * r t

variable {δ M : ℝ} {r s : ℕ → ℝ}

private theorem norm_discounted_le (h₀ : 0 ≤ δ) (hr : ∀ t, |r t| ≤ M) (t : ℕ) :
    ‖δ ^ t * r t‖ ≤ δ ^ t * M := by
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h₀ t)]
  exact mul_le_mul_of_nonneg_left (hr t) (pow_nonneg h₀ t)

/-- The normalized series converges for every bounded stream. -/
theorem hasSum_discountedAverage (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hr : ∀ t, |r t| ≤ M) :
    HasSum (fun t : ℕ => δ ^ t * ((1 - δ) * r t)) (discountedAverage δ r) := by
  have hs : Summable fun t : ℕ => δ ^ t * r t :=
    .of_norm_bounded ((summable_geometric_of_lt_one h₀ h₁).mul_right M) (norm_discounted_le h₀ hr)
  simpa only [discountedAverage, mul_left_comm (1 - δ)] using hs.hasSum.mul_left (1 - δ)

/-- The normalized average of a constant stream is that constant. -/
theorem discountedAverage_const (h₀ : 0 ≤ δ) (h₁ : δ < 1) (c : ℝ) :
    discountedAverage δ (fun _ => c) = c := by
  rw [discountedAverage, tsum_mul_right, tsum_geometric_of_lt_one h₀ h₁, ← mul_assoc,
    mul_inv_cancel₀ (sub_pos.mpr h₁).ne', one_mul]

/-- A uniform absolute bound is preserved by normalized discounting. -/
theorem abs_discountedAverage_le (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hr : ∀ t, |r t| ≤ M) :
    |discountedAverage δ r| ≤ M := by
  have h := tsum_of_norm_bounded ((hasSum_geometric_of_lt_one h₀ h₁).mul_right M)
    (norm_discounted_le h₀ hr)
  rw [discountedAverage, abs_mul, abs_of_pos (sub_pos.mpr h₁)]
  refine (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr h₁.le)).trans_eq ?_
  rw [← mul_assoc, mul_inv_cancel₀ (sub_pos.mpr h₁).ne', one_mul]

/-- Split off the first period, with weight `δ` left for the normalized tail. -/
theorem discountedAverage_eq (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hr : ∀ t, |r t| ≤ M) :
    discountedAverage δ r =
      (1 - δ) * r 0 + δ * discountedAverage δ (fun t => r (t + 1)) := by
  have h := hasSum_discountedAverage h₀ h₁ hr
  have ht := hasSum_discountedAverage h₀ h₁ (r := fun t => r (t + 1)) (fun t => hr _)
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add, pow_zero, one_mul, ← ht.tsum_eq,
    ← tsum_mul_left]
  simp only [pow_succ', mul_assoc]

/-- Agreement for `T` periods reduces the maximum possible payoff gap by `δ ^ T`. -/
theorem abs_discountedAverage_sub_le (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hr : ∀ t, |r t| ≤ M) (hs : ∀ t, |s t| ≤ M) {T : ℕ} (h : ∀ t < T, r t = s t) :
    |discountedAverage δ r - discountedAverage δ s| ≤ δ ^ T * (2 * M) := by
  induction T generalizing r s with
  | zero =>
    rw [pow_zero, one_mul, two_mul]
    exact (abs_sub _ _).trans (add_le_add (abs_discountedAverage_le h₀ h₁ hr)
      (abs_discountedAverage_le h₀ h₁ hs))
  | succ T ih =>
    rw [discountedAverage_eq h₀ h₁ hr, discountedAverage_eq h₀ h₁ hs, h 0 (Nat.succ_pos _),
      add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg h₀, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (ih (fun t => hr _) (fun t => hs _) fun t ht => h _ (Nat.succ_lt_succ ht)) h₀

/-- Telescope a Bellman inequality along a stream. The discounted terminal
bound vanishes, so the initial bound covers the sum. -/
theorem discounted_tsum_le {w : ℕ → ℝ} {v : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hs : HasSum (fun t : ℕ => δ ^ t * r t) v) (hw : ∀ t, |w t| ≤ M)
    (hstep : ∀ t, r t + δ * w (t + 1) ≤ w t) : v ≤ w 0 := by
  have hsum (n : ℕ) : ∑ k ∈ range n, δ ^ k * r k + δ ^ n * w n ≤ w 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := mul_le_mul_of_nonneg_left (hstep n) (pow_nonneg h₀ n)
      rw [sum_range_succ, pow_succ]
      linarith only [ih, this]
  have hzero : Tendsto (fun n => δ ^ n * w n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (norm_discounted_le h₀ hw) ?_
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).mul_const M
  have hlim := hs.tendsto_sum_nat.add hzero
  rw [add_zero] at hlim
  exact le_of_tendsto' hlim hsum

/-- A bounded sequence of continuation values satisfying the normalized recursion
computes the discounted average exactly. -/
theorem discountedAverage_eq_of_rec {w : ℕ → ℝ} {B : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hr : ∀ t, |r t| ≤ M) (hw : ∀ t, |w t| ≤ B)
    (hstep : ∀ t, (1 - δ) * r t + δ * w (t + 1) = w t) :
    discountedAverage δ r = w 0 := by
  have hs := hasSum_discountedAverage h₀ h₁ hr
  refine le_antisymm (discounted_tsum_le h₀ h₁ hs hw fun t => (hstep t).le) ?_
  apply neg_le_neg_iff.mp
  apply discounted_tsum_le (r := fun t => -((1 - δ) * r t)) (w := fun t => -w t)
    (M := B) h₀ h₁
  · simpa only [mul_neg] using hs.neg
  · simpa only [abs_neg] using hw
  · intro t
    rw [mul_neg, ← neg_add, hstep]

/-- At the limit the geometric sum is the fixed length `L`. After division
by the current weight, the required margin is independent of the discount. -/
theorem eventually_discounted_block_le {u w M C : ℝ} {L : ℕ}
    (hL : M - w + C < L * (w - u)) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ),
      (1 - δ) * M + δ * ((1 - δ ^ L) * u + δ ^ L * w) ≤ w - (1 - δ) * C := by
  have hc : Continuous (fun δ : ℝ => δ * (∑ n ∈ Finset.range L, δ ^ n) * (w - u)) := by
    fun_prop
  have he : ∀ᶠ δ in 𝓝 (1 : ℝ),
      M - w + C < δ * (∑ n ∈ Finset.range L, δ ^ n) * (w - u) :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa using hL))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ h hδ
  have h₁ : δ < 1 := hδ
  have hm := mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr h₁.le)
  linear_combination hm + δ * (w - u) * geom_sum_mul_neg δ L

end

end GameTheoryLib.MathlibExtras

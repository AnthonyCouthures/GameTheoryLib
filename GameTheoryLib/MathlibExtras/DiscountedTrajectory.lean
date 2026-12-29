module

public import GameTheoryLib.MathlibExtras.TrajectoryMeasure

import GameTheoryLib.MathlibExtras.DiscountedStream
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Discounted sums along random sequences

Each new symbol brings a reward that may depend on the entire past. If a
function of the past always covers the next expected reward plus its own
discounted value afterwards, then its value at the start bounds the expected
discounted sum of all rewards. The symbols need not form a Markov chain.
-/

namespace GameTheoryLib.MathlibExtras.Trajectory

public section

open Convexity Filter MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
  (p : (n : ℕ) → (Fin n → X) → StdSimplex ℝ X) {β R B : ℝ}
  {r : (n : ℕ) → (Fin n → X) → X → ℝ} {W : (n : ℕ) → (Fin n → X) → ℝ}

private theorem integrable_step {μ : Measure (ℕ → X)} [IsFiniteMeasure μ] (n : ℕ)
    (f : (Fin n → X) → X → ℝ) : Integrable (fun x => f (past n x) (x n)) μ :=
  integrable_past (n + 1) fun u : Fin (n + 1) → X => f (Fin.init u) (u (Fin.last n))

/-- For bounded rewards, the expectation of a discounted sum is the discounted sum of the
expectations. -/
theorem hasSum_integral_discounted (h₀ : 0 ≤ β) (h₁ : β < 1) (hr : ∀ n u x, |r n u x| ≤ R) :
    HasSum (fun n : ℕ => β ^ n * ∫ x, r n (past n x) (x n) ∂law p)
      (∫ x, ∑' n : ℕ, β ^ n * r n (past n x) (x n) ∂law p) := by
  have hb (n : ℕ) (x : ℕ → X) : ‖β ^ n * r n (past n x) (x n)‖ ≤ R * β ^ n := by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h₀ n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hr _ _ _) (pow_nonneg h₀ n)
  have hi (n : ℕ) : Integrable (fun x => β ^ n * r n (past n x) (x n)) (law p) :=
    (integrable_step n (r n)).const_mul _
  have hs : Summable fun n : ℕ => ∫ x, ‖β ^ n * r n (past n x) (x n)‖ ∂law p := by
    refine .of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one h₀ h₁).mul_left R)
    refine (integral_mono (hi n).norm (integrable_const _) (hb n)).trans_eq ?_
    simp
  have h := hasSum_integral_of_summable_integral_norm hi hs
  simpa only [integral_const_mul] using h

/-- If the next expected reward plus the discounted value `W` afterwards never exceeds
`W` before, then `W` at the empty past bounds the expected discounted sum of rewards. -/
theorem integral_tsum_le (h₀ : 0 ≤ β) (h₁ : β < 1) (hr : ∀ n u x, |r n u x| ≤ R)
    (hB : ∀ n u, |W n u| ≤ B)
    (hW : ∀ n u, ((p n u).iConvexComb fun x => r n u x + β * W (n + 1) (Fin.snoc u x)) ≤ W n u) :
    ∫ x, ∑' n : ℕ, β ^ n * r n (past n x) (x n) ∂law p ≤ W 0 Fin.elim0 := by
  let w (n : ℕ) : ℝ := ∫ x, W n (past n x) ∂law p
  have hw (n : ℕ) : |w n| ≤ B := by
    simpa only [probReal_univ, mul_one, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := law p) (f := fun x => W n (past n x))
        (Eventually.of_forall fun x => hB n _)
  have hstep (n : ℕ) : ∫ x, r n (past n x) (x n) ∂law p + β * w (n + 1) ≤ w n := by
    have hsnoc (x : ℕ → X) : W (n + 1) (past (n + 1) x) = W (n + 1) (Fin.snoc (past n x) (x n)) :=
      congrArg _ (Fin.snoc_init_self (past (n + 1) x)).symm
    have h := integral_step p n fun u x => r n u x + β * W (n + 1) (Fin.snoc u x)
    rw [integral_add (integrable_step n (r n)) ((integrable_step n fun u x =>
      W (n + 1) (Fin.snoc u x)).const_mul β), integral_const_mul] at h
    simp only [w, hsnoc]
    rw [h]
    exact integral_mono (integrable_past n fun u => (p n u).iConvexComb fun x =>
      r n u x + β * W (n + 1) (Fin.snoc u x)) (integrable_past n (W n)) fun x => hW n _
  have hw₀ : w 0 = W 0 Fin.elim0 := by
    have (x : ℕ → X) : past 0 x = Fin.elim0 := Subsingleton.elim _ _
    simp [w, this]
  exact (discounted_tsum_le h₀ h₁ (hasSum_integral_discounted p h₀ h₁ hr) hw hstep).trans_eq hw₀

/-- Exact delivery of bounded promises identifies the expected discounted
sum, including at a fresh start after any prescribed history. -/
theorem integral_tsum_eq (h₀ : 0 ≤ β) (h₁ : β < 1) (hr : ∀ n u x, |r n u x| ≤ R)
    (hB : ∀ n u, |W n u| ≤ B)
    (hW : ∀ n u, ((p n u).iConvexComb fun x => r n u x + β * W (n + 1) (Fin.snoc u x)) = W n u) :
    ∫ x, ∑' n : ℕ, β ^ n * r n (past n x) (x n) ∂law p = W 0 Fin.elim0 := by
  refine le_antisymm (integral_tsum_le p h₀ h₁ hr hB fun n u => (hW n u).le) ?_
  have h := integral_tsum_le p (r := fun n u x => -r n u x) (W := fun n u => -W n u)
    (R := R) (B := B) h₀ h₁ (by simpa only [abs_neg] using hr)
    (by simpa only [abs_neg] using hB) (by
      intro n u
      rw [← hW n u]
      simp only [mul_neg, ← neg_add, iConvexComb_eq_sum, Finsupp.sum, smul_neg,
        Finset.sum_neg_distrib, le_refl])
  simpa only [mul_neg, tsum_neg, integral_neg, neg_le_neg_iff] using h

section Discrete

omit [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Expected discounted sum for a finite alphabet with the discrete σ-algebra. -/
@[expose] noncomputable def expectedSum (β : ℝ)
    (p : (n : ℕ) → (Fin n → X) → StdSimplex ℝ X)
    (r : (n : ℕ) → (Fin n → X) → X → ℝ) : ℝ :=
  letI : MeasurableSpace X := ⊤
  letI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  ∫ x, ∑' n : ℕ, β ^ n * r n (past n x) (x n) ∂law p

/-- A bounded family of upper estimates bounds the discrete path expectation. -/
theorem expectedSum_le (h₀ : 0 ≤ β) (h₁ : β < 1) (hr : ∀ n u x, |r n u x| ≤ R)
    (hB : ∀ n u, |W n u| ≤ B)
    (hW : ∀ n u, ((p n u).iConvexComb fun x => r n u x + β * W (n + 1) (Fin.snoc u x)) ≤ W n u) :
    expectedSum β p r ≤ W 0 Fin.elim0 := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  exact integral_tsum_le p h₀ h₁ hr hB hW

/-- Exact one-step identities determine the discrete path expectation. -/
theorem expectedSum_eq (h₀ : 0 ≤ β) (h₁ : β < 1) (hr : ∀ n u x, |r n u x| ≤ R)
    (hB : ∀ n u, |W n u| ≤ B)
    (hW : ∀ n u, ((p n u).iConvexComb fun x => r n u x + β * W (n + 1) (Fin.snoc u x)) = W n u) :
    expectedSum β p r = W 0 Fin.elim0 := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  exact integral_tsum_eq p h₀ h₁ hr hB hW

end Discrete

end

end GameTheoryLib.MathlibExtras.Trajectory

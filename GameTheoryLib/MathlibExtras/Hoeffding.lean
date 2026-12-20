module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import GameTheoryLib.MathlibExtras.TrajectoryMeasure
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's lemma for simplex averages

The probability measure of a real simplex turns Mathlib's centered
sub-Gaussian estimate into an exponential bound for a weighted sum.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory Real

/-- The exponential moment on a bounded interval is controlled by the mean
and the squared interval length.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), Lemma 2.2. -/
theorem iConvexComb_exp_le {A : Type*} [Finite A] (p : StdSimplex ℝ A)
    {f : A → ℝ} {a b : ℝ} (hf : ∀ i, f i ∈ Set.Icc a b) (t : ℝ) :
    (p.iConvexComb fun i => exp (t * f i)) ≤
      exp (t * p.iConvexComb f + t ^ 2 * (b - a) ^ 2 / 8) := by
  let : MeasurableSpace A := ⊤
  let μ := (Trajectory.toPMF p).toMeasure
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := f)
    (measurable_of_finite f).aemeasurable (Filter.Eventually.of_forall hf)).mgf_le t
  rw [show (fun i => f i - ∫ x, f x ∂μ) = (fun i => f i + -(∫ x, f x ∂μ)) by
    funext i; exact sub_eq_add_neg .., mgf_add_const, mul_neg, exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (exp_pos _), mgf, Trajectory.integral_toPMF, Trajectory.integral_toPMF,
    ← exp_add] at h
  convert h using 2
  simp [field]
  ring

end

end GameTheoryLib

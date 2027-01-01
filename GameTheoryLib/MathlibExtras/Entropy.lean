module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Entropy of finitely supported laws

The entropy is the average of minus the logarithm of the weights. Logarithms are natural, so the
entropy is in nats.

This `entropy` is a function of a law in `StdSimplex ℝ A`. The function `negEntropy` in
`NegEntropy.lean` has the opposite sign and takes a point of `EuclideanSpace ℝ A`, for mirror maps.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Real

variable {A : Type*}

/-- The Shannon entropy in nats of a finitely supported law.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §1.1. -/
@[expose] noncomputable def entropy (p : StdSimplex ℝ A) : ℝ :=
  p.iConvexComb fun a => -log (p.weights a)

/-- Entropy is not negative. -/
theorem entropy_nonneg (p : StdSimplex ℝ A) : 0 ≤ entropy p := by
  rw [entropy, ← iConvexComb_const p (0 : ℝ)]
  exact iConvexComb_mono fun a _ =>
    neg_nonneg.mpr (log_nonpos (p.weights_nonneg a) (p.weights_apply_le_one a))

/-- On a finite type, the entropy is a sum over all points. -/
theorem entropy_eq_univ_sum [Fintype A] (p : StdSimplex ℝ A) :
    entropy p = ∑ a, negMulLog (p.weights a) := by
  rw [entropy, iConvexComb_eq_univ_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [negMulLog, neg_mul, mul_neg]

end

end GameTheoryLib.MathlibExtras

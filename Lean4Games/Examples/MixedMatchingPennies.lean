module

public import Lean4Games.Examples.MatchingPennies
public import Lean4Games.ZeroSum.MixedStrategy
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

/-!
# Mixed matching pennies

The cost is the probability that the two signs match. If either player draws
a fair sign, this probability is one half against every opposing distribution.
The uniform strategy is Mathlib's `StdSimplex.barycenter` on `Bool`.
-/

namespace Lean4Games.Examples.MatchingPennies

@[expose] public section

open Convexity

/-- Only pairs of equal signs contribute to the expected cost. -/
theorem expectedCost_eq_sum_mul (p q : MixedStrategy Bool) :
    (game ℝ).expectedCost p q = ∑ b, p.weights b * q.weights b := by
  rw [ZeroSumGame.expectedCost_eq_sum]
  simp [game]

/-- A uniform row forces expected cost one half against every column mixture. -/
theorem expectedCost_uniform_left (q : MixedStrategy Bool) :
    (game ℝ).expectedCost .barycenter q = 1 / 2 := by
  rw [expectedCost_eq_sum_mul]
  simp_rw [StdSimplex.weights_barycenter_apply]
  rw [← Finset.mul_sum, q.total_of_fintype]
  simp [one_div]

/-- A uniform column forces expected cost one half against every row mixture. -/
theorem expectedCost_uniform_right (p : MixedStrategy Bool) :
    (game ℝ).expectedCost p .barycenter = 1 / 2 := by
  rw [expectedCost_eq_sum_mul]
  simp_rw [StdSimplex.weights_barycenter_apply]
  rw [← Finset.sum_mul, p.total_of_fintype]
  simp [one_div]

/-- Two independent fair signs form a saddle of the mixed game. -/
theorem uniform_saddle : (game ℝ).mixedExtension.IsSaddlePoint .barycenter .barycenter := by
  intro p q
  exact (expectedCost_uniform_left q).le.trans (expectedCost_uniform_right p).ge

end

end Lean4Games.Examples.MatchingPennies

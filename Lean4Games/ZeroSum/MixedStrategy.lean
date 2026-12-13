module

public import Lean4Games.Core.TwoPlayer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import Lean4Games.MathlibExtras.StdSimplex

/-!
# Mixed strategies and best responses

The players draw their actions independently. Holding the opponent's distribution
fixed, a best response may randomize among tied optimal actions. Every action
with positive probability must itself be optimal.
-/

namespace Lean4Games

@[expose] public section

open Convexity

/-- A mixed strategy is a finitely supported probability distribution on actions.
The pure action `a` is represented by `StdSimplex.single a`. -/
abbrev MixedStrategy (A : Type*) := StdSimplex ℝ A

namespace ZeroSumGame

variable {U : Type u} {W : Type v} (G : ZeroSumGame U W ℝ)

/-- Expected cost of independent draws. First average each row against `q`,
then average the resulting row costs against `p`.

Reference: LaValle, *Planning Algorithms* (2006), §9.3.3, equations (9.57)–(9.58). -/
noncomputable def expectedCost (p : MixedStrategy U) (q : MixedStrategy W) : ℝ :=
  p.iConvexComb fun u => q.iConvexComb (G.cost u)

/-- The zero-sum game in which the players choose distributions and pay expected cost. -/
noncomputable def mixedExtension : ZeroSumGame (MixedStrategy U) (MixedStrategy W) ℝ where
  cost := G.expectedCost

variable (p : MixedStrategy U) (q : MixedStrategy W)

@[simp]
theorem mixedExtension_cost : G.mixedExtension.cost p q = G.expectedCost p q := rfl

/-- Playing two point masses recovers the original pure cost. -/
@[simp]
theorem expectedCost_single_single (u : U) (w : W) :
    G.expectedCost (.single u) (.single w) = G.cost u w := by
  simp only [expectedCost, iConvexComb_single]

/-- On finite action types each entry has weight equal to the product of its
row and column probabilities.

Reference: LaValle, *Planning Algorithms* (2006), §9.3.3, equation (9.57). -/
theorem expectedCost_eq_sum [Fintype U] [Fintype W] :
    G.expectedCost p q = ∑ u, ∑ w, p.weights u * q.weights w * G.cost u w := by
  simp [expectedCost, Finsupp.sum_fintype, Finset.mul_sum, mul_assoc]

/-- The same expected cost results from averaging the column costs against `q`. -/
theorem expectedCost_eq_iConvexComb_right :
    G.expectedCost p q = q.iConvexComb fun w => p.iConvexComb fun u => G.cost u w :=
  iConvexComb_comm p q G.cost

/-- Mixing row strategies averages their costs against the fixed column strategy. -/
theorem isAffineMap_expectedCost_left :
    IsAffineMap ℝ (fun p => G.expectedCost p q) :=
  (StdSimplex.affineMapMk (R := ℝ) fun u => q.iConvexComb (G.cost u)).isAffineMap

/-- Mixing column strategies averages their costs against the fixed row strategy. -/
theorem isAffineMap_expectedCost_right : IsAffineMap ℝ (G.expectedCost p) := by
  change IsAffineMap ℝ (fun q => G.expectedCost p q)
  simp_rw [expectedCost_eq_iConvexComb_right]
  exact (StdSimplex.affineMapMk (R := ℝ) fun w => p.iConvexComb fun u => G.cost u w).isAffineMap

/-- Against a fixed column mixture, a row mixture minimizes expected cost iff
every row in its support does at least as well as every pure row.

Reference: LaValle, *Planning Algorithms* (2006), §9.3.3. -/
theorem minimizes_expectedCost_iff :
    (∀ p', G.expectedCost p q ≤ G.expectedCost p' q) ↔
      ∀ u ∈ p.weights.support, ∀ u',
        G.expectedCost (.single u) q ≤ G.expectedCost (.single u') q := by
  simpa only [expectedCost, iConvexComb_single] using
    iConvexComb_min_iff p (fun u => q.iConvexComb (G.cost u))

/-- Against a fixed row mixture, a column mixture maximizes expected cost iff
every column in its support does at least as well as every pure column.

Reference: LaValle, *Planning Algorithms* (2006), §9.3.3. -/
theorem maximizes_expectedCost_iff :
    (∀ q', G.expectedCost p q' ≤ G.expectedCost p q) ↔
      ∀ w ∈ q.weights.support, ∀ w',
        G.expectedCost p (.single w') ≤ G.expectedCost p (.single w) := by
  simpa only [expectedCost_eq_iConvexComb_right, iConvexComb_single] using
    iConvexComb_max_iff q (fun w => p.iConvexComb fun u => G.cost u w)

end ZeroSumGame

end

end Lean4Games

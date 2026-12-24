module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Probability mass functions of real standard simplices

A finitely supported real standard simplex induces a `PMF` whose Bochner
integral against any function on a finite measurable space agrees with the
simplex convex combination.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity MeasureTheory
open scoped ENNReal

variable {X E : Type*}

/-- The probability mass function of a finitely supported real simplex. -/
noncomputable def toPMF (p : StdSimplex ℝ X) : PMF X :=
  PMF.ofFinset (fun x => ENNReal.ofReal (p.weights x)) p.weights.support
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.weights_nonneg i),
      show ∑ i ∈ p.weights.support, p.weights i = 1 from p.total, ENNReal.ofReal_one])
    (fun x hx => by simp [Finsupp.notMem_support_iff.mp hx])

@[simp]
theorem toPMF_apply (p : StdSimplex ℝ X) (x : X) :
    toPMF p x = ENNReal.ofReal (p.weights x) := by
  unfold toPMF
  rfl

attribute [local instance] ConvexSpace.ofModule in
/-- Integration against the discrete measure agrees with the weighted average. -/
theorem integral_toPMF [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (q : StdSimplex ℝ X) (f : X → E) :
    ∫ x, f x ∂(toPMF q).toMeasure = q.iConvexComb f := by
  let := Fintype.ofFinite X
  rw [PMF.integral_eq_sum, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp only [toPMF_apply, ENNReal.toReal_ofReal (q.weights_nonneg _)]

end

end GameTheoryLib.MathlibExtras

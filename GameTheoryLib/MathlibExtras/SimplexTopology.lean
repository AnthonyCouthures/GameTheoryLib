module

public import GameTheoryLib.MathlibExtras.Mixture
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# Neighborhoods in the simplex

On finitely many outcomes, two distributions are close if all of their weights are close. A mixture
of two distributions converges to the first one if the weight of the second one tends to zero.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter Set
open scoped Topology

variable {ι : Type*}

/-- The distributions whose weights all differ from those of `x` by less than `δ` form a basis of
neighborhoods. -/
theorem nhds_basis_weights [Finite ι] (x : StdSimplex ℝ ι) :
    (𝓝 x).HasBasis (fun δ : ℝ => 0 < δ) fun δ => {y | ∀ i, |y.weights i - x.weights i| < δ} := by
  let := Fintype.ofFinite ι
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).isInducing.nhds_eq_comap]
  refine (Metric.nhds_basis_ball.comap _).congr (fun _ => Iff.rfl) fun δ hδ => ?_
  ext y
  simp [dist_pi_lt_iff hδ, Real.dist_eq]

/-- A mixture with a small weight on `y` is close to `x`. -/
theorem tendsto_mix (x y : StdSimplex ℝ ι) : Tendsto (mix x y) (𝓝[>] 0) (𝓝 x) := by
  have h : ContinuousOn (mix x y) (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (StdSimplex.continuous_convexCombPair x y).congr fun t => ?_
    change _ = mix x y t
    rw [mix, dite_eq_left t.2]
    rfl
  have h₀ := h 0 (left_mem_Icc.mpr zero_le_one)
  rw [ContinuousWithinAt, mix_zero] at h₀
  exact h₀.mono_left (nhdsWithin_le_iff.mpr
    (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self))

end

end GameTheoryLib.MathlibExtras

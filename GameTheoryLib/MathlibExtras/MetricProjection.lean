module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.Linarith

/-!
# Metric projection onto a convex set

Mathlib's Hilbert projection theorem supplies a nearest point in any
nonempty complete convex set. Its normal inequality determines that point
uniquely and bounds the distance between two projections.
-/

namespace GameTheoryLib.MathlibExtras

public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} (hne : K.Nonempty) (hc : IsComplete K) (hv : Convex ℝ K)

/-- The nearest point of a nonempty complete convex set, with membership
recorded in the target type. -/
noncomputable def metricProjection (x : E) : K :=
  let h := exists_norm_eq_iInf_of_complete_convex hne hc hv x
  ⟨h.choose, h.choose_spec.1⟩

/-- The residual of projection has nonpositive inner product with every
feasible displacement from the projected point.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems* (2003), vol. I, Theorem 1.5.5(b). -/
theorem metricProjection_inner_le_zero (x : E) :
    ∀ y ∈ K, ⟪x - metricProjection hne hc hv x, y - metricProjection hne hc hv x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hv (metricProjection hne hc hv x).property).mp
    (exists_norm_eq_iInf_of_complete_convex hne hc hv x).choose_spec.2

/-- The projection of a point is at the distance of the point from the set. -/
theorem norm_sub_metricProjection (x : E) :
    ‖x - metricProjection hne hc hv x‖ = Metric.infDist x K := by
  rw [Metric.infDist_eq_iInf]
  simp only [dist_eq_norm]
  exact (exists_norm_eq_iInf_of_complete_convex hne hc hv x).choose_spec.2

/-- The projection does not move the points of the set. -/
theorem metricProjection_of_mem {x : E} (hx : x ∈ K) : (metricProjection hne hc hv x : E) = x := by
  have h := norm_sub_metricProjection hne hc hv x
  rw [Metric.infDist_zero_of_mem hx, norm_eq_zero, sub_eq_zero] at h
  exact h.symm

private theorem dist_le_of_normal {x y : E} {p q : K}
    (hp : ⟪x - p, (q : E) - p⟫ ≤ 0) (hq : ⟪y - q, (p : E) - q⟫ ≤ 0) :
    dist p q ≤ dist x y := by
  rcases eq_or_ne p q with rfl | h
  · rw [dist_self]
    exact dist_nonneg
  have hpos : 0 < ‖(p : E) - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (mt Subtype.ext h))
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  apply le_of_mul_le_mul_right _ hpos
  rw [← real_inner_self_eq_norm_mul_norm]
  refine le_trans ?_ (real_inner_le_norm (x - y) ((p : E) - q))
  rw [← neg_sub (p : E) q, inner_neg_right] at hp
  simp only [inner_sub_left] at hp hq ⊢
  linarith

/-- The normal inequality also suffices to identify the projection. -/
theorem metricProjection_eq_iff (x : E) (p : K) :
    metricProjection hne hc hv x = p ↔ ∀ y ∈ K, ⟪x - p, y - p⟫ ≤ 0 := by
  constructor
  · rintro rfl
    exact metricProjection_inner_le_zero hne hc hv x
  · intro hp
    have h := dist_le_of_normal (metricProjection_inner_le_zero hne hc hv x p p.property)
      (hp _ (metricProjection hne hc hv x).property)
    exact dist_eq_zero.mp (le_antisymm (h.trans_eq (dist_self x)) dist_nonneg)

/-- Metric projection is nonexpansive.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems* (2003), vol. I, Theorem 1.5.5(d). -/
theorem lipschitzWith_metricProjection : LipschitzWith 1 (metricProjection hne hc hv) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  exact dist_le_of_normal
    (metricProjection_inner_le_zero hne hc hv x _ (metricProjection hne hc hv y).property)
    (metricProjection_inner_le_zero hne hc hv y _ (metricProjection hne hc hv x).property)

end

end GameTheoryLib.MathlibExtras

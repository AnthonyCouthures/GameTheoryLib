module

public import GameTheoryLib.MathlibExtras.MetricProjection
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Tactic.Linarith

/-!
# Variational inequalities and projected steps

The field only needs to satisfy the bounds on the feasible set. Strict
monotonicity gives uniqueness conditional on existence. For a strongly
monotone Lipschitz field the projected step contracts, so Banach's theorem
also supplies a solution on a nonempty complete convex set.
-/

namespace GameTheoryLib.MathlibExtras

@[expose] public section

open scoped NNReal RealInnerProductSpace
open Function

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A feasible point solves the variational inequality for `F` if every
feasible displacement has nonnegative inner product with the field there. -/
def SolvesVI (K : Set E) (F : E → E) (x : K) : Prop :=
  ∀ y ∈ K, 0 ≤ ⟪F x, y - x⟫

/-- Strict monotonicity of an operator in the inner-product sense. -/
def StrictlyMonotoneOn (K : Set E) (F : E → E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y → 0 < ⟪F x - F y, x - y⟫

/-- A lower bound on the inner product of field and argument differences.
A positive modulus `m` gives strong monotonicity. -/
def StronglyMonotoneOn (K : Set E) (F : E → E) (m : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, m * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫

variable {K : Set E} {F : E → E} {m α : ℝ} {L : ℝ≥0}

/-- A positive strong monotonicity modulus implies strict monotonicity. -/
theorem StronglyMonotoneOn.strict (h : StronglyMonotoneOn K F m) (hm : 0 < m) :
    StrictlyMonotoneOn K F := by
  intro x hx y hy hne
  exact lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))
    (h x hx y hy)

/-- Testing each solution against the other rules out two distinct solutions
for a strictly monotone field on any set.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems* (2003), vol. I, Theorem 2.3.3(a). -/
theorem SolvesVI.unique {x y : K} (hx : SolvesVI K F x) (hy : SolvesVI K F y)
    (h : StrictlyMonotoneOn K F) : x = y := by
  apply Subtype.ext
  by_contra hne
  have hxy := hx y y.property
  rw [← neg_sub (x : E) y, inner_neg_right, neg_nonneg] at hxy
  have hpos := h x x.property y y.property hne
  rw [inner_sub_left, sub_pos] at hpos
  exact hpos.not_ge (hxy.trans (hy x x.property))

variable (hne : K.Nonempty) (hc : IsComplete K) (hv : Convex ℝ K)

/-- Take a forward step along `-F`, then project back into the feasible set. -/
noncomputable def projectedStep (F : E → E) (α : ℝ) (x : K) : K :=
  metricProjection hne hc hv ((x : E) - α • F x)

/-- A positive step has exactly the VI solutions as fixed points.

Reference: Lohawech, Kaewcharoen & Farajzadeh, *Algorithms for the common solution of the
split variational inequality problems and fixed point problems with applications* (2018), §1. -/
theorem solvesVI_iff_isFixedPt (hα : 0 < α) (x : K) :
    SolvesVI K F x ↔ IsFixedPt (projectedStep hne hc hv F α) x := by
  unfold IsFixedPt projectedStep SolvesVI
  rw [metricProjection_eq_iff]
  simp only [sub_right_comm (x : E) (α • F x) x, sub_self, zero_sub, inner_neg_left,
    real_inner_smul_left, neg_nonpos, mul_nonneg_iff_of_pos_left hα]

/-- The factor on squared distances is `1 - 2αm + α²L²`. This estimate holds
for every nonnegative step size, even beyond the contraction range. -/
theorem projectedStep_dist_sq_le (hmono : StronglyMonotoneOn K F m)
    (hlip : LipschitzOnWith L F K) (hα : 0 ≤ α) (x y : K) :
    dist (projectedStep hne hc hv F α x) (projectedStep hne hc hv F α y) ^ 2 ≤
      (1 - 2 * α * m + α ^ 2 * (L : ℝ) ^ 2) * dist x y ^ 2 := by
  have hp := (lipschitzWith_metricProjection hne hc hv).dist_le_mul
    ((x : E) - α • F x) ((y : E) - α • F y)
  rw [NNReal.coe_one, one_mul] at hp
  refine (pow_le_pow_left₀ dist_nonneg hp 2).trans ?_
  have hl := pow_le_pow_left₀ dist_nonneg (hlip.dist_le_mul x x.property y y.property) 2
  rw [dist_eq_norm, dist_eq_norm] at hl
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, sub_sub_sub_comm, ← smul_sub,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hα]
  linarith only [mul_le_mul_of_nonneg_left (hmono x x.property y y.property) hα,
    mul_le_mul_of_nonneg_left hl (sq_nonneg α)]

/-- Every step strictly between zero and `2m/L²` makes the projected map a
contraction. The real square root also handles a singleton feasible set.

Reference: Lohawech, Kaewcharoen & Farajzadeh, *Algorithms for the common solution of the
split variational inequality problems and fixed point problems with applications* (2018), §1,
equation (1.2). -/
theorem contractingWith_projectedStep (hmono : StronglyMonotoneOn K F m)
    (hlip : LipschitzOnWith L F K) (hL : 0 < L)
    (hα : 0 < α) (hstep : α < 2 * m / (L : ℝ) ^ 2) :
    ContractingWith ⟨Real.sqrt (1 - 2 * α * m + α ^ 2 * (L : ℝ) ^ 2), Real.sqrt_nonneg _⟩
      (projectedStep hne hc hv F α) := by
  constructor
  · change Real.sqrt (1 - 2 * α * m + α ^ 2 * (L : ℝ) ^ 2) < 1
    apply (Real.sqrt_lt' zero_lt_one).mpr
    have h := (lt_div_iff₀ (sq_pos_of_pos (NNReal.coe_pos.mpr hL))).mp hstep
    linarith only [mul_lt_mul_of_pos_left h hα]
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h := Real.le_sqrt_of_sq_le
      (projectedStep_dist_sq_le hne hc hv hmono hlip hα.le x y)
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq dist_nonneg] at h
    exact h

include hne hc hv in
/-- A strongly monotone Lipschitz field on a nonempty complete convex set
has a unique VI solution. The step `m/(max L 1)²` lies inside the contraction range.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems* (2003), vol. I, Theorem 2.3.3(b), where continuity is enough
in finite dimension. -/
theorem existsUnique_solvesVI (hmono : StronglyMonotoneOn K F m)
    (hlip : LipschitzOnWith L F K) (hm : 0 < m) :
    ∃! x : K, SolvesVI K F x := by
  let : Nonempty K := hne.to_subtype
  let : CompleteSpace K := completeSpace_coe_iff_isComplete.mpr hc
  let L' : ℝ≥0 := max L 1
  have hL' : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hsq := sq_pos_of_pos (NNReal.coe_pos.mpr hL')
  have hα := div_pos hm hsq
  have hstep := div_lt_div_of_pos_right (show m < 2 * m by linarith) hsq
  have h := contractingWith_projectedStep hne hc hv hmono
    (hlip.weaken (le_max_left L 1)) hL' hα hstep
  simp_rw [solvesVI_iff_isFixedPt hne hc hv hα]
  exact ⟨_, h.fixedPoint_isFixedPt, fun _ => h.fixedPoint_unique⟩

end

end GameTheoryLib.MathlibExtras

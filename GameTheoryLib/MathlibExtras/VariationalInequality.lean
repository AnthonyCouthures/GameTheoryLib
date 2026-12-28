module

public import GameTheoryLib.MathlibExtras.MetricProjection
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Variational inequalities and projected steps

The field only needs to satisfy the bounds on the feasible set. Strict
monotonicity gives uniqueness conditional on existence. For a strongly
monotone Lipschitz field the projected step contracts, so Banach's theorem
also supplies a solution on a nonempty complete convex set.

At every point outside a variationally stable set, the field makes a positive inner
product with the displacement from each point of the set. Stability of a solution
follows from strict monotonicity, but also occurs without it, and stable sets can
contain many points.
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

variable {K S : Set E} {F : E → E} {m α : ℝ} {L : ℝ≥0}

/-- A positive strong monotonicity modulus implies strict monotonicity. -/
theorem StronglyMonotoneOn.strict (h : StronglyMonotoneOn K F m) (hm : 0 < m) :
    StrictlyMonotoneOn K F := by
  intro x hx y hy hne
  exact lt_of_lt_of_le (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))
    (h x hx y hy)

/-- Two solutions have the same image under `g` if the field is strictly monotone between
points with different images. For the identity, this is uniqueness of the solution. For a
coordinate or a marginal, the solutions agree in this part only. -/
theorem SolvesVI.map_eq {α : Type*} {g : E → α} {x y : K} (hx : SolvesVI K F x)
    (hy : SolvesVI K F y) (h : ∀ x ∈ K, ∀ y ∈ K, g x ≠ g y → 0 < ⟪F x - F y, x - y⟫) :
    g x = g y := by
  by_contra hne
  have hxy := hx y y.property
  rw [← neg_sub (x : E) y, inner_neg_right, neg_nonneg] at hxy
  have hpos := h x x.property y y.property hne
  rw [inner_sub_left, sub_pos] at hpos
  exact hpos.not_ge (hxy.trans (hy x x.property))

/-- Testing each solution against the other rules out two distinct solutions
for a strictly monotone field on any set.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems* (2003), vol. I, Theorem 2.3.3(a). -/
theorem SolvesVI.unique {x y : K} (hx : SolvesVI K F x) (hy : SolvesVI K F y)
    (h : StrictlyMonotoneOn K F) : x = y :=
  Subtype.ext (hx.map_eq (g := id) hy h)

/-- If a continuous field passes the test at every other point of a convex set, then `x`
solves the variational inequality. The field need not be monotone. This is one direction
of Minty's lemma, `solvesVI_iff_forall_inner` in `MathlibExtras/MonotoneVI.lean`. -/
theorem solvesVI_of_forall_inner (hv : Convex ℝ K) (hF : ContinuousOn F K) (x : K)
    (h : ∀ y ∈ K, 0 ≤ ⟪F y, y - x⟫) : SolvesVI K F x := by
  intro y hy
  let c : ℝ → E := fun t => (x : E) + t • (y - x)
  have hc (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : c t ∈ K :=
    hv.add_smul_sub_mem x.property hy ⟨ht.1.le, ht.2.le⟩
  have hc₀ : Filter.Tendsto c (nhdsWithin 0 (Set.Ioo 0 1)) (nhdsWithin x K) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_nhdsWithin_of_forall hc⟩
    have : Continuous c := by fun_prop
    simpa [c] using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Filter.Tendsto (fun t => ⟪F (c t), y - x⟫) (nhdsWithin 0 (Set.Ioo 0 1))
      (nhds ⟪F x, y - x⟫) := ((hF x x.property).tendsto.comp hc₀).inner tendsto_const_nhds
  have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]
    infer_instance
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have ht' := h (c t) (hc t ht)
  simp only [c, add_sub_cancel_left, real_inner_smul_right] at ht'
  exact (mul_nonneg_iff_of_pos_left ht.1).mp ht'

/-- A nonempty set `S` of feasible points is globally variationally stable for `F` if
`⟪F x, x - p⟫` is nonnegative for feasible `x` and `p ∈ S`, and vanishes exactly for `x ∈ S`.
The reference also asks that `S` be closed, which follows when `K` is closed and `F` is
continuous on `K`.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Definition 2.6, with `F` the negative payoff gradient. -/
structure IsVariationallyStable (K : Set E) (F : E → E) (S : Set E) : Prop where
  /-- There is a stable point. -/
  nonempty : S.Nonempty
  /-- Stable points are feasible. -/
  subset : S ⊆ K
  /-- The field never points toward a stable point. -/
  nonneg : ∀ p ∈ S, ∀ x ∈ K, 0 ≤ ⟪F x, x - p⟫
  /-- Equality holds only on the stable set. -/
  eq_zero_iff : ∀ p ∈ S, ∀ x ∈ K, ⟪F x, x - p⟫ = 0 ↔ x ∈ S

/-- The solution of the variational inequality for a strictly monotone field is
variationally stable.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Corollary 2.4. -/
theorem SolvesVI.isVariationallyStable {p : K} (hp : SolvesVI K F p)
    (h : StrictlyMonotoneOn K F) : IsVariationallyStable K F {(p : E)} := by
  have hpos (x : E) (hx : x ∈ K) (hne : x ≠ p) : 0 < ⟪F x, x - p⟫ := by
    have h₁ := h x hx p p.property hne
    have h₂ := hp x hx
    rw [inner_sub_left] at h₁
    linarith only [h₁, h₂]
  refine ⟨Set.singleton_nonempty _, Set.singleton_subset_iff.mpr p.property, ?_, ?_⟩
  · rintro _ rfl x hx
    rcases eq_or_ne x p with rfl | hne
    · simp
    · exact (hpos x hx hne).le
  · rintro _ rfl x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · by_contra hne
      exact (hpos x hx hne).ne' h0
    · rintro rfl
      simp

namespace IsVariationallyStable

/-- Every solution of the variational inequality belongs to the stable set. -/
theorem mem_of_solvesVI (hS : IsVariationallyStable K F S) {x : K} (hx : SolvesVI K F x) :
    (x : E) ∈ S := by
  obtain ⟨p, hp⟩ := hS.nonempty
  refine (hS.eq_zero_iff p hp x x.property).mp (le_antisymm ?_ (hS.nonneg p hp x x.property))
  rw [← neg_sub p, inner_neg_right]
  exact neg_nonpos.mpr (hx p (hS.subset hp))

/-- For a continuous field on a convex set, the stable set is exactly the solution set of
the variational inequality.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 2.7(c). -/
theorem solvesVI_iff (hS : IsVariationallyStable K F S) (hv : Convex ℝ K)
    (hF : ContinuousOn F K) (x : K) : SolvesVI K F x ↔ (x : E) ∈ S :=
  ⟨hS.mem_of_solvesVI, fun hx => solvesVI_of_forall_inner hv hF x fun y hy => hS.nonneg x hx y hy⟩

/-- A continuous field on a convex set has at most one variationally stable set. -/
theorem eq_of_isVariationallyStable {T : Set E} (hS : IsVariationallyStable K F S)
    (hT : IsVariationallyStable K F T) (hv : Convex ℝ K) (hF : ContinuousOn F K) : S = T := by
  ext x
  constructor
  · intro hx
    exact (hT.solvesVI_iff hv hF ⟨x, hS.subset hx⟩).mp ((hS.solvesVI_iff hv hF _).mpr hx)
  · intro hx
    exact (hS.solvesVI_iff hv hF ⟨x, hT.subset hx⟩).mp ((hT.solvesVI_iff hv hF _).mpr hx)

/-- Stable sets of a continuous field on a closed set are closed. -/
theorem isClosed (hS : IsVariationallyStable K F S) (hK : IsClosed K) (hF : ContinuousOn F K) :
    IsClosed S := by
  obtain ⟨p, hp⟩ := hS.nonempty
  have h : S = K ∩ (fun x => ⟪F x, x - p⟫) ⁻¹' {0} := by
    ext x
    exact ⟨fun hx => ⟨hS.subset hx, (hS.eq_zero_iff p hp x (hS.subset hx)).mpr hx⟩,
      fun hx => (hS.eq_zero_iff p hp x hx.1).mp hx.2⟩
  rw [h]
  exact (hF.inner (continuousOn_id.sub continuousOn_const)).preimage_isClosed_of_isClosed hK
    isClosed_singleton

/-- Stable sets on a convex set are convex, without any regularity of the field.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 2.7(a), here for globally stable sets. The
reference also covers local stability. -/
theorem convex (hS : IsVariationallyStable K F S) (hv : Convex ℝ K) : Convex ℝ S := by
  intro x hx y hy a b ha hb hab
  have hz := hv (hS.subset hx) (hS.subset hy) ha hb hab
  have h₁ := hS.nonneg x hx _ hz
  have h₂ := hS.nonneg y hy _ hz
  obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
  rcases hb.eq_or_lt with rfl | hb
  · simpa using hx
  refine (hS.eq_zero_iff y hy _ hz).mp (le_antisymm ?_ h₂)
  have e₁ : (1 - b) • x + b • y - x = b • (y - x) := by module
  have e₂ : (1 - b) • x + b • y - y = -((1 - b) • (y - x)) := by module
  rw [e₁, real_inner_smul_right] at h₁
  rw [e₂, inner_neg_right, real_inner_smul_right]
  exact neg_nonpos.mpr (mul_nonneg ha ((mul_nonneg_iff_of_pos_left hb).mp h₁))

end IsVariationallyStable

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
the text before equation (1.2). -/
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

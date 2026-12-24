module

public import GameTheoryLib.MathlibExtras.VariationalInequality

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Sion

/-!
# Monotone variational inequalities on compact sets

A continuous monotone field on a nonempty compact convex set has a solution of
its variational inequality. No strict or strong monotonicity is needed, so there
can be many solutions. Minty's lemma moves the field from the unknown point to
the test point, which makes the inequalities linear in the unknown. Sion's
minimax theorem solves them for finitely many test points, and compactness
handles all test points at once.

Plain monotonicity is `StronglyMonotoneOn K F 0`.
-/

namespace GameTheoryLib.MathlibExtras

public section

open scoped RealInnerProductSpace
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {F : E → E}

/-- With modulus zero, strong monotonicity is plain monotonicity. -/
theorem stronglyMonotoneOn_zero_iff :
    StronglyMonotoneOn K F 0 ↔ ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ⟪F x - F y, x - y⟫ := by
  simp only [StronglyMonotoneOn, zero_mul]

/-- If a continuous field passes the test at every other point of a convex set, then `x`
solves the variational inequality. The field need not be monotone. This is one direction
of Minty's lemma `solvesVI_iff_forall_inner`. -/
theorem solvesVI_of_forall_inner (hv : Convex ℝ K) (hF : ContinuousOn F K) (x : K)
    (h : ∀ y ∈ K, 0 ≤ ⟪F y, y - x⟫) : SolvesVI K F x := by
  intro y hy
  let p (t : ℝ) : E := x + t • (y - x)
  have hp : MapsTo p (Icc 0 1) K := fun t ht => hv.add_smul_sub_mem x.property hy ht
  have hc : ContinuousOn (fun t => ⟪F (p t), y - x⟫) (Icc 0 1) :=
    (hF.comp (by fun_prop) hp).inner continuousOn_const
  have ht := (hc 0 (left_mem_Icc.mpr zero_le_one)).mono Ioc_subset_Icc_self
  have : (nhdsWithin (0 : ℝ) (Ioc 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have h0 : 0 ≤ ⟪F (p 0), y - x⟫ :=
    ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun t ht => by
      have h1 := h _ (hp (Ioc_subset_Icc_self ht))
      rw [add_sub_cancel_left, real_inner_smul_right] at h1
      exact nonneg_of_mul_nonneg_right h1 ht.1)
  simpa [p] using h0

/-- Minty's lemma. For a continuous monotone field, the inequality can be tested
with the field at the other point. The new inequalities are linear in `x`.

Reference: Minty, *On the generalization of a direct method of the calculus of
variations* (1967), Lemma 1, where continuity along segments is enough. -/
theorem solvesVI_iff_forall_inner (hv : Convex ℝ K) (hF : ContinuousOn F K)
    (hmono : StronglyMonotoneOn K F 0) (x : K) :
    SolvesVI K F x ↔ ∀ y ∈ K, 0 ≤ ⟪F y, y - x⟫ := by
  refine ⟨fun h y hy => ?_, solvesVI_of_forall_inner hv hF x⟩
  have hm := stronglyMonotoneOn_zero_iff.mp hmono y hy x x.property
  rw [inner_sub_left] at hm
  linarith [h y hy]

/-- Averaging the inequalities of a monotone field against any weights gives an
inequality that the average of the test points satisfies. -/
private theorem exists_inner_le_of_mem_convexHull (hv : Convex ℝ K)
    (hmono : StronglyMonotoneOn K F 0) {d : E × ℝ}
    (hd : d ∈ convexHull ℝ ((fun y => (F y, ⟪F y, y⟫)) '' K)) : ∃ x ∈ K, ⟪d.1, x⟫ ≤ d.2 := by
  obtain ⟨ι, _, w, z, h0, h1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.mp hd
  choose y hy hyz using hz
  refine ⟨∑ j, w j • y j, hv.sum_mem (fun j _ => h0 j) h1 fun j _ => hy j, ?_⟩
  have hfst : (∑ i, w i • z i).1 = ∑ i, w i • F (y i) := by
    simp only [← hyz, Prod.fst_sum, Prod.smul_fst]
  have hsnd : (∑ i, w i • z i).2 = ∑ i, ∑ j, w i * w j * ⟪F (y i), y i⟫ := by
    simp only [← hyz, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul, h1, one_mul]
  have hinner : ⟪∑ i, w i • F (y i), ∑ j, w j • y j⟫ =
      ∑ i, ∑ j, w i * w j * ⟪F (y i), y j⟫ := by
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left, real_inner_smul_right]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hswap (f : ι → ι → ℝ) :
      ∑ i, ∑ j, w i * w j * f i j = ∑ i, ∑ j, w i * w j * f j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [mul_comm (w j)]
  have hpos := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => mul_nonneg (mul_nonneg (h0 i) (h0 j))
      (stronglyMonotoneOn_zero_iff.mp hmono _ (hy i) _ (hy j))
  simp only [inner_sub_left, inner_sub_right, mul_sub, Finset.sum_sub_distrib] at hpos
  rw [hfst, hsnd, hinner]
  linarith [hswap fun i j => ⟪F (y i), y i⟫, hswap fun i j => ⟪F (y i), y j⟫]

/-- Finitely many inequalities of a monotone field have a common solution. -/
private theorem exists_forall_inner_of_finite (hne : K.Nonempty) (hc : IsCompact K)
    (hv : Convex ℝ K) (hmono : StronglyMonotoneOn K F 0) {s : Set E} (hs : s.Finite)
    (hsK : s ⊆ K) : ∃ x ∈ K, ∀ y ∈ s, 0 ≤ ⟪F y, y - x⟫ := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, by simp⟩
  let D := convexHull ℝ ((fun y => (F y, ⟪F y, y⟫)) '' s)
  have hD : Convex ℝ D := convex_convexHull ℝ _
  let l (x : E) : E × ℝ →ₗ[ℝ] ℝ :=
    (innerₗ E x).comp (LinearMap.fst ℝ E ℝ) - LinearMap.snd ℝ E ℝ
  have hl (d : E × ℝ) : ConvexOn ℝ K fun x => l x d := by
    convert ((innerₗ E d.1).convexOn hv).sub (concaveOn_const d.2 hv) using 1
    funext x
    simp [l, real_inner_comm]
  obtain ⟨x, hx, d, hd, h⟩ := Sion.exists_isSaddlePointOn (X := K) (Y := D) (f := fun x d => l x d)
    hne hv hc
    (fun d _ => (show Continuous fun x : E => ⟪x, d.1⟫ - d.2 by
      fun_prop).continuousOn.lowerSemicontinuousOn)
    (fun d _ => (hl d).quasiconvexOn)
    hD (hsne.image _).convexHull (Set.Finite.isCompact_convexHull ℝ (hs.image _))
    (fun x _ => (show Continuous fun d : E × ℝ => ⟪x, d.1⟫ - d.2 by
      fun_prop).continuousOn.upperSemicontinuousOn)
    (fun x _ => ((l x).concaveOn hD).quasiconcaveOn)
  obtain ⟨x', hx', hle⟩ := exists_inner_le_of_mem_convexHull hv hmono
    (convexHull_mono (image_mono hsK) hd)
  refine ⟨x, hx, fun y hy => ?_⟩
  have h' : ⟪x, F y⟫ - ⟪F y, y⟫ ≤ ⟪x', d.1⟫ - d.2 :=
    h x' hx' _ (subset_convexHull ℝ _ (mem_image_of_mem _ hy))
  rw [real_inner_comm] at h' hle
  rw [inner_sub_right]
  linarith

/-- A continuous monotone field on a nonempty compact convex set has a solution of
its variational inequality. The field needs no Lipschitz bound. In finite dimension
continuity alone is enough: see Facchinei & Pang, *Finite-Dimensional Variational
Inequalities and Complementarity Problems* (2003), vol. I, Corollary 2.2.5.

Reference: Minty, *On the generalization of a direct method of the calculus of
variations* (1967), Theorem 3 with Lemma 1. -/
theorem exists_solvesVI_of_monotone (hne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K)
    (hF : ContinuousOn F K) (hmono : StronglyMonotoneOn K F 0) : ∃ x : K, SolvesVI K F x := by
  obtain ⟨x, hx, h⟩ := hc.inter_iInter_nonempty (fun y : K => {x | 0 ≤ ⟪F y, y - x⟫})
    (fun y => isClosed_le continuous_const (by fun_prop)) fun u => by
      obtain ⟨x, hx, h⟩ := exists_forall_inner_of_finite hne hc hv hmono
        (u.finite_toSet.image Subtype.val) (by rintro _ ⟨y, _, rfl⟩; exact y.property)
      exact ⟨x, hx, mem_iInter₂.mpr fun y hy => h y (mem_image_of_mem _ hy)⟩
  exact ⟨⟨x, hx⟩, (solvesVI_iff_forall_inner hv hF hmono _).mpr fun y hy =>
    mem_iInter.mp h ⟨y, hy⟩⟩

end

end GameTheoryLib.MathlibExtras

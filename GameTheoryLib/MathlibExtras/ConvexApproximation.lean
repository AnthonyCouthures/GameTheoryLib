module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-!
# Euclidean balls and approximation of convex sets

Work in coordinates with the usual product topology. An inward pointing
continuous field keeps nearby points of a ball inside for small positive
steps. Compact convex bodies can be approximated uniformly from within.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Set Filter Metric
open scoped Topology

variable {ι : Type*} [Fintype ι] {c w : ι → ℝ} {r : ℝ}

/-- The Euclidean closed ball in coordinates. The ambient Pi norm is the sup norm. -/
@[expose] noncomputable def euclideanClosedBall (c : ι → ℝ) (r : ℝ) : Set (ι → ℝ) :=
  (EuclideanSpace.equiv ι ℝ).symm ⁻¹' closedBall (WithLp.toLp 2 c) r

/-- The Euclidean closed ball is compact for the product topology. -/
theorem isCompact_euclideanClosedBall (c : ι → ℝ) (r : ℝ) :
    IsCompact (euclideanClosedBall c r) :=
  (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

/-- Convexity of the Euclidean closed ball in coordinates. -/
theorem convex_euclideanClosedBall (c : ι → ℝ) (r : ℝ) :
    Convex ℝ (euclideanClosedBall c r) :=
  (convex_closedBall _ _).linear_preimage (EuclideanSpace.equiv ι ℝ).symm.toLinearEquiv.toLinearMap

/-- Every neighborhood contains a closed Euclidean ball of positive radius. -/
theorem exists_euclideanClosedBall_subset {U : Set (ι → ℝ)} (h : U ∈ 𝓝 c) :
    ∃ r > (0 : ℝ), euclideanClosedBall c r ⊆ U := by
  let e := EuclideanSpace.equiv ι ℝ
  obtain ⟨r, hr, hs⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.continuous.continuousAt.preimage_mem_nhds (x := e.symm c) (by simpa using h))
  exact ⟨r, hr, fun z hz => by simpa using hs (show e.symm z ∈ closedBall (e.symm c) r from hz)⟩

/-- The center lies in the interior at every positive radius. -/
theorem euclideanClosedBall_mem_nhds (c : ι → ℝ) (hr : 0 < r) :
    euclideanClosedBall c r ∈ 𝓝 c :=
  (EuclideanSpace.equiv ι ℝ).symm.continuous.continuousAt.preimage_mem_nhds
    (closedBall_mem_nhds _ hr)

/-- Test membership by a quadratic inequality. -/
theorem mem_euclideanClosedBall_iff (hr : 0 ≤ r) :
    w ∈ euclideanClosedBall c r ↔ (w - c) ⬝ᵥ (w - c) ≤ r ^ 2 := by
  change dist (WithLp.toLp 2 w : EuclideanSpace ℝ ι) (WithLp.toLp 2 c) ≤ r ↔ _
  rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) hr, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- At the center any continuous field works. Elsewhere a strictly inward
field works uniformly for points near `w` and small nonnegative steps. -/
theorem eventually_mem_euclideanClosedBall (hr : 0 < r) {f : (ι → ℝ) → ι → ℝ}
    (hf : Continuous f) (hin : w ≠ c → (w - c) ⬝ᵥ f w < 0) :
    ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 (w, 0), p.1 ∈ euclideanClosedBall c r → 0 ≤ p.2 →
      p.1 + p.2 • f p.1 ∈ euclideanClosedBall c r := by
  by_cases hw : w = c
  · subst w
    have hh : Continuous (fun p : (ι → ℝ) × ℝ => p.1 + p.2 • f p.1) := by fun_prop
    have ht := hh.tendsto (c, 0)
    simp only [zero_smul, add_zero] at ht
    filter_upwards [ht (euclideanClosedBall_mem_nhds c hr)] with p hp _ _
    exact hp
  let g (p : (ι → ℝ) × ℝ) :=
    2 * ((p.1 - c) ⬝ᵥ f p.1) + p.2 * (f p.1 ⬝ᵥ f p.1)
  have hg : Continuous g := by
    unfold g dotProduct
    fun_prop
  have hn : g (w, 0) < 0 := by
    simpa [g] using mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 2) (hin hw)
  filter_upwards [hg.continuousAt.eventually (gt_mem_nhds hn)] with p hp hz ht
  rw [mem_euclideanClosedBall_iff hr.le] at hz ⊢
  have h := mul_nonpos_of_nonneg_of_nonpos ht (show g p ≤ 0 from le_of_lt hp)
  unfold g at h
  rw [add_sub_right_comm, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_comm (f p.1) (p.1 - c)]
  simp only [smul_eq_mul]
  linarith only [h, hz]

/-- If sets inside a compact convex body eventually contain each compact
subset of its interior, they converge to the body in Hausdorff distance.
A small homothety toward an interior point supplies the uniform approximation. -/
theorem tendsto_hausdorffDist_of_interior {E I : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} {s : I → Set E} {l : Filter I}
    (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (ho : ∀ᶠ i in l, s i ⊆ K)
    (he : ∀ C, IsCompact C → C ⊆ interior K → ∀ᶠ i in l, C ⊆ s i) :
    Tendsto (fun i => hausdorffDist (s i) K) l (𝓝 0) := by
  obtain ⟨c, hci⟩ := hi
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t * diam K < ε :=
    ((continuous_id.mul (continuous_const (y := diam K))).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0)).eventually (gt_mem_nhds (by simpa using hε))
  obtain ⟨t, ht, ht'⟩ := (hsmall.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  let f (z : E) := z + t • (c - z)
  have hsub : f '' K ⊆ interior K := image_subset_iff.mpr fun _ hz =>
    hc.add_smul_sub_mem_interior hz hci ht'
  filter_upwards [ho, he _ (hk.image (show Continuous f by unfold f; fun_prop)) hsub] with i hi hs
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hausdorffDist_nonneg]
  refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (mul_nonneg ht'.1.le diam_nonneg)
    (fun z hz => ⟨z, hi hz, by simpa using mul_nonneg ht'.1.le (diam_nonneg (s := K))⟩) ?_) ht
  intro z hz
  refine ⟨f z, hs ⟨z, hz, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, show f z - z = t • (c - z) from add_sub_cancel_left _ _,
    norm_smul, Real.norm_of_nonneg ht'.1.le, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem hk.isBounded (interior_subset hci) hz) ht'.1.le

end

end GameTheoryLib.MathlibExtras

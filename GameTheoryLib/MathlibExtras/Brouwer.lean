module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import GameTheoryLib.MathlibExtras.MetricProjection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Brouwer's fixed-point theorem

A continuous map from a nonempty compact convex set in finite dimension to itself has a fixed
point.

The proof compares volumes. The idea is due to Milnor and was simplified by Rogers. The proof here
was not compared with their papers. Let `g` be a Lipschitz map that vanishes outside a ball `B`. For
small `t`, the map `x ↦ x + t • g x` is a bijection of `B`, so the integral of its Jacobian
determinant over `B` is the volume of `B`. The integral is a polynomial in `t`, so the same holds
for `t = 1`. If a continuous map had no fixed point, there would be such a `g` for which `x + g x`
stays on the sphere for all `x` in `B`. Then the determinant is zero everywhere, which is a
contradiction.
-/

namespace GameTheoryLib.MathlibExtras

open MeasureTheory Metric Module Set
open scoped ContDiff NNReal RealInnerProductSpace

section Volume

/-- The determinant of `t • M + 1` is a polynomial in `t`. -/
private theorem eval_det_smul_add_one {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ)
    (t : ℝ) : (Matrix.det ((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C +
      (1 : Matrix n n ℝ).map Polynomial.C)).eval t = (t • M + 1).det := by
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [mul_comm t]
  · simp [h, mul_comm t]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The determinant of `1 + A` is a fixed affine combination of the determinants of `1 + t • A` for
sufficiently many small values of `t`, because the determinant is a polynomial in `t`. -/
private theorem exists_det_one_add_eq_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℝ) (c : ℝ → ℝ), (∀ t ∈ s, t ∈ Ioo 0 ε) ∧ ∑ t ∈ s, c t = 1 ∧
      ∀ A : E →L[ℝ] E, (1 + A).det = ∑ t ∈ s, c t * (1 + t • A).det := by
  classical
  obtain ⟨s, hs, hcard⟩ := (Ioo_infinite hε).exists_subset_card_eq (finrank ℝ E + 1)
  have hinj : InjOn id (s : Set ℝ) := injOn_id _
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨s, fun t => (Lagrange.basis s id t).eval 1, fun t ht => hs ht, ?_, fun A => ?_⟩
  · rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hinj hne, Polynomial.eval_one]
  let b := finBasis ℝ E
  let M := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E)
  let P : Polynomial ℝ := Matrix.det
    ((Polynomial.X : Polynomial ℝ) • M.map Polynomial.C + (1 : Matrix _ _ ℝ).map Polynomial.C)
  have heval (t : ℝ) : P.eval t = (1 + t • A).det := by
    have h₁ : (1 + t • A).det = LinearMap.det (1 + t • (A : E →ₗ[ℝ] E)) := rfl
    rw [eval_det_smul_add_one, h₁, ← LinearMap.det_toMatrix b, map_add, map_smul,
      LinearMap.toMatrix_one, add_comm]
  have hdeg : P.degree < s.card := by
    refine (Polynomial.degree_le_of_natDegree_le
      (Polynomial.natDegree_det_X_add_C_le M 1)).trans_lt ?_
    rw [hcard, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_self _
  have h := congrArg (Polynomial.eval 1) (Lagrange.eq_interpolate hinj hdeg)
  rw [heval, one_smul, Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
  rw [h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, id_eq, heval, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- A small perturbation of the identity has a positive determinant. -/
private theorem det_one_add_pos {A : E →L[ℝ] E} (hA : ‖A‖ < 1) : 0 < (1 + A).det := by
  have hne (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (1 + t • A).det ≠ 0 := by
    intro h
    have hker : LinearMap.ker ((1 + t • A : E →L[ℝ] E) : E →ₗ[ℝ] E) ≠ ⊥ :=
      (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    have hv₁ : v = -(t • A v) := eq_neg_of_add_eq_zero_left hv
    have h₁ : ‖v‖ ≤ ‖A‖ * ‖v‖ := by
      calc ‖v‖ = t * ‖A v‖ := by
            conv_lhs => rw [hv₁, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
        _ ≤ 1 * ‖A v‖ := by gcongr; exact ht.2
        _ ≤ ‖A‖ * ‖v‖ := by rw [one_mul]; exact A.le_opNorm v
    have := norm_pos_iff.mpr hv₀
    nlinarith
  have hcont : ContinuousOn (fun t : ℝ => (1 + t • A).det) (Icc 0 1) :=
    (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
  by_contra! h
  obtain ⟨t, ht, h₀⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using h, by simp [ContinuousLinearMap.det]⟩)
  exact hne t ht h₀

variable [MeasurableSpace E] [BorelSpace E] {g : E → E} {K : ℝ≥0} {B : Set E}

/-- If a Lipschitz map `g` vanishes outside `B`, then `x ↦ x + t • g x` preserves the volume of `B`
for small `t`. -/
private theorem integral_det_one_add_smul (μ : Measure E) [μ.IsAddHaarMeasure]
    (hg : LipschitzWith K g) (hB : MeasurableSet B) (h₀ : ∀ x ∉ B, g x = 0) {g' : E → E →L[ℝ] E}
    (hg' : ∀ x ∈ B, HasFDerivAt g (g' x) x) {t : ℝ} (ht : 0 ≤ t) (htK : t * K < 1) :
    ∫ x in B, (1 + t • g' x).det ∂μ = μ.real B := by
  let F : E → E := fun x => x + t • g x
  have happ : ApproximatesLinearOn F ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      univ (t.toNNReal * K) := by
    intro x _ y _
    have h : F x - F y - (x - y) = t • (g x - g y) := by
      simp only [F, smul_sub]
      abel
    change ‖F x - F y - (x - y)‖ ≤ _
    rw [h, norm_smul, Real.norm_of_nonneg ht, NNReal.coe_mul, Real.coe_toNNReal t ht, mul_assoc]
    gcongr
    exact hg.norm_sub_le x y
  have hc : Subsingleton E ∨ t.toNNReal * K <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact .inl h
    · refine .inr ?_
      have h₁ : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 :=
        NNReal.eq ContinuousLinearMap.norm_id
      rw [h₁, inv_one, ← NNReal.coe_lt_coe, NNReal.coe_mul, Real.coe_toNNReal t ht]
      exact_mod_cast htK
  have hinj : Function.Injective F := (happ.toHomeomorph F hc).injective
  have hsurj : Function.Surjective F := (happ.toHomeomorph F hc).surjective
  have hout (x : E) (hx : x ∉ B) : F x = x := by simp [F, h₀ x hx]
  have himage : F '' B = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_contra hy
      rw [hinj (hout _ hy)] at hy
      exact hy hx
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      by_contra hx
      have hxB : x ∉ B := fun h => hx ⟨x, h, rfl⟩
      exact hxB (hout x hxB ▸ hy)
  have hF' (x : E) (hx : x ∈ B) : HasFDerivWithinAt F (1 + t • g' x) B x :=
    ((hasFDerivAt_id x).add ((hg' x hx).const_smul t)).hasFDerivWithinAt
  have hpos (x : E) (hx : x ∈ B) : 0 < (1 + t • g' x).det := by
    refine det_one_add_pos ?_
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left ((hg' x hx).le_of_lipschitz hg) ht).trans_lt htK
  have h := integral_image_eq_integral_abs_det_fderiv_smul μ hB hF' hinj.injOn fun _ => (1 : ℝ)
  rw [himage, setIntegral_const, smul_eq_mul, mul_one] at h
  rw [h]
  refine setIntegral_congr_fun hB fun x hx => ?_
  simp [abs_of_pos (hpos x hx)]

/-- If a Lipschitz map `g` vanishes outside a bounded set `B`, then the Jacobian determinant of
`x ↦ x + g x` cannot vanish on `B`, unless `B` has measure zero. -/
private theorem measureReal_eq_zero_of_det_eq_zero (μ : Measure E) [μ.IsAddHaarMeasure]
    (hg : LipschitzWith K g) (hB : MeasurableSet B) (hb : μ B ≠ ⊤) (h₀ : ∀ x ∉ B, g x = 0)
    {g' : E → E →L[ℝ] E} (hg' : ∀ x ∈ B, HasFDerivAt g (g' x) x)
    (hdet : ∀ x ∈ B, (1 + g' x).det = 0) : μ.real B = 0 := by
  obtain ⟨s, c, hs, hc, h⟩ := exists_det_one_add_eq_sum (E := E)
    (show (0 : ℝ) < 1 / (K + 1) by positivity)
  have htK (t : ℝ) (ht : t ∈ s) : t * K < 1 := by
    have h₁ := hs t ht
    have h₂ : t * (K + 1) < 1 := (lt_div_iff₀ (by positivity)).mp h₁.2
    nlinarith [h₁.1]
  have hint (t : ℝ) (ht : t ∈ s) : IntegrableOn (fun x => (1 + t • g' x).det) B μ := by
    have hμ : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hb.lt_top⟩
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E →L[ℝ] E) K).exists_bound_of_continuousOn
      (f := fun A : E →L[ℝ] E => (1 + t • A).det)
      (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
    refine Integrable.of_bound (C := C) ?_ ((ae_restrict_iff' hB).mpr (.of_forall fun x hx => ?_))
    · have h₁ : AEMeasurable g' (μ.restrict B) :=
        aemeasurable_fderivWithin μ hB fun x hx => (hg' x hx).hasFDerivWithinAt
      exact ((ContinuousLinearMap.continuous_det.comp (g := ContinuousLinearMap.det)
        (f := fun A : E →L[ℝ] E => 1 + t • A) (by fun_prop)).measurable.comp_aemeasurable
          h₁).aestronglyMeasurable
    · exact hC _ (mem_closedBall_zero_iff.mpr ((hg' x hx).le_of_lipschitz hg))
  calc μ.real B = ∑ t ∈ s, c t * ∫ x in B, (1 + t • g' x).det ∂μ := by
        rw [Finset.sum_congr rfl fun t ht => by
          rw [integral_det_one_add_smul μ hg hB h₀ hg' (hs t ht).1.le (htK t ht)],
          ← Finset.sum_mul, hc, one_mul]
    _ = ∫ x in B, (1 + g' x).det ∂μ := by
        rw [setIntegral_congr_fun hB fun x _ => h (g' x),
          integral_finsetSum _ fun t ht => (hint t ht).const_mul (c t)]
        exact Finset.sum_congr rfl fun t _ => (integral_const_mul _ _).symm
    _ = 0 := setIntegral_eq_zero_of_forall_eq_zero hdet

end Volume

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuously differentiable field that is the identity on a sphere vanishes somewhere in the
ball. -/
private theorem exists_eq_zero_of_eq_id_on_sphere {F : E → E} (hF : ContDiff ℝ 1 F) {R : ℝ}
    (hR : 0 < R) (hs : ∀ x ∈ sphere (0 : E) R, F x = x) : ∃ x ∈ closedBall (0 : E) R, F x = 0 := by
  by_contra! hne
  borelize E
  -- Otherwise `r` maps the ball to the sphere, and it is the identity on the sphere.
  let r : E → E := fun x => (R * ‖F x‖⁻¹) • F x
  have hr (x : E) (hx : F x ≠ 0) : ContDiffAt ℝ 1 r x :=
    ((contDiffAt_const.mul ((hF.contDiffAt.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)))).smul
      hF.contDiffAt
  have hnorm (x : E) (hx : F x ≠ 0) : ‖r x‖ = R := by
    have := norm_ne_zero_iff.mpr hx
    rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_of_nonneg hR.le]
    field_simp
  have hrs (x : E) (hx : x ∈ sphere (0 : E) R) : r x = x := by
    simp only [r]
    rw [hs x hx, mem_sphere_zero_iff_norm.mp hx, mul_inv_cancel₀ hR.ne', one_smul]
  obtain ⟨K, hK⟩ : ∃ K, LipschitzOnWith K (fun x => r x - x) (closedBall 0 R) :=
    ContDiffOn.exists_lipschitzOnWith (n := 1)
      (fun x hx => ((hr x (hne x hx)).sub contDiffAt_id).contDiffWithinAt) one_ne_zero
      (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  let P := metricProjection (nonempty_closedBall.mpr hR.le) (isClosed_closedBall.isComplete)
    (convex_closedBall (0 : E) R)
  have hP (x : E) (hx : x ∈ closedBall (0 : E) R) : (P x : E) = x :=
    metricProjection_of_mem _ _ _ hx
  let g : E → E := fun x => r (P x) - P x
  have hg : LipschitzWith K g := by
    have h := (lipschitzOnWith_iff_restrict.mp hK).comp
      (lipschitzWith_metricProjection (nonempty_closedBall.mpr hR.le)
        (isClosed_closedBall.isComplete) (convex_closedBall (0 : E) R))
    rwa [mul_one] at h
  have h₀ (x : E) (hx : x ∉ ball (0 : E) R) : g x = 0 := by
    have hx₁ : R ≤ ‖x‖ := by simpa using hx
    have hx₀ : 0 < ‖x‖ := hR.trans_le hx₁
    have hp : ‖(R / ‖x‖) • x‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hx₀.ne']
    have h : P x = ⟨(R / ‖x‖) • x, mem_closedBall_zero_iff.mpr hp.le⟩ := by
      refine (metricProjection_eq_iff _ _ _ x _).mpr fun y hy => ?_
      have h₁ : ⟪x, y⟫ ≤ ‖x‖ * R := (real_inner_le_norm x y).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) hx₀.le)
      have h₂ : x - (R / ‖x‖) • x = (1 - R / ‖x‖) • x := by rw [sub_smul, one_smul]
      have h₃ : ⟪x, (R / ‖x‖) • x⟫ = ‖x‖ * R := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
      rw [h₂, real_inner_smul_left, inner_sub_right, h₃]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((div_le_one hx₀).mpr hx₁))
        (sub_nonpos.mpr h₁)
    simp only [g, h]
    rw [hrs _ (mem_sphere_zero_iff_norm.mpr hp), sub_self]
  have hg' (x : E) (hx : x ∈ ball (0 : E) R) :
      HasFDerivAt g (fderiv ℝ r x - ContinuousLinearMap.id ℝ E) x := by
    have h := ((hr x (hne x (ball_subset_closedBall hx))).differentiableAt one_ne_zero).hasFDerivAt
    refine (h.sub (hasFDerivAt_id x)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simp only [g, hP y (ball_subset_closedBall hy), Pi.sub_apply, id]
  have hdet (x : E) (hx : x ∈ ball (0 : E) R) :
      (1 + (fderiv ℝ r x - ContinuousLinearMap.id ℝ E)).det = 0 := by
    have hx₀ := hne x (ball_subset_closedBall hx)
    have h := ((hr x hx₀).differentiableAt one_ne_zero).hasFDerivAt
    have horth (v : E) : ⟪r x, fderiv ℝ r x v⟫ = 0 := by
      have h₁ : HasFDerivAt (fun y => ‖r y‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
        refine (hasFDerivAt_const (R ^ 2) x).congr_of_eventuallyEq ?_
        filter_upwards [hF.continuous.continuousAt.eventually_ne hx₀] with y hy
        rw [hnorm y hy]
      have h₂ := congrArg (fun L : E →L[ℝ] ℝ => L v) (h.norm_sq.unique h₁)
      simpa using h₂
    rw [show (1 : E →L[ℝ] E) + (fderiv ℝ r x - ContinuousLinearMap.id ℝ E) = fderiv ℝ r x from
      add_sub_cancel _ _]
    by_contra hd
    obtain ⟨v, hv⟩ := (LinearMap.equivOfDetNeZero _ hd).surjective (r x)
    have h₃ := horth v
    rw [show fderiv ℝ r x v = r x from hv, real_inner_self_eq_norm_sq, hnorm x hx₀] at h₃
    exact (pow_pos hR 2).ne' h₃
  have h := measureReal_eq_zero_of_det_eq_zero volume hg measurableSet_ball measure_ball_lt_top.ne
    h₀ hg' hdet
  exact (ENNReal.toReal_pos (measure_ball_pos volume 0 hR).ne' measure_ball_lt_top.ne).ne' h

/-- Brouwer's fixed-point theorem in an inner product space. -/
private theorem exists_fixedPoint_of_innerProductSpace {C : Set E} (hne : C.Nonempty)
    (hc : IsCompact C) (hv : Convex ℝ C) {f : E → E} (hf : ContinuousOn f C) (hm : MapsTo f C C) :
    ∃ x ∈ C, f x = x := by
  -- Extend `f` to the whole space.
  let P := metricProjection hne hc.isComplete hv
  have hP (x : E) (hx : x ∈ C) : (P x : E) = x := metricProjection_of_mem _ _ _ hx
  let h : E → E := fun x => f (P x)
  have hhC (x : E) : h x ∈ C := hm (P x).property
  have hh : UniformContinuous h :=
    (uniformContinuousOn_iff_restrict.mp (hc.uniformContinuousOn_of_continuous hf)).comp
      (lipschitzWith_metricProjection hne hc.isComplete hv).uniformContinuous
  suffices ∃ x, h x = x by
    obtain ⟨x, hx⟩ := this
    have hxC : x ∈ C := hx ▸ hhC x
    exact ⟨x, hxC, by simpa only [h, hP x hxC] using hx⟩
  by_contra! hfix
  obtain ⟨ρ, hρ, hCρ⟩ := hc.isBounded.exists_pos_norm_le
  -- On a large ball, `h` moves every point by more than some `δ`.
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : E) (ρ + 2)).exists_isMinOn
    (nonempty_closedBall.mpr (by positivity)) (f := fun x => ‖x - h x‖)
    (continuous_id.sub hh.continuous).norm.continuousOn
  let δ := min 1 ‖x₀ - h x₀‖
  have hδ : 0 < δ := lt_min one_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hfix x₀).symm))
  obtain ⟨k, hk, hkh⟩ := hh.exists_contDiff_dist_le hδ
  let χ : ContDiffBump (0 : E) := ⟨ρ + 1, ρ + 2, by positivity, by linarith⟩
  -- The field `x - χ x • k x` is smooth and has no zero in the ball.
  obtain ⟨x, hx, hx₁⟩ := exists_eq_zero_of_eq_id_on_sphere (F := fun x => x - χ x • k x)
    (contDiff_id.sub (χ.contDiff.smul (hk.of_le (by exact_mod_cast le_top)))) (R := ρ + 2)
    (by positivity) fun x hx => by
      rw [χ.zero_of_le_dist (mem_sphere.mp hx).ge, zero_smul, sub_zero]
  have hkx := hkh x
  rw [dist_eq_norm] at hkx
  rw [sub_eq_zero] at hx₁
  rcases le_or_gt ‖x‖ (ρ + 1) with hxρ | hxρ
  · rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hxρ), one_smul] at hx₁
    rw [← hx₁] at hkx
    exact absurd (hx₀ hx) (not_le.mpr (hkx.trans_le (min_le_right _ _)))
  · have h₁ : ‖x‖ ≤ ‖k x‖ := by
      conv_lhs => rw [hx₁, norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have h₂ : ‖k x‖ ≤ ‖k x - h x‖ + ‖h x‖ := norm_le_norm_sub_add _ _
    linarith [hCρ _ (hhC x), hkx.trans_le (min_le_left _ _)]

end Euclidean

public section

/-- **Brouwer's fixed-point theorem.** A continuous map from a nonempty compact convex set in a
finite-dimensional space to itself has a fixed point.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorems 5.23 and 24.30, where
the space is Euclidean. The proof there uses Sperner's lemma. -/
theorem exists_fixedPoint_of_isCompact_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] {C : Set V} (hne : C.Nonempty) (hc : IsCompact C) (hv : Convex ℝ C)
    {f : V → V} (hf : ContinuousOn f C) (hm : MapsTo f C C) : ∃ x ∈ C, f x = x := by
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) := toEuclidean
  have hpre : e.symm ⁻¹' C = e '' C := (e.image_eq_preimage_symm C).symm
  obtain ⟨x, hx, h⟩ := exists_fixedPoint_of_innerProductSpace (C := e.symm ⁻¹' C)
    (f := fun x => e (f (e.symm x))) (hpre ▸ hne.image e) (hpre ▸ hc.image e.continuous)
    (hv.linear_preimage e.symm.toLinearMap)
    (e.continuous.comp_continuousOn (hf.comp e.symm.continuous.continuousOn fun _ hx => hx))
    fun x hx => by simpa using hm hx
  exact ⟨e.symm x, hx, by simpa using congrArg e.symm h⟩

end

end GameTheoryLib.MathlibExtras

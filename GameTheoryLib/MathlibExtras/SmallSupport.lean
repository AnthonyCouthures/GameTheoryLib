module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Sums with few terms

A nonnegative combination of vectors in dimension `d` can be replaced by one with the same sum and
at most `d` positive weights, without decreasing a given linear objective.
-/

namespace GameTheoryLib.MathlibExtras

public section

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]

/-- If more than `finrank ℝ E` weights are positive, one of them can be set to zero. The sum stays
the same and the objective `v` does not decrease. -/
private theorem exists_smaller_support [FiniteDimensional ℝ E] (x : ι → E)
    (φ : E →ₗ[ℝ] ℝ) (v : ι → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hφ : ∀ i, w i ≠ 0 → 0 < φ (x i))
    (hcard : Module.finrank ℝ E < {i | w i ≠ 0}.ncard) :
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ {i | w' i ≠ 0} ⊂ {i | w i ≠ 0} ∧
      ∑ i, w' i • x i = ∑ i, w i • x i ∧ ∑ i, w i * v i ≤ ∑ i, w' i * v i := by
  classical
  -- There is a linear relation between the vectors with positive weights.
  obtain ⟨g, hg₀, hgx, hgv, j, hj⟩ : ∃ g : ι → ℝ, (∀ i, w i = 0 → g i = 0) ∧
      ∑ i, g i • x i = 0 ∧ 0 ≤ ∑ i, g i * v i ∧ ∃ i, g i ≠ 0 := by
    have hdep : ¬ LinearIndependent ℝ fun i : {i | w i ≠ 0} => x i := by
      intro h
      have := h.fintype_card_le_finrank
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i, hi⟩ := hdep
    let g' (i : ι) : ℝ := if h : w i ≠ 0 then g ⟨i, h⟩ else 0
    have hg' : ∑ i, g' i • x i = 0 := by
      refine (Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun k hk => ?_)
        fun k => ?_).symm.trans hg
      · have hk' : w k = 0 := by simpa using hk
        simp [g', hk']
      · simp only [g', dite_eq_left (show w k ≠ 0 from k.2)]
    have hi' : g' i ≠ 0 := by simpa only [g', dite_eq_left (show w i ≠ 0 from i.2)] using hi
    have hz (k : ι) (hk : w k = 0) : g' k = 0 := by simp [g', hk]
    rcases le_total 0 (∑ i, g' i * v i) with h | h
    · exact ⟨g', hz, hg', h, i, hi'⟩
    · exact ⟨fun i => -g' i, fun k hk => by simp [hz k hk], by simp [hg'], by simpa using h, i,
        neg_ne_zero.mpr hi'⟩
  -- Some coefficient is negative, because `φ` is positive on these vectors.
  obtain ⟨k, hk⟩ : ∃ k, g k < 0 := by
    by_contra! h
    have hsum : ∑ i, g i * φ (x i) = 0 := by simpa using congrArg φ hgx
    have hterm (i : ι) : 0 ≤ g i * φ (x i) := by
      by_cases hi : w i = 0
      · simp [hg₀ i hi]
      · exact mul_nonneg (h i) (hφ i hi).le
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp hsum j (Finset.mem_univ j)
    exact (mul_ne_zero hj (hφ j fun h => hj (hg₀ j h)).ne') this
  -- Move along the relation until the first weight reaches zero.
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image {i | g i < 0} (fun i => w i / -g i)
    ⟨k, by simpa using hk⟩
  simp only [Finset.mem_filter_univ] at hm hmin
  let t := w m / -g m
  have ht : 0 ≤ t := div_nonneg (hw m) (neg_nonneg.mpr hm.le)
  refine ⟨fun i => w i + t * g i, fun i => ?_, ?_, ?_, ?_⟩
  · rcases lt_or_ge (g i) 0 with h | h
    · have : t * -g i ≤ w i := (le_div_iff₀ (neg_pos.mpr h)).mp (hmin i h)
      linarith
    · exact add_nonneg (hw i) (mul_nonneg ht h)
  · refine ⟨fun i hi h => hi ?_, fun h => ?_⟩
    · simp only [h, hg₀ i h, mul_zero, add_zero]
    · refine h (a := m) (fun h' => hm.ne (hg₀ m h')) ?_
      simp only [t]
      field_simp [hm.ne]
      ring
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, hgx, smul_zero,
      add_zero]
  · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact le_add_of_nonneg_right (mul_nonneg ht hgv)

/-- A nonnegative combination of vectors in a space of dimension `d` can be replaced by one with
the same sum and at most `d` positive weights, without decreasing the linear objective `v`. The
vectors must lie strictly on one side of a hyperplane through the origin. -/
theorem exists_ncard_support_le [FiniteDimensional ℝ E] (x : ι → E) (φ : E →ₗ[ℝ] ℝ)
    (v : ι → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hφ : ∀ i, w i ≠ 0 → 0 < φ (x i)) :
    ∃ w' : ι → ℝ, (∀ i, 0 ≤ w' i) ∧ (∀ i, w i = 0 → w' i = 0) ∧
      ∑ i, w' i • x i = ∑ i, w i • x i ∧ ∑ i, w i * v i ≤ ∑ i, w' i * v i ∧
      {i | w' i ≠ 0}.ncard ≤ Module.finrank ℝ E := by
  induction h : {i | w i ≠ 0}.ncard using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    rcases le_or_gt {i | w i ≠ 0}.ncard (Module.finrank ℝ E) with hle | hlt
    · exact ⟨w, hw, fun _ h => h, rfl, le_rfl, hle⟩
    · obtain ⟨w₁, hw₁, hsub, hx, hv⟩ := exists_smaller_support x φ v hw hφ hlt
      obtain ⟨w₂, hw₂, hz, hx₂, hv₂, hcard⟩ := ih _ (h ▸ Set.ncard_lt_ncard hsub) hw₁
        (fun i hi => hφ i (hsub.1 hi)) rfl
      exact ⟨w₂, hw₂, fun i hi => hz i (by_contra fun h' => hsub.1 h' hi), hx₂.trans hx,
        hv.trans hv₂, hcard⟩

end

end GameTheoryLib.MathlibExtras

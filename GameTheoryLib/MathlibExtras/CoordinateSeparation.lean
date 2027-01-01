module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating coordinates on a convex set

If two varying coordinates never move in opposite directions, one is a
positive affine function of the other. When no pair has this property a
finite menu can make each coordinate uniquely smallest at a different point.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Set Filter
open scoped Topology

variable {ι : Type*} {F : Set (ι → ℝ)} {u v : ι → ℝ} {i j : ι}

/-- Comparisons with the entire line through `u,v` reduce to comparisons
inside the convex set by shrinking both points toward the midpoint. -/
private theorem compare_line (hc : Convex ℝ F) (hu : u ∈ F) (hv : v ∈ F)
    (hi : u i < v i) (hj : u j < v j)
    (h : ∀ x ∈ F, ∀ y ∈ F, x i < y i → x j ≤ y j) {z : ι → ℝ} (hz : z ∈ F) :
    (z j - u j) / (v j - u j) ≤ (z i - u i) / (v i - u i) := by
  by_contra! hlt
  obtain ⟨s, hs, hs'⟩ := exists_between hlt
  have hi' := (div_lt_iff₀ (sub_pos.mpr hi)).mp hs
  have hj' := (lt_div_iff₀ (sub_pos.mpr hj)).mp hs'
  let r (t : ℝ) := (1 - t) / 2 + t * s
  have hr : ∀ᶠ t in 𝓝 (0 : ℝ), r t ∈ Ioo (0 : ℝ) 1 :=
    (show Continuous r by unfold r; fun_prop).continuousAt.eventually
      (Ioo_mem_nhds (by norm_num [r]) (by norm_num [r]))
  obtain ⟨t, hrt, h₀, h₁⟩ := ((hr.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1)).exists
  have hm := hc hu hv (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have hx := hc hm hz (sub_nonneg.mpr h₁.le) h₀.le (sub_add_cancel _ _)
  have hy := hc hu hv (sub_nonneg.mpr hrt.2.le) hrt.1.le (sub_add_cancel _ _)
  apply (not_lt_of_ge (h _ hx _ hy ?_))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r]
    linarith only [mul_lt_mul_of_pos_left hj' h₀]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r]
    linarith only [mul_lt_mul_of_pos_left hi' h₀]

/-- On a convex set with a point below `v` in each of two coordinates,
absence of opposite rankings forces positive affine equivalence. -/
theorem exists_affine_of_no_opposite (hc : Convex ℝ F) (hv : v ∈ F)
    (hi : ∃ x ∈ F, x i < v i) (hj : ∃ y ∈ F, y j < v j)
    (h : ∀ x ∈ F, ∀ y ∈ F, x i < y i → x j ≤ y j) :
    ∃ c d : ℝ, 0 < d ∧ ∀ z ∈ F, z i = c + d * z j := by
  have h' (x) (hx : x ∈ F) (y) (hy : y ∈ F) (hlt : x j < y j) : x i ≤ y i :=
    le_of_not_gt fun hgt => hlt.not_ge (h y hy x hx hgt)
  obtain ⟨x, hx, hxi⟩ := hi
  obtain ⟨y, hy, hyj⟩ := hj
  let u := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hu : u ∈ F := hc hx hy (by norm_num) (by norm_num) (by norm_num)
  have hui : u i < v i := by
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hxi, h' y hy v hv hyj]
  have huj : u j < v j := by
    simp only [u, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith only [hyj, h x hx v hv hxi]
  let d := (v i - u i) / (v j - u j)
  refine ⟨u i - d * u j, d, div_pos (sub_pos.mpr hui) (sub_pos.mpr huj), fun z hz => ?_⟩
  have he := le_antisymm (compare_line hc hu hv hui huj h hz)
    (compare_line hc hu hv huj hui h' hz)
  have he' := (div_eq_div_iff (sub_pos.mpr huj).ne' (sub_pos.mpr hui).ne').mp he
  unfold d
  have hd := sub_pos.mpr huj
  field_simp
  linarith only [he']

private theorem separate_pairs [Finite ι] (hc : Convex ℝ F)
    (hl : ∀ i, ∃ x ∈ F, x i < v i)
    (hop : ∀ i j, i ≠ j → ∃ x ∈ F, ∃ y ∈ F, x i < y i ∧ y j < x j)
    (s : Finset (ι × ι)) :
    ∃ w : ι → ι → ℝ, (∀ i, w i ∈ F) ∧ (∀ i, w i i < v i) ∧
      (∀ i j, w i i ≤ w j i) ∧ ∀ i j, (i, j) ∈ s → i ≠ j → w i i < w j i := by
  classical
  let := Fintype.ofFinite ι
  induction s using Finset.induction_on with
  | empty =>
    choose a ha hlt using hl
    choose k _ hk using fun i => Finset.univ.exists_min_image (fun j => a j i)
      ⟨i, Finset.mem_univ _⟩
    exact ⟨fun i => a (k i), fun i => ha _, fun i => (hk i i (Finset.mem_univ _)).trans_lt (hlt i),
      fun i j => hk i (k j) (Finset.mem_univ _), by simp⟩
  | @insert ij s _ ih =>
    obtain ⟨i, j⟩ := ij
    obtain ⟨w, hw, hlt, hle, hs⟩ := ih
    by_cases hij : i = j
    · subst j
      refine ⟨w, hw, hlt, hle, fun k l h hkl => hs k l ?_ hkl⟩
      rcases Finset.mem_insert.mp h with he | hm
      · exact (hkl ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)).elim
      exact hm
    obtain ⟨x, hx, y, hy, hi, hj⟩ := hop i j hij
    let b (k : ι) := if x k ≤ y k then x else y
    have hb (k) : b k ∈ F := by unfold b; split <;> assumption
    have hble (k l) : b k k ≤ b l k := by unfold b; split_ifs <;> linarith
    have hblt : b i i < b j i := by simp [b, hi.le, hj.not_ge, hi]
    have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k, (1 - t) * w k k + t * b k k < v k := by
      refine eventually_all.mpr fun k => ?_
      have hcont : Continuous fun t : ℝ => (1 - t) * w k k + t * b k k := by fun_prop
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hlt k))
    obtain ⟨t, ht, ht₀, ht₁⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1)).exists
    have hp := sub_pos.mpr ht₁
    refine ⟨fun k => (1 - t) • w k + t • b k,
      fun k => hc (hw k) (hb k) hp.le ht₀.le (sub_add_cancel _ _), ht, ?_, ?_⟩
    · exact fun k l => add_le_add (mul_le_mul_of_nonneg_left (hle k l) hp.le)
        (mul_le_mul_of_nonneg_left (hble k l) ht₀.le)
    · intro k l hm hkl
      rcases Finset.mem_insert.mp hm with heq | hm
      · cases heq
        exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hle _ _) hp.le)
          (mul_lt_mul_of_pos_left hblt ht₀)
      exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hs k l hm hkl) hp)
        (mul_le_mul_of_nonneg_left (hble k l) ht₀.le)

/-- If no two coordinates are positively affine equivalents, a finite menu
makes each coordinate uniquely minimal at its own point, below its target. -/
theorem exists_strict_coordinate_minima [Finite ι] (hc : Convex ℝ F) (hv : v ∈ F)
    (hl : ∀ i, ∃ x ∈ F, x i < v i)
    (ha : ∀ i j, i ≠ j → ¬∃ c d : ℝ, 0 < d ∧ ∀ z ∈ F, z i = c + d * z j) :
    ∃ w : ι → ι → ℝ, (∀ i, w i ∈ F) ∧ (∀ i, w i i < v i) ∧ ∀ i j, i ≠ j → w i i < w j i := by
  let := Fintype.ofFinite ι
  have hop (i j : ι) (hij : i ≠ j) : ∃ x ∈ F, ∃ y ∈ F, x i < y i ∧ y j < x j := by
    by_contra! h
    exact ha i j hij (exists_affine_of_no_opposite hc hv (hl i) (hl j) h)
  obtain ⟨w, hw, ht, _, hs⟩ := separate_pairs hc hl hop Finset.univ
  exact ⟨w, hw, ht, fun i j => hs i j (Finset.mem_univ _)⟩

end

end GameTheoryLib.MathlibExtras

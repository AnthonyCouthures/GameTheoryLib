module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Water-filling

Water-filling splits a budget `P` over a nonempty finite set of channels with `α i > 0`
to maximize `∑ i, log (α i + x i)`.
The solution raises every `α i` below a common level `ν` up to that level, so
`x i = max (ν - α i) 0`. For `P > 0` the level is unique, and the maximizer is unique as well.

The proof compares the logarithm with its tangent at the solution. It uses no Lagrange multiplier
theorem.
-/

namespace GameTheoryLib.MathlibExtras

public section

variable {ι : Type*} [Fintype ι] {α x : ι → ℝ} {P ν : ℝ}

/-- The allocation that raises each `α i` below the level `ν` up to `ν`.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), Example 5.2. -/
@[expose]
def waterFill (α : ι → ℝ) (ν : ℝ) (i : ι) : ℝ :=
  max (ν - α i) 0

omit [Fintype ι] in
/-- A water-filling allocation is nonnegative. -/
theorem waterFill_nonneg (α : ι → ℝ) (ν : ℝ) (i : ι) : 0 ≤ waterFill α ν i :=
  le_max_right _ _

/-- With at least one channel, every nonnegative budget is used up at some level. -/
theorem exists_sum_waterFill_eq [Nonempty ι] (α : ι → ℝ) (hP : 0 ≤ P) :
    ∃ ν, ∑ i, waterFill α ν i = P := by
  obtain ⟨j, hj⟩ := Finite.exists_min α
  have hc : Continuous fun ν => ∑ i, waterFill α ν i := by
    unfold waterFill
    fun_prop
  have h₀ : ∑ i, waterFill α (α j) i = 0 :=
    Finset.sum_eq_zero fun i _ => max_eq_right (sub_nonpos.mpr (hj i))
  have h₁ : P ≤ ∑ i, waterFill α (α j + P) i := by
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => waterFill_nonneg α (α j + P) i)
      (Finset.mem_univ j))
    exact (add_sub_cancel_left (α j) P).ge.trans (le_max_left _ _)
  obtain ⟨ν, _, hν⟩ := intermediate_value_Icc (le_add_of_nonneg_right hP) hc.continuousOn
    ⟨h₀.trans_le hP, h₁⟩
  exact ⟨ν, hν⟩

/-- **The water level is unique** for a positive budget. -/
theorem existsUnique_sum_waterFill_eq [Nonempty ι] (α : ι → ℝ) (hP : 0 < P) :
    ∃! ν, ∑ i, waterFill α ν i = P := by
  have key {ν μ : ℝ} (hν : ∑ i, waterFill α ν i = P) (h : ν < μ) :
      ∑ i, waterFill α ν i < ∑ i, waterFill α μ i := by
    obtain ⟨j, _, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : ι => (0 : ℝ))
      (g := waterFill α ν) (by simpa [hν] using hP)
    have hj' : 0 < ν - α j := (lt_max_iff.mp hj).resolve_right (lt_irrefl 0)
    refine Finset.sum_lt_sum (fun i _ => max_le_max_right 0 (by linarith))
      ⟨j, Finset.mem_univ j, ?_⟩
    rw [waterFill, waterFill, max_eq_left hj'.le]
    exact lt_max_of_lt_left (by linarith)
  obtain ⟨ν, hν⟩ := exists_sum_waterFill_eq α hP.le
  refine ⟨ν, hν, fun μ hμ => ?_⟩
  rcases lt_trichotomy μ ν with h | h | h
  · exact absurd (hμ.trans hν.symm) (key hμ h).ne
  · exact h
  · exact absurd (hν.trans hμ.symm) (key hν h).ne

omit [Fintype ι] in
/-- The slope of the logarithm at a water-filling allocation is at most `ν⁻¹`, with equality
where the allocation is positive. -/
private theorem div_waterFill_le (hν : 0 < ν) (hx : ∀ i, 0 ≤ x i) (i : ι) :
    (x i - waterFill α ν i) / (α i + waterFill α ν i) ≤ (x i - waterFill α ν i) / ν := by
  rcases le_total (ν - α i) 0 with h | h
  · rw [waterFill, max_eq_right h, sub_zero, add_zero]
    exact div_le_div_of_nonneg_left (hx i) hν (by linarith)
  · rw [waterFill, max_eq_left h, add_sub_cancel]

/-- The total slope along a feasible direction is nonpositive. -/
private theorem sum_div_waterFill_nonpos (hν : 0 < ν) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i ≤ ∑ i, waterFill α ν i) :
    ∑ i, (x i - waterFill α ν i) / (α i + waterFill α ν i) ≤ 0 := by
  refine (Finset.sum_le_sum fun i _ => div_waterFill_le hν hx i).trans ?_
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsum) hν.le

/-- **Water-filling is optimal, and it is the only optimum.** Every nonnegative allocation with
the same or a smaller budget gives a smaller sum of logarithms, unless it is the same allocation.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), Example 5.2. -/
theorem sum_log_lt_sum_log_waterFill (hα : ∀ i, 0 < α i) (hν : 0 < ν) (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i ≤ ∑ i, waterFill α ν i) (hne : x ≠ waterFill α ν) :
    ∑ i, Real.log (α i + x i) < ∑ i, Real.log (α i + waterFill α ν i) := by
  have hw (i : ι) : 0 < α i + waterFill α ν i :=
    add_pos_of_pos_of_nonneg (hα i) (waterFill_nonneg α ν i)
  have hx' (i : ι) : 0 < α i + x i := add_pos_of_pos_of_nonneg (hα i) (hx i)
  have hratio (i : ι) : (α i + x i) / (α i + waterFill α ν i) - 1 =
      (x i - waterFill α ν i) / (α i + waterFill α ν i) := by
    rw [div_sub_one (hw i).ne', add_sub_add_left_eq_sub]
  have hle (i : ι) : Real.log (α i + x i) - Real.log (α i + waterFill α ν i) ≤
      (x i - waterFill α ν i) / (α i + waterFill α ν i) := by
    rw [← Real.log_div (hx' i).ne' (hw i).ne', ← hratio]
    exact Real.log_le_sub_one_of_pos (div_pos (hx' i) (hw i))
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hlt : Real.log (α j + x j) - Real.log (α j + waterFill α ν j) <
      (x j - waterFill α ν j) / (α j + waterFill α ν j) := by
    rw [← Real.log_div (hx' j).ne' (hw j).ne', ← hratio]
    refine Real.log_lt_sub_one_of_pos (div_pos (hx' j) (hw j)) fun h => hj ?_
    exact add_left_cancel ((div_eq_one_iff_eq (hw j).ne').mp h)
  rw [← sub_neg, ← Finset.sum_sub_distrib]
  exact (Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩).trans_le
    (sum_div_waterFill_nonpos hν hx hsum)

/-- A feasible allocation is optimal if and only if it is the water-filling allocation that uses
up the budget. -/
theorem isMaxOn_sum_log_iff (hα : ∀ i, 0 < α i) (hν : 0 < ν)
    (hP : ∑ i, waterFill α ν i = P) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ P) :
    IsMaxOn (fun y : ι → ℝ => ∑ i, Real.log (α i + y i)) {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ P} x ↔
      x = waterFill α ν := by
  subst hP
  refine ⟨fun h => ?_, ?_⟩
  · by_contra hne
    exact (sum_log_lt_sum_log_waterFill hα hν hx hsum hne).not_ge
      (h ⟨waterFill_nonneg α ν, le_rfl⟩)
  · rintro rfl y ⟨hy, hys⟩
    by_cases hne : y = waterFill α ν
    · exact (congrArg (fun z : ι → ℝ => ∑ i, Real.log (α i + z i)) hne).le
    · exact (sum_log_lt_sum_log_waterFill hα hν hy hys hne).le

/-- An allocation maximizes the sum of logarithms under a positive budget if and only if it is a
water-filling allocation that uses up the budget. -/
theorem isMaxOn_sum_log_iff_exists [Nonempty ι] (hα : ∀ i, 0 < α i) (hP : 0 < P)
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ P) :
    IsMaxOn (fun y : ι → ℝ => ∑ i, Real.log (α i + y i)) {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ P} x ↔
      ∃ ν, x = waterFill α ν ∧ ∑ i, x i = P := by
  have hpos {ν : ℝ} (h : ∑ i, waterFill α ν i = P) : 0 < ν := by
    by_contra! hν
    have h₀ : ∑ i, waterFill α ν i = 0 :=
      Finset.sum_eq_zero fun i _ => max_eq_right (by linarith [hα i])
    exact hP.ne (h₀.symm.trans h)
  constructor
  · intro h
    obtain ⟨ν, hν⟩ := exists_sum_waterFill_eq α hP.le
    have hxν := (isMaxOn_sum_log_iff hα (hpos hν) hν hx hsum).mp h
    exact ⟨ν, hxν, hxν ▸ hν⟩
  · rintro ⟨ν, rfl, hν⟩
    exact (isMaxOn_sum_log_iff hα (hpos hν) hν hx hsum).mpr rfl

end

end GameTheoryLib.MathlibExtras

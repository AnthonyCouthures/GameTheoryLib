module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Interior
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deviation gains in 2×2 zero-sum fictitious play

Both normalized deviation gains tend to zero. The boundary cases use averages
of eventually constant sequences, while the interior case uses sublinear growth.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

open Filter Finset Topology

/-- Shift the Cesàro average to include the first round, indexed by zero. -/
private theorem tendsto_average_of_eventually_eq {a : ℕ → ℝ} {c : ℝ}
    (heq : ∀ᶠ t in atTop, a t = c) :
    Tendsto (fun t : ℕ => (∑ k ∈ range (t + 1), a k) / ((t : ℝ) + 1)) atTop (𝓝 c) := by
  have ha : Tendsto a atTop (𝓝 c) := tendsto_const_nhds.congr' (EventuallyEq.symm heq)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_comm]
    using ha.cesaro.comp (tendsto_add_atTop_nat 1)

/-- For binary actions following the normalized zero-sum best-response rules,
both players' deviation gains vanish. The thresholds can be inside or outside
the unit interval, and ties may be broken arbitrarily. -/
theorem tendsto_gaps_zero_twoByTwo_pos {pStar qStar : ℝ}
    {u w : ℕ → ℝ} (hu01 : ∀ t, u t = 0 ∨ u t = 1) (hw01 : ∀ t, w t = 0 ∨ w t = 1)
    (hbrU_pos : ∀ t, qStar < (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1) → u (t + 1) = 1)
    (hbrU_neg : ∀ t, (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1) < qStar → u (t + 1) = 0)
    (hbrW_pos : ∀ t, pStar < (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1) → w (t + 1) = 0)
    (hbrW_neg : ∀ t, (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1) < pStar → w (t + 1) = 1) :
    let p := fun t : ℕ => (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1)
    let q := fun t : ℕ => (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1)
    Tendsto (fun t => max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar))) atTop (𝓝 0) ∧
    Tendsto (fun t => max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar))) atTop (𝓝 0) := by
  intro p q
  have hu_bounds (t : ℕ) : 0 ≤ u t ∧ u t ≤ 1 := by rcases hu01 t with h | h <;> rw [h] <;> norm_num
  have hw_bounds (t : ℕ) : 0 ≤ w t ∧ w t ≤ 1 := by rcases hw01 t with h | h <;> rw [h] <;> norm_num
  have hp_bounds (t : ℕ) : 0 ≤ p t ∧ p t ≤ 1 := by
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    constructor
    · exact div_nonneg (sum_nonneg fun k _ => (hu_bounds k).1) hpos.le
    · rw [div_le_one hpos]
      calc ∑ k ∈ range (t + 1), u k ≤ ∑ _k ∈ range (t + 1), (1 : ℝ) :=
            sum_le_sum fun k _ => (hu_bounds k).2
        _ = (t : ℝ) + 1 := by simp [sum_const]
  have hq_bounds (t : ℕ) : 0 ≤ q t ∧ q t ≤ 1 := by
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    constructor
    · exact div_nonneg (sum_nonneg fun k _ => (hw_bounds k).1) hpos.le
    · rw [div_le_one hpos]
      calc ∑ k ∈ range (t + 1), w k ≤ ∑ _k ∈ range (t + 1), (1 : ℝ) :=
            sum_le_sum fun k _ => (hw_bounds k).2
        _ = (t : ℝ) + 1 := by simp [sum_const]
  -- Helper: once `p → 1`, `q` responds cleanly and Col's gap tends to `0`.
  have hcol_of_p_to_one (hp1 : Tendsto p atTop (𝓝 1)) :
      Tendsto (fun t => max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar))) atTop (𝓝 0) := by
    rcases lt_trichotomy pStar 1 with hlt | rfl | hgt
    · have hw_ev : ∀ᶠ t in atTop, w t = 0 := by
        obtain ⟨T, hT⟩ := eventually_atTop.mp (hp1.eventually (lt_mem_nhds hlt))
        exact eventually_atTop.mpr ⟨T + 1, fun t ht => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact hbrW_pos k (hT k (by omega))⟩
      have hq0 : Tendsto q atTop (𝓝 0) := tendsto_average_of_eventually_eq hw_ev
      have h1 : Tendsto (fun t => q t * (p t - pStar)) atTop (𝓝 0) := by
        simpa using hq0.mul (hp1.sub tendsto_const_nhds)
      have h2 : ∀ᶠ t in atTop, -(1 - q t) * (p t - pStar) ≤ 0 := by
        filter_upwards [hp1.eventually (lt_mem_nhds hlt)] with t ht
        nlinarith only [ht, (hq_bounds t).2]
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · by_cases hx : pStar ≤ p t
        · exact (mul_nonneg (hq_bounds t).1 (sub_nonneg.mpr hx)).trans (le_max_left _ _)
        · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
            (by linarith)).trans (le_max_right _ _)
      · filter_upwards [h2, hp1.eventually (lt_mem_nhds hlt)] with t ht hpt
        exact max_le le_rfl (ht.trans (mul_nonneg (hq_bounds t).1 (sub_nonneg.mpr hpt.le)))
    · have hgap_le (t : ℕ) : max (q t * (p t - 1)) (-(1 - q t) * (p t - 1)) ≤ |p t - 1| := by
        refine max_le ?_ ?_
        · have := (hq_bounds t).1; have := (hp_bounds t).2; have := abs_nonneg (p t - 1)
          nlinarith
        · have := (hq_bounds t).1; have := (hq_bounds t).2; have := neg_le_abs (p t - 1)
          have := (hp_bounds t).2; nlinarith
      have habs : Tendsto (fun t => |p t - 1|) atTop (𝓝 0) := by
        simpa [sub_self] using (hp1.sub_const 1).abs
      refine squeeze_zero (fun t => ?_) hgap_le habs
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
        (by linarith [(hp_bounds t).2])).trans (le_max_right _ _)
    · have hw_ev : ∀ᶠ t in atTop, w t = 1 := eventually_atTop.mpr ⟨1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrW_neg k ((hp_bounds k).2.trans_lt hgt)⟩
      have hq1 : Tendsto q atTop (𝓝 1) := tendsto_average_of_eventually_eq hw_ev
      have h1 : Tendsto (fun t => -(1 - q t) * (p t - pStar)) atTop (𝓝 0) := by
        simpa using ((hq1.const_sub 1).neg).mul (hp1.sub_const pStar)
      refine squeeze_zero (fun t => ?_) (fun t => ?_) h1
      · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
          (by linarith [(hp_bounds t).2, hgt])).trans (le_max_right _ _)
      · refine max_le ?_ le_rfl
        have hneg : q t * (p t - pStar) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hq_bounds t).1 (by linarith [(hp_bounds t).2, hgt])
        have hpos : 0 ≤ -(1 - q t) * (p t - pStar) := by
          nlinarith only [(hq_bounds t).2, (hp_bounds t).2, hgt]
        exact hneg.trans hpos
  -- Symmetric helper: once `p → 0`, Col's gap tends to `0`.
  have hcol_of_p_to_zero (hp0 : Tendsto p atTop (𝓝 0)) :
      Tendsto (fun t => max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar))) atTop (𝓝 0) := by
    rcases lt_trichotomy pStar 0 with hlt | rfl | hgt
    · have hw_ev : ∀ᶠ t in atTop, w t = 0 := eventually_atTop.mpr ⟨1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrW_pos k (hlt.trans_le (hp_bounds k).1)⟩
      have hq0 : Tendsto q atTop (𝓝 0) := tendsto_average_of_eventually_eq hw_ev
      have h1 : Tendsto (fun t => q t * (p t - pStar)) atTop (𝓝 0) := by
        simpa using hq0.mul (hp0.sub tendsto_const_nhds)
      refine squeeze_zero (fun t => ?_) (fun t => ?_) h1
      · exact (mul_nonneg (hq_bounds t).1 (by linarith [(hp_bounds t).1, hlt])).trans
          (le_max_left _ _)
      · refine max_le le_rfl ?_
        nlinarith only [(hq_bounds t).1, (hq_bounds t).2, (hp_bounds t).1, hlt]
    · have hgap_le (t : ℕ) : max (q t * (p t - 0)) (-(1 - q t) * (p t - 0)) ≤ p t := by
        refine max_le ?_ ?_ <;> nlinarith only [(hq_bounds t).1, (hq_bounds t).2, (hp_bounds t).1]
      refine squeeze_zero (fun t => ?_) hgap_le hp0
      exact (mul_nonneg (hq_bounds t).1 (by linarith [(hp_bounds t).1])).trans (le_max_left _ _)
    · have hw_ev : ∀ᶠ t in atTop, w t = 1 := by
        obtain ⟨T, hT⟩ := eventually_atTop.mp (hp0.eventually (gt_mem_nhds hgt))
        exact eventually_atTop.mpr ⟨T + 1, fun t ht => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact hbrW_neg k (hT k (by omega))⟩
      have hq1 : Tendsto q atTop (𝓝 1) := tendsto_average_of_eventually_eq hw_ev
      have h1 : Tendsto (fun t => -(1 - q t) * (p t - pStar)) atTop (𝓝 0) := by
        simpa using ((hq1.const_sub 1).neg).mul (hp0.sub_const pStar)
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · by_cases hx : pStar ≤ p t
        · exact (mul_nonneg (hq_bounds t).1 (sub_nonneg.mpr hx)).trans (le_max_left _ _)
        · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
            (by linarith)).trans (le_max_right _ _)
      · filter_upwards [hp0.eventually (gt_mem_nhds hgt)] with t hpt
        refine max_le ?_ le_rfl
        nlinarith only [(hq_bounds t).1, (hq_bounds t).2, hpt]
  -- Symmetric helpers when `q → 1` or `q → 0`: Row's gap tends to `0`.
  have hrow_of_q_to_one (hq1 : Tendsto q atTop (𝓝 1)) :
      Tendsto (fun t => max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar))) atTop (𝓝 0) := by
    rcases lt_trichotomy qStar 1 with hlt | rfl | hgt
    · have hu_ev : ∀ᶠ t in atTop, u t = 1 := by
        obtain ⟨T, hT⟩ := eventually_atTop.mp (hq1.eventually (lt_mem_nhds hlt))
        exact eventually_atTop.mpr ⟨T + 1, fun t ht => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact hbrU_pos k (hT k (by omega))⟩
      have hp1 : Tendsto p atTop (𝓝 1) := tendsto_average_of_eventually_eq hu_ev
      have h1 : Tendsto (fun t => (1 - p t) * (q t - qStar)) atTop (𝓝 0) := by
        simpa using (hp1.const_sub 1).mul (hq1.sub_const qStar)
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · by_cases hy : qStar ≤ q t
        · exact (mul_nonneg (by linarith [(hp_bounds t).2]) (sub_nonneg.mpr hy)).trans
            (le_max_left _ _)
        · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
            (by linarith)).trans (le_max_right _ _)
      · filter_upwards [hq1.eventually (lt_mem_nhds hlt)] with t hqt
        refine max_le le_rfl ?_
        nlinarith only [(hp_bounds t).1, (hp_bounds t).2, hqt]
    · have hgap_le (t : ℕ) : max ((1 - p t) * (q t - 1)) (-p t * (q t - 1)) ≤ |q t - 1| := by
        refine max_le ?_ ?_
        · have := (hp_bounds t).2; have := (hq_bounds t).2; have := abs_nonneg (q t - 1)
          nlinarith
        · have := (hp_bounds t).1; have := (hp_bounds t).2; have := (hq_bounds t).2
          have := neg_le_abs (q t - 1); nlinarith
      have habs : Tendsto (fun t => |q t - 1|) atTop (𝓝 0) := by
        simpa [sub_self] using (hq1.sub_const 1).abs
      refine squeeze_zero (fun t => ?_) hgap_le habs
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
        (by linarith [(hq_bounds t).2])).trans (le_max_right _ _)
    · have hu_ev : ∀ᶠ t in atTop, u t = 0 := eventually_atTop.mpr ⟨1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrU_neg k ((hq_bounds k).2.trans_lt hgt)⟩
      have hp0 : Tendsto p atTop (𝓝 0) := tendsto_average_of_eventually_eq hu_ev
      have h1 : Tendsto (fun t => -p t * (q t - qStar)) atTop (𝓝 0) := by
        simpa using hp0.neg.mul (hq1.sub tendsto_const_nhds)
      refine squeeze_zero (fun t => ?_) (fun t => ?_) h1
      · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
          (by linarith [(hq_bounds t).2, hgt])).trans (le_max_right _ _)
      · refine max_le ?_ le_rfl
        nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).2, hgt]
  have hrow_of_q_to_zero (hq0 : Tendsto q atTop (𝓝 0)) :
      Tendsto (fun t => max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar))) atTop (𝓝 0) := by
    rcases lt_trichotomy qStar 0 with hlt | rfl | hgt
    · have hu_ev : ∀ᶠ t in atTop, u t = 1 := eventually_atTop.mpr ⟨1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrU_pos k (hlt.trans_le (hq_bounds k).1)⟩
      have hp1 : Tendsto p atTop (𝓝 1) := tendsto_average_of_eventually_eq hu_ev
      have h1 : Tendsto (fun t => (1 - p t) * (q t - qStar)) atTop (𝓝 0) := by
        simpa using (hp1.const_sub 1).mul (hq0.sub_const qStar)
      refine squeeze_zero (fun t => ?_) (fun t => ?_) h1
      · exact (mul_nonneg (by linarith [(hp_bounds t).2])
            (by linarith [(hq_bounds t).1, hlt])).trans (le_max_left _ _)
      · refine max_le le_rfl ?_
        nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, hlt]
    · have hgap_le (t : ℕ) : max ((1 - p t) * (q t - 0)) (-p t * (q t - 0)) ≤ q t := by
        refine max_le ?_ ?_ <;> nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1]
      refine squeeze_zero (fun t => ?_) hgap_le hq0
      exact (mul_nonneg (by linarith [(hp_bounds t).2]) (by linarith [(hq_bounds t).1])).trans
        (le_max_left _ _)
    · have hu_ev : ∀ᶠ t in atTop, u t = 0 := by
        obtain ⟨T, hT⟩ := eventually_atTop.mp (hq0.eventually (gt_mem_nhds hgt))
        exact eventually_atTop.mpr ⟨T + 1, fun t ht => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact hbrU_neg k (hT k (by omega))⟩
      have hp0 : Tendsto p atTop (𝓝 0) := tendsto_average_of_eventually_eq hu_ev
      have h1 : Tendsto (fun t => -p t * (q t - qStar)) atTop (𝓝 0) := by
        simpa using hp0.neg.mul (hq0.sub tendsto_const_nhds)
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · by_cases hy : qStar ≤ q t
        · exact (mul_nonneg (by linarith [(hp_bounds t).2]) (sub_nonneg.mpr hy)).trans
            (le_max_left _ _)
        · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
            (by linarith)).trans (le_max_right _ _)
      · filter_upwards [hq0.eventually (gt_mem_nhds hgt)] with t hqt
        refine max_le ?_ le_rfl
        nlinarith only [(hp_bounds t).1, (hp_bounds t).2, hqt]
  -- Now split on boundary vs interior `(pStar, qStar)`.
  by_cases hq_le0 : qStar ≤ 0
  · by_cases hex : ∃ t₀, qStar < q t₀
    · obtain ⟨t₀, ht₀⟩ := hex
      have hgt_all (t : ℕ) (ht : t₀ ≤ t) : qStar < q t := by
        rcases hq_le0.eq_or_lt with rfl | hneg
        · have hsum_pos : 0 < ∑ k ∈ range (t₀ + 1), w k := by
            have := ht₀
            dsimp only [q] at this
            exact (div_pos_iff_of_pos_right (by positivity)).mp this
          have hsub : range (t₀ + 1) ⊆ range (t + 1) := range_mono (by omega)
          have hsum_le : ∑ k ∈ range (t₀ + 1), w k ≤ ∑ k ∈ range (t + 1), w k :=
            sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hw_bounds k).1
          exact div_pos (hsum_pos.trans_le hsum_le) (by positivity)
        · exact hneg.trans_le (hq_bounds t).1
      have hu_ev : ∀ᶠ t in atTop, u t = 1 := eventually_atTop.mpr ⟨t₀ + 1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrU_pos k (hgt_all k (by omega))⟩
      have hp1 : Tendsto p atTop (𝓝 1) := tendsto_average_of_eventually_eq hu_ev
      refine ⟨?_, hcol_of_p_to_one hp1⟩
      have hgap_le (t : ℕ) : max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar)) ≤
          (1 - p t) * (1 - qStar) := by
        refine max_le ?_ ?_ <;>
          nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, (hq_bounds t).2,
            hq_le0]
      have hupper : Tendsto (fun t => (1 - p t) * (1 - qStar)) atTop (𝓝 0) := by
        simpa using (hp1.const_sub 1).mul_const (1 - qStar)
      refine squeeze_zero (fun t => ?_) hgap_le hupper
      exact (mul_nonneg (by linarith [(hp_bounds t).2])
        (by linarith [(hq_bounds t).1, hq_le0])).trans (le_max_left _ _)
    · push Not at hex
      have hq_eq (t : ℕ) : q t = 0 ∧ qStar = 0 := by
        have h1 := hex t; have h2 := (hq_bounds t).1
        exact ⟨by linarith, by linarith⟩
      have hw_zero (t : ℕ) : w (t + 1) = 0 := by
        have hsum0 (n : ℕ) : ∑ k ∈ range (n + 1), w k = 0 := by
          have := (hq_eq n).1
          dsimp only [q] at this
          exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
        have h1 := hsum0 (t + 1)
        rw [sum_range_succ, hsum0 t, zero_add] at h1
        exact h1
      have hp_ge (t : ℕ) : pStar ≤ p t := by
        by_contra hlt
        have := hbrW_neg t (not_le.mp hlt)
        linarith only [this, hw_zero t]
      constructor
      · refine tendsto_const_nhds.congr fun t => ?_
        simp [(hq_eq t).1, (hq_eq t).2]
      · refine tendsto_const_nhds.congr fun t => ?_
        have hq0 := (hq_eq t).1
        have hge := hp_ge t
        rw [hq0, zero_mul, sub_zero, neg_one_mul]
        exact (max_eq_left (by linarith)).symm
  push Not at hq_le0
  by_cases hq_ge1 : 1 ≤ qStar
  · by_cases hex : ∃ t₀, q t₀ < qStar
    · obtain ⟨t₀, ht₀⟩ := hex
      have hlt_all (t : ℕ) (ht : t₀ ≤ t) : q t < qStar := by
        rcases hq_ge1.eq_or_lt with rfl | hgt
        · have hsum_lt : ∑ k ∈ range (t₀ + 1), w k < (t₀ : ℝ) + 1 := by
            have := ht₀; dsimp only [q] at this
            exact (div_lt_one (by positivity)).mp this
          have hsum_le : ∑ k ∈ range (t + 1), (1 - w k) ≥ ∑ k ∈ range (t₀ + 1), (1 - w k) :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
              fun k _ _ => by linarith [(hw_bounds k).2]
          have h1 : ∑ k ∈ range (t₀ + 1), (1 - w k) =
              ((t₀ : ℝ) + 1) - ∑ k ∈ range (t₀ + 1), w k := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
          have h2 : ∑ k ∈ range (t + 1), (1 - w k) =
              ((t : ℝ) + 1) - ∑ k ∈ range (t + 1), w k := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          linarith only [hsum_lt, hsum_le, h1, h2]
        · exact (hq_bounds t).2.trans_lt hgt
      have hu_ev : ∀ᶠ t in atTop, u t = 0 := eventually_atTop.mpr ⟨t₀ + 1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrU_neg k (hlt_all k (by omega))⟩
      have hp0 : Tendsto p atTop (𝓝 0) := tendsto_average_of_eventually_eq hu_ev
      refine ⟨?_, hcol_of_p_to_zero hp0⟩
      have hgap_le (t : ℕ) : max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar)) ≤
          p t * qStar := by
        refine max_le ?_ ?_ <;>
          nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, (hq_bounds t).2,
            hq_ge1]
      have hupper : Tendsto (fun t => p t * qStar) atTop (𝓝 0) := by
        simpa using hp0.mul tendsto_const_nhds
      refine squeeze_zero (fun t => ?_) hgap_le hupper
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
        (by linarith [(hq_bounds t).2, hq_ge1])).trans (le_max_right _ _)
    · push Not at hex
      have hq_eq (t : ℕ) : q t = 1 ∧ qStar = 1 := by
        have h1 := hex t; have h2 := (hq_bounds t).2
        exact ⟨by linarith, by linarith⟩
      have hw_one (t : ℕ) : w (t + 1) = 1 := by
        have hsum1 (n : ℕ) : ∑ k ∈ range (n + 1), w k = (n : ℝ) + 1 := by
          have := (hq_eq n).1; dsimp only [q] at this
          exact (div_eq_one_iff_eq (by positivity)).mp this
        have h1 := hsum1 (t + 1)
        rw [sum_range_succ, hsum1 t] at h1
        push_cast at h1; linarith only [h1]
      have hp_le (t : ℕ) : p t ≤ pStar := by
        by_contra hgt
        have := hbrW_pos t (not_le.mp hgt)
        linarith only [this, hw_one t]
      constructor
      · refine tendsto_const_nhds.congr fun t => ?_
        simp [(hq_eq t).1, (hq_eq t).2]
      · refine tendsto_const_nhds.congr fun t => ?_
        have hq1 := (hq_eq t).1
        have hle := hp_le t
        rw [hq1, sub_self, neg_zero, zero_mul, one_mul]
        exact (max_eq_right (by linarith)).symm
  push Not at hq_ge1
  by_cases hp_le0 : pStar ≤ 0
  · by_cases hex : ∃ t₀, pStar < p t₀
    · obtain ⟨t₀, ht₀⟩ := hex
      have hgt_all (t : ℕ) (ht : t₀ ≤ t) : pStar < p t := by
        rcases hp_le0.eq_or_lt with rfl | hneg
        · have hsum_pos : 0 < ∑ k ∈ range (t₀ + 1), u k := by
            have := ht₀; dsimp only [p] at this
            exact (div_pos_iff_of_pos_right (by positivity)).mp this
          have hsum_le : ∑ k ∈ range (t₀ + 1), u k ≤ ∑ k ∈ range (t + 1), u k :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => (hu_bounds k).1
          exact div_pos (hsum_pos.trans_le hsum_le) (by positivity)
        · exact hneg.trans_le (hp_bounds t).1
      have hw_ev : ∀ᶠ t in atTop, w t = 0 := eventually_atTop.mpr ⟨t₀ + 1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrW_pos k (hgt_all k (by omega))⟩
      have hq0 : Tendsto q atTop (𝓝 0) := tendsto_average_of_eventually_eq hw_ev
      refine ⟨hrow_of_q_to_zero hq0, ?_⟩
      have hgap_le (t : ℕ) : max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar)) ≤
          q t * (1 - pStar) := by
        refine max_le ?_ ?_ <;>
          nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, (hq_bounds t).2,
            hp_le0]
      have hupper : Tendsto (fun t => q t * (1 - pStar)) atTop (𝓝 0) := by
        simpa using hq0.mul tendsto_const_nhds
      refine squeeze_zero (fun t => ?_) hgap_le hupper
      exact (mul_nonneg (hq_bounds t).1 (by linarith [(hp_bounds t).1, hp_le0])).trans
        (le_max_left _ _)
    · push Not at hex
      have hp_eq (t : ℕ) : p t = 0 ∧ pStar = 0 := by
        have h1 := hex t; have h2 := (hp_bounds t).1
        exact ⟨by linarith, by linarith⟩
      have hu_zero (t : ℕ) : u (t + 1) = 0 := by
        have hsum0 (n : ℕ) : ∑ k ∈ range (n + 1), u k = 0 := by
          have := (hp_eq n).1; dsimp only [p] at this
          exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
        have h1 := hsum0 (t + 1)
        rw [sum_range_succ, hsum0 t, zero_add] at h1
        exact h1
      have hq_le (t : ℕ) : q t ≤ qStar := by
        by_contra hgt
        have := hbrU_pos t (not_le.mp hgt)
        linarith only [this, hu_zero t]
      constructor
      · refine tendsto_const_nhds.congr fun t => ?_
        have hp0 := (hp_eq t).1
        have hle := hq_le t
        rw [hp0, sub_zero, one_mul, neg_zero, zero_mul]
        exact (max_eq_right (by linarith)).symm
      · refine tendsto_const_nhds.congr fun t => ?_
        simp [(hp_eq t).1, (hp_eq t).2]
  push Not at hp_le0
  by_cases hp_ge1 : 1 ≤ pStar
  · by_cases hex : ∃ t₀, p t₀ < pStar
    · obtain ⟨t₀, ht₀⟩ := hex
      have hlt_all (t : ℕ) (ht : t₀ ≤ t) : p t < pStar := by
        rcases hp_ge1.eq_or_lt with rfl | hgt
        · have hsum_lt : ∑ k ∈ range (t₀ + 1), u k < (t₀ : ℝ) + 1 := by
            have := ht₀; dsimp only [p] at this
            exact (div_lt_one (by positivity)).mp this
          have hsum_le : ∑ k ∈ range (t + 1), (1 - u k) ≥ ∑ k ∈ range (t₀ + 1), (1 - u k) :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
              fun k _ _ => by linarith [(hu_bounds k).2]
          have h1 : ∑ k ∈ range (t₀ + 1), (1 - u k) =
              ((t₀ : ℝ) + 1) - ∑ k ∈ range (t₀ + 1), u k := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
          have h2 : ∑ k ∈ range (t + 1), (1 - u k) =
              ((t : ℝ) + 1) - ∑ k ∈ range (t + 1), u k := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
          dsimp only [p]
          rw [div_lt_one (by positivity)]
          linarith only [hsum_lt, hsum_le, h1, h2]
        · exact (hp_bounds t).2.trans_lt hgt
      have hw_ev : ∀ᶠ t in atTop, w t = 1 := eventually_atTop.mpr ⟨t₀ + 1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrW_neg k (hlt_all k (by omega))⟩
      have hq1 : Tendsto q atTop (𝓝 1) := tendsto_average_of_eventually_eq hw_ev
      refine ⟨hrow_of_q_to_one hq1, ?_⟩
      have hgap_le (t : ℕ) : max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar)) ≤
          (1 - q t) * pStar := by
        refine max_le ?_ ?_ <;>
          nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, (hq_bounds t).2,
            hp_ge1]
      have hupper : Tendsto (fun t => (1 - q t) * pStar) atTop (𝓝 0) := by
        simpa using (hq1.const_sub 1).mul_const pStar
      refine squeeze_zero (fun t => ?_) hgap_le hupper
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
        (by linarith [(hp_bounds t).2, hp_ge1])).trans (le_max_right _ _)
    · push Not at hex
      have hp_eq (t : ℕ) : p t = 1 ∧ pStar = 1 := by
        have h1 := hex t; have h2 := (hp_bounds t).2
        exact ⟨by linarith, by linarith⟩
      have hu_one (t : ℕ) : u (t + 1) = 1 := by
        have hsum1 (n : ℕ) : ∑ k ∈ range (n + 1), u k = (n : ℝ) + 1 := by
          have := (hp_eq n).1; dsimp only [p] at this
          exact (div_eq_one_iff_eq (by positivity)).mp this
        have h1 := hsum1 (t + 1)
        rw [sum_range_succ, hsum1 t] at h1
        push_cast at h1; linarith only [h1]
      have hq_ge (t : ℕ) : qStar ≤ q t := by
        by_contra hlt
        have := hbrU_neg t (not_le.mp hlt)
        linarith only [this, hu_one t]
      constructor
      · refine tendsto_const_nhds.congr fun t => ?_
        have hp1 := (hp_eq t).1
        have hge := hq_ge t
        rw [hp1, sub_self, zero_mul]
        exact (max_eq_left (by linarith)).symm
      · refine tendsto_const_nhds.congr fun t => ?_
        simp [(hp_eq t).1, (hp_eq t).2]
  push Not at hp_ge1
  -- Interior case: `0 < pStar < 1` and `0 < qStar < 1`.
  let X : ℕ → ℝ := fun t => (∑ k ∈ range (t + 1), u k) - ((t : ℝ) + 1) * pStar
  let Y : ℕ → ℝ := fun t => (∑ k ∈ range (t + 1), w k) - ((t : ℝ) + 1) * qStar
  have hXdiv (t : ℕ) : X t / ((t : ℝ) + 1) = p t - pStar := by
    dsimp only [X, p]; rw [sub_div, mul_div_cancel_left₀ _ (by positivity)]
  have hYdiv (t : ℕ) : Y t / ((t : ℝ) + 1) = q t - qStar := by
    dsimp only [Y, q]; rw [sub_div, mul_div_cancel_left₀ _ (by positivity)]
  have hXY := tendsto_zero_interior_twoByTwo hp_le0 hp_ge1 hq_le0 hq_ge1 hu01 hw01
    (X := X) (Y := Y)
    (fun t => by dsimp only [X]; rw [sum_range_succ]; push_cast; ring)
    (fun t => by dsimp only [Y]; rw [sum_range_succ]; push_cast; ring)
    (fun t hY => hbrU_pos t (by
      have := div_pos hY (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      rw [hYdiv] at this; linarith))
    (fun t hY => hbrU_neg t (by
      have := div_neg_of_neg_of_pos hY (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      rw [hYdiv] at this; linarith))
    (fun t hX => hbrW_pos t (by
      have := div_pos hX (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      rw [hXdiv] at this; linarith))
    (fun t hX => hbrW_neg t (by
      have := div_neg_of_neg_of_pos hX (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      rw [hXdiv] at this; linarith))
  have hp_sub : Tendsto (fun t => p t - pStar) atTop (𝓝 0) :=
    hXY.1.congr hXdiv
  have hq_sub : Tendsto (fun t => q t - qStar) atTop (𝓝 0) :=
    hXY.2.congr hYdiv
  constructor
  · refine squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using hq_sub.abs)
    · by_cases hy : 0 ≤ q t - qStar
      · exact (mul_nonneg (by linarith [(hp_bounds t).2]) hy).trans (le_max_left _ _)
      · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1]) (by linarith)).trans
          (le_max_right _ _)
    · refine max_le ?_ ?_
      · have := le_abs_self (q t - qStar); nlinarith only [this, (hp_bounds t).1, (hp_bounds t).2,
          abs_nonneg (q t - qStar)]
      · have := neg_le_abs (q t - qStar); nlinarith only [this, (hp_bounds t).1, (hp_bounds t).2,
          abs_nonneg (q t - qStar)]
  · refine squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using hp_sub.abs)
    · by_cases hx : 0 ≤ p t - pStar
      · exact (mul_nonneg (hq_bounds t).1 hx).trans (le_max_left _ _)
      · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2]) (by linarith)).trans
          (le_max_right _ _)
    · refine max_le ?_ ?_
      · have := le_abs_self (p t - pStar); nlinarith only [this, (hq_bounds t).1, (hq_bounds t).2,
          abs_nonneg (p t - pStar)]
      · have := neg_le_abs (p t - pStar); nlinarith only [this, (hq_bounds t).1, (hq_bounds t).2,
          abs_nonneg (p t - pStar)]

end

end GameTheoryLib.TwoPlayerGame

module

public import GameTheoryLib.MathlibExtras.DiscountedStream
public import GameTheoryLib.MathlibExtras.EmpiricalLaw

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy tracking of a finite probability vector

At each date remove mass `1 - δ` from the most overrepresented coordinate
that can afford it. Renormalization only increases the other coordinates.
The remaining weights are exactly the frequencies in the discounted tail.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Finset

variable {ι : Type*} [Fintype ι] {δ : ℝ}

/-- The chosen index is eligible and has maximal excess over the target
among eligible indices. The recursion describes the remaining mass. -/
structure SimplexTracking [DecidableEq ι] (δ : ℝ) (p : StdSimplex ℝ ι) (k : ℕ → ι)
    (R : ℕ → StdSimplex ℝ ι) : Prop where
  /-- Start with the target distribution. -/
  initial : R 0 = p
  /-- The selected atom can supply the current period's mass. -/
  eligible : ∀ t, 1 - δ ≤ (R t).weights (k t)
  /-- Choose by excess, breaking ties arbitrarily. -/
  greedy : ∀ t i, 1 - δ ≤ (R t).weights i →
    (R t).weights i - p.weights i ≤ (R t).weights (k t) - p.weights (k t)
  /-- Remove the current atom and discount the remaining simplex. -/
  step : ∀ t i, (R t).weights i =
    (if i = k t then 1 - δ else 0) + δ * (R (t + 1)).weights i

variable [DecidableEq ι] {p : StdSimplex ℝ ι} {k : ℕ → ι} {R : ℕ → StdSimplex ℝ ι}

/-- The greedy rule can run forever as soon as the current mass is at most `1/K`. -/
theorem exists_simplexTracking (p : StdSimplex ℝ ι) (h₀ : 0 < δ)
    (hK : Fintype.card ι * (1 - δ) ≤ (1 : ℝ)) :
    ∃ k R, SimplexTracking δ p k R := by
  have := p.nonempty
  have pick (q : StdSimplex ℝ ι) :
      ∃ j, 1 - δ ≤ q.weights j ∧ ∀ i, 1 - δ ≤ q.weights i →
        q.weights i - p.weights i ≤ q.weights j - p.weights j := by
    obtain ⟨i, hi, h⟩ := exists_le_of_sum_le univ_nonempty
      (show ∑ _ : ι, (1 - δ) ≤ ∑ j, q.weights j by
        rw [sum_const, nsmul_eq_mul, card_univ, q.total_of_fintype]
        exact hK)
    obtain ⟨j, hj, hj'⟩ := (univ.filter fun i => 1 - δ ≤ q.weights i).exists_max_image
      (fun i => q.weights i - p.weights i) ⟨i, mem_filter.mpr ⟨hi, h⟩⟩
    exact ⟨j, (mem_filter.mp hj).2, fun i h => hj' i (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
  choose j hj hmax using pick
  have next (q : StdSimplex ℝ ι) : ∃ r : StdSimplex ℝ ι, ∀ i,
      q.weights i = (if i = j q then 1 - δ else 0) + δ * r.weights i := by
    let f (i : ι) := (q.weights i - if i = j q then 1 - δ else 0) / δ
    have hf : f ∈ Set.range (fun r : StdSimplex ℝ ι => (r.weights : ι → ℝ)) := by
      rw [StdSimplex.range_toFun_comp_weights]
      refine ⟨Set.mem_iInter.mpr fun i => div_nonneg (sub_nonneg.mpr ?_) h₀.le, ?_⟩
      · split
        · subst i
          exact hj q
        · exact q.weights_nonneg i
      · change ∑ i, f i = 1
        simp [f, ← sum_div, sum_sub_distrib, h₀.ne']
    obtain ⟨r, hr⟩ := hf
    refine ⟨r, fun i => ?_⟩
    have := congrFun hr i
    change r.weights i = _ / δ at this
    rw [this, mul_div_cancel₀ _ h₀.ne', add_sub_cancel]
  choose step hstep using next
  let R : ℕ → StdSimplex ℝ ι := Nat.rec p (fun _ q => step q)
  exact ⟨fun t => j (R t), R, rfl, fun t => hj (R t), fun t => hmax (R t), fun t => hstep (R t)⟩

private theorem card_erase_univ_real (i : ι) :
    ((univ.erase i).card : ℝ) = Fintype.card ι - (1 : ℝ) := by
  have : Nonempty ι := ⟨i⟩
  rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Every residual coordinate stays above target minus `K(1-δ)/δ`. -/
theorem SimplexTracking.deficit_le (h : SimplexTracking δ p k R) (h₀ : 0 < δ)
    (h₁ : δ ≤ 1) (t : ℕ) (i : ι) :
    p.weights i - (R t).weights i ≤ Fintype.card ι * (1 - δ) / δ := by
  have hd := sub_nonneg.mpr h₁
  induction t with
  | zero =>
    rw [h.initial, sub_self]
    positivity
  | succ t ih =>
    by_cases hi : i = k t
    · subst i
      have hsum : ∑ j, ((R t).weights j - p.weights j) = 0 := by simp [sum_sub_distrib]
      rw [← sum_erase_add _ _ (mem_univ (k t))] at hsum
      have hsmall : -(Fintype.card ι - (1 : ℝ)) * (1 - δ) ≤
          (R t).weights (k t) - p.weights (k t) := by
        by_cases hn : (R t).weights (k t) - p.weights (k t) ≤ 0
        · have hb : ∑ j ∈ univ.erase (k t), ((R t).weights j - p.weights j) ≤
              ∑ _ ∈ univ.erase (k t), (1 - δ) := by
            refine sum_le_sum fun j _ => ?_
            rcases le_total (1 - δ) ((R t).weights j) with hj | hj
            · exact ((h.greedy t j hj).trans hn).trans hd
            · exact (sub_le_self _ (p.weights_nonneg j)).trans hj
          rw [sum_const, nsmul_eq_mul, card_erase_univ_real] at hb
          linarith only [hsum, hb]
        · rw [neg_mul, ← card_erase_univ_real (k t)]
          exact le_trans (neg_nonpos.mpr (by positivity)) (le_of_not_ge hn)
      have hs := h.step t (k t)
      rw [ite_eq_left rfl] at hs
      apply (le_div_iff₀ h₀).mpr
      linarith only [hs, hsmall, mul_nonneg hd (p.weights_nonneg (k t))]
    · have hs := h.step t i
      rw [ite_eq_right hi, zero_add] at hs
      exact le_trans (sub_le_sub_left (hs.le.trans
        (mul_le_of_le_one_left ((R (t + 1)).weights_nonneg i) h₁)) _) ih

/-- Total absolute error is at most `2K(K-1)(1-δ)/δ` uniformly in time. -/
theorem SimplexTracking.l1Dist_le (h : SimplexTracking δ p k R) (h₀ : 0 < δ)
    (h₁ : δ ≤ 1) (t : ℕ) :
    l1Dist (R t) p ≤ 2 * Fintype.card ι * (Fintype.card ι - (1 : ℝ)) * (1 - δ) / δ := by
  have := p.nonempty
  obtain ⟨i, hi, he⟩ := exists_le_of_sum_le univ_nonempty
    (show ∑ j, p.weights j ≤ ∑ j, (R t).weights j by simp)
  let d (j : ι) := (R t).weights j - p.weights j
  let C := Fintype.card ι * (1 - δ) / δ
  have hsum : ∑ j, d j = 0 := by simp [d, sum_sub_distrib]
  rw [← sum_erase_add _ _ hi] at hsum
  have hb : ∑ j ∈ univ.erase i, |d j| ≤ ∑ j ∈ univ.erase i, (d j + 2 * C) := by
    refine sum_le_sum fun j _ => abs_le.mpr ?_
    have hj : -d j ≤ C := by simpa only [d, neg_sub] using h.deficit_le h₀ h₁ t j
    have hc : 0 ≤ C := by unfold C; have := sub_nonneg.mpr h₁; positivity
    constructor <;> linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_erase_univ_real] at hb
  change ∑ j, |d j| ≤ _
  rw [← sum_erase_add _ _ hi, abs_of_nonneg (show 0 ≤ d i from sub_nonneg.mpr he)]
  refine (add_le_add_left hb _).trans_eq ?_
  unfold C
  linear_combination hsum

omit [Fintype ι] in
/-- For any real observations the residual simplex computes every discounted
tail exactly, including the initial target at time zero.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 3.7.1. -/
theorem SimplexTracking.discountedAverage_eq [Finite ι] (h : SimplexTracking δ p k R) (h₀ : 0 ≤ δ)
    (h₁ : δ < 1) (f : ι → ℝ) (t : ℕ) :
    discountedAverage δ (fun n => f (k (t + n))) = (R t).iConvexComb f := by
  let := Fintype.ofFinite ι
  obtain ⟨B, hB⟩ := (Set.finite_range fun j => |f j|).bddAbove
  have hb (j : ι) : |f j| ≤ B := hB ⟨j, rfl⟩
  refine discountedAverage_eq_of_rec (w := fun n => (R (t + n)).iConvexComb f)
    (B := B) h₀ h₁ (fun n => hb _) (fun n => (abs_iConvexComb_le _ _).trans ?_) ?_
  · exact (iConvexComb_mono (g := fun _ => B) fun i _ => hb i).trans_eq (iConvexComb_const _ _)
  · intro n
    simp only [iConvexComb_eq_univ_sum, h.step (t + n), add_mul, sum_add_distrib, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true, mul_assoc, mul_sum, Nat.add_assoc]

end

end GameTheoryLib.MathlibExtras

module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discounted sums along a finite Markov chain

The next state is drawn from `P s`. Averaging `f` over the state after `n`
steps and summing with weights `β ^ n` gives a function of the first state.
It is the only solution of `v s = f s + β * (P s).iConvexComb v`. The
occupancy of a state is the discounted number of visits to it. Every
discounted sum is an average of `f` against the occupancies.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

variable {S : Type*} (P : S → StdSimplex ℝ S) (β : ℝ)

/-- Average of `f` over the next state of the chain. -/
@[expose] noncomputable def nextMean (f : S → ℝ) (s : S) : ℝ := (P s).iConvexComb f

/-- Sum over all dates of `β ^ n` times the average of `f` after `n` steps from `s`.
It is meaningful for `|β| < 1` and bounded `f`. -/
@[expose] noncomputable def discountedSum (f : S → ℝ) (s : S) : ℝ :=
  ∑' n : ℕ, β ^ n * (nextMean P)^[n] f s

private theorem nextMean_mono : Monotone (nextMean P) := fun f g h s => by
  have := iConvexComb_le_add (P s) (f := f) (g := g) (c := 0) fun i _ => by
    simpa only [add_zero] using h i
  rwa [add_zero] at this

private theorem abs_nextMean_le {f : S → ℝ} {C : ℝ} (h : ∀ s, |f s| ≤ C) (s : S) :
    |nextMean P f s| ≤ C := by
  have h₁ := nextMean_mono P (show f ≤ fun _ => C from fun y => (abs_le.mp (h y)).2) s
  have h₂ := nextMean_mono P (show (fun _ => -C) ≤ f from fun y => (abs_le.mp (h y)).1) s
  simp only [nextMean, iConvexComb_const] at h₁ h₂
  exact abs_le.mpr ⟨h₂, h₁⟩

/-- A bound on a reward holds for its expectation at every date. -/
theorem abs_iterate_nextMean_le {f : S → ℝ} {C : ℝ} (h : ∀ s, |f s| ≤ C) (n : ℕ) (s : S) :
    |(nextMean P)^[n] f s| ≤ C := by
  induction n generalizing s with
  | zero => exact h s
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact abs_nextMean_le P ih s

variable {P β}

private theorem norm_term_le {f : S → ℝ} {C : ℝ} (h : ∀ s, |f s| ≤ C) (s : S) (n : ℕ) :
    ‖β ^ n * (nextMean P)^[n] f s‖ ≤ C * |β| ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_iterate_nextMean_le P h n s) (by positivity)

/-- A function bounded by `C` has discounted sums bounded by `C / (1 - |β|)`. -/
theorem abs_discountedSum_le (hβ : |β| < 1) {f : S → ℝ} {C : ℝ} (h : ∀ s, |f s| ≤ C) (s : S) :
    |discountedSum P β f s| ≤ C / (1 - |β|) :=
  tsum_of_norm_bounded
    (by simpa only [div_eq_mul_inv] using (hasSum_geometric_of_lt_one (abs_nonneg β) hβ).mul_left C)
    (norm_term_le h s)

variable [Finite S]

private theorem exists_bound (f : S → ℝ) : ∃ C, ∀ s, |f s| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun s => |f s|).bddAbove
  exact ⟨C, fun s => hC ⟨s, rfl⟩⟩

/-- The terms of a discounted sum are summable when the state space is finite. -/
theorem summable_discountedSum (hβ : |β| < 1) (f : S → ℝ) (s : S) :
    Summable fun n : ℕ => β ^ n * (nextMean P)^[n] f s := by
  obtain ⟨C, hC⟩ := exists_bound f
  exact .of_norm_bounded ((summable_geometric_of_lt_one (abs_nonneg β) hβ).mul_left C)
    (norm_term_le hC s)

omit [Finite S] in
private theorem nextMean_eq_sum [Fintype S] (f : S → ℝ) (s : S) :
    nextMean P f s = ∑ y, (P s).weights y * f y := by
  rw [nextMean, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

/-- The first term is `f s`. The rest is the discounted average of the sum from the next state. -/
theorem discountedSum_eq (hβ : |β| < 1) (f : S → ℝ) (s : S) :
    discountedSum P β f s = f s + β * (P s).iConvexComb (discountedSum P β f) := by
  let := Fintype.ofFinite S
  have h := (summable_discountedSum (P := P) hβ f s).tsum_eq_zero_add
  rw [discountedSum, h, pow_zero, one_mul, Function.iterate_zero_apply]
  congr 1
  change _ = β * nextMean P _ s
  have hs (y : S) : Summable fun n : ℕ => (P s).weights y * (β ^ n * (nextMean P)^[n] f y) :=
    (summable_discountedSum hβ f y).mul_left _
  simp only [nextMean_eq_sum, discountedSum]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun y _ => hs y, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Function.iterate_succ_apply', nextMean_eq_sum, pow_succ', mul_assoc, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => mul_left_comm ..)

/-- The one-step equation has no other solution. -/
theorem eq_discountedSum (hβ : |β| < 1) {f v : S → ℝ}
    (h : ∀ s, v s = f s + β * (P s).iConvexComb v) : v = discountedSum P β f := by
  let := Fintype.ofFinite S
  let d := v - discountedSum P β f
  have hd (s : S) : |d s| ≤ |β| * ‖d‖ := by
    have he : d s = β * nextMean P d s := by
      change v s - discountedSum P β f s = _
      rw [h s, discountedSum_eq hβ f s]
      change f s + β * nextMean P _ s - (f s + β * nextMean P _ s) = _
      simp only [nextMean_eq_sum, d, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [he, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_nextMean_le P (fun y => by simpa using norm_le_pi_norm d y) s) (abs_nonneg β)
  have hn : ‖d‖ ≤ |β| * ‖d‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr hd
  have hz : ‖d‖ = 0 := by nlinarith [norm_nonneg d]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Discounted sums add up. -/
theorem discountedSum_add (hβ : |β| < 1) (f g : S → ℝ) :
    discountedSum P β (f + g) = discountedSum P β f + discountedSum P β g := by
  let := Fintype.ofFinite S
  refine (eq_discountedSum hβ fun s => ?_).symm
  rw [Pi.add_apply, discountedSum_eq hβ f, discountedSum_eq hβ g, Pi.add_apply]
  change f s + β * nextMean P _ s + (g s + β * nextMean P _ s) = _ + β * nextMean P _ s
  simp only [nextMean_eq_sum, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- Scalars factor out of discounted sums. -/
theorem discountedSum_smul (hβ : |β| < 1) (c : ℝ) (f : S → ℝ) :
    discountedSum P β (c • f) = c • discountedSum P β f := by
  refine (eq_discountedSum hβ fun s => ?_).symm
  have h := iConvexComb_const_mul (P s) c (discountedSum P β f)
  rw [Pi.smul_apply, discountedSum_eq hβ f, Pi.smul_apply]
  change _ = _ + β * (P s).iConvexComb fun y => c * discountedSum P β f y
  rw [h]
  simp only [smul_eq_mul]
  ring

/-- A constant received at every date is worth `c / (1 - β)`. -/
theorem discountedSum_const (hβ : |β| < 1) (c : ℝ) :
    discountedSum P β (fun _ => c) = fun _ => c / (1 - β) := by
  refine (eq_discountedSum hβ fun s => ?_).symm
  have : 1 - β ≠ 0 := (sub_pos.mpr (abs_lt.mp hβ).2).ne'
  rw [iConvexComb_const]
  field_simp
  ring

/-- For a nonnegative discount factor, larger terms give larger discounted sums. -/
theorem discountedSum_mono (h₀ : 0 ≤ β) (h₁ : β < 1) : Monotone (discountedSum P β) := by
  intro f g h s
  have hβ : |β| < 1 := by rwa [abs_of_nonneg h₀]
  exact (summable_discountedSum hβ f s).tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_left ((nextMean_mono P).iterate n h s) (pow_nonneg h₀ n))
    (summable_discountedSum hβ g s)

/-- For nonnegative terms, the first term is at most the whole sum. -/
theorem le_discountedSum (h₀ : 0 ≤ β) (h₁ : β < 1) {f : S → ℝ} (hf : 0 ≤ f) :
    f ≤ discountedSum P β f := by
  intro s
  have hβ : |β| < 1 := by rwa [abs_of_nonneg h₀]
  have h := discountedSum_mono (P := P) h₀ h₁ (show (fun _ => 0) ≤ f from hf)
  rw [discountedSum_const hβ, zero_div] at h
  have hn := nextMean_mono P h s
  rw [nextMean, iConvexComb_const] at hn
  rw [discountedSum_eq hβ]
  exact le_add_of_nonneg_right (mul_nonneg h₀ hn)

/-- The gap between a discounted sum and any function `v` is the discounted sum of the
one-step gaps. If `v` is a discounted sum for another chain, this compares two chains. -/
theorem discountedSum_sub (hβ : |β| < 1) (f v : S → ℝ) :
    discountedSum P β f - v =
      discountedSum P β fun s => f s + β * (P s).iConvexComb v - v s := by
  let := Fintype.ofFinite S
  refine eq_discountedSum hβ fun s => ?_
  rw [Pi.sub_apply, discountedSum_eq hβ f]
  change f s + β * nextMean P _ s - v s = f s + β * nextMean P _ s - v s + β * nextMean P _ s
  simp only [nextMean_eq_sum, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Changing the chain from `P` to `P'` changes the discounted sum by the discounted effect of
the new transitions on the old sum, along the new chain. -/
theorem discountedSum_sub_discountedSum (hβ : |β| < 1) (P P' : S → StdSimplex ℝ S) (f : S → ℝ) :
    discountedSum P' β f - discountedSum P β f = discountedSum P' β fun s =>
      β * ((P' s).iConvexComb (discountedSum P β f) - (P s).iConvexComb (discountedSum P β f)) := by
  rw [discountedSum_sub hβ]
  congr 1
  funext s
  rw [discountedSum_eq hβ f s]
  ring

/-- If the two chains give averages of the old discounted sum within `c` of each other, then the
discounted sums are within `|β| * c / (1 - |β|)`. -/
theorem abs_discountedSum_sub_discountedSum_le (hβ : |β| < 1) {P P' : S → StdSimplex ℝ S}
    {f : S → ℝ} {c : ℝ} (h : ∀ s, |(P' s).iConvexComb (discountedSum P β f) -
      (P s).iConvexComb (discountedSum P β f)| ≤ c) (s : S) :
    |discountedSum P' β f s - discountedSum P β f s| ≤ |β| * c / (1 - |β|) := by
  rw [← Pi.sub_apply, discountedSum_sub_discountedSum hβ]
  refine abs_discountedSum_le hβ (fun y => ?_) s
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h y) (abs_nonneg β)

section Occupancy

variable [DecidableEq S]

variable (P β) in
/-- Discounted number of visits to `y` when the chain starts at `s`. The first date counts. -/
@[expose] noncomputable def occupancy (s y : S) : ℝ := discountedSum P β (Pi.single y 1) s

omit [Finite S] in
/-- A discounted sum weights each state by its occupancy. -/
theorem discountedSum_eq_sum_occupancy [Fintype S] (hβ : |β| < 1) (f : S → ℝ) (s : S) :
    discountedSum P β f s = ∑ y, occupancy P β s y * f y := by
  refine (congrFun (eq_discountedSum (v := fun s => ∑ y, occupancy P β s y * f y) hβ
    fun s => ?_) s).symm
  change _ = f s + β * nextMean P _ s
  have h (y : S) : occupancy P β s y =
      (Pi.single y 1 : S → ℝ) s + β * ∑ z, (P s).weights z * occupancy P β z y := by
    rw [← nextMean_eq_sum]
    exact discountedSum_eq hβ _ s
  simp_rw [h, add_mul, Finset.sum_add_distrib, nextMean_eq_sum, Finset.mul_sum, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
    · simp
    · intro y _ hy
      simp [Pi.single_eq_of_ne hy.symm]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Occupancies are nonnegative. -/
theorem occupancy_nonneg (h₀ : 0 ≤ β) (h₁ : β < 1) (s y : S) : 0 ≤ occupancy P β s y := by
  have hβ : |β| < 1 := by rwa [abs_of_nonneg h₀]
  have h := discountedSum_mono (P := P) h₀ h₁
    (show (fun _ => 0) ≤ (Pi.single y 1 : S → ℝ) from Pi.single_nonneg.mpr zero_le_one) s
  rwa [discountedSum_const hβ, zero_div] at h

/-- The first state is visited at least once. -/
theorem one_le_occupancy_self (h₀ : 0 ≤ β) (h₁ : β < 1) (s : S) : 1 ≤ occupancy P β s s := by
  have hβ : |β| < 1 := by rwa [abs_of_nonneg h₀]
  have h := nextMean_mono P (show (fun _ => 0) ≤ fun z => occupancy P β z s from
    fun z => occupancy_nonneg h₀ h₁ z s) s
  rw [nextMean, iConvexComb_const] at h
  rw [occupancy, discountedSum_eq hβ, Pi.single_eq_same]
  exact le_add_of_nonneg_right (mul_nonneg h₀ h)

omit [Finite S] in
/-- The occupancies of all states add up to the total weight of all dates. -/
theorem sum_occupancy [Fintype S] (hβ : |β| < 1) (s : S) :
    ∑ y, occupancy P β s y = 1 / (1 - β) := by
  have h := discountedSum_eq_sum_occupancy (P := P) hβ (fun _ => 1) s
  rw [discountedSum_const hβ] at h
  simpa only [mul_one] using h.symm

end Occupancy

end

end GameTheoryLib.MathlibExtras

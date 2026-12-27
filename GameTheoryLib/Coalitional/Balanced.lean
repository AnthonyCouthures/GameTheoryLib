module

public import GameTheoryLib.Coalitional.Core
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Powerset

import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced games and the Bondareva–Shapley theorem

Suppose that each player divides one unit of time among coalitions, and that the members of a
coalition spend the same time on it. These times are balanced weights. A game is balanced if the
coalitions, weighted in this way, never produce more than all players together. With real payoffs,
the core is not empty if and only if the game is balanced. It is enough to check finitely many
weights, which are called reduced.

The proof uses the minimax theorem for finite zero-sum games.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N K : Type*} [Fintype N] [DecidableEq N]

section Defs

variable [Semiring K] [LE K]

/-- Nonnegative weights on all coalitions, such that the coalitions of each player have total
weight one. The empty coalition can have any nonnegative weight, because it is worth nothing.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (18.61), for nonempty
coalitions. -/
structure IsBalancedWeights (w : Finset N → K) : Prop where
  /-- No weight is negative. -/
  nonneg : ∀ S, 0 ≤ w S
  /-- The coalitions that contain a given player have total weight one. -/
  sum_eq_one : ∀ i, ∑ S with i ∈ S, w S = 1

/-- A game is balanced if all players together are worth at least the weighted sum of the worths of
the coalitions, for all balanced weights.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.19, equation (18.62).
Theorem 18.14 there uses balanced collections with positive weights, see
`isBalanced_iff_forall_collection`. -/
@[expose]
def IsBalanced (G : CoalitionalGame N K) : Prop :=
  ∀ w : Finset N → K, IsBalancedWeights w → ∑ S, w S * G.worth S ≤ G.worth Finset.univ

end Defs

/-- With balanced weights, the coalitions together receive what all players receive.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Lemma 18.16, one direction. -/
theorem IsBalancedWeights.sum_mul_sum [CommSemiring K] [LE K] {w : Finset N → K}
    (hw : IsBalancedWeights w) (x : N → K) : ∑ S, w S * ∑ i ∈ S, x i = ∑ i, x i := by
  calc ∑ S, w S * ∑ i ∈ S, x i = ∑ S, ∑ i, if i ∈ S then w S * x i else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ i, x i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul, hw.sum_eq_one, one_mul]

/-- A game with a nonempty core is balanced. This holds over every ordered commutative ring.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §18.3.1. -/
theorem isBalanced_of_core_nonempty [CommRing K] [PartialOrder K] [IsOrderedRing K]
    {G : CoalitionalGame N K} (h : G.core.Nonempty) : G.IsBalanced := by
  obtain ⟨x, hx, hS⟩ := h
  intro w hw
  rw [← hx, ← hw.sum_mul_sum x]
  exact Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hS S) (hw.nonneg S)

/-- A game is balanced if and only if the inequality holds for all balanced collections, which are
sets of nonempty coalitions with positive weights.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.11 and Remark 18.15. -/
theorem isBalanced_iff_forall_collection [Semiring K] [PartialOrder K] {G : CoalitionalGame N K} :
    G.IsBalanced ↔ ∀ (D : Finset (Finset N)) (w : Finset N → K), ∅ ∉ D → (∀ S ∈ D, 0 < w S) →
      (∀ i, ∑ S ∈ D with i ∈ S, w S = 1) → ∑ S ∈ D, w S * G.worth S ≤ G.worth Finset.univ := by
  classical
  constructor
  · intro h D w _ hpos hsum
    -- Give the coalitions outside the collection the weight zero.
    have h' := h (fun S => if S ∈ D then w S else 0)
      ⟨fun S => by
        split_ifs with hS
        exacts [(hpos S hS).le, le_rfl],
      fun i => by
        rw [← hsum i, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        exact Finset.sum_congr (by ext S; simp [and_comm]) fun _ _ => rfl⟩
    simpa [ite_mul, Finset.sum_ite_mem] using h'
  · intro h w hw
    -- Keep the nonempty coalitions with a positive weight.
    have h' := h {S | S ≠ ∅ ∧ w S ≠ 0} w (by simp)
      (fun S hS => (hw.nonneg S).lt_of_ne (Finset.mem_filter.mp hS).2.2.symm)
      fun i => by
        rw [← hw.sum_eq_one i, Finset.filter_filter]
        refine Finset.sum_subset (fun S hS => ?_) fun S hS hS' => ?_
        · simp only [Finset.mem_filter] at hS ⊢
          exact ⟨hS.1, hS.2.2⟩
        · by_contra hne
          have hi := (Finset.mem_filter.mp hS).2
          exact hS' (by simp [hi, hne, Finset.ne_empty_of_mem hi])
    refine le_of_eq_of_le (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).symm h'
    rcases eq_or_ne S ∅ with rfl | hne
    · simp
    · have : w S = 0 := by simpa [hne] using hS
      rw [this, zero_mul]

section Reduced

/-- Balanced weights are reduced if no other balanced weights have their positive weights on the
same coalitions or on fewer. The empty coalition then has the weight zero.

Reference: Bondareva, *Several Applications of Linear Programming Methods to the Theory of
Cooperative Games* (1963), §1; Shapley, *On Balanced Sets and Cores* (RAND RM-4601-PR, 1965), §1,
where these are the weights of the minimal balanced sets. Shapley's sets contain only proper
subsets, so the weight one on all players is an extra case here. Bondareva compares only weights
that are positive on the same coalitions. -/
structure IsReducedWeights [Semiring K] [LE K] (w : Finset N → K) : Prop where
  /-- The weights are balanced. -/
  isBalancedWeights : IsBalancedWeights w
  /-- Balanced weights that vanish wherever `w` does are equal to `w`. -/
  eq_of_forall : ∀ w', IsBalancedWeights w' → (∀ S, w S = 0 → w' S = 0) → w' = w

/-- There are finitely many reduced weights, because they are determined by the coalitions of weight
zero.

Reference: Bondareva, *Several Applications of Linear Programming Methods to the Theory of
Cooperative Games* (1963), Corollary 1.3. -/
theorem finite_setOf_isReducedWeights [Semiring K] [LE K] :
    {w : Finset N → K | IsReducedWeights w}.Finite := by
  refine Set.Finite.of_finite_image (f := fun w => {S | w S = 0}) (Set.toFinite _) ?_
  intro w hw w' hw' h
  exact hw'.eq_of_forall w hw.isBalancedWeights fun S hS => (Set.ext_iff.mp h S).mpr hS

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Balanced weights can be moved in a direction `d` that keeps the total weight of each player,
until one more coalition has the weight zero. -/
private theorem exists_add_mul_eq_zero {w d : Finset N → K} (hw : IsBalancedWeights w)
    (hd : ∀ i, ∑ S with i ∈ S, d S = 0) (hdw : ∀ S, w S = 0 → d S = 0) (hneg : ∃ S, d S < 0) :
    ∃ s > (0 : K), IsBalancedWeights (fun S => w S + s * d S) ∧
      ∃ S, w S ≠ 0 ∧ w S + s * d S = 0 := by
  obtain ⟨S₀, hS₀⟩ := hneg
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image ({S | d S < 0} : Finset (Finset N))
    (fun S => w S / -d S) ⟨S₀, by simpa using hS₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmin
  have hwS : 0 < w S := (hw.nonneg S).lt_of_ne fun h => hS.ne (hdw S h.symm)
  have hs : 0 < w S / -d S := div_pos hwS (neg_pos.mpr hS)
  refine ⟨_, hs, ⟨fun T => ?_, fun i => ?_⟩, S, hwS.ne', ?_⟩
  · rcases le_or_gt 0 (d T) with hT | hT
    · exact add_nonneg (hw.nonneg T) (mul_nonneg hs.le hT)
    · have h := (le_div_iff₀ (neg_pos.mpr hT)).mp (hmin T hT)
      linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd, mul_zero, add_zero, hw.sum_eq_one]
  · field_simp [hS.ne]
    ring

/-- To see that a game is balanced, it is enough to consider reduced weights.

Reference: Bondareva, *Several Applications of Linear Programming Methods to the Theory of
Cooperative Games* (1963), proof of Theorem 2.1; Shapley, *On Balanced Sets and Cores*
(RAND RM-4601-PR, 1965), §5. -/
theorem isBalanced_iff_forall_isReducedWeights {G : CoalitionalGame N K} :
    G.IsBalanced ↔ ∀ w : Finset N → K, IsReducedWeights w →
      ∑ S, w S * G.worth S ≤ G.worth Finset.univ := by
  classical
  refine ⟨fun h w hw => h w hw.isBalancedWeights, fun h w hw => ?_⟩
  -- Induction on the number of coalitions with a positive weight.
  induction hn : (Finset.univ.filter fun S => w S ≠ 0).card using Nat.strong_induction_on
    generalizing w with
  | _ n ih =>
    subst hn
    have hlt {w' : Finset N → K} (hsub : ∀ S, w S = 0 → w' S = 0)
        (hS : ∃ S, w S ≠ 0 ∧ w' S = 0) : (Finset.univ.filter fun S => w' S ≠ 0).card <
          (Finset.univ.filter fun S => w S ≠ 0).card := by
      obtain ⟨S, hS, hS'⟩ := hS
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun T hT => ?_, fun he => ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        exact fun h' => hT (hsub T h')
      · have : S ∈ Finset.univ.filter fun S => w' S ≠ 0 := he ▸ by simpa using hS
        exact (Finset.mem_filter.mp this).2 hS'
    by_cases hempty : w ∅ = 0
    swap
    · -- The weight of the empty coalition does not matter.
      let w₀ (S : Finset N) : K := if S = ∅ then 0 else w S
      have hw₀ : IsBalancedWeights w₀ :=
        ⟨fun S => by
          simp only [w₀]
          split_ifs
          exacts [le_rfl, hw.nonneg S],
        fun i => by
          rw [← hw.sum_eq_one i]
          refine Finset.sum_congr rfl fun S hS => ite_eq_right ?_
          exact Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2⟩
      have h₀ := ih _ (hlt (w' := w₀) (fun S hS => by simp [w₀, hS])
        ⟨∅, hempty, by simp [w₀]⟩) w₀ hw₀ rfl
      refine le_of_eq_of_le (Finset.sum_congr rfl fun S _ => ?_) h₀
      rcases eq_or_ne S ∅ with rfl | hS
      · simp
      · simp [w₀, hS]
    by_cases hred : IsReducedWeights w
    · exact h w hred
    obtain ⟨w', hw', hsub, hne⟩ : ∃ w', IsBalancedWeights w' ∧ (∀ S, w S = 0 → w' S = 0) ∧
        w' ≠ w := by
      by_contra! h'
      exact hred ⟨hw, h'⟩
    -- Move along the line through `w` and `w'`, in both directions.
    have key {d : Finset N → K} (hd : ∀ i, ∑ S with i ∈ S, d S = 0)
        (hdw : ∀ S, w S = 0 → d S = 0) (hd₀ : d ≠ 0) : ∃ S, d S < 0 := by
      by_contra! hnn
      refine hd₀ (funext fun S => ?_)
      rcases S.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
      · exact hdw ∅ hempty
      · exact (Finset.sum_eq_zero_iff_of_nonneg fun S _ => hnn S).mp (hd i) S (by simpa using hi)
    let d : Finset N → K := w' - w
    have hd (i : N) : ∑ S with i ∈ S, d S = 0 := by
      simp only [d, Pi.sub_apply, Finset.sum_sub_distrib, hw'.sum_eq_one, hw.sum_eq_one, sub_self]
    have hdw (S : Finset N) (hS : w S = 0) : d S = 0 := by simp [d, hS, hsub S hS]
    have hd₀ : d ≠ 0 := sub_ne_zero.mpr hne
    have hd' (i : N) : ∑ S with i ∈ S, (-d) S = 0 := by
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, hd, neg_zero]
    have hdw' (S : Finset N) (hS : w S = 0) : (-d) S = 0 := by simp [hdw S hS]
    obtain ⟨s, hs, hws, hs₀⟩ := exists_add_mul_eq_zero hw hd hdw (key hd hdw hd₀)
    obtain ⟨t, ht, hwt, ht₀⟩ :=
      exists_add_mul_eq_zero hw hd' hdw' (key hd' hdw' (neg_ne_zero.mpr hd₀))
    have h₁ := ih _ (hlt (fun S hS => by simp [hS, hdw S hS]) hs₀) _ hws rfl
    have h₂ := ih _ (hlt (fun S hS => by simp [hS, hdw S hS]) ht₀) _ hwt rfl
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib] at h₁ h₂
    -- One of the two directions does not lower the total worth.
    rcases le_total 0 (∑ S, d S * G.worth S) with h₀ | h₀
    · linarith [mul_nonneg hs.le h₀]
    · linarith [mul_nonneg ht.le (neg_nonneg.mpr h₀)]

end Reduced

section Real

/-- For a finite real matrix, some mixture of the columns is nonnegative in every row, or some
mixture of the rows is negative in every column. -/
private theorem exists_nonneg_or_exists_neg {U W : Type*} [Fintype U] [Fintype W] [Nonempty U]
    [Nonempty W] (A : U → W → ℝ) :
    (∃ q : W → ℝ, (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧ ∀ u, 0 ≤ ∑ j, q j * A u j) ∨
      ∃ p : U → ℝ, (∀ u, 0 ≤ p u) ∧ ∀ j, ∑ u, p u * A u j < 0 := by
  obtain ⟨p, q, h⟩ := (ZeroSumGame.mk A).exists_mixed_saddlePoint
  rcases le_or_gt 0 ((ZeroSumGame.mk A).expectedCost p q) with h₀ | h₀
  · refine .inl ⟨q.weights, q.weights_nonneg, by simp, fun u => ?_⟩
    have h' := h₀.trans (h (.single u) q)
    rwa [ZeroSumGame.mixedExtension_cost, ZeroSumGame.expectedCost,
      Convexity.iConvexComb_single, Convexity.iConvexComb_eq_sum,
      Finsupp.sum_fintype _ _ (by simp)] at h'
  · refine .inr ⟨p.weights, p.weights_nonneg, fun j => ?_⟩
    have h' := (h p (.single j)).trans_lt h₀
    rwa [ZeroSumGame.mixedExtension_cost, ZeroSumGame.expectedCost_eq_iConvexComb_right,
      Convexity.iConvexComb_single, Convexity.iConvexComb_eq_sum,
      Finsupp.sum_fintype _ _ (by simp)] at h'

/-- If nonnegative weights cover each player at most once, the coalitions with one player can
complete them to balanced weights. -/
private theorem isBalancedWeights_add_singletons {w : Finset N → ℝ} (hw : ∀ S, 0 ≤ w S)
    (h : ∀ i, ∑ S with i ∈ S, w S ≤ 1) :
    IsBalancedWeights fun S => w S + ∑ i, if S = {i} then 1 - ∑ T with i ∈ T, w T else 0 where
  nonneg S := add_nonneg (hw S) <| Finset.sum_nonneg fun i _ => by
    split_ifs
    exacts [sub_nonneg.mpr (h i), le_rfl]
  sum_eq_one i := by
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    have hj (j : N) : (∑ S : Finset N with i ∈ S, if S = {j} then 1 - ∑ T with j ∈ T, w T else 0) =
        if j = i then 1 - ∑ T with i ∈ T, w T else 0 := by
      rw [Finset.sum_ite_eq']
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp [hji, hji.symm]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left (Finset.mem_univ i), add_sub_cancel]

/-- **Bondareva–Shapley theorem.** A game with finitely many players and real payoffs has a
nonempty core if and only if it is balanced. See `core_nonempty_iff_forall_isReducedWeights` for a
condition with fewer weights.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.19;
Shapley, *On Balanced Sets and Cores* (RAND RM-4601-PR, 1965), Theorem 1. -/
theorem core_nonempty_iff_isBalanced {G : CoalitionalGame N ℝ} :
    G.core.Nonempty ↔ G.IsBalanced := by
  refine ⟨isBalanced_of_core_nonempty, fun h => ?_⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · refine ⟨0, by simp [Finset.univ_eq_empty], fun S => ?_⟩
    rw [Finset.eq_empty_of_isEmpty S]
    simp
  -- Pay every player the same large amount `c` in addition. Then every nonempty coalition has a
  -- positive worth `v S`.
  let c : ℝ := 1 + ∑ S, |G.worth S|
  let v (S : Finset N) : ℝ := G.worth S + ∑ _i ∈ S, c
  have hc (S : Finset N) : |G.worth S| < c := by
    have := Finset.single_le_sum (f := fun S => |G.worth S|) (fun S _ => abs_nonneg _)
      (Finset.mem_univ S)
    simp only [c]
    linarith
  have hv {S : Finset N} (hS : S.Nonempty) : 0 < v S := by
    have h₁ : c ≤ ∑ _i ∈ S, c := by
      obtain ⟨i, hi⟩ := hS
      exact Finset.single_le_sum (f := fun _ => c) (fun _ _ => (abs_nonneg _).trans (hc ∅).le) hi
    have h₂ := neg_abs_le (G.worth S)
    have h₃ := hc S
    simp only [v]
    linarith
  have hM : 0 < v Finset.univ := hv Finset.univ_nonempty
  -- One player chooses a coalition `S`, the other a player `i`.
  rcases exists_nonneg_or_exists_neg fun (S : Finset N) (i : N) =>
    (if i ∈ S then v Finset.univ else 0) - v S with ⟨q, hq₀, hq₁, hq⟩ | ⟨p, hp₀, hp⟩
  · -- The mixed strategy `q` gives the shares of a vector in the core.
    refine ⟨fun i => q i * v Finset.univ - c, ?_, fun S => ?_⟩
    · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hq₁, one_mul]
      exact add_sub_cancel_right _ _
    · have h' := hq S
      simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, ← Finset.sum_mul, hq₁,
        one_mul, Finset.sum_ite_mem, Finset.univ_inter] at h'
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp only [v] at h' ⊢
      linarith
  · -- The mixed strategy `p` gives weights that violate the balance condition.
    exfalso
    let t : ℝ := ∑ S, p S * v S
    have ht (i : N) : v Finset.univ * ∑ S with i ∈ S, p S < t := by
      have h' := hp i
      simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, ← Finset.sum_filter,
        ← Finset.sum_mul] at h'
      rw [mul_comm]
      exact sub_neg.mp h'
    have ht₀ : 0 < t := lt_of_le_of_lt
      (mul_nonneg hM.le (Finset.sum_nonneg fun S _ => hp₀ S)) (ht (Classical.arbitrary N))
    let w (S : Finset N) : ℝ := v Finset.univ / t * p S
    have hcover (i : N) : ∑ S with i ∈ S, w S < 1 := by
      rw [← Finset.mul_sum, div_mul_eq_mul_div, div_lt_one ht₀]
      exact ht i
    have hw := isBalancedWeights_add_singletons
      (fun S => mul_nonneg (div_nonneg hM.le ht₀.le) (hp₀ S)) fun i => (hcover i).le
    have hle : ∑ S, (w S + ∑ i, if S = {i} then 1 - ∑ T with i ∈ T, w T else 0) * v S ≤
        v Finset.univ := by
      simp only [v, mul_add, Finset.sum_add_distrib]
      exact add_le_add (h _ hw) (hw.sum_mul_sum fun _ => c).le
    have hwv : ∑ S, w S * v S = v Finset.univ := by
      simp only [w, mul_assoc, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ ht₀.ne'
    have hsingle : ∑ S, (∑ i, if S = {i} then 1 - ∑ T with i ∈ T, w T else 0) * v S =
        ∑ i, (1 - ∑ T with i ∈ T, w T) * v {i} := by
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by simp
    have hpos : 0 < ∑ i, (1 - ∑ T with i ∈ T, w T) * v {i} :=
      Finset.sum_pos (fun i _ => mul_pos (sub_pos.mpr (hcover i))
        (hv (Finset.singleton_nonempty i))) Finset.univ_nonempty
    simp only [add_mul, Finset.sum_add_distrib, hwv, hsingle] at hle
    linarith

/-- **Bondareva–Shapley theorem, sharper form.** For a game with finitely many players and real
payoffs, the core is not empty if and only if the condition holds for reduced weights. Bondareva
states this for normalized games. In her condition, only coalitions with a positive worth and
coalitions with one player have weights.

Reference: Bondareva, *Several Applications of Linear Programming Methods to the Theory of
Cooperative Games* (1963), Theorem 2.1; Shapley, *On Balanced Sets and Cores*
(RAND RM-4601-PR, 1965), Theorem 2. -/
theorem core_nonempty_iff_forall_isReducedWeights {G : CoalitionalGame N ℝ} :
    G.core.Nonempty ↔ ∀ w : Finset N → ℝ, IsReducedWeights w →
      ∑ S, w S * G.worth S ≤ G.worth Finset.univ :=
  core_nonempty_iff_isBalanced.trans isBalanced_iff_forall_isReducedWeights

end Real

end

end GameTheoryLib.CoalitionalGame

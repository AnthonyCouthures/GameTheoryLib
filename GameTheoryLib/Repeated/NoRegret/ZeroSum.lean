module

public import GameTheoryLib.NormalForm.ZeroSum.MixedStrategy
public import GameTheoryLib.Repeated.NoRegret.Defs

import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# Empirical saddles in two-player zero-sum games

The row minimizes cost. The column minimizes one minus cost, so both
loss streams stay in the unit interval whenever the game does. The
saddle gap is exactly the sum of the signed average regrets. The cost
of the averaged strategies and the average cost of play can differ.
-/

namespace GameTheoryLib.ZeroSumGame

@[expose] public section

open Convexity Finset NoRegret

variable {U W : Type*} (G : ZeroSumGame U W ℝ)

/-- The minimizer's loss vector against the column distribution at round `t`. -/
noncomputable def rowLoss (q : ℕ → MixedStrategy W) (t : ℕ) (u : U) : ℝ :=
  (q t).iConvexComb (G.cost u)

/-- The maximizer's loss vector against the row distribution at round `t`. -/
noncomputable def columnLoss (p : ℕ → MixedStrategy U) (t : ℕ) (w : W) : ℝ :=
  1 - (p t).iConvexComb fun u => G.cost u w

/-- The gap between the two best-response costs, over all opposing mixtures. -/
noncomputable def mixedSaddleGap (p : MixedStrategy U) (q : MixedStrategy W) : ℝ :=
  (⨆ y, G.expectedCost p y) - ⨅ x, G.expectedCost x q

variable (p : ℕ → MixedStrategy U) (q : ℕ → MixedStrategy W) {T : ℕ}

/-- Mean of the stage costs under the actual pairs of mixtures. -/
noncomputable def averageCost (T : ℕ) : ℝ :=
  (∑ t ∈ range T, G.expectedCost (p t) (q t)) / T

/-- The two players' expected losses in each round sum to one. -/
theorem iConvexComb_columnLoss (t : ℕ) :
    (q t).iConvexComb (G.columnLoss p t) = 1 - G.expectedCost (p t) (q t) := by
  rw [expectedCost_eq_iConvexComb_right]
  have h := iConvexComb_const (q t) (1 : ℝ)
  simp only [columnLoss, iConvexComb_eq_sum, Finsupp.sum, smul_sub,
    Finset.sum_sub_distrib] at h ⊢
  rw [h]

/-- A best row against the empirical column recovers the average cost
less the row player's average external regret. -/
theorem isLeast_empirical_column [Finite U] (hT : 0 < T) :
    IsLeast (Set.range fun x => G.expectedCost x (empirical hT q))
      (G.averageCost p q T - externalRegret p (G.rowLoss q) T / T) := by
  have := (p 0).nonempty
  have h (u : U) : G.expectedCost (.single u) (empirical hT q) =
      (∑ t ∈ range T, G.rowLoss q t u) / T := by
    rw [expectedCost, iConvexComb_single, iConvexComb_empirical]
    rfl
  obtain ⟨u, hu⟩ := exists_eq_ciInf_of_finite (f := fun u => ∑ t ∈ range T, G.rowLoss q t u)
  have he : G.averageCost p q T - externalRegret p (G.rowLoss q) T / T =
      G.expectedCost (.single u) (empirical hT q) := by
    rw [h, externalRegret, ← hu, sub_div]
    exact sub_sub_cancel (G.averageCost p q T) _
  rw [he]
  refine ⟨⟨.single u, rfl⟩, Set.forall_mem_range.mpr ?_⟩
  apply (G.minimizes_expectedCost_iff _ _).mpr
  intro v hv b
  rw [(StdSimplex.support_weights_eq_singleton (x := u)).mpr rfl, mem_singleton] at hv
  subst v
  rw [h, h, hu]
  exact div_le_div_of_nonneg_right (ciInf_le (Set.finite_range _).bddBelow b) (by positivity)

/-- A best column against the empirical row recovers the average cost
plus the column player's average external regret. -/
theorem isGreatest_empirical_row [Finite W] (hT : 0 < T) :
    IsGreatest (Set.range fun y => G.expectedCost (empirical hT p) y)
      (G.averageCost p q T + externalRegret q (G.columnLoss p) T / T) := by
  have := (q 0).nonempty
  have h (w : W) : G.expectedCost (empirical hT p) (.single w) =
      (T - ∑ t ∈ range T, G.columnLoss p t w) / T := by
    rw [expectedCost_eq_iConvexComb_right, iConvexComb_single, iConvexComb_empirical]
    simp only [columnLoss, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
      sub_sub_cancel]
  obtain ⟨w, hw⟩ := exists_eq_ciInf_of_finite (f := fun w => ∑ t ∈ range T, G.columnLoss p t w)
  have he : G.averageCost p q T + externalRegret q (G.columnLoss p) T / T =
      G.expectedCost (empirical hT p) (.single w) := by
    rw [h, externalRegret, ← hw, averageCost, ← add_div]
    simp_rw [G.iConvexComb_columnLoss, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, mul_one]
    ring
  rw [he]
  refine ⟨⟨.single w, rfl⟩, Set.forall_mem_range.mpr ?_⟩
  apply (G.maximizes_expectedCost_iff _ _).mpr
  intro v hv b
  rw [(StdSimplex.support_weights_eq_singleton (x := w)).mpr rfl, mem_singleton] at hv
  subst v
  rw [h, h, hw]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sub_le_sub_left
  exact ciInf_le (Set.finite_range _).bddBelow b

variable [Finite U] [Finite W]

/-- The saddle gap of the time-averaged marginals is exactly the sum of
the two average external regrets, even when one regret is negative.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.3, Remark 7.4.
The book states the limit for realized play. Here the horizon is finite. -/
theorem mixedSaddleGap_empirical_eq (hT : 0 < T) :
    G.mixedSaddleGap (empirical hT p) (empirical hT q) =
      externalRegret p (G.rowLoss q) T / T + externalRegret q (G.columnLoss p) T / T := by
  rw [mixedSaddleGap, iSup, iInf, (G.isGreatest_empirical_row p q hT).csSup_eq,
    (G.isLeast_empirical_column p q hT).csInf_eq]
  ring

/-- Separate regret guarantees add to a bound on the empirical saddle gap.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.3, Remark 7.4. -/
theorem mixedSaddleGap_empirical_le (hT : 0 < T) {ε₁ ε₂ : ℝ}
    (hp : externalRegret p (G.rowLoss q) T / T ≤ ε₁)
    (hq : externalRegret q (G.columnLoss p) T / T ≤ ε₂) :
    G.mixedSaddleGap (empirical hT p) (empirical hT q) ≤ ε₁ + ε₂ :=
  (G.mixedSaddleGap_empirical_eq p q hT).trans_le (add_le_add hp hq)

/-- The mean stage cost is at most the row regret above minimax and at
most the column regret below it. The minimax value is the infimum of
row security costs.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.3, Theorem 7.2.
The book states the limit for realized play. Here the horizon is finite. -/
theorem minimax_mem_averageCost_Icc (hT : 0 < T) :
    (⨅ x, ⨆ y, G.expectedCost x y) ∈ Set.Icc
      (G.averageCost p q T - externalRegret p (G.rowLoss q) T / T)
      (G.averageCost p q T + externalRegret q (G.columnLoss p) T / T) := by
  have := (p 0).nonempty
  have := (q 0).nonempty
  obtain ⟨x, y, hs⟩ := G.exists_mixed_saddlePoint
  rw [(G.mixed_values_eq hs).2]
  exact ⟨((G.isLeast_empirical_column p q hT).2 ⟨x, rfl⟩).trans (hs x (empirical hT q)),
    (hs (empirical hT p) y).trans ((G.isGreatest_empirical_row p q hT).2 ⟨y, rfl⟩)⟩

/-- The empirical pair's cost is within the sum of the regret bounds of
minimax. The average stage cost satisfies the sharper maximum bound.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.3, Corollary 7.1
and Remark 7.4. The book states the limit for realized play. Here the horizon is finite. -/
theorem empirical_cost_errors_le (hT : 0 < T) {ε₁ ε₂ : ℝ}
    (hp : externalRegret p (G.rowLoss q) T / T ≤ ε₁)
    (hq : externalRegret q (G.columnLoss p) T / T ≤ ε₂) :
    |G.expectedCost (empirical hT p) (empirical hT q) - (⨅ x, ⨆ y, G.expectedCost x y)| ≤
        ε₁ + ε₂ ∧
      |G.averageCost p q T - (⨅ x, ⨆ y, G.expectedCost x y)| ≤ max ε₁ ε₂ := by
  obtain ⟨hl, hu⟩ := G.minimax_mem_averageCost_Icc p q hT
  have hl' := (G.isLeast_empirical_column p q hT).2 ⟨empirical hT p, rfl⟩
  have hu' := (G.isGreatest_empirical_row p q hT).2 ⟨empirical hT q, rfl⟩
  constructor
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    exact ⟨by linarith [le_max_right ε₁ ε₂], by linarith [le_max_left ε₁ ε₂]⟩

end

end GameTheoryLib.ZeroSumGame

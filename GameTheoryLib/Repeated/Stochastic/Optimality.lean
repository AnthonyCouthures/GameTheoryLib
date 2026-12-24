module

public import GameTheoryLib.Repeated.Stochastic.Discounted
public import GameTheoryLib.Repeated.Stochastic.Shapley

import Mathlib.Tactic.Ring

/-!
# Stationary optimality against history-dependent strategies

The change in expected cost on extending a finite horizon by one step
is the discounted average of the one-step Bellman residual. Its sign
gives both verification inequalities after the terminal term vanishes.
-/

namespace GameTheoryLib.ZeroSumStochasticGame

public section

open Convexity MathlibExtras MeasureTheory

variable {S U W : Type*} [Finite S] [Finite U] [Finite W]
  (G : ZeroSumStochasticGame S U W) (s : S) (σ : Strategy S U W U) (τ : Strategy S U W W)
  (v : S → ℝ)

/-- The expected increment of a truncated cost is the discounted mean
of the one-step deviations from the continuation cost. -/
theorem estimate_succ_sub (n : ℕ) :
    G.estimate s σ τ v (n + 1) - G.estimate s σ τ v n =
      G.discount ^ n * ∫ x, ((G.auxiliary v (state s n x)).expectedCost
        (σ n (history s n x)) (τ n (history s n x)) - v (state s n x)) ∂G.pathMeasure s σ τ := by
  let f (h : Fin n → Step S U W) (z : Step S U W) :=
    G.cost (current (s, h)) z.row z.col + G.discount * v z.next - v (current (s, h))
  have he (h : Fin n → Step S U W) :
      (G.playDist s σ τ n h).iConvexComb (f h) =
        (G.auxiliary v (current (s, h))).expectedCost (σ n (s, h)) (τ n (s, h)) -
          v (current (s, h)) := by
    rw [← G.stepDist_auxiliary]
    have hc := iConvexComb_const (G.playDist s σ τ n h) (v (current (s, h)))
    simp only [f, iConvexComb_eq_sum, Finsupp.sum, smul_sub, Finset.sum_sub_distrib] at hc ⊢
    rw [hc]
    rfl
  rw [estimate, estimate, ← integral_sub (G.integrable_truncated s v (n + 1))
    (G.integrable_truncated s v n)]
  calc
    _ = ∫ x, G.discount ^ n * f (Trajectory.past n x) (x n) ∂G.pathMeasure s σ τ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [truncated, Finset.sum_range_succ, pow_succ, state_succ]
      dsimp only [f, stage, state, history]
      ring
    _ = _ := by
      rw [integral_const_mul, pathMeasure, Trajectory.integral_step _ n f]
      simp_rw [he]
      rfl

/-- At horizon one the estimate is exactly the auxiliary matrix cost
at the initial mixtures, even for behavioral strategies. -/
theorem estimate_one :
    G.estimate s σ τ v 1 =
      (G.auxiliary v s).expectedCost (σ 0 (s, Fin.elim0)) (τ 0 (s, Fin.elim0)) := by
  have he (x : ℕ → Step S U W) : history s 0 x = (s, Fin.elim0) :=
    Prod.ext rfl (Subsingleton.elim _ _)
  have h := G.estimate_succ_sub s σ τ v 0
  simp only [estimate_zero, pow_zero, one_mul, state_zero, he, integral_const, probReal_univ,
    one_smul] at h
  exact sub_left_inj.mp h

/-- An upper bound in every auxiliary game bounds the true cost by
every finite estimate with this terminal continuation. -/
theorem discountedCost_le_estimate
    (h : ∀ n a, (G.auxiliary v (current a)).expectedCost (σ n a) (τ n a) ≤ v (current a))
    (n : ℕ) : G.discountedCost s σ τ ≤ G.estimate s σ τ v n := by
  have ha : Antitone (G.estimate s σ τ v) := by
    refine antitone_nat_of_succ_le fun t => sub_nonpos.mp ?_
    rw [G.estimate_succ_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg G.discount_nonneg _)
      (integral_nonpos fun x => sub_nonpos.mpr (h t (history s t x)))
  exact ha.le_of_tendsto (G.tendsto_estimate s σ τ v) n

/-- A lower bound in every auxiliary game bounds the true cost below
by every finite estimate with this terminal continuation. -/
theorem estimate_le_discountedCost
    (h : ∀ n a, v (current a) ≤ (G.auxiliary v (current a)).expectedCost (σ n a) (τ n a))
    (n : ℕ) : G.estimate s σ τ v n ≤ G.discountedCost s σ τ := by
  have hm : Monotone (G.estimate s σ τ v) := by
    refine monotone_nat_of_le_succ fun t => sub_nonneg.mp ?_
    rw [G.estimate_succ_sub]
    exact mul_nonneg (pow_nonneg G.discount_nonneg _)
      (integral_nonneg fun x => sub_nonneg.mpr (h t (history s t x)))
  exact hm.ge_of_tendsto (G.tendsto_estimate s σ τ v) n

/-- A behavioral pair satisfying the one-step continuation identity
has exactly the prescribed expected cost. -/
theorem discountedCost_eq_of_auxiliary_eq
    (h : ∀ n a, (G.auxiliary v (current a)).expectedCost (σ n a) (τ n a) = v (current a)) :
    G.discountedCost s σ τ = v s := by
  rw [← G.estimate_zero s σ τ v]
  exact le_antisymm (G.discountedCost_le_estimate s σ τ v (fun n a => (h n a).le) 0)
    (G.estimate_le_discountedCost s σ τ v (fun n a => (h n a).ge) 0)

/-- The zero-sum game of full behavioral strategies starting at `s`. -/
@[expose] noncomputable def strategyGame : ZeroSumGame (Strategy S U W U) (Strategy S U W W) ℝ where
  cost σ τ := G.discountedCost s σ τ

variable [Nonempty U] [Nonempty W]
  {p : S → MixedStrategy U} {q : S → MixedStrategy W}

/-- Any statewise saddle selection at the fixed point secures the discounted
value against all history-dependent deviations by either player.

Reference: Shapley, *Stochastic Games* (1953), Theorem 2. -/
theorem stationary_guarantees
    (h : ∀ y, (G.auxiliary G.value y).mixedExtension.IsSaddlePoint (p y) (q y)) :
    G.discountedCost s (stationary p) τ ≤ G.value s ∧
      G.value s ≤ G.discountedCost s σ (stationary q) := by
  have hv (y : S) : (G.auxiliary G.value y).expectedCost (p y) (q y) = G.value y :=
    (G.shapley_eq_of_saddle (h y)).symm.trans (congrFun G.shapley_value y)
  constructor
  · rw [← G.estimate_zero s (stationary p) τ G.value]
    exact G.discountedCost_le_estimate s _ _ _ (fun n a =>
      (h (current a) (p (current a)) (τ n a)).trans_eq (hv _)) 0
  · rw [← G.estimate_zero s σ (stationary q) G.value]
    exact G.estimate_le_discountedCost s _ _ _ (fun n a =>
      (hv (current a)).ge.trans (h _ (σ n a) (q (current a)))) 0

/-- One stationary pair is a saddle from every initial state and its
expected discounted cost equals the unique Bellman fixed point.

Reference: Solan, *A Course in Stochastic Game Theory* (2022), ch. 5. -/
theorem exists_stationary_saddle :
    ∃ (p : S → MixedStrategy U) (q : S → MixedStrategy W), ∀ s,
      (G.strategyGame s).IsSaddlePoint (stationary p) (stationary q) ∧
        G.discountedCost s (stationary p) (stationary q) = G.value s := by
  obtain ⟨p, q, h⟩ := G.exists_auxiliary_saddles G.value
  refine ⟨p, q, fun s => ⟨fun σ τ => ?_, ?_⟩⟩
  · exact (G.stationary_guarantees s σ τ h).1.trans (G.stationary_guarantees s σ τ h).2
  · exact le_antisymm (G.stationary_guarantees s (stationary p) (stationary q) h).1
      (G.stationary_guarantees s (stationary p) (stationary q) h).2

end

end GameTheoryLib.ZeroSumStochasticGame

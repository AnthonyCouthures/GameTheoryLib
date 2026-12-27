module

public import GameTheoryLib.Repeated.Approachability.Basic

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Targets that are not convex

A set is a B-set if, from every possible average payoff outside it, the first player can steer
toward a closest point of the set. Blackwell's theorem says that every B-set is approachable. It
needs neither convexity nor a bound on the set. For nonempty complete convex targets, the B-sets are
exactly the approachable sets.
-/

namespace GameTheoryLib.VectorGame

public section

open Convexity MathlibExtras MeasureTheory
open scoped RealInnerProductSpace

variable {U W E : Type*}

/-- The average payoff lies in the convex hull of the payoffs. -/
theorem average_mem_convexHull [AddCommGroup E] [Module ℝ E] (G : VectorGame U W E) {n : ℕ}
    (hn : 0 < n) (h : Fin n → U × W) :
    G.average h ∈ convexHull ℝ (Set.range fun s : U × W => G.payoff s.1 s.2) := by
  rw [average, Finset.smul_sum]
  refine (convex_convexHull ℝ _).sum_mem (fun _ _ => by positivity) ?_ fun i _ =>
    subset_convexHull ℝ _ ⟨h i, rfl⟩
  simp [hn.ne']

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] (G : VectorGame U W E) {S : Set E}

variable (S) in
/-- Let `x` be a point outside `S` in the convex hull of the payoffs. Then `S` has a point `y`
closest to `x`, and the first player has a mixture whose expected payoff lies in the half-space
beyond the hyperplane through `y` orthogonal to `y - x`, for every action of the opponent.

The textbook also asks that `S` is closed. This is not needed for approachability.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 14.12. -/
@[expose]
def IsBSet : Prop :=
  ∀ x ∈ convexHull ℝ (Set.range fun s : U × W => G.payoff s.1 s.2), x ∉ S →
    ∃ y ∈ S, (∀ z ∈ S, ‖x - y‖ ≤ ‖x - z‖) ∧
      ∃ p : MixedStrategy U, ∀ w, 0 ≤ p.iConvexComb fun u => ⟪y - x, G.payoff u w - y⟫

variable {G} [Nonempty U] [Nonempty W]

/-- A B-set is nonempty, because it has a point closest to a payoff. -/
theorem IsBSet.nonempty (h : G.IsBSet S) : S.Nonempty := by
  let s : U × W := Classical.arbitrary _
  by_cases hs : G.payoff s.1 s.2 ∈ S
  · exact ⟨_, hs⟩
  · obtain ⟨y, hy, -⟩ := h _ (subset_convexHull ℝ _ ⟨s, rfl⟩) hs
    exact ⟨y, hy⟩

variable [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
  [MeasurableSingletonClass U] [MeasurableSingletonClass W]

omit [Nonempty W] in
/-- Let `z` be a point of a B-set within `M` of every payoff. Then the first player has a strategy
that keeps the expected squared distance of the average payoff from the B-set below `9 M² / n` after
`n` stages, against every opponent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Lemma 14.15. There, `M` bounds the
norms of the payoffs and of the points of the target, and the constant is `4`. -/
theorem IsBSet.exists_forall_integral_sq_infDist_le (h : G.IsBSet S) {z : E} (hz : z ∈ S) {M : ℝ}
    (hM : ∀ u w, ‖G.payoff u w - z‖ ≤ M) :
    ∃ σ : Strategy U W U, ∀ (τ : Strategy U W W) (n : ℕ), 0 < n →
      ∫ x, Metric.infDist (G.average (Trajectory.past n x)) S ^ 2 ∂pathLaw σ τ ≤
        (3 * M) ^ 2 / n := by
  have key (a : E) : ∃ y ∈ S, ∃ p : MixedStrategy U,
      a ∈ convexHull ℝ (Set.range fun s : U × W => G.payoff s.1 s.2) →
        ‖a - y‖ = Metric.infDist a S ∧
          ∀ w, p.iConvexComb (fun u => ⟪a - y, G.payoff u w - y⟫) ≤ 0 := by
    by_cases ha : a ∈ convexHull ℝ (Set.range fun s : U × W => G.payoff s.1 s.2)
    · by_cases haS : a ∈ S
      · refine ⟨a, haS, .single (Classical.arbitrary U), fun _ => ⟨?_, fun w => ?_⟩⟩
        · rw [sub_self, norm_zero, Metric.infDist_zero_of_mem haS]
        · simp
      · obtain ⟨y, hy, hmin, p, hp⟩ := h a ha haS
        refine ⟨y, hy, p, fun _ => ⟨le_antisymm ?_ ?_, fun w => ?_⟩⟩
        · rw [Metric.le_infDist ⟨y, hy⟩]
          intro c hc
          rw [dist_eq_norm]
          exact hmin c hc
        · rw [← dist_eq_norm]
          exact Metric.infDist_le_dist_of_mem hy
        · have h₁ : (fun u => ⟪a - y, G.payoff u w - y⟫) =
              fun u => -1 * ⟪y - a, G.payoff u w - y⟫ := by
            funext u
            rw [← neg_sub y a, inner_neg_left, neg_one_mul]
          rw [h₁, iConvexComb_const_mul]
          linarith [hp w]
    · exact ⟨z, hz, .single (Classical.arbitrary U), fun h => absurd h ha⟩
  choose y hyS p hp using key
  have hav {n : ℕ} (hn : 0 < n) (h : Fin n → U × W) := hp _ (G.average_mem_convexHull hn h)
  have hdist {a : E} (ha : ‖a - z‖ ≤ M) : Metric.infDist a S ≤ M :=
    (Metric.infDist_le_dist_of_mem hz).trans ((dist_eq_norm _ _).trans_le ha)
  refine ⟨fun _ h => p (G.average h), fun τ n hn => integral_sq_infDist_le_of_closest
    (y := fun _ h => y (G.average h)) (fun _ _ _ => hyS _)
    (fun _ h hn => (hav hn h).1) (fun n h u w hn => ?_) (fun _ h w hn => (hav hn h).2 w) τ hn⟩
  · -- From the payoff to `z`, to the average, and to the closest point.
    have h₁ := norm_average_sub_le hM hn h
    have h₂ : ‖G.average h - y (G.average h)‖ ≤ M := (hav hn h).1.trans_le (hdist h₁)
    calc ‖G.payoff u w - y (G.average h)‖
        = ‖(G.payoff u w - z) - (G.average h - z) + (G.average h - y (G.average h))‖ := by
          congr 1
          abel
      _ ≤ ‖G.payoff u w - z‖ + ‖G.average h - z‖ + ‖G.average h - y (G.average h)‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ 3 * M := by linarith [hM u w]

/-- **Blackwell's theorem.** Every B-set is approachable. It need not be convex, bounded or closed.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 14.14. -/
theorem IsBSet.isApproachable (h : G.IsBSet S) : G.IsApproachable S := by
  obtain ⟨z, hz⟩ := h.nonempty
  obtain ⟨M, hM⟩ := (Set.finite_range fun s : U × W => ‖G.payoff s.1 s.2 - z‖).bddAbove
  obtain ⟨σ, hσ⟩ := h.exists_forall_integral_sq_infDist_le hz fun u w => hM ⟨(u, w), rfl⟩
  exact ⟨σ, approaches_of_integral_sq_infDist_le hσ⟩

omit [MeasurableSpace U] [MeasurableSpace W] [MeasurableSingletonClass U]
  [MeasurableSingletonClass W] in
/-- If every mixture of the opponent has a response in a complete convex target, then the target is
a B-set.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.16; compare Theorem
14.24, (a) implies (b). -/
theorem IsResponsive.isBSet (h : G.IsResponsive S) (hc : IsComplete S) (hv : Convex ℝ S) :
    G.IsBSet S := by
  obtain ⟨p₀, hp₀⟩ := h (.single (Classical.arbitrary W))
  have hne : S.Nonempty := ⟨_, hp₀⟩
  intro x _ _
  let y := metricProjection hne hc hv x
  refine ⟨y, y.2, fun z hz => ?_, ?_⟩
  · rw [norm_sub_metricProjection, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hz
  · obtain ⟨p, hp⟩ := h.exists_iConvexComb_le (innerₛₗ ℝ (x - y)) (c := ⟪x - y, (y : E)⟫)
      fun z hz => by
        have h₁ := metricProjection_inner_le_zero hne hc hv x z hz
        rw [inner_sub_right, sub_nonpos] at h₁
        exact h₁
    refine ⟨p, fun w => ?_⟩
    have h₁ : (fun u => ⟪(y : E) - x, G.payoff u w - y⟫) =
        fun u => -1 * ⟪x - y, G.payoff u w⟫ + ⟪x - y, (y : E)⟫ := by
      funext u
      rw [← neg_sub x (y : E), inner_neg_left, inner_sub_right]
      ring
    have h₂ : p.iConvexComb (fun u => ⟪x - y, G.payoff u w⟫) ≤ ⟪x - y, (y : E)⟫ := hp w
    rw [h₁, iConvexComb_add_const, iConvexComb_const_mul]
    linarith

/-- For nonempty complete convex targets, the B-sets are exactly the approachable sets.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 14.24, (b) if and only if
(c). -/
theorem isApproachable_iff_isBSet (hne : S.Nonempty) (hc : IsComplete S) (hv : Convex ℝ S) :
    G.IsApproachable S ↔ G.IsBSet S :=
  ⟨fun h => ((isApproachable_iff_isResponsive hne hc hv).mp h).isBSet hc hv,
    IsBSet.isApproachable⟩

end

end GameTheoryLib.VectorGame

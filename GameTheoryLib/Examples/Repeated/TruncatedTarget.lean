module

public import GameTheoryLib.Repeated.Approachability.BSet
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A B-set and its part in a ball

The first player chooses between the payoffs `(-4, 0)` and `(0, 4)`, and the opponent has no
influence. The set of the three points `(-3, 4)`, `(0, -1)` and `(-1, 3)` is a B-set. The ball of
radius `4` around `0` contains the payoffs. The part of the set in this ball is not a B-set,
although it is approachable. So a proof cannot assume that a B-set lies in such a ball.
-/

namespace GameTheoryLib.Examples.TruncatedTarget

@[expose] public section

open Convexity MathlibExtras VectorGame
open scoped RealInnerProductSpace

/-- The first player chooses the payoff. The opponent has one action. -/
noncomputable def game : VectorGame (Fin 2) Unit (EuclideanSpace ℝ (Fin 2)) where
  payoff u _ := if u = 0 then !₂[-4, 0] else !₂[0, 4]

/-- Three points of the plane. The first one has norm `5`. -/
def target : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[-3, 4], !₂[0, -1], !₂[-1, 3]}

private theorem inner_eq (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem norm_le_norm_iff {x y : EuclideanSpace ℝ (Fin 2)} :
    ‖x‖ ≤ ‖y‖ ↔ x 0 ^ 2 + x 1 ^ 2 ≤ y 0 ^ 2 + y 1 ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg y), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]

/-- The payoffs lie in the ball of radius `4` around `0`. -/
theorem norm_payoff_le (u : Fin 2) (w : Unit) : ‖game.payoff u w‖ ≤ 4 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
  fin_cases u <;> simp [game, Fin.sum_univ_two]

/-- The part of the target in the ball loses the point of norm `5`. -/
theorem target_inter_closedBall :
    target ∩ Metric.closedBall 0 4 = {!₂[0, -1], !₂[-1, 3]} := by
  have h₁ : (!₂[-3, 4] : EuclideanSpace ℝ (Fin 2)) ∉ Metric.closedBall 0 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [Fin.sum_univ_two]
  have h₂ : (!₂[0, -1] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [Fin.sum_univ_two]
  have h₃ : (!₂[-1, 3] : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 4 := by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  rw [target, Set.insert_inter_of_notMem h₁, Set.inter_eq_left]
  rintro x (rfl | rfl)
  · exact h₂
  · exact h₃

/-- The convex hull of the payoffs is the segment of the points `(t - 4, t)`. -/
theorem exists_eq_of_mem_convexHull {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ convexHull ℝ (Set.range fun s : Fin 2 × Unit => game.payoff s.1 s.2)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 4 ∧ x = !₂[t - 4, t] := by
  have h : (Set.range fun s : Fin 2 × Unit => game.payoff s.1 s.2) =
      {!₂[-4, 0], !₂[0, 4]} := by
    ext y
    simp [game, eq_comm]
  rw [h, convexHull_pair] at hx
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
  refine ⟨4 * b, by linarith, by linarith, ?_⟩
  ext i
  fin_cases i <;> simp <;> linarith

/-- The target is a B-set. -/
theorem isBSet_target : game.IsBSet target := by
  intro x hx _
  obtain ⟨t, h₀, h₄, rfl⟩ := exists_eq_of_mem_convexHull hx
  by_cases ht : t ≤ 1 / 2
  · refine ⟨!₂[-3, 4], by simp [target], ?_, .single 1, fun w => ?_⟩
    · rintro z (rfl | rfl | rfl) <;> rw [norm_le_norm_iff] <;> simp <;> nlinarith
    · simp [game, inner_eq]
      linarith
  · refine ⟨!₂[-1, 3], by simp [target], ?_, ?_⟩
    · rintro z (rfl | rfl | rfl) <;> rw [norm_le_norm_iff] <;> simp <;> nlinarith
    · rcases le_total t 3 with h₃ | h₃
      · refine ⟨.single 1, fun w => ?_⟩
        simp [game, inner_eq]
        linarith
      · refine ⟨.single 0, fun w => ?_⟩
        simp [game, inner_eq]
        linarith

/-- The part of the target in the ball is not a B-set. From the payoff `(-4, 0)`, the closest point
is `(0, -1)`, and both payoffs lie on the wrong side of its hyperplane. -/
theorem not_isBSet_inter_closedBall : ¬ game.IsBSet (target ∩ Metric.closedBall 0 4) := by
  rw [target_inter_closedBall]
  intro h
  have hx : (!₂[-4, 0] : EuclideanSpace ℝ (Fin 2)) ∉
      ({!₂[0, -1], !₂[-1, 3]} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rintro (h | h) <;> have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h <;>
      norm_num at this
  obtain ⟨y, hy, hmin, p, hp⟩ :=
    h _ (subset_convexHull ℝ _ ⟨(0, ()), by simp [game]⟩) hx
  rcases hy with rfl | rfl
  · have h₁ := hp ()
    have h₂ : p.weights 0 + p.weights 1 = 1 := by simp [← Fin.sum_univ_two]
    rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two] at h₁
    simp [game, inner_eq] at h₁
    linarith [p.weights_nonneg 0, p.weights_nonneg 1]
  · have h₁ := hmin !₂[0, -1] (by simp)
    rw [norm_le_norm_iff] at h₁
    norm_num at h₁

/-- The part of the target in the ball is approachable, so not every approachable set is a B-set.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.15, which has another
example of such a set. -/
theorem isApproachable_inter_closedBall :
    game.IsApproachable (target ∩ Metric.closedBall 0 4) := by
  rw [target_inter_closedBall]
  have h : game.IsResponsive {!₂[-1, 3]} := by
    intro q
    refine ⟨.duple 0 1 (s := 1 / 4) (t := 3 / 4) (by norm_num) (by norm_num) (by norm_num), ?_⟩
    have hq : q.weights () = 1 := by simp [← Fintype.sum_unique]
    ext i
    fin_cases i <;>
      simp [expectedPayoff_eq_sum, game, Fin.sum_univ_two, StdSimplex.duple, hq]
  exact ((isApproachable_iff_isResponsive (Set.singleton_nonempty _) isCompact_singleton.isComplete
    (convex_singleton _)).mpr h).mono
    (Set.singleton_nonempty _) (by simp)

end

end GameTheoryLib.Examples.TruncatedTarget

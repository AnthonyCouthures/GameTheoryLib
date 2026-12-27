module

public import GameTheoryLib.Repeated.Approachability.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Targets in the plane

If both players choose the same action, the coordinate of this action increases by one.
Otherwise nothing happens. The first player wants the two coordinates of the average payoff to
add up to at least `c`. This target is approachable exactly when `c ≤ 1 / 2`.

The payoffs are those of Figure 14.13 in Maschler, Solan & Zamir, *Game Theory* (2nd ed.).
-/

namespace GameTheoryLib.Examples.PlanarTargets

@[expose] public section

open Convexity VectorGame

/-- Equal actions yield the unit vector of the common action, and different actions yield zero. -/
noncomputable def game : VectorGame (Fin 2) (Fin 2) (EuclideanSpace ℝ (Fin 2)) where
  payoff u w := if u = w then EuclideanSpace.single u 1 else 0

/-- The vectors whose coordinates add up to at least `c`. -/
def target (c : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {x | c ≤ x 0 + x 1}

/-- The coordinates of the expected payoff add up to the probability of equal actions. -/
theorem expectedPayoff_add (p q : MixedStrategy (Fin 2)) :
    game.expectedPayoff p q 0 + game.expectedPayoff p q 1 =
      p.weights 0 * q.weights 0 + p.weights 1 * q.weights 1 := by
  simp [expectedPayoff_eq_sum, game, Fin.sum_univ_two]

/-- Every mixture of the opponent has a response in the target if and only if `c ≤ 1 / 2`. The
opponent prevents a larger sum by choosing both actions with the same probability. -/
theorem isResponsive_target_iff {c : ℝ} : game.IsResponsive (target c) ↔ c ≤ 1 / 2 := by
  have total (r : MixedStrategy (Fin 2)) : r.weights 0 + r.weights 1 = 1 := by
    simp [← Fin.sum_univ_two]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h (.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num))
    change c ≤ _ at hp
    rw [expectedPayoff_add] at hp
    simp [StdSimplex.duple] at hp
    linarith [total p]
  · intro hc q
    rcases le_total (q.weights 0) (q.weights 1) with h | h
    · refine ⟨.single 1, ?_⟩
      change c ≤ _
      rw [expectedPayoff_add]
      simp
      linarith [total q]
    · refine ⟨.single 0, ?_⟩
      change c ≤ _
      rw [expectedPayoff_add]
      simp
      linarith [total q]

/-- The target is approachable if and only if `c ≤ 1 / 2`. -/
theorem isApproachable_target_iff {c : ℝ} : game.IsApproachable (target c) ↔ c ≤ 1 / 2 := by
  have hc : IsClosed (target c) := isClosed_le continuous_const (by fun_prop)
  have hv : Convex ℝ (target c) := by
    intro x hx y hy a b ha hb hab
    change c ≤ a * x 0 + b * y 0 + (a * x 1 + b * y 1)
    have h₁ := mul_le_mul_of_nonneg_left (show c ≤ x 0 + x 1 from hx) ha
    have h₂ := mul_le_mul_of_nonneg_left (show c ≤ y 0 + y 1 from hy) hb
    have h₃ : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    linarith
  have hne : (target c).Nonempty := ⟨EuclideanSpace.single 0 c, by simp [target]⟩
  rw [isApproachable_iff_isResponsive hne hc.isComplete hv, isResponsive_target_iff]

end

end GameTheoryLib.Examples.PlanarTargets

import Lean4Games.Examples

open Lean4Games.Examples.MatchingPennies

example : (game ℕ).lowerValue < (game ℕ).upperValue := by
  rw [lowerValue_eq_zero, upperValue_eq_one]
  exact Nat.zero_lt_one

example : ¬ ∃ u w, (game ℕ).IsSaddlePoint u w :=
  no_pure_saddle ℕ

open Lean4Games

example (p q : MixedStrategy Bool) :
    (game ℝ).expectedCost p q = (game ℝ).expectedCost q p := by
  rw [expectedCost_eq_sum_mul, expectedCost_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

example (p q : MixedStrategy Bool) :
    (game ℝ).mixedExtension.cost .barycenter q = (game ℝ).mixedExtension.cost p .barycenter :=
  (expectedCost_uniform_left q).trans (expectedCost_uniform_right p).symm

example {p q : MixedStrategy Bool} (h : (game ℝ).mixedExtension.IsSaddlePoint p q) :
    (game ℝ).expectedCost p q = 1 / 2 :=
  (h.cost_eq uniform_saddle).trans (expectedCost_uniform_left .barycenter)

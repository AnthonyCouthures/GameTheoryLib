import Lean4Games.Examples

open Lean4Games.Examples.MatchingPennies

example : (game ℕ).lowerValue < (game ℕ).upperValue := by
  rw [lowerValue_eq_zero, upperValue_eq_one]
  exact Nat.zero_lt_one

example : ¬ ∃ u w, (game ℕ).IsSaddlePoint u w :=
  no_pure_saddle ℕ

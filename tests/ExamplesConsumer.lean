import GameTheoryLib
import GameTheoryLib.Examples

open GameTheoryLib.Examples.MatchingPennies

-- Quickstart smoke test for the `GameTheoryLib.Examples` umbrella.
-- Per-pillar worked-example suites live under `tests/Examples/`.

example : (game ℕ).lowerValue < (game ℕ).upperValue := by
  rw [lowerValue_eq_zero, upperValue_eq_one]
  exact Nat.zero_lt_one

example : ¬ ∃ u w, (game ℕ).IsSaddlePoint u w :=
  no_pure_saddle ℕ

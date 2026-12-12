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

example :
    (game ℝ).lowerValue < (⨆ q, ⨅ p, (game ℝ).expectedCost p q) ∧
      (⨅ p, ⨆ q, (game ℝ).expectedCost p q) < (game ℝ).upperValue := by
  rw [lowerValue_eq_zero, upperValue_eq_one, mixed_maximin_eq_half, mixed_minimax_eq_half]
  norm_num

open Lean4Games.Examples Set

example : TwoRoute.network.rosenthalPotential (fun i => i) -
    TwoRoute.network.rosenthalPotential (fun _ => false) = 1 := by
  rw [TwoRoute.potential_eq, TwoRoute.potential_eq]
  decide

example : TwoRoute.network.rosenthalPotential (fun _ => false) <
    TwoRoute.network.rosenthalPotential (fun i => i) :=
  TwoRoute.isExactPotential.isOrdinalPotential.isGeneralizedOrdinalPotential
    TwoRoute.switch_improves

example : TwoRoute.game.IsNashEquilibrium (fun i => !i) :=
  (TwoRoute.isNashEquilibrium_iff _).mpr (by decide)

example : ¬ TwoRoute.game.IsNashEquilibrium (fun _ => true) := by
  rw [TwoRoute.isNashEquilibrium_iff]
  decide

-- Unique equilibrium does not imply the existence of an improvement potential.
example : (∃! σ, MatchingPenniesExit.game.IsNashEquilibrium σ) ∧
    ¬ MatchingPenniesExit.game.IsOrdinalPotentialGame ℝ :=
  ⟨MatchingPenniesExit.unique_nash, MatchingPenniesExit.not_isOrdinalPotentialGame ℝ⟩

example (Φ : MatchingPenniesExit.game.Profile → ℤ) :
    ¬ MatchingPenniesExit.game.IsGeneralizedOrdinalPotential Φ :=
  fun h => MatchingPenniesExit.no_generalizedOrdinalPotential ℤ ⟨Φ, h⟩

example : IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1) (QuadraticMinimax.game 1).cost 0 0 :=
  (QuadraticMinimax.zero_saddle_iff zero_le_one).mpr le_rfl

example : ¬ ∃ u ∈ Icc (-1 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
    IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1) (QuadraticMinimax.game (1 / 2)).cost u w := by
  rw [QuadraticMinimax.exists_saddle_iff]
  norm_num

module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Data.Fintype.Fin

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Choosing the largest number

Two players choose a natural number, which can be zero here. The player with the smaller number pays
one unit to the other. Mixed strategies have finite support here. Whatever mixed strategy the
opponent uses, a player can choose a larger number than all numbers that the opponent uses. So in an
equilibrium, both players would have to win one unit, but their payoffs sum to zero.

So Nash's theorem (`StrategicGame.exists_isNashEquilibrium_mixedExtension`) needs finitely many
actions.
-/

namespace GameTheoryLib.Examples.LargestNumber

@[expose] public section

open Convexity StrategicGame

/-- The payoff of a player who chooses `m` against an opponent who chooses `n`. -/
noncomputable def gain (m n : ℕ) : ℝ := if n < m then 1 else if m < n then -1 else 0

/-- What one player gains, the other loses. -/
theorem gain_add_gain (m n : ℕ) : gain m n + gain n m = 0 := by
  unfold gain
  rcases lt_trichotomy m n with h | rfl | h
  · simp [h, h.not_gt]
  · simp
  · simp [h, h.not_gt]

/-- The player with the larger number wins one unit from the other. -/
noncomputable def game : StrategicGame (Fin 2) ℝ where
  strategy _ := ℕ
  payoff n i := gain (n i) (n (1 - i))

/-- Against every mixed strategy with finite support, some number wins for sure. -/
theorem exists_expectedPayoff_eq_one (μ : game.mixedExtension.Profile) (i : Fin 2) :
    ∃ n : ℕ, game.expectedPayoff (deviate μ i (.single n)) i = 1 := by
  let q : MixedStrategy ℕ := μ (1 - i)
  obtain ⟨n, hn⟩ := q.weights.support.bddAbove
  refine ⟨n + 1, ?_⟩
  let ν : game.mixedExtension.Profile := deviate μ i (.single (n + 1))
  have hi : 1 - i ≠ i := by fin_cases i <;> decide
  have htotal : ∑ a ∈ Fintype.piFinset fun j => (ν j).weights.support,
      ∏ j, (ν j).weights (a j) = 1 := by
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_eq_one fun j _ => (ν j).total
  refine (Finset.sum_congr rfl fun a ha => ?_).trans htotal
  have h₁ : a i = n + 1 := by
    have h := Fintype.mem_piFinset.mp ha i
    rw [deviate_self] at h
    have hs := (StdSimplex.support_weights_eq_singleton
      (w := StdSimplex.single (R := ℝ) (n + 1))).mpr rfl
    exact Finset.mem_singleton.mp (hs ▸ h)
  have h₂ := Fintype.mem_piFinset.mp ha (1 - i)
  rw [deviate_of_ne _ _ hi] at h₂
  have h₃ : game.payoff a i = 1 := by
    change gain (a i) (a (1 - i)) = 1
    rw [h₁]
    exact ite_eq_left (Nat.lt_succ_of_le (hn h₂))
  rw [h₃, mul_one]

/-- The payoffs of the two players sum to zero. -/
theorem expectedPayoff_add_expectedPayoff (μ : game.mixedExtension.Profile) :
    game.expectedPayoff μ 0 + game.expectedPayoff μ 1 = 0 := by
  rw [expectedPayoff, expectedPayoff, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← mul_add]
  exact mul_eq_zero_of_right _ (gain_add_gain (a 0) (a 1))

/-- No profile of mixed strategies with finite support is a Nash equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Example 5.12, where mixed
strategies can have infinite support and the result is that the game has no value. -/
theorem not_isNashEquilibrium_mixedExtension (μ : game.mixedExtension.Profile) :
    ¬ game.mixedExtension.IsNashEquilibrium μ := by
  intro h
  obtain ⟨m, hm⟩ := exists_expectedPayoff_eq_one μ 0
  obtain ⟨n, hn⟩ := exists_expectedPayoff_eq_one μ 1
  have h₀ := h 0 (.single m)
  have h₁ := h 1 (.single n)
  rw [mixedExtension_payoff, mixedExtension_payoff] at h₀ h₁
  linarith [expectedPayoff_add_expectedPayoff μ]

end

end GameTheoryLib.Examples.LargestNumber

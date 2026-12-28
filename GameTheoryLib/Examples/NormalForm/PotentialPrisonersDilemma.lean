module

public import GameTheoryLib.Examples.NormalForm.MatchingPennies
public import GameTheoryLib.NormalForm.Potential.Exact
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# The four-cycle test on two-by-two games

Two players each cooperate (`false`) or defect (`true`). Every symmetric game of
this form passes the four-cycle test, whatever its payoffs. When defecting pays
against either action, mutual defection is the only equilibrium. Matching
pennies fails the same test, so it has no exact potential.
-/

namespace GameTheoryLib.Examples.PotentialPrisonersDilemma

@[expose] public section

variable {U : Type*}

/-- A player's payoff from their own action `x` and the opponent's action `y`:
`r` for mutual cooperation, `p` for mutual defection, `t` for defecting alone and
`s` for cooperating alone. -/
def pairPayoff (t r p s : U) (x y : Bool) : U :=
  if x then (if y then p else t) else (if y then s else r)

/-- Both players read their payoffs from the same table. -/
def game (t r p s : U) : StrategicGame Bool U where
  strategy _ := Bool
  payoff σ i := if i then pairPayoff t r p s (σ true) (σ false)
    else pairPayoff t r p s (σ false) (σ true)

/-- The gain from defecting accumulates from zero at mutual cooperation. -/
def potential [AddCommGroup U] (t r p s : U) (σ : Bool → Bool) : U :=
  if σ false then (if σ true then (t - r) + (p - s) else t - r)
  else if σ true then t - r else 0

/-- The four-cycle test holds without any relation between the payoffs. -/
theorem isExactPotentialGame [AddCommGroup U] (t r p s : U) :
    (game t r p s).IsExactPotentialGame := by
  rw [StrategicGame.isExactPotentialGame_iff_four_cycle]
  intro σ i j hij a b
  change Bool → Bool at σ
  change Bool at a b
  cases i <;> cases j <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq] at hij <;>
    cases a <;> cases b <;> cases h₀ : σ false <;> cases h₁ : σ true <;>
    simp [game, pairPayoff, h₀, h₁] <;> abel

/-- An explicit exact potential for every symmetric two-by-two game. The reference
treats a prisoner's dilemma, where its potential differs from this one by a constant.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Example 2.11. -/
theorem isExactPotential [AddCommGroup U] (t r p s : U) :
    (game t r p s).IsExactPotential (potential t r p s) := by
  intro σ i a
  change Bool → Bool at σ
  change Bool at a
  cases i <;> cases a <;> cases h₀ : σ false <;> cases h₁ : σ true <;>
    simp [game, pairPayoff, potential, h₀, h₁]

/-- When defecting pays against either action, mutual defection is the only
pure Nash equilibrium. -/
theorem isNashEquilibrium_iff [LinearOrder U] {t r p s : U} (hr : r < t) (hs : s < p)
    (σ : Bool → Bool) :
    (game t r p s).IsNashEquilibrium σ ↔ σ = fun _ => true := by
  constructor
  · intro h
    have h₀ := h false true
    have h₁ := h true true
    funext i
    cases i <;> cases hf : σ false <;> cases ht : σ true <;>
      simp_all [game, pairPayoff, not_le_of_gt]
  · rintro rfl i a
    change Bool at a
    cases i <;> cases a <;> simp [game, pairPayoff, hs.le]

/-- In matching pennies, each mover gains at every step of the cycle that starts
at equal signs, so the four-cycle test rules out an exact potential. -/
theorem not_isExactPotentialGame_matchingPennies :
    ¬ (MatchingPennies.game ℝ).toStrategicGame.IsExactPotentialGame := by
  rw [StrategicGame.isExactPotentialGame_iff_four_cycle]
  intro h
  have hcycle := h ((MatchingPennies.game ℝ).toTwoPlayerGame.profile false false)
    .row .col (by decide) true true
  dsimp only [ZeroSumGame.toStrategicGame] at hcycle
  simp only [TwoPlayerGame.deviate_row, TwoPlayerGame.deviate_col] at hcycle
  simp only [TwoPlayerGame.toStrategicGame, ZeroSumGame.toTwoPlayerGame,
    TwoPlayerGame.profile_row, TwoPlayerGame.profile_col, MatchingPennies.game] at hcycle
  norm_num at hcycle

end

end GameTheoryLib.Examples.PotentialPrisonersDilemma

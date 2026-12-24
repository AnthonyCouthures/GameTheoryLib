module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.NormalForm.Potential.Weighted
public import Mathlib.Algebra.Module.NatInt

import GameTheoryLib.NormalForm.Potential.Exact
import Mathlib.Algebra.Order.Ring.Int

/-!
# A prisoner's dilemma on two payoff scales

Multiplying each player's payoffs by their own weight turns the exact potential of a
symmetric two-by-two game into a weighted potential. With different weights there may
be no exact potential any more.
-/

namespace GameTheoryLib.Examples.WeightedPrisonersDilemma

@[expose] public section

open PotentialPrisonersDilemma

variable {U : Type*} [AddCommGroup U]

/-- The symmetric two-by-two game with player `i`'s payoffs multiplied by `w i`. -/
def scaledGame (w : Bool → ℤ) (t r p s : U) : StrategicGame Bool U where
  strategy _ := Bool
  payoff σ i := w i • (game t r p s).payoff σ i

/-- The potential of the original game is a weighted potential after scaling.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Example 2.2. -/
theorem isWeightedPotential (w : Bool → ℤ) (t r p s : U) :
    (scaledGame w t r p s).IsWeightedPotential w (potential t r p s) := by
  intro σ i a
  have h := isExactPotential t r p s σ i a
  exact (smul_sub _ _ _).symm.trans (congrArg (w i • ·) h.symm)

/-- With weights two and three, this prisoner's dilemma has no exact potential. -/
theorem not_isExactPotentialGame :
    ¬ (scaledGame (fun i => if i then 3 else 2) (0 : ℤ) (-1) (-4) (-6)).IsExactPotentialGame := by
  intro h
  have hc := StrategicGame.isExactPotentialGame_iff_four_cycle.mp h
    (fun _ => false) false true (by decide) true true
  simp [scaledGame, game, pairPayoff] at hc

end

end GameTheoryLib.Examples.WeightedPrisonersDilemma

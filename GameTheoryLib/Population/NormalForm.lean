module

public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.Population.Defs

import GameTheoryLib.MathlibExtras.ProductLaw

/-!
# Random matching and symmetric two-player games

A Nash equilibrium of random matching in a population game corresponds to a
symmetric mixed-strategy Nash equilibrium of the underlying two-player game.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

namespace PopulationGame

/-- The state `x` is a Nash equilibrium of random matching if and only if the profile in which both
players use the mixed strategy `x` is a Nash equilibrium of the symmetric two-player game. -/
theorem isNashEquilibrium_matching_iff {A : Type*} {u : A → A → ℝ} {x : MixedStrategy A} :
    (matching u).IsNashEquilibrium x ↔
      (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.IsNashEquilibrium
        (fun | .row => x | .col => x) := by
  constructor
  · rintro h (_ | _) p
    · rw [StrategicGame.mixedExtension_payoff, StrategicGame.mixedExtension_payoff,
        TwoPlayerGame.expectedPayoff_eq_iConvexComb, TwoPlayerGame.expectedPayoff_eq_iConvexComb]
      exact h p
    · rw [StrategicGame.mixedExtension_payoff, StrategicGame.mixedExtension_payoff,
        TwoPlayerGame.expectedPayoff_eq_iConvexComb, TwoPlayerGame.expectedPayoff_eq_iConvexComb]
      exact (iConvexComb_comm x p fun a b => u b a).trans_le
        ((h p).trans_eq (iConvexComb_comm x x u))
  · intro h y
    have h₁ := h .row y
    rw [StrategicGame.mixedExtension_payoff, StrategicGame.mixedExtension_payoff,
      TwoPlayerGame.expectedPayoff_eq_iConvexComb,
      TwoPlayerGame.expectedPayoff_eq_iConvexComb] at h₁
    exact h₁

end PopulationGame

end

end GameTheoryLib

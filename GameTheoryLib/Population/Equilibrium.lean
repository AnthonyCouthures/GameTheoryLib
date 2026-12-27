module

public import GameTheoryLib.Population.Defs

import GameTheoryLib.MathlibExtras.SimplexProduct

/-!
# Existence of equilibria in population games

A population game with finitely many actions has a Nash equilibrium if payoffs are continuous in the
state. The game does not have to be contractive. `GameTheoryLib.Population.Contractive` proves the
contractive case without a fixed-point theorem.
-/

namespace GameTheoryLib.PopulationGame

public section

open MathlibExtras

/-- Every population game with finitely many actions and continuous payoffs has a Nash equilibrium.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.1. There, payoffs are continuous by definition, and the text suggests a proof with Kakutani's
theorem. -/
theorem exists_isNashEquilibrium {A : Type*} [Finite A] [Nonempty A] (G : PopulationGame A)
    (hG : ∀ a, Continuous fun x => G.payoff x a) : ∃ x, G.IsNashEquilibrium x := by
  obtain ⟨p, hp⟩ := exists_forall_iConvexComb_le (ι := Unit) (F := fun p _ => G.payoff (p ()))
    fun _ a => (hG a).comp (continuous_apply ())
  exact ⟨p (), hp ()⟩

end

end GameTheoryLib.PopulationGame

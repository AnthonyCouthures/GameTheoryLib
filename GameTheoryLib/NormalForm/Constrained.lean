module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Data.Set.CoeSort

/-!
# Constrained games

A constrained game specifies payoffs on ambient action spaces so that one
can differentiate them even where a constraint binds. Actual deviations
in the induced strategic game are always feasible.
-/

namespace GameTheoryLib

@[expose] public section

/-- A game with independent action constraints. The ambient spaces and the
feasible sets may differ between players. -/
structure ConstrainedGame (N : Type*) (E : N → Type*) (U : Type*) where
  /-- Feasible actions of each player. -/
  actions : ∀ i, Set (E i)
  /-- Payoffs on the ambient product of action spaces. -/
  payoff : (∀ i, E i) → N → U

namespace ConstrainedGame

variable {N U : Type*} {E : N → Type*} (G : ConstrainedGame N E U)

/-- Restrict each player's choices to the feasible actions. -/
def toStrategicGame : StrategicGame N U where
  strategy i := G.actions i
  payoff σ := G.payoff (fun i => (σ i).val)

/-- Player `i`'s payoff as a function of their action with all opponents fixed.
Uses `Function.update` directly on the ambient product `∀ i, E i` (rather than
`StrategicGame.deviate` on constrained profiles) so payoffs remain differentiable
across constraint boundaries. -/
def ownPayoff [DecidableEq N] (x : ∀ i, E i) (i : N) (a : E i) : U :=
  G.payoff (Function.update x i a) i

end ConstrainedGame

end

end GameTheoryLib

module

public import Lean4Games.Core.TwoPlayer
public import Mathlib.Data.Set.Defs

/-!
# Constrained games and pure commitments

A constrained game specifies payoffs on ambient action spaces so that one
can differentiate them even where a constraint binds. Actual deviations
in the induced strategic game are always feasible.

The row player commits first. The column player observes the row and maximizes
the column payoff. The tie rule compares row payoffs only among column best
responses. Both players choose pure actions.
-/

namespace Lean4Games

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

/-- Player `i`'s payoff as a function of their action with all opponents fixed. -/
def ownPayoff [DecidableEq N] (x : ∀ i, E i) (i : N) (a : E i) : U :=
  G.payoff (Function.update x i a) i

end ConstrainedGame

/-- How the follower resolves a tie between actions that maximize their own payoff. -/
inductive TieBreaking where
  /-- Choose a best response most favorable to the leader. -/
  | optimistic
  /-- Choose a best response least favorable to the leader. -/
  | pessimistic

namespace TwoPlayerGame

variable {A : Type u} {B : Type v} {U : Type w} [LE U] (G : TwoPlayerGame A B U)

/-- After observing row `a`, the follower cannot improve on column `b`.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Definition 3.26. -/
def IsFollowerBestResponse (a : A) (b : B) : Prop :=
  ∀ b', G.payoff₂ a b' ≤ G.payoff₂ a b

/-- A follower best response that realizes the chosen extreme of the leader's
payoff among all best responses to the same commitment. -/
def IsStackelbergResponse (rule : TieBreaking) (a : A) (b : B) : Prop :=
  G.IsFollowerBestResponse a b ∧
    match rule with
    | .optimistic => ∀ b', G.IsFollowerBestResponse a b' → G.payoff₁ a b' ≤ G.payoff₁ a b
    | .pessimistic => ∀ b', G.IsFollowerBestResponse a b' → G.payoff₁ a b ≤ G.payoff₁ a b'

/-- The follower obeys the rule at the chosen row. Each row has a response
under that same rule giving the leader at most the equilibrium payoff.
For the pessimistic rule this realizes the leader's guaranteed payoff.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Definitions 3.27–3.28. -/
def IsStackelbergEquilibrium (rule : TieBreaking) (a : A) (b : B) : Prop :=
  G.IsStackelbergResponse rule a b ∧
    ∀ a', ∃ b', G.IsStackelbergResponse rule a' b' ∧ G.payoff₁ a' b' ≤ G.payoff₁ a b

end TwoPlayerGame

end

end Lean4Games

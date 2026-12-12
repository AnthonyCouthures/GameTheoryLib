module

public import Lean4Games.Core.TwoPlayer

/-!
# Pure commitments and follower responses

The row player commits first. The column player observes the row and maximizes
the column payoff. The tie rule compares row payoffs only among column best
responses. Both players choose pure actions.
-/

namespace Lean4Games

@[expose] public section

/-- How the follower resolves a tie between actions that maximize their own payoff. -/
inductive TieBreaking where
  /-- Choose a best response most favorable to the leader. -/
  | optimistic
  /-- Choose a best response least favorable to the leader. -/
  | pessimistic

namespace TwoPlayerGame

variable {A B : Type u} {U : Type v} [LE U] (G : TwoPlayerGame A B U)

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

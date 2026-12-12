module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Defs.LinearOrder

/-!
# Strategic games in pure actions

Players share a payoff scale, but each player can have a different type of
actions. The game itself needs no order or finiteness assumptions.
-/

@[expose] public section

namespace Lean4Games

/-- A game with players `N` and payoffs in `U`. The payoff at a profile is
a function assigning one value to each player. -/
structure StrategicGame (N : Type*) (U : Type*) where
  strategy : N → Type*
  payoff : (∀ i, strategy i) → N → U

variable {N U : Type*}

namespace StrategicGame

/-- A profile selects an action of the appropriate type for each player. -/
abbrev Profile (G : StrategicGame N U) := ∀ i, G.strategy i

/-- Replace player `i`'s action by `a`, keeping every other coordinate fixed. -/
abbrev deviate {G : StrategicGame N U} [DecidableEq N]
    (σ : G.Profile) (i : N) (a : G.strategy i) : G.Profile :=
  Function.update σ i a

end StrategicGame

/-- Every player's current action does at least as well as each unilateral
alternative. This also makes sense for a preorder on payoffs. -/
def IsNashEquilibrium [DecidableEq N] [Preorder U] (G : StrategicGame N U)
    (σ : G.Profile) : Prop :=
  ∀ i (a : G.strategy i), G.payoff (StrategicGame.deviate σ i a) i ≤ G.payoff σ i

end Lean4Games

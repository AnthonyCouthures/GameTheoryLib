module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Order.Defs.LinearOrder

/-!
# Strategic games

Players share a payoff scale `U`, while each player `i : N` can have their own
action type `strategy i` (finite or infinite, discrete or continuous).
Order and finiteness assumptions are introduced only by the theorems that need them.
-/

@[expose] public section

namespace Lean4Games

/-- A strategic (normal-form) game with player type `N` and payoff type `U`.
Each player `i` chooses an action from `strategy i`, and `payoff` evaluates
each player's utility at a full profile. -/
structure StrategicGame (N : Type*) (U : Type*) where
  /-- Available actions for each player. -/
  strategy : N → Type*
  /-- Payoff assigned to each player at a strategy profile. -/
  payoff : (∀ i, strategy i) → N → U

variable {N U : Type*}

namespace StrategicGame

/-- A strategy profile selects one action for each player. -/
abbrev Profile (G : StrategicGame N U) := ∀ i, G.strategy i

/-- Replace player `i`'s action in profile `σ` by `a`, keeping every other
player's action unchanged. -/
abbrev deviate {G : StrategicGame N U} [DecidableEq N]
    (σ : G.Profile) (i : N) (a : G.strategy i) : G.Profile :=
  Function.update σ i a

@[simp]
theorem deviate_self {G : StrategicGame N U} [DecidableEq N]
    (σ : G.Profile) (i : N) (a : G.strategy i) :
    deviate σ i a i = a :=
  Function.update_self i a σ

@[simp]
theorem deviate_of_ne {G : StrategicGame N U} [DecidableEq N]
    (σ : G.Profile) {i j : N} (a : G.strategy i) (h : j ≠ i) :
    deviate σ i a j = σ j :=
  Function.update_of_ne h a σ

@[simp]
theorem deviate_eq_self {G : StrategicGame N U} [DecidableEq N]
    (σ : G.Profile) (i : N) :
    deviate σ i (σ i) = σ :=
  Function.update_eq_self i σ

/-- Action `a` is a best response for player `i` at profile `σ` if no
unilateral deviation gives player `i` a higher payoff. -/
def IsBestResponse [DecidableEq N] [Preorder U] (G : StrategicGame N U)
    (σ : G.Profile) (i : N) (a : G.strategy i) : Prop :=
  ∀ b : G.strategy i, G.payoff (deviate σ i b) i ≤ G.payoff (deviate σ i a) i

/-- A profile is a pure Nash equilibrium if every player's current action does
at least as well as every unilateral deviation. Valid for any preorder on payoffs. -/
def IsNashEquilibrium [DecidableEq N] [Preorder U] (G : StrategicGame N U)
    (σ : G.Profile) : Prop :=
  ∀ i (a : G.strategy i), G.payoff (deviate σ i a) i ≤ G.payoff σ i

/-- A profile is a strict pure Nash equilibrium if every non-trivial unilateral
deviation strictly lowers the deviating player's payoff. -/
def IsStrictNashEquilibrium [DecidableEq N] [Preorder U] (G : StrategicGame N U)
    (σ : G.Profile) : Prop :=
  ∀ i (a : G.strategy i), a ≠ σ i → G.payoff (deviate σ i a) i < G.payoff σ i

/-- A profile is a pure Nash equilibrium if and only if every player is already
playing a best response to it. -/
theorem isNashEquilibrium_iff_isBestResponse [DecidableEq N] [Preorder U]
    {G : StrategicGame N U} {σ : G.Profile} :
    G.IsNashEquilibrium σ ↔ ∀ i, G.IsBestResponse σ i (σ i) := by
  simp only [IsNashEquilibrium, IsBestResponse, deviate_eq_self]

/-- Every strict pure Nash equilibrium is a pure Nash equilibrium. -/
theorem IsStrictNashEquilibrium.isNashEquilibrium [DecidableEq N] [Preorder U]
    {G : StrategicGame N U} {σ : G.Profile}
    (h : G.IsStrictNashEquilibrium σ) : G.IsNashEquilibrium σ := by
  intro i a
  by_cases ha : a = σ i
  · subst ha
    simp only [deviate_eq_self, le_refl]
  · exact le_of_lt (h i a ha)

end StrategicGame

end Lean4Games

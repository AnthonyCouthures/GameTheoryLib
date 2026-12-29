module

public import GameTheoryLib.MathlibExtras.DiscountedStream
public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Pure discounted repeated games with perfect monitoring

Players choose simultaneously and then observe the entire action profile.
They maximize normalized discounted payoffs. The definitions allow arbitrary
action types. Results about the infinite sum will assume bounded stage payoffs.
-/

namespace GameTheoryLib

@[expose] public section

universe u v

/-- An infinitely repeated strategic game with a common discount factor.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.1.3. -/
structure RepeatedGame (N : Type u) where
  /-- The same game is played at every date. -/
  stage : StrategicGame.{u, 0, v} N ℝ
  /-- Relative weight of tomorrow's payoff. -/
  discount : ℝ
  /-- Delaying a payoff preserves weak preferences. -/
  discount_nonneg : 0 ≤ discount
  /-- The weights decay geometrically. -/
  discount_lt_one : discount < 1

namespace StrategicGame

variable {N : Type*} (S : StrategicGame N ℝ)

/-- Repeat the given stage game at any admissible common discount. -/
abbrev repeated (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1) : RepeatedGame N :=
  ⟨S, δ, h₀, h₁⟩

/-- A player-specific absolute bound independent of the action profile. -/
def BoundedPayoff (i : N) : Prop :=
  ∃ M : ℝ, ∀ a, |S.payoff a i| ≤ M

end StrategicGame

namespace RepeatedGame

variable {N : Type*} (G : RepeatedGame N)

/-- The first `t` realized action profiles in chronological order. -/
abbrev History (t : ℕ) := Fin t → G.stage.Profile

/-- A pure strategy prescribes an action after every public history. -/
abbrev Strategy (i : N) := (t : ℕ) → G.History t → G.stage.strategy i

/-- One complete pure strategy for each player. -/
abbrev Profile := ∀ i, G.Strategy i

/-- Simultaneous actions prescribed after `h`. -/
def action (σ : G.Profile) {t : ℕ} (h : G.History t) : G.stage.Profile :=
  fun i => σ i t h

/-- Restart the clock after `h`, retaining the observed prefix in every strategy. -/
def continuation (σ : G.Profile) {t : ℕ} (h : G.History t) : G.Profile :=
  fun i n k => σ i (t + n) (Fin.append h k)

/-- The continuation after observing just the first action profile `a`. -/
def after (σ : G.Profile) (a : G.stage.Profile) : G.Profile :=
  fun i n h => σ i (n + 1) (Fin.cons a h)

/-- The history realized by following `σ` for `t` periods. -/
def playHistory (σ : G.Profile) : (t : ℕ) → G.History t
  | 0 => Fin.elim0
  | t + 1 => Fin.snoc (playHistory σ t) (G.action σ (playHistory σ t))

/-- The infinite sequence of realized stage profiles, starting at date zero. -/
def outcome (σ : G.Profile) (t : ℕ) : G.stage.Profile :=
  G.action σ (G.playHistory σ t)

/-- Player `i` has a uniform absolute bound over all stage profiles. -/
def BoundedPayoff (i : N) : Prop := G.stage.BoundedPayoff i

/-- Evaluate a path at an individual player's discount factor.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (2.1.2). -/
noncomputable def pathPayoff (δ : ℝ) (x : ℕ → G.stage.Profile) (i : N) : ℝ :=
  MathlibExtras.discountedAverage δ fun t => G.stage.payoff (x t) i

/-- Normalized payoff from pure play at a specified discount factor. -/
noncomputable def payoffAt (δ : ℝ) (σ : G.Profile) (i : N) : ℝ :=
  G.pathPayoff δ (G.outcome σ) i

/-- Strategic form with complete plans as actions and the common discount factor.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 13.22. -/
noncomputable def toStrategicGame : StrategicGame N ℝ where
  strategy := G.Strategy
  payoff := G.payoffAt G.discount

variable [DecidableEq N]

/-- No player gains by replacing their entire plan.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 2.1.2. -/
def IsNashEquilibrium (σ : G.Profile) : Prop :=
  G.toStrategicGame.IsNashEquilibrium σ

/-- Every continuation is a Nash equilibrium, even after histories off the path.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 2.1.3. -/
def IsSubgamePerfect (σ : G.Profile) : Prop :=
  ∀ (t : ℕ) (h : G.History t), G.IsNashEquilibrium (G.continuation σ h)

/-- Player `i` cannot gain by changing strategy in any subgame, evaluated at `δ`. -/
def IsOptimalAt (δ : ℝ) (σ : G.Profile) (i : N) : Prop :=
  ∀ (t : ℕ) (h : G.History t) (τ : G.Strategy i),
    G.payoffAt δ (Function.update (G.continuation σ h) i τ) i ≤
      G.payoffAt δ (G.continuation σ h) i

end RepeatedGame

end

end GameTheoryLib

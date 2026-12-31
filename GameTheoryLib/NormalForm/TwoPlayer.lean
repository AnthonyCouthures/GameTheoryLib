module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Defs

/-!
# Two-player and zero-sum games

Convenience representations for two-player games (`TwoPlayerGame`) and
cost-form zero-sum games (`ZeroSumGame`), with direct bridges into
`StrategicGame`. Action types may be finite or continuous (such as subsets
of Euclidean spaces or probability simplices).
-/

namespace GameTheoryLib

@[expose] public section

universe u v w

/-- The two player indices for a two-player game. -/
inductive TwoPlayer where
  | row
  | col
  deriving DecidableEq

instance : Fintype TwoPlayer where
  elems := {.row, .col}
  complete i := by cases i <;> simp

/-- A two-player strategic game with action types `A` and `B` and payoff scale `U`. -/
structure TwoPlayerGame (A : Type u) (B : Type v) (U : Type w) where
  /-- Payoff of the row player (player 1). -/
  payoff₁ : A → B → U
  /-- Payoff of the column player (player 2). -/
  payoff₂ : A → B → U

namespace TwoPlayerGame

/-- Two two-player games are equal if both players' payoff functions agree. -/
@[ext (iff := false)]
theorem ext {A : Type u} {B : Type v} {U : Type w} {G₁ G₂ : TwoPlayerGame A B U}
    (h₁ : G₁.payoff₁ = G₂.payoff₁) (h₂ : G₁.payoff₂ = G₂.payoff₂) : G₁ = G₂ := by
  cases G₁; cases G₂; cases h₁; cases h₂; rfl

variable {A B : Type u} {U : Type w}

/-- Action type indexed by `TwoPlayer`. Requires `A` and `B` to inhabit the same
universe `Type u` so `StrategicGame.strategy` needs no `ULift` wrapper; lift one
action type explicitly if bridging across distinct universes. -/
def action (A B : Type u) : TwoPlayer → Type u
  | .row => A
  | .col => B

/-- View a two-player game as a general `StrategicGame`. Requires `A` and `B` to
inhabit the same universe `Type u` so profiles need no `ULift` boilerplate; lift
one action type explicitly if bridging across distinct universes. -/
def toStrategicGame (G : TwoPlayerGame A B U) : StrategicGame TwoPlayer U where
  strategy := action A B
  payoff σ i := match i with
    | .row => G.payoff₁ (σ .row) (σ .col)
    | .col => G.payoff₂ (σ .row) (σ .col)

/-- Construct a strategy profile in `G.toStrategicGame` from a pair of actions. -/
def profile (G : TwoPlayerGame A B U) (a : A) (b : B) : G.toStrategicGame.Profile
  | .row => a
  | .col => b

@[simp]
theorem profile_row (G : TwoPlayerGame A B U) (a : A) (b : B) :
    G.profile a b .row = a := rfl

@[simp]
theorem profile_col (G : TwoPlayerGame A B U) (a : A) (b : B) :
    G.profile a b .col = b := rfl

@[simp]
theorem deviate_row (G : TwoPlayerGame A B U) (a a' : A) (b : B) :
    StrategicGame.deviate (G.profile a b) .row a' = G.profile a' b := by
  funext i
  cases i <;> rfl

@[simp]
theorem deviate_col (G : TwoPlayerGame A B U) (a : A) (b b' : B) :
    StrategicGame.deviate (G.profile a b) .col b' = G.profile a b' := by
  funext i
  cases i <;> rfl

/-- Pure Nash equilibrium in a two-player game reduces to two non-dependent
best-response inequalities. -/
theorem isNashEquilibrium_iff [LE U] (G : TwoPlayerGame A B U) (a : A) (b : B) :
    G.toStrategicGame.IsNashEquilibrium (G.profile a b) ↔
      (∀ a' : A, G.payoff₁ a' b ≤ G.payoff₁ a b) ∧
      (∀ b' : B, G.payoff₂ a b' ≤ G.payoff₂ a b) := by
  constructor
  · intro h
    refine ⟨fun a' => ?_, fun b' => ?_⟩
    · have hrow := h .row a'
      rw [deviate_row] at hrow
      exact hrow
    · have hcol := h .col b'
      rw [deviate_col] at hcol
      exact hcol
  · rintro ⟨h₁, h₂⟩ i
    cases i with
    | row =>
      intro a'
      change A at a'
      rw [deviate_row]
      exact h₁ a'
    | col =>
      intro b'
      change B at b'
      rw [deviate_col]
      exact h₂ b'

end TwoPlayerGame

/-- A two-player zero-sum game in cost form: the minimizer (for example, a
controller) chooses `u : U` to minimize `cost u w`, while the maximizer (for
example, a disturbance or adversary) chooses `w : W` to maximize `cost u w`. -/
structure ZeroSumGame (U : Type u) (W : Type v) (C : Type w) where
  /-- Cost incurred by the minimizer and gained by the maximizer. -/
  cost : U → W → C

namespace ZeroSumGame

section General

variable {U : Type u} {W : Type v} {C : Type w}

/-- Two zero-sum games are equal if their cost functions agree. -/
@[ext (iff := false)]
theorem ext {G₁ G₂ : ZeroSumGame U W C} (h : G₁.cost = G₂.cost) : G₁ = G₂ := by
  cases G₁; cases G₂; cases h; rfl

/-- A pair `(u, w)` is a saddle point when neither the minimizer can reduce
the cost unilaterally nor the maximizer can increase it unilaterally. -/
def IsSaddlePoint [LE C] (G : ZeroSumGame U W C) (u : U) (w : W) : Prop :=
  ∀ u' : U, ∀ w' : W, G.cost u w' ≤ G.cost u' w

/-- Equivalent unilateral-deviation characterization of a saddle point. -/
theorem isSaddlePoint_iff [Preorder C] (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔
      (∀ u' : U, G.cost u w ≤ G.cost u' w) ∧
      (∀ w' : W, G.cost u w' ≤ G.cost u w) := by
  constructor
  · intro h
    exact ⟨fun u' => h u' w, fun w' => h u w'⟩
  · rintro ⟨hmin, hmax⟩ u' w'
    exact le_trans (hmax w') (hmin u')

/-- View a cost-form zero-sum game as a two-player payoff game where the
minimizer maximizes `-cost` and the maximizer maximizes `cost`. -/
def toTwoPlayerGame [Neg C] (G : ZeroSumGame U W C) : TwoPlayerGame U W C where
  payoff₁ u w := -G.cost u w
  payoff₂ u w := G.cost u w

end General

section Strategic

variable {U W : Type u} {C : Type w}

/-- View a cost-form zero-sum game as a general `StrategicGame`. Requires `U`
and `W` to inhabit the same universe `Type u` so profiles need no `ULift`
boilerplate; lift one action type explicitly if bridging across distinct
universes. -/
def toStrategicGame [Neg C] (G : ZeroSumGame U W C) : StrategicGame TwoPlayer C :=
  G.toTwoPlayerGame.toStrategicGame

/-- Saddle points of a zero-sum game coincide with pure Nash equilibria of
the induced two-player payoff game. -/
theorem isSaddlePoint_iff_isNashEquilibrium [AddGroup C] [Preorder C]
    [AddLeftMono C] [AddRightMono C] (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔
      G.toStrategicGame.IsNashEquilibrium (G.toTwoPlayerGame.profile u w) := by
  dsimp only [toStrategicGame]
  rw [isSaddlePoint_iff, TwoPlayerGame.isNashEquilibrium_iff]
  simp [toTwoPlayerGame]

end Strategic

end ZeroSumGame

end

end GameTheoryLib

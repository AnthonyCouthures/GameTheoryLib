import GameTheoryLib.NormalForm
import Mathlib.Tactic.Linarith

/-!
# Tutorial 1: Define a custom game and verify Nash equilibria

Part A models a discrete two-player coordination game with a custom action type
and characterizes all pure Nash equilibria. Part B models a parametric Cournot
duopoly over `ℝ` and characterizes its unique pure Nash equilibrium for all
demand and cost parameters.
-/

open GameTheoryLib

namespace Formalize.CustomGameNash

-- ## Part A: Discrete game with named actions

/-- Each firm chooses whether to keep legacy tech or upgrade. -/
inductive Choice where
  | legacy
  | upgrade
  deriving DecidableEq

/-- Upgrading pays 4 when both firms switch, but 0 if the partner stays. -/
def adoption : TwoPlayerGame Choice Choice ℤ where
  payoff₁
    | .legacy,  .legacy  => 2
    | .legacy,  .upgrade => 0
    | .upgrade, .legacy  => 1
    | .upgrade, .upgrade => 4
  payoff₂
    | .legacy,  .legacy  => 2
    | .legacy,  .upgrade => 1
    | .upgrade, .legacy  => 0
    | .upgrade, .upgrade => 4

/-- Mutual upgrade is a pure Nash equilibrium. -/
theorem adoption_upgrade_nash :
    adoption.toStrategicGame.IsNashEquilibrium (adoption.profile .upgrade .upgrade) := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  exact ⟨fun a' => by cases a' <;> decide, fun b' => by cases b' <;> decide⟩

/-- The pure Nash equilibria are exactly the two coordinated profiles. -/
theorem adoption_nash_iff (a b : Choice) :
    adoption.toStrategicGame.IsNashEquilibrium (adoption.profile a b) ↔ a = b := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  cases a <;> cases b <;> simp only [reduceCtorEq, iff_true, iff_false]
  · exact ⟨fun x => by cases x <;> decide, fun y => by cases y <;> decide⟩
  · rintro ⟨h₁, -⟩; exact absurd (h₁ .upgrade) (by decide)
  · rintro ⟨-, h₂⟩; exact absurd (h₂ .upgrade) (by decide)
  · exact ⟨fun x => by cases x <;> decide, fun y => by cases y <;> decide⟩

-- ## Part B: Continuous parametric game on `ℝ` (unconstrained real outputs)

/-- Symmetric Cournot duopoly over unconstrained outputs `q₁, q₂ : ℝ`, with
inverse demand `a - (q₁ + q₂)` and unit cost `c`. Use `ConstrainedGame` when
nonnegativity or other per-player constraints are needed. -/
def cournot (a c : ℝ) : TwoPlayerGame ℝ ℝ ℝ where
  payoff₁ q₁ q₂ := (a - q₁ - q₂ - c) * q₁
  payoff₂ q₁ q₂ := (a - q₁ - q₂ - c) * q₂

/-- `((a - c) / 3, (a - c) / 3)` is the unique pure Nash equilibrium for all `a, c : ℝ`. -/
theorem cournot_nash_iff (a c q₁ q₂ : ℝ) :
    (cournot a c).toStrategicGame.IsNashEquilibrium ((cournot a c).profile q₁ q₂) ↔
      q₁ = (a - c) / 3 ∧ q₂ = (a - c) / 3 := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    have b₁ := h₁ ((a - c - q₂) / 2)
    have b₂ := h₂ ((a - c - q₁) / 2)
    dsimp [cournot] at b₁ b₂
    have eq₁ : q₁ = (a - c - q₂) / 2 := by nlinarith [sq_nonneg (q₁ - (a - c - q₂) / 2)]
    have eq₂ : q₂ = (a - c - q₁) / 2 := by nlinarith [sq_nonneg (q₂ - (a - c - q₁) / 2)]
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor <;> intro q <;> dsimp [cournot] <;> nlinarith [sq_nonneg (q - (a - c) / 3)]

end Formalize.CustomGameNash

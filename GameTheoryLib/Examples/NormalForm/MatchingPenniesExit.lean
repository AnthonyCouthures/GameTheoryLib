module

public import GameTheoryLib.NormalForm.Dominance
public import GameTheoryLib.NormalForm.Improvement
public import GameTheoryLib.NormalForm.Potential.Basic
public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Fintype.Defs

/-!
# Matching pennies with an exit

The row player can leave for a payoff of two, strictly dominating both original
rows. Once they disappear, the column player prefers Left. Within the original
2×2 square, four strictly profitable unilateral moves still form a cycle,
ruling out any potential that increases along every improvement.
-/

namespace GameTheoryLib.Examples.MatchingPenniesExit

@[expose] public section

open GameTheoryLib StrategicGame

/-- Actions available to the row player. -/
inductive Row where
  | top | bottom | exit
  deriving DecidableEq

/-- Actions available to the column player. -/
inductive Column where
  | left | right
  deriving DecidableEq

instance : Fintype Row where
  elems := {.top, .bottom, .exit}
  complete r := by cases r <;> simp

instance : Fintype Column where
  elems := {.left, .right}
  complete c := by cases c <;> simp

/-- Payoff matrix listing the row player's payoff first and the column player's second. -/
def payoffs : Row → Column → ℕ × ℕ
  | .top,    .left  => (1, 0)
  | .top,    .right => (0, 1)
  | .bottom, .left  => (0, 1)
  | .bottom, .right => (1, 0)
  | .exit,   .left  => (2, 1)
  | .exit,   .right => (2, 0)

/-- The six-outcome game packaged as a two-player game. -/
def twoPlayerGame : TwoPlayerGame Row Column ℕ where
  payoff₁ r c := (payoffs r c).1
  payoff₂ r c := (payoffs r c).2

/-- Matching pennies with an exit viewed as a general `StrategicGame`. -/
def game : StrategicGame TwoPlayer ℕ :=
  twoPlayerGame.toStrategicGame

instance (i : TwoPlayer) : Fintype (game.strategy i) := by
  cases i with
  | row => exact (inferInstance : Fintype Row)
  | col => exact (inferInstance : Fintype Column)

/-- Strategy profile determined by a row choice and a column choice. -/
abbrev profile (r : Row) (c : Column) : game.Profile :=
  twoPlayerGame.profile r c

/-- `(Exit, Left)` is a pure Nash equilibrium of the game. -/
theorem exit_left_nash : game.IsNashEquilibrium (profile .exit .left) := by
  dsimp only [game]
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  refine ⟨fun r => ?_, fun c => ?_⟩
  · cases r <;> decide
  · cases c <;> decide

/-- Only `Exit` survives the first round of strict dominance elimination for Row. -/
theorem row_after_one {r : Row} (h : game.Survives 1 .row r) : r = .exit := by
  by_contra hr
  apply h.2
  refine ⟨Row.exit, trivial, fun σ _ => ?_⟩
  have better (c : Column) : (payoffs r c).1 < (payoffs .exit c).1 := by
    cases r <;> cases c <;> first | decide | contradiction
  exact better (σ .col)

/-- Only `Left` survives the second round of strict dominance elimination for Column. -/
theorem column_after_two {c : Column} (h : game.Survives 2 .col c) : c = .left := by
  cases c with
  | left => rfl
  | right =>
    exfalso
    apply h.2
    refine ⟨Column.left, exit_left_nash.survives 1 .col, fun σ hσ => ?_⟩
    change (payoffs (σ .row) .right).2 < (payoffs (σ .row) .left).2
    rw [row_after_one (hσ .row)]
    decide

/-- Matching pennies with an exit is dominance-solvable, with unique survivor `(Exit, Left)`. -/
theorem solvable : game.IsDominanceSolvable := by
  refine ⟨profile .exit .left, fun i n => exit_left_nash.survives n i, ?_⟩
  intro σ hσ
  funext i
  cases i with
  | row => exact row_after_one (hσ .row 1)
  | col => exact column_after_two (hσ .col 2)

/-- Matching pennies with an exit admits a unique pure Nash equilibrium. -/
theorem unique_nash : ∃! σ : game.Profile, game.IsNashEquilibrium σ :=
  existsUnique_isNashEquilibrium_of_dominanceSolvable solvable

/-- Four alternating unilateral deviations form a cycle of strict improvements
even though the game is dominance-solvable with a unique pure Nash equilibrium. -/
theorem improvement_cycle :
    game.Improves (profile .top .left) (profile .top .right) ∧
    game.Improves (profile .top .right) (profile .bottom .right) ∧
    game.Improves (profile .bottom .right) (profile .bottom .left) ∧
    game.Improves (profile .bottom .left) (profile .top .left) := by
  refine ⟨⟨TwoPlayer.col, Column.right, ?_, by decide⟩,
    ⟨TwoPlayer.row, Row.bottom, ?_, by decide⟩,
    ⟨TwoPlayer.col, Column.left, ?_, by decide⟩,
    ⟨TwoPlayer.row, Row.top, ?_, by decide⟩⟩
  all_goals simp [profile, game]

/-- The four improvements would force a strict increase back to the initial
potential value. This excludes every preordered potential scale. -/
theorem no_generalizedOrdinalPotential (V : Type*) [Preorder V] :
    ¬ ∃ Φ : game.Profile → V, game.IsGeneralizedOrdinalPotential Φ := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := improvement_cycle
  exact lt_irrefl _ (((hΦ h₁).trans (hΦ h₂)).trans ((hΦ h₃).trans (hΦ h₄)))

/-- Even with a unique Nash equilibrium, the game has no ordinal potential. -/
theorem not_isOrdinalPotentialGame (V : Type*) [Preorder V] :
    ¬ game.IsOrdinalPotentialGame V := by
  rintro ⟨Φ, hΦ⟩
  exact no_generalizedOrdinalPotential V ⟨Φ, hΦ.isGeneralizedOrdinalPotential⟩

/-- There is no strictly profitable unilateral deviation from `(Exit, Left)`. -/
theorem no_exit_left_improvement : ¬ ∃ τ, game.Improves (profile .exit .left) τ :=
  isNashEquilibrium_iff_no_improvement.mp exit_left_nash

end

end GameTheoryLib.Examples.MatchingPenniesExit

module

public import Lean4Games
public import Mathlib.Data.Finset.Insert

/-!
# Matching pennies with an exit

The row player can leave for a payoff of two. This makes both original rows
strictly dominated. Once they are removed, the column player prefers left.
Within the original square the four strict improvements still form a cycle.
-/

@[expose] public section

namespace Lean4Games.Examples

inductive Player where
  | row | column
  deriving DecidableEq

inductive Row where
  | top | bottom | exit
  deriving DecidableEq

inductive Column where
  | left | right
  deriving DecidableEq

instance : Fintype Row where
  elems := {.top, .bottom, .exit}
  complete r := by cases r <;> simp

instance : Fintype Column where
  elems := {.left, .right}
  complete c := by cases c <;> simp

def payoffs : Row → Column → ℕ × ℕ
  | .top,    .left  => (1, 0)
  | .top,    .right => (0, 1)
  | .bottom, .left  => (0, 1)
  | .bottom, .right => (1, 0)
  | .exit,   .left  => (2, 1)
  | .exit,   .right => (2, 0)

def action : Player → Type
  | .row => Row
  | .column => Column

def game : StrategicGame Player ℕ where
  strategy := action
  payoff σ i := match i with
    | .row => (payoffs (σ .row) (σ .column)).1
    | .column => (payoffs (σ .row) (σ .column)).2

instance (i : Player) : Fintype (game.strategy i) := by
  cases i with
  | row => exact (inferInstance : Fintype Row)
  | column => exact (inferInstance : Fintype Column)

def profile (r : Row) (c : Column) : game.Profile
  | .row => r
  | .column => c

theorem exit_left_nash : IsNashEquilibrium game (profile .exit .left) := by
  intro i
  cases i with
  | row =>
    intro r
    change Row at r
    cases r <;> decide
  | column =>
    intro c
    change Column at c
    cases c <;> decide

theorem row_after_one {r : Row} (h : game.Survives 1 .row r) : r = .exit := by
  by_contra hr
  apply h.2
  refine ⟨Row.exit, trivial, fun σ _ => ?_⟩
  have better (c : Column) : (payoffs r c).1 < (payoffs .exit c).1 := by
    cases r <;> cases c <;> first | decide | contradiction
  exact better (σ .column)

theorem column_after_two {c : Column} (h : game.Survives 2 .column c) : c = .left := by
  cases c with
  | left => rfl
  | right =>
    exfalso
    apply h.2
    refine ⟨Column.left, exit_left_nash.survives 1 .column, fun σ hσ => ?_⟩
    change (payoffs (σ .row) .right).2 < (payoffs (σ .row) .left).2
    rw [row_after_one (hσ .row)]
    decide

theorem solvable : game.IsDominanceSolvable := by
  refine ⟨profile .exit .left, fun i n => exit_left_nash.survives n i, ?_⟩
  intro σ hσ
  funext i
  cases i with
  | row => exact row_after_one (hσ .row 1)
  | column => exact column_after_two (hσ .column 2)

theorem unique_nash : ∃! σ : game.Profile, IsNashEquilibrium game σ :=
  existsUnique_nash_of_dominanceSolvable solvable

/-- The four alternating unilateral deviations form a cycle even though
the game has a unique pure Nash equilibrium. -/
theorem improvement_cycle :
    Improves game (profile .top .left) (profile .top .right) ∧
    Improves game (profile .top .right) (profile .bottom .right) ∧
    Improves game (profile .bottom .right) (profile .bottom .left) ∧
    Improves game (profile .bottom .left) (profile .top .left) := by
  refine ⟨⟨Player.column, Column.right, ?_, by decide⟩,
    ⟨Player.row, Row.bottom, ?_, by decide⟩,
    ⟨Player.column, Column.left, ?_, by decide⟩,
    ⟨Player.row, Row.top, ?_, by decide⟩⟩
  all_goals
    funext i
    cases i <;> rfl

theorem no_exit_left_improvement : ¬ ∃ τ, Improves game (profile .exit .left) τ :=
  isNash_iff_no_improvement.mp exit_left_nash

end Lean4Games.Examples

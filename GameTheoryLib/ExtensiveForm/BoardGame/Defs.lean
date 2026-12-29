module

public import Mathlib.Data.Fin.Basic

import Mathlib.Data.Nat.Init
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Nat
import Mathlib.Tactic.Common

/-!
# Board games

Two sides, White and Black, move in turn from position to position, as in chess or Go. The game ends
at a position without a move, and the position tells who has won, if anyone. There can be infinitely
many positions, and positions can repeat, so play can go on forever. Then nobody wins.

What the position records is part of the model. If it contains the past, then rules on repetition
such as superko in Go are rules on the legal moves.
-/

namespace GameTheoryLib

@[expose] public section

namespace BoardGame

/-- The two sides of a board game. -/
inductive Side
  | white
  | black
  deriving DecidableEq

namespace Side

/-- The opponent. -/
def other : Side → Side
  | white => black
  | black => white

@[simp]
theorem other_other (i : Side) : i.other.other = i := by cases i <;> rfl

/-- A side is not its own opponent. -/
theorem other_ne (i : Side) : i.other ≠ i := by cases i <;> simp [other]

/-- Whoever is not the opponent is the side itself. -/
theorem ne_other_iff {i j : Side} : j ≠ i.other ↔ j = i := by cases i <;> cases j <;> simp [other]

/-- Whoever is not the side itself is the opponent. -/
theorem ne_iff {i j : Side} : j ≠ i ↔ j = i.other := by cases i <;> cases j <;> simp [other]

end Side

end BoardGame

open BoardGame in
/-- A game of two sides with perfect information and without chance. -/
structure BoardGame (P : Type*) where
  /-- `move p q` says that the side to move at `p` can move to `q`. -/
  move : P → P → Prop
  /-- The side to move. -/
  turn : P → Side
  /-- The winner if the game ends at this position, or `none` for a draw. -/
  winner : P → Option Side

namespace BoardGame

variable {P : Type*} (G : BoardGame P)

/-- The game ends at a position without a move. -/
def IsOver (p : P) : Prop := ∀ q, ¬ G.move p q

/-- An infinite sequence of positions. Once the game is over, the position stays the same. -/
def IsPlay (x : ℕ → P) : Prop :=
  ∀ n, G.move (x n) (x (n + 1)) ∨ G.IsOver (x n) ∧ x (n + 1) = x n

/-- The side `i` wins the play `x`: the game ends, and at a position where `i` has won. -/
def IsWonBy (i : Side) (x : ℕ → P) : Prop := ∃ n, G.IsOver (x n) ∧ G.winner (x n) = some i

/-- A strategy picks the next position from the whole past. It has to be legal for the side `i`. -/
structure Strategy (i : Side) where
  /-- The next position after the positions `h 0, …, h n`. -/
  next : ∀ n : ℕ, (Fin (n + 1) → P) → P
  /-- The next position can be reached by a move if it is the turn of `i` and the game goes on. -/
  legal : ∀ n h, G.turn (h (Fin.last n)) = i → ¬ G.IsOver (h (Fin.last n)) →
    G.move (h (Fin.last n)) (next n h)

/-- A positional strategy only looks at the current position. -/
def positional {i : Side} (σ : P → P)
    (hσ : ∀ p, G.turn p = i → ¬ G.IsOver p → G.move p (σ p)) : G.Strategy i where
  next n h := σ (h (Fin.last n))
  legal _ _ := hσ _

variable {G}

/-- The side `i` follows a strategy in the play `x`. -/
def Strategy.Follows {i : Side} (σ : G.Strategy i) (x : ℕ → P) : Prop :=
  ∀ n, G.turn (x n) = i → ¬ G.IsOver (x n) → x (n + 1) = σ.next n fun k => x k

/-- From `p`, the strategy wins every play against every behavior of the opponent. -/
def Strategy.Wins {i : Side} (σ : G.Strategy i) (p : P) : Prop :=
  ∀ x, G.IsPlay x → x 0 = p → σ.Follows x → G.IsWonBy i x

/-- From `p`, the opponent wins no play against the strategy. The play can end with a win or a draw,
or go on forever. -/
def Strategy.NeverLoses {i : Side} (σ : G.Strategy i) (p : P) : Prop :=
  ∀ x, G.IsPlay x → x 0 = p → σ.Follows x → ¬ G.IsWonBy i.other x

variable (G) in
/-- The side `i` can force a win from `p`. -/
def CanWin (i : Side) (p : P) : Prop := ∃ σ : G.Strategy i, σ.Wins p

variable (G) in
/-- The side `i` can avoid a loss from `p`: it can force at least a draw. -/
def CanAvoidLoss (i : Side) (p : P) : Prop := ∃ σ : G.Strategy i, σ.NeverLoses p

/-- The play that follows if one side uses `σ` and the other one uses `τ`. -/
noncomputable def playOf {i : Side} (σ : G.Strategy i) (τ : G.Strategy i.other) (p : P) : ℕ → P
  | 0 => p
  | n + 1 =>
    open Classical in
    if G.IsOver (playOf σ τ p n) then playOf σ τ p n
    else if G.turn (playOf σ τ p n) = i then σ.next n fun k => playOf σ τ p k
    else τ.next n fun k => playOf σ τ p k
  termination_by n => n
  decreasing_by all_goals omega

section PlayOf

variable {i : Side} (σ : G.Strategy i) (τ : G.Strategy i.other) (p : P)

@[simp]
theorem playOf_zero : playOf σ τ p 0 = p := by rw [playOf]

/-- Two strategies lead to a play. -/
theorem isPlay_playOf : G.IsPlay (playOf σ τ p) := by
  intro n
  rw [playOf]
  split_ifs with h hi
  · exact .inr ⟨h, rfl⟩
  · exact .inl (σ.legal n (fun k => playOf σ τ p k) hi h)
  · exact .inl (τ.legal n (fun k => playOf σ τ p k) (Side.ne_iff.mp hi) h)

/-- The first side follows its strategy. -/
theorem follows_playOf_left : σ.Follows (playOf σ τ p) := by
  intro n hi h
  rw [playOf, ite_eq_right h, ite_eq_left hi]

/-- The second side follows its strategy. -/
theorem follows_playOf_right : τ.Follows (playOf σ τ p) := by
  intro n hi h
  rw [playOf, ite_eq_right h, ite_eq_right (hi ▸ i.other_ne)]

end PlayOf

/-- Once the game is over, the position does not change. -/
theorem IsPlay.eq_of_isOver {x : ℕ → P} (hx : G.IsPlay x) {m n : ℕ} (hmn : m ≤ n)
    (h : G.IsOver (x m)) : x n = x m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n _ ih => exact (((hx n).resolve_left (ih ▸ h _)).2).trans ih

/-- At most one side wins a play. -/
theorem IsPlay.not_isWonBy_other {x : ℕ → P} (hx : G.IsPlay x) {i : Side} (h : G.IsWonBy i x) :
    ¬ G.IsWonBy i.other x := by
  rintro ⟨n, hn, hw⟩
  obtain ⟨m, hm, hv⟩ := h
  have : x n = x m := by
    rcases le_total m n with hmn | hmn
    · exact hx.eq_of_isOver hmn hm
    · exact (hx.eq_of_isOver hmn hn).symm
  rw [this, hv] at hw
  exact i.other_ne (Option.some.inj hw).symm

/-- One side cannot force a win if the other side can force at least a draw. -/
theorem CanWin.not_canAvoidLoss_other {i : Side} {p : P} (h : G.CanWin i p) :
    ¬ G.CanAvoidLoss i.other p := by
  rintro ⟨τ, hτ⟩
  obtain ⟨σ, hσ⟩ := h
  have hx := isPlay_playOf σ τ p
  refine hτ _ hx (playOf_zero σ τ p) (follows_playOf_right σ τ p) ?_
  rw [Side.other_other]
  exact hσ _ hx (playOf_zero σ τ p) (follows_playOf_left σ τ p)

/-- A side that can force a win can avoid a loss. -/
theorem CanWin.canAvoidLoss {i : Side} {p : P} (h : G.CanWin i p) : G.CanAvoidLoss i p := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun x hx h₀ hf => hx.not_isWonBy_other (hσ x hx h₀ hf)⟩

end BoardGame

end

end GameTheoryLib

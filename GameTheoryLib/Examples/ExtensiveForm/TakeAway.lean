module

public import GameTheoryLib.ExtensiveForm.BoardGame.Zermelo

import Mathlib.Tactic.IntervalCases

/-!
# Taking stones from a pile

Two sides take one, two or three stones in turn, and whoever takes the last stone wins. The side to
move can force a win exactly if the number of stones is not a multiple of four: it leaves a multiple
of four after each of its moves.
-/

namespace GameTheoryLib.Examples.TakeAway

public section

open BoardGame

/-- A position is the number of stones and the side to move. If no stone is left, then the other
side has taken the last one and wins. -/
@[expose] def game : BoardGame (ℕ × Side) where
  move p q := q.1 < p.1 ∧ p.1 ≤ q.1 + 3 ∧ q.2 = p.2.other
  turn p := p.2
  winner p := some p.2.other

private theorem isOver_iff {p : ℕ × Side} : game.IsOver p ↔ p.1 = 0 := by
  refine ⟨fun h => ?_, fun h q hq => ?_⟩
  · by_contra hp
    exact h (p.1 - 1, p.2.other) ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩
  · have := hq.1
    omega

private theorem mem_winningSet (n : ℕ) (i : Side) :
    (n % 4 ≠ 0 → (n, i) ∈ game.winningSet i) ∧
      (n % 4 = 0 → (n, i) ∈ game.winningSet i.other) := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    refine ⟨fun hn => ?_, fun hn => ?_⟩ <;> rw [← step_winningSet]
    · -- Leave a multiple of four.
      refine .inr (.inl ⟨fun h => ?_, rfl, (n - n % 4, i.other), ?_, ?_, ?_, rfl⟩)
      · have := isOver_iff.mp h
        dsimp only at this
        omega
      · simpa using (ih (n - n % 4) (by omega) i.other).2 (by omega)
      · dsimp only
        omega
      · dsimp only
        omega
    · rcases n.eq_zero_or_pos with rfl | hpos
      · exact .inl ⟨isOver_iff.mpr rfl, rfl⟩
      · refine .inr (.inr ⟨fun h => ?_, (Side.other_ne i).symm, ?_⟩)
        · have := isOver_iff.mp h
          dsimp only at this
          omega
        · rintro ⟨m, j⟩ ⟨h₁, h₂, rfl⟩
          dsimp only at h₁ h₂
          exact (ih m h₁ i.other).1 (by omega)

/-- The side to move can force a win exactly if the number of stones is not a multiple of four. -/
theorem canWin_iff (n : ℕ) (i : Side) : game.CanWin i (n, i) ↔ n % 4 ≠ 0 := by
  refine ⟨fun h hn => ?_, fun hn =>
    (canWin_iff_mem_winningSet game).mpr ((mem_winningSet n i).1 hn)⟩
  exact h.not_canDraw_other
    ((canWin_iff_mem_winningSet game).mpr ((mem_winningSet n i).2 hn)).canDraw

/-- The other side can force a win exactly if the number of stones is a multiple of four. -/
theorem canWin_other_iff (n : ℕ) (i : Side) : game.CanWin i.other (n, i) ↔ n % 4 = 0 := by
  refine ⟨fun h => ?_, fun hn =>
    (canWin_iff_mem_winningSet game).mpr ((mem_winningSet n i).2 hn)⟩
  by_contra hn
  exact ((canWin_iff n i).mpr hn).not_canDraw_other h.canDraw

end

end GameTheoryLib.Examples.TakeAway

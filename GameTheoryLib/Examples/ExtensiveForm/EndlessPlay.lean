module

public import GameTheoryLib.ExtensiveForm.BoardGame.Zermelo

/-!
# A game that only a mistake can end

At its turn, a side either waits or resigns. If a side resigns, then the other one wins, so no end
of the game is a draw. But a side that always waits never loses. Hence nobody can force a win, and
with good play the game goes on forever. This shows why the theorem without draws needs that every
play ends.
-/

namespace GameTheoryLib.Examples.EndlessPlay

public section

open BoardGame

/-- The position `(i, false)` means that it is the turn of `i`, and `(i, true)` that `i` has won. -/
@[expose] def game : BoardGame (Side × Bool) where
  move p q := p.2 = false ∧ q.1 = p.1.other
  turn p := p.1
  winner p := some p.1

private theorem isOver_iff {p : Side × Bool} : game.IsOver p ↔ p.2 = true := by
  refine ⟨fun h => ?_, fun h q hq => ?_⟩
  · by_contra hp
    exact h (p.1.other, false) ⟨Bool.eq_false_of_not_eq_true hp, rfl⟩
  · rw [hq.1] at h
    exact Bool.false_ne_true h

/-- Whenever the game ends, one side has won. -/
theorem winner_ne_none (p : Side × Bool) : game.winner p ≠ none := Option.some_ne_none _

/-- Each side can avoid losing: it waits. -/
theorem canAvoidLoss (i j : Side) : game.CanAvoidLoss i (j, false) := by
  rw [← i.other_other, ← not_canWin_iff, canWin_iff_mem_winningSet]
  -- The opponent only wins from the position in which it has already won.
  intro h
  have hsub : game.winningSet i.other ⊆ {p | p = (i.other, true)} := by
    refine Set.sInter_subset_of_mem ?_
    rintro ⟨k, b⟩ (⟨h₁, h₂⟩ | ⟨-, hk, q, rfl, hm⟩ | ⟨h₁, -, h₂⟩)
    · have hb : b = true := isOver_iff.mp h₁
      have hk : k = i.other := Option.some.inj h₂
      rw [Set.mem_ofPred_eq, hk, hb]
    · have hk' : i.other = k.other := hm.2
      rw [show k = i.other from hk, Side.other_other] at hk'
      exact (i.other_ne hk').elim
    · have hb : b = false := Bool.eq_false_of_not_eq_true fun hb => h₁ (isOver_iff.mpr hb)
      have := h₂ (k.other, false) ⟨hb, rfl⟩
      exact absurd (congrArg Prod.snd this) Bool.false_ne_true
  exact absurd (congrArg Prod.snd (hsub h)) Bool.false_ne_true

/-- No side can force a win, although no end of the game is a draw. -/
theorem not_canWin (i j : Side) : ¬ game.CanWin i (j, false) :=
  game.not_canWin_iff.mpr (canAvoidLoss i.other j)

end

end GameTheoryLib.Examples.EndlessPlay

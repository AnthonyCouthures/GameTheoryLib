module

public import GameTheoryLib.Coalitional.Balanced

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Three players and the worths of the pairs

Three players obtain `1` together and nothing alone. The pairs obtain `a`, `b` and `c`. The core is
not empty if and only if no pair obtains more than `1` and the pairs obtain at most `2` in total. By
the Bondareva–Shapley theorem, these are also the conditions for a balanced game. If all pairs
obtain the same, the limit is `2 / 3` for each of them.

Reference: Shapley, *On Balanced Sets and Cores* (RAND RM-4601-PR, 1965), §3. The core vector given
there needs `c ≥ 0`, see `plans/Sha67-errata.md`. We replace `c` by its positive part, so that it
can be negative.
-/

namespace GameTheoryLib.Examples.PairGame

@[expose] public section

variable {K : Type*} [Field K]

/-- The pairs `{0, 1}`, `{0, 2}` and `{1, 2}` are worth `a`, `b` and `c`. Single players are worth
nothing, and all players together are worth `1`. -/
def game (a b c : K) : CoalitionalGame (Fin 3) K where
  worth S := if S = {0, 1} then a else if S = {0, 2} then b else if S = {1, 2} then c else
    if S = Finset.univ then 1 else 0
  worth_empty := by simp +decide

variable [LinearOrder K] [IsStrictOrderedRing K] {a b c : K}

/-- The core is not empty exactly if no pair is worth more than all players, and the three pairs
together are worth at most `2`. -/
theorem core_nonempty_iff :
    (game a b c).core.Nonempty ↔ a + b + c ≤ 2 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 := by
  constructor
  · rintro ⟨x, hx, h⟩
    have h₀ := h {0}
    have h₁ := h {1}
    have h₂ := h {2}
    have h₀₁ := h {0, 1}
    have h₀₂ := h {0, 2}
    have h₁₂ := h {1, 2}
    simp +decide [game, Fin.sum_univ_three] at hx h₀ h₁ h₂ h₀₁ h₀₂ h₁₂
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h, ha, hb, hc⟩
    -- The first player receives what the others leave, and the second as much as possible.
    have hc₀ := le_max_right c 0
    have hc₁ := le_max_left c 0
    have hc₂ : max c 0 ≤ 1 := max_le hc zero_le_one
    have hsum : a + b + max c 0 ≤ 2 := by
      rcases max_cases c 0 with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> linarith
    generalize max c 0 = d at *
    refine ⟨![1 - d, min d (1 - b), max 0 (b + d - 1)], ?_, fun S => ?_⟩
    · rcases le_total d (1 - b) with h' | h'
      · simp +decide [game, Fin.sum_univ_three, min_eq_left h',
          max_eq_left (show b + d - 1 ≤ 0 by linarith)]
      · simp +decide [game, Fin.sum_univ_three, min_eq_right h',
          max_eq_right (show 0 ≤ b + d - 1 by linarith)]
        ring
    · rcases le_total d (1 - b) with h' | h'
      · rw [min_eq_left h', max_eq_left (show b + d - 1 ≤ 0 by linarith)]
        fin_cases S <;> simp +decide [game] <;> linarith
      · rw [min_eq_right h', max_eq_right (show 0 ≤ b + d - 1 by linarith)]
        fin_cases S <;> simp +decide [game] <;> linarith

/-- For `c < 0`, the vector in the source is not in the core, because the second player receives
less than nothing.

Reference: Shapley, *On Balanced Sets and Cores* (RAND RM-4601-PR, 1965), §3, which does not ask for
`c ≥ 0`. -/
theorem notMem_core_of_neg (hc : c < 0) :
    ![1 - c, min c (1 - b), max 0 (b + c - 1)] ∉ (game a b c).core := fun h => by
  have h₁ := h.2 {1}
  simp +decide [game] at h₁
  linarith [h₁.1]

/-- The same conditions describe the balanced games, by the Bondareva–Shapley theorem. -/
theorem isBalanced_iff {a b c : ℝ} :
    (game a b c).IsBalanced ↔ a + b + c ≤ 2 ∧ a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 := by
  rw [← CoalitionalGame.core_nonempty_iff_isBalanced, core_nonempty_iff]

/-- If all pairs are worth the same, they can be worth at most `2 / 3`. -/
theorem core_nonempty_iff_of_eq : (game a a a).core.Nonempty ↔ a ≤ 2 / 3 := by
  rw [core_nonempty_iff, le_div_iff₀ (by norm_num)]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end

end GameTheoryLib.Examples.PairGame

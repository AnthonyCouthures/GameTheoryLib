module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Order.BooleanAlgebra.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A submodular game without a pure equilibrium

Three players sit in a cycle and choose a bit. Each wants to differ from the next player. A higher
bit of the others makes a higher own bit less attractive, so the game is submodular, but three
bits in a cycle cannot all differ from the next one.

Two-player submodular games do have pure equilibria, by
`GameTheoryLib.TwoPlayerGame.exists_isNashEquilibrium_of_submodular`.
-/

namespace GameTheoryLib.Examples.CyclicSubmodular

@[expose] public section

open Function

/-- Player `i` gets one for a bit different from that of player `i + 1`, and zero otherwise. -/
noncomputable def game : StrategicGame (Fin 3) ℝ where
  strategy _ := Bool
  payoff σ i := if σ i = σ (i + 1) then 0 else 1

private theorem payoff_update (σ : Fin 3 → Bool) (i : Fin 3) (a : Bool) :
    game.payoff (update σ i a) i = if a = σ (i + 1) then 0 else 1 := by
  have h : i + 1 ≠ i := by decide +revert
  change (if update σ i a i = update σ i a (i + 1) then (0 : ℝ) else 1) = _
  rw [update_self, update_of_ne h]

/-- The gain from a higher own bit falls as the profile rises. -/
theorem decreasing_differences {σ τ : Fin 3 → Bool} (hστ : σ ≤ τ) (i : Fin 3) {a b : Bool}
    (hab : a ≤ b) :
    game.payoff (update τ i b) i - game.payoff (update τ i a) i ≤
      game.payoff (update σ i b) i - game.payoff (update σ i a) i := by
  have h := hστ (i + 1)
  simp only [payoff_update]
  generalize σ (i + 1) = x at h
  generalize τ (i + 1) = y at h
  cases a <;> cases b <;> cases x <;> cases y <;> simp_all [Bool.le_iff_imp]

/-- **The game has no pure Nash equilibrium.** This refutes the existence claim for submodular
games with more than two players.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 59, which states the claim for every submodular game. -/
theorem not_exists_isNashEquilibrium : ¬ ∃ σ, game.IsNashEquilibrium σ := by
  rintro ⟨(σ : Fin 3 → Bool), hσ⟩
  have hne (i : Fin 3) : σ i ≠ σ (i + 1) := fun h => by
    have hi : game.payoff (update σ i (!σ (i + 1))) i ≤ game.payoff σ i := hσ i _
    rw [payoff_update, show game.payoff σ i = 0 from ite_eq_left h] at hi
    simp at hi
    norm_num at hi
  have key : ∀ x y z : Bool, x ≠ y → y ≠ z → z ≠ x → False := by decide
  exact key _ _ _ (hne 0) (hne 1) (hne 2)

end

end GameTheoryLib.Examples.CyclicSubmodular

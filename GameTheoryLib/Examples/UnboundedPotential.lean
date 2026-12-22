module

public import GameTheoryLib.NormalForm.ApproximateImprovement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith

/-!
# Bounded payoffs with an unbounded ordinal potential

Each of two players picks a real number and receives the arctangent of their lead over
the other. Payoffs are differentiable and stay between `-π/2` and `π/2`, and the sum of
the two numbers is an ordinal potential. The players can still overtake each other
forever, gaining `π/4` with every move, and no profile is an `ε`-equilibrium for
`ε < π/2`. An exact potential would rule this out.
-/

namespace GameTheoryLib.Examples.UnboundedPotential

@[expose] public section

open Real

/-- Each player receives the arctangent of their lead over the other player. -/
noncomputable def game : StrategicGame Bool ℝ where
  strategy _ := ℝ
  payoff σ i := arctan (σ i - σ (!i))

/-- The sum of the two numbers is an ordinal potential. -/
theorem isOrdinalPotential :
    game.IsOrdinalPotential fun σ : Bool → ℝ => σ false + σ true := by
  intro σ i a
  change Bool → ℝ at σ
  change ℝ at a
  cases i
  · change arctan (σ false - σ true) < arctan (a - σ true) ↔ σ false + σ true < a + σ true
    rw [arctan_lt_arctan_iff, sub_lt_sub_iff_right, add_lt_add_iff_right]
  · change arctan (σ true - σ false) < arctan (a - σ false) ↔ σ false + σ true < σ false + a
    rw [arctan_lt_arctan_iff, sub_lt_sub_iff_right, add_lt_add_iff_left]

/-- Payoffs are differentiable in both actions jointly. -/
theorem differentiable_payoff (i : Bool) :
    Differentiable ℝ fun σ : Bool → ℝ => game.payoff σ i :=
  ((differentiable_apply i).sub (differentiable_apply (!i))).arctan

/-- All payoffs are smaller than `π/2` in absolute value. -/
theorem abs_payoff_lt (σ : Bool → ℝ) (i : Bool) : |game.payoff σ i| < π / 2 :=
  abs_lt.mpr ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

/-- For every `ε < π/4`, the players can improve by more than `ε` forever.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.7, which claims
that such paths are finite for ordinal potentials and bounded payoffs. -/
theorem exists_infinite_path {ε : ℝ} (hε : ε < π / 4) :
    ∃ p : ℕ → game.Profile, ∀ n, game.ImprovesBy ε (p n) (p (n + 1)) := by
  -- After `2 * k` moves both players are at `k`. Then `false` moves first.
  let p (n : ℕ) : Bool → ℝ := fun i => if i then (n / 2 : ℕ) else ((n + 1) / 2 : ℕ)
  refine ⟨p, fun n => ?_⟩
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · have h₁ : 2 * k / 2 = k := by omega
    have h₂ : (2 * k + 1) / 2 = k := by omega
    have h₃ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    refine ⟨false, ((k + 1 : ℕ) : ℝ), ?_, ?_⟩
    · change p (2 * k + 1) = Function.update (p (2 * k)) false ((k + 1 : ℕ) : ℝ)
      funext i
      cases i <;> simp [p, h₁, h₂, h₃]
    · change arctan (p (2 * k) false - p (2 * k) true) + ε <
        arctan (p (2 * k + 1) false - p (2 * k + 1) true)
      simpa [p, h₁, h₂, h₃] using hε
  · have h₂ : (2 * k + 1) / 2 = k := by omega
    have h₃ : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h₄ : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    refine ⟨true, ((k + 1 : ℕ) : ℝ), ?_, ?_⟩
    · change p (2 * k + 1 + 1) = Function.update (p (2 * k + 1)) true ((k + 1 : ℕ) : ℝ)
      funext i
      cases i <;> simp [p, h₂, h₃, h₄]
    · change arctan (p (2 * k + 1) true - p (2 * k + 1) false) + ε <
        arctan (p (2 * k + 1 + 1) true - p (2 * k + 1 + 1) false)
      simp only [p, h₂, h₃, h₄, ite_true, Bool.false_eq_true, ite_false, sub_self, arctan_zero,
        Nat.cast_add, Nat.cast_one, sub_add_cancel_left, arctan_neg, arctan_one]
      linarith

/-- No profile is an `ε`-equilibrium for `ε < π/2`. The player who is not ahead can gain
almost `π/2`. -/
theorem not_isApproxNashEquilibrium {ε : ℝ} (hε : ε < π / 2) (σ : game.Profile) :
    ¬ game.IsApproxNashEquilibrium ε σ := by
  change Bool → ℝ at σ
  intro h
  obtain ⟨i, hi⟩ : ∃ i, σ i ≤ σ (!i) := by
    rcases le_total (σ false) (σ true) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨t, ht⟩ := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).eventually
    (lt_mem_nhds hε)).exists
  have hdev := h i (σ (!i) + t)
  have hpay : game.payoff (StrategicGame.deviate (G := game) σ i (σ (!i) + t)) i = arctan t := by
    cases i <;> exact congrArg arctan (add_sub_cancel_left _ _)
  have hle : game.payoff σ i ≤ 0 :=
    (arctan_strictMono.monotone (sub_nonpos.mpr hi)).trans_eq arctan_zero
  rw [hpay] at hdev
  linarith

end

end GameTheoryLib.Examples.UnboundedPotential

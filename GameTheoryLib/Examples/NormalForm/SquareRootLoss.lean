module

public import GameTheoryLib.NormalForm.VariationalStability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Stability without monotonicity

A single player minimizes `√(1 + x)` on the unit interval. The derivative is positive, so
zero is variationally stable, but it decreases, so the field is not monotone.
-/

namespace GameTheoryLib.Examples.SquareRootLoss

@[expose] public section

open MathlibExtras Set
open scoped RealInnerProductSpace

/-- The derivative of `√(1 + x)`.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), equation (2.11) in dimension one. -/
noncomputable def field (x : ℝ) : ℝ := 1 / (2 * √(1 + x))

/-- On the unit interval, zero is globally variationally stable. -/
theorem isVariationallyStable : IsVariationallyStable (Icc 0 1) field {0} := by
  have hpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 < field x := by
    have : 0 < 1 + x := by linarith only [hx.1]
    unfold field
    positivity
  refine ⟨singleton_nonempty 0, by simp, ?_, ?_⟩
  · rintro _ rfl x hx
    rw [sub_zero, Real.inner_apply]
    exact mul_nonneg (hpos x hx).le hx.1
  · rintro _ rfl x hx
    rw [sub_zero, Real.inner_apply, mul_eq_zero, mem_singleton_iff]
    exact or_iff_right (hpos x hx).ne'

/-- The field is not strictly monotone. It is larger at zero than at one. -/
theorem not_strictlyMonotoneOn : ¬ StrictlyMonotoneOn (Icc 0 1) field := by
  intro h
  have h₁ := h 0 (by simp) 1 (by simp) zero_ne_one
  have h₂ : field 1 ≤ field 0 := by
    unfold field
    gcongr
    exact zero_le_one
  rw [Real.inner_apply] at h₁
  linarith only [h₁, h₂]

end

end GameTheoryLib.Examples.SquareRootLoss

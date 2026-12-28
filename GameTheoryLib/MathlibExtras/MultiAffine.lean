module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Piecewise

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small simultaneous moves of a multi-affine function

A bounded function of finitely many coordinates is given, and each coordinate moves
from `μ i` a fraction `δ` of the way to `ν i`. If the function is affine along each single
move, the joint move changes it by at most a multiple of `δ`. Up to a multiple of `δ ^ 2`,
the change is `δ` times the sum of the changes from complete single moves.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Finset Function

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} {U : (∀ i, X i) → ℝ} {μ μ' ν : ∀ i, X i}
  {δ B : ℝ}

/-- Moving the coordinates in `s` by a fraction `δ` changes a bounded multi-affine
function by at most `2 * B * δ` per coordinate. -/
theorem abs_piecewise_sub_le (hδ : 0 ≤ δ) (hB : ∀ σ, |U σ| ≤ B)
    (hU : ∀ σ i, U (update σ i (μ' i)) =
      (1 - δ) * U (update σ i (μ i)) + δ * U (update σ i (ν i)))
    (s : Finset ι) {σ : ∀ i, X i} (hσ : ∀ i ∈ s, σ i = μ i) :
    |U (s.piecewise μ' σ) - U σ| ≤ 2 * B * δ * #s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs := ih fun i hi => hσ i (mem_insert_of_mem hi)
    have hself : update (s.piecewise μ' σ) j (μ j) = s.piecewise μ' σ := by
      rw [← hσ j (mem_insert_self j s), ← piecewise_eq_of_notMem s μ' σ hj, update_eq_self]
    have hstep := hU (s.piecewise μ' σ) j
    rw [hself] at hstep
    rw [piecewise_insert, hstep, card_insert_of_notMem hj, Nat.cast_add_one]
    have h₁ := abs_le.mp (hB (update (s.piecewise μ' σ) j (ν j)))
    have h₂ := abs_le.mp (hB (s.piecewise μ' σ))
    have h₃ : |δ * (U (update (s.piecewise μ' σ) j (ν j)) - U (s.piecewise μ' σ))| ≤
        δ * (2 * B) := by
      rw [abs_mul, abs_of_nonneg hδ]
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith only [h₁.1, h₂.2], by linarith only [h₁.2, h₂.1]⟩) hδ
    calc _ = |δ * (U (update (s.piecewise μ' σ) j (ν j)) - U (s.piecewise μ' σ)) +
          (U (s.piecewise μ' σ) - U σ)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₃ hs)
      _ = _ := by ring

/-- To first order in `δ`, moving the coordinates in `s` together adds up the effects of
moving each of them alone. The error is at most `4 * B * δ ^ 2 * #s ^ 2`. -/
theorem abs_piecewise_sub_sum_le (hδ : 0 ≤ δ) (hB : ∀ σ, |U σ| ≤ B)
    (hU : ∀ σ i, U (update σ i (μ' i)) =
      (1 - δ) * U (update σ i (μ i)) + δ * U (update σ i (ν i)))
    (s : Finset ι) :
    |U (s.piecewise μ' μ) - U μ - δ * ∑ i ∈ s, (U (update μ i (ν i)) - U μ)| ≤
      4 * B * δ ^ 2 * (#s : ℝ) ^ 2 := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB μ)
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hself : update (s.piecewise μ' μ) j (μ j) = s.piecewise μ' μ := by
      rw [← piecewise_eq_of_notMem s μ' μ hj, update_eq_self]
    have hstep := hU (s.piecewise μ' μ) j
    rw [hself] at hstep
    have hcomm : update (s.piecewise μ' μ) j (ν j) = s.piecewise μ' (update μ j (ν j)) :=
      update_piecewise_of_notMem s μ' μ hj _
    have h₁ := abs_piecewise_sub_le hδ hB hU s (σ := update μ j (ν j)) fun i hi =>
      update_of_ne (ne_of_mem_of_not_mem hi hj) _ _
    have h₂ := abs_piecewise_sub_le hδ hB hU s (σ := μ) fun _ _ => rfl
    rw [hcomm] at hstep
    rw [piecewise_insert, hstep, sum_insert hj, card_insert_of_notMem hj, Nat.cast_add_one]
    set a := U (s.piecewise μ' (update μ j (ν j)))
    set b := U (s.piecewise μ' μ)
    have h₃ : |δ * ((a - U (update μ j (ν j))) - (b - U μ))| ≤ δ * (4 * B * δ * #s) := by
      rw [abs_mul, abs_of_nonneg hδ]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hδ
      linarith only [h₁, h₂]
    calc _ = |δ * ((a - U (update μ j (ν j))) - (b - U μ)) +
          (b - U μ - δ * ∑ i ∈ s, (U (update μ i (ν i)) - U μ))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h₃ ih)
      _ ≤ _ := by
        have : 0 ≤ B * δ ^ 2 * (#s + 1) := by positivity
        nlinarith only [this]

end

end GameTheoryLib.MathlibExtras

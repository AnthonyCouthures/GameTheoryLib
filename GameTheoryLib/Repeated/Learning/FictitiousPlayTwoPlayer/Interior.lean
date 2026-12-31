module

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior thresholds in 2×2 zero-sum fictitious play

When both switching thresholds are strictly between zero and one, the cumulative
deviations from the thresholds grow sublinearly.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

open Filter Topology

/-- For interior switching thresholds, the cumulative deviations `X` and `Y`
divided by the number of rounds tend to zero. The initial deviations are arbitrary
and either action is allowed at a tie. -/
theorem tendsto_zero_interior_twoByTwo {pStar qStar : ℝ}
    (hp0 : 0 < pStar) (hp1 : pStar < 1) (hq0 : 0 < qStar) (hq1 : qStar < 1)
    {u w : ℕ → ℝ} (hu01 : ∀ t, u t = 0 ∨ u t = 1) (hw01 : ∀ t, w t = 0 ∨ w t = 1)
    {X Y : ℕ → ℝ}
    (hXstep : ∀ t, X (t + 1) = X t + (u (t + 1) - pStar))
    (hYstep : ∀ t, Y (t + 1) = Y t + (w (t + 1) - qStar))
    (hbrU_pos : ∀ t, 0 < Y t → u (t + 1) = 1)
    (hbrU_neg : ∀ t, Y t < 0 → u (t + 1) = 0)
    (hbrW_pos : ∀ t, 0 < X t → w (t + 1) = 0)
    (hbrW_neg : ∀ t, X t < 0 → w (t + 1) = 1) :
    Tendsto (fun t : ℕ => X t / ((t : ℝ) + 1)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ => Y t / ((t : ℝ) + 1)) atTop (𝓝 0) := by
  let f1 : ℝ → ℝ := fun x => max (qStar * x) (-(1 - qStar) * x)
  let f2 : ℝ → ℝ := fun y => max ((1 - pStar) * y) (-pStar * y)
  let W : ℝ → ℝ → ℝ := fun x y => f1 x + f2 y
  -- Quadrant progress along the level diamond of `W`.
  let θ : ℝ → ℝ → ℝ := fun x y =>
    if 0 < x ∧ 0 ≤ y then qStar * x
    else if 0 ≤ x ∧ y < 0 then -pStar * y
    else if x < 0 ∧ y ≤ 0 then -(1 - qStar) * x
    else if x ≤ 0 ∧ 0 < y then (1 - pStar) * y
    else 0
  let H : ℝ → ℝ → ℝ := fun x y => W x y ^ 2 + 2 * θ x y
  have hf1_nonneg (x : ℝ) : 0 ≤ f1 x := by
    by_cases hx : 0 ≤ x
    · exact (mul_nonneg hq0.le hx).trans (le_max_left _ _)
    · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)).trans (le_max_right _ _)
  have hf2_nonneg (y : ℝ) : 0 ≤ f2 y := by
    by_cases hy : 0 ≤ y
    · exact (mul_nonneg (by linarith) hy).trans (le_max_left _ _)
    · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)).trans (le_max_right _ _)
  have hW_nonneg (x y : ℝ) : 0 ≤ W x y := add_nonneg (hf1_nonneg x) (hf2_nonneg y)
  have hθ_nonneg (x y : ℝ) : 0 ≤ θ x y := by
    dsimp only [θ]
    split_ifs with h1 h2 h3 h4
    · exact mul_nonneg hq0.le h1.1.le
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h2.2.le
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h3.1.le
    · exact mul_nonneg (by linarith) h4.2.le
    · exact le_rfl
  have hθ_le_W (x y : ℝ) : θ x y ≤ W x y := by
    dsimp only [θ, W, f1, f2]
    split_ifs with h1 h2 h3 h4
    · linarith only [le_max_left (qStar * x) (-(1 - qStar) * x), hf2_nonneg y]
    · linarith only [le_max_right ((1 - pStar) * y) (-pStar * y), hf1_nonneg x]
    · linarith only [le_max_right (qStar * x) (-(1 - qStar) * x), hf2_nonneg y]
    · linarith only [le_max_left ((1 - pStar) * y) (-pStar * y), hf1_nonneg x]
    · exact add_nonneg (hf1_nonneg x) (hf2_nonneg y)
  have hW_step_coarse (t : ℕ) : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 2 := by
    have hu_abs : |u (t + 1) - pStar| ≤ 1 := by
      rcases hu01 (t + 1) with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
    have hw_abs : |w (t + 1) - qStar| ≤ 1 := by
      rcases hw01 (t + 1) with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
    have hf1_le : f1 (X (t + 1)) ≤ f1 (X t) + 1 := by
      rw [hXstep t]
      refine max_le ?_ ?_
      · have := le_max_left (qStar * X t) (-(1 - qStar) * X t)
        have := (abs_le.mp hu_abs).2
        nlinarith only [this, hq0, hq1, le_max_left (qStar * X t) (-(1 - qStar) * X t)]
      · have := (abs_le.mp hu_abs).1
        nlinarith only [this, hq0, hq1, le_max_right (qStar * X t) (-(1 - qStar) * X t)]
    have hf2_le : f2 (Y (t + 1)) ≤ f2 (Y t) + 1 := by
      rw [hYstep t]
      refine max_le ?_ ?_
      · have := (abs_le.mp hw_abs).2
        nlinarith only [this, hp0, hp1, le_max_left ((1 - pStar) * Y t) (-pStar * Y t)]
      · have := (abs_le.mp hw_abs).1
        nlinarith only [this, hp0, hp1, le_max_right ((1 - pStar) * Y t) (-pStar * Y t)]
    dsimp only [W]
    linarith only [hf1_le, hf2_le]
  -- Helper formulas for `f1` and `f2` by sign.
  have hf1_nonneg_eq {x : ℝ} (hx : 0 ≤ x) : f1 x = qStar * x :=
    max_eq_left (by nlinarith only [hq0, hq1, hx])
  have hf1_nonpos_eq {x : ℝ} (hx : x ≤ 0) : f1 x = -(1 - qStar) * x :=
    max_eq_right (by nlinarith only [hq0, hq1, hx])
  have hf2_nonneg_eq {y : ℝ} (hy : 0 ≤ y) : f2 y = (1 - pStar) * y :=
    max_eq_left (by nlinarith only [hp0, hp1, hy])
  have hf2_nonpos_eq {y : ℝ} (hy : y ≤ 0) : f2 y = -pStar * y :=
    max_eq_right (by nlinarith only [hp0, hp1, hy])
  -- Key Lyapunov increment bound: `H` increases by at most 48 at every step.
  have hH_step (t : ℕ) : H (X (t + 1)) (Y (t + 1)) ≤ H (X t) (Y t) + 48 := by
    by_cases hsmall : W (X t) (Y t) ≤ 2
    · have hW1 : W (X (t + 1)) (Y (t + 1)) ≤ 4 := by linarith only [hsmall, hW_step_coarse t]
      have hW0 : 0 ≤ W (X (t + 1)) (Y (t + 1)) := hW_nonneg _ _
      have hθ1 : θ (X (t + 1)) (Y (t + 1)) ≤ 4 := (hθ_le_W _ _).trans hW1
      have hH0 : 0 ≤ H (X t) (Y t) := by
        dsimp only [H]; linarith only [sq_nonneg (W (X t) (Y t)), hθ_nonneg (X t) (Y t)]
      dsimp only [H]
      nlinarith only [hW1, hW0, hθ1, hH0]
    push Not at hsmall
    -- Split into the 4 quadrants (the origin has `W = 0 ≤ 2`).
    by_cases hQ1 : 0 < X t ∧ 0 ≤ Y t
    · have hWt : W (X t) (Y t) = qStar * X t + (1 - pStar) * Y t := by
        dsimp only [W]; rw [hf1_nonneg_eq hQ1.1.le, hf2_nonneg_eq hQ1.2]
      have hθt : θ (X t) (Y t) = qStar * X t := by simp [θ, hQ1]
      have hw0 : w (t + 1) = 0 := hbrW_pos t hQ1.1
      have hY1 : Y (t + 1) = Y t - qStar := by rw [hYstep t, hw0]; ring
      rcases hQ1.2.eq_or_lt with hY0 | hYpos
      · -- Boundary ray `X t > 0, Y t = 0`: enters Q2.
        have hXgt2 : 2 < X t := by
          have hW0 : W (X t) (Y t) = qStar * X t := by rw [hWt, ← hY0]; ring
          nlinarith only [hsmall, hW0, hq0, hq1, hQ1.1]
        have hu_ge : 0 ≤ u (t + 1) ∧ u (t + 1) ≤ 1 := by
          rcases hu01 (t + 1) with h | h <;> rw [h] <;> norm_num
        have hX1pos : 0 < X (t + 1) := by rw [hXstep t]; linarith only [hXgt2, hu_ge.1, hp1]
        have hY1neg : Y (t + 1) < 0 := by linarith only [hY1, hY0, hq0]
        have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) + qStar * u (t + 1) := by
          rw [hWt]; dsimp only [W]
          rw [hf1_nonneg_eq hX1pos.le, hf2_nonpos_eq hY1neg.le, hXstep t, hY1, ← hY0]
          ring
        have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -pStar * Y (t + 1) := by
          have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hY1neg.not_ge h.2
          simp [θ, hnot1, hX1pos.le, hY1neg]
        have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
          nlinarith only [hW1, hq0, hq1, hu_ge.1, hu_ge.2]
        have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
          nlinarith only [hθ1, hY1, hY0, hp0, hp1, hq0, hq1]
        have hθteq : θ (X t) (Y t) = W (X t) (Y t) := by
          rw [hθt, hWt, ← hY0]; ring
        dsimp only [H]
        nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
          hθ1le, hθteq]
      · -- Strict Q1 `X t > 0, Y t > 0`.
        have hu1 : u (t + 1) = 1 := hbrU_pos t hYpos
        have hX1 : X (t + 1) = X t + (1 - pStar) := by rw [hXstep t, hu1]
        have hX1pos : 0 < X (t + 1) := by linarith only [hX1, hQ1.1, hp1]
        by_cases hY1ge : 0 ≤ Y (t + 1)
        · -- Stays in Q1: `W` is invariant.
          have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) := by
            rw [hWt]; dsimp only [W]
            rw [hf1_nonneg_eq hX1pos.le, hf2_nonneg_eq hY1ge, hX1, hY1]; ring
          have hθ1 : θ (X (t + 1)) (Y (t + 1)) = qStar * X (t + 1) := by
            simp [θ, hX1pos, hY1ge]
          dsimp only [H]
          rw [hW1, hθt, hθ1, hX1]
          nlinarith only [hp0, hp1, hq0, hq1]
        · -- Crosses into Q2.
          push Not at hY1ge
          have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) - Y (t + 1) := by
            rw [hWt]; dsimp only [W]
            rw [hf1_nonneg_eq hX1pos.le, hf2_nonpos_eq hY1ge.le, hX1, hY1]; ring
          have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -pStar * Y (t + 1) := by
            have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hY1ge.not_ge h.2
            simp [θ, hnot1, hX1pos.le, hY1ge]
          have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
            nlinarith only [hW1, hY1, hYpos, hq1]
          have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
            nlinarith only [hθ1, hY1, hYpos, hY1ge, hp0, hp1, hq1]
          have hθtge : W (X t) (Y t) - 1 ≤ θ (X t) (Y t) := by
            nlinarith only [hWt, hθt, hY1, hYpos, hY1ge, hp0, hp1, hq1]
          dsimp only [H]
          nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
            hθ1le, hθtge]
    · by_cases hQ2 : 0 ≤ X t ∧ Y t < 0
      · have hWt : W (X t) (Y t) = qStar * X t - pStar * Y t := by
          dsimp only [W]; rw [hf1_nonneg_eq hQ2.1, hf2_nonpos_eq hQ2.2.le]; ring
        have hθt : θ (X t) (Y t) = -pStar * Y t := by simp [θ, hQ1, hQ2]
        have hu0 : u (t + 1) = 0 := hbrU_neg t hQ2.2
        have hX1 : X (t + 1) = X t - pStar := by rw [hXstep t, hu0]; ring
        rcases hQ2.1.eq_or_lt with hX0 | hXpos
        · -- Boundary ray `X t = 0, Y t < 0`: enters Q3.
          have hYlt : Y t < -2 := by
            have hW0 : W (X t) (Y t) = -pStar * Y t := by rw [hWt, ← hX0]; ring
            nlinarith only [hsmall, hW0, hp0, hp1, hQ2.2]
          have hw_ge : 0 ≤ w (t + 1) ∧ w (t + 1) ≤ 1 := by
            rcases hw01 (t + 1) with h | h <;> rw [h] <;> norm_num
          have hY1neg : Y (t + 1) < 0 := by rw [hYstep t]; linarith only [hYlt, hw_ge.2, hq0]
          have hX1neg : X (t + 1) < 0 := by linarith only [hX1, hX0, hp0]
          have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) + pStar * (1 - w (t + 1)) := by
            rw [hWt]; dsimp only [W]
            rw [hf1_nonpos_eq hX1neg.le, hf2_nonpos_eq hY1neg.le, hX1, hYstep t, ← hX0]
            ring
          have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -(1 - qStar) * X (t + 1) := by
            have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1neg.not_gt h.1
            have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1neg.not_ge h.1
            simp [θ, hnot1, hnot2, hX1neg, hY1neg.le]
          have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
            nlinarith only [hW1, hp0, hp1, hw_ge.1, hw_ge.2]
          have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
            nlinarith only [hθ1, hX1, hX0, hp0, hp1, hq0, hq1]
          have hθteq : θ (X t) (Y t) = W (X t) (Y t) := by
            rw [hθt, hWt, ← hX0]; ring
          dsimp only [H]
          nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
            hθ1le, hθteq]
        · -- Strict Q2 `X t > 0, Y t < 0`.
          have hw0 : w (t + 1) = 0 := hbrW_pos t hXpos
          have hY1 : Y (t + 1) = Y t - qStar := by rw [hYstep t, hw0]; ring
          have hY1neg : Y (t + 1) < 0 := by linarith only [hY1, hQ2.2, hq0]
          by_cases hX1ge : 0 ≤ X (t + 1)
          · -- Stays in Q2.
            have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) := by
              rw [hWt]; dsimp only [W]
              rw [hf1_nonneg_eq hX1ge, hf2_nonpos_eq hY1neg.le, hX1, hY1]; ring
            have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -pStar * Y (t + 1) := by
              have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hY1neg.not_ge h.2
              simp [θ, hnot1, hX1ge, hY1neg]
            dsimp only [H]
            rw [hW1, hθt, hθ1, hY1]
            nlinarith only [hp0, hp1, hq0, hq1]
          · -- Crosses into Q3.
            push Not at hX1ge
            have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) - X (t + 1) := by
              rw [hWt]; dsimp only [W]
              rw [hf1_nonpos_eq hX1ge.le, hf2_nonpos_eq hY1neg.le, hX1, hY1]; ring
            have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -(1 - qStar) * X (t + 1) := by
              have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1ge.not_gt h.1
              have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1ge.not_ge h.1
              simp [θ, hnot1, hnot2, hX1ge, hY1neg.le]
            have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
              nlinarith only [hW1, hX1, hXpos, hp1]
            have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
              nlinarith only [hθ1, hX1, hXpos, hX1ge, hp1, hq0, hq1]
            have hθtge : W (X t) (Y t) - 1 ≤ θ (X t) (Y t) := by
              nlinarith only [hWt, hθt, hX1, hXpos, hX1ge, hp1, hq0, hq1]
            dsimp only [H]
            nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
              hθ1le, hθtge]
      · by_cases hQ3 : X t < 0 ∧ Y t ≤ 0
        · have hWt : W (X t) (Y t) = -(1 - qStar) * X t - pStar * Y t := by
            dsimp only [W]; rw [hf1_nonpos_eq hQ3.1.le, hf2_nonpos_eq hQ3.2]; ring
          have hθt : θ (X t) (Y t) = -(1 - qStar) * X t := by simp [θ, hQ1, hQ2, hQ3]
          have hw1 : w (t + 1) = 1 := hbrW_neg t hQ3.1
          have hY1 : Y (t + 1) = Y t + (1 - qStar) := by rw [hYstep t, hw1]
          rcases hQ3.2.eq_or_lt with hY0 | hYneg
          · -- Boundary ray `X t < 0, Y t = 0`: enters Q4.
            have hXlt : X t < -2 := by
              have hW0 : W (X t) (Y t) = -(1 - qStar) * X t := by rw [hWt, hY0]; ring
              nlinarith only [hsmall, hW0, hq0, hq1, hQ3.1]
            have hu_ge : 0 ≤ u (t + 1) ∧ u (t + 1) ≤ 1 := by
              rcases hu01 (t + 1) with h | h <;> rw [h] <;> norm_num
            have hX1neg : X (t + 1) < 0 := by rw [hXstep t]; linarith only [hXlt, hu_ge.2, hp0]
            have hY1pos : 0 < Y (t + 1) := by linarith only [hY1, hY0, hq1]
            have hW1 : W (X (t + 1)) (Y (t + 1)) =
                W (X t) (Y t) + (1 - qStar) * (1 - u (t + 1)) := by
              rw [hWt]; dsimp only [W]
              rw [hf1_nonpos_eq hX1neg.le, hf2_nonneg_eq hY1pos.le, hXstep t, hY1, hY0]
              ring
            have hθ1 : θ (X (t + 1)) (Y (t + 1)) = (1 - pStar) * Y (t + 1) := by
              have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1neg.not_gt h.1
              have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1neg.not_ge h.1
              have hnot3 : ¬ (X (t + 1) < 0 ∧ Y (t + 1) ≤ 0) := fun h => hY1pos.not_ge h.2
              simp [θ, hnot1, hnot2, hnot3, hX1neg.le, hY1pos]
            have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
              nlinarith only [hW1, hq0, hq1, hu_ge.1, hu_ge.2]
            have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
              nlinarith only [hθ1, hY1, hY0, hp0, hp1, hq0, hq1]
            have hθteq : θ (X t) (Y t) = W (X t) (Y t) := by
              rw [hθt, hWt, hY0]; ring
            dsimp only [H]
            nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
              hθ1le, hθteq]
          · -- Strict Q3 `X t < 0, Y t < 0`.
            have hu0 : u (t + 1) = 0 := hbrU_neg t hYneg
            have hX1 : X (t + 1) = X t - pStar := by rw [hXstep t, hu0]; ring
            have hX1neg : X (t + 1) < 0 := by linarith only [hX1, hQ3.1, hp0]
            by_cases hY1le : Y (t + 1) ≤ 0
            · -- Stays in Q3.
              have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) := by
                rw [hWt]; dsimp only [W]
                rw [hf1_nonpos_eq hX1neg.le, hf2_nonpos_eq hY1le, hX1, hY1]; ring
              have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -(1 - qStar) * X (t + 1) := by
                have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1neg.not_gt h.1
                have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1neg.not_ge h.1
                simp [θ, hnot1, hnot2, hX1neg, hY1le]
              dsimp only [H]
              rw [hW1, hθt, hθ1, hX1]
              nlinarith only [hp0, hp1, hq0, hq1]
            · -- Crosses into Q4.
              push Not at hY1le
              have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) + Y (t + 1) := by
                rw [hWt]; dsimp only [W]
                rw [hf1_nonpos_eq hX1neg.le, hf2_nonneg_eq hY1le.le, hX1, hY1]; ring
              have hθ1 : θ (X (t + 1)) (Y (t + 1)) = (1 - pStar) * Y (t + 1) := by
                have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1neg.not_gt h.1
                have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1neg.not_ge h.1
                have hnot3 : ¬ (X (t + 1) < 0 ∧ Y (t + 1) ≤ 0) := fun h => hY1le.not_ge h.2
                simp [θ, hnot1, hnot2, hnot3, hX1neg.le, hY1le]
              have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
                nlinarith only [hW1, hY1, hYneg, hq0]
              have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
                nlinarith only [hθ1, hY1, hYneg, hY1le, hp0, hp1, hq0]
              have hθtge : W (X t) (Y t) - 1 ≤ θ (X t) (Y t) := by
                nlinarith only [hWt, hθt, hY1, hYneg, hY1le, hp0, hp1, hq0]
              dsimp only [H]
              nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
                hθ1le, hθtge]
        · -- Must be Q4 (`X t ≤ 0 ∧ 0 < Y t`), since `(0, 0)` has `W = 0 ≤ 2`.
          have hQ4 : X t ≤ 0 ∧ 0 < Y t := by
            by_contra hnot4
            have hX0 : X t = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : 0 < Y t := not_le.mp fun hle => hQ3 ⟨hlt, hle⟩
                exact hnot4 ⟨hlt.le, this⟩
              · have : Y t < 0 := not_le.mp fun hle => hQ1 ⟨hgt, hle⟩
                exact hQ2 ⟨hgt.le, this⟩
            have hY0 : Y t = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hQ2 ⟨hX0.ge, hlt⟩
              · exact hnot4 ⟨hX0.le, hgt⟩
            have : W (X t) (Y t) = 0 := by simp [W, f1, f2, hX0, hY0]
            linarith only [this, hsmall]
          have hWt : W (X t) (Y t) = -(1 - qStar) * X t + (1 - pStar) * Y t := by
            dsimp only [W]; rw [hf1_nonpos_eq hQ4.1, hf2_nonneg_eq hQ4.2.le]
          have hθt : θ (X t) (Y t) = (1 - pStar) * Y t := by simp [θ, hQ1, hQ2, hQ3, hQ4]
          have hu1 : u (t + 1) = 1 := hbrU_pos t hQ4.2
          have hX1 : X (t + 1) = X t + (1 - pStar) := by rw [hXstep t, hu1]
          rcases hQ4.1.eq_or_lt with hX0 | hXneg
          · -- Boundary ray `X t = 0, Y t > 0`: enters Q1.
            have hYgt : 2 < Y t := by
              have hW0 : W (X t) (Y t) = (1 - pStar) * Y t := by rw [hWt, hX0]; ring
              nlinarith only [hsmall, hW0, hp0, hp1, hQ4.2]
            have hw_ge : 0 ≤ w (t + 1) ∧ w (t + 1) ≤ 1 := by
              rcases hw01 (t + 1) with h | h <;> rw [h] <;> norm_num
            have hY1pos : 0 < Y (t + 1) := by rw [hYstep t]; linarith only [hYgt, hw_ge.1, hq1]
            have hX1pos : 0 < X (t + 1) := by linarith only [hX1, hX0, hp1]
            have hW1 : W (X (t + 1)) (Y (t + 1)) =
                W (X t) (Y t) + (1 - pStar) * w (t + 1) := by
              rw [hWt]; dsimp only [W]
              rw [hf1_nonneg_eq hX1pos.le, hf2_nonneg_eq hY1pos.le, hX1, hYstep t, hX0]
              ring
            have hθ1 : θ (X (t + 1)) (Y (t + 1)) = qStar * X (t + 1) := by
              simp [θ, hX1pos, hY1pos.le]
            have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
              nlinarith only [hW1, hp0, hp1, hw_ge.1, hw_ge.2]
            have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
              nlinarith only [hθ1, hX1, hX0, hp0, hp1, hq0, hq1]
            have hθteq : θ (X t) (Y t) = W (X t) (Y t) := by
              rw [hθt, hWt, hX0]; ring
            dsimp only [H]
            nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
              hθ1le, hθteq]
          · -- Strict Q4 `X t < 0, Y t > 0`.
            have hw1 : w (t + 1) = 1 := hbrW_neg t hXneg
            have hY1 : Y (t + 1) = Y t + (1 - qStar) := by rw [hYstep t, hw1]
            have hY1pos : 0 < Y (t + 1) := by linarith only [hY1, hQ4.2, hq1]
            by_cases hX1le : X (t + 1) ≤ 0
            · -- Stays in Q4.
              have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) := by
                rw [hWt]; dsimp only [W]
                rw [hf1_nonpos_eq hX1le, hf2_nonneg_eq hY1pos.le, hX1, hY1]; ring
              have hθ1 : θ (X (t + 1)) (Y (t + 1)) = (1 - pStar) * Y (t + 1) := by
                have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1le.not_gt h.1
                have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hY1pos.not_gt h.2
                have hnot3 : ¬ (X (t + 1) < 0 ∧ Y (t + 1) ≤ 0) := fun h => hY1pos.not_ge h.2
                simp [θ, hnot1, hnot2, hnot3, hX1le, hY1pos]
              dsimp only [H]
              rw [hW1, hθt, hθ1, hY1]
              nlinarith only [hp0, hp1, hq0, hq1]
            · -- Crosses into Q1.
              push Not at hX1le
              have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) + X (t + 1) := by
                rw [hWt]; dsimp only [W]
                rw [hf1_nonneg_eq hX1le.le, hf2_nonneg_eq hY1pos.le, hX1, hY1]; ring
              have hθ1 : θ (X (t + 1)) (Y (t + 1)) = qStar * X (t + 1) := by
                simp [θ, hX1le, hY1pos.le]
              have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
                nlinarith only [hW1, hX1, hXneg, hp0]
              have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
                nlinarith only [hθ1, hX1, hXneg, hX1le, hp0, hq0, hq1]
              have hθtge : W (X t) (Y t) - 1 ≤ θ (X t) (Y t) := by
                nlinarith only [hWt, hθt, hX1, hXneg, hX1le, hp0, hq0, hq1]
              dsimp only [H]
              nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
                hθ1le, hθtge]
  -- Linear growth of `H` gives `W t = O(√t)`, hence `W t / (t + 1) → 0`.
  have hH_le (t : ℕ) : H (X t) (Y t) ≤ H (X 0) (Y 0) + 48 * (t : ℝ) := by
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      linarith only [ih, hH_step t]
  have hW_tendsto : Tendsto (fun t : ℕ => W (X t) (Y t) / ((t : ℝ) + 1)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℕ => (W (X t) (Y t) / ((t : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      let C : ℝ := max (H (X 0) (Y 0)) 0 + 48
      have hC : 0 ≤ C := by positivity
      have hupper : Tendsto (fun t : ℕ => C / ((t : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_) hupper
      rw [div_pow]
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hWsq : W (X t) (Y t) ^ 2 ≤ C * ((t : ℝ) + 1) := by
        have h1 : W (X t) (Y t) ^ 2 ≤ H (X t) (Y t) := by
          dsimp only [H]; linarith only [hθ_nonneg (X t) (Y t)]
        have h2 := hH_le t
        have h3 : H (X 0) (Y 0) ≤ max (H (X 0) (Y 0)) 0 := le_max_left _ _
        have h3' : 0 ≤ max (H (X 0) (Y 0)) 0 := le_max_right _ _
        have h4 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        dsimp only [C]
        nlinarith only [h1, h2, h3, h3', h4]
      rw [div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
      nlinarith only [hWsq, hpos]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t => ?_
    exact Real.sqrt_sq (div_nonneg (hW_nonneg _ _) (by positivity))
  -- Since `m * |X t| ≤ W` and `m * |Y t| ≤ W`, both `X t / (t + 1)` and `Y t / (t + 1)` → `0`.
  let m : ℝ := min (min pStar (1 - pStar)) (min qStar (1 - qStar))
  have hm : 0 < m := lt_min (lt_min hp0 (sub_pos.mpr hp1)) (lt_min hq0 (sub_pos.mpr hq1))
  have hm_le_p : m ≤ pStar := (min_le_left _ _).trans (min_le_left _ _)
  have hm_le_1p : m ≤ 1 - pStar := (min_le_left _ _).trans (min_le_right _ _)
  have hm_le_q : m ≤ qStar := (min_le_right _ _).trans (min_le_left _ _)
  have hm_le_1q : m ≤ 1 - qStar := (min_le_right _ _).trans (min_le_right _ _)
  have hX_abs (t : ℕ) : |X t / ((t : ℝ) + 1)| ≤ W (X t) (Y t) / ((t : ℝ) + 1) / m := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1), div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : m * |X t| ≤ f1 (X t) := by
      rcases le_or_gt 0 (X t) with hx | hx
      · rw [abs_of_nonneg hx, hf1_nonneg_eq hx]; exact mul_le_mul_of_nonneg_right hm_le_q hx
      · rw [abs_of_neg hx, hf1_nonpos_eq hx.le]; nlinarith only [hm_le_1q, hx]
    have h2 : f1 (X t) ≤ W (X t) (Y t) := by dsimp only [W]; linarith only [hf2_nonneg (Y t)]
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    nlinarith only [h1, h2, hpos]
  have hY_abs (t : ℕ) : |Y t / ((t : ℝ) + 1)| ≤ W (X t) (Y t) / ((t : ℝ) + 1) / m := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1), div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : m * |Y t| ≤ f2 (Y t) := by
      rcases le_or_gt 0 (Y t) with hy | hy
      · rw [abs_of_nonneg hy, hf2_nonneg_eq hy]; exact mul_le_mul_of_nonneg_right hm_le_1p hy
      · rw [abs_of_neg hy, hf2_nonpos_eq hy.le]; nlinarith only [hm_le_p, hy]
    have h2 : f2 (Y t) ≤ W (X t) (Y t) := by dsimp only [W]; linarith only [hf1_nonneg (X t)]
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    nlinarith only [h1, h2, hpos]
  have hdiv : Tendsto (fun t : ℕ => W (X t) (Y t) / ((t : ℝ) + 1) / m) atTop (𝓝 0) := by
    simpa [zero_div] using hW_tendsto.div_const m
  constructor
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) hX_abs hdiv
  · rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) hY_abs hdiv

end

end GameTheoryLib.TwoPlayerGame

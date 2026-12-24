module

public import GameTheoryLib.Dynamic.LQ.Nash.Verification

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two controllers on a scalar state

Both players pay the squared next state. Their effort penalties can differ.
For penalties one and two, the first controller supplies twice the effort
of the second and pays more in total whenever the initial state is nonzero.
-/

namespace GameTheoryLib.Examples.ScalarLQNash

@[expose] public section

open DynamicGame Matrix NashLQGame

/-- One step of `x⁺ = x + u + v` with costs `r u² + (x⁺)²` and `s v² + (x⁺)²`. -/
def game (r s : ℝ) : NashLQGame 1 (Fin 1) (Fin 1) (Fin 1) where
  A _ := 1
  B₁ _ := 1
  B₂ _ := 1
  Q t _ := if t = 0 then 0 else 1
  R₁ _ i := diagonal fun _ => if i = .row then r else 0
  R₂ _ i := diagonal fun _ => if i = .col then s else 0

variable {r s : ℝ}

private theorem terminal :
    (game r s).riccati (0 : Fin 1).succ = fun _ => 1 := by
  rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, riccati_last]
  simp [game]

/-- Determinant of the simultaneous best-response equations. -/
theorem det_responseMatrix (r s : ℝ) :
    ((game r s).responseMatrix 0 ((game r s).riccati (0 : Fin 1).succ)).det =
      r * s + r + s := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
  rw [terminal, ← det_reindex_self e, det_fin_two]
  simp [reindex_apply, show e.symm 0 = Sum.inl 0 from rfl, show e.symm 1 = Sum.inr 0 from rfl,
    responseMatrix, rowCurvature, colCurvature, game]
  ring

/-- Positive effort prices give strict own curvature and a positive determinant. -/
theorem wellPosed (hr : 0 < r) (hs : 0 < s) : (game r s).WellPosed := by
  constructor
  · intro t i
    simp [game, IsSymm, apply_ite Matrix.transpose]
  · intro t i
    simp [game, IsSymm]
  · intro t i
    simp [game, IsSymm]
  · intro t
    rw [Subsingleton.elim t 0, terminal]
    simp only [rowCurvature, game, ite_true, transpose_one, Matrix.one_mul]
    exact (posDef_diagonal_iff.mpr fun _ => hr).add PosDef.one
  · intro t
    rw [Subsingleton.elim t 0, terminal]
    simp only [colCurvature, game, ite_true, transpose_one, Matrix.one_mul]
    exact (posDef_diagonal_iff.mpr fun _ => hs).add PosDef.one
  · intro t
    rw [Subsingleton.elim t 0, isUnit_iff_isUnit_det, det_responseMatrix, isUnit_iff_ne_zero]
    positivity

variable (hr : 0 < r) (hs : 0 < s)
include hr hs

/-- The cheaper control receives the larger gain. The common denominator
is the determinant of the response matrix. -/
theorem gain_eq :
    (game r s).gain 0 ((game r s).riccati (0 : Fin 1).succ) =
      fromRows (of fun _ _ => s / (r * s + r + s)) (of fun _ _ => r / (r * s + r + s)) := by
  have hj := (wellPosed hr hs).joint 0
  apply mul_right_injective_iff_mulVec_injective.mpr (mulVec_injective_of_isUnit hj)
  dsimp only
  rw [responseMatrix_mul_gain _ _ _ hj, terminal, responseMatrix, fromBlocks_mul_fromRows,
    stateLin, fromRows_ext_iff]
  have hd : 0 < r * s + r + s := by positivity
  constructor <;> ext i j <;> rw [Subsingleton.elim i 0, Subsingleton.elim j 0] <;>
    simp [rowCurvature, colCurvature, game, Matrix.mul_apply] <;> field_simp <;> ring

/-- Both controllers act against the current state, in inverse proportion
to their respective effort penalties. -/
theorem feedback_eq (x : ℝ) :
    (game r s).feedback 0 (fun _ => x) .row 0 = -(s / (r * s + r + s) * x) ∧
    (game r s).feedback 0 (fun _ => x) .col 0 = -(r / (r * s + r + s) * x) := by
  simp only [feedback, gain_eq hr hs, toRows₁_fromRows, toRows₂_fromRows]
  simp [mulVec, dotProduct]

/-- Initial Riccati coefficients for the row and column costs. -/
theorem riccati_zero :
    (game r s).riccati 0 .row 0 0 = r * (r + 1) * s ^ 2 / (r * s + r + s) ^ 2 ∧
    (game r s).riccati 0 .col 0 0 = s * (s + 1) * r ^ 2 / (r * s + r + s) ^ 2 := by
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, riccati_castSucc]
  have hd : 0 < r * s + r + s := by positivity
  simp only [riccatiStep, closedLoop, gain_eq hr hs, toRows₁_fromRows, toRows₂_fromRows]
  rw [terminal]
  constructor <;> simp [game, Matrix.mul_apply] <;> field_simp <;> ring

/-- The linear laws solve the feedback game for every initial state. -/
theorem isFeedbackNash : (game r s).toDynamicGame.IsFeedbackNash (game r s).feedback :=
  (wellPosed hr hs).isFeedbackNash

/-- A unilateral deviation pays at least the corresponding quadratic cost.
The opponent keeps the feedback action at the observed state. -/
theorem cost_le_deviation (i : TwoPlayer) (x : ℝ)
    (d : TwoPlayerGame.action (Fin 1 → ℝ) (Fin 1 → ℝ) i) :
    let a := Function.update ((game r s).feedback 0 (fun _ => x)) i d
    (game r s).riccati 0 i 0 0 * x ^ 2 ≤
      (if i = .row then r else 0) * (a .row 0) ^ 2 +
      (if i = .col then s else 0) * (a .col 0) ^ 2 + (x + a .row 0 + a .col 0) ^ 2 := by
  have h := (wellPosed hr hs).le_costToGo i (fun _ _ => d)
    (0 : Fin 1).castSucc ⟨Fin.elim0, fun _ => x⟩
  rw [DynamicGame.costToGo_castSucc] at h
  erw [DynamicGame.costToGo_last] at h
  simpa [NashLQGame.costToGo, nextHistory, toDynamicGame, game, dotProduct, mulVec,
    show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, pow_two, mul_assoc, mul_comm,
    mul_left_comm] using h

/-- No row action beats the row equilibrium cost with the column law fixed. -/
theorem row_deviation (x u : ℝ) :
    r * (r + 1) * s ^ 2 / (r * s + r + s) ^ 2 * x ^ 2 ≤
      r * u ^ 2 + (x + u - r / (r * s + r + s) * x) ^ 2 := by
  simpa [Function.update, (feedback_eq hr hs x).2, (riccati_zero hr hs).1, sub_eq_add_neg]
    using cost_le_deviation hr hs .row x (fun _ => u)

/-- No column action beats the column equilibrium cost with the row law fixed. -/
theorem col_deviation (x v : ℝ) :
    s * (s + 1) * r ^ 2 / (r * s + r + s) ^ 2 * x ^ 2 ≤
      s * v ^ 2 + (x - s / (r * s + r + s) * x + v) ^ 2 := by
  simpa [Function.update, (feedback_eq hr hs x).1, (riccati_zero hr hs).2, sub_eq_add_neg]
    using cost_le_deviation hr hs .col x (fun _ => v)

omit hr hs in
/-- With prices one and two the row player contributes twice as much control. -/
theorem asymmetric_gains :
    (game 1 2).gain 0 ((game 1 2).riccati (0 : Fin 1).succ) =
      fromRows (of fun _ _ => 2 / 5) (of fun _ _ => 1 / 5) := by
  rw [gain_eq (by norm_num) (by norm_num)]
  norm_num

omit hr hs in
/-- The same prices give cost coefficients eight and six twenty-fifths. -/
theorem asymmetric_costs :
    (game 1 2).riccati 0 .row 0 0 = 8 / 25 ∧ (game 1 2).riccati 0 .col 0 0 = 6 / 25 := by
  norm_num [(riccati_zero (r := 1) (s := 2) (by norm_num) (by norm_num)).1,
    (riccati_zero (r := 1) (s := 2) (by norm_num) (by norm_num)).2]

end

end GameTheoryLib.Examples.ScalarLQNash

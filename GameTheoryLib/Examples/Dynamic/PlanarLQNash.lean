module

public import GameTheoryLib.Dynamic.LQ.Nash.Existence

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A linear-quadratic game without an equilibrium

Positive semidefinite costs do not suffice for a feedback Nash equilibrium. Each player moves one
coordinate of a state in the plane, and pays the squared effort and one square of a linear function
of the next state. Then the response matrix is singular, and from the state `(1, 0)` the two
best-response equations have no common solution.
-/

namespace GameTheoryLib.Examples.PlanarLQNash

@[expose] public section

open DynamicGame Matrix NashLQGame TwoPlayer

/-- One step of `x⁺ = x + (u, v)`. The row player pays `u² + (x⁺₁ + 2 x⁺₂)²` and the column player
pays `v² + (2 x⁺₁ + x⁺₂)²`. -/
def game : NashLQGame 1 (Fin 2) (Fin 1) (Fin 1) where
  A _ := 1
  B₁ _ := !![1; 0]
  B₂ _ := !![0; 1]
  Q t i := if t = 0 then 0 else if i = .row then !![1, 2; 2, 4] else !![4, 2; 2, 1]
  R₁ _ i := if i = .row then 1 else 0
  R₂ _ i := if i = .col then 1 else 0

/-- The costs satisfy all sign conditions. -/
theorem hasConvexCosts : game.HasConvexCosts where
  state s i := by
    have hsq (v : Matrix (Fin 1) (Fin 2) ℝ) : (vᵀ * v).PosSemidef := by
      simpa using posSemidef_conjTranspose_mul_self v
    have h₁ : (!![1, 2; 2, 4] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      convert hsq !![1, 2] using 1
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
    have h₂ : (!![4, 2; 2, 1] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
      convert hsq !![2, 1] using 1
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
    unfold game
    dsimp only
    split_ifs
    · exact .zero
    exacts [h₁, h₂]
  rowOwn _ := by simpa [game] using PosDef.one
  colOwn _ := by simpa [game] using PosDef.one
  rowCross _ := by simpa [game] using PosSemidef.zero
  colCross _ := by simpa [game] using PosSemidef.zero

/-- From the state `(1, 0)`, the only decision has no Nash equilibrium. -/
theorem not_isNashEquilibrium_stageGame (a : Actions (Fin 1) (Fin 1)) :
    ¬(game.toDynamicGame.stageGame 0 ![1, 0] game.toDynamicGame.terminalCost).IsNashEquilibrium
      a := by
  intro h
  have hQ := hasConvexCosts.state (Fin.last 1)
  have := (game.isNashEquilibrium_iff_stationarity 0 (game.Q (Fin.last 1))
    (fun i => (hQ i).isHermitian)
    ((hasConvexCosts.rowOwn 0).posSemidef.add
      (by simpa using (hQ .row).conjTranspose_mul_mul_same (game.B₁ 0)))
    ((hasConvexCosts.colOwn 0).posSemidef.add
      (by simpa using (hQ .col).conjTranspose_mul_mul_same (game.B₂ 0))) _ a).mp h
  have h₁ := congrFun this (.inl 0)
  have h₂ := congrFun this (.inr 0)
  simp [responseMatrix, rowCurvature, colCurvature, stateLin, game, fromBlocks_mulVec,
    fromRows_mulVec, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
  linarith

/-- The game has no feedback Nash equilibrium, although its costs are positive semidefinite. -/
theorem not_exists_isFeedbackNash : ¬∃ p, game.toDynamicGame.IsFeedbackNash p := by
  rintro ⟨p, hp⟩
  refine not_isNashEquilibrium_stageGame (p 0 ![1, 0]) fun i d => ?_
  change TwoPlayerGame.action (Fin 1 → ℝ) (Fin 1 → ℝ) i at d
  let G := game.toDynamicGame
  let k : History (Fin 2 → ℝ) (Actions (Fin 1) (Fin 1)) (0 : Fin 1).castSucc :=
    ⟨Fin.elim0, ![1, 0]⟩
  let q : Policy (fun t => History (Fin 2 → ℝ) (Actions (Fin 1) (Fin 1)) (t : Fin 1))
      (TwoPlayerGame.action (Fin 1 → ℝ) (Fin 1 → ℝ) i) := fun _ _ => d
  let σ := fun i (t : Fin 1) (k : History (Fin 2 → ℝ) (Actions (Fin 1) (Fin 1)) t) =>
    p t k.state i
  have h : G.costToGo (profileRule fullHistory σ) (0 : Fin 1).castSucc k i ≤
      G.costToGo (profileRule fullHistory (Function.update σ i q))
        (0 : Fin 1).castSucc k i := hp _ k i q
  rw [profileRule_update, costToGo_castSucc, costToGo_castSucc] at h
  change _ + G.costToGo _ (Fin.last 1) _ i ≤ _ + G.costToGo _ (Fin.last 1) _ i at h
  rw [costToGo_last, costToGo_last] at h
  exact h

/-- So the Riccati recursion is not well posed. -/
theorem not_wellPosed : ¬game.WellPosed :=
  fun h => not_exists_isFeedbackNash ⟨_, h.isFeedbackNash⟩

end

end GameTheoryLib.Examples.PlanarLQNash

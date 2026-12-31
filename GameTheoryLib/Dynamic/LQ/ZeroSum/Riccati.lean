module

public import GameTheoryLib.Dynamic.LQ.ZeroSum.Defs
public import GameTheoryLib.Dynamic.Minimax

import GameTheoryLib.MathlibExtras.SchurComplement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Riccati recursion from quadratic continuation saddles

The stationarity equations give a right inverse for the state-space matrix
`Λ` by taking the uncontrolled transition to be the identity. Thus the
Riccati update and both gains follow from the static saddle without assuming
that the state weight or the transition matrix is invertible.
-/

namespace GameTheoryLib.ZeroSumLQGame

public section

open MathlibExtras Matrix ZeroSumGame

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq p] (G : ZeroSumLQGame T n m p) (γ : ℝ) (t : Fin T) {P : Matrix n n ℝ}

/-- Expanding the quadratic cost of the next state gives exactly the static
state-dependent game, including the control-disturbance cross term. -/
theorem continuationGame_eq (hP : P.IsSymm) (x : n → ℝ) :
    (G.toDynamicGame γ).continuationGame t x (fun y => y ⬝ᵥ P *ᵥ y) =
      ((G.stageGame γ t P).atState x).toZeroSumGame := by
  unfold DynamicGame.continuationGame QuadraticGame.toZeroSumGame
  refine congrArg ZeroSumGame.mk ?_
  funext u w
  simp only [toDynamicGame, outputSq, stageGame, curvature,
    StateQuadraticGame.atState, QuadraticGame.cost, add_mulVec,
    sub_mulVec, Matrix.smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm ((G.B t)ᵀ *ᵥ _) u, dotProduct_comm ((G.D t)ᵀ *ᵥ _) w]
  simp only [dotProduct_mulVec _ (G.A t)ᵀ, dotProduct_mulVec _ (G.B t)ᵀ,
    dotProduct_mulVec _ (G.D t)ᵀ, vecMul_transpose,
    hP.dotProduct_mulVec_comm (x := G.A t *ᵥ x) (y := G.B t *ᵥ u),
    hP.dotProduct_mulVec_comm (x := G.A t *ᵥ x) (y := G.D t *ᵥ w),
    hP.dotProduct_mulVec_comm (x := G.D t *ᵥ w) (y := G.B t *ᵥ u)]
  ring

variable {G γ t}

omit [Fintype m] [Fintype p] in
/-- The extra control curvature is positive semidefinite by congruence. -/
theorem rowQuad_posDef (hR : (G.R t).PosDef) (hP : P.PosSemidef) :
    (G.stageGame γ t P).rowQuad.PosDef :=
  hR.add_posSemidef (posSemidef_transpose_mul_mul_same hP (G.B t))

variable [DecidableEq m]

private noncomputable def closedLoop (G : ZeroSumLQGame T n m p) (γ : ℝ) (t : Fin T)
    (P : Matrix n n ℝ) : Matrix n n ℝ :=
  G.A t + G.B t * (G.stageGame γ t P).rowGain + G.D t * (G.stageGame γ t P).colGain

private theorem rowGain_closedLoop (hR : (G.R t).PosDef) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    (G.stageGame γ t P).rowGain =
      -((G.R t)⁻¹ * ((G.B t)ᵀ * P * G.closedLoop γ t P)) := by
  have h := (G.stageGame γ t P).rowQuad_mul_rowGain_add (rowQuad_posDef hR hP) hS
  have he : G.R t * (G.stageGame γ t P).rowGain + (G.B t)ᵀ * P * G.closedLoop γ t P = 0 := by
    simp only [closedLoop, stageGame, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc] at h ⊢
    rw [← h]
    abel
  rw [add_eq_zero_iff_eq_neg] at he
  rw [← Matrix.mul_neg, ← he, nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).mp hR.isUnit)]

private theorem colGain_closedLoop (hγ : γ ≠ 0) (hR : (G.R t).PosDef) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    (G.stageGame γ t P).colGain =
      (γ ^ 2)⁻¹ • ((G.D t)ᵀ * P * G.closedLoop γ t P) := by
  have h := (G.stageGame γ t P).cross_transpose_mul_rowGain_sub (rowQuad_posDef hR hP) hS
  have he : (G.D t)ᵀ * P * G.closedLoop γ t P - γ ^ 2 • (G.stageGame γ t P).colGain = 0 := by
    simp only [closedLoop, stageGame, curvature, transpose_mul, transpose_transpose,
      hP.isHermitian.isSymm.eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_add, Matrix.mul_assoc] at h ⊢
    rw [← h]
    abel
  rw [sub_eq_zero.mp he, inv_smul_smul₀ (pow_ne_zero 2 hγ)]

variable [DecidableEq n]

private theorem lambda_mul_closedLoop (hγ : γ ≠ 0) (hR : (G.R t).PosDef) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    G.lambda γ t P * G.closedLoop γ t P = G.A t := by
  have he := congrArg (fun U => G.A t + G.B t * U + G.D t * (G.stageGame γ t P).colGain)
    (rowGain_closedLoop hR hP hS)
  change G.closedLoop γ t P = G.A t + G.B t * _ + G.D t * _ at he
  rw [colGain_closedLoop hγ hR hP hS] at he
  rw [lambda, Matrix.add_mul, Matrix.one_mul]
  conv => lhs; lhs; rw [he]
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_neg]
  abel

/-- The state-space matrix is invertible under the one-step curvature test.
Choosing `A = I` gives a right inverse even when the actual `A` is singular.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(ii). -/
theorem isUnit_lambda (hγ : γ ≠ 0) (hR : (G.R t).PosDef) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) : IsUnit (G.lambda γ t P) := by
  let H := { G with A := fun _ => 1 }
  exact isUnit_iff_exists_inv.mpr
    ⟨H.closedLoop γ t P, lambda_mul_closedLoop (G := H) (t := t) (P := P) hγ hR hP hS⟩

private theorem closedLoop_eq (hγ : γ ≠ 0) (hR : (G.R t).PosDef) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    G.closedLoop γ t P = (G.lambda γ t P)⁻¹ * G.A t := by
  rw [← lambda_mul_closedLoop hγ hR hP hS, nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).mp (isUnit_lambda hγ hR hP hS))]

/-- The state-space update is the Schur-complement value matrix of the
static continuation saddle.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.2, (3.4a). -/
theorem valueMatrix_eq (hγ : γ ≠ 0) (hR : (G.R t).PosDef) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    (G.stageGame γ t P).valueMatrix =
      G.Q t.castSucc + (G.A t)ᵀ * P * (G.lambda γ t P)⁻¹ * G.A t := by
  rw [Matrix.mul_assoc _ (G.lambda γ t P)⁻¹, ← closedLoop_eq hγ hR hP hS,
    StateQuadraticGame.valueMatrix_eq_add_gains]
  simp only [closedLoop, stageGame, transpose_mul, transpose_transpose, hP.isHermitian.isSymm.eq,
    Matrix.mul_add, Matrix.mul_assoc, add_assoc]

/-- One backward step keeps the Riccati matrix positive semidefinite. With zero disturbance the
stage cost and the future cost are both nonnegative.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(i). -/
theorem posSemidef_riccati_castSucc (hγ : γ ≠ 0) (hQ : (G.Q t.castSucc).PosSemidef)
    (hR : (G.R t).PosDef) (hP : (G.riccati γ t.succ).PosSemidef)
    (hS : (G.curvature γ t (G.riccati γ t.succ)).PosDef) : (G.riccati γ t.castSucc).PosSemidef := by
  rw [riccati_castSucc, ← valueMatrix_eq hγ hR hP hS]
  apply StateQuadraticGame.posSemidef_valueMatrix_of_nonneg_zero
    _ (rowQuad_posDef hR hP) hS
    (hQ.add (posSemidef_transpose_mul_mul_same hP (G.A t))).isHermitian.isSymm
  intro x u
  rw [← QuadraticGame.toZeroSumGame_cost, ← G.continuationGame_eq γ t hP.isHermitian.isSymm]
  simp only [DynamicGame.continuationGame, toDynamicGame, outputSq, dotProduct_zero,
    mul_zero, sub_zero]
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x
  · simpa only [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg u
  · simpa only [star_trivial] using hP.dotProduct_mulVec_nonneg
      (G.A t *ᵥ x + G.B t *ᵥ u + G.D t *ᵥ 0)

namespace WellPosed

variable (h : G.WellPosed γ)
include h

/-- All the Riccati matrices are symmetric positive semidefinite.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(i). -/
theorem posSemidef_riccati (s : Fin (T + 1)) : (G.riccati γ s).PosSemidef := by
  induction s using Fin.reverseInduction with
  | last => rw [riccati_last]; exact h.state _
  | cast t ih =>
    exact posSemidef_riccati_castSucc h.level.ne' (h.state _) (h.control t) ih (h.disturbance t)

/-- Each backward step has an invertible state-space matrix. -/
theorem lambda_isUnit (t : Fin T) : IsUnit (G.lambda γ t (G.riccati γ t.succ)) :=
  isUnit_lambda h.level.ne' (h.control t) (h.posSemidef_riccati t.succ) (h.disturbance t)

/-- The Riccati update coincides with the value matrix at every decision. -/
theorem riccati_eq_valueMatrix (t : Fin T) :
    G.riccati γ t.castSucc = (G.stageGame γ t (G.riccati γ t.succ)).valueMatrix := by
  rw [riccati_castSucc, valueMatrix_eq h.level.ne' (h.control t) (h.posSemidef_riccati t.succ)
    (h.disturbance t)]

/-- Closed form of the minimizing feedback gain with general control weights.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(ii), (3.8). -/
theorem controlGain_eq (t : Fin T) :
    G.controlGain γ t = -((G.R t)⁻¹ * (G.B t)ᵀ * G.riccati γ t.succ *
      (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t) := by
  have hP := h.posSemidef_riccati t.succ
  rw [controlGain, rowGain_closedLoop (h.control t) hP (h.disturbance t),
    closedLoop_eq h.level.ne' (h.control t) hP (h.disturbance t)]
  simp only [Matrix.mul_assoc]

/-- Closed form of the maximizing feedback gain.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(ii), (3.9). -/
theorem disturbanceGain_eq (t : Fin T) :
    G.disturbanceGain γ t = (γ ^ 2)⁻¹ • ((G.D t)ᵀ * G.riccati γ t.succ *
      (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t) := by
  have hP := h.posSemidef_riccati t.succ
  rw [disturbanceGain, colGain_closedLoop h.level.ne' (h.control t) hP (h.disturbance t),
    closedLoop_eq h.level.ne' (h.control t) hP (h.disturbance t)]
  simp only [Matrix.mul_assoc]

end WellPosed

end

end GameTheoryLib.ZeroSumLQGame

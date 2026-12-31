module

public import GameTheoryLib.NormalForm.ZeroSum.Quadratic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic

import GameTheoryLib.MathlibExtras.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# State-parameterized quadratic zero-sum games

State-parameterized quadratic zero-sum games on `n → ℝ` with cost
`uᵀ R u - wᵀ S w + 2 uᵀ M w + 2 (L_u x)ᵀ u + 2 (L_w x)ᵀ w + xᵀ Q x`,
where `u` minimizes cost and `w` maximizes cost.

Under strict convexity in `u` (`R ≻ 0`) and strict concavity in `w` (`S ≻ 0`),
the unique pure saddle actions are linear feedback laws `u⋆(x) = G_u x` and
`w⋆(x) = G_w x`, and the optimal saddle value is the symmetric quadratic form
`xᵀ V x` (`valueMatrix`). When zero-disturbance costs are nonnegative, `V` is
positive semidefinite, providing the one-stage algebraic engine for
finite-horizon LQ Riccati recursions.
-/

namespace GameTheoryLib.ZeroSumGame

@[expose] public section

open MathlibExtras Matrix

universe w u v

/-- A state-parameterized quadratic zero-sum game on state space `n → ℝ` with
cost `uᵀ R u - wᵀ S w + 2 uᵀ M w + 2 (L_u x)ᵀ u + 2 (L_w x)ᵀ w + xᵀ Q x`.
This packages the linear state-feedback gains and quadratic value matrix reused
at each step of a finite-horizon zero-sum LQ Riccati recursion.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
structure StateQuadraticGame (n : Type w) (m : Type u) (p : Type v) where
  /-- Quadratic curvature matrix `R` for the minimizing player `u`. -/
  rowQuad : Matrix m m ℝ
  /-- Quadratic curvature matrix `S` for the maximizing player `w` (entering as `-wᵀ S w`). -/
  colQuad : Matrix p p ℝ
  /-- Cross-term coupling matrix `M` between `u` and `w` (entering as `2 uᵀ M w`). -/
  cross : Matrix m p ℝ
  /-- State-to-minimizer linear coupling `L_u` (entering as `2 (L_u x)ᵀ u`). -/
  rowState : Matrix m n ℝ
  /-- State-to-maximizer linear coupling `L_w` (entering as `2 (L_w x)ᵀ w`). -/
  colState : Matrix p n ℝ
  /-- Quadratic state cost matrix `Q` (entering as `xᵀ Q x`). -/
  stateQuad : Matrix n n ℝ

namespace StateQuadraticGame

variable {n : Type w} {m : Type u} {p : Type v} (G : StateQuadraticGame n m p)

/-- Two state-parameterized quadratic games are equal if all six coefficient matrices agree. -/
@[ext (iff := false)]
theorem ext {G₁ G₂ : StateQuadraticGame n m p}
    (hrowQuad : G₁.rowQuad = G₂.rowQuad) (hcolQuad : G₁.colQuad = G₂.colQuad)
    (hcross : G₁.cross = G₂.cross) (hrowState : G₁.rowState = G₂.rowState)
    (hcolState : G₁.colState = G₂.colState) (hstateQuad : G₁.stateQuad = G₂.stateQuad) :
    G₁ = G₂ := by
  cases G₁; cases G₂
  cases hrowQuad; cases hcolQuad; cases hcross; cases hrowState; cases hcolState; cases hstateQuad
  rfl

/-- Fix a state vector `x : n → ℝ` to obtain a static `QuadraticGame`. -/
def atState [Fintype n] (x : n → ℝ) : QuadraticGame m p where
  rowQuad := G.rowQuad
  colQuad := G.colQuad
  cross := G.cross
  rowLin := G.rowState *ᵥ x
  colLin := G.colState *ᵥ x
  const := x ⬝ᵥ G.stateQuad *ᵥ x

/-- The state-independent block saddle matrix `[[R, M], [Mᵀ, -S]]`. -/
def saddleMatrix : Matrix (m ⊕ p) (m ⊕ p) ℝ :=
  fromBlocks G.rowQuad G.cross G.crossᵀ (-G.colQuad)

/-- The vertically stacked state-coupling matrix `[L_u; L_w]`. -/
def stateLin : Matrix (m ⊕ p) n ℝ :=
  of (Sum.elim G.rowState G.colState)

@[simp]
theorem atState_saddleMatrix [Fintype n] (x : n → ℝ) :
    (G.atState x).saddleMatrix = G.saddleMatrix := rfl

section Feedback

variable [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

/-- Joint linear state-feedback gain matrix `-K⁻¹ [L_u; L_w]`. -/
noncomputable def jointGain : Matrix (m ⊕ p) n ℝ :=
  -(G.saddleMatrix⁻¹ * G.stateLin)

/-- Minimizer's linear state-feedback gain matrix `G_u : Matrix m n ℝ`. -/
noncomputable def rowGain : Matrix m n ℝ :=
  of fun i j => G.jointGain (Sum.inl i) j

/-- Maximizer's linear state-feedback gain matrix `G_w : Matrix p n ℝ`. -/
noncomputable def colGain : Matrix p n ℝ :=
  of fun j k => G.jointGain (Sum.inr j) k

/-- Quadratic value matrix `Q - [L_u; L_w]ᵀ K⁻¹ [L_u; L_w]` characterizing the
optimal saddle value as a quadratic form in the state `x`. -/
noncomputable def valueMatrix : Matrix n n ℝ :=
  G.stateQuad - G.stateLinᵀ * G.saddleMatrix⁻¹ * G.stateLin

/-- Vertically stacking `rowGain` and `colGain` recovers `jointGain`. -/
theorem sumElim_gains : of (Sum.elim G.rowGain G.colGain) = G.jointGain := by
  ext (_ | _) _ <;> rfl

/-- The value matrix also equals `Q + L_uᵀ G_u + L_wᵀ G_w`. -/
theorem valueMatrix_eq_add_gains :
    G.valueMatrix = G.stateQuad + G.rowStateᵀ * G.rowGain + G.colStateᵀ * G.colGain := by
  have hprod :
      -(G.stateLinᵀ * G.saddleMatrix⁻¹ * G.stateLin) =
        G.rowStateᵀ * G.rowGain + G.colStateᵀ * G.colGain := by
    rw [← transpose_of_sumElim_mul_of_sumElim, sumElim_gains, jointGain, Matrix.mul_neg,
      Matrix.mul_assoc]
    rfl
  rw [valueMatrix, sub_eq_add_neg, hprod, add_assoc]

/-- The value matrix is symmetric whenever `R`, `S`, and `Q` are symmetric.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem isSymm_valueMatrix (hR : G.rowQuad.IsSymm) (hS : G.colQuad.IsSymm)
    (hQ : G.stateQuad.IsSymm) : G.valueMatrix.IsSymm := by
  have hK : G.saddleMatrix.IsSymm := IsSymm.fromBlocks hR rfl hS.neg
  have hconj : (G.stateLinᵀ * G.saddleMatrix⁻¹ * G.stateLin).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hK.inv.eq, Matrix.mul_assoc]
  exact hQ.sub hconj

/-- Matrix stationarity equation `R G_u + M G_w + L_u = 0` for the feedback gains. -/
theorem rowQuad_mul_rowGain_add (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.rowQuad * G.rowGain + G.cross * G.colGain + G.rowState = 0 := by
  have hK : IsUnit G.saddleMatrix := isUnit_fromBlocks_neg hR hS G.cross
  have hmat : G.saddleMatrix * G.jointGain + G.stateLin = 0 := by
    rw [jointGain, Matrix.mul_neg, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hK), Matrix.one_mul, neg_add_cancel]
  rw [← G.sumElim_gains, saddleMatrix, fromBlocks_mul_of_sumElim, stateLin] at hmat
  ext i j
  have hij := congrFun (congrFun hmat (Sum.inl i)) j
  exact hij

/-- Matrix stationarity equation `Mᵀ G_u - S G_w + L_w = 0` for the feedback gains. -/
theorem cross_transpose_mul_rowGain_sub (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.crossᵀ * G.rowGain - G.colQuad * G.colGain + G.colState = 0 := by
  have hK : IsUnit G.saddleMatrix := isUnit_fromBlocks_neg hR hS G.cross
  have hmat : G.saddleMatrix * G.jointGain + G.stateLin = 0 := by
    rw [jointGain, Matrix.mul_neg, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hK), Matrix.one_mul, neg_add_cancel]
  rw [← G.sumElim_gains, saddleMatrix, fromBlocks_mul_of_sumElim, stateLin] at hmat
  ext i j
  have hij : (G.crossᵀ * G.rowGain + -G.colQuad * G.colGain) i j + G.colState i j = 0 :=
    congrFun (congrFun hmat (Sum.inr i)) j
  simpa only [Matrix.neg_mul, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.zero_apply, sub_eq_add_neg] using hij

variable [Fintype n]

/-- At every state `x`, the joint saddle action is linear in `x` via `G.jointGain`. -/
theorem atState_saddlePair (x : n → ℝ) :
    (G.atState x).saddlePair = G.jointGain *ᵥ x := by
  rw [QuadraticGame.saddlePair, atState_saddleMatrix, jointGain, neg_mulVec, ← mulVec_mulVec]
  congr 2
  exact (of_sumElim_mulVec G.rowState G.colState x).symm

/-- At every state `x`, the minimizing saddle action is linear in `x`: `u⋆(x) = G_u x`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem atState_saddleRow (x : n → ℝ) :
    (G.atState x).saddleRow = G.rowGain *ᵥ x := by
  ext i
  have h := congrFun (G.atState_saddlePair x) (Sum.inl i)
  simpa only [QuadraticGame.saddleRow, Function.comp_apply, mulVec, dotProduct, rowGain,
    of_apply] using h

/-- At every state `x`, the maximizing saddle action is linear in `x`: `w⋆(x) = G_w x`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem atState_saddleCol (x : n → ℝ) :
    (G.atState x).saddleCol = G.colGain *ᵥ x := by
  ext j
  have h := congrFun (G.atState_saddlePair x) (Sum.inr j)
  simpa only [QuadraticGame.saddleCol, Function.comp_apply, mulVec, dotProduct, colGain,
    of_apply] using h

/-- At every state `x`, `(G.rowGain *ᵥ x, G.colGain *ᵥ x)` is the unique pure saddle
point of `G.atState x`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem isSaddlePoint_atState_iff (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (x : n → ℝ) (u : m → ℝ) (w : p → ℝ) :
    (G.atState x).toZeroSumGame.IsSaddlePoint u w ↔
      u = G.rowGain *ᵥ x ∧ w = G.colGain *ᵥ x := by
  rw [(G.atState x).isSaddlePoint_iff hR hS u w, G.atState_saddleRow x, G.atState_saddleCol x]

/-- The linear feedback pair `(G.rowGain *ᵥ x, G.colGain *ᵥ x)` forms a saddle point
at every state `x`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem isSaddlePoint_gains (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) (x : n → ℝ) :
    (G.atState x).toZeroSumGame.IsSaddlePoint (G.rowGain *ᵥ x) (G.colGain *ᵥ x) :=
  (G.isSaddlePoint_atState_iff hR hS x _ _).mpr ⟨rfl, rfl⟩

/-- At every state `x`, the optimal saddle value is the quadratic form
`x ⬝ᵥ G.valueMatrix *ᵥ x`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem cost_gains_eq_dotProduct_valueMatrix (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (x : n → ℝ) :
    (G.atState x).cost (G.rowGain *ᵥ x) (G.colGain *ᵥ x) = x ⬝ᵥ G.valueMatrix *ᵥ x := by
  rw [← G.atState_saddleRow x, ← G.atState_saddleCol x,
    (G.atState x).cost_saddleRow_saddleCol_eq_sub_inv hR hS]
  change x ⬝ᵥ G.stateQuad *ᵥ x -
      Sum.elim (G.rowState *ᵥ x) (G.colState *ᵥ x) ⬝ᵥ
        G.saddleMatrix⁻¹ *ᵥ Sum.elim (G.rowState *ᵥ x) (G.colState *ᵥ x) =
      x ⬝ᵥ (G.stateQuad - G.stateLinᵀ * G.saddleMatrix⁻¹ * G.stateLin) *ᵥ x
  have hL : Sum.elim (G.rowState *ᵥ x) (G.colState *ᵥ x) = G.stateLin *ᵥ x :=
    (of_sumElim_mulVec G.rowState G.colState x).symm
  rw [hL, sub_mulVec, dotProduct_sub, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec x G.stateLinᵀ, vecMul_transpose]

/-- The saddle value as a function of the state `x` coincides with Mathlib's
`QuadraticForm` induced by `G.valueMatrix`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem cost_gains_eq_toQuadraticForm' [DecidableEq n] (hR : G.rowQuad.PosDef)
    (hS : G.colQuad.PosDef) (x : n → ℝ) :
    (G.atState x).cost (G.rowGain *ᵥ x) (G.colGain *ᵥ x) = G.valueMatrix.toQuadraticForm' x := by
  rw [G.cost_gains_eq_dotProduct_valueMatrix hR hS x, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']

/-- If the zero-disturbance cost `(G.atState x).cost u 0` is nonnegative for all
states `x` and controls `u`, then the symmetric value matrix `G.valueMatrix` is
positive semidefinite. This directly propagates positive semidefiniteness
backward along LQ Riccati recursions.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 3. -/
theorem posSemidef_valueMatrix_of_nonneg_zero (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (hQ : G.stateQuad.IsSymm) (hzero : ∀ x u, 0 ≤ (G.atState x).cost u 0) :
    G.valueMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr
      (G.isSymm_valueMatrix hR.isHermitian.isSymm hS.isHermitian.isSymm hQ))
    fun x => ?_
  simp only [star_trivial]
  rw [← G.cost_gains_eq_dotProduct_valueMatrix hR hS x]
  have hsad := G.isSaddlePoint_gains hR hS x (G.rowGain *ᵥ x) 0
  exact (hzero x (G.rowGain *ᵥ x)).trans hsad

end Feedback

end StateQuadraticGame

end

end GameTheoryLib.ZeroSumGame

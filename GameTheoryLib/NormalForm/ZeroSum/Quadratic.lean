module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Order.Bounds.Defs

import GameTheoryLib.MathlibExtras.QuadraticOptimization
import GameTheoryLib.MathlibExtras.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex–concave quadratic zero-sum games

Cost-form zero-sum games on unconstrained coordinate spaces `(m → ℝ) × (p → ℝ)`
with quadratic cost
`J(u, w) = uᵀ R u - wᵀ S w + 2 uᵀ M w + 2 rᵀ u + 2 sᵀ w + c`,
where `u` minimizes cost and `w` maximizes cost.

The minimizing player's quadratic curvature `rowQuad` (`R`) enters with a plus
sign and the maximizing player's curvature `colQuad` (`S`) enters with a minus
sign, so `R.PosDef` and `S.PosDef` express strict convexity in `u` and strict
concavity in `w`. Under these conditions the block saddle matrix
`fromBlocks R M Mᵀ (-S)` is invertible via the positive definite Schur
complement `S + Mᵀ R⁻¹ M`, giving a unique pure saddle point and closed-form
saddle value. For state-parameterized problems (`StateQuadraticGame`), both
saddle actions are linear feedback laws in the state and the saddle value is a
symmetric quadratic form, providing the one-stage algebraic engine for
finite-horizon LQ Riccati recursions.
-/

namespace GameTheoryLib.ZeroSumGame

@[expose] public section

open Matrix

/-- A static zero-sum game with quadratic cost
`u ⬝ᵥ R *ᵥ u - w ⬝ᵥ S *ᵥ w + 2 * (u ⬝ᵥ M *ᵥ w) + 2 * (r ⬝ᵥ u) + 2 * (s ⬝ᵥ w) + c`
on unconstrained real coordinate spaces `(m → ℝ) × (p → ℝ)`. The row player
minimizes cost and the column player maximizes cost; `colQuad` enters with a
negative sign so `colQuad.PosDef` means strict concavity in `w`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
structure QuadraticGame (m : Type u) (p : Type v) where
  /-- Quadratic curvature matrix `R` for the minimizing player `u`. -/
  rowQuad : Matrix m m ℝ
  /-- Quadratic curvature matrix `S` for the maximizing player `w` (entering as `-wᵀ S w`). -/
  colQuad : Matrix p p ℝ
  /-- Cross-term coupling matrix `M` between `u` and `w` (entering as `2 uᵀ M w`). -/
  cross : Matrix m p ℝ
  /-- Linear cost vector `r` for the minimizing player (entering as `2 rᵀ u`). -/
  rowLin : m → ℝ
  /-- Linear cost vector `s` for the maximizing player (entering as `2 sᵀ w`). -/
  colLin : p → ℝ
  /-- Constant cost offset `c`. -/
  const : ℝ

namespace QuadraticGame

variable {m : Type u} {p : Type v}

/-- The block saddle matrix `[[R, M], [Mᵀ, -S]]` associated with a quadratic zero-sum game. -/
def saddleMatrix (G : QuadraticGame m p) : Matrix (m ⊕ p) (m ⊕ p) ℝ :=
  fromBlocks G.rowQuad G.cross G.crossᵀ (-G.colQuad)

/-- The saddle matrix is symmetric whenever both diagonal curvature blocks are symmetric. -/
theorem isSymm_saddleMatrix {G : QuadraticGame m p}
    (hR : G.rowQuad.IsSymm) (hS : G.colQuad.IsSymm) :
    G.saddleMatrix.IsSymm :=
  IsSymm.fromBlocks hR rfl hS.neg

section Cost

variable [Fintype m] [Fintype p] (G : QuadraticGame m p)

/-- Evaluate the quadratic cost `J(u, w)` at action pair `(u, w)`. -/
def cost (u : m → ℝ) (w : p → ℝ) : ℝ :=
  u ⬝ᵥ G.rowQuad *ᵥ u - w ⬝ᵥ G.colQuad *ᵥ w + 2 * (u ⬝ᵥ G.cross *ᵥ w) +
    2 * (G.rowLin ⬝ᵥ u) + 2 * (G.colLin ⬝ᵥ w) + G.const

/-- View a quadratic zero-sum game as a general cost-form `ZeroSumGame`. -/
def toZeroSumGame : ZeroSumGame (m → ℝ) (p → ℝ) ℝ where
  cost := G.cost

@[simp]
theorem toZeroSumGame_cost : G.toZeroSumGame.cost = G.cost := rfl

/-- The quadratic cost equals the joint block quadratic form defined by `G.saddleMatrix`. -/
theorem cost_eq_block (u : m → ℝ) (w : p → ℝ) :
    G.cost u w =
      Sum.elim u w ⬝ᵥ G.saddleMatrix *ᵥ Sum.elim u w +
        2 * (Sum.elim G.rowLin G.colLin ⬝ᵥ Sum.elim u w) + G.const := by
  have hcross : w ⬝ᵥ G.crossᵀ *ᵥ u = u ⬝ᵥ G.cross *ᵥ w := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [cost, saddleMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    dotProduct_sumElim, dotProduct_add, neg_mulVec, dotProduct_neg, hcross]
  ring

/-- Isolate the minimizing player's quadratic objective for a fixed column action `w`. -/
theorem cost_eq_row_quadratic (u : m → ℝ) (w : p → ℝ) :
    G.cost u w =
      u ⬝ᵥ G.rowQuad *ᵥ u + 2 * ((G.cross *ᵥ w + G.rowLin) ⬝ᵥ u) +
        (-(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * (G.colLin ⬝ᵥ w) + G.const) := by
  simp only [cost, add_dotProduct, dotProduct_comm (G.cross *ᵥ w) u]
  ring

/-- Isolate the maximizing player's quadratic objective for a fixed row action `u`. -/
theorem cost_eq_col_quadratic (u : m → ℝ) (w : p → ℝ) :
    G.cost u w =
      -(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * ((G.crossᵀ *ᵥ u + G.colLin) ⬝ᵥ w) +
        (u ⬝ᵥ G.rowQuad *ᵥ u + 2 * (G.rowLin ⬝ᵥ u) + G.const) := by
  have hcross : (G.crossᵀ *ᵥ u) ⬝ᵥ w = u ⬝ᵥ G.cross *ᵥ w := by
    rw [mulVec_transpose, dotProduct_mulVec]
  simp only [cost, add_dotProduct, hcross]
  ring

/-- The block linear stationarity system splits into the two player stationarity equations. -/
theorem saddleMatrix_mulVec_add_eq_zero_iff (u : m → ℝ) (w : p → ℝ) :
    G.saddleMatrix *ᵥ Sum.elim u w + Sum.elim G.rowLin G.colLin = 0 ↔
      G.rowQuad *ᵥ u + G.cross *ᵥ w + G.rowLin = 0 ∧
        G.crossᵀ *ᵥ u - G.colQuad *ᵥ w + G.colLin = 0 := by
  simp only [saddleMatrix, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, neg_mulVec,
    ← sub_eq_add_neg, funext_iff, Pi.add_apply, Pi.zero_apply, Sum.forall, Sum.elim_inl,
    Sum.elim_inr]

/-- At any stationary pair `(u, w)`, the quadratic cost simplifies to `c + rᵀ u + sᵀ w`. -/
theorem cost_eq_of_stationarity {u : m → ℝ} {w : p → ℝ}
    (hu : G.rowQuad *ᵥ u + G.cross *ᵥ w + G.rowLin = 0)
    (hw : G.crossᵀ *ᵥ u - G.colQuad *ᵥ w + G.colLin = 0) :
    G.cost u w = G.const + G.rowLin ⬝ᵥ u + G.colLin ⬝ᵥ w := by
  have h1 : u ⬝ᵥ (G.rowQuad *ᵥ u + G.cross *ᵥ w + G.rowLin) = 0 := by rw [hu, dotProduct_zero]
  have h2 : w ⬝ᵥ (G.crossᵀ *ᵥ u - G.colQuad *ᵥ w + G.colLin) = 0 := by rw [hw, dotProduct_zero]
  have hcross : w ⬝ᵥ G.crossᵀ *ᵥ u = u ⬝ᵥ G.cross *ᵥ w := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  simp only [dotProduct_add, dotProduct_sub, hcross, dotProduct_comm u G.rowLin,
    dotProduct_comm w G.colLin] at h1 h2
  unfold cost
  linarith

/-- Completing the square in `u` around a stationary row action `uStar` expresses
unilateral row deviation cost as `(u - uStar)ᵀ R (u - uStar)`. -/
theorem cost_sub_of_stationarity_left (hR : G.rowQuad.IsSymm) {uStar : m → ℝ} {wStar : p → ℝ}
    (hu : G.rowQuad *ᵥ uStar + G.cross *ᵥ wStar + G.rowLin = 0) (u : m → ℝ) :
    G.cost u wStar - G.cost uStar wStar = (u - uStar) ⬝ᵥ G.rowQuad *ᵥ (u - uStar) := by
  have hstat : G.rowQuad *ᵥ uStar + (G.cross *ᵥ wStar + G.rowLin) = 0 := by
    rwa [← add_assoc]
  rw [G.cost_eq_row_quadratic u wStar, G.cost_eq_row_quadratic uStar wStar,
    complete_square_of_mulVec_add_eq_zero hR hstat _ u,
    complete_square_of_mulVec_add_eq_zero hR hstat _ uStar,
    sub_self, mulVec_zero, dotProduct_zero, zero_add]
  ring

/-- Completing the square in `w` around a stationary column action `wStar` expresses
unilateral column deviation cost as `-(w - wStar)ᵀ S (w - wStar)`. -/
theorem cost_sub_of_stationarity_right (hS : G.colQuad.IsSymm) {uStar : m → ℝ} {wStar : p → ℝ}
    (hw : G.crossᵀ *ᵥ uStar - G.colQuad *ᵥ wStar + G.colLin = 0) (w : p → ℝ) :
    G.cost uStar w - G.cost uStar wStar = -((w - wStar) ⬝ᵥ G.colQuad *ᵥ (w - wStar)) := by
  have hstat : G.colQuad *ᵥ wStar + (-(G.crossᵀ *ᵥ uStar + G.colLin)) = 0 := by
    ext j
    have hj := congrFun hw j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    linarith
  have hsq (y : p → ℝ) :
      -(y ⬝ᵥ G.colQuad *ᵥ y) + 2 * ((G.crossᵀ *ᵥ uStar + G.colLin) ⬝ᵥ y) =
        -(y ⬝ᵥ G.colQuad *ᵥ y + 2 * ((-(G.crossᵀ *ᵥ uStar + G.colLin)) ⬝ᵥ y) + 0) := by
    simp only [neg_dotProduct]
    ring
  rw [G.cost_eq_col_quadratic uStar w, G.cost_eq_col_quadratic uStar wStar]
  have hdiff :
      (-(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * ((G.crossᵀ *ᵥ uStar + G.colLin) ⬝ᵥ w) +
          (uStar ⬝ᵥ G.rowQuad *ᵥ uStar + 2 * (G.rowLin ⬝ᵥ uStar) + G.const)) -
        (-(wStar ⬝ᵥ G.colQuad *ᵥ wStar) + 2 * ((G.crossᵀ *ᵥ uStar + G.colLin) ⬝ᵥ wStar) +
          (uStar ⬝ᵥ G.rowQuad *ᵥ uStar + 2 * (G.rowLin ⬝ᵥ uStar) + G.const)) =
        (-(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * ((G.crossᵀ *ᵥ uStar + G.colLin) ⬝ᵥ w)) -
        (-(wStar ⬝ᵥ G.colQuad *ᵥ wStar) + 2 * ((G.crossᵀ *ᵥ uStar + G.colLin) ⬝ᵥ wStar)) := by
    ring
  rw [hdiff, hsq w, hsq wStar,
    complete_square_of_mulVec_add_eq_zero hS hstat 0 w,
    complete_square_of_mulVec_add_eq_zero hS hstat 0 wStar,
    sub_self, mulVec_zero, dotProduct_zero, zero_add]
  ring

/-- For a convex–concave quadratic game (`rowQuad.PosSemidef` and `colQuad.PosSemidef`),
saddle points are characterized exactly by the linear stationarity equations. This
includes singular boundary regimes where `rowQuad` or `colQuad` is only semidefinite. -/
theorem isSaddlePoint_iff_stationarity (hR : G.rowQuad.PosSemidef) (hS : G.colQuad.PosSemidef)
    (u : m → ℝ) (w : p → ℝ) :
    G.toZeroSumGame.IsSaddlePoint u w ↔
      G.rowQuad *ᵥ u + G.cross *ᵥ w + G.rowLin = 0 ∧
        G.crossᵀ *ᵥ u - G.colQuad *ᵥ w + G.colLin = 0 := by
  rw [ZeroSumGame.isSaddlePoint_iff]
  simp only [toZeroSumGame_cost]
  constructor
  · rintro ⟨hmin, hmax⟩
    have hmin' : ∀ u',
        u ⬝ᵥ G.rowQuad *ᵥ u + 2 * ((G.cross *ᵥ w + G.rowLin) ⬝ᵥ u) +
            (-(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * (G.colLin ⬝ᵥ w) + G.const) ≤
          u' ⬝ᵥ G.rowQuad *ᵥ u' + 2 * ((G.cross *ᵥ w + G.rowLin) ⬝ᵥ u') +
            (-(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * (G.colLin ⬝ᵥ w) + G.const) := by
      intro u'
      simpa only [← G.cost_eq_row_quadratic] using hmin u'
    have hmax' : ∀ w',
        -(w' ⬝ᵥ G.colQuad *ᵥ w') + 2 * ((G.crossᵀ *ᵥ u + G.colLin) ⬝ᵥ w') +
            (u ⬝ᵥ G.rowQuad *ᵥ u + 2 * (G.rowLin ⬝ᵥ u) + G.const) ≤
          -(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * ((G.crossᵀ *ᵥ u + G.colLin) ⬝ᵥ w) +
            (u ⬝ᵥ G.rowQuad *ᵥ u + 2 * (G.rowLin ⬝ᵥ u) + G.const) := by
      intro w'
      simpa only [← G.cost_eq_col_quadratic] using hmax w'
    have hu := (isGlobalMin_quadratic_iff_mulVec_add_eq_zero hR).mp hmin'
    have hw := (isGlobalMax_neg_quadratic_iff_mulVec_eq hS).mp hmax'
    refine ⟨?_, ?_⟩
    · rwa [add_assoc]
    · ext j
      have hj := congrFun hw j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hj ⊢
      linarith
  · rintro ⟨hu, hw⟩
    refine ⟨fun u' => ?_, fun w' => ?_⟩
    · have hdiff := G.cost_sub_of_stationarity_left hR.isHermitian.isSymm hu u'
      have hnonneg : 0 ≤ (u' - u) ⬝ᵥ G.rowQuad *ᵥ (u' - u) := by
        simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg (u' - u)
      linarith
    · have hdiff := G.cost_sub_of_stationarity_right hS.isHermitian.isSymm hw w'
      have hnonneg : 0 ≤ (w' - w) ⬝ᵥ G.colQuad *ᵥ (w' - w) := by
        simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg (w' - w)
      linarith

/-- If the maximizing player's curvature `colQuad` is negative along some direction `v`,
then for every fixed row action `u` the cost is unbounded above in `w`. -/
theorem not_bddAbove_cost_of_colQuad_neg {v : p → ℝ} (hv : v ⬝ᵥ G.colQuad *ᵥ v < 0)
    (u : m → ℝ) : ¬ BddAbove (Set.range (G.cost u)) := by
  have hfun : G.cost u = fun w =>
      -(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * ((G.crossᵀ *ᵥ u + G.colLin) ⬝ᵥ w) +
        (u ⬝ᵥ G.rowQuad *ᵥ u + 2 * (G.rowLin ⬝ᵥ u) + G.const) := by
    funext w
    exact G.cost_eq_col_quadratic u w
  rw [hfun]
  exact not_bddAbove_neg_quadratic_of_exists_neg hv _ _

/-- If `colQuad` is negative along some direction, the quadratic game has no pure saddle point. -/
theorem not_exists_isSaddlePoint_of_colQuad_neg {v : p → ℝ} (hv : v ⬝ᵥ G.colQuad *ᵥ v < 0) :
    ¬ ∃ u w, G.toZeroSumGame.IsSaddlePoint u w := by
  rintro ⟨u, w, h⟩
  apply G.not_bddAbove_cost_of_colQuad_neg hv u
  refine ⟨G.cost u w, ?_⟩
  rintro _ ⟨w', rfl⟩
  exact h u w'

/-- If the minimizing player's curvature `rowQuad` is negative along some direction `v`,
then for every fixed column action `w` the cost is unbounded below in `u`. -/
theorem not_bddBelow_cost_of_rowQuad_neg {v : m → ℝ} (hv : v ⬝ᵥ G.rowQuad *ᵥ v < 0)
    (w : p → ℝ) : ¬ BddBelow (Set.range fun u => G.cost u w) := by
  have hfun : (fun u => G.cost u w) = fun u =>
      u ⬝ᵥ G.rowQuad *ᵥ u + 2 * ((G.cross *ᵥ w + G.rowLin) ⬝ᵥ u) +
        (-(w ⬝ᵥ G.colQuad *ᵥ w) + 2 * (G.colLin ⬝ᵥ w) + G.const) := by
    funext u
    exact G.cost_eq_row_quadratic u w
  rw [hfun]
  exact not_bddBelow_quadratic_of_exists_neg hv _ _

/-- If `rowQuad` is negative along some direction, the quadratic game has no pure saddle point. -/
theorem not_exists_isSaddlePoint_of_rowQuad_neg {v : m → ℝ} (hv : v ⬝ᵥ G.rowQuad *ᵥ v < 0) :
    ¬ ∃ u w, G.toZeroSumGame.IsSaddlePoint u w := by
  rintro ⟨u, w, h⟩
  apply G.not_bddBelow_cost_of_rowQuad_neg hv w
  refine ⟨G.cost u w, ?_⟩
  rintro _ ⟨u', rfl⟩
  exact h u' w

end Cost

/-- The positive Schur complement `S + Mᵀ R⁻¹ M` obtained after eliminating `u`. -/
noncomputable def schurComplement [Fintype m] [DecidableEq m] (G : QuadraticGame m p) :
    Matrix p p ℝ :=
  G.colQuad + G.crossᵀ * G.rowQuad⁻¹ * G.cross

/-- The Schur complement `S + Mᵀ R⁻¹ M` is positive definite when `R ≻ 0` and `S ≻ 0`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem posDef_schurComplement [Fintype m] [DecidableEq m] (G : QuadraticGame m p)
    (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.schurComplement.PosDef :=
  posDef_schurComplement_right hR hS G.cross

section StrictlyConvexConcave

variable [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p] (G : QuadraticGame m p)

/-- Joint stationary solution `-(K⁻¹ *ᵥ Sum.elim r s)` of the block saddle system. -/
noncomputable def saddlePair : m ⊕ p → ℝ :=
  -(G.saddleMatrix⁻¹ *ᵥ Sum.elim G.rowLin G.colLin)

/-- Minimizer's saddle action `u⋆`, extracted from the top block of `G.saddlePair`. -/
noncomputable def saddleRow : m → ℝ :=
  G.saddlePair ∘ Sum.inl

/-- Maximizer's saddle action `w⋆`, extracted from the bottom block of `G.saddlePair`. -/
noncomputable def saddleCol : p → ℝ :=
  G.saddlePair ∘ Sum.inr

/-- Closed-form saddle value `c + rᵀ u⋆ + sᵀ w⋆`. -/
noncomputable def saddleValue : ℝ :=
  G.const + G.rowLin ⬝ᵥ G.saddleRow + G.colLin ⬝ᵥ G.saddleCol

/-- Reassembling `saddleRow` and `saddleCol` recovers `saddlePair`. -/
theorem sumElim_saddleRow_saddleCol :
    Sum.elim G.saddleRow G.saddleCol = G.saddlePair := by
  ext (_ | _) <;> rfl

/-- The block saddle matrix `[[R, M], [Mᵀ, -S]]` is invertible when `R ≻ 0` and `S ≻ 0`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem isUnit_saddleMatrix (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    IsUnit G.saddleMatrix :=
  isUnit_fromBlocks_neg hR hS G.cross

/-- Under `R ≻ 0` and `S ≻ 0`, the linear stationarity system is satisfied if and
only if `(u, w) = (G.saddleRow, G.saddleCol)`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem stationarity_iff (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (u : m → ℝ) (w : p → ℝ) :
    (G.rowQuad *ᵥ u + G.cross *ᵥ w + G.rowLin = 0 ∧
        G.crossᵀ *ᵥ u - G.colQuad *ᵥ w + G.colLin = 0) ↔
      u = G.saddleRow ∧ w = G.saddleCol := by
  rw [← G.saddleMatrix_mulVec_add_eq_zero_iff, add_eq_zero_iff_eq_neg,
    mulVec_eq_iff_eq_inv_mulVec (G.isUnit_saddleMatrix hR hS), mulVec_neg,
    ← saddlePair, ← G.sumElim_saddleRow_saddleCol]
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun j => congrFun h (Sum.inr j)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

omit [DecidableEq m] [DecidableEq p] in
/-- Under `R ≻ 0` and `S ≻ 0`, the stationarity system has a unique solution.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem existsUnique_stationarity (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    ∃! q : (m → ℝ) × (p → ℝ),
      G.rowQuad *ᵥ q.1 + G.cross *ᵥ q.2 + G.rowLin = 0 ∧
        G.crossᵀ *ᵥ q.1 - G.colQuad *ᵥ q.2 + G.colLin = 0 := by
  classical
  refine ⟨(G.saddleRow, G.saddleCol), (G.stationarity_iff hR hS _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨u, w⟩ h
  obtain ⟨rfl, rfl⟩ := (G.stationarity_iff hR hS u w).mp h
  rfl

/-- Explicit Schur-complement formula `w⋆ = (S + Mᵀ R⁻¹ M)⁻¹ (s - Mᵀ R⁻¹ r)` for
the maximizing player's saddle action.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem saddleCol_eq_schurComplement (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.saddleCol =
      G.schurComplement⁻¹ *ᵥ (G.colLin - G.crossᵀ *ᵥ (G.rowQuad⁻¹ *ᵥ G.rowLin)) := by
  have hinv := inv_fromBlocks_neg hR hS G.cross
  ext j
  change (-(G.saddleMatrix⁻¹ *ᵥ Sum.elim G.rowLin G.colLin)) (Sum.inr j) = _
  rw [saddleMatrix, hinv, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.neg_apply, Sum.elim_inr,
    schurComplement, neg_mulVec, mulVec_sub, mulVec_mulVec, Matrix.mul_assoc]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- Explicit elimination formula `u⋆ = -R⁻¹ (M w⋆ + r)` for the minimizing player's
saddle action.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem saddleRow_eq_neg_inv (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.saddleRow = -(G.rowQuad⁻¹ *ᵥ (G.cross *ᵥ G.saddleCol + G.rowLin)) := by
  have hstat := ((G.stationarity_iff hR hS G.saddleRow G.saddleCol).mpr ⟨rfl, rfl⟩).1
  rw [add_assoc, add_eq_zero_iff_eq_neg, mulVec_eq_iff_eq_inv_mulVec hR.isUnit, mulVec_neg] at hstat
  exact hstat

/-- Under `R ≻ 0` and `S ≻ 0`, `(u, w)` is a pure saddle point if and only if
`(u, w) = (G.saddleRow, G.saddleCol)`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem isSaddlePoint_iff (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (u : m → ℝ) (w : p → ℝ) :
    G.toZeroSumGame.IsSaddlePoint u w ↔ u = G.saddleRow ∧ w = G.saddleCol :=
  (G.isSaddlePoint_iff_stationarity hR.posSemidef hS.posSemidef u w).trans
    (G.stationarity_iff hR hS u w)

/-- `(G.saddleRow, G.saddleCol)` is a pure saddle point whenever `R ≻ 0` and `S ≻ 0`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem isSaddlePoint_saddleRow_saddleCol (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.toZeroSumGame.IsSaddlePoint G.saddleRow G.saddleCol :=
  (G.isSaddlePoint_iff hR hS _ _).mpr ⟨rfl, rfl⟩

omit [DecidableEq m] [DecidableEq p] in
/-- Every strictly convex–concave quadratic zero-sum game (`R ≻ 0`, `S ≻ 0`) admits
a unique pure saddle point on `(m → ℝ) × (p → ℝ)`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem existsUnique_isSaddlePoint (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    ∃! q : (m → ℝ) × (p → ℝ), G.toZeroSumGame.IsSaddlePoint q.1 q.2 := by
  classical
  refine ⟨(G.saddleRow, G.saddleCol), G.isSaddlePoint_saddleRow_saddleCol hR hS, ?_⟩
  rintro ⟨u, w⟩ h
  obtain ⟨rfl, rfl⟩ := (G.isSaddlePoint_iff hR hS u w).mp h
  rfl

/-- The saddle value `c + rᵀ u⋆ + sᵀ w⋆` equals the block quadratic expression
`c - (r ⊕ s)ᵀ K⁻¹ (r ⊕ s)`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem saddleValue_eq_sub_inv :
    G.saddleValue =
      G.const - Sum.elim G.rowLin G.colLin ⬝ᵥ G.saddleMatrix⁻¹ *ᵥ Sum.elim G.rowLin G.colLin := by
  have hdot :
      G.rowLin ⬝ᵥ G.saddleRow + G.colLin ⬝ᵥ G.saddleCol =
        Sum.elim G.rowLin G.colLin ⬝ᵥ G.saddlePair := by
    rw [← G.sumElim_saddleRow_saddleCol, dotProduct_sumElim]
  rw [saddleValue, add_assoc, hdot, saddlePair, dotProduct_neg, ← sub_eq_add_neg]

/-- Evaluating the cost at the unique saddle point gives `G.saddleValue = c + rᵀ u⋆ + sᵀ w⋆`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem cost_saddleRow_saddleCol (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.cost G.saddleRow G.saddleCol = G.saddleValue := by
  obtain ⟨hu, hw⟩ := (G.stationarity_iff hR hS G.saddleRow G.saddleCol).mpr ⟨rfl, rfl⟩
  exact G.cost_eq_of_stationarity hu hw

/-- Evaluating the cost at the unique saddle point gives
`c - (r ⊕ s)ᵀ K⁻¹ (r ⊕ s)`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2; Başar & Olsder, *Dynamic Noncooperative Game
Theory* (2nd ed.), §4.3. -/
theorem cost_saddleRow_saddleCol_eq_sub_inv (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.cost G.saddleRow G.saddleCol =
      G.const - Sum.elim G.rowLin G.colLin ⬝ᵥ G.saddleMatrix⁻¹ *ᵥ Sum.elim G.rowLin G.colLin :=
  (G.cost_saddleRow_saddleCol hR hS).trans G.saddleValue_eq_sub_inv

end StrictlyConvexConcave

end QuadraticGame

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

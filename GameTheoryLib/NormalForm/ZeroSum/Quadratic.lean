module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Bounds.Defs

import GameTheoryLib.MathlibExtras.QuadraticOptimization
import GameTheoryLib.MathlibExtras.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct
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
saddle value. State-parameterized feedback gains and value matrices live in
`NormalForm/ZeroSum/StateQuadratic.lean`.
-/

namespace GameTheoryLib.ZeroSumGame

@[expose] public section

open MathlibExtras Matrix

universe u v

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

/-- Two quadratic zero-sum games are equal if all six coefficient blocks agree. -/
@[ext (iff := false)]
theorem ext {G₁ G₂ : QuadraticGame m p}
    (hrowQuad : G₁.rowQuad = G₂.rowQuad) (hcolQuad : G₁.colQuad = G₂.colQuad)
    (hcross : G₁.cross = G₂.cross) (hrowLin : G₁.rowLin = G₂.rowLin)
    (hcolLin : G₁.colLin = G₂.colLin) (hconst : G₁.const = G₂.const) :
    G₁ = G₂ := by
  cases G₁; cases G₂
  cases hrowQuad; cases hcolQuad; cases hcross; cases hrowLin; cases hcolLin; cases hconst
  rfl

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

end

end GameTheoryLib.ZeroSumGame

module

public import GameTheoryLib.Dynamic.LQ.Nash.Verification
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# Solvability of non-zero-sum linear-quadratic games

The feedback Nash theorem assumes `WellPosed`, which has conditions on the Riccati recursion. If the
state weights and the weights on the effort of the other player are positive semidefinite, and the
weights on the own effort are positive definite, then only the joint invertibility remains. For
matrices `Sᵢ = Bᵢ Rᵢᵢ⁻¹ Bᵢᵀ`, this is the invertibility of `1 + S₁ P₁ + S₂ P₂`.

Başar & Olsder give the invertibility test in Corollary 6.1 and Remark 6.5. Here we prove that
the test holds, and hence a feedback Nash equilibrium exists, in three cases:

* the state is a scalar;
* the two players have the same cost;
* the effort weights are multiplied by a large number.

It can fail for a state with two coordinates.
-/

namespace GameTheoryLib.NashLQGame

public section

open DynamicGame Filter Matrix Topology TwoPlayer

universe u

/-- Sign conditions on the data only: the state weights and the weights on the effort of the other
player are positive semidefinite, and the weights on the own effort are positive definite.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Corollary 6.1. -/
structure HasConvexCosts {T : ℕ} {n m p : Type*} (G : NashLQGame T n m p) : Prop where
  /-- Positive semidefinite state weights. -/
  state : ∀ s i, (G.Q s i).PosSemidef
  /-- The row player's weight on the row effort. -/
  rowOwn : ∀ t, (G.R₁ t row).PosDef
  /-- The column player's weight on the column effort. -/
  colOwn : ∀ t, (G.R₂ t col).PosDef
  /-- The column player's weight on the row effort. -/
  rowCross : ∀ t, (G.R₁ t col).PosSemidef
  /-- The row player's weight on the column effort. -/
  colCross : ∀ t, (G.R₂ t row).PosSemidef

variable {T : ℕ} {n : Type*} {m p : Type u} {G : NashLQGame T n m p}

/-- The same game with all effort weights multiplied by `ρ`. -/
@[expose] def scaleEffort (G : NashLQGame T n m p) (ρ : ℝ) : NashLQGame T n m p :=
  { G with
    R₁ := fun t i => ρ • G.R₁ t i
    R₂ := fun t i => ρ • G.R₂ t i }

namespace HasConvexCosts

variable (h : G.HasConvexCosts)
include h

/-- Each player's cost assigns a positive semidefinite weight to the row player's effort. -/
theorem rowWeight (t : Fin T) (i : TwoPlayer) : (G.R₁ t i).PosSemidef := by
  cases i
  exacts [(h.rowOwn t).posSemidef, h.rowCross t]

/-- Each player's cost assigns a positive semidefinite weight to the column player's effort. -/
theorem colWeight (t : Fin T) (i : TwoPlayer) : (G.R₂ t i).PosSemidef := by
  cases i
  exacts [h.colCross t, (h.colOwn t).posSemidef]

/-- Multiplying all effort weights by the same positive factor preserves `HasConvexCosts`. -/
theorem scaleEffort {ρ : ℝ} (hρ : 0 < ρ) : (G.scaleEffort ρ).HasConvexCosts :=
  ⟨h.state, fun t => (h.rowOwn t).smul hρ, fun t => (h.colOwn t).smul hρ,
    fun t => (h.rowCross t).smul hρ.le, fun t => (h.colCross t).smul hρ.le⟩

end HasConvexCosts

variable [Fintype n] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]

/-- The coupled Riccati matrices are positive semidefinite. This needs no invertibility, because
each step is a sum of congruences. -/
theorem HasConvexCosts.posSemidef_riccati (h : G.HasConvexCosts) (s : Fin (T + 1))
    (i : TwoPlayer) : (G.riccati s i).PosSemidef := by
  induction s using Fin.reverseInduction with
  | last => rw [riccati_last]; exact h.state _ _
  | cast t ih =>
    rw [riccati_castSucc]
    refine (((h.state _ i).add ?_).add ?_).add ?_
    · simpa using (h.rowWeight t i).conjTranspose_mul_mul_same _
    · simpa using (h.colWeight t i).conjTranspose_mul_mul_same _
    · simpa using ih.conjTranspose_mul_mul_same _

/-- Under `HasConvexCosts`, the game is well posed if and only if the joint response matrices
are invertible. Positive definite own-effort weights ensure the curvature conditions.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Corollary 6.1 and
Remark 6.5. -/
theorem HasConvexCosts.wellPosed_iff (h : G.HasConvexCosts) :
    G.WellPosed ↔ ∀ t, IsUnit (G.responseMatrix t (G.riccati t.succ)) := by
  refine ⟨fun hG => hG.joint, fun hj => ⟨fun s i => (h.state s i).isHermitian,
    fun t i => (h.rowWeight t i).isHermitian, fun t i => (h.colWeight t i).isHermitian, fun t => ?_,
    fun t => ?_, hj⟩⟩
  · exact (h.rowOwn t).add_posSemidef
      (by simpa using (h.posSemidef_riccati t.succ .row).conjTranspose_mul_mul_same (G.B₁ t))
  · exact (h.colOwn t).add_posSemidef
      (by simpa using (h.posSemidef_riccati t.succ .col).conjTranspose_mul_mul_same (G.B₂ t))

omit [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p] in
/-- The joint response matrix is the block matrix of the own effort weights plus a product through
the state space. -/
private theorem responseMatrix_eq (G : NashLQGame T n m p) (t : Fin T)
    (P : TwoPlayer → Matrix n n ℝ) :
    G.responseMatrix t P = fromBlocks (G.R₁ t row) 0 0 (G.R₂ t col) +
      fromRows ((G.B₁ t)ᵀ * P row) ((G.B₂ t)ᵀ * P col) * fromCols (G.B₁ t) (G.B₂ t) := by
  rw [fromRows_mul_fromCols, fromBlocks_add, zero_add, zero_add]
  rfl

/-- The joint response matrix is invertible if and only if a matrix of the size of the state is
invertible. The own effort weights must be invertible. -/
theorem isUnit_responseMatrix_iff [DecidableEq n] (t : Fin T) (P : TwoPlayer → Matrix n n ℝ)
    (h₁ : IsUnit (G.R₁ t row)) (h₂ : IsUnit (G.R₂ t col)) :
    IsUnit (G.responseMatrix t P) ↔
      IsUnit (1 + G.B₁ t * (G.R₁ t row)⁻¹ * (G.B₁ t)ᵀ * P row +
        G.B₂ t * (G.R₂ t col)⁻¹ * (G.B₂ t)ᵀ * P col) := by
  let D := fromBlocks (G.R₁ t row) 0 0 (G.R₂ t col)
  have hd₁ := (isUnit_iff_isUnit_det _).mp h₁
  have hd₂ := (isUnit_iff_isUnit_det _).mp h₂
  have hD : IsUnit D.det := by
    rw [det_fromBlocks_zero₂₁]
    exact hd₁.mul hd₂
  have hinv : D⁻¹ = fromBlocks (G.R₁ t row)⁻¹ 0 0 (G.R₂ t col)⁻¹ := by
    refine inv_eq_right_inv ?_
    simp [D, fromBlocks_multiply, mul_nonsing_inv _ hd₁, mul_nonsing_inv _ hd₂]
  rw [isUnit_iff_isUnit_det, responseMatrix_eq, det_add_mul _ _ hD, IsUnit.mul_iff,
    and_iff_right hD, ← isUnit_iff_isUnit_det, hinv, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp only [Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, add_assoc]

/-- **Scalar states.** Under `HasConvexCosts`, at most one state coordinate suffices for
well-posedness, regardless of the number of controls. -/
theorem HasConvexCosts.wellPosed_of_subsingleton [Subsingleton n] (h : G.HasConvexCosts) :
    G.WellPosed := by
  classical
  refine h.wellPosed_iff.mpr fun t =>
    (G.isUnit_responseMatrix_iff t _ (h.rowOwn t).isUnit (h.colOwn t).isUnit).mpr ?_
  have hmul {S P : Matrix n n ℝ} (hS : S.PosSemidef) (hP : P.PosSemidef) :
      (S * P).PosSemidef := by
    have he : S * P = diagonal fun i => S i i * P i i := by
      ext i j
      obtain rfl := Subsingleton.elim i j
      rw [Matrix.mul_apply, Fintype.sum_subsingleton _ i, diagonal_apply_eq]
    rw [he]
    exact posSemidef_diagonal_iff.mpr fun i => mul_nonneg hS.diag_nonneg hP.diag_nonneg
  refine ((PosDef.one.add_posSemidef (hmul ?_ (h.posSemidef_riccati t.succ .row))).add_posSemidef
    (hmul ?_ (h.posSemidef_riccati t.succ .col))).isUnit
  · simpa using (h.rowOwn t).inv.posSemidef.mul_mul_conjTranspose_same (G.B₁ t)
  · simpa using (h.colOwn t).inv.posSemidef.mul_mul_conjTranspose_same (G.B₂ t)

/-- **Common interest.** Under `HasConvexCosts`, identical costs make the game well posed. -/
theorem HasConvexCosts.wellPosed_of_common (h : G.HasConvexCosts)
    (hQ : ∀ s, G.Q s row = G.Q s col) (h₁ : ∀ t, G.R₁ t row = G.R₁ t col)
    (h₂ : ∀ t, G.R₂ t row = G.R₂ t col) : G.WellPosed := by
  have hP (s : Fin (T + 1)) : G.riccati s row = G.riccati s col := by
    induction s using Fin.reverseInduction with
    | last => rw [riccati_last]; exact hQ _
    | cast t ih => simp only [riccati_castSucc, riccatiStep, hQ, h₁, h₂, ih]
  refine h.wellPosed_iff.mpr fun t => PosDef.isUnit ?_
  have hD : (fromBlocks (G.R₁ t row) 0 0 (G.R₂ t col)).PosDef := by
    have := (h.rowOwn t).isUnit.invertible
    refine PosSemidef.posDef_iff_isUnit ?_ |>.mpr ?_
    · simpa using (PosDef.fromBlocks₁₁ (0 : Matrix m p ℝ) (G.R₂ t col) (h.rowOwn t)).mpr
        (by simpa using (h.colOwn t).posSemidef)
    · exact isUnit_fromBlocks_zero₂₁.mpr ⟨(h.rowOwn t).isUnit, (h.colOwn t).isUnit⟩
  have he : fromRows ((G.B₁ t)ᵀ * G.riccati t.succ row) ((G.B₂ t)ᵀ * G.riccati t.succ col) =
      (fromCols (G.B₁ t) (G.B₂ t))ᵀ * G.riccati t.succ col := by
    rw [hP, transpose_fromCols, fromRows_mul]
  rw [responseMatrix_eq, he]
  have hpos := (h.posSemidef_riccati t.succ .col).conjTranspose_mul_mul_same
    (fromCols (G.B₁ t) (G.B₂ t))
  rw [conjTranspose_eq_transpose_of_trivial] at hpos
  exact hD.add_posSemidef hpos

/-- One backward step for large effort weights: the response matrix is invertible, and the Riccati
matrices converge. -/
private theorem scaleEffort_step (h : G.HasConvexCosts) (t : Fin T)
    {P : TwoPlayer → Matrix n n ℝ}
    (hlim : Tendsto (fun ρ => (G.scaleEffort ρ).riccati t.succ) atTop (𝓝 P)) :
    (∀ᶠ ρ in atTop, IsUnit ((G.scaleEffort ρ).responseMatrix t
      ((G.scaleEffort ρ).riccati t.succ))) ∧
      ∃ P', Tendsto (fun ρ => (G.scaleEffort ρ).riccati t.castSucc) atTop (𝓝 P') := by
  let D := fromBlocks (G.R₁ t row) 0 0 (G.R₂ t col)
  let N (P : TwoPlayer → Matrix n n ℝ) :=
    fromRows ((G.B₁ t)ᵀ * P row) ((G.B₂ t)ᵀ * P col) * fromCols (G.B₁ t) (G.B₂ t)
  let P' (ρ : ℝ) := (G.scaleEffort ρ).riccati t.succ
  -- The response matrix divided by `ρ`.
  let M (ρ : ℝ) := D + ρ⁻¹ • N (P' ρ)
  have hrow (i : TwoPlayer) : Continuous fun P : TwoPlayer → Matrix n n ℝ => P i :=
    continuous_apply i
  have hrows {l : Type _} {f : (TwoPlayer → Matrix n n ℝ) → Matrix m l ℝ}
      {g : (TwoPlayer → Matrix n n ℝ) → Matrix p l ℝ} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun P => fromRows (f P) (g P) := by
    refine continuous_matrix fun i j => ?_
    cases i
    exacts [hf.matrix_elem _ _, hg.matrix_elem _ _]
  have hN : Continuous N :=
    (hrows (continuous_const.matrix_mul (hrow row))
      (continuous_const.matrix_mul (hrow col))).matrix_mul continuous_const
  have hM : Tendsto M atTop (𝓝 D) := by
    simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.smul ((hN.tendsto P).comp hlim))
  have hD : IsUnit D.det := by
    rw [det_fromBlocks_zero₂₁]
    exact ((isUnit_iff_isUnit_det _).mp (h.rowOwn t).isUnit).mul
      ((isUnit_iff_isUnit_det _).mp (h.colOwn t).isUnit)
  have hMu : ∀ᶠ ρ in atTop, IsUnit (M ρ) := by
    have : Tendsto (fun ρ => (M ρ).det) atTop (𝓝 D.det) :=
      ((continuous_id.matrix_det).tendsto D).comp hM
    filter_upwards [this.eventually_ne hD.ne_zero] with ρ hρ
    exact (isUnit_iff_isUnit_det _).mpr hρ.isUnit
  have hΦ : ∀ᶠ ρ in atTop, (G.scaleEffort ρ).responseMatrix t (P' ρ) = ρ • M ρ := by
    filter_upwards [eventually_gt_atTop 0] with ρ hρ
    rw [responseMatrix_eq, smul_add, smul_inv_smul₀ hρ.ne']
    simp only [D, fromBlocks_smul, smul_zero]
    rfl
  refine ⟨?_, ?_⟩
  · filter_upwards [hMu, hΦ, eventually_gt_atTop 0] with ρ hu he hρ
    rw [he]
    exact hu.smul (Units.mk0 ρ hρ.ne')
  -- The gain is `ρ⁻¹` times a convergent matrix.
  let L (P : TwoPlayer → Matrix n n ℝ) := G.stateLin t P
  have hL : Continuous L :=
    hrows ((continuous_const.matrix_mul (hrow row)).matrix_mul
      continuous_const) ((continuous_const.matrix_mul (hrow col)).matrix_mul continuous_const)
  let W (ρ : ℝ) := (M ρ)⁻¹ * L (P' ρ)
  have hW : Tendsto W atTop (𝓝 (D⁻¹ * L P)) := by
    have hinv : Tendsto (fun ρ => (M ρ)⁻¹) atTop (𝓝 D⁻¹) := by
      refine (continuousAt_matrix_inv D ?_).tendsto.comp hM
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hD.ne_zero
    exact ((continuous_fst.matrix_mul continuous_snd).tendsto (D⁻¹, L P)).comp
      (hinv.prodMk_nhds ((hL.tendsto P).comp hlim))
  let F (z : ℝ × Matrix (m ⊕ p) n ℝ × (TwoPlayer → Matrix n n ℝ)) (i : TwoPlayer) :
      Matrix n n ℝ :=
    let C := G.A t - z.1 • (G.B₁ t * z.2.1.toRows₁) - z.1 • (G.B₂ t * z.2.1.toRows₂)
    G.Q t.castSucc i + z.1 • (z.2.1.toRows₁ᵀ * G.R₁ t i * z.2.1.toRows₁) +
      z.1 • (z.2.1.toRows₂ᵀ * G.R₂ t i * z.2.1.toRows₂) + Cᵀ * z.2.2 i * C
  have hF : Continuous F := by
    have hr₁ : Continuous fun W : Matrix (m ⊕ p) n ℝ => W.toRows₁ :=
      continuous_id.matrix_submatrix Sum.inl id
    have hr₂ : Continuous fun W : Matrix (m ⊕ p) n ℝ => W.toRows₂ :=
      continuous_id.matrix_submatrix Sum.inr id
    refine continuous_pi fun i => ?_
    fun_prop
  refine ⟨_, ((hF.tendsto (0, _, P)).comp (tendsto_inv_atTop_zero.prodMk_nhds
    (hW.prodMk_nhds hlim))).congr' ?_⟩
  filter_upwards [hMu, hΦ, eventually_gt_atTop 0] with ρ hu he hρ
  have hgain : (G.scaleEffort ρ).gain t (P' ρ) = ρ⁻¹ • W ρ := by
    have := invertibleOfNonzero hρ.ne'
    rw [gain, he, inv_smul _ _ ((isUnit_iff_isUnit_det _).mp hu), invOf_eq_inv, smul_mul]
    rfl
  have h₁ : (ρ⁻¹ • W ρ).toRows₁ = ρ⁻¹ • (W ρ).toRows₁ := rfl
  have h₂ : (ρ⁻¹ • W ρ).toRows₂ = ρ⁻¹ • (W ρ).toRows₂ := rfl
  funext i
  rw [riccati_castSucc]
  change F (ρ⁻¹, W ρ, P' ρ) i = (G.scaleEffort ρ).riccatiStep t (P' ρ) i
  simp only [riccatiStep, closedLoop, hgain, h₁, h₂]
  simp only [F, scaleEffort, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_inv_smul₀ hρ.ne']

/-- **Expensive effort.** Under `HasConvexCosts`, multiplying all effort weights by a
sufficiently large factor makes the game well posed.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Corollary 6.1 and
Remark 6.5, which leave the invertibility as a condition. -/
theorem HasConvexCosts.eventually_wellPosed (h : G.HasConvexCosts) :
    ∀ᶠ ρ in atTop, (G.scaleEffort ρ).WellPosed := by
  have key (s : Fin (T + 1)) :
      ∃ P, Tendsto (fun ρ => (G.scaleEffort ρ).riccati s) atTop (𝓝 P) := by
    induction s using Fin.reverseInduction with
    | last => simpa only [riccati_last] using ⟨_, tendsto_const_nhds⟩
    | cast t ih => exact (scaleEffort_step h t ih.choose_spec).2
  filter_upwards [eventually_all.mpr fun t => (scaleEffort_step h t (key t.succ).choose_spec).1,
    eventually_gt_atTop 0] with ρ hj hρ
  exact (h.scaleEffort hρ).wellPosed_iff.mpr hj

omit [DecidableEq m] [DecidableEq p] in
/-- Under `HasConvexCosts`, a game with at most one state coordinate has a feedback Nash
equilibrium. We verify the invertibility condition using `wellPosed_of_subsingleton`.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Corollary 6.1 and
Remark 6.5 for the invertibility test. -/
theorem HasConvexCosts.exists_isFeedbackNash_of_subsingleton [Subsingleton n]
    (h : G.HasConvexCosts) : ∃ u, G.toDynamicGame.IsFeedbackNash u := by
  classical
  exact ⟨_, h.wellPosed_of_subsingleton.isFeedbackNash⟩

omit [DecidableEq m] [DecidableEq p] in
/-- Under `HasConvexCosts`, multiplying all effort weights by a sufficiently large factor
gives a feedback Nash equilibrium. We verify invertibility using `eventually_wellPosed`.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Corollary 6.1 and
Remark 6.5 for the invertibility test. -/
theorem HasConvexCosts.eventually_exists_isFeedbackNash (h : G.HasConvexCosts) :
    ∀ᶠ ρ in atTop, ∃ u, (G.scaleEffort ρ).toDynamicGame.IsFeedbackNash u := by
  classical
  exact h.eventually_wellPosed.mono fun ρ hρ => ⟨_, hρ.isFeedbackNash⟩

end

end GameTheoryLib.NashLQGame

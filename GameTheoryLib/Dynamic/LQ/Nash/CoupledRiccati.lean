module

public import GameTheoryLib.Dynamic.FeedbackNash
public import GameTheoryLib.Dynamic.LQ.Nash.Defs

import GameTheoryLib.MathlibExtras.QuadraticOptimization

/-!
# Coupled Riccati equations and stage equilibria

Each player faces a quadratic minimization with the other action fixed.
The two first-order equations give a single block system. Its invertibility
selects a unique joint action at every state.
-/

namespace GameTheoryLib.NashLQGame

public section

open MathlibExtras Matrix TwoPlayer

universe u

variable {T : ℕ} {n : Type*} {m p : Type u} [Fintype n] [Fintype m] [Fintype p]
  (G : NashLQGame T n m p) (t : Fin T) (P : TwoPlayer → Matrix n n ℝ)

/-- The stage Nash conditions are exactly the stacked stationarity equations.
This reduction works with semidefinite own-action blocks, even when the
joint matrix is singular.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, (6.16)–(6.17a). -/
theorem isNashEquilibrium_iff_stationarity (hP : ∀ i, (P i).IsSymm)
    (h₁ : (G.rowCurvature t P).PosSemidef) (h₂ : (G.colCurvature t P).PosSemidef)
    (x : n → ℝ) (a : Actions m p) :
    (G.toDynamicGame.stageGame t x (fun y i => y ⬝ᵥ P i *ᵥ y)).IsNashEquilibrium a ↔
      G.responseMatrix t P *ᵥ Sum.elim (a row) (a col) + G.stateLin t P *ᵥ x = 0 := by
  let J (u : m → ℝ) (v : p → ℝ) (i : TwoPlayer) :=
    let y := G.A t *ᵥ x + G.B₁ t *ᵥ u + G.B₂ t *ᵥ v
    x ⬝ᵥ G.Q t.castSucc i *ᵥ x + u ⬝ᵥ G.R₁ t i *ᵥ u + v ⬝ᵥ G.R₂ t i *ᵥ v + y ⬝ᵥ P i *ᵥ y
  have hn : (G.toDynamicGame.stageGame t x (fun y i => y ⬝ᵥ P i *ᵥ y)).IsNashEquilibrium a ↔
      (∀ u, J (a row) (a col) row ≤ J u (a col) row) ∧
      (∀ v, J (a row) (a col) col ≤ J (a row) v col) := by
    constructor
    · exact fun h => ⟨h row, h col⟩
    · rintro ⟨hu, hv⟩ (_ | _)
      · exact hu
      · exact hv
  have hu : (∀ u, J (a row) (a col) row ≤ J u (a col) row) ↔
      G.rowCurvature t P *ᵥ a row +
        ((G.B₁ t)ᵀ * P row) *ᵥ (G.A t *ᵥ x + G.B₂ t *ᵥ a col) = 0 := by
    simp only [J, add_right_comm _ _ (G.B₂ t *ᵥ a col),
      add_right_comm _ _ (a col ⬝ᵥ G.R₂ t row *ᵥ a col)]
    exact isGlobalMin_affine_quadratic_iff (hP row) h₁ _ _ _
  have hv : (∀ v, J (a row) (a col) col ≤ J (a row) v col) ↔
      G.colCurvature t P *ᵥ a col +
        ((G.B₂ t)ᵀ * P col) *ᵥ (G.A t *ᵥ x + G.B₁ t *ᵥ a row) = 0 :=
    isGlobalMin_affine_quadratic_iff (hP col) h₂ _ _ _
  rw [hn, hu, hv]
  simp only [responseMatrix, stateLin, fromBlocks_mulVec, fromRows_mulVec,
    mulVec_add, ← mulVec_mulVec,
    funext_iff, Pi.add_apply, Pi.zero_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    add_comm, add_left_comm]
  rfl

variable [DecidableEq m] [DecidableEq p]

/-- Symmetry propagates through the coupled recursion by congruence, without
any sign or invertibility assumptions. -/
theorem isSymm_riccati (hQ : ∀ s i, (G.Q s i).IsSymm)
    (h₁ : ∀ t i, (G.R₁ t i).IsSymm) (h₂ : ∀ t i, (G.R₂ t i).IsSymm)
    (s : Fin (T + 1)) (i : TwoPlayer) : (G.riccati s i).IsSymm := by
  induction s using Fin.reverseInduction with
  | last => rw [riccati_last]; exact hQ _ _
  | cast t ih =>
    rw [riccati_castSucc]
    simp only [riccatiStep, IsSymm, transpose_add, transpose_mul, transpose_transpose,
      (hQ t.castSucc i).eq, (h₁ t i).eq, (h₂ t i).eq, ih.eq, Matrix.mul_assoc]

/-- The stacked gains solve both matrix equations with the same right-hand
side as the uncontrolled state transition.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, (6.17a). -/
theorem responseMatrix_mul_gain (h : IsUnit (G.responseMatrix t P)) :
    G.responseMatrix t P * G.gain t P = G.stateLin t P := by
  rw [gain, ← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),
    Matrix.one_mul]

namespace WellPosed

variable {G} (h : G.WellPosed)
include h

/-- At every state the negative gains give the unique Nash profile of the
continuation game.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Corollary 6.1 and Remark 6.5. -/
theorem isNashEquilibrium_stageGame_iff (x : n → ℝ) (a : Actions m p) :
    (G.toDynamicGame.stageGame t x (G.costToGo t.succ)).IsNashEquilibrium a ↔
      a = G.feedback t x := by
  have hP := G.isSymm_riccati h.state h.rowWeight h.colWeight t.succ
  unfold costToGo
  rw [G.isNashEquilibrium_iff_stationarity t _ hP (h.rowPos t).posSemidef
    (h.colPos t).posSemidef, add_eq_zero_iff_eq_neg,
    ← G.responseMatrix_mul_gain t _ (h.joint t), ← mulVec_mulVec, ← mulVec_neg,
    (mulVec_injective_of_isUnit (h.joint t)).eq_iff]
  constructor
  · intro ha
    funext i
    cases i with
    | row => exact congrArg (fun z => z ∘ Sum.inl) ha
    | col => exact congrArg (fun z => z ∘ Sum.inr) ha
  · rintro rfl
    funext j
    cases j <;> rfl

/-- The feedback profile is Nash at every decision, including off-path states. -/
theorem stageNash (x : n → ℝ) :
    (G.toDynamicGame.stageGame t x (G.costToGo t.succ)).IsNashEquilibrium (G.feedback t x) :=
  (h.isNashEquilibrium_stageGame_iff t x _).mpr rfl

end WellPosed

end

end GameTheoryLib.NashLQGame

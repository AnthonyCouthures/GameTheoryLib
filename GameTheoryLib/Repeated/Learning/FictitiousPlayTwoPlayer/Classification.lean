module

public import GameTheoryLib.NormalForm.BestResponseEquivalence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Best-response classification of 2×2 games

A nondegenerate game is equivalent in mixed best responses to a game with
identical payoffs or to a nondegenerate zero-sum game.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

variable (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ)

/-- Diagonal payoff difference `α = a(0,0) - a(1,0) - a(0,1) + a(1,1)` of the row player
in a 2×2 game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def rowDiag : ℝ :=
  G.payoff₁ 0 0 - G.payoff₁ 1 0 - G.payoff₁ 0 1 + G.payoff₁ 1 1

/-- Diagonal payoff difference `β = b(0,0) - b(1,0) - b(0,1) + b(1,1)` of the column player
in a 2×2 game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def colDiag : ℝ :=
  G.payoff₂ 0 0 - G.payoff₂ 1 0 - G.payoff₂ 0 1 + G.payoff₂ 1 1

/-- A 2×2 game is nondegenerate (has the diagonal property) when both players have nonzero
diagonal payoff differences `α ≠ 0` and `β ≠ 0`.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def IsNondegenerate : Prop :=
  G.rowDiag ≠ 0 ∧ G.colDiag ≠ 0

/-- Every nondegenerate 2×2 game is best-response equivalent in mixed strategies either to an
identical-payoff game or to a nondegenerate zero-sum game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
theorem IsNondegenerate.identicalInterests_or_zeroSum (h : G.IsNondegenerate) :
    G.toStrategicGame.HasIdenticalInterests ∨
      ∃ Z : ZeroSumGame (Fin 2) (Fin 2) ℝ,
        Z.toTwoPlayerGame.IsNondegenerate ∧
        G.toStrategicGame.IsMixedBestResponseEquiv Z.toStrategicGame.payoff := by
  obtain ⟨hα, hβ⟩ := h
  set α := G.rowDiag
  set β := G.colDiag
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  let a' : Fin 2 → Fin 2 → ℝ := fun i j => G.payoff₁ i j / |α|
  let b' : Fin 2 → Fin 2 → ℝ := fun i j => G.payoff₂ i j / |β|
  -- Build `φ` matching the scaled row differences and signed column differences.
  let sgn : ℝ := if 0 < α * β then 1 else -1
  have hdiag : a' 0 0 - a' 1 0 - a' 0 1 + a' 1 1 =
      sgn * (b' 0 0 - b' 1 0 - b' 0 1 + b' 1 1) := by
    have h1 : a' 0 0 - a' 1 0 - a' 0 1 + a' 1 1 = α / |α| := by
      simp only [a', α, rowDiag]; ring
    have h2 : b' 0 0 - b' 1 0 - b' 0 1 + b' 1 1 = β / |β| := by
      simp only [b', β, colDiag]; ring
    rw [h1, h2]
    rcases lt_or_gt_of_ne hα with hα' | hα' <;> rcases lt_or_gt_of_ne hβ with hβ' | hβ'
    · have hmul : 0 < α * β := mul_pos_of_neg_of_neg hα' hβ'
      simp only [sgn, hmul, ite_true, abs_of_neg hα', abs_of_neg hβ']
      field_simp
    · have hmul : ¬ 0 < α * β := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hα'.le hβ'.le)
      simp only [sgn, hmul, ite_false, abs_of_neg hα', abs_of_pos hβ']
      field_simp
    · have hmul : ¬ 0 < α * β := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hα'.le hβ'.le)
      simp only [sgn, hmul, ite_false, abs_of_pos hα', abs_of_neg hβ']
      field_simp
    · have hmul : 0 < α * β := mul_pos hα' hβ'
      simp only [sgn, hmul, ite_true, abs_of_pos hα', abs_of_pos hβ']
      field_simp
  let φ : Fin 2 → Fin 2 → ℝ := fun i j =>
    match i, j with
    | 1, 1 => 0
    | 0, 1 => a' 0 1 - a' 1 1
    | 1, 0 => sgn * (b' 1 0 - b' 1 1)
    | 0, 0 => a' 0 0 - a' 1 0 + sgn * (b' 1 0 - b' 1 1)
  let g₁ : Fin 2 → ℝ := fun j => G.payoff₁ 1 j - |α| * φ 1 j
  let g₂ : Fin 2 → ℝ := fun i => G.payoff₂ i 1 - |β| * (sgn * φ i 1)
  have hrow_eq (i j : Fin 2) : G.payoff₁ i j = |α| * φ i j + g₁ j := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, φ, g₁, a'] <;> field_simp <;> ring
  have hcol_eq (i j : Fin 2) : G.payoff₂ i j = |β| * (sgn * φ i j) + g₂ i := by
    have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
    have h00 : G.payoff₂ 0 0 = |β| * b' 0 0 := by simp [b']; field_simp
    have h01 : G.payoff₂ 0 1 = |β| * b' 0 1 := by simp [b']; field_simp
    have h10 : G.payoff₂ 1 0 = |β| * b' 1 0 := by simp [b']; field_simp
    have h11 : G.payoff₂ 1 1 = |β| * b' 1 1 := by simp [b']; field_simp
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, φ, g₂]
    · rcases hsgn with hs | hs <;> simp only [hs] at hdiag ⊢
      · have hdiag' := congrArg (|β| * ·) hdiag
        linarith only [hdiag', h00, h01, h10, h11]
      · have hdiag' := congrArg (|β| * ·) hdiag
        linarith only [hdiag', h00, h01, h10, h11]
    · ring
    · rcases hsgn with hs | hs <;> simp only [hs] <;> linarith only [h10, h11]
    · ring
  by_cases hmul : 0 < α * β
  · left
    have hsgn1 : sgn = 1 := by simp [sgn, hmul]
    refine ⟨fun σ => φ (σ .row) (σ .col), ?_⟩
    have hpay : (fun (σ : G.toStrategicGame.Profile) (_ : TwoPlayer) => φ (σ .row) (σ .col)) =
        (TwoPlayerGame.mk φ φ).toStrategicGame.payoff := by
      funext σ i; cases i <;> rfl
    change G.toStrategicGame.IsMixedBestResponseEquiv
      (fun (σ : G.toStrategicGame.Profile) (_ : TwoPlayer) => φ (σ .row) (σ .col))
    rw [hpay]
    exact isMixedBestResponseEquiv_of_affine G ⟨φ, φ⟩ hα_pos hβ_pos g₁ g₂ hrow_eq
      (fun i j => by simpa [hsgn1] using hcol_eq i j)
  · right
    have hsgn1 : sgn = -1 := by simp [sgn, hmul]
    let Z : ZeroSumGame (Fin 2) (Fin 2) ℝ := ⟨fun i j => -φ i j⟩
    refine ⟨Z, ?_, ?_⟩
    · have hφdiag : φ 0 0 - φ 1 0 - φ 0 1 + φ 1 1 = α / |α| := by
        simp only [φ, a', α, rowDiag]; ring
      have hne : α / |α| ≠ 0 := div_ne_zero hα hα_pos.ne'
      refine ⟨?_, ?_⟩
      · change (-(-φ 0 0)) - (-(-φ 1 0)) - (-(-φ 0 1)) + (-(-φ 1 1)) ≠ 0
        simpa [hφdiag] using hne
      · change (-φ 0 0) - (-φ 1 0) - (-φ 0 1) + (-φ 1 1) ≠ 0
        have : (-φ 0 0) - (-φ 1 0) - (-φ 0 1) + (-φ 1 1) = -(α / |α|) := by linarith only [hφdiag]
        rw [this]
        exact neg_ne_zero.mpr hne
    · refine isMixedBestResponseEquiv_of_affine G Z.toTwoPlayerGame hα_pos hβ_pos g₁ g₂ ?_ ?_
      · intro i j
        simpa [Z, ZeroSumGame.toTwoPlayerGame] using hrow_eq i j
      · intro i j
        simpa [Z, ZeroSumGame.toTwoPlayerGame, hsgn1] using hcol_eq i j

end

end GameTheoryLib.TwoPlayerGame

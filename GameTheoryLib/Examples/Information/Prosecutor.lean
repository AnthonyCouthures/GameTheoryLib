module

public import GameTheoryLib.Information.Communication.Persuasion

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The prosecutor and the judge

The accused is innocent (state `0`) or guilty (state `1`). The judge acquits (action `0`) or
convicts (action `1`) and wants to be right. The prosecutor always wants a conviction, and chooses
an investigation whose result the judge sees.

If the accused is guilty with probability `x < 1 / 2`, the judge acquits without an investigation.
If the investigation finds the truth, the judge convicts with probability `x`. The best
investigation accuses all the guilty and also some of the innocent. The judge then convicts with
probability `2 * x`, although they know how the prosecutor chose the investigation.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), introduction, for `x = 0.3`. The paper
also says that no other investigation is as good, which is not proved here.
-/

namespace GameTheoryLib.Examples.Prosecutor

@[expose] public section

open Convexity MathlibExtras PersuasionGame

/-- The prosecutor gets one for a conviction, and the judge gets one for a correct decision. -/
noncomputable def game : PersuasionGame (Fin 2) (Fin 2) where
  senderPayoff _ a := if a = 1 then 1 else 0
  receiverPayoff ω a := if a = ω then 1 else 0

variable (μ : StdSimplex ℝ (Fin 2))

private theorem total : μ.weights 0 + μ.weights 1 = 1 := by
  simp [← Fin.sum_univ_two]

private theorem receiver_eq (a : Fin 2) :
    (μ.iConvexComb fun ω => game.receiverPayoff ω a) = μ.weights a := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  fin_cases a <;> simp [game]

/-- Without an investigation, the judge convicts if the accused is guilty with probability at least
one half. -/
theorem senderValue_eq : game.senderValue μ = if 1 / 2 ≤ μ.weights 1 then 1 else 0 := by
  have hμ := total μ
  have hsend (a : Fin 2) :
      (μ.iConvexComb fun ω => game.senderPayoff ω a) = if a = 1 then 1 else 0 :=
    iConvexComb_const μ _
  split_ifs with h
  · refine le_antisymm ?_ ?_
    · obtain ⟨a, -, ha⟩ := game.exists_isBestResponse_eq_senderValue μ
      rw [← ha, hsend]
      split_ifs <;> norm_num
    · have h₁ : game.IsBestResponse μ 1 := by
        intro b
        rw [receiver_eq, receiver_eq]
        fin_cases b
        · change μ.weights 0 ≤ μ.weights 1
          linarith
        · exact le_rfl
      exact ((hsend 1).trans (ite_eq_left rfl)).ge.trans (game.iConvexComb_le_senderValue h₁)
  · obtain ⟨a, hbest, ha⟩ := game.exists_isBestResponse_eq_senderValue μ
    rw [← ha, hsend, ite_eq_right]
    rintro rfl
    have := hbest 0
    rw [receiver_eq, receiver_eq] at this
    linarith

/-- The best investigation: it always accuses the guilty, and accuses the innocent with the
probability `x / (1 - x)`. -/
noncomputable def investigation (h : μ.weights 1 ≤ 1 / 2) : Experiment (Fin 2) (Fin 2) :=
  ![.duple 1 0 (s := μ.weights 1 / μ.weights 0) (t := 1 - μ.weights 1 / μ.weights 0)
      (div_nonneg (μ.weights_nonneg 1) (μ.weights_nonneg 0))
      (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith [total μ]) (μ.weights_nonneg 0)))
      (by ring), .single 1]

/-- The judge follows the accusation. -/
theorem isOptimalRule_investigation (h : μ.weights 1 ≤ 1 / 2) :
    game.IsOptimalRule μ (investigation μ h) id := by
  have hμ := total μ
  have h₀ : 0 < μ.weights 0 := by linarith
  intro s b
  simp only [iConvexComb_eq_univ_sum μ, Fin.sum_univ_two, investigation]
  fin_cases s <;> fin_cases b <;> simp [game, StdSimplex.duple]
  all_goals field_simp
  all_goals linarith

/-- With this investigation, the judge convicts with probability `2 * x`. -/
theorem expectedSenderPayoff_investigation (h : μ.weights 1 ≤ 1 / 2) :
    game.expectedSenderPayoff μ (investigation μ h) id = 2 * μ.weights 1 := by
  have hμ := total μ
  have h₀ : 0 < μ.weights 0 := by linarith
  simp only [expectedSenderPayoff, iConvexComb_eq_univ_sum, Fin.sum_univ_two, investigation]
  simp [game, StdSimplex.duple]
  field_simp
  ring

/-- No investigation is better: the concave envelope of the prosecutor's value is `2 * x`. -/
theorem concaveEnvelope_eq (h : μ.weights 1 ≤ 1 / 2) :
    concaveEnvelope game.senderValue μ = 2 * μ.weights 1 := by
  refine le_antisymm ?_ ?_
  · refine (concaveEnvelope_le_iConvexComb (a := ![0, 2]) (fun q => ?_) μ).trans_eq ?_
    · rw [senderValue_eq, iConvexComb_eq_univ_sum, Fin.sum_univ_two]
      have := q.weights_nonneg 1
      split_ifs
      · simp
        linarith
      · simp [this]
    · rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
      simp [mul_comm]
  · rw [← expectedSenderPayoff_investigation μ h]
    exact game.expectedSenderPayoff_le (isOptimalRule_investigation μ h)

/-- If the investigation always finds the truth, the judge follows it, and convicts with probability
`x`. -/
theorem expectedSenderPayoff_truth :
    game.IsOptimalRule μ (.deterministic id) id ∧
      game.expectedSenderPayoff μ (.deterministic id) id = μ.weights 1 := by
  constructor
  · intro s b
    have := μ.weights_nonneg
    simp only [iConvexComb_eq_univ_sum μ, Fin.sum_univ_two, Experiment.deterministic]
    fin_cases s <;> fin_cases b <;> simp [game, this]
  · simp only [expectedSenderPayoff, iConvexComb_eq_univ_sum μ, Fin.sum_univ_two,
      Experiment.deterministic, iConvexComb_single]
    simp [game]

end

end GameTheoryLib.Examples.Prosecutor

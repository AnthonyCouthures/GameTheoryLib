module

public import GameTheoryLib.Information.Communication.Persuasion

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Good news that no experiment can use

There are two equally likely states and three actions. The sender gets `0`, `2` or `3` from the
actions, in both states. The receiver wants the first action if they believe that state `1` has a
probability of at most `1 / 2`, the second up to `3 / 4`, and the third above.

Without information, the receiver is indifferent between the first two actions and chooses the
second. The sender would like to share the news that the state is `1`, because it leads to the third
action. But an experiment that can bring this news must sometimes make the receiver more
pessimistic, and then they choose the first action. No experiment gives the sender more than no
experiment.

Kamenica & Gentzkow write on p. 2593 that the sender benefits from persuasion whenever there are
finitely many actions and some information that the sender would share. The condition that is
missing there is on p. 2592 and in their Proposition 2: the receiver must strictly prefer their
action at the prior.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), p. 2593 and Proposition 2.
-/

namespace GameTheoryLib.Examples.UnsharedNews

@[expose] public section

open Convexity MathlibExtras PersuasionGame

/-- The sender only cares about the action. The receiver compares `0`, `2 * x - 1` and `6 * x - 4`
if they believe that state `1` has the probability `x`. -/
noncomputable def game : PersuasionGame (Fin 2) (Fin 3) where
  senderPayoff _ a := ![0, 2, 3] a
  receiverPayoff ω a := ![![0, -1, -4], ![0, 1, 2]] ω a

/-- The two states have the same probability. -/
noncomputable def prior : StdSimplex ℝ (Fin 2) := .barycenter

private theorem prior_one : prior.weights 1 = 1 / 2 := by
  simp [prior, StdSimplex.weights_barycenter_apply]

private theorem sender_eq (μ : StdSimplex ℝ (Fin 2)) (a : Fin 3) :
    (μ.iConvexComb fun ω => game.senderPayoff ω a) = ![0, 2, 3] a :=
  iConvexComb_const μ _

private theorem receiver_eq (μ : StdSimplex ℝ (Fin 2)) (a : Fin 3) :
    (μ.iConvexComb fun ω => game.receiverPayoff ω a) =
      ![0, 2 * μ.weights 1 - 1, 6 * μ.weights 1 - 4] a := by
  have h : μ.weights 0 + μ.weights 1 = 1 := by simp [← Fin.sum_univ_two]
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  fin_cases a <;> simp [game] <;> linarith

/-- Every action is the only best action for some belief. -/
theorem exists_forall_lt (a : Fin 3) : ∃ μ : StdSimplex ℝ (Fin 2), ∀ b ≠ a,
    (μ.iConvexComb fun ω => game.receiverPayoff ω b) <
      μ.iConvexComb fun ω => game.receiverPayoff ω a := by
  simp only [receiver_eq]
  fin_cases a
  · exact ⟨.single 0, fun b hb => by fin_cases b <;> simp_all⟩
  · refine ⟨.duple 0 1 (s := 3 / 8) (t := 5 / 8) (by norm_num) (by norm_num) (by norm_num),
      fun b hb => ?_⟩
    fin_cases b <;> simp_all [StdSimplex.duple] <;> norm_num
  · exact ⟨.single 1, fun b hb => by fin_cases b <;> simp_all <;> norm_num⟩

/-- At the prior, the first two actions are best for the receiver. -/
theorem isBestResponse_prior : game.IsBestResponse prior 0 ∧ game.IsBestResponse prior 1 := by
  constructor <;> intro b <;> rw [receiver_eq, receiver_eq, prior_one] <;> fin_cases b <;> norm_num

/-- The sender gets at most four times the probability of state `1`. -/
theorem senderValue_le (μ : StdSimplex ℝ (Fin 2)) : game.senderValue μ ≤ 4 * μ.weights 1 := by
  obtain ⟨a, hbest, ha⟩ := game.exists_isBestResponse_eq_senderValue μ
  have h₀ := hbest 0
  have h₁ := hbest 1
  rw [receiver_eq, receiver_eq] at h₀ h₁
  rw [← ha, sender_eq]
  have := μ.weights_nonneg 1
  fin_cases a <;> simp at h₀ h₁ ⊢ <;> linarith

/-- Without an experiment, the receiver chooses the second action, and the sender gets `2`. -/
theorem senderValue_prior : game.senderValue prior = 2 := by
  refine le_antisymm ((senderValue_le prior).trans_eq (by rw [prior_one]; norm_num)) ?_
  refine le_of_eq_of_le ?_ (game.iConvexComb_le_senderValue isBestResponse_prior.2)
  rw [sender_eq]
  rfl

/-- There is information that the sender would share: for some belief, they get more if the receiver
has the same belief than if the receiver keeps the action for the prior. -/
theorem exists_lt_senderValue : ∃ μ : StdSimplex ℝ (Fin 2),
    (μ.iConvexComb fun ω => game.senderPayoff ω 1) < game.senderValue μ := by
  refine ⟨.single 1, ?_⟩
  have h : game.IsBestResponse (.single 1) 2 := by
    intro b
    rw [receiver_eq, receiver_eq]
    fin_cases b <;> norm_num
  refine lt_of_lt_of_le ?_ (game.iConvexComb_le_senderValue h)
  rw [sender_eq, sender_eq]
  norm_num

/-- But no experiment gives the sender more than no experiment. -/
theorem expectedSenderPayoff_le_senderValue {S : Type*} {P : Experiment (Fin 2) S} {δ : S → Fin 3}
    (hδ : game.IsOptimalRule prior P δ) :
    game.expectedSenderPayoff prior P δ ≤ game.senderValue prior := by
  refine (game.expectedSenderPayoff_le hδ).trans ?_
  refine (concaveEnvelope_le_iConvexComb (a := ![0, 4]) (fun q => ?_) prior).trans_eq ?_
  · rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
    simpa [mul_comm] using senderValue_le q
  · rw [senderValue_prior, iConvexComb_eq_univ_sum, Fin.sum_univ_two, prior_one]
    norm_num

end

end GameTheoryLib.Examples.UnsharedNews

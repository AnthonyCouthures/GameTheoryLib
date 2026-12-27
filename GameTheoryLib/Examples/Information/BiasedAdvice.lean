module

public import GameTheoryLib.Information.Communication.CheapTalk

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Biased advice

The state is `0`, `1` or `2`, with equal probabilities. The receiver chooses one of the actions
`0, 1/2, 1, 3/2, 2` and wants it to be close to the state. The sender knows the state and wants an
action close to the state plus `3/5`.

The sender cannot reveal the state: in state `0` they would claim that it is `1`. But they can say
whether the state is `0`. The receiver then plays `0` or `3/2`, and both players are better off than
without communication.
-/

namespace GameTheoryLib.Examples.BiasedAdvice

@[expose] public section

open Convexity MathlibExtras PersuasionGame

/-- Both players lose the squared distance between the action `a / 2` and the action that they like
best. This is the state for the receiver and the state plus `3 / 5` for the sender. -/
noncomputable def game : PersuasionGame (Fin 3) (Fin 5) where
  senderPayoff ω a := -((a : ℝ) / 2 - (ω + 3 / 5)) ^ 2
  receiverPayoff ω a := -((a : ℝ) / 2 - ω) ^ 2

/-- The three states have the same probability. -/
noncomputable def prior : StdSimplex ℝ (Fin 3) := .barycenter

private theorem iConvexComb_prior (f : Fin 3 → ℝ) :
    prior.iConvexComb f = (f 0 + f 1 + f 2) / 3 := by
  rw [iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [prior, StdSimplex.weights_barycenter_apply]
  ring

/-- The sender only says whether the state is `0`. -/
noncomputable def advice : Experiment (Fin 3) (Fin 2) := .deterministic ![0, 1, 1]

/-- The receiver plays `0` or `3 / 2`. -/
def reply : Fin 2 → Fin 5 := ![0, 3]

/-- To say whether the state is `0` is an equilibrium. -/
theorem isCheapTalkEquilibrium_advice :
    game.IsCheapTalkEquilibrium prior advice (.deterministic reply) := by
  refine IsOptimalRule.isCheapTalkEquilibrium (fun m b => ?_) fun ω _ m m' hm => ?_
  · rw [iConvexComb_prior, iConvexComb_prior]
    fin_cases m <;> fin_cases b <;>
      norm_num [advice, Experiment.deterministic, reply, game]
  · obtain rfl : ![0, 1, 1] ω = m := by
      by_contra h
      exact hm (by simp [advice, Experiment.deterministic, h])
    fin_cases ω <;> fin_cases m' <;> norm_num [reply, game]

/-- The sender does not reveal the state in any equilibrium, whatever the messages are. If no
message is used in two states, the receiver plays the state. But then the sender would rather send a
message for the state `1` when it is `0`. -/
theorem not_isCheapTalkEquilibrium_of_reveals {M : Type*} {σ : Experiment (Fin 3) M}
    (hσ : ∀ m ω ω', ω ≠ ω' → (σ ω).weights m = 0 ∨ (σ ω').weights m = 0)
    (ρ : Experiment M (Fin 5)) : ¬ game.IsCheapTalkEquilibrium prior σ ρ := by
  classical
  intro h
  -- The receiver could play the state that the message reveals.
  let d (m : M) : Fin 5 :=
    if (σ 1).weights m ≠ 0 then 2 else if (σ 2).weights m ≠ 0 then 4 else 0
  have hd (ω : Fin 3) : σ.postprocess (.deterministic d) ω = .single (![0, 2, 4] ω) := by
    refine (iConvexComb_congr fun m hm => ?_).trans (iConvexComb_const (σ ω) _)
    refine congrArg StdSimplex.single ?_
    fin_cases ω
    · have h₁ := (hσ m 0 1 (by decide)).resolve_left hm
      have h₂ := (hσ m 0 2 (by decide)).resolve_left hm
      simp [d, h₁, h₂]
    · exact ite_eq_left hm
    · have h₁ := (hσ m 2 1 (by decide)).resolve_left hm
      exact (ite_eq_right (not_not.mpr h₁)).trans (ite_eq_left hm)
  have hs := h.1 ![σ 1, σ 1, σ 2]
  have hr := h.2 (.deterministic d)
  simp only [hd, iConvexComb_single] at hr
  rw [iConvexComb_prior, iConvexComb_prior] at hs hr
  have e₀ : Experiment.postprocess ![σ 1, σ 1, σ 2] ρ 0 = σ.postprocess ρ 1 := rfl
  have e₁ : Experiment.postprocess ![σ 1, σ 1, σ 2] ρ 1 = σ.postprocess ρ 1 := rfl
  have e₂ : Experiment.postprocess ![σ 1, σ 1, σ 2] ρ 2 = σ.postprocess ρ 2 := rfl
  rw [e₀, e₁, e₂] at hs
  generalize σ.postprocess ρ = P at hs hr
  simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_five] at hs hr
  norm_num [game] at hs hr
  have h₀ := (P 0).weights_nonneg
  have h₁ := (P 1).weights_nonneg
  have h₂ := (P 2).weights_nonneg
  have t₀ : ∑ a, (P 0).weights a = 1 := by simp
  have t₁ : ∑ a, (P 1).weights a = 1 := by simp
  rw [Fin.sum_univ_five] at t₀ t₁
  linarith [h₀ 0, h₀ 1, h₀ 2, h₀ 3, h₀ 4, h₁ 0, h₁ 1, h₁ 2, h₁ 3, h₁ 4, h₂ 0, h₂ 1, h₂ 2, h₂ 3,
    h₂ 4]

/-- Without communication, the best action is `1`. -/
theorem isBestResponse_prior : game.IsBestResponse prior 2 := by
  intro b
  rw [iConvexComb_prior, iConvexComb_prior]
  fin_cases b <;> norm_num [game]

/-- The sender gains from the advice: they get `-79 / 150` instead of `-77 / 75`. -/
theorem sender_payoffs : game.expectedSenderPayoff prior advice reply = -79 / 150 ∧
    (prior.iConvexComb fun ω => game.senderPayoff ω 2) = -77 / 75 := by
  constructor
  · rw [expectedSenderPayoff, iConvexComb_prior]
    norm_num [advice, Experiment.deterministic, reply, game]
  · rw [iConvexComb_prior]
    norm_num [game]

/-- The receiver gains from the advice: they get `-1 / 6` instead of `-2 / 3`. -/
theorem receiver_payoffs :
    (prior.iConvexComb fun ω => (advice ω).iConvexComb fun m => game.receiverPayoff ω (reply m)) =
      -1 / 6 ∧ (prior.iConvexComb fun ω => game.receiverPayoff ω 2) = -2 / 3 := by
  constructor
  · rw [iConvexComb_prior]
    norm_num [advice, Experiment.deterministic, reply, game]
  · rw [iConvexComb_prior]
    norm_num [game]

end

end GameTheoryLib.Examples.BiasedAdvice

module

public import GameTheoryLib.Information.Communication.Persuasion

import GameTheoryLib.Information.Experiments.Blackwell
import GameTheoryLib.Information.Experiments.Posterior
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Cheap talk

The sender knows the state and sends a message, but cannot commit to a rule. The receiver sees the
message and chooses an action. In an equilibrium, neither player gains by changing their rule. There
is always a babbling equilibrium, in which the message says nothing about the state. No equilibrium
gives the sender more than the best experiment to which they could commit.

Reference: Crawford & Sobel, *Strategic Information Transmission* (1982), for the model only. The
paper was not compared with the statements here.
-/

namespace GameTheoryLib.PersuasionGame

public section

open Convexity MathlibExtras

variable {Ω A M : Type*} (G : PersuasionGame Ω A) (μ : StdSimplex ℝ Ω)

/-- The rules `σ` of the sender and `ρ` of the receiver are an equilibrium with messages in `M` if
neither player can increase their expected payoff by changing their own rule. -/
@[expose]
def IsCheapTalkEquilibrium (σ : Experiment Ω M) (ρ : Experiment M A) : Prop :=
  (∀ σ' : Experiment Ω M, (μ.iConvexComb fun ω => (σ'.postprocess ρ ω).iConvexComb
      (G.senderPayoff ω)) ≤ μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb
      (G.senderPayoff ω)) ∧
    ∀ ρ' : Experiment M A, (μ.iConvexComb fun ω => (σ.postprocess ρ' ω).iConvexComb
      (G.receiverPayoff ω)) ≤ μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb
      (G.receiverPayoff ω)

variable {G μ}

/-- **Babbling.** If the message does not depend on the state and the receiver always chooses the
same best action for the prior, neither player can gain. -/
theorem IsBestResponse.isCheapTalkEquilibrium {a : A} (ha : G.IsBestResponse μ a)
    (ν : StdSimplex ℝ M) :
    G.IsCheapTalkEquilibrium μ (fun _ : Ω => ν) (fun _ : M => .single a) := by
  refine ⟨fun σ' => ?_, fun ρ' => ?_⟩
  · simp [Experiment.postprocess]
  · simp only [Experiment.postprocess, iConvexComb_const, iConvexComb_single]
    rw [iConvexComb_comm]
    calc _ ≤ (ν.iConvexComb ρ').iConvexComb fun _ => μ.iConvexComb fun ω => G.receiverPayoff ω a :=
          iConvexComb_mono fun b _ => ha b
      _ = _ := iConvexComb_const _ _

/-- A criterion for equilibria in which the receiver does not mix. In every possible state, every
message that the sender uses must lead to the best action that some message leads to, and the
receiver's rule must be optimal. -/
theorem IsOptimalRule.isCheapTalkEquilibrium {σ : Experiment Ω M} {r : M → A}
    (hr : G.IsOptimalRule μ σ r)
    (hσ : ∀ ω, μ.weights ω ≠ 0 → ∀ m m', (σ ω).weights m ≠ 0 →
      G.senderPayoff ω (r m') ≤ G.senderPayoff ω (r m)) :
    G.IsCheapTalkEquilibrium μ σ (.deterministic r) := by
  have hdet (σ : Experiment Ω M) (ω : Ω) (f : A → ℝ) :
      (σ.postprocess (.deterministic r) ω).iConvexComb f = (σ ω).iConvexComb fun m => f (r m) := by
    rw [Experiment.postprocess, ← iConvexComb_assoc]
    simp only [Experiment.deterministic, iConvexComb_single]
  refine ⟨fun σ' => iConvexComb_mono fun ω hω => ?_, fun ρ' => ?_⟩
  · rw [hdet, hdet, ← iConvexComb_const (σ' ω) ((σ ω).iConvexComb _)]
    refine iConvexComb_mono fun m' _ => ?_
    rw [← iConvexComb_const (σ ω) (G.senderPayoff ω (r m'))]
    exact iConvexComb_mono fun m hm =>
      hσ ω (Finsupp.mem_support_iff.mp hω) m m' (Finsupp.mem_support_iff.mp hm)
  · simp_rw [hdet, Experiment.postprocess, ← iConvexComb_assoc]
    rw [Experiment.iConvexComb_iConvexComb_eq_sum, Experiment.iConvexComb_iConvexComb_eq_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    simp_rw [← iConvexComb_const_mul]
    rw [iConvexComb_comm, ← iConvexComb_const (ρ' m) (μ.iConvexComb _)]
    exact iConvexComb_mono fun b _ => hr m b

/-- In an equilibrium, the receiver would also follow the rule if they only learned the action that
it chooses. -/
theorem IsCheapTalkEquilibrium.isOptimalRule {σ : Experiment Ω M} {ρ : Experiment M A}
    (h : G.IsCheapTalkEquilibrium μ σ ρ) : G.IsOptimalRule μ (σ.postprocess ρ) id := by
  classical
  intro a b
  -- The receiver could play `b` whenever they are supposed to play `a`.
  have hdev := h.2 (ρ.postprocess (.deterministic fun x => if x = a then b else x))
  have hdiff (ω : Ω) : (σ.postprocess (ρ.postprocess
      (.deterministic fun x => if x = a then b else x)) ω).iConvexComb (G.receiverPayoff ω) -
      (σ.postprocess ρ ω).iConvexComb (G.receiverPayoff ω) =
        (σ.postprocess ρ ω).weights a * G.receiverPayoff ω b -
          (σ.postprocess ρ ω).weights a * G.receiverPayoff ω a := by
    rw [Experiment.postprocess_assoc, Experiment.postprocess, ← iConvexComb_assoc,
      ← iConvexComb_sub, ← mul_sub, ← iConvexComb_ite]
    refine iConvexComb_congr fun x _ => ?_
    rw [Experiment.deterministic, iConvexComb_single]
    split_ifs with hx
    · rw [hx]
    · exact sub_self _
  rw [← sub_nonpos, ← iConvexComb_sub] at hdev
  simp_rw [hdiff] at hdev
  rw [iConvexComb_sub] at hdev
  exact sub_nonpos.mp hdev

/-- No cheap talk equilibrium gives the sender more than the best experiment to which they could
commit.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Section I.C, p. 2600, for other
communication games too. -/
theorem IsCheapTalkEquilibrium.le_concaveEnvelope [Finite Ω] [Finite A] [Nonempty A]
    {σ : Experiment Ω M} {ρ : Experiment M A} (h : G.IsCheapTalkEquilibrium μ σ ρ) :
    (μ.iConvexComb fun ω => (σ.postprocess ρ ω).iConvexComb (G.senderPayoff ω)) ≤
      concaveEnvelope G.senderValue μ :=
  G.expectedSenderPayoff_le h.isOptimalRule

end

end GameTheoryLib.PersuasionGame

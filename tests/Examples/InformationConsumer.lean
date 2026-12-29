import GameTheoryLib.Information
import GameTheoryLib.Examples.Information
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section BiasedAdvice

open GameTheoryLib.Examples.BiasedAdvice

-- The best experiment gives the sender at least as much as the advice.
example : (-79 / 150 : ℝ) ≤ concaveEnvelope game.senderValue prior := by
  rw [← sender_payoffs.1]
  refine le_of_eq_of_le ?_ isCheapTalkEquilibrium_advice.le_concaveEnvelope
  refine Convexity.iConvexComb_congr fun ω _ => ?_
  rw [Experiment.postprocess, ← Convexity.iConvexComb_assoc]
  simp only [Experiment.deterministic, Convexity.iConvexComb_single]

end BiasedAdvice

section BinarySensor

open GameTheoryLib.Examples.BinarySensor Experiment

variable (ε η : Set.Icc (0 : ℝ) (1 / 2))

example (θ : Bool) : (sensor ε θ).weights (!θ) = ε.val := by
  cases θ <;> simp

example (θ : Bool) : (sensor ε).risk loss (deterministic id) θ = ε.val :=
  risk_copy ε θ

-- This lower bound covers every randomized rule, including a biased coin.
example (δ : Experiment Bool Bool) : ε.val ≤ (sensor ε).avgRisk loss .barycenter δ := by
  rw [avgRisk_eq]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ε.property.2)
    (add_nonneg ((δ false).weights_nonneg _) ((δ true).weights_nonneg _)))

example : (sensor ε).bayesRisk loss .barycenter ≤
    ((sensor ε).postprocess (sensor η)).bayesRisk loss .barycenter := by
  rw [sensor_postprocess, bayesRisk_eq, bayesRisk_eq, EReal.coe_le_coe_iff]
  exact le_crossover ε η

example (hε : ε.val < 1 / 2) (hη : 0 < η.val) :
    (sensor ε).minimaxRisk loss < ((sensor ε).postprocess (sensor η)).minimaxRisk loss := by
  rw [sensor_postprocess, minimaxRisk_eq, minimaxRisk_eq, EReal.coe_lt_coe_iff]
  exact lt_crossover ε η hε hη

-- Two independent one-quarter flips give error three eighths.
example :
    let P := sensor ⟨1 / 4, by norm_num⟩
    (P.postprocess P).bayesRisk loss .barycenter = ((3 / 8 : ℝ) : EReal) := by
  dsimp only
  rw [sensor_postprocess, bayesRisk_eq, EReal.coe_eq_coe_iff]
  norm_num [crossover]

-- Even a perfect sensor becomes uninformative after a fair flip.
example : ((sensor ⟨0, by norm_num⟩).postprocess (sensor ⟨1 / 2, by norm_num⟩)).minimaxRisk loss =
    ((1 / 2 : ℝ) : EReal) := by
  rw [sensor_postprocess, minimaxRisk_eq, EReal.coe_eq_coe_iff]
  norm_num [crossover]

end BinarySensor

section Prosecutor

open GameTheoryLib.Examples.Prosecutor

-- Three of ten accused are guilty, and the judge convicts six of ten.
example (μ : Convexity.StdSimplex ℝ (Fin 2)) (h : μ.weights 1 = 3 / 10) :
    concaveEnvelope game.senderValue μ = 3 / 5 ∧ game.senderValue μ = 0 := by
  rw [concaveEnvelope_eq μ (by rw [h]; norm_num), senderValue_eq, h]
  norm_num

end Prosecutor

section Teams

open GameTheoryLib.Examples TeamEstimation

example (γ : Bool → Bool → ℝ) : 7 ≤ binary.expectedCost γ := by
  rw [← expectedCost_estimate]
  exact isMinOn_iff.mp estimate_isTeamOptimal.2 γ (fun _ => Set.mem_univ _)

example (γ : Bool → Bool → ℝ) (h : binary.IsTeamOptimal γ) (i : Bool) :
    γ i true = 2 := by
  rw [(binary_isTeamOptimal_iff γ).mp h]
  rfl

-- With only the low bit observed, the very same rule remains optimal for
-- a zero target. The high-bit contribution of two is entirely unconstrained.
example : (TeamEstimation.team (Y := fun _ => Bool) (.single ()) (fun _ _ => false)
    (fun _ => 0) 1).IsTeamOptimal estimate := by
  apply (TeamEstimation.isTeamOptimal_iff _ _ _ (fun _ => zero_le_one) estimate).mpr
  intro i y hy
  cases y
  · simp [conditionalMean, estimate]
  · simp [eventWeight, Set.indicator] at hy

example : NonconvexTeam.team.IsPersonByPersonOptimal 0 ∧
    ¬ NonconvexTeam.team.IsTeamOptimal 0 :=
  ⟨NonconvexTeam.zero_isPersonByPersonOptimal, NonconvexTeam.zero_not_isTeamOptimal⟩

example (γ : Bool → Unit → ℝ) (i : Bool) :
    ConvexOn ℝ Set.univ (fun δ => NonconvexTeam.team.expectedCost (Function.update γ i δ)) :=
  NonconvexTeam.convexOn_unilateral γ i

example : ¬ ConvexOn ℝ NonconvexTeam.team.feasible NonconvexTeam.team.expectedCost :=
  NonconvexTeam.not_convexOn_expectedCost

end Teams

section UnsharedNews

open GameTheoryLib.Examples.UnsharedNews

-- Not every sender with information to share benefits from persuasion.
example : ¬ ∀ (G : PersuasionGame (Fin 2) (Fin 3)) (μ : Convexity.StdSimplex ℝ (Fin 2)) (a : Fin 3),
    G.IsBestResponse μ a → (μ.iConvexComb fun ω => G.senderPayoff ω a) = G.senderValue μ →
    (∃ ν : Convexity.StdSimplex ℝ (Fin 2),
      (ν.iConvexComb fun ω => G.senderPayoff ω a) < G.senderValue ν) →
    ∃ P : Experiment (Fin 2) (Fin 3), G.IsOptimalRule μ P id ∧
      G.senderValue μ < G.expectedSenderPayoff μ P id := by
  intro H
  obtain ⟨P, hP, h⟩ := H game prior 1 isBestResponse_prior.2
    (by rw [senderValue_prior]; exact Convexity.iConvexComb_const prior _) exists_lt_senderValue
  exact h.not_ge (expectedSenderPayoff_le_senderValue hP)

end UnsharedNews

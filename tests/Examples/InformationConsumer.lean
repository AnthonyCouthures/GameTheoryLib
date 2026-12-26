import GameTheoryLib
import GameTheoryLib.Examples.Information
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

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

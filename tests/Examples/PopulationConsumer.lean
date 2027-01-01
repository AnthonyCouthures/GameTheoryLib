import GameTheoryLib.MeanField
import GameTheoryLib.Population
import GameTheoryLib.Examples.Population
import Mathlib.Tactic.NormNum

open Convexity GameTheoryLib GameTheoryLib.Examples PopulationGame

-- Keep sections sorted alphabetically by topic.

section CrowdedBar

-- The payoffs are not continuous. Otherwise there would be a Nash equilibrium.
example : ¬ ∀ a, Continuous fun x => CrowdedBar.game.payoff x a := fun h =>
  let ⟨x, hx⟩ := CrowdedBar.game.exists_isNashEquilibrium h
  CrowdedBar.not_isNashEquilibrium x hx

-- A mean field game without continuous payoffs need not have an equilibrium either.
example (π : MeanFieldGame.Policy 0 Unit Bool) :
    ¬ CrowdedBar.game.toMeanFieldGame.IsEquilibrium π := by
  rw [isEquilibrium_toMeanFieldGame_iff]
  exact CrowdedBar.not_isNashEquilibrium _

end CrowdedBar

section HawkDove

-- One dove for every four hawks is the only Nash equilibrium of the first game.
example {x : StdSimplex ℝ (Fin 2)} (hx : (matching HawkDove.descendants).IsNashEquilibrium x) :
    x = HawkDove.balance :=
  HawkDove.isGloballyEvolutionarilyStable_balance.eq_of_isNashEquilibrium hx

end HawkDove

section NoCommonBarrier

-- The payoffs are not those of random matching. There, both notions of stability agree.
example (u : Fin 3 → Fin 3 → ℝ) : NoCommonBarrier.game ≠ matching u := by
  intro h
  refine NoCommonBarrier.not_isEvolutionarilyStable_state ?_
  have h₁ := NoCommonBarrier.resistsMutants_state
  rw [h] at h₁ ⊢
  exact isEvolutionarilyStable_matching_iff.mpr h₁

end NoCommonBarrier

section NoisyThrows

-- In the standard game, the uniform state is the only equilibrium with an entropy reward.
example {x : StdSimplex ℝ (Fin 3)}
    (h : (matching (RockPaperScissors.payoffs 1 1)).IsLogitEquilibrium 1 x) :
    x = RockPaperScissors.center :=
  (NoisyThrows.isLogitEquilibrium_iff_eq_center le_rfl one_pos).mp h

end NoisyThrows

section RockPaperScissors

-- If a win is worth as much as a loss costs, then the equilibrium is not globally evolutionarily
-- stable.
example : ¬ (matching (RockPaperScissors.payoffs 1 1)).IsGloballyEvolutionarilyStable
    RockPaperScissors.center := by
  intro h
  have h₁ := h (.single 0) fun h => by
    have := congrArg (fun x => x.weights 1) h
    norm_num [RockPaperScissors.center, Convexity.StdSimplex.weights_barycenter_apply] at this
  rw [← sub_pos, RockPaperScissors.groupPayoff_center_sub] at h₁
  norm_num at h₁

end RockPaperScissors

section RootPayoffs

-- The state does not have an invasion barrier either.
example : ¬ RootPayoffs.game.HasInvasionBarrier RootPayoffs.state := fun h =>
  RootPayoffs.not_isEvolutionarilyStable_state (isEvolutionarilyStable_iff_hasInvasionBarrier.mpr h)

-- So its payoffs are not Lipschitz.
example (K : ℝ) : ¬ RootPayoffs.game.IsLipschitz K := fun h =>
  RootPayoffs.not_isEvolutionarilyStable_state (h.isEvolutionarilyStable
    RootPayoffs.isNashEquilibrium_state (eventually_nhdsWithin_of_forall fun _ hy heq =>
      RootPayoffs.groupPayoff_lt_of_eq hy heq))

end RootPayoffs

section TwoRounds

-- The action `1` is not dominated in the whole game, but its share still converges to zero.
example {x : ℝ → StdSimplex ℝ (Fin 3)}
    (hx : (matching TwoRounds.payoffs).IsReplicatorSolution x) (h₀ : ∀ a, 0 < (x 0).weights a) :
    Filter.Tendsto (fun t => (x t).weights 1) Filter.atTop (nhds 0) :=
  hx.tendsto_weights_zero_of_isEliminated (continuous_payoff_matching _) h₀
    TwoRounds.isEliminated_compl 1 (by simp)

end TwoRounds

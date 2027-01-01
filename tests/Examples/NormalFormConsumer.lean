import GameTheoryLib.NormalForm
import GameTheoryLib.Examples.NormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples Set

-- Keep sections sorted alphabetically by topic.

section BilinearGame

-- One player reacts to the other, who does not react back.
example : ¬ (Examples.BilinearGame.game (N := Bool)
    fun i j => if i && !j then 1 else 0).toStrategicGame.IsExactPotentialGame := by
  rw [Examples.BilinearGame.isExactPotentialGame_iff]
  intro h
  simpa using h true false

end BilinearGame

section BimatrixComparison

open CMOP11 PayoffSpace TwoPlayerGame

example : table5.toPayoffSpace ∈ zeroSumSubspace BinaryActions := table5_zeroSum
example : table5.toPayoffSpace ∈ potentialSubspace BinaryActions :=
  (mem_potentialSubspace_iff_isExactPotentialGame _).mpr ⟨_, table5_potential⟩
example : table5.toPayoffSpace ∉ harmonicSubspace BinaryActions := table5_not_harmonic
example : table6.toPayoffSpace ∈ potentialSubspace BinaryActions :=
  (mem_potentialSubspace_iff_isExactPotentialGame _).mpr ⟨_, table6_potential⟩
example : zeroSumComponent BinaryActions table6.toPayoffSpace = table5.toPayoffSpace :=
  table6_zeroSumComponent

-- In the proof of arXiv Lemma 5.4 the equilibrium witness can be the second endpoint.
-- It shares the same opponents there, but cannot be adjacent to itself.
example :
    IsUnilateralEdge (table6.profile 1 0) (table6.profile 0 0) ∧
    table6.toStrategicGame.IsNashEquilibrium (table6.profile 0 0) ∧
    ¬ IsUnilateralEdge (table6.profile 0 0) (table6.profile 0 0) := by
  refine ⟨⟨.row, ?_, ?_⟩, ?_, IsUnilateralEdge.irrefl _⟩
  · funext i
    cases i <;> rfl
  · exact (show (0 : Fin 2) ≠ 1 by decide)
  · have hb : ∀ a : Fin 2, 2 * bonus a - 1 ≤ 2 * bonus 0 - 1 := by
      rw [Fin.forall_fin_two]
      norm_num [bonus]
    intro i a
    cases i <;> exact hb a

-- In the bottom-right cell both players receive -1 in the mean component.
example (i : TwoPlayer) :
    identicalInterestComponent BinaryActions table6.toPayoffSpace (table6.profile 1 1) i = -1 := by
  refine (table6_identicalInterestComponent (table6.profile 1 1) i).trans ?_
  change bonus 1 + bonus 1 - 1 = -1
  norm_num [bonus]

example : ‖table6.toPayoffSpace - (potentialSubspace BinaryActions).starProjection
    table6.toPayoffSpace‖ <
    ‖table6.toPayoffSpace - identicalInterestComponent BinaryActions table6.toPayoffSpace‖ :=
  table6_strict_distance

example (v : PayoffSpace (action Bool Bool) ℝ)
    (hd : payoffDiff _ v = payoffDiff _ (MatchingPennies.game ℝ).toTwoPlayerGame.toPayoffSpace)
    (he : ∀ p, (StrategicGame.ofPayoff _ v).IsParetoOptimal p ↔
      (StrategicGame.ofPayoff _ v).IsNashEquilibrium p) : False :=
  matchingPennies_no_pareto_alignment ⟨v, hd, he⟩

end BimatrixComparison

section Commitment

open Stackelberg

example : investment.toStrategicGame.IsNashEquilibrium (investment.profile false false) ∧
    investment.payoff₁ false false = 1 :=
  ⟨(investment_nash_iff false false).mpr ⟨rfl, rfl⟩, rfl⟩

example (rule : TieBreaking) : investment.payoff₁ false false < investment.stackelbergValue rule :=
  strict_advantage rule ((investment_nash_iff false false).mpr ⟨rfl, rfl⟩)

example : investment.stackelbergValue .pessimistic = 2 := by
  rw [TwoPlayerGame.pessimisticValue_eq_optimisticValue unique_bestResponse, investment_value]

example : ¬ ∃! b, tiedInvestment.IsFollowerBestResponse false b := by
  intro hu
  exact Bool.false_ne_true (hu.unique tied_best_responses.1 tied_best_responses.2)

example : tiedInvestment.payoff₁ true true < tiedInvestment.payoff₁ false true := by
  rw [pessimistic_equilibrium.payoff_eq_stackelbergValue,
    optimistic_equilibrium.payoff_eq_stackelbergValue]
  exact pessimistic_lt_optimistic

-- A tie at the Nash row can invalidate the pessimistic payoff bound.
example : tiedInvestment.toStrategicGame.IsNashEquilibrium (tiedInvestment.profile false true) ∧
    tiedInvestment.stackelbergValue .pessimistic < tiedInvestment.payoff₁ false true := by
  refine ⟨tied_nash, ?_⟩
  rw [tied_values.2]
  decide

end Commitment

section ConcavePotentials

-- Two firms, price `10 - Q`, marginal cost one: each produces three.
example (σ : (Cournot.game (N := Bool) 10 1 (fun _ t => 1 * t) fun _ => 5).toStrategicGame.Profile)
    (h : (Cournot.game 10 1 (fun _ t => 1 * t) fun _ => 5).toStrategicGame.IsNashEquilibrium σ)
    (i : Bool) : (σ i).val = 3 := by
  rw [(Cournot.isNashEquilibrium_iff one_pos (by norm_num) (by norm_num) σ).mp h i]
  norm_num

-- Costs can differ between firms.
example : ∃! σ, (Cournot.game (N := Bool) 4 1 (fun i t => if i then t else 2 * t)
    fun _ => 4).toStrategicGame.IsNashEquilibrium σ := by
  refine Cournot.existsUnique_isNashEquilibrium one_pos (fun i => ?_) (fun i => ?_)
    fun _ => by norm_num
  · cases i
    · exact (LinearMap.mulLeft ℝ (2 : ℝ)).convexOn (convex_Icc _ _)
    · exact convexOn_id (convex_Icc _ _)
  · cases i
    · exact (differentiable_id.const_mul (2 : ℝ)).differentiableOn
    · exact differentiableOn_id

example : ¬ ∃! σ, ConcavePotentialTies.game.toStrategicGame.IsNashEquilibrium σ := fun h =>
  let ⟨_, _, hσ, hτ, hne⟩ := ConcavePotentialTies.exists_isNashEquilibrium_ne
  hne (h.unique hσ hτ)

end ConcavePotentials

section Coordination

open Convexity Examples.Coordination

-- Two fair coins are an equilibrium, but any agreement has a larger expected potential.
example (a : Bool) : game.mixedExtension.IsNashEquilibrium (fun _ => .barycenter) ∧
    game.expectedValue potential (fun _ => .barycenter) <
      game.expectedValue potential (fun _ => .single a) := by
  have hμ (_ a : Bool) : (.barycenter : StdSimplex ℝ Bool).weights a = 1 / 2 := by
    rw [StdSimplex.weights_barycenter_apply]
    norm_num
  exact ⟨isNashEquilibrium_of_uniform hμ, expectedValue_lt_of_uniform hμ a⟩

end Coordination

section Coupled

open CoupledQuadratic

example : StrictlyMonotoneOn CoupledQuadratic.game.feasible field :=
  stronglyMonotone.strict (by norm_num)

example (x y : EuclideanSpace ℝ Bool) :
    dist (field x) (field y) ≤ (NNReal.sqrt 5 : ℝ) * dist x y :=
  lipschitz.dist_le_mul x y

-- A binding upper constraint can leave a nonzero field at equilibrium.
example : CoupledQuadratic.game.toStrategicGame.IsNashEquilibrium solution ∧
    field (CoupledQuadratic.game.profileEquiv solution) false = -(1 / 2 : ℝ) := by
  refine ⟨(CoupledQuadratic.isNashEquilibrium_iff solution).mpr rfl, ?_⟩
  rw [field_apply]
  change 2 * (1 : ℝ) - (2 + 1 / 2) = -(1 / 2 : ℝ)
  norm_num

example (y : CoupledQuadratic.game.feasible) :
    let x := CoupledQuadratic.game.profileEquiv solution
    0 ≤ inner ℝ (field x) (y.val - x.val) :=
  solution_solvesVI y y.property

example {σ : CoupledQuadratic.game.toStrategicGame.Profile}
    (h : CoupledQuadratic.game.toStrategicGame.IsNashEquilibrium σ) :
    (σ false).val = (1 : ℝ) ∧ (σ true).val = (1 / 2 : ℝ) := by
  rw [unique_nash.unique h ((CoupledQuadratic.isNashEquilibrium_iff solution).mpr rfl)]
  exact ⟨rfl, rfl⟩

end Coupled

section CyclicCongestion

open Examples.CyclicCongestion

-- No constant below 5/2 bounds the cost of all equilibria.
example (c : ℚ) (h : ∀ σ τ, network.toStrategicGame.IsNashEquilibrium σ →
    network.socialCost σ ≤ c * network.socialCost τ) : 5 / 2 ≤ c := by
  have h := h _ (fun _ => true) isNashEquilibrium_neighbours
  rw [socialCost_neighbours, socialCost_own] at h
  linarith

-- The best equilibrium is optimal here.
example : ∃ σ, network.toStrategicGame.IsNashEquilibrium σ ∧
    ∀ τ, network.socialCost σ ≤ network.socialCost τ :=
  ⟨_, isNashEquilibrium_own, socialCost_own_le⟩

end CyclicCongestion

section CyclicCrowding

open GameTheoryLib.Examples.CyclicCrowding

-- The solution is unique although the field is not strictly monotone.
example : (∃! x : probabilitySimplex (Fin 3), SolvesVI (probabilitySimplex (Fin 3)) field x) ∧
    ¬ StrictlyMonotoneOn (probabilitySimplex (Fin 3)) field := by
  obtain ⟨x, hx⟩ := exists_solvesVI
  refine ⟨⟨x, hx, fun y hy => Subtype.ext ?_⟩, not_strictlyMonotone⟩
  ext i
  rw [(solvesVI_iff y).mp hy, (solvesVI_iff x).mp hx]

end CyclicCrowding

section CyclicSubmodular

-- Three players in a submodular game can lack a pure equilibrium.
example : ¬ ∃ σ, Examples.CyclicSubmodular.game.IsNashEquilibrium σ :=
  Examples.CyclicSubmodular.not_exists_isNashEquilibrium

end CyclicSubmodular

section FrankWolfeZigzag

open GameTheoryLib.Examples.FrankWolfeZigzag

-- The run never reaches the maximizer, but its value and its gap converge.
example {k : ℕ} (hk : 2 ≤ k) : iterate k ≠ 1 / 2 ∧
    objective (1 / 2) - objective (iterate k) ≤ 2 * 2 / (k + 2) ∧
    slope (iterate k) (target k - iterate k) ≤ 2 * 2 / √(k + 2) :=
  ⟨iterate_ne k,
    isFrankWolfe.sub_le (convex_Icc 0 1) hasCurvatureBound (fun x _ y _ => sub_le_slope x y)
      (fun _ => rfl) (by omega) (by norm_num),
    isFrankWolfe.gain_le_of_last (convex_Icc 0 1) hasCurvatureBound
      (fun x _ y _ => sub_le_slope x y) (fun _ => rfl) hk (isFrankWolfe.target_mem k)⟩

end FrankWolfeZigzag

section GameGraphs

open CMOP11 PayoffSpace TwoPlayer

-- With one companion, switching roads has zero gain for s.
example : roadGains roadSharing ![false, true, false] 0 = 0 := by
  have h := congrFun (Prod.mk.inj (roadSharing_flows ![false, true, false])).1 0
  norm_num at h
  exact h

example : roadGains (harmonicComponent Roads roadSharing) ![false, false, false] 0 = 2 := by
  have h := roadSharing_flows ![false, false, false]
  simp only [Prod.mk.injEq] at h
  have he := congrFun h.2.2 0
  norm_num at he
  exact he

example : curl Roads (payoffDiff Roads roadSharing) = 0 :=
  LinearMap.congr_fun (curl_comp_payoffDiff Roads) roadSharing

example : payoffDiff Roads roadSharing ∉ (coboundary Roads).range :=
  roadSharing_mixed_flow.1

example : divergence Roads (payoffDiff Roads roadSharing) ≠ 0 :=
  roadSharing_mixed_flow.2

example : payoffDiff BinaryActions battle.toPayoffSpace (battle.profile 1 0) row (0 : Fin 2) = 3 :=
  congrArg (fun t => t.2.1) battle_flows

example : battle.toStrategicGame.IsNashEquilibrium (battle.profile 1 1) :=
  (battle_nash_iff 1 1).mpr rfl

end GameGraphs

section GeneralizedRPS

open CMOP11 PayoffSpace

variable (x y z : ℝ)

example : nonStrategicComponent Actions (generalizedRPS x y z).toPayoffSpace =
    (rpsNonStrategic x y z).toPayoffSpace := generalizedRPS_nonStrategicComponent x y z

example : potentialComponent Actions (generalizedRPS x y z).toPayoffSpace =
    (rpsPotential x y z).toPayoffSpace := generalizedRPS_potentialComponent x y z

example : harmonicComponent Actions (generalizedRPS x y z).toPayoffSpace =
    (rpsHarmonic x y z).toPayoffSpace := generalizedRPS_harmonicComponent x y z

-- Rock against paper has stake 3x in the game and x + y + z in its harmonic part.
example : (generalizedRPS x y z).payoff₁ 0 1 = -(3 * x) := rfl
example : (rpsHarmonic x y z).payoff₂ 0 1 = x + y + z := by
  change - -(x + y + z) = _
  rw [neg_neg]

example : (generalizedRPS (1 / 3) (1 / 3) (1 / 3)).toPayoffSpace ∈
    normalizedHarmonicSubspace Actions := by
  rw [generalizedRPS_one_third]
  exact cycleGame_mem_normalizedHarmonic 1

example : potentialComponent Actions (generalizedRPS (1 / 3) (1 / 3) (1 / 3)).toPayoffSpace = 0 :=
  rockPaperScissors_potentialComponent

end GeneralizedRPS

section Hodge

open HodgeDecomposition PayoffSpace Convexity

example :
    potentialComponent Actions matchingPennies = 0 ∧
      harmonicComponent Actions matchingPennies ≠ 0 ∧
      nonStrategicComponent Actions matchingPennies = constPayoff (1 / 2) :=
  ⟨matchingPennies_potentialComponent,
    matchingPennies_harmonicComponent ▸ matchingPenniesHarmonic_ne_zero,
    matchingPennies_nonStrategicComponent⟩

example :
    (StrategicGame.ofPayoff Actions matchingPennies).mixedExtension.IsNashEquilibrium
      (fun _ => (StdSimplex.barycenter : MixedStrategy Bool)) :=
  matchingPennies_uniform_nash

example :
    harmonicComponent Actions twoRoute = 0 ∧
      potentialComponent Actions twoRoute = twoRoutePotential ∧
      nonStrategicComponent Actions twoRoute = constPayoff (-(3 / 2)) :=
  ⟨twoRoute_harmonicComponent, twoRoute_potentialComponent, twoRoute_nonStrategicComponent⟩

example :
    potentialComponent Actions composite ≠ 0 ∧
      harmonicComponent Actions composite ≠ 0 ∧
      nonStrategicComponent Actions composite ≠ 0 :=
  ⟨composite_potentialComponent_ne_zero,
    composite_harmonicComponent_ne_zero,
    composite_nonStrategicComponent_ne_zero⟩

end Hodge

section InfiniteLine

-- Neighbours who prefer to agree have an exact potential, although it is not the sum over all pairs.
example : (InfiniteLine.game fun a b : Bool => if a = b then (1 : ℤ) else 0).IsExactPotentialGame ∧
    {S | InfiniteLine.pairTerm (fun a b : Bool => if a = b then (1 : ℤ) else 0) S
      (fun _ => true) ≠ 0}.Infinite :=
  ⟨InfiniteLine.isExactPotentialGame _, InfiniteLine.infinite_pairTerm_ne_zero (by simp)⟩

-- No exact potential of the agreement game is continuous, so none is constant.
example (c : ℝ) : ¬InfiniteLine.agreementGame.IsExactPotential fun _ : ℤ → Bool => c := fun h =>
  InfiniteLine.not_continuous h continuous_const

end InfiniteLine

section LargestNumber

-- The finiteness assumption of Nash's theorem cannot be dropped.
example : ¬ ∀ G : StrategicGame.{0, 0, 0} (Fin 2) ℝ, (∀ i, Nonempty (G.strategy i)) →
    ∃ μ, G.mixedExtension.IsNashEquilibrium μ := by
  intro h
  obtain ⟨μ, hμ⟩ := h LargestNumber.game fun _ => ⟨(0 : ℕ)⟩
  exact LargestNumber.not_isNashEquilibrium_mixedExtension μ hμ

end LargestNumber

section MatchingPennies

open GameTheoryLib.Examples.MatchingPennies

-- Even without a pure saddle the follower matches the sign, costing the leader one.
example (rule : TieBreaking) : (game ℤ).toTwoPlayerGame.stackelbergValue rule = -1 := by
  rw [ZeroSumGame.stackelbergValue_eq_neg_upperValue, upperValue_eq_one]

example (p q : MixedStrategy Bool) :
    (game ℝ).expectedCost p q = (game ℝ).expectedCost q p := by
  rw [expectedCost_eq_sum_mul, expectedCost_eq_sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

example (p q : MixedStrategy Bool) :
    (game ℝ).mixedExtension.cost .barycenter q = (game ℝ).mixedExtension.cost p .barycenter :=
  (expectedCost_uniform_left q).trans (expectedCost_uniform_right p).symm

example {p q : MixedStrategy Bool} (h : (game ℝ).mixedExtension.IsSaddlePoint p q) :
    (game ℝ).expectedCost p q = 1 / 2 :=
  (h.cost_eq uniform_saddle).trans (expectedCost_uniform_left .barycenter)

example :
    (game ℝ).lowerValue < (⨆ q, ⨅ p, (game ℝ).expectedCost p q) ∧
      (⨅ p, ⨆ q, (game ℝ).expectedCost p q) < (game ℝ).upperValue := by
  rw [lowerValue_eq_zero, upperValue_eq_one, mixed_maximin_eq_half, mixed_minimax_eq_half]
  norm_num

end MatchingPennies

section MaxCut

-- In a triangle with unit weights, putting one player alone is an equilibrium.
example : (MaxCut.game fun _ _ : Fin 3 => (1 : ℤ)).IsNashEquilibrium
    (fun i => decide (i = 0)) := by
  rw [MaxCut.isNashEquilibrium_iff]
  decide

-- Putting everyone on the same side is not.
example : ¬ (MaxCut.game fun _ _ : Fin 3 => (1 : ℤ)).IsNashEquilibrium (fun _ => true) := by
  rw [MaxCut.isNashEquilibrium_iff]
  decide

example (c : Fin 5 → Fin 5 → ℤ) (hc : ∀ i j, c i j = c j i) :
    ∃ σ, (MaxCut.game c).IsNashEquilibrium σ :=
  MaxCut.exists_isNashEquilibrium hc

end MaxCut

section NoBestReply

-- Without best responses, a game with countably many profiles and no best-response cycle
-- need not have a best-response potential.
example : Countable NoBestReply.game.Profile ∧
    (∀ σ τ, NoBestReply.game.BestResponds σ τ → ¬ Relation.ReflTransGen
      (fun ρ ρ' => ∃ i a, ρ' = StrategicGame.deviate ρ i a ∧
        NoBestReply.game.IsBestResponse ρ i a) τ σ) ∧
    ¬ ∃ Φ : NoBestReply.game.Profile → ℝ, NoBestReply.game.IsBestResponsePotential Φ :=
  ⟨NoBestReply.countable_profile, fun _ _ => NoBestReply.no_best_response_cycle,
    fun ⟨Φ, h⟩ => NoBestReply.not_isBestResponsePotential Φ h⟩

end NoBestReply

section PotentialClasses

open Examples.PotentialClasses

-- Exact, ordinal and generalized ordinal potential games are three different classes.
example : dilemma.IsOrdinalPotentialGame ℕ ∧ ¬ dilemma.IsExactPotentialGame :=
  ⟨⟨_, dilemma_isOrdinalPotential⟩, dilemma_not_isExactPotentialGame⟩

example : (∃ Φ : indifference.Profile → ℕ, indifference.IsGeneralizedOrdinalPotential Φ) ∧
    ¬ indifference.IsOrdinalPotentialGame ℝ :=
  ⟨⟨_, indifference_isGeneralizedOrdinalPotential⟩, indifference_not_isOrdinalPotentialGame⟩

end PotentialClasses

section PotentialPrisonersDilemma

open Examples.PotentialPrisonersDilemma

-- The payoffs of the usual prisoner's dilemma, with a potential that peaks at defection.
example : (game (0 : ℤ) (-1) (-4) (-6)).IsExactPotential (potential 0 (-1) (-4) (-6)) ∧
    potential (0 : ℤ) (-1) (-4) (-6) (fun _ => true) = 3 :=
  ⟨isExactPotential _ _ _ _, by decide⟩

example (σ : Bool → Bool) :
    (game (0 : ℤ) (-1) (-4) (-6)).IsNashEquilibrium σ ↔ σ = fun _ => true :=
  isNashEquilibrium_iff (by decide) (by decide) σ

-- Matching pennies fails the four-cycle test directly in strategic form.
example : ¬ (MatchingPennies.game ℝ).toStrategicGame.IsExactPotentialGame :=
  not_isExactPotentialGame_matchingPennies

end PotentialPrisonersDilemma

section PowerAllocation

open Examples.PowerAllocation

-- All Nash equilibria have the same potential value.
example {h : Fin 2 → Fin 3 → ℝ} {s : Fin 3 → ℝ} {P : Fin 2 → ℝ} (hh : ∀ i q, 0 < h i q)
    (hs : ∀ q, 0 < s q) {σ τ : (game h s P).toStrategicGame.Profile}
    (hσ : (game h s P).toStrategicGame.IsNashEquilibrium σ)
    (hτ : (game h s P).toStrategicGame.IsNashEquilibrium τ) :
    potential h s ((game h s P).profileEquiv σ) = potential h s ((game h s P).profileEquiv τ) :=
  le_antisymm (((isNashEquilibrium_iff_isMaxOn hh hs τ).mp hτ) (Subtype.property _))
    (((isNashEquilibrium_iff_isMaxOn hh hs σ).mp hσ) (Subtype.property _))

end PowerAllocation

section PowerControl

open Examples.PowerControl
open scoped NNReal

-- Two users with success rate `exp (-c / x)` have an equilibrium if and only if `c < 1`.
example {h : Fin 2 → ℝ≥0} (hh : ∀ i, 0 < h i) {c : ℝ≥0} (hc : 0 < c) :
    (∃ p, (game h 1 (fun _ => 1) fun x => Real.exp (-(c / x))).IsNashEquilibrium p) ↔ c < 1 := by
  rw [exists_isNashEquilibrium_iff hh one_pos (fun _ => one_pos) (isPeak_exp (by exact_mod_cast hc))]
  norm_num

end PowerControl

section PriceCompetition

open Examples.PriceCompetition

-- Strong cross effects do not matter for existence.
example : ∃ p, (game (fun _ : Fin 2 => 1) (fun _ _ => 5) 1).IsNashEquilibrium p :=
  let ⟨p, _, hp, _⟩ := exists_isNashEquilibrium_bounds (a := fun _ => 1)
    (fun _ _ => by norm_num) zero_le_one
  ⟨p, hp⟩

end PriceCompetition

section PseudoPotentialCycle

open Examples.PseudoPotentialCycle

-- An equilibrium exists, but best-response play need not find it.
example : (∃ σ, game.IsNashEquilibrium σ) ∧
    ∃ p : ℕ → game.Profile, ∀ n, game.BestResponds (p n) (p (n + 1)) :=
  have : Nonempty game.Profile := ⟨pair 0 0⟩
  ⟨isPseudoPotential.exists_isNashEquilibrium, exists_infinite_best_response_path⟩

end PseudoPotentialCycle

section RectangularHarmonic

open CMOP11 PayoffSpace TwoPlayerGame

example : (tableB 1 0).payoff₁ 0 0 = 3 := by norm_num [tableB]

example : (tableB 0 1).payoff₂ 1 2 = -2 := by norm_num [tableB]

example (α β : ℝ) : (tableB α β).toPayoffSpace ∈ normalizedHarmonicSubspace RectActions :=
  tableB_mem α β

-- Unequal action counts allow a nonzero payoff sum even after normalization.
example : (tableB 1 0).toPayoffSpace ∉ zeroSumSubspace RectActions := by
  intro h
  have hz := (mem_zeroSumSubspace_iff RectActions).mp h ((tableB 1 0).profile 0 0)
  change (tableB 1 0).payoff₁ 0 0 + (tableB 1 0).payoff₂ 0 0 = 0 at hz
  norm_num [tableB] at hz

example (α β : ℝ) :
    ∃ f : ℝ → MixedStrategy (Fin 3), Function.Injective f ∧
      ∀ t, (StrategicGame.ofPayoff RectActions (tableB α β).toPayoffSpace).mixedExtension.IsNashEquilibrium
        (mixedPair .barycenter (f t)) :=
  rectangular_continuum (u := (tableB α β).toPayoffSpace) (tableB_mem α β).2

example : (tableB 0 0).toStrategicGame.mixedExtension.IsNashEquilibrium
    (mixedPair (.single 0) (.single 2)) :=
  tableB_zero_all_mixed _ _

example : ∃ μ : Convexity.StdSimplex ℝ (∀ i, BinaryActions i),
    (StrategicGame.ofPayoff BinaryActions 0).IsCorrelatedEquilibrium μ ∧
      ∀ p : ∀ i, MixedStrategy (BinaryActions i), μ ≠ independentProduct p :=
  zeroGame_nonproduct

end RectangularHarmonic

section ScalarQuadraticSaddle

open QuadraticSaddle

example (x : ℝ) :
    (QuadraticSaddle.game 1 2 x).IsSaddlePoint (-(4 / 7 : ℝ) * x) ((1 / 7 : ℝ) * x) := by
  have h := (isSaddlePoint_iff_of_one_lt_sq (ρ := 1) (γ := 2) (by norm_num) (by norm_num) x
    (-(4 / 7 : ℝ) * x) ((1 / 7 : ℝ) * x)).mpr
  apply h
  simp only [uStar, wStar]
  constructor <;> ring

example (x : ℝ) :
    (QuadraticSaddle.game 1 2 x).cost (uStar 1 2 x) (wStar 1 2 x) = (4 / 7 : ℝ) * x ^ 2 := by
  rw [cost_saddle_of_one_lt_sq (by norm_num) (by norm_num) x]
  ring

example (x : ℝ) :
    (QuadraticSaddle.game 1 1 x).IsSaddlePoint (-x) x ∧
      (QuadraticSaddle.game 1 1 x).cost (-x) x = x ^ 2 := by
  refine ⟨by simpa using isSaddlePoint_boundary (ρ := 1) (γ := 1) (by norm_num) (by norm_num) x, ?_⟩
  simpa using cost_boundary (ρ := 1) (γ := 1) (by norm_num) x

example (x u : ℝ) :
    ¬ BddAbove (Set.range ((QuadraticSaddle.game 1 (1 / 2) x).cost u)) ∧
      ¬ ∃ u' w', (QuadraticSaddle.game 1 (1 / 2) x).IsSaddlePoint u' w' :=
  ⟨not_bddAbove_of_sq_lt_one (by norm_num) x u, no_saddle_of_sq_lt_one (by norm_num) x⟩

example {ρ γ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    (∃ u w, (QuadraticSaddle.game ρ γ x).IsSaddlePoint u w) ↔ 1 ≤ γ ^ 2 :=
  QuadraticSaddle.exists_saddle_iff hρ x

end ScalarQuadraticSaddle

section SquareRootLoss

open Examples.SquareRootLoss Set

-- Although the field is not monotone, zero is the only solution of the variational inequality.
example (x : Icc (0 : ℝ) 1) (hx : SolvesVI (Icc 0 1) field x) : (x : ℝ) = 0 :=
  isVariationallyStable.mem_of_solvesVI hx

end SquareRootLoss

section TwoRouteAndMinimax

example : TwoRoute.network.rosenthalPotential (fun i => i) -
    TwoRoute.network.rosenthalPotential (fun _ => false) = 1 := by
  rw [TwoRoute.potential_eq, TwoRoute.potential_eq]
  decide

example : TwoRoute.network.rosenthalPotential (fun _ => false) <
    TwoRoute.network.rosenthalPotential (fun i => i) :=
  TwoRoute.isExactPotential.isOrdinalPotential.isGeneralizedOrdinalPotential
    TwoRoute.switch_improves

example : TwoRoute.game.IsNashEquilibrium (fun i => !i) :=
  (TwoRoute.isNashEquilibrium_iff _).mpr (by decide)

example : ¬ TwoRoute.game.IsNashEquilibrium (fun _ => true) := by
  rw [TwoRoute.isNashEquilibrium_iff]
  decide

-- Unique equilibrium does not imply the existence of an improvement potential.
example : (∃! σ, MatchingPenniesExit.game.IsNashEquilibrium σ) ∧
    ¬ MatchingPenniesExit.game.IsOrdinalPotentialGame ℝ :=
  ⟨MatchingPenniesExit.unique_nash, MatchingPenniesExit.not_isOrdinalPotentialGame ℝ⟩

example (Φ : MatchingPenniesExit.game.Profile → ℤ) :
    ¬ MatchingPenniesExit.game.IsGeneralizedOrdinalPotential Φ :=
  fun h => MatchingPenniesExit.no_generalizedOrdinalPotential ℤ ⟨Φ, h⟩

example : IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1) (QuadraticMinimax.game 1).cost 0 0 :=
  (QuadraticMinimax.zero_saddle_iff zero_le_one).mpr le_rfl

example : ¬ ∃ u ∈ Icc (-1 : ℝ) 1, ∃ w ∈ Icc (-1 : ℝ) 1,
    IsSaddlePointOn (Icc (-1) 1) (Icc (-1) 1) (QuadraticMinimax.game (1 / 2)).cost u w := by
  rw [QuadraticMinimax.exists_saddle_iff]
  norm_num

end TwoRouteAndMinimax

section UnboundedPotential

open Examples.UnboundedPotential

-- Bounded payoffs and an ordinal potential do not give an approximate equilibrium.
example : game.IsOrdinalPotentialGame ℝ ∧ ¬ ∃ σ, game.IsApproxNashEquilibrium (1 / 2) σ :=
  ⟨⟨_, isOrdinalPotential⟩, fun ⟨σ, hσ⟩ =>
    not_isApproxNashEquilibrium (by linarith [Real.two_le_pi]) σ hσ⟩

end UnboundedPotential

section WeightedPrisonersDilemma

open Examples.PotentialPrisonersDilemma Examples.WeightedPrisonersDilemma

-- Payoffs scaled by two and three keep an ordinal potential but lose every exact one.
example : (scaledGame (fun i => if i then 3 else 2) (0 : ℤ) (-1) (-4) (-6)).IsOrdinalPotential
      (potential 0 (-1) (-4) (-6)) ∧
    ¬ (scaledGame (fun i => if i then 3 else 2) (0 : ℤ) (-1) (-4) (-6)).IsExactPotentialGame :=
  ⟨(isWeightedPotential _ _ _ _ _).isOrdinalPotential fun i => by cases i <;> decide,
    not_isExactPotentialGame⟩

end WeightedPrisonersDilemma

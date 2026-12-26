import GameTheoryLib
import GameTheoryLib.Examples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open GameTheoryLib.Examples.MatchingPennies

example : (game ℕ).lowerValue < (game ℕ).upperValue := by
  rw [lowerValue_eq_zero, upperValue_eq_one]
  exact Nat.zero_lt_one

example : ¬ ∃ u w, (game ℕ).IsSaddlePoint u w :=
  no_pure_saddle ℕ

open GameTheoryLib GameTheoryLib.MathlibExtras

section RepeatedMatchingPennies

open NoRegret Real

example (k : ℕ) :
    externalRegret cycleRow ((game ℝ).rowLoss cycleColumn) (4 * k) = 0 ∧
      externalRegret cycleColumn ((game ℝ).columnLoss cycleRow) (4 * k) = 0 :=
  cycle_regrets k

example {k : ℕ} (h : 0 < 4 * k) :
    (game ℝ).mixedSaddleGap (empirical h cycleRow) (empirical h cycleColumn) <
      (game ℝ).mixedSaddleGap (cycleRow (4 * k - 1)) (cycleColumn (4 * k - 1)) := by
  rw [cycle_empirical_gap, cycle_gap]
  exact zero_lt_one

example : (game ℝ).mixedExtension.IsSaddlePoint
    (empirical (T := 8) (by decide) cycleRow) (empirical (T := 8) (by decide) cycleColumn) :=
  cycle_saddle (k := 2) (by decide)

-- A concrete simultaneous Hedge path. Both signs tie against a fair opponent.
open Convexity in
example (η : ℝ) (t : ℕ) :
    let fair : ℕ → MixedStrategy Bool := fun _ => .barycenter
    hedge η ((game ℝ).rowLoss fair) t = fair t ∧
      hedge η ((game ℝ).columnLoss fair) t = fair t := by
  intro fair
  have tied (loss : ℕ → Bool → ℝ) (h : ∀ s b, loss s b = 1 / 2) :
      hedge η loss t = StdSimplex.barycenter := by
    ext b
    rw [hedge_weights, StdSimplex.weights_barycenter_apply]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_mul_eq_div_div_swap, div_self (Real.exp_pos _).ne', one_div]
  constructor
  · apply tied
    intro s b
    simpa only [ZeroSumGame.rowLoss, fair, ZeroSumGame.expectedCost, iConvexComb_single] using
      expectedCost_uniform_right (.single b)
  · apply tied
    intro s b
    have h := expectedCost_uniform_left (.single b)
    rw [ZeroSumGame.expectedCost_eq_iConvexComb_right, iConvexComb_single] at h
    change 1 - (StdSimplex.barycenter (K := ℝ)).iConvexComb (fun u => (game ℝ).cost u b) = 1 / 2
    rw [h]
    norm_num

example {T : ℕ} (hT : 0 < T) (p q : ℕ → MixedStrategy Bool)
    (hp : ∀ t < T, p t = hedge (√(8 * log 2 / T)) ((game ℝ).rowLoss q) t)
    (hq : ∀ t < T, q t = hedge (√(8 * log 2 / T)) ((game ℝ).columnLoss p) t) :
    (game ℝ).mixedSaddleGap (empirical hT p) (empirical hT q) ≤ √(2 * log 2 / T) :=
  hedge_gap_le hT p q hp hq

end RepeatedMatchingPennies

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

open GameTheoryLib.Examples Set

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

section Information

open DynamicGame SignCancellation

-- A single law works against both first signs. Every fixed plan can be defeated.
example : (∀ q, feedbackGame.cost cancel q = 0) ∧
    ∀ p, ∃ q, openLoopGame.cost p q = 1 :=
  ⟨cancel_cost, openLoop_forced⟩

example (p q : Fin 2 → Unit → Bool) (h : p 1 () ≠ q 0 ()) : openLoopGame.cost p q = 0 := by
  rw [openLoop_cost]
  simp [MatchingPennies.game, h]

-- The cost bound transfers from state feedback to full history.
example : SignCancellation.game.CanGuarantee none fullHistory (simultaneous openLoop) 0 :=
  (historyRefines stateFeedback).canGuarantee
    ((SignCancellation.game.upperValue_le_iff_canGuarantee none stateFeedback
      (simultaneous openLoop)).mp feedback_upperValue.le)

example : ¬ SignCancellation.game.CanGuarantee none openLoop (simultaneous openLoop) 0 := by
  rw [← upperValue_le_iff_canGuarantee]
  intro h
  exact feedback_lt_openLoop.not_ge (h.trans (Nat.zero_le _))

example : openLoopGame.upperValue = feedbackGame.upperValue + 1 := by
  rw [openLoop_upperValue, feedback_upperValue]

-- Even an observing disturbance cannot spoil cancellation. Work backward
-- from the second move, where the controller sees the first sign.
example : SignCancellation.game.minimaxValue 0 none = feedbackGame.upperValue := by
  have second (b : Bool) :
      SignCancellation.game.minimaxValue (1 : Fin 2).castSucc (some b) ≤ 0 := by
    rw [minimaxValue_castSucc, ZeroSumGame.upperValue_le_iff]
    refine ⟨!b, fun w => ?_⟩
    rw [show (1 : Fin 2).succ = Fin.last 2 from rfl, minimaxValue_last]
    cases b <;> cases w <;> decide
  rw [feedback_upperValue]
  apply Nat.eq_zero_of_le_zero
  change SignCancellation.game.minimaxValue (0 : Fin 2).castSucc none ≤ 0
  rw [minimaxValue_castSucc, ZeroSumGame.upperValue_le_iff]
  refine ⟨false, fun w => ?_⟩
  change 0 + SignCancellation.game.minimaxValue (1 : Fin 2).castSucc (some w) ≤ 0
  rw [zero_add]
  exact second w

end Information

section MoveOrder

open DynamicGame Minimax OrderDual

-- A nonzero terminal charge remains even when no stage is played.
example : (controllerLeads 0).minimaxValue 0 7 = 7 := zero_stage 7

example (x : ℕ) :
    (controllerLeads 1).minimaxValue 0 x = 1 ∧ ofDual (disturbanceLeads.minimaxValue 0 x) = 0 :=
  ⟨(controllerLeads_value x).trans (upperValue_eq_one ℕ),
    (disturbanceLeads_value x).trans (lowerValue_eq_zero ℕ)⟩

-- No first-moving controller can secure the value available by moving second.
example (x : ℕ) :
    ¬ (controllerLeads 1).CanGuarantee x stateFeedback (controllerFirst stateFeedback)
      (ofDual (disturbanceLeads.minimaxValue 0 x)) := by
  rw [canGuarantee_iff_minimaxValue_le]
  exact (move_order_gap x).not_ge

-- The two observing players can implement their preferred replies directly.
example (x : ℕ) (p : Fin 1 → ℕ → Bool) :
    ((controllerLeads 1).policyGame x stateFeedback (controllerFirst stateFeedback)).cost
      p (fun _ xu => xu.2) = 1 := by
  simp only [policyGame, totalCost_eq_sum, Fin.sum_univ_one]
  change 0 + (MatchingPennies.game ℕ).cost (p 0 x) (p 0 x) = 1
  simp [MatchingPennies.game]

example (x : ℕ) (p : Fin 1 → ℕ → Bool) :
    ofDual ((disturbanceLeads.policyGame x stateFeedback (controllerFirst stateFeedback)).cost
      p (fun _ xw => !xw.2)) = 0 := by
  simp only [policyGame, totalCost_eq_sum, Fin.sum_univ_one]
  change 0 + (MatchingPennies.game ℕ).cost (!(p 0 x)) (p 0 x) = 0
  simp [MatchingPennies.game]

end MoveOrder

section Backup

open DynamicGame BackupPower

-- The same plan passes the initial test but fails after a reachable outage.
example : (BackupPower.game.subgame openLoop 0 start).IsNashEquilibrium plan ∧
    ¬ (BackupPower.game.subgame openLoop 1 outage).IsNashEquilibrium plan :=
  ⟨plan_nash, plan_not_nash_at_outage⟩

example : (BackupPower.game.trajectory start.state (profileRule openLoop plan) 1).state = false :=
  Bool.eq_false_of_ne_true outage_off_path.symm

example :
    BackupPower.game.costToGo (profileRule openLoop (Function.update plan .row (fun _ _ => true)))
        1 outage .row < BackupPower.game.costToGo (profileRule openLoop plan) 1 outage .row := by
  rw [repair_improves.2, repair_improves.1]
  decide

-- Evaluate the very same feedback policies in both subgames.
example : (BackupPower.game.subgame fullHistory 0 start).IsNashEquilibrium
    (fun i t k => feedback t k.state i) :=
  feedback_nash 0 start

example : (BackupPower.game.subgame fullHistory 1 outage).IsNashEquilibrium
    (fun i t k => feedback t k.state i) :=
  feedback_nash 1 outage

example : BackupPower.game.costToGo (fun t h => feedback t h.state) 0 start .row = 1 ∧
    BackupPower.game.costToGo (fun t h => feedback t h.state) 1 outage .row = 2 := by
  rw [feedback_cost, feedback_cost]
  decide

end Backup

section Invariance

open DynamicGame Invariance SignInvariance

-- No fixed action can protect both states.
example : ¬ ∃ u, safe ⊆ safeRegion transition safe u := by
  rintro ⟨u, hu⟩
  apply one_message_fails
  exact (canMaintainWith_iff_cover _ _ _ Nat.zero_lt_one).mpr
    ⟨fun _ => u, fun x hx => Set.mem_iUnion.mpr ⟨0, hu hx⟩⟩

example : ∃ u : Fin 2 → safe, safe ⊆ ⋃ j, safeRegion transition safe (u j) :=
  (canMaintainWith_iff_cover _ _ _ (by decide : 0 < 2)).mp two_messages_suffice

example (j : Fin 2) : safeRegion transition safe (decode j) = {-(decode j).val} :=
  safeRegion_eq _

example (x : safe) : (decode (encode x)).val + x.val = 0 := by
  rw [decode_encode x.property, neg_add_cancel]

-- Run the same encoder and decoder on the forward trajectory at every time.
example {T : ℕ} {C : Type*} (G : DynamicGame T ℤ (safe × safe) C)
    (hf : ∀ t x u w, G.transition t x (u, w) = transition x u w)
    (x : safe) (q : (t : Fin T) → History ℤ (safe × safe) t × safe → safe)
    (s : Fin (T + 1)) :
    (G.trajectory x (jointAction (outputFeedback (fun _ => encode))
      (controllerFirst fullHistory) (fun _ => decode) q) s).state ∈ safe := by
  refine G.trajectory_mem_of_invariant_code encode decode ?_ x.property
    (controllerFirst fullHistory) q s
  intro t y hy w
  rw [hf, transition_encode hy]
  exact w.property

-- Safety for arbitrarily many steps does not force a visit to the other sign.
example (n : ℕ) :
    (-1 : ℤ) ∈ safetySet transition safe n ∧ (-1 : ℤ) ∉ reachSet transition safe {1} n := by
  rw [safetySet_eq, reachSet_singleton]
  simp [safe]

end Invariance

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

section TwoStageLQ

open DynamicGame ScalarLQ

-- At γ = 2 the continuation weight is 11/7 and the strict test succeeds.
example : system.riccati 2 1 () () = 11 / 7 := by
  rw [riccati_one (by norm_num)]
  norm_num

example : system.WellPosed 2 := by
  rw [wellPosed_iff (by norm_num)]
  unfold criticalSq
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  linarith

example {γ : ℝ} (hγ : 0 < γ) (h : criticalSq < γ ^ 2)
    (q : (t : Fin 2) → History (Unit → ℝ) ((Unit → ℝ) × (Unit → ℝ)) t → Unit → ℝ) :
    let play := jointAction stateFeedback (simultaneous fullHistory) (system.controller γ) q
    let k := (system.toDynamicGame γ).trajectory 0 play (Fin.last 2)
    system.outputEnergy k ≤ γ ^ 2 * ZeroSumLQGame.disturbanceEnergy k :=
  ScalarLQ.hinf_bound hγ h q

-- The strict test fails at the sharp level, but the boundary saddle survives.
example : (system.curvature critical 1 (system.riccati critical (Fin.last 2))).PosDef :=
  last_curvature_iff.mpr (by rw [critical_sq]; exact one_lt_criticalSq)

example : ¬system.WellPosed critical := by
  have hc : 0 < critical := Real.sqrt_pos.mpr (zero_lt_one.trans one_lt_criticalSq)
  rw [wellPosed_iff hc, critical_sq]
  exact lt_irrefl _

example : system.riccati critical 0 () () = 1 := riccati_zero_boundary

example : system.riccati critical 1 () () = criticalSq := riccati_one_boundary

example : system.curvature critical 0 (system.riccati critical 1) = 0 := curvature_boundary

-- At the cancelling control the first continuation cost is independent of w.
example (x w : Unit → ℝ) :
    ((system.toDynamicGame critical).continuationGame 0 x (system.costToGo critical 1)).cost
      (-x) w = x () ^ 2 := by
  rw [boundary_affine]
  simp

example :
    (system.toDynamicGame critical).IsFeedbackSaddle boundaryController boundaryDisturbance :=
  boundary_saddle

example : (system.toDynamicGame critical).CanGuarantee 0 stateFeedback
    (simultaneous fullHistory) 0 :=
  (canGuarantee_iff (Real.sqrt_pos.mpr (zero_lt_one.trans one_lt_criticalSq))).mpr le_rfl

-- At γ = 1 even the last disturbance curvature is singular.
example (x : Unit → ℝ)
    (p : (t : Fin 2) → History (Unit → ℝ) ((Unit → ℝ) × (Unit → ℝ)) t → Unit → ℝ) :
    ¬ BddAbove (Set.range (((system.toDynamicGame 1).policyGame x fullHistory
      (simultaneous stateFeedback)).cost p)) :=
  not_bddAbove_of_lt (by simpa using one_lt_criticalSq) x p

end TwoStageLQ

section ScalarNash

open ScalarLQNash Matrix

example : ((game 1 2).responseMatrix 0 ((game 1 2).riccati (0 : Fin 1).succ)).det = 5 := by
  rw [det_responseMatrix]
  norm_num

example : (game 1 2).WellPosed := wellPosed (by norm_num) (by norm_num)

-- Free effort leaves both diagonal blocks positive but the joint matrix singular.
example : (game 0 0).rowCurvature 0 ((game 0 0).riccati (0 : Fin 1).succ) = 1 ∧
    (game 0 0).colCurvature 0 ((game 0 0).riccati (0 : Fin 1).succ) = 1 := by
  rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, NashLQGame.riccati_last]
  simp [NashLQGame.rowCurvature, NashLQGame.colCurvature, ScalarLQNash.game]

example : ¬ (game 0 0).WellPosed := by
  intro h
  have hj := h.joint 0
  rw [isUnit_iff_isUnit_det, det_responseMatrix] at hj
  norm_num at hj

example : (game 1 2).toDynamicGame.IsFeedbackNash (game 1 2).feedback :=
  ScalarLQNash.isFeedbackNash (by norm_num) (by norm_num)

example : (game 1 2).gain 0 ((game 1 2).riccati (0 : Fin 1).succ) =
    fromRows (of fun _ _ => 2 / 5) (of fun _ _ => 1 / 5) := asymmetric_gains

example : (game 1 2).riccati 0 .row 0 0 = 8 / 25 ∧
    (game 1 2).riccati 0 .col 0 0 = 6 / 25 := asymmetric_costs

example : (game 1 2).feedback 0 (fun _ => 5) .row 0 = -2 ∧
    (game 1 2).feedback 0 (fun _ => 5) .col 0 = -1 := by
  have h := feedback_eq (r := 1) (s := 2) (by norm_num) (by norm_num) 5
  norm_num at h
  exact h

-- Substitution of a zero control only changes the deviator's component.
example (x : ℝ) : 8 / 25 * x ^ 2 ≤ (x + (game 1 2).feedback 0 (fun _ => x) .col 0) ^ 2 := by
  simpa [Function.update, asymmetric_costs.1] using
    cost_le_deviation (r := 1) (s := 2) (by norm_num) (by norm_num) .row x (fun _ => 0)

-- Swap the prices and test each player at x = 5.
example (u : ℝ) : 6 ≤ 2 * u ^ 2 + (5 + u - 2) ^ 2 := by
  have h := row_deviation (r := 2) (s := 1) (by norm_num) (by norm_num) 5 u
  norm_num at h
  exact h

example (v : ℝ) : 8 ≤ v ^ 2 + (4 + v) ^ 2 := by
  have h := col_deviation (r := 2) (s := 1) (by norm_num) (by norm_num) 5 v
  norm_num at h
  exact h

end ScalarNash

section Entry

open GameTheoryLib.Examples.EntryDeterrence

example (s : EntryDeterrence.game.Profile) :
    ∃ e r, EntryDeterrence.profile e r = s :=
  ⟨_, _, profile_eta s⟩

-- The two off-path replies give exactly the same history but different incentives to enter.
example : EntryDeterrence.game.outcome (EntryDeterrence.profile .out .fight) =
    EntryDeterrence.game.outcome (EntryDeterrence.profile .out .accommodate) :=
  outcome_out _ _

example : ¬ EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .out .accommodate) := by
  rw [EntryDeterrence.isNashEquilibrium_iff]
  simp

example : EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .enter .accommodate) :=
  (EntryDeterrence.isNashEquilibrium_iff _ _).mpr (.inl ⟨rfl, rfl⟩)

example : EntryDeterrence.game.IsNashEquilibrium (EntryDeterrence.profile .out .fight) :=
  (EntryDeterrence.game.isNashEquilibrium_iff _).mpr
    ((EntryDeterrence.isNashEquilibrium_iff _ _).mpr (.inr ⟨rfl, rfl⟩))

example : ¬ EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .enter .fight) := by
  rw [EntryDeterrence.isNashEquilibrium_iff]
  simp

example : EntryDeterrence.game.toNormalForm.payoff (EntryDeterrence.profile .out .fight) .col =
    EntryDeterrence.game.toNormalForm.payoff (EntryDeterrence.profile .out .accommodate) .col := by
  rw [normalForm_payoff, normalForm_payoff]
  rfl

example : afterEntry.expectedPayoff (EntryDeterrence.profile .out .fight) .col <
    afterEntry.expectedPayoff (EntryDeterrence.profile .out .accommodate) .col :=
  accommodate_strictly_better

example : EntryDeterrence.entryPath.IsProperSubgame :=
  EntryDeterrence.perfectInformation.isSubgame EntryDeterrence.entryPath

example : ¬EntryDeterrence.game.IsSubgamePerfect (EntryDeterrence.profile .out .fight) :=
  EntryDeterrence.not_isSubgamePerfect_out_fight

example : EntryDeterrence.game.IsSubgamePerfect (EntryDeterrence.profile .enter .accommodate) :=
  (EntryDeterrence.isSubgamePerfect_iff _).mpr rfl

example (i : TwoPlayer) : EntryDeterrence.game.PerfectRecall i :=
  EntryDeterrence.perfectInformation.perfectRecall i

end Entry

section Centipede

open GameTheoryLib.Examples

example : Centipede.game.toNormalForm.IsNashEquilibrium (Centipede.profile .stop .stop .pass) :=
  Centipede.stop_stop_pass_nash

example : ¬Centipede.game.IsSubgamePerfect (Centipede.profile .stop .stop .pass) :=
  Centipede.stop_stop_pass_not_isSubgamePerfect

example : Centipede.game.tree.backwardInduction = Centipede.profile .stop .stop .stop :=
  (Centipede.isSubgamePerfect_iff _).mp Centipede.perfectInformation.isSubgamePerfect

example (i : TwoPlayer) :
    Centipede.game.toNormalForm.payoff (Centipede.profile .stop .stop .stop) i <
    Centipede.game.toNormalForm.payoff (Centipede.profile .pass .pass .pass) i :=
  Centipede.all_pass_strictly_better i

end Centipede

section TwoState

open GameTheoryLib.Examples GameTheoryLib.ZeroSumStochasticGame

variable (τ : Strategy Bool (Option Bool) Bool Bool)

-- At the threshold the two policies tie, including against behavioral deviations.
example : (TwoState.game ⟨1 / 2, by norm_num⟩).discountedCost false
    (stationary fun _ => TwoState.greedy) τ =
    (TwoState.game ⟨1 / 2, by norm_num⟩).discountedCost false
      (stationary fun _ => .single none) τ := by
  rw [TwoState.greedy_cost, TwoState.exit_cost]
  norm_num [TwoState.playCost]

-- At discount 3/4 the value is one while greedy play costs two.
example : (TwoState.game ⟨3 / 4, by norm_num⟩).value false = 1 ∧
    (TwoState.game ⟨3 / 4, by norm_num⟩).discountedCost false
      (stationary fun _ => TwoState.greedy) τ = 2 := by
  rw [TwoState.value_eq, TwoState.greedy_cost]
  norm_num [TwoState.playCost]

example (b : Set.Ico (0 : ℝ) 1) (hb : 1 / 2 < b.val)
    (σ : Strategy Bool (Option Bool) Bool (Option Bool))
    (h : ∀ τ, (TwoState.game b).discountedCost false σ τ ≤ (TwoState.game b).value false) :
    σ 0 (false, Fin.elim0) = .single none :=
  TwoState.optimal_first_move b hb σ h

end TwoState

section Forgetful

open GameTheoryLib.Examples.ImperfectRecall

-- Forgetting the first choice breaks perfect recall without any repeated visit.
example : ¬ ImperfectRecall.game.PerfectRecall () ∧ ImperfectRecall.game.NoAbsentMindedness () :=
  ⟨not_perfectRecall, noAbsentMindedness⟩

-- Product laws still reproduce every behavioral strategy.
example (β : ImperfectRecall.game.BehavioralProfile) :
    ImperfectRecall.game.mixedOutcome (fun i => ImperfectRecall.info.mixedOfBehavioral (β i)) =
      ImperfectRecall.game.behavioralOutcome β :=
  ImperfectRecall.game.mixedOutcome_mixedOfBehavioral (fun _ => noAbsentMindedness) β

-- The correlated lottery never mismatches, which no local randomization achieves
-- together with both matching histories.
example : (ImperfectRecall.game.mixedOutcome fun _ => matching).weights (leaf false true) = 0 ∧
    (ImperfectRecall.game.mixedOutcome fun _ => matching).weights (leaf true true) = 1 / 2 := by
  rw [ImperfectRecall.mixedOutcome_weights, ImperfectRecall.mixedOutcome_weights]
  simp

example (β : ImperfectRecall.game.BehavioralProfile) :
    ImperfectRecall.game.behavioralOutcome β ≠ ImperfectRecall.game.mixedOutcome fun _ => matching :=
  behavioralOutcome_ne_mixedOutcome β

example : ¬ ∃ β, ImperfectRecall.game.RealizationEquivalent () matching β :=
  not_exists_realizationEquivalent

end Forgetful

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

section WeightedPrisonersDilemma

open Examples.PotentialPrisonersDilemma Examples.WeightedPrisonersDilemma

-- Payoffs scaled by two and three keep an ordinal potential but lose every exact one.
example : (scaledGame (fun i => if i then 3 else 2) (0 : ℤ) (-1) (-4) (-6)).IsOrdinalPotential
      (potential 0 (-1) (-4) (-6)) ∧
    ¬ (scaledGame (fun i => if i then 3 else 2) (0 : ℤ) (-1) (-4) (-6)).IsExactPotentialGame :=
  ⟨(isWeightedPotential _ _ _ _ _).isOrdinalPotential fun i => by cases i <;> decide,
    not_isExactPotentialGame⟩

end WeightedPrisonersDilemma

section PotentialClasses

open Examples.PotentialClasses

-- Exact, ordinal and generalized ordinal potential games are three different classes.
example : dilemma.IsOrdinalPotentialGame ℕ ∧ ¬ dilemma.IsExactPotentialGame :=
  ⟨⟨_, dilemma_isOrdinalPotential⟩, dilemma_not_isExactPotentialGame⟩

example : (∃ Φ : indifference.Profile → ℕ, indifference.IsGeneralizedOrdinalPotential Φ) ∧
    ¬ indifference.IsOrdinalPotentialGame ℝ :=
  ⟨⟨_, indifference_isGeneralizedOrdinalPotential⟩, indifference_not_isOrdinalPotentialGame⟩

end PotentialClasses

section PseudoPotentialCycle

open Examples.PseudoPotentialCycle

-- An equilibrium exists, but best-response play need not find it.
example : (∃ σ, game.IsNashEquilibrium σ) ∧
    ∃ p : ℕ → game.Profile, ∀ n, game.BestResponds (p n) (p (n + 1)) :=
  have : Nonempty game.Profile := ⟨pair 0 0⟩
  ⟨isPseudoPotential.exists_isNashEquilibrium, exists_infinite_best_response_path⟩

end PseudoPotentialCycle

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

section BilinearGame

-- One player reacts to the other, who does not react back.
example : ¬ (Examples.BilinearGame.game (N := Bool)
    fun i j => if i && !j then 1 else 0).toStrategicGame.IsExactPotentialGame := by
  rw [Examples.BilinearGame.isExactPotentialGame_iff]
  intro h
  simpa using h true false

end BilinearGame

section UnboundedPotential

open Examples.UnboundedPotential

-- Bounded payoffs and an ordinal potential do not give an approximate equilibrium.
example : game.IsOrdinalPotentialGame ℝ ∧ ¬ ∃ σ, game.IsApproxNashEquilibrium (1 / 2) σ :=
  ⟨⟨_, isOrdinalPotential⟩, fun ⟨σ, hσ⟩ =>
    not_isApproxNashEquilibrium (by linarith [Real.two_le_pi]) σ hσ⟩

end UnboundedPotential

section SquareRootLoss

open Examples.SquareRootLoss Set

-- Although the field is not monotone, zero is the only solution of the variational inequality.
example (x : Icc (0 : ℝ) 1) (hx : SolvesVI (Icc 0 1) field x) : (x : ℝ) = 0 :=
  isVariationallyStable.mem_of_solvesVI hx

end SquareRootLoss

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

section OnlineLearning

open NoRegret Set

-- With unit steps the learner loses one payoff unit every two rounds.
example {Q : ℝ → ℝ} (hQ : IsMirrorMap (Icc (-1) 1) (fun x : ℝ => ‖x‖ ^ 2 / 2) Q) (p : ℝ) :
    ∑ k ∈ Finset.range (2 * 10), Examples.OnlineLinear.payoff k *
      (p - Q (score (fun _ => 1) Examples.OnlineLinear.payoff 0 k)) = 10 := by
  simpa using Examples.OnlineLinear.regret_eq hQ zero_le_one le_rfl p 10

-- Equal cumulative losses give equal probabilities.
example (η : ℝ) (t : ℕ) : (hedge η (fun _ (_ : Bool) => (1 : ℝ)) t).weights true = 1 / 2 := by
  rw [Examples.LogisticHedge.hedge_weights_true]
  norm_num

end OnlineLearning

section TwoSites

open GameTheoryLib.Examples.TwoSites MeanFieldGame Convexity

-- With moving cost one half and crowding cost one, a quarter of the population moves.
example (π : Policy 1 Bool Bool) : (game (1 / 2) 1).IsEquilibrium π ↔ share π = 1 / 4 := by
  rw [isEquilibrium_iff (by norm_num) (by norm_num) one_pos]
  norm_num

-- If moving costs as much as full crowding, staying is the equilibrium.
example : (game 1 1).IsEquilibrium fun _ _ => .single false := by
  rw [isEquilibrium_iff zero_le_one le_rfl one_pos]
  simp [share]

-- The same share solves the variational inequality over the flows.
example (π : Policy 1 Bool Bool) :
    SolvesVI (game 1 2).flowSet (game 1 2).costField ((game 1 2).flowPoint π) ↔
      share π = 1 / 4 := by
  rw [← isDecoupled.isEquilibrium_iff_solvesVI, isEquilibrium_iff (by norm_num) (by norm_num)
    two_pos]
  norm_num

-- All equilibria put the same share of people at each site.
example {π π' : Policy 1 Bool Bool} (h : (game 0 1).IsEquilibrium π)
    (h' : (game 0 1).IsEquilibrium π') :
    stateLaw ((game 0 1).flow π 1) = stateLaw ((game 0 1).flow π' 1) :=
  eq_of_isStrictAt isDecoupled (isMonotone zero_le_one) h h' (isStrictAt_one one_pos)

-- If players like company, the game cannot be monotone.
example : ¬ (game 0 (-1)).IsMonotone := by
  intro h
  have := h 1 (.single (true, true)) (.single (false, true))
  rw [crossGain_one] at this
  norm_num [stateLaw] at this

-- Even without monotone payoffs, a maximizer of the potential is an equilibrium.
example {π : Policy 1 Bool Bool}
    (h : ∀ π', ∑ t, potential 0 (-1) t ((game 0 (-1)).flow π' t) ≤
      ∑ t, potential 0 (-1) t ((game 0 (-1)).flow π t)) : (game 0 (-1)).IsEquilibrium π :=
  isPotential.isEquilibrium_of_forall_le isDecoupled h

-- With 10,000 players, no own-history deviation gains more than 0.0404. The bound uses the two
-- sites, not the four pairs of a site and an action.
example {π : Policy 1 Bool Bool} (h : (game 0 1).IsEquilibrium π) :
    ((game 0 1).withHistory.finiteGame (Fin 10000)).IsApproxNashEquilibrium (404 / 10000)
      fun _ => π.ignoreHistory := by
  have hN := (isPayoffLipschitz zero_le_one).isApproxNashEquilibrium (ι := Fin 10000)
    zero_le_one isDecoupled (isApproxEquilibrium_zero_iff.mpr h)
  have hsqrt : √(((Fintype.card Bool : ℝ) - 1) / Fintype.card (Fin 10000)) = 1 / 100 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  rw [hsqrt] at hN
  norm_num at hN ⊢
  exact hN

-- With moving cost one half, the best deviation gains exactly one over eight times `N`.
example {π : Policy 1 Bool Bool} (h : (game (1 / 2) 1).IsEquilibrium π) (N : ℕ) [NeZero N]
    {ε : ℝ} : ((game (1 / 2) 1).withHistory.finiteGame (Fin N)).IsApproxNashEquilibrium ε
      (fun _ => π.ignoreHistory) ↔ 1 / (8 * N) ≤ ε := by
  rw [isApproxNashEquilibrium_iff (by norm_num) (by norm_num) one_pos h, Fintype.card_fin,
    ← div_div]
  norm_num

-- After 98 rounds, 10,000 players gain at most 1.6404 by deviating. The guarantee is cautious: two
-- rounds already leave a gain below 0.056.
example {γ : ℕ → ℝ} {π β : ℕ → Policy 1 Bool Bool} (h : (game (1 / 2) 1).IsBestReplyRun γ π β)
    (hγ : ∀ k, γ k = 2 / (k + 2)) (h0 : share (π 0) = 0) :
    ((game (1 / 2) 1).withHistory.finiteGame (Fin 10000)).IsApproxNashEquilibrium (16404 / 10000)
      (fun _ => (π 98).ignoreHistory) ∧
    ((game (1 / 2) 1).withHistory.finiteGame (Fin 10000)).IsApproxNashEquilibrium (56 / 1000)
      (fun _ => (π 2).ignoreHistory) := by
  constructor
  · have hN := h.isApproxNashEquilibrium_last (ι := Fin 10000) isDecoupled isPotential
      (isPayoffLipschitz zero_le_one) zero_le_one (isConcaveOnSimplex_potential zero_le_one) hγ
      (K := 98) (by norm_num)
    have h1 : √((98 : ℕ) + 2 : ℝ) = 10 :=
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
    have h2 : √(((Fintype.card Bool : ℝ) - 1) / Fintype.card (Fin 10000)) = 1 / 100 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    rw [h1, h2] at hN
    norm_num at hN ⊢
    exact hN
  · rw [isApproxNashEquilibrium_two_rounds_iff h hγ h0]
    norm_num

end TwoSites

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

section PushingCost

open GameTheoryLib.Examples.PushingCost

-- The transitions depend on the population. Otherwise the maximizer would be an equilibrium.
example : ¬ game.IsDecoupled := fun h =>
  not_isEquilibrium (isPotential.isEquilibrium_of_forall_le h sum_potential_le)

end PushingCost

section CournotLearning

open Filter Set Topology

-- Identical firms with quadratic costs learn the equilibrium quantities.
example {N : Type*} [Fintype N] [DecidableEq N]
    {σ : (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2) fun _ => 1).toStrategicGame.Profile}
    (hσ : (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).toStrategicGame.IsNashEquilibrium σ)
    {Q : EuclideanSpace ℝ N → EuclideanSpace ℝ N} {γ : ℕ → ℝ} {Y : ℕ → EuclideanSpace ℝ N}
    (hY : IsDualAveraging ((Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).weightedGradient fun _ => 1) Q γ Y)
    (hQ : IsMirrorMap (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2) fun _ => 1).feasible
      (fun x => ‖x‖ ^ 2 / 2) Q)
    (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Q (Y n)) atTop (𝓝 ((Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).profileEquiv σ)) :=
  Examples.Cournot.tendsto_dualAveraging one_pos
    (fun _ => (convexOn_pow 2).subset Icc_subset_Ici_self (convex_Icc 0 1))
    (fun _ => contDiff_id.pow 2) (fun _ => zero_le_one) hσ hY hQ
    (strongConvexOn_half_sq_norm fun _ hx _ hy _ _ ha hb hab i =>
      convex_Icc 0 1 (hx i) (hy i) ha hb hab) one_pos hγ hdiv hsq

end CournotLearning

section FictitiousPlay

open Filter

example : ¬ ∃ t, Examples.FictitiousPlay.play t false = Examples.FictitiousPlay.play t true := by
  rintro ⟨t, h⟩
  have := Examples.FictitiousPlay.payoff_play t false
  simp [h] at this

-- The coordination game's beliefs are eventually an approximate equilibrium.
example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, Examples.Coordination.game.mixedExtension.IsApproxNashEquilibrium ε
      (Examples.Coordination.game.beliefs Examples.FictitiousPlay.play t) :=
  Examples.Coordination.isExactPotential.eventually_isApproxNashEquilibrium
    Examples.FictitiousPlay.isFictitiousPlay hε

end FictitiousPlay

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

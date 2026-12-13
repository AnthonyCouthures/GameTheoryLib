import Lean
import Lean4Games.Examples

/-! # Axiom audit for Lean4Games

The automated check below walks every `.lean` file in `Lean4Games/` and verifies
that **all** declarations (public and private) depend only on Lean's standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no `sorryAx` or
custom axioms.

Individual `#print axioms` commands below record headline theorems so axiom
changes in key results remain visible during pull-request review.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let sources ← System.FilePath.walkDir "Lean4Games"
  for path in sources.push "Lean4Games.lean" do
    if path.extension == some "lean" then
      let mod ← moduleNameOfFileName path none
      unless env.header.moduleNames.contains mod do
        throwError "Missing module {mod}. Add an import to Lean4Games.lean, Lean4Games/Examples.lean, or Audit.lean."
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Lean4Games).isPrefixOf mod do continue
    for name in data.constNames do
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"

-- Core
#print axioms Lean4Games.StrategicGame.isNashEquilibrium_iff_isBestResponse
#print axioms Lean4Games.StrategicGame.IsStrictNashEquilibrium.isNashEquilibrium
#print axioms Lean4Games.TwoPlayerGame.isNashEquilibrium_iff
#print axioms Lean4Games.ZeroSumGame.isSaddlePoint_iff_isNashEquilibrium

-- Stackelberg games
#print axioms Lean4Games.TwoPlayerGame.exists_isStackelbergEquilibrium
#print axioms Lean4Games.TwoPlayerGame.le_optimisticValue_iff
#print axioms Lean4Games.TwoPlayerGame.le_pessimisticValue_iff
#print axioms Lean4Games.TwoPlayerGame.IsStackelbergEquilibrium.nash_payoff_le
#print axioms Lean4Games.TwoPlayerGame.nash_payoff_le_stackelbergValue
#print axioms Lean4Games.TwoPlayerGame.nash_payoff_le_optimisticValue
#print axioms Lean4Games.TwoPlayerGame.pessimisticValue_le_optimisticValue
#print axioms Lean4Games.TwoPlayerGame.pessimisticValue_eq_optimisticValue
#print axioms Lean4Games.ZeroSumGame.isStackelbergEquilibrium_iff
#print axioms Lean4Games.ZeroSumGame.stackelbergValue_eq_neg_upperValue

-- Continuous games and variational inequalities
#print axioms Lean4Games.isMaxOn_iff_fderiv_nonpos
#print axioms Lean4Games.metricProjection_eq_iff
#print axioms Lean4Games.lipschitzWith_metricProjection
#print axioms Lean4Games.SolvesVI.unique
#print axioms Lean4Games.solvesVI_iff_isFixedPt
#print axioms Lean4Games.contractingWith_projectedStep
#print axioms Lean4Games.existsUnique_solvesVI
#print axioms Lean4Games.ConstrainedGame.isNashEquilibrium_iff_solvesVI
#print axioms Lean4Games.ConstrainedGame.nash_eq_of_strictlyMonotone
#print axioms Lean4Games.ConstrainedGame.existsUnique_isNashEquilibrium

-- Zero-sum games
#print axioms Lean4Games.ZeroSumGame.IsSaddlePoint.interchange
#print axioms Lean4Games.ZeroSumGame.lowerValue_le_upperValue
#print axioms Lean4Games.ZeroSumGame.IsSaddlePoint.values_eq
#print axioms Lean4Games.ZeroSumGame.lowerValue_eq_upperValue_iff
#print axioms Lean4Games.ZeroSumGame.expectedCost_single_single
#print axioms Lean4Games.ZeroSumGame.expectedCost_eq_sum
#print axioms Lean4Games.ZeroSumGame.minimizes_expectedCost_iff
#print axioms Lean4Games.ZeroSumGame.maximizes_expectedCost_iff
#print axioms Lean4Games.ZeroSumGame.exists_isSaddlePointOn
#print axioms Lean4Games.ZeroSumGame.exists_mixed_saddlePoint
#print axioms Lean4Games.ZeroSumGame.mixed_values_eq
#print axioms Lean4Games.ZeroSumGame.mixed_minimax

-- Finite-horizon games and observations
#print axioms Lean4Games.DynamicGame.Refinement.trajectory_lift
#print axioms Lean4Games.DynamicGame.Refinement.canGuarantee
#print axioms Lean4Games.DynamicGame.Refinement.upperValue_le

-- Minimax dynamic programming
#print axioms Lean4Games.DynamicGame.costToGo_zero
#print axioms Lean4Games.DynamicGame.costToGo_le_of_control
#print axioms Lean4Games.DynamicGame.le_costToGo_of_response
#print axioms Lean4Games.DynamicGame.costToGo_bounds_of_stageSaddle
#print axioms Lean4Games.DynamicGame.isSaddlePoint_of_stageSaddle
#print axioms Lean4Games.DynamicGame.costToGo_minimaxControl_le
#print axioms Lean4Games.DynamicGame.minimaxValue_le_costToGo_worstResponse
#print axioms Lean4Games.DynamicGame.canGuarantee_iff_minimaxValue_le

-- Feedback Nash equilibria
#print axioms Lean4Games.DynamicGame.costToGo_eq_of_feedback
#print axioms Lean4Games.DynamicGame.le_costToGo_of_stageNash
#print axioms Lean4Games.DynamicGame.isFeedbackNash_of_stageNash

-- Reachability, safety and communication
#print axioms Lean4Games.DynamicGame.safetySet_succ
#print axioms Lean4Games.DynamicGame.reachSet_succ
#print axioms Lean4Games.DynamicGame.canReachSafely_iff_of_recursion
#print axioms Lean4Games.DynamicGame.mem_safetySet_iff
#print axioms Lean4Games.DynamicGame.mem_reachSet_iff
#print axioms Lean4Games.DynamicGame.safetySet_stabilizes
#print axioms Lean4Games.DynamicGame.isGreatest_safetySet
#print axioms Lean4Games.DynamicGame.canMaintainWith_iff_cover
#print axioms Lean4Games.DynamicGame.trajectory_mem_of_invariant_code

-- Dynamics
#print axioms Lean4Games.StrategicGame.Survives.mono
#print axioms Lean4Games.bestReply_survives_succ
#print axioms Lean4Games.StrategicGame.IsNashEquilibrium.survives
#print axioms Lean4Games.nash_eq_of_dominanceSolvable
#print axioms Lean4Games.deviate_bestReply_survives
#print axioms Lean4Games.existsUnique_nash_of_bestReplies
#print axioms Lean4Games.existsUnique_nash_of_dominanceSolvable
#print axioms Lean4Games.isNash_iff_no_improvement
#print axioms Lean4Games.StrategicGame.IsExactPotential.isOrdinalPotential
#print axioms Lean4Games.StrategicGame.IsOrdinalPotential.isNashEquilibrium_iff
#print axioms Lean4Games.StrategicGame.IsGeneralizedOrdinalPotential.length_lt_card
#print axioms Lean4Games.StrategicGame.IsGeneralizedOrdinalPotential.no_infinite_improvement_path
#print axioms Lean4Games.StrategicGame.IsGeneralizedOrdinalPotential.converges
#print axioms Lean4Games.StrategicGame.IsGeneralizedOrdinalPotential.exists_isNashEquilibrium
#print axioms Lean4Games.CongestionGame.isExactPotential_rosenthalPotential
#print axioms Lean4Games.CongestionGame.exists_isNashEquilibrium

-- Headline examples
#print axioms Lean4Games.Examples.MatchingPennies.lowerValue_eq_zero
#print axioms Lean4Games.Examples.MatchingPennies.upperValue_eq_one
#print axioms Lean4Games.Examples.MatchingPennies.no_pure_saddle
#print axioms Lean4Games.Examples.MatchingPennies.expectedCost_uniform_left
#print axioms Lean4Games.Examples.MatchingPennies.expectedCost_uniform_right
#print axioms Lean4Games.Examples.MatchingPennies.uniform_saddle
#print axioms Lean4Games.Examples.MatchingPennies.mixed_minimax_eq_half
#print axioms Lean4Games.Examples.QuadraticMinimax.exists_saddle_iff
#print axioms Lean4Games.Examples.QuadraticMinimax.zero_saddle_iff
#print axioms Lean4Games.Examples.MatchingPenniesExit.unique_nash
#print axioms Lean4Games.Examples.MatchingPenniesExit.improvement_cycle
#print axioms Lean4Games.Examples.MatchingPenniesExit.no_generalizedOrdinalPotential
#print axioms Lean4Games.Examples.MatchingPenniesExit.no_exit_left_improvement
#print axioms Lean4Games.Examples.TwoRoute.isExactPotential
#print axioms Lean4Games.Examples.TwoRoute.isNashEquilibrium_iff
#print axioms Lean4Games.Examples.Stackelberg.strict_advantage
#print axioms Lean4Games.Examples.Stackelberg.tied_values
#print axioms Lean4Games.Examples.Stackelberg.pessimistic_lt_optimistic
#print axioms Lean4Games.Examples.CoupledQuadratic.stronglyMonotone
#print axioms Lean4Games.Examples.CoupledQuadratic.lipschitz
#print axioms Lean4Games.Examples.CoupledQuadratic.isNashEquilibrium_iff
#print axioms Lean4Games.Examples.SignCancellation.openLoop_upperValue
#print axioms Lean4Games.Examples.SignCancellation.feedback_upperValue
#print axioms Lean4Games.Examples.SignCancellation.feedback_lt_openLoop
#print axioms Lean4Games.Examples.Minimax.zero_stage
#print axioms Lean4Games.Examples.Minimax.controllerLeads_value
#print axioms Lean4Games.Examples.Minimax.disturbanceLeads_value
#print axioms Lean4Games.Examples.Minimax.move_order_gap
#print axioms Lean4Games.Examples.BackupPower.plan_nash
#print axioms Lean4Games.Examples.BackupPower.plan_not_nash_at_outage
#print axioms Lean4Games.Examples.BackupPower.feedback_nash
#print axioms Lean4Games.Examples.SignInvariance.one_message_fails
#print axioms Lean4Games.Examples.SignInvariance.transition_encode
#print axioms Lean4Games.Examples.SignInvariance.two_messages_suffice
#print axioms Lean4Games.Examples.SignInvariance.safetySet_eq
#print axioms Lean4Games.Examples.SignInvariance.reachSet_singleton

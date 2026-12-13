import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Lean4Games
import Lean4Games.Examples

/-! # Axiom audit for Lean4Games

The automated check below walks every `.lean` file in `Lean4Games/` and verifies
that **all** declarations (public and private) depend only on Lean's standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no `sorryAx` or
custom axioms.

Individual `#print axioms` commands below record headline / landmark theorems so
axiom changes in key results remain visible during pull-request review.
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

-- Baseline foundations (Core & Dynamics)
#print axioms Lean4Games.StrategicGame.isNashEquilibrium_iff_isBestResponse
#print axioms Lean4Games.TwoPlayerGame.isNashEquilibrium_iff
#print axioms Lean4Games.ZeroSumGame.isSaddlePoint_iff_isNashEquilibrium
#print axioms Lean4Games.StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable
#print axioms Lean4Games.StrategicGame.isNashEquilibrium_iff_no_improvement

-- Phase 1 · Zero-sum games (1A–1C)
#print axioms Lean4Games.ZeroSumGame.IsSaddlePoint.interchange
#print axioms Lean4Games.ZeroSumGame.lowerValue_eq_upperValue_iff
#print axioms Lean4Games.ZeroSumGame.minimizes_expectedCost_iff
#print axioms Lean4Games.ZeroSumGame.maximizes_expectedCost_iff
#print axioms Lean4Games.ZeroSumGame.exists_isSaddlePointOn
#print axioms Lean4Games.ZeroSumGame.exists_mixed_saddlePoint
#print axioms Lean4Games.ZeroSumGame.mixed_minimax

-- Phase 2 · Static non-zero-sum games (2A–2C)
#print axioms Lean4Games.StrategicGame.IsGeneralizedOrdinalPotential.converges
#print axioms Lean4Games.StrategicGame.IsGeneralizedOrdinalPotential.exists_isNashEquilibrium
#print axioms Lean4Games.CongestionGame.isExactPotential_rosenthalPotential
#print axioms Lean4Games.CongestionGame.exists_isNashEquilibrium
#print axioms Lean4Games.TwoPlayerGame.exists_isStackelbergEquilibrium
#print axioms Lean4Games.TwoPlayerGame.nash_payoff_le_stackelbergValue
#print axioms Lean4Games.TwoPlayerGame.pessimisticValue_eq_optimisticValue
#print axioms Lean4Games.ZeroSumGame.stackelbergValue_eq_neg_upperValue
#print axioms Lean4Games.lipschitzWith_metricProjection
#print axioms Lean4Games.existsUnique_solvesVI
#print axioms Lean4Games.ConstrainedGame.isNashEquilibrium_iff_solvesVI
#print axioms Lean4Games.ConstrainedGame.existsUnique_isNashEquilibrium

-- Phase 3 · Dynamic games and information (3A–3D)
#print axioms Lean4Games.DynamicGame.Refinement.canGuarantee
#print axioms Lean4Games.DynamicGame.Refinement.upperValue_le
#print axioms Lean4Games.DynamicGame.isFeedbackSaddle_of_stageSaddle
#print axioms Lean4Games.DynamicGame.isSaddlePoint_of_stageSaddle
#print axioms Lean4Games.DynamicGame.canGuarantee_iff_minimaxValue_le
#print axioms Lean4Games.DynamicGame.isFeedbackNash_of_stageNash
#print axioms Lean4Games.DynamicGame.isGreatest_safetySet
#print axioms Lean4Games.DynamicGame.mem_safetySet_iff
#print axioms Lean4Games.DynamicGame.mem_reachSet_iff
#print axioms Lean4Games.DynamicGame.canMaintainWith_iff_cover

-- Headline worked examples
#print axioms Lean4Games.Examples.MatchingPennies.no_pure_saddle
#print axioms Lean4Games.Examples.MatchingPennies.mixed_minimax_eq_half
#print axioms Lean4Games.Examples.QuadraticMinimax.exists_saddle_iff
#print axioms Lean4Games.Examples.MatchingPenniesExit.unique_nash
#print axioms Lean4Games.Examples.MatchingPenniesExit.no_generalizedOrdinalPotential
#print axioms Lean4Games.Examples.TwoRoute.isNashEquilibrium_iff
#print axioms Lean4Games.Examples.Stackelberg.strict_advantage
#print axioms Lean4Games.Examples.Stackelberg.pessimistic_lt_optimistic
#print axioms Lean4Games.Examples.CoupledQuadratic.isNashEquilibrium_iff
#print axioms Lean4Games.Examples.SignCancellation.feedback_lt_openLoop
#print axioms Lean4Games.Examples.Minimax.move_order_gap
#print axioms Lean4Games.Examples.BackupPower.feedback_nash
#print axioms Lean4Games.Examples.SignInvariance.one_message_fails
#print axioms Lean4Games.Examples.SignInvariance.two_messages_suffice

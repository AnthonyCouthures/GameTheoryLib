import Lean.Elab.Command
import Lean.Util.CollectAxioms
import GameTheoryLib
import GameTheoryLib.Examples
import GameTheoryLib.Papers

/-! # Axiom audit for GameTheoryLib

The automated check below walks every `.lean` file in `GameTheoryLib/` and verifies
that **all** declarations (public and private) depend only on Lean's standard
axioms (`propext`, `Classical.choice`, and `Quot.sound`), with no `sorryAx` or
custom axioms.

Individual `#print axioms` commands below record headline / landmark theorems so
axiom changes in key results remain visible during pull-request review.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let sources ← System.FilePath.walkDir "GameTheoryLib"
  for path in sources.push "GameTheoryLib.lean" do
    if path.extension == some "lean" then
      let mod ← moduleNameOfFileName path none
      unless env.header.moduleNames.contains mod do
        throwError "Missing module {mod}. Check the theory, Examples and Papers umbrellas."
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`GameTheoryLib).isPrefixOf mod do continue
    for name in data.constNames do
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"

-- Baseline foundations (NormalForm)
#print axioms GameTheoryLib.StrategicGame.isNashEquilibrium_iff_isBestResponse
#print axioms GameTheoryLib.TwoPlayerGame.isNashEquilibrium_iff
#print axioms GameTheoryLib.ZeroSumGame.isSaddlePoint_iff_isNashEquilibrium
#print axioms GameTheoryLib.StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable
#print axioms GameTheoryLib.StrategicGame.isNashEquilibrium_iff_no_improvement

-- Phase 1 · Zero-sum games (1A–1C)
#print axioms GameTheoryLib.ZeroSumGame.IsSaddlePoint.interchange
#print axioms GameTheoryLib.ZeroSumGame.lowerValue_eq_upperValue_iff
#print axioms GameTheoryLib.ZeroSumGame.minimizes_expectedCost_iff
#print axioms GameTheoryLib.ZeroSumGame.maximizes_expectedCost_iff
#print axioms GameTheoryLib.ZeroSumGame.exists_isSaddlePointOn
#print axioms GameTheoryLib.ZeroSumGame.exists_mixed_saddlePoint
#print axioms GameTheoryLib.ZeroSumGame.mixed_minimax

-- Phase 2 · Static non-zero-sum games (2A–2H)
#print axioms GameTheoryLib.StrategicGame.IsGeneralizedOrdinalPotential.converges
#print axioms GameTheoryLib.StrategicGame.IsGeneralizedOrdinalPotential.exists_isNashEquilibrium
#print axioms GameTheoryLib.StrategicGame.IsExactPotential.exists_eq_add_const
#print axioms GameTheoryLib.StrategicGame.isExactPotentialGame_iff_four_cycle
#print axioms GameTheoryLib.StrategicGame.isExactPotentialGame_iff_closed_path
#print axioms GameTheoryLib.StrategicGame.isExactPotential_iff_exists_dummy
#print axioms GameTheoryLib.StrategicGame.isExactPotentialGame_iff_symmetric_observations
#print axioms GameTheoryLib.StrategicGame.isExactPotential_of_symmetric_interactions
#print axioms GameTheoryLib.StrategicGame.isWeightedPotential_iff_isExactPotential
#print axioms GameTheoryLib.StrategicGame.IsWeightedPotential.isOrdinalPotential
#print axioms GameTheoryLib.StrategicGame.exists_isOrdinalPotentialGame_iff
#print axioms GameTheoryLib.StrategicGame.isOrdinalPotentialGame_iff_of_countable
#print axioms GameTheoryLib.StrategicGame.HasNoWeakImprovementCycle.isOrdinalPotential_ncard
#print axioms GameTheoryLib.StrategicGame.IsBestResponsePotential.no_infinite_best_response_path
#print axioms GameTheoryLib.StrategicGame.IsPseudoPotential.exists_isNashEquilibrium
#print axioms GameTheoryLib.StrategicGame.IsPseudoPotential.no_infinite_path
#print axioms GameTheoryLib.StrategicGame.isPseudoPotential_ncard
#print axioms GameTheoryLib.StrategicGame.IsGeneralizedOrdinalPotential.exists_isNashEquilibrium_of_upperSemicontinuous
#print axioms GameTheoryLib.ConstrainedGame.isNashEquilibrium_iff_isMaxOn_potential
#print axioms GameTheoryLib.ConstrainedGame.existsUnique_isNashEquilibrium_of_strictConcaveOn_potential
#print axioms GameTheoryLib.ConstrainedGame.isExactPotentialGame_of_hasFDerivWithinAt
#print axioms GameTheoryLib.ConstrainedGame.isExactPotentialGame_iff_cross_derivatives
#print axioms GameTheoryLib.StrategicGame.IsExactPotential.no_infinite_path
#print axioms GameTheoryLib.StrategicGame.IsExactPotential.exists_isApproxNashEquilibrium
#print axioms GameTheoryLib.StrategicGame.IsApproxNashEquilibrium.perturb
#print axioms GameTheoryLib.StrategicGame.IsApproxNashEquilibrium.perturb_mixed
#print axioms GameTheoryLib.StrategicGame.exists_isParetoOptimal
#print axioms GameTheoryLib.CongestionGame.isExactPotential_rosenthalPotential
#print axioms GameTheoryLib.CongestionGame.exists_isNashEquilibrium
#print axioms GameTheoryLib.StrategicGame.IsSmoothAt.mul_le_of_isNashEquilibrium
#print axioms GameTheoryLib.StrategicGame.IsSmoothAt.mul_iConvexComb_le
#print axioms GameTheoryLib.StrategicGame.IsSmoothAt.mul_iConvexComb_le_of_isApproxCCE
#print axioms GameTheoryLib.StrategicGame.IsSmoothAt.mul_sum_iConvexComb_le
#print axioms GameTheoryLib.CongestionGame.isSmooth_of_forall_load
#print axioms GameTheoryLib.CongestionGame.HasAffineCosts.socialCost_le_of_isNashEquilibrium
#print axioms GameTheoryLib.CongestionGame.HasAffineCosts.exists_isNashEquilibrium_socialCost_le
#print axioms GameTheoryLib.CongestionGame.HasAffineCosts.iConvexComb_socialCost_le
#print axioms GameTheoryLib.TwoPlayerGame.exists_isStackelbergEquilibrium
#print axioms GameTheoryLib.TwoPlayerGame.nash_payoff_le_stackelbergValue
#print axioms GameTheoryLib.TwoPlayerGame.pessimisticValue_eq_optimisticValue
#print axioms GameTheoryLib.ZeroSumGame.stackelbergValue_eq_neg_upperValue
#print axioms GameTheoryLib.MathlibExtras.lipschitzWith_metricProjection
#print axioms GameTheoryLib.MathlibExtras.existsUnique_solvesVI
#print axioms GameTheoryLib.MathlibExtras.SolvesVI.map_eq
#print axioms GameTheoryLib.MathlibExtras.exists_abs_sub_le_add_mul_l1Dist
#print axioms GameTheoryLib.MathlibExtras.iConvexComb_independentProduct_kernel
#print axioms GameTheoryLib.MathlibExtras.iConvexComb_l1Dist_empiricalLaw_le
#print axioms GameTheoryLib.MathlibExtras.iConvexComb_l1Dist_empiricalLaw_le_of_ne
#print axioms GameTheoryLib.MathlibExtras.IsFrankWolfe.sub_le
#print axioms GameTheoryLib.MathlibExtras.IsFrankWolfe.gain_le_of_last
#print axioms GameTheoryLib.MathlibExtras.IsFrankWolfe.exists_gain_le
#print axioms GameTheoryLib.MathlibExtras.IsFrankWolfe.exists_gain_le_of_const
#print axioms GameTheoryLib.MathlibExtras.hasCurvatureBound_of_lipschitzOnWith
#print axioms GameTheoryLib.ConstrainedGame.isNashEquilibrium_iff_solvesVI
#print axioms GameTheoryLib.ConstrainedGame.existsUnique_isNashEquilibrium
#print axioms GameTheoryLib.MathlibExtras.solvesVI_iff_forall_inner
#print axioms GameTheoryLib.MathlibExtras.exists_solvesVI_of_monotone
#print axioms GameTheoryLib.ConstrainedGame.exists_isNashEquilibrium_of_monotone
#print axioms GameTheoryLib.StrategicGame.isBestResponse_mixedExtension_iff
#print axioms GameTheoryLib.StrategicGame.isNashEquilibrium_mixedExtension_iff
#print axioms GameTheoryLib.MathlibExtras.isPenrose_pinv
#print axioms GameTheoryLib.MathlibExtras.pinv_eq_of_isPenrose
#print axioms GameTheoryLib.MathlibExtras.pinv_adjoint_comp_self_comp_adjoint
#print axioms GameTheoryLib.MathlibExtras.pinv_eq_adjoint_of_isometry
#print axioms GameTheoryLib.MathlibExtras.ker_hodgeLaplacian
#print axioms GameTheoryLib.MathlibExtras.helmholtz
#print axioms GameTheoryLib.MathlibExtras.IsOrthogonalDecomposition.existsUnique
#print axioms GameTheoryLib.MathlibExtras.GraphFlow.adjoint_curl_apply
#print axioms GameTheoryLib.MathlibExtras.GraphFlow.helmholtz
#print axioms GameTheoryLib.PayoffSpace.adjoint_coboundary
#print axioms GameTheoryLib.PayoffSpace.orthogonal_range_coboundary
#print axioms GameTheoryLib.PayoffSpace.starProjection_nonStrategicSubspace
#print axioms GameTheoryLib.PayoffSpace.inner_payoffDiff_of_mem_orthogonal
#print axioms GameTheoryLib.PayoffSpace.divergence_payoffDiff_of_mem_orthogonal
#print axioms GameTheoryLib.PayoffSpace.mem_normalizedHarmonicSubspace_iff_sum_eq_zero
#print axioms GameTheoryLib.PayoffSpace.pinv_payoffDiff
#print axioms GameTheoryLib.PayoffSpace.gameGraph_isTriangle_iff
#print axioms GameTheoryLib.PayoffSpace.curl_comp_payoffDiff
#print axioms GameTheoryLib.PayoffSpace.flowSpaceEquivEdgeFlow_laplacian₁
#print axioms GameTheoryLib.PayoffSpace.helmholtz
#print axioms GameTheoryLib.PayoffSpace.existsUnique_normalized_of_payoffDiff
#print axioms GameTheoryLib.PayoffSpace.mem_harmonicSubspace_iff_sum_sub_eq_zero
#print axioms GameTheoryLib.PayoffSpace.mem_normalizedHarmonicSubspace_iff_of_card_eq
#print axioms GameTheoryLib.PayoffSpace.playerLaplacian_eq_smul_projection
#print axioms GameTheoryLib.PayoffSpace.ker_playerProjection
#print axioms GameTheoryLib.PayoffSpace.pinv_playerDiff
#print axioms GameTheoryLib.PayoffSpace.pinv_coboundary_comp_playerDiff
#print axioms GameTheoryLib.PayoffSpace.pinv_payoffDiff_eq
#print axioms GameTheoryLib.PayoffSpace.pinv_unweightedPayoffDiff
#print axioms GameTheoryLib.PayoffSpace.payoffDiff_pinv_coboundary
#print axioms GameTheoryLib.PayoffSpace.hodgePotential_eq_laplacian
#print axioms GameTheoryLib.PayoffSpace.coboundary_hodgePotential
#print axioms GameTheoryLib.PayoffSpace.potentialComponent_eq_pinv
#print axioms GameTheoryLib.PayoffSpace.harmonicComponent_eq_pinv
#print axioms GameTheoryLib.PayoffSpace.nonStrategicComponent_eq_sub_pinv
#print axioms GameTheoryLib.PayoffSpace.playerKernelBasis_apply
#print axioms GameTheoryLib.PayoffSpace.finrank_ker_laplacian₀
#print axioms GameTheoryLib.PayoffSpace.finrank_normalizedPotentialSubspace
#print axioms GameTheoryLib.PayoffSpace.finrank_normalizedHarmonicSubspace
#print axioms GameTheoryLib.PayoffSpace.finrank_nonStrategicSubspace
#print axioms GameTheoryLib.PayoffSpace.finrank_potentialSubspace
#print axioms GameTheoryLib.PayoffSpace.finrank_harmonicSubspace
#print axioms GameTheoryLib.TwoPlayerGame.potentialComponent_toPayoffSpace
#print axioms GameTheoryLib.TwoPlayerGame.harmonicComponent_toPayoffSpace
#print axioms GameTheoryLib.StrategicGame.IsNashEquilibrium.expectedPayoff_eq_of_pos
#print axioms GameTheoryLib.StrategicGame.isApproxCE_independentProduct_iff
#print axioms GameTheoryLib.StrategicGame.isCorrelatedEquilibrium_iff
#print axioms GameTheoryLib.StrategicGame.IsApproxCE.perturb
#print axioms GameTheoryLib.StrategicGame.IsApproxCCE.perturb
#print axioms GameTheoryLib.PayoffSpace.sum_divergence_eq_cut
#print axioms GameTheoryLib.PayoffSpace.sum_opponents_sub_eq_zero_of_mem_harmonic
#print axioms GameTheoryLib.PayoffSpace.isNashEquilibrium_iff_of_mem_harmonic
#print axioms GameTheoryLib.PayoffSpace.isOpen_dense_no_pureEquilibrium
#print axioms GameTheoryLib.PayoffSpace.addHaar_pureEquilibria
#print axioms GameTheoryLib.PayoffSpace.isNashEquilibrium_mixedExtension_iff_of_mem_harmonic
#print axioms GameTheoryLib.PayoffSpace.isCorrelatedEquilibrium_iff_of_payoffDiff_eq
#print axioms GameTheoryLib.PayoffSpace.isCorrelatedEquilibrium_iff_switchLoss_eq_zero
#print axioms GameTheoryLib.PayoffSpace.isCorrelatedEquilibrium_iff_of_mem_normalizedHarmonic
#print axioms GameTheoryLib.MathlibExtras.finrank_vectorSpan_simplexSlice
#print axioms GameTheoryLib.MathlibExtras.ae_det_ne_zero_of_one_mem_range
#print axioms GameTheoryLib.TwoPlayerGame.harmonicBasis
#print axioms GameTheoryLib.TwoPlayerGame.harmonicBasis_apply
#print axioms GameTheoryLib.TwoPlayerGame.ae_rank_normalized
#print axioms GameTheoryLib.TwoPlayerGame.exists_isOpen_dense_rank
#print axioms GameTheoryLib.TwoPlayerGame.ae_correlatedEquilibrium
#print axioms GameTheoryLib.TwoPlayerGame.ae_finrank_correlatedWeights
#print axioms GameTheoryLib.TwoPlayerGame.ae_unique_uniform
#print axioms GameTheoryLib.PayoffSpace.le_finrank_correlatedWeights
#print axioms GameTheoryLib.PayoffSpace.finrank_mixedEquilibriumWeights_le
#print axioms GameTheoryLib.PayoffSpace.exists_nonproduct_correlatedEquilibrium
#print axioms GameTheoryLib.PayoffSpace.isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic
#print axioms GameTheoryLib.PayoffSpace.hodge_add
#print axioms GameTheoryLib.PayoffSpace.existsUnique_hodgeDecomposition
#print axioms GameTheoryLib.PayoffSpace.isInternal_hodgeSubspace
#print axioms GameTheoryLib.PayoffSpace.orthogonalFamily_hodgeSubspace
#print axioms GameTheoryLib.PayoffSpace.isCompl_zeroSum_identicalInterest
#print axioms GameTheoryLib.TwoPlayerGame.finrank_potential_inf_zeroSum
#print axioms GameTheoryLib.TwoPlayerGame.finrank_potential_inf_identicalInterest
#print axioms GameTheoryLib.TwoPlayerGame.finrank_harmonic_inf_zeroSum
#print axioms GameTheoryLib.PayoffSpace.finrank_harmonic_inf_identicalInterest
#print axioms GameTheoryLib.PayoffSpace.nearestPotential_iff
#print axioms GameTheoryLib.PayoffSpace.nearestHarmonic_iff
#print axioms GameTheoryLib.PayoffSpace.playerPayoff_closestPotential
#print axioms GameTheoryLib.PayoffSpace.playerPayoff_closestHarmonic
#print axioms GameTheoryLib.PayoffSpace.abs_payoff_sub_le
#print axioms GameTheoryLib.PayoffSpace.approxNash_closestPotential
#print axioms GameTheoryLib.PayoffSpace.approxNash_mixed_closestPotential
#print axioms GameTheoryLib.PayoffSpace.negativeRegret_components
#print axioms GameTheoryLib.PayoffSpace.negativeRegret_eq_zero_iff
#print axioms GameTheoryLib.PayoffSpace.isParetoOptimal_negativeRegret_of_isNashEquilibrium
#print axioms GameTheoryLib.PayoffSpace.exists_pareto_iff_nash_iff
#print axioms GameTheoryLib.PayoffSpace.isNashEquilibrium_iff_strategic
#print axioms GameTheoryLib.PayoffSpace.isNashEquilibrium_mixedExtension_iff_strategic

-- Phase 3 · Dynamic games and information (3A–3D)
#print axioms GameTheoryLib.DynamicGame.Refinement.canGuarantee
#print axioms GameTheoryLib.DynamicGame.Refinement.upperValue_le
#print axioms GameTheoryLib.DynamicGame.isFeedbackSaddle_of_stageSaddle
#print axioms GameTheoryLib.DynamicGame.isSaddlePoint_of_stageSaddle
#print axioms GameTheoryLib.DynamicGame.canGuarantee_iff_minimaxValue_le
#print axioms GameTheoryLib.DynamicGame.isFeedbackNash_of_stageNash
#print axioms GameTheoryLib.Invariance.isGreatest_safetySet
#print axioms GameTheoryLib.DynamicGame.mem_safetySet_iff
#print axioms GameTheoryLib.DynamicGame.mem_reachSet_iff
#print axioms GameTheoryLib.Invariance.canMaintainWith_iff_cover

-- Phase 4 · Quadratic games (4A)
#print axioms GameTheoryLib.MathlibExtras.posDef_schurComplement_right
#print axioms GameTheoryLib.MathlibExtras.isUnit_fromBlocks_neg
#print axioms GameTheoryLib.MathlibExtras.inv_fromBlocks_neg
#print axioms GameTheoryLib.MathlibExtras.isSymm_ext_dotProduct_mulVec
#print axioms GameTheoryLib.MathlibExtras.complete_square
#print axioms GameTheoryLib.MathlibExtras.existsUnique_isGlobalMin_quadratic
#print axioms GameTheoryLib.ZeroSumGame.QuadraticGame.isSaddlePoint_iff_stationarity
#print axioms GameTheoryLib.ZeroSumGame.QuadraticGame.isUnit_saddleMatrix
#print axioms GameTheoryLib.ZeroSumGame.QuadraticGame.existsUnique_isSaddlePoint
#print axioms GameTheoryLib.ZeroSumGame.QuadraticGame.cost_saddleRow_saddleCol_eq_sub_inv
#print axioms GameTheoryLib.ZeroSumGame.StateQuadraticGame.isSaddlePoint_gains
#print axioms GameTheoryLib.ZeroSumGame.StateQuadraticGame.cost_gains_eq_toQuadraticForm'
#print axioms GameTheoryLib.ZeroSumGame.StateQuadraticGame.isSymm_valueMatrix
#print axioms GameTheoryLib.ZeroSumGame.StateQuadraticGame.posSemidef_valueMatrix_of_nonneg_zero

-- Phase 4B · Zero-sum LQ games and disturbance attenuation
#print axioms GameTheoryLib.ZeroSumLQGame.isUnit_lambda
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.posSemidef_riccati
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.riccati_eq_valueMatrix
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.controlGain_eq
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.disturbanceGain_eq
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.isFeedbackSaddle
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.isSaddlePoint
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.costToGo_eq
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.energy_add_terminal_le
#print axioms GameTheoryLib.ZeroSumLQGame.WellPosed.hinf_bound

-- Phase 4C · Coupled Riccati equations and feedback Nash verification
#print axioms GameTheoryLib.MathlibExtras.isGlobalMin_affine_quadratic_iff
#print axioms GameTheoryLib.NashLQGame.isNashEquilibrium_iff_stationarity
#print axioms GameTheoryLib.NashLQGame.isSymm_riccati
#print axioms GameTheoryLib.NashLQGame.responseMatrix_mul_gain
#print axioms GameTheoryLib.NashLQGame.WellPosed.isNashEquilibrium_stageGame_iff
#print axioms GameTheoryLib.NashLQGame.costToGo_eq
#print axioms GameTheoryLib.NashLQGame.WellPosed.le_costToGo
#print axioms GameTheoryLib.NashLQGame.WellPosed.isFeedbackNash

-- Phase 4D · Decentralized teams and Radner optimality
#print axioms GameTheoryLib.MathlibExtras.isMinOn_of_coordinatewise
#print axioms GameTheoryLib.StaticTeam.isNashEquilibrium_iff_isPersonByPersonOptimal
#print axioms GameTheoryLib.StaticTeam.isPersonByPersonOptimal_iff_isTeamOptimal
#print axioms GameTheoryLib.StaticTeam.strictConvexOn_expectedCost

-- Phase 5 · Discounted stochastic games (5A)
#print axioms GameTheoryLib.MathlibExtras.Trajectory.integral_step
#print axioms GameTheoryLib.MathlibExtras.Trajectory.law_unique
#print axioms GameTheoryLib.ZeroSumStochasticGame.contracting_shapley
#print axioms GameTheoryLib.ZeroSumStochasticGame.existsUnique_fixedPoint
#print axioms GameTheoryLib.ZeroSumStochasticGame.truncated_error
#print axioms GameTheoryLib.ZeroSumStochasticGame.estimate_error
#print axioms GameTheoryLib.ZeroSumStochasticGame.stationary_guarantees
#print axioms GameTheoryLib.ZeroSumStochasticGame.exists_stationary_saddle

-- Phase 5B · Approachability
#print axioms GameTheoryLib.VectorGame.IsResponsive.exists_iConvexComb_le
#print axioms GameTheoryLib.VectorGame.isResponsive_iff_forall_halfspace
#print axioms GameTheoryLib.VectorGame.Steers.integral_sq_infDist_le
#print axioms GameTheoryLib.VectorGame.IsResponsive.exists_forall_integral_sq_infDist_le
#print axioms GameTheoryLib.VectorGame.Approaches.ae_tendsto
#print axioms GameTheoryLib.VectorGame.approaches_of_integral_sq_infDist_le
#print axioms GameTheoryLib.VectorGame.Approaches.isResponsive
#print axioms GameTheoryLib.VectorGame.isApproachable_iff_isResponsive

-- Phase 5G · Stochastic games with any number of players
#print axioms GameTheoryLib.MathlibExtras.eq_discountedSum
#print axioms GameTheoryLib.MathlibExtras.discountedSum_eq_sum_occupancy
#print axioms GameTheoryLib.MathlibExtras.Trajectory.integral_tsum_le
#print axioms GameTheoryLib.MathlibExtras.integral_tsum_chainState
#print axioms GameTheoryLib.StochasticGame.value_eq
#print axioms GameTheoryLib.StochasticGame.value_eq_of_auxiliary_eq
#print axioms GameTheoryLib.StochasticGame.discountedPayoff_stationary
#print axioms GameTheoryLib.StochasticGame.value_update_sub
#print axioms GameTheoryLib.StochasticGame.exists_deterministic_bestResponse
#print axioms GameTheoryLib.StochasticGame.isNashPolicy_iff_actionValue_le
#print axioms GameTheoryLib.StochasticGame.isApproxNashPolicy_iff_forall_strategy
#print axioms GameTheoryLib.StochasticGame.IsMarkovPotential.exists_deterministic_nash
#print axioms GameTheoryLib.StochasticGame.isMarkovPotential_of_transition_eq
#print axioms GameTheoryLib.StochasticGame.isMarkovPotential_of_isExactPotential_stateGame
#print axioms GameTheoryLib.StochasticGame.isMarkovPotential_of_payoff_eq_add
#print axioms GameTheoryLib.StochasticGame.IsApproxStationary.isApproxNashPolicy
#print axioms GameTheoryLib.StochasticGame.IsUnitBallStationary.isApproxNashPolicy
#print axioms GameTheoryLib.StochasticGame.isApproxStationary_zero_iff
#print axioms GameTheoryLib.StochasticGame.hasDerivWithinAt_value
#print axioms GameTheoryLib.StochasticGame.IsMarkovPotential.hasDerivWithinAt
#print axioms GameTheoryLib.MathlibExtras.l1Dist_independentProduct_le
#print axioms GameTheoryLib.StochasticGame.IsMarkovPotential.abs_sub_sub_sum_linearGain_le
#print axioms GameTheoryLib.MathlibExtras.simplexProjection_eq_iff
#print axioms GameTheoryLib.StochasticGame.gradientStep_eq_self_iff
#print axioms GameTheoryLib.StochasticGame.IsMarkovPotential.exists_isApproxNashPolicy_gradientPlay
#print axioms GameTheoryLib.StochasticGame.IsMarkovPotential.exists_isApproxNashPolicy_gradientPlay_of_le

-- Phase 5C · No-regret learning
#print axioms GameTheoryLib.MathlibExtras.iConvexComb_exp_le
#print axioms GameTheoryLib.NoRegret.externalRegret_hedge_le
#print axioms GameTheoryLib.NoRegret.externalRegret_hedge_tuned_le
#print axioms GameTheoryLib.StrategicGame.isApproxCCE_empirical_iff
#print axioms GameTheoryLib.StrategicGame.isApproxCCE_of_externalRegret_le
#print axioms GameTheoryLib.ZeroSumGame.mixedSaddleGap_empirical_eq
#print axioms GameTheoryLib.ZeroSumGame.mixedSaddleGap_empirical_le
#print axioms GameTheoryLib.ZeroSumGame.empirical_cost_errors_le

-- Phase 5D · Blackwell comparison of experiments
#print axioms GameTheoryLib.Experiment.risk_postprocess
#print axioms GameTheoryLib.Experiment.IsGarblingOf.riskSet_subset
#print axioms GameTheoryLib.Experiment.IsGarblingOf.bayesRisk_le
#print axioms GameTheoryLib.Experiment.IsGarblingOf.minimaxRisk_le

-- Phase 5F · Regularized learning in games
#print axioms GameTheoryLib.NoRegret.sum_inner_le_fenchelCoupling
#print axioms GameTheoryLib.MathlibExtras.isMirrorMap_softmax
#print axioms GameTheoryLib.NoRegret.toLp_hedge_weights
#print axioms GameTheoryLib.ConstrainedGame.isNashEquilibrium_iff_mem_of_isVariationallyStable
#print axioms GameTheoryLib.ConstrainedGame.isVariationallyStable_of_concaveOn_potential
#print axioms GameTheoryLib.IsDualAveraging.tendsto_infDist
#print axioms GameTheoryLib.IsDualAveraging.solvesVI_of_tendsto
#print axioms GameTheoryLib.IsDualAveraging.sum_sq_norm_sub_le
#print axioms GameTheoryLib.IsDualAveraging.average_sq_norm_sub_le
#print axioms GameTheoryLib.ConstrainedGame.tendsto_infDist_of_isVariationallyStable
#print axioms GameTheoryLib.ConstrainedGame.tendsto_infDist_isNashEquilibrium
#print axioms GameTheoryLib.ConstrainedGame.tendsto_infDist_isNashEquilibrium_of_potential
#print axioms GameTheoryLib.StrategicGame.IsWeightedPotential.mixedExtension
#print axioms GameTheoryLib.StrategicGame.exists_isFictitiousPlay
#print axioms GameTheoryLib.StrategicGame.IsWeightedPotential.eventually_isApproxNashEquilibrium
#print axioms GameTheoryLib.StrategicGame.convergesInBeliefs_iff_cesaro
#print axioms GameTheoryLib.StrategicGame.HasIdenticalInterests.hasFictitiousPlayProperty
#print axioms GameTheoryLib.TwoPlayerGame.eventually_const_of_no_simultaneous_switch
#print axioms GameTheoryLib.TwoPlayerGame.IsNondegenerate.identicalInterests_or_zeroSum
#print axioms GameTheoryLib.TwoPlayerGame.hasFictitiousPlayProperty_zeroSum
#print axioms GameTheoryLib.TwoPlayerGame.IsNondegenerate.hasFictitiousPlayProperty

-- Phase 6 · Extensive games (6A)
#print axioms GameTheoryLib.GameTree.expectedPayoff_eq
#print axioms GameTheoryLib.ExtensiveGame.isNashEquilibrium_iff
#print axioms GameTheoryLib.ExtensiveGame.mixedOutcome_weights
#print axioms GameTheoryLib.ExtensiveGame.mixedExtension_payoff
#print axioms GameTheoryLib.ExtensiveGame.isMixedNashEquilibrium_iff
#print axioms GameTheoryLib.ExtensiveGame.isMixedNashEquilibrium_single_iff

-- Phase 6 · Perfect recall and Kuhn's theorem (6B)
#print axioms GameTheoryLib.GameTree.behavioralOutcome_weights
#print axioms GameTheoryLib.GameTree.PerfectRecall.noAbsentMindedness
#print axioms GameTheoryLib.GameTree.realizationEquivalent_mixedOfBehavioral
#print axioms GameTheoryLib.GameTree.PerfectRecall.realizationEquivalent
#print axioms GameTheoryLib.GameTree.RealizationEquivalent.behavioralOutcome_update
#print axioms GameTheoryLib.ExtensiveGame.kuhn
#print axioms GameTheoryLib.ExtensiveGame.exists_behavioralOutcome_eq_mixedOutcome
#print axioms GameTheoryLib.ExtensiveGame.mixedOutcome_mixedOfBehavioral

-- Phase 6 · Backward induction and subgame perfection (6C)
#print axioms GameTheoryLib.GameTree.PerfectInformation.perfectRecall
#print axioms GameTheoryLib.GameTree.PerfectInformation.isSubgame
#print axioms GameTheoryLib.GameTree.PerfectInformation.isSubgamePerfect
#print axioms GameTheoryLib.ExtensiveGame.backwardInduction_payoff
#print axioms GameTheoryLib.ExtensiveGame.exists_isSubgamePerfect
#print axioms GameTheoryLib.GameTree.IsZeroSum.backwardInduction_saddle
#print axioms GameTheoryLib.GameTree.IsZeroSum.backwardInduction_values
#print axioms GameTheoryLib.GameTree.simultaneous_isSubgamePerfect_iff
#print axioms GameTheoryLib.DynamicGame.historyTree_expectedPayoff
#print axioms GameTheoryLib.DynamicGame.historyTree_isSubgamePerfect_iff
#print axioms GameTheoryLib.DynamicGame.isFeedbackNash_iff_isSubgamePerfect

-- Phase 7 · Mean field games (7A–7E)
#print axioms GameTheoryLib.MeanFieldGame.mem_feasibleFlows_iff
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.mem_flowSet_iff
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.convex_flowSet
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.isCompact_flowSet
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.isEquilibrium_iff_solvesVI
#print axioms GameTheoryLib.MeanFieldGame.eq_of_isStrictAt
#print axioms GameTheoryLib.MeanFieldGame.policy_eq_of_isStrictAt
#print axioms GameTheoryLib.MeanFieldGame.exists_isEquilibrium_of_isMonotone
#print axioms GameTheoryLib.MeanFieldGame.IsPotential.isEquilibrium_of_forall_le
#print axioms GameTheoryLib.MeanFieldGame.IsPotential.exists_isEquilibrium
#print axioms GameTheoryLib.MeanFieldGame.IsPotential.isEquilibrium_iff
#print axioms GameTheoryLib.MeanFieldGame.IsPotential.isMonotone
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.playersLaw_eq
#print axioms GameTheoryLib.MeanFieldGame.IsPayoffLipschitz.isApproxNashEquilibrium
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.exists_forall_isApproxNashEquilibrium
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.isApproxNashEquilibrium_of_withHistory
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.payoff_of_affine
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.isApproxNashEquilibrium_of_affine
#print axioms GameTheoryLib.MeanFieldGame.IsPotential.hasCurvatureBound
#print axioms GameTheoryLib.MeanFieldGame.IsDecoupled.exists_isBestReplyRun
#print axioms GameTheoryLib.MeanFieldGame.IsBestReplyRun.isFrankWolfe
#print axioms GameTheoryLib.MeanFieldGame.IsBestReplyRun.isApproxEquilibrium_last
#print axioms GameTheoryLib.MeanFieldGame.IsBestReplyRun.isApproxEquilibrium_best
#print axioms GameTheoryLib.MeanFieldGame.IsBestReplyRun.isApproxEquilibrium_of_const
#print axioms GameTheoryLib.MeanFieldGame.IsBestReplyRun.isApproxNashEquilibrium_last
#print axioms GameTheoryLib.MeanFieldGame.IsBestReplyRun.isApproxNashEquilibrium_best
#print axioms GameTheoryLib.MeanFieldGame.IsBestReplyRun.isApproxNashEquilibrium_of_const

-- Phase 8 · Coalitional games (8A–8E)
#print axioms GameTheoryLib.CoalitionalGame.core_subset_imputations
#print axioms GameTheoryLib.CoalitionalGame.imputations_nonempty_iff
#print axioms GameTheoryLib.CoalitionalGame.convex_core
#print axioms GameTheoryLib.CoalitionalGame.isCompact_core
#print axioms GameTheoryLib.CoalitionalGame.mem_core_iff_not_dominates
#print axioms GameTheoryLib.CoalitionalGame.eq_dividend
#print axioms GameTheoryLib.CoalitionalGame.existsUnique_hartMasColellPotential
#print axioms GameTheoryLib.CoalitionalGame.hartMasColellPotential_eq_sum_worth
#print axioms GameTheoryLib.CoalitionalGame.hartMasColellPotential_sub_erase_eq_shapleyValueOn
#print axioms GameTheoryLib.CoalitionalGame.sum_shapleyValueOn
#print axioms GameTheoryLib.CoalitionalGame.satisfiesShapleyAxioms_iff
#print axioms GameTheoryLib.StrategicGame.isExactPotentialGame_iff_exists_interaction
#print axioms GameTheoryLib.StrategicGame.isExactPotentialGame_of_interaction
#print axioms GameTheoryLib.StrategicGame.isExactPotential_hartMasColellPotential
#print axioms GameTheoryLib.StrategicGame.isExactPotentialGame_iff_exists_shapleyValue
#print axioms GameTheoryLib.CoalitionalGame.isExactPotentialGame_participationGame_iff
#print axioms GameTheoryLib.CoalitionalGame.shapleyValue_eq_sum_marginalVector
#print axioms GameTheoryLib.CoalitionalGame.isConvex_iff_marginal_le
#print axioms GameTheoryLib.CoalitionalGame.isConvex_iff_forall_marginalVector_mem_core
#print axioms GameTheoryLib.CoalitionalGame.isConvex_iff_forall_exists_mem_core
#print axioms GameTheoryLib.CoalitionalGame.IsConvex.shapleyValue_mem_core
#print axioms GameTheoryLib.CoalitionalGame.IsConvex.isStableSet_iff
#print axioms GameTheoryLib.CoalitionalGame.isBalanced_iff_forall_collection
#print axioms GameTheoryLib.CoalitionalGame.core_nonempty_iff_isBalanced
#print axioms GameTheoryLib.CoalitionalGame.finite_setOf_isReducedWeights
#print axioms GameTheoryLib.CoalitionalGame.core_nonempty_iff_forall_isReducedWeights

-- Headline worked examples · NormalForm
#print axioms GameTheoryLib.Examples.MatchingPennies.no_pure_saddle
#print axioms GameTheoryLib.Examples.MatchingPennies.mixed_minimax_eq_half
#print axioms GameTheoryLib.Examples.QuadraticMinimax.exists_saddle_iff
#print axioms GameTheoryLib.Examples.MatchingPenniesExit.unique_nash
#print axioms GameTheoryLib.Examples.MatchingPenniesExit.no_generalizedOrdinalPotential
#print axioms GameTheoryLib.Examples.TwoRoute.isNashEquilibrium_iff
#print axioms GameTheoryLib.Examples.PotentialPrisonersDilemma.isExactPotentialGame
#print axioms GameTheoryLib.Examples.PotentialPrisonersDilemma.not_isExactPotentialGame_matchingPennies
#print axioms GameTheoryLib.Examples.MaxCut.exists_isNashEquilibrium
#print axioms GameTheoryLib.Examples.MaxCut.isNashEquilibrium_iff
#print axioms GameTheoryLib.Examples.CyclicCongestion.isNashEquilibrium_neighbours
#print axioms GameTheoryLib.Examples.CyclicCongestion.socialCost_own_le
#print axioms GameTheoryLib.Examples.CyclicCongestion.socialCost_neighbours_eq
#print axioms GameTheoryLib.Examples.WeightedPrisonersDilemma.isWeightedPotential
#print axioms GameTheoryLib.Examples.WeightedPrisonersDilemma.not_isExactPotentialGame
#print axioms GameTheoryLib.Examples.PotentialClasses.dilemma_not_isExactPotentialGame
#print axioms GameTheoryLib.Examples.PotentialClasses.indifference_not_isOrdinalPotentialGame
#print axioms GameTheoryLib.Examples.PseudoPotentialCycle.exists_infinite_best_response_path
#print axioms GameTheoryLib.Examples.PseudoPotentialCycle.not_isPseudoPotential_ncard
#print axioms GameTheoryLib.Examples.Stackelberg.strict_advantage
#print axioms GameTheoryLib.Examples.Stackelberg.pessimistic_lt_optimistic
#print axioms GameTheoryLib.Examples.CoupledQuadratic.isNashEquilibrium_iff
#print axioms GameTheoryLib.Examples.Cournot.isExactPotential
#print axioms GameTheoryLib.Examples.Cournot.isNashEquilibrium_iff
#print axioms GameTheoryLib.Examples.CyclicCrowding.solvesVI_iff
#print axioms GameTheoryLib.Examples.CyclicCrowding.not_exists_potential
#print axioms GameTheoryLib.Examples.ConcavePotentialTies.exists_isNashEquilibrium_ne
#print axioms GameTheoryLib.Examples.FrankWolfeZigzag.isFrankWolfe
#print axioms GameTheoryLib.Examples.FrankWolfeZigzag.lt_gap
#print axioms GameTheoryLib.Examples.BilinearGame.isExactPotentialGame_iff
#print axioms GameTheoryLib.Examples.UnboundedPotential.exists_infinite_path
#print axioms GameTheoryLib.Examples.UnboundedPotential.not_isApproxNashEquilibrium
#print axioms GameTheoryLib.Examples.HodgeDecomposition.matchingPennies_potentialComponent
#print axioms GameTheoryLib.Examples.HodgeDecomposition.matchingPennies_uniform_nash
#print axioms GameTheoryLib.Examples.HodgeDecomposition.twoRoute_harmonicComponent
#print axioms GameTheoryLib.Examples.HodgeDecomposition.composite_potentialComponent
#print axioms GameTheoryLib.Examples.HodgeDecomposition.composite_harmonicComponent
#print axioms GameTheoryLib.Examples.HodgeDecomposition.composite_nonStrategicComponent
#print axioms GameTheoryLib.Examples.CMOP11.roadSharing_flows
#print axioms GameTheoryLib.Examples.CMOP11.roadSharing_mixed_flow
#print axioms GameTheoryLib.Examples.CMOP11.battle_flows
#print axioms GameTheoryLib.Examples.CMOP11.generalizedRPS_nonStrategicComponent
#print axioms GameTheoryLib.Examples.CMOP11.generalizedRPS_potentialComponent
#print axioms GameTheoryLib.Examples.CMOP11.generalizedRPS_harmonicComponent
#print axioms GameTheoryLib.Examples.CMOP11.rockPaperScissors_potentialComponent
#print axioms GameTheoryLib.Examples.CMOP11.tableB_basis
#print axioms GameTheoryLib.Examples.CMOP11.tableB_expansion
#print axioms GameTheoryLib.Examples.CMOP11.tableB_mixed_iff
#print axioms GameTheoryLib.Examples.CMOP11.rectangular_continuum
#print axioms GameTheoryLib.Examples.CMOP11.zeroGame_nonproduct
#print axioms GameTheoryLib.Examples.CMOP11.table5_potential
#print axioms GameTheoryLib.Examples.CMOP11.table5_not_harmonic
#print axioms GameTheoryLib.Examples.CMOP11.table6_strict_distance
#print axioms GameTheoryLib.Examples.CMOP11.matchingPennies_no_pareto_alignment
#print axioms GameTheoryLib.Examples.QuadraticSaddle.isSaddlePoint_iff_of_one_lt_sq
#print axioms GameTheoryLib.Examples.QuadraticSaddle.cost_saddle_of_one_lt_sq
#print axioms GameTheoryLib.Examples.QuadraticSaddle.isSaddlePoint_boundary
#print axioms GameTheoryLib.Examples.QuadraticSaddle.not_bddAbove_of_sq_lt_one
#print axioms GameTheoryLib.Examples.QuadraticSaddle.exists_saddle_iff
#print axioms GameTheoryLib.Examples.InfiniteLine.isExactPotentialGame
#print axioms GameTheoryLib.Examples.InfiniteLine.not_bddAbove_range

-- Headline worked examples · Dynamic
#print axioms GameTheoryLib.Examples.SignCancellation.feedback_lt_openLoop
#print axioms GameTheoryLib.Examples.Minimax.move_order_gap
#print axioms GameTheoryLib.Examples.BackupPower.feedback_nash
#print axioms GameTheoryLib.Examples.SignInvariance.one_message_fails
#print axioms GameTheoryLib.Examples.SignInvariance.two_messages_suffice
#print axioms GameTheoryLib.Examples.ScalarLQ.wellPosed_iff
#print axioms GameTheoryLib.Examples.ScalarLQ.boundary_saddle
#print axioms GameTheoryLib.Examples.ScalarLQ.not_bddAbove_of_lt
#print axioms GameTheoryLib.Examples.ScalarLQ.canGuarantee_iff
#print axioms GameTheoryLib.Examples.ScalarLQNash.gain_eq
#print axioms GameTheoryLib.Examples.ScalarLQNash.riccati_zero
#print axioms GameTheoryLib.Examples.ScalarLQNash.isFeedbackNash
#print axioms GameTheoryLib.Examples.ScalarLQNash.row_deviation
#print axioms GameTheoryLib.Examples.ScalarLQNash.col_deviation

-- Headline worked examples · ExtensiveForm
#print axioms GameTheoryLib.Examples.EntryDeterrence.isNashEquilibrium_iff
#print axioms GameTheoryLib.Examples.EntryDeterrence.accommodate_strictly_better
#print axioms GameTheoryLib.Examples.EntryDeterrence.isSubgamePerfect_iff
#print axioms GameTheoryLib.Examples.Centipede.isSubgamePerfect_iff
#print axioms GameTheoryLib.Examples.Centipede.stop_stop_pass_nash
#print axioms GameTheoryLib.Examples.Centipede.stop_stop_pass_not_isSubgamePerfect
#print axioms GameTheoryLib.Examples.ImperfectRecall.not_perfectRecall
#print axioms GameTheoryLib.Examples.ImperfectRecall.behavioralOutcome_ne_mixedOutcome

-- Headline worked examples · Information
#print axioms GameTheoryLib.Examples.TeamEstimation.isTeamOptimal_iff
#print axioms GameTheoryLib.Examples.TeamEstimation.binary_isTeamOptimal_iff
#print axioms GameTheoryLib.Examples.TeamEstimation.expectedCost_estimate
#print axioms GameTheoryLib.Examples.NonconvexTeam.zero_isPersonByPersonOptimal
#print axioms GameTheoryLib.Examples.NonconvexTeam.zero_not_isTeamOptimal
#print axioms GameTheoryLib.Examples.BinarySensor.sensor_postprocess
#print axioms GameTheoryLib.Examples.BinarySensor.bayesRisk_eq
#print axioms GameTheoryLib.Examples.BinarySensor.minimaxRisk_eq
#print axioms GameTheoryLib.Examples.BinarySensor.lt_crossover

-- Headline worked examples · Repeated
#print axioms GameTheoryLib.Examples.PlanarTargets.isApproachable_target_iff
#print axioms GameTheoryLib.Examples.TwoState.value_eq
#print axioms GameTheoryLib.Examples.TwoState.exit_beats_greedy
#print axioms GameTheoryLib.Examples.TwoState.optimal_first_move
#print axioms GameTheoryLib.Examples.OpposingStates.value_of_fair
#print axioms GameTheoryLib.Examples.OpposingStates.not_exists_isMarkovPotential
#print axioms GameTheoryLib.Examples.OneMistake.isUnitBallStationary
#print axioms GameTheoryLib.Examples.OneMistake.not_isApproxNashPolicy
#print axioms GameTheoryLib.Examples.OneMistake.not_isApproxNashPolicy_corrected
#print axioms GameTheoryLib.Examples.CoordinationPlay.not_lower_bound
#print axioms GameTheoryLib.Examples.CoordinationPlay.gradientPlay_uniform
#print axioms GameTheoryLib.Examples.MatchingPennies.cycle_gap
#print axioms GameTheoryLib.Examples.MatchingPennies.cycle_regrets
#print axioms GameTheoryLib.Examples.MatchingPennies.cycle_saddle
#print axioms GameTheoryLib.Examples.MatchingPennies.cycle_empirical_gap
#print axioms GameTheoryLib.Examples.MatchingPennies.hedge_gap_le
#print axioms GameTheoryLib.Examples.CoupledQuadratic.tendsto_dualAveraging
#print axioms GameTheoryLib.Examples.BilinearDualAveraging.not_tendsto_zero
#print axioms GameTheoryLib.Examples.WeightedLearning.tendsto_dualAveraging
#print axioms GameTheoryLib.Examples.Cournot.tendsto_dualAveraging
#print axioms GameTheoryLib.Examples.FictitiousPlay.isFictitiousPlay
#print axioms GameTheoryLib.Examples.FictitiousPlay.tendsto_beliefs
#print axioms GameTheoryLib.Examples.FictitiousPlay.isFictitiousPlay_settle
#print axioms GameTheoryLib.Examples.FictitiousPlay.tendsto_beliefs_settle
#print axioms GameTheoryLib.Examples.FictitiousPlay.tendsto_beliefs_of_staysOnBestResponse
#print axioms GameTheoryLib.Examples.FictitiousPlay.not_hasFPPS
#print axioms GameTheoryLib.Examples.FictitiousPlayStep.exists_isFictitiousPlay_rise_lt
#print axioms GameTheoryLib.Examples.FictitiousPlayTransform.strictMono_transform
#print axioms GameTheoryLib.Examples.FictitiousPlayTransform.not_hasFPPS_game
#print axioms GameTheoryLib.Examples.FictitiousPlayTransform.hasFPPS_transformed

-- Headline worked examples · MeanField
#print axioms GameTheoryLib.Examples.TwoSites.isEquilibrium_iff
#print axioms GameTheoryLib.Examples.TwoSites.exists_isEquilibrium
#print axioms GameTheoryLib.Examples.TwoSites.isStrictAt_one
#print axioms GameTheoryLib.Examples.TwoSites.isEquilibrium_stay_and_move
#print axioms GameTheoryLib.Examples.TwoSites.isPotential
#print axioms GameTheoryLib.Examples.TwoSites.isApproxNashEquilibrium_iff
#print axioms GameTheoryLib.Examples.TwoSites.share_two_rounds
#print axioms GameTheoryLib.Examples.TwoSites.isApproxNashEquilibrium_two_rounds_iff
#print axioms GameTheoryLib.Examples.PushingCost.sum_potential_le
#print axioms GameTheoryLib.Examples.PushingCost.isEquilibrium_iff

-- Headline worked examples · Coalitional
#print axioms GameTheoryLib.Examples.Majority.core_eq_empty
#print axioms GameTheoryLib.Examples.Glove.core_eq_singleton
#print axioms GameTheoryLib.Examples.Undominated.undominated
#print axioms GameTheoryLib.Examples.Glove.shapleyValue_eq
#print axioms GameTheoryLib.Examples.Glove.shapleyValue_notMem_core
#print axioms GameTheoryLib.Examples.Investment.isExactPotential
#print axioms GameTheoryLib.Examples.Majority.not_isConvex
#print axioms GameTheoryLib.Examples.PairGame.isBalanced_iff
#print axioms GameTheoryLib.Examples.PairGame.notMem_core_of_neg
#print axioms GameTheoryLib.Examples.SquareGame.proportional_mem_core
#print axioms GameTheoryLib.Examples.SquareGame.worth_add_worth_eq

-- Published paper maps and separately numbered companion results
#print axioms GameTheoryLib.Papers.Candogan2011.theorem4_1
#print axioms GameTheoryLib.Papers.Candogan2011.theorem5_7
#print axioms GameTheoryLib.Papers.Candogan2011.theorem6_3
#print axioms GameTheoryLib.Papers.Candogan2011.theoremB_3
#print axioms GameTheoryLib.Papers.Candogan2011.Companion.theorem5_9
#print axioms GameTheoryLib.Papers.MondererShapley1996b.lemma1
#print axioms GameTheoryLib.Papers.MondererShapley1996b.theoremA
#print axioms GameTheoryLib.Papers.MondererShapley1996b.remark1
#print axioms GameTheoryLib.Papers.MondererShapley1996b.remark2
#print axioms GameTheoryLib.Papers.MondererShapley1996b.remark3

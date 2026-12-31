// Optional editorial metadata for module ordering and short display titles
// in the dependency graph and quick search. Pillar titles and summaries come
// directly from the sibling umbrella module docstrings in GameTheoryLib/.
// Contributors do NOT need to add entries here for new Lean declarations.

export const modules = {
  'GameTheoryLib.NormalForm.Basic': {
    order: 101,
    title: 'Strategic games',
    summary: 'Players, actions, unilateral deviations, best responses, and pure Nash equilibria.',
  },
  'GameTheoryLib.NormalForm.TwoPlayer': {
    order: 102,
    title: 'Two-player & zero-sum',
    summary: 'Two-player payoff games and cost-form zero-sum games with saddle-point bridges.',
  },
  'GameTheoryLib.NormalForm.MixedStrategy': { order: 103 },
  'GameTheoryLib.NormalForm.ApproximateNash': { title: 'Approximate Nash equilibria' },
  'GameTheoryLib.NormalForm.BestResponseEquivalence': { title: 'Mixed best-response equivalence' },
  'GameTheoryLib.NormalForm.Constrained': { order: 104 },
  'GameTheoryLib.NormalForm.ConstrainedPiLp': { title: 'Constrained PiLp' },
  'GameTheoryLib.NormalForm.Dominance': {
    order: 105,
    title: 'Dominance',
    summary: 'Strict dominance, iterated elimination, and uniqueness of pure Nash equilibrium.',
  },
  'GameTheoryLib.NormalForm.Improvement': {
    order: 106,
    title: 'Improvement',
    summary: 'Profitable unilateral moves, maximal improvement paths, and their characterization of Nash equilibria.',
  },
  'GameTheoryLib.NormalForm.Potential.Basic': { order: 107, title: 'Potential games' },
  'GameTheoryLib.NormalForm.Potential.Exact': { order: 108, title: 'Exact potentials' },
  'GameTheoryLib.NormalForm.Potential.Constructions': { order: 109, title: 'Potential constructions' },
  'GameTheoryLib.NormalForm.Potential.Weighted': { order: 110, title: 'Weighted potentials' },
  'GameTheoryLib.NormalForm.Potential.Ordinal': { order: 111, title: 'Ordinal potentials' },
  'GameTheoryLib.NormalForm.Potential.BestResponse': { order: 112, title: 'Best-response potentials' },
  'GameTheoryLib.NormalForm.Potential.Congestion': { order: 113 },
  'GameTheoryLib.NormalForm.Potential.Concave': { order: 114, title: 'Concave potentials' },
  'GameTheoryLib.NormalForm.Potential.CrossDerivative': { order: 115 },
  'GameTheoryLib.NormalForm.Potential.Approximate': { order: 116, title: 'Approximate improvement' },
  'GameTheoryLib.NormalForm.Stackelberg': { order: 117 },
  'GameTheoryLib.NormalForm.ConcaveVI': { order: 118 },
  'GameTheoryLib.NormalForm.ZeroSum.SaddlePoint': { order: 119 },
  'GameTheoryLib.NormalForm.ZeroSum.MixedStrategy': { order: 120 },
  'GameTheoryLib.NormalForm.ZeroSum.Minimax': { order: 121 },
  'GameTheoryLib.NormalForm.ZeroSum.Stackelberg': { order: 122 },
  'GameTheoryLib.NormalForm.ZeroSum.Quadratic': { order: 123 },
  'GameTheoryLib.NormalForm.ZeroSum.StateQuadratic': { order: 124 },
  'GameTheoryLib.Dynamic.Defs': { order: 201 },
  'GameTheoryLib.Dynamic.Observation': { order: 202 },
  'GameTheoryLib.Dynamic.Invariance': { order: 203 },
  'GameTheoryLib.Dynamic.InvariantCover': { order: 204 },
  'GameTheoryLib.Dynamic.Guarantees': { order: 205 },
  'GameTheoryLib.Dynamic.Minimax': { order: 206 },
  'GameTheoryLib.Dynamic.FeedbackNash': { order: 207 },
  'GameTheoryLib.Dynamic.Reachability': { order: 208 },
  'GameTheoryLib.Dynamic.LQ.ZeroSum.Defs': { order: 209, title: 'Zero-sum LQ definitions' },
  'GameTheoryLib.Dynamic.LQ.ZeroSum.Riccati': { order: 210, title: 'Zero-sum Riccati' },
  'GameTheoryLib.Dynamic.LQ.ZeroSum.Verification': { order: 211, title: 'Zero-sum LQ verification' },
  'GameTheoryLib.Dynamic.LQ.ZeroSum.Existence': { title: 'Zero-sum LQ existence' },
  'GameTheoryLib.Dynamic.LQ.Nash.Defs': { order: 212, title: 'Nash LQ definitions' },
  'GameTheoryLib.Dynamic.LQ.Nash.CoupledRiccati': { order: 213, title: 'Coupled Riccati' },
  'GameTheoryLib.Dynamic.LQ.Nash.Verification': { order: 214, title: 'Nash LQ verification' },
  'GameTheoryLib.Dynamic.LQ.Nash.Existence': { title: 'Nash LQ existence' },
  'GameTheoryLib.ExtensiveForm.Basic': { order: 271, title: 'Game trees' },
  'GameTheoryLib.ExtensiveForm.NormalForm': { order: 272, title: 'Strategic reduction' },
  'GameTheoryLib.ExtensiveForm.Behavioral': { order: 273, title: 'Behavioral strategies' },
  'GameTheoryLib.ExtensiveForm.PerfectRecall': { order: 274 },
  'GameTheoryLib.ExtensiveForm.Kuhn': { order: 275, title: 'Kuhn’s theorem' },
  'GameTheoryLib.ExtensiveForm.Subgame': { order: 276, title: 'Subgames and SPE' },
  'GameTheoryLib.ExtensiveForm.BackwardInduction': { order: 277 },
  'GameTheoryLib.ExtensiveForm.ZeroSum.SaddlePoint': { order: 278, title: 'Tree saddle values' },
  'GameTheoryLib.ExtensiveForm.Simultaneous': { order: 279, title: 'Simultaneous moves' },
  'GameTheoryLib.ExtensiveForm.FeedbackNash': { order: 280, title: 'Feedback and SPE' },
  'GameTheoryLib.Information.Teams.Defs': { title: 'Static teams' },
  'GameTheoryLib.Information.Experiments.Defs': { title: 'Channels and risk' },
  'GameTheoryLib.Repeated.Stochastic.Defs': { title: 'Stochastic games' },
  'GameTheoryLib.Repeated.Stochastic.NPlayer.Defs': { title: 'N-player stochastic games' },
  'GameTheoryLib.Repeated.Stochastic.NPlayer.Value': { title: 'Stationary policy values' },
  'GameTheoryLib.Repeated.Stochastic.NPlayer.Paths': { title: 'Discounted path payoffs' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlay.Basic': { title: 'Fictitious play' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlay.Cesaro': { title: 'Cesàro convergence' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlay.Equivalence': { title: 'Equivalent best responses' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlay.Potential': { title: 'Fictitious play in potential games' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Classification': { title: '2×2 classification' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Gaps': { title: '2×2 deviation gains' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Interior': { title: 'Interior thresholds' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Miyasawa': { title: 'Miyasawa’s theorem' },
  'GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Switching': { title: 'Switching actions' },
  'GameTheoryLib.Repeated.NoRegret.Defs': { title: 'Regret and empirical play' },
  'GameTheoryLib.MeanField.Basic': { title: 'Mean field model' },
  'GameTheoryLib.Coalitional.Defs': { title: 'Coalitional model' },
  'GameTheoryLib.Population.Defs': { title: 'Population model' },
  'GameTheoryLib.MathlibExtras.StdSimplex': { order: 301 },
  'GameTheoryLib.MathlibExtras.StdSimplexPMF': { title: 'Standard simplex PMF' },
  'GameTheoryLib.MathlibExtras.FirstOrder': { order: 302 },
  'GameTheoryLib.MathlibExtras.MetricProjection': { order: 303 },
  'GameTheoryLib.MathlibExtras.PiL2': { order: 304 },
  'GameTheoryLib.MathlibExtras.VariationalInequality': { order: 305 },
  'GameTheoryLib.Examples.NormalForm.MatchingPenniesExit': {
    order: 401,
    title: 'Matching pennies + exit',
    summary: 'A six-outcome dominance-solvable game with a strictly profitable improvement cycle.',
  },
}

// Optional short display titles and summaries for flagship declarations.
const curated = {
  'GameTheoryLib.GameTree.Path.occurs': ['Subtree labels occur in the full tree'],
  'GameTheoryLib.GameTree.Experience.occurs': ['An experience witnesses a label'],
  'GameTheoryLib.GameTree.expectedPayoff_congr': ['Unused choices preserve payoff'],
  'GameTheoryLib.GameTree.PerfectInformation.subtree': ['Perfect information in each subtree'],
  'GameTheoryLib.ExtensiveGame.isNashEquilibrium_of_isSubgamePerfect': [
    'SPE implies Nash in the strategic reduction',
  ],
  'GameTheoryLib.GameTree.PerfectInformation.unique_decision': ['One decision per label'],
  'GameTheoryLib.GameTree.PerfectInformation.backwardInduction_eq': ['The action at each label'],
  'GameTheoryLib.GameTree.PerfectInformation.followsBackwardInduction': [
    'A single plan implements all selected moves',
  ],
  'GameTheoryLib.GameTree.FollowsBackwardInduction.subtree': [
    'Backward induction in each subtree',
  ],
  'GameTheoryLib.GameTree.FollowsBackwardInduction.expectedPayoff': [
    'The plan realizes the backward value',
  ],
  'GameTheoryLib.GameTree.FollowsBackwardInduction.isSubgamePerfect': [
    'Following the selected moves suffices for SPE',
  ],
  'GameTheoryLib.ExtensiveGame.exists_isSubgamePerfect': [
    'Pure SPE existence by backward induction',
  ],
  'GameTheoryLib.ExtensiveGame.backwardInduction_payoff': [
    'Continuation payoffs under backward induction',
  ],
  'GameTheoryLib.GameTree.PerfectInformation.isSubgame': [
    'Every node starts a subgame',
  ],
  'GameTheoryLib.GameTree.PerfectInformation.perfectRecall': [
    'Perfect information implies perfect recall',
  ],
  'GameTheoryLib.GameTree.PerfectInformation.isSubgamePerfect': [
    'Backward induction produces an SPE',
  ],
  'GameTheoryLib.GameTree.FollowsBackwardInduction.isNashEquilibrium': [
    'Optimality against whole-plan deviations',
  ],
  'GameTheoryLib.GameTree.IsSubgamePerfect.isNashEquilibrium': [
    'Subgame perfection implies Nash',
  ],
  'GameTheoryLib.GameTree.IsZeroSum.subtree': ['Zero-sum payoffs in each subtree'],
  'GameTheoryLib.GameTree.IsZeroSum.expectedPayoff_col': ['Opposite expected payoffs'],
  'GameTheoryLib.GameTree.toZeroSum_cost': ['Column’s payoff is Row’s cost'],
  'GameTheoryLib.GameTree.IsZeroSum.isSaddlePoint_iff': ['Pure saddle iff tree Nash'],
  'GameTheoryLib.GameTree.IsZeroSum.backwardValue_col': ['Opposite backward values'],
  'GameTheoryLib.GameTree.IsZeroSum.backwardInduction_saddle': [
    'Pure saddles after every history',
  ],
  'GameTheoryLib.GameTree.IsZeroSum.backwardInduction_values': [
    'Pure security values in zero-sum trees',
  ],
  'GameTheoryLib.GameTree.simultaneous_isSubgamePerfect_iff': [
    'Subgames of a simultaneous round',
  ],
  'GameTheoryLib.GameTree.simultaneous_occurs': ['Current and future labels'],
  'GameTheoryLib.GameTree.simultaneous_expectedPayoff': ['Payoff after a joint move'],
  'GameTheoryLib.DynamicGame.historyTree_last': ['Terminal payoff after prefix costs'],
  'GameTheoryLib.DynamicGame.historyTree_castSucc': ['Unfolding one simultaneous round'],
  'GameTheoryLib.DynamicGame.historyTree_isNashEquilibrium_iff': [
    'Tree Nash iff full-history Nash',
  ],
  'GameTheoryLib.DynamicGame.historyTree_isSubgamePerfect_castSucc': [
    'SPE before and after a joint move',
  ],
  'GameTheoryLib.DynamicGame.historyTree_expectedPayoff': [
    'Tree payoffs and remaining costs',
  ],
  'GameTheoryLib.DynamicGame.historyTree_isSubgamePerfect_iff': [
    'SPE tests every reachable history',
  ],
  'GameTheoryLib.DynamicGame.isFeedbackNash_iff_isSubgamePerfect': [
    'Feedback Nash and subgame perfection',
  ],
  'GameTheoryLib.Examples.EntryDeterrence.isSubgamePerfect_iff': [
    'Entry and accommodation are the unique SPE',
  ],
  'GameTheoryLib.Examples.EntryDeterrence.not_isSubgamePerfect_out_fight': [
    'The threat to fight is not credible',
  ],
  'GameTheoryLib.Examples.Centipede.isSubgamePerfect_iff': [
    'The unique centipede SPE stops everywhere',
  ],
  'GameTheoryLib.Examples.Centipede.stop_stop_pass_nash': [
    'Centipede Nash allows a final pass',
  ],
  'GameTheoryLib.Examples.Centipede.stop_stop_pass_not_isSubgamePerfect': [
    'A final pass fails subgame perfection',
  ],
  'GameTheoryLib.StaticTeam.isPersonByPersonOptimal_iff_isTeamOptimal': [
    'Radner team optimality',
  ],
  'GameTheoryLib.Experiment.IsGarblingOf.riskSet_subset': [
    'Blackwell comparison of experiments',
  ],
  'GameTheoryLib.Experiment.IsGarblingOf.bayesRisk_le': [
    'Garbling cannot lower Bayes risk',
  ],
  'GameTheoryLib.Experiment.IsGarblingOf.minimaxRisk_le': [
    'Garbling cannot lower minimax risk',
  ],
  'GameTheoryLib.Examples.BinarySensor.sensor_postprocess': [
    'Two noisy sensors in series',
  ],
  'GameTheoryLib.Examples.BinarySensor.bayesRisk_eq': [
    'Bayes error of a binary sensor',
  ],
  'GameTheoryLib.Examples.BinarySensor.minimaxRisk_eq': [
    'Minimax error of a binary sensor',
  ],
  'GameTheoryLib.Examples.TeamEstimation.isTeamOptimal_iff': [
    'Conditional equations for optimal estimates',
  ],
  'GameTheoryLib.Examples.NonconvexTeam.zero_not_isTeamOptimal': [
    'A joint move beats the zero profile',
  ],
  'GameTheoryLib.StrategicGame': [
    'Strategic game',
    'A type of actions for each player and a payoff for every player at each profile.',
  ],
  'GameTheoryLib.StrategicGame.IsBestResponse': [
    'Best response',
    'An action that weakly maximizes a player’s payoff against the opponents’ choices in a profile.',
  ],
  'GameTheoryLib.StrategicGame.IsNashEquilibrium': [
    'Pure Nash equilibrium',
    'Every player’s current action does at least as well as every unilateral deviation.',
  ],
  'GameTheoryLib.StrategicGame.IsStrictNashEquilibrium': [
    'Strict pure Nash equilibrium',
    'Every non-trivial unilateral deviation strictly lowers the deviating player’s payoff.',
  ],
  'GameTheoryLib.TwoPlayerGame': [
    'Two-player game',
    'Explicit two-player payoff game with separate action types for row and column players.',
  ],
  'GameTheoryLib.ZeroSumGame': [
    'Zero-sum game (cost form)',
    'A minimizer (controller) and maximizer (disturbance) interacting over a shared cost function.',
  ],
  'GameTheoryLib.ZeroSumGame.IsSaddlePoint': [
    'Saddle point',
    'A pair (u, w) where the minimizer cannot reduce cost and the maximizer cannot raise it.',
  ],
  'GameTheoryLib.ZeroSumGame.isSaddlePoint_iff_isNashEquilibrium': [
    'Saddle points equal zero-sum Nash',
    'Saddle points of a cost-form zero-sum game coincide with pure Nash equilibria of the induced two-player game.',
  ],
  'GameTheoryLib.StrategicGame.IsNashEquilibrium.survives': [
    'Equilibria survive every round',
    'Every action played at a pure Nash equilibrium survives all finite rounds of strict dominance elimination.',
  ],
  'GameTheoryLib.StrategicGame.bestReply_survives_succ': [
    'Best replies survive one more round',
    'If a profile survives round n, any best reply to it survives round n + 1.',
  ],
  'GameTheoryLib.StrategicGame.existsUnique_isNashEquilibrium_of_bestReplies': [
    'Uniqueness given best replies',
    'With preordered payoffs and a best reply at every profile, a unique survivor is the unique pure Nash equilibrium.',
  ],
  'GameTheoryLib.StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable': [
    'Unique Nash equilibrium by dominance',
    'With finite action sets and linearly ordered payoffs, a unique survivor of strict dominance elimination is the unique pure Nash equilibrium.',
  ],
  'GameTheoryLib.StrategicGame.Improves': [
    'Strict unilateral improvement',
    'One player changes their action while everyone else holds fixed, strictly increasing their payoff.',
  ],
  'GameTheoryLib.StrategicGame.isNashEquilibrium_iff_no_improvement': [
    'Equilibrium and no improvement',
    'For linearly ordered payoffs, a profile is a pure Nash equilibrium exactly when it has no outgoing improvement.',
  ],
  'GameTheoryLib.Examples.MatchingPenniesExit.exit_left_nash': [
    'Exit and Left form an equilibrium',
    'At (Exit, Left), neither player can improve by deviating unilaterally.',
  ],
  'GameTheoryLib.Examples.MatchingPenniesExit.solvable': [
    'A unique surviving profile',
    'Matching pennies with an exit is dominance-solvable, leaving only (Exit, Left).',
  ],
  'GameTheoryLib.Examples.MatchingPenniesExit.unique_nash': [
    'A unique pure equilibrium',
    'Matching pennies with an exit has exactly one pure Nash equilibrium.',
  ],
  'GameTheoryLib.Examples.MatchingPenniesExit.improvement_cycle': [
    'A cycle of four improvements',
    'Four strictly profitable unilateral moves cycle through the 2×2 subgame without reaching Exit.',
  ],
  'GameTheoryLib.Examples.MatchingPenniesExit.no_exit_left_improvement': [
    'No improvement from Exit and Left',
    'There is no strictly profitable unilateral move out of (Exit, Left).',
  ],
}

export const descriptions = curated

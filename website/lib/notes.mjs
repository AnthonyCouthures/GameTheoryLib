// Optional editorial metadata for pillar summaries, module ordering, and
// short display titles in the dependency graph and quick search.
// Contributors do NOT need to add entries here for new Lean declarations.
export const pillarMeta = {
  NormalForm: {
    title: 'Normal-form games',
    summary: 'Strategic, two-player, zero-sum, mixed, and constrained games; dominance, improvement, potential/congestion, Stackelberg, concave VIs, and minimax.',
  },
  Dynamic: {
    title: 'Dynamic games',
    summary: 'Finite-horizon games with causal observations, worst-case guarantees, minimax DP, feedback Nash equilibria, zero-sum and coupled LQ Riccati equations, controlled invariance, reachability, and invariance covers.',
  },
  MathlibExtras: {
    title: 'Mathlib extras',
    summary: 'Reusable convex analysis, Hilbert projection, variational inequality, and simplex lemmas.',
  },
  Examples: {
    title: 'Worked examples',
    summary: 'Canonical games, control benchmarks, and counterexamples paired with library theorems.',
  },
}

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
  'GameTheoryLib.NormalForm.Constrained': { order: 104 },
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
  'GameTheoryLib.NormalForm.Potential': { order: 107 },
  'GameTheoryLib.NormalForm.Congestion': { order: 108 },
  'GameTheoryLib.NormalForm.Stackelberg': { order: 109 },
  'GameTheoryLib.NormalForm.ConcaveVI': { order: 110 },
  'GameTheoryLib.NormalForm.ZeroSum.SaddlePoint': { order: 111 },
  'GameTheoryLib.NormalForm.ZeroSum.MixedStrategy': { order: 112 },
  'GameTheoryLib.NormalForm.ZeroSum.Minimax': { order: 113 },
  'GameTheoryLib.NormalForm.ZeroSum.Stackelberg': { order: 114 },
  'GameTheoryLib.Dynamic.Defs': { order: 201 },
  'GameTheoryLib.Dynamic.Observation': { order: 202 },
  'GameTheoryLib.Dynamic.Invariance': { order: 203 },
  'GameTheoryLib.Dynamic.InvariantCover': { order: 204 },
  'GameTheoryLib.Dynamic.Guarantees': { order: 205 },
  'GameTheoryLib.Dynamic.Minimax': { order: 206 },
  'GameTheoryLib.Dynamic.FeedbackNash': { order: 207 },
  'GameTheoryLib.Dynamic.Reachability': { order: 208 },
  'GameTheoryLib.Information.Teams.Defs': { title: 'Static teams' },
  'GameTheoryLib.Information.Experiments.Defs': { title: 'Channels and risk' },
  'GameTheoryLib.MathlibExtras.StdSimplex': { order: 301 },
  'GameTheoryLib.MathlibExtras.FirstOrder': { order: 302 },
  'GameTheoryLib.MathlibExtras.MetricProjection': { order: 303 },
  'GameTheoryLib.MathlibExtras.PiL2': { order: 304 },
  'GameTheoryLib.MathlibExtras.VariationalInequality': { order: 305 },
  'GameTheoryLib.Examples.MatchingPenniesExit': {
    order: 401,
    title: 'Matching pennies + exit',
    summary: 'A six-outcome dominance-solvable game with a strictly profitable improvement cycle.',
  },
}

// Optional short display titles and summaries for flagship declarations.
const curated = {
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

// Optional editorial overrides. By default, titles, summaries, and explanations
// are extracted automatically from Lean module and declaration docstrings.
export const modules = {
  'Lean4Games.Core.StrategicGame': {
    order: 0,
    title: 'Strategic games',
    summary: 'Players, actions, unilateral deviations, best responses, and pure Nash equilibria.',
  },
  'Lean4Games.Core.TwoPlayer': {
    order: 1,
    title: 'Two-player & zero-sum',
    summary: 'Two-player payoff games and cost-form zero-sum games with saddle-point bridges.',
  },
  'Lean4Games.Dynamics.Dominance': {
    order: 2,
    title: 'Dominance',
    summary: 'Strict dominance, iterated elimination, and uniqueness of pure Nash equilibrium.',
  },
  'Lean4Games.Dynamics.Improvement': {
    order: 3,
    title: 'Improvement',
    summary: 'Profitable unilateral moves and their characterization of Nash equilibria.',
  },
  'Lean4Games.Examples.MatchingPenniesExit': {
    order: 4,
    title: 'Matching pennies + exit',
    summary: 'A six-outcome dominance-solvable game with a strictly profitable improvement cycle.',
  },
}

// Optional curated titles and expanded explanations for flagship declarations.
// Contributors do NOT need to add entries here for new Lean declarations.
const curated = {
  'Lean4Games.StrategicGame': [
    'Strategic game',
    'A type of actions for each player and a payoff for every player at each profile.',
    'The player type and payoff scale are parameters, with no finiteness assumption, supporting both discrete games and continuous action spaces.',
  ],
  'Lean4Games.StrategicGame.IsBestResponse': [
    'Best response',
    'An action that weakly maximizes a player’s payoff against the opponents’ choices in a profile.',
  ],
  'Lean4Games.StrategicGame.IsNashEquilibrium': [
    'Pure Nash equilibrium',
    'Every player’s current action does at least as well as every unilateral deviation.',
    'The weak inequality makes sense for any preorder on payoffs. Equivalence with absence of profitable moves uses a linear order.',
  ],
  'Lean4Games.StrategicGame.IsStrictNashEquilibrium': [
    'Strict pure Nash equilibrium',
    'Every non-trivial unilateral deviation strictly lowers the deviating player’s payoff.',
  ],
  'Lean4Games.TwoPlayerGame': [
    'Two-player game',
    'Explicit two-player payoff game with separate action types for row and column players.',
  ],
  'Lean4Games.ZeroSumGame': [
    'Zero-sum game (cost form)',
    'A minimizer (controller) and maximizer (disturbance) interacting over a shared cost function.',
    'Cost minimization aligns directly with control-theoretic minimax formulations and bridges to two-player Nash equilibrium via negation.',
  ],
  'Lean4Games.ZeroSumGame.IsSaddlePoint': [
    'Saddle point',
    'A pair (u, w) where the minimizer cannot reduce cost and the maximizer cannot raise it.',
  ],
  'Lean4Games.ZeroSumGame.isSaddlePoint_iff_isNashEquilibrium': [
    'Saddle points equal zero-sum Nash',
    'Saddle points of a cost-form zero-sum game coincide with pure Nash equilibria of the induced two-player game.',
  ],
  'Lean4Games.StrategicGame.IsNashEquilibrium.survives': [
    'Equilibria survive every round',
    'Every action played at a pure Nash equilibrium survives all finite rounds of strict dominance elimination.',
    'If a profile survives round n, each player is already playing a best reply to it, so the best-reply lemma preserves every coordinate into round n + 1.',
  ],
  'Lean4Games.StrategicGame.bestReply_survives_succ': [
    'Best replies survive one more round',
    'If a profile survives round n, any best reply to it survives round n + 1.',
    'An action strictly dominating the best reply would have to beat it at that surviving profile. Induction rules out elimination through round n + 1 using only a preorder.',
  ],
  'Lean4Games.StrategicGame.existsUnique_isNashEquilibrium_of_bestReplies': [
    'Uniqueness given best replies',
    'With preordered payoffs and a best reply at every profile, a unique survivor is the unique pure Nash equilibrium.',
  ],
  'Lean4Games.StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable': [
    'Unique Nash equilibrium by dominance',
    'With finite action sets and linearly ordered payoffs, a unique survivor of strict dominance elimination is the unique pure Nash equilibrium.',
    'The player set may be infinite. Maximizing over each player’s finite action set supplies the best reply required by the abstract theorem.',
  ],
  'Lean4Games.StrategicGame.Improves': [
    'Strict unilateral improvement',
    'One player changes their action while everyone else holds fixed, strictly increasing their payoff.',
  ],
  'Lean4Games.StrategicGame.isNashEquilibrium_iff_no_improvement': [
    'Equilibrium and no improvement',
    'For linearly ordered payoffs, a profile is a pure Nash equilibrium exactly when it has no outgoing improvement.',
  ],
  'Lean4Games.Examples.MatchingPenniesExit.exit_left_nash': [
    'Exit and Left form an equilibrium',
    'At (Exit, Left), neither player can improve by deviating unilaterally.',
  ],
  'Lean4Games.Examples.MatchingPenniesExit.solvable': [
    'A unique surviving profile',
    'Matching pennies with an exit is dominance-solvable, leaving only (Exit, Left).',
  ],
  'Lean4Games.Examples.MatchingPenniesExit.unique_nash': [
    'A unique pure equilibrium',
    'Matching pennies with an exit has exactly one pure Nash equilibrium.',
  ],
  'Lean4Games.Examples.MatchingPenniesExit.improvement_cycle': [
    'A cycle of four improvements',
    'Four strictly profitable unilateral moves cycle through the 2×2 subgame without reaching Exit.',
  ],
  'Lean4Games.Examples.MatchingPenniesExit.no_exit_left_improvement': [
    'No improvement from Exit and Left',
    'There is no strictly profitable unilateral move out of (Exit, Left).',
  ],
}

export const descriptions = curated

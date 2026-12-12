// Exposition is editorial. Names, types, imports, edges and axiom lists come from Lean.
export const modules = {
  'Lean4Games.StrategicGame': {
    order: 0, title: 'Strategic games', summary: 'Players, their actions and payoffs, unilateral deviations, and pure Nash equilibrium.',
    intro: 'Each player chooses an action from their own set. A profile collects those choices. To test equilibrium, change one choice at a time and compare the payoffs of the player who moves.',
  },
  'Lean4Games.Dominance': {
    order: 1, title: 'Dominance', summary: 'Strict dominance, iterated elimination, and the uniqueness of Nash equilibrium.',
    intro: 'Start with every pure action. In each round, simultaneously remove any action that another remaining action strictly beats against every surviving profile. A game is dominance-solvable when exactly one profile survives every round.',
  },
  'Lean4Games.Improvement': {
    order: 2, title: 'Improvement', summary: 'Profitable unilateral moves and their connection to Nash equilibrium.',
    intro: 'Treat strategy profiles as vertices. Draw an arrow when one player can switch actions and earn strictly more. With linearly ordered payoffs, the sinks of this directed graph are precisely the pure Nash equilibria.',
  },
  'Lean4Games.Examples': {
    order: 3, title: 'Examples', summary: 'A six-outcome game with a unique equilibrium and an improvement cycle.',
    intro: 'Matching pennies with an exit separates uniqueness of equilibrium from convergence of play. The game has three row actions, two column actions, and natural-number payoffs.',
  },
}

const library = {
  StrategicGame: [
    'Strategic game',
    'A type of actions for each player and a payoff for every player at each profile.',
    'The player type and the payoff type are parameters. Individual action types may differ, as they do for Row and Column in the worked example.',
  ],
  'StrategicGame.strategy': ['Available actions', 'Each player has a type of actions, which can vary from player to player.'],
  'StrategicGame.payoff': ['Player payoffs', 'Given a full strategy profile and a player, return that player’s payoff.'],
  'StrategicGame.Profile': ['Strategy profile', 'One action for every player, with each choice taken from that player’s own action type.'],
  'StrategicGame.deviate': ['Unilateral deviation', 'Replace one player’s action and leave every other player’s choice unchanged.'],
  IsNashEquilibrium: [
    'Pure Nash equilibrium',
    'Every player’s current payoff is at least as high as the payoff from any unilateral deviation.',
    'The weak inequality makes sense for a preorder. The equivalence with absence of profitable moves uses a linear order.',
  ],
  'StrategicGame.StrictlyDominated': [
    'Strict dominance in a restriction',
    'One remaining action pays strictly more than the given action against every remaining profile.',
    'The same alternative must work against every possible choice of the opponents. A tie at even one remaining profile rules out that alternative.',
  ],
  'StrategicGame.Survives': ['Survival through a round', 'Start with every action and eliminate strictly dominated actions simultaneously in each round.'],
  'StrategicGame.Survives.mono': ['Survival in earlier rounds', 'An action available in round n was available in every earlier round.', 'Each step keeps a subset of the previous actions. Apply this fact once for each intervening round.'],
  'StrategicGame.IsDominanceSolvable': ['Dominance solvability', 'Exactly one profile survives all finite rounds of simultaneous elimination.'],
  'IsNashEquilibrium.survives': [
    'Equilibria survive every round',
    'Every action played at a pure Nash equilibrium survives all finite rounds.',
    'Initially every action is available. If the profile survives a round, each player is already playing a best reply to it. The best-reply lemma keeps all these actions for one more round.',
  ],
  nash_eq_of_dominanceSolvable: [
    'At most one pure equilibrium',
    'If exactly one profile survives all rounds, any two pure Nash equilibria coincide.',
    'Every equilibrium survives each round. Both profiles must therefore equal the unique survivor. A preorder on payoffs suffices. Existence of an equilibrium is a separate question.',
  ],
  bestReply_survives_succ: [
    'Best replies survive one more round',
    'If a profile survives round n, any best reply to it survives round n + 1.',
    'Compare against all the player’s original actions. At any earlier round the profile still survives, so an action strictly dominating the best reply would have to beat it at that very profile. Induction excludes elimination through round n + 1. This only uses a preorder.',
  ],
  deviate_bestReply_survives: [
    'A best reply preserves survival',
    'Replacing one coordinate of an all-round survivor by a best reply gives another all-round survivor.',
    'The other players keep their actions. For the deviating player, apply the one-round result at each n and use survival at n + 1 to obtain survival at n. Payoffs need only be preordered.',
  ],
  existsUnique_nash_of_bestReplies: [
    'Uniqueness given best replies',
    'With preordered payoffs and a best reply for every player at every profile, a unique survivor is the unique pure Nash equilibrium.',
    'At the surviving profile, update any coordinate to a best reply. The result also survives, so uniqueness leaves the profile unchanged. Each player is therefore already maximizing payoff. Any other equilibrium would survive as well.',
  ],
  existsUnique_nash_of_dominanceSolvable: [
    'Unique Nash equilibrium by dominance',
    'With finite action sets and linearly ordered payoffs, the unique profile surviving all rounds of strict dominance elimination is the unique pure Nash equilibrium.',
    'The player set may be infinite. For each profile and player, the current action witnesses that the finite action set is nonempty. Maximizing payoff over that set supplies the best reply needed by the general theorem.',
  ],
  Improves: [
    'Strict unilateral improvement',
    'One player changes their action while everyone else holds theirs fixed, and the mover’s payoff strictly increases.',
    'Payoffs need only be preordered. A profitable move can fall short of the highest available payoff, which is why the distinction between an improvement and a best reply matters.',
  ],
  isNash_iff_no_improvement: [
    'Equilibrium and no improvement',
    'For linearly ordered payoffs, a profile is a pure Nash equilibrium exactly when it has no outgoing improvement.',
    'At equilibrium every deviation pays at most as much as the current action. Conversely, if no deviation pays strictly more, linear order gives the weak inequality for each action. No finiteness assumption enters the argument.',
  ],
}

const examples = {
  Player: ['Two players', 'The players are Row and Column.'],
  Row: ['Row actions', 'Row can choose Top, Bottom, or Exit.'],
  Column: ['Column actions', 'Column can choose Left or Right.'],
  instDecidableEqPlayer: ['Equality of players', 'The derived instance decides whether two players are equal.'],
  instDecidableEqRow: ['Equality of row actions', 'The derived instance decides equality of row actions.'],
  instDecidableEqColumn: ['Equality of column actions', 'The derived instance decides equality of column actions.'],
  instFintypeRow: ['Finite row actions', 'The enumeration of row actions contains all three choices.'],
  instFintypeColumn: ['Finite column actions', 'The enumeration of column actions contains both choices.'],
  instFintypeStrategyPlayerNatGame: ['Finite strategies for each player', 'Case analysis on the player supplies a finite enumeration of their strategies.'],
  payoffs: ['Payoff matrix', 'The six payoff pairs list Row’s payoff first and Column’s second. Row receives two for Exit against either column.'],
  action: ['Actions by player', 'The type of available actions depends on which player is choosing.'],
  game: ['Matching pennies with an exit', 'A strategic game with two players and natural-number payoffs, constructed from the action types and payoff matrix.'],
  profile: ['Strategy profile', 'A choice of a row and a column determines one action for each player.'],
  exit_left_nash: [
    'Exit and Left form an equilibrium',
    'At (Exit, Left), each player is playing a best reply.',
    'Row earns two and Column earns one. Checking the alternatives one at a time shows that neither player can increase their payoff.',
  ],
  row_after_one: [
    'Only Exit survives for Row',
    'Any row action that survives the first round must be Exit.',
    'Against either column, Exit earns two while Top and Bottom earn at most one. Exit therefore strictly dominates both other actions.',
  ],
  column_after_two: [
    'Only Left survives for Column',
    'Any column action that survives the second round must be Left.',
    'Left survives the first round because it occurs in an equilibrium. The only possible surviving row is Exit. Against Exit, Left pays one and Right pays zero.',
  ],
  solvable: [
    'A unique surviving profile',
    'The game is dominance-solvable. Exactly one profile survives every round.',
    'The equilibrium (Exit, Left) survives by Nash survival. Round one forces the row of any survivor and round two forces its column.',
  ],
  unique_nash: [
    'A unique pure equilibrium',
    'Matching pennies with an exit has exactly one pure Nash equilibrium.',
    'The game is dominance-solvable. Apply the finite-action theorem with the usual linear order on natural numbers. The direct equilibrium proof identifies this profile as (Exit, Left).',
  ],
  improvement_cycle: [
    'A cycle of four improvements',
    'Four strictly profitable unilateral moves lead from (Top, Left) back to itself.',
    'Column moves first. The players alternate and each mover goes from zero to one. On both row moves, Exit would pay two. This cycle does not establish a cycle of best replies.',
  ],
  no_exit_left_improvement: [
    'No improvement from Exit and Left',
    'There is no strictly profitable unilateral move out of (Exit, Left).',
    'Apply the forward direction of the equilibrium characterization to the direct proof that this profile is a pure Nash equilibrium.',
  ],
}

export const descriptions = Object.fromEntries(
  [library, examples].flatMap((group, i) => Object.entries(group).map(([name, text]) =>
    [(i ? 'Lean4Games.Examples.' : 'Lean4Games.') + name, text])),
)

# Ui00 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](8.md#8c-shapley-values-and-potential-games)
of Ui, *A Shapley Value Representation of Potential Games*, Games and Economic
Behavior 31(1), 121–135 (2000). “Proved” refers to the Lean statement or
counterexample. Numbers and pages follow the author's version of February 1999.
These notes are about that version only. The published one was not compared, and these points may
be corrected there.

The main results, Theorems 2 and 3, stand and are proved for finitely many players.

| Finding | February 1999 | Status |
|---|---|---|
| [Normalization of the potential](#normalization-of-the-potential) | §4, p. 11 | Missing condition in a summary, proved to be needed |
| [Infinitely many players](#infinitely-many-players) | Remark after Definition 2, p. 15 | The usual potential exists, but can be unbounded and discontinuous, proved |

## Normalization of the potential

Section 4 recalls the result of Hart and Mas-Colell. A potential $P$ of coalitional games
satisfies $\sum_iD^iP(v)=v(N)$ for every game, and the source says that this determines $P$. If a
constant is added to $P$, the condition still holds. Hart and Mas-Colell also ask that $P$ is zero
for the game without players, and then $P$ is unique (`existsUnique_hartMasColellPotential` in
[HartMasColell.lean](../GameTheoryLib/Coalitional/HartMasColell.lean)). A test in
[CoalitionalConsumer.lean](../tests/CoalitionalConsumer.lean) adds a constant.

Theorem 2 is not affected, because an exact potential is also determined only up to a constant.

Section 4 also takes sums over all coalitions, including the empty one, and divides by the number of its
members. These sums are over nonempty coalitions. In Lean, the unanimity game of the empty coalition is
the zero game.

## Infinitely many players

Definition 2 calls a game with infinitely many players a potential game if each payoff is
$u_i=\sum_{S\ni i}\Phi_S$, where $S$ is a finite set of players and $\Phi_S$ depends only on the actions
of its members. The sum of all $\Phi_S$ may not exist. The source concludes that such games, for
example those of Blume (1993), are not potential games in the sense of Definition 1. The paper
states Definition 1 for finitely many players, but its condition makes sense for any set of players.

The sum is not the only candidate. If each player belongs to finitely many sets $S$ with
$\Phi_S\neq0$, an exact potential exists. This is `isExactPotentialGame_of_interaction` in
[Interaction.lean](../GameTheoryLib/NormalForm/Potential/Interaction.lean). The proof uses the test
of Monderer and Shapley on cycles of four moves, which needs no finiteness. In words, fix one
profile in each class of profiles that differ for finitely many players, and add up the payoff
changes on a path from it. This choice uses the axiom of choice, so there is no explicit formula.

In [InfiniteLine.lean](../GameTheoryLib/Examples/NormalForm/InfiniteLine.lean) there is one player for
each integer, and each pair of neighbours has a common payoff. Infinitely many pairs can contribute,
but the game has an exact potential.

This does not make the potential useful. Let each of two neighbours receive one if they choose the same
action, and start from a profile where all neighbours differ. If the players $0,2,\dots,2n-2$ switch, any
exact potential grows by $2n$. So no exact potential is bounded (`not_bddAbove_range`), and none is
continuous for the product topology (`not_continuous`). The point of Definition 2 stands: with
infinitely many players, the terms $\Phi_S$ are the right object, and not a function $V$. The games of
Blume (1993) were not checked one by one.

## Author follow-up

No correspondence is recorded.

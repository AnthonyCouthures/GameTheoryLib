# Voo00 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](2F.md) of Voorneveld,
*Best-Response Potential Games*, Economics Letters 66(3), 289–295 (2000). “Proved” refers to the Lean
statement or counterexample. Numbers and pages follow the journal. Only §§1–4 were read.

Proposition 2.2 stands. Theorems 3.1 and 3.2 hold if every player always has a best response, for
example in finite games. Without this assumption, one direction is false.

| Finding | Journal | Status |
|---|---|---|
| [Players without a best response](#players-without-a-best-response) | Theorems 3.1 and 3.2, pp. 291–292 | Missing assumption, counterexample proved |

## Players without a best response

A best-response potential has the same maximizers as each player's payoff when that player alone moves.
Theorem 3.2 says that a game with countably many profiles has one if and only if it has no best-response
cycle. Theorem 3.1 is the version for all games, with an additional condition on an order.

**Counterexample.** Player 1 chooses $`n\in\{0,1,2,\dots\}`$, and Player 2 answers yes or no.

- Against no, Player 1 receives $n$. Against yes, they receive 1 for $n=0$ and 0 otherwise.
- Player 2 receives 1 for no to $n=0$ and for yes to any $n\ge1$, and 0 otherwise.

Against no, Player 1 has no best response. The other moves to best responses lead from $(n,\text{no})$ to
$(n,\text{yes})$, then to $(0,\text{yes})$ and $(0,\text{no})$, where they stop. So there is no cycle. A
best-response potential would have to increase along these moves. Then 0 would maximize it against no, but
0 is not a best response there. So no such potential exists.

This is proved in [NoBestReply.lean](../GameTheoryLib/Examples/NormalForm/NoBestReply.lean)
(`countable_profile`, `no_best_response_cycle` and `not_isBestResponsePotential`, for potentials with
values in any preorder).

**Where the proof fails.** The step before (2) on p. 292 takes a maximizer $y_i$ of the potential and an action
$z_i$ with a larger payoff. It uses the move from $y_i$ to $z_i$ as a move to a best response. But $z_i$ is
only better than $y_i$.

**Repair.** If a best response exists, take it as $z_i$. The rest of the proof does not change. The Lean
library proves only that a best-response potential excludes infinite best-response play in finite games
(`IsBestResponsePotential.no_infinite_best_response_path`).

## Author follow-up

No correspondence is recorded.

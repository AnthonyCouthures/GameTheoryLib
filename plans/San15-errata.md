# San15 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](9.md) of Sandholm, *Population
Games and Deterministic Evolutionary Dynamics*, Handbook of Game Theory with Economic Applications 4,
chapter 13, pp. 703–778 (2015). “Proved” refers to the Lean statement or counterexample. Numbers and
pages follow the published chapter. They were checked in the text of its PDF, for the passages that the
note and the Lean files cite. Sandholm's book of 2010, to which the chapter refers for details, was not
read.

The results on the replicator dynamics that the library uses stand. Theorem 13.8 needs a stronger
assumption on the payoffs.

| Finding | Published chapter | Status |
|---|---|---|
| [Three definitions of stability](#three-definitions-of-stability) | Theorem 13.8, p. 743 | Assumption too weak, counterexample and repair proved |
| [Dominated actions](#dominated-actions) | Theorem 13.10, p. 751 | Weaker assumption for the replicator dynamics, proved |

## Three definitions of stability

Theorem 13.8 says that three conditions on a state $x$ are equivalent.

- (13.34): $(y-x)\cdot F(y)<0$ for all $y\ne x$ in a neighborhood of $x$.
- (13.35): there is one invasion barrier for all groups of mutants.
- (13.36): $x$ is a Nash equilibrium, and for all $y\ne x$ in a neighborhood of $x$, if
  $(y-x)\cdot F(x)=0$ then $(y-x)\cdot F(y)<0$.

Population games have continuous payoffs in the chapter (§13.2.1), and the theorem makes no other
assumption. The first two conditions are equivalent, for all payoffs, continuous or not
(`isEvolutionarilyStable_iff_hasInvasionBarrier`). They imply (13.36) for continuous payoffs. But
(13.36) does not imply them.

**Counterexample.** Take $F(x)=(0,\ 3\sqrt{x_3}-x_2,\ -1)$ and the state $x=(1,0,0)$. It is a Nash
equilibrium, because $F(x)=(0,0,-1)$. If $(y-x)\cdot F(x)=0$, then $y_3=0$, and
$(y-x)\cdot F(y)=-y_2^2<0$ for $y\ne x$. So (13.36) holds. For small $s>0$, the state
$y=(1-s-s^2,s,s^2)$ is close to $x$, but $(y-x)\cdot F(y)=s(3s-s)-s^2=s^2>0$. So (13.34) fails.

This is proved in [RootPayoffs.lean](../GameTheoryLib/Examples/Population/RootPayoffs.lean)
(`continuous_payoff`, `isNashEquilibrium_state`, `groupPayoff_lt_of_eq` and
`not_isEvolutionarilyStable_state`).

**Repair.** The theorem holds if the payoffs are Lipschitz
([`IsLipschitz.isEvolutionarilyStable`](../GameTheoryLib/Population/Stability.lean)). This covers
random matching, for which the conditions were introduced, and all payoffs that extend to a
continuously differentiable function. The [plan](9.md#9a-population-games-and-evolutionary-stability)
outlines the proof. When the chapter studies dynamics, it notes that payoffs are typically assumed to be
Lipschitz (p. 716). So the gap lies outside this setting.

## Dominated actions

Theorem 13.10 says that strictly dominated actions vanish along interior solutions of imitative
dynamics. For the replicator dynamics, it is enough that the action that dominates is in use at time
$0$. The proof in the chapter divides only by its share, so this holds for all imitative dynamics. The Lean theorem
`IsReplicatorSolution.tendsto_weights_zero` also allows a mixture of actions that dominates. Footnote 39
of the chapter refers to earlier results on mixtures, which were not read.

## Author follow-up

No correspondence is recorded.

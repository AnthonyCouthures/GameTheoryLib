# MS96b · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](5F.md) of
Monderer and Shapley, *Fictitious Play Property for Games with Identical
Interests*, J. Econ. Theory 68(1), 258–265 (1996). “Proved” refers to the Lean
statement or counterexample. Pages follow the journal and were checked visually.
Remark 1 and the conjectures of Remark 3 were not checked.

The main result, Theorem A, stands. The library proves it for weighted
potentials, as in Theorem 2.4 of `[MS96]`.

| Finding | Journal | Status |
|---|---|---|
| [Belief index](#belief-index) | Definition before (1.2), p. 261 | Confirmed typo |
| [Second-order error](#second-order-error) | Eq. (1.6), p. 262 | Constant too small for three players, counterexample proved, conclusion stands |
| [Ties in the coordination game](#ties-in-the-coordination-game) | Remark 2, p. 264 | Missing rule for ties, counterexample proved |

## Belief index

The definition of the beliefs sums $y(t)$ over $s=1,\dots,t$. It must sum $y(s)$, as (1.2)
shows. In [FictitiousPlay.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlay.lean),
`beliefs` is the average of the past actions.

## Second-order error

The proof of Theorem A bounds the common payoff by $2^{-n}$ and states in (1.6)

$$U(f(t+1))-U(f(t))\ge\frac{1}{t+1}\sum_i\bigl(v^i(f(t))-U(f(t))\bigr)-\frac{1}{(t+1)^2}.$$

With two players this holds: the second-order term is $(t+1)^{-2}$ times a sum of four payoffs of
size at most $1/4$. With three players the constant 1 of the last term is too small.
Let every player have the actions 0 and 1, and let the common payoff be $1/8$ if exactly one
player chooses 1, and $-1/8$ otherwise. All players choose 0 in the first round. Then 1 is the
only best response of each player, so all choose 1 in the second round. The left side is
$3/32$ and the right side is $1/8$. See `rise_lt` and `exists_isFictitiousPlay_rise_lt` in
[FictitiousPlayStep.lean](../GameTheoryLib/Examples/Repeated/FictitiousPlayStep.lean).

The rest of the proof works with any constant, so Theorem A stands. For payoffs in $[-B,B]$ the
Lean proof uses $4Bn^2$, see `IsWeightedPotential.eventually_isApproxNashEquilibrium`.

## Ties in the coordination game

Two players earn one if they choose the same action. Remark 2 says that fictitious play
converges to the mixed equilibrium if the first actions differ. After two rounds the
beliefs are uniform and every action is a best response. The result depends on this choice,
and the source assumes no rule for ties here. Footnote 6 has one for the related property
of Monderer and Sela: a player keeps the previous action if it is still a best response. With that
rule the players never choose the same action, and Remark 2 holds. This is not proved in Lean.

In the [example](../GameTheoryLib/Examples/Repeated/FictitiousPlay.lean) two fictitious plays have
the same first two rounds. If the players switch in every round, the beliefs converge to
the mixed equilibrium (`isFictitiousPlay`, `tendsto_beliefs`). If both choose the same action in
the third round, they agree forever, and the beliefs converge to a pure equilibrium
(`isFictitiousPlay_settle`, `tendsto_beliefs_settle`). The purpose of the remark stands: beliefs can
converge to a mixed equilibrium.

## Author follow-up

No correspondence is recorded.

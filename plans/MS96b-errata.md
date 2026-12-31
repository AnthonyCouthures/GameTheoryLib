# MS96b · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](../GameTheoryLib/Papers/MondererShapley1996b.lean) of
Monderer and Shapley, *Fictitious Play Property for Games with Identical
Interests*, J. Econ. Theory 68(1), 258–265 (1996). “Proved” refers to the Lean
statement or counterexample. All eight pages of the journal edition were checked visually.

Lemma 1, Theorem A (together with its identical-interests extension on p. 263), and Remark 1
(Miyasawa's theorem for nondegenerate $2\times 2$ games) stand as stated and are proved in full.
The two conjectures of Remark 3 are not proved in the paper. We did not check later work on them.

| Finding | Journal | Status |
|---|---|---|
| [Belief index](#belief-index) | Definition before (1.2), p. 261 | Confirmed typo |
| [Second-order error](#second-order-error) | Eq. (1.6), p. 262 | Constant too small for three players, counterexample proved, conclusion stands |
| [Ties in the coordination game](#ties-in-the-coordination-game) | Remark 2, p. 264 | Missing rule for ties, counterexample and Footnote 6 fix both proved |
| [Utility transformations](#utility-transformations) | Remark 3, p. 264 | Claim that FPPS is invariant under increasing transformations is false, counterexample proved |
| [Other misprints](#other-misprints) | pp. 262–263 | Misprints |

## Belief index

The definition of the beliefs sums $y(t)$ over $s=1,\dots,t$. It must sum $y(s)$, as (1.2)
shows. In [Basic.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlay/Basic.lean),
`beliefs` is the average of the past actions. In
[Cesaro.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlay/Cesaro.lean),
`convergesInBeliefs_iff_cesaro` proves
Lemma 1 directly in the $\varepsilon$-equilibrium / eq. (1.1) formulation.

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
Lean proof uses $4Bn^2$ (`IsWeightedPotential.eventually_isApproxNashEquilibrium`), and
`HasIdenticalInterests.hasFictitiousPlayProperty` transfers the FPP across arbitrary mixed-strategy
best-response equivalence, covering all games with identical interests (p. 263).

## Ties in the coordination game

Two players earn one if they choose the same action. Remark 2 says that fictitious play
converges to the mixed equilibrium if the first actions differ. After two rounds the
beliefs are uniform and every action is a best response. The result depends on this choice,
and the source assumes no rule for ties in Remark 2. Footnote 6 (p. 264) gives the tie-breaking
rule of Monderer and Sela: a player never switches away from the previous action if it is still
a best response to current beliefs (`StaysOnBestResponse`).

Under Footnote 6's rule, every fictitious play of the coordination game starting from differing
actions is uniquely forced to follow the period-4 cycle `(b₀, !b₀), (!b₀, b₀), (!b₀, b₀), (b₀, !b₀), …`,
never coordinating, and its beliefs converge to `(1/2, 1/2)`. See `eq_stayPlay_of_staysOnBestResponse`
and `tendsto_beliefs_of_staysOnBestResponse` in
[FictitiousPlay.lean](../GameTheoryLib/Examples/Repeated/FictitiousPlay.lean).

Without a tie-breaking rule, two fictitious plays share the same first two rounds: switching every
round converges in beliefs to `(1/2, 1/2)` (`isFictitiousPlay`, `tendsto_beliefs`), while choosing
the same action at round 3 coordinates forever and converges to the pure equilibrium `(1, 1)`
(`isFictitiousPlay_settle`, `tendsto_beliefs_settle`).

## Utility transformations

Remark 3 states that the fictitious play property in strategies (FPPS, under Footnote 6's
tie-breaking rule) is invariant under all increasing transformations of the utility functions,
and moreover under opponent-dependent increasing transformations $v^i(y) = T_{y^{-i}}(u^i(y))$
(eq. (2.1)). Because fictitious play evaluates *expected* payoffs against mixed empirical
beliefs, nonlinear strictly increasing transformations change mixed indifference thresholds and
do not preserve FPPS.

In [FictitiousPlayTransform.lean](../GameTheoryLib/Examples/Repeated/FictitiousPlayTransform.lean),
the symmetric $2\times 2$ game with payoffs $(3,3),(0,1),(1,0),(2,2)$ has mixed indifference point
$(1/2,1/2)$; starting from `(true, false)` under Footnote 6's rule produces a period-4 cycle,
so it lacks FPPS (`not_hasFPPS_game`). Applying the single strictly increasing map
$T(x) = x + 7\max(x-2, 0)$ (`strictMono_transform`) to both players' payoffs changes $(3,3)$ to
$(10,10)$ and leaves the other payoffs unchanged; every fictitious play of the transformed game
settles at a pure Nash equilibrium by round 2, so the transformed game has FPPS
(`hasFPPS_transformed`).

The first game reaches a tie at beliefs $(1/2,1/2)$. So the example refutes the claim for all games, and says
nothing about generic games. The first conjecture of the remark is about generic games, but its
parenthesis on transformed games uses the claim.

The two-player improvement principle cited in Remark 3 and its consequence (no simultaneous
switches in a finite identical-payoff two-player game implies eventual constancy at a pure Nash
equilibrium) do hold and are proved in
[Switching.lean](../GameTheoryLib/Repeated/Learning/FictitiousPlayTwoPlayer/Switching.lean)
(`payoff₁_lt_of_switch`, `payoff₂_lt_of_switch`, `eventually_const_of_no_simultaneous_switch`).
The two conjectures at the end of Remark 3 are not formalized. Neither are the statement of Deschamps that
the FPP is not invariant, and footnote 7, that the principle holds for more players with joint beliefs.

## Other misprints

- In the proof of Lemma 1 on p. 262, one ball $B_\delta$ is printed without its set $K$.
- In the proof of Theorem A on p. 262, the belief process should start at $t=1$, not at $t=0$.
- On p. 263, $b_T=\sum_{t\ge T}a_t/t$, not $\sum_{t\ge T}a_tt$.

## Author follow-up

No correspondence is recorded.

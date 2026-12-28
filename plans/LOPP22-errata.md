# LOPP22 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](5G.md) of
Leonardos, Overman, Panageas and Piliouras, *Global Convergence of Multi-Agent
Policy Gradient in Markov Potential Games* (ICLR 2022). They separate
corrections, proof details and improvements. “Proved” refers to the Lean
statement or counterexample.

Numbers and pages follow [arXiv:2106.01969v4](https://arxiv.org/abs/2106.01969v4).
The ICLR version was not compared. The source writes $\gamma$ for the discount
factor $\beta$ of the library and $n$ for the number of players.

The main result stands with other constants: independent gradient play reaches
an $\varepsilon$-Nash policy after a number of rounds of order $1/\varepsilon^2$,
if the first state can be any state.
Theorem 3 of `[ZRL24]` is another correct version.

| Finding | arXiv v4 | Status |
|---|---|---|
| [Random first state](#random-first-state) | §2, p. 6 | Missing hypothesis: every state must be possible |
| [Deterministic Nash policies](#deterministic-nash-policies) | Theorem 3.1, p. 8 and proof, p. 25 | Proof detail supplied, conclusion stands |
| [Opposite states](#opposite-states) | Example 1, p. 8 | Missing hypothesis $\beta>0$, corrected example proved |
| [Stationary policies](#stationary-policies) | Definition 3 and Lemma 4.2, p. 12 | Two corrections, both proved to be needed |
| [Smoothness constant](#smoothness-constant) | Lemma 4.4, p. 14 and proof, pp. 33–37 | Extra factor $\beta$, counterexample for $\beta\le1/10$ and corrected bound proved |
| [Number of rounds](#number-of-rounds) | Theorem 4.5, p. 14 | Inherits these constants, corrected bound proved |
| [Smaller constants](#smaller-constants) | Lemma 4.4 and Theorem 4.5, p. 14 | Improvements, one of them not in Lean |

## Random first state

After Definition 1, the source says that Nash policies are the same if the first
state is random. This needs a law with a positive weight at every state. In
[OneMistake.lean](../GameTheoryLib/Examples/Repeated/OneMistake.lean) the first player
is wrong at one state $s_0$ and right everywhere else. If $s_0$ has weight zero,
no change of policy raises the average value, but this is not a Nash policy.
With positive weights, `isApproxStationary_zero_iff` in
[PolicyGradient.lean](../GameTheoryLib/Repeated/Stochastic/NPlayer/PolicyGradient.lean)
shows that the policies without a linearized gain are exactly the Nash policies.

## Deterministic Nash policies

The proof maximizes a single potential $\Phi$. Definition 2 gives one potential
$\Phi_s$ for each first state $s$, and their maximizers can differ. We add the
potentials over all first states and maximize over the finite set of
deterministic policies. If an action improved on a maximizer in one step at some
state, it would increase the sum. See `IsMarkovPotential.exists_deterministic_nash` in
[MarkovPotential.lean](../GameTheoryLib/Repeated/Stochastic/NPlayer/MarkovPotential.lean).

## Opposite states

The game of Example 1 has no Markov potential if $\beta>0$. For $\beta=0$ the next
state does not matter and there is one. The source does not exclude $\beta=0$. Both
cases are proved in [OpposingStates.lean](../GameTheoryLib/Examples/Repeated/OpposingStates.lean).
The payoffs of the example are 0 and 2, while the model bounds them by 1. Dividing
them by 2 changes nothing else.

## Stationary policies

Lemma 4.2 says that an $\varepsilon$-stationary policy is a
$\sqrt{|S|}D\varepsilon/(1-\beta)$-Nash policy. Two changes are needed.

- **The factor is $\sqrt{2|S|}$.** Definition 4 tests changes in the unit ball, but two
  policies of one player can be at the distance $\sqrt{2|S|}$.
- **$`D`$ must cover every first state.** Definition 3 compares the visits from a random
  first state with its law $\mu$. A Nash policy must be optimal from every first state, so
  $D$ must bound the visits from each of them. The value $D=1/\min\mu$ always works. If the gains are
  averaged over $\mu$ instead, the $D$ of the source is enough, and only the factor $\sqrt2$ is missing.

The corrected statement is `IsUnitBallStationary.isApproxNashPolicy` in
[PolicyGradient.lean](../GameTheoryLib/Repeated/Stochastic/NPlayer/PolicyGradient.lean).
In [OneMistake.lean](../GameTheoryLib/Examples/Repeated/OneMistake.lean) a player loses
exactly one, and Definition 3 gives $D=1$. With one state, every first state is covered,
and the factor $\sqrt{|S|}$ gives a bound below one (`not_isApproxNashPolicy`). With two equally
likely states, the factor $\sqrt{2|S|}$ and $D=1$ still give a bound below one
(`not_isApproxNashPolicy_corrected`). So neither change is enough alone.

## Smoothness constant

Lemma 4.4 has the constant $2n\beta\max_i|A_i|/(1-\beta)^3$. It tends to zero with $\beta$. But
for $\beta=0$ the potential of a game with two players is still not linear when both
change their policies.

The proof bounds the first term of (28), on p. 36, by $\sqrt{|A_i||A_j|}/(1-\beta)$. This term
has no factor $\beta$, so the final constant does not cover it for small $\beta$. In
[CoordinationPlay.lean](../GameTheoryLib/Examples/Repeated/CoordinationPlay.lean)
every valid constant is at least $1/(1-\beta)$ (`one_div_le_of_lower_bound`), and the constant of
the lemma is too small for $\beta\le1/10$ (`not_lower_bound`).

For payoffs in $[-R,R]$, the constant
$L=(1+\beta)R\sum_i|A_i|/(1-\beta)^3$ is correct
(`IsMarkovPotential.abs_sub_sub_sum_linearGain_le` in
[Smoothness.lean](../GameTheoryLib/Repeated/Stochastic/NPlayer/Smoothness.lean)).
The source is close to it. For payoffs in $[0,1]$, its bounds for the four terms of (28), on pp. 36 and 37,
add up to exactly $(1+\beta)\sqrt{|A_i||A_j|}/(1-\beta)^3$, if one reads $\sqrt{|A_i|}\sqrt{|A_j|}$ in the
second term.

## Number of rounds

Theorem 4.5 uses Lemmas 4.2 and 4.4, so its number of rounds and its step size change too.
With steps of size $1/L$, the number of rounds
$16|S|LCD^2/((1-\beta)^2\varepsilon^2)$ is enough. Here $C$ is the largest increase of the
potential between two policies. The source has the largest value of the
potential instead, which depends on an additive constant. See
`IsMarkovPotential.exists_isApproxNashPolicy_gradientPlay` in
[GradientPlay.lean](../GameTheoryLib/Repeated/Stochastic/NPlayer/GradientPlay.lean).

The proof on p. 14 also has two slips that cancel. For a step of length $d$, Lemma D.1 gives an increase of
$Ld^2/2$, but (9) has $d^2/(2L)$. Then Lemma D.2 is applied to $d$ instead of $Ld$. Without these slips, the
formula for the number of rounds in terms of $L$ is the same.

## Smaller constants

These are improvements and not corrections.

- **Proved.** $L$ has $\sum_i|A_i|$ in place of $n\max_i|A_i|$, as in Lemma 18 of `[ZRL24]`, and
  $1+\beta$ in place of the factor 2 of that lemma. The proof uses no derivatives.
- **Not in Lean.** $R$ can be half of the range of each player's payoffs. Adding a constant
  $c_i$ to all payoffs of player $i$ adds $c_i/(1-\beta)$ to all their values. This changes no policy
  gradient and no difference of potentials. For payoffs in $[0,1]$ this gives $R=1/2$, which
  halves $L$ and $C$, and divides the number of rounds by four.

## Author follow-up

No correspondence is recorded.

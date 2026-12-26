# CMOP11 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](CMOP11.md)
of Candogan, Menache, Ozdaglar and Parrilo, *Flows and Decompositions of Games:
Harmonic and Potential Games*. Only the pseudoinverse correction has a complete
Lean proof here. The other entries give mathematical checks and source comparisons.

Page numbers follow the printed pages of the [2011 journal article](https://www.jstor.org/stable/23012338)
and [arXiv:1005.2405v2](https://arxiv.org/abs/1005.2405v2). The equation and
theorem numbers differ between editions. NE means Nash equilibrium and CE
means correlated equilibrium.

| Finding | Journal | arXiv v2 | Status |
|---|---|---|---|
| [Player pseudoinverse](#player-pseudoinverse) | Lemma 4.4(i), pp. 484, 497 | Lemma 4.4(i), pp. 15, 42 | Correct identity proved in C1b |
| [Mixed-strategy support](#mixed-strategy-support) | Eq. (40), p. 492 | Eq. (44), p. 26 | Typo checked by example |
| [Two-player equilibria](#two-player-equilibria) | Table 3, p. 489 and §5.2.2, p. 491 | Table 3, p. 22 and §5.2.2, p. 24 | Missing qualifier in summaries |
| [Pareto optimality](#pareto-optimality) | Footnote 7, p. 488 gives a weaker claim | Theorem 5.9, pp. 32–33 | Counterexample to the preprint statement |
| [Pure equilibria](#pure-equilibria) | Proposition 5.1, p. 490 | Proposition 5.1, pp. 23–24 | Proof clarification for C2 |
| [Payoff ratio](#payoff-ratio) | Proof of Theorem B.2, p. 501 | Proof of Theorem 5.7, p. 29 | Checked and correct |

## Player pseudoinverse

Both versions of Lemma 4.4(i) give $D_m^\dagger=h_m^{-1}D_m^*$. The
Appendix A proofs conclude part (i) with $h_mD_m^*$. The reciprocal is lost
when taking the pseudoinverse of $\Delta_{0,m}=h_m\Pi_m$. For $h_m>0$ and
an orthogonal projection $\Pi_m$, one has $(h_m\Pi_m)^\dagger=h_m^{-1}\Pi_m$.
Since $\Pi_m$ projects onto $\operatorname{im}D_m^*$, this gives

$$
D_m^\dagger=(D_m^*D_m)^\dagger D_m^*
  =h_m^{-1}\Pi_m D_m^*=h_m^{-1}D_m^*.
$$

Only the proof needs correction. C1b proves the stated formula in
[`PayoffSpace.pinv_playerDiff`](../GameTheoryLib/NormalForm/Decomposition/Operators.lean)
and checks it in the [decomposition consumer](../tests/DecompositionConsumer.lean).

## Mixed-strategy support

In the first case of the general mixed NE condition, replace
$x^m(p^m)\geq 0$ by $x^m(p^m)>0$. Every probability is nonnegative.
For example, if a player's two actions always pay 1 and 0 respectively, the
player uses only the first at equilibrium. The unused action earns strictly
less. The second case, for probability zero, already allows this.

C2 should keep the stronger conclusion of Corollary 5.2 in both editions.
At a mixed NE of a harmonic game, indifference extends to **all** pure actions.

## Two-player equilibria

Table 3 and the opening of §5.2.2 omit **generically**. In two-player
harmonic games, the CE and mixed NE distributions coincide generically.
With equal action counts, the uniform profile is generically the unique CE
and hence the unique mixed NE.
The precise results already include this qualification in
Theorem B.2 and Corollary B.1 (journal, pp. 501–502) and Theorem 5.7 and
Corollary 5.3 (arXiv, pp. 29–30).

Consider the harmonic $2\times 2$ game with all payoffs zero. Every joint
distribution is a CE. Putting probability $1/2$ on each diagonal outcome
gives uniform marginals, whose product puts $1/4$ on each of the four
outcomes. The diagonal distribution therefore cannot come from independent
mixed strategies. Every mixed profile is also a Nash equilibrium, so the
uniform profile is far from unique.

For C2, prove the conclusions under $\operatorname{rank} A=h_2-1$ for
the normalized row payoff matrix with $h_1\geq h_2\geq 1$, then establish
that this rank is generic.

## Pareto optimality

**Preprint only.** Theorem 5.9 needs a pure NE in the original game.
With this hypothesis, a nonstrategic change of payoffs can make the set of
pure NE coincide with the set of Pareto-optimal profiles. The proof uses
an equilibrium as the dominating profile for every nonequilibrium.

Matching pennies has no pure NE. Changing only the nonstrategic component
preserves every unilateral payoff difference, so the new game still has
none. Yet every finite game with a nonempty profile set has a Pareto-optimal
profile, for example a maximizer of the sum of payoffs. The two sets
therefore cannot coincide in this example.

In C3, treat the journal's footnote 7 separately. Making every pure NE
Pareto optimal requires only inclusion, which holds vacuously if there are
no pure NE. The [equilibrium invariance lemma](../GameTheoryLib/NormalForm/Decomposition/Harmonic.lean)
and [matching pennies example](../GameTheoryLib/Examples/NormalForm/MatchingPennies.lean)
are available in Lean. The corrected Pareto theorem remains to be proved.

## Pure equilibria

The proof needs to show that for **each** profile $p$, the subspace of
harmonic games in which $p$ is a pure NE is proper. The step from one
fixed profile being an equilibrium of every harmonic game to the same
claim for every profile uses symmetry. Relabel each player's actions to
send $p$ to the desired profile. Relabeling preserves harmonicity.

C2 can instead fix $p$ first and construct a harmonic game with a profitable
deviation at $p$. Require at least two players with at least two actions each.
If only one player can change actions, the harmonicity test forces that
player's payoff to be constant, so every profile is a pure NE.

## Payoff ratio

**Closed after visual inspection.** An earlier plan flagged the ratio on
journal p. 501. Both editions correctly print $A=-(h_2/h_1)B$. This follows
from $h_1 A+h_2 B=0$ for normalized harmonic games (journal Theorem 5.6,
arXiv Theorem 5.5). The reciprocal appears when solving for $B$.
No correction to the paper is needed.

## Author follow-up

No correspondence is recorded. If contacting the authors, separate the
journal corrections from the preprint-only issue and include the relevant
page, proposed wording and short check above. Record the date, edition,
finding and any response or published correction here.

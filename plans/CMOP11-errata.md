# CMOP11 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](CMOP11.md)
of Candogan, Menache, Ozdaglar and Parrilo, *Flows and Decompositions of Games:
Harmonic and Potential Games*. The entries separate confirmed corrections,
proof details and statements checked as printed. The Pareto companion belongs to C3.

Page numbers follow the printed pages of the [2011 journal article](https://www.jstor.org/stable/23012338)
and [arXiv:1005.2405v2](https://arxiv.org/abs/1005.2405v2). The equation and
theorem numbers differ between editions. NE means Nash equilibrium and CE
means correlated equilibrium.

| Finding | Journal | arXiv v2 | Status |
|---|---|---|---|
| [Player pseudoinverse](#player-pseudoinverse) | Lemma 4.4(i), pp. 484, 497 | Lemma 4.4(i), pp. 15, 42 | Correct identity proved in C1b |
| [Mixed-strategy support](#mixed-strategy-support) | Eq. (40), p. 492 | Eq. (44), p. 26 | Confirmed typo, corrected statement proved |
| [Two-player equilibria](#two-player-equilibria) | Table 3, p. 489, §5.2.2, p. 491 and Appendix B opening, p. 500 | Table 3, p. 22 and §5.2.2, p. 24 | Missing qualifier in summaries, generic theorems proved |
| [Rectangular example](#rectangular-example) | Example B.1, pp. 500–501 | Example 5.1, pp. 28–29 | Confirmed zero-game exception and normalization qualification |
| [Rank and dimension arguments](#rank-and-dimension-arguments) | Lemma B.1 and Theorem B.3, pp. 501–502 | Lemma 5.3 and Theorem 5.8, pp. 30–31 | Proof details supplied, conclusions stand |
| [Pareto optimality](#pareto-optimality) | Footnote 7, p. 488 gives a weaker claim | Theorem 5.9, pp. 32–33 | Counterexample to the preprint statement |
| [Pure equilibria](#pure-equilibria) | Proposition 5.1, p. 490 | Proposition 5.1, pp. 23–24 | Two active players suffice, properness proved at each profile |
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

The [positive-support theorem](../GameTheoryLib/NormalForm/MixedStrategy.lean)
`IsNashEquilibrium.expectedPayoff_eq_of_pos` proves the corrected general implication.
The [harmonic result](../GameTheoryLib/NormalForm/Decomposition/Harmonic.lean)
`isNashEquilibrium_mixedExtension_iff_of_mem_harmonic` proves Corollary 5.2
for **all** pure actions, including unused ones.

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
uniform profile is far from unique. The [diagonal counterexample](../GameTheoryLib/Examples/NormalForm/CMOP11.lean)
is formalized as `zeroGame_nonproduct`.

C2 proves the [deterministic statements](../GameTheoryLib/NormalForm/Decomposition/BimatrixCE.lean)
under $\operatorname{rank} A=h_2-1$ for the centered row payoff matrix, and
the [almost-everywhere statements](../GameTheoryLib/NormalForm/Decomposition/GenericRank.lean)
for $h_1\geq h_2\geq 1$. The opening paragraph of Appendix B on p. 500
also needs the genericity qualifier.

## Rectangular example

**Confirmed qualifications.** The page images of journal pp. 500–501 and
preprint pp. 28–29 agree, including all signs in Tables B.1 and 4.
Panel (c) spans the **normalized** games. A general harmonic game has the
same incentives as one in this family, but can also contain a nonstrategic
summand. For example, adding 1 to the row player's payoff at every outcome
changes the column sums, which are always zero in panel (c).

The displayed family of mixed equilibria works for every $\alpha,\beta$.
Read as a complete description, it omits equilibria at $\alpha=\beta=0$.
The column player's indifference conditions include
$\alpha(p_x-p_y)=\beta(p_x-p_y)=0$. These force uniform row play exactly
when at least one parameter is nonzero. At the origin every pair is an
equilibrium, including a pure pair. The continuum conclusion survives.
See [`tableB_mixed_iff`, `tableB_zero_all_mixed` and `rectangular_continuum`](../GameTheoryLib/Examples/NormalForm/CMOP11.lean).

## Rank and dimension arguments

**Proof details.** Spanning alone does not establish generic rank. For a
fixed matching of columns to rows, omit one matched pair. The resulting
square minor can be the identity. Along this direction its determinant
has finitely many roots on every line. The [Fubini argument](../GameTheoryLib/MathlibExtras/GenericMatrix.lean)
gives Haar nullity of the singular set, including when nonstrategic parameters vary.

In Theorem B.3 the dimension count uses the existence of a strictly
positive solution. The uniform CE supplies this point. Also, the product
map is nonlinear, so a comparison of affine dimensions in the two different
coordinate systems alone would be insufficient. The [Lean proof](../GameTheoryLib/NormalForm/Decomposition/HarmonicCE.lean)
finds a nonzero feasible direction with zero marginals. A small move along
it changes the law while keeping the unique product of its marginals fixed.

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

The [properness proof](../GameTheoryLib/NormalForm/Decomposition/Harmonic.lean)
fixes $p$ first and constructs a weighted checkerboard with a nonzero
deviation difference at $p$. The argument needs at least two players with
at least two actions each. Section 2.1 (journal p. 477) only specifies finite
action sets. The missing qualification matters if singleton sets are allowed.
If only one player can change actions, the harmonicity test forces that
player's payoff to be constant, so every profile is a pure NE. C2 proves
both the open dense complement and the [Haar-null exception](../GameTheoryLib/NormalForm/Decomposition/HarmonicCE.lean).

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

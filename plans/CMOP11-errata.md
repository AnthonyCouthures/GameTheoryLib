# CMOP11 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](CMOP11.md)
of Candogan, Menache, Ozdaglar and Parrilo, *Flows and Decompositions of Games:
Harmonic and Potential Games*. The entries separate confirmed corrections,
proof details and statements checked as printed. “Proved” refers to the Lean
statement or counterexample. Page readings were checked visually against
both local PDFs.

Page numbers follow the printed pages of the [2011 journal article](https://www.jstor.org/stable/23012338)
and [arXiv:1005.2405v2](https://arxiv.org/abs/1005.2405v2). The equation and
theorem numbers differ between editions. NE means Nash equilibrium and CE
means correlated equilibrium.

| Finding | Journal | arXiv v2 | Status |
|---|---|---|---|
| [Road sharing](#road-sharing) | Fig. 1, p. 475 and §3, pp. 480–481 | Fig. 1, pp. 1–2 and §3, pp. 9–11 | Figure verified, prose needs a zero-divergence condition |
| [Battle of the Sexes](#battle-of-the-sexes) | Example 2.1, Fig. 2, p. 479 | Examples 2.1–2.2, Table 1 and Fig. 2, pp. 6–7 | Payoffs verified, graph product terminology clarified |
| [Player pseudoinverse](#player-pseudoinverse) | Lemma 4.4(i), pp. 484, 497 | Lemma 4.4(i), pp. 15, 42 | Correct identity proved in C1b |
| [Mixed-strategy support](#mixed-strategy-support) | Eq. (40), p. 492 | Eq. (44), p. 26 | Confirmed typo, corrected statement proved |
| [Two-player equilibria](#two-player-equilibria) | Table 3, p. 489, §5.2.2, pp. 491, 493 and Appendix B opening, p. 500 | Table 3, p. 22 and §5.2.2, p. 24 | Missing qualifier in summaries, generic theorems proved |
| [Rectangular example](#rectangular-example) | Example B.1, pp. 500–501 | Example 5.1, pp. 28–29 | Confirmed zero-game exception and normalization qualification |
| [Rank and dimension arguments](#rank-and-dimension-arguments) | Lemma B.1 and Theorem B.3, pp. 501–502 | Lemma 5.3 and Theorem 5.8, pp. 30–31 | Proof details supplied, conclusions stand |
| [Projected payoff index](#projected-payoff-index) | Eq. (43), p. 493 | Eq. (47), p. 28 | Confirmed journal typo, corrected test proved |
| [Bimatrix dimensions](#bimatrix-dimensions) | Tables 4–6, pp. 493–494 and Appendix A, p. 499 | Tables 5–7, pp. 34–35 and Appendix, pp. 43–44 | Confirmed cross-reference error, dimensions proved for positive counts |
| [Zero-sum qualification](#zero-sum-qualification) | Footnote 8, p. 493 and §7, p. 496 | §5.4, p. 34 and §7, p. 37 | Journal summary omits qualifications, equal-count result proved |
| [Orthogonality](#orthogonality) | Theorem 6.1 proof, p. 495 | Theorem 6.1 proof, p. 35 | Confirmed subscript typo, orthogonality proved |
| [Comparable profiles](#comparable-profiles) | §2.2, p. 478 gives the definition | §2.2, p. 6 and proofs of Lemma 5.4 and Theorem 5.9, p. 32 | Endpoint case omitted, corrected proof verified |
| [Pareto optimality](#pareto-optimality) | Footnote 7, p. 488 gives a weaker claim | Lemma 5.4 and Theorem 5.9, pp. 31–33 | Missing hypothesis confirmed, corrected equivalence proved |
| [Pure equilibria](#pure-equilibria) | Proposition 5.1, p. 490 | Proposition 5.1, pp. 23–24 | Two active players suffice, properness proved at each profile |
| [Payoff ratio](#payoff-ratio) | Proof of Theorem B.2, p. 501 | Proof of Theorem 5.7, p. 29 | Checked and correct |

## Road sharing

The paragraph immediately before Theorem 3.1 in both editions calls
locally consistent but globally inconsistent flows harmonic. Read literally
this would include every curl-free flow outside the gradient space. Such
a flow has a **nonzero harmonic component** and can also have a nonzero
gradient component. Harmonicity itself requires zero divergence as well
as zero curl, as in the actual decomposition (18), preprint (17). The
zero flow belongs to both subspaces. Theorem 3.1 stands.

Example 1.1 supplies a counterexample to the literal reading. Reading the
tuples in Figure 1 in order $(s,d_1,d_2)$, let $x,y,z$ be $+1$ for agreement
and $-1$ otherwise, for pairs $(s,d_1),(s,d_2),(d_1,d_2)$ respectively.
The three gains from switching roads are $(2(x+y),z,-z)$. The potential
$-[s=d_1]-[s=d_2]$ gives gains $(x+y,x,y)$. Subtracting these leaves
$(x+y,z-x,-z-y)$, whose entries sum to zero. This last flow has weight
two along $000→100→110→111→011→001→000$, with opposite weights in
reverse and zero elsewhere.

The cube has no triangles, so the original flow is curl-free. Its
circulation along that cycle is 12, whereas every gradient telescopes to
zero. At $000$ the outgoing gains are $(4,1,-1)$, giving incoming
divergence $-4$. The whole flow is therefore neither a gradient nor
harmonic. See `roadSharing_flows`, `roadSharing_mixed_flow` and the
`curl_comp_payoffDiff` check in [the example suite](../tests/Examples/NormalFormConsumer.lean).

Our triangle inner product counts each triangle once. The ordered sums
in (8), preprint (7), omit the factor $1/6$. Scaling by a positive constant
rescales the curl adjoint and preserves its image, the curl kernel and
the orthogonal splitting. This is a convention, with no change to the result.

## Battle of the Sexes

The journal combines the preprint's two examples. Its Figure 2 uses
Table 1(b), which adds one to the row player's payoff in column $O$
of Table 1(a). In row-major order the payoffs are $(4,2),(0,0),(1,0),(2,3)$.
Both improving moves from $OF$ gain two and both from $FO$ gain three.
The sinks are exactly $OO$ and $FF$. See `battle_flows` and `battle_nash_iff`
in [the examples](../GameTheoryLib/Examples/NormalForm/CMOP11.lean).

Both texts use “direct product” for the game graph. The displayed square
agrees with unilateral deviations, which give the **Cartesian product**
of two copies of $K_2$. Under the graph-theoretic direct (tensor) product
convention both coordinates would change, leaving only the two diagonals.
The figure and its payoffs need no correction.

## Player pseudoinverse

Both versions of Lemma 4.4(i) give $`D_m^\dagger=h_m^{-1}D_m^*`$. The
Appendix A proofs conclude part (i) with $`h_mD_m^*`$. The reciprocal is lost
when taking the pseudoinverse of $\Delta_{0,m}=h_m\Pi_m$. For $h_m>0$ and
an orthogonal projection $\Pi_m$, one has $(h_m\Pi_m)^\dagger=h_m^{-1}\Pi_m$.
Since $\Pi_m$ projects onto $`\mathrm{im}\,D_m^*`$, this gives

```math
D_m^\dagger=(D_m^*D_m)^\dagger D_m^*
=h_m^{-1}\Pi_m D_m^*=h_m^{-1}D_m^*.
```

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

Table 3, the opening of §5.2.2 and the journal paragraph immediately
above §5.3 (p. 493) omit **generically**. In two-player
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
under $`\mathrm{rank}\,A=h_2-1`$ for the centered row payoff matrix, and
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

## Projected payoff index

**Confirmed journal typo.** The first half of (43) sums over $m$ but
prints $h_m\Pi_k u^k$. Use $\sum_m h_m\Pi_m u^m=0$ as in preprint
(47). Only the separate normalization condition uses the free index
$k$. The preceding line sums $\Delta_{0,m}u^m$ and
$\Delta_{0,m}=h_m\Pi_m$. The printed sum would force each centered
payoff to vanish when the weights are positive. A nonzero normalized
matching pennies game already rules that out.

The [operator formulas](../GameTheoryLib/NormalForm/Decomposition/Operators.lean)
`divergence_payoffDiff_eq_sum` and `playerLaplacian_eq_smul_projection`
give the corrected sum, checked explicitly in the
[decomposition consumer](../tests/DecompositionConsumer.lean).
The [normalized harmonic test](../GameTheoryLib/NormalForm/Decomposition/Subspaces.lean)
`mem_normalizedHarmonicSubspace_iff_sum_eq_zero` proves the stated theorem.

## Bimatrix dimensions

**Confirmed cross-reference error.** The opening of the proof of journal
Theorem 5.7 (p. 499) and preprint Theorem 5.10 (p. 43) cites Proposition 5.1
for the last column. That proposition concerns generic absence of pure
equilibria. Use Proposition **4.1** (journal p. 487, preprint p. 19)
with Theorem 4.1. The normalized potential, normalized harmonic and
nonstrategic dimensions are $h^2-1$, $(h-1)^2$ and $2h$.
Both proofs also switch from $h$ to an undefined $n$ in the index
range following $A_{ij}=(a_j-b_i)/2$. The range is $1\leq i,j\leq h$.

**Domain qualification.** Both editions specify finite strategy sets.
The table presupposes $h\geq 1$, as is customary for games. If empty
sets were allowed the ambient space for $h=0$ would have dimension
zero, even though the harmonic/identical-interest cell prints one.
The [dimension proofs](../GameTheoryLib/NormalForm/Decomposition/ZeroSum.lean)
use inhabited action sets where needed. The [consumer](../tests/DecompositionConsumer.lean)
checks all nine entries, including the $h=1$ boundary. For the zero-sum
potential cell, the sum of the potential and zero-sum spaces is the whole
space since every identical-interest game is potential. The dimension
formula for that sum gives $2h-1$ without a parameter count.

**Checked, no mathematical correction.** The last line of the proof
of Lemma 5.3 (preprint Lemma 5.5) tests $(u+v,u-v)=(0,0)$.
The literal sum has second entry $v-u$, whose vanishing is equivalent.
The two versions agree on all entries and signs in journal Tables 5–6
and preprint Tables 6–7. The [worked examples](../GameTheoryLib/Examples/NormalForm/CMOP11.lean)
use the first action as the first row or column.

## Zero-sum qualification

**Confirmed overstatement in the journal.** The parenthesis on p. 496
describes two-player harmonic games as zero-sum. The sufficient conditions
on p. 493 are normalization and equal action counts. The preprint's
corresponding discussion on p. 37 specifies equal counts and omits the
parenthesis. This note concerns only the zero-sum assertion.

The [Lean inclusion](../GameTheoryLib/NormalForm/Decomposition/ZeroSum.lean)
`normalizedHarmonicSubspace_le_zeroSum` works for any number of players
with equal counts. With unequal counts the sum is weighted. For example,
the normalized harmonic game [`tableB 1 0`](../GameTheoryLib/Examples/NormalForm/CMOP11.lean)
has payoffs $(3,-2)$ at its first profile, with $2\cdot3+3\cdot(-2)=0$
but $3-2=1$. The [consumer](../tests/Examples/NormalFormConsumer.lean) checks both
normalized harmonic membership and failure of the zero-sum test.
Even for equal counts, adding a common positive constant
to the zero game preserves harmonicity and breaks zero-sumness.

## Orthogonality

**Confirmed in both proofs.** In the second paragraph of the proof of
Theorem 6.1 the two vectors in $(\ker D_m)^\perp$ must be $u_P^m$ and
$u_H^m$. Both versions print $u_N^m$ for the second vector, immediately
after placing it in $\ker D_m$. The following projection identities use
the correct pair. Only a zero vector can lie in both spaces.

The [Hodge family](../GameTheoryLib/NormalForm/Decomposition/Hodge.lean)
`orthogonalFamily_hodgeSubspace` proves Theorem 6.1 as stated. The
[projection proofs](../GameTheoryLib/NormalForm/Decomposition/NearPotential.lean)
show that the discarded component is orthogonal to the entire target
space. In Theorem 6.3 the maximum assumes at least one player.
The individual bounds require no such assumption. Lemma 2.1 and the
constants in Theorems 6.2–6.3 agree across the two editions.

## Comparable profiles

**Confirmed proof gap in the preprint.** In §2.2, two $m$-comparable
profiles differ in player $m$'s action. The edge sets for distinct
players are disjoint, so they exclude self-comparisons. On p. 32
both proofs infer that if $p$ and $q$ are $m$-comparable and $r$
is $m$-comparable with $p$, then $r$ is also $m$-comparable with $q$.
Take $r=q$. In Table 6, $p=(1,0)$ and $q=(0,0)$ (zero-based indices)
differ only in the row action, and $q$ itself is an equilibrium.
The [example consumer](../tests/Examples/NormalFormConsumer.lean) checks this
witness using `IsUnilateralEdge.irrefl`.

The correct inference is $r^{-m}=q^{-m}$. In (54) and the subsequent
shift, use a single condition that some equilibrium has the same
opponents' actions, allowing the profile itself. Comparable equilibria
give the same payoff to player $m$, so the cases agree. The
[Lean proof](../GameTheoryLib/NormalForm/Decomposition/Efficiency.lean)
`payoffDiff_negativeRegret` verifies invariance directly using
`Function.update_idem`, including this endpoint. Lemma 5.4 stands.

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

**Formally verified.** In the [efficiency module](../GameTheoryLib/NormalForm/Decomposition/Efficiency.lean)
C3 uses $v_i(p)=u_i(p)-\max_a u_i(a,p_{-i})$. The maximum depends
only on the opponents. Thus `negativeRegret_components` and
`negativeRegret_eq_zero_iff` give both parts of Lemma 5.4.
All shifted payoffs are nonpositive and they vanish simultaneously
exactly at a pure NE. Every pure NE is therefore Pareto optimal,
as in footnote 7, even if the inclusion is vacuous.
When one exists it dominates every nonequilibrium.

The [finite existence theorem](../GameTheoryLib/NormalForm/Pareto.lean)
gives the reverse implication in `exists_pareto_iff_nash_iff`.
The [matching pennies counterexample](../GameTheoryLib/Examples/NormalForm/CMOP11.lean)
`matchingPennies_no_pareto_alignment` rules out every shift preserving
unilateral differences. The journal's inclusion needs no correction.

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

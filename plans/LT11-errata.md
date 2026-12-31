# LT11 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](2K.md) of Lasaulce and Tembine, *Game Theory
and Learning for Wireless Networks: Fundamentals and Applications* (Academic Press, 2011). “Proved” refers to the
Lean statement or counterexample. Numbers follow the printed book. They were checked in the text of its PDF,
for the passages that the note and the Lean files cite. The papers of Yates (1995) and Topkis (1979), to which the book
refers for the proofs, were not read.

The definitions and the uniqueness results that the library uses stand. Three statements on existence or on the form
of the equilibrium need more assumptions.

| Finding | Book | Status |
|---|---|---|
| [Existence for standard best responses](#existence-for-standard-best-responses) | Theorem 74, §2.3.2 | Assumption missing, counterexample and repair proved |
| [Submodular games](#submodular-games) | Theorem 59, §2.2.4 | False for three players, counterexample and two-player case proved |
| [Limited powers](#limited-powers) | §7.3.2, after equation (7.5) | False in general, counterexample and repair proved |

## Existence for standard best responses

Theorem 74 says that a game with standard best responses has a unique pure equilibrium, and the text before it says that
a standard function has a unique fixed point. There is at most one (`IsStandard.eq_of_isFixedPt`), but there can be none.
The map $x\mapsto2x+1$ is standard and has no nonnegative fixed point.

**Repair.** A fixed point exists if and only if $g(y)\le y$ for some $y$ (`IsStandard.exists_isFixedPt_iff`). This always
holds if the actions are bounded (`existsUnique_isNashEquilibrium_of_isStandard`), as in Chapter 7.
For the unbounded power control game with $K$ users it means $`(K-1)\beta^*<1`$
(`PowerControl.exists_isNashEquilibrium_iff`), which is the condition for equation (7.5) to give positive powers.

## Submodular games

Definition 57 calls a game S-modular if it is supermodular or submodular, and Theorem 59 claims a pure
equilibrium for both. The supermodular case holds.

**Counterexample.** Let three players in a cycle choose $`a_i\in\{0,1\}`$, and let player $i$ get one if
$a_i\ne a_{i+1}$ and zero otherwise. If $a_{i+1}$ rises from zero to one, then the gain from $a_i=1$ over $a_i=0$ falls from one to
minus one. So the game is submodular. At an equilibrium all three neighbors would differ, which two values do not
allow. This is proved in [CyclicSubmodular.lean](../GameTheoryLib/Examples/NormalForm/CyclicSubmodular.lean)
(`decreasing_differences` and `not_exists_isNashEquilibrium`).

**Repair.** With two players a pure equilibrium exists (`TwoPlayerGame.exists_isNashEquilibrium_of_submodular`).

## Limited powers

Equation (7.5) gives the equilibrium powers if no user reaches its limit. The text then says that otherwise each power has
to be replaced by the minimum of this power and the limit.

**Counterexample.** Take two users with gains and noise equal to one and $`\beta^*=1/2`$. Without limits both powers are
$1$. If the first user is limited to $1/2$ and the second to $2$, then the second user faces less interference and
lowers its power to $3/4$, not $1$ (`PowerControl.isNashEquilibrium_limited_iff`).

**Repair.** There is exactly one equilibrium. It is the fixed point of the best responses cut off at the limits, and
iterating them converges to it (`PowerControl.existsUnique_isNashEquilibrium_boundedGame`).

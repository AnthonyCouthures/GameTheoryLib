# Sha71 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](8.md#8d-convex-games) of
Shapley, *Cores of Convex Games*, International Journal of Game Theory 1, 11–26
(1971). “Proved” refers to the Lean statement or counterexample. Numbers and
pages follow the RAND report P-4620 (April 1971) and were checked visually.
These notes are about that report only. The published version was not compared,
and the point below may be corrected there.

The theorems on the core stand. The library proves Theorems 4, 5, 7 and 8, and Theorem 2 for two nested
coalitions of a convex game. Theorem 5 is `isConvex_iff_core_regular` in
[Convex.lean](../GameTheoryLib/Coalitional/Convex.lean), for payoffs in any linearly ordered group.
Theorems 1, 3 and 6 are not in Lean, and Table 1 was not checked.

| Finding | RAND P-4620 | Status |
|---|---|---|
| [Strictly convex measure games](#strictly-convex-measure-games) | §2.2, pp. 6–7 | Missing hypothesis: every player has a positive weight, counterexample proved |

## Strictly convex measure games

A game is strictly convex if $v(S)+v(T)<v(S\cup T)+v(S\cap T)$ whenever neither coalition contains the
other. Section 2.2 takes $v(S)=f(\mu(S))$ for a nonnegative measure $\mu$ and a function $f$ with
$f(0)=0$. It says that $v$ is convex if $f$ is, and strictly convex if $f$ is.

The second claim needs $`\mu(\{i\})>0`$ for every player. If $`\mu(\{i\})=0`$ and $j\neq i$, then
$`v(\{i\})+v(\{j\})=v(\{i,j\})+v(\emptyset)`$ for every $f$, although neither coalition contains the
other. For $f(x)=x^2$ this is `worth_add_worth_eq` in
[SquareGame.lean](../GameTheoryLib/Examples/Coalitional/SquareGame.lean). With positive weights the
inequality is strict (`worth_add_worth_lt`). The game of Figure 2 has the weights 1, 2, 3 and 4, so
it is strictly convex as the source says.

## Author follow-up

No correspondence is recorded.

# GPL22 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](7.md#7e-computing-equilibria) of
Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game Viewpoint* (2022). Numbers and
pages follow arXiv:2106.03787v4. The published version was not compared.

The results that the library uses stand. The repair below was checked by hand and is not in Lean.

| Finding | arXiv v4 | Status |
|---|---|---|
| [Smoothness outside the domain](#smoothness-outside-the-domain) | Proof of Theorem 3, p. 9, step (c) | Gap, conclusion stands |

## Smoothness outside the domain

Theorem 3 bounds the exploitability of a policy by $\Delta+R\sqrt{2\beta\Delta}$. Here $\Delta$ is the
distance of $F$ from its maximum, $R$ is the diameter of the set $M$ of flows, and the gradient of $F$ is
$\beta$-Lipschitz. Step (c) uses Lemma 3.5 of Bubeck, *Convex Optimization: Algorithms and Complexity*
(2015). That lemma is for functions that are smooth on the whole space, and its proof uses a point that can
lie outside $M$. The theorem assumes the Lipschitz condition only for distributions.

The bound follows without the lemma. Let $g$ be the exploitability. Moving by the fraction $\gamma\in[0,1]$
toward a best reply gives $\Delta\ge\gamma g-\frac12\beta R^2\gamma^2$.

- If $g\le\beta R^2$, take $\gamma=g/(\beta R^2)$. Then $g\le R\sqrt{2\beta\Delta}$.
- Otherwise take $\gamma=1$. Then $\Delta>\frac12\beta R^2$ and
  $g\le\Delta+\frac12\beta R^2\le\Delta+R\sqrt{2\beta\Delta}$.

The Lean proof of the bound for the last round, `gain_le_of_last` in
[FrankWolfe.lean](../GameTheoryLib/MathlibExtras/FrankWolfe.lean), also moves toward a best reply and does not
need the lemma.

## Author follow-up

No correspondence is recorded.

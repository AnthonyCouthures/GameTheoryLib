# MZ19 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](5F.md) of Mertikopoulos & Zhou,
*Learning in Games with Continuous Action Sets and Unknown Payoff Functions*, Mathematical Programming
173, 465–507 (2019). “Proved” refers to the Lean statement or counterexample. Numbers and pages follow
arXiv:1608.07310v2. The journal version was not compared, and this point may be corrected there.

The convergence theorems that the library uses stand, and Lean does not need the condition below.

| Finding | arXiv v2 | Status |
|---|---|---|
| [Projections and the condition (H3)](#projections-and-the-condition-h3) | §4, p. 16 | False on a disc, counterexample proved |

## Projections and the condition (H3)

The Fenchel coupling $F(p,y)$ bounds the squared distance between $p$ and the point $Q(y)$ that is played at
the score $y$. Condition (H3) is a converse: if $Q(y_n)\to p$, then $F(p,y_n)\to0$. The paper says that
Example 3.1, projections to compact convex sets, satisfies it.

This is false on the unit disc. Let $p=(1,0)$, and let $q_n\ne p$ be points on the circle that converge to
$p$. For $c\ge1$, the projection of $cq_n$ is $q_n$, and $`F(p,cq_n)=c\,(1-\langle q_n,p\rangle)`$. So if
$c_n$ grows fast enough, the points converge to $p$ but the coupling does not tend to 0. This is
`exists_tendsto_one_le_fenchelCoupling` in
[DiscProjection.lean](../GameTheoryLib/Examples/Repeated/DiscProjection.lean).

The paper assumes (H3) in Theorems 4.6 and 4.7. For exact gradients, the Lean version of Theorem 4.7
(`tendsto_infDist` in [Convergence.lean](../GameTheoryLib/Repeated/Learning/Convergence.lean)) does not assume
it. So the theorem also covers projections to sets with a curved boundary.

## Author follow-up

No correspondence is recorded.

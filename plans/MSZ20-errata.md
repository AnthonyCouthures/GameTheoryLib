# MSZ20 · Errata and proof notes

These are GameTheoryLib's working notes on Maschler, Solan & Zamir, *Game
Theory*, 2nd edition, Cambridge University Press (2020). “Proved” refers to the
Lean statement or counterexample. Numbers and pages follow the printed book.
Only §§14.1–14.6 were read with these notes in mind, for the
[Lean formalization of approachability](5B.md).

Blackwell's Theorem 14.14 stands. The library proves its case of convex targets, with
Theorem 14.24. Targets that are not convex are not in Lean.

| Finding | Printed book | Status |
|---|---|---|
| [Target inside a ball](#target-inside-a-ball) | Proof of Theorem 14.14, p. 589 | Missing step, repaired below, not in Lean |
| [Cross-references](#cross-references) | pp. 588 and 597 | Misprints |

## Target inside a ball

Let $M\ge1$ bound the norms of the payoffs. The proof of Theorem 14.14 assumes that the target $C$ lies in
the ball $B$ of radius $M$ around 0 and refers to Theorem 14.6: $C$ is approachable if and only if
$C\cap B$ is. But the strategy in the proof needs a B-set, and $C\cap B$ need not be one if $C$ is.

For example, let Player 1 choose between the payoffs $(-1,0)$ and $(0,1)$, whatever Player 2 does. Let
$M=1$, and let $C$ consist of $y=(-0.9,0.9)$, $z=(-0.2,-0.5)$ and the points $(t-1,t)$ with
$0.69\le t\le1$. The average payoffs are the points $x_t=(t-1,t)$ with $0\le t\le1$.

- For $t\le0.17$ the closest point of $C$ to $x_t$ is $y$, and the payoff $(0,1)$ lies on the far side of the
  hyperplane through $y$ in Definition 14.12, because
  $\langle y-x_t,(0,1)-y\rangle=0.18-t\ge0$.
- From $t=0.18$ on, the closest point is $x_{0.69}$ or $x_t$ itself, and again $(0,1)$ lies on the far side.
  The change of the closest point is at $t=0.1322/0.76<0.18$. So $C$ is a B-set.
- The norm of $y$ is larger than 1, so $C\cap B$ does not contain $y$. The closest point of $C\cap B$ to
  $x_0=(-1,0)$ is $z$. Both payoffs lie strictly on the near side of the hyperplane through $z$, because
  $\langle z-x_0,(0,1)-z\rangle=-0.59$ and $\langle z-x_0,(-1,0)-z\rangle=-0.89$. So $C\cap B$ is not a B-set.

The repair is to choose $M$ larger. Fix $c\in C$. If the payoffs have norm at most $M_0$, the points of $C$
closest to an average payoff have norm at most $2M_0+\lVert c\rVert$. With this value as $M$, or 1 if it
is smaller, the set $C\cap B$ has the
same closest points, so it is a B-set if $C$ is. Only the constant in Lemma 14.15 changes.

The Lean proof does not need this step. If every payoff is within $M$ of one point of a convex target,
the projections of the averages are within $M$ of this point too
(`Steers.integral_sq_infDist_le` in
[Steering.lean](../GameTheoryLib/Repeated/Approachability/Steering.lean)).

## Cross-references

On p. 588, the text after Remark 14.13 refers to Figure 4.7. This is Figure 14.7. On p. 597, the example
called 14.14 (Continued) continues Example 14.4.

## Author follow-up

No correspondence is recorded.

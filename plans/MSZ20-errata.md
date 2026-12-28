# MSZ20 · Errata and proof notes

These are GameTheoryLib's working notes on Maschler, Solan & Zamir, *Game
Theory*, 2nd edition, Cambridge University Press (2020). “Proved” refers to the
Lean statement or counterexample. Numbers and pages follow the printed book.
Only §§14.1–14.7 and the exercises that these notes and the Lean files cite were read with these notes in mind, for the
Lean formalizations of [approachability](5B.md) and of
[repeated games with incomplete information](5H.md).

Blackwell's Theorem 14.14 stands. The library proves it for every B-set, and Theorem 14.24 for convex
targets.

| Finding | Printed book | Status |
|---|---|---|
| [Target inside a ball](#target-inside-a-ball) | Proof of Theorem 14.14, p. 589 | Missing step, counterexample and repaired theorem proved |
| [Cross-references](#cross-references) | pp. 588, 597, 602 and 615–627 | Misprints |
| [Proposition 14.36](#proposition-1436) | p. 603 | Misprints, not in Lean |
| [Exercise 14.29 (d)](#exercise-1429-d) | p. 622 | False for $p\ne1/2$, counterexample proved, corrected set |
| [Exercise 14.33 (k)](#exercise-1433-k) | p. 627 | Misprint, corrected in Lean |
| [Exercise 14.33 (o)](#exercise-1433-o) | p. 627 | Holds up to every $\varepsilon>0$. Proved for a strategy that depends on $\varepsilon$ |

## Target inside a ball

Let $M\ge1$ bound the norms of the payoffs. The proof of Theorem 14.14 assumes that the target $C$ lies in
the ball $B$ of radius $M$ around 0 and refers to Theorem 14.6: $C$ is approachable if and only if
$C\cap B$ is. But the strategy in the proof needs a B-set, and $C\cap B$ need not be one if $C$ is.

Here a B-set is meant as in the printed Definition 14.12 (p. 587). Its condition is only about the points
$x\in F\setminus C$, where $F$ is the convex hull of the payoffs. This is enough for the proof, because all
average payoffs lie in $F$. One could also ask for the condition at every $x\notin C$. The example below is
not a B-set in that stronger sense: at $x=(-1,0)$ the closest point is $z$, and both payoffs lie on the
wrong side. So it only concerns the printed definition.

For example, let Player 1 choose between the payoffs $(-4,0)$ and $(0,4)$, whatever Player 2 does. Let
$M=4$, and let $C$ consist of $y=(-3,4)$, $z=(0,-1)$ and $m=(-1,3)$. The set $F$ consists of the points
$x_t=(t-4,t)$ with $0\le t\le4$.

- For $t\le1/2$ the point $y$ is a closest point of $C$ to $x_t$. The payoff $(0,4)$ lies on the far
  side of the hyperplane through $y$ in Definition 14.12, because
  $\langle y-x_t,(0,4)-y\rangle=3(1-t)>0$.
- For $t>1/2$ the closest point is $m$, which lies in $F$, between the two payoffs. So one of the payoffs
  lies on the far side, and $C$ is a B-set.
- The norm of $y$ is 5, so $C\cap B$ does not contain $y$. The closest point of $C\cap B$ to
  $x_0=(-4,0)$ is $z$. Both payoffs lie strictly on the near side of the hyperplane through $z$, because
  $\langle z-x_0,(0,4)-z\rangle=-5$ and $\langle z-x_0,(-4,0)-z\rangle=-17$. So $C\cap B$ is not a B-set.

The set $C\cap B$ is still approachable, because Player 1 can reach $m$ by mixing the two payoffs. So
it also shows that an approachable set need not be a B-set, as in Exercise 14.15 (p. 618). All of this is
proved in [TruncatedTarget.lean](../GameTheoryLib/Examples/Repeated/TruncatedTarget.lean).

One repair is to choose $M$ larger. Fix $c\in C$. If the payoffs have norm at most $M_0$, the points of $C$
closest to a point of $F$ have norm at most $2M_0+\lVert c\rVert$. With this value as $M$, or 1 if it
is smaller, the set $C\cap B$ has the same closest points, so it is a B-set if $C$ is. Only the constant
in Lemma 14.15 changes.

The Lean proof works without the ball. Fix $z\in C$, and let $M$ now bound the distances from $z$ to the
payoffs. The average payoffs are within $M$ of $z$, so their closest points in $C$ are within $M$ of them,
and every payoff is within $3M$ of these points. The proof of Lemma 14.15 then gives
$`\mathbb E\,d_t^2\le9M^2/t`$. This is `IsBSet.exists_forall_integral_sq_infDist_le` in
[BSet.lean](../GameTheoryLib/Repeated/Approachability/BSet.lean), and Theorem 14.14 is
`IsBSet.isApproachable`. The target need not be closed. For convex targets the constant is $4M^2$, because
the projection does not increase distances (`Steers.integral_sq_infDist_le` in
[Steering.lean](../GameTheoryLib/Repeated/Approachability/Steering.lean)).

## Cross-references

On p. 588, the text after Remark 14.13 refers to Figure 4.7. This is Figure 14.7. On p. 597, the example
called 14.14 (Continued) continues Example 14.4. On p. 602, the proof of Theorem 14.33 exchanges two
equations: (14.76) is the guarantee of Player 1 and gives the lower bound, and (14.77) is the
guarantee of Player 2 and gives the upper bound.

There are more such misprints.

- On p. 588, the conditions (a) and (b) of Definition 14.12 are the conditions 1 and 2.
- On p. 615, the general result of Aumann and Maschler is Exercise 14.33, not 14.31.
- In Exercise 14.5 (a) on p. 616, the set in the ball is approachable by the same player, not by the
  other one. Compare Theorem 14.6.
- In Exercise 14.12 on p. 617, the convex sets are $C_1$ and $C_2$, not $C_2$ and $C_2$.
- In Exercise 14.22 on p. 620, $H_2(q)$ should be $R_2(q)$.
- In Exercise 14.33 (f) on p. 627, Corollary 14.26 needs a compact set, but $M_z$ is unbounded. The version
  in Exercise 14.23, with an infimum, applies.

## Proposition 14.36

The proposition is about a Player 2 who ignores the past actions of Player 1. The sets of strategies are
therefore $\mathcal B_1$ and $`\mathcal B_2^*`$, and not $`\mathcal B_1^*`$ and $\mathcal B_2$. For the printed sets,
Proposition 14.35 gives the value $1/4$. In (14.82) and (14.83), the sum over $t$ is missing in the second
expectation.

## Exercise 14.29 (d)

The exercise asks to prove that Player 2 can approach the box $C$ with the corners $(0,0)$ and
$`((1-p)/2,\,p/2)`$. This holds only for $p=1/2$. Let Player 1 always play $T$ with probability
$x=(1/2+1-p)/2$. If Player 2 plays $L$ with probability $y$, the expected payoffs are $xy$ and
$(1-x)(1-y)$. If they were at most $(1-p)/2$ and $p/2$, then $(p-1/2)^2\le0$. For $p=1/4$ and $x=5/8$, they
need $y\le3/5$ and $y\ge2/3$.

The corner $`((1-p)^2,\,p^2)`$ works. It gives the tangent of $p(1-p)$, and Player 2 can approach the box
below it. Then (c) and (e) hold as printed, with the value $p(1-p)$. The corner in Exercise 14.31 is the
tangent for its own game, so this is an isolated slip.

[HiddenState.lean](../GameTheoryLib/Examples/Repeated/HiddenState.lean) proves the counterexample
(`not_isApproachable_of_subset_below`). For the corrected corner, it proves that every mixture has a
response among the vectors below the corner (`isResponsive_below`), so this larger set is approachable.

## Exercise 14.33 (k)

The right-hand side of (14.137) is $\langle\hat q,z\rangle$, and not $\langle q,z\rangle$. The Lean proof of
`isResponsive_costVector` in
[Uninformed.lean](../GameTheoryLib/Repeated/IncompleteInformation/Uninformed.lean) uses the normalized
weights $\hat q$.

## Exercise 14.33 (o)

The strategy that approaches $M_{z_0}$ guarantees $`(\mathrm{cav}\,w)(p)+\varepsilon`$ for every
$\varepsilon>0$, so it is optimal in the sense of Definition 14.28. It need not guarantee
$`(\mathrm{cav}\,w)(p)`$ itself, and in the game of §14.7 no strategy does. There, Player 1 can play
$[\tfrac12(T),\tfrac12(B)]$ until the last of $n$ stages, and then $T$ if $s=1$ and $B$ if $s=2$. This
yields $\tfrac14+\tfrac1{4n}$.

In Lean, `exists_forall_expectedCost_le` gives a strategy that depends on $\varepsilon$. It is not proved
there that one strategy works for every $\varepsilon$, or that no strategy guarantees
$`(\mathrm{cav}\,w)(p)`$.

## Author follow-up

No correspondence is recorded.

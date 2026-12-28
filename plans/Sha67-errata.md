# Sha67 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](8.md#8e-balanced-games) of
Shapley, *On Balanced Sets and Cores*, Naval Research Logistics Quarterly 14(4),
453–460 (1967). “Proved” refers to the Lean statement or counterexample.
Numbers and pages follow the RAND memorandum RM-4601-PR (June 1965) and were
checked visually. These notes are about that memorandum only. The published
version was not compared, and the points below may be corrected there.

Theorems 1 and 2 stand and are proved. Theorem 3, on superadditive games, stands
after the small repair below. It is not in Lean.

| Finding | RAND RM-4601-PR | Status |
|---|---|---|
| [Core vector for three players](#core-vector-for-three-players) | §3, p. 6 | Missing hypothesis $c\ge0$, proved |
| [Superadditivity](#superadditivity) | (3), p. 3 | Misprint |
| [Games that cannot be normalized](#games-that-cannot-be-normalized) | §3, p. 6 | Incomplete exception |
| [Two complementary coalitions](#two-complementary-coalitions) | Lemma 3, p. 13 | Missing case |
| [A disjoint pair](#a-disjoint-pair) | Proof of Lemma 3 (c), p. 14 | Misprint |

## Core vector for three players

Three players obtain 1 together and nothing alone. The pairs obtain $a$, $b$ and $c$. Section 3 shows
that $a+b+c\le2$ and $a,b,c\le1$ are necessary for a nonempty core. For the converse it gives the vector
$(1-c,\ \min(c,1-b),\ \max(0,b+c-1))$.

If $c<0$, the second player receives less than 0 and this vector is not in the core
(`notMem_core_of_neg`). For example, $a=b=0$ and $c=-1$ give $(2,-1,0)$. The conditions are still
sufficient: replace $c$ by $\max(c,0)$ in the vector (`core_nonempty_iff`, both in
[PairGame.lean](../GameTheoryLib/Examples/Coalitional/PairGame.lean)). The gap does not appear for
superadditive games, because they have $c\ge0$.

## Superadditivity

Inequality (3) asks for $v(S)+v(T)\le v(S\cup T)$ if $S\cap T\neq0$. It should say $S\cap T=0$, the empty
set. As printed, $S=T$ would give $v(S)\le0$ for every nonempty coalition.

## Games that cannot be normalized

Section 3 says that every superadditive game with three players, except $v\equiv0$, takes the form (4)
after adding an additive function and multiplying by a positive number. The exception should be all
additive games. An additive game stays additive under these operations, but (4) is not additive.

## Two complementary coalitions

Lemma 3 takes two disjoint coalitions $Q$ and $R$ of a minimal balanced set and replaces them by
$T=Q\cup R$. If $T=N$, this is not allowed, because balanced sets consist of proper subsets (§1). The set
is then $`\{Q,R\}`$. For two players, $`\{\{1\},\{2\}\}`$ is the only balanced set, so the smaller one that the
lemma promises does not exist.

In this case the inequality is $v(Q)+v(R)\le v(N)$, which is superadditivity itself. So Theorem 3 is not
affected.

## A disjoint pair

Part (c) of the proof compares the disjoint pairs $`\{S,T\}`$ of the new set with disjoint pairs of the old
one. The pair that corresponds to $`\{S,T\}`$ is printed as $`\{Q,T\}`$. It should be $`\{Q,S\}`$, because $T$
contains $Q$.

## Author follow-up

No correspondence is recorded.

# MS96 · Errata and proof notes

These are GameTheoryLib's working notes from the Lean formalizations ([2A](2A.md), [2E](2E.md),
[2G](2G.md)) of Monderer & Shapley, *Potential Games*, Games and Economic Behavior 14(1), 124–143
(1996). Numbers and pages follow the journal. Only §§1–4 and 6 were read with these notes in mind.

All results that the library uses stand. The points below are misprints.

| Finding | Journal | Correction |
|---|---|---|
| Proof of Lemma 2.7 | p. 130 | It uses (2.2), not (2.1). Two ordinal potentials need not differ by a constant. |
| Sum along a path | p. 130 | The sum in the definition of $I(\gamma,v)$ runs to the length $N$ of the path, not to $n$. |
| Lemma 4.4 | p. 134 | The payoffs are functions $u^i:Y\to R$ of all strategies, not only of $Y^i$. |
| Quasi-Cournot game | p. 135 | For the inverse demand $a-bQ$, the cross-derivative is $-b$, not $a$. |
| Potential of the Stag Hunt | p. 135 | The sum of the efforts runs to the number $n$ of players, not to $j$. |

## Author follow-up

No correspondence is recorded.

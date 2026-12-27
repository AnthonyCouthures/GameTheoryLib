# VN97 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](2F.md) of Voorneveld & Norde, *A
Characterization of Ordinal Potential Games*, Games and Economic Behavior 19(2), 235–242 (1997).
Numbers and pages follow the memorandum FEW 734 of October 1996. The journal version was not compared,
and this point may be corrected there.

Theorems 3.1 and 4.1 stand. Lean proves the first for potentials with values in some linear order, and the
second for values in any nontrivial dense linear order.

| Finding | Memorandum | Status |
|---|---|---|
| [Infinitely many players](#infinitely-many-players) | §4, p. 5 | Condition too weak, not in Lean |

## Infinitely many players

Section 4 gives two conditions for countably many profiles. The second one has countably many players, of
whom only finitely many have infinitely many strategies. But infinitely many players with two strategies
each already have uncountably many profiles. Only finitely many players may have more than one strategy, or
one has to assume that there are countably many profiles, as Theorem 4.1 does.

## Author follow-up

No correspondence is recorded.

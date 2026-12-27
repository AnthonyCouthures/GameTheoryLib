# CK05 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](2H.md) of two papers of
Christodoulou & Koutsoupias from 2005, *The Price of Anarchy of Finite Congestion Games* (`CK05a`)
and *On the Price of Anarchy and Stability of Correlated Equilibria of Linear Congestion Games*
(`CK05b`). Numbers and pages follow the authors' versions. The published versions were not compared, and
these points may be corrected there.

The theorems that the library uses stand and are proved.

| Finding | Authors' version | Status |
|---|---|---|
| [Order of two coefficients](#order-of-two-coefficients) | `CK05a` Lemma 1, p. 3, and `CK05b` Lemma 2, p. 7 | Misprint, corrected inequality proved |

## Order of two coefficients

Both lemmas are printed as $\alpha(\beta+1)\le\frac13\alpha^2+\frac53\beta^2$ for all natural numbers. For
$\alpha=1$ and $\beta=0$ this says $1\le\frac13$. The coefficients should be exchanged:
$\alpha(\beta+1)\le\frac53\alpha^2+\frac13\beta^2$. Both papers use this correct form.

Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), already mentions the misprint in
footnote 1. In Lean, the inequality is part of `HasAffineCosts.isSmooth` in
[AffineCongestion.lean](../GameTheoryLib/NormalForm/Potential/AffineCongestion.lean).

## Author follow-up

No correspondence is recorded.

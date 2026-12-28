# CMOP11 C3 implementation plan

I checked journal pp. 477–478, 488, 493–496 and 499 and arXiv v2
pp. 5–6, 31–36 and 43–44. Journal Tables 4–6 agree with preprint
Tables 5–7. See the [proof notes](CMOP11-errata.md) for qualifications.
Paths below are relative to `GameTheoryLib/`.

1. In `NormalForm/Potential/Approximate.lean`, bound each unilateral gain
   by the old tolerance plus twice that player's payoff error. Specialize
   to a common error. For mixed play, first average each payoff bound
   over the independent product, including after any mixed deviation.
   Only the player type needs a finite enumeration for this step.
2. In `NormalForm/Decomposition/NearPotential.lean`, use the existing
   orthogonal Hodge family for Theorem 6.1. Show that each discarded
   component is orthogonal to the full target subspace. Use Mathlib's
   star projections for the unique minimizers and apply the player formulas from
   `Operators.lean`. Bound a coordinate by retaining one term of
   the weighted norm squared. Apply Lemma 2.1 to arbitrary games and
   specialize in both directions to the potential projection. A maximum
   across players requires a nonempty player type.
3. Put the comparison in `NormalForm/Decomposition/ZeroSum.lean`,
   downstream of the bimatrix and dimension APIs. Use the existing
   identical-interest map and split payoffs into mean and half-difference.
   Use the dimension formula for a sum and intersection, the inclusion
   of identical interests in potential games, and the inclusion of
   normalized harmonic games in zero-sum games for equal counts. On
   nonempty action sets each nonstrategic intersection is a line of
   constant payoffs. Check all nine entries, including the singleton case.
4. In `NormalForm/Pareto.lean` use the pointwise order on payoff vectors
   for finite existence and prove the sum-maximizer criterion separately.
   In `NormalForm/Decomposition/Efficiency.lean` subtract the best own-action
   payoff at each opponents' profile. This single nonstrategic shift
   gives nonpositive payoffs with simultaneous equality exactly at pure
   Nash equilibria. It proves Lemma 5.4 and footnote 7. A pure equilibrium
   is necessary and sufficient for exact coincidence on nonempty finite
   profile spaces.
5. In `Examples/NormalForm/CMOP11.lean` check both printed potentials,
   the two components of Table 6, the strict distance comparison and the
   matching pennies obstruction. Update umbrellas, consumers, audit,
   blueprint and docs. Run the full catalog refresh and whitespace checks.

## Handoff for C4

- For Lemma 2.1, specialize `IsApproxNashEquilibrium.perturb_player` or
  `.perturb` to real payoffs. The mixed versions average the pure bound
  before applying the same argument. The player's action type can be infinite.
- Map Lemma 5.3 to `PayoffSpace.isCompl_zeroSum_identicalInterest`.
  This split is independent of the Hodge decomposition. For Theorem 5.7
  use the [nine specializations](../tests/DecompositionConsumer.lean) with
  positive action counts. The rows use the full potential and harmonic
  spaces. Only the harmonic/zero-sum dimension needs equal counts.
  The [worked examples](../GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  give both printed potentials and `table6_strict_distance`.
- Use `orthogonalFamily_hodgeSubspace` for Theorem 6.1 and
  `nearestPotential_iff`, `nearestHarmonic_iff` and the two
  `playerPayoff_closest*` formulas for Theorem 6.2. Theorem 6.3 uses
  `approxNash_closestPotential` and `approxNash_mixed_closestPotential`.
  Both directions have the same residual norm. Only the uniform maximum
  needs an inhabited player type.
- Keep preprint §5.3 separate from the numbered journal results. Footnote 7
  follows from `isParetoOptimal_negativeRegret_of_isNashEquilibrium`.
  Cite `negativeRegret_components` and `negativeRegret_eq_zero_iff` for
  Lemma 5.4. Use `exists_pareto_iff_nash_iff` for the
  [corrected Theorem 5.9](CMOP11-errata.md#pareto-optimality), with
  `payoffDiff_eq_iff_components_eq` for the component formulation.
- Examples 1.1 and 2.1, the paper declarations and the website showcase
  remain in [C4](CMOP11.md). Keep the [C2 qualifications](CMOP11-C2.md#handoff)
  in the theorem map.

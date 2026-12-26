# CMOP11 C2 implementation plan

I checked the journal pages 489–492 and 497–502, including Table B.1, and
compared the equilibrium statements with arXiv v2. Paths below are relative
to `GameTheoryLib/`.

1. Define `StrategicGame.IsApproxCE` and `IsCorrelatedEquilibrium` in
   `NormalForm/Correlated.lean`. Partition the finite support by recommendation,
   use independent resampling for the product equivalences and average bounds
   on unilateral gains for stability. In `MixedStrategy.lean` derive the
   positive-support version of (40) from the existing best-response test.
2. In `NormalForm/Decomposition/Harmonic.lean`, sum the nonnegative losses
   of Theorem 5.3 at pure and mixed equilibria. For each profile use two
   distinct players with nontrivial actions to build a weighted checkerboard
   outside its indifference subspace. Prove the cut identity (A.1) and the
   equal sums over opponents (Lemma 5.2). Keep Haar and CE imports downstream.
3. In `Decomposition/Bimatrix.lean` use the rectangular weighted identity
   and adjacent differences on Fin to construct the actual basis in (B1).
   For generic rank use an invertible minor of size one less than the smaller
   action count. A harmonic direction making that minor the identity gives
   finitely many singular translates on each line. Use Fubini for Haar
   genericity and continuity for openness.
4. In `Decomposition/HarmonicCE.lean` and focused downstream modules,
   prove the Haar result, (36) and (37). Identify the CE weights as a simplex
   slice through a subspace containing the uniform point. Use
   `Module.finrank ℝ (vectorSpan ℝ S)` for affine dimension. In two-player
   games use the two matrix kernels, then rank-nullity for B.2 and uniqueness
   for equal counts. For B.3 count off-diagonal constraints, then find a
   nonzero direction with zero marginals. Small perturbations of uniform play
   stay feasible and cannot be independent. Keep the mixed bound in marginal
   coordinates. Place general simplex and measure lemmas in `MathlibExtras/`.
5. In `Examples/NormalForm/CMOP11.lean` check all three panels of Table B.1,
   prove a continuum of equilibria and handle the zero game separately.
   Update the [errata](CMOP11-errata.md), consumers, audit, blueprint and
   project docs, then run the full refresh and whitespace checks.

## Handoff

- For C3, use `IsApproxCE.of_gain_le` and `IsApproxCCE.of_gain_le`
  when the change in each unilateral gain is bounded on the support.
  Their `perturb` variants take a uniform payoff bound and lose twice
  that bound in tolerance. The pure-strategy Lemma 2.1 remains in C3.
- `OpponentProfile` now lives in `Harmonic.lean` under its original
  name. Neither that module nor `Hodge.lean` imports the CE or Haar
  results. `TwoPlayerGame.profileEquiv` and the weighted rectangular
  identity in `Bimatrix.lean` work before the CE machinery.
- `BimatrixCE.lean` provides `rowMatrix`, `colMatrix`, `mixedPair` and
  `centered`. Use the rank condition on the **centered** game to apply
  Theorem B.2 to a particular game. `GenericRank.lean` supplies Haar
  statements on both the normalized and full harmonic subspaces.
  They accept any Borel structure and additive Haar measure on the
  parameter space. The proof also covers one column via the empty minor.
- For C4, map (36) to `isCorrelatedEquilibrium_iff_switchLoss_eq_zero`
  and (37) to `isCorrelatedEquilibrium_iff_of_mem_normalizedHarmonic`.
  Theorem B.3 works for $\prod_i h_i>1+\sum_i(h_i^2-1)$.
  `correlatedWeights` records joint probabilities, while
  `mixedEquilibriumWeights` records individual probabilities.
  The [consumer](../tests/DecompositionConsumer.lean) specializes the
  bounds to equal action counts. Preserve the [qualifications](CMOP11-errata.md)
  for Proposition 5.1, Table 3, (40) and Example B.1 in the paper map.

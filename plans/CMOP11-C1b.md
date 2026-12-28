# CMOP11 C1b implementation plan

Use the published [CMOP11] §§4.1–4.3, §§5.1–5.2 and Appendix A.
The theory paths below are relative to `GameTheoryLib/NormalForm/Decomposition/`.

1. In `Subspaces.lean`, expand divergence to give the unilateral-sum
   test (Theorem 5.3), cancel a common action count in Theorem 5.6,
   and use `payoffDiffEquiv` for the unique normalized representative
   with the same differences (Lemma 4.6).
2. In `Operators.lean`, mask the edge coordinates by player. Compute
   adjoints and use the complete action fibers to show
   $`D_i^* D_i=h_i\Pi_i`$ and $`D_i^\dagger=h_i^{-1}D_i^*`$.
   Use the reciprocal in Lemma 4.4(i), correcting the factor in the
   Appendix A proof. Prove the block inverse in the weighted payoff
   space and in the ordinary `PiLp 2` product. Use C1a's normal equations,
   `laplacian₀` and Hodge uniqueness to obtain the potential and all
   three components (Theorem 4.1).
3. In `Dimensions.lean`, pull back the function basis on opponents'
   profiles via `Equiv.piSplitAt`. Identify the scalar kernel via uniqueness
   of exact potentials up to constants. Apply rank-nullity and orthogonal
   sums to get Proposition 4.1, Corollary 5.1 and Theorem 5.4. Use nonempty
   actions for the dimension counts. Allow zero players in additive forms
   and require a player for the natural-number factor $M-1$.
4. In `Bimatrix.lean`, bridge `TwoPlayerGame.action` to `PayoffSpace`.
   For normalized games with equal action counts, check the own-action
   sums of the two matrices in (31). Exhibit an exact potential and a
   zero-sum harmonic residual, then use Hodge uniqueness.
5. In `GameTheoryLib/Examples/NormalForm/CMOP11.lean`, verify all of
   Table 2 (p. 488) for real $x,y,z$. Specialize to $x=y=z=1/3$.
   Exercise the results in consumer tests, audit the landmarks, and
   update the static blueprint, docs, and catalog before the full checks.

## Handoff

- `playerEdges` is the mask $\Lambda_i$ of §4.1.
  `playerPayoff_pinv_payoffDiff` and `pinv_unweightedPayoffDiff` recover
  the same player blocks. Only the weighted game operator uses
  `pinv_payoffDiff` to replace the whole inverse by its adjoint.
- C2 can use `mem_harmonicSubspace_iff_sum_sub_eq_zero` directly for
  unilateral payoff losses. The `TwoPlayerGame.toPayoffSpace` bridge
  also works for rectangular games. Equal counts are needed for the
  unweighted zero-sum criterion and the square formula (31).
- C3 can use `hodgePotential_eq_laplacian` and the three
  `playerPayoff_…Component` identities for projections.
  `normalizedPotentialSubspace` and `normalizedHarmonicSubspace` are the
  paper's $\mathcal P$ and $\mathcal H$. The unqualified Lean names
  include the non-strategic summand.
- The dimension formulas assume inhabited actions. For instance, a
  player with no actions can have opponents' profiles but no nonzero
  fiber indicators. The additive formulas handle an empty player set.

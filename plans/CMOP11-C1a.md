# CMOP11 C1a implementation plan

Use the published [CMOP11] §§3, 4.1–4.2 and §6 (44). All paths below are
relative to `GameTheoryLib/` except the test suites.

1. In `NormalForm/Decomposition/{PayoffSpace,FlowGraph,Subspaces,Harmonic,Hodge}.lean`,
   give the pointwise payoff wrapper the real product
   $\sum_i h_i\sum_a u_i(a)v_i(a)$ and count each unoriented edge once.
   Reindex by `swapAction` to identify the adjoint, own-action projection and
   isometry on $(\ker D)^\perp$. Use the profile to witness positive action
   counts. Only the uniform mixed strategy needs nonempty action types.
2. In `MathlibExtras/Pseudoinverse.lean`, for finite-dimensional inner product
   spaces over `RCLike`, compose `orthogonalProjectionOnto` with the inverse of
   `LinearMap.kerComplementEquivRange` on $\ker(L)^\perp$. Derive the two
   projection identities, four Penrose equations, uniqueness, normal-equation,
   scaling, partial-isometry and orthogonal-range rules.
3. In `MathlibExtras/Helmholtz.lean`, identify the middle Laplacian kernel
   by the energy identity. When $d_1d_0=0$ the two outer ranges are orthogonal,
   and their joint orthogonal complement gives the unique third summand.
   Instantiate with alternating real flows supported on edges and triangles
   of a finite `SimpleGraph`. Count ordered pairs with factor $1/2$ and
   ordered triples with $1/6$ so the adjoint curl sums over the third vertex.
4. In `NormalForm/Decomposition/Helmholtz.lean`, use the unique deviator to
   reindex edge sums isometrically. Prove a triangle changes one coordinate,
   telescope payoff differences, and transport curl, adjoints, both Laplacians
   and Theorem 3.1. Leave player-specific operators and dimensions to C1b.

Keep the three `Examples/NormalForm/HodgeDecomposition.lean` benchmarks.
In `tests/DecompositionConsumer.lean` use the centered matrix with rows
$(1,-1,0)$ and $(-1,1,0)$. Payoffs $(3M,-2M)$ satisfy $2u_1+3u_2=0$
whereas $(M,-M)$ fail it. Exercise the general API in
`tests/MathlibExtrasConsumer.lean`, update the audit and static blueprint,
then run `node check.mjs --refresh` and `git diff --check`.

## Notes for C1b

- Reuse `PayoffSpace.laplacian₀` from the game Helmholtz module. Applying
  `MathlibExtras.pinv_adjoint_comp_self_comp_adjoint` to `coboundary A` and
  rewriting with `adjoint_coboundary` gives
  $`\delta_0^\dagger = \Delta_0^\dagger \delta_0^*`$.
- `pinv_payoffDiff` uses the weighted payoff product (44). In §4.1 each
  player map $D_i$ starts in the ordinary profile space. Keep the factor
  $1/h_i$ when relating its adjoint to its pseudoinverse. The coordinate
  equivalence `PayoffSpace.linearEquivFun` suffices for dimension counts.
- The weighted characterization in Theorem 5.6 is available as
  `mem_normalizedHarmonicSubspace_iff_sum_eq_zero`. The equal-cardinality
  corollary can cancel the common weight at a profile using the actions
  it supplies, with the empty player set handled by the empty sum.

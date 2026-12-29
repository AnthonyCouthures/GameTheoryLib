// Papers formalized in their authors' own repositories. We do not build or audit these.
// Add one entry per paper, newest first, from the "List a paper" issue form:
// {
//   title: 'Paper title',
//   authors: ['First Author', 'Second Author'],
//   year: 2027,
//   paper: 'https://doi.org/...',               // DOI or arXiv page
//   repo: 'https://github.com/owner/name',
//   commit: '<full 40-character SHA>',          // the version that proves the result
//   result: 'One sentence on the main theorem.',
// }
// Optional showcase fields: key, venue, formalizer, lean, loc, notesPath, auditPath,
// checkPath, counts ({ proved, fixed, counterexamples, outOfScope }), findings[], uses[].
export default [
  {
    key: 'SVMB26',
    title: 'Graph-based distributed Nash equilibrium seeking for potential games',
    authors: ['T. Sântejudean', 'V. S. Varma', 'I.-C. Morărescu', 'L. Buşoniu'],
    venue: 'Nonlinear Analysis: Hybrid Systems 62, 101750',
    year: 2026,
    paper: 'https://doi.org/10.1016/j.nahs.2026.101750',
    preprint: 'https://hal.science/hal-05636982v1',
    formalizer: 'darthpsykoz',
    repo: 'https://github.com/darthpsykoz/dapd-lean',
    commit: '65a1c23d197228899596b98eefd007df51d8c7af',
    lean: '4.36.0',
    loc: 2593,
    tags: ['Potential games', 'Learning & dynamics', 'Constrained & network'],
    notesPath: 'NOTES.md',
    checkPath: 'Check.lean',
    result: 'Players with private action sets communicate over a time-varying graph to reach a Nash equilibrium in ordinal potential games. Distributed asynchronous projected gradient descent converges under a differentiable convex potential, and simultaneous optimistic optimization (SOO) terminates finitely under a tie-breaking rule, with an application to multi-agent formation control.',
    counts: { proved: 11, fixed: 4, counterexamples: 4, outOfScope: 3 },
    findings: [
      'Theorem 2 fails for a merely convex potential; proves a 2-player kink counterexample and stability under a differentiable convex potential.',
      'Theorem 3 can cycle forever under arbitrary SOO ties; proves a 3-player cycle counterexample and finite termination when keeping the current action on ties.',
      'Refutes the boundary-point clause of Lemma 2 and shows Theorem 1 requires tolerance τ = 0, closing the discontinuous LaSalle step via compactness.',
    ],
    uses: [
      'GameTheoryLib.ConstrainedGame',
      'GameTheoryLib.ConstrainedGame.toStrategicGame',
      'GameTheoryLib.StrategicGame.IsNashEquilibrium',
      'GameTheoryLib.StrategicGame.IsOrdinalPotential',
      'GameTheoryLib.MathlibExtras.metricProjection',
      'GameTheoryLib.MathlibExtras.isMaxOn_iff_fderiv_nonpos',
      'GameTheoryLib.MathlibExtras.isMinOn_of_coordinatewise',
    ],
  },
  {
    key: 'VMLM18',
    title: 'Marketing resource allocation in duopolies over social networks',
    authors: ['V. S. Varma', 'I.-C. Morărescu', 'S. Lasaulce', 'S. Martin'],
    venue: 'IEEE Control Systems Letters 2(4), 593–598',
    year: 2018,
    paper: 'https://hal.science/hal-01814187',
    formalizer: 'darthpsykoz',
    repo: 'https://github.com/darthpsykoz/marketing-duopoly-lean',
    commit: '41303400ec0e76a33b2ba796f54333dcee668c9e',
    lean: '4.36.0',
    loc: 1340,
    tags: ['Constrained & network', 'Normal-form'],
    notesPath: 'NOTES.md',
    auditPath: 'BLIND_AUDIT.md',
    checkPath: 'Axioms.lean',
    result: 'Two competing firms allocate constrained marketing budgets across a social network whose agents evolve under Laplacian opinion dynamics. Concavity and Rosen’s diagonal strict concavity yield a unique pure Nash equilibrium (when at least one firm has positive payoff or cost weight), characterized in closed form by water-filling KKT conditions.',
    counts: { proved: 16, fixed: 5, counterexamples: 2, outOfScope: 2 },
    findings: [
      'Uniqueness (Theorem 1) requires γᵢ > 0 or λᵢ > 0 for each firm; proves a counterexample when both vanish.',
      'Fixes a missing γᵢ factor in equations (27)–(29) and handles the λᵢ = 0 division-by-zero boundary case in equation (24).',
      'Refutes the post-Proposition 1 sorting remark with an explicit 2-node counterexample and documents a blind LaTeX audit.',
    ],
    uses: [
      'GameTheoryLib.ConstrainedGame',
      'GameTheoryLib.ConstrainedGame.exists_isNashEquilibrium_of_concaveOn',
      'GameTheoryLib.ConstrainedGame.isNashEquilibrium_eq_of_strictlyMonotone',
      'GameTheoryLib.ConstrainedGame.weightedGradient',
      'GameTheoryLib.TwoPlayer',
    ],
  },
]

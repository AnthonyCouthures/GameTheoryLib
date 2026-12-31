// Ordered by first statement in the journal, including lemmas inside proofs.
// Each row gives the published label, printed page and optional proof-note anchor.
export default {
  key: 'CMOP11',
  module: 'GameTheoryLib.Papers.Candogan2011',
  title: 'Flows and Decompositions of Games: Harmonic and Potential Games',
  authors: ['Ozan Candogan', 'Ishai Menache', 'Asuman Ozdaglar', 'Pablo A. Parrilo'],
  journal: 'Mathematics of Operations Research',
  volume: 36, number: 3, pages: '474–503', year: 2011, doi: '10.1287/moor.1110.0500',
  notes: 'plans/CMOP11-errata.md',
  reportHref: 'cmop11-report.html',
  graphHref: 'cmop11-dep-graph.html',
  tags: ['Potential games', 'Harmonic games', 'Normal-form'],
  overview: 'Every finite game splits uniquely into a normalized potential game, a normalized harmonic game and a term that leaves incentives unchanged. This gives tests for equilibrium and formulas for the nearest potential and harmonic games.',
  sections: [
    ['§§1–3', 'Games and flows', [
      ['Example 1.1', 475, 'road-sharing'],
      ['Lemma 2.1', 478],
      ['Example 2.1', 479, 'battle-of-the-sexes'],
      ['Theorem 3.1', 481, 'road-sharing'],
    ]],
    ['§4', 'Canonical decomposition', [
      ['Lemma 4.1', 484], ['Lemma 4.2', 484], ['Lemma 4.3', 484],
      ['Lemma 4.4', 484, 'player-pseudoinverse'],
      ['Lemma 4.5', 485], ['Lemma 4.6', 485],
      ['Theorem 4.1', 486], ['Proposition 4.1', 487], ['Example 4.1', 488],
    ]],
    ['§5.1', 'Potential games', [
      ['Theorem 5.1', 489], ['Corollary 5.1', 489], ['Theorem 5.2', 489],
    ]],
    ['§5.2', 'Harmonic games', [
      ['Theorem 5.3', 489], ['Lemma 5.1', 490],
      ['Proposition 5.1', 490, 'pure-equilibria'], ['Theorem 5.4', 490],
      ['Proposition 5.2', 491], ['Corollary 5.2', 491, 'mixed-strategy-support'],
      ['Theorem 5.5', 492, 'two-player-equilibria'], ['Lemma 5.2', 492],
      ['Theorem 5.6', 492, 'projected-payoff-index'],
    ]],
    ['§5.3', 'Zero-sum and identical-interest games', [
      ['Lemma 5.3', 493], ['Theorem 5.7', 493, 'bimatrix-dimensions'],
    ]],
    ['§6', 'Closest games', [
      ['Theorem 6.1', 495, 'orthogonality'], ['Theorem 6.2', 495], ['Theorem 6.3', 495],
    ]],
    ['App. A', 'Flow across a cut', [
      ['Lemma A.1', 498],
    ]],
    ['App. B', 'Equilibria in harmonic games', [
      ['Theorem B.1', 500], ['Example B.1', 500, 'rectangular-example'],
      ['Theorem B.2', 501, 'two-player-equilibria'], ['Lemma B.1', 501, 'rank-and-dimension-arguments'],
      ['Corollary B.1', 502, 'two-player-equilibria'], ['Theorem B.3', 502, 'rank-and-dimension-arguments'],
    ]],
  ],
  companion: {
    title: 'Footnote 7 and arXiv v2 §5.3',
    url: 'https://arxiv.org/abs/1005.2405v2',
    description: 'Footnote 7 gives a shift that makes every pure Nash equilibrium Pareto optimal. The preprint asks for the two sets to coincide, which requires a pure equilibrium. The last two rows follow the preprint’s numbering and pages.',
    rows: [
      ['Footnote 7', 488, 'pareto-optimality'],
      ['Lemma 5.4', 31, 'comparable-profiles'],
      ['Theorem 5.9', 32, 'pareto-optimality'],
    ],
  },
}

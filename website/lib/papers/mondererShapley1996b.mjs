// Ordered by first statement in the journal.
// Each row gives the published label, printed page and optional proof-note anchor.
export default {
  key: 'MS96b',
  module: 'GameTheoryLib.Papers.MondererShapley1996b',
  title: 'Fictitious Play Property for Games with Identical Interests',
  authors: ['Dov Monderer', 'Lloyd S. Shapley'],
  journal: 'Journal of Economic Theory',
  volume: 68, number: 1, pages: '258–265', year: 1996, doi: '10.1006/jeth.1996.0014',
  notes: 'plans/MS96b-errata.md',
  reportHref: 'sample-report.html',
  graphHref: 'sample-dep-graph.html',
  tags: ['Potential games', 'Learning & dynamics', 'Normal-form'],
  overview: 'A fictitious play converges in beliefs to equilibrium exactly when it does so in the Cesàro mean. Every finite game with identical payoff functions—and more generally every game with identical interests—therefore has the fictitious play property. Together with the result for zero-sum games, this gives Miyasawa’s theorem for nondegenerate 2×2 games.',
  sections: [
    ['§1', 'Fictitious play', [
      ['Lemma 1', 262, 'belief-index'],
      ['Theorem A', 262, 'second-order-error'],
    ]],
    ['§2', 'Remarks', [
      ['Remark 1', 263],
      ['Remark 2', 264, 'ties-in-the-coordination-game'],
      ['Remark 3', 264, 'utility-transformations'],
    ]],
  ],
}

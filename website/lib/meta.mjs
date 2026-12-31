// Project metadata, authors, and optional external links.
// Fill in any empty string ('') below to enable the corresponding link
// automatically across the homepage header, contributors section, and meta tags.
export const projectMeta = {
  name: 'GameTheoryLib',
  homeTitle: 'GameTheoryLib — Game Theory, Control & Information in Lean 4',
  title: 'GameTheoryLib: A Formal Library for Game Theory, Control, and Information in Lean 4',
  tagline: 'A Lean 4 + Mathlib library for game theory, dynamic control, optimization, and information.',
  version: '0.1.0',
  releaseDate: '2026-12-20',
  year: '2026',
  license: 'Apache-2.0',
  repo: 'https://github.com/GameTheoryLib/GameTheoryLib',
  pagesUrl: 'https://gametheorylib.org',

  // Authors: set `url` to an https:// homepage, ORCID, or GitHub profile to hyperlink the name.
  authors: [
    { given: 'Hassan', family: 'Munif', url: '', affiliation: '' },
    { given: 'Anthony', family: 'Couthures', url: '', affiliation: '' },
    { given: 'Vineeth', family: 'Varma', url: '', affiliation: '' },
    { given: 'Samson', family: 'Lasaulce', url: '', affiliation: '' },
  ],

  // Optional external links: leave empty ('') until ready; rendered automatically when populated.
  links: {
    affiliation: '',     // e.g. 'Université de Lorraine · CRAN'
    affiliationUrl: '',  // e.g. 'https://...'
    contact: '',         // public email address for the About page
    paper: '',           // e.g. 'https://arxiv.org/abs/...'
    paperLabel: 'Paper',
    zulip: '',           // e.g. 'https://leanprover.zulipchat.com/...'
    zulipLabel: 'Zulip',
    doi: '10.5281/zenodo.25460552',
    doiUrl: 'https://doi.org/10.5281/zenodo.25460552',
  },

  // Cookieless analytics (leave empty '' to disable).
  analytics: {
    goatcounter: 'gametheorylib',
  },
}

export const fullName = a => `${a.given} ${a.family}`

export function bibtex() {
  const authorList = projectMeta.authors.map(a => `${a.family}, ${a.given}`).join(' and ')
  const lines = [
    `@software{gametheorylib${projectMeta.year},`,
    `  author  = {${authorList}},`,
    `  title   = {{${projectMeta.title}}},`,
    `  version = {${projectMeta.version}},`,
    `  year    = {${projectMeta.year}},`,
    `  url     = {${projectMeta.pagesUrl}/},`,
  ]
  if (projectMeta.links.doi) lines.push(`  doi     = {${projectMeta.links.doi}},`)
  lines.push(`  license = {${projectMeta.license}}`)
  lines.push('}')
  return lines.join('\n')
}

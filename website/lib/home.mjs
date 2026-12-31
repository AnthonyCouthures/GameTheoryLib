import {
  blueprintIndex, codebox, count, docsIndex, esc, formatDoc,
  icon, layout, link, modulePage, orderedPillars, page, repo, supportPillars,
} from './html.mjs'
import { bibtex, fullName, projectMeta } from './meta.mjs'
import { paperMaps } from './papers.mjs'
import external from './papers/external.mjs'

// A few well-known results per pillar. The build fails if one is renamed or removed.
const highlights = {
  NormalForm: [
    ['StrategicGame.exists_isNashEquilibrium_mixedExtension', 'Nash’s theorem'],
    ['StrategicGame.exists_isNashEquilibrium_measureExtension', 'Glicksberg’s theorem'],
    ['ZeroSumGame.exists_isSaddlePointOn', 'Sion’s minimax theorem'],
    ['PayoffSpace.existsUnique_hodgeDecomposition', 'Hodge decomposition of games'],
    ['CongestionGame.isExactPotential_rosenthalPotential', 'Rosenthal’s potential'],
  ],
  Dynamic: [
    ['DynamicGame.canGuarantee_iff_minimaxValue_le', 'Minimax dynamic programming'],
    ['NashLQGame.WellPosed.isFeedbackNash', 'Feedback Nash from coupled Riccati equations'],
    ['ZeroSumLQGame.WellPosed.hinf_bound', 'Finite-horizon H∞ bound'],
    ['Invariance.isGreatest_safetySet', 'Greatest controlled safety set'],
  ],
  ExtensiveForm: [
    ['ExtensiveGame.kuhn', 'Kuhn’s theorem'],
    ['ExtensiveGame.exists_isSubgamePerfect', 'Existence of subgame-perfect equilibria'],
    ['DynamicGame.isFeedbackNash_iff_isSubgamePerfect', 'Feedback Nash as subgame perfection'],
  ],
  Information: [
    ['PersuasionGame.exists_expectedSenderPayoff_eq', 'Optimal Bayesian persuasion'],
    ['Experiment.IsGarblingOf.riskSet_subset', 'Garbling cannot reduce risk'],
    ['StaticTeam.isPersonByPersonOptimal_iff_isTeamOptimal', 'Radner’s theorem for teams'],
  ],
  Repeated: [
    ['RepeatedGame.mixedFolk', 'Mixed-minmax folk theorem'],
    ['PublicGame.publicFolk', 'Public monitoring folk theorem'],
    ['VectorGame.IsBSet.isApproachable', 'Blackwell approachability'],
    ['IncompleteInfoGame.isUniformValue_concaveEnvelope', 'Aumann–Maschler theorem'],
    ['ZeroSumStochasticGame.exists_stationary_saddle', 'Shapley’s stochastic games'],
    ['NoRegret.externalRegret_hedge_tuned_le', 'Regret bound for Hedge'],
  ],
  MeanField: [
    ['MeanFieldGame.exists_isEquilibrium', 'Existence of mean field equilibria'],
    ['MeanFieldGame.IsPayoffLipschitz.isApproxNashEquilibrium', 'Approximate Nash with N players'],
  ],
  Coalitional: [
    ['CoalitionalGame.core_nonempty_iff_isBalanced', 'Bondareva–Shapley theorem'],
    ['CoalitionalGame.satisfiesShapleyAxioms_iff', 'Axioms of the Shapley value'],
    ['StrategicGame.isExactPotentialGame_iff_exists_shapleyValue', 'Potential games and Shapley values'],
  ],
  Population: [
    ['PopulationGame.exists_isNashEquilibrium', 'Existence of Nash equilibria'],
    ['PopulationGame.IsEvolutionarilyStable.eventually_tendsto', 'Evolutionarily stable states attract'],
  ],
}

function highlightLinks(data, pillar) {
  const items = (highlights[pillar] ?? []).map(([name, label]) => {
    const d = data.byId.get('GameTheoryLib.' + name)
    if (d?.kind !== 'Theorem' || d.file.pillar !== pillar) throw new Error('Missing homepage highlight ' + name)
    return `<li><a href="${page(d)}" target="_blank" rel="noopener">${esc(label)}${icon('north', 11)}</a></li>`
  })
  return items.length ? `<ul class="pillar-highlights" aria-label="Main results">${items.join('')}</ul>` : ''
}

/** List items for the authors, with their links and affiliations when meta.mjs has them. */
export const authorItems = () => projectMeta.authors.map(a => {
  const label = esc(fullName(a))
  const aff = a.affiliation ? ` <small>(${esc(a.affiliation)})</small>` : ''
  return a.url
    ? `<li><a href="${esc(a.url)}" target="_blank" rel="noopener">${label}${aff} ${icon('north', 12)}</a></li>`
    : `<li>${label}${aff}</li>`
}).join('')

function formatAuthorList(authors) {
  const names = authors.map(fullName)
  if (names.length <= 1) return names[0] ?? ''
  if (names.length === 2) return `${names[0]} and ${names[1]}`
  return `${names.slice(0, -1).join(', ')}, and ${names.at(-1)}`
}

function renderHeroAuthors(authors) {
  if (!authors.some(a => a.url)) {
    return `<a href="#contributors">${esc(formatAuthorList(authors))}</a>`
  }
  const parts = authors.map(a => a.url ? `<a href="${esc(a.url)}">${esc(fullName(a))}</a>` : esc(fullName(a)))
  if (parts.length <= 1) return parts[0] ?? ''
  if (parts.length === 2) return `${parts[0]} and ${parts[1]}`
  return `${parts.slice(0, -1).join(', ')}, and ${parts.at(-1)}`
}

function heroBanner() {
  const { links, authors, name, tagline } = projectMeta
  const affiliation = links.affiliation
    ? ` · ${links.affiliationUrl ? `<a href="${esc(links.affiliationUrl)}">${esc(links.affiliation)}</a>` : esc(links.affiliation)}`
    : ''
  const extraButtons = [
    links.paper ? `<a class="btn" href="${esc(links.paper)}" target="_blank" rel="noopener">${esc(links.paperLabel || 'Paper')} ${icon('north', 13)}</a>` : '',
    links.zulip ? `<a class="btn" href="${esc(links.zulip)}" target="_blank" rel="noopener">${esc(links.zulipLabel || 'Zulip')} ${icon('north', 13)}</a>` : '',
  ].filter(Boolean).join('')

  return `<section class="page-header hero-banner"><div class="wrap">
    <h1 class="project-name">${esc(name)}</h1>
    <p class="project-tagline">${esc(tagline)}</p>
    <p class="project-authors">${renderHeroAuthors(authors)}${affiliation}</p>
    <div class="hero-actions">
      <a class="btn btn-primary" href="formalize.html">Formalize your paper</a>
      <a class="btn" href="${docsIndex}" target="_blank" rel="noopener">API Docs ${icon('north', 13)}</a>
      <a class="btn" href="start.html">Get Started</a>
      ${extraButtons}
    </div>
  </div></section>`
}

function pillarRow(data, pillar, mods) {
  const { files } = data
  const umbrella = files.find(m => m.label === pillar)
  const meta = umbrella
    ?? { title: pillar, summary: `GameTheoryLib.${pillar} modules.` }
  const thmCount = mods.reduce((n, m) => n + m.items.filter(d => d.kind === 'Theorem').length, 0)
  const graphHref = thmCount ? `dependencies.html#pillar-${encodeURIComponent(pillar)}` : 'dependencies.html#modules'
  const modLinks = mods.map(m => {
    const short = m.label.includes('.') ? m.label.split('.').slice(1).join('.') : m.label
    return `<a href="${modulePage(m)}" target="_blank" rel="noopener">${esc(short)}${icon('north', 11)}</a>`
  }).join('')
  const quickLinks = [
    umbrella ? `<a href="${modulePage(umbrella)}" target="_blank" rel="noopener">Docs${icon('north', 11)}</a>` : '',
    `<a href="${graphHref}">Graph</a>`,
    pillar === 'Examples' ? `<a href="examples.html">Walkthrough</a>` : '',
  ].filter(Boolean).join('<span aria-hidden="true">·</span>')

  return `<div class="pillar-row">
    <div class="pillar-meta">
      <h3>${esc(meta.title)}</h3>
      <div class="pillar-links">${quickLinks}</div>
    </div>
    <div class="pillar-body">
      <p>${formatDoc(meta.summary)}</p>
      ${highlightLinks(data, pillar)}
      <details class="pillar-details">
        <summary>Show ${mods.length === 1 ? '1 module' : `all ${mods.length} modules`}${thmCount ? ` · ${count(thmCount, 'theorem')}` : ''}</summary>
        <div class="pillar-mods">${modLinks}</div>
      </details>
    </div>
  </div>`
}

export function home(data) {
  const grouped = orderedPillars(data).map(pillar => [pillar, data.chapters.filter(m => m.pillar === pillar)])
    .filter(([, mods]) => mods.length)
  const own = data.chapters.filter(m => m.role !== 'paper')
  const facts = [
    count(data.pillars.length - supportPillars.length, 'pillar'),
    count(own.length, 'module'),
    `${data.theorems.filter(d => d.file.role !== 'paper').length.toLocaleString('en-US')} theorems`,
  ]

  const extraMetaNotes = [
    projectMeta.links.paper
      ? `<a href="${esc(projectMeta.links.paper)}">${esc(projectMeta.links.paperLabel || 'Paper')}</a>`
      : '',
    projectMeta.links.doi
      ? `DOI: ${projectMeta.links.doiUrl ? `<a href="${esc(projectMeta.links.doiUrl)}">${esc(projectMeta.links.doi)}</a>` : esc(projectMeta.links.doi)}`
      : '',
    projectMeta.links.zulip
      ? `<a href="${esc(projectMeta.links.zulip)}">${esc(projectMeta.links.zulipLabel || 'Zulip')}</a>`
      : '',
  ].filter(Boolean)

  return layout(data, 'index', 'Formal foundations of game theory in Lean 4', projectMeta.tagline, `
  <div class="meta-strip" aria-label="Library status">
    <div class="wrap meta-strip-inner">
      <div class="meta-facts">
        ${facts.map(f => `<span><strong>${f.split(' ')[0]}</strong> ${f.split(' ')[1]}</span>`).join('')}
        <a href="papers.html#core"><strong>${paperMaps(data).length}</strong> library ${paperMaps(data).length === 1 ? 'paper' : 'papers'}</a>
        ${external.length ? `<a href="papers.html#external"><strong>${external.length}</strong> community ${external.length === 1 ? 'paper' : 'papers'}</a>` : ''}
        <a class="verified-link" href="progress.html#audit">${icon('check', 13)} 0 sorry</a>
      </div>
      <div class="meta-links">
        <a href="${blueprintIndex}" target="_blank" rel="noopener">Blueprint ${icon('north', 12)}</a>
        <a href="${repo}/blob/main/ROADMAP.md" target="_blank" rel="noopener">Roadmap ${icon('north', 12)}</a>
        <a href="#cite">Cite</a>
      </div>
    </div>
  </div>
  <div class="wrap home-content">
    <section class="home-section" id="pillars">
      <div class="section-head">
        <h2>Library pillars</h2>
        ${link(docsIndex, 'API reference')}
      </div>
      <div class="pillar-list">${grouped.map(([p, mods]) => pillarRow(data, p, mods)).join('')}</div>
    </section>

    <section class="home-section" id="contributors">
      <div class="section-head"><h2>Contributors &amp; citation</h2></div>
      <div class="cite-grid" id="cite">
        <div class="cite-info">
          <ul class="author-list">${authorItems()}</ul>
          <p class="cite-links"><a href="${repo}/blob/main/LICENSE" target="_blank" rel="noopener">${esc(projectMeta.license)} License ${icon('north', 11)}</a> · <a href="${repo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener">Contributing ${icon('north', 11)}</a> · <a href="${repo}/blob/main/CITATION.cff" target="_blank" rel="noopener">CITATION.cff ${icon('north', 11)}</a></p>
          ${extraMetaNotes.length ? `<p class="cite-note">${extraMetaNotes.join(' · ')}</p>` : ''}
        </div>
        ${codebox('BibTeX', bibtex(), `${repo}/blob/main/CITATION.cff`, 'plain')}
      </div>
    </section>
  </div>`, [], { isHome: true, path: '', banner: heroBanner() })
}

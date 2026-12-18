import {
  blueprintIndex, blueprintPdf, codebox, count, docsIndex, esc, formatDoc,
  graph, icon, layout, link, modulePage, page, repo,
} from './html.mjs'
import { bibtex, fullName, projectMeta } from './meta.mjs'
import { pillarMeta } from './notes.mjs'

const selectedResults = [
  ['GameTheoryLib.ZeroSumGame.mixed_minimax', 'Von Neumann’s finite minimax theorem'],
  ['GameTheoryLib.PayoffSpace.existsUnique_hodgeDecomposition', 'Orthogonal Hodge decomposition of finite games'],
  ['GameTheoryLib.ConstrainedGame.existsUnique_isNashEquilibrium', 'Unique Nash equilibrium for monotone concave games'],
  ['GameTheoryLib.ZeroSumGame.QuadraticGame.existsUnique_isSaddlePoint', 'Quadratic zero-sum saddle points'],
  ['GameTheoryLib.DynamicGame.canGuarantee_iff_minimaxValue_le', 'Finite-horizon minimax dynamic programming'],
  ['GameTheoryLib.ExtensiveGame.isMixedNashEquilibrium_iff', 'Extensive-form to normal-form mixed Nash equivalence'],
]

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
    links.paper ? `<a class="btn" href="${esc(links.paper)}">${esc(links.paperLabel || 'Paper')}</a>` : '',
    links.zulip ? `<a class="btn" href="${esc(links.zulip)}">${esc(links.zulipLabel || 'Zulip')}</a>` : '',
  ].filter(Boolean).join('')

  return `<section class="page-header hero-banner"><div class="wrap">
    <h1 class="project-name">${esc(name)}</h1>
    <p class="project-tagline">${esc(tagline)}</p>
    <p class="project-authors">${renderHeroAuthors(authors)}${affiliation}</p>
    <div class="hero-actions">
      <a class="btn btn-primary" href="${docsIndex}">API Docs</a>
      <a class="btn" href="${blueprintIndex}">Blueprint</a>
      <a class="btn" href="start.html">Get Started</a>
      ${extraButtons}
      <a class="btn" href="${repo}">GitHub</a>
    </div>
  </div></section>`
}

function pillarRow(pillar, mods, files) {
  const umbrella = files.find(m => m.label === pillar)
  const meta = umbrella ?? pillarMeta[pillar]
    ?? { title: pillar, summary: `GameTheoryLib.${pillar} modules.` }
  const thmCount = mods.reduce((n, m) => n + m.items.filter(d => d.kind === 'Theorem').length, 0)
  const graphHref = thmCount ? `dependencies.html#pillar-${encodeURIComponent(pillar)}` : 'dependencies.html#modules'
  const modLinks = mods.map(m => {
    const short = m.label.includes('.') ? m.label.split('.').slice(1).join('.') : m.label
    return `<a href="${modulePage(m)}">${esc(short)}</a>`
  }).join('')
  const quickLinks = [
    umbrella ? `<a href="${modulePage(umbrella)}">Docs</a>` : '',
    `<a href="${graphHref}">Graph</a>`,
    pillar === 'Examples' ? `<a href="examples.html">Walkthrough</a>` : '',
  ].filter(Boolean).join('<span aria-hidden="true">·</span>')

  return `<div class="pillar-row">
    <div class="pillar-meta">
      <h3>${esc(meta.title)}</h3>
      <div class="pillar-counts">${count(mods.length, 'module')} · ${count(thmCount, 'theorem')}</div>
      <div class="pillar-links">${quickLinks}</div>
    </div>
    <div class="pillar-body">
      <p>${formatDoc(meta.summary)}</p>
      <div class="pillar-mods">${modLinks}</div>
    </div>
  </div>`
}

function resultRow(data, [id, title]) {
  const d = data.byId.get(id)
  if (!d) return ''
  return `<div class="result-row">
    <div class="result-main">
      <div class="result-head"><strong>${esc(title)}</strong> <code>${esc(d.file.label)}</code></div>
      <p>${formatDoc(d.summary)}</p>
    </div>
    <div class="result-links">
      <a href="${page(d)}">Docs</a><span aria-hidden="true">·</span><a href="${graph(d)}">Proof</a>
    </div>
  </div>`
}

export function home(data) {
  const grouped = data.pillars.map(pillar => [pillar, data.chapters.filter(m => m.pillar === pillar)])
    .filter(([, mods]) => mods.length)

  const authorItems = projectMeta.authors.map(a => {
    const label = esc(fullName(a))
    const aff = a.affiliation ? ` <small>(${esc(a.affiliation)})</small>` : ''
    return a.url
      ? `<li><a href="${esc(a.url)}">${label}${aff} ${icon('north', 12)}</a></li>`
      : `<li>${label}${aff}</li>`
  }).join('')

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
        <span><strong>Lean v${esc(data.lean)}</strong> · Mathlib</span>
        <span class="sep" aria-hidden="true">·</span>
        <span>${count(data.chapters.length, 'module')} · ${count(data.theorems.length, 'theorem')}</span>
        <span class="sep" aria-hidden="true">·</span>
        <a class="verified-link" href="progress.html#audit">${icon('check', 13)} 0 sorry</a>
      </div>
      <div class="meta-links">
        <a href="${blueprintPdf}">Blueprint PDF</a>
        <a href="dependencies.html">Dependencies</a>
        <a href="${repo}/blob/main/ROADMAP.md">Roadmap ${icon('north', 12)}</a>
        <a href="${repo}/blob/main/PHASES.md">Phases ${icon('north', 12)}</a>
        <a href="#cite">Cite</a>
      </div>
    </div>
  </div>
  <div class="wrap home-content">
    <section class="home-section" id="pillars">
      <div class="section-head">
        <h2>Library pillars</h2>
        ${link(docsIndex, `Browse all ${data.items.length} declarations`)}
      </div>
      <div class="pillar-list">${grouped.map(([p, mods]) => pillarRow(p, mods, data.files)).join('')}</div>
    </section>

    <section class="home-section" id="results">
      <div class="section-head">
        <h2>Selected results</h2>
        ${link('dependencies.html', 'Dependency graph')}
      </div>
      <div class="results-list">${selectedResults.map(entry => resultRow(data, entry)).join('')}</div>
    </section>

    <section class="home-section" id="contributors">
      <div class="section-head"><h2>Contributors &amp; citation</h2></div>
      <div class="cite-grid" id="cite">
        <div class="cite-info">
          <ul class="author-list">${authorItems}</ul>
          <p>Developed in Lean 4 + Mathlib under the <a href="${repo}/blob/main/LICENSE">${esc(projectMeta.license)} License</a>. See <a href="${repo}/blob/main/CONTRIBUTING.md">CONTRIBUTING.md</a> to contribute, or <a href="${repo}/blob/main/CITATION.cff">CITATION.cff</a> for structured citation metadata.</p>
          ${extraMetaNotes.length ? `<p class="cite-note">${extraMetaNotes.join(' · ')}</p>` : ''}
        </div>
        ${codebox('BibTeX', bibtex(), `${repo}/blob/main/CITATION.cff`, 'plain')}
      </div>
    </section>
  </div>`, [], { isHome: true, path: '', banner: heroBanner() })
}

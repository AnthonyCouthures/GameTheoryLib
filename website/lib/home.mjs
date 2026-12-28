import {
  blueprintIndex, codebox, count, docsIndex, esc, formatDoc,
  icon, layout, link, modulePage, repo,
} from './html.mjs'
import { bibtex, fullName, projectMeta } from './meta.mjs'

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
      <a class="btn btn-primary" href="${docsIndex}" target="_blank" rel="noopener">API Docs ${icon('north', 13)}</a>
      <a class="btn" href="${blueprintIndex}" target="_blank" rel="noopener">Blueprint ${icon('north', 13)}</a>
      <a class="btn" href="start.html">Get Started</a>
      ${extraButtons}
      <a class="btn" href="${repo}" target="_blank" rel="noopener">GitHub ${icon('north', 13)}</a>
    </div>
  </div></section>`
}

function pillarRow(pillar, mods, files) {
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
    `<a href="${graphHref}" target="_blank" rel="noopener">Graph${icon('north', 11)}</a>`,
    pillar === 'Examples' ? `<a href="examples.html">Walkthrough</a>` : '',
  ].filter(Boolean).join('<span aria-hidden="true">·</span>')

  return `<div class="pillar-row">
    <div class="pillar-meta">
      <h3>${esc(meta.title)}</h3>
      <div class="pillar-links">${quickLinks}</div>
    </div>
    <div class="pillar-body">
      <p>${formatDoc(meta.summary)}</p>
      <details class="pillar-details">
        <summary>${count(mods.length, 'module')}${thmCount ? ` · ${count(thmCount, 'theorem')}` : ''}</summary>
        <div class="pillar-mods">${modLinks}</div>
      </details>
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
      ? `<li><a href="${esc(a.url)}" target="_blank" rel="noopener">${label}${aff} ${icon('north', 12)}</a></li>`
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
        <a class="verified-link" href="progress.html#audit">${icon('check', 13)} 0 sorry</a>
      </div>
      <div class="meta-links">
        <a href="papers.html">Formalized papers</a>
        <a href="formalize.html">Formalize your paper</a>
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
      <div class="pillar-list">${grouped.map(([p, mods]) => pillarRow(p, mods, data.files)).join('')}</div>
    </section>

    <section class="home-section" id="contributors">
      <div class="section-head"><h2>Contributors &amp; citation</h2></div>
      <div class="cite-grid" id="cite">
        <div class="cite-info">
          <ul class="author-list">${authorItems}</ul>
          <p class="cite-links"><a href="${repo}/blob/main/LICENSE" target="_blank" rel="noopener">${esc(projectMeta.license)} License ${icon('north', 11)}</a> · <a href="${repo}/blob/main/CONTRIBUTING.md" target="_blank" rel="noopener">Contributing ${icon('north', 11)}</a> · <a href="${repo}/blob/main/CITATION.cff" target="_blank" rel="noopener">CITATION.cff ${icon('north', 11)}</a></p>
          ${extraMetaNotes.length ? `<p class="cite-note">${extraMetaNotes.join(' · ')}</p>` : ''}
        </div>
        ${codebox('BibTeX', bibtex(), `${repo}/blob/main/CITATION.cff`, 'plain')}
      </div>
    </section>
  </div>`, [], { isHome: true, path: '', banner: heroBanner() })
}

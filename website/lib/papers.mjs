import { codebox, esc, formatDoc, graph, icon, layout, link, modulePage, page, repo } from './html.mjs'
import { papersSwitch } from './formalize.mjs'
import { externalPapers, shareBox } from './share.mjs'
import external from './papers/external.mjs'
import candogan2011 from './papers/candogan2011.mjs'
import mondererShapley1996b from './papers/mondererShapley1996b.mjs'

const library = [candogan2011, mondererShapley1996b]

function bibtex(p) {
  return `@article{${p.key},
  author  = {${p.authors.join(' and ')}},
  title   = {{${p.title}}},
  journal = {${p.journal}},
  year    = {${p.year}},
  volume  = {${p.volume}},
  number  = {${p.number}},
  pages   = {${p.pages.replace('–', '--')}},
  doi     = {${p.doi}}
}`
}

// Labels and page numbers are editorial. Statements and links come from Lean.
// Check in both directions so neither a missing result nor a stale entry can ship.
export function paperMaps(data, papers = library) {
  const remaining = new Set(data.items.filter(d => d.file.role === 'paper').map(d => d.id))
  const maps = papers.map(p => {
    const file = data.chapters.find(m => m.name === p.module && m.role === 'paper')
    if (!file) throw new Error('Missing paper module ' + p.module)
    function result([label, number, note], companion) {
      const name = label.replaceAll(' ', '').replaceAll('.', '_')
      const id = p.module + (companion ? '.Companion.' : '.') + name[0].toLowerCase() + name.slice(1)
      const d = data.byId.get(id)
      if (d?.file !== file || d.kind !== 'Theorem' || !remaining.delete(id))
        throw new Error('Missing or duplicate paper result ' + id)
      if (!Number.isInteger(number) || number < 1 || d.summary === id ||
          !d.reference?.endsWith(label + '.') || d.unexpected.length)
        throw new Error('Check page, summary, reference and axioms for ' + id)
      return { label, number, note, d }
    }
    const sections = p.sections.map(([section, title, rows], i) => ({
      section, title, id: p.key + '-' + (i + 1), rows: rows.map(r => result(r, false)),
    }))
    const companion = p.companion && {
      ...p.companion, id: p.key + '-companion', rows: p.companion.rows.map(r => result(r, true)),
    }
    return { ...p, file, sections, companion }
  })
  if (remaining.size) throw new Error('Unlisted paper results: ' + [...remaining].join(', '))
  return maps
}

function table(p, group) {
  return `<table class="paper-table" aria-labelledby="${group.id}">
    <thead><tr><th scope="col">Result</th><th scope="col">Formalized statement</th><th scope="col">Proof</th></tr></thead>
    <tbody>${group.rows.map(({ label, number, note, d }) => `<tr id="${esc(d.id)}">
      <th scope="row"><a href="${page(d)}" target="_blank" rel="noopener">${esc(label)} ${icon('north', 12)}</a>
        <small>p. ${number}</small></th>
      <td>${formatDoc(d.summary)}${note ? ' ' + link(`${repo}/blob/main/${p.notes}#${note}`, 'Note') : ''}</td>
      <td><a href="${graph(d)}" aria-label="Proof graph for ${esc(label)}">Graph</a></td>
    </tr>`).join('')}</tbody></table>`
}

function article(p) {
  const { companion, sections } = p
  const count = sections.reduce((n, s) => n + s.rows.length, 0)
  const companionCount = companion ? companion.rows.length : 0
  const tags = p.tags ?? []
  const allRows = sections.flatMap(s => s.rows).concat(companion?.rows ?? [])
  const searchTerms = [
    p.key, p.title, ...p.authors, p.journal, String(p.year), p.module, p.overview,
    ...tags, ...sections.map(s => s.title),
    ...allRows.flatMap(r => [r.label, r.d.id, r.d.summary]),
  ].filter(Boolean).join(' ').toLowerCase()

  const primaryBtns = [
    p.reportHref ? `<a class="button primary" href="${esc(p.reportHref)}">Audit report</a>` : '',
    p.graphHref ? `<a class="button" href="${esc(p.graphHref)}">Dependency graph</a>` : '',
  ].filter(Boolean).join('')

  const tagRow = tags.length
    ? `<div class="paper-tags" aria-label="Subjects">${tags.map(t =>
      `<button type="button" class="paper-tag" data-topic-pick="${esc(t.toLowerCase())}">${esc(t)}</button>`
    ).join('')}</div>`
    : ''

  return `<article class="paper-card paper-card-core" id="${esc(p.key)}" data-paper-kind="core" data-paper-tags="${esc(tags.map(t => t.toLowerCase()).join('|'))}" data-paper-search="${esc(searchTerms)}">
    <header class="paper-card-head">
      <div class="ext-card-top">
        <span class="paper-source"><a class="paper-key-link" href="#${esc(p.key)}">${esc(p.key)}</a> · ${esc(p.journal)} ${p.volume}(${p.number}), ${p.pages} (${p.year})</span>
        <span class="ext-badges">
          <span class="score-pill score-proved">✓ Core audited</span>
          <span class="score-pill score-meta">${count} published entries</span>
          ${companionCount ? `<span class="score-pill score-meta">+${companionCount} companion</span>` : ''}
        </span>
      </div>
      <h3>${esc(p.title)}</h3>
      <p class="paper-authors">${esc(p.authors.join(' · '))}</p>
      ${tagRow}
      <p>${esc(p.overview)}</p>
      <div class="paper-links">
        ${primaryBtns}
        ${link('https://doi.org/' + p.doi, 'Journal article')}
        ${link(modulePage(p.file), 'Lean module')}
        ${link(`${repo}/blob/main/${p.notes}`, 'Errata and proof notes')}
      </div>
    </header>

    <details class="paper-map-details" id="${esc(p.key)}-map">
      <summary>
        <span>Browse all ${count} published entries${companionCount ? ` (+${companionCount} companion)` : ''} in publication order</span>
        <span class="paper-map-hint">Expand theorem table</span>
      </summary>
      <div class="paper-layout">
        <aside class="paper-index" aria-label="Sections of ${esc(p.title)}">
          <h4>${count} published entries</h4>
          ${sections.map(s => `<a href="#${s.id}"><span>${esc(s.section)}</span>${esc(s.title)}</a>`).join('')}
          ${companion ? `<a class="paper-extra" href="#${companion.id}">Companion</a>` : ''}
        </aside>
        <div class="paper-results">
          ${sections.map(s => `<section><h4 id="${s.id}">${esc(s.section)} · ${esc(s.title)}</h4>${table(p, s)}</section>`).join('')}
          ${companion ? `<section class="paper-companion">
            <h4 id="${companion.id}">Companion · ${esc(companion.title)}</h4>
            <p>${esc(companion.description)} ${link(companion.url, 'Preprint')}</p>
            ${table(p, companion)}
          </section>` : ''}
        </div>
      </div>
    </details>

    <details class="paper-cite-details">
      <summary>Cite this paper (BibTeX)</summary>
      ${codebox('BibTeX', bibtex(p), '', 'plain')}
    </details>
  </article>`
}

export function papers(data) {
  const maps = paperMaps(data)
  const coreCount = maps.length
  const extCount = external.length
  const totalCount = coreCount + extCount

  const tagCounts = new Map()
  for (const p of [...maps, ...external]) {
    for (const t of p.tags ?? []) {
      tagCounts.set(t, (tagCounts.get(t) ?? 0) + 1)
    }
  }
  const sortedTags = [...tagCounts.entries()].sort((a, b) => b[1] - a[1] || a[0].localeCompare(b[0]))

  const toolbar = `<div class="papers-controls" role="search" aria-label="Filter papers">
    <div class="papers-toolbar">
      <input type="search" id="paper-filter" placeholder="Filter by title, author, subject, or Lean API…" aria-label="Filter papers">
      <div class="papers-filter-tabs" role="group" aria-label="Paper category">
        <button type="button" class="filter-tab is-active" data-filter="all" aria-pressed="true">All <span>${totalCount}</span></button>
        <button type="button" class="filter-tab" data-filter="core" aria-pressed="false">Core audited <span>${coreCount}</span></button>
        ${extCount ? `<button type="button" class="filter-tab" data-filter="community" aria-pressed="false">Community <span>${extCount}</span></button>` : ''}
      </div>
      <span class="papers-count" id="paper-count" aria-live="polite">Showing ${totalCount} of ${totalCount} papers</span>
    </div>
    ${sortedTags.length ? `<div class="papers-topic-bar" role="group" aria-label="Filter by subject">
      <span class="topic-label">Subjects:</span>
      <button type="button" class="topic-chip is-active" data-topic="all" aria-pressed="true">All subjects</button>
      ${sortedTags.map(([tag, n]) =>
        `<button type="button" class="topic-chip" data-topic="${esc(tag.toLowerCase())}" aria-pressed="false">${esc(tag)} <span>${n}</span></button>`
      ).join('')}
    </div>` : ''}
  </div>`

  return layout(data, 'papers', 'Formalized papers',
    'Browse core papers audited inside GameTheoryLib alongside community formalizations with interactive Audit Reports and Blueprint Graphs.',
    `<div class="wrap page"><div class="papers-top-row">${papersSwitch('papers')}<a class="button primary" href="#share">Submit a paper ↓</a></div>${toolbar}
    <section class="papers-group" id="core" data-paper-section="core">
      <div class="paper-group-head">
        <h2>Core library papers</h2>
        <p>Built and audited inside <code>GameTheoryLib</code> on every commit (zero <code>sorry</code>, standard axioms only). Open the Audit Report or expand any card to browse results in publication order.</p>
      </div>
      <div class="paper-core-list">${maps.map(article).join('')}</div>
    </section>
    ${externalPapers(undefined, data)}
    <div class="papers-empty" id="papers-empty" hidden>
      <p>No papers match your current filters.</p>
      <button type="button" class="button" id="papers-reset">Reset filters</button>
    </div>
    ${shareBox()}</div>`, ['papers'], { path: 'papers.html' })
}

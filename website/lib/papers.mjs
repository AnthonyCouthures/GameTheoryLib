import { codebox, esc, formatDoc, graph, icon, layout, link, modulePage, page, repo } from './html.mjs'
import { papersSwitch } from './formalize.mjs'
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
      <td><a href="${graph(d)}" aria-label="Proof graph for ${esc(label)}" target="_blank" rel="noopener">Graph ${icon('north', 12)}</a></td>
    </tr>`).join('')}</tbody></table>`
}

function article(p) {
  const { companion, sections } = p
  const count = sections.reduce((n, s) => n + s.rows.length, 0)
  return `<article class="paper" id="${p.key}">
    <header class="paper-heading">
      <div class="paper-source">${esc(p.key)} · ${esc(p.journal)} ${p.volume}(${p.number}), ${p.pages} (${p.year})</div>
      <h2>${esc(p.title)}</h2>
      <p class="paper-authors">${esc(p.authors.join(' · '))}</p>
      <p>${esc(p.overview)}</p>
      <div class="paper-links">
        ${link('https://doi.org/' + p.doi, 'Journal article')}
        ${link(modulePage(p.file), 'Lean module')}
        ${link(`${repo}/blob/main/${p.notes}`, 'Errata and proof notes')}
      </div>
      <details><summary>Cite this paper</summary>${codebox('BibTeX', bibtex(p), '', 'plain')}</details>
    </header>
    <div class="paper-layout">
      <aside class="paper-index" aria-label="Sections of ${esc(p.title)}">
        <h3>${count} published entries</h3>
        ${sections.map(s => `<a href="#${s.id}"><span>${esc(s.section)}</span>${esc(s.title)}</a>`).join('')}
        ${companion ? `<a class="paper-extra" href="#${companion.id}">Companion</a>` : ''}
      </aside>
      <div class="paper-results">
        ${sections.map(s => `<section><h3 id="${s.id}">${esc(s.section)} · ${esc(s.title)}</h3>${table(p, s)}</section>`).join('')}
        ${companion ? `<section class="paper-companion">
          <h3 id="${companion.id}">Companion · ${esc(companion.title)}</h3>
          <p>${esc(companion.description)} ${link(companion.url, 'Preprint')}</p>
          ${table(p, companion)}
        </section>` : ''}
      </div>
    </div>
  </article>`
}

export function papers(data) {
  const maps = paperMaps(data)
  const index = maps.length > 1 ? `<ul class="refs">${maps.map(p =>
    `<li><a href="#${p.key}">${esc(p.title)} (${p.year})</a></li>`).join('')}</ul>` : ''
  return layout(data, 'papers', 'Formalized papers',
    'Follow a paper in publication order. Open a result for the Lean statement or its graph for the proof dependencies.',
    `<div class="wrap page">${papersSwitch('papers')}${index}${maps.map(article).join('')}
    <aside class="paper-invite"><h2>Add your paper</h2>
      <p>Have you formalized a paper with GameTheoryLib? Open a pull request to list it here, with one entry per numbered result.</p>
      <div class="paper-links">${link('formalize.html', 'Formalize your paper')}${link(`${repo}/blob/main/website/README.md#adding-a-formalized-paper`, 'How to list a paper')}</div>
    </aside></div>`, [], { path: 'papers.html' })
}

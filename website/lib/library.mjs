import { codebox, count, crumb, esc, graph, head, highlight, icon, layout, link, modulePage, page, refs, source } from './html.mjs'

const libraryCrumb = '<a href="library.html">Library</a>'
const sourceLabel = d => `${d.file.label}.lean · ${d.line}${d.line === d.end ? '' : '–' + d.end}`

export function searchIndex({ chapters, items }) {
  return [
    ...chapters.map(m => [m.title ?? m.label, m.name, 'Module', modulePage(m), m.summary]),
    ...items.map(d => [d.title, d.id, d.kind, page(d), d.summary]),
  ]
}

function listing(items, chapters) {
  function filter(id, label, options) {
    return `<select id="${id}" aria-label="${label}"><option value="">All ${label}</option>${options.map(o =>
      `<option>${esc(o)}</option>`).join('')}</select>`
  }
  return `<div class="filters">
    <label>${icon('search')}<input id="query" placeholder="Filter by topic or Lean name…" type="search" aria-label="Filter declarations"></label>
    ${chapters ? filter('modules', 'modules', chapters.map(m => m.label)) : ''}
    ${filter('kinds', 'kinds', [...new Set(items.map(d => d.kind))])}</div>
    <div class="found"><span aria-live="polite">${count(items.length, 'declaration')}</span><button hidden id="clear">Clear filters</button></div>
    <ul class="entries">${items.map(d => `<li data-module="${esc(d.file.label)}" data-kind="${esc(d.kind)}" data-id="${esc(d.id)}">
      <a href="${page(d)}">
      <div class="meta"><span class="tag ${d.kind}">${esc(d.kind)}</span>${chapters ? esc(d.file.label) : ''}</div>
      <div><h3>${esc(d.title)}</h3><code>${esc(d.name)}</code><p>${esc(d.summary)}</p></div>${icon('arrow')}</a>
      </li>`).join('')}</ul>
    <p id="empty" hidden>No matching declarations. Try a shorter search or clear the filters.</p>`
}

export function library(data) {
  const title = 'Library'
  const text = 'Find a result by topic or Lean name, inspect its assumptions, and follow the proof to its source.'
  return layout(data, 'library', title, text, `<div class="wrap page">
    ${head(title, text)}
    <div class="columns"><div>${listing(data.chapters.flatMap(m => m.items), data.chapters)}</div>
    <aside><h3>Browse by module</h3>
      <ul class="refs">${data.chapters.map(m => `<li><a href="${modulePage(m)}">${esc(m.label)} <span>${m.items.length}</span></a></li>`).join('')}</ul>
      <h3>Using the library</h3><p><code>import Lean4Games</code> brings in Dominance and Improvement. Import Examples separately for the six-outcome game.</p>
      ${link('start.html', 'Get started')} ${link('dependencies.html#modules', 'Module imports', 'graph')}
    </aside></div></div>`)
}

function importList(data, m) {
  return m.imports.map(name => {
    const local = data.files.find(f => f.name === name)
    const href = local ? modulePage(local) : name.startsWith('Mathlib.') ?
      `https://leanprover-community.github.io/mathlib4_docs/${name.replaceAll('.', '/')}.html` :
      `https://github.com/gametheoryinlean/EconCSLib/blob/${data.econ}/${name.replaceAll('.', '/')}.lean`
    return `<li><a href="${href}"><code>${esc(name)}</code>${icon(local ? 'arrow' : 'north', 14)}</a></li>`
  }).join('')
}

export function moduleInfo(data, m) {
  const title = m.title ?? m.label
  const intro = m.intro ?? (m.name === 'Lean4Games' ? 'The main import collects the reusable results. Examples have a separate import.' : m.name)
  return layout(data, 'library', title, intro, `<div class="wrap page">
    ${head(title, intro, crumb(libraryCrumb, 'Module'))}
    ${m.label === 'Examples' ? `<p class="walk-link">${link('examples.html', 'Walk through the game')}</p>` : ''}
    <div class="columns"><div>
    ${codebox(m.path, 'import ' + m.name, source(m))}
    ${m.items.length ? listing(m.items) : `<h2>Modules</h2><ul class="refs">${importList(data, m)}</ul>`}
    </div><aside>
    <h3>Direct imports</h3><ul class="refs">${importList(data, m)}</ul>
    ${link('dependencies.html#modules', 'Module graph', 'graph')}
    ${link(source(m), 'Lean source', 'code')}</aside></div></div>`)
}

// Line numbers in the pinned EconCSLib revision.
const foundations = {
  'StrategicGame': ['Basic', 33],
  'StrategicGame.Profile': ['Basic', 49],
  'StrategicGame.deviate': ['Basic', 53],
  'StrategicGame.Profile.deviate_same': ['Basic', 75],
  'StrategicGame.Profile.deviate_of_ne': ['Basic', 81],
  'StrategicGame.Survives': ['IESDS', 40],
  'StrategicGame.Survives.prev': ['IESDS', 49],
  'StrategicGame.Survives.mono': ['IESDS', 54],
  'StrategicGame.IsNashEquilibrium.survives': ['IESDS', 65],
  'StrategicGame.IsDominanceSolvable': ['IESDS', 88],
  IsNashEquilibrium: ['NashEquilibrium', 28],
}

function external(data, d) {
  const rows = d.external.flatMap(id => {
    const loc = foundations[id]
    if (!loc && id !== 'Finset.exists_max_image') return []
    const href = loc ? `https://github.com/gametheoryinlean/EconCSLib/blob/${data.econ}/EconCSLib/GameTheory/StrategicGame/${loc[0]}.lean#L${loc[1]}`
      : 'https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Finset/Max.html#Finset.exists_max_image'
    return `<li><a href="${href}"><code>${esc(id).replaceAll('.', '.<wbr>')}</code>${icon('north', 14)}</a></li>`
  })
  return rows.length ? `<h3>Selected external references</h3><ul class="refs">${rows.join('')}</ul>` : ''
}

export function declaration(data, d) {
  const isThm = d.kind === 'Theorem'
  const snippet = d.file.source.split('\n').slice(d.line - 1, d.end).join('\n')
  const relation = (label, items) => `<h3>${label}</h3>${items.length ? refs(items) : '<p>None in the catalog.</p>'}`
  return layout(data, 'library', d.title, d.summary, `<div class="wrap page">
    ${head(d.title, d.summary, crumb(libraryCrumb, `<a href="${modulePage(d.file)}">${esc(d.file.label)}</a>`, d.kind))}
    <div class="columns"><article>
    <div class="identifier"><code>${esc(d.id)}</code><button class="copy" aria-label="Copy Lean name">${icon('copy', 15)}<span>Copy</span></button></div>
    ${d.explanation ? `<h2>${isThm ? 'Proof idea' : 'Interpretation'}</h2><p>${esc(d.explanation)}</p>` : ''}
    <h2>${isThm ? 'Formal statement' : 'Lean type'}</h2>
    ${codebox('With parameters', d.type)}
    <h2>Lean source</h2>
    ${codebox(sourceLabel(d), snippet, source(d.file, d.line))}
    ${link(source(d.file, d.line), 'Read in context', 'code')}
    </article>
    <aside>${link(graph(d), 'Dependency graph', 'graph')}
      ${d.file.label === 'Examples' ? link('examples.html', 'Interactive example') : ''}
      ${relation('Depends on', d.dependencies)}${relation('Used by', d.usedBy)}
      ${external(data, d)}
      <h3>Axioms</h3><p class="${d.unexpected.length ? 'warning' : ''}">${esc(d.axioms.join(', ') || 'None')}</p>
      ${isThm ? link('progress.html#audit', 'Verification details') : ''}
    </aside></div></div>`)
}

export function sourcePage(data, f) {
  const path = f.path
  const back = f.name === 'Audit' ? '<a href="progress.html">Progress</a>' : `<a href="${modulePage(f)}">${esc(f.label)}</a>`
  let inComment = false
  const lines = f.source.trimEnd().split('\n').map((line, i) => {
    const n = i + 1
    if (line.startsWith('/-')) inComment = true
    const body = inComment ? `<span class="comment">${esc(line)}</span>` : highlight(line)
    if (line.includes('-/')) inComment = false
    return `<span class="line" id="L${n}"><a href="#L${n}" aria-label="Line ${n}">${n}</a>${body}</span>`
  })
  return layout(data, 'library', path, 'Lean source for ' + path, `<div class="wrap page">
    ${crumb(back, 'Lean source')}<div class="source-title"><h1 class="path">${esc(path)}</h1>
    <a class="link" href="${encodeURIComponent(f.name)}.lean" download="${esc(path.split('/').at(-1))}">${icon('code')} Download .lean</a></div>
    <div class="source-grid"><pre class="source" tabindex="0"><code>${lines.join('\n')}</code></pre>
    <aside><h3>Declarations</h3>${refs(f.items)}</aside></div></div>`)
}

import { esc, head, icon, layout, link, modulePage, page, refs, source } from './html.mjs'

// Hints move nodes within a rank. The rank and the edges themselves come from Lean.
const order = ['mono', 'bestReply_survives_succ', 'deviate_bestReply_survives',
  'existsUnique_nash_of_bestReplies', 'existsUnique_nash_of_dominanceSolvable',
  'survives', 'nash_eq_of_dominanceSolvable', 'column_after_two', 'solvable',
  'row_after_one', 'exit_left_nash', 'Improves', 'isNash_iff_no_improvement',
  'no_exit_left_improvement', 'improvement_cycle']
function diagram(nodes) {
  const ids = new Set(nodes.map(d => d.id))
  const parents = d => d.dependencies.filter(p => ids.has(p.id))
  const levels = new Map()
  const ancestors = new Map()
  function depth(d) {
    if (!levels.has(d)) {
      const deps = parents(d)
      levels.set(d, 1 + Math.max(-1, ...deps.map(depth)))
      ancestors.set(d, new Set(deps.flatMap(p => [p, ...ancestors.get(p)])))
    }
    return levels.get(d)
  }
  const rows = []
  for (const d of nodes) (rows[depth(d)] ??= []).push(d)
  // Omit shortcuts only in the overview. The inspector retains every direct edge.
  const uses = d => parents(d).filter(p => !parents(d).some(q => ancestors.get(q).has(p)))
  // Reserve space for edges spanning multiple ranks, so they never pass behind a node.
  for (const d of nodes) {
    for (const p of uses(d)) {
      for (let i = depth(p) + 1; i < depth(d); i++) {
        rows[i].push({ via: p.id + ':' + d.id, name: p.name, target: d.name })
      }
    }
  }
  // Keep long edges in source order. When they branch, follow the order of the targets.
  for (const row of rows) row.sort((a, b) => order.indexOf(a.name) - order.indexOf(b.name)
    || order.indexOf(a.target) - order.indexOf(b.target))
  return `<div class="diagram">
    <svg aria-hidden="true"><defs><marker id="tip-${nodes[0].kind}" markerWidth="7" markerHeight="7" refX="6" refY="3" orient="auto"><path fill="context-stroke" d="M0 0 6 3 0 6Z"/></marker></defs></svg>
    ${rows.map(row => `<div class="rank">${row.map(d => d.via ? `<span data-via="${esc(d.via)}"></span>` :
      `<a class="node" href="#${esc(d.id)}" data-uses="${esc(uses(d).map(p => p.id).join(' '))}">
        <small>${esc(d.file.label)}</small>${esc(d.title)}</a>`).join('')}</div>`).join('')}</div>`
}

function details(d) {
  const module = d.kind === 'Module'
  function group(title, list) {
    return `<h4>${title}</h4>${list.length ? list.map(dep =>
      `<a href="#${esc(dep.id)}">${esc(dep.title)} ${icon('arrow', 14)}</a>`).join('') : '<p>None in the catalog.</p>'}`
  }
  return `<section data-detail="${esc(d.id)}" hidden>
    <div class="eyebrow">${esc(d.kind)}</div><h2>${esc(d.title)}</h2>
    <p>${esc(d.summary)}</p>
    ${link(module ? modulePage(d.file) : page(d), module ? 'Open module' : 'Read declaration')}
    ${link(source(d.file, d.line), 'Lean source', 'code')}
    ${group(module ? 'Imports' : 'Depends on', d.dependencies)}${group(module ? 'Imported by' : 'Used by', d.usedBy)}
    </section>`
}

export function dependencies(data) {
  const title = 'Dependency graph'
  const intro = 'Follow arrows from prerequisites to results. Select a node to see its proof and references.'
  const proofs = data.items.filter(d => d.kind === 'Theorem' || d.id === 'Lean4Games.Improves')
  const modules = data.files.map(file => ({ id: 'module-' + file.name, name: file.name, title: file.label,
    file: { ...file, label: 'Module' }, summary: file.summary ?? 'The main import for the reusable theorems.', kind: 'Module' }))
  for (const m of modules) {
    m.dependencies = modules.filter(f => m.file.imports.includes(f.name))
    m.usedBy = modules.filter(f => f.file.imports.includes(m.name))
  }
  const options = data.items.map(d => `<option value="${esc(d.id)}">${esc(d.file.label)} · ${esc(d.title)}</option>`)
  return layout(data, 'dependencies', title, intro, `<div class="wrap page graph-page">
    ${head(title, intro)}
    <div class="map-tools"><div class="switch"><a href="#proofs">Results</a><a href="#modules">Module imports</a></div>
    <select aria-label="Focus declaration" id="focus"><option value="proofs">Find a declaration…</option>${options.join('')}</select></div>
    <div class="map-area">
      <div class="map"><div data-view="proofs">${diagram(proofs)}</div>
       <div data-view="modules" hidden>${diagram(modules)}</div>
       <div data-view="local" hidden></div></div>
      <aside class="inspector" aria-live="polite">
        <section data-detail="proofs"><h2>Results</h2><p>The map connects theorems and the improvement relation. An arrow means the result uses the earlier declaration in its type or proof.</p>
        <p>For clarity, the map omits arrows already implied by a longer path. Select a result to see every direct reference in the catalog.</p>
        <p>Trace equilibrium survival back to the best-reply lemma, or follow it forward to the example.</p>${link('library.html', 'Browse the library')}</section>
        <section data-detail="modules" hidden><h2>Module imports</h2><p>Each arrow indicates a direct import within Lean4Games. The main module brings in the reusable results. Examples imports the main module.</p><p>Open a module to see the external imports too.</p></section>
        ${[...data.items, ...modules].map(details).join('')}
      </aside>
    </div>
    <noscript>${refs(proofs)}</noscript></div>`, ['graph'])
}

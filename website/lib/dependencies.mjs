import { docsIndex, esc, layout, link, modulePage, page, refs, source } from './html.mjs'

function rankOrder(a, b) {
  return (a.order ?? 100) - (b.order ?? 100)
    || (a.file?.order ?? 100) - (b.file?.order ?? 100)
    || (a.file?.name ?? '').localeCompare(b.file?.name ?? '', 'en')
    || (a.line ?? 0) - (b.line ?? 0)
    || a.id.localeCompare(b.id, 'en')
}

function diagram(nodes, viewId) {
  if (!nodes.length) return ''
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
  // Omit shortcuts in the overview; the inspector retains every direct edge.
  const uses = d => parents(d).filter(p => !parents(d).some(q => ancestors.get(q).has(p)))
  // Reserve space for edges spanning multiple ranks so arrows never cross behind a node.
  for (const d of nodes) {
    for (const p of uses(d)) {
      for (let i = depth(p) + 1; i < depth(d); i++) {
        rows[i].push({ via: p.id + ':' + d.id, source: p, target: d })
      }
    }
  }
  const cmp = (a, b) => rankOrder(a.source ?? a, b.source ?? b)
    || (a.target && b.target ? rankOrder(a.target, b.target) : 0)
  for (const row of rows) row.sort(cmp)
  return `<div class="diagram">
    <svg aria-hidden="true"><defs><marker id="tip-${esc(viewId)}" markerWidth="7" markerHeight="7" refX="6" refY="3" orient="auto"><path fill="context-stroke" d="M0 0 6 3 0 6Z"/></marker></defs></svg>
    ${rows.map(row => `<div class="rank">${row.map(d => d.via ? `<span data-via="${esc(d.via)}"></span>` :
      `<a class="node" href="#${esc(d.id)}" data-uses="${esc(uses(d).map(p => p.id).join(' '))}">
        <small>${esc(d.file.label)}</small>${esc(d.title)}</a>`).join('')}</div>`).join('')}</div>`
}

function buildGraphModel(data) {
  const proofs = data.items.filter(d => d.kind === 'Theorem')
  const proofSet = new Set(proofs.map(d => d.id))
  const pillarViews = data.pillars.map(pillar => {
    const owned = proofs.filter(d => d.file.pillar === pillar)
    // Include direct proof prerequisites from other pillars for context.
    const included = new Map(owned.map(d => [d.id, d]))
    for (const d of owned) {
      for (const dep of d.dependencies) {
        if (proofSet.has(dep.id)) included.set(dep.id, dep)
      }
    }
    return { id: 'pillar-' + pillar, pillar, nodes: [...included.values()], owned }
  }).filter(p => p.owned.length)

  const modules = data.files.map(file => ({
    id: 'module-' + file.name,
    name: file.name,
    title: file.label,
    order: file.order,
    file: { ...file, label: 'Module' },
    summary: file.summary ?? 'Module in GameTheoryLib.',
    kind: 'Module',
  }))
  for (const m of modules) {
    m.dependencies = modules.filter(f => m.file.imports.includes(f.name))
    m.usedBy = modules.filter(f => f.file.imports.includes(m.name))
  }
  return { proofs, pillarViews, modules }
}

/** Compact JSON payload for the dependency inspector, avoiding thousands of hidden DOM nodes. */
export function graphData(data) {
  const { pillarViews, modules } = buildGraphModel(data)
  const pillars = {}
  for (const p of pillarViews) pillars[p.id] = [p.pillar, p.owned.length]
  const nodes = {}
  for (const d of data.items) {
    nodes[d.id] = [
      d.kind,
      d.title,
      d.summary,
      page(d),
      source(d.file, d.line),
      d.dependencies.map(p => p.id),
      d.usedBy.map(u => u.id),
    ]
  }
  for (const m of modules) {
    nodes[m.id] = [
      'Module',
      m.title,
      m.summary,
      modulePage(m.file),
      source(m.file),
      m.dependencies.map(p => p.id),
      m.usedBy.map(u => u.id),
    ]
  }
  return { pillars, nodes }
}

export function dependencies(data) {
  const title = 'Dependency graph'
  const intro = 'Follow arrows from prerequisites to results. Filter by library pillar or select any node to trace its proof and jump directly into API docs.'
  const { proofs, pillarViews, modules } = buildGraphModel(data)

  const optgroups = data.chapters.map(m =>
    `<optgroup label="${esc(m.label)}">${m.items.map(d =>
      `<option value="${esc(d.id)}">${esc(d.title)}</option>`).join('')}</optgroup>`)
  const defaultNode = proofs.at(-1)?.id ?? data.items[0]?.id ?? 'proofs'

  return layout(data, 'dependencies', title, intro, `<div class="wrap page graph-page">
    <div class="map-tools">
      <div class="switch"><a href="#proofs">Results</a><a href="#modules">Module imports</a></div>
      <div class="map-filters">
        <select aria-label="Filter graph by pillar" id="pillar">
          <option value="proofs">All pillars</option>
          ${pillarViews.map(p => `<option value="${esc(p.id)}">${esc(p.pillar)} (${p.owned.length})</option>`).join('')}
        </select>
        <select aria-label="Focus declaration" id="focus">
          <option value="proofs">Find a declaration…</option>
          ${optgroups.join('')}
        </select>
      </div>
    </div>
    <div class="map-area" data-default="${esc(defaultNode)}">
      <div class="map">
        <div data-view="proofs">${diagram(proofs, 'proofs')}</div>
        ${pillarViews.map(p => `<div data-view="${esc(p.id)}" hidden>${diagram(p.nodes, p.id)}</div>`).join('')}
        <div data-view="modules" hidden>${diagram(modules, 'modules')}</div>
        <div data-view="local" hidden></div>
      </div>
      <aside class="inspector" aria-live="polite">
        <section><h2>All results</h2><p>The map connects theorems across all pillars. An arrow means a result uses an earlier declaration in its type or proof.</p>
        <p>Use the pillar filter to inspect one subject area with its direct prerequisites, or select a node to trace its proof chain.</p>${link(docsIndex, 'Browse API docs')}</section>
      </aside>
    </div>
    <noscript>${refs(proofs, { showArrows: false })}</noscript></div>`, ['graph-data', 'graph'], { path: 'dependencies.html', eyebrow: 'Interactive proof & import map' })
}

import { esc, icon, layout, modulePage, page, refs, source } from './html.mjs'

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
        rows[i].push({ source: p, target: d })
      }
    }
  }
  const cmp = (a, b) => rankOrder(a.source ?? a, b.source ?? b)
    || (a.target && b.target ? rankOrder(a.target, b.target) : 0)
  for (const row of rows) row.sort(cmp)
  // Use node positions in this view's DOM order for routing markers (see indexView in graph.js).
  const positions = new Map(rows.flat().filter(d => !d.source).map((d, i) => [d.id, i]))
  const viaKey = d => positions.get(d.source.id) + ':' + positions.get(d.target.id)
  return `<div class="diagram">
    <svg aria-hidden="true"><defs><marker id="tip-${esc(viewId)}" markerWidth="7" markerHeight="7" refX="6" refY="3" orient="auto"><path fill="context-stroke" d="M0 0 6 3 0 6Z"/></marker></defs></svg>
    ${rows.map(row => `<div class="rank">${row.map(d => d.source ? `<span data-via="${viaKey(d)}"></span>` :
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
  const groups = data.chapters.map(m => [m.label, m.items.map(d => d.id)])
  return { pillars, nodes, groups }
}

export function dependencies(data) {
  const title = 'Dependency graph'
  const intro = 'Interactive module imports and theorem proof chains for GameTheoryLib.'
  const { proofs, pillarViews, modules } = buildGraphModel(data)
  const defaultNode = proofs.at(-1)?.id ?? data.items[0]?.id ?? 'proofs'

  return layout(data, 'dependencies', title, intro, `<header class="graph-bar">
    <div class="graph-bar-left">
      <a class="brand" href="index.html"><img width="24" height="24" src="mark.svg" alt="">GameTheoryLib</a>
      <h1 class="sr-only">Dependency graph</h1>
      <div class="switch"><a href="#modules">Modules</a><a href="#proofs">Proofs</a></div>
      <select aria-label="Filter graph by pillar" id="pillar">
        <option value="proofs">All pillars</option>
        ${pillarViews.map(p => `<option value="${esc(p.id)}">${esc(p.pillar)} (${p.owned.length})</option>`).join('')}
      </select>
      <select aria-label="Focus declaration" id="focus">
        <option value="modules">Find a declaration…</option>
      </select>
    </div>
    <div class="graph-bar-right">
      <div class="zoom-tools" aria-label="Graph zoom controls">
        <button type="button" id="zoom-out" aria-label="Zoom out" title="Zoom out">−</button>
        <button type="button" id="zoom-fit" title="Fit graph to view">Fit</button>
        <button type="button" id="zoom-in" aria-label="Zoom in" title="Zoom in">+</button>
      </div>
      <button id="search" class="graph-search" aria-label="Search the library" aria-keyshortcuts="/" title="Search (/)">${icon('search', 16)}</button>
    </div>
  </header>
  <main id="main" class="graph-stage">
    <div class="map-area" data-default="${esc(defaultNode)}">
      <div class="map">
        <div data-view="proofs">${diagram(proofs, 'proofs')}</div>
        ${pillarViews.map(p => `<div data-view="${esc(p.id)}" hidden>${diagram(p.nodes, p.id)}</div>`).join('')}
        <div data-view="modules" hidden>${diagram(modules, 'modules')}</div>
        <div data-view="local" hidden></div>
      </div>
      <aside class="inspector" aria-live="polite" hidden></aside>
    </div>
    <noscript>${refs(proofs, { showArrows: false })}</noscript>
  </main>`, ['graph-data', 'graph'], { path: 'dependencies.html', canvas: true })
}

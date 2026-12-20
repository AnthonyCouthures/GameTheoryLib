import { esc, icon, layout, modulePage, page, refs, source } from './html.mjs'
import { modules as moduleNotes, pillarMeta } from './notes.mjs'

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

const pillarAccents = {
  MathlibExtras: '#2b6cb0',
  NormalForm: '#9c1963',
  Dynamic: '#4d227a',
  ExtensiveForm: '#7b2c6f',
  Repeated: '#321963',
  Examples: '#9a5b13',
}

function subgroupOf(fileName, pillar) {
  const prefix = `GameTheoryLib.${pillar}.`
  if (!fileName.startsWith(prefix)) return ''
  const rest = fileName.slice(prefix.length)
  const parts = rest.split('.')
  return parts.length > 1 ? parts[0] : ''
}

function humanizeSegment(seg) {
  if (seg === 'PiL2') return 'PiL2'
  if (seg === 'StdSimplex') return 'Standard simplex'
  if (seg === 'Defs') return 'Core definitions'
  const words = seg
    .replace(/([a-z0-9])([A-Z])/g, '$1 $2')
    .replace(/([A-Z]+)([A-Z][a-z])/g, '$1 $2')
    .split(/\s+/)
  const keepCaps = new Set(['VI', 'LP', 'LQ', 'Nash', 'Kuhn', 'Shapley', 'Stackelberg', 'Hodge', 'Schur', 'Markov', 'Bellman', 'Blackwell', 'Radner', 'Sion', 'PiL2'])
  return words.map((w, i) => (i === 0 || keepCaps.has(w) ? w : w.toLowerCase())).join(' ')
}

function shortModuleLabel(file, role, subgroup) {
  const curated = moduleNotes[file.name]?.title
  if (curated) return curated
  const segs = file.name.split('.')
  if (role === 'umbrella') return segs.length === 1 ? 'GameTheoryLib (root)' : `${segs.at(-1)} (umbrella)`
  const leaf = segs.at(-1)
  return humanizeSegment(leaf)
}

function buildArchitecture(data, modules) {
  const byName = new Map(data.files.map(f => [f.name, f]))
  const meta = {}
  const umbrellas = []
  const examples = []
  const theoryByPillar = new Map()

  for (const m of modules) {
    const f = m.file
    const isUmbrella = f.items.length === 0
    const role = isUmbrella ? 'umbrella' : f.pillar === 'Examples' ? 'example' : 'theory'
    const defs = f.items.filter(d => d.kind !== 'Theorem').length
    const theorems = f.items.filter(d => d.kind === 'Theorem').length
    const subgroup = role === 'theory' ? subgroupOf(f.name, f.pillar) : ''
    const shortLabel = shortModuleLabel(f, role, subgroup)
    meta[m.id] = {
      name: f.name,
      shortName: f.name.replace(/^GameTheoryLib\./, ''),
      label: m.title,
      shortLabel,
      pillar: f.pillar,
      role,
      subgroup,
      defs,
      theorems,
    }
    if (role === 'umbrella') {
      umbrellas.push({
        id: m.id,
        name: f.name,
        label: m.title,
        pillar: f.pillar,
        reexports: m.dependencies.map(d => d.id),
      })
    } else if (role === 'example') {
      const touched = new Set()
      for (const imp of f.imports) {
        const target = byName.get(imp)
        if (target && target.items.length > 0 && target.pillar !== 'Examples') {
          touched.add(target.pillar)
        }
      }
      examples.push({
        id: m.id,
        label: m.title,
        pillars: [...touched],
      })
    } else {
      if (!theoryByPillar.has(f.pillar)) theoryByPillar.set(f.pillar, [])
      theoryByPillar.get(f.pillar).push(m)
    }
  }

  // Compute cross-pillar theory edges (directed: imported pillar -> importing pillar).
  const crossMap = new Map()
  const pillarParents = new Map([...theoryByPillar.keys()].map(p => [p, new Set()]))
  for (const [pillar, mods] of theoryByPillar) {
    for (const m of mods) {
      for (const dep of m.dependencies) {
        const depMeta = meta[dep.id]
        if (!depMeta || depMeta.role !== 'theory' || depMeta.pillar === pillar) continue
        const key = `${depMeta.pillar}->${pillar}`
        if (!crossMap.has(key)) crossMap.set(key, { from: depMeta.pillar, to: pillar, pairs: [] })
        crossMap.get(key).pairs.push([dep.id, m.id])
        pillarParents.get(pillar).add(depMeta.pillar)
      }
    }
  }

  // Topological layer per theory pillar so foundations sit at Layer 0, core at Layer 1, extensions at Layer 2+.
  const layerMemo = new Map()
  function pillarLayer(p, stack = new Set()) {
    if (layerMemo.has(p)) return layerMemo.get(p)
    if (stack.has(p)) return 0
    stack.add(p)
    const ps = [...(pillarParents.get(p) ?? [])]
    const lvl = ps.length ? 1 + Math.max(...ps.map(q => pillarLayer(q, stack))) : 0
    layerMemo.set(p, lvl)
    return lvl
  }

  const pillars = [...theoryByPillar.entries()].map(([id, mods]) => {
    const info = pillarMeta[id] ?? { title: id, summary: `Lean modules in the ${id} pillar.` }
    const sorted = [...mods].sort(rankOrder)
    const subgroups = [...new Set(sorted.map(m => meta[m.id].subgroup).filter(Boolean))]
    return {
      id,
      title: info.title,
      summary: info.summary,
      layer: pillarLayer(id),
      color: pillarAccents[id] ?? '#4d227a',
      modules: sorted.map(m => m.id),
      subgroups,
      defs: sorted.reduce((n, m) => n + meta[m.id].defs, 0),
      theorems: sorted.reduce((n, m) => n + meta[m.id].theorems, 0),
    }
  }).sort((a, b) => a.layer - b.layer || b.modules.length - a.modules.length || a.title.localeCompare(b.title, 'en'))

  const crossEdges = [...crossMap.values()]
    .sort((a, b) => b.pairs.length - a.pairs.length || a.from.localeCompare(b.from, 'en'))

  examples.sort((a, b) => a.label.localeCompare(b.label, 'en'))
  umbrellas.sort((a, b) => (a.name === 'GameTheoryLib' ? -1 : b.name === 'GameTheoryLib' ? 1 : a.name.localeCompare(b.name, 'en')))

  return { pillars, crossEdges, examples, umbrellas, meta, accents: pillarAccents }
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
  const arch = buildArchitecture(data, modules)
  return { proofs, pillarViews, modules, arch }
}

/** Compact JSON payload for the dependency inspector & architecture view, avoiding huge hidden DOM. */
export function graphData(data) {
  const { pillarViews, modules, arch } = buildGraphModel(data)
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
  return { pillars, nodes, groups, arch }
}

export function dependencies(data) {
  const title = 'Dependency graph'
  const intro = 'Interactive module architecture and theorem proof chains for GameTheoryLib.'
  const { proofs, pillarViews } = buildGraphModel(data)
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
        <div data-view="modules" class="arch-view" hidden></div>
        <div data-view="local" hidden></div>
      </div>
      <aside class="inspector" aria-live="polite" hidden></aside>
    </div>
    <noscript>${refs(proofs, { showArrows: false })}</noscript>
  </main>`, ['graph-data', 'graph'], { path: 'dependencies.html', canvas: true })
}

import { execFileSync } from 'node:child_process'
import { lanePath, orderRows } from './lanes.mjs'
import { linkFindings } from './references.mjs'
import { getFindings } from './render-readme.mjs'
import { declarationAudit, indexInspection, readableStatement, reportAudit, verifyWitness } from './verification.mjs'

export { STANDARD_AXIOMS } from './verification.mjs'

/** Classical Lean blueprint palette (definitions = box, theorems = ellipse). */
export const STATUS_STYLE = {
  proved: {
    label: 'Proved as stated',
    short: 'Proved',
    fill: '#9cec8b',
    stroke: '#1a7f37',
    ink: '#0b3d1a',
    darkFill: '#1b4332',
    darkStroke: '#52b788',
    darkInk: '#d8f3dc',
    dashed: false,
    tikzFill: 'bpProvedFill',
    tikzStroke: 'bpProvedStroke',
  },
  fixed: {
    label: 'Proved (corrected / extra hypothesis)',
    short: 'Fixed',
    fill: '#fde68a',
    stroke: '#b45309',
    ink: '#5c2b06',
    darkFill: '#4a3210',
    darkStroke: '#f59e0b',
    darkInk: '#fef3c7',
    dashed: false,
    tikzFill: 'bpFixedFill',
    tikzStroke: 'bpFixedStroke',
  },
  counterexample: {
    label: 'Refuted (counterexample proved)',
    short: 'Counterexample',
    fill: '#fecdd3',
    stroke: '#be123c',
    ink: '#6b0b22',
    darkFill: '#4c1625',
    darkStroke: '#fb7185',
    darkInk: '#ffe4e6',
    dashed: false,
    tikzFill: 'bpCounterFill',
    tikzStroke: 'bpCounterStroke',
  },
  out_of_scope: {
    label: 'Not formalized / out of scope',
    short: 'Out of scope',
    fill: '#f8fafc',
    stroke: '#64748b',
    ink: '#475569',
    darkFill: '#231e2b',
    darkStroke: '#8d8299',
    darkInk: '#c4bacc',
    dashed: true,
    tikzFill: 'bpScopeFill',
    tikzStroke: 'bpScopeStroke',
  },
  library: {
    label: 'GameTheoryLib foundation',
    short: 'GameTheoryLib',
    fill: '#f0eaf7',
    stroke: '#4d227a',
    ink: '#321963',
    darkFill: '#2e2340',
    darkStroke: '#c3a6f0',
    darkInk: '#ece6ef',
    dashed: false,
    tikzFill: 'bpLibFill',
    tikzStroke: 'bpLibStroke',
  },
}

const xmlEsc = s => String(s ?? '')
  .replaceAll('&', '&amp;')
  .replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;')
  .replaceAll('"', '&quot;')
  .replaceAll("'", '&#39;')

function shortLibLabel(id) {
  const clean = id.replace(/^GameTheoryLib\./, '')
  const parts = clean.split('.')
  return parts.length <= 2 ? clean : parts.slice(-2).join('.')
}

export function gtlDocsUrl(id, docsBase = 'https://gametheorylib.org/docs/') {
  const base = docsBase.endsWith('/') ? docsBase : docsBase + '/'
  return `${base}index.html`
}

export function gtlBlueprintUrl(label, blueprintBase = 'https://gametheorylib.org/blueprint/') {
  const base = blueprintBase.endsWith('/') ? blueprintBase : blueprintBase + '/'
  return label
    ? `${base}dep_graph_document.html#statement=${encodeURIComponent(label)}`
    : `${base}dep_graph_document.html`
}

function normalizeKind(raw) {
  const s = String(raw ?? 'theorem').toLowerCase()
  if (s === 'definition' || s === 'def' || s === 'structure' || s === 'assumption' || s === 'type') {
    return 'definition'
  }
  return 'theorem'
}

/**
 * Compute direct reachability from one paper declaration to other tracked paper declarations
 * through any intermediate helper declarations in `inspect.declarations`.
 */
function contractInspectDependencies(declMap, trackedByLeanId) {
  const edges = []
  const libEdges = new Map()
  for (const [leanId, nodeId] of trackedByLeanId) {
    const start = declMap.get(leanId)
    if (!start) continue
    const visited = new Set([leanId])
    const queue = [...(start.usesLocal ?? [])]
    const libs = new Set(start.usesLibrary ?? [])
    while (queue.length) {
      const cur = queue.shift()
      if (visited.has(cur)) continue
      visited.add(cur)
      if (trackedByLeanId.has(cur)) {
        edges.push([trackedByLeanId.get(cur), nodeId])
        // Stop expanding past a tracked milestone so edges follow paper structure.
        continue
      }
      const info = declMap.get(cur)
      if (!info) continue
      for (const next of info.usesLocal ?? []) {
        if (!visited.has(next)) queue.push(next)
      }
      for (const lib of info.usesLibrary ?? []) libs.add(lib)
    }
    libEdges.set(nodeId, [...libs].sort())
  }
  return { edges, libEdges }
}

/** Remove redundant transitive edges (u -> v when a longer path u -> ... -> v exists). */
function transitiveReduction(nodeIds, rawEdges) {
  const unique = new Map()
  for (const [u, v] of rawEdges) {
    if (u === v || !nodeIds.has(u) || !nodeIds.has(v)) continue
    unique.set(`${u}\0${v}`, [u, v])
  }
  const adj = new Map([...nodeIds].map(id => [id, new Set()]))
  for (const [u, v] of unique.values()) adj.get(u).add(v)

  const canReach = (start, target, skipDirect) => {
    const seen = new Set([start])
    const stack = []
    for (const nxt of adj.get(start) ?? []) {
      if (skipDirect && nxt === target) continue
      stack.push(nxt)
    }
    while (stack.length) {
      const cur = stack.pop()
      if (cur === target) return true
      if (seen.has(cur)) continue
      seen.add(cur)
      for (const nxt of adj.get(cur) ?? []) {
        if (!seen.has(nxt)) stack.push(nxt)
      }
    }
    return false
  }

  const reduced = []
  for (const [u, v] of unique.values()) {
    if (!canReach(u, v, true)) reduced.push([u, v])
  }
  return reduced.sort((a, b) => a[0].localeCompare(b[0]) || a[1].localeCompare(b[1]))
}

/** Wrap node label into up to 2–3 balanced lines. */
function wrapLabel(text, maxChars = 20) {
  const words = String(text).trim().split(/\s+/)
  const lines = []
  let cur = ''
  for (const w of words) {
    if (!cur) cur = w
    else if (cur.length + 1 + w.length <= maxChars) cur += ' ' + w
    else {
      lines.push(cur)
      cur = w
    }
  }
  if (cur) lines.push(cur)
  return lines.slice(0, 3)
}

/**
 * Build the complete classical blueprint graph model from `paper.json` and optional `inspect.json`.
 */
export function buildGraph(manifest, inspect = null) {
  const { byId: declMap, unexpectedAxioms } = indexInspection(inspect)
  const findings = getFindings(manifest)
  const { findingsOf } = linkFindings(manifest)

  const nodes = []
  const byId = new Map()
  const trackedByLeanId = new Map()
  const libFilter = manifest.libraryNodes?.length
    ? new Set(manifest.libraryNodes.map(n => typeof n === 'string' ? n : n.id))
    : null
  const libMeta = new Map(
    (manifest.libraryNodes ?? [])
      .filter(n => typeof n === 'object' && n !== null)
      .map(n => [n.id, n])
  )

  for (const [i, r] of (manifest.results ?? []).entries()) {
    const id = r.id || r.leanDecl || r.label.toLowerCase().replace(/[^a-z0-9]+/g, '_')
    if (byId.has(id)) throw new Error('Duplicate paper result: ' + id)
    if (!Object.hasOwn(STATUS_STYLE, r.status) || r.status === 'library') {
      throw new Error(`Invalid paper status for ${id}: ${r.status}`)
    }
    const inspected = r.leanDecl ? declMap.get(r.leanDecl) : null
    const kind = normalizeKind(r.kind ?? inspected?.kind)
    const node = {
      id,
      label: r.label,
      kind,
      status: r.status,
      leanDecl: r.leanDecl ?? null,
      file: r.file ?? (inspected?.module ? inspected.module.replaceAll('.', '/') + '.lean' : null),
      line: r.line ?? inspected?.line ?? null,
      summary: r.summary ?? inspected?.doc?.split(/\n\s*\n/)[0] ?? '',
      statement: r.statement ?? r.summary ?? '',
      leanStatement: inspected ? readableStatement(inspected) : null,
      ...declarationAudit(r.status === 'out_of_scope' ? null : inspected),
      errataIds: findingsOf[i].map(f => findings[f].id),
      isLibrary: false,
      docsUrl: null,
    }
    nodes.push(node)
    byId.set(id, node)
    if (r.leanDecl) trackedByLeanId.set(r.leanDecl, id)
  }

  const rawEdges = []
  const usedLibIds = new Set()

  // 1. Explicit manifest dependencies (supports both `dependsOn` and `uses`).
  for (const r of manifest.results ?? []) {
    const targetId = r.id || r.leanDecl || r.label.toLowerCase().replace(/[^a-z0-9]+/g, '_')
    for (const dep of [...(r.dependsOn ?? []), ...(r.uses ?? [])]) {
      if (byId.has(dep)) rawEdges.push([dep, targetId])
      else if (trackedByLeanId.has(dep)) rawEdges.push([trackedByLeanId.get(dep), targetId])
    }
    for (const libId of r.usesLibrary ?? []) {
      usedLibIds.add(libId)
      rawEdges.push(['lib:' + libId, targetId])
    }
  }

  // 2. Lean-extracted dependencies from InspectPaper.lean.
  if (inspect?.declarations?.length) {
    const { edges, libEdges } = contractInspectDependencies(declMap, trackedByLeanId)
    for (const e of edges) rawEdges.push(e)
    for (const [nodeId, libs] of libEdges) {
      for (const libId of libs) {
        if (libFilter && !libFilter.has(libId)) continue
        // Without an explicit whitelist, skip noisy boilerplate instances and projections.
        if (!libFilter && (/(^|\.)inst[A-Z]/.test(libId) || libId.split('.').length > 4)) continue
        usedLibIds.add(libId)
        rawEdges.push(['lib:' + libId, nodeId])
      }
    }
  }

  // Add GameTheoryLib foundation nodes at the top of the blueprint graph.
  const docsBase = manifest.gtlDocsBase ?? 'https://gametheorylib.org/docs/'
  const blueprintBase = manifest.gtlBlueprintBase ?? 'https://gametheorylib.org/blueprint/'
  const inspectedLibModules = (inspect?.libraryModules && typeof inspect.libraryModules === 'object')
    ? inspect.libraryModules
    : {}
  for (const libId of [...usedLibIds].sort()) {
    const meta = libMeta.get(libId) ?? {}
    const id = 'lib:' + libId
    const fallbackSummary = `Library foundation from GameTheoryLib (${libId}).`
    const libModule = meta.module || inspectedLibModules[libId] || ''
    const node = {
      id,
      label: meta.label ?? shortLibLabel(libId),
      kind: normalizeKind(meta.kind ?? (/^[A-Z]/.test(libId.split('.').at(-1) ?? '') ? 'definition' : 'theorem')),
      status: 'library',
      leanDecl: libId,
      file: null,
      line: null,
      summary: meta.summary ?? fallbackSummary,
      statement: meta.statement ?? meta.summary ?? fallbackSummary,
      ...declarationAudit(declMap.get(libId)),
      errataIds: [],
      isLibrary: true,
      docsUrl: meta.docsUrl ?? (libModule
        ? `${docsBase.endsWith('/') ? docsBase : docsBase + '/'}${libModule.replaceAll('.', '/')}.html#${libId}`
        : gtlDocsUrl(libId, docsBase)),
      blueprintUrl: meta.blueprintUrl ?? gtlBlueprintUrl(meta.blueprintLabel, blueprintBase),
    }
    nodes.push(node)
    byId.set(id, node)
  }

  const nodeIdSet = new Set(nodes.map(n => n.id))
  const edges = transitiveReduction(nodeIdSet, rawEdges)

  // Compute topological ranks (library nodes at rank 0, paper nodes below).
  const preds = new Map(nodes.map(n => [n.id, []]))
  const succs = new Map(nodes.map(n => [n.id, []]))
  for (const [u, v] of edges) {
    succs.get(u).push(v)
    preds.get(v).push(u)
  }

  const rank = new Map()
  const visiting = new Set()
  function computeRank(id) {
    if (rank.has(id)) return rank.get(id)
    if (visiting.has(id)) return 1
    visiting.add(id)
    const node = byId.get(id)
    let r = node.isLibrary ? 0 : (usedLibIds.size ? 1 : 0)
    for (const p of preds.get(id) ?? []) {
      r = Math.max(r, computeRank(p) + 1)
    }
    visiting.delete(id)
    rank.set(id, r)
    return r
  }
  for (const n of nodes) computeRank(n.id)

  // Group into layers and run 2-pass barycenter ordering to reduce crossings.
  const maxRank = Math.max(0, ...rank.values())
  const layers = Array.from({ length: maxRank + 1 }, () => [])
  for (const n of nodes) layers[rank.get(n.id)].push(n)

  const orderIndex = () => {
    const idx = new Map()
    for (const layer of layers) layer.forEach((n, i) => idx.set(n.id, i))
    return idx
  }
  for (let pass = 0; pass < 2; pass++) {
    const idx = orderIndex()
    for (let l = 1; l < layers.length; l++) {
      layers[l].sort((a, b) => {
        const avg = id => {
          const ps = preds.get(id) ?? []
          return ps.length ? ps.reduce((s, p) => s + (idx.get(p) ?? 0), 0) / ps.length : 1e6
        }
        return avg(a.id) - avg(b.id)
      })
    }
    const idx2 = orderIndex()
    for (let l = layers.length - 2; l >= 0; l--) {
      layers[l].sort((a, b) => {
        const avg = id => {
          const ss = succs.get(id) ?? []
          return ss.length ? ss.reduce((s, c) => s + (idx2.get(c) ?? 0), 0) / ss.length : 1e6
        }
        return avg(a.id) - avg(b.id)
      })
    }
  }

  // Assign coordinates for the built-in layered SVG & TikZ renderers.
  const xGap = 28
  const yGap = 56
  const padX = 28
  const padY = 24
  const measured = new Map()
  for (const n of nodes) {
    const lines = wrapLabel(n.label, n.kind === 'definition' ? 22 : 20)
    const longest = Math.max(...lines.map(l => l.length), 6)
    const w = Math.max(126, Math.min(220, Math.round(longest * 7.6 + (n.kind === 'definition' ? 30 : 44))))
    const h = Math.max(46, lines.length * 16 + (n.kind === 'definition' ? 20 : 26))
    measured.set(n.id, { lines, w, h })
  }

  const layerWidths = layers.map(layer =>
    layer.reduce((sum, n) => sum + measured.get(n.id).w, 0) + Math.max(0, layer.length - 1) * xGap
  )
  const totalW = Math.max(480, ...layerWidths) + 2 * padX
  let curY = padY
  const positions = new Map()
  for (let l = 0; l < layers.length; l++) {
    const layer = layers[l]
    if (!layer.length) continue
    const rowH = Math.max(...layer.map(n => measured.get(n.id).h))
    let curX = (totalW - layerWidths[l]) / 2
    for (const n of layer) {
      const m = measured.get(n.id)
      positions.set(n.id, {
        cx: curX + m.w / 2,
        cy: curY + rowH / 2,
        w: m.w,
        h: m.h,
        lines: m.lines,
        rank: l,
      })
      curX += m.w + xGap
    }
    curY += rowH + yGap
  }
  const totalH = Math.max(160, curY - yGap + padY)

  return {
    nodes,
    byId,
    edges,
    preds,
    succs,
    layers,
    positions,
    width: Math.ceil(totalW),
    height: Math.ceil(totalH),
    verification: reportAudit(nodes, inspect, unexpectedAxioms),
    witnessAudit: verifyWitness(manifest, declMap, new Set(trackedByLeanId.keys())),
    hasUnexpectedAxioms: unexpectedAxioms.length > 0,
    unexpectedAxioms,
    inspected: declMap.size > 0,
    inspectedCount: declMap.size,
  }
}

/** Emit classical Lean blueprint Graphviz DOT source (`dep_graph.dot`). */
export function renderDot(graph) {
  const dotEsc = s => String(s ?? '').replaceAll('\\', '\\\\').replaceAll('"', '\\"')
  const lines = [
    'digraph blueprint {',
    '  rankdir=TB;',
    '  bgcolor="transparent";',
    '  graph [fontname="Helvetica", pad="0.25", nodesep="0.4", ranksep="0.55"];',
    '  node [fontname="Helvetica", fontsize="11", penwidth="1.6"];',
    '  edge [color="#6b6375", arrowsize="0.75", penwidth="1.2"];',
  ]
  const libNodes = graph.nodes.filter(n => n.isLibrary)
  if (libNodes.length) {
    lines.push('  subgraph cluster_gtl {')
    lines.push('    label="GameTheoryLib foundations";')
    lines.push('    style="rounded,filled"; color="#cbbbc8"; fillcolor="#faf7fc"; fontcolor="#4d227a"; fontsize="10";')
    for (const n of libNodes) {
      const st = STATUS_STYLE[n.status]
      const shape = n.kind === 'definition' ? 'box' : 'ellipse'
      lines.push(`    "${dotEsc(n.id)}" [label="${dotEsc(wrapLabel(n.label).join('\\n'))}", shape=${shape}, style="filled", fillcolor="${st.fill}", color="${st.stroke}", fontcolor="${st.ink}"];`)
    }
    lines.push('  }')
  }
  for (const n of graph.nodes.filter(x => !x.isLibrary)) {
    const st = STATUS_STYLE[n.status]
    const shape = n.kind === 'definition' ? 'box' : 'ellipse'
    const style = st.dashed ? 'filled,dashed' : 'filled'
    lines.push(`  "${dotEsc(n.id)}" [label="${dotEsc(wrapLabel(n.label).join('\\n'))}", shape=${shape}, style="${style}", fillcolor="${st.fill}", color="${st.stroke}", fontcolor="${st.ink}"];`)
  }
  for (const [u, v] of graph.edges) {
    lines.push(`  "${dotEsc(u)}" -> "${dotEsc(v)}";`)
  }
  lines.push('}')
  return lines.join('\n') + '\n'
}

/**
 * Render the classical Lean blueprint SVG.
 * Uses native Graphviz `dot -Tsvg` if `useDot` is true and `dot` is on PATH;
 * otherwise uses the built-in zero-dependency blueprint SVG renderer.
 */
/** The same graph with less space between its rows and nodes, and a free lane for each long arrow. */
export function compactGraph(graph, { xGap = 12, yGap = 34, pad = 18, lane = 8 } = {}) {
  const byRank = []
  for (const [id, p] of graph.positions) (byRank[p.rank] ??= []).push(id)
  const cx = id => graph.positions.get(id).cx
  const { rows, lanes, route } = orderRows(byRank.filter(Boolean).map(row => row.sort((a, b) => cx(a) - cx(b))), graph.edges)
  const size = id => lanes.has(id) ? { w: lane, h: 0 } : graph.positions.get(id)
  const widthOf = row => row.reduce((sum, id) => sum + size(id).w, 0) + (row.length - 1) * xGap
  const width = Math.max(...rows.map(widthOf)) + 2 * pad
  const positions = new Map(), stops = new Map()
  let y = pad
  for (const row of rows) {
    const height = Math.max(...row.map(id => size(id).h))
    let x = (width - widthOf(row)) / 2
    for (const id of row) {
      const { w } = size(id)
      stops.set(id, { x: x + w / 2, top: y, bottom: y + height })
      if (!lanes.has(id)) positions.set(id, { ...graph.positions.get(id), cx: x + w / 2, cy: y + height / 2 })
      x += w + xGap
    }
    y += height + yGap
  }
  // Spread the arrows over the lower side of their source and the upper side of their target.
  const routes = graph.edges.map(([u, v]) => route(u, v))
  const spread = (id, next) => {
    const ends = [...new Set(next)].sort((a, b) => stops.get(a).x - stops.get(b).x)
    const span = Math.min(positions.get(id).w * 0.42, (ends.length - 1) * 18)
    return new Map(ends.map((end, i) => [end, ends.length > 1 ? -span / 2 + i / (ends.length - 1) * span : 0]))
  }
  const paths = new Map()
  for (const r of routes) {
    const u = r[0], v = r.at(-1), from = positions.get(u), to = positions.get(v)
    const dx = spread(u, routes.filter(q => q[0] === u).map(q => q[1])).get(r[1])
    const dy = spread(v, routes.filter(q => q.at(-1) === v).map(q => q.at(-2))).get(r.at(-2))
    const drop = (id, p, d) => graph.byId.get(id).kind === 'theorem' ? p.h / 2 * (1 - Math.sqrt(1 - (d / (p.w / 2)) ** 2)) : 0
    paths.set(u + '\n' + v, lanePath([
      { x: from.cx + dx, top: from.cy + from.h / 2 - drop(u, from, dx) + 1, bottom: stops.get(u).bottom },
      ...r.slice(1, -1).map(id => stops.get(id)),
      // The last stretch is straight, so that the arrowhead points down.
      { x: to.cx + dy, top: stops.get(v).top - 9, bottom: to.cy - to.h / 2 + drop(v, to, dy) - 3.5 },
    ]))
  }
  return { ...graph, positions, paths, width: Math.ceil(width), height: Math.ceil(y - yGap + pad) }
}

export function renderBlueprintSvg(graph, { interactive = false, useDot = false } = {}) {
  if (useDot && !interactive) {
    try {
      const dot = renderDot(graph)
      const svg = execFileSync('dot', ['-Tsvg'], { input: dot, encoding: 'utf8', stdio: ['pipe', 'pipe', 'ignore'] })
      if (svg.includes('<svg')) return svg
    } catch {
      // Fall back cleanly to built-in SVG renderer when Graphviz is unavailable.
    }
  }

  const parts = []
  parts.push(`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${graph.width} ${graph.height}" width="${graph.width}" height="${graph.height}" role="img" aria-label="Paper formalization dependency graph" class="bp-svg">`)
  parts.push(`<defs>
  <marker id="bp-arrow" markerUnits="userSpaceOnUse" markerWidth="10" markerHeight="8" refX="6.5" refY="4" viewBox="0 0 10 8" orient="auto">
    <path d="M0.5 0.8 L9 4 L0.5 7.2 L2.2 4 Z" fill="${interactive ? 'var(--edge, #57606a)' : '#57606a'}"/>
  </marker>${interactive ? `
  <marker id="bp-arrow-prereq" markerUnits="userSpaceOnUse" markerWidth="10" markerHeight="8" refX="6.5" refY="4" viewBox="0 0 10 8" orient="auto">
    <path d="M0.5 0.8 L9 4 L0.5 7.2 L2.2 4 Z" fill="var(--dep-prereq, #8250df)"/>
  </marker>
  <marker id="bp-arrow-dep" markerUnits="userSpaceOnUse" markerWidth="10" markerHeight="8" refX="6.5" refY="4" viewBox="0 0 10 8" orient="auto">
    <path d="M0.5 0.8 L9 4 L0.5 7.2 L2.2 4 Z" fill="var(--dep-dependent, #0969da)"/>
  </marker>
  <marker id="bp-arrow-accent" markerUnits="userSpaceOnUse" markerWidth="10" markerHeight="8" refX="6.5" refY="4" viewBox="0 0 10 8" orient="auto">
    <path d="M0.5 0.8 L9 4 L0.5 7.2 L2.2 4 Z" fill="var(--accent, #9c1963)"/>
  </marker>` : ''}
</defs>`)
  if (!interactive) {
    parts.push(`<style>
  .bp-svg { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; }
  .bp-edge { fill: none; stroke: #57606a; stroke-width: 1.45; }
  .bp-label { font-size: 11.5px; font-weight: 600; text-anchor: middle; dominant-baseline: central; }
</style>`)
    parts.push(`<rect x="0" y="0" width="${graph.width}" height="${graph.height}" rx="8" fill="#ffffff"/>`)
  }

  // Optional subtle background frame for GameTheoryLib foundation layer.
  const libNodes = graph.nodes.filter(n => n.isLibrary)
  if (libNodes.length) {
    const xs = libNodes.map(n => graph.positions.get(n.id))
    const minX = Math.min(...xs.map(p => p.cx - p.w / 2)) - 14
    const maxX = Math.max(...xs.map(p => p.cx + p.w / 2)) + 14
    const minY = Math.min(...xs.map(p => p.cy - p.h / 2)) - 18
    const maxY = Math.max(...xs.map(p => p.cy + p.h / 2)) + 12
    parts.push(`<g class="bp-lib-cluster">
  <rect x="${minX.toFixed(1)}" y="${minY.toFixed(1)}" width="${(maxX - minX).toFixed(1)}" height="${(maxY - minY).toFixed(1)}" rx="8" fill="#faf7fc" stroke="#cbbbc8" stroke-dasharray="4,3" stroke-width="1.2"/>
  <text x="${(minX + 10).toFixed(1)}" y="${(minY + 12).toFixed(1)}" font-size="9.5" font-weight="700" fill="#4d227a" letter-spacing="0.04em">GAMETHEORYLIB FOUNDATIONS</text>
</g>`)
  }

  // Distribute incoming/outgoing port offsets so arrows never stack on top of each other.
  const outList = new Map()
  const inList = new Map()
  for (const [u, v] of graph.edges) {
    if (!outList.has(u)) outList.set(u, [])
    if (!inList.has(v)) inList.set(v, [])
    outList.get(u).push(v)
    inList.get(v).push(u)
  }
  for (const [, list] of outList) list.sort((a, b) => (graph.positions.get(a)?.cx ?? 0) - (graph.positions.get(b)?.cx ?? 0))
  for (const [, list] of inList) list.sort((a, b) => (graph.positions.get(a)?.cx ?? 0) - (graph.positions.get(b)?.cx ?? 0))

  function portOffset(list, target, nodeW) {
    const k = list.length
    if (k <= 1) return 0
    const idx = list.indexOf(target)
    const span = Math.min(nodeW * 0.42, (k - 1) * 18)
    return -span / 2 + (idx / (k - 1)) * span
  }

  // Check if a straight segment crosses any intermediate-rank node, and bow gently around it.
  function routeEdge(u, v) {
    const pu = graph.positions.get(u)
    const pv = graph.positions.get(v)
    const dxOut = portOffset(outList.get(u) ?? [], v, pu.w)
    const dxIn = portOffset(inList.get(v) ?? [], u, pv.w)
    const x1 = pu.cx + dxOut
    const y1 = pu.cy + pu.h / 2 + 1
    const x2 = pv.cx + dxIn
    // Stop just outside the node boundary so the dart tip touches cleanly and is never occluded.
    const targetNode = graph.byId.get(v)
    const ellipseDrop = targetNode?.kind === 'theorem'
      ? (pv.h / 2) * (1 - Math.sqrt(Math.max(0.15, 1 - (dxIn / (pv.w / 2)) ** 2)))
      : 0
    const y2 = pv.cy - pv.h / 2 + ellipseDrop - 3.5

    let bowX = 0
    if (pv.rank - pu.rank > 1) {
      const blockers = []
      for (const n of graph.nodes) {
        if (n.id === u || n.id === v) continue
        const pm = graph.positions.get(n.id)
        if (!pm || pm.rank <= pu.rank || pm.rank >= pv.rank) continue
        const t = (pm.cy - y1) / Math.max(1, y2 - y1)
        const xAt = x1 + t * (x2 - x1)
        const half = pm.w / 2 + 16
        if (Math.abs(xAt - pm.cx) < half) blockers.push({ pm, xAt })
      }
      if (blockers.length) {
        // Choose whichever side clears all blocking nodes with the smallest detour.
        const avgBlockX = blockers.reduce((s, b) => s + b.pm.cx, 0) / blockers.length
        const avgLineX = blockers.reduce((s, b) => s + b.xAt, 0) / blockers.length
        const goRight = avgLineX >= avgBlockX
        const clear = Math.max(...blockers.map(b =>
          goRight ? (b.pm.cx + b.pm.w / 2 + 24) - b.xAt : b.xAt - (b.pm.cx - b.pm.w / 2 - 24)
        ))
        bowX = (goRight ? 1 : -1) * Math.max(36, Math.min(130, clear))
      }
    }

    const dy = Math.max(22, Math.min(72, (y2 - y1) * 0.42))
    const c1x = x1 + bowX * 0.85
    const c1y = y1 + dy
    const c2x = x2 + bowX * 0.85
    const c2y = y2 - dy
    return `M ${x1.toFixed(1)} ${y1.toFixed(1)} C ${c1x.toFixed(1)} ${c1y.toFixed(1)}, ${c2x.toFixed(1)} ${c2y.toFixed(1)}, ${x2.toFixed(1)} ${y2.toFixed(1)}`
  }

  // Edges first so nodes paint cleanly above them.
  parts.push('<g class="bp-edges">')
  for (const [u, v] of graph.edges) {
    const pu = graph.positions.get(u)
    const pv = graph.positions.get(v)
    if (!pu || !pv) continue
    const d = graph.paths?.get(u + '\n' + v) ?? routeEdge(u, v)
    const attrs = interactive ? ` data-from="${xmlEsc(u)}" data-to="${xmlEsc(v)}"` : ''
    parts.push(`  <path class="bp-edge"${attrs} d="${d}" marker-end="url(#bp-arrow)"/>`)
  }
  parts.push('</g>')

  // Nodes (classical blueprint: rect = definition, ellipse = theorem).
  parts.push('<g class="bp-nodes">')
  for (const n of graph.nodes) {
    const p = graph.positions.get(n.id)
    const st = STATUS_STYLE[n.status]
    const dash = st.dashed ? ' stroke-dasharray="5,4"' : ''
    const nodeAttrs = interactive
      ? ` data-node-id="${xmlEsc(n.id)}" data-status="${xmlEsc(n.status)}" data-kind="${xmlEsc(n.kind)}" tabindex="0" role="button" aria-label="${xmlEsc(n.label)} (${xmlEsc(st.short)})"`
      : ''
    parts.push(`  <g class="bp-node bp-status-${xmlEsc(n.status)}"${nodeAttrs}>`)
    parts.push(`    <title>${xmlEsc(n.label)} — ${xmlEsc(st.label)}${n.leanDecl ? ' (' + xmlEsc(n.leanDecl) + ')' : ''}</title>`)
    if (n.kind === 'definition') {
      parts.push(`    <rect class="bp-shape" x="${(p.cx - p.w / 2).toFixed(1)}" y="${(p.cy - p.h / 2).toFixed(1)}" width="${p.w.toFixed(1)}" height="${p.h.toFixed(1)}" rx="4" fill="${st.fill}" stroke="${st.stroke}" stroke-width="1.8"${dash}/>`)
    } else {
      parts.push(`    <ellipse class="bp-shape" cx="${p.cx.toFixed(1)}" cy="${p.cy.toFixed(1)}" rx="${(p.w / 2).toFixed(1)}" ry="${(p.h / 2).toFixed(1)}" fill="${st.fill}" stroke="${st.stroke}" stroke-width="1.8"${dash}/>`)
    }
    const startY = p.cy - ((p.lines.length - 1) * 14) / 2
    p.lines.forEach((line, i) => {
      parts.push(`    <text class="bp-label" x="${p.cx.toFixed(1)}" y="${(startY + i * 14).toFixed(1)}" fill="${st.ink}">${xmlEsc(line)}</text>`)
    })
    parts.push('  </g>')
  }
  parts.push('</g>')
  parts.push('</svg>\n')
  return parts.join('\n')
}

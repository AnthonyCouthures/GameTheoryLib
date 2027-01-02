import { mark } from '../../website/lib/brand.mjs'
import { STATUS_STYLE, compactGraph, renderBlueprintSvg } from './graph.mjs'
import { GRAPH_VIEW_JS } from './graph-view.mjs'
import { getFindings, summarizeCounts } from './render-readme.mjs'
import { modalAudit } from './verification.mjs'

const esc = s => String(s ?? '')
  .replaceAll('&', '&amp;')
  .replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;')
  .replaceAll('"', '&quot;')
  .replaceAll("'", '&#39;')

function shortLeanName(decl) {
  if (!decl) return ''
  const parts = String(decl).split('.')
  return parts.length <= 2 ? decl : parts.slice(-1)[0]
}

function repoBlobUrl(manifest, file, line) {
  if (!manifest.repo || !file) return null
  const base = manifest.repo.replace(/\/$/, '')
  const ref = manifest.commit || 'main'
  return `${base}/blob/${ref}/${file}${line ? '#L' + line : ''}`
}

/**
 * Render a full-viewport interactive classical Lean blueprint dependency graph (`dep_graph.html`),
 * directly adapted from GameTheoryLib's `blueprint/src/dep-graph.html`:
 * - Exact light/dark theme tokens (`--dep-prereq` purple / `--dep-dependent` blue hover highlight)
 * - Floating `#node-actions` popup (`Pin highlight`, `Show prerequisites`, `Show dependents`, `Show both`)
 * - `#dep-toolbar` with Status filter, `External prerequisites` toggle, `Human titles` toggle,
 *   search (press Enter to zoom to match), zoom/reset, `← Exit focus`, and live `#dep-stats`
 * - Collapsible `#Legend` (Shapes, Status, Hover)
 * - Blueprint Statement Modal with `#dep-modal-focus` (`Prerequisites`, `Dependents`, `Both`)
 *
 * When `siteMode` options (`themeScript`, `themeBtnHtml`, `siteNavHtml`) are supplied by
 * `website/build.mjs`, the page shares GameTheoryLib's native header and `theme.js`.
 */
export function renderDepGraphHtml(
  manifest,
  graph,
  {
    reportHref = 'AUDIT_REPORT.html',
    siteNavHtml = '',
    themeScript = '',
    themeBtnHtml = '',
    homeHref = '',
    papersHref = 'https://gametheorylib.org/papers.html',
  } = {}
) {
  const paper = manifest.paper ?? {}
  const counts = summarizeCounts(manifest)
  const audit = graph.verification
  const svg = renderBlueprintSvg(compactGraph(graph), { interactive: true })

  const errataById = Object.fromEntries(getFindings(manifest).map(e => [e.id, e]))
  const nodeData = Object.fromEntries(graph.nodes.map(n => [n.id, {
    id: n.id,
    label: n.label,
    leanShort: shortLeanName(n.leanDecl) || n.id,
    kind: n.kind,
    status: n.status,
    statusLabel: STATUS_STYLE[n.status]?.label ?? n.status,
    leanDecl: n.leanDecl,
    sourceUrl: n.isLibrary ? n.docsUrl : repoBlobUrl(manifest, n.file, n.line),
    sourceLabel: n.isLibrary ? 'API Docs' : (n.file ? `${n.file}${n.line ? ':' + n.line : ''}` : null),
    blueprintUrl: n.isLibrary ? n.blueprintUrl : null,
    summary: n.summary,
    statement: n.statement,
    ...modalAudit(n),
    errataIds: n.errataIds,
    preds: graph.preds.get(n.id) ?? [],
    succs: graph.succs.get(n.id) ?? [],
    isLibrary: n.isLibrary,
  }]))

  const payload = JSON.stringify({ nodes: nodeData, errata: errataById, reportHref }).replaceAll('<', '\\u003c')
  const title = paper.title ?? manifest.title ?? 'Paper Formalization'

  const navItems = [
    papersHref && `<a class="nav-back" href="${esc(papersHref)}">← All papers</a>`,
    reportHref && `<a href="${esc(reportHref)}">Audit Report</a>`,
    '<a href="#" aria-current="page">Dependency graph</a>',
    manifest.pdfUrl && `<a href="${esc(manifest.pdfUrl)}">PDF</a>`,
    paper.doi && `<a href="https://doi.org/${esc(paper.doi)}" target="_blank" rel="noopener">Paper DOI ↗</a>`,
    manifest.repo && `<a href="${esc(manifest.repo)}" target="_blank" rel="noopener">GitHub ↗</a>`,
  ].filter(Boolean).join('\n    ')
  const defaultNav = `<nav class="site-nav" aria-label="Site">\n    ${navItems}\n  </nav>`

  const builtInThemeBtn = `<button type="button" id="theme" aria-label="Switch theme" title="Switch theme">
    <svg class="theme-light" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M16 12a4 4 0 1 1-8 0 4 4 0 1 1 8 0ZM12 2v2.5M12 19.5V22M2 12h2.5M19.5 12H22M4.9 4.9l1.8 1.8M17.3 17.3l1.8 1.8M4.9 19.1l1.8-1.8M17.3 6.7l1.8-1.8"/></svg>
    <svg class="theme-dark" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M20.5 14.2A8.8 8.8 0 1 1 9.8 3.5a7 7 0 0 0 10.7 10.7Z"/></svg>
  </button>`

  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">${manifest.private ? '\n  <meta name="robots" content="noindex, nofollow">' : ''}${themeScript ? `\n  ${themeScript}` : `\n  <script>{try{const t=localStorage.getItem('theme');document.documentElement.dataset.theme=(t==='light'||t==='dark')?t:(matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light');}catch{}}</script>`}
  <title>Dependency graph · ${esc(title)}</title>
  <link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css" crossorigin="anonymous">
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js" crossorigin="anonymous"></script>
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js" crossorigin="anonymous"></script>
  <style>
    :root {
      --ink: #000000;
      --muted: #404046;
      --line: #e4dae2;
      --accent: #9c1963;
      --accent-dark: #7a114d;
      --plum: #4d227a;
      --bg: #fff;
      --surface: #fff;
      --paper: #fcf9fb;
      --paper-alt: #f5f0f5;
      --panel: rgba(255, 255, 255, 0.96);
      --text: #24292f;
      --text-soft: #57606a;
      --bar-line: #d8dee4;
      --control: #f6f8fa;
      --control-hover: #eaeef2;
      --control-line: #d0d7de;
      --on: #ddf4ff;
      --on-line: #54aeff;
      --dep-prereq: #8250df;
      --dep-dependent: #0969da;
      --good: #146c43; --good-bg: #eaf7f0; --good-line: #a7dfc0;
      --fixed: #9a4708; --fixed-bg: #fef7e0; --fixed-line: #f3d27a;
      --counter: #a61439; --counter-bg: #fff0f3; --counter-line: #f6b2c2;
      --scope: #475569; --scope-bg: #f1f5f9; --scope-line: #cbd5e1;
      --edge: #57606a;
      --sans: 'Open Sans', 'Inter', 'Segoe UI', -apple-system, BlinkMacSystemFont, sans-serif;
      --mono: 'Cascadia Mono', Consolas, 'SFMono-Regular', Menlo, monospace;
    }
    * { box-sizing: border-box }
    html, body { margin: 0; padding: 0; height: 100% }
    body { display: flex; flex-direction: column; height: 100dvh; overflow: hidden; background: var(--bg); color: var(--ink); font-family: var(--sans) }
    code { font-family: var(--mono); font-size: .88em; background: var(--paper-alt); padding: .1em .32em; border-radius: 4px }

    /* Header matching GameTheoryLib blueprint/src/dep-graph.html */
    body > header {
      flex-shrink: 0; display: flex; align-items: center; justify-content: flex-start; gap: 0 14px;
      min-height: 54px; padding: 4px 20px; background: var(--bg); border-bottom: 1px solid var(--line);
    }
    body > header h1#doc_title {
      position: static; margin: 0 auto 0 0; font: 600 18px/1.25 var(--sans); color: var(--ink);
      display: flex; align-items: center; gap: 10px; flex-wrap: wrap;
    }
    body > header a, body > header a:visited { margin: 0; color: var(--ink); text-decoration: none }
    .brand-mark { display: inline-flex; align-items: center; color: var(--plum); flex-shrink: 0 }
    .brand-mark .mark-accent { color: #b01e6e }
    [data-theme="dark"] .brand-mark .mark-accent { color: #f285bd }
    .site-nav { display: flex; flex-wrap: wrap; gap: 0 20px; font: 14.5px/1.4 var(--sans) }
    .site-nav a { padding: 8px 0 }
    .site-nav a:hover { color: var(--accent); text-decoration: underline; text-underline-offset: 3px }
    .site-nav a[aria-current] { font-weight: 600; color: var(--accent) }
    .site-nav a.nav-back { color: var(--plum); font-weight: 600 }
    .ax-pill { font: 700 11.5px/1 var(--sans); padding: 3px 8px; border-radius: 999px; border: 1px solid var(--good-line); background: var(--good-bg); color: var(--good) }
    .ax-pill.warn { border-color: var(--counter-line); background: var(--counter-bg); color: var(--counter) }

    #theme { display: flex; padding: 4px; border: 0; color: var(--ink); background: none; cursor: pointer }
    #theme:hover { color: var(--accent) }
    [data-theme="dark"] #theme .theme-light, :root:not([data-theme="dark"]) #theme .theme-dark { display: none }

    /* Toolbar matching blueprint/src/dep-graph.html */
    #dep-toolbar {
      display: flex; flex-wrap: wrap; align-items: center; gap: 8px 12px; padding: 7px 16px;
      background: var(--bg); border-bottom: 1px solid var(--bar-line); flex-shrink: 0;
      font: 0.85rem/1.2 var(--sans);
    }
    #dep-toolbar label { display: inline-flex; align-items: center; gap: 5px; color: var(--text); cursor: pointer; margin: 0 }
    #dep-toolbar select, #dep-toolbar input[type="search"], #dep-toolbar button {
      padding: 4px 8px; border: 1px solid var(--control-line); border-radius: 6px;
      font-size: 0.84rem; color: var(--text); background: var(--bg);
    }
    #dep-toolbar input[type="search"] { width: 205px }
    #dep-toolbar button { padding: 4px 10px; background: var(--control); cursor: pointer }
    #dep-toolbar button:hover { background: var(--control-hover) }
    #dep-stats { margin-left: auto; color: var(--text-soft); font-size: 0.8rem }

    /* Stage & Graph */
    div.wrapper { position: relative; flex: 1; min-height: 0; width: 100%; overflow: hidden; display: flex }
    div#graph { position: relative; flex: 1; width: 100%; height: 100%; overflow: hidden; background: var(--bg); touch-action: none; cursor: grab; user-select: none }
    div#graph.panning { cursor: grabbing }
    .bp-canvas { position: absolute; top: 0; left: 0; transform-origin: 0 0; will-change: transform }
    .bp-svg { display: block }
    .bp-edge { fill: none; stroke: var(--edge); stroke-width: 1.5; color: var(--edge); transition: opacity .12s, stroke .12s }
    .bp-node { cursor: pointer; transition: opacity .12s }
    .bp-node:hover .bp-shape, .bp-node:focus-visible .bp-shape { stroke-width: 3px }
    .bp-node.is-hidden, .bp-edge.is-hidden, .bp-lib-cluster.is-hidden { display: none }
    .bp-label { font: 600 11.5px var(--sans); text-anchor: middle; dominant-baseline: central; pointer-events: none }

    /* Hover / Pin directional focus matching blueprint/src/dep-graph.html */
    svg.dep-focus .bp-node, svg.dep-focus .bp-edge { opacity: 0.12 }
    svg.dep-focus .bp-node.dep-self, svg.dep-focus .bp-node.dep-anc, svg.dep-focus .bp-node.dep-desc { opacity: 1 }
    svg.dep-focus .bp-node.dep-self .bp-shape { stroke-width: 3.8px }
    svg.dep-focus .bp-edge.dep-anc { opacity: 1; stroke: var(--dep-prereq); stroke-width: 2.3px; marker-end: url(#bp-arrow-prereq) }
    svg.dep-focus .bp-edge.dep-desc { opacity: 1; stroke: var(--dep-dependent); stroke-width: 2.3px; marker-end: url(#bp-arrow-dep) }
    .bp-node.search-match .bp-shape { stroke: #d97706 !important; stroke-width: 3.8px !important }

    /* Collapsible Legend matching blueprint/src/dep-graph.html */
    #Legend {
      position: absolute; top: 10px; left: 12px; z-index: 20; max-width: 320px; max-height: calc(100% - 24px);
      overflow-y: auto; padding: 7px 12px; background: var(--panel);
      border: 1px solid var(--control-line); border-radius: 8px; box-shadow: 0 3px 12px rgba(0, 0, 0, 0.08);
      font: 0.82rem/1.25 var(--sans);
    }
    #Legend span.title {
      font-size: 0.86rem; font-weight: 600; display: flex; align-items: center; justify-content: space-between;
      gap: 10px; cursor: pointer; user-select: none; color: var(--text);
    }
    #Legend .legend-body { display: none; margin-top: 8px; padding-top: 8px; border-top: 1px solid var(--control-hover) }
    #Legend.open .legend-body { display: block }
    #Legend .legend-group { font-size: 0.71rem; font-weight: 600; text-transform: uppercase; letter-spacing: 0.04em; color: var(--text-soft); margin: 8px 0 4px }
    #Legend .legend-group:first-child { margin-top: 0 }
    #Legend .legend-row { display: flex; align-items: center; gap: 9px; margin: 5px 0; color: var(--text) }
    #Legend .legend-swatch { flex-shrink: 0; width: 38px; height: 18px; display: block }

    /* Floating #node-actions popup matching blueprint/src/dep-graph.html */
    #node-actions {
      position: absolute; z-index: 25; display: none; flex-direction: column; gap: 3px; padding: 4px;
      background: var(--bg); border: 1px solid var(--control-line); border-radius: 6px;
      box-shadow: 0 3px 10px rgba(0, 0, 0, 0.14); font: 0.78rem var(--sans);
    }
    #node-actions button {
      text-align: left; padding: 3px 8px; border: 1px solid var(--control-line); border-radius: 4px;
      background: var(--control); color: var(--text); cursor: pointer; font: inherit; white-space: nowrap;
    }
    #node-actions button:hover { background: var(--control-hover) }
    #node-actions button.on { background: var(--on); border-color: var(--on-line) }

    /* Statement Modal matching blueprint/src/dep-graph.html */
    dialog.dep-modal-dialog {
      width: min(720px, 94vw); max-height: 84vh; padding: 0; border: 1px solid var(--control-line);
      border-radius: 8px; background: var(--surface); color: var(--ink);
      box-shadow: 0 22px 60px rgba(0, 0, 0, 0.28);
    }
    dialog.dep-modal-dialog::backdrop { background: rgba(0, 0, 0, 0.42) }
    .dep-modal-content { padding: 1rem 1.4rem 1.1rem; display: grid; grid-template-columns: minmax(0, 1fr); gap: 11px; font: 0.94rem/1.58 var(--sans) }
    .dep-modal-head { display: flex; align-items: flex-start; justify-content: space-between; gap: 10px }
    .dep-modal-breadcrumb { font: 600 0.78rem var(--sans); color: var(--accent); margin-bottom: 2px }
    .dep-modal-head h2 { margin: 0; font-size: 1.15rem; color: var(--ink) }
    .dep-closebtn { border: 1px solid var(--control-line); background: var(--control); color: var(--text); border-radius: 6px; padding: 3px 9px; cursor: pointer; font-weight: 700 }
    .dep-closebtn:hover { background: var(--control-hover) }
    .modal-stmt { padding: 11px 14px; background: var(--paper); border-left: 3px solid var(--plum); border-radius: 0 6px 6px 0 }
    .modal-err { padding: 10px 13px; background: var(--counter-bg); border-left: 3px solid var(--counter); border-radius: 0 6px 6px 0; font-size: .9rem }
    .modal-err.is-fixed { background: var(--fixed-bg); border-left-color: var(--fixed) }
    .modal-chips { display: flex; flex-wrap: wrap; gap: 6px; margin-top: 4px }
    .modal-chip { border: 1px solid var(--control-line); background: var(--control); color: var(--text); border-radius: 999px; padding: 3px 10px; font-size: .8rem; cursor: pointer }
    .modal-chip:hover { background: var(--control-hover); border-color: var(--accent); color: var(--accent) }
    #dep-modal-focus {
      display: flex; flex-wrap: wrap; align-items: center; gap: 6px; margin-top: 4px; padding-top: 10px;
      border-top: 1px solid var(--control-hover); font: 0.82rem var(--sans); color: var(--text-soft);
    }
    #dep-modal-focus button { padding: 3px 10px; border: 1px solid var(--control-line); border-radius: 6px; background: var(--control); color: var(--text); cursor: pointer; font: inherit }
    #dep-modal-focus button:hover { background: var(--control-hover) }
    .pill { display: inline-block; padding: 2px 9px; border-radius: 999px; font: 700 .74rem/1.4 var(--sans); border: 1px solid transparent; white-space: nowrap }
    .pill-proved { background: var(--good-bg); color: var(--good); border-color: var(--good-line) }
    .pill-fixed { background: var(--fixed-bg); color: var(--fixed); border-color: var(--fixed-line) }
    .pill-counterexample { background: var(--counter-bg); color: var(--counter); border-color: var(--counter-line) }
    .pill-out_of_scope { background: var(--scope-bg); color: var(--scope); border-color: var(--scope-line) }
    .pill-library { background: #f0eaf7; color: var(--plum); border-color: #cbbbc8 }

    @media (max-width: 700px) {
      body > header { padding: 6px 14px; flex-wrap: wrap }
      .site-nav { order: 1; width: 100%; gap: 0 14px; font-size: 13.5px }
    }
    @media screen {
      :root[data-theme="dark"] {
        color-scheme: dark;
        --ink: #ece6ef; --muted: #b3a8ba; --line: #3a3142; --accent: #f285bd; --accent-dark: #ffa6d2; --plum: #c3a6f0;
        --bg: #131017; --surface: #1e1925; --paper: #18141d; --paper-alt: #251f2c;
        --panel: rgba(30, 25, 37, 0.96); --text: #ece6ef; --text-soft: #b3a8ba;
        --bar-line: #3a3142; --control: #2a2238; --control-hover: #3a2d4d; --control-line: #51455f;
        --on: #4a2340; --on-line: #f285bd;
        --dep-prereq: #c79bff; --dep-dependent: #6cb6ff; --edge: #b3a8ba;
        --good: #7ae0a9; --good-bg: #153526; --good-line: #2f6d4c;
        --fixed: #fcd34d; --fixed-bg: #3b2a0e; --fixed-line: #7a5418;
        --counter: #fda4af; --counter-bg: #401522; --counter-line: #8c2841;
        --scope: #cbd5e1; --scope-bg: #24212e; --scope-line: #4b465c;
      }
      [data-theme="dark"] .pill-library { background: #2e2340; color: #c3a6f0; border-color: #5a4d63 }
      [data-theme="dark"] .bp-status-proved .bp-shape { fill: #1b4332; stroke: #52b788 }
      [data-theme="dark"] .bp-status-proved .bp-label { fill: #d8f3dc }
      [data-theme="dark"] .bp-status-fixed .bp-shape { fill: #4a3210; stroke: #f59e0b }
      [data-theme="dark"] .bp-status-fixed .bp-label { fill: #fef3c7 }
      [data-theme="dark"] .bp-status-counterexample .bp-shape { fill: #4c1625; stroke: #fb7185 }
      [data-theme="dark"] .bp-status-counterexample .bp-label { fill: #ffe4e6 }
      [data-theme="dark"] .bp-status-out_of_scope .bp-shape { fill: #231e2b; stroke: #8d8299 }
      [data-theme="dark"] .bp-status-out_of_scope .bp-label { fill: #c4bacc }
      [data-theme="dark"] .bp-status-library .bp-shape { fill: #2a2433; stroke: #c3a6f0 }
      [data-theme="dark"] .bp-status-library .bp-label { fill: #ece6ef }
      [data-theme="dark"] .bp-lib-cluster rect { fill: #17141f; stroke: #5a4d63 }
      [data-theme="dark"] .bp-lib-cluster text { fill: #c3a6f0 }
    }
  </style>
</head>
<body>
<header>
  <h1 id="doc_title">
    <a class="brand-mark" href="${esc(homeHref || 'https://gametheorylib.org/')}" title="GameTheoryLib">${mark(22)}</a>
    ${homeHref ? `<a href="${esc(homeHref)}">${esc(title)}</a>` : `<span>${esc(title)}</span>`}
    <span class="ax-pill${audit.status === 'Verified' ? '' : ' warn'}" title="${esc(audit.summary)} · ${esc(audit.source)}">Axioms · ${audit.status}</span>
  </h1>
  ${siteNavHtml || defaultNav}
  ${themeBtnHtml || builtInThemeBtn}
</header>

<div id="dep-toolbar" role="toolbar" aria-label="Blueprint dependency graph controls">
  <label>Status:
    <select id="status-select">
      <option value="ALL">All nodes</option>
      <option value="proved">Proved (${counts.proved})</option>
      <option value="fixed">Fixed (${counts.fixed})</option>
      <option value="counterexample">Counterexample (${counts.counterexample})</option>
      <option value="out_of_scope">Out of scope (${counts.out_of_scope})</option>
    </select>
  </label>
  <label title="Show GameTheoryLib foundation theorems and definitions"><input type="checkbox" id="external-toggle" checked /> External prerequisites</label>
  <label title="Toggle between paper theorem titles and Lean declaration names"><input type="checkbox" id="titles-toggle" checked /> Human titles</label>
  <input type="search" id="search-input" placeholder="Find node (press Enter)…" />
  <button id="zoom-in-btn" type="button" title="Zoom in">+</button>
  <button id="zoom-out-btn" type="button" title="Zoom out">&minus;</button>
  <button id="reset-zoom-btn" type="button" title="Back to the starting view">Reset view</button>
  <button id="btn-export-svg" type="button" title="Download blueprint graph as SVG">Export SVG</button>
  <button id="exit-focus-btn" type="button" title="Back to the full graph" style="display: none">&larr; Exit focus</button>
  <span id="dep-stats"></span>
</div>

<div class="wrapper">
  <div id="Legend">
    <span id="legend_title" class="title"><span>Legend</span><span id="legend_arrow">&#9662;</span></span>
    <div id="legend-body" class="legend-body">
      <div class="legend-group">Shapes</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><rect x="3" y="2" width="32" height="14" rx="2" fill="#f8fafc" stroke="#475569" stroke-width="1.6"/></svg> Definition / model</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><ellipse cx="19" cy="9" rx="16" ry="7" fill="#f8fafc" stroke="#475569" stroke-width="1.6"/></svg> Theorem / lemma / remark</div>
      <div class="legend-group">Status</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><ellipse cx="19" cy="9" rx="16" ry="7" fill="#9cec8b" stroke="#1a7f37" stroke-width="1.6"/></svg> Proved as stated</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><ellipse cx="19" cy="9" rx="16" ry="7" fill="#fde68a" stroke="#b45309" stroke-width="1.6"/></svg> Proved (fixed / qualified)</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><ellipse cx="19" cy="9" rx="16" ry="7" fill="#fecdd3" stroke="#be123c" stroke-width="1.6"/></svg> Refuted (counterexample)</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><ellipse cx="19" cy="9" rx="16" ry="7" fill="#f8fafc" stroke="#64748b" stroke-width="1.6" stroke-dasharray="4,3"/></svg> Out of scope / conjecture</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><rect x="3" y="2" width="32" height="14" rx="2" fill="#f0eaf7" stroke="#4d227a" stroke-width="1.6"/></svg> GameTheoryLib foundation</div>
      <div class="legend-group">Hover highlight</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><line x1="3" y1="9" x2="35" y2="9" stroke="var(--dep-prereq)" stroke-width="2.6"/></svg> Prerequisites (uses)</div>
      <div class="legend-row"><svg class="legend-swatch" viewBox="0 0 38 18"><line x1="3" y1="9" x2="35" y2="9" stroke="var(--dep-dependent)" stroke-width="2.6"/></svg> Dependents (used by)</div>
    </div>
  </div>

  <div id="node-actions" role="menu" aria-label="Node actions">
    <button type="button" data-act="pin" title="Keep this highlight after the mouse leaves (Escape to clear)">Pin highlight</button>
    <button type="button" data-act="up" title="Show only this node and everything it depends on">Show prerequisites</button>
    <button type="button" data-act="down" title="Show only this node and everything that depends on it">Show dependents</button>
    <button type="button" data-act="both" title="Show only this node, its prerequisites and its dependents">Show both</button>
  </div>

  <div id="graph">
    <div class="bp-canvas" id="bp-canvas">${svg}</div>
  </div>
</div>

<dialog class="dep-modal-dialog" id="dep-modal">
  <div class="dep-modal-content" id="dep-modal-content"></div>
</dialog>

<script>
(() => {
  const DATA = ${payload};
  const graphEl = document.getElementById('graph');
  const canvas = document.getElementById('bp-canvas');
  const svgEl = canvas.querySelector('svg');
  const legendEl = document.getElementById('Legend');
  const legendArrow = document.getElementById('legend_arrow');
  const actionsEl = document.getElementById('node-actions');
  const modal = document.getElementById('dep-modal');
  const modalContent = document.getElementById('dep-modal-content');
  const statusSel = document.getElementById('status-select');
  const extToggle = document.getElementById('external-toggle');
  const titlesToggle = document.getElementById('titles-toggle');
  const searchInput = document.getElementById('search-input');
  const exitFocusBtn = document.getElementById('exit-focus-btn');
  const statsEl = document.getElementById('dep-stats');
  const libCluster = svgEl.querySelector('.bp-lib-cluster');
  const nodeEls = [...svgEl.querySelectorAll('.bp-node')];
  const edgeEls = [...svgEl.querySelectorAll('.bp-edge')];

  // 1-click standalone SVG download (theme-aware, with inline styles and hidden/transient state stripped)
  const exportBtn = document.getElementById('btn-export-svg');
  if (exportBtn) {
    exportBtn.onclick = () => {
      const dark = document.documentElement.dataset.theme === 'dark';
      const clone = svgEl.cloneNode(true);
      clone.setAttribute('xmlns', 'http://www.w3.org/2000/svg');
      clone.classList.remove('dep-focus');
      for (const hidden of clone.querySelectorAll('.is-hidden')) hidden.remove();
      for (const el of clone.querySelectorAll('.bp-node')) {
        el.classList.remove('dep-self', 'dep-anc', 'dep-desc', 'search-match');
      }
      for (const el of clone.querySelectorAll('.bp-edge')) {
        el.classList.remove('dep-anc', 'dep-desc');
        el.setAttribute('marker-end', 'url(#bp-arrow)');
      }
      const edgeHex = dark ? '#b3a8ba' : '#57606a';
      for (const mPath of clone.querySelectorAll('defs marker path')) {
        const fill = mPath.getAttribute('fill') || '';
        if (fill.includes('var(')) {
          const fallback = fill.match(/,\\s*([^)]+)\\)/)?.[1]?.trim() || edgeHex;
          mPath.setAttribute('fill', fill.includes('--edge') ? edgeHex : fallback);
        }
      }
      const ns = 'http://www.w3.org/2000/svg';
      const styleEl = document.createElementNS(ns, 'style');
      styleEl.textContent = [
        '.bp-svg { font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Helvetica, Arial, sans-serif; }',
        '.bp-edge { fill: none; stroke: ' + edgeHex + '; stroke-width: 1.5; }',
        '.bp-label { font-size: 11.5px; font-weight: 600; text-anchor: middle; dominant-baseline: central; }',
        ...(dark ? [
          '.bp-status-proved .bp-shape { fill: #1b4332; stroke: #52b788 }',
          '.bp-status-proved .bp-label { fill: #d8f3dc }',
          '.bp-status-fixed .bp-shape { fill: #4a3210; stroke: #f59e0b }',
          '.bp-status-fixed .bp-label { fill: #fef3c7 }',
          '.bp-status-counterexample .bp-shape { fill: #4c1625; stroke: #fb7185 }',
          '.bp-status-counterexample .bp-label { fill: #ffe4e6 }',
          '.bp-status-out_of_scope .bp-shape { fill: #231e2b; stroke: #8d8299 }',
          '.bp-status-out_of_scope .bp-label { fill: #c4bacc }',
          '.bp-status-library .bp-shape { fill: #2a2433; stroke: #c3a6f0 }',
          '.bp-status-library .bp-label { fill: #ece6ef }',
          '.bp-lib-cluster rect { fill: #17141f; stroke: #5a4d63 }',
          '.bp-lib-cluster text { fill: #c3a6f0 }',
        ] : []),
      ].join('\\n');
      const bgRect = document.createElementNS(ns, 'rect');
      bgRect.setAttribute('x', '0');
      bgRect.setAttribute('y', '0');
      bgRect.setAttribute('width', clone.getAttribute('width') || '100%');
      bgRect.setAttribute('height', clone.getAttribute('height') || '100%');
      bgRect.setAttribute('rx', '8');
      bgRect.setAttribute('fill', dark ? '#131017' : '#ffffff');
      const defs = clone.querySelector('defs');
      if (defs && defs.nextSibling) {
        clone.insertBefore(bgRect, defs.nextSibling);
        clone.insertBefore(styleEl, bgRect);
      } else {
        clone.prepend(styleEl, bgRect);
      }
      const xml = new XMLSerializer().serializeToString(clone);
      const blob = new Blob([xml], { type: 'image/svg+xml;charset=utf-8' });
      const url = URL.createObjectURL(blob);
      const a = document.createElement('a');
      a.href = url;
      a.download = 'dep_graph.svg';
      a.click();
      setTimeout(() => URL.revokeObjectURL(url), 1000);
    };
  }

  // Standalone theme fallback when site theme.js is not loaded.
  if (!window.__gtlThemeLoaded && !document.querySelector('script[src*="theme.js"]')) {
    const btn = document.getElementById('theme');
    if (btn) btn.addEventListener('click', () => {
      const r = document.documentElement;
      const next = r.dataset.theme === 'dark' ? 'light' : 'dark';
      r.dataset.theme = next;
      try { localStorage.setItem('theme', next); } catch {}
    });
  }

  // Collapsible Legend matching blueprint/src/dep-graph.html
  document.getElementById('legend_title').onclick = () => {
    const open = legendEl.classList.toggle('open');
    legendArrow.innerHTML = open ? '&#9652;' : '&#9662;';
  };

  // Pan & Zoom
  ${GRAPH_VIEW_JS}
  const view = graphView(graphEl, canvas, {
    pad: 20,
    // On a phone the closed legend would cover the first nodes.
    padTop: () => graphEl.clientWidth < 700 ? 54 : 20,
    maxStart: 1.25,
    wheel: true,
  });
  document.getElementById('zoom-in-btn').onclick = () => view.zoom(1.25);
  document.getElementById('zoom-out-btn').onclick = () => view.zoom(1 / 1.25);
  document.getElementById('reset-zoom-btn').onclick = () => {
    pinnedId = null;
    applyHighlight(focusView ? focusView.id : null);
    view.reset();
  };

  // Reachability helpers (prerequisites vs. dependents)
  function reach(startId, key) {
    const seen = new Set([startId]);
    const stack = [startId];
    while (stack.length) {
      for (const nxt of (DATA.nodes[stack.pop()]?.[key] || [])) {
        if (!seen.has(nxt)) { seen.add(nxt); stack.push(nxt); }
      }
    }
    return seen;
  }

  // Hover highlight + Pin + Focused subgraph state
  let pinnedId = null;
  let hoveredId = null;
  let focusView = null; // { id, dir: 'up' | 'down' | 'both' }
  let hideActionsTimer = null;

  function applyHighlight(id) {
    svgEl.classList.toggle('dep-focus', Boolean(id));
    for (const el of nodeEls) el.classList.remove('dep-self', 'dep-anc', 'dep-desc');
    for (const el of edgeEls) {
      el.classList.remove('dep-anc', 'dep-desc');
      el.setAttribute('marker-end', 'url(#bp-arrow)');
    }
    if (!id) return;
    const anc = reach(id, 'preds');
    const desc = reach(id, 'succs');
    for (const el of nodeEls) {
      const nid = el.dataset.nodeId;
      if (nid === id) el.classList.add('dep-self');
      else if (anc.has(nid)) el.classList.add('dep-anc');
      else if (desc.has(nid)) el.classList.add('dep-desc');
    }
    for (const el of edgeEls) {
      const u = el.dataset.from, v = el.dataset.to;
      if (anc.has(u) && anc.has(v)) {
        el.classList.add('dep-anc');
        el.setAttribute('marker-end', 'url(#bp-arrow-prereq)');
      } else if (desc.has(u) && desc.has(v)) {
        el.classList.add('dep-desc');
        el.setAttribute('marker-end', 'url(#bp-arrow-dep)');
      }
    }
  }

  function positionActions(nodeEl, id) {
    const r = nodeEl.getBoundingClientRect();
    const wrap = graphEl.parentElement.getBoundingClientRect();
    actionsEl.style.left = Math.min(wrap.width - 155, Math.max(8, r.right - wrap.left + 6)) + 'px';
    actionsEl.style.top = Math.min(wrap.height - 120, Math.max(8, r.top - wrap.top)) + 'px';
    actionsEl.style.display = 'flex';
    actionsEl.dataset.nodeId = id;
    const pinBtn = actionsEl.querySelector('[data-act="pin"]');
    pinBtn.classList.toggle('on', pinnedId === id);
    pinBtn.textContent = pinnedId === id ? 'Unpin highlight' : 'Pin highlight';
  }
  function hideActionsSoon() {
    clearTimeout(hideActionsTimer);
    hideActionsTimer = setTimeout(() => { actionsEl.style.display = 'none'; }, 180);
  }
  actionsEl.addEventListener('pointerenter', () => clearTimeout(hideActionsTimer));
  actionsEl.addEventListener('pointerleave', () => {
    hideActionsSoon();
    if (!pinnedId) applyHighlight(null);
  });

  function applyVisibility() {
    const st = statusSel.value;
    const showExt = extToggle.checked;
    let allowed = null;
    if (focusView) {
      const up = reach(focusView.id, 'preds');
      const down = reach(focusView.id, 'succs');
      allowed = focusView.dir === 'up' ? up : focusView.dir === 'down' ? down : new Set([...up, ...down]);
    }
    let visNodes = 0, visExt = 0, visEdges = 0;
    const visibleIds = new Set();
    for (const el of nodeEls) {
      const n = DATA.nodes[el.dataset.nodeId];
      let show = true;
      if (n.isLibrary && !showExt) show = false;
      if (st !== 'ALL' && !n.isLibrary && n.status !== st) show = false;
      if (allowed && !allowed.has(n.id)) show = false;
      el.classList.toggle('is-hidden', !show);
      if (show) { visibleIds.add(n.id); if (n.isLibrary) visExt++; else visNodes++; }
    }
    if (libCluster) libCluster.classList.toggle('is-hidden', visExt === 0);
    for (const el of edgeEls) {
      const show = visibleIds.has(el.dataset.from) && visibleIds.has(el.dataset.to);
      el.classList.toggle('is-hidden', !show);
      if (show) visEdges++;
    }
    exitFocusBtn.style.display = focusView ? '' : 'none';
    const focusLabel = { up: 'Prerequisites of ', down: 'Dependents of ', both: 'Prerequisites & dependents of ' };
    statsEl.textContent = (focusView ? focusLabel[focusView.dir] + DATA.nodes[focusView.id].label + ': ' : '') +
      visNodes + ' nodes' + (visExt ? ' (+' + visExt + ' GameTheoryLib)' : '') + ' · ' + visEdges + ' edges';
  }

  /** Show the nodes left by a filter or a focus, the focused one first. */
  function revealVisible(id) {
    const shown = nodeEls.filter(el => !el.classList.contains('is-hidden'));
    view.reveal(shown.sort((a, b) => (b.dataset.nodeId === id) - (a.dataset.nodeId === id)));
  }

  function enterFocus(id, dir) {
    focusView = { id, dir };
    pinnedId = null;
    actionsEl.style.display = 'none';
    applyHighlight(id);
    applyVisibility();
    revealVisible(id);
  }

  exitFocusBtn.onclick = () => {
    focusView = null;
    pinnedId = null;
    applyHighlight(null);
    applyVisibility();
    view.reset();
  };

  for (const btn of actionsEl.querySelectorAll('button[data-act]')) {
    btn.onclick = () => {
      const id = actionsEl.dataset.nodeId;
      const act = btn.dataset.act;
      if (act === 'pin') {
        pinnedId = pinnedId === id ? null : id;
        applyHighlight(pinnedId);
        positionActions(svgEl.querySelector('[data-node-id="' + CSS.escape(id) + '"]'), id);
      } else {
        enterFocus(id, act);
      }
    };
  }

  // Toggle Human titles vs. Lean names
  const origLines = new Map(nodeEls.map(el => [el.dataset.nodeId, [...el.querySelectorAll('text.bp-label')].map(t => t.textContent)]));
  titlesToggle.onchange = () => {
    const human = titlesToggle.checked;
    for (const el of nodeEls) {
      const id = el.dataset.nodeId;
      const texts = [...el.querySelectorAll('text.bp-label')];
      if (!texts.length) continue;
      if (human) {
        const orig = origLines.get(id) || [];
        texts.forEach((t, i) => { t.textContent = orig[i] || ''; t.style.display = ''; });
      } else {
        const short = DATA.nodes[id]?.leanShort || id;
        texts[0].textContent = short.length > 22 ? short.slice(0, 21) + '…' : short;
        texts.slice(1).forEach(t => { t.style.display = 'none'; });
      }
    }
  };

  statusSel.onchange = () => {
    applyVisibility();
    if (statusSel.value !== 'ALL') revealVisible();
  };
  extToggle.onchange = applyVisibility;

  // Search with amber highlight + Enter-to-zoom
  function runSearch(zoomToFirst) {
    const q = searchInput.value.trim().toLowerCase();
    let firstEl = null;
    if (!q && !pinnedId) applyHighlight(focusView ? focusView.id : null);
    for (const el of nodeEls) {
      const n = DATA.nodes[el.dataset.nodeId];
      const hit = Boolean(q) && (n.label + ' ' + (n.leanDecl || '') + ' ' + n.summary).toLowerCase().includes(q);
      el.classList.toggle('search-match', hit);
      if (hit && !firstEl) firstEl = el;
    }
    if (zoomToFirst && firstEl) {
      view.centre(firstEl.getBBox(), 1.35);
      applyHighlight(firstEl.dataset.nodeId);
    }
  }
  searchInput.addEventListener('input', () => runSearch(false));
  searchInput.addEventListener('keydown', e => { if (e.key === 'Enter') { e.preventDefault(); runSearch(true); } });

  document.addEventListener('keydown', e => {
    if (e.key === 'Escape') {
      if (modal.open) modal.close();
      else { pinnedId = null; applyHighlight(null); actionsEl.style.display = 'none'; }
    }
  });

  function typeset(el) {
    if (window.renderMathInElement) {
      window.renderMathInElement(el, {
        delimiters: [
          { left: '$$', right: '$$', display: true },
          { left: '$', right: '$', display: false },
          { left: '\\\\(', right: '\\\\)', display: false },
          { left: '\\\\[', right: '\\\\]', display: true },
        ],
        throwOnError: false,
      });
    }
  }
  function escHtml(s) {
    return String(s || '').replace(/&/g,'&amp;').replace(/</g,'&lt;').replace(/>/g,'&gt;').replace(/"/g,'&quot;');
  }

  function fmtStmt(s) {
    return escHtml(s).replace(/\`([^\`]+)\`/g, '<code>$1</code>');
  }

  function openModal(id) {
    const n = DATA.nodes[id];
    if (!n) return;
    actionsEl.style.display = 'none';
    const axClass = n.verification === 'Failed' ? 'pill-counterexample' : 'pill-out_of_scope';
    const axBadge = n.status === 'out_of_scope' ? '' : '<span class="pill ' + axClass + '">Axiom check · ' +
      escHtml(n.axiomLabel) + '</span>';
    const errHtml = n.errataIds.map(eid => {
      const e = DATA.errata[eid];
      if (!e) return '';
      const cls = e.kind === 'counterexample' ? 'modal-err' : 'modal-err is-fixed';
      return '<div class="' + cls + '"><strong>' + escHtml(e.title) + '</strong> (' + escHtml(e.paperRef || '') + ')<br>' +
        fmtStmt(e.counterexample || e.issue || '') +
        (e.latexFix ? '<br><strong>Suggested fix:</strong> ' + fmtStmt(e.latexFix) : '') + '</div>';
    }).join('');
    const chips = (ids, label) => ids.length ? '<div><strong>' + label + ':</strong><div class="modal-chips">' +
      ids.map(cid => '<button type="button" class="modal-chip" data-jump="' + escHtml(cid) + '">' + escHtml(DATA.nodes[cid]?.label || cid) + '</button>').join('') +
      '</div></div>' : '';

    modalContent.innerHTML =
      '<div class="dep-modal-head"><div><div class="dep-modal-breadcrumb">' + escHtml(n.isLibrary ? 'GameTheoryLib foundation' : n.kind.toUpperCase()) + '</div><h2>' + escHtml(n.label) + '</h2></div>' +
      '<button type="button" class="dep-closebtn" id="modal-close" aria-label="Close">✕</button></div>' +
      '<div><span class="pill pill-' + escHtml(n.status) + '">' + escHtml(n.statusLabel) + '</span> ' + axBadge + '</div>' +
      '<div class="modal-stmt">' + fmtStmt(n.statement || n.summary) + '</div>' +
      errHtml +
      (n.leanDecl ? '<div id="modal-decl"><strong>Lean:</strong> <code>' + escHtml(n.leanDecl) + '</code></div>' : '') +
      chips(n.preds, 'Prerequisites (uses)') +
      chips(n.succs, 'Dependents (used by)') +
      '<div id="dep-modal-focus"><span>Dependency graph of this result:</span>' +
      '<button type="button" data-dir="up">Prerequisites</button>' +
      '<button type="button" data-dir="down">Dependents</button>' +
      '<button type="button" data-dir="both">Both</button></div>';
    if (DATA.reportHref && !n.isLibrary) {
      const proof = document.createElement('a');
      proof.href = DATA.reportHref + '#proof-' + encodeURIComponent(id);
      proof.textContent = 'Steps of this proof in the report';
      modalContent.append(proof);
    }

    if (n.leanDecl) {
      const row = document.getElementById('modal-decl');
      if (n.blueprintUrl) {
        const bpEl = document.createElement('a');
        bpEl.href = n.blueprintUrl;
        bpEl.target = '_blank';
        bpEl.rel = 'noopener';
        bpEl.textContent = 'GameTheoryLib Blueprint ↗';
        row.append(' · ', bpEl);
      }
      if (n.sourceUrl) {
        const linkEl = document.createElement('a');
        linkEl.href = n.sourceUrl;
        linkEl.target = '_blank';
        linkEl.rel = 'noopener';
        linkEl.textContent = (n.sourceLabel || 'Source') + ' ↗';
        row.append(' · ', linkEl);
      }
    }
    document.getElementById('modal-close').onclick = () => modal.close();
    for (const b of modalContent.querySelectorAll('[data-jump]')) b.onclick = () => openModal(b.dataset.jump);
    for (const b of modalContent.querySelectorAll('#dep-modal-focus button')) {
      b.onclick = () => { modal.close(); enterFocus(id, b.dataset.dir); };
    }
    typeset(modalContent);
    if (!modal.open) modal.showModal();
  }
  modal.addEventListener('click', e => { if (e.target === modal) modal.close(); });

  for (const el of nodeEls) {
    const id = el.dataset.nodeId;
    // Touch has no hover: the menu would open under the finger. A tap opens the statement, which has the same actions.
    el.addEventListener('pointerenter', e => {
      if (e.pointerType === 'touch') return;
      clearTimeout(hideActionsTimer);
      hoveredId = id;
      if (!pinnedId) applyHighlight(id);
      positionActions(el, id);
    });
    el.addEventListener('pointerleave', e => {
      if (e.pointerType === 'touch') return;
      hoveredId = null;
      hideActionsSoon();
      if (!pinnedId) applyHighlight(focusView ? focusView.id : null);
    });
    el.addEventListener('click', () => openModal(id));
    el.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); openModal(id); } });
  }

  applyVisibility();
  // The node count just written can wrap the toolbar, which shrinks the stage.
  view.reset();
  if (location.hash.length > 1) {
    const target = decodeURIComponent(location.hash.slice(1));
    if (DATA.nodes[target]) enterFocus(target, 'both');
  }
})();
</script>
</body>
</html>
`
}

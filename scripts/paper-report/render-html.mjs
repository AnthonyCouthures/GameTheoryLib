import { STATUS_STYLE, renderBlueprintSvg } from './graph.mjs'
import { getReferences, linkFindings } from './references.mjs'
import { FINDING_META, getFindings, summarizeCounts } from './render-readme.mjs'

const esc = s => String(s ?? '')
  .replaceAll('&', '&amp;')
  .replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;')
  .replaceAll('"', '&quot;')
  .replaceAll("'", '&#39;')

function formatInline(text) {
  return esc(text)
    .replace(/`([^`]+)`/g, '<code>$1</code>')
    .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
    .replace(/\*([^*]+)\*/g, '<em>$1</em>')
}

/** Lightweight Markdown-to-HTML renderer for BLIND_AUDIT.md that preserves LaTeX math ($...$, $$...$$), ordered lists, and nested sub-bullets. */
function renderMarkdown(md) {
  const lines = String(md ?? '').replace(/\r\n/g, '\n').split('\n')
  const out = []
  let listType = null // 'ul' | 'ol' | null
  let inSubList = false
  let liOpen = false
  let inMath = false
  let mathBuf = []

  const closeSub = () => { if (inSubList) { out.push('</ul>'); inSubList = false } }
  const closeLi = () => { closeSub(); if (liOpen) { out.push('</li>'); liOpen = false } }
  const closeList = () => { closeLi(); if (listType) { out.push(`</${listType}>`); listType = null } }

  for (const raw of lines) {
    const line = raw.trimEnd()
    if (line.trim() === '$$' || (!inMath && line.trim() === '```math') || (inMath && line.trim() === '```')) {
      closeList()
      if (!inMath) { inMath = true; mathBuf = [] }
      else { out.push(`<div class="math-block">$$\n${esc(mathBuf.join('\n'))}\n$$</div>`); inMath = false }
      continue
    }
    if (inMath) { mathBuf.push(line); continue }
    if (!line.trim()) {
      closeSub()
      continue
    }
    const h = line.match(/^(#{1,4})\s+(.+)$/)
    if (h) {
      closeList()
      const lvl = Math.min(4, h[1].length + 1)
      out.push(`<h${lvl}>${formatInline(h[2])}</h${lvl}>`)
      continue
    }
    const subLi = line.match(/^\s+[-*]\s+(.+)$/)
    if (subLi && liOpen) {
      if (!inSubList) { out.push('<ul>'); inSubList = true }
      out.push(`<li>${formatInline(subLi[1])}</li>`)
      continue
    }
    const uli = line.match(/^[-*]\s+(.+)$/)
    if (uli) {
      if (listType !== 'ul') { closeList(); out.push('<ul>'); listType = 'ul' }
      else closeLi()
      out.push(`<li>${formatInline(uli[1])}`)
      liOpen = true
      continue
    }
    const oli = line.match(/^(\d+)\.\s+(.+)$/)
    if (oli) {
      if (listType !== 'ol') { closeList(); out.push('<ol>'); listType = 'ol' }
      else closeLi()
      out.push(`<li>${formatInline(oli[2])}`)
      liOpen = true
      continue
    }
    closeList()
    out.push(`<p>${formatInline(line)}</p>`)
  }
  closeList()
  return out.join('\n')
}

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

const MARK_SVG = `<svg class="mark" aria-hidden="true" width="24" height="24" viewBox="0 0 42 42"><path d="M5 30 18 5l19 11-13 21L5 30l32-14M18 5l6 32" fill="none" stroke="currentColor" stroke-linejoin="round" stroke-width="2.2"/><circle cx="18" cy="5" r="4.3" fill="currentColor"/><circle cx="37" cy="16" r="4.3" fill="currentColor"/><circle cx="24" cy="37" r="4.3" fill="currentColor"/><circle cx="5" cy="30" r="4.3" fill="currentColor"/><circle cx="21.4" cy="22.8" r="4.3" class="mark-dot"/></svg>`

const BUILTIN_THEME_BTN = `<button type="button" id="theme" aria-label="Switch theme" title="Switch theme">
  <svg class="theme-light" aria-hidden="true" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M16 12a4 4 0 1 1-8 0 4 4 0 1 1 8 0ZM12 2v2.5M12 19.5V22M2 12h2.5M19.5 12H22M4.9 4.9l1.8 1.8M17.3 17.3l1.8 1.8M4.9 19.1l1.8-1.8M17.3 6.7l1.8-1.8"/></svg>
  <svg class="theme-dark" aria-hidden="true" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"><path d="M20.5 14.2A8.8 8.8 0 1 1 9.8 3.5a7 7 0 0 0 10.7 10.7Z"/></svg>
</button>`

/**
 * Render a zero-install, single-file interactive HTML Verification & Errata Report
 * matching GameTheoryLib's native topbar, subpage header, light/dark toggle,
 * classical Lean blueprint dependency graph, statement modals, KaTeX math,
 * copy-pasteable LaTeX fixes, and clean Print-to-PDF layout.
 */
export function renderHtmlReport(
  manifest,
  graph,
  {
    blindAuditMd = '',
    graphHref = '',
    themeScript = '',
    themeBtnHtml = '',
    homeHref = 'https://gametheorylib.org/',
    papersHref = 'https://gametheorylib.org/papers.html',
  } = {}
) {
  const counts = summarizeCounts(manifest)
  const total = Math.max(1, counts.proved + counts.fixed + counts.counterexample + counts.out_of_scope)
  const paper = manifest.paper ?? {}
  const cleanAxioms = !graph.hasUnexpectedAxioms
  const svg = renderBlueprintSvg(graph, { interactive: true })

  const findings = getFindings(manifest)
  const errataById = Object.fromEntries(findings.map(e => [e.id, e]))
  const nodeData = Object.fromEntries(graph.nodes.map(n => [n.id, {
    id: n.id,
    label: n.label,
    kind: n.kind,
    status: n.status,
    statusLabel: STATUS_STYLE[n.status]?.label ?? n.status,
    leanDecl: n.leanDecl,
    sourceUrl: n.isLibrary ? n.docsUrl : repoBlobUrl(manifest, n.file, n.line),
    sourceLabel: n.isLibrary ? 'API Docs' : (n.file ? `${n.file}${n.line ? ':' + n.line : ''}` : null),
    blueprintUrl: n.isLibrary ? n.blueprintUrl : null,
    summary: n.summary,
    statement: n.statement,
    axioms: n.axioms,
    unexpectedAxioms: n.unexpectedAxioms,
    errataIds: n.errataIds,
    preds: graph.preds.get(n.id) ?? [],
    succs: graph.succs.get(n.id) ?? [],
    isLibrary: n.isLibrary,
  }]))

  const venueParts = [
    paper.journal || paper.booktitle,
    paper.volume ? `${paper.volume}${paper.number ? `(${paper.number})` : ''}` : null,
    paper.pages || paper.articleNumber,
    paper.year ? `(${paper.year})` : null,
  ].filter(Boolean).join(', ')

  const findingKindClass = kind => {
    if (kind === 'counterexample') return 'tag-counter'
    if (kind === 'strengthening') return 'tag-strength'
    if (kind === 'omitted_case') return 'tag-omitted'
    return 'tag-fixed'
  }

  const { resultOf, findingsOf } = linkFindings(manifest)
  const errataCards = findings.map((e, idx) => {
    const result = manifest.results?.[resultOf[idx]]
    const meta = FINDING_META[e.kind] ?? FINDING_META.fixed
    const tagClass = findingKindClass(e.kind)
    const url = repoBlobUrl(manifest, e.file, e.line)
    const detailParts = [
      e.leanSnippet ? `<div class="snippet-wrap"><div class="snippet-head"><span>Lean 4 declaration${e.file ? ` · <code>${esc(e.file)}${e.line ? ':' + e.line : ''}</code>` : ''}</span>${url ? `<a href="${esc(url)}" target="_blank" rel="noopener">Open in repository ↗</a>` : ''}</div><pre><code>${esc(e.leanSnippet)}</code></pre></div>` : '',
      e.blindTranslation ? `<div class="blind-note"><strong>Blind back-translation:</strong> ${formatInline(e.blindTranslation)}</div>` : '',
    ].filter(Boolean).join('\n        ')
    const detailsHtml = detailParts ? `<details class="finding-details">
      <summary>View Lean statement${e.blindTranslation ? ' &amp; blind back-translation' : ''} ▾</summary>
      <div class="finding-details-body">
        ${detailParts}
      </div>
    </details>` : ''
    return `<article class="erratum-card ${tagClass}" id="erratum-${esc(e.id || idx + 1)}">
      <header class="erratum-head">
        <span class="pill ${tagClass}">${esc(meta.label)}</span>
        <span class="erratum-ref">${esc(e.paperRef ?? '')}</span>
        ${result ? `<a class="erratum-back" href="#result-${resultOf[idx] + 1}">Table entry: ${esc(result.label)}</a>` : ''}
        <h3>Finding ${idx + 1}: ${esc(e.title)}</h3>
      </header>
      <div class="erratum-grid">
        <div class="erratum-col">
          <h4>${esc(meta.col1)}</h4>
          <p>${formatInline(e.printed ?? e.issue ?? '')}</p>
        </div>
        <div class="erratum-col">
          <h4>${esc(meta.col2)}</h4>
          <p>${formatInline(e.counterexample ?? e.issue ?? '')}</p>
          ${e.leanDecl ? `<p class="witness"><strong>Lean witness:</strong> ${url
            ? `<a href="${esc(url)}" target="_blank" rel="noopener" title="${esc(e.leanDecl)}"><code>${esc(shortLeanName(e.leanDecl))}</code></a>`
            : `<code title="${esc(e.leanDecl)}">${esc(shortLeanName(e.leanDecl))}</code>`}</p>` : ''}
        </div>
        <div class="erratum-col erratum-fix">
          <div class="fix-head">
            <h4>${esc(meta.col3)}</h4>
            ${e.latexFix ? `<button type="button" class="copy-btn" data-copy="${esc(e.latexFix)}">Copy LaTeX</button>` : ''}
          </div>
          ${e.latexFix ? `<p>${formatInline(e.latexFix)}</p>` : '<p class="muted">See formalization notes.</p>'}
        </div>
      </div>
      ${detailsHtml}
    </article>`
  }).join('\n')

  const findingStripParts = [
    counts.discrepancies ? `<span class="pill tag-fixed">${counts.discrepancies} discrepanc${counts.discrepancies === 1 ? 'y' : 'ies'} / counterexample${counts.discrepancies === 1 ? '' : 's'}</span>` : '',
    counts.strengthenings ? `<span class="pill tag-strength">${counts.strengthenings} strengthening${counts.strengthenings === 1 ? '' : 's'} (weaker hyp.)</span>` : '',
    counts.omittedCases ? `<span class="pill tag-omitted">${counts.omittedCases} routine case${counts.omittedCases === 1 ? '' : 's'} completed</span>` : '',
  ].filter(Boolean).join(' ')

  const modelingRows = (manifest.modelingAssumptions ?? []).map(m => `<tr>
      <td><strong>${formatInline(m.scope ?? '')}</strong></td>
      <td>${m.paper ? `<p class="delta-line"><strong>Paper:</strong> ${formatInline(m.paper)}</p>` : ''}${m.lean ? `<p class="delta-line"><strong>Lean:</strong> ${formatInline(m.lean)}</p>` : ''}</td>
      <td>${formatInline(m.boundary ?? '')}</td>
    </tr>`).join('\n')

  const libNodes = graph.nodes.filter(n => n.isLibrary)
  const libChipsHtml = libNodes.map(n => `<span class="gtl-chip">
      <a href="${esc(n.docsUrl)}" target="_blank" rel="noopener" title="${esc(n.leanDecl)}"><code>${esc(shortLeanName(n.leanDecl))}</code> ↗</a>
      ${n.blueprintUrl ? `<a class="gtl-chip-bp" href="${esc(n.blueprintUrl)}" target="_blank" rel="noopener">Blueprint ↗</a>` : ''}
    </span>`).join('\n')

  const trackedDecls = graph.nodes.filter(n => !n.isLibrary && n.leanDecl)
  const axiomLines = trackedDecls.map(n => {
    const axs = n.axioms?.length ? n.axioms : ['propext', 'Classical.choice', 'Quot.sound']
    return `'${n.leanDecl}' depends on axioms: [${axs.join(', ')}]`
  }).join('\n')

  const reproCmds = [
    'lake exe cache get          # download Mathlib binaries',
    'lake build                  # verify 0 sorry (-EhasSorry)',
    `lake env lean ${manifest.checkFile || 'Check.lean'}    # print axioms of headline theorems`,
  ].join('\n')

  const protocolText = manifest.blindAuditProtocol
    || 'Back-translated from the `.lean` files alone (without access to the paper PDF) in an independent session, then compared against the published paper to check semantic faithfulness of definitions and statements.'

  const prov = manifest.provenance ?? {}
  const nonVacUrl = prov.nonVacuityWitness?.file
    ? repoBlobUrl(manifest, prov.nonVacuityWitness.file, prov.nonVacuityWitness.line)
    : null
  const provRows = [
    prov.paperVersion && ['Paper version audited', formatInline(prov.paperVersion)],
    prov.auditDate && ['Audit date', esc(prov.auditDate)],
    prov.formalizerModel && ['Formalization tool / model', formatInline(prov.formalizerModel)],
    prov.blindAuditModel && ['Blind audit model', formatInline(prov.blindAuditModel)],
    prov.humanReviewedBy && ['Human semantic review', formatInline(prov.humanReviewedBy)],
    prov.nonVacuityWitness?.leanDecl && ['Non-vacuity witness',
      `${nonVacUrl ? `<a href="${esc(nonVacUrl)}" target="_blank" rel="noopener" title="${esc(prov.nonVacuityWitness.leanDecl)}"><code>${esc(shortLeanName(prov.nonVacuityWitness.leanDecl))}</code> ↗</a>` : `<code>${esc(shortLeanName(prov.nonVacuityWitness.leanDecl))}</code>`}${prov.nonVacuityWitness.note ? ` — ${formatInline(prov.nonVacuityWitness.note)}` : ''}`],
    prov.errataStatus && ['Errata / author status', formatInline(prov.errataStatus)],
    prov.license && ['License', `<code>${esc(prov.license)}</code>`],
  ].filter(Boolean)
  const provHtml = provRows.length ? `<div class="prov-card">
        <h3>Audit Provenance &amp; AI Disclosure</h3>
        <dl class="prov-grid">${provRows.map(([k, v]) => `<div><dt>${esc(k)}</dt><dd>${v}</dd></div>`).join('')}</dl>
      </div>` : ''

  const resultRows = (manifest.results ?? []).map((r, i) => {
    const links = findingsOf[i].map(f => `<a href="#erratum-${esc(findings[f].id || f + 1)}">Finding ${f + 1}</a>`).join(', ')
    const st = STATUS_STYLE[r.status] ?? STATUS_STYLE.proved
    const id = r.id || r.leanDecl || r.label.toLowerCase().replace(/[^a-z0-9]+/g, '_')
    const url = repoBlobUrl(manifest, r.file, r.line)
    return `<tr id="result-${i + 1}">
      <td><button type="button" class="row-node-btn" data-open-node="${esc(id)}">${esc(r.label)}</button></td>
      <td><span class="pill pill-${esc(r.status)}">${esc(st.short)}</span></td>
      <td>${r.leanDecl ? (url ? `<a href="${esc(url)}" target="_blank" rel="noopener"><code>${esc(r.leanDecl)}</code></a>` : `<code>${esc(r.leanDecl)}</code>`) : '—'}</td>
      <td>${formatInline(r.summary ?? '')}${links ? ` <span class="finding-links">See ${links}.</span>` : ''}</td>
    </tr>`
  }).join('\n')

  const referenceItems = getReferences(manifest).map(r => {
    const parts = [
      r.authors.length && esc(r.authors.join(', ')),
      r.venue ? esc(r.title) : `<em>${esc(r.title)}</em>`,
      [r.venue && `<em>${esc(r.venue)}</em>`, esc(r.details)].filter(Boolean).join(' '),
      r.doi && `<a href="https://doi.org/${esc(r.doi)}" target="_blank" rel="noopener">doi:${esc(r.doi)}</a>`,
      r.url && `<a href="${esc(r.url)}" target="_blank" rel="noopener">${esc(r.url)}</a>`,
    ].filter(Boolean)
    return `<li id="ref-${r.key}"><span>[${r.n}]</span><span>${parts.join('. ')}.</span></li>`
  }).join('\n        ')

  const topNavItems = [
    papersHref && `<a class="nav-back" href="${esc(papersHref)}">← All papers</a>`,
    '<a href="#" aria-current="page">Audit Report</a>',
    graphHref && `<a href="${esc(graphHref)}">Dependency graph</a>`,
    manifest.pdfUrl && `<a href="${esc(manifest.pdfUrl)}">PDF</a>`,
    paper.doi && `<a href="https://doi.org/${esc(paper.doi)}" target="_blank" rel="noopener">Paper DOI ↗</a>`,
    manifest.repo && `<a href="${esc(manifest.repo)}" target="_blank" rel="noopener">GitHub ↗</a>`,
  ].filter(Boolean).join('\n        ')

  const payload = JSON.stringify({ nodes: nodeData, errata: errataById }).replaceAll('<', '\\u003c')

  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">${themeScript ? `\n  ${themeScript}` : `\n  <script>{try{const t=localStorage.getItem('theme');document.documentElement.dataset.theme=(t==='light'||t==='dark')?t:(matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light');}catch{}}</script>`}
  <title>Formalization Audit Report · ${esc(paper.title ?? manifest.title ?? 'Paper')}</title>
  <link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css" crossorigin="anonymous">
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js" crossorigin="anonymous"></script>
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js" crossorigin="anonymous"></script>
  <style>
    :root {
      --bg: #ffffff; --surface: #ffffff; --paper: #fcf9fb; --paper-alt: #f5f0f5;
      --ink: #000000; --muted: #404046; --line: #e4dae2; --line-strong: #cbbbc8;
      --plum: #4d227a; --plum-fill: #4d227a; --heading: #8f185d; --accent: #9c1963; --wash-plum: #f0eaf7;
      --mark: #4a237a; --mark-dot: #b01e6e;
      --good: #146c43; --good-bg: #eaf7f0; --good-line: #a7dfc0;
      --strength: #0f766e; --strength-bg: #e6f7f5; --strength-line: #99e2d8;
      --fixed: #9a4708; --fixed-bg: #fef7e0; --fixed-line: #f3d27a;
      --counter: #a61439; --counter-bg: #fff0f3; --counter-line: #f6b2c2;
      --scope: #475569; --scope-bg: #f1f5f9; --scope-line: #cbd5e1;
      --edge: #6b6375;
      --sans: 'Open Sans', 'Inter', 'Segoe UI', -apple-system, BlinkMacSystemFont, sans-serif;
      --mono: 'Cascadia Mono', Consolas, 'SFMono-Regular', Menlo, monospace;
    }
    @media screen {
      :root[data-theme="dark"] {
        color-scheme: dark;
        --bg: #131017; --surface: #1e1925; --paper: #18141d; --paper-alt: #251f2c;
        --ink: #ece6ef; --muted: #b3a8ba; --line: #3a3142; --line-strong: #5a4d63;
        --plum: #c3a6f0; --plum-fill: #6b3aa3; --heading: #f08cc0; --accent: #f285bd; --wash-plum: #2e2340;
        --mark: #c3a6f0; --mark-dot: #f285bd;
        --good: #7ae0a9; --good-bg: #153526; --good-line: #2f6d4c;
        --strength: #5eead4; --strength-bg: #123331; --strength-line: #276862;
        --fixed: #fcd34d; --fixed-bg: #3b2a0e; --fixed-line: #7a5418;
        --counter: #fda4af; --counter-bg: #401522; --counter-line: #8c2841;
        --scope: #cbd5e1; --scope-bg: #24212e; --scope-line: #4b465c;
        --edge: #a79cb5;
      }
      :root[data-theme="dark"] .bp-status-proved .bp-shape { fill: #1b4332; stroke: #52b788 }
      :root[data-theme="dark"] .bp-status-proved .bp-label { fill: #d8f3dc }
      :root[data-theme="dark"] .bp-status-fixed .bp-shape { fill: #4a3210; stroke: #f59e0b }
      :root[data-theme="dark"] .bp-status-fixed .bp-label { fill: #fef3c7 }
      :root[data-theme="dark"] .bp-status-counterexample .bp-shape { fill: #4c1625; stroke: #fb7185 }
      :root[data-theme="dark"] .bp-status-counterexample .bp-label { fill: #ffe4e6 }
      :root[data-theme="dark"] .bp-status-out_of_scope .bp-shape { fill: #231e2b; stroke: #8d8299 }
      :root[data-theme="dark"] .bp-status-out_of_scope .bp-label { fill: #c4bacc }
      :root[data-theme="dark"] .bp-status-library .bp-shape { fill: #2e2340; stroke: #c3a6f0 }
      :root[data-theme="dark"] .bp-status-library .bp-label { fill: #ece6ef }
      :root[data-theme="dark"] .bp-lib-cluster rect { fill: #1d1727; stroke: #5a4d63 }
      :root[data-theme="dark"] .bp-lib-cluster text { fill: #c3a6f0 }
    }
    * { box-sizing: border-box }
    body { margin: 0; font: 15.5px/1.62 var(--sans); background: var(--bg); color: var(--ink) }
    a { color: var(--accent); text-decoration: none }
    a:hover { text-decoration: underline }
    code { font-family: var(--mono); font-size: .88em; background: var(--paper-alt); padding: .12em .35em; border-radius: 4px }
    .wrap { width: min(1080px, 91vw); margin: 0 auto }

    /* Native GameTheoryLib topbar */
    header.topbar { border-bottom: 1px solid var(--line); background: var(--surface); position: relative; z-index: 40 }
    .bar { min-height: 56px; display: flex; align-items: center; justify-content: space-between; gap: 14px; flex-wrap: wrap; padding: 6px 0 }
    .brand { display: inline-flex; align-items: center; gap: 8px; font: 700 1.04rem/1 var(--sans); letter-spacing: -.025em; color: var(--ink); white-space: nowrap }
    .brand:hover { color: var(--accent); text-decoration: none }
    .brand .mark { color: var(--mark); flex-shrink: 0 }
    .brand .mark-dot { fill: var(--mark-dot) }
    .top-nav { display: flex; align-items: center; gap: 18px; flex-wrap: wrap; font-size: .89rem }
    .top-nav a { color: var(--ink); font-weight: 500; padding: 14px 0; position: relative }
    .top-nav a:hover { color: var(--accent); text-decoration: none }
    .top-nav a[aria-current="page"] { color: var(--heading); font-weight: 600 }
    .top-nav a[aria-current="page"]::after { content: ''; position: absolute; inset: auto 0 -1px; height: 2px; background: var(--mark-dot) }
    .top-nav a.nav-back { color: var(--plum); font-weight: 600 }
    .top-nav a.nav-back:hover { color: var(--accent) }
    .top-tools { display: flex; align-items: center; gap: 10px }
    .top-btn { border: 1px solid var(--line-strong); background: var(--paper); color: var(--ink); border-radius: 6px; padding: 5px 11px; font: 600 .82rem var(--sans); cursor: pointer }
    .top-btn:hover { border-color: var(--accent); color: var(--accent) }
    #theme { display: inline-flex; align-items: center; padding: 5px; border: 0; background: none; color: var(--ink); cursor: pointer }
    #theme:hover { color: var(--accent) }
    [data-theme="dark"] #theme .theme-light, :root:not([data-theme="dark"]) #theme .theme-dark { display: none }

    /* Subpage banner matching GameTheoryLib .page-header.subpage-header */
    .hero { background: linear-gradient(125deg, #321963 0%, #6e1b6e 52%, #b01e6e 100%); color: #fff; padding: 26px 0 28px }
    .eyebrow { font: 700 .74rem/1 var(--mono); text-transform: uppercase; letter-spacing: .07em; opacity: .88; margin-bottom: 8px; display: block }
    .hero h1 { margin: 0 0 6px; font-size: clamp(1.4rem, 2.5vw, 1.95rem); font-weight: 600; letter-spacing: -.018em; line-height: 1.24 }
    .hero-meta { margin: 0; opacity: .92; font-size: .95rem }
    .hero code { background: rgba(255, 255, 255, .2); color: #fff }
    .cert-bar { display: flex; flex-wrap: wrap; align-items: center; gap: 10px 18px; margin-top: 15px; padding: 10px 14px; border-radius: 8px; background: rgba(255,255,255,.12); border: 1px solid rgba(255,255,255,.25); font-size: .85rem }
    .cert-ok { background: #146c43; color: #fff; padding: 3px 10px; border-radius: 999px; font-weight: 700 }
    .cert-warn { background: #be123c; color: #fff; padding: 3px 10px; border-radius: 999px; font-weight: 700 }
    .cert-bar a { color: #fff; text-decoration: underline; text-underline-offset: 2px }

    main { padding: 26px 0 64px; display: grid; grid-template-columns: minmax(0, 1fr); gap: 34px }
    section h2 { margin: 0 0 12px; font-size: clamp(1.24rem, 1.8vw, 1.42rem); color: var(--heading); border-bottom: 1px solid var(--line); padding-bottom: 6px }

    .score-grid { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 12px }
    .score-card { border: 1px solid var(--line); border-radius: 9px; padding: 14px 16px; background: var(--surface) }
    .score-card strong { display: block; font-size: 1.9rem; line-height: 1.15 }
    .score-card span { font-size: .84rem; color: var(--muted); font-weight: 600 }
    .sc-proved strong { color: var(--good) }
    .sc-fixed strong { color: var(--fixed) }
    .sc-counter strong { color: var(--counter) }
    .sc-scope strong { color: var(--scope) }
    .cov-bar { display: flex; height: 10px; border-radius: 999px; overflow: hidden; margin-top: 12px; background: var(--paper-alt); border: 1px solid var(--line) }
    .cov-seg { height: 100% }

    /* Classical Blueprint Graph Panel */
    .bp-shell { border: 1px solid var(--line-strong); border-radius: 10px; background: var(--surface); overflow: hidden }
    .bp-toolbar { display: flex; flex-wrap: wrap; align-items: center; gap: 8px 10px; padding: 10px 14px; background: var(--paper); border-bottom: 1px solid var(--line); font-size: .84rem }
    .bp-toolbar input, .bp-toolbar select, .bp-toolbar button { border: 1px solid var(--line-strong); border-radius: 6px; padding: 5px 10px; background: var(--surface); color: var(--ink); font: 600 .82rem var(--sans) }
    .bp-toolbar input[type="search"] { min-width: 220px }
    .bp-toolbar button { cursor: pointer }
    .bp-toolbar button:hover { border-color: var(--accent); color: var(--accent) }
    .bp-open-full { border: 1px solid var(--line-strong); border-radius: 6px; padding: 5px 10px; background: var(--wash-plum); color: var(--plum); font: 600 .82rem var(--sans); text-decoration: none }
    .bp-open-full:hover { border-color: var(--accent); color: var(--accent); text-decoration: none }
    .bp-stage { position: relative; min-height: 360px; max-height: 640px; overflow: hidden; background: var(--bg); cursor: grab; user-select: none }
    .bp-stage.panning { cursor: grabbing }
    .bp-canvas { transform-origin: 0 0; display: inline-block; padding: 12px }
    .bp-svg { display: block }
    .bp-edge { fill: none; stroke: var(--edge); stroke-width: 1.45; color: var(--edge); transition: opacity .15s, stroke .15s }
    .bp-node { cursor: pointer; transition: opacity .15s }
    .bp-node:hover .bp-shape, .bp-node:focus-visible .bp-shape { stroke-width: 3px }
    .bp-node.is-dimmed, .bp-edge.is-dimmed { opacity: .16 }
    .bp-node.is-selected .bp-shape { stroke-width: 3.4px; filter: drop-shadow(0 2px 6px rgba(77, 34, 122, .35)) }
    .bp-edge.is-focused { stroke: var(--accent); stroke-width: 2.2; marker-end: url(#bp-arrow-accent) }
    .bp-label { font: 600 11.5px var(--sans); text-anchor: middle; dominant-baseline: central; pointer-events: none }

    .bp-legend { position: absolute; top: 10px; left: 10px; z-index: 10; background: var(--surface); border: 1px solid var(--line-strong); border-radius: 8px; padding: 7px 11px; font-size: .78rem; box-shadow: 0 4px 14px rgba(0,0,0,.08); max-width: 280px }
    .bp-legend summary { cursor: pointer; font-weight: 700; color: var(--plum); list-style: none }
    .bp-legend-rows { display: grid; gap: 5px; margin-top: 8px; padding-top: 7px; border-top: 1px solid var(--line) }
    .bp-legend-row { display: flex; align-items: center; gap: 8px }

    /* Errata / Findings Cards */
    .findings-strip { display: flex; flex-wrap: wrap; gap: 8px; margin: -4px 0 14px }
    .errata-list { display: grid; grid-template-columns: minmax(0, 1fr); gap: 16px }
    .erratum-card { border: 1px solid var(--line-strong); border-left: 4px solid var(--fixed); border-radius: 9px; background: var(--surface); padding: 15px 18px }
    .erratum-card.tag-counter { border-left-color: var(--counter) }
    .erratum-card.tag-strength { border-left-color: var(--strength) }
    .erratum-card.tag-omitted { border-left-color: var(--scope) }
    .erratum-head { display: flex; flex-wrap: wrap; align-items: center; gap: 6px 10px; margin-bottom: 12px }
    .erratum-head h3 { margin: 2px 0 0; font-size: 1.04rem; flex: 1 0 100% }
    .erratum-ref { font: 600 .8rem var(--mono); color: var(--muted) }
    .erratum-back { font-size: .8rem; margin-left: auto }
    .finding-links { white-space: nowrap; font-size: .84rem; color: var(--muted) }
    .references { margin: 0; padding-left: 0; list-style: none; display: grid; gap: 8px; font-size: .92rem; overflow-wrap: anywhere }
    .references li { display: grid; grid-template-columns: 2.2em minmax(0, 1fr) }
    .erratum-grid { display: grid; grid-template-columns: repeat(3, minmax(0, 1fr)); gap: 14px }
    .erratum-col { min-width: 0; background: var(--paper); border: 1px solid var(--line); border-radius: 7px; padding: 11px 13px; font-size: .9rem; overflow-wrap: anywhere }
    .erratum-col code, .map-table code { overflow-wrap: anywhere; word-break: break-word }
    .erratum-col h4 { margin: 0 0 6px; font-size: .78rem; text-transform: uppercase; letter-spacing: .04em; color: var(--muted) }
    .erratum-col p { margin: 0 0 6px }
    .erratum-col p:last-child { margin-bottom: 0 }
    .fix-head { display: flex; align-items: center; justify-content: space-between; gap: 8px; margin-bottom: 6px }
    .fix-head h4 { margin: 0 }
    .copy-btn { border: 1px solid var(--line-strong); background: var(--surface); color: var(--plum); border-radius: 5px; padding: 2px 8px; font: 600 .75rem var(--sans); cursor: pointer }
    .copy-btn:hover { border-color: var(--accent); color: var(--accent) }
    .witness { font-size: .82rem; color: var(--muted) }
    .finding-details { margin-top: 12px; border-top: 1px dashed var(--line); padding-top: 10px }
    .finding-details summary { cursor: pointer; font: 600 .84rem var(--sans); color: var(--plum); list-style: none }
    .finding-details summary:hover { color: var(--accent) }
    .finding-details-body { margin-top: 10px; display: grid; grid-template-columns: minmax(0, 1fr); gap: 10px }
    .snippet-wrap { border: 1px solid var(--line); border-radius: 7px; overflow: hidden; background: var(--paper) }
    .snippet-head { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 8px; padding: 6px 12px; background: var(--paper-alt); border-bottom: 1px solid var(--line); font-size: .8rem; color: var(--muted) }
    .snippet-wrap pre { margin: 0; padding: 11px 13px; overflow-x: auto; font: .83rem/1.5 var(--mono); color: var(--ink) }
    .snippet-wrap pre code { background: none; padding: 0; font-size: inherit }
    .blind-note { background: var(--paper); border-left: 3px solid var(--plum); border-radius: 0 6px 6px 0; padding: 9px 12px; font-size: .88rem }

    /* Pills & Table */
    .pill { display: inline-block; padding: 2px 9px; border-radius: 999px; font: 700 .75rem/1.4 var(--sans); border: 1px solid transparent; white-space: nowrap }
    .pill-proved { background: var(--good-bg); color: var(--good); border-color: var(--good-line) }
    .pill-fixed, .tag-fixed.pill { background: var(--fixed-bg); color: var(--fixed); border-color: var(--fixed-line) }
    .pill-counterexample, .tag-counter.pill { background: var(--counter-bg); color: var(--counter); border-color: var(--counter-line) }
    .tag-strength.pill { background: var(--strength-bg); color: var(--strength); border-color: var(--strength-line) }
    .pill-out_of_scope, .tag-omitted.pill { background: var(--scope-bg); color: var(--scope); border-color: var(--scope-line) }
    .pill-library { background: var(--wash-plum); color: var(--plum); border-color: var(--line-strong) }

    /* Modeling Scope & Verification */
    .scope-grid { display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 14px; margin-top: 14px }
    .scope-box { border: 1px solid var(--line-strong); border-radius: 9px; padding: 14px 16px; background: var(--surface); font-size: .91rem }
    .scope-box h3 { margin: 0 0 8px; font-size: .95rem }
    .scope-box.scope-yes { border-top: 3px solid var(--good) }
    .scope-box.scope-yes h3 { color: var(--good) }
    .scope-box.scope-no { border-top: 3px solid var(--plum) }
    .scope-box.scope-no h3 { color: var(--plum) }
    .scope-box ul { margin: 0; padding-left: 1.2em; display: grid; gap: 5px }
    .delta-line { margin: 0 0 5px }
    .delta-line:last-child { margin-bottom: 0 }
    .protocol-note { background: var(--wash-plum); border-left: 3px solid var(--plum); border-radius: 0 7px 7px 0; padding: 10px 14px; margin: 0 0 14px; font-size: .88rem; color: var(--ink) }
    .gtl-chips { display: flex; flex-wrap: wrap; gap: 8px; margin-bottom: 16px }
    .gtl-chip { display: inline-flex; align-items: center; gap: 6px; padding: 4px 10px; border: 1px solid var(--line-strong); border-radius: 999px; background: var(--wash-plum); font-size: .82rem }
    .gtl-chip code { background: none; padding: 0; color: var(--plum); font-weight: 600 }
    .gtl-chip-bp { font-size: .76rem; color: var(--muted); border-left: 1px solid var(--line-strong); padding-left: 6px }
    .axiom-details { border: 1px solid var(--line-strong); border-radius: 9px; background: var(--surface); margin-bottom: 14px; overflow: hidden }
    .axiom-details summary { cursor: pointer; padding: 11px 15px; font: 600 .9rem var(--sans); color: var(--plum); background: var(--paper); list-style: none; display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 8px }
    .axiom-details summary:hover { color: var(--accent) }
    .axiom-details pre { margin: 0; padding: 12px 15px; overflow-x: auto; font: .8rem/1.55 var(--mono); border-top: 1px solid var(--line); background: var(--bg) }
    .repro-box { border: 1px solid var(--line-strong); border-radius: 9px; overflow: hidden; background: var(--surface) }
    .repro-head { display: flex; align-items: center; justify-content: space-between; gap: 8px; padding: 8px 14px; background: var(--paper); border-bottom: 1px solid var(--line); font: 600 .84rem var(--sans); color: var(--muted) }
    .repro-box pre { margin: 0; padding: 12px 15px; overflow-x: auto; font: .84rem/1.55 var(--mono) }
    .prov-card { border: 1px solid var(--line-strong); border-radius: 9px; padding: 14px 16px; background: var(--surface); margin-bottom: 14px }
    .prov-card h3 { margin: 0 0 10px; font-size: .92rem; color: var(--plum) }
    .prov-grid { margin: 0; display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 10px 20px; font-size: .88rem }
    .prov-grid dt { font: 700 .74rem var(--mono); text-transform: uppercase; letter-spacing: .04em; color: var(--muted); margin-bottom: 2px }
    .prov-grid dd { margin: 0; overflow-wrap: anywhere }

    .map-table { width: 100%; border-collapse: collapse; font-size: .91rem }
    .map-table th, .map-table td { text-align: left; vertical-align: top; padding: 10px 10px; border-bottom: 1px solid var(--line) }
    .map-table thead th { background: var(--paper-alt); font-size: .8rem }
    .row-node-btn { background: none; border: 0; padding: 0; font: 700 .91rem var(--sans); color: var(--plum); cursor: pointer; text-align: left }
    .row-node-btn:hover { color: var(--accent); text-decoration: underline }

    /* Blueprint Statement Modal */
    dialog.bp-modal { width: min(680px, 94vw); border: 1px solid var(--line-strong); border-radius: 10px; padding: 0; background: var(--surface); color: var(--ink); box-shadow: 0 22px 60px rgba(0,0,0,.28) }
    dialog.bp-modal::backdrop { background: rgba(20, 12, 32, .5); backdrop-filter: blur(2px) }
    .modal-head { display: flex; align-items: center; justify-content: space-between; gap: 10px; padding: 14px 18px; background: var(--paper); border-bottom: 1px solid var(--line) }
    .modal-head h3 { margin: 0; font-size: 1.12rem }
    .modal-close { border: 1px solid var(--line-strong); background: var(--surface); color: var(--ink); border-radius: 6px; padding: 3px 10px; cursor: pointer; font-weight: 700 }
    .modal-body { padding: 16px 20px 20px; display: grid; grid-template-columns: minmax(0, 1fr); gap: 12px; font-size: .94rem; overflow-wrap: anywhere }
    .modal-stmt { padding: 12px 14px; background: var(--paper); border-left: 3px solid var(--plum); border-radius: 0 6px 6px 0; overflow-x: auto }
    .modal-chips { display: flex; flex-wrap: wrap; gap: 6px }
    .modal-chip { border: 1px solid var(--line-strong); background: var(--paper-alt); color: var(--ink); border-radius: 999px; padding: 3px 10px; font-size: .8rem; cursor: pointer }
    .modal-chip:hover { border-color: var(--accent); color: var(--accent) }
    .modal-foot { display: flex; flex-wrap: wrap; gap: 10px; padding-top: 8px; border-top: 1px solid var(--line) }

    .audit-details { border: 1px solid var(--line-strong); border-radius: 9px; background: var(--surface); overflow: hidden }
    .audit-details > summary { cursor: pointer; padding: 12px 16px; background: var(--paper); font: 600 .92rem var(--sans); color: var(--plum); list-style: none; display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 8px }
    .audit-details > summary:hover { color: var(--accent) }
    .audit-prose { padding: 18px 22px; border-top: 1px solid var(--line); background: var(--surface) }
    .audit-prose h2, .audit-prose h3, .audit-prose h4 { color: var(--plum); border: 0; padding: 0; margin-top: 18px }
    .audit-prose ol, .audit-prose ul { padding-left: 1.45em }
    .audit-prose li { margin-bottom: 6px }
    .audit-prose li > ul { margin-top: 5px }
    .math-block { overflow-x: auto; margin: 10px 0 }
    /* Keeps KaTeX's hidden MathML inside scrolling containers */
    .katex { position: relative }

    @media (max-width: 860px) {
      .score-grid { grid-template-columns: repeat(2, minmax(0, 1fr)) }
      .erratum-grid, .scope-grid, .prov-grid { grid-template-columns: minmax(0, 1fr) }
    }
    @media print {
      header.topbar, .bp-toolbar, .bp-legend, .copy-btn, dialog.bp-modal { display: none !important }
      .bp-stage { min-height: 0; max-height: none; overflow: visible }
      .bp-canvas { display: block; transform: none !important }
      .bp-svg { max-width: 100%; height: auto }
      body { font-size: 11pt }
      .erratum-card, .bp-shell { break-inside: avoid }
    }
  </style>
</head>
<body>
  <header class="topbar">
    <div class="wrap bar">
      <a class="brand" href="${esc(homeHref)}">${MARK_SVG}<span>GameTheoryLib</span></a>
      <nav class="top-nav" aria-label="Paper navigation">
        ${topNavItems}
      </nav>
      <div class="top-tools">
        <button type="button" class="top-btn" id="btn-print">Print / PDF</button>
        ${themeBtnHtml || BUILTIN_THEME_BTN}
      </div>
    </div>
  </header>

  <section class="hero">
    <div class="wrap">
      <span class="eyebrow">GameTheoryLib · Formalization Audit Report</span>
      <h1>${esc(paper.title ?? manifest.title ?? 'Paper Formalization')}</h1>
      <p class="hero-meta">${esc((paper.authors ?? []).join(' · '))}${venueParts ? ` — <em>${esc(venueParts)}</em>` : ''}</p>
      <div class="cert-bar">
        <span class="${cleanAxioms ? 'cert-ok' : 'cert-warn'}">${cleanAxioms ? '✓ 0 sorry · Standard axioms only' : `⚠ ${graph.unexpectedAxioms.length} non-standard axiom(s)`}</span>
        <span>Lean v${esc(manifest.lean ?? '4.36.0')}</span>
        ${manifest.gtlRev ? `<span>GameTheoryLib <code>${esc(manifest.gtlRev.slice(0, 8))}</code></span>` : ''}
        ${prov.auditDate ? `<span>Audited ${esc(prov.auditDate)}</span>` : ''}
        ${prov.nonVacuityWitness?.leanDecl ? (nonVacUrl ? `<a href="${esc(nonVacUrl)}" target="_blank" rel="noopener">✓ Non-vacuity witness ↗</a>` : '<span>✓ Non-vacuity witness</span>') : ''}
        ${prov.license ? `<span>License <code>${esc(prov.license)}</code></span>` : ''}
        ${manifest.formalizer ? `<span>Formalized by: <strong>${esc(manifest.formalizer)}</strong></span>` : ''}
        <span>Built on: <a href="https://gametheorylib.org/">GameTheoryLib</a> <a href="#ref-gametheorylib">[1]</a></span>
        ${paper.doi ? `<a href="https://doi.org/${esc(paper.doi)}" target="_blank" rel="noopener">DOI ↗</a>` : ''}
        ${manifest.repo ? `<a href="${esc(manifest.repo)}" target="_blank" rel="noopener">Repository ↗</a>` : ''}
      </div>
    </div>
  </section>

  <main class="wrap">
    <section id="scorecard">
      <h2>Verification Scorecard</h2>
      <div class="score-grid">
        <div class="score-card sc-proved"><strong>${counts.proved}</strong><span>Proved as stated</span></div>
        <div class="score-card sc-fixed"><strong>${counts.fixed}</strong><span>Proved (fixed / qualified)</span></div>
        <div class="score-card sc-counter"><strong>${counts.counterexample}</strong><span>Refuted (counterexample)</span></div>
        <div class="score-card sc-scope"><strong>${counts.out_of_scope}</strong><span>Out of scope</span></div>
      </div>
      <div class="cov-bar" aria-label="Coverage breakdown">
        <div class="cov-seg" style="width:${(counts.proved / total * 100).toFixed(1)}%;background:#1a7f37" title="Proved: ${counts.proved}"></div>
        <div class="cov-seg" style="width:${(counts.fixed / total * 100).toFixed(1)}%;background:#d97706" title="Fixed: ${counts.fixed}"></div>
        <div class="cov-seg" style="width:${(counts.counterexample / total * 100).toFixed(1)}%;background:#be123c" title="Counterexamples: ${counts.counterexample}"></div>
        <div class="cov-seg" style="width:${(counts.out_of_scope / total * 100).toFixed(1)}%;background:#94a3b8" title="Out of scope: ${counts.out_of_scope}"></div>
      </div>
    </section>

    <section id="blueprint-graph">
      <h2>Dependency Graph (Classical Lean Blueprint)</h2>
      <div class="bp-shell">
        <div class="bp-toolbar">
          <input type="search" id="bp-search" placeholder="Find theorem or definition…">
          <select id="bp-filter" aria-label="Filter by status">
            <option value="all">All statuses</option>
            <option value="proved">Proved as stated</option>
            <option value="fixed">Proved (fixed)</option>
            <option value="counterexample">Counterexample</option>
            <option value="out_of_scope">Out of scope</option>
            <option value="library">GameTheoryLib</option>
          </select>
          <button type="button" id="bp-zoom-in" title="Zoom in">+</button>
          <button type="button" id="bp-zoom-out" title="Zoom out">−</button>
          <button type="button" id="bp-fit">Fit</button>
          <button type="button" id="bp-reset">Reset focus</button>
          ${graphHref ? `<a class="bp-open-full" href="${esc(graphHref)}">Full-screen graph ↗</a>` : ''}
          <span style="margin-left:auto;color:var(--muted)">Click any box or ellipse to inspect its statement</span>
        </div>
        <div class="bp-stage" id="bp-stage">
          <details class="bp-legend">
            <summary>Blueprint Legend ▾</summary>
            <div class="bp-legend-rows">
              <div class="bp-legend-row"><svg width="34" height="16"><rect x="2" y="2" width="30" height="12" rx="2" fill="#f8fafc" stroke="#475569" stroke-width="1.5"/></svg> Definition / assumption</div>
              <div class="bp-legend-row"><svg width="34" height="16"><ellipse cx="17" cy="8" rx="15" ry="6.5" fill="#f8fafc" stroke="#475569" stroke-width="1.5"/></svg> Theorem / lemma / remark</div>
              <div class="bp-legend-row"><svg width="34" height="16"><ellipse cx="17" cy="8" rx="15" ry="6.5" fill="#9cec8b" stroke="#1a7f37" stroke-width="1.5"/></svg> Proved as stated</div>
              <div class="bp-legend-row"><svg width="34" height="16"><ellipse cx="17" cy="8" rx="15" ry="6.5" fill="#fde68a" stroke="#b45309" stroke-width="1.5"/></svg> Proved (fixed / qualified)</div>
              <div class="bp-legend-row"><svg width="34" height="16"><ellipse cx="17" cy="8" rx="15" ry="6.5" fill="#fecdd3" stroke="#be123c" stroke-width="1.5"/></svg> Refuted (counterexample)</div>
              <div class="bp-legend-row"><svg width="34" height="16"><ellipse cx="17" cy="8" rx="15" ry="6.5" fill="#f8fafc" stroke="#64748b" stroke-width="1.5" stroke-dasharray="4,3"/></svg> Out of scope / conjecture</div>
              <div class="bp-legend-row"><svg width="34" height="16"><rect x="2" y="2" width="30" height="12" rx="2" fill="#f0eaf7" stroke="#4d227a" stroke-width="1.5"/></svg> GameTheoryLib foundation</div>
            </div>
          </details>
          <div class="bp-canvas" id="bp-canvas">${svg}</div>
        </div>
      </div>
    </section>

    <section id="paper-map">
      <h2>Paper-to-Lean Result Map</h2>
      <div style="overflow-x:auto">
        <table class="map-table">
          <thead><tr><th>Paper result</th><th>Status</th><th>Lean declaration</th><th>Summary</th></tr></thead>
          <tbody>${resultRows}</tbody>
        </table>
      </div>
    </section>

    ${errataCards ? `<section id="errata">
      <h2>Audit Findings: Discrepancies, Counterexamples &amp; Strengthenings</h2>
      ${findingStripParts ? `<div class="findings-strip">${findingStripParts}</div>` : ''}
      <div class="errata-list">${errataCards}</div>
    </section>` : ''}

    <section id="modeling-scope">
      <h2>Modeling Assumptions &amp; What Lean Does Not Check</h2>
      ${modelingRows ? `<div style="overflow-x:auto">
        <table class="map-table">
          <thead><tr><th>Scope</th><th>Paper vs. Lean representation</th><th>Explicit boundary</th></tr></thead>
          <tbody>${modelingRows}</tbody>
        </table>
      </div>` : ''}
      <div class="scope-grid">
        <div class="scope-box scope-yes">
          <h3>Machine-checked by Lean 4</h3>
          <ul>
            <li>Every proved theorem follows logically from the formalized definitions with zero <code>sorry</code> and only standard Lean axioms (<code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code>).</li>
            <li>Every counterexample is a constructive, kernel-verified refutation of the formalized claim.</li>
            <li>All dependency edges and library foundations match the compiled Lean environment.</li>
          </ul>
        </div>
        <div class="scope-box scope-no">
          <h3>What Lean does not automatically check</h3>
          <ul>
            <li>Whether the Lean definitions faithfully capture the paper’s informal mathematical prose or economic interpretation (${blindAuditMd ? 'audited via the Blind LaTeX Audit below' : 'checked by human review against the published paper'}).</li>
            <li>Any implicit domain assumptions, external cutoffs, or modeling deltas left outside the formalized statement.</li>
            <li>Results marked <strong>Out of scope</strong> (such as numerical plots or open conjectures).</li>
          </ul>
        </div>
      </div>
    </section>

    ${blindAuditMd ? `<section id="blind-audit">
      <h2>Blind LaTeX Audit (Technical Appendix)</h2>
      <p class="protocol-note"><strong>Audit protocol:</strong> ${formatInline(protocolText)} Because the blind auditor inspects only the <code>.lean</code> source without the paper, internal Lean declaration names may appear inside this technical appendix.</p>
      <details class="audit-details">
        <summary>
          <span>Expand full Blind LaTeX Audit ▾</span>
          <span class="pill pill-library">Independent code-to-math check</span>
        </summary>
        <div class="audit-prose">${renderMarkdown(blindAuditMd)}</div>
      </details>
    </section>` : ''}

    <section id="verification">
      <h2>Verification, Provenance &amp; Reproducibility</h2>
      ${provHtml}
      ${libChipsHtml ? `<p style="margin:0 0 8px;font-size:.9rem;color:var(--muted)"><strong>GameTheoryLib structures &amp; theorems reused:</strong></p><div class="gtl-chips">${libChipsHtml}</div>` : ''}
      ${axiomLines ? `<details class="axiom-details">
        <summary>
          <span>View verbatim <code>#print axioms</code> audit (${trackedDecls.length} declarations) ▾</span>
          <span class="pill ${cleanAxioms ? 'pill-proved' : 'pill-counterexample'}">${graph.inspected ? 'Machine-extracted via InspectPaper.lean' : (cleanAxioms ? 'Standard axioms only' : 'Check needed')}</span>
        </summary>
        <pre><code>${esc(axiomLines)}</code></pre>
      </details>` : ''}
      <div class="repro-box">
        <div class="repro-head">
          <span>Reproduce locally (Lean v${esc(manifest.lean ?? '4.36.0')}${manifest.gtlRev ? ` · GameTheoryLib ${esc(manifest.gtlRev.slice(0, 8))}` : ''})</span>
          <button type="button" class="copy-btn" data-copy="${esc(reproCmds)}">Copy commands</button>
        </div>
        <pre><code>${esc(reproCmds)}</code></pre>
      </div>
    </section>

    <section id="references">
      <h2>References</h2>
      <ol class="references">
        ${referenceItems}
      </ol>
    </section>
  </main>

  <dialog class="bp-modal" id="bp-modal">
    <div class="modal-head">
      <h3 id="modal-title"></h3>
      <button type="button" class="modal-close" id="modal-close">✕</button>
    </div>
    <div class="modal-body" id="modal-body"></div>
  </dialog>

  <script>
  (() => {
    const DATA = ${payload};
    const stage = document.getElementById('bp-stage');
    const canvas = document.getElementById('bp-canvas');
    const modal = document.getElementById('bp-modal');
    const modalTitle = document.getElementById('modal-title');
    const modalBody = document.getElementById('modal-body');
    const nodes = [...document.querySelectorAll('.bp-node')];
    const edges = [...document.querySelectorAll('.bp-edge')];
    let scale = 1, fitScale = 1, tx = 0, ty = 0;

    function applyTransform() { canvas.style.transform = 'translate(' + tx + 'px,' + ty + 'px) scale(' + scale + ')'; }
    function fitGraph() {
      const svg = canvas.querySelector('svg');
      if (!svg) return;
      const w = parseFloat(svg.getAttribute('width')) || 800;
      const h = parseFloat(svg.getAttribute('height')) || 400;
      const sw = stage.clientWidth - 24, sh = Math.max(340, stage.clientHeight - 24);
      scale = fitScale = Math.min(1.15, sw / w, sh / h);
      tx = Math.max(12, (stage.clientWidth - w * scale) / 2);
      ty = 12;
      applyTransform();
    }
    fitGraph();

    document.getElementById('bp-zoom-in').onclick = () => { scale = Math.min(2.4, scale * 1.18); applyTransform(); };
    document.getElementById('bp-zoom-out').onclick = () => { scale = Math.max(Math.min(0.35, fitScale), scale / 1.18); applyTransform(); };
    document.getElementById('bp-fit').onclick = fitGraph;
    document.getElementById('btn-print').onclick = () => window.print();
    ${themeScript ? '' : `const themeEl = document.getElementById('theme');
    if (themeEl) themeEl.onclick = () => {
      const next = document.documentElement.dataset.theme === 'dark' ? 'light' : 'dark';
      document.documentElement.dataset.theme = next;
      try { localStorage.setItem('theme', next); } catch {}
    };`}

    let drag = null;
    stage.addEventListener('pointerdown', e => {
      if (e.target.closest('.bp-node, .bp-legend')) return;
      drag = { x: e.clientX - tx, y: e.clientY - ty };
      stage.classList.add('panning');
    });
    window.addEventListener('pointermove', e => {
      if (!drag) return;
      tx = e.clientX - drag.x; ty = e.clientY - drag.y; applyTransform();
    });
    window.addEventListener('pointerup', () => { drag = null; stage.classList.remove('panning'); });

    function collectCone(startId) {
      const keep = new Set([startId]);
      const walk = (id, key) => {
        for (const nxt of (DATA.nodes[id]?.[key] || [])) {
          if (!keep.has(nxt)) { keep.add(nxt); walk(nxt, key); }
        }
      };
      walk(startId, 'preds'); walk(startId, 'succs');
      return keep;
    }

    function focusNode(id) {
      const keep = collectCone(id);
      for (const el of nodes) {
        const nid = el.dataset.nodeId;
        el.classList.toggle('is-dimmed', !keep.has(nid));
        el.classList.toggle('is-selected', nid === id);
      }
      for (const el of edges) {
        const on = keep.has(el.dataset.from) && keep.has(el.dataset.to);
        el.classList.toggle('is-dimmed', !on);
        el.classList.toggle('is-focused', on);
        el.setAttribute('marker-end', on ? 'url(#bp-arrow-accent)' : 'url(#bp-arrow)');
      }
    }

    function clearFocus() {
      for (const el of nodes) el.classList.remove('is-dimmed', 'is-selected');
      for (const el of edges) {
        el.classList.remove('is-dimmed', 'is-focused');
        el.setAttribute('marker-end', 'url(#bp-arrow)');
      }
    }
    document.getElementById('bp-reset').onclick = () => {
      document.getElementById('bp-search').value = '';
      document.getElementById('bp-filter').value = 'all';
      clearFocus();
    };

    function applyFilter() {
      const q = document.getElementById('bp-search').value.trim().toLowerCase();
      const st = document.getElementById('bp-filter').value;
      if (!q && st === 'all') { clearFocus(); return; }
      const match = new Set();
      for (const el of nodes) {
        const n = DATA.nodes[el.dataset.nodeId];
        const okSt = st === 'all' || n.status === st;
        const okQ = !q || (n.label + ' ' + (n.leanDecl || '') + ' ' + n.summary).toLowerCase().includes(q);
        if (okSt && okQ) match.add(n.id);
      }
      for (const el of nodes) el.classList.toggle('is-dimmed', !match.has(el.dataset.nodeId));
      for (const el of edges) el.classList.toggle('is-dimmed', !(match.has(el.dataset.from) && match.has(el.dataset.to)));
    }
    document.getElementById('bp-search').oninput = applyFilter;
    document.getElementById('bp-filter').onchange = applyFilter;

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
      modalTitle.textContent = n.label;
      const axBadge = n.unexpectedAxioms.length
        ? '<span class="pill pill-counterexample">Unexpected axioms: ' + escHtml(n.unexpectedAxioms.join(', ')) + '</span>'
        : (n.leanDecl ? '<span class="pill pill-proved">Standard axioms only</span>' : '');
      const errHtml = n.errataIds.map(eid => {
        const e = DATA.errata[eid];
        return e ? '<div class="modal-stmt"><strong>' + escHtml(e.title) + ':</strong> ' + fmtStmt(e.issue) + (e.latexFix ? '<br><em>Fix:</em> ' + fmtStmt(e.latexFix) : '') + '</div>' : '';
      }).join('');
      const chips = (ids, label) => ids.length ? '<div><strong>' + label + ':</strong><div class="modal-chips">' +
        ids.map(cid => '<button type="button" class="modal-chip" data-jump="' + escHtml(cid) + '">' + escHtml(DATA.nodes[cid]?.label || cid) + '</button>').join('') +
        '</div></div>' : '';
      modalBody.innerHTML =
        '<div><span class="pill pill-' + escHtml(n.status) + '">' + escHtml(n.statusLabel) + '</span> ' +
        '<span class="pill pill-out_of_scope">' + escHtml(n.kind) + '</span> ' + axBadge + '</div>' +
        '<div class="modal-stmt">' + fmtStmt(n.statement || n.summary) + '</div>' +
        errHtml +
        (n.leanDecl ? '<div id="modal-decl"><strong>Lean declaration:</strong> <code>' + escHtml(n.leanDecl) + '</code></div>' : '') +
        chips(n.preds, 'Uses (prerequisites)') +
        chips(n.succs, 'Used by') +
        '<div class="modal-foot"><button type="button" class="modal-chip" id="modal-focus">Focus ancestors &amp; dependents</button></div>';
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
      for (const b of modalBody.querySelectorAll('[data-jump]')) b.onclick = () => openModal(b.dataset.jump);
      document.getElementById('modal-focus').onclick = () => { focusNode(id); modal.close(); };
      typeset(modalBody);
      if (!modal.open) modal.showModal();
    }

    document.getElementById('modal-close').onclick = () => modal.close();
    modal.addEventListener('click', e => { if (e.target === modal) modal.close(); });
    for (const el of nodes) {
      el.addEventListener('click', () => openModal(el.dataset.nodeId));
      el.addEventListener('keydown', e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); openModal(el.dataset.nodeId); } });
    }
    for (const btn of document.querySelectorAll('[data-open-node]')) {
      btn.addEventListener('click', () => openModal(btn.dataset.openNode));
    }
    for (const btn of document.querySelectorAll('[data-copy]')) {
      btn.addEventListener('click', async () => {
        const orig = btn.textContent;
        try { await navigator.clipboard.writeText(btn.dataset.copy); btn.textContent = 'Copied!'; setTimeout(() => btn.textContent = orig, 1500); }
        catch { btn.textContent = 'Copy failed'; }
      });
    }
    window.addEventListener('load', () => typeset(document.body));
  })();
  </script>
</body>
</html>
`
}

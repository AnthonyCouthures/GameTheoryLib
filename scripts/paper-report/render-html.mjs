import { brand } from '../../website/lib/brand.mjs'
import { CARDS_CSS, CARDS_JS, renderCardList, renderProofFigure } from './cards.mjs'
import { STATUS_STYLE, compactGraph, renderBlueprintSvg } from './graph.mjs'
import { getReferences, linkFindings, renderBibtex } from './references.mjs'
import { FINDING_META, getFindings, summarizeCounts } from './render-readme.mjs'

const esc = s => String(s ?? '')
  .replaceAll('&', '&amp;')
  .replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;')
  .replaceAll('"', '&quot;')
  .replaceAll("'", '&#39;')

function formatInline(text) {
  // Emphasis may enclose math or code, but stars inside a span (e.g. D^*) are literal.
  // After escaping, the input cannot contain our <span-N> placeholders.
  const spans = []
  return esc(text)
    .replace(/`([^`]+)`|\$[^$]+\$/g, (span, code) => {
      spans.push(code === undefined ? span : '<code>' + code + '</code>')
      return '<span-' + (spans.length - 1) + '>'
    })
    .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
    .replace(/\*([^*]+)\*/g, '<em>$1</em>')
    .replace(/<span-(\d+)>/g, (_, i) => spans[i])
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

const CARD_STATUS = {
  proved: 'Proved as stated',
  fixed: 'Proved, corrected',
  counterexample: 'Counterexample',
  out_of_scope: 'Out of scope',
}
const DEFINITION_STATUS = { proved: 'As stated', fixed: 'Corrected' }

/** What the colors and shapes of the map mean, for those that occur in it. */
function mapLegend(graph) {
  const item = (shape, text) => `<span><svg width="24" height="14" aria-hidden="true">${shape}</svg>${text}</span>`
  const oval = '<ellipse class="bp-shape" cx="12" cy="7" rx="11" ry="6"'
  const has = test => graph.nodes.some(test)
  return [
    ...Object.entries({ ...CARD_STATUS, library: 'GameTheoryLib' }).filter(([s]) => has(n => n.status === s)).map(([s, text]) =>
      item(`<g class="bp-status-${s}">${oval} fill="${STATUS_STYLE[s].fill}" stroke="${STATUS_STYLE[s].stroke}"/></g>`, text)),
    has(n => n.kind === 'definition') && item('<rect x="1" y="1" width="22" height="12" rx="3" fill="none" stroke="currentColor"/>', 'Definition'),
  ].filter(Boolean).join('')
}

/** Card data (see cards.mjs) for the results of a paper and the foundations they use. */
function paperCards(manifest, graph, findings, findingsOf) {
  const results = graph.nodes.filter(n => !n.isLibrary)
  const cards = results.map((n, i) => ({
    id: n.id,
    anchor: manifest.results[i].anchor ?? 'result-' + (i + 1),
    label: n.label,
    status: n.status,
    statusLabel: (n.kind === 'definition' && DEFINITION_STATUS[n.status]) || CARD_STATUS[n.status],
    statementHtml: formatInline(n.statement),
    alert: n.verification === 'Failed' ? `Axiom check failed: ${n.unexpectedAxioms.join(', ')}` : '',
    findings: findingsOf[i].map(f => ({
      href: '#erratum-' + (findings[f].id || f + 1),
      label: (FINDING_META[findings[f].kind] ?? FINDING_META.fixed).short,
      title: findings[f].title,
    })),
    lean: n.leanDecl && {
      name: shortLeanName(n.leanDecl),
      title: n.leanDecl,
      statement: n.leanStatement,
      url: repoBlobUrl(manifest, n.file, n.line),
      place: n.file && n.file.split('/').at(-1) + (n.line ? ':' + n.line : ''),
    },
    restsOn: graph.preds.get(n.id),
    usedBy: graph.succs.get(n.id),
  }))
  const foundations = graph.nodes.filter(n => n.isLibrary).map(n => ({
    id: n.id,
    label: n.label,
    url: n.docsUrl,
    blueprintUrl: n.blueprintUrl,
    summaryHtml: formatInline(n.summary),
  }))
  return { cards, foundations }
}

function repoBlobUrl(manifest, file, line) {
  if (!manifest.repo || !file) return null
  const base = manifest.repo.replace(/\/$/, '')
  const ref = manifest.commit || 'main'
  return `${base}/blob/${ref}/${file}${line ? '#L' + line : ''}`
}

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
  const audit = graph.verification
  const verified = audit.status === 'Verified'

  const findings = getFindings(manifest)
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
  // Keep published result links stable when a grouped result splits into several rows.
  const resultAnchor = i => esc(manifest.results[i].anchor ?? 'result-' + (i + 1))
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
        ${result ? `<a class="erratum-back" href="#${resultAnchor(resultOf[idx])}">Result: ${esc(result.label)}</a>` : ''}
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

  const axiomLines = graph.nodes.filter(n => !n.isLibrary && n.status !== 'out_of_scope').map(n =>
    `${n.leanDecl || n.id} — ${n.axioms === null ? 'no evidence' : '[' + n.axioms.join(', ') + ']'}`)
  for (const finding of graph.unexpectedAxioms) axiomLines.push('Unexpected: ' + finding)

  const reproCmds = [
    'lake exe cache get          # download Mathlib binaries',
    'lake build --wfail          # build with warnings as errors',
    `lake env lean ${manifest.checkFile || 'Check.lean'}    # print axioms of headline theorems`,
  ].join('\n')

  const protocolText = manifest.blindAuditProtocol || 'No audit protocol supplied.'

  const prov = manifest.provenance ?? {}
  const witnessAudit = graph.witnessAudit
  const nonVacUrl = prov.nonVacuityWitness?.file
    ? repoBlobUrl(manifest, prov.nonVacuityWitness.file, prov.nonVacuityWitness.line)
    : null
  const witnessPill = witnessAudit
    ? ` <span class="pill ${witnessAudit.status === 'Verified' ? 'pill-proved' : (witnessAudit.status === 'Failed' || witnessAudit.status === 'Missing' ? 'pill-counterexample' : 'pill-out_of_scope')}" title="${esc(witnessAudit.detail)}">${esc(witnessAudit.status)}</span>`
    : ''
  const provRows = [
    prov.paperVersion && ['Paper version audited', formatInline(prov.paperVersion)],
    prov.auditDate && ['Audit date', esc(prov.auditDate)],
    prov.formalizerModel && ['Formalization tool / model', formatInline(prov.formalizerModel)],
    prov.blindAuditModel && ['Blind audit model', formatInline(prov.blindAuditModel)],
    prov.humanReviewedBy && ['Human semantic review', formatInline(prov.humanReviewedBy)],
    prov.nonVacuityWitness?.leanDecl && ['Non-vacuity witness',
      `${nonVacUrl ? `<a href="${esc(nonVacUrl)}" target="_blank" rel="noopener" title="${esc(prov.nonVacuityWitness.leanDecl)}"><code>${esc(shortLeanName(prov.nonVacuityWitness.leanDecl))}</code> ↗</a>` : `<code>${esc(shortLeanName(prov.nonVacuityWitness.leanDecl))}</code>`}${witnessPill}${prov.nonVacuityWitness.note ? ` — ${formatInline(prov.nonVacuityWitness.note)}` : ''}`],
    prov.errataStatus && ['Errata / author status', formatInline(prov.errataStatus)],
    prov.license && ['License', `<code>${esc(prov.license)}</code>`],
  ].filter(Boolean)
  const provHtml = provRows.length ? `<div class="prov-card">
        <h3>Audit Provenance &amp; AI Disclosure</h3>
        <dl class="prov-grid">${provRows.map(([k, v]) => `<div><dt>${esc(k)}</dt><dd>${v}</dd></div>`).join('')}</dl>
      </div>` : ''

  const { cards, foundations } = paperCards(manifest, graph, findings, findingsOf)

  const bibtexText = renderBibtex(manifest)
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

  return `<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">${manifest.private ? '\n  <meta name="robots" content="noindex, nofollow">' : ''}${themeScript ? `\n  ${themeScript}` : `\n  <script>{try{const t=localStorage.getItem('theme');document.documentElement.dataset.theme=(t==='light'||t==='dark')?t:(matchMedia('(prefers-color-scheme: dark)').matches?'dark':'light');}catch{}}</script>`}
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
    .brand { display: inline-flex; align-items: baseline; gap: .13em; font: 400 1.26rem/1 var(--sans); letter-spacing: -.02em; color: var(--ink); white-space: nowrap }
    .brand:hover { color: var(--accent); text-decoration: none }
    .brand .mark { width: auto; height: .76em; color: var(--mark); flex-shrink: 0 }
    .brand .mark-accent { color: var(--mark-dot) }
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

    /* Result cards and proof figure */${CARDS_CSS}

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
    .snippet-head span { min-width: 0; overflow-wrap: anywhere }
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
    .gtl-chip { max-width: 100%; overflow-wrap: anywhere; display: inline-flex; align-items: center; gap: 6px; padding: 4px 10px; border: 1px solid var(--line-strong); border-radius: 999px; background: var(--wash-plum); font-size: .82rem }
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
      header.topbar, .copy-btn, [data-copy] { display: none !important }
      body { font-size: 11pt }
      .erratum-card { break-inside: avoid }
    }
  </style>
</head>
<body>
  <header class="topbar">
    <div class="wrap bar">
      ${brand(esc(homeHref))}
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
        <span class="${verified ? 'cert-ok' : 'cert-warn'}">Axiom check · ${esc(audit.summary)}</span>
        <span>Lean v${esc(manifest.lean ?? '4.36.0')}</span>
        ${manifest.gtlRev ? `<span>GameTheoryLib <code>${esc(manifest.gtlRev.slice(0, 8))}</code></span>` : ''}
        ${prov.auditDate ? `<span>Audited ${esc(prov.auditDate)}</span>` : ''}
        ${prov.nonVacuityWitness?.leanDecl ? (() => {
          const wLabel = witnessAudit?.status === 'Verified'
            ? '✓ Non-vacuity witness (verified)'
            : witnessAudit?.status === 'Failed' || witnessAudit?.status === 'Missing'
              ? `✕ Non-vacuity witness (${witnessAudit.status.toLowerCase()})`
              : 'Non-vacuity witness'
          const wClass = witnessAudit?.status === 'Verified' ? ' class="cert-ok"' : (witnessAudit?.status === 'Failed' || witnessAudit?.status === 'Missing' ? ' class="cert-warn"' : '')
          return nonVacUrl
            ? `<a${wClass} href="${esc(nonVacUrl)}" target="_blank" rel="noopener" title="${esc(witnessAudit?.detail ?? '')}">${esc(wLabel)} ↗</a>`
            : `<span${wClass} title="${esc(witnessAudit?.detail ?? '')}">${esc(wLabel)}</span>`
        })() : ''}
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
      <p>The report classifies the listed results by their correspondence with the paper. A correction can concern a proof or surrounding prose even when the theorem holds as stated. The axiom check covers the linked Lean declarations separately.</p>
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

    ${renderProofFigure(cards, foundations, {
      mapSvg: renderBlueprintSvg(compactGraph(graph), { interactive: true }),
      legendHtml: mapLegend(graph),
      mapHref: graphHref,
    })}

    ${errataCards ? `<section id="errata">
      <h2>Audit Findings: Discrepancies, Counterexamples &amp; Strengthenings</h2>
      ${findingStripParts ? `<div class="findings-strip">${findingStripParts}</div>` : ''}
      <div class="errata-list">${errataCards}</div>
    </section>` : ''}

    ${renderCardList(cards, foundations)}

    <section id="modeling-scope">
      <h2>Modeling Assumptions &amp; What Lean Does Not Check</h2>
      ${modelingRows ? `<div style="overflow-x:auto">
        <table class="map-table">
          <thead><tr><th>Scope</th><th>Paper vs. Lean representation</th><th>Explicit boundary</th></tr></thead>
          <tbody>${modelingRows}</tbody>
        </table>
      </div>` : ''}
      <div class="scope-grid">
        <div class="scope-box ${verified ? 'scope-yes' : 'scope-no'}">
          <h3>Lean axiom check · ${audit.status}</h3>
          <p>${esc(audit.source)} · ${audit.checked}/${audit.total} in-scope results have axiom lists.
            The check allows only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>.
            It rejects <code>sorryAx</code>.</p>
        </div>
        <div class="scope-box scope-no">
          <h3>What Lean does not automatically check</h3>
          <ul>
            <li>Whether the authors’ summaries, classifications, suggested corrections and curated graph edges accurately represent the paper and the proofs.</li>
            <li>Any implicit domain assumptions, external cutoffs, or modeling deltas left outside the formalized statement.</li>
            <li>Results marked <strong>Out of scope</strong> (such as numerical plots or open conjectures).</li>
          </ul>
        </div>
      </div>
    </section>

    ${blindAuditMd ? `<section id="blind-audit">
      <h2>Blind LaTeX Audit (Technical Appendix)</h2>
      <p class="protocol-note"><strong>Audit protocol:</strong> ${formatInline(protocolText)}</p>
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
      ${axiomLines.length ? `<details class="axiom-details">
        <summary>
          <span>View axiom evidence · ${esc(audit.source)} ▾</span>
          <span class="pill ${verified ? 'pill-proved' : 'pill-counterexample'}">${audit.status}</span>
        </summary>
        <pre><code>${esc(axiomLines.join('\n'))}</code></pre>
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
      <div style="display:flex;align-items:baseline;justify-content:space-between;gap:12px;border-bottom:1px solid var(--line);margin-bottom:12px">
        <h2 style="margin:0;border:0;padding-bottom:6px">References</h2>
        ${bibtexText ? `<button type="button" class="top-btn" data-copy="${esc(bibtexText)}">Copy BibTeX</button>` : ''}
      </div>
      <ol class="references">
        ${referenceItems}
      </ol>
    </section>
  </main>

  <script>
  (() => {
    document.getElementById('btn-print').onclick = () => window.print();
    ${themeScript ? '' : `const themeEl = document.getElementById('theme');
    if (themeEl) themeEl.onclick = () => {
      const next = document.documentElement.dataset.theme === 'dark' ? 'light' : 'dark';
      document.documentElement.dataset.theme = next;
      try { localStorage.setItem('theme', next); } catch {}
    };`}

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

${CARDS_JS}

    for (const btn of document.querySelectorAll('[data-copy]')) {
      btn.addEventListener('click', async () => {
        const orig = btn.textContent;
        try { await navigator.clipboard.writeText(btn.dataset.copy); btn.textContent = 'Copied!'; setTimeout(() => btn.textContent = orig, 1500); }
        catch { btn.textContent = 'Copy failed'; }
      });
    }
    window.addEventListener('DOMContentLoaded', () => {
      typeset(document.body);
      typeset(document.getElementById('pc-foundations').content);
      proofFigure();
    });
  })();
  </script>
</body>
</html>
`
}

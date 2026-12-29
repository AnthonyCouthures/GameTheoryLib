import { STATUS_STYLE } from './graph.mjs'
import { getReferences, linkFindings } from './references.mjs'
import { FINDING_META, getFindings, summarizeCounts } from './render-readme.mjs'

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

/** Escape plain text for LaTeX while preserving inline `$...$` math spans. */
function texEscPreservingMath(text) {
  const s = String(text ?? '')
  const tokens = s.split(/(\$[^$]+\$)/g)
  return tokens.map((tok, i) => {
    if (i % 2 === 1) return tok
    return tok
      .replaceAll('\\', '\\textbackslash{}')
      .replaceAll('{', '\\{')
      .replaceAll('}', '\\}')
      .replaceAll('%', '\\%')
      .replaceAll('&', '\\&')
      .replaceAll('#', '\\#')
      .replaceAll('_', '\\_')
      .replaceAll('^', '\\textasciicircum{}')
      .replaceAll('~', '\\textasciitilde{}')
      .replace(/`([^`]+)`/g, (_, code) => {
        const clean = code.replaceAll('.', '.\\allowbreak ').replaceAll('\\_', '\\_\\allowbreak ')
        return `{\\footnotesize\\texttt{${clean}}}`
      })
      .replace(/\*\*([^*]+)\*\*/g, (_, b) => `\\textbf{${b}}`)
      .replace(/\*([^*]+)\*/g, (_, it) => `\\emph{${it}}`)
      .replaceAll('≤', '$\\le$')
      .replaceAll('≥', '$\\ge$')
      .replaceAll('≠', '$\\ne$')
      .replaceAll('∈', '$\\in$')
      .replaceAll('→', '$\\to$')
      .replaceAll('↦', '$\\mapsto$')
      .replaceAll('↔', '$\\leftrightarrow$')
      .replaceAll('⇒', '$\\Rightarrow$')
      .replaceAll('⇔', '$\\Leftrightarrow$')
      .replaceAll('∧', '$\\land$')
      .replaceAll('∨', '$\\lor$')
      .replaceAll('¬', '$\\neg$')
      .replaceAll('×', '$\\times$')
      .replaceAll('·', '$\\cdot$')
      .replaceAll('±', '$\\pm$')
      .replaceAll('∞', '$\\infty$')
      .replaceAll('∀', '$\\forall$')
      .replaceAll('∃', '$\\exists$')
      .replaceAll('ε', '$\\varepsilon$')
      .replaceAll('δ', '$\\delta$')
      .replaceAll('γ', '$\\gamma$')
      .replaceAll('λ', '$\\lambda$')
      .replaceAll('μ', '$\\mu$')
      .replaceAll('ρ', '$\\rho$')
      .replaceAll('φ', '$\\varphi$')
      .replaceAll('τ', '$\\tau$')
      .replaceAll('σ', '$\\sigma$')
      .replaceAll('α', '$\\alpha$')
      .replaceAll('β', '$\\beta$')
      .replaceAll('Ω', '$\\Omega$')
      .replaceAll('Π', '$\\Pi$')
      .replaceAll('ℝ', '$\\mathbb{R}$')
      .replaceAll('ℕ', '$\\mathbb{N}$')
      .replaceAll('ᵢ', '$_i$')
      .replaceAll('ⱼ', '$_j$')
      .replaceAll('ₙ', '$_n$')
      .replaceAll('ₖ', '$_k$')
      .replaceAll('ₘ', '$_m$')
      .replaceAll('₀', '$_0$')
      .replaceAll('₁', '$_1$')
      .replaceAll('₂', '$_2$')
      .replaceAll('₃', '$_3$')
      .replaceAll('⁺', '$^+$')
      .replaceAll('⁻', '$^-$')
      .replaceAll('ă', '\\u{a}')
      .replaceAll('Ă', '\\u{A}')
      .replaceAll('ş', '\\c{s}')
      .replaceAll('ș', '\\c{s}')
      .replaceAll('Ş', '\\c{S}')
      .replaceAll('Ș', '\\c{S}')
      .replaceAll('ţ', '\\c{t}')
      .replaceAll('ț', '\\c{t}')
      .replaceAll('Ţ', '\\c{T}')
      .replaceAll('Ț', '\\c{T}')
      .replaceAll('–', '--')
      .replaceAll('—', '---')
      .replaceAll('’', "'")
      .replaceAll('“', '``')
      .replaceAll('”', "''")
  }).join('')
}

function texCode(s) {
  const escaped = String(s ?? '')
    .replaceAll('\\', '\\textbackslash{}')
    .replace(/([a-z0-9])([A-Z])/g, '$1\\allowbreak $2')
    .replaceAll('_', '\\_\\allowbreak ')
    .replaceAll('.', '.\\allowbreak ')
    .replaceAll('/', '/\\allowbreak ')
    .replaceAll('#', '\\#')
    .replaceAll('%', '\\%')
    .replaceAll('&', '\\&')
  return `\\texttt{${escaped}}`
}

function texUrl(url) {
  return String(url ?? '').replaceAll('%', '\\%').replaceAll('#', '\\#')
}

function markdownToLatex(md) {
  const lines = String(md ?? '').replace(/\r\n/g, '\n').split('\n')
  const out = []
  let listType = null // 'itemize' | 'enumerate' | null
  let inSubList = false
  let inMath = false
  let skippedFirstH1 = false

  const closeSub = () => { if (inSubList) { out.push('  \\end{itemize}'); inSubList = false } }
  const closeList = () => {
    closeSub()
    if (listType) { out.push(`\\end{${listType}}`); listType = null }
  }

  for (const raw of lines) {
    const line = raw.trimEnd()
    if (line.trim() === '$$' || (!inMath && line.trim() === '```math') || (inMath && line.trim() === '```')) {
      closeList()
      out.push(inMath ? '\\]' : '\\[')
      inMath = !inMath
      continue
    }
    if (inMath) { out.push(line); continue }
    if (!line.trim()) {
      closeSub()
      if (!listType) out.push('')
      continue
    }
    const h = line.match(/^(#{1,4})\s+(.+)$/)
    if (h) {
      closeList()
      if (!skippedFirstH1 && h[1].length === 1 && /blind.*audit/i.test(h[2])) {
        skippedFirstH1 = true
        continue
      }
      const cmd = h[1].length <= 2 ? '\\subsection*' : '\\subsubsection*'
      out.push(`${cmd}{${texEscPreservingMath(h[2])}}`)
      continue
    }
    const subLi = line.match(/^\s+[-*]\s+(.+)$/)
    if (subLi && listType) {
      if (!inSubList) { out.push('  \\begin{itemize}[leftmargin=1.3em,itemsep=2pt,topsep=2pt]'); inSubList = true }
      out.push(`    \\item ${texEscPreservingMath(subLi[1])}`)
      continue
    }
    const uli = line.match(/^[-*]\s+(.+)$/)
    if (uli) {
      closeSub()
      if (listType !== 'itemize') {
        closeList()
        out.push('\\begin{itemize}[leftmargin=1.4em,itemsep=4pt,topsep=4pt]')
        listType = 'itemize'
      }
      out.push(`  \\item ${texEscPreservingMath(uli[1])}`)
      continue
    }
    const oli = line.match(/^\d+\.\s+(.+)$/)
    if (oli) {
      closeSub()
      if (listType !== 'enumerate') {
        closeList()
        out.push('\\begin{enumerate}[leftmargin=1.6em,itemsep=4pt,topsep=4pt]')
        listType = 'enumerate'
      }
      out.push(`  \\item ${texEscPreservingMath(oli[1])}`)
      continue
    }
    closeList()
    out.push(texEscPreservingMath(line))
  }
  closeList()
  return out.join('\n')
}

function renderTikzGraph(graph) {
  const nodeKey = new Map(graph.nodes.map((n, i) => [n.id, `n${i}`]))
  const scale = 47
  const yScale = 52
  const lines = [
    '\\begin{center}',
    '\\resizebox{0.94\\linewidth}{!}{%',
    '\\begin{tikzpicture}[',
    '  >={Stealth[length=2.4mm, width=1.8mm, inset=0.75mm]},',
    '  bpdef/.style={rectangle, rounded corners=3pt, draw, line width=0.95pt, align=center, font=\\sffamily\\scriptsize\\bfseries, inner sep=4.5pt, minimum height=0.72cm},',
    '  bpthm/.style={ellipse, draw, line width=0.95pt, align=center, font=\\sffamily\\scriptsize\\bfseries, inner sep=3pt, minimum height=0.76cm},',
    '  bpedge/.style={->, draw=bpEdge, line width=0.75pt}',
    ']',
  ]
  for (const n of graph.nodes) {
    const p = graph.positions.get(n.id)
    const st = STATUS_STYLE[n.status] ?? STATUS_STYLE.proved
    const shapeStyle = n.kind === 'definition' ? 'bpdef' : 'bpthm'
    const dash = st.dashed ? ', dashed' : ''
    const x = (p.cx / scale).toFixed(2)
    const y = ((graph.height - p.cy) / yScale).toFixed(2)
    const label = p.lines.map(l => texEscPreservingMath(l)).join('\\\\')
    lines.push(`  \\node[${shapeStyle}, fill=${st.tikzFill}, draw=${st.tikzStroke}${dash}] (${nodeKey.get(n.id)}) at (${x},${y}) {${label}};`)
  }
  for (const [u, v] of graph.edges) {
    const ku = nodeKey.get(u)
    const kv = nodeKey.get(v)
    if (ku && kv) lines.push(`  \\draw[bpedge] (${ku}) -- (${kv});`)
  }
  lines.push(
    '\\end{tikzpicture}%',
    '}',
    '\\par\\smallskip\\nopagebreak',
    '% Visual classical blueprint legend (two crisp aligned rows)',
    '\\begin{tikzpicture}[baseline=-0.5ex, font=\\sffamily\\scriptsize]',
    '  \\node[rectangle, rounded corners=1.5pt, draw=bpScopeStroke, fill=bpScopeFill, minimum width=0.55cm, minimum height=0.28cm] (l1) at (0,0) {};',
    '  \\node[right=3pt of l1, text=bpMuted] {Definition};',
    '  \\node[ellipse, draw=bpScopeStroke, fill=bpScopeFill, minimum width=0.6cm, minimum height=0.3cm] (l2) at (3.4,0) {};',
    '  \\node[right=3pt of l2, text=bpMuted] {Theorem / Lemma};',
    '  \\node[rectangle, rounded corners=1.5pt, draw=bpLibStroke, fill=bpLibFill, minimum width=0.55cm, minimum height=0.28cm] (l7) at (7.4,0) {};',
    '  \\node[right=3pt of l7, text=bpMuted] {GameTheoryLib foundation};',
    '  \\node[ellipse, draw=bpProvedStroke, fill=bpProvedFill, minimum width=0.55cm, minimum height=0.28cm] (l3) at (0,-0.55) {};',
    '  \\node[right=3pt of l3, text=bpMuted] {Proved};',
    '  \\node[ellipse, draw=bpFixedStroke, fill=bpFixedFill, minimum width=0.55cm, minimum height=0.28cm] (l4) at (3.4,-0.55) {};',
    '  \\node[right=3pt of l4, text=bpMuted] {Fixed};',
    '  \\node[ellipse, draw=bpCounterStroke, fill=bpCounterFill, minimum width=0.55cm, minimum height=0.28cm] (l5) at (7.4,-0.55) {};',
    '  \\node[right=3pt of l5, text=bpMuted] {Counterexample};',
    '  \\node[ellipse, draw=bpScopeStroke, fill=bpScopeFill, dashed, minimum width=0.55cm, minimum height=0.28cm] (l6) at (11.2,-0.55) {};',
    '  \\node[right=3pt of l6, text=bpMuted] {Out of scope};',
    '\\end{tikzpicture}',
    '\\end{center}',
  )
  return lines.join('\n')
}

/**
 * Render a full-width striped table with three columns that can split across pages and repeats
 * its header on each one. A `tabularx` cannot split: it moves to a new page as a whole, and the
 * rows that do not fit there are lost. `widths` are in cm, with `null` for the one column that
 * takes the remaining space.
 *
 * Reserve room with `\Needspace` before a heading that precedes the table. If TeX moves the heading
 * to the next page after the table has started, longtable prints its header above the heading.
 * The lowercase `\needspace` does not prevent this, because it only suggests a page break.
 */
function splittableTable({ widths, align = [], head, rows }) {
  const fixed = widths.reduce((sum, w) => sum + (w ?? 0), 0)
  const columns = widths.map((w, i) => {
    const width = w === null ? `\\dimexpr\\linewidth-${fixed.toFixed(1)}cm-4\\tabcolsep\\relax` : `${w.toFixed(1)}cm`
    return `>{${align[i] ?? '\\raggedright'}\\arraybackslash}p{${width}}`
  }).join('')
  return `\\rowcolors{2}{bpRowAlt}{white}
\\begin{longtable}{@{}${columns}@{}}
\\rowcolor{bpLibFill}
${head.map(h => `\\textbf{\\sffamily ${h}}`).join(' & ')} \\\\
\\midrule
\\endhead
\\bottomrule
\\endfoot
${rows}
\\end{longtable}
\\rowcolors{1}{}{}`
}

/**
 * Render a clean, human-first, referee-ready LaTeX audit report (`AUDIT_REPORT.tex`)
 * written in the paper's mathematical notation, with subtle parenthesized Lean references.
 */
export function renderLatexReport(manifest, graph, { blindAuditMd = '' } = {}) {
  const counts = summarizeCounts(manifest)
  const paper = manifest.paper ?? {}
  const cleanAxioms = !graph.hasUnexpectedAxioms
  const venueParts = [
    paper.journal || paper.booktitle,
    paper.volume ? `${paper.volume}${paper.number ? `(${paper.number})` : ''}` : null,
    paper.pages || paper.articleNumber,
    paper.year ? `(${paper.year})` : null,
  ].filter(Boolean).join(', ')

  const statusPill = {
    proved: '\\bppill{bpProvedBg}{bpProvedStroke}{Proved}',
    fixed: '\\bppill{bpFixedBg}{bpFixedStroke}{Fixed}',
    counterexample: '\\bppill{bpCounterBg}{bpCounterStroke}{Counterexample}',
    out_of_scope: '\\bppill{bpScopeFill}{bpScopeStroke}{Out of scope}',
  }

  const findings = getFindings(manifest)
  const { resultOf, findingsOf } = linkFindings(manifest)
  const errataBoxes = findings.map((e, i) => {
    const result = manifest.results?.[resultOf[i]]
    const backLink = result ? ` $\\cdot$ \\hyperref[result:${resultOf[i] + 1}]{Table entry: ${texEscPreservingMath(result.label)}}` : ''
    const meta = FINDING_META[e.kind] ?? FINDING_META.fixed
    const isCounter = e.kind === 'counterexample'
    const isStrength = e.kind === 'strengthening'
    const isOmitted = e.kind === 'omitted_case'
    const colFrame = isCounter ? 'bpCounterStroke' : (isStrength ? 'bpStrengthStroke' : (isOmitted ? 'bpScopeStroke' : 'bpFixedStroke'))
    const colBack = isCounter ? 'bpFixedBg' : (isStrength ? 'bpStrengthBg' : (isOmitted ? 'bpScopeFill' : 'bpFixedBg'))
    const witnessUrl = repoBlobUrl(manifest, e.file, e.line)
    const witnessShort = shortLeanName(e.leanDecl)
    const witnessFooter = e.leanDecl
      ? `\n\\tcblower\n{\\raggedright\\footnotesize\\color{bpMuted}\\textbf{Formal proof witness:} ${witnessUrl
        ? `\\href{${texUrl(witnessUrl)}}{${texCode(witnessShort)}}`
        : texCode(witnessShort)} \\,(in ${texCode(e.file ?? 'Lean source')})\\par}`
      : ''
    return `\\begin{tcolorbox}[
  colback=${colBack}, colframe=${colFrame},
  colbacklower=white,
  boxrule=0.8pt, arc=3.5pt,
  left=10pt, right=10pt, top=8pt, bottom=8pt,
  title={\\sffamily\\bfseries Finding ${i + 1}: ${texEscPreservingMath(e.title)}},
  phantomlabel={finding:${i + 1}},
  subtitle style={boxrule=0pt, colback=${colFrame}!14!white, colupper=${colFrame}, fontupper=\\sffamily\\scriptsize\\bfseries},
  breakable
]
\\tcbsubtitle{${texEscPreservingMath(e.paperRef ?? '')} $\\cdot$ ${texEscPreservingMath(meta.label)}${backLink}}
\\textbf{${texEscPreservingMath(meta.col1)}:} ${texEscPreservingMath(e.printed ?? e.issue ?? '')}

\\medskip
\\textbf{${texEscPreservingMath(meta.col2)}:} ${texEscPreservingMath(e.counterexample ?? e.issue ?? '')}

\\medskip
\\textbf{${texEscPreservingMath(meta.col3)}:} ${texEscPreservingMath(e.latexFix ?? 'See formalization notes.')}${witnessFooter}
\\end{tcolorbox}`
  }).join('\n\n\\medskip\n\n')

  const modelingRows = (manifest.modelingAssumptions ?? []).map(m => {
    const rep = [
      m.paper ? `\\textbf{Paper:} ${texEscPreservingMath(m.paper)}` : '',
      m.lean ? `\\textbf{Lean:} ${texEscPreservingMath(m.lean)}` : '',
    ].filter(Boolean).join('\\newline ')
    return `\\textbf{${texEscPreservingMath(m.scope ?? '')}} & ${rep} & ${texEscPreservingMath(m.boundary ?? '')} \\\\`
  }).join('\n\\addlinespace[5pt]\n')

  const protocolText = manifest.blindAuditProtocol
    || 'Back-translated from the `.lean` files alone (without access to the paper PDF) in an independent session, then compared against the published paper to check semantic faithfulness of definitions and statements.'

  const libNodes = graph.nodes.filter(n => n.isLibrary)
  const libListTex = libNodes.map(n => {
    const short = shortLeanName(n.leanDecl)
    return n.docsUrl ? `\\href{${texUrl(n.docsUrl)}}{${texCode(short)}}` : texCode(short)
  }).join(', ')

  const findingSummaryBits = [
    counts.discrepancies ? `${counts.discrepancies} discrepanc${counts.discrepancies === 1 ? 'y' : 'ies'}` : '',
    counts.strengthenings ? `${counts.strengthenings} strengthening${counts.strengthenings === 1 ? '' : 's'}` : '',
    counts.omittedCases ? `${counts.omittedCases} routine case${counts.omittedCases === 1 ? '' : 's'} completed` : '',
  ].filter(Boolean).join(' $\\cdot$ ')

  const prov = manifest.provenance ?? {}
  const references = getReferences(manifest)
  const citePaper = references.some(r => r.key === 'paper') ? '~\\cite{paper}' : ''
  const citeRepo = references.some(r => r.key === 'formalization') ? '~\\cite{formalization}' : '~\\cite{gametheorylib}'
  const nonVacUrl = prov.nonVacuityWitness?.file
    ? repoBlobUrl(manifest, prov.nonVacuityWitness.file, prov.nonVacuityWitness.line)
    : null
  const provCertRows = [
    prov.paperVersion && `\\textbf{Paper edition:} & ${texEscPreservingMath(prov.paperVersion)}${citePaper}${prov.auditDate ? ` (audited ${texEscPreservingMath(prov.auditDate)})` : ''} \\\\`,
    !prov.paperVersion && prov.auditDate && `\\textbf{Audit date:} & ${texEscPreservingMath(prov.auditDate)} \\\\`,
    (prov.formalizerModel || prov.blindAuditModel) && `\\textbf{AI / tooling:} & ${[
      prov.formalizerModel && `Formalization: ${texEscPreservingMath(prov.formalizerModel)}`,
      prov.blindAuditModel && `Blind audit: ${texEscPreservingMath(prov.blindAuditModel)}`,
    ].filter(Boolean).join(' $\\cdot$ ')} \\\\`,
    prov.humanReviewedBy && `\\textbf{Human review:} & ${texEscPreservingMath(prov.humanReviewedBy)} \\\\`,
    prov.nonVacuityWitness?.leanDecl && `\\textbf{Non-vacuity:} & ${nonVacUrl ? `\\href{${texUrl(nonVacUrl)}}{${texCode(shortLeanName(prov.nonVacuityWitness.leanDecl))}}` : texCode(shortLeanName(prov.nonVacuityWitness.leanDecl))}${prov.nonVacuityWitness.note ? ` --- ${texEscPreservingMath(prov.nonVacuityWitness.note)}` : ''} \\\\`,
    prov.license && `\\textbf{License:} & ${texCode(prov.license)}${prov.errataStatus ? ` $\\cdot$ ${texEscPreservingMath(prov.errataStatus)}` : ''} \\\\`,
  ].filter(Boolean).join('\n')

  const rows = (manifest.results ?? []).map((r, i) => {
    const links = findingsOf[i].map(f => `\\hyperref[finding:${f + 1}]{Finding ${f + 1} (p.~\\pageref{finding:${f + 1}})}`).join(', ')
    const findingSub = links ? `\\newline{\\footnotesize\\color{bpMuted}See ${links}.}` : ''
    const url = repoBlobUrl(manifest, r.file, r.line)
    const shortName = shortLeanName(r.leanDecl)
    const leanSub = shortName
      ? `\\newline{\\scriptsize\\color{bpMuted}(Lean: ${url ? `\\href{${texUrl(url)}}{${texCode(shortName)}}` : texCode(shortName)})}`
      : ''
    return `\\leavevmode\\phantomsection\\label{result:${i + 1}}\\textbf{${texEscPreservingMath(r.label)}}${leanSub} & ${statusPill[r.status] ?? texEscPreservingMath(r.status)} & ${texEscPreservingMath(r.summary ?? '')}${findingSub} \\\\`
  }).join('\n\\addlinespace[5pt]\n')

  const statementItems = (manifest.results ?? [])
    .filter(r => r.statement)
    .map(r => {
      const shortName = shortLeanName(r.leanDecl)
      const tag = statusPill[r.status] ?? texEscPreservingMath(r.status)
      const leanRef = shortName ? ` {\\footnotesize\\color{bpMuted}(Lean: ${texCode(shortName)})}` : ''
      return `\\paragraph{${texEscPreservingMath(r.label)}}${leanRef} \\hfill ${tag}\\par\\nopagebreak\n${texEscPreservingMath(r.statement)}`
    }).join('\n\n\\medskip\n')

  const appendixRows = (manifest.results ?? [])
    .filter(r => r.leanDecl)
    .map(r => {
      const url = repoBlobUrl(manifest, r.file, r.line)
      const loc = r.file ? `${r.file}${r.line ? ':' + r.line : ''}` : '--'
      return `${texEscPreservingMath(r.label)} & ${url ? `\\href{${texUrl(url)}}{${texCode(r.leanDecl)}}` : texCode(r.leanDecl)} & ${texCode(loc)} \\\\`
    }).join('\n')

  const bibItems = references.map(r => {
    const parts = [
      r.authors.length && texEscPreservingMath(r.authors.join(', ')),
      r.venue ? texEscPreservingMath(r.title) : `\\emph{${texEscPreservingMath(r.title)}}`,
      [r.venue && `\\emph{${texEscPreservingMath(r.venue)}}`, texEscPreservingMath(r.details)].filter(Boolean).join(' '),
      r.doi && `\\href{https://doi.org/${texUrl(r.doi)}}{doi:${texEscPreservingMath(r.doi)}}`,
      r.url && `\\url{${r.url}}`,
    ].filter(Boolean)
    return `\\bibitem{${r.key}} ${parts.join('. ')}.`
  }).join('\n')

  const interactiveLinks = [
    manifest.graphUrl && `\\href{${texUrl(manifest.graphUrl)}}{Interactive Blueprint Graph}`,
    manifest.reportUrl && `\\href{${texUrl(manifest.reportUrl)}}{Interactive HTML Report}`,
  ].filter(Boolean).join(' $\\cdot$ ')

  const tocLinks = [
    '\\hyperref[sec:graph]{Blueprint Graph (p.~\\pageref{sec:graph})}',
    '\\hyperref[sec:map]{Summary Table (p.~\\pageref{sec:map})}',
    errataBoxes && '\\hyperref[sec:errata]{Findings (p.~\\pageref{sec:errata})}',
    '\\hyperref[sec:scope]{Scope \\& Deltas (p.~\\pageref{sec:scope})}',
    blindAuditMd
      ? '\\hyperref[sec:audit]{Blind Audit (p.~\\pageref{sec:audit})}'
      : (statementItems && '\\hyperref[sec:statements]{Statements (p.~\\pageref{sec:statements})}'),
    appendixRows && '\\hyperref[sec:appendix]{Lean Index (p.~\\pageref{sec:appendix})}',
    '\\hyperref[sec:references]{References (p.~\\pageref{sec:references})}',
  ].filter(Boolean).join(' $\\cdot$ ')

  return `\\documentclass[11pt,a4paper]{article}
\\usepackage[margin=2.2cm]{geometry}
\\usepackage[T1]{fontenc}
\\usepackage[utf8]{inputenc}
\\usepackage{microtype}
\\usepackage{amsmath,amssymb}
\\usepackage{array}
\\usepackage{tabularx}
\\usepackage{longtable}
\\usepackage{needspace}
\\usepackage{booktabs}
\\usepackage{enumitem}
\\usepackage[table]{xcolor}
\\usepackage[most]{tcolorbox}
\\usepackage{tikz}
\\usetikzlibrary{shapes.geometric,arrows.meta,positioning}
\\usepackage[colorlinks=true,linkcolor=bpPlum,citecolor=bpPlum,urlcolor=bpAccent]{hyperref}

\\definecolor{bpPlum}{HTML}{4D227A}
\\definecolor{bpAccent}{HTML}{9C1963}
\\definecolor{bpMuted}{HTML}{524B5C}
\\definecolor{bpEdge}{HTML}{6B6375}
\\definecolor{bpRowAlt}{HTML}{FAF7FC}
\\definecolor{bpProvedFill}{HTML}{9CEC8B}
\\definecolor{bpProvedBg}{HTML}{EAF7F0}
\\definecolor{bpProvedStroke}{HTML}{1A7F37}
\\definecolor{bpStrengthBg}{HTML}{E6F7F5}
\\definecolor{bpStrengthStroke}{HTML}{0F766E}
\\definecolor{bpFixedFill}{HTML}{FDE68A}
\\definecolor{bpFixedStroke}{HTML}{B45309}
\\definecolor{bpFixedBg}{HTML}{FEF9E7}
\\definecolor{bpCounterFill}{HTML}{FECDD3}
\\definecolor{bpCounterStroke}{HTML}{BE123C}
\\definecolor{bpCounterBg}{HTML}{FFF1F4}
\\definecolor{bpScopeFill}{HTML}{F4F6F8}
\\definecolor{bpScopeStroke}{HTML}{64748B}
\\definecolor{bpLibFill}{HTML}{F0EAF7}
\\definecolor{bpLibStroke}{HTML}{4D227A}

\\newcommand{\\bppill}[3]{%
  \\tcbox[on line, colback=#1, colframe=#2!65!white, boxrule=0.5pt, arc=6pt,
         left=5pt, right=5pt, top=1.5pt, bottom=1.5pt, boxsep=0pt,
         fontupper=\\sffamily\\scriptsize\\bfseries\\color{#2}]{#3}%
}

\\setlength{\\parskip}{4pt}
\\setlength{\\parindent}{0pt}
\\setlength{\\LTpre}{0pt}
\\setlength{\\LTpost}{\\medskipamount}

\\title{\\vspace{-1.3cm}{\\small\\sffamily\\bfseries\\color{bpPlum} GAMETHEORYLIB $\\cdot$ FORMALIZATION AUDIT REPORT}\\\\[5pt]
\\textbf{${texEscPreservingMath(paper.title ?? manifest.title ?? 'Paper Formalization')}}}
\\author{${texEscPreservingMath((paper.authors ?? []).join(', '))}${venueParts ? `\\\\{\\small\\emph{${texEscPreservingMath(venueParts)}}}` : ''}}
\\date{\\small ${manifest.formalizer ? `Formalized by: ${texEscPreservingMath(manifest.formalizer)}\\\\[2pt]\n` : ''}Built on: \\href{https://gametheorylib.org/}{GameTheoryLib}~\\cite{gametheorylib}}

\\begin{document}
\\sloppy
\\maketitle

\\begin{tcolorbox}[colback=bpLibFill, colframe=bpPlum, boxrule=0.8pt, arc=4pt, left=10pt, right=10pt, top=7pt, bottom=7pt, title={\\sffamily\\bfseries Verification Certificate}]
\\renewcommand{\\arraystretch}{1.25}
\\begin{tabularx}{\\linewidth}{@{}l>{\\raggedright\\arraybackslash}X@{}}
\\textbf{Axiom audit:} & ${cleanAxioms ? '\\bppill{bpProvedBg}{bpProvedStroke}{PASS} \\,Zero \\texttt{sorry}; only standard Lean axioms (\\texttt{propext}, \\texttt{Classical.choice}, \\texttt{Quot.sound})' : `\\bppill{bpCounterBg}{bpCounterStroke}{CHECK NEEDED} \\,${graph.unexpectedAxioms.length} non-standard axiom(s) detected`} \\\\
\\textbf{Scorecard:} & ${counts.proved} proved as stated $\\cdot$ ${counts.fixed} proved (fixed) $\\cdot$ ${counts.counterexample} counterexamples $\\cdot$ ${counts.out_of_scope} out of scope \\\\
${findingSummaryBits ? `\\textbf{Findings:} & ${findingSummaryBits} \\\\\n` : ''}\\textbf{Environment:} & Lean v${texEscPreservingMath(manifest.lean ?? '4.36.0')}${manifest.gtlRev ? ` $\\cdot$ GameTheoryLib (${texCode(manifest.gtlRev.slice(0, 8))})` : ''} \\\\
${provCertRows ? `${provCertRows}\n` : ''}${interactiveLinks ? `\\textbf{Interactive web:} & ${interactiveLinks} \\\\\n` : ''}${manifest.repo ? `\\textbf{Repository:} & \\url{${manifest.repo}}${citeRepo} \\\\\n` : ''}${paper.doi ? `\\textbf{Paper DOI:} & \\href{https://doi.org/${paper.doi}}{\\texttt{${texEscPreservingMath(paper.doi)}}}${prov.paperVersion ? '' : citePaper} \\\\\n` : ''}\\textbf{In this report:} & {\\small ${tocLinks}} \\\\
\\end{tabularx}
\\end{tcolorbox}

\\section*{Dependency Graph (Classical Lean Blueprint)}\\label{sec:graph}
${renderTikzGraph(graph)}

\\Needspace{0.3\\textheight}
\\section*{Summary of Verified Paper Results}\\label{sec:map}
{\\small\\color{bpMuted} Each row summarizes what was established in standard mathematical notation; parenthesized names link directly to the corresponding Lean declaration.${errataBoxes ? ' Some results link to a finding that explains them.' : ''}}

\\medskip
\\renewcommand{\\arraystretch}{1.35}
${splittableTable({
    widths: [3.4, 2.7, null],
    align: ['\\raggedright', '\\centering', '\\raggedright'],
    head: ['Paper result', 'Status', 'Mathematical summary'],
    rows,
  })}

${errataBoxes ? `\\Needspace{0.3\\textheight}\n\\section*{Audit Findings: Discrepancies, Counterexamples, and Strengthenings}\\label{sec:errata}\n{\\small\\color{bpMuted} Each finding explains a result in the table above, in the paper's own notation. Formal Lean witnesses appear in each card footer.}\n\n\\medskip\n${errataBoxes}\n` : ''}

\\Needspace{0.4\\textheight}
\\section*{Modeling Assumptions and What Lean Does Not Check}\\label{sec:scope}
${modelingRows ? `\\renewcommand{\\arraystretch}{1.35}\n${splittableTable({ widths: [3.0, null, 4.6], head: ['Scope', 'Paper vs.\\ Lean representation', 'Explicit boundary'], rows: modelingRows })}\n\n` : ''}\\begin{tcolorbox}[colback=bpScopeFill, colframe=bpPlum, boxrule=0.7pt, arc=3.5pt, left=10pt, right=10pt, top=7pt, bottom=7pt]
\\textbf{\\sffamily\\color{bpProvedStroke} Machine-checked by Lean 4:} Every proved result follows logically from the formalized definitions with zero \\texttt{sorry} and only standard Lean axioms (\\texttt{propext}, \\texttt{Classical.choice}, \\texttt{Quot.sound}); every counterexample is a constructive, kernel-verified refutation.

\\medskip
\\textbf{\\sffamily\\color{bpPlum} What Lean does not automatically check:} Equivalence between Lean definitions and the paper's informal prose, external domain cutoffs or parameters left outside the formal statement, and results marked \\emph{Out of scope}.${blindAuditMd ? ' The Blind LaTeX Audit below addresses semantic alignment.' : ' Human review against the published paper addresses semantic alignment.'}
\\end{tcolorbox}

${blindAuditMd
    ? `\\Needspace{0.4\\textheight}\n\\section*{Blind LaTeX Audit (Technical Appendix)}\\label{sec:audit}\n\\begin{tcolorbox}[colback=bpLibFill, colframe=bpPlum, boxrule=0.5pt, arc=3pt, left=9pt, right=9pt, top=6pt, bottom=6pt]\n{\\small\\textbf{Audit protocol:} ${texEscPreservingMath(protocolText)} Because the blind auditor inspects only the \\texttt{.lean} source without the paper, internal Lean declaration names may appear below.}\n\\end{tcolorbox}\n\n\\medskip\n${markdownToLatex(blindAuditMd)}\n`
    : (statementItems ? `\\Needspace{0.3\\textheight}\n\\section*{Formalized Mathematical Statements}\\label{sec:statements}\n{\\small\\color{bpMuted} Mathematical statements corresponding to each formalized result, written in the paper's notation.}\n\n\\medskip\n${statementItems}\n` : '')}

${appendixRows ? `\\clearpage\n\\section*{Appendix: Lean Declaration Index and Reproducibility}\\label{sec:appendix}\n${libListTex ? `{\\small\\textbf{GameTheoryLib foundations reused:} ${libListTex}.}\\par\\medskip\n` : ''}{\\small\\color{bpMuted} Full Lean 4 identifiers and source locations for reproducibility. Verify locally with \\texttt{lake build} and \\texttt{lake env lean ${texEscPreservingMath(manifest.checkFile || 'Check.lean')}}.}\n\n\\medskip\n\\footnotesize\n\\renewcommand{\\arraystretch}{1.3}\n${splittableTable({ widths: [3.0, null, 5.2], head: ['Paper result', 'Full Lean identifier', 'Source location'], rows: appendixRows })}\n` : ''}

\\normalsize
\\Needspace{0.25\\textheight}
\\phantomsection\\label{sec:references}
\\begin{thebibliography}{9}
${bibItems}
\\end{thebibliography}

\\end{document}
`
}

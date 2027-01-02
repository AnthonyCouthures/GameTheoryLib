import { formulas, markdownRisk } from '../../website/lib/markdown.mjs'

const STATUS_BADGE = {
  proved: '✅ Proved',
  fixed: '🔧 Proved (fixed)',
  counterexample: '❌ Counterexample',
  out_of_scope: '⏭️ Out of scope',
}

export const FINDING_META = {
  counterexample: {
    icon: '❌',
    label: 'Counterexample proved',
    short: 'Counterexample',
    col1: 'Printed in paper',
    col2: 'Counterexample',
    col3: 'Suggested LaTeX revision',
  },
  fixed: {
    icon: '🔧',
    label: 'Discrepancy / extra hypothesis',
    short: 'Discrepancy',
    col1: 'Printed in paper',
    col2: 'Exact gap & diagnosis',
    col3: 'Suggested LaTeX revision',
  },
  strengthening: {
    icon: '✨',
    label: 'Strengthening (weaker hypothesis)',
    short: 'Strengthening',
    col1: 'Stated in paper',
    col2: 'Stronger result',
    col3: 'Suggested note / revision',
  },
  omitted_case: {
    icon: '📝',
    label: 'Routine case completed',
    short: 'Routine case',
    col1: 'Omitted in paper proof',
    col2: 'Completed explicitly in Lean',
    col3: 'Suggested note',
  },
}

export function getFindings(manifest) {
  return manifest.errata ?? manifest.findings ?? []
}

export function summarizeCounts(manifest) {
  const counts = {
    proved: 0,
    fixed: 0,
    counterexample: 0,
    out_of_scope: 0,
    discrepancies: 0,
    strengthenings: 0,
    omittedCases: 0,
    totalFindings: 0,
  }
  for (const r of manifest.results ?? []) {
    if (!Object.hasOwn(STATUS_BADGE, r.status)) throw new Error('Invalid paper status: ' + r.status)
    counts[r.status]++
  }
  for (const f of getFindings(manifest)) {
    counts.totalFindings++
    if (f.kind === 'strengthening') counts.strengthenings++
    else if (f.kind === 'omitted_case') counts.omittedCases++
    else counts.discrepancies++
  }
  return counts
}

function repoBlobUrl(manifest, file, line) {
  if (!manifest.repo || !file) return null
  const base = manifest.repo.replace(/\/$/, '')
  const ref = manifest.commit || 'main'
  return `${base}/blob/${ref}/${file}${line ? '#L' + line : ''}`
}

/**
 * Render a scannable, human-friendly GitHub README.md with badges, scorecard,
 * headline errata findings, classical blueprint SVG dependency graph, and status table.
 */
export function renderReadme(manifest, graph, { hasBlindAudit = false } = {}) {
  const counts = summarizeCounts(manifest)
  const audit = graph.verification
  const badgeColor = { Verified: '146c43', Unverified: '64748b', Failed: 'be123c' }[audit.status]
  const leanVer = manifest.lean ?? '4.36.0'
  const paper = manifest.paper ?? {}

  const shields = s => encodeURIComponent(String(s ?? '').replaceAll('-', '--').replaceAll('_', '__'))
  const badges = [
    `![Axioms ${audit.status}](https://img.shields.io/badge/axioms-${shields(audit.status)}-${badgeColor})`,
    `![Lean v${leanVer}](https://img.shields.io/badge/Lean-v${shields(leanVer)}-4d227a)`,
    '[![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/)',
  ]
  if (hasBlindAudit) {
    badges.push('![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963)')
  }
  const prov = manifest.provenance ?? {}
  if (prov.license) {
    badges.push(`![License ${prov.license}](https://img.shields.io/badge/license-${shields(prov.license)}-475569)`)
  }

  const venueParts = [
    paper.journal || paper.booktitle,
    paper.volume ? `${paper.volume}${paper.number ? `(${paper.number})` : ''}` : null,
    paper.pages || paper.articleNumber,
    paper.year ? `(${paper.year})` : null,
  ].filter(Boolean).join(', ')

  const reportLink = manifest.reportUrl || 'AUDIT_REPORT.html'
  const graphLink = manifest.graphUrl || 'dep_graph.html'
  const paperLinks = []
  if (paper.doi) paperLinks.push(`[DOI](https://doi.org/${paper.doi})`)
  if (paper.url) paperLinks.push(`[Preprint](${paper.url})`)
  paperLinks.push(`[Interactive Audit Report](${reportLink})`)
  paperLinks.push(`[Interactive Blueprint Graph](${graphLink})`)
  if (manifest.pdfUrl) paperLinks.push(`[Audit Report (PDF)](${manifest.pdfUrl})`)
  paperLinks.push('[LaTeX Source](AUDIT_REPORT.tex)')
  if (hasBlindAudit) paperLinks.push('[Blind LaTeX Audit](BLIND_AUDIT.md)')

  const lines = [
    `# ${paper.title ?? manifest.title ?? 'Paper Formalization'} (Lean 4)`,
    '',
    badges.join(' '),
    '',
    `Lean 4 formalization of **${(paper.authors ?? []).join(', ')}**, *${paper.title ?? ''}*${venueParts ? `, ${venueParts}` : ''}, built on [GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib).`,
    '',
    paperLinks.join(' · '),
    '',
    '## Formalization scorecard',
    '',
    `**Lean axiom check** · ${audit.summary} (${audit.source})`,
    '',
    'The report authors classify the paper results below. The axiom check covers the in-scope Lean declarations.',
    '',
    '| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope |',
    '|---:|---:|---:|---:|',
    `| **${counts.proved}** | **${counts.fixed}** | **${counts.counterexample}** | **${counts.out_of_scope}** |`,
    '',
  ]

  const provItems = [
    prov.paperVersion && `- **Paper version audited:** ${prov.paperVersion}${prov.auditDate ? ` *(audited ${prov.auditDate})*` : ''}`,
    !prov.paperVersion && prov.auditDate && `- **Audit date:** ${prov.auditDate}`,
    prov.formalizerModel && `- **Formalization model / tooling:** ${prov.formalizerModel}`,
    prov.blindAuditModel && `- **Blind audit model:** ${prov.blindAuditModel}`,
    prov.humanReviewedBy && `- **Human semantic review:** ${prov.humanReviewedBy}`,
    prov.nonVacuityWitness?.leanDecl && (() => {
      const w = prov.nonVacuityWitness
      const u = repoBlobUrl(manifest, w.file, w.line)
      const wa = graph.witnessAudit
      const tag = wa ? ` *(${wa.status}: ${wa.detail})*` : ''
      return `- **Non-vacuity witness:** ${u ? `[\`${w.leanDecl}\`](${u})` : `\`${w.leanDecl}\``}${tag}${w.note ? ` — ${w.note}` : ''}`
    })(),
    prov.errataStatus && `- **Errata / author status:** ${prov.errataStatus}`,
    prov.license && `- **License:** ${prov.license}`,
  ].filter(Boolean)
  if (provItems.length) {
    lines.push('## Audit provenance & disclosure', '', ...provItems, '')
  }

  const findings = getFindings(manifest)
  if (findings.length) {
    const parts = []
    if (counts.discrepancies) parts.push(`${counts.discrepancies} discrepanc${counts.discrepancies === 1 ? 'y' : 'ies'} / counterexample${counts.discrepancies === 1 ? '' : 's'}`)
    if (counts.strengthenings) parts.push(`${counts.strengthenings} strengthening${counts.strengthenings === 1 ? '' : 's'}`)
    if (counts.omittedCases) parts.push(`${counts.omittedCases} routine case${counts.omittedCases === 1 ? '' : 's'} completed`)
    lines.push('## Audit findings', '')
    if (parts.length) lines.push(`*Summary: ${parts.join(' · ')}.*`, '')
    for (const e of findings) {
      const meta = FINDING_META[e.kind] ?? FINDING_META.fixed
      const decl = e.leanDecl ? ` (\`${e.leanDecl}\`)` : ''
      lines.push(`- ${meta.icon} **${e.title}** (${e.paperRef} · *${meta.short}*): ${e.issue ?? e.counterexample ?? ''}${decl}`)
    }
    lines.push('')
  }

  if (manifest.modelingAssumptions?.length) {
    lines.push('## Modeling assumptions & verification scope', '')
    for (const m of manifest.modelingAssumptions) {
      lines.push(`- **${m.scope}:** ${m.lean}${m.boundary ? ` *(${m.boundary})*` : ''}`)
    }
    lines.push('')
  }

  lines.push(
    '## Dependency graph (classical Lean blueprint)',
    '',
    `[![Blueprint dependency graph](dep_graph.svg)](${graphLink})`,
    '',
    `*Click the graph (or open [the interactive blueprint](${graphLink})) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*`,
    '',
    '> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.',
    '',
    '## Paper-to-Lean map',
    '',
    '| Paper result | Status | Lean declaration | Notes |',
    '|---|---|---|---|',
  )

  for (const r of manifest.results ?? []) {
    const status = STATUS_BADGE[r.status] ?? r.status
    const url = repoBlobUrl(manifest, r.file, r.line)
    const declCell = r.leanDecl
      ? (url ? `[\`${r.leanDecl}\`](${url})` : `\`${r.leanDecl}\``)
      : '—'
    lines.push(`| **${r.label}** | ${status} | ${declCell} | ${r.summary ?? ''} |`)
  }

  const modArg = manifest.key && /^[A-Za-z_][A-Za-z0-9_.]*$/.test(manifest.key) ? manifest.key : '<RootModule>'
  lines.push(
    '',
    '## Verify locally',
    '',
    '```sh',
    'lake exe cache get          # download Mathlib binaries',
    'lake build --wfail          # build with warnings as errors',
    manifest.checkFile ? `lake env lean ${manifest.checkFile}   # print axioms of headline theorems` : 'lake env lean Check.lean    # print axioms of headline theorems',
    '```',
    '',
    'Regenerate the reports with fresh axiom evidence.',
    '',
    '```sh',
    ...(audit.source === 'website/catalog.json' ? [
      '# From a GameTheoryLib checkout after running `node check.mjs`:',
      'node scripts/paper-report/generate.mjs --catalog \\',
      `  --manifest path/to/paper.json${hasBlindAudit ? ' --audit path/to/BLIND_AUDIT.md' : ''} --out path/to/out`,
    ] : [
      'lake env lean --run \\',
      '  .lake/packages/GameTheoryLib/scripts/paper-report/InspectPaper.lean \\',
      `  ${modArg} ${modArg} inspect.json`,
      'node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \\',
      `  --manifest paper.json --inspect inspect.json${hasBlindAudit ? ' --audit BLIND_AUDIT.md' : ''} --out .`,
    ]),
    '```',
    '',
  )

  // Protect TeX from GitHub emphasis and backslash escapes. Work backwards to keep offsets stable.
  let markdown = lines.join('\n')
  for (const { kind, tex, start, end } of formulas(markdown).reverse()) {
    if (kind === 'plain' && markdownRisk(tex)) {
      markdown = markdown.slice(0, start) + '$`' + tex + '`$' + markdown.slice(end)
    }
  }
  return markdown
}

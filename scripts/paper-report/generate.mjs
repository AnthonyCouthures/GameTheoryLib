#!/usr/bin/env node
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import { parseArgs } from 'node:util'
import { buildGraph, compactGraph, renderBlueprintSvg, renderDot } from './graph.mjs'
import { renderBibtex } from './references.mjs'
import { renderDepGraphHtml } from './render-dep-graph.mjs'
import { renderHtmlReport } from './render-html.mjs'
import { renderLatexReport } from './render-latex.mjs'
import { renderReadme, summarizeCounts } from './render-readme.mjs'
import { assertValidManifest, validateManifest } from './validate.mjs'
import { catalogInspection, verifyWitness } from './verification.mjs'

export { assertValidManifest, buildGraph, catalogInspection, compactGraph, renderBibtex, renderBlueprintSvg, renderDepGraphHtml, renderDot, renderHtmlReport, renderLatexReport, renderReadme, summarizeCounts, validateManifest, verifyWitness }

/** Parse either raw JSON or `PAPER_INSPECT <json>` stdout from InspectPaper.lean. */
export function parseInspectFile(text) {
  // Parse the entire file so a second inspection can never be silently discarded.
  return JSON.parse(text.trim().replace(/^PAPER_INSPECT[ \t]+/, ''))
}

/** Generate all human-friendly audit report artifacts into `outDir`. */
export function generateReport({ manifest, inspect = null, blindAuditMd = '', outDir, useDot = false }) {
  assertValidManifest(manifest)
  const effectiveManifest = (!manifest.lean && inspect?.leanVersion)
    ? { ...manifest, lean: inspect.leanVersion }
    : manifest
  const graph = buildGraph(effectiveManifest, inspect)
  const hasBlindAudit = Boolean(blindAuditMd.trim())
  const outputs = {
    'dep_graph.dot': renderDot(graph),
    'dep_graph.svg': renderBlueprintSvg(compactGraph(graph), { interactive: false, useDot }),
    'dep_graph.html': renderDepGraphHtml(effectiveManifest, graph, { reportHref: 'AUDIT_REPORT.html' }),
    'README.md': renderReadme(effectiveManifest, graph, { hasBlindAudit }),
    'AUDIT_REPORT.html': renderHtmlReport(effectiveManifest, graph, { blindAuditMd, graphHref: 'dep_graph.html' }),
    'AUDIT_REPORT.tex': renderLatexReport(effectiveManifest, graph, { blindAuditMd }),
  }
  const usesGitHubPages = [effectiveManifest.graphUrl, effectiveManifest.reportUrl].some(u => typeof u === 'string' && u.includes('github.io'))
  if (usesGitHubPages) outputs['.nojekyll'] = ''
  if (outDir) {
    mkdirSync(outDir, { recursive: true })
    for (const [name, content] of Object.entries(outputs)) {
      writeFileSync(join(outDir, name), content, 'utf8')
    }
  }
  return { graph, counts: summarizeCounts(effectiveManifest), outputs }
}

const isCli = process.argv[1] && resolve(process.argv[1]) === resolve(fileURLToPath(import.meta.url))
if (isCli) {
  const { values } = parseArgs({
    options: {
      manifest: { type: 'string', short: 'm' },
      inspect: { type: 'string', short: 'i' },
      catalog: { type: 'boolean', default: false },
      audit: { type: 'string', short: 'a' },
      out: { type: 'string', short: 'o', default: '.' },
      dot: { type: 'boolean', default: false },
    },
  })
  if (!values.manifest || (values.catalog && values.inspect !== undefined)) {
    console.error('Usage: node generate.mjs --manifest paper.json [--inspect inspect.json | --catalog] [--audit BLIND_AUDIT.md] [--out dir] [--dot]')
    process.exit(1)
  }
  const manifest = JSON.parse(readFileSync(values.manifest, 'utf8'))
  const inspect = values.catalog
    ? catalogInspection((await import('../../website/lib/catalog.mjs')).catalog())
    : values.inspect === undefined ? null : parseInspectFile(readFileSync(values.inspect, 'utf8'))
  const blindAuditMd = values.audit === undefined ? '' : readFileSync(values.audit, 'utf8')
  const outDir = resolve(values.out)
  const { graph, counts } = generateReport({ manifest, inspect, blindAuditMd, outDir, useDot: values.dot })
  const audit = graph.verification
  const witness = graph.witnessAudit
  console.log(`\nPaper Audit Report generated in ${outDir}`)
  console.log(`  Scorecard : ${counts.proved} proved · ${counts.fixed} fixed · ${counts.counterexample} counterexamples · ${counts.out_of_scope} out of scope`)
  console.log(`  Blueprint : ${graph.nodes.length} nodes · ${graph.edges.length} edges`)
  console.log(`  Axioms    : ${audit.summary} (${audit.source})`)
  if (witness) console.log(`  Witness   : ${witness.status} · ${witness.decl} (${witness.detail})`)
  if (audit.missing.length) console.log('  Missing   : ' + audit.missing.join(', '))
  for (const finding of graph.unexpectedAxioms) console.error('  Unexpected: ' + finding)
  if ((values.catalog || values.inspect !== undefined) && audit.status !== 'Verified') process.exitCode = 1
  if ((values.catalog || values.inspect !== undefined) && witness && (witness.status === 'Failed' || witness.status === 'Missing')) process.exitCode = 1
  console.log('  Files     : dep_graph.html, dep_graph.svg, dep_graph.dot, README.md, AUDIT_REPORT.html, AUDIT_REPORT.tex\n')
}

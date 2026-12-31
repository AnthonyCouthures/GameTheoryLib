import { execFile } from 'node:child_process'
import { createHash } from 'node:crypto'
import { copyFileSync, cpSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { basename, extname, normalize, resolve, sep } from 'node:path'
import { addReferences, bibliography, finishPage } from './lib/blueprint.mjs'
import { catalog, root, searchIndex } from './lib/catalog.mjs'
import { home } from './lib/home.mjs'
import { dependencies, graphData } from './lib/dependencies.mjs'
import { about } from './lib/about.mjs'
import { examples, progress, start } from './lib/guides.mjs'
import { formalize } from './lib/formalize.mjs'
import { papers } from './lib/papers.mjs'
import { analyticsTag, codebox, esc, layout, link, modulePage, pagesUrl, repo, themeButton } from './lib/html.mjs'
import { buildGraph, renderDepGraphHtml, renderHtmlReport } from '../scripts/paper-report/generate.mjs'

const data = catalog(process.argv.includes('--refresh'))
const assets = root + 'website/assets/'
const dist = root + 'website/dist/'
export const docGenOut = root + 'docbuild/.lake/build/doc/'
export const hasBuiltDocs = existsSync(docGenOut + 'index.html')
export const blueprintWebOut = root + 'blueprint/web/'
export const hasBuiltBlueprintWeb = existsSync(blueprintWebOut + 'index.html')
export const blueprintPdfOut = root + 'blueprint/blueprint.pdf'
export const hasBuiltBlueprintPdf = existsSync(blueprintPdfOut)
const serving = process.argv.includes('--serve')
const copyDocs = process.argv.includes('--copy-docs')

rmSync(dist, { recursive: true, force: true })
mkdirSync(dist, { recursive: true })
export const built = new Set()
const versions = new Map()
/**
 * Adds a content hash to the address of each script, stylesheet and icon. GitHub Pages lets
 * browsers keep files for ten minutes, so without it a new page can load with old styles.
 */
export function versioned(html) {
  return html.replace(/\b(href|src|data-src)="((?:\.\.\/)?)([\w-]+\.(?:css|js|svg))"/g, (full, attr, up, name) =>
    versions.has(name) ? `${attr}="${up}${name}?v=${versions.get(name)}"` : full)
}
function write(name, content) {
  if (built.has(name)) throw new Error('Duplicate output ' + name)
  built.add(name)
  if (/^[\w-]+\.(?:css|js|svg)$/.test(name)) versions.set(name, createHash('sha256').update(content).digest('hex').slice(0, 10))
  if (name.endsWith('.html')) content = versioned(String(content))
  const outPath = dist + name
  mkdirSync(resolve(outPath, '..'), { recursive: true })
  writeFileSync(outPath, content)
}

function localizeSubpage(html, selfHref) {
  return html.replace(/\b(href|src|data-src)="([^"]+)"/g, (full, attr, url) => {
    if (url.startsWith('https://') || url.startsWith('http://') || url.startsWith('#') || url.startsWith('../')) {
      return full
    }
    if (selfHref === 'docs' && (url === 'docs/index.html' || url.startsWith('docs/index.html#'))) {
      return `${attr}="${url.slice(5)}"`
    }
    if (selfHref === 'blueprint' && (url === 'blueprint/index.html' || url.startsWith('blueprint/index.html#'))) {
      return `${attr}="${url.slice(10)}"`
    }
    return `${attr}="../${url}"`
  })
}

const statementsDir = 'dep_graph_data/statements/'
let referenceData
/** Adds the references to one file of statements for the blueprint dependency graph. */
function finishStatements(json) {
  if (!referenceData) {
    const pages = readdirSync(blueprintWebOut).filter(f => f.endsWith('.html')).map(f => readFileSync(blueprintWebOut + f, 'utf8'))
    const sources = bibliography(pages.find(html => html.includes('<dl class="bibliography">')) ?? '')
    if (!sources.size) throw new Error('No bibliography found in the web blueprint. Update website/lib/blueprint.mjs.')
    referenceData = [sources, new Map(data.items.filter(d => d.reference).map(d => [d.id, d.reference]))]
  }
  return JSON.stringify(addReferences(JSON.parse(json), ...referenceData))
}

function docsFallback() {
  const title = 'API documentation'
  const intro = 'Lean 4 API reference generated with doc-gen4.'
  return localizeSubpage(layout(data, 'docs', title, intro, `<div class="wrap page">
    <div class="columns"><article>
      <h2>Build docs locally</h2>
      <p>Local <code>doc-gen4</code> output was not found under <code>docbuild/.lake/build/doc/</code>. Run the following command from the repository root to generate the full hyperlinked API documentation locally:</p>
      ${codebox('Terminal', 'node docbuild/build.mjs\nnode website/build.mjs --serve', '', 'plain')}
      <p>On GitHub Pages, CI builds and publishes <code>doc-gen4</code> automatically at <code>/docs/</code>.</p>
    </article><aside>
      <h3>Explore meanwhile</h3>
      ${link('../blueprint/index.html', 'Blueprint')}
      ${link('../dependencies.html', 'Dependency graph', 'graph')}
      ${link('../examples.html', 'Worked examples')}
      ${link('../progress.html', 'Verification & progress')}
      ${link(repo, 'GitHub repository', 'north')}
    </aside></div></div>`, [], { path: 'docs/' }), 'docs')
}

function blueprintFallback() {
  const title = 'Mathematical blueprint'
  const intro = 'LaTeX monograph and dependency map linked to Lean declarations.'
  const pdfNote = hasBuiltBlueprintPdf
    ? `<p>The locally compiled monograph PDF is available below:</p><p>${link('../blueprint.pdf', 'Open blueprint.pdf')}</p>`
    : `<p>Compile the printable PDF monograph locally with LaTeX (MiKTeX / TeX Live):</p>${codebox('Terminal', 'node blueprint/build.mjs', '', 'plain')}`
  return localizeSubpage(layout(data, 'blueprint', title, intro, `<div class="wrap page">
    <div class="columns"><article>
      <h2>Printable PDF monograph</h2>
      ${pdfNote}
      <h2>Interactive web blueprint</h2>
      <p>The HTML web blueprint and interactive status graph (<code>blueprint/web/</code>) are generated with <code>leanblueprint</code> (plasTeX + Graphviz) automatically in GitHub Actions on every push to <code>main</code>, or locally on Linux/macOS/WSL with:</p>
      ${codebox('Terminal', 'node blueprint/build.mjs\nleanblueprint web\npython3 scripts/prerender_dep_graph.py --require-dot blueprint/web\nnode website/build.mjs --serve', '', 'plain')}
      <p>Every <code>\\lean{...}</code> reference and <code>\\uses{...}</code> label inside <code>blueprint/src/</code> is verified locally by <code>node check.mjs</code> without needing Python or TeX Live.</p>
    </article><aside>
      <h3>Related links</h3>
      ${link(`${pagesUrl}/blueprint/`, 'Hosted web blueprint', 'north')}
      ${link('../docs/index.html', 'API documentation')}
      ${link('../dependencies.html', 'Lean dependency graph', 'graph')}
      ${link(`${repo}/tree/main/blueprint/src`, 'Blueprint LaTeX source', 'north')}
    </aside></div></div>`, [], { path: 'blueprint/' }), 'blueprint')
}

/** GitHub Pages serves this for every unknown address, at any depth, so its links are absolute. */
function notFound() {
  return layout(data, '404', 'Page not found', 'This address does not exist, or the page has moved.', `<div class="wrap page">
    <p>Declarations and modules sometimes get new names. Search for the topic with the button above, or start from one of these pages:</p>
    <ul class="refs">${[['index.html', 'Overview'], ['docs/index.html', 'API documentation'], ['papers.html', 'Formalized papers'],
      ['examples.html', 'Worked examples'], ['start.html', 'Get started']].map(([href, label]) => `<li><a href="${href}">${label}</a></li>`).join('')}</ul>
  </div>`, [], { missing: true })
}

function sitemapXml(data) {
  const paths = [
    '',
    'dependencies.html',
    'examples.html',
    'papers.html',
    'formalize.html',
    'progress.html',
    'start.html',
    'about.html',
    'docs/',
    'blueprint/',
    'blueprint/dep_graph_document.html',
    'blueprint.pdf',
    ...data.files.map(modulePage),
  ]
  const urls = paths.map(p => `  <url><loc>${esc(`${pagesUrl}/${p}`)}</loc></url>`).join('\n')
  return `<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n${urls}\n</urlset>\n`
}

for (const name of readdirSync(assets)) write(name, readFileSync(assets + name))
write('search-index.js', 'globalThis.searchIndex = ' + JSON.stringify(searchIndex(data)) + '\n')
write('graph-data.js', 'const graphData = ' + JSON.stringify(graphData(data)) + '\n')
write('index.html', home(data))
write('dependencies.html', dependencies(data))
write('examples.html', examples(data))
write('papers.html', papers(data))
write('formalize.html', formalize(data))
{
  const sampleDir = root + 'scripts/paper-report/sample/'
  const sampleManifest = JSON.parse(readFileSync(sampleDir + 'paper.json', 'utf8'))
  const sampleAudit = existsSync(sampleDir + 'BLIND_AUDIT.md') ? readFileSync(sampleDir + 'BLIND_AUDIT.md', 'utf8') : ''
  const sampleGraph = buildGraph(sampleManifest)
  const tag = analyticsTag()
  const inject = html => tag ? html.replace(/<\/body>/i, `${tag}\n</body>`) : html
  write('sample-report.html', inject(renderHtmlReport(sampleManifest, sampleGraph, {
    blindAuditMd: sampleAudit,
    graphHref: 'sample-dep-graph.html',
    themeScript: '<script src="theme.js"></script>',
    themeBtnHtml: themeButton(),
    homeHref: 'index.html',
    papersHref: 'papers.html',
  })))
  write('sample-dep-graph.html', inject(renderDepGraphHtml(sampleManifest, sampleGraph, {
    reportHref: 'sample-report.html',
    themeScript: '<script src="theme.js"></script>',
    themeBtnHtml: themeButton(),
    homeHref: 'index.html',
    papersHref: 'papers.html',
  })))
  const cmopDir = root + 'scripts/paper-report/cmop11/'
  if (existsSync(cmopDir + 'paper.json')) {
    const cmopManifest = JSON.parse(readFileSync(cmopDir + 'paper.json', 'utf8'))
    const cmopGraph = buildGraph(cmopManifest)
    write('cmop11-report.html', inject(renderHtmlReport(cmopManifest, cmopGraph, {
      graphHref: 'cmop11-dep-graph.html',
      themeScript: '<script src="theme.js"></script>',
      themeBtnHtml: themeButton(),
      homeHref: 'index.html',
      papersHref: 'papers.html',
    })))
    write('cmop11-dep-graph.html', inject(renderDepGraphHtml(cmopManifest, cmopGraph, {
      reportHref: 'cmop11-report.html',
      themeScript: '<script src="theme.js"></script>',
      themeBtnHtml: themeButton(),
      homeHref: 'index.html',
      papersHref: 'papers.html',
    })))
  }
}
write('progress.html', progress(data))
write('start.html', start(data))
write('about.html', about(data))
write('404.html', notFound())
write('robots.txt', `User-agent: *\nAllow: /\n\nSitemap: ${pagesUrl}/sitemap.xml\n`)
write('sitemap.xml', sitemapXml(data))

function injectAnalytics(dir) {
  const tag = analyticsTag()
  if (!tag || !existsSync(dir)) return
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = resolve(dir, entry.name)
    if (entry.isDirectory()) {
      injectAnalytics(full)
    } else if (entry.name.endsWith('.html')) {
      const html = readFileSync(full, 'utf8')
      if (!html.includes('data-goatcounter=') && /<\/body>/i.test(html)) {
        writeFileSync(full, html.replace(/<\/body>/i, `${tag}\n</body>`))
      }
    }
  }
}

if (copyDocs) {
  if (!hasBuiltDocs) throw new Error('doc-gen4 output missing at docbuild/.lake/build/doc/. Run `node docbuild/build.mjs` first.')
  cpSync(docGenOut, dist + 'docs', { recursive: true })
  injectAnalytics(dist + 'docs')
} else if (!hasBuiltDocs) {
  write('docs/index.html', docsFallback())
} else if (!serving) {
  cpSync(docGenOut, dist + 'docs', { recursive: true })
  injectAnalytics(dist + 'docs')
}

if (hasBuiltBlueprintWeb) {
  if (!serving) {
    cpSync(blueprintWebOut, dist + 'blueprint', { recursive: true })
    for (const name of readdirSync(dist + 'blueprint').filter(f => f.endsWith('.html'))) {
      const page = dist + 'blueprint/' + name
      writeFileSync(page, versioned(finishPage(name, readFileSync(page, 'utf8'))))
    }
    const statements = dist + 'blueprint/' + statementsDir
    for (const name of existsSync(statements) ? readdirSync(statements) : []) {
      writeFileSync(statements + name, finishStatements(readFileSync(statements + name, 'utf8')))
    }
    injectAnalytics(dist + 'blueprint')
  }
} else {
  write('blueprint/index.html', blueprintFallback())
}

if (hasBuiltBlueprintPdf && !serving) {
  copyFileSync(blueprintPdfOut, dist + 'blueprint.pdf')
}

// Optionally mount version-pinned community papers from GameTheoryLib/papers at `/papers/<Key>/`.
const papersArchiveDir = process.env.GTL_PAPERS_DIR || (existsSync(root + '.papers-archive/papers') ? root + '.papers-archive/papers' : null)
const ARCHIVE_WEB_FILES = [
  'AUDIT_REPORT.html', 'AUDIT_REPORT.pdf', 'AUDIT_REPORT.tex',
  'dep_graph.html', 'dep_graph.svg', 'dep_graph.dot', 'BLIND_AUDIT.md', 'README.md',
]
let mountedArchiveCount = 0
if (papersArchiveDir && existsSync(papersArchiveDir)) {
  mkdirSync(dist + 'papers', { recursive: true })
  writeFileSync(
    dist + 'papers/index.html',
    '<!doctype html><html lang="en"><head><meta charset="utf-8"><meta http-equiv="refresh" content="0;url=../papers.html"><link rel="canonical" href="https://gametheorylib.org/papers.html"><title>Papers · GameTheoryLib</title></head><body><p>Redirecting to <a href="../papers.html">Formalized papers</a>…</p></body></html>\n'
  )
  for (const key of readdirSync(papersArchiveDir).sort()) {
    const srcDir = resolve(papersArchiveDir, key)
    if (!statSync(srcDir).isDirectory() || !existsSync(resolve(srcDir, 'paper.json'))) continue
    const destDir = resolve(dist, 'papers', key)
    mkdirSync(destDir, { recursive: true })
    for (const file of ARCHIVE_WEB_FILES) {
      const srcFile = resolve(srcDir, file)
      if (existsSync(srcFile)) copyFileSync(srcFile, resolve(destDir, file))
    }
    mountedArchiveCount++
  }
  injectAnalytics(dist + 'papers')
}

console.log(
  `Built site (${data.items.length} declarations, ` +
  `${hasBuiltDocs ? 'with doc-gen4 docs' : 'without local doc-gen4 docs'}, ` +
  `${hasBuiltBlueprintWeb ? 'with web blueprint' : 'without local web blueprint'}, ` +
  `${hasBuiltBlueprintPdf ? 'with blueprint.pdf' : 'without local blueprint.pdf'}) in website/dist/index.html`
)

if (serving) {
  const types = {
    '.js': 'text/javascript; charset=utf-8',
    '.css': 'text/css; charset=utf-8',
    '.svg': 'image/svg+xml',
    '.html': 'text/html; charset=utf-8',
    '.json': 'application/json; charset=utf-8',
    '.bmp': 'application/json; charset=utf-8',
    '.bib': 'text/plain; charset=utf-8',
    '.txt': 'text/plain; charset=utf-8',
    '.xml': 'application/xml; charset=utf-8',
    '.lean': 'text/plain; charset=utf-8',
    '.pdf': 'application/pdf',
    '.png': 'image/png',
    '.ico': 'image/x-icon',
    '.woff2': 'font/woff2',
  }
  const host = '127.0.0.1'
  const open = process.platform === 'win32' && process.argv.includes('--open')
  const docsRoot = resolve(docGenOut)
  const bpWebRoot = resolve(blueprintWebOut)
  const bpPdfFile = resolve(blueprintPdfOut)
  const distRoot = resolve(dist)

  function resolveUnder(baseDir, subPath) {
    let candidate = resolve(baseDir, subPath)
    if ((candidate !== baseDir && !candidate.startsWith(baseDir + sep)) || !existsSync(candidate)) return null
    if (statSync(candidate).isDirectory()) candidate = resolve(candidate, 'index.html')
    return existsSync(candidate) && statSync(candidate).isFile() ? candidate : null
  }

  const server = createServer((req, res) => {
    let raw
    try {
      raw = decodeURIComponent((req.url ?? '/').split('?')[0]).replace(/^\/+/, '')
    } catch {
      return res.writeHead(400).end('Bad request')
    }
    if (!raw || raw.endsWith('/')) raw += 'index.html'
    const safe = normalize(raw).replaceAll('\\', '/')
    if (safe.startsWith('..')) return res.writeHead(403).end('Forbidden')
    // Relative links on doc-gen4 and blueprint pages only resolve below `/docs/` and `/blueprint/`.
    if (safe === 'blueprint' || safe === 'docs') return res.writeHead(302, { Location: `/${safe}/` }).end()
    let filePath = null
    if (hasBuiltDocs && safe.startsWith('docs/')) {
      filePath = resolveUnder(docsRoot, safe.slice(5))
    } else if (hasBuiltBlueprintWeb && safe.startsWith('blueprint/')) {
      filePath = resolveUnder(bpWebRoot, safe.slice(10))
    } else if (hasBuiltBlueprintPdf && safe === 'blueprint.pdf') {
      filePath = bpPdfFile
    } else if (built.has(safe)) {
      filePath = resolve(distRoot, safe)
    } else {
      filePath = resolveUnder(distRoot, safe)
    }
    if (!filePath) return res.writeHead(404).end('Page not found')
    res.writeHead(200, { 'Content-Type': types[extname(filePath)] ?? 'application/octet-stream', 'Cache-Control': 'no-store' })
    const isBlueprintPage = hasBuiltBlueprintWeb && safe.startsWith('blueprint/') && extname(filePath) === '.html'
    if (hasBuiltBlueprintWeb && safe.startsWith('blueprint/' + statementsDir)) return res.end(finishStatements(readFileSync(filePath, 'utf8')))
    res.end(isBlueprintPage ? versioned(finishPage(basename(filePath), readFileSync(filePath, 'utf8'))) : readFileSync(filePath))
  })
  // A second double-click should never open an unrelated service on the default port.
  server.once('error', error => {
    if (open && !process.env.PORT && error.code === 'EADDRINUSE') server.listen(0, host)
    else throw error
  })
  server.once('listening', () => {
    const url = `http://${host}:${server.address().port}/`
    console.log(`Local preview at ${url}  Press Ctrl+C to stop.`)
    if (open) {
      execFile('cmd.exe', ['/d', '/c', 'start', '', url], { windowsHide: true }, error => {
        if (error) console.warn(`Could not open the browser. Open ${url} manually.`)
      })
    }
  })
  server.listen(Number(process.env.PORT ?? 4173), host)
}

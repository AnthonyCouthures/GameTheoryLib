import { execFile } from 'node:child_process'
import { copyFileSync, cpSync, existsSync, mkdirSync, readFileSync, readdirSync, rmSync, statSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { extname, normalize, resolve } from 'node:path'
import { catalog, root, searchIndex } from './lib/catalog.mjs'
import { home } from './lib/home.mjs'
import { dependencies, graphData } from './lib/dependencies.mjs'
import { examples, progress, start } from './lib/guides.mjs'
import { codebox, head, layout, link, repo } from './lib/html.mjs'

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
const pagesUrl = 'https://hassanmunif.github.io/GameTheoryLib'

rmSync(dist, { recursive: true, force: true })
mkdirSync(dist, { recursive: true })
export const built = new Set()
function write(name, content) {
  if (built.has(name)) throw new Error('Duplicate output ' + name)
  built.add(name)
  const outPath = dist + name
  mkdirSync(resolve(outPath, '..'), { recursive: true })
  writeFileSync(outPath, content)
}

function localizeSubpage(html, selfHref) {
  return html
    .replaceAll('href="styles.css"', 'href="../styles.css"')
    .replaceAll('href="mark.svg"', 'href="../mark.svg"')
    .replaceAll('src="mark.svg"', 'src="../mark.svg"')
    .replaceAll('src="search-index.js"', 'src="../search-index.js"')
    .replaceAll('src="site.js"', 'src="../site.js"')
    .replaceAll('href="index.html"', 'href="../index.html"')
    .replaceAll('href="dependencies.html"', 'href="../dependencies.html"')
    .replaceAll('href="examples.html"', 'href="../examples.html"')
    .replaceAll('href="progress.html"', 'href="../progress.html"')
    .replaceAll('href="start.html"', 'href="../start.html"')
    .replaceAll('href="blueprint.pdf"', 'href="../blueprint.pdf"')
    .replaceAll('href="docs/index.html"', selfHref === 'docs' ? 'href="index.html"' : 'href="../docs/index.html"')
    .replaceAll('href="blueprint/index.html"', selfHref === 'blueprint' ? 'href="index.html"' : 'href="../blueprint/index.html"')
}

function docsFallback() {
  const title = 'API documentation'
  const intro = 'The API reference is generated with doc-gen4 from the isolated docbuild/ subproject.'
  return localizeSubpage(layout(data, 'docs', title, intro, `<div class="wrap page">
    ${head(title, intro)}
    <div class="columns"><article>
      <h2>Build docs locally</h2>
      <p>Local <code>doc-gen4</code> output was not found under <code>docbuild/.lake/build/doc/</code>. Run the following command from the repository root to generate the full hyperlinked API documentation locally:</p>
      ${codebox('Terminal', 'node docbuild/build.mjs\nnode website/build.mjs --serve')}
      <p>On GitHub Pages, CI builds and publishes <code>doc-gen4</code> automatically at <code>/docs/</code>.</p>
    </article><aside>
      <h3>Explore meanwhile</h3>
      ${link('../blueprint/index.html', 'Blueprint')}
      ${link('../dependencies.html', 'Dependency graph', 'graph')}
      ${link('../examples.html', 'Worked examples')}
      ${link('../progress.html', 'Verification & progress')}
      ${link(repo, 'GitHub repository', 'north')}
    </aside></div></div>`), 'docs')
}

function blueprintFallback() {
  const title = 'Mathematical blueprint'
  const intro = 'A curated LaTeX monograph and dependency map linking informal statements and textbook proofs to GameTheoryLib declarations.'
  const pdfNote = hasBuiltBlueprintPdf
    ? `<p>The locally compiled monograph PDF is ready right here:</p><p>${link('../blueprint.pdf', 'Open blueprint.pdf')}</p>`
    : `<p>Compile the printable PDF monograph locally with LaTeX (MiKTeX / TeX Live):</p>${codebox('Terminal', 'node blueprint/build.mjs')}`
  return localizeSubpage(layout(data, 'blueprint', title, intro, `<div class="wrap page">
    ${head(title, intro)}
    <div class="columns"><article>
      <h2>Printable PDF monograph</h2>
      ${pdfNote}
      <h2>Interactive web blueprint</h2>
      <p>The HTML web blueprint and interactive status graph (<code>blueprint/web/</code>) are generated with <code>leanblueprint</code> (plasTeX + Graphviz) automatically in GitHub Actions on every push to <code>main</code>, or locally on Linux/macOS/WSL with:</p>
      ${codebox('Terminal', 'node blueprint/build.mjs\nleanblueprint web\nnode website/build.mjs --serve')}
      <p>Every <code>\\lean{...}</code> reference and <code>\\uses{...}</code> label inside <code>blueprint/src/</code> is verified locally by <code>node check.mjs</code> without needing Python or TeX Live.</p>
    </article><aside>
      <h3>Links</h3>
      ${hasBuiltBlueprintPdf ? link('../blueprint.pdf', 'Open blueprint.pdf') : ''}
      ${link(`${pagesUrl}/blueprint/`, 'Hosted web blueprint', 'north')}
      ${link('../docs/index.html', 'API documentation')}
      ${link('../dependencies.html', 'Lean dependency graph', 'graph')}
      ${link(`${repo}/tree/main/blueprint/src`, 'Blueprint LaTeX source', 'north')}
    </aside></div></div>`), 'blueprint')
}

for (const name of readdirSync(assets)) write(name, readFileSync(assets + name))
write('search-index.js', 'const searchIndex = ' + JSON.stringify(searchIndex(data)) + '\n')
write('graph-data.js', 'const graphData = ' + JSON.stringify(graphData(data)) + '\n')
write('index.html', home(data))
write('dependencies.html', dependencies(data))
write('examples.html', examples(data))
write('progress.html', progress(data))
write('start.html', start(data))

if (copyDocs) {
  if (!hasBuiltDocs) throw new Error('doc-gen4 output missing at docbuild/.lake/build/doc/. Run `node docbuild/build.mjs` first.')
  cpSync(docGenOut, dist + 'docs', { recursive: true })
} else if (!hasBuiltDocs) {
  write('docs/index.html', docsFallback())
} else if (!serving) {
  cpSync(docGenOut, dist + 'docs', { recursive: true })
}

if (hasBuiltBlueprintWeb) {
  if (!serving) cpSync(blueprintWebOut, dist + 'blueprint', { recursive: true })
} else {
  write('blueprint/index.html', blueprintFallback())
}

if (hasBuiltBlueprintPdf && !serving) {
  copyFileSync(blueprintPdfOut, dist + 'blueprint.pdf')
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
    if (!candidate.startsWith(baseDir) || !existsSync(candidate)) return null
    if (statSync(candidate).isDirectory()) candidate = resolve(candidate, 'index.html')
    return existsSync(candidate) && statSync(candidate).isFile() ? candidate : null
  }

  const server = createServer((req, res) => {
    let raw = decodeURIComponent((req.url ?? '/').split('?')[0]).replace(/^\/+/, '')
    if (!raw || raw.endsWith('/')) raw += 'index.html'
    const safe = normalize(raw).replaceAll('\\', '/')
    if (safe.startsWith('..')) return res.writeHead(403).end('Forbidden')
    let filePath = null
    if (hasBuiltDocs && (safe === 'docs' || safe.startsWith('docs/'))) {
      filePath = resolveUnder(docsRoot, safe === 'docs' ? 'index.html' : safe.slice(5))
    } else if (hasBuiltBlueprintWeb && (safe === 'blueprint' || safe.startsWith('blueprint/'))) {
      filePath = resolveUnder(bpWebRoot, safe === 'blueprint' ? 'index.html' : safe.slice(10))
    } else if (hasBuiltBlueprintPdf && safe === 'blueprint.pdf') {
      filePath = bpPdfFile
    } else if (built.has(safe)) {
      filePath = resolve(distRoot, safe)
    }
    if (!filePath) return res.writeHead(404).end('Page not found')
    res.writeHead(200, { 'Content-Type': types[extname(filePath)] ?? 'application/octet-stream', 'Cache-Control': 'no-store' })
    res.end(readFileSync(filePath))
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

import { execFile } from 'node:child_process'
import { mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { extname } from 'node:path'
import { catalog, root } from './lib/catalog.mjs'
import { home } from './lib/home.mjs'
import { page, source, modulePage } from './lib/html.mjs'
import { library, moduleInfo, declaration, searchIndex, sourcePage } from './lib/library.mjs'
import { dependencies } from './lib/dependencies.mjs'
import { examples, progress, start } from './lib/guides.mjs'

const data = catalog(process.argv.includes('--refresh'))
const assets = root + 'website/assets/'
const dist = root + 'website/dist/'
rmSync(dist, { recursive: true, force: true })
mkdirSync(dist, { recursive: true })
export const built = new Set()
function write(name, content) {
  if (built.has(name)) throw new Error('Duplicate output ' + name)
  built.add(name)
  writeFileSync(dist + name, content)
}

for (const name of readdirSync(assets)) write(name, readFileSync(assets + name))
write('search-index.js', 'const searchIndex = ' + JSON.stringify(searchIndex(data)) + '\n')
write('index.html', home(data))
write('library.html', library(data))
write('dependencies.html', dependencies(data))
write('examples.html', examples(data))
write('progress.html', progress(data))
write('start.html', start(data))
for (const f of data.files) {
  write(f.name + '.lean', f.source)
  write(modulePage(f), moduleInfo(data, f))
  write(source(f), sourcePage(data, f))
}
write('Audit.lean', data.audit)
write('source-Audit.html', sourcePage(data, {
  name: 'Audit', path: 'Audit.lean', source: data.audit, items: data.theorems.filter(d => d.audited),
}))
for (const d of data.items) write(page(d), declaration(data, d))
console.log(`Built ${data.items.length} declarations in website/dist/index.html`)

if (process.argv.includes('--serve')) {
  const types = { '.js': 'text/javascript', '.css': 'text/css', '.svg': 'image/svg+xml', '.html': 'text/html', '.lean': 'text/plain' }
  const host = '127.0.0.1'
  const open = process.platform === 'win32' && process.argv.includes('--open')
  const server = createServer((req, res) => {
    const file = req.url.slice(1).split('?')[0] || 'index.html'
    if (!built.has(file)) return res.writeHead(404).end('Page not found')
    res.writeHead(200, { 'Content-Type': types[extname(file)] + '; charset=utf-8', 'Cache-Control': 'no-store' })
    res.end(readFileSync(dist + file))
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

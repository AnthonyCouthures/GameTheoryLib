import { readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { descriptions, modules } from './notes.mjs'

export const root = fileURLToPath(new URL('../../', import.meta.url))
const read = file => readFileSync(root + file, 'utf8').replace(/\r\n/g, '\n')
const snapshot = 'website/catalog.json'

function sources(dir) {
  return readdirSync(root + dir, { withFileTypes: true }).flatMap(entry => {
    const file = dir + '/' + entry.name
    if (entry.isDirectory()) return sources(file)
    return entry.name.endsWith('.lean') ? [file] : []
  })
}

// Detect both edits and new files, including changes to the inspector itself.
function fingerprint() {
  const hash = createHash('sha256')
  for (const file of ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'Lean4Games.lean',
    ...sources('Lean4Games').sort(), 'website/Inspect.lean']) {
    hash.update(file + '\0' + read(file) + '\0')
  }
  return hash.digest('hex')
}

function inspect(digest) {
  const options = { cwd: root, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 }
  const output = execFileSync('lake', ['env', 'lean', '-EhasSorry', 'website/Inspect.lean'], options)
  const lines = output.split(/\r?\n/)
  const files = lines.filter(s => s.startsWith('MODULE ')).map(s => JSON.parse(s.slice(7)))
  const payoffs = JSON.parse(lines.find(s => s.startsWith('PAYOFFS ')).slice(8))
  const ids = new Set(files.flatMap(m => m.items.map(d => d.id)))
  for (const m of files) {
    m.imports = [...new Set(m.imports.filter(name => name !== 'Init'))]
    m.items.sort((a, b) => a.line - b.line || a.id.localeCompare(b.id, 'en'))
    for (const d of m.items) {
      // Only draw edges between declarations in the catalog.
      d.uses = d.uses.filter(id => id !== d.id && (ids.has(id) || !id.startsWith('Lean4Games.'))).sort()
      d.axioms.sort()
    }
  }
  files.sort((a, b) => a.name.localeCompare(b.name, 'en'))
  if (digest !== fingerprint()) throw new Error('Sources changed during inspection. Retry the refresh.')
  return { digest, files, payoffs }
}

const serialize = data => JSON.stringify(data, null, 2) + '\n'

// After lake build, verify the entire snapshot without overwriting a contributor's edits.
export function checkCatalog() {
  const actual = inspect(fingerprint())
  if (serialize(actual) !== read(snapshot)) {
    throw new Error('website/catalog.json differs from Lean. Run node website/build.mjs --refresh and review the diff.')
  }
}

export function catalog(rebuild = false) {
  const digest = fingerprint()
  if (rebuild) execFileSync('lake', ['build'], { cwd: root, stdio: 'inherit' })
  const data = rebuild ? inspect(digest) : JSON.parse(read(snapshot))
  if (data.digest !== digest) throw new Error('Lean inputs changed. Run node website/build.mjs --refresh')
  const files = data.files.map(m => {
    const path = m.name.replaceAll('.', '/') + '.lean'
    return { ...m, path, source: read(path), label: m.name.replace(/^Lean4Games\./, ''), ...modules[m.name] }
  })
  for (const path of sources('Lean4Games')) {
    if (!files.some(f => f.path === path)) throw new Error(`Add an import for ${path} to website/Inspect.lean`)
  }
  const items = files.flatMap(file => file.items.map(raw => {
    const d = { ...raw, file, name: raw.id.split('.').at(-1) }
    const [title, summary, explanation] = descriptions[d.id] ?? []
    return { ...d, title: title ?? d.name, summary: summary ?? d.type, explanation }
  }))
  const byId = new Map(items.map(d => [d.id, d]))
  for (const id of Object.keys(descriptions)) {
    if (!byId.has(id)) throw new Error('Outdated description for ' + id)
  }
  const audit = read('Audit.lean')
  const audited = new Set([...audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(m => m[1]))
  for (const d of items) {
    d.dependencies = d.uses.map(id => byId.get(id)).filter(Boolean)
    d.usedBy = []
    d.external = d.uses.filter(id => !byId.has(id))
    d.audited = audited.has(d.id)
    d.unexpected = d.axioms.filter(a => !['propext', 'Quot.sound', 'Classical.choice'].includes(a))
  }
  for (const d of items) for (const dep of d.dependencies) dep.usedBy.push(d)
  const chapters = files.filter(m => m.items.length)
  for (const f of files) f.items = f.items.map(d => byId.get(d.id))
  chapters.sort((a, b) => (a.order ?? 100) - (b.order ?? 100))
  if (rebuild) writeFileSync(root + snapshot, serialize(data))
  const packages = JSON.parse(read('lake-manifest.json')).packages
  return { files, chapters, items, byId, audit, payoffs: data.payoffs,
    theorems: items.filter(d => d.kind === 'Theorem'),
    lean: read('lean-toolchain').trim().split(':v').at(-1),
    econ: packages.find(p => p.name === 'EconCSLib').rev }
}

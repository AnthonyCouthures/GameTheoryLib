import { existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { execFile, execFileSync } from 'node:child_process'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { promisify } from 'node:util'
import { modulePage, page } from './html.mjs'
import { descriptions, modules } from './notes.mjs'

const execFileAsync = promisify(execFile)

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
  for (const file of ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'GameTheoryLib.lean',
    ...sources('GameTheoryLib').sort(), 'website/Inspect.lean',
    // The inspector prints the statements of the results listed here.
    'scripts/paper-report/sample/paper.json', 'scripts/paper-report/cmop11/paper.json']) {
    hash.update(file + '\0' + read(file) + '\0')
  }
  return hash.digest('hex')
}

function firstSentence(paragraph) {
  let inCode = false
  for (let i = 0; i < paragraph.length; i++) {
    const ch = paragraph[i]
    if (ch === '`') {
      inCode = !inCode
    } else if (!inCode && (ch === '.' || ch === '!' || ch === '?')) {
      const next = paragraph[i + 1]
      if (!next || /\s/.test(next)) return paragraph.slice(0, i + 1)
    }
  }
  return paragraph.replace(/:\s*$/, '.')
}

function parseModuleDoc(raw) {
  const text = (raw ?? '').trim()
  if (!text) return {}
  const lines = text.split('\n')
  let title
  if (lines[0].startsWith('#')) {
    title = lines.shift().replace(/^#+\s*/, '').trim()
  }
  const paragraphs = lines.join('\n').trim().split(/\n\s*\n/).map(p => p.replace(/\s+/g, ' ').trim()).filter(Boolean)
  const intro = paragraphs.join(' ')
  const summary = paragraphs[0] ? firstSentence(paragraphs[0]) : undefined
  return { title, summary: summary || undefined, intro: intro || undefined }
}

function parseDeclDoc(raw) {
  const text = (raw ?? '').trim()
  if (!text) return {}
  const paragraphs = text.split(/\n\s*\n/).map(p => p.replace(/\s+/g, ' ').trim()).filter(Boolean)
  const refs = []
  const body = []
  for (const p of paragraphs) {
    if (/^Reference:\s*/.test(p)) refs.push(p.replace(/^Reference:\s*/, ''))
    else body.push(p)
  }
  return {
    summary: body[0],
    reference: refs.length ? refs.join(' ') : undefined,
  }
}

/** Resolve the Lake/Lean environment once so repeated `lean` calls skip `lake env` startup. */
export function resolveLeanEnv() {
  const snippet = 'process.stdout.write(JSON.stringify(process.env))'
  const env = JSON.parse(execFileSync('lake', ['env', process.execPath, '-e', snippet], {
    cwd: root,
    encoding: 'utf8',
    maxBuffer: 16 * 1024 * 1024,
  }))
  const exe = process.platform === 'win32' ? 'lean.exe' : 'lean'
  const candidate = env.LEAN || (env.LEAN_SYSROOT ? join(env.LEAN_SYSROOT, 'bin', exe) : '')
  const bin = candidate && existsSync(candidate) ? candidate : 'lean'
  return { bin, env }
}

function parseInspectOutput(output, digest) {
  const lines = output.split(/\r?\n/)
  const files = lines.filter(s => s.startsWith('MODULE ')).map(s => JSON.parse(s.slice(7)))
  const payoffs = JSON.parse(lines.find(s => s.startsWith('PAYOFFS ')).slice(8))
  const ids = new Set(files.flatMap(m => m.items.map(d => d.id)))
  for (const m of files) {
    m.imports = [...new Set(m.imports.filter(name => name !== 'Init'))]
    m.items.sort((a, b) => a.line - b.line || a.id.localeCompare(b.id, 'en'))
    for (const d of m.items) {
      // Only draw local edges between declarations in the catalog.
      for (const key of ['uses', 'resolvedUses', 'statementUses']) {
        d[key] = [...new Set(d[key].filter(id => id !== d.id && ids.has(id)))].sort()
      }
      // new Set(undefined) would silently turn missing evidence into a checked empty list.
      if (!Array.isArray(d.axioms)) throw new Error('Missing axiom list for ' + d.id)
      d.axioms = [...new Set(d.axioms)].sort()
    }
  }
  files.sort((a, b) => a.name.localeCompare(b.name, 'en'))
  if (digest !== fingerprint()) throw new Error('Sources changed during inspection. Retry the refresh.')
  return { digest, files, payoffs }
}

function inspect(digest, leanEnv) {
  const options = { cwd: root, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 }
  const output = leanEnv
    ? execFileSync(leanEnv.bin, ['-EhasSorry', 'website/Inspect.lean'], { ...options, env: leanEnv.env })
    : execFileSync('lake', ['env', 'lean', '-EhasSorry', 'website/Inspect.lean'], options)
  return parseInspectOutput(output, digest)
}

async function inspectAsync(digest, leanEnv) {
  const options = { cwd: root, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 }
  const { stdout } = leanEnv
    ? await execFileAsync(leanEnv.bin, ['-EhasSorry', 'website/Inspect.lean'], { ...options, env: leanEnv.env })
    : await execFileAsync('lake', ['env', 'lean', '-EhasSorry', 'website/Inspect.lean'], options)
  return parseInspectOutput(stdout, digest)
}

/** Keep catalog.json diff-friendly while compacting leaf arrays onto single lines. */
function serialize(data) {
  const j = JSON.stringify
  const lines = ['{', `  "digest": ${j(data.digest)},`]
  lines.push('  "files": [')
  data.files.forEach((m, mi) => {
    lines.push('    {')
    lines.push(`      "name": ${j(m.name)},`)
    lines.push(`      "doc": ${j(m.doc)},`)
    lines.push(`      "imports": ${j(m.imports)},`)
    if (!m.items.length) {
      lines.push('      "items": []')
    } else {
      lines.push('      "items": [')
      m.items.forEach((d, di) => {
        lines.push('        {')
        lines.push(`          "id": ${j(d.id)},`)
        lines.push(`          "kind": ${j(d.kind)},`)
        lines.push(`          "line": ${d.line},`)
        lines.push(`          "doc": ${j(d.doc)},`)
        if (d.statement) lines.push(`          "statement": ${j(d.statement)},`)
        lines.push(`          "uses": ${j(d.uses)},`)
        lines.push(`          "resolvedUses": ${j(d.resolvedUses)},`)
        lines.push(`          "statementUses": ${j(d.statementUses)},`)
        lines.push(`          "axioms": ${j(d.axioms)}`)
        lines.push(`        }${di + 1 < m.items.length ? ',' : ''}`)
      })
      lines.push('      ]')
    }
    lines.push(`    }${mi + 1 < data.files.length ? ',' : ''}`)
  })
  lines.push('  ],')
  lines.push(`  "payoffs": ${j(data.payoffs)}`)
  lines.push('}')
  return lines.join('\n') + '\n'
}

/** Check whether `website/catalog.json` already matches the current Lean source digest. */
export function hasFreshCatalog() {
  if (!existsSync(root + snapshot)) return false
  try {
    return JSON.parse(read(snapshot)).digest === fingerprint()
  } catch {
    return false
  }
}

// After lake build, refresh the gitignored snapshot if missing, stale, or forced.
export async function refreshCatalogAsync(leanEnv, force = false) {
  if (!force && hasFreshCatalog()) return false
  const actual = await inspectAsync(fingerprint(), leanEnv)
  const next = serialize(actual)
  const prev = existsSync(root + snapshot) ? read(snapshot) : null
  if (next !== prev) {
    writeFileSync(root + snapshot, next)
  }
  return true
}

export function searchIndex({ chapters, items }) {
  return [
    ...chapters.map(m => [m.title ?? m.label, m.name, 'Module', modulePage(m), m.summary]),
    ...items.map(d => [d.title, d.id, d.kind, page(d), d.summary]),
  ]
}

const pillarOrder = {
  NormalForm: 100,
  Dynamic: 200,
  ExtensiveForm: 225,
  Information: 235,
  Repeated: 250,
  MeanField: 260,
  Coalitional: 270,
  Population: 280,
  MathlibExtras: 300,
  Examples: 400,
  Papers: 450,
  Root: 500,
}

export function catalog(rebuild = false) {
  const digest = fingerprint()
  if (rebuild) execFileSync('lake', ['build'], { cwd: root, stdio: 'inherit' })
  if (!rebuild && !existsSync(root + snapshot)) {
    throw new Error('website/catalog.json is missing. Run node check.mjs (or node website/build.mjs --refresh).')
  }
  const data = rebuild ? inspect(digest) : JSON.parse(read(snapshot))
  if (data.digest !== digest) {
    throw new Error('Lean inputs changed. Run node check.mjs (or node website/build.mjs --refresh).')
  }
  const files = data.files.map(m => {
    const path = m.name.replaceAll('.', '/') + '.lean'
    const label = m.name === 'GameTheoryLib' ? 'GameTheoryLib' : m.name.replace(/^GameTheoryLib\./, '')
    const pillar = m.name === 'GameTheoryLib' ? 'Root' : label.split('.')[0]
    const role = !m.items.length ? 'umbrella'
      : pillar === 'Examples' ? 'example' : pillar === 'Papers' ? 'paper' : 'theory'
    const fromDoc = parseModuleDoc(m.doc)
    const override = modules[m.name] ?? {}
    return {
      ...m,
      path,
      source: read(path),
      label,
      pillar,
      role,
      title: override.title ?? fromDoc.title ?? label,
      summary: override.summary ?? fromDoc.summary ?? m.name,
      intro: override.intro ?? fromDoc.intro ?? fromDoc.summary ?? m.name,
      order: override.order ?? ((pillarOrder[pillar] ?? 900) + 50),
    }
  })
  for (const path of sources('GameTheoryLib')) {
    if (!files.some(f => f.path === path)) throw new Error(`Add an import for ${path} to website/Inspect.lean`)
  }
  const items = files.flatMap(file => file.items.map(raw => {
    const d = { ...raw, file, name: raw.id.split('.').at(-1) }
    const fromDoc = parseDeclDoc(raw.doc)
    const [title, summary] = descriptions[d.id] ?? []
    const result = file.role === 'paper' && fromDoc.reference?.split(', ').at(-1).replace(/\.$/, '')
    return {
      ...d,
      title: title ?? (result ? `${file.label.split('.').at(-1)} · ${result}` : d.name),
      summary: summary ?? fromDoc.summary ?? d.id,
      reference: fromDoc.reference,
    }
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
    d.audited = audited.has(d.id)
    d.unexpected = d.axioms.filter(a => !['propext', 'Quot.sound', 'Classical.choice'].includes(a))
  }
  for (const d of items) for (const dep of d.dependencies) dep.usedBy.push(d)
  const chapters = files.filter(m => m.items.length)
  for (const f of files) f.items = f.items.map(d => byId.get(d.id))
  chapters.sort((a, b) =>
    (pillarOrder[a.pillar] ?? 900) - (pillarOrder[b.pillar] ?? 900)
    || a.order - b.order
    || a.name.localeCompare(b.name, 'en')
  )
  // Paper maps stay searchable and auditable without owning a workbench pillar.
  const pillars = [...new Set(chapters.filter(m => m.role !== 'paper').map(m => m.pillar))]
  if (rebuild) writeFileSync(root + snapshot, serialize(data))
  return {
    files, chapters, pillars, items, byId, audit, payoffs: data.payoffs,
    theorems: items.filter(d => d.kind === 'Theorem'),
    lean: read('lean-toolchain').trim().split(':v').at(-1),
  }
}

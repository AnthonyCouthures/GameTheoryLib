import { existsSync, readFileSync, readdirSync, writeFileSync } from 'node:fs'
import { createHash } from 'node:crypto'
import { execFile, execFileSync } from 'node:child_process'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { promisify } from 'node:util'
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
  for (const file of ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', 'Lean4Games.lean',
    ...sources('Lean4Games').sort(), 'website/Inspect.lean']) {
    hash.update(file + '\0' + read(file) + '\0')
  }
  return hash.digest('hex')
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
  const firstSentence = intro.match(/^[^.!?]+[.!?]/)?.[0] ?? intro
  return { title, summary: firstSentence || undefined, intro: intro || undefined }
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
    explanation: body.length > 1 ? body.slice(1).join(' ') : undefined,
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
  const allExternals = new Map()
  for (const m of files) {
    m.imports = [...new Set(m.imports.filter(name => name !== 'Init'))]
    m.items.sort((a, b) => a.line - b.line || a.id.localeCompare(b.id, 'en'))
    for (const d of m.items) {
      // Only draw local edges between declarations in the catalog.
      d.uses = [...new Set(d.uses.filter(id => id !== d.id && ids.has(id)))].sort()
      const extMap = new Map()
      for (const [id, mod] of d.external ?? []) {
        if (!mod.startsWith('Mathlib.Tactic.') && !extMap.has(id)) {
          extMap.set(id, mod)
          if (!allExternals.has(id)) allExternals.set(id, mod)
        }
      }
      d.external = [...extMap.keys()].sort((a, b) => a.localeCompare(b, 'en'))
      d.axioms = [...new Set(d.axioms)].sort()
    }
  }
  const externals = [...allExternals.entries()].sort((a, b) => a[0].localeCompare(b[0], 'en'))
  const extIndex = new Map(externals.map(([id], i) => [id, i]))
  for (const m of files) {
    for (const d of m.items) {
      d.external = d.external.map(id => extIndex.get(id))
    }
  }
  files.sort((a, b) => a.name.localeCompare(b.name, 'en'))
  if (digest !== fingerprint()) throw new Error('Sources changed during inspection. Retry the refresh.')
  return { digest, externals, files, payoffs }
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
  lines.push('  "externals": [')
  data.externals.forEach((entry, i) => {
    lines.push(`    ${j(entry)}${i + 1 < data.externals.length ? ',' : ''}`)
  })
  lines.push('  ],')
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
        lines.push(`          "end": ${d.end},`)
        lines.push(`          "type": ${j(d.type)},`)
        lines.push(`          "doc": ${j(d.doc)},`)
        lines.push(`          "uses": ${j(d.uses)},`)
        lines.push(`          "external": ${j(d.external)},`)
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

// After lake build, verify the entire snapshot without overwriting a contributor's edits.
export function checkCatalog(leanEnv) {
  const actual = inspect(fingerprint(), leanEnv)
  if (serialize(actual) !== read(snapshot)) {
    throw new Error('website/catalog.json differs from Lean. Run node website/build.mjs --refresh and review the diff.')
  }
}

export async function checkCatalogAsync(leanEnv) {
  const actual = await inspectAsync(fingerprint(), leanEnv)
  if (serialize(actual) !== read(snapshot)) {
    throw new Error('website/catalog.json differs from Lean. Run node website/build.mjs --refresh and review the diff.')
  }
}

const pillarOrder = {
  Core: 100,
  ZeroSum: 200,
  Dynamics: 300,
  Information: 400,
  Dynamic: 500,
  MathlibExtras: 600,
  Examples: 700,
  Root: 800,
}

export function catalog(rebuild = false) {
  const digest = fingerprint()
  if (rebuild) execFileSync('lake', ['build'], { cwd: root, stdio: 'inherit' })
  const data = rebuild ? inspect(digest) : JSON.parse(read(snapshot))
  if (data.digest !== digest) throw new Error('Lean inputs changed. Run node website/build.mjs --refresh')
  const extTable = data.externals ?? []
  const files = data.files.map(m => {
    const path = m.name.replaceAll('.', '/') + '.lean'
    const label = m.name === 'Lean4Games' ? 'Lean4Games' : m.name.replace(/^Lean4Games\./, '')
    const pillar = m.name === 'Lean4Games' ? 'Root' : label.split('.')[0]
    const fromDoc = parseModuleDoc(m.doc)
    const override = modules[m.name] ?? {}
    return {
      ...m,
      path,
      source: read(path),
      label,
      pillar,
      title: override.title ?? fromDoc.title ?? label,
      summary: override.summary ?? fromDoc.summary ?? m.name,
      intro: override.intro ?? fromDoc.intro ?? fromDoc.summary ?? m.name,
      order: override.order ?? ((pillarOrder[pillar] ?? 900) + 50),
    }
  })
  for (const path of sources('Lean4Games')) {
    if (!files.some(f => f.path === path)) throw new Error(`Add an import for ${path} to website/Inspect.lean`)
  }
  const items = files.flatMap(file => file.items.map(raw => {
    const d = { ...raw, file, name: raw.id.split('.').at(-1) }
    const fromDoc = parseDeclDoc(raw.doc)
    const [title, summary, explanation] = descriptions[d.id] ?? []
    const external = (raw.external ?? []).map(entry => typeof entry === 'number' ? extTable[entry] : entry).filter(Boolean)
    return {
      ...d,
      external,
      title: title ?? d.name,
      summary: summary ?? fromDoc.summary ?? d.type,
      explanation: explanation ?? fromDoc.explanation,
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
    d.external = d.external ?? []
    d.audited = audited.has(d.id)
    d.unexpected = d.axioms.filter(a => !['propext', 'Quot.sound', 'Classical.choice'].includes(a))
  }
  for (const d of items) for (const dep of d.dependencies) dep.usedBy.push(d)
  const chapters = files.filter(m => m.items.length)
  for (const f of files) f.items = f.items.map(d => byId.get(d.id))
  chapters.sort((a, b) => a.order - b.order || a.name.localeCompare(b.name, 'en'))
  const pillars = [...new Set(chapters.map(m => m.pillar))]
  if (rebuild) writeFileSync(root + snapshot, serialize(data))
  return {
    files, chapters, pillars, items, byId, audit, payoffs: data.payoffs,
    theorems: items.filter(d => d.kind === 'Theorem'),
    lean: read('lean-toolchain').trim().split(':v').at(-1),
  }
}

import { spawn, spawnSync } from 'node:child_process'
import { existsSync, readFileSync, readdirSync } from 'node:fs'
import { availableParallelism } from 'node:os'
import { parseArgs } from 'node:util'
import { stripTexComments } from './website/lib/blueprint-uses.mjs'
import { hasFreshCatalog, refreshCatalogAsync, resolveLeanEnv, root } from './website/lib/catalog.mjs'

const { values } = parseArgs({
  options: {
    cache: { type: 'boolean' },
    jobs: { type: 'string' },
    refresh: { type: 'boolean' },
    site: { type: 'boolean' },
  },
})

if (values.site && (values.cache || values.refresh)) {
  throw new Error('Cannot combine --site with --cache or --refresh.')
}

const defaultJobs = Math.min(4, Math.max(1, availableParallelism()))
const jobs = values.jobs ? Number.parseInt(values.jobs, 10) : defaultJobs
if (!Number.isInteger(jobs) || jobs < 1) {
  throw new Error(`Invalid --jobs value: ${values.jobs}`)
}

function run(program, ...args) {
  console.log('\n>', program, ...args)
  const { error, status } = spawnSync(program, args, { cwd: root, stdio: 'inherit' })
  if (error) throw error
  if (status !== 0) process.exit(status ?? 1)
}

function walkLean(dir) {
  return readdirSync(root + dir, { withFileTypes: true }).flatMap(entry => {
    const file = dir + '/' + entry.name
    if (entry.isDirectory()) return walkLean(file)
    return entry.name.endsWith('.lean') ? [file] : []
  })
}

function walkDirs(dir) {
  const dirs = []
  for (const entry of readdirSync(root + dir, { withFileTypes: true })) {
    if (!entry.isDirectory()) continue
    const sub = dir + '/' + entry.name
    dirs.push(sub, ...walkDirs(sub))
  }
  return dirs.sort()
}

/**
 * Strip Lean line comments (`-- ...`) and arbitrarily nested block comments /
 * docstrings (`/- ... /- ... -/ ... -/`), preserving newlines and string literals.
 */
function stripLeanComments(text) {
  let out = ''
  let depth = 0
  let inString = false
  for (let i = 0; i < text.length; ) {
    const ch = text[i]
    const next = text[i + 1]
    if (depth > 0) {
      if (ch === '/' && next === '-') {
        depth++
        i += 2
      } else if (ch === '-' && next === '/') {
        depth--
        i += 2
      } else {
        if (ch === '\n') out += '\n'
        i++
      }
      continue
    }
    if (inString) {
      if (ch === '\\' && i + 1 < text.length) {
        out += ch + next
        i += 2
      } else {
        if (ch === '"') inString = false
        out += ch
        i++
      }
      continue
    }
    if (ch === '"') {
      inString = true
      out += ch
      i++
    } else if (ch === '/' && next === '-') {
      depth = 1
      i += 2
    } else if (ch === '-' && next === '-') {
      while (i < text.length && text[i] !== '\n') i++
    } else {
      out += ch
      i++
    }
  }
  return out
}

/** Collect every direct `Mathlib.*` import across the package, tests, audit and inspector. */
function collectMathlibImports() {
  const files = [
    'GameTheoryLib.lean',
    ...walkLean('GameTheoryLib'),
    'Audit.lean',
    ...walkLean('tests'),
    'website/Inspect.lean',
  ]
  const mods = new Set()
  for (const file of files) {
    const text = stripLeanComments(readNormalized(file))
    for (const [, mod] of text.matchAll(/^\s*(?:public\s+)?import\s+(Mathlib(?:\.[A-Za-z0-9_']+)+)/gm)) {
      mods.add(mod)
    }
  }
  return [...mods].sort()
}

function readNormalized(file) {
  return readFileSync(root + file, 'utf8').replace(/\r\n/g, '\n')
}

function moduleName(file) {
  return file.replace(/\.lean$/, '').replaceAll('/', '.')
}

function extractModuleDoc(text) {
  const m = text.match(/\/-!([\s\S]*?)-\//)
  return m ? m[1].trim() : null
}

function checkExactSet(errors, file, actual, expected) {
  for (const mod of [...expected].sort()) {
    if (!actual.has(mod)) {
      errors.push(`${file}: missing \`public import ${mod}\``)
    }
  }
  for (const mod of [...actual].sort()) {
    if (!expected.has(mod)) {
      errors.push(`${file}: unexpected \`public import ${mod}\``)
    }
  }
}

const referenceRoles = new Set([
  'Primary spine (textbook)', 'Specialist textbook', 'Background textbook', 'Survey chapter',
  'Source paper', 'Supporting paper', 'Source preprint', 'Preprint companion',
  'Historical', 'Example source', 'Related Lean work',
])

// Keep short register keys and BibTeX keys independent. Ignore TeX grouping,
// spacing, punctuation and case when comparing the titles in the two sources.
function titleKey(title) {
  return title.toLowerCase().replaceAll('∞', 'infty').replace(/[^\p{L}\d]/gu, '')
}

function collectReferences(text, file, citations) {
  // Only italic titles in a Reference paragraph count, including secondary
  // citations. Inline Lean can contain multiplication signs.
  for (const match of text.matchAll(/^[ \t]*(?:\/--\s*)?Reference:\s+([\s\S]*?)(?=-\/|\n\s*\n)/gm)) {
    const paragraph = match[1].replace(/`[^`]*`/g, '')
    for (const [, title] of paragraph.matchAll(/\*([^*]+)\*/g)) {
      const key = titleKey(title)
      if (!citations.has(key)) {
        const line = text.slice(0, match.index).split('\n').length
        citations.set(key, { location: `${file}:${line}`, title: title.replace(/\s+/g, ' ') })
      }
    }
  }
}

/** Mechanical conventions from ARCHITECTURE.md, CONTRIBUTING.md, and AGENTS.md. */
function checkConventions() {
  const errors = []
  const citations = new Map()
  const leanFiles = ['GameTheoryLib.lean', ...walkLean('GameTheoryLib').sort()]
  const subdirs = walkDirs('GameTheoryLib')

  // Every subdirectory D under GameTheoryLib/ must have a sibling umbrella D.lean.
  const umbrellaFiles = new Set(['GameTheoryLib.lean'])
  const expectedUmbrellaImports = new Map()

  for (const dir of subdirs) {
    const umbrella = dir + '.lean'
    umbrellaFiles.add(umbrella)
    if (!existsSync(root + umbrella)) {
      errors.push(`${umbrella}: missing directory umbrella for \`${dir}/\``)
      continue
    }
    const expected = new Set()
    for (const entry of readdirSync(root + dir, { withFileTypes: true })) {
      if (entry.isDirectory()) {
        expected.add(moduleName(dir + '/' + entry.name + '.lean'))
      } else if (entry.name.endsWith('.lean')) {
        expected.add(moduleName(dir + '/' + entry.name))
      }
    }
    expectedUmbrellaImports.set(umbrella, expected)
  }

  // Root exports theory only. Papers can use example leaves, never the reverse.
  const optIn = new Set(['Examples', 'Papers'])
  const expectedRoot = new Set()
  for (const entry of readdirSync(root + 'GameTheoryLib', { withFileTypes: true })) {
    const name = entry.name.replace(/\.lean$/, '')
    if (optIn.has(name)) continue
    if (entry.isDirectory() || entry.name.endsWith('.lean')) expectedRoot.add('GameTheoryLib.' + name)
  }
  expectedUmbrellaImports.set('GameTheoryLib.lean', expectedRoot)

  const umbrellaModules = new Set([...umbrellaFiles].map(moduleName))
  const declStart = /^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive)\b/

  for (const file of leanFiles) {
    const text = readNormalized(file)
    collectReferences(text, file, citations)
    const stripped = stripLeanComments(text)
    const strippedLines = stripped.split('\n')
    const codeLines = strippedLines
      .map((line, idx) => ({ line: line.trim(), num: idx + 1 }))
      .filter(entry => entry.line.length > 0)

    if (codeLines[0]?.line !== 'module') {
      errors.push(`${file}:1: expected Lean 4 \`module\` header`)
    }

    const modDoc = extractModuleDoc(text)
    if (!modDoc) {
      errors.push(`${file}: missing module docstring (\`/-! ... -/\`)`)
    }

    if (umbrellaFiles.has(file)) {
      if (modDoc) {
        const docLines = modDoc.split('\n')
        const hasHeading = docLines[0]?.trim().startsWith('#')
        const body = docLines.slice(1).join('\n').trim()
        if (!hasHeading || !body) {
          errors.push(`${file}: umbrella docstring must include a \`# Title\` heading and summary paragraph`)
        }
      }
      const actualImports = new Set()
      for (const { line, num } of codeLines.slice(1)) {
        const m = line.match(/^public\s+import\s+([A-Za-z0-9_.']+)$/)
        if (!m) {
          errors.push(`${file}:${num}: umbrella files may contain only \`module\`, \`public import\`, and a module docstring (found \`${line}\`)`)
          continue
        }
        actualImports.add(m[1])
      }
      const expected = expectedUmbrellaImports.get(file)
      if (expected) checkExactSet(errors, file, actualImports, expected)
      continue
    }

    // Leaf module checks (including Examples/*).
    if (!/^(?:@\[expose\]\s+)?public\s+section\b/m.test(stripped)) {
      errors.push(`${file}: missing \`public section\` or \`@[expose] public section\``)
    }

    for (const { line, num } of codeLines) {
      const m = line.match(/^(?:public\s+)?import\s+([A-Za-z0-9_.']+)$/)
      if (m && umbrellaModules.has(m[1])) {
        errors.push(`${file}:${num}: leaf module must not import umbrella barrel \`${m[1]}\``)
      }
      if (m?.[1].startsWith('GameTheoryLib.')) {
        const owner = file.split('/')[1]
        const target = m[1].split('.')[1]
        if (optIn.has(target) && owner !== target && owner !== 'Papers') {
          errors.push(`${file}:${num}: cannot import ${m[1]} from ${owner}`)
        }
      }
    }

    // Check public declaration signatures for explicit `@` plumbing.
    let inSig = false
    let sigStartLine = 0
    for (let i = 0; i < strippedLines.length; i++) {
      const line = strippedLines[i]
      if (!inSig) {
        if (/^\s*private\b/.test(line)) continue
        const m = line.trim().match(declStart)
        if (!m) continue
        inSig = true
        sigStartLine = i + 1
      }
      const cutIdx = line.search(/:=|\bwhere\b/)
      const sigPart = cutIdx >= 0 ? line.slice(0, cutIdx) : line
      const withoutAttrs = sigPart.replace(/@\[[^\]]*\]/g, '')
      if (/(?<![A-Za-z0-9_])@[A-Za-z_]/.test(withoutAttrs)) {
        errors.push(`${file}:${i + 1}: explicit \`@\` plumbing in public signature (started at line ${sigStartLine})`)
      }
      if (cutIdx >= 0) inSig = false
    }
  }

  const tests = walkLean('tests')
  for (const name of optIn) {
    if (!tests.includes(`tests/${name}Consumer.lean`)) errors.push(`Missing tests/${name}Consumer.lean`)
  }
  for (const file of tests) {
    const code = stripLeanComments(readNormalized(file))
    const imports = [...code.matchAll(/^\s*(?:public\s+)?import\s+([\w.']+)/gm)].map(m => m[1])
    for (const name of optIn) {
      const suite = `tests/${name}Consumer.lean`
      const suiteDir = `tests/${name}/`
      const umbrella = `GameTheoryLib.${name}`
      const importsOptIn = imports.some(m => m === umbrella || m.startsWith(umbrella + '.'))
      if (file === suite && !imports.includes(umbrella)) {
        errors.push(`${file}: test the public import ${umbrella}`)
      } else if (file.startsWith(suiteDir)) {
        if (!importsOptIn) errors.push(`${file}: import ${umbrella} or a submodule under ${umbrella}.*`)
      } else if (file !== suite && importsOptIn) {
        errors.push(`${file}: put ${umbrella} checks in ${suite} or ${suiteDir}`)
      }
    }
  }

  checkReferences(errors, citations)

  const seenAxioms = new Set()
  for (const [idx, line] of readNormalized('Audit.lean').split('\n').entries()) {
    const m = line.match(/^#print axioms\s+(\S+)/)
    if (!m) continue
    if (seenAxioms.has(m[1])) {
      errors.push(`Audit.lean:${idx + 1}: duplicate \`#print axioms ${m[1]}\``)
    } else {
      seenAxioms.add(m[1])
    }
  }

  if (errors.length) {
    console.error('\nConvention check failed:')
    for (const err of errors) console.error('  ' + err)
    process.exit(1)
  }
}

function checkReferences(errors, citations) {
  const cmpKey = (a, b) => {
    const la = a.toLowerCase()
    const lb = b.toLowerCase()
    return la < lb ? -1 : la > lb ? 1 : a < b ? -1 : a > b ? 1 : 0
  }

  const bib = readNormalized('blueprint/src/references.bib')
  const entries = [...bib.matchAll(/^@\w+\{([^,\s]+)\s*,/gm)]
  const bibKeys = entries.map(m => m[1])
  for (let i = 1; i < bibKeys.length; i++) {
    const order = cmpKey(bibKeys[i - 1], bibKeys[i])
    if (order === 0) errors.push(`blueprint/src/references.bib: duplicate citation key \`${bibKeys[i]}\``)
    else if (order > 0) errors.push(`blueprint/src/references.bib: keep citation keys sorted alphabetically (\`${bibKeys[i - 1]}\` before \`${bibKeys[i]}\`)`)
  }

  const register = new Map()
  const refLines = readNormalized('REFERENCES.md').split('\n')
  for (let i = 0; i < refLines.length; i++) {
    if (refLines[i].startsWith('| Key |') && refLines[i + 1]?.startsWith('|---')) {
      let prev = null
      for (i += 2; i < refLines.length && refLines[i].startsWith('|'); i++) {
        const [, label, role, rawSource] = refLines[i].split('|').map(cell => cell.trim())
        const key = label.match(/^`\[([^\]]+)\]`$/)?.[1]
        // A link may contain dates unrelated to the publication year.
        const source = rawSource?.replace(/\[([^\]]+)\]\(\S+?\)(?=[*"\s.,]|$)/g, '$1')
        const title = source?.split('*')[1]
        const loc = `REFERENCES.md:${i + 1}`
        if (!key || !title) {
          errors.push(`${loc}: expected a citation key, role and italicized source title`)
          continue
        }
        if (!referenceRoles.has(role)) errors.push(`${loc}: unknown source role "${role}" (see Choosing a role)`)
        if (register.has(key)) errors.push(`${loc}: duplicate citation key [${key}]`)
        register.set(key, { title: titleKey(title), source })
        if (prev !== null && cmpKey(prev, key) > 0) {
          errors.push(`${loc}: keep table sorted alphabetically ([${prev}] before [${key}])`)
        }
        prev = key
      }
    }
  }

  // Match the full title and year before allowing Lean to omit a subtitle or volume.
  const registeredTitles = new Set()
  const rows = [...register.values()]
  for (const [i, entry] of entries.entries()) {
    const key = entry[1]
    const fields = bib.slice(entry.index, entries[i + 1]?.index)
    const title = fields.match(/^\s*title\s*=\s*\{(.+)\}/m)?.[1] ?? ''
    const year = fields.match(/^\s*year\s*=\s*\{(\d{4})\}/m)?.[1]
    const full = titleKey(title)
    if (!year || !rows.some(r => r.title === full && r.source.includes(year))) {
      errors.push(`blueprint/src/references.bib: match the title and year of ${key} in REFERENCES.md`)
      continue
    }
    registeredTitles.add(full)
    const short = titleKey(title.split(/: |, Vol\./)[0])
    if (!rows.some(r => r.title === short)) registeredTitles.add(short)
  }
  for (const [key, { location, title }] of citations) {
    if (!registeredTitles.has(key)) {
      errors.push(`${location}: register "${title}" in REFERENCES.md and blueprint/src/references.bib`)
    }
  }

  for (const name of readdirSync(root + 'blueprint/src/chapters').filter(f => f.endsWith('.tex'))) {
    const file = 'blueprint/src/chapters/' + name
    for (const [, keys] of stripTexComments(readNormalized(file)).matchAll(/\\cite(?:\[[^\]]*\])?\{([^}]+)\}/g)) {
      for (const key of keys.split(',').map(s => s.trim())) {
        if (!bibKeys.includes(key)) errors.push(`${file}: unknown BibTeX key ${key}`)
      }
    }
  }
}

if (values.site) {
  console.log('\nChecking GameTheoryLib module and style conventions')
  checkConventions()
  run(process.execPath, '--test', 'website/test.mjs')
  process.exit(0)
}

if (values.cache) {
  const mathlibImports = collectMathlibImports()
  if (mathlibImports.length) {
    run('lake', 'exe', 'cache', 'get', ...mathlibImports)
  }
}

console.log('\nChecking GameTheoryLib module and style conventions')
checkConventions()
run('lake', 'build', '--wfail', 'GameTheoryLib', 'tests')
const leanEnv = resolveLeanEnv()

function runLeanAsync(...args) {
  return new Promise((resolve, reject) => {
    const child = spawn(leanEnv.bin, args, { cwd: root, env: leanEnv.env, stdio: ['ignore', 'pipe', 'pipe'] })
    let stdout = ''
    let stderr = ''
    child.stdout.on('data', chunk => { stdout += chunk })
    child.stderr.on('data', chunk => { stderr += chunk })
    child.on('error', reject)
    child.on('close', status => resolve({ status: status ?? 1, stdout, stderr }))
  })
}

async function runPool(tasks, concurrency) {
  const results = new Array(tasks.length)
  let next = 0
  async function worker() {
    while (next < tasks.length) {
      const i = next++
      results[i] = await tasks[i]()
    }
  }
  await Promise.all(Array.from({ length: Math.min(concurrency, tasks.length) }, worker))
  return results
}

const leanChecks = [
  { label: 'lean -EhasSorry Audit.lean', run: () => runLeanAsync('-EhasSorry', 'Audit.lean') },
]
if (values.refresh || !hasFreshCatalog()) {
  leanChecks.push({
    label: 'Generating website/catalog.json from the compiled library',
    run: async () => {
      try {
        await refreshCatalogAsync(leanEnv, true)
        return { status: 0, stdout: '', stderr: '' }
      } catch (err) {
        return { status: 1, stdout: '', stderr: (err?.message ?? String(err)) + '\n' }
      }
    },
  })
} else {
  console.log('\nSkipping website/Inspect.lean (website/catalog.json matches current sources; pass --refresh to regenerate)')
}

const checkLabel = leanChecks.length === 1
  ? '1 Lean verification check'
  : `${leanChecks.length} Lean verification checks (up to ${jobs} in parallel)`
console.log(`\nRunning ${checkLabel}`)
const checkResults = await runPool(leanChecks.map(t => t.run), jobs)
let failed = false
for (let i = 0; i < leanChecks.length; i++) {
  console.log('\n>', leanChecks[i].label)
  if (checkResults[i].stdout) process.stdout.write(checkResults[i].stdout)
  if (checkResults[i].stderr) process.stdout.write(checkResults[i].stderr)
  if (checkResults[i].status !== 0) failed = true
}
if (failed) process.exit(1)

run(process.execPath, '--test', 'website/test.mjs')

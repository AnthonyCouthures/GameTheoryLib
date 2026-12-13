import { spawn, spawnSync } from 'node:child_process'
import { readFileSync, readdirSync } from 'node:fs'
import { availableParallelism } from 'node:os'
import { parseArgs } from 'node:util'
import { checkCatalogAsync, resolveLeanEnv, root } from './website/lib/catalog.mjs'

const { values } = parseArgs({
  options: {
    cache: { type: 'boolean' },
    jobs: { type: 'string' },
  },
})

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

/** Collect every direct `Mathlib.*` import across the package, tests, audit and inspector. */
function collectMathlibImports() {
  const files = [
    'Lean4Games.lean',
    ...walkLean('Lean4Games'),
    'Audit.lean',
    ...walkLean('tests'),
    'website/Inspect.lean',
  ]
  const mods = new Set()
  for (const file of files) {
    const text = readFileSync(root + file, 'utf8')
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

function publicImports(file) {
  const mods = new Set()
  for (const [, mod] of readNormalized(file).matchAll(/^\s*public\s+import\s+([A-Za-z0-9_.']+)/gm)) {
    mods.add(mod)
  }
  return mods
}

/** Mechanical conventions from CONTRIBUTING.md and AGENTS.md. */
function checkConventions() {
  const errors = []
  const leanFiles = ['Lean4Games.lean', ...walkLean('Lean4Games').sort()]
  const theoryFiles = walkLean('Lean4Games').sort()
    .filter(f => f !== 'Lean4Games/Examples.lean' && !f.startsWith('Lean4Games/Examples/'))
  const exampleFiles = walkLean('Lean4Games/Examples').sort()

  const rootImports = publicImports('Lean4Games.lean')
  const exampleImports = publicImports('Lean4Games/Examples.lean')

  for (const mod of rootImports) {
    if (mod === 'Lean4Games.Examples' || mod.startsWith('Lean4Games.Examples.')) {
      errors.push(`Lean4Games.lean: must not import example module ${mod}`)
    }
  }
  for (const file of theoryFiles) {
    const mod = moduleName(file)
    if (!rootImports.has(mod)) {
      errors.push(`Lean4Games.lean: missing \`public import ${mod}\``)
    }
  }
  for (const file of exampleFiles) {
    const mod = moduleName(file)
    if (!exampleImports.has(mod)) {
      errors.push(`Lean4Games/Examples.lean: missing \`public import ${mod}\``)
    }
  }

  const barrels = new Set(['Lean4Games.lean', 'Lean4Games/Examples.lean'])
  const declStart = /^(?:@\[[^\]]*\]\s*)*(?:(?:protected|noncomputable|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|class|inductive)\b/

  for (const file of leanFiles) {
    const text = readNormalized(file)
    const lines = text.split('\n')
    const firstCodeLine = lines.find(l => l.trim().length > 0 && !l.trim().startsWith('--'))
    if (firstCodeLine?.trim() !== 'module') {
      errors.push(`${file}:1: expected Lean 4 \`module\` header`)
    }
    if (!barrels.has(file)) {
      if (!text.includes('/-!')) {
        errors.push(`${file}: missing module docstring (\`/-! ... -/\`)`)
      }
      if (!/^@\[expose\]\s+public\s+section\b/m.test(text)) {
        errors.push(`${file}: missing \`@[expose] public section\``)
      }
    }

    // Check public declaration signatures for explicit `@` plumbing.
    let inSig = false
    let sigStartLine = 0
    for (let i = 0; i < lines.length; i++) {
      const stripped = lines[i].replace(/--.*$/, '')
      if (!inSig) {
        if (/^\s*private\b/.test(stripped)) continue
        const m = stripped.trim().match(declStart)
        if (!m) continue
        inSig = true
        sigStartLine = i + 1
      }
      const cutIdx = stripped.search(/:=|\bwhere\b/)
      const sigPart = cutIdx >= 0 ? stripped.slice(0, cutIdx) : stripped
      const withoutAttrs = sigPart.replace(/@\[[^\]]*\]/g, '')
      if (/(?<![A-Za-z0-9_])@[A-Za-z_]/.test(withoutAttrs)) {
        errors.push(`${file}:${i + 1}: explicit \`@\` plumbing in public signature (started at line ${sigStartLine})`)
      }
      if (cutIdx >= 0) inSig = false
    }
  }

  for (const file of walkLean('tests').sort()) {
    if (file === 'tests/ExamplesConsumer.lean') continue
    if (/^\s*import\s+Lean4Games\.Examples\b/m.test(readNormalized(file))) {
      errors.push(`${file}: must not import \`Lean4Games.Examples\` (put example checks in tests/ExamplesConsumer.lean)`)
    }
  }

  if (errors.length) {
    console.error('\nConvention check failed:')
    for (const err of errors) console.error('  ' + err)
    process.exit(1)
  }
}

if (values.cache) {
  const mathlibImports = collectMathlibImports()
  if (mathlibImports.length) {
    run('lake', 'exe', 'cache', 'get', ...mathlibImports)
  }
}

console.log('\nChecking Lean4Games module and style conventions')
checkConventions()
run('lake', 'build', '--wfail')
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
  ...walkLean('tests').sort().map(file => ({
    label: `lean -EhasSorry ${file}`,
    run: () => runLeanAsync('-EhasSorry', file),
  })),
  {
    label: 'Checking website/catalog.json against the compiled library',
    run: async () => {
      try {
        await checkCatalogAsync(leanEnv)
        return { status: 0, stdout: '', stderr: '' }
      } catch (err) {
        return { status: 1, stdout: '', stderr: (err?.message ?? String(err)) + '\n' }
      }
    },
  },
]

console.log(`\nRunning ${leanChecks.length} Lean verification checks (up to ${jobs} in parallel)`)
const checkResults = await runPool(leanChecks.map(t => t.run), jobs)
let failed = false
for (let i = 0; i < leanChecks.length; i++) {
  console.log('\n>', leanChecks[i].label)
  if (checkResults[i].stdout) process.stdout.write(checkResults[i].stdout)
  if (checkResults[i].stderr) process.stderr.write(checkResults[i].stderr)
  if (checkResults[i].status !== 0) failed = true
}
if (failed) process.exit(1)

run(process.execPath, '--test', 'website/test.mjs')

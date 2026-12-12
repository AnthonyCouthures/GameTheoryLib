import { spawnSync } from 'node:child_process'
import { readFileSync, readdirSync } from 'node:fs'
import { parseArgs } from 'node:util'
import { checkCatalog, root } from './website/lib/catalog.mjs'

const { values } = parseArgs({ options: { cache: { type: 'boolean' } } })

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

  if (/^\s*import\s+Lean4Games\.Examples\b/m.test(readNormalized('tests/Consumer.lean'))) {
    errors.push('tests/Consumer.lean: must import only `Lean4Games` (put example checks in tests/ExamplesConsumer.lean)')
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
run('lake', 'env', 'lean', '-EhasSorry', 'Audit.lean')
for (const file of walkLean('tests').sort()) {
  run('lake', 'env', 'lean', '-EhasSorry', file)
}
console.log('\nChecking website/catalog.json against the compiled library')
checkCatalog()
run(process.execPath, '--test', 'website/test.mjs')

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

if (values.cache) {
  const mathlibImports = collectMathlibImports()
  if (mathlibImports.length) {
    run('lake', 'exe', 'cache', 'get', ...mathlibImports)
  }
}

run('lake', 'build')
run('lake', 'env', 'lean', '-EhasSorry', 'Audit.lean')
run('lake', 'env', 'lean', '-EhasSorry', 'tests/Consumer.lean')
console.log('\nChecking website/catalog.json against the compiled library')
checkCatalog()
run(process.execPath, '--test', 'website/test.mjs')

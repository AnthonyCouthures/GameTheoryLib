import { spawnSync } from 'node:child_process'
import { parseArgs } from 'node:util'
import { checkCatalog, root } from './website/lib/catalog.mjs'

const { values } = parseArgs({ options: { cache: { type: 'boolean' } } })

function run(program, ...args) {
  console.log('\n>', program, ...args)
  const { error, status } = spawnSync(program, args, { cwd: root, stdio: 'inherit' })
  if (error) throw error
  if (status !== 0) process.exit(status ?? 1)
}

if (values.cache) {
  run('lake', 'exe', 'cache', 'get', 'Mathlib.Logic.Function.Basic',
    'Mathlib.Order.Defs.LinearOrder', 'Mathlib.Data.Finset.Max',
    'Mathlib.Data.Fintype.Basic', 'Mathlib.Data.Finset.Insert')
}

run('lake', 'build')
run('lake', 'env', 'lean', '-EhasSorry', 'Audit.lean')
run('lake', 'env', 'lean', '-EhasSorry', 'tests/Consumer.lean')
console.log('\nChecking website/catalog.json against the compiled library')
checkCatalog()
run(process.execPath, '--test', 'website/test.mjs')

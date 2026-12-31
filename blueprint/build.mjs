import { spawnSync } from 'node:child_process'
import { copyFileSync, existsSync, mkdirSync, readFileSync } from 'node:fs'
import { delimiter, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const blueprintDir = fileURLToPath(new URL('.', import.meta.url))
const srcDir = join(blueprintDir, 'src')
const printDir = join(blueprintDir, 'print')
const outPdf = join(blueprintDir, 'blueprint.pdf')

function run(program, args, cwd, env = process.env) {
  console.log('\n>', program, ...args)
  const { error, status } = spawnSync(program, args, { cwd, env, stdio: 'inherit' })
  if (error) throw error
  if (status !== 0) process.exit(status ?? 1)
}

mkdirSync(printDir, { recursive: true })

const pdflatexArgs = ['-interaction=nonstopmode', '-halt-on-error', '-output-directory=../print', 'print.tex']
run('pdflatex', pdflatexArgs, srcDir)

const bibEnv = {
  ...process.env,
  BIBINPUTS: `${srcDir}${delimiter}${process.env.BIBINPUTS ?? ''}`,
}
run('bibtex', ['print'], printDir, bibEnv)

run('pdflatex', pdflatexArgs, srcDir)
run('pdflatex', pdflatexArgs, srcDir)

// Unresolved theorem targets silently link to the title page. Only inspect the final pass.
const finalLog = readFileSync(join(printDir, 'print.log'), 'utf8')
if (finalLog.includes('pdfTeX warning (dest): name{theorem.')) {
  throw new Error('Missing theorem destinations in the blueprint PDF. See blueprint/print/print.log.')
}

const builtPdf = join(printDir, 'print.pdf')
if (!existsSync(builtPdf)) {
  throw new Error(`Expected compiled PDF at ${builtPdf}`)
}
copyFileSync(builtPdf, outPdf)
// plasTeX (`leanblueprint web`) reads `src/web.bbl` for HTML bibliography rendering.
const builtBbl = join(printDir, 'print.bbl')
if (existsSync(builtBbl)) {
  copyFileSync(builtBbl, join(srcDir, 'web.bbl'))
}
console.log(`\nBuilt ${resolve(outPdf)}`)

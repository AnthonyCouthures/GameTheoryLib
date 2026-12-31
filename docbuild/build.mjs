import { execFileSync, spawnSync } from 'node:child_process'
import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from 'node:fs'
import { join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const docbuildDir = fileURLToPath(new URL('.', import.meta.url))
const rootDir = resolve(docbuildDir, '..')
const docOutDir = join(docbuildDir, '.lake', 'build', 'doc')
const mathlibDocs = 'https://leanprover-community.github.io/mathlib4_docs/'
const repoUrl = 'https://github.com/GameTheoryLib/GameTheoryLib'

function findExecutable(name) {
  const cmd = process.platform === 'win32' ? 'where.exe' : 'which'
  const res = spawnSync(cmd, [name], { encoding: 'utf8' })
  if (res.status !== 0) return null
  return res.stdout.trim().split(/\r?\n/)[0] || null
}

/**
 * On Windows, `leansqlite` and `UnicodeBasic` invoke `cc` directly via Lake's `buildO`.
 * If `cc` is not on PATH but `gcc` is installed (e.g. MinGW / Strawberry), build a tiny
 * `cc.exe` shim inside `docbuild/.lake/ccshim/` that forwards the raw command line intact
 * (preserving spaces in paths).
 */
function buildEnvWithCc() {
  const env = { ...process.env }
  if (process.platform !== 'win32' || findExecutable('cc')) return env
  const gcc = findExecutable('gcc')
  if (!gcc) {
    throw new Error(
      'doc-gen4 dependencies (leansqlite, UnicodeBasic) require a C compiler (`cc` or `gcc`) on PATH.\n' +
      'Install MinGW-w64 / GCC on Windows, or run `node docbuild/build.mjs` on Linux/WSL.'
    )
  }
  const shimDir = join(docbuildDir, '.lake', 'ccshim')
  const shimExe = join(shimDir, 'cc.exe')
  if (!existsSync(shimExe)) {
    mkdirSync(shimDir, { recursive: true })
    const escapedGcc = gcc.replaceAll('\\', '\\\\')
    const shimSrc = join(shimDir, 'cc.c')
    writeFileSync(shimSrc, `#include <windows.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(void) {
  const char *cmd = GetCommandLineA();
  const char *p = cmd;
  if (*p == '"') { p++; while (*p && *p != '"') p++; if (*p == '"') p++; }
  else { while (*p && *p != ' ' && *p != '\\t') p++; }
  const char *exe = "${escapedGcc}";
  size_t len = strlen(exe) + strlen(p) + 4;
  char *buf = (char *)malloc(len);
  if (!buf) return 127;
  snprintf(buf, len, "\\"%s\\"%s", exe, p);
  STARTUPINFOA si = { sizeof(si) };
  PROCESS_INFORMATION pi = { 0 };
  if (!CreateProcessA(exe, buf, NULL, NULL, TRUE, 0, NULL, NULL, &si, &pi)) return 127;
  WaitForSingleObject(pi.hProcess, INFINITE);
  DWORD code = 1;
  GetExitCodeProcess(pi.hProcess, &code);
  CloseHandle(pi.hProcess);
  CloseHandle(pi.hThread);
  return (int)code;
}
`, 'ascii')
    execFileSync(gcc, ['-O2', shimSrc, '-o', shimExe], { stdio: 'inherit' })
  }
  // Spreading process.env loses Windows' case-insensitive lookup (often "Path").
  const pathKey = Object.keys(env).find(key => key.toUpperCase() === 'PATH') ?? 'PATH'
  env[pathKey] = `${shimDir};${env[pathKey] ?? ''}`
  return env
}

function run(program, args, cwd, env) {
  console.log('\n>', program, ...args)
  const { error, status } = spawnSync(program, args, { cwd, env, stdio: 'inherit' })
  if (error) throw error
  if (status !== 0) process.exit(status ?? 1)
}

function gitHead() {
  const res = spawnSync('git', ['rev-parse', 'HEAD'], { cwd: rootDir, encoding: 'utf8' })
  return res.status === 0 && res.stdout.trim() ? res.stdout.trim() : 'main'
}

function walkHtml(dir) {
  const out = []
  for (const entry of readdirSync(dir, { withFileTypes: true })) {
    const full = join(dir, entry.name)
    if (entry.isDirectory()) out.push(...walkHtml(full))
    else if (entry.name.endsWith('.html')) out.push(full)
  }
  return out
}

const localDocRootPages = new Set([
  'index.html',
  '404.html',
  'navbar.html',
  'search.html',
  'foundational_types.html',
  'references.html',
  'tactics.html',
])

/**
 * Rewrite relative links to external libraries (Mathlib, Init, Std, Lean, Batteries, ...)
 * to `mathlib4_docs` so we only ship the compact GameTheoryLib HTML pages while keeping every
 * identifier in every signature clickable.
 */
function postProcessDocs() {
  const relHrefRe = /href="((?:\.\.\/)*\.\/)([^"]+)"/g
  let rewrittenLinks = 0
  for (const file of walkHtml(docOutDir)) {
    const before = readFileSync(file, 'utf8')
    const after = before.replace(relHrefRe, (full, _prefix, target) => {
      const [pathPart] = target.split('#')
      if (
        !pathPart.endsWith('.html') ||
        pathPart === 'GameTheoryLib.html' ||
        pathPart.startsWith('GameTheoryLib/') ||
        localDocRootPages.has(pathPart)
      ) {
        return full
      }
      rewrittenLinks++
      return `href="${mathlibDocs}${target}"`
    })
    if (after !== before) writeFileSync(file, after)
  }

  // Add a return link to the main GameTheoryLib site in the doc-gen4 sidebar.
  const navbarPath = join(docOutDir, 'navbar.html')
  if (existsSync(navbarPath)) {
    const navHtml = readFileSync(navbarPath, 'utf8')
    const backLinks =
      '<div class="nav_link"><a href="../index.html">← GameTheoryLib home</a></div>' +
      '<div class="nav_link"><a href="../dependencies.html">Dependency graph</a></div>' +
      '<div class="nav_link"><a href="../papers.html">Formalized papers</a></div>'
    if (!navHtml.includes('../index.html')) {
      writeFileSync(
        navbarPath,
        navHtml.replace('<h3>General documentation</h3>', `<h3>General documentation</h3>${backLinks}`),
      )
    }
  }

  // Enrich the default doc-gen4 index page with GameTheoryLib entry points.
  const indexPath = join(docOutDir, 'index.html')
  if (existsSync(indexPath)) {
    const idxHtml = readFileSync(indexPath, 'utf8')
    const welcome = [
      '<h1>GameTheoryLib API Documentation</h1>',
      '<p>Auto-generated with <code>doc-gen4</code> for all theory, example and paper modules. ',
      'Identifiers from Mathlib and Lean core link directly to ',
      `<a href="${mathlibDocs}">mathlib4_docs</a>.</p>`,
      '<ul>',
      '<li><a href="./GameTheoryLib.html">GameTheoryLib</a> — root import of all reusable game-theory modules (NormalForm, Dynamic, ExtensiveForm, Information, Repeated, MeanField, Coalitional, Population, MathlibExtras).</li>',
      '<li><a href="./GameTheoryLib/Examples.html">GameTheoryLib.Examples</a> — worked games, control benchmarks, and counterexamples.</li>',
      '<li><a href="./GameTheoryLib/Papers.html">GameTheoryLib.Papers</a> — <a href="../papers.html">numbered results by paper</a>.</li>',
      '<li><a href="../index.html">← Back to GameTheoryLib overview</a> · <a href="../dependencies.html">Dependency graph</a> · <a href="../progress.html">Axiom audit</a></li>',
      '</ul>',
    ].join('')
    writeFileSync(
      indexPath,
      idxHtml.replace(/<h1>\s*Welcome to the documentation page\s*<\/h1>/, welcome),
    )
  }

  console.log(`Post-processed doc-gen4 HTML (rewrote ${rewrittenLinks} external Mathlib/Lean links to mathlib4_docs)`)
}

const env = buildEnvWithCc()

// 1. Build the fast GameTheoryLib-only doc generator executable.
run('lake', ['build', 'gen-docs'], docbuildDir, env)

// 2. Clean prior doc output so no stale transitive Mathlib/Lean pages remain.
rmSync(docOutDir, { recursive: true, force: true })

// 3. Render the theory, examples and papers from their compiled umbrellas.
const exeName = process.platform === 'win32' ? 'gen-docs.exe' : 'gen-docs'
const genDocsExe = join(docbuildDir, '.lake', 'build', 'bin', exeName)
if (!existsSync(genDocsExe)) {
  throw new Error(`Expected gen-docs executable at ${genDocsExe}`)
}

const blobBase = `${repoUrl}/blob/${gitHead()}`
run('lake', ['env', genDocsExe, '.lake/build', blobBase], docbuildDir, env)

// 4. Rewrite external links to mathlib4_docs and wire navigation back to the main site.
postProcessDocs()
console.log('\nBuilt compact doc-gen4 API documentation in docbuild/.lake/build/doc/index.html')

// Checks that the repository's Markdown survives GitHub's renderer.
//
// GitHub applies Markdown before it reads the math in `$...$`. This drops the
// backslash of `\{`, `\|` and `\,`, turns pairs of `_` or `*` into emphasis, and
// only renders a formula in some positions. The form $`...`$ and ```math blocks
// reach MathJax unchanged. GitHub also refuses a few macros in every form.

/** Macros that GitHub's MathJax rejects with "The following macros are not allowed". */
const forbidden = /\\(operatorname|DeclareMathOperator|newcommand|renewcommand|def|let|require|href|class|style|cssId|unicode)(?![A-Za-z])/

/** Blank out fenced blocks, keeping offsets. Returns the ```math bodies separately. */
function splitFences(text) {
  const blocks = []
  const rest = text.replace(/^([ \t]*(?:>[ \t]*)?)(`{3,}|~{3,})([^\n]*)\n([\s\S]*?)^[ \t]*(?:>[ \t]*)?\2[ \t]*$/gm, (all, _indent, _fence, info, body, at) => {
    if (info.trim() === 'math') blocks.push({ kind: 'block', tex: body, start: at, end: at + all.length })
    return all.replace(/[^\n]/g, ' ')
  })
  return { rest, blocks }
}

/** Every formula with its kind: `plain` ($...$), `display` ($$...$$), `code` ($`...`$) or `block`. */
export function formulas(text) {
  const { rest, blocks } = splitFences(text)
  const found = [...blocks]
  // A formula or a code span never crosses a blank line.
  const token = /\$`((?:(?!\n\s*\n)[^`])+)`\$|(`+)(?!`)(?:(?!\n\s*\n)[\s\S])*?[^`]\2(?!`)|\\\$|\$\$((?:(?!\n\s*\n)[^$])+)\$\$|\$((?:(?!\n\s*\n)[^$])+)\$/g
  for (const m of rest.matchAll(token)) {
    const kind = m[1] !== undefined ? 'code' : m[3] !== undefined ? 'display' : m[4] !== undefined ? 'plain' : null
    if (kind) found.push({ kind, tex: m[1] ?? m[3] ?? m[4], start: m.index, end: m.index + m[0].length })
  }
  return found.sort((a, b) => a.start - b.start)
}

/** Why Markdown would change this TeX before MathJax sees it, or null when `$...$` is safe. */
export function markdownRisk(tex) {
  const escape = tex.match(/\\[^A-Za-z\s]/)
  if (escape) return `Markdown drops the backslash of ${escape[0]}`
  if (tex.includes('*')) return 'Markdown can read * as emphasis'
  // An underscore after punctuation can open emphasis that a later formula closes.
  if (/[^\p{L}\p{N}\s]_/u.test(tex)) return 'Markdown can read _ after punctuation as emphasis'
  return null
}

/** Why GitHub would leave this formula as raw text because of the characters around it, or null. */
function neighbourRisk(kind, tex, before, after) {
  if (kind === 'code') return /[\p{L}\p{N}]/u.test(before) ? 'GitHub does not render a formula right after a letter or digit; add a space' : null
  if (kind !== 'plain') return null
  if (before && !/[\s(]/.test(before)) return `GitHub does not render $...$ after ${before}; use $\`...\`$`
  if (/[\p{L}\p{N}]/u.test(after)) return `GitHub does not render $...$ before ${after}; use $\`...\`$`
  if (after === ')' && tex.endsWith(')')) return 'GitHub does not render $...)$ before ); use $`...`$'
  return null
}

const lineOf = (text, at) => text.slice(0, at).split('\n').length

/** Formulas in this Markdown source that GitHub would drop, change or refuse. */
export function mathProblems(text) {
  const problems = []
  const all = formulas(text)
  const { rest } = splitFences(text)
  for (const f of all) {
    const report = why => problems.push({ line: lineOf(text, f.start), why, tex: f.tex.trim().replace(/\s+/g, ' ') })
    const macro = f.tex.match(forbidden)
    if (macro) report(`GitHub does not allow ${macro[0]}; use \\mathrm{...}`)
    if (f.kind === 'plain' || f.kind === 'display') {
      const risk = markdownRisk(f.tex)
      if (risk) report(`${risk}; use ${f.kind === 'plain' ? '$`...`$' : 'a ```math block'}`)
    }
    if (f.kind === 'block') continue
    const neighbour = neighbourRisk(f.kind, f.tex, rest[f.start - 1] ?? '', rest[f.end] ?? '')
    if (neighbour) report(neighbour)
    const row = rest.slice(rest.lastIndexOf('\n', f.start) + 1, f.end)
    if (/^\s*\|/.test(row) && /\|/.test(f.tex)) report('a | inside a table cell splits the cell; use \\vert or \\Vert')
  }
  // Mask formulas and code so that their brackets cannot be read as links.
  let masked = rest
  for (const f of all) if (f.kind !== 'block') masked = masked.slice(0, f.start) + '\0'.repeat(f.end - f.start) + masked.slice(f.end)
  masked = masked.replace(/`[^`\n]*`/g, s => ' '.repeat(s.length))
  for (const link of masked.matchAll(/\[([^[\]]*)\]\(/g)) {
    const from = link.index + 1
    for (const f of all) {
      if (f.start < from || f.end > from + link[1].length) continue
      const why = f.kind !== 'code' ? 'GitHub does not render $...$ inside link text; use $`...`$'
        : f.start === from || f.end === from + link[1].length
          ? 'GitHub does not render a formula at the start or end of link text; put a word there' : null
      if (why) problems.push({ line: lineOf(text, f.start), why, tex: f.tex.trim() })
    }
  }
  return problems.sort((a, b) => a.line - b.line)
}

/** The anchors GitHub gives to the headings of a Markdown file, plus explicit `<a id>` anchors. */
export function anchors(text) {
  const { rest } = splitFences(text)
  const seen = new Map()
  const ids = new Set([...rest.matchAll(/<a (?:id|name)="([^"]+)"/g)].map(m => m[1]))
  for (const [, heading] of rest.matchAll(/^ {0,3}#{1,6}[ \t]+(.+?)[ \t]*#*[ \t]*$/gm)) {
    const slug = heading.replace(/!?\[([^\]]*)\]\([^)]*\)/g, '$1').replace(/<[^>]+>/g, '').toLowerCase()
      .replace(/[^\p{L}\p{N}\p{M}\p{Pc}\- ]/gu, '').replaceAll(' ', '-')
    const n = seen.get(slug) ?? 0
    seen.set(slug, n + 1)
    ids.add(n ? `${slug}-${n}` : slug)
  }
  return ids
}

/** Link targets in Markdown, reference-style definitions and inline HTML, with line numbers. */
export function links(text) {
  const { rest } = splitFences(text)
  const body = rest.replace(/(`+)(?!`)[^\n]*?[^`\n]\1(?!`)/g, s => s.replace(/[[\]()]/g, ' '))
  return [
    ...body.matchAll(/\]\(\s*<?([^)\s>]+)>?(?:\s+"[^"]*")?\s*\)/g),
    ...body.matchAll(/(?:href|src)="([^"]+)"/g),
    ...body.matchAll(/^\[[^\]]+\]:\s*(\S+)/gm),
  ].map(m => ({ url: m[1], line: lineOf(text, m.index) }))
}

import { readFileSync } from 'node:fs'
import { root } from './catalog.mjs'
import { formatDoc, themeButton } from './html.mjs'

/** The dependency graph page has its own template, blueprint/src/dep-graph.html. */
export const isReadingPage = name => name.endsWith('.html') && name !== 'dep_graph_document.html'

// Take the title and menu from the graph template, so that both kinds of page share them.
const template = readFileSync(root + 'blueprint/src/dep-graph.html', 'utf8')
const [, title, menu] = template.match(/<header>\s*(<h1 id="doc_title">[\s\S]*?<\/h1>)\s*(<nav class="site-nav"[\s\S]*?<\/nav>)\s*<\/header>/)
const siteMenu = menu.replace(' aria-current="page"', '').replace('href="index.html"', 'href="index.html" aria-current="page"')

/** Adds the site menu and blueprint.css to a page made by `leanblueprint web`. */
export function styleReadingPage(html) {
  if (html.includes('href="../blueprint.css"')) return html
  const classes = [
    html.includes('class="titlepage"') ? 'contents' : '',
    html.includes('class="proof_heading"') ? '' : 'no-proofs',
  ].filter(Boolean).join(' ')
  const styled = html
    .replace('</head>', () => '<link rel="stylesheet" href="../blueprint.css" />\n</head>')
    .replace(/<body>\s*<header>\s*(<svg[\s\S]*?<\/svg>)[\s\S]*?<\/header>/, (_, toggle) =>
      `<body${classes && ` class="${classes}"`}>\n<header>\n${toggle}\n${title}\n${siteMenu}\n</header>`)
  if (!styled.includes('class="site-nav"')) throw new Error('Unexpected blueprint page header. Update website/lib/blueprint.mjs.')
  return styled
}

/** Adds the theme button, and theme.js before the styles, to any page made by `leanblueprint web`. */
export function addTheme(html) {
  if (html.includes('src="../theme.js"')) return html
  const themed = html
    .replace(/<head>/, tag => `${tag}\n<script src="../theme.js"></script>`)
    .replace(/<\/nav>\s*<\/header>/, () => `</nav>\n${themeButton()}\n</header>`)
  if (!themed.includes('src="../theme.js"') || !themed.includes('id="theme"')) throw new Error('Unexpected blueprint page header. Update website/lib/blueprint.mjs.')
  return themed
}

/** Reads the numbered entries of the blueprint bibliography from its HTML page, by citation key. */
export function bibliography(html) {
  const entries = [...html.matchAll(/<dt><a name="([^"]+)">([^<]*)<\/a><\/dt>\s*<dd>\s*<p>([\s\S]*?)<\/p>\s*<\/dd>/g)]
  return new Map(entries.map(([, key, number, text]) => [key, { number, text: text.trim() }]))
}

/**
 * Lists the sources under each statement that the dependency graph opens. A statement shows the
 * works that it cites. One without citations shows the references of its Lean docstrings.
 * `statements` maps labels to HTML and `docReferences` maps Lean names to references.
 */
export function addReferences(statements, sources, docReferences) {
  return Object.fromEntries(Object.entries(statements).map(([label, html]) => {
    if (html.includes('class="dep-sources"')) return [label, html]
    const cited = new Map([...html.matchAll(/<a href="([^"#]*#([^"]+))"\s*>[^<]*<\/a>/g)]
      .filter(([, , key]) => sources.has(key)).map(([, href, key]) => [key, href]))
    const items = cited.size
      ? [...cited].sort(([a], [b]) => sources.get(a).number - sources.get(b).number).map(([key, href]) =>
        `<li><a href="${href}">[${sources.get(key).number}]</a> ${sources.get(key).text}</li>`)
      : [...new Set([...html.matchAll(/#doc\/([^"&]+)"/g)].map(m => docReferences.get(decodeURIComponent(m[1]))).filter(Boolean))]
        .map(text => `<li>${formatDoc(text).replace(/\*([^*]+)\*/g, '<em>$1</em>')}</li>`)
    if (!items.length) return [label, html]
    const list = `<div class="dep-sources"><strong>References</strong><ul>${items.join('')}</ul></div>\n    `
    const styled = html.replace('<a class="latex_link"', () => list + '<a class="latex_link"')
    if (styled === html) throw new Error('Unexpected blueprint statement ' + label + '. Update website/lib/blueprint.mjs.')
    return [label, styled]
  }))
}

/**
 * Links each statement that the dependency graph opens to the proof graph of its main Lean result:
 * the first headline theorem, or else the first theorem, or else the first declaration.
 */
export function addProofLinks(statements, byId, headlines) {
  return Object.fromEntries(Object.entries(statements).map(([label, html]) => {
    if (html.includes('class="latex_link lean-graph"')) return [label, html]
    const found = [...html.matchAll(/#doc\/([^"&]+)"/g)].map(m => byId.get(decodeURIComponent(m[1]))).filter(Boolean)
    const theorems = found.filter(d => d.kind === 'Theorem')
    const main = theorems.find(d => headlines.has(d.id)) ?? theorems[0] ?? found[0]
    if (!main) return [label, html]
    const linked = html.replace(/<a class="latex_link"[^>]*>LaTeX<\/a>/, latex =>
      `${latex}\n    <a class="latex_link lean-graph" href="../dependencies.html#${encodeURIComponent(main.id)}">Lean proof graph</a>`)
    if (linked === html) throw new Error('Unexpected blueprint statement ' + label + '. Update website/lib/blueprint.mjs.')
    return [label, linked]
  }))
}

/** Prepares the page `name` for the website. */
export const finishPage = (name, html) => addTheme(isReadingPage(name) ? styleReadingPage(html) : html)

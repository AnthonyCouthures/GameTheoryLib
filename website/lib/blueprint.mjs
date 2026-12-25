import { readFileSync } from 'node:fs'
import { root } from './catalog.mjs'
import { themeButton } from './html.mjs'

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

/** Prepares the page `name` for the website. */
export const finishPage = (name, html) => addTheme(isReadingPage(name) ? styleReadingPage(html) : html)

import { readFileSync } from 'node:fs'
import { projectMeta } from './meta.mjs'

export const esc = text => String(text).replaceAll('&', '&amp;').replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;').replaceAll('"', '&quot;')
export const formatDoc = text => esc(text).replace(/`([^`]+)`/g, '<code>$1</code>')
export const count = (n, kind) => `${n} ${kind}${n === 1 ? '' : 's'}`
/** Pillars with the games first, then the supporting mathematics and the examples. */
export const supportPillars = ['MathlibExtras', 'Examples']
export const orderedPillars = data => [...data.pillars.filter(p => !supportPillars.includes(p)), ...supportPillars]
export const repo = projectMeta.repo
export const pagesUrl = projectMeta.pagesUrl
export const docsIndex = 'docs/index.html'
export const blueprintIndex = 'blueprint/index.html'
export const blueprintPdf = 'blueprint.pdf'
export const modulePage = f => `docs/${f.name.replaceAll('.', '/')}.html`
export const page = d => `${modulePage(d.file)}#${d.id}`
export const source = (f, line) => `${repo}/blob/main/${f.path}${line ? '#L' + line : ''}`
export const graph = d => `dependencies.html#${encodeURIComponent(d.id)}`
export function analyticsTag() {
  const site = projectMeta.analytics?.goatcounter?.trim()
  if (!site) return ''
  return `<script data-goatcounter="https://${esc(site)}.goatcounter.com/count" async src="https://gc.zgo.at/count.js"></script>`
}

const paths = {
  arrow: 'M4 12h16m-7-7 7 7-7 7',
  back: 'M20 12H4m7-7-7 7 7 7',
  north: 'M5 19 19 5M6 5h13v13',
  chevron: 'm6 9 6 6 6-6',
  search: 'M16.5 16.5 21 21M18.5 10.5a8 8 0 1 1-16 0 8 8 0 0 1 16 0',
  graph: 'M15 5a3 3 0 1 1-6 0 3 3 0 1 1 6 0ZM7.5 18.5a3 3 0 1 1-6 0 3 3 0 1 1 6 0Zm15 0a3 3 0 1 1-6 0 3 3 0 1 1 6 0ZM12 8v3.5M4.5 15.5v-4h15v4',
  code: 'm7 6-6 6 6 6M17 6l6 6-6 6M14 4l-4 16',
  copy: 'M10 8h9q2 0 2 2v9q0 2-2 2h-9q-2 0-2-2v-9q0-2 2-2ZM15 5V4q0-2-2-2H4Q2 2 2 4v9q0 2 2 2h1',
  menu: 'M2 5h20M2 12h20M2 19h20',
  close: 'M5 5l14 14m0-14L5 19',
  check: 'm4 12 5 5L20 6',
  expand: 'M9 3H3v6m12-6h6v6M3 15v6h6m12-6v6h-6',
  book: 'M12 6C9 4 5 4 2 5v14q5-2 10 1 5-3 10-1V5q-5-2-10 1v14',
  layers: 'm12 2 10 5-10 5L2 7Zm-10 10 10 5 10-5M2 17l10 5 10-5',
  shield: 'M12 2 3.5 5v6q0 7 8.5 11 8.5-4 8.5-11V5Zm-4 10 3 3 5-6',
  file: 'M14 2H6a2 2 0 0 0-2 2v16a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2V8Zm0 0v6h6M8 13h8M8 17h6',
  terminal: 'M4 17l6-6-6-6M12 19h8',
  sun: 'M16 12a4 4 0 1 1-8 0 4 4 0 1 1 8 0ZM12 2v2.5M12 19.5V22M2 12h2.5M19.5 12H22M4.9 4.9l1.8 1.8M17.3 17.3l1.8 1.8M4.9 19.1l1.8-1.8M17.3 6.7l1.8-1.8',
  moon: 'M20.5 14.2A8.8 8.8 0 1 1 9.8 3.5a7 7 0 0 0 10.7 10.7Z',
  github: 'M12 .8a11.5 11.5 0 0 0-3.63 22.42c.58.1.79-.25.79-.56v-2.2c-3.21.7-3.89-1.36-3.89-1.36-.52-1.34-1.28-1.7-1.28-1.7-1.05-.72.08-.71.08-.71 1.16.08 1.77 1.19 1.77 1.19 1.03 1.76 2.71 1.25 3.36.96.1-.74.4-1.25.73-1.54-2.56-.29-5.26-1.28-5.26-5.7 0-1.26.45-2.29 1.19-3.1-.12-.29-.51-1.47.11-3.06 0 0 .97-.31 3.18 1.18a11.04 11.04 0 0 1 5.79 0c2.21-1.49 3.18-1.18 3.18-1.18.62 1.59.23 2.77.11 3.06.74.81 1.19 1.84 1.19 3.1 0 4.43-2.7 5.41-5.27 5.69.42.36.78 1.06.78 2.14v3.23c0 .31.21.67.79.56A11.5 11.5 0 0 0 12 .8Z',
}
export function icon(name, size = 18, className = name === 'north' ? 'ext' : '') {
  const cls = className ? ` class="${className}"` : ''
  return `<svg${cls} aria-hidden="true" width="${size}" height="${size}" viewBox="0 0 24 24" ${name === 'github'
    ? 'fill="currentColor"' : 'stroke="currentColor" fill="none" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"'}><path d="${paths[name]}"/></svg>`
}

// The API docs and the blueprint are separate sites with their own menus, so they open in a new tab.
const libraryPages = [
  ['docs', docsIndex, 'API Docs'],
  ['blueprint', blueprintIndex, 'Blueprint'],
  ['examples', 'examples.html', 'Examples'],
]
const isNewTab = (id, active) => ['docs', 'blueprint'].includes(id) && id !== active

/** Links between the three views of the library. */
export function librarySwitch(active) {
  return `<nav class="switch section-switch" aria-label="Library section">${libraryPages.map(([id, href, label]) =>
    `<a href="${href}"${id === active ? ' aria-current="page"' : ''}${isNewTab(id, active) ? ' target="_blank" rel="noopener"' : ''}>${label}${isNewTab(id, active) ? icon('north', 11) : ''}</a>`).join('')}</nav>`
}

const nav = [
  ['index', 'index.html', 'Overview'],
  ['library', 'examples.html', 'Library', libraryPages],
  ['dependencies', 'dependencies.html', 'Dependencies'],
  ['papers', 'papers.html', 'Papers', [['papers', 'papers.html', 'Formalized papers'], ['formalize', 'formalize.html', 'Formalize your paper']]],
  ['progress', 'progress.html', 'Progress'],
  ['start', 'start.html', 'Get Started'],
]

// Inline copy of mark.svg, so that the logo can follow the theme.
const markSvg = readFileSync(new URL('../assets/mark.svg', import.meta.url), 'utf8').trim()
  .replaceAll('#4a237a', 'currentColor').replace('fill="#b01e6e"', 'class="mark-dot"')
export const brand = (size = 26) => `<a class="brand" href="index.html">${
  markSvg.replace('<svg ', `<svg class="mark" aria-hidden="true" width="${size}" height="${size}" `)}GameTheoryLib</a>`

/** Switches between light and dark; theme.js handles the click and keeps the label current. */
export const themeButton = (size = 18) => `<button type="button" id="theme" aria-label="Switch theme" title="Switch theme">${
  [['light', 'sun'], ['dark', 'moon']]
    .map(([theme, glyph]) => icon(glyph, size).replace('<svg', `<svg class="theme-${theme}"`)).join('')}</button>`

export function subpageBanner(title, text) {
  return `<section class="page-header subpage-header"><div class="wrap">
    <h1>${esc(title)}</h1>
    <p class="subpage-tagline">${esc(text)}</p>
  </div></section>`
}

export function layout(data, active, title, description, body, scripts = [], opts = {}) {
  const isHome = Boolean(opts.isHome)
  const isCanvas = Boolean(opts.canvas)
  const docTitle = isHome ? (projectMeta.homeTitle ?? projectMeta.name) : `${title} · ${projectMeta.name}`
  const canonical = `${pagesUrl}/${opts.path ?? ''}`
  const banner = opts.banner !== undefined ? opts.banner : subpageBanner(title, description)
  const scholarMeta = isHome ? [
    `<meta name="citation_title" content="${esc(projectMeta.title)}">`,
    ...projectMeta.authors.map(a => `<meta name="citation_author" content="${esc(`${a.family}, ${a.given}`)}">`),
    `<meta name="citation_publication_date" content="${esc(projectMeta.releaseDate)}">`,
    `<meta name="citation_public_url" content="${esc(pagesUrl)}/">`,
    ...(projectMeta.links.doi ? [`<meta name="citation_doi" content="${esc(projectMeta.links.doi)}">`] : []),
  ].join('\n') : ''

  const newTab = id => isNewTab(id, active) ? ' target="_blank" rel="noopener"' : ''
  const tabArrow = id => isNewTab(id, active) ? ` ${icon('north', 12)}` : ''

  const header = `${opts.missing ? '' : '<a class="skip" href="#main">Skip to content</a>'}
<header class="topbar"><div class="wrap bar">
${brand()}
<nav id="nav" aria-label="Main">${nav.map(([id, href, name, children]) => {
  const current = id === active || children?.some(([child]) => child === active)
  const linkHtml = `<a ${current ? 'aria-current="page"' : ''} href="${href}">${name}${children ? icon('chevron', 12, 'nav-caret') : ''}</a>`
  if (!children) return linkHtml
  return `<div class="nav-drop">${linkHtml}<div class="nav-menu">${children.map(([child, url, label]) =>
    `<a href="${url}"${newTab(child)}>${label}${tabArrow(child)}</a>`).join('')}</div></div>`
}).join('')}</nav>
<div class="tools">
<button type="button" id="search" aria-label="Search the library" aria-keyshortcuts="/" title="Search (/)">${icon('search', 15)}<span>Search</span><kbd>/</kbd></button>
${themeButton()}
<a class="github" href="${repo}" target="_blank" rel="noopener" aria-label="GameTheoryLib on GitHub" title="GitHub repository">${icon('github', 20)}</a>
<button type="button" id="menu" aria-expanded="false" aria-label="Toggle navigation" aria-controls="nav"><span class="ico-open">${icon('menu', 22)}</span><span class="ico-close">${icon('close', 22)}</span></button>
</div></div></header>`
  const chrome = isCanvas ? `${header}\n${body}` : `${header}
<main id="main">${banner}${body}</main>
<footer><div class="wrap foot">
  <div class="foot-brand">${brand(20)}<span>Lean ${esc(data.lean)} · Mathlib · ${esc(projectMeta.license)}</span></div>
  <div class="foot-links">
    <a href="${docsIndex}"${newTab('docs')}>API Docs${tabArrow('docs')}</a>
    <a href="${blueprintIndex}"${newTab('blueprint')}>Blueprint${tabArrow('blueprint')}</a>
    <a href="${blueprintPdf}">PDF</a>
    <a href="dependencies.html">Dependencies</a>
    <a href="examples.html">Examples</a>
    <a href="papers.html">Papers</a>
    <a href="formalize.html">Formalize</a>
    <a href="progress.html">Progress</a>
    <a href="start.html">Get Started</a>
    <a href="about.html">About</a>
    <a href="index.html#cite">Cite</a>
    <a href="${repo}" target="_blank" rel="noopener">GitHub ${icon('north', 12)}</a>
  </div>
</div></footer>`

  return `<!doctype html>
<html lang="en"><head>
<meta charset="utf-8">${opts.missing ? `\n<base href="${esc(pagesUrl)}/">` : ''}
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>${esc(docTitle)}</title>
<meta name="description" content="${esc(description)}">
<meta name="theme-color" content="#8f185d">
${opts.missing ? '<meta name="robots" content="noindex">' : `<link rel="canonical" href="${esc(canonical)}">`}
<meta property="og:type" content="website">
<meta property="og:site_name" content="${esc(projectMeta.name)}">
<meta property="og:title" content="${esc(docTitle)}">
<meta property="og:description" content="${esc(description)}">
<meta property="og:url" content="${esc(canonical)}">
<meta property="og:image" content="${esc(pagesUrl)}/social.png">
<meta property="og:image:width" content="1200">
<meta property="og:image:height" content="630">
<meta property="og:image:alt" content="GameTheoryLib, a Lean 4 library for game theory, control and information">
<meta name="twitter:card" content="summary_large_image">
<meta name="twitter:image" content="${esc(pagesUrl)}/social.png">
<meta name="twitter:title" content="${esc(docTitle)}">
<meta name="twitter:description" content="${esc(description)}">
${scholarMeta}
<link rel="icon" href="mark.svg" type="image/svg+xml">
<script src="theme.js"></script>
<link rel="stylesheet" href="styles.css">
${['site', ...scripts].map(s => `<script defer src="${s}.js"></script>`).join('\n')}
</head><body${isCanvas ? ' class="canvas-page"' : ''}>
${chrome}
<dialog id="finder" data-src="search-index.js" aria-label="Search the library">
<div class="find-input">${icon('search', 22)}<input type="search" aria-label="Search by topic or Lean name" placeholder="Search by topic or Lean name…" autocomplete="off">
<button type="button" data-close aria-label="Close search">${icon('close')}</button></div>
<div class="results" aria-live="polite"></div></dialog>
${analyticsTag()}
</body></html>`
}

const opensNewTab = href => /^(?:https?:\/\/|(?:\.\.\/)?(?:docs\/|blueprint\/))/.test(href)

export const link = (href, label, glyph = 'arrow') => {
  const blank = opensNewTab(href)
  const resolvedGlyph = blank ? 'north' : glyph
  return `<a class="link" href="${href}"${blank ? ' target="_blank" rel="noopener"' : ''}>${esc(label)} ${icon(resolvedGlyph, blank ? 14 : 16)}</a>`
}
export const head = (title, text, before = '') => `<div class="intro">${before}<h1>${esc(title)}</h1><p>${esc(text)}</p></div>`

export function highlight(code) {
  return code.split(/(\/-[\s\S]*?-\/|--[^\n]*|\b(?:module|public|private|protected|noncomputable|import|open|scoped|attribute|local|structure|class|extends|abbrev|theorem|lemma|instance|inductive|deriving|def|by|where|fun|variable|include|namespace|section|end|example|match|with|if|then|else|have|let|set|show|from|at|do|return|for|in|unless|obtain|intro|rintro|exact|apply|refine|cases|rcases|induction|fin_cases|using|simpa|simp_rw|only|simp|dsimp|rw|rwa|rfl|decide|constructor|trivial|change|subst|exfalso|all_goals|unfold|funext|classical|suffices|by_contra|choose|congr|split|contradiction|symm|trans|calc|linarith|nlinarith|ring|norm_num|omega|fun_prop)\b|∀|∃!?|→|↔|¬|∧|∨|:=)/g)
    .map((token, i) => i % 2 ? `<span class="${token.startsWith('--') || token.startsWith('/-') ? 'comment' : 'keyword'}">${esc(token)}</span>` : esc(token)).join('')
}

export function codebox(label, code, href = '', lang = 'lean') {
  const rendered = lang === 'lean' ? highlight(code) : esc(code)
  return `<div class="codebox"><div class="codehead">${icon('code', 16)}${href ? link(href, label, 'north') : esc(label)}
    <button type="button" class="copy" aria-label="Copy ${esc(label)}">${icon('copy', 15)}<span>Copy</span></button></div>
    <pre tabindex="0"><code>${rendered}</code></pre></div>`
}

export function refs(items, { showArrows = true } = {}) {
  const arrow = showArrows ? ` ${icon('north', 13)}` : ''
  return `<ul class="refs">${items.map(d => `<li><a href="${page(d)}" target="_blank" rel="noopener">${esc(d.title)}${arrow}</a></li>`).join('')}</ul>`
}

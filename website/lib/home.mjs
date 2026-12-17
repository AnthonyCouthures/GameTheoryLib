import {
  blueprintIndex, blueprintPdf, codebox, count, docsIndex, esc, graph,
  icon, layout, link, modulePage, page, repo,
} from './html.mjs'
import { bibtex, fullName, projectMeta } from './meta.mjs'
import { pillarMeta } from './notes.mjs'

const pillarArt = {
  NormalForm: `<path fill="#f4e5f0" stroke="none" d="M36 16h19v19H36z"/>
    <path d="M17 16h38v38H17zM17 35h38M36 16v38"/>
    <path d="M1 25.5h11m-5-5 5 5-5 5M45.5 1v10m-5-5 5 5 5-5"/>
    <circle cx="45.5" cy="25.5" r="4" fill="#b01e6e" stroke="none"/>`,
  Dynamic: `<path fill="#f4e5f0" stroke="none" d="M8 38h14v12H8zm21-15h14v27H29zm21-13h14v40H50z"/>
    <path d="M6 50h60M15 38l21-15 21-13"/>
    <circle cx="15" cy="38" r="3.5" fill="white"/><circle cx="36" cy="23" r="3.5" fill="white"/>
    <circle cx="57" cy="10" r="4" fill="#b01e6e" stroke="none"/>`,
  MathlibExtras: `<path fill="#f4e5f0" d="m3 40 33-15 33 15-33 15z"/>
    <path d="m3 40 33-15 33 15-33 15zM14 35l33 15m-22-20 33 15M14 45l33-15M25 50l33-15"/>
    <path fill="#faf2f8" d="m14 23 22-10 22 10-22 10z"/>
    <path d="m25 18 22 10M25 28l22-10"/><path fill="#b01e6e" stroke="none" d="M25 7 36 2l11 5-11 5z"/>`,
  Examples: `<path fill="#f4e5f0" stroke="none" d="M13 36h23v15H13z"/>
    <path d="M9 4H4v49h5m54 0h5V4h-5M13 21h46M13 36h46M36 6v45"/>
    <g fill="currentColor" stroke="none" font-family="Georgia,serif" font-size="12" text-anchor="middle">
    <text x="24" y="17">1,0</text><text x="48" y="17">0,1</text>
    <text x="24" y="32">0,1</text><text x="48" y="32">1,0</text>
    <text x="24" y="47">2,1</text><text x="48" y="47">2,0</text></g>`,
}

function formatAuthorList(authors) {
  const names = authors.map(fullName)
  if (names.length <= 1) return names[0] ?? ''
  if (names.length === 2) return `${names[0]} and ${names[1]}`
  return `${names.slice(0, -1).join(', ')}, and ${names.at(-1)}`
}

function heroBanner() {
  const { links, authors, name, tagline } = projectMeta
  const affiliation = links.affiliation
    ? ` · ${links.affiliationUrl ? `<a href="${esc(links.affiliationUrl)}">${esc(links.affiliation)}</a>` : esc(links.affiliation)}`
    : ''
  const extraButtons = [
    links.paper ? `<a class="btn" href="${esc(links.paper)}">${icon('file', 16)} ${esc(links.paperLabel || 'Paper')}</a>` : '',
    links.zulip ? `<a class="btn" href="${esc(links.zulip)}">${icon('north', 15)} ${esc(links.zulipLabel || 'Zulip')}</a>` : '',
  ].filter(Boolean).join('')

  return `<section class="page-header hero-banner"><div class="wrap">
    <h1 class="project-name">${esc(name)}</h1>
    <p class="project-tagline">${esc(tagline)}</p>
    <p class="project-authors">By <a href="#contributors">${esc(formatAuthorList(authors))}</a>${affiliation}</p>
    <div class="hero-actions">
      <a class="btn" href="start.html">${icon('terminal', 16)} Get Started</a>
      <a class="btn" href="${docsIndex}">${icon('book', 16)} API Docs</a>
      <a class="btn" href="${blueprintIndex}">${icon('layers', 16)} Blueprint</a>
      <a class="btn" href="${blueprintPdf}">${icon('file', 16)} Blueprint PDF</a>
      <a class="btn" href="dependencies.html">${icon('graph', 16)} Dependencies</a>
      ${extraButtons}
      <a class="btn" href="${repo}">${icon('github', 17)} GitHub</a>
    </div>
  </div></section>`
}

function pillarCard(pillar, mods, files) {
  const meta = pillarMeta[pillar] ?? files.find(m => m.label === pillar)
    ?? { title: pillar, summary: `GameTheoryLib.${pillar} modules.` }
  const thmCount = mods.reduce((n, m) => n + m.items.filter(d => d.kind === 'Theorem').length, 0)
  const art = pillarArt[pillar]
  const graphHref = thmCount ? `dependencies.html#pillar-${encodeURIComponent(pillar)}` : 'dependencies.html#modules'
  const modLinks = mods.map(m => {
    const short = m.label.includes('.') ? m.label.split('.').slice(1).join('.') : m.label
    return `<a href="${modulePage(m)}">${esc(short)}</a>`
  }).join('')
  return `<section class="pillar-card">
    <div class="pillar-head">
      ${art ? `<svg aria-hidden="true" viewBox="0 0 72 58" width="52" height="42" stroke="currentColor" stroke-width="1.7" fill="none" stroke-linecap="round" stroke-linejoin="round">${art}</svg>` : icon('book', 38)}
      <a class="pillar-graph" href="${graphHref}" title="View ${esc(pillar)} dependency graph">${icon('graph', 15)} Graph</a>
    </div>
    <h3>${esc(meta.title)}</h3>
    <p>${esc(meta.summary)}</p>
    <div class="pillar-mods">${modLinks}</div>
    <small>${count(mods.length, 'module')} <span>·</span> ${count(thmCount, 'theorem')}</small>
  </section>`
}

function figure(data) {
  const mixed = data.byId.get('GameTheoryLib.Examples.MatchingPennies.uniform_saddle')
  return `<button class="figure" type="button" aria-label="Explore the payoff surface" aria-haspopup="dialog">
  <span class="surface"></span>
  <span class="caption"><i>Fig. 1</i> <span>Row payoff surface</span> ${icon('expand', 14)}</span></button>
  <dialog id="plot" aria-labelledby="plot-title">
    <button class="corner" data-close aria-label="Close figure">${icon('close', 22)}</button>
    <h2 id="plot-title">Row payoff surface</h2>
    <p>Leave out Exit in the <a href="examples.html#walkthrough">six-outcome game</a>. Row and Column independently choose Top and Left with probabilities <i>p</i> and <i>q</i>. Row earns one at (Top, Left) and (Bottom, Right), and zero otherwise.</p>
    <div class="preview"></div>
    <div class="sliders"><label>x <input type="range" min="0" max="1" step="0.01" value="0.78"></label>
    <label>y <input type="range" min="0" max="1" step="0.01" value="0.71"></label></div>
    <output></output>
    <p>The expected payoff is <i>u₁ = pq + (1 − p)(1 − q)</i>. The axes use <i>p = sin²(πx/2)</i> and <i>q = sin²(πy/2)</i> to show more detail near the corners.</p>
    <p>Set either slider to 0.5 and move the other. The probability of a match stays at ½. The <a href="${modulePage(mixed.file)}">mixed matching pennies proofs</a> use this probability as the row player’s expected cost.</p>
  </dialog>`
}

export function home(data) {
  const main = data.byId.get('GameTheoryLib.ZeroSumGame.mixed_minimax')
  const grouped = data.pillars.map(pillar => [pillar, data.chapters.filter(m => m.pillar === pillar)])
    .filter(([, mods]) => mods.length)

  const authorChips = projectMeta.authors.map(a => {
    const label = esc(fullName(a))
    const aff = a.affiliation ? ` <small>(${esc(a.affiliation)})</small>` : ''
    return a.url
      ? `<a class="author-chip" href="${esc(a.url)}">${label}${aff} ${icon('north', 13)}</a>`
      : `<span class="author-chip">${label}${aff}</span>`
  }).join('')

  const extraMetaNotes = [
    projectMeta.links.paper
      ? `<a href="${esc(projectMeta.links.paper)}">${esc(projectMeta.links.paperLabel || 'Paper')}</a>`
      : '',
    projectMeta.links.doi
      ? `DOI: ${projectMeta.links.doiUrl ? `<a href="${esc(projectMeta.links.doiUrl)}">${esc(projectMeta.links.doi)}</a>` : esc(projectMeta.links.doi)}`
      : '',
    projectMeta.links.zulip
      ? `<a href="${esc(projectMeta.links.zulip)}">${esc(projectMeta.links.zulipLabel || 'Zulip')}</a>`
      : '',
  ].filter(Boolean)

  return layout(data, 'index', 'Formal foundations of game theory in Lean 4', projectMeta.tagline, `
  <div class="wrap home-content">
    <div class="status-bar" aria-label="Library status">
      <div class="status-meta">
        <span><strong>Lean v${esc(data.lean)}</strong> · Mathlib</span>
        <span class="sep" aria-hidden="true">·</span>
        <span>${count(data.chapters.length, 'module')} · ${count(data.theorems.length, 'theorem')}</span>
        <a class="pill-ok" href="progress.html#audit">${icon('check', 13)} 0 sorry</a>
      </div>
      <div class="status-nav">
        <a href="${repo}/blob/main/ROADMAP.md">Roadmap ${icon('north', 13)}</a>
        <a href="${repo}/blob/main/PHASES.md">Phases ${icon('north', 13)}</a>
        <a href="examples.html">Examples</a>
        <a href="#cite">Cite</a>
      </div>
    </div>

    <section class="home-section" id="pillars">
      <div class="section-head">
        <h2>Library pillars</h2>
        ${link(docsIndex, `Browse all ${data.items.length} declarations`)}
      </div>
      <div class="pillar-grid">${grouped.map(([p, mods]) => pillarCard(p, mods, data.files)).join('')}</div>
    </section>

    <section class="home-section" id="featured">
      <div class="section-head">
        <h2>Featured theorem</h2>
        ${link('examples.html#walkthrough', 'Six-outcome walkthrough')}
      </div>
      <div class="featured-split">
        <div class="featured-text">
          <span class="eyebrow">NormalForm.ZeroSum.Minimax</span>
          <h3>Von Neumann’s finite minimax theorem</h3>
          <p>${esc(main.summary)} Proved via Sion’s minimax theorem on compact convex probability simplices.</p>
          <div class="formula-card"><span class="nowrap">(⨆ q, ⨅ p, G.expectedCost p q)</span> = <span class="nowrap">⨅ p, ⨆ q, G.expectedCost p q</span></div>
          <div class="featured-links">
            ${link(page(main), 'Read in API docs')}
            ${link(graph(main), 'Trace proof', 'graph')}
          </div>
        </div>
        ${figure(data)}
      </div>
    </section>

    <section class="home-section" id="contributors">
      <div class="section-head"><h2>Contributors &amp; citation</h2></div>
      <div class="cite-grid" id="cite">
        <div class="cite-info">
          <p>Developed in Lean 4 + Mathlib under the <a href="${repo}/blob/main/LICENSE">${esc(projectMeta.license)} License</a>. See <a href="${repo}/blob/main/CONTRIBUTING.md">CONTRIBUTING.md</a> to get involved.</p>
          <div class="author-grid">${authorChips}</div>
          ${extraMetaNotes.length ? `<p class="cite-note">${extraMetaNotes.join(' · ')}</p>` : ''}
          <p class="cite-note">Machine-readable metadata in <a href="${repo}/blob/main/CITATION.cff">CITATION.cff</a>.</p>
        </div>
        ${codebox('BibTeX', bibtex(), `${repo}/blob/main/CITATION.cff`, 'plain')}
      </div>
    </section>
  </div>`, ['surface'], { isHome: true, path: '', banner: heroBanner() })
}

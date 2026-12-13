import { blueprintIndex, blueprintPdf, count, docsIndex, esc, graph, icon, layout, link, modulePage, page } from './html.mjs'
import { pillarMeta } from './notes.mjs'

const pillarArt = {
  Core: `<path fill="#e1e9ff" stroke="none" d="M36 16h19v19H36z"/>
    <path d="M17 16h38v38H17zM17 35h38M36 16v38"/>
    <path d="M1 25.5h11m-5-5 5 5-5 5M45.5 1v10m-5-5 5 5 5-5"/>
    <circle cx="45.5" cy="25.5" r="4" fill="currentColor"/>`,
  ZeroSum: `<path fill="#e1e9ff" stroke="none" d="M16 14h40v30H16z"/>
    <path d="M16 14h40v30H16zM36 14v30M16 29h40"/>
    <path d="M24 22l24 14M24 36l24-14" stroke-dasharray="3 3"/>
    <circle cx="36" cy="29" r="4" fill="currentColor"/>`,
  Dynamics: `<path d="M14 12h38m-7-6 7 6-7 6m14 1v21m6-7-6 7-6-7m0 14H16m7-6-7 6 7 6M9 40V19m-6 7 6-7 6 7"/>
    <g fill="#e1e9ff"><circle cx="9" cy="12" r="5"/><circle cx="59" cy="12" r="5"/><circle cx="9" cy="47" r="5"/></g>
    <circle cx="59" cy="47" r="5" fill="currentColor"/>`,
  Information: `<circle cx="36" cy="29" r="19" fill="#e1e9ff" stroke="none"/>
    <path d="M10 29c7-11 16-16 26-16s19 5 26 16c-7 11-16 16-26 16S17 40 10 29Z"/>
    <circle cx="36" cy="29" r="7" fill="white"/>
    <circle cx="36" cy="29" r="3" fill="currentColor"/>`,
  Dynamic: `<path fill="#e1e9ff" stroke="none" d="M8 38h14v12H8zm21-15h14v27H29zm21-13h14v40H50z"/>
    <path d="M6 50h60M15 38l21-15 21-13"/>
    <circle cx="15" cy="38" r="3.5" fill="white"/><circle cx="36" cy="23" r="3.5" fill="white"/>
    <circle cx="57" cy="10" r="4" fill="currentColor"/>`,
  MathlibExtras: `<path fill="#e1e9ff" d="m3 40 33-15 33 15-33 15z"/>
    <path d="m3 40 33-15 33 15-33 15zM14 35l33 15m-22-20 33 15M14 45l33-15M25 50l33-15"/>
    <path fill="#f3f6ff" d="m14 23 22-10 22 10-22 10z"/>
    <path d="m25 18 22 10M25 28l22-10"/><path fill="currentColor" d="M25 7 36 2l11 5-11 5z"/>`,
  Examples: `<path fill="#e1e9ff" stroke="none" d="M13 36h23v15H13z"/>
    <path d="M9 4H4v49h5m54 0h5V4h-5M13 21h46M13 36h46M36 6v45"/>
    <g fill="currentColor" stroke="none" font-family="Georgia,serif" font-size="12" text-anchor="middle">
    <text x="24" y="17">1,0</text><text x="48" y="17">0,1</text>
    <text x="24" y="32">0,1</text><text x="48" y="32">1,0</text>
    <text x="24" y="47">2,1</text><text x="48" y="47">2,0</text></g>`,
}

function pillarCard(pillar, mods) {
  const meta = pillarMeta[pillar] ?? { title: pillar, summary: `Lean4Games.${pillar} modules.` }
  const thmCount = mods.reduce((n, m) => n + m.items.filter(d => d.kind === 'Theorem').length, 0)
  const art = pillarArt[pillar]
  const graphHref = thmCount ? `dependencies.html#pillar-${encodeURIComponent(pillar)}` : 'dependencies.html#modules'
  const modLinks = mods.map(m => {
    const short = m.label.includes('.') ? m.label.split('.').slice(1).join('.') : m.label
    return `<a href="${modulePage(m)}">${esc(short)}</a>`
  }).join('')
  return `<section class="pillar-card">
    <div class="pillar-head">
      ${art ? `<svg aria-hidden="true" viewBox="0 0 72 58" width="56" height="45" stroke="currentColor" stroke-width="1.7" fill="none" stroke-linecap="round" stroke-linejoin="round">${art}</svg>` : icon('book', 40)}
      <a class="pillar-graph" href="${graphHref}" title="View ${esc(pillar)} dependency graph">${icon('graph', 16)} Graph</a>
    </div>
    <h3>${esc(meta.title)}</h3>
    <p>${esc(meta.summary)}</p>
    <div class="pillar-mods">${modLinks}</div>
    <small>${count(mods.length, 'module')} <span>·</span> ${count(thmCount, 'theorem')}</small>
  </section>`
}

function figure(data) {
  const mixed = data.byId.get('Lean4Games.Examples.MatchingPennies.uniform_saddle')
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
  const main = data.byId.get('Lean4Games.ZeroSumGame.mixed_minimax')
  const intro = 'Lean4Games is a Lean 4 + Mathlib library for the mathematical foundations of game theory, oriented toward dynamic games, control systems, optimization, and information theory.'
  const grouped = data.pillars.map(pillar => [pillar, data.chapters.filter(m => m.pillar === pillar)])
    .filter(([, mods]) => mods.length)
  const metaLine = `Lean ${data.lean} · Mathlib · ${count(data.chapters.length, 'module')} · ${count(data.theorems.length, 'theorem')} · Zero sorry`
  return layout(data, 'index', 'Game theory, formalized', intro, `
  <div class="hero"><div class="wrap hero-grid">
    <div class="lead">
      <div class="hero-meta">${esc(metaLine)}</div>
      <h1>Game theory,<br><em>formalized.</em></h1>
      <p>${intro}</p>
      <div class="actions">
        <a class="button primary" href="${docsIndex}">${icon('book')} API documentation ${icon('arrow')}</a>
        <a class="button" href="${blueprintIndex}">${icon('layers')} Blueprint</a>
        <a class="button" href="dependencies.html">${icon('graph')} Dependencies</a>
      </div>
      <div class="hero-note">Also available as a printable monograph: ${link(blueprintPdf, 'blueprint.pdf')}</div>
    </div>
    ${figure(data)}
  </div></div>
  <div class="wrap">
    <section class="modules">
      <div class="section-top"><h2>Library pillars</h2>${link(docsIndex, `Browse all ${data.items.length} declarations in docs`)}</div>
      <div class="pillar-grid">${grouped.map(([p, mods]) => pillarCard(p, mods)).join('')}</div>
    </section>
    <section class="feature">
      <div><span class="eyebrow">Featured theorem</span><h2>Von Neumann’s finite minimax theorem</h2>
      <p>${esc(main.summary)} Proved via Sion’s minimax theorem on compact convex probability simplices.</p>${link(page(main), 'Read in API docs')}</div>
      <div class="formula"><div>(⨆ q, ⨅ p, G.expectedCost p q) = ⨅ p, ⨆ q, G.expectedCost p q</div>
      <a href="${graph(main)}">${icon('graph')} Trace the proof</a></div>
    </section>
    <div class="quick">${link('start.html', 'Get started with Lean4Games')}${link(blueprintPdf, 'Read blueprint PDF')}${link('examples.html', 'Browse all worked examples')}${link('progress.html', 'Check library progress')}</div>
  </div>`, ['surface'])
}

import { count, esc, graph, icon, layout, link, modulePage, page } from './html.mjs'

const drawings = {
  'Core.StrategicGame': `<path fill="#e1e9ff" stroke="none" d="M36 16h19v19H36z"/>
    <path d="M17 16h38v38H17zM17 35h38M36 16v38"/>
    <path d="M1 25.5h11m-5-5 5 5-5 5M45.5 1v10m-5-5 5 5 5-5"/>
    <circle cx="45.5" cy="25.5" r="4" fill="currentColor"/>`,
  'Core.TwoPlayer': `<path fill="#e1e9ff" stroke="none" d="M16 14h40v30H16z"/>
    <path d="M16 14h40v30H16zM36 14v30M16 29h40"/>
    <path d="M24 22l24 14M24 36l24-14" stroke-dasharray="3 3"/>
    <circle cx="36" cy="29" r="4" fill="currentColor"/>`,
  'Dynamics.Dominance': `<path fill="#e1e9ff" d="m3 40 33-15 33 15-33 15z"/>
    <path d="m3 40 33-15 33 15-33 15zM14 35l33 15m-22-20 33 15M14 45l33-15M25 50l33-15"/>
    <path fill="#f3f6ff" d="m14 23 22-10 22 10-22 10z"/>
    <path d="m25 18 22 10M25 28l22-10"/><path fill="currentColor" d="M25 7 36 2l11 5-11 5z"/>`,
  'Dynamics.Improvement': `<path d="M14 12h38m-7-6 7 6-7 6m14 1v21m6-7-6 7-6-7m0 14H16m7-6-7 6 7 6M9 40V19m-6 7 6-7 6 7"/>
    <g fill="#e1e9ff"><circle cx="9" cy="12" r="5"/><circle cx="59" cy="12" r="5"/><circle cx="9" cy="47" r="5"/></g>
    <circle cx="59" cy="47" r="5" fill="currentColor"/>`,
  'Examples.MatchingPenniesExit': `<path fill="#e1e9ff" stroke="none" d="M13 36h23v15H13z"/>
    <path d="M9 4H4v49h5m54 0h5V4h-5M13 21h46M13 36h46M36 6v45"/>
    <g fill="currentColor" stroke="none" font-family="Georgia,serif" font-size="12" text-anchor="middle">
    <text x="24" y="17">1,0</text><text x="48" y="17">0,1</text>
    <text x="24" y="32">0,1</text><text x="48" y="32">1,0</text>
    <text x="24" y="47">2,1</text><text x="48" y="47">2,0</text></g>`,
}

function card(m) {
  const counts = ['Theorem', 'Definition', 'Type'].map(kind => {
    const n = m.items.filter(d => d.kind === kind).length
    return n ? count(n, kind.toLowerCase()) : ''
  }).filter(Boolean).slice(0, 2)
  const art = drawings[m.label]
  return `<a class="module-card" href="${modulePage(m)}">
    <div>${art ? `<svg aria-hidden="true" viewBox="0 0 72 58" width="64" height="52" stroke="currentColor" stroke-width="1.7" fill="none" stroke-linecap="round" stroke-linejoin="round">${art}</svg>` : icon('book', 44)}
    ${icon('north', 21)}</div>
    <h3>${esc(m.title ?? m.label)}</h3><p>${esc(m.summary ?? m.name)}</p>
    <small>${counts.join(' <span>·</span> ') || count(m.items.length, 'declaration')}</small></a>`
}

function figure(data) {
  const mixed = data.byId.get('Lean4Games.Examples.MatchingPennies.uniform_saddle')
  return `<button class="figure" type="button" aria-label="Explore the payoff surface" aria-haspopup="dialog">
  <span class="surface"></span>
  <span class="caption"><i>Fig. 1</i> <span>Row payoff surface</span> ${icon('expand', 14)}</span></button>
  <dialog id="plot" aria-labelledby="plot-title">
    <button class="corner" data-close aria-label="Close figure">${icon('close', 22)}</button>
    <h2 id="plot-title">Row payoff surface</h2>
    <p>Leave out Exit in the <a href="examples.html">six-outcome game</a>. Row and Column independently choose Top and Left with probabilities <i>p</i> and <i>q</i>. Row earns one at (Top, Left) and (Bottom, Right), and zero otherwise.</p>
    <div class="preview"></div>
    <div class="sliders"><label>x <input type="range" min="0" max="1" step="0.01" value="0.78"></label>
    <label>y <input type="range" min="0" max="1" step="0.01" value="0.71"></label></div>
    <output></output>
    <p>The expected payoff is <i>u₁ = pq + (1 − p)(1 − q)</i>. The axes use <i>p = sin²(πx/2)</i> and <i>q = sin²(πy/2)</i> to show more detail near the corners.</p>
    <p>Set either slider to 0.5 and move the other. The probability of a match stays at ½. The <a href="${modulePage(mixed.file)}">mixed matching pennies proofs</a> use this probability as the row player’s expected cost.</p>
  </dialog>`
}

export function home(data) {
  const main = data.byId.get('Lean4Games.StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable')
  const intro = 'Lean4Games is a Lean 4 + Mathlib library for the mathematical foundations of game theory, oriented toward dynamic games, control systems, optimization, and information theory.'
  return layout(data, 'index', 'Game theory, formalized', intro, `
  <div class="hero"><div class="wrap hero-grid">
    <div class="lead">
      <h1>Game theory,<br><em>formalized.</em></h1>
      <p>${intro}</p>
      <div class="actions">
        <a class="button primary" href="library.html">Explore library ${icon('arrow')}</a>
        <a class="button" href="dependencies.html">${icon('graph')} Dependency graph</a>
      </div>
    </div>
    ${figure(data)}
  </div></div>
  <div class="wrap">
    <section class="modules">
      <div class="section-top"><h2>Library modules</h2>${link('library.html', 'View all declarations')}</div>
      <div class="cards">${data.chapters.map(card).join('')}</div>
    </section>
    <section class="feature">
      <div><span class="eyebrow">Featured theorem</span><h2>What happens when only one profile survives?</h2>
      <p>${esc(main.summary)}</p>${link(page(main), 'Read the theorem')}</div>
      <div class="formula"><div>∃! σ : G.Profile, G.IsNashEquilibrium σ</div>
      <a href="${graph(main)}">${icon('graph')} Trace the proof</a></div>
    </section>
    <div class="quick">${link('start.html', 'Get started with Lean4Games')}${link('examples.html', 'Walk through the example')}${link('progress.html', 'Check library progress')}</div>
  </div>`, ['surface'])
}

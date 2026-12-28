import { readFileSync } from 'node:fs'
import { blueprintIndex, blueprintPdf, codebox, count, docsIndex, esc, formatDoc, icon, layout, link, modulePage, page, refs, repo, source } from './html.mjs'
import { lakeSnippet, pinNote } from './formalize.mjs'

function surfaceFigure(data) {
  const mixed = data.byId.get('GameTheoryLib.Examples.MatchingPennies.uniform_saddle')
  return `<div class="surface-aside">
    <h3>Mixed subgame surface</h3>
    <p>Drop Exit to inspect the 2×2 expected row payoff surface interactively.</p>
    <button class="figure" type="button" aria-label="Explore the payoff surface" aria-haspopup="dialog">
      <span class="surface"></span>
      <span class="caption"><i>Fig. 1</i> <span>Row payoff surface</span> ${icon('expand', 14)}</span>
    </button>
  </div>
  <dialog id="plot" aria-labelledby="plot-title">
    <button class="corner" data-close aria-label="Close figure">${icon('close', 22)}</button>
    <h2 id="plot-title">Row payoff surface</h2>
    <p>Leave out Exit in the six-outcome game above. Row and Column independently choose Top and Left with probabilities <i>p</i> and <i>q</i>. Row earns one at (Top, Left) and (Bottom, Right), and zero otherwise.</p>
    <div class="preview"></div>
    <div class="sliders"><label>x <input type="range" min="0" max="1" step="0.01" value="0.78"></label>
    <label>y <input type="range" min="0" max="1" step="0.01" value="0.71"></label></div>
    <output></output>
    <p>The expected payoff is <i>u₁ = pq + (1 − p)(1 − q)</i>. The axes use <i>p = sin²(πx/2)</i> and <i>q = sin²(πy/2)</i> to show more detail near the corners.</p>
    <p>Set either slider to 0.5 and move the other. The probability of a match stays at ½. The <a href="${modulePage(mixed.file)}" target="_blank" rel="noopener">mixed matching pennies proofs ${icon('north', 12)}</a> use this probability as the row player’s expected cost.</p>
  </dialog>`
}

export function examples(data) {
  const title = 'Worked examples'
  const intro = 'Concrete games, control benchmarks, and counterexamples.'
  const exampleMods = data.chapters.filter(m => m.pillar === 'Examples')
  const ex = data.files.find(f => f.name === 'GameTheoryLib.Examples.NormalForm.MatchingPenniesExit')
  const rows = ['Top', 'Bottom', 'Exit']
  const result = name => data.byId.get('GameTheoryLib.Examples.MatchingPenniesExit.' + name)
  const steps = [
    [
      ['Start with all six profiles', 'In each round, both players discard actions strictly beaten by another remaining action against every remaining choice of the opponent.', 'payoffs'],
      ['Row keeps only Exit', 'Exit pays two against either column. Top and Bottom pay at most one. Column still compares against all three original rows in this round, so both columns survive.', 'row_after_one'],
      ['Column keeps only Left', 'Against Exit, Left pays one and Right pays zero. Only (Exit, Left) remains. Neither player can profit by deviating, even with access to all the original actions.', 'column_after_two'],
    ],
    [
      ['Start at (Top, Left)', 'Return to the original game. Row earns one and Column earns zero. Column can increase their payoff by choosing Right.'],
      ['Column switches to Right', 'Column goes from zero to one. At (Top, Right), Row can earn one by switching to Bottom or two by choosing Exit.'],
      ['Row switches to Bottom', 'Row takes a profitable move from zero to one, even though Exit would pay more. Column now earns zero.'],
      ['Column switches to Left', 'Column goes from zero to one. At (Bottom, Left), Row can again improve without taking Exit.'],
      ['Row returns to Top', 'Row goes from zero to one. The profile is (Top, Left) again. The same four moves can repeat indefinitely. Neither row move was a best reply.'],
    ],
  ]
  const modCards = exampleMods.map(m => {
    const thms = m.items.filter(d => d.kind === 'Theorem').length
    const defs = m.items.filter(d => d.kind === 'Definition').length
    const counts = [thms ? count(thms, 'theorem') : '', defs ? count(defs, 'definition') : ''].filter(Boolean)
    return `<a class="module-card" href="${modulePage(m)}" target="_blank" rel="noopener">
      <div><code>${esc(m.label).replaceAll('.', '.<wbr>')}</code>${icon('north', 16)}</div>
      <h3>${esc(m.title ?? m.label)}</h3>
      <p>${formatDoc(m.summary ?? m.name)}</p>
      <small>${counts.join(' <span>·</span> ') || count(m.items.length, 'declaration')}</small>
    </a>`
  }).join('')
  return layout(data, 'examples', title, intro, `<div class="wrap page">
    <div class="section-top"><h2>All example modules</h2>${link('dependencies.html#pillar-Examples', 'Examples graph', 'graph')}</div>
    <div class="examples-grid">${modCards}</div>
    <section class="walkthrough" id="walkthrough">
    <h2>Matching pennies with an exit</h2>
    <p class="walk-intro">One profile survives strict dominance elimination, yet players can keep making strictly profitable moves forever. Compare the two processes on the same board.</p>
    <div class="switch" id="modes"><button aria-pressed="true">Elimination</button><button aria-pressed="false">Improvement cycle</button></div>
    <div class="demo">
      <div class="board"><table aria-label="Payoffs by action pair">
        <thead><tr><td></td><th scope="col">Left</th><th scope="col">Right</th></tr></thead>
        <tbody>${data.payoffs.map((row, r) => `<tr><th scope="row">${rows[r]}</th>${row.map(([a,b]) =>
          `<td><span><b>${a}</b>, ${b}</span></td>`).join('')}</tr>`).join('')}</tbody></table>
        <p>Each cell gives the <b>row payoff</b> first, then the column payoff.</p>
      </div>
      <div class="walk"><div aria-live="polite">${steps.map((mode, k) => mode.map(([label, text, id], i) =>
        `<section data-mode="${k}" ${k || i ? 'hidden' : ''}>
        <span class="eyebrow">${k ? 'Move' : 'Round'} ${i} of ${mode.length - 1}</span><h2>${label}</h2><p>${text}</p>
        ${link(page(result(id ?? 'improvement_cycle')), id ? 'Read in API docs' : 'Read the cycle proof in docs', 'code')}</section>`
      ).join('')).join('')}</div>
      <div class="actions"><button class="button" id="previous" disabled>${icon('back')} Back</button>
      <button class="button primary" id="next"><span>Next round</span>${icon('arrow')}</button></div></div>
    </div>
    <div class="columns"><article><h2>Why the cycle matters</h2>
      <p>Elimination reasons about which actions can survive. An improvement path records moves that players actually choose in the original game. Players can keep choosing an action that pays more than their current one even when a better alternative exists.</p>
      <p>The four moves disprove the claim that every sequence of strict improvements must terminate in a dominance-solvable game. They leave open what happens if players always choose a best reply.</p>
      ${link(modulePage(ex), 'Open MatchingPenniesExit in API docs')}</article>
    <aside><h3>Related proofs</h3>${refs(['exit_left_nash', 'solvable', 'unique_nash', 'improvement_cycle', 'no_exit_left_improvement'].map(result))}${surfaceFigure(data)}</aside></div>
    </section>
    </div>`, ['example', 'surface'], { path: 'examples.html' })
}

export function progress(data) {
  const title = 'Library progress'
  const intro = 'Module counts and automated axiom checks.'
  const { theorems, items, chapters } = data
  const total = role => theorems.filter(d => d.file.role === role).length
  const unexpected = items.filter(d => d.unexpected.length)
  const stats = [[total('theory'), 'Library theorems'], [total('example'), 'Example theorems'],
    [total('paper'), 'Paper wrappers'], [items.filter(d => d.kind === 'Definition').length, 'Definitions']]
  const headline = theorems.filter(d => d.audited).length
  const pillars = [...new Set(chapters.map(m => m.pillar))]
  const pillarTitle = id => data.files.find(f => f.label === id)?.title ?? id
  const kinds = ['Theorem', 'Definition', 'Type', 'Instance']
  const totals = list => kinds.map(kind => `<td>${list.filter(d => d.kind === kind).length}</td>`).join('')
  const kindHead = `<th>Theorems</th><th>Definitions</th><th>Types</th><th>Instances</th>`
  return layout(data, 'progress', title, intro, `<div class="wrap page">
    <div class="stats">${stats.map(([n, name]) => `<div><strong>${n}</strong>${name}</div>`).join('')}</div>
    <div class="columns"><article>
    <h2>Formalization by module</h2>
    <p>Across ${count(chapters.length, 'content module')}, the audit includes
      <a href="papers.html">numbered paper results</a> separately from library and example theorems.</p>
    <div class="table-wrap"><table class="audit">
      <thead><tr><th>Pillar</th>${kindHead}</tr></thead>
      <tbody>${pillars.map(p => `<tr><th><a href="docs/GameTheoryLib/${esc(p)}.html" target="_blank" rel="noopener">${esc(pillarTitle(p))}</a></th>${totals(items.filter(d => d.file.pillar === p))}</tr>`).join('')}</tbody></table></div>
    <details class="table-more"><summary>Show all ${count(chapters.length, 'module')}</summary>
    <div class="table-wrap"><table class="audit">
      <thead><tr><th>Module</th>${kindHead}</tr></thead>
      <tbody>${chapters.map(m => `<tr><th><a href="${modulePage(m)}" target="_blank" rel="noopener">${esc(m.label)}</a></th>
        ${totals(m.items)}</tr>`).join('')}</tbody></table></div></details>
    <h2 id="audit">Axiom audit</h2>
    <p>Every declaration in <code>GameTheoryLib</code> (public and private) is automatically checked against Lean’s standard axioms by <code>Audit.lean</code>. In addition, ${headline} of ${count(theorems.length, 'theorem')} have explicit headline <code>#print axioms</code> reports.</p>
    ${unexpected.length ? `<p class="warning">Review unexpected axioms in these declarations.</p>${refs(unexpected)}` :
    `<p class="good">${icon('shield', 20)} No sorryAx or unexpected axioms across ${count(items.length, 'declaration')}.</p>`}
    <noscript><style>.audit-filter { display: none !important } #audit-table tr[hidden] { display: table-row !important }</style></noscript>
    <form class="audit-filter" id="audit-filter" role="search" aria-label="Filter the audit">
      <input type="search" name="q" aria-label="Filter theorems by name" placeholder="Filter by name…" autocomplete="off">
      <select name="pillar" aria-label="Pillar"><option value="">All pillars</option>${pillars.map(p => `<option value="${esc(p)}">${esc(pillarTitle(p))}</option>`).join('')}</select>
      <label><input type="checkbox" name="all"> Include auto-swept theorems</label>
      <output aria-live="polite">${headline} of ${count(theorems.length, 'theorem')}</output>
    </form>
    <div class="table-wrap"><table class="audit" id="audit-table">
    <thead><tr><th>Theorem</th><th>Axioms</th><th>Headline report</th></tr></thead>
    <tbody>${theorems.map(d => `<tr data-p="${esc(d.file.pillar)}"${d.audited ? ' data-h' : ' hidden'}><th><a href="${page(d)}" target="_blank" rel="noopener">${esc(d.title)}</a></th>
      <td><code>${esc(d.axioms.join(', ') || 'None')}</code></td><td>${d.audited ? 'Yes' : 'Auto-swept'}</td></tr>`).join('')}</tbody></table></div>
    </article><aside>
    <h3>Roadmap &amp; blueprint</h3>
    <p>Planned theorems live in the curated blueprint and <code>ROADMAP.md</code> rather than as <code>sorry</code> stubs inside the library.</p>
    ${link(blueprintIndex, 'Open web blueprint')}
    ${link(blueprintPdf, 'Download blueprint.pdf')}
    ${link(`${repo}/blob/main/ROADMAP.md`, 'View ROADMAP.md', 'north')}
    <h3>Check the library</h3>
    <p>Run <code>node check.mjs</code> to build the package, run the full axiom sweep, compile the consumer tests, and verify this catalog.</p>
    ${link('start.html', 'Try the library')}
    ${link(docsIndex, 'Browse API docs')}
    <h3>Build details</h3><p>Lean ${esc(data.lean)}<br>Mathlib</p>
    ${link(source({ path: 'Audit.lean' }), 'Inspect Audit.lean on GitHub', 'north')}
    <h3>Expected axioms</h3>
    <p><code>propext</code> identifies equivalent propositions.</p>
    <p><code>Classical.choice</code> selects an element of an inhabited type.</p>
    <p><code>Quot.sound</code> equates the images of related elements in a quotient.</p>
    </aside></div></div>`, ['progress'], { path: 'progress.html' })
}

export function start(data) {
  const starter = readFileSync(new URL('../../tests/Formalize/Starter.lean', import.meta.url), 'utf8').trimEnd()
  const title = 'Get started'
  const intro = 'Use GameTheoryLib in your own project, or build and check the library itself.'
  return layout(data, 'start', title, intro, `<div class="wrap page">
  <nav class="tracks" aria-label="Two ways to start">
    <a href="#use"><strong>Use it in your project</strong><span>Add GameTheoryLib as a Lean dependency. You need Git and Lean.</span></a>
    <a href="#develop"><strong>Work on the library</strong><span>Clone the repository and run its checks. You also need Node.js.</span></a>
  </nav>
  <div class="columns"><article><h2 id="use">Use GameTheoryLib in your project</h2>
  <p>Install <a href="https://lean-lang.org/install/">Lean via elan</a> and Git. In a new folder, copy our <a href="${source({ path: 'lean-toolchain' })}" target="_blank" rel="noopener"><code>lean-toolchain</code> ${icon('north', 12)}</a> (Lean v${esc(data.lean)}) and save this <code>lakefile.toml</code>. ${pinNote}</p>
  ${codebox('lakefile.toml', lakeSnippet, '', 'plain')}
  <p>Then create <code>MyPaper.lean</code>. This one proves that matching pennies has no pure Nash equilibrium:</p>
  ${codebox('MyPaper.lean', starter)}
  <p>Download the compiled Mathlib files and build. GameTheoryLib itself compiles on the first build, so import one pillar, such as <code>GameTheoryLib.NormalForm</code>, to keep it short:</p>
  ${codebox('Terminal', 'lake exe cache get\nlake build', '', 'plain')}
  <p>Next, follow the worked tutorials in <a href="formalize.html">Formalize your paper</a>.</p>
  <h2 id="develop">Work on the library</h2>
  <p>Install <a href="https://lean-lang.org/install/">Lean via elan</a>, Git, and Node.js 20+. In a fresh checkout, run the verification script with <code>--cache</code> to fetch only the Mathlib modules imported by GameTheoryLib, build the library and examples, run the axiom audit, and check the site:</p>
  ${codebox('Terminal', `node check.mjs --cache`, '', 'plain')}
  <p>For subsequent runs without re-fetching cache, run <code>node check.mjs</code>. Keep the checked-in manifest to use the pinned dependencies.</p>
  <h2>Build API documentation and blueprint locally</h2>
  <p>The API reference under <code>docs/</code> is generated by <code>doc-gen4</code> from the isolated <code>docbuild/</code> subproject (keeping <code>mathlib</code> as the sole direct dependency of <code>GameTheoryLib</code>), and <code>blueprint.pdf</code> compiles from <code>blueprint/src/</code> with standard LaTeX:</p>
  ${codebox('Terminal', `node docbuild/build.mjs\nnode blueprint/build.mjs\nnode website/build.mjs --serve`, '', 'plain')}
  <h2>A tour of the API</h2>
  <p>Import the library and open the <code>GameTheoryLib</code> namespace. The test below exercises dominance solvability, zero-sum saddle points, mixed minimax, and finite-horizon minimax dynamic programming:</p>
  ${codebox('Consumer.lean', readFileSync(new URL('../../tests/Consumer.lean', import.meta.url), 'utf8').trimEnd())}
  <p>Check it with <code>lake env lean -EhasSorry tests/Consumer.lean</code> (pillar-specific API suites also live under <code>tests/</code>).</p></article>
  <aside><h3>In these examples</h3>${refs(['StrategicGame.Improves','StrategicGame.isNashEquilibrium_iff_no_improvement','StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable','ZeroSumGame.isSaddlePoint_iff_isNashEquilibrium','ZeroSumGame.mixed_minimax','DynamicGame.canGuarantee_iff_minimaxValue_le'].map(id => data.byId.get('GameTheoryLib.' + id)))}
  <h3>Documentation</h3><p>Explore every module, signature, instance, and proof cross-reference in the generated <code>doc-gen4</code> API reference.</p>${link(docsIndex, 'Open API docs')}
  <h3>Worked examples</h3><p>Use <code>import GameTheoryLib.Examples</code> to access the worked games and counterexamples.</p>${link('examples.html', 'Explore the games')}
  <h3>Formalized papers</h3><p>Use <code>import GameTheoryLib.Papers</code> to follow results in publication order, or follow the 30-minute guide to formalize your own paper.</p>${link('papers.html', 'Browse papers')}${link('formalize.html', 'Formalize your paper')}</aside>
  </div></div>`, [], { path: 'start.html' })
}

import { codebox, count, esc, head, icon, layout, link, modulePage, page, refs, source } from './html.mjs'

export function examples(data) {
  const title = 'Matching pennies with an exit'
  const intro = 'One profile survives elimination, yet players can keep making profitable moves forever. Compare the two processes on the same board.'
  const ex = data.files.find(f => f.label === 'Examples')
  const rows = ['Top', 'Bottom', 'Exit']
  const result = name => data.byId.get('Lean4Games.Examples.' + name)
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
  return layout(data, 'examples', title, intro, `<div class="wrap page">
    ${head(title, intro)}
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
        ${link(page(result(id ?? 'improvement_cycle')), id ? 'Read the declaration' : 'Read the cycle proof', 'code')}</section>`
      ).join('')).join('')}</div>
      <div class="actions"><button class="button" id="previous" disabled>${icon('back')} Back</button>
      <button class="button primary" id="next"><span>Next round</span>${icon('arrow')}</button></div></div>
    </div>
    <div class="columns"><article><h2>Why the cycle matters</h2>
      <p>Elimination reasons about which actions can survive. An improvement path records moves that players actually choose in the original game. Players can keep choosing an action that pays more than their current one even when a better alternative exists.</p>
      <p>The four moves disprove the claim that every sequence of strict improvements must terminate in a dominance-solvable game. They leave open what happens if players always choose a best reply.</p>
      ${link(modulePage(ex), 'Explore the Examples module')}</article>
    <aside><h3>Related proofs</h3>${refs(['exit_left_nash', 'solvable', 'unique_nash', 'improvement_cycle', 'no_exit_left_improvement'].map(result))}</aside></div>
    </div>`, ['example'])
}

export function progress(data) {
  const title = 'Library progress'
  const intro = 'Phase 1 established a reproducible local package. The counts and axiom lists below come from the compiled Lean declarations.'
  const { theorems, items, chapters } = data
  const main = theorems.filter(d => d.file.label !== 'Examples').length
  const unexpected = items.filter(d => d.unexpected.length)
  const stats = [[chapters.length, 'Content modules'], [main, 'Library theorems'],
    [theorems.length - main, 'Example theorems'], [items.filter(d => d.kind === 'Definition').length, 'Definitions']]
  const audit = theorems.filter(d => d.audited).length
  return layout(data, 'progress', title, intro, `<div class="wrap page">
    ${head(title, intro)}
    <div class="stats">${stats.map(([n, name]) => `<div><strong>${n}</strong>${name}</div>`).join('')}</div>
    <div class="columns"><article>
    <h2>Formalization by module</h2>
    <div class="table-wrap"><table class="audit">
      <thead><tr><th>Module</th><th>Theorems</th><th>Definitions</th><th>Types</th><th>Instances</th></tr></thead>
      <tbody>${chapters.map(m => `<tr><th><a href="${modulePage(m)}">${esc(m.label)}</a></th>
        ${['Theorem','Definition','Type','Instance'].map(kind => `<td>${m.items.filter(d => d.kind === kind).length}</td>`).join('')}</tr>`).join('')}</tbody></table></div>
    <h2 id="audit">Axiom audit</h2>
    <p>Lean reports the axioms used by each proof, including those inherited through its dependencies. The audit file lists ${audit} of ${count(theorems.length, 'theorem')}.</p>
    ${unexpected.length ? `<p class="warning">Review unexpected axioms in these declarations.</p>${refs(unexpected)}` :
    `<p class="good">${icon('shield', 20)} No sorryAx or unexpected axioms across ${count(items.length, 'declaration')}.</p>`}
    <div class="table-wrap"><table class="audit">
    <thead><tr><th>Theorem</th><th>Axioms</th><th>In audit</th></tr></thead>
    <tbody>${theorems.map(d => `<tr><th><a href="${page(d)}">${esc(d.title)}</a></th>
      <td><code>${esc(d.axioms.join(', ') || 'None')}</code></td><td>${d.audited ? 'Yes' : 'No'}</td></tr>`).join('')}</tbody></table></div>
    </article><aside>
    <h3>Phase 1 · Complete</h3>
    <p>A clean checkout built with pinned dependencies. A separate Lean project imported the library and combined the two main results.</p>
    ${link('start.html', 'Try the library')}
    <h3>Build details</h3><p>Lean ${esc(data.lean)}<br>mathlib · EconCSLib</p>
    ${link(source({ name: 'Audit' }), 'Inspect Audit.lean', 'code')}
    <h3>Expected axioms</h3>
    <p><code>propext</code> identifies equivalent propositions.</p>
    <p><code>Classical.choice</code> selects an element of an inhabited type.</p>
    <p><code>Quot.sound</code> equates the images of related elements in a quotient.</p>
    </aside></div></div>`)
}

export function start(data) {
  const title = 'Get started'
  const intro = 'Use Lean4Games in a local checkout with Git and the pinned Lean toolchain.'
  return layout(data, '', title, intro, `<div class="wrap page">${head(title, intro)}
  <div class="columns"><article><h2>Build the package</h2>
  <p>Install <a href="https://lean-lang.org/install/">Lean via elan</a> and Git. From the repository root, fetch the required mathlib cache, build the library with its example, and print the axiom reports.</p>
  ${codebox('Terminal', `lake exe cache get Mathlib.Tactic.Linarith Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Basic
lake build
lake env lean Audit.lean`)}
  <p>Keep the checked-in manifest to use the pinned dependencies. Compare the printed names with the <a href="progress.html#audit">axiom table</a>.</p>
  <h2>Combine the theorems</h2>
  <p>In a file at the project root, begin with a traditional import. The two main results together show that exactly one profile has no outgoing improvement.</p>
  ${codebox('Example.lean', `import Lean4Games

example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Fintype (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, Lean4Games.Improves G σ τ := by
  simpa only [Lean4Games.isNash_iff_no_improvement] using
    Lean4Games.existsUnique_nash_of_dominanceSolvable h`)}
  <p>Save as <code>Example.lean</code> and check it with <code>lake env lean Example.lean</code>. For a separate consumer project, see the repository README.</p></article>
  <aside><h3>In this proof</h3>${refs(['Improves','isNash_iff_no_improvement','existsUnique_nash_of_dominanceSolvable'].map(id => data.byId.get('Lean4Games.' + id)))}
  <h3>Worked example</h3><p>Use <code>import Lean4Games.Examples</code> to access the game and its proofs.</p>${link('examples.html', 'Explore the game')}</aside>
  </div></div>`)
}

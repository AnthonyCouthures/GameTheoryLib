import { readFileSync } from 'node:fs'
import { codebox, esc, formatDoc, icon, layout, link, page, refs, repo, source } from './html.mjs'
import { shareBox } from './share.mjs'

function readTutorial(file) {
  return readFileSync(new URL(`../../tests/Formalize/${file}`, import.meta.url), 'utf8').trimEnd()
}

function decl(data, id) {
  const item = data.byId.get(id)
  if (!item) throw new Error('Missing tutorial API declaration: ' + id)
  return item
}

function declLink(data, id, label) {
  const item = decl(data, id)
  return `<a href="${page(item)}" target="_blank" rel="noopener"><code>${esc(label ?? item.name)}</code> ${icon('north', 12)}</a>`
}

/** Shared two-option switcher for the Papers top-level tab (`papers.html` and `formalize.html`). */
export function papersSwitch(active) {
  const tabs = [
    ['papers', 'papers.html', 'Formalized papers'],
    ['formalize', 'formalize.html', 'Formalize your paper'],
  ]
  return `<nav class="switch section-switch" aria-label="Papers section">${tabs.map(([id, href, label]) =>
    `<a href="${href}"${id === active ? ' aria-current="page"' : ''}>${esc(label)}</a>`).join('')}</nav>`
}

const modelRows = [
  ['Normal-form (N players)', 'GameTheoryLib.StrategicGame', 'StrategicGame', 'Payoff (max)', 'Nash equilibria, dominance, potential, smoothness, CCE'],
  ['Two-player & Stackelberg', 'GameTheoryLib.TwoPlayerGame', 'TwoPlayerGame', 'Payoff (max)', 'Bimatrix/continuous games, leader–follower commitment'],
  ['Zero-sum games', 'GameTheoryLib.ZeroSumGame', 'ZeroSumGame', 'Cost (min / max)', 'Pure saddles, mixed minimax (von Neumann / Sion)'],
  ['Congestion & routing', 'GameTheoryLib.CongestionGame', 'CongestionGame', 'Cost (min)', 'Rosenthal potential, affine 5/2 PoA & 8/5 PoS'],
  ['Per-player constraints / VIs', 'GameTheoryLib.ConstrainedGame', 'ConstrainedGame', 'Payoff (max)', 'Rosen concavity, monotone variational inequalities'],
  ['Dynamic & LQ control', 'GameTheoryLib.DynamicGame', 'DynamicGame', 'Cost (min)', 'Feedback Nash, minimax DP, invariance, coupled Riccati'],
  ['Extensive-form trees', 'GameTheoryLib.ExtensiveGame', 'ExtensiveGame', 'Payoff (max)', 'Perfect recall, Kuhn’s theorem, backward induction, SPE'],
  ['Static teams', 'GameTheoryLib.StaticTeam', 'StaticTeam', 'Cost (min)', 'Radner person-by-person optimality'],
  ['Statistical experiments', 'GameTheoryLib.Experiment', 'Experiment', 'Risk (min)', 'Blackwell garbling, Bayes and minimax risk'],
  ['Persuasion & cheap talk', 'GameTheoryLib.PersuasionGame', 'PersuasionGame', 'Payoff (max)', 'Value of Bayesian persuasion, cheap-talk equilibria'],
  ['Discounted repeated games', 'GameTheoryLib.RepeatedGame', 'RepeatedGame', 'Payoff (max)', 'One-shot deviations, Nash reversion, penal codes, folk theorems'],
  ['Public monitoring games', 'GameTheoryLib.PublicGame', 'PublicGame', 'Payoff (max)', 'PPE self-generation, Blackwell order, public monitoring folk theorem'],
  ['Private monitoring games', 'GameTheoryLib.PrivateGame', 'PrivateGame', 'Payoff (max)', 'Belief-free equilibria, strong self-generation, marginal order'],
  ['Vector-payoff repeated games', 'GameTheoryLib.VectorGame', 'VectorGame', 'Vector target', 'Blackwell approachability for convex targets and B-sets'],
  ['One-sided incomplete info', 'GameTheoryLib.IncompleteInfoGame', 'IncompleteInfoGame', 'Cost (min / max)', 'Aumann–Maschler finite and uniform value theorem'],
  ['Stochastic games (N players)', 'GameTheoryLib.StochasticGame', 'StochasticGame', 'Payoff (max)', 'Markov potential games, gradient play, stochastic folk theorems'],
  ['Zero-sum stochastic games', 'GameTheoryLib.ZeroSumStochasticGame', 'ZeroSumStochasticGame', 'Cost (min / max)', 'Discounted Shapley contraction, stationary saddles'],
  ['Mean field games', 'GameTheoryLib.MeanFieldGame', 'MeanFieldGame', 'Payoff (max)', 'Population flows, monotone existence, finite-N ε-Nash'],
  ['Coalitional (TU) games', 'GameTheoryLib.CoalitionalGame', 'CoalitionalGame', 'Worth (max)', 'Core, Bondareva–Shapley, Shapley value & axioms'],
  ['Population dynamics', 'GameTheoryLib.PopulationGame', 'PopulationGame', 'Payoff (max)', 'ESS, contractive games, replicator dynamics'],
]

const tutorials = [
  {
    id: 'tutorial-nash',
    num: '2',
    time: '6 min',
    navTitle: 'Custom game & Nash',
    title: 'Define a custom game and verify Nash equilibria',
    teaser: 'Named discrete actions with decide, plus a continuous Cournot duopoly over ℝ.',
    file: 'CustomGameNash.lean',
    intro: 'Model both a finite game with named domain actions and a continuous parametric Cournot duopoly (unconstrained real outputs `q₁, q₂ : ℝ`), then characterize all pure Nash equilibria using the same library predicate.',
    notes: [
      'Define domain-specific actions with a plain <code>inductive</code> type and <code>deriving DecidableEq</code> instead of encoding actions as integers.',
      '<code>TwoPlayerGame.isNashEquilibrium_iff</code> reduces the dependent <code>StrategicGame.IsNashEquilibrium</code> condition to two plain unilateral inequalities.',
      'Finite games close with <code>cases</code> + <code>decide</code>; unconstrained continuous payoffs over <code>ℝ</code> close symbolically for all parameters with <code>nlinarith [sq_nonneg ...]</code> (use <code>ConstrainedGame</code> when nonnegativity or other per-player constraints are needed).',
    ],
    apis: [
      'GameTheoryLib.TwoPlayerGame',
      'GameTheoryLib.StrategicGame.IsNashEquilibrium',
      'GameTheoryLib.TwoPlayerGame.isNashEquilibrium_iff',
    ],
  },
  {
    id: 'tutorial-stackelberg',
    num: '3',
    time: '6 min',
    navTitle: 'Stackelberg commitment',
    title: 'Verify a Stackelberg equilibrium and the value of commitment',
    teaser: 'First-mover advantage on ℝ, plus optimistic vs. pessimistic tie-breaking.',
    file: 'StackelbergCommitment.lean',
    intro: 'Turn the Cournot duopoly into a leader–follower game over `ℝ` to prove the first-mover advantage, then inspect a finite deterrence game where follower indifference splits the optimistic and pessimistic commitment values.',
    notes: [
      'Core predicates (<code>IsFollowerBestResponse</code>, <code>IsStackelbergEquilibrium</code>, and <code>nash_payoff_le</code>) require no finiteness assumptions, so continuous games work directly.',
      'When the follower has a unique best response (<code>∃!</code>), <code>IsFollowerBestResponse.isStackelbergResponse</code> discharges both tie-breaking rules at once.',
      'On finite nonempty action types, <code>payoff_eq_stackelbergValue</code> turns an equilibrium proof into an exact equality for <code>stackelbergValue</code> under either <code>.optimistic</code> or <code>.pessimistic</code> ties.',
    ],
    apis: [
      'GameTheoryLib.TieBreaking',
      'GameTheoryLib.TwoPlayerGame.IsFollowerBestResponse',
      'GameTheoryLib.TwoPlayerGame.IsStackelbergEquilibrium',
      'GameTheoryLib.TwoPlayerGame.IsStackelbergEquilibrium.nash_payoff_le',
      'GameTheoryLib.TwoPlayerGame.stackelbergValue',
      'GameTheoryLib.TwoPlayerGame.IsStackelbergEquilibrium.payoff_eq_stackelbergValue',
    ],
  },
  {
    id: 'tutorial-poa',
    num: '4',
    time: '6 min',
    navTitle: 'Price of Anarchy',
    title: 'Prove a Price of Anarchy bound via smoothness',
    teaser: 'Out-of-the-box 5/2 affine congestion PoA, plus a custom (λ, μ)-smoothness template.',
    file: 'PriceOfAnarchy.lean',
    intro: 'Get the classical `5/2` Price of Anarchy, `8/5` Price of Stability, and `ε`-CCE bounds out of the box for any affine congestion network, or prove custom `(λ, μ)`-smoothness directly on a `StrategicGame`.',
    notes: [
      'For any <code>CongestionGame</code> with latencies <code>a · load + b</code> (<code>a, b ≥ 0</code>), proving <code>HasAffineCosts</code> immediately unlocks pure Nash PoA (<code>5/2</code>), PoS (<code>8/5</code>), and <code>ε</code>-CCE bounds.',
      'Outside congestion games, write a <code>StrategicGame</code> with <code>payoff = -cost</code> and prove <code>IsSmooth</code> once; <code>IsSmoothAt.le_of_isNashEquilibrium</code> and <code>mul_iConvexComb_le_of_isApproxCCE</code> handle the rest.',
      'Keep an eye on the sign convention: <code>StrategicGame.socialCost</code> sums <code>-G.payoff σ i</code> so payoff-maximizing strategic games align cleanly with cost-minimization objectives.',
    ],
    apis: [
      'GameTheoryLib.CongestionGame',
      'GameTheoryLib.CongestionGame.HasAffineCosts',
      'GameTheoryLib.CongestionGame.HasAffineCosts.socialCost_le_of_isNashEquilibrium',
      'GameTheoryLib.CongestionGame.HasAffineCosts.exists_isNashEquilibrium_socialCost_le',
      'GameTheoryLib.CongestionGame.HasAffineCosts.iConvexComb_socialCost_le',
      'GameTheoryLib.StrategicGame.IsSmooth',
      'GameTheoryLib.StrategicGame.IsSmoothAt.le_of_isNashEquilibrium',
      'GameTheoryLib.StrategicGame.IsSmoothAt.mul_iConvexComb_le_of_isApproxCCE',
    ],
  },
  {
    id: 'tutorial-noregret',
    num: '5',
    time: '6 min',
    navTitle: 'No-regret learning',
    title: 'Prove a no-regret bound and bridge to CCE and Price of Anarchy',
    teaser: 'Chain horizon-tuned Hedge regret into ε-CCE and a smooth-game cost bound.',
    file: 'NoRegretLearning.lean',
    intro: 'Normalize payoffs into `[-1, 0]` so `deviationLoss` lies in `[0, 1]`, apply horizon-tuned Hedge to bound each player’s external regret, and feed that bound into GameTheoryLib’s empirical CCE and smooth-game PoA theorems.',
    notes: [
      '<code>NoRegret.externalRegret_hedge_tuned_le</code> proves the finite-time bound <code>√(T log |Aᵢ| / 2)</code> for any loss stream in <code>[0, 1]</code>.',
      '<code>StrategicGame.isApproxCCE_of_externalRegret_le</code> lifts per-player average regret bounds straight to an <code>ε</code>-coarse correlated equilibrium of the empirical joint play.',
      '<code>StrategicGame.IsSmoothAt.mul_sum_iConvexComb_le</code> combines per-player regret with <code>(λ, μ)</code>-smoothness to bound the total expected cost over <code>T</code> rounds; dividing by <code>T</code> bounds the time average.',
    ],
    apis: [
      'GameTheoryLib.NoRegret.hedge',
      'GameTheoryLib.NoRegret.externalRegret',
      'GameTheoryLib.NoRegret.externalRegret_hedge_tuned_le',
      'GameTheoryLib.StrategicGame.deviationLoss',
      'GameTheoryLib.StrategicGame.isApproxCCE_of_externalRegret_le',
      'GameTheoryLib.StrategicGame.IsSmoothAt.mul_sum_iConvexComb_le',
    ],
  },
  {
    id: 'tutorial-dynamic',
    num: '6',
    time: '6 min',
    navTitle: 'Dynamic feedback Nash',
    title: 'Verify a feedback Nash equilibrium in a dynamic state-space game',
    teaser: 'Multi-stage Bellman recursion and history-dependent deviation verification with DynamicGame.',
    file: 'DynamicFeedbackNash.lean',
    intro: 'Go beyond static normal-form games: define a two-stage state-space `DynamicGame`, verify its one-step Bellman value recursion, and prove that a state-feedback policy is Nash at every on- and off-path history.',
    notes: [
      '<code>DynamicGame</code> separates state dynamics (<code>transition</code>), running <code>stageCost</code>, and <code>terminalCost</code> — costs are minimized natively.',
      '<code>DynamicGame.costToGo_eq_of_feedback</code> proves that following a feedback policy realizes your proposed value function from every history.',
      '<code>DynamicGame.isFeedbackNash_of_stageNash</code> lifts stage-wise Nash checks into full feedback Nash optimality against arbitrary history-dependent deviations.',
    ],
    apis: [
      'GameTheoryLib.DynamicGame',
      'GameTheoryLib.DynamicGame.costToGo_eq_of_feedback',
      'GameTheoryLib.DynamicGame.IsFeedbackNash',
      'GameTheoryLib.DynamicGame.isFeedbackNash_of_stageNash',
    ],
  },
]

// The deployed site shows the commit it was built from, so that the file works when pasted.
// Other builds keep a placeholder, because their commits may not exist in the main repository.
const built = process.env.GITHUB_REPOSITORY === new URL(repo).pathname.slice(1) && process.env.GITHUB_REF === 'refs/heads/main'
const commit = built ? process.env.GITHUB_SHA : 'COMMIT'

const history = link(`${repo}/commits/main`, 'GameTheoryLib commit history')
export const pinNote = built
  ? `It pins the version shown on this site. Newer versions are in the ${history}.`
  : `Replace <code>COMMIT</code> with a SHA from the ${history}.`

export const lakeSnippet = `name = "MyPaper"
defaultTargets = ["MyPaper"]

[[require]]
name = "GameTheoryLib"
git = "https://github.com/GameTheoryLib/GameTheoryLib"
rev = "${commit}"  # a commit SHA of GameTheoryLib, not of your own repository

[[lean_lib]]
name = "MyPaper"
moreLeanArgs = ["-EhasSorry"]`

const agentPromptSnippet = `Formalize Theorem 1 of attached_paper.pdf in Lean 4 using GameTheoryLib.
Work in MyPaper.lean in my downstream repository. Pin a GameTheoryLib commit
and use its public API. Keep the paper's model, notation, local lemmas,
numbered claims and source notes in this project.

First read AGENTS.md at the root of GameTheoryLib (in a project that depends
on it: .lake/packages/GameTheoryLib/AGENTS.md) for its game models, sign
rules and Mathlib conventions. Do not edit the library, and skip the steps
meant for its contributors (PHASES.md, ROADMAP.md, Audit.lean, check.mjs).

Workflow:
1. Map the paper's model to the closest existing structure in GameTheoryLib
   (StrategicGame, TwoPlayerGame, CongestionGame, DynamicGame, ExtensiveGame,
   StaticTeam, MeanFieldGame, CoalitionalGame, PopulationGame, etc. — search
   the library before defining any new structure).
2. Propose the Lean definitions and theorem statements first, AND add a
   small concrete \`example\` instantiating your definitions (non-vacuity
   sanity check) before proving anything.
3. Prove each needed premise or state it as an explicit Lean hypothesis.
   Mark the result conditional in the notes and report if a premise remains
   unproved. List excluded items and reasons. Never add an axiom to fill a gap.
   Flag independently reusable results for separate library PRs.
4. Prove with zero sorry, verify with \`lake env lean -EhasSorry\` and
   \`#print axioms\`, and keep the file self-contained for a blind LaTeX audit.
5. Finish by applying the main theorem to the concrete example from step 2,
   which shows that its hypotheses can hold together.
6. Write \`paper.json\` and \`BLIND_AUDIT.md\` in the paper's own mathematical
   notation (short Lean names only in parentheses / witness footers so referees
   can read the PDF without knowing Lean; paraphrase statements rather than
   copy-pasting paywalled prose). Distinguish discrepancies (\`fixed\` /
   \`counterexample\`) from strengthenings (\`strengthening\`, weaker hypotheses)
   and routine omitted cases (\`omitted_case\`); for any counterexample, state
   the exact failing inequality/claim; record explicit \`modelingAssumptions\`
   beyond the paper, short \`leanSnippet\` excerpts, and a \`provenance\` block
   (\`auditDate\`, \`paperVersion\`, \`formalizerModel\`, \`blindAuditModel\`,
   \`humanReviewedBy\`, \`nonVacuityWitness\` from step 5, and \`license\`); in
   \`BLIND_AUDIT.md\`, introduce every Lean identifier in plain math first (e.g.
   "Firm 1 (\`row\`)") so referees can read it without opening the \`.lean\` file.
   Then generate all human deliverables (so \`#print axioms\` is machine-extracted):
   \`lake env lean --run .lake/packages/GameTheoryLib/scripts/paper-report/InspectPaper.lean MyPaper MyPaper inspect.json\`
   \`node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs --manifest paper.json --inspect inspect.json --audit BLIND_AUDIT.md --out .\``

const reportSnippet = `# 1. Extract the Lean dependency graph + axiom audit from your compiled root module
lake env lean --run \\
  .lake/packages/GameTheoryLib/scripts/paper-report/InspectPaper.lean \\
  MyPaper MyPaper inspect.json

# 2. Generate README.md, dep_graph.html, dep_graph.svg, dep_graph.dot, AUDIT_REPORT.html, AUDIT_REPORT.tex
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \\
  --manifest paper.json \\
  --inspect inspect.json \\
  --audit BLIND_AUDIT.md \\
  --out .

# 3. Optional: compile a referee-ready PDF (or open AUDIT_REPORT.html -> Print / Save PDF)
pdflatex AUDIT_REPORT.tex && pdflatex AUDIT_REPORT.tex`

const axiomSnippet = `-- Verify your headline theorem uses only Lean's standard axioms
-- (propext, Classical.choice, Quot.sound) and zero sorry.
#print axioms MyPaper.main_theorem`

function stepFooter(prev, next) {
  return `<div class="guide-footer">${prev
    ? `<a class="button" href="#${prev.id}" data-step-target="${prev.id}">${icon('back', 15)} Back: ${esc(prev.navTitle)}</a>`
    : '<span></span>'}${next
    ? `<a class="button primary" href="#${next.id}" data-step-target="${next.id}">Next: ${esc(next.navTitle)} ${icon('arrow', 15)}</a>`
    : `<a class="button primary" href="papers.html">Browse formalized papers ${icon('arrow', 15)}</a>`}</div>`
}

function renderStep(step, prev, next) {
  return `<details class="guide-step" id="${step.id}" name="formalize-step">
    <summary class="guide-summary">
      <span class="guide-num">${esc(step.num)}</span>
      <span class="guide-title-wrap">
        <span class="guide-title">${esc(step.title)}</span>
        <span class="guide-teaser">${esc(step.teaser)}</span>
      </span>
      <span class="guide-time">${esc(step.time)}</span>
    </summary>
    <div class="guide-body">
      ${step.body}
      ${stepFooter(prev, next)}
    </div>
  </details>`
}

export function formalize(data) {
  const title = 'Formalize your paper'
  const intro = 'Build your paper in a separate Lean project. Work with a coding agent and review the mathematics in LaTeX, or follow the Lean tutorials yourself.'

  const modelTable = `<div class="table-wrap" tabindex="0" role="region" aria-label="Game models"><table class="audit guide-table" aria-labelledby="model-picker">
    <thead><tr><th scope="col">Paper setting</th><th scope="col">Lean structure</th><th scope="col">Sign</th><th scope="col">Ready-to-use theorems</th></tr></thead>
    <tbody>${modelRows.map(([setting, id, label, sign, summary]) => `<tr>
      <th scope="row">${esc(setting)}</th>
      <td>${declLink(data, id, label)}</td>
      <td><small>${esc(sign)}</small></td>
      <td>${esc(summary)}</td>
    </tr>`).join('')}</tbody></table></div>`

  const setupStep = {
    id: 'setup',
    num: '1',
    time: '5 min',
    navTitle: 'Setup & game models',
    title: 'Connect GameTheoryLib and pick your game model',
    teaser: 'Minimal lakefile.toml setup, sign conventions, fast pillar imports, and the core game structures.',
    body: `<p>Every Lean tutorial below is verified on CI with <code>lake env lean -EhasSorry</code> under <code>tests/Formalize/</code>. To start your own paper repository, copy <a href="${source({ path: 'lean-toolchain' })}" target="_blank" rel="noopener"><code>lean-toolchain</code> ${icon('north', 12)}</a> (Lean v${esc(data.lean)}), save the <code>lakefile.toml</code> below alongside <code>MyPaper.lean</code>, and run <code>lake exe cache get</code> before <code>lake build</code>. ${pinNote}</p>
      ${codebox('lakefile.toml', lakeSnippet, '', 'plain')}
      <div class="guide-note">
        <strong>Sign convention &amp; fast builds:</strong> <code>payoff</code> fields maximize (higher is better), while <code>cost</code>, <code>loss</code>, and <code>risk</code> fields minimize (lower is better). Note that <code>lake exe cache get</code> downloads the precompiled files for <em>all of Mathlib</em>, which is large, while <code>GameTheoryLib</code> compiles locally on first build — import a single pillar umbrella (such as <code>GameTheoryLib.NormalForm</code>, <code>GameTheoryLib.Dynamic</code>, or <code>GameTheoryLib.Repeated.NoRegret</code>) instead of the full root <code>GameTheoryLib</code> to keep builds fast.
      </div>
      <details class="guide-sub">
        <summary id="model-picker">Core game models in GameTheoryLib</summary>
        <p>Pick the structure closest to your paper. Bridges such as <code>TwoPlayerGame.toStrategicGame</code> and <code>CongestionGame.toStrategicGame</code> connect specialized models back to general theorems.</p>
        ${modelTable}
      </details>`,
  }

  const tutorialSteps = tutorials.map(t => {
    const code = readTutorial(t.file)
    const fileUrl = source({ path: `tests/Formalize/${t.file}` })
    const apiItems = t.apis.map(id => decl(data, id))
    return {
      id: t.id,
      num: t.num,
      time: t.time,
      navTitle: t.navTitle,
      title: t.title,
      teaser: t.teaser,
      body: `<p>${formatDoc(t.intro)}</p>
        <ul class="guide-list">${t.notes.map(n => `<li>${n}</li>`).join('')}</ul>
        ${codebox(t.file, code, fileUrl)}
        <div class="guide-refs"><h4>Library declarations used</h4>${refs(apiItems)}</div>`,
    }
  })

  const nextSteps = {
    id: 'next-steps',
    num: '7',
    time: 'Bonus',
    navTitle: 'Full paper workflow',
    title: 'From scratchpad to a formalized paper',
    teaser: 'Axiom checks, common Lean 4 gotchas, and submitting your paper project.',
    body: `<p>Compile with <code>-EhasSorry</code> and check the axioms of each reported theorem. Review its hypotheses against the paper, including any extra assumptions you needed.</p>
      ${codebox('Check axioms', axiomSnippet, '', 'lean')}
      <h4>Common Lean 4 gotchas</h4>
      <ul class="guide-list">
        <li><strong>Annotate numeric binders:</strong> write <code>0 &lt; (T : ℝ)</code> or <code>Set.Icc (0 : ℝ) 1</code> so Lean does not default numerals to <code>ℕ</code>.</li>
        <li><strong>Universe alignment in <code>TwoPlayerGame</code>:</strong> <code>toStrategicGame</code> expects both action types in the same universe (<code>Type u</code>); <code>Bool</code>, <code>Fin n</code>, <code>ℝ</code>, and standard <code>inductive</code> types all live in <code>Type 0</code>.</li>
        <li><strong><code>decide</code> vs. arithmetic tactics:</strong> use <code>cases</code> + <code>decide</code> for small finite types and <code>linarith</code> / <code>nlinarith</code> / <code>ring</code> / <code>positivity</code> for parametric real-valued models.</li>
      </ul>
      <h4>Publish your paper</h4>
      <p>Build and audit the paper in its own repository. Link each numbered result to its Lean statement and record the edition, any corrections, conditional claims and exclusions. <a href="#share">Submit the project or request a listing</a> at a specific commit. See the ${link(`${repo}/blob/main/website/README.md#adding-a-formalized-paper`, 'website checklist')}.</p>`,
  }

  const manualSteps = [setupStep, ...tutorialSteps, nextSteps]

  return layout(data, 'papers', title, intro, `<div class="wrap page">
    <div class="papers-top-row">${papersSwitch('formalize')}<a class="button primary" href="#share">Submit a paper ↓</a></div>
    <div class="paper-layout">
      <aside class="paper-index guide-index" aria-label="Guide sections">
        <a href="#paper-scope"><span>§</span>Project scope</a>
        <h2 class="paper-group">Part I · With an agent</h2>
        <a href="#agents"><span>I</span>Coding agents &amp; provers</a>
        <a href="#report-outputs"><span>II</span>Audit report &amp; blueprint</a>
        <a href="#share"><span>III</span>Publish &amp; archive</a>
        <h2 class="paper-group">Part II · Write Lean yourself</h2>
        ${manualSteps.map(s => `<a href="#${s.id}"><span>${esc(s.num)}</span>${esc(s.navTitle)}</a>`).join('')}
        <a class="paper-extra" href="papers.html">Formalized papers</a>
        <a class="paper-extra" href="start.html">Local setup</a>
      </aside>
      <div class="paper-results guide-parts">
        <section class="guide-part" id="paper-scope">
          <div class="guide-part-head"><h2>Where does each result belong?</h2></div>
          <div class="guide-card">
            <p>Start every new paper, including a foundational one, in a downstream project in your own repository or ${link('https://github.com/GameTheoryLib/papers', 'GameTheoryLib/papers')}. <a href="#setup" data-step-target="setup">Pin a GameTheoryLib commit</a> and import its public API.</p>
            <ul class="guide-list">
              <li><strong>Keep the paper together.</strong> Define specialized models, notation, helper lemmas and numbered theorems in your project. Explain how your model relates to the library’s definitions.</li>
              <li><strong>Contribute reusable work separately.</strong> Propose game-independent mathematics in <code>MathlibExtras/</code>, reusable game theory in its owning pillar and worked games in <code>Examples/</code>. After merge, update your pin and rebuild.</li>
              <li><strong>State unproved premises explicitly.</strong> If a proof needs convergence of a process you have yet to formalize, make convergence a Lean hypothesis and label the result conditional. Never introduce an axiom to close the gap.</li>
              <li><strong>Explain exclusions.</strong> List material outside the proof, such as unused simulations, with a reason for each omission.</li>
            </ul>
            <p>The <code>GameTheoryLib.Papers</code> import is frozen to two legacy maps, <a href="papers.html#CMOP11">Candogan2011</a> and <a href="papers.html#MS96b">MondererShapley1996b</a>. See the ${link(`${repo}/blob/main/ARCHITECTURE.md#paper-formalizations`, 'paper architecture policy')}.</p>
          </div>
        </section>
        <section class="guide-part" id="agents">
          <div class="guide-part-head">
            <span class="guide-eyebrow">Part I · No Lean required</span>
            <h2>Formalize with a coding agent or open-source Lean prover</h2>
          </div>
          <div class="guide-card">
            <p>A coding agent can write the Lean code and translate the formal definitions and statements back into <strong>plain LaTeX</strong>. Lean checks each proof against its formal statement. Compare the translation with the paper to catch missing hypotheses, changes in notation and differences in scope.</p>
            <h3>Pick your model or agent stack</h3>
            <div class="table-wrap" tabindex="0" role="region" aria-label="Agent stacks"><table class="audit guide-table">
              <thead><tr><th scope="col">Option</th><th scope="col">Examples</th><th scope="col">Best for</th></tr></thead>
              <tbody>
                <tr>
                  <th scope="row">General coding agents</th>
                  <td>Claude Code, Codex, Antigravity, Cursor, Gemini CLI</td>
                  <td>Reading your PDF/LaTeX, mapping definitions onto <code>GameTheoryLib</code>, and iterating across files with shell or Lean LSP tools.</td>
                </tr>
                <tr>
                  <th scope="row">Open-source agents &amp; open-weight LLMs</th>
                  <td>OpenCode, Aider, Cline, or Continue running DeepSeek, Qwen, GLM, or Llama (locally via Ollama / vLLM or hosted)</td>
                  <td>Reproducible, self-hosted, or low-cost formalization workflows with full control over data and model weights.</td>
                </tr>
                <tr>
                  <th scope="row">Lean 4 &amp; Mathlib-trained provers</th>
                  <td>Open-source provers trained on Mathlib4 &amp; Lean compiler feedback (<strong>DeepSeek-Prover-V2</strong>, <strong>Goedel-Prover</strong>, <strong>Kimina-Prover</strong>), plus Mathlib-native <strong>LeanDojo / ReProver</strong> and <strong>Lean Copilot</strong></td>
                  <td>Premise selection inside Mathlib, subgoal decomposition, and discharging tricky individual tactic goals directly in Lean.</td>
                </tr>
              </tbody>
            </table></div>
            <p>Before choosing a prover, check which Lean versions it supports: some lag behind the Lean v${esc(data.lean)} used here.</p>
            <h3>Point your agent at GameTheoryLib</h3>
            <p>The repository ships with ${link(`${repo}/blob/main/AGENTS.md`, 'AGENTS.md')} documenting our pillar layout, Mathlib conventions, sign rules, and verification commands. Pair a general agent (to structure files and reuse <code>GameTheoryLib</code>) with a fast single-file check (<code>lake env lean -EhasSorry MyPaper.lean</code>) or Lean LSP diagnostics, and start with a prompt like this:</p>
            ${codebox('Starter prompt', agentPromptSnippet, '', 'plain')}
            <div class="guide-note">
              <strong>4-point verification checklist (no Lean reading required):</strong>
              <ol class="guide-list" style="margin-bottom:0">
                <li><strong>Blind LaTeX audit:</strong> open a <em>fresh</em> agent session <strong>without</strong> your paper, pass it <em>only</em> the <code>.lean</code> file, and ask it to reconstruct the definitions and theorem statements in exact LaTeX — then diff that against your paper.</li>
                <li><strong>Non-vacuity witness:</strong> confirm the file includes a concrete <code>example</code> that <em>applies the main theorem</em> to a specific game, proving its hypotheses can hold together (ruling out <code>False → …</code>).</li>
                <li><strong>Zero <code>sorry</code> &amp; standard axioms:</strong> check that <code>lake env lean -EhasSorry</code> passes and <code>#print axioms</code> reports only <code>propext</code>, <code>Classical.choice</code>, and <code>Quot.sound</code>.</li>
                <li><strong>Provenance &amp; license:</strong> record the paper edition audited, the AI models used for formalization vs. blind audit, human review status, and an open-source <code>LICENSE</code> (e.g. Apache-2.0 or MIT).</li>
              </ol>
            </div>
            <div class="guide-note">
              <strong>Real-world examples:</strong> See <a href="papers.html#SVMB26">Sântejudean et al. (2026)</a> (<code>dapd-lean</code>, caught 4 flaws with machine-checked counterexamples) and <a href="papers.html#VMLM18">Varma et al. (2018)</a> (<code>marketing-duopoly-lean</code>, full blind LaTeX audit) under <a href="papers.html#external">Standalone community papers</a>.
            </div>
            <div class="guide-footer">
              <span></span>
              <a class="button" href="#report-outputs" data-step-target="report-outputs">Next: Audit report &amp; blueprint ${icon('arrow', 15)}</a>
            </div>
          </div>
        </section>

        <section class="guide-part" id="report-outputs">
          <div class="guide-part-head">
            <span class="guide-eyebrow">Human-readable deliverables · No Lean required to read</span>
            <h2>Audit report, findings &amp; interactive blueprint graph</h2>
          </div>
          <div class="guide-card">
            <p>A silent <code>lake build</code> exit code is opaque to coauthors and referees. Every repository that depends on <code>GameTheoryLib</code> already ships our zero-dependency report toolkit under <code>.lake/packages/GameTheoryLib/scripts/paper-report/</code> — run it once to turn your formalization into shareable, referee-ready outputs:</p>
            <ul class="guide-list">
              <li><strong>Interactive Blueprint Dependency Graph (<code>dep_graph.html</code>, <code>dep_graph.svg</code> &amp; <code>dep_graph.dot</code>):</strong> full-screen pan/zoom blueprint graph matching <code>GameTheoryLib</code>’s own blueprint (rectangles for definitions, ellipses for theorems, directional hover highlighting, search, <em>Human titles</em> toggle, and click-to-open KaTeX statement modals).</li>
              <li><strong>Interactive single-file <code>AUDIT_REPORT.html</code>:</strong> verification certificate, embedded blueprint graph, calm <strong>Audit Findings</strong> cards separating <em>discrepancies / counterexamples</em> from <em>strengthenings</em> and <em>routine omitted cases</em> (with copy-pasteable LaTeX fixes and collapsible Lean snippets), <strong>Modeling Assumptions &amp; What Lean Does Not Check</strong>, collapsible <strong>Blind LaTeX Audit</strong> appendix, verbatim <code>#print axioms</code>, and <strong>Audit Provenance &amp; AI Disclosure</strong>.</li>
              <li><strong>Referee-ready <code>AUDIT_REPORT.tex</code> (→ PDF):</strong> typeset verification certificate with provenance, TikZ blueprint graph with visual legend, styled finding cards, modeling scope box, zebra-striped summary table, and Lean declaration appendix (written in the paper’s own notation).</li>
              <li><strong>Scannable GitHub <code>README.md</code>:</strong> <code>0 sorry</code> / axiom / license badges, scorecard, provenance summary, clickable <code>dep_graph.svg</code>, and linked paper-to-Lean map (plus automatic <code>.nojekyll</code> for GitHub Pages).</li>
            </ul>
            ${codebox('Generate report from any paper repo', reportSnippet, '', 'plain')}
            <div class="guide-note">
              <strong>Live examples &amp; copyright hygiene:</strong> Point your agent at ${link(`${repo}/tree/main/scripts/paper-report/sample`, 'scripts/paper-report/sample/')} or the live archive template ${link('https://github.com/GameTheoryLib/papers/tree/main/papers/MS96b', 'GameTheoryLib/papers/papers/MS96b')} to mirror the exact <code>paper.json</code> schema. Phrase statements in your own mathematical wording (or via the Blind LaTeX Audit) rather than copy-pasting verbatim paragraphs or figures from paywalled PDFs.
            </div>
            <div class="guide-footer">
              <div style="display:flex;gap:10px;flex-wrap:wrap">
                <a class="button primary" href="sample-report.html" target="_blank" rel="noopener">MS96b Audit Report ${icon('north', 14)}</a>
                <a class="button" href="sample-dep-graph.html" target="_blank" rel="noopener">MS96b Blueprint ${icon('north', 14)}</a>
                <a class="button" href="cmop11-report.html" target="_blank" rel="noopener">CMOP11 Audit Report ${icon('north', 14)}</a>
                <a class="button" href="cmop11-dep-graph.html" target="_blank" rel="noopener">CMOP11 Blueprint ${icon('north', 14)}</a>
              </div>
              <a class="button" href="#setup" data-step-target="setup">Prefer to write Lean yourself? Start Part II ${icon('arrow', 15)}</a>
            </div>
          </div>
        </section>

        <section class="guide-part" id="manual">
          <div class="guide-part-head">
            <span class="guide-eyebrow">Part II · ~30-minute hands-on track</span>
            <h2>Write Lean yourself (one step at a time)</h2>
            <p class="guide-intro">Open any step below — all five Lean files are verified on CI with <code>-EhasSorry</code> under <code>tests/Formalize/</code>.</p>
          </div>
          <div class="guide-steps">
            ${manualSteps.map((step, i) => renderStep(step, manualSteps[i - 1], manualSteps[i + 1])).join('')}
          </div>
        </section>
        ${shareBox()}
      </div>
    </div>
  </div>`, ['formalize'], { path: 'formalize.html' })
}

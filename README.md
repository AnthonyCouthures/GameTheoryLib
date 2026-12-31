# GameTheoryLib

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460552.svg)](https://doi.org/10.5281/zenodo.25460552)

**GameTheoryLib** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, with emphasis on **dynamic games, control systems,
optimization, and information theory**.

Explore the hosted site at **[gametheorylib.org](https://gametheorylib.org/)**
([API docs](https://gametheorylib.org/docs/),
[blueprint](https://gametheorylib.org/blueprint/),
[formalized papers](https://gametheorylib.org/papers.html),
[formalize your paper](https://gametheorylib.org/formalize.html),
[dependency graph](https://gametheorylib.org/dependencies.html)).

The [research plan](PHASES.md) covers normal-form games (zero-sum, potential,
Stackelberg, variational inequalities, harmonic decomposition, and continuous
games), dynamic games and LQ control, decentralized teams and strategic
communication, extensive-form game trees, repeated/stochastic/monitoring and
learning games, mean field games, coalitional games, and population games. Each
subphase pairs a theorem with an example and readings from
[REFERENCES.md](REFERENCES.md). See [ARCHITECTURE.md](ARCHITECTURE.md) for the
representation-first pillar architecture, [ROADMAP.md](ROADMAP.md) for
milestones, and [CONTRIBUTING.md](CONTRIBUTING.md) to get involved.

## Quick start

With Git, [Lean via elan](https://lean-lang.org/install/) and Node.js 20 or
newer, run the full check from the repository root:

```sh
node check.mjs --cache   # first run: fetches only the Mathlib modules we import
node check.mjs           # subsequent runs
```

No `npm install` is needed. `node check.mjs` checks module/style conventions,
builds the library, examples and papers with `--wfail` and `-EhasSorry`, runs the
whole-package axiom sweep in [Audit.lean](Audit.lean), compiles the public-import
quickstart [tests/Consumer.lean](tests/Consumer.lean) and pillar suites under
`tests/`, generates the local `website/catalog.json` snapshot from Lean,
and runs the website test suite (use `--jobs N` to cap parallel Lean checks).

The [toolchain](lean-toolchain) pins Lean `v4.36.0` and
[Mathlib `v4.36.0`](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)
as the sole direct dependency. Keep [lake-manifest.json](lake-manifest.json) in
place and reserve `lake update` for deliberate dependency updates.

## Explore locally

Run `node website/build.mjs --serve` (or double-click [serve.bat](serve.bat) on
Windows) to preview the landing page, interactive pillar-filtered dependency
graph, worked examples, formalized papers and axiom audit locally. To also generate the compact
`doc-gen4` API reference (`/docs/`) and printable monograph (`blueprint.pdf`)
locally, run `node docbuild/build.mjs` and `node blueprint/build.mjs` first.
See [website/README.md](website/README.md) for details.

## Formalized papers

- The [Candogan et al. (2011) map](GameTheoryLib/Papers/Candogan2011.lean)
  follows all 37 numbered results and examples in the journal on the
  [papers page](https://gametheorylib.org/papers.html#CMOP11), with
  [source notes](plans/CMOP11-errata.md) and a companion section for footnote 7
  and the preprint's Pareto result.
- The [Monderer & Shapley (1996) map](GameTheoryLib/Papers/MondererShapley1996b.lean)
  follows all 5 numbered/named results and remarks of *Fictitious Play Property
  for Games with Identical Interests* on the
  [papers page](https://gametheorylib.org/papers.html#MS96b), with
  [source notes](plans/MS96b-errata.md) documenting the three-player bound
  counterexample to eq. (1.6), the missing tie-breaking rule in Remark 2, and
  the counterexample to FPPS invariance under increasing utility transformations
  in Remark 3.

```lean
import GameTheoryLib.Papers

#check GameTheoryLib.Papers.Candogan2011.theorem4_1
#check GameTheoryLib.Papers.Candogan2011.Companion.theorem5_9
#check GameTheoryLib.Papers.MondererShapley1996b.theoremA
#check GameTheoryLib.Papers.MondererShapley1996b.remark1
```

Paper wrappers have their own theorem count and stay outside the root import.

Corrections to other papers and books are in the notes on
[the translation of Bondareva (1963)](plans/Bon63-errata.md), on the core,
[Christodoulou and Koutsoupias (2005)](plans/CK05-errata.md), on the price of
anarchy,
[Geist et al. (2022)](plans/GPL22-errata.md), on mean field games,
[Kamenica and Gentzkow (2011)](plans/KG11-errata.md), on Bayesian persuasion,
[Lasaulce and Tembine (2011)](plans/LT11-errata.md), on power control and
submodular games,
[Leonardos et al. (2022)](plans/LOPP22-errata.md), on Markov potential games,
[Maschler, Solan and Zamir (2020)](plans/MSZ20-errata.md), on approachability
and incomplete information,
[Mertikopoulos and Zhou (2019)](plans/MZ19-errata.md), on learning,
[Monderer and Shapley (1996)](plans/MS96-errata.md), on potential games,
[Muller et al. (2022)](plans/MER22-errata.md), on finitely many players,
[Sandholm (2015)](plans/San15-errata.md), on evolutionary stability,
[the 1965 memorandum of Shapley](plans/Sha67-errata.md), on balanced sets,
[the 1971 report of Shapley](plans/Sha71-errata.md), on convex games,
[the 1999 preprint of Ui (2000)](plans/Ui00-errata.md), on Shapley values and
potential games,
[Voorneveld (2000)](plans/Voo00-errata.md), on best-response potentials, and
[Voorneveld and Norde (1996)](plans/VN97-errata.md), on ordinal potentials.

## Library structure

```lean
import GameTheoryLib

open GameTheoryLib
```

`import GameTheoryLib` brings in all reusable theory pillars (see
[PHASES.md](PHASES.md) for current phase status), each with its own standalone
umbrella import (`GameTheoryLib.MathlibExtras`, `GameTheoryLib.NormalForm`,
`GameTheoryLib.NormalForm.ZeroSum`, `GameTheoryLib.Dynamic`,
`GameTheoryLib.Information`, `GameTheoryLib.Repeated`,
`GameTheoryLib.ExtensiveForm`, `GameTheoryLib.ExtensiveForm.ZeroSum`,
`GameTheoryLib.MeanField`, `GameTheoryLib.Coalitional`, and
`GameTheoryLib.Population`). Worked games and counterexamples live separately behind `import GameTheoryLib.Examples`. See
[ARCHITECTURE.md](ARCHITECTURE.md) and the
[API docs](https://gametheorylib.org/docs/) for the full module tree.

- **[NormalForm](GameTheoryLib/NormalForm.lean)** (including
  [Potential](GameTheoryLib/NormalForm/Potential.lean),
  [ZeroSum](GameTheoryLib/NormalForm/ZeroSum.lean), and
  [Decomposition](GameTheoryLib/NormalForm/Decomposition.lean)):
  strategic, two-player, zero-sum, mixed, correlated, coarse correlated,
  constrained, and Stackelberg games; existence theorems of Nash and Glicksberg, dominance elimination, improvement
  dynamics, exact / weighted / ordinal / best-response / pseudo-potential and
  congestion games, smoothness and price of anarchy, concave and monotone
  variational inequalities, harmonic games and Hodge decomposition, quadratic
  saddles, and Sion / von Neumann minimax theorems.
- **[Dynamic](GameTheoryLib/Dynamic.lean)** (including
  [LQ](GameTheoryLib/Dynamic/LQ.lean)):
  finite-horizon state-space games, causal observations and policy-lifting
  refinements, worst-case guarantees, minimax dynamic programming, feedback
  Nash verification, controlled invariance, reachability, invariance covers,
  and zero-sum / coupled non-zero-sum LQ Riccati feedback laws, with
  solvability conditions.
- **[ExtensiveForm](GameTheoryLib/ExtensiveForm.lean)** (including
  [BoardGame](GameTheoryLib/ExtensiveForm/BoardGame.lean) and
  [ZeroSum](GameTheoryLib/ExtensiveForm/ZeroSum.lean)):
  finite game trees with chance moves and information sets, normal-form
  reduction, behavioral strategies, perfect recall and Kuhn's theorem, backward
  induction, subgame-perfect equilibria, pure saddle values, the history-tree
  bridge to feedback Nash, and Zermelo's theorem for board games.
- **[Information](GameTheoryLib/Information.lean)** (including
  [Teams](GameTheoryLib/Information/Teams.lean),
  [Experiments](GameTheoryLib/Information/Experiments.lean), and
  [Communication](GameTheoryLib/Information/Communication.lean)):
  static decentralized teams with Radner optimality, statistical experiments
  with Blackwell comparison for Bayes and minimax risk, the converse
  for Bayes risk with finite states and signals, Bayesian
  persuasion, and cheap talk.
- **[Repeated](GameTheoryLib/Repeated.lean)** (including
  [Discounted](GameTheoryLib/Repeated/Discounted.lean),
  [PublicMonitoring](GameTheoryLib/Repeated/PublicMonitoring.lean),
  [PrivateMonitoring](GameTheoryLib/Repeated/PrivateMonitoring.lean),
  [Stochastic](GameTheoryLib/Repeated/Stochastic.lean),
  [StochasticFolk](GameTheoryLib/Repeated/StochasticFolk.lean),
  [Approachability](GameTheoryLib/Repeated/Approachability.lean),
  [IncompleteInformation](GameTheoryLib/Repeated/IncompleteInformation.lean),
  [NoRegret](GameTheoryLib/Repeated/NoRegret.lean), and
  [Learning](GameTheoryLib/Repeated/Learning.lean)):
  discounted repeated games (one-shot deviations, Nash reversion, optimal
  penal codes and folk theorems for pure and mixed minmax without public
  randomization), perfect public equilibria under noisy monitoring,
  self-generation, Blackwell comparison with public correlation, half-space
  bounds, Hausdorff limits and the public monitoring folk theorem,
  belief-free equilibria under private monitoring, two-player strong
  self-generation and comparison of marginal experiments,
  discounted zero-sum stochastic games
  (Shapley contraction and stationary mixed saddles), values of stationary
  policies with any number of players, existence of stationary mixed Nash
  policies (Fink's theorem), deterministic Nash policies and a rate
  for independent gradient play in Markov potential games, pure self-generation
  and folk theorems for communicating stochastic games, finite-time Hedge
  and dual averaging regret bounds, coarse correlated and zero-sum empirical
  play, price of anarchy under no-regret play, convergence of dual averaging
  and fictitious play in games, Blackwell's approachability theorem for convex
  targets and for B-sets, and the theorem of Aumann and Maschler on repeated
  games with one informed player.
- **[MeanField](GameTheoryLib/MeanField.lean)**:
  discrete-time mean field games, population flows, exact and approximate
  equilibria, existence for continuous payoffs and transitions,
  variational-inequality and potential characterizations, uniqueness for monotone
  payoffs, games with one decision time as population games,
  finite-population $\varepsilon$-Nash bounds, and
  best-reply averaging rates.
- **[Coalitional](GameTheoryLib/Coalitional.lean)**:
  games with transferable utility and the module they form, imputations, the
  core, domination, the Shapley value with its axioms and the potential of Hart
  and Mas-Colell, exact potential games as games whose payoffs are Shapley
  values, convex games, and the Bondareva–Shapley theorem.
- **[Population](GameTheoryLib/Population.lean)**:
  games in large populations, existence of Nash equilibria, evolutionarily stable states and their
  characterizations, equilibria of contractive games, logit equilibria, and the replicator dynamics
  with global solutions, iterated elimination of dominated actions and
  convergence to stable states.
- **[MathlibExtras](GameTheoryLib/MathlibExtras.lean)**:
  reusable convex-simplex, Bochner-integral, Hoeffding, trajectory-measure,
  first-order, Frank–Wolfe, metric-projection, pseudoinverse, graph-flow /
  Helmholtz, mirror-map, entropy, variational-inequality, Schur-complement, and
  quadratic-optimization lemmas with no game-theoretic semantics.
- **[Examples](GameTheoryLib/Examples.lean)** (organized by pillar under
  [NormalForm](GameTheoryLib/Examples/NormalForm.lean),
  [Dynamic](GameTheoryLib/Examples/Dynamic.lean),
  [ExtensiveForm](GameTheoryLib/Examples/ExtensiveForm.lean),
  [Information](GameTheoryLib/Examples/Information.lean),
  [Repeated](GameTheoryLib/Examples/Repeated.lean),
  [MeanField](GameTheoryLib/Examples/MeanField.lean),
  [Coalitional](GameTheoryLib/Examples/Coalitional.lean), and
  [Population](GameTheoryLib/Examples/Population.lean)):
  worked benchmarks and counterexamples paired with each research subphase;
  browse them on the [examples page](https://gametheorylib.org/examples.html).

### Worked example: matching pennies with an exit

Each cell gives the row player's payoff first. `Exit` strictly dominates `Top`
and `Bottom`; once both disappear, `Left` strictly dominates `Right`, leaving
**(Exit, Left)** as the unique pure Nash equilibrium — yet the four cells of
the original 2×2 subgame form a cycle of strictly improving unilateral moves:

| Row action | Left | Right |
|---|---:|---:|
| Top | (1, 0) | (0, 1) |
| Bottom | (0, 1) | (1, 0) |
| Exit | **(2, 1)** | (2, 0) |

```text
(Top, Left)     → (Top, Right)
     ↑                  ↓
(Bottom, Left)  ← (Bottom, Right)
```

## Use GameTheoryLib in another project

Copy [lean-toolchain](lean-toolchain) into your downstream project and add
`GameTheoryLib` to `lakefile.toml` (replacing `COMMIT` with a commit SHA from
`git rev-parse HEAD`, run in a clone of GameTheoryLib):

```toml
[[require]]
name = "GameTheoryLib"
git = "https://github.com/GameTheoryLib/GameTheoryLib"
rev = "COMMIT"
```

See [tests/Consumer.lean](tests/Consumer.lean) for a minimal downstream usage
example checked on every CI run, and the
[Formalize your paper](https://gametheorylib.org/formalize.html) guide
(verified under `tests/Formalize/`) for worked tutorials on custom games,
Nash and Stackelberg equilibria, Price of Anarchy, no-regret bounds, and
dynamic feedback Nash equilibria.

## Verification

- **No unfinished proofs:** [lakefile.toml](lakefile.toml) passes `-EhasSorry`
  to every `GameTheoryLib` target.
- **Whole-package axiom sweep:** [Audit.lean](Audit.lean) walks every `.lean`
  file under `GameTheoryLib/` and verifies that every declaration (public and
  private) uses only Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), and prints explicit reports for headline theorems.

## License and citation

Licensed under the [Apache License 2.0](LICENSE) (matching Mathlib). If you use
GameTheoryLib in research, please cite it using [CITATION.cff](CITATION.cff)
(DOI: [10.5281/zenodo.25460552](https://doi.org/10.5281/zenodo.25460552)).

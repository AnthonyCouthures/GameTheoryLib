# GameTheoryLib

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460552.svg)](https://doi.org/10.5281/zenodo.25460552)

**GameTheoryLib** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, with emphasis on **dynamic games, control systems,
optimization, and information theory**.

Explore the hosted site at **[gametheorylib.org](https://gametheorylib.org/)**
([API docs](https://gametheorylib.org/docs/),
[blueprint](https://gametheorylib.org/blueprint/),
[dependency graph](https://gametheorylib.org/dependencies.html)).

The [research plan](PHASES.md) covers normal-form games (zero-sum, potential,
Stackelberg, variational inequalities, and harmonic decomposition), dynamic
games, quadratic and decentralized control, stochastic/repeated and strategic
communication games, and extensive-form games. Each subphase pairs a theorem
with an example and readings from [REFERENCES.md](REFERENCES.md). See
[ARCHITECTURE.md](ARCHITECTURE.md) for the representation-first pillar
architecture, [ROADMAP.md](ROADMAP.md) for milestones, and
[CONTRIBUTING.md](CONTRIBUTING.md) to get involved.

## Quick start

With Git, [Lean via elan](https://lean-lang.org/install/) and Node.js 20 or
newer, run the full check from the repository root:

```sh
node check.mjs --cache   # first run: fetches only the Mathlib modules we import
node check.mjs           # subsequent runs
```

No `npm install` is needed. `node check.mjs` checks module/style conventions,
builds the library and examples with `--wfail` and `-EhasSorry`, runs the
whole-package axiom sweep in [Audit.lean](Audit.lean), compiles the public-import
quickstart [tests/Consumer.lean](tests/Consumer.lean) and pillar suites under
`tests/`, verifies [website/catalog.json](website/catalog.json) against Lean,
and runs the website test suite (use `--jobs N` to cap parallel Lean checks).

The [toolchain](lean-toolchain) pins Lean `v4.36.0` and
[Mathlib `v4.36.0`](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)
as the sole direct dependency. Keep [lake-manifest.json](lake-manifest.json) in
place and reserve `lake update` for deliberate dependency updates.

## Explore locally

Run `node website/build.mjs --serve` (or double-click [serve.bat](serve.bat) on
Windows) to preview the landing page, interactive pillar-filtered dependency
graph, worked examples, and axiom audit locally. To also generate the compact
`doc-gen4` API reference (`/docs/`) and printable monograph (`blueprint.pdf`)
locally, run `node docbuild/build.mjs` and `node blueprint/build.mjs` first.
See [website/README.md](website/README.md) for details.

## Library structure

```lean
import GameTheoryLib

open GameTheoryLib
```

`import GameTheoryLib` brings in all reusable theory pillars (Phases 0–4, 5A, 5C–5D, 6A–6C, and 7A),
each with its own standalone umbrella import (`GameTheoryLib.MathlibExtras`,
`GameTheoryLib.NormalForm`, `GameTheoryLib.NormalForm.ZeroSum`,
`GameTheoryLib.Dynamic`, `GameTheoryLib.Information`, `GameTheoryLib.Repeated`,
`GameTheoryLib.ExtensiveForm`, `GameTheoryLib.ExtensiveForm.ZeroSum` and
`GameTheoryLib.MeanField`). Worked games and
counterexamples live separately behind `import GameTheoryLib.Examples`.

- **NormalForm** ([GameTheoryLib.NormalForm](GameTheoryLib/NormalForm.lean):
  [Basic](GameTheoryLib/NormalForm/Basic.lean),
  [TwoPlayer](GameTheoryLib/NormalForm/TwoPlayer.lean),
  [MixedStrategy](GameTheoryLib/NormalForm/MixedStrategy.lean),
  [Constrained](GameTheoryLib/NormalForm/Constrained.lean),
  [Dominance](GameTheoryLib/NormalForm/Dominance.lean),
  [Improvement](GameTheoryLib/NormalForm/Improvement.lean),
  [Potential](GameTheoryLib/NormalForm/Potential.lean),
  [ExactPotential](GameTheoryLib/NormalForm/ExactPotential.lean),
  [PotentialConstructions](GameTheoryLib/NormalForm/PotentialConstructions.lean),
  [WeightedPotential](GameTheoryLib/NormalForm/WeightedPotential.lean),
  [OrdinalPotential](GameTheoryLib/NormalForm/OrdinalPotential.lean),
  [BestResponsePotential](GameTheoryLib/NormalForm/BestResponsePotential.lean),
  [Congestion](GameTheoryLib/NormalForm/Congestion.lean),
  [Stackelberg](GameTheoryLib/NormalForm/Stackelberg.lean),
  [ConcaveVI](GameTheoryLib/NormalForm/ConcaveVI.lean),
  [ConcavePotential](GameTheoryLib/NormalForm/ConcavePotential.lean),
  [CrossDerivative](GameTheoryLib/NormalForm/CrossDerivative.lean),
  [ApproximateImprovement](GameTheoryLib/NormalForm/ApproximateImprovement.lean), plus
  [NormalForm.ZeroSum](GameTheoryLib/NormalForm/ZeroSum.lean):
  [SaddlePoint](GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean),
  [MixedStrategy](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean),
  [Minimax](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean),
  [Stackelberg](GameTheoryLib/NormalForm/ZeroSum/Stackelberg.lean)):
  strategic, two-player, cost-form zero-sum, mixed, constrained, and Stackelberg
  games; iterated strict dominance, unilateral improvement paths, exact / ordinal /
  generalized ordinal potential convergence, the four-cycle test for exact
  potentials and ways to build them, weighted potentials, the weak-cycle test for
  ordinal potentials, best-response and pseudo-potentials, Rosenthal's congestion
  potential, variational-inequality existence/uniqueness on Hilbert spaces, equilibria
  as maximizers of concave potentials, the cross-derivative test, approximate
  equilibria, saddle-point
  interchangeability, mixed best-response support criteria, and Sion / von Neumann
  minimax theorems.
- **Dynamic** ([GameTheoryLib.Dynamic](GameTheoryLib/Dynamic.lean):
  [Defs](GameTheoryLib/Dynamic/Defs.lean),
  [Observation](GameTheoryLib/Dynamic/Observation.lean),
  [Invariance](GameTheoryLib/Dynamic/Invariance.lean),
  [InvariantCover](GameTheoryLib/Dynamic/InvariantCover.lean),
  [Guarantees](GameTheoryLib/Dynamic/Guarantees.lean),
  [Minimax](GameTheoryLib/Dynamic/Minimax.lean),
  [FeedbackNash](GameTheoryLib/Dynamic/FeedbackNash.lean),
  [LQ](GameTheoryLib/Dynamic/LQ.lean),
  [Reachability](GameTheoryLib/Dynamic/Reachability.lean)):
  finite-horizon trajectories and costs to go, causal observations and
  policy-lifting refinements, worst-case guarantee monotonicity, minimax dynamic
  programming and feedback saddles, feedback Nash verification, zero-sum
  Riccati feedback and disturbance attenuation, controlled invariance,
  safety, reachability, and noiseless invariance covers. For two controllers
  with separate quadratic costs, the [coupled Riccati equations](GameTheoryLib/Dynamic/LQ/CoupledRiccati.lean)
  give a [feedback Nash equilibrium](GameTheoryLib/Dynamic/LQ/NashVerification.lean)
  under symmetric weights, strict convexity in each player's action and
  invertibility of the joint response matrix at each step. Neither player
  can improve by deviating after any history.
- **[ExtensiveForm](GameTheoryLib/ExtensiveForm.lean)** covers
  [finite game trees](GameTheoryLib/ExtensiveForm/Basic.lean) with chance moves
  and information sets. The [normal-form reduction](GameTheoryLib/ExtensiveForm/NormalForm.lean)
  preserves expected terminal payoffs and both pure and mixed Nash equilibria.
  [Kuhn's theorem](GameTheoryLib/ExtensiveForm/Kuhn.lean) identifies mixed and
  [behavioral strategies](GameTheoryLib/ExtensiveForm/Behavioral.lean) under
  [perfect recall](GameTheoryLib/ExtensiveForm/PerfectRecall.lean).
  With perfect information, [backward induction](GameTheoryLib/ExtensiveForm/BackwardInduction.lean)
  yields a pure [subgame-perfect equilibrium](GameTheoryLib/ExtensiveForm/Subgame.lean)
  and, in zero-sum games, [pure saddle values](GameTheoryLib/ExtensiveForm/ZeroSum/SaddlePoint.lean)
  after every history. [History trees](GameTheoryLib/ExtensiveForm/FeedbackNash.lean)
  connect subgame perfection to feedback Nash. The [entry](GameTheoryLib/Examples/EntryDeterrence.lean)
  and [centipede](GameTheoryLib/Examples/Centipede.lean) games show how
  off-path choices distinguish Nash equilibria from subgame-perfect ones.
- **[Information](GameTheoryLib/Information.lean)** models [static teams](GameTheoryLib/Information/Teams/Defs.lean)
  whose agents choose rules based on private signals. [Radner optimality](GameTheoryLib/Information/Teams/Radner.lean)
  shows when checking one agent at a time certifies a global minimum.
  The result allows binding constraints on rules and signals of probability zero.
  For [statistical experiments](GameTheoryLib/Information/Experiments/Defs.lean),
  [Blackwell comparison](GameTheoryLib/Information/Experiments/Blackwell.lean)
  shows that garbling a signal cannot reduce optimal Bayes or minimax risk.
  The proof works for arbitrary alphabets with finitely supported laws.
- **[Repeated](GameTheoryLib/Repeated.lean)** covers discounted zero-sum
  [stochastic games](GameTheoryLib/Repeated/Shapley.lean) (Shapley contraction
  and [stationary mixed saddles](GameTheoryLib/Repeated/Optimality.lean)) and
  [no-regret learning](GameTheoryLib/Repeated/NoRegret.lean) (finite-time
  [Hedge](GameTheoryLib/Repeated/NoRegret/Hedge.lean) regret bounds,
  [coarse correlated equilibria](GameTheoryLib/Repeated/NoRegret/CoarseCorrelated.lean),
  and [empirical zero-sum saddle gaps](GameTheoryLib/Repeated/NoRegret/ZeroSum.lean)).
- **MeanField** ([GameTheoryLib.MeanField](GameTheoryLib/MeanField.lean):
  [Defs](GameTheoryLib/MeanField/Defs.lean),
  [Flow](GameTheoryLib/MeanField/Flow.lean),
  [Variational](GameTheoryLib/MeanField/Variational.lean)):
  discrete-time mean field games, the flow generated by a policy, exact and
  approximate equilibria, and equilibrium as a variational inequality over flows.
- **MathlibExtras** ([GameTheoryLib.MathlibExtras](GameTheoryLib/MathlibExtras.lean):
  [StdSimplex](GameTheoryLib/MathlibExtras/StdSimplex.lean),
  [FirstOrder](GameTheoryLib/MathlibExtras/FirstOrder.lean),
  [MetricProjection](GameTheoryLib/MathlibExtras/MetricProjection.lean),
  [PiL2](GameTheoryLib/MathlibExtras/PiL2.lean),
  [QuadraticOptimization](GameTheoryLib/MathlibExtras/QuadraticOptimization.lean),
  [SchurComplement](GameTheoryLib/MathlibExtras/SchurComplement.lean),
  [VariationalInequality](GameTheoryLib/MathlibExtras/VariationalInequality.lean)):
  reusable convex-simplex, concave first-order optimality, quadratic minimization,
  block matrix, Hilbert metric projection, and contracting projected-step lemmas.
- **Examples** ([GameTheoryLib.Examples](GameTheoryLib/Examples.lean)):
  worked games and counterexamples covering pure/mixed matching pennies,
  quadratic minimax thresholds, two-route congestion,
  [exact potentials of symmetric two-by-two games](GameTheoryLib/Examples/PotentialPrisonersDilemma.lean),
  [the max-cut game](GameTheoryLib/Examples/MaxCut.lean),
  [a weighted potential without an exact one](GameTheoryLib/Examples/WeightedPrisonersDilemma.lean),
  [games separating the three kinds of potential](GameTheoryLib/Examples/PotentialClasses.lean),
  [a pseudo-potential game with a best-response cycle](GameTheoryLib/Examples/PseudoPotentialCycle.lean),
  Stackelberg commitment and tie-breaking, coupled quadratic VIs,
  [Cournot competition](GameTheoryLib/Examples/Cournot.lean),
  [a strictly concave potential with many equilibria](GameTheoryLib/Examples/ConcavePotentialTies.lean),
  [bilinear games with symmetric influence](GameTheoryLib/Examples/BilinearGame.lean),
  [bounded payoffs with an unbounded ordinal potential](GameTheoryLib/Examples/UnboundedPotential.lean),
  sign cancellation, move-order gaps,
  backup-power feedback Nash, controlled invariance covers,
  [sharp two-stage attenuation](GameTheoryLib/Examples/ScalarLQ.lean),
  [scalar feedback Nash with unequal effort penalties](GameTheoryLib/Examples/ScalarLQNash.lean),
  [estimation from private bits](GameTheoryLib/Examples/TeamEstimation.lean),
  [a nonconvex team](GameTheoryLib/Examples/NonconvexTeam.lean),
  [optimal error after degrading a binary sensor](GameTheoryLib/Examples/BinarySensor.lean),
  [sequential entry deterrence](GameTheoryLib/Examples/EntryDeterrence.lean),
  [imperfect recall](GameTheoryLib/Examples/ImperfectRecall.lean),
  [a population that spreads over two sites](GameTheoryLib/Examples/TwoSites.lean), and
  [MatchingPenniesExit](GameTheoryLib/Examples/MatchingPenniesExit.lean).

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
`git rev-parse HEAD`):

```toml
[[require]]
name = "GameTheoryLib"
git = "https://github.com/hassanmunif/GameTheoryLib"
rev = "COMMIT"
```

See [tests/Consumer.lean](tests/Consumer.lean) for a minimal downstream usage
example checked on every CI run.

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

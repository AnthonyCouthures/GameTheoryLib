# Lean4Games

**Lean4Games** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, with emphasis on **dynamic games, control systems,
optimization, and information theory**.

The [research plan](PHASES.md) covers normal-form games (zero-sum, potential,
Stackelberg, variational inequalities, and harmonic decomposition), dynamic
games, quadratic and decentralized control, stochastic/repeated and strategic
communication games, and extensive-form games. Each subphase pairs a theorem
with an example and readings from [REFERENCES.md](REFERENCES.md). See
[ARCHITECTURE.md](ARCHITECTURE.md) for the target representation-first pillar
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
import Lean4Games

open Lean4Games
```

`import Lean4Games` brings in all reusable theory modules (Phases 0–3 complete).
Worked games and counterexamples live separately behind `import Lean4Games.Examples`.

- **Core** ([StrategicGame](Lean4Games/Core/StrategicGame.lean),
  [TwoPlayer](Lean4Games/Core/TwoPlayer.lean),
  [MixedStrategy](Lean4Games/Core/MixedStrategy.lean),
  [ConstrainedGame](Lean4Games/Core/ConstrainedGame.lean),
  [Stackelberg](Lean4Games/Core/Stackelberg.lean),
  [VariationalInequality](Lean4Games/Core/VariationalInequality.lean)):
  general strategic, two-player, cost-form zero-sum, mixed, constrained, and
  Stackelberg games; Nash equilibria, commitment bounds, and variational-inequality
  existence/uniqueness on Hilbert spaces.
- **ZeroSum** ([SaddlePoint](Lean4Games/ZeroSum/SaddlePoint.lean),
  [MixedStrategy](Lean4Games/ZeroSum/MixedStrategy.lean),
  [Minimax](Lean4Games/ZeroSum/Minimax.lean),
  [Stackelberg](Lean4Games/ZeroSum/Stackelberg.lean)):
  saddle-point interchangeability, finite security values, mixed best-response
  support criteria, continuous Sion minimax, von Neumann's finite minimax
  theorem, and zero-sum Stackelberg values.
- **Dynamics** ([Defs](Lean4Games/Dynamics/Defs.lean),
  [Dominance](Lean4Games/Dynamics/Dominance.lean),
  [Improvement](Lean4Games/Dynamics/Improvement.lean),
  [Potential](Lean4Games/Dynamics/Potential.lean),
  [Congestion](Lean4Games/Dynamics/Congestion.lean)):
  iterated strict dominance elimination, unilateral improvement graphs, exact /
  ordinal / generalized ordinal potential convergence, and Rosenthal's potential
  for unweighted congestion games.
- **Information** ([Observation](Lean4Games/Information/Observation.lean),
  [InvariantCover](Lean4Games/Information/InvariantCover.lean)):
  causal observations, policy-lifting refinement decoders, and noiseless
  memoryless invariance covers.
- **Dynamic** ([Defs](Lean4Games/Dynamic/Defs.lean),
  [Guarantees](Lean4Games/Dynamic/Guarantees.lean),
  [Minimax](Lean4Games/Dynamic/Minimax.lean),
  [FeedbackNash](Lean4Games/Dynamic/FeedbackNash.lean),
  [Reachability](Lean4Games/Dynamic/Reachability.lean)):
  finite-horizon trajectories and costs to go, monotonicity of worst-case
  guarantees under finer observations, minimax dynamic programming and feedback
  saddles, feedback Nash verification, and controlled safety/reachability.
- **MathlibExtras** ([StdSimplex](Lean4Games/MathlibExtras/StdSimplex.lean),
  [FirstOrder](Lean4Games/MathlibExtras/FirstOrder.lean),
  [MetricProjection](Lean4Games/MathlibExtras/MetricProjection.lean),
  [PiL2](Lean4Games/MathlibExtras/PiL2.lean),
  [VariationalInequality](Lean4Games/MathlibExtras/VariationalInequality.lean)):
  reusable convex-simplex, concave first-order optimality, Hilbert metric
  projection, and contracting projected-step lemmas.
- **Examples** ([Lean4Games.Examples](Lean4Games/Examples.lean)):
  11 worked games and counterexamples covering pure/mixed matching pennies,
  quadratic minimax thresholds, two-route congestion, Stackelberg commitment
  and tie-breaking, coupled quadratic VIs, sign cancellation, move-order gaps,
  backup-power feedback Nash, controlled invariance covers, and
  [MatchingPenniesExit](Lean4Games/Examples/MatchingPenniesExit.lean).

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

## Use Lean4Games in another project

Copy [lean-toolchain](lean-toolchain) into your downstream project and add
`Lean4Games` to `lakefile.toml` (replacing `COMMIT` with a commit SHA from
`git rev-parse HEAD`):

```toml
[[require]]
name = "Lean4Games"
git = "https://github.com/hassanmunif/Lean4Games"
rev = "COMMIT"
```

See [tests/Consumer.lean](tests/Consumer.lean) for a minimal downstream usage
example checked on every CI run.

## Verification

- **No unfinished proofs:** [lakefile.toml](lakefile.toml) passes `-EhasSorry`
  to every `Lean4Games` target.
- **Whole-package axiom sweep:** [Audit.lean](Audit.lean) walks every `.lean`
  file under `Lean4Games/` and verifies that every declaration (public and
  private) uses only Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), and prints explicit reports for headline theorems.

## License and citation

Licensed under the [Apache License 2.0](LICENSE) (matching Mathlib). If you use
Lean4Games in research, please cite it using [CITATION.cff](CITATION.cff).

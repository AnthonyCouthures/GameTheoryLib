# Lean4Games

**Lean4Games** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, with emphasis on **dynamic games, control systems,
optimization, and information theory**.

The [five-phase plan](PHASES.md) covers zero-sum games, multi-agent
equilibria, dynamic games, quadratic and decentralized control, and
stochastic and repeated games. Each subphase pairs a theorem with an
example and suggested reading. See the [roadmap](ROADMAP.md) for milestones
and [CONTRIBUTING.md](CONTRIBUTING.md) to get involved.

## Quick start

With Git, [Lean via elan](https://lean-lang.org/install/) and Node.js 20 or
newer, run the full check from the repository root:

```sh
node check.mjs --cache   # first run: fetches only the Mathlib modules we import
node check.mjs           # subsequent runs
```

No `npm install` is needed. `node check.mjs` builds the library and examples
with `-EhasSorry`, runs the whole-package axiom sweep in [Audit.lean](Audit.lean),
compiles the public-import [consumer test](tests/Consumer.lean), verifies
[website/catalog.json](website/catalog.json) against Lean, and runs the website
test suite.

The [toolchain](lean-toolchain) pins Lean `v4.36.0` and
[Mathlib `v4.36.0`](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)
as the sole direct dependency. Keep [lake-manifest.json](lake-manifest.json) in
place and reserve `lake update` for deliberate dependency updates.

## Explore locally

Run `node website/build.mjs --serve` (or double-click [serve.bat](serve.bat) on
Windows) to preview the searchable catalog, interactive proof dependency graph,
and worked examples locally. See [website/README.md](website/README.md) for
details.

## Library structure

```lean
import Lean4Games

open Lean4Games
```

`import Lean4Games` brings in all reusable theory modules. Worked games and
counterexamples live separately behind `import Lean4Games.Examples`.

- [Core/StrategicGame.lean](Lean4Games/Core/StrategicGame.lean):
  general `StrategicGame N U` (supporting both finite and continuous action
  spaces), `Profile`, `deviate`, `IsBestResponse`, `IsNashEquilibrium`, and
  `IsStrictNashEquilibrium`.
- [Core/TwoPlayer.lean](Lean4Games/Core/TwoPlayer.lean):
  `TwoPlayerGame A B U` and cost-form `ZeroSumGame U W C` (controller vs.
  disturbance) with saddle points and equivalence to two-player Nash equilibrium.
- [Dynamics/Dominance.lean](Lean4Games/Dynamics/Dominance.lean):
  strict dominance, simultaneous iterated elimination (`Survives`), and
  existence/uniqueness of pure Nash equilibrium for dominance-solvable games
  (allowing infinitely many players).
- [Dynamics/Improvement.lean](Lean4Games/Dynamics/Improvement.lean):
  strict unilateral improvement edges (`Improves`) and equivalence between pure
  Nash equilibria and sink profiles for linearly ordered payoffs.
- [Examples/MatchingPenniesExit.lean](Lean4Games/Examples/MatchingPenniesExit.lean):
  a six-outcome dominance-solvable game showing that a unique pure Nash
  equilibrium can coexist with a strictly profitable improvement cycle.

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

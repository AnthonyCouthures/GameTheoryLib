# Plan: Pre-Expansion Architectural Hygiene & Restructuring

Phased structural cleanup of `GameTheoryLib` ahead of Phases 5B (Blackwell
approachability), 5E (Bayesian persuasion & cheap talk), and future pillars
(coalitional, Bayesian, continuous-time games).

Modeled on [plans/REFACTOR.md](REFACTOR.md): **zero new mathematical theorems,
zero `sorry`, unchanged standard axioms (`propext`, `Classical.choice`,
`Quot.sound`)**. Every phase is an independent, reviewable PR that must pass
the full verification suite before merging.

---

## Approved Design Decisions

1. **Finite distributions vs. mixed strategies:** Use Mathlib's
   `Convexity.StdSimplex ℝ` directly (matching `Information/Experiments/`,
   `Information/Teams/`, and `MathlibExtras/`) for non-strategy probability
   distributions (priors, Nature's chance lotteries, terminal leaf laws, and
   Markov state transitions). Reserve `MixedStrategy` in
   `NormalForm/MixedStrategy.lean` strictly for players' randomized strategies.
2. **Scoped stochastic games under `Repeated/`:** Move Phase 5A out of the root
   of `Repeated/` into `Repeated/Stochastic/` and rename `StochasticGame` →
   `ZeroSumStochasticGame` (matching `ZeroSumGame` and `ZeroSumLQGame`), leaving
   `Repeated/` clean for `Repeated/Approachability/` (5B), `Repeated/NoRegret/`
   (5C), and future general-sum / repeated games.
3. **Normal-form ownership of solution concepts:** Move `StrategicGame.IsApproxCCE`
   out of `Repeated/NoRegret/` into `NormalForm/Correlated.lean` so future
   normal-form correlated-equilibrium theory never requires a reverse import
   from `Repeated/`.
4. **Folder & large-file organization (zero declaration renames in Phase 2):**
   Group potential-game modules under `NormalForm/Potential/`, split
   `Dynamic/LQ/` symmetrically into `ZeroSum/` and `Nash/`, split the two files
   over 600 lines (`NormalForm/ZeroSum/Quadratic.lean` and
   `NormalForm/Decomposition/Harmonic.lean`), and organize `Examples/` by
   pillar — keeping Lean declaration namespaces stable so downstream theorems
   and `Audit.lean` / `blueprint/` `\lean{...}` references stay intact.
5. **Lean 4 `module` visibility & `Defs`/`Basic` conventions:** Relax
   `check.mjs` to allow plain `public section` (selective `@[expose]`, matching
   Mathlib `v4.36.0`). Standardize on Mathlib's `Defs.lean` (minimal defs +
   trivial `rfl` lemmas) vs. `Basic.lean` (initial API) convention for new
   subfolders.
6. **`MathlibExtras/` namespace hygiene:** Move the 8 root-level
   `MathlibExtras/` modules out of bare `namespace GameTheoryLib` into
   `namespace GameTheoryLib.MathlibExtras` (and `TrajectoryMeasure.lean` to
   `GameTheoryLib.MathlibExtras.Trajectory` or `GameTheoryLib.Trajectory`,
   keeping the `` `GameTheoryLib `` prefix required by `website/Inspect.lean` so
   dependency-graph edges into `MathlibExtras` are preserved).

---

## Branch & PR Strategy

Execute in **three small sequential PRs** (one branch per phase off `main`):

| PR / Branch | Scope | Breaking declaration renames? | Unblocks |
|---|---|---|---|
| **PR 1:** `refactor/phase1-deps-placement` | Dependency leaks, misplaced defs, `Repeated/Stochastic/` | `StochasticGame` → `ZeroSumStochasticGame`, `Trajectory.{toPMF, integral_toPMF}` → `StdSimplex` helper | **5B & 5E immediately** |
| **PR 2:** `refactor/phase2-module-layout` | Pure file moves & >600-line splits (Git rename-friendly) | **None** (namespaces preserved; optional `Examples.NoRegret` split called out below) | Clean scaling for Phase 7+ |
| **PR 3:** `refactor/phase3-api-conventions` | `check.mjs` visibility, `MathlibExtras` namespace, `@[ext]`/`@[simp]`, `#min_imports`, doc/site sync | `MathlibExtras` lemmas moved into `GameTheoryLib.MathlibExtras` | Long-term maintainability |

> **Important:** Update `ARCHITECTURE.md` and `AGENTS.md` incrementally **in
> the PR that lands each rule** so live docs always match actual Lean source.

---

## Phase 1 · Dependency Hygiene & Definition Placement

**Goal:** Eliminate dead/leaky transitive `public import`s, fix pillar
ownership of `IsApproxCCE`, and prepare `Repeated/` for 5B.

### 1.1 Untangle `StdSimplex ℝ` vs. `MixedStrategy`

- [x] **`GameTheoryLib/Information/Teams/Defs.lean`:**
  - Remove dead `public import GameTheoryLib.NormalForm.MixedStrategy` (file
    never mentions `MixedStrategy`, `mixedExtension`, or `expectedPayoff`).
  - Add `public import Mathlib.Geometry.Convex.ConvexSpace.Module` directly.
- [x] **`GameTheoryLib/ExtensiveForm/Basic.lean`:**
  - Replace `public import GameTheoryLib.NormalForm.MixedStrategy` with
    `public import Mathlib.Geometry.Convex.ConvexSpace.Module`.
  - Change `GameTree.chance` parameter `p : MixedStrategy B` →
    `p : Convexity.StdSimplex ℝ B` (with `open Convexity`, just `StdSimplex ℝ B`)
    and `GameTree.outcome` return type `MixedStrategy t.Leaf` →
    `StdSimplex ℝ t.Leaf` (updating lemma signatures in `Basic.lean`,
    `NormalForm.lean`, `Behavioral.lean`, `Kuhn.lean` where they refer to
    chance or terminal laws; keep `MixedStrategy` for players' mixed strategies
    in `NormalForm.lean`, `Behavioral.lean`, and `Kuhn.lean`).
  - Add `public import GameTheoryLib.NormalForm.MixedStrategy` to
    `ExtensiveForm/NormalForm.lean` (the file that actually bridges to
    `StrategicGame.mixedExtension`).
- [x] **`GameTheoryLib/Repeated/Stochastic/Defs.lean`** (moved in §1.5):
  - Change `transition : S → U → W → MixedStrategy S` →
    `transition : S → U → W → Convexity.StdSimplex ℝ S` (and `stepDist` return
    type to `StdSimplex ℝ (Step S U W)`). Keep `MixedStrategy U` /
    `MixedStrategy W` / `MixedStrategy A` for player `Strategy` and `stationary`.

### 1.2 Decouple `NormalForm/ConcavePotential.lean` from `NormalForm/ConcaveVI.lean`

- [x] **Create `GameTheoryLib/NormalForm/ConstrainedPiLp.lean`** (keep
  `NormalForm/Constrained.lean` free of `PiLp` so `Information/Teams/Defs.lean`
  stays lightweight):
  - `public import GameTheoryLib.NormalForm.Constrained`
  - `public import Mathlib.Analysis.Normed.Lp.PiLp` (no `InnerProductSpace` or
    `Gradient` imports!)
  - Move `ConstrainedGame.feasible`, `ConstrainedGame.profileEquiv`, and
    `ConstrainedGame.isNashEquilibrium_iff_isMaxOn` here from
    `NormalForm/ConcaveVI.lean` (same full names in
    `namespace GameTheoryLib.ConstrainedGame`).
- [x] Update `NormalForm/ConcaveVI.lean` to `public import GameTheoryLib.NormalForm.ConstrainedPiLp`
  instead of `NormalForm.Constrained`.
- [x] Update `NormalForm/ConcavePotential.lean` to `public import GameTheoryLib.NormalForm.ConstrainedPiLp`
  instead of `NormalForm.ConcaveVI` — removing Hilbert spaces, gradients,
  `MetricProjection`, and `VariationalInequality` from its public import graph.
- [x] Add `public import GameTheoryLib.NormalForm.ConstrainedPiLp` to
  `GameTheoryLib/NormalForm.lean`.

### 1.3 Decouple `MathlibExtras/Hoeffding.lean` from `MathlibExtras/TrajectoryMeasure.lean`

- [x] **Create `GameTheoryLib/MathlibExtras/StdSimplexPMF.lean`:**
  - `public import Mathlib.Geometry.Convex.ConvexSpace.Module`
  - `public import Mathlib.Probability.ProbabilityMassFunction.Integrals`
  - Move `toPMF`, `toPMF_apply`, and `integral_toPMF` out of
    `MathlibExtras/TrajectoryMeasure.lean` (place in
    `namespace GameTheoryLib.StdSimplex` — or `GameTheoryLib` if deferring
    namespace cleanup to Phase 3).
- [x] Update `MathlibExtras/TrajectoryMeasure.lean` to `public import GameTheoryLib.MathlibExtras.StdSimplexPMF`.
- [x] Update `MathlibExtras/Hoeffding.lean` to `import GameTheoryLib.MathlibExtras.StdSimplexPMF`
  instead of `MathlibExtras.TrajectoryMeasure` (eliminating the Ionescu–Tulcea
  kernel dependency).
- [x] Add `public import GameTheoryLib.MathlibExtras.StdSimplexPMF` to
  `GameTheoryLib/MathlibExtras.lean`.

### 1.4 Move `IsApproxCCE` to `NormalForm/Correlated.lean`

- [x] **Create `GameTheoryLib/NormalForm/Correlated.lean`:**
  - `public import GameTheoryLib.NormalForm.Basic`
  - `public import Mathlib.Geometry.Convex.ConvexSpace.Module`
  - Move `StrategicGame.IsApproxCCE` here from
    `Repeated/NoRegret/CoarseCorrelated.lean` (same full name
    `GameTheoryLib.StrategicGame.IsApproxCCE`; parameterize the joint law with
    `Convexity.StdSimplex ℝ G.Profile`, definitionally identical to
    `MixedStrategy G.Profile`).
- [x] Update `Repeated/NoRegret/CoarseCorrelated.lean` to
  `public import GameTheoryLib.NormalForm.Correlated` and keep the dynamic
  regret-to-CCE bridge theorems (`deviationLoss`, `isApproxCCE_empirical_iff`,
  `isApproxCCE_of_externalRegret_le`).
- [x] Add `public import GameTheoryLib.NormalForm.Correlated` to
  `GameTheoryLib/NormalForm.lean` and exercise `IsApproxCCE` in
  `tests/NormalFormConsumer.lean`.

### 1.5 Move Phase 5A to `Repeated/Stochastic/` & Rename `StochasticGame`

- [x] Move files:
  - `GameTheoryLib/Repeated/Defs.lean` → `GameTheoryLib/Repeated/Stochastic/Defs.lean`
  - `GameTheoryLib/Repeated/Shapley.lean` → `GameTheoryLib/Repeated/Stochastic/Shapley.lean`
  - `GameTheoryLib/Repeated/Discounted.lean` → `GameTheoryLib/Repeated/Stochastic/Discounted.lean`
  - `GameTheoryLib/Repeated/Optimality.lean` → `GameTheoryLib/Repeated/Stochastic/Optimality.lean`
- [x] Create sibling umbrella `GameTheoryLib/Repeated/Stochastic.lean` and
  update `GameTheoryLib/Repeated.lean` to export `Repeated.Stochastic` and
  `Repeated.NoRegret`.
- [x] Rename `GameTheoryLib.StochasticGame` → `GameTheoryLib.ZeroSumStochasticGame`
  (explicitly called out in PR 1 summary per `AGENTS.md`).
- [x] Update all callers of `Repeated.{Defs,Shapley,Discounted,Optimality}` and
  `StochasticGame`:
  - `GameTheoryLib/Examples/TwoState.lean`
  - `tests/RepeatedConsumer.lean` and `tests/ExamplesConsumer.lean`
  - `Audit.lean`
  - `website/lib/dependencies.mjs` (`flagshipTitles`, `landmarkOrder`)
  - `website/lib/notes.mjs` (check `curated` keys; give
    `Repeated.Stochastic.Defs` and `Repeated.NoRegret.Defs` distinct `title`s so
    `dependencies.html` has no duplicate `Core definitions` chips!)
  - `website/test.mjs` (`landmarkChains`)
  - `blueprint/src/chapters/06-stochastic.tex` (`\lean{...}` and `\leanmod{...}`)
  - `ARCHITECTURE.md`, `ROADMAP.md`, `PHASES.md`

### Phase 1 Verification

```sh
lake clean
lake --dir=docbuild clean
node check.mjs --refresh
node docbuild/build.mjs
node blueprint/build.mjs
node check.mjs
git diff --check
```

---

## Phase 2 · Module Layout & Large-File Splits (Pure Structural PR)

**Goal:** Reduce directory crowding, bring every file under the ~600-line
guideline, and make `Dynamic/LQ/` and `Examples/` symmetric — with **zero
declaration renames** (stable namespaces throughout, except optional
`Examples.NoRegret` separation noted below).

### 2.1 Group Potential Games under `NormalForm/Potential/`

Replace the 10 flat potential-related files in `NormalForm/` with a cohesive
subfolder and sibling umbrella `GameTheoryLib/NormalForm/Potential.lean`:

| Current path | Target path | Namespace (unchanged) |
|---|---|---|
| `NormalForm/Potential.lean` | `NormalForm/Potential/Basic.lean` | `GameTheoryLib.StrategicGame` |
| `NormalForm/ExactPotential.lean` | `NormalForm/Potential/Exact.lean` | `GameTheoryLib.StrategicGame` |
| `NormalForm/PotentialConstructions.lean` | `NormalForm/Potential/Constructions.lean` | `GameTheoryLib.StrategicGame` |
| `NormalForm/WeightedPotential.lean` | `NormalForm/Potential/Weighted.lean` | `GameTheoryLib.StrategicGame` |
| `NormalForm/OrdinalPotential.lean` | `NormalForm/Potential/Ordinal.lean` | `GameTheoryLib.StrategicGame` |
| `NormalForm/BestResponsePotential.lean` | `NormalForm/Potential/BestResponse.lean` | `GameTheoryLib.StrategicGame` |
| `NormalForm/Congestion.lean` | `NormalForm/Potential/Congestion.lean` | `GameTheoryLib.CongestionGame` |
| `NormalForm/ConcavePotential.lean` | `NormalForm/Potential/Concave.lean` | `GameTheoryLib.{StrategicGame,ConstrainedGame}` |
| `NormalForm/CrossDerivative.lean` | `NormalForm/Potential/CrossDerivative.lean` | `GameTheoryLib.ConstrainedGame` |
| `NormalForm/ApproximateImprovement.lean` | `NormalForm/Potential/Approximate.lean` | `GameTheoryLib.StrategicGame` |

- [ ] Make `GameTheoryLib/NormalForm/Potential.lean` an import-only sibling
  umbrella exporting all 10 children.
- [ ] Update `GameTheoryLib/NormalForm.lean` (drops the 9 leaf imports; keeps
  `NormalForm.Potential` umbrella).
- [ ] Update internal imports in `NormalForm/Decomposition/Harmonic.lean`,
  `NormalForm/Potential/*`, and `Examples/*`.
- [ ] Add standalone consumer test `tests/PotentialConsumer.lean`
  (`import GameTheoryLib.NormalForm.Potential`) or verify inside
  `tests/NormalFormConsumer.lean`.

### 2.2 Split Oversized Files (>600 lines)

- [ ] **Split `NormalForm/ZeroSum/Quadratic.lean` (698 lines) into 2 files**
  (keeping `NormalForm/ZeroSum/` flat at 6 leaves, no extra umbrella layer):
  - `NormalForm/ZeroSum/Quadratic.lean` (~470 lines): `QuadraticGame` and its
    saddle/Schur/value theory.
  - `NormalForm/ZeroSum/StateQuadratic.lean` (~230 lines): `StateQuadraticGame`,
    linear gains, `valueMatrix`, and PSD preservation (`public import GameTheoryLib.NormalForm.ZeroSum.Quadratic`).
  - Update `NormalForm/ZeroSum.lean` and `Dynamic/LQ/ZeroSum/Defs.lean`.
- [ ] **Split `NormalForm/Decomposition/Harmonic.lean` (655 lines) into 2 files**
  along its existing section boundary:
  - `NormalForm/Decomposition/Subspaces.lean` (~435 lines): `Subspaces` +
    `Isometry` sections (`nonStrategicSubspace`, `potentialSubspace`,
    `harmonicSubspace`, `nonStrategicProj`, `payoffDiffEquiv`, divergence
    identity, `mem_normalizedHarmonicSubspace_iff_sum_eq_zero`). Note: does
    **not** need `NormalForm.MixedStrategy`!
  - `NormalForm/Decomposition/Harmonic.lean` (~220 lines): `Equilibrium`
    section (`public import GameTheoryLib.NormalForm.Decomposition.Subspaces` +
    `public import GameTheoryLib.NormalForm.MixedStrategy`; payoff-difference
    Nash invariance + uniform mixed Nash for harmonic games).
  - Update `NormalForm/Decomposition.lean` and `NormalForm/Decomposition/Hodge.lean`.

### 2.3 Symmetrize `Dynamic/LQ/` into `ZeroSum/` and `Nash/`

| Current path | Target path | Namespace (unchanged) |
|---|---|---|
| `Dynamic/LQ/Defs.lean` | `Dynamic/LQ/ZeroSum/Defs.lean` | `GameTheoryLib.ZeroSumLQGame` |
| `Dynamic/LQ/Riccati.lean` | `Dynamic/LQ/ZeroSum/Riccati.lean` | `GameTheoryLib.ZeroSumLQGame` |
| `Dynamic/LQ/Verification.lean` | `Dynamic/LQ/ZeroSum/Verification.lean` | `GameTheoryLib.ZeroSumLQGame` |
| `Dynamic/LQ/NashDefs.lean` | `Dynamic/LQ/Nash/Defs.lean` | `GameTheoryLib.NashLQGame` |
| `Dynamic/LQ/CoupledRiccati.lean` | `Dynamic/LQ/Nash/CoupledRiccati.lean` | `GameTheoryLib.NashLQGame` |
| `Dynamic/LQ/NashVerification.lean` | `Dynamic/LQ/Nash/Verification.lean` | `GameTheoryLib.NashLQGame` |

- [ ] Add umbrellas `Dynamic/LQ/ZeroSum.lean` and `Dynamic/LQ/Nash.lean`;
  update `Dynamic/LQ.lean` to export both.
- [ ] Give all 4 `Defs`/`Verification` modules distinct `title`s in
  `website/lib/notes.mjs` so `dependencies.html` has unique short labels.
- [ ] Update `website/test.mjs` assertion currently referencing
  `module-GameTheoryLib.Dynamic.LQ.NashDefs`.

### 2.4 Organize `Examples/` by Pillar & Untangle Example Coupling

Create 5 pillar folders under `GameTheoryLib/Examples/` with sibling umbrellas
(`Examples/{NormalForm,Dynamic,ExtensiveForm,Information,Repeated}.lean`),
re-exported by `GameTheoryLib/Examples.lean`:

- **`Examples/NormalForm/` (18 files):** `MatchingPennies`,
  `MixedMatchingPennies`, `MatchingPenniesExit`, `QuadraticMinimax`,
  `QuadraticSaddle`, `TwoRoute`, `PotentialPrisonersDilemma`, `MaxCut`,
  `WeightedPrisonersDilemma`, `PotentialClasses`, `PseudoPotentialCycle`,
  `Stackelberg`, `CoupledQuadratic`, `Cournot`, `ConcavePotentialTies`,
  `BilinearGame`, `UnboundedPotential`, `HodgeDecomposition`.
- **`Examples/Dynamic/` (6 files):** `SignCancellation`, `Minimax`,
  `BackupPower`, `SignInvariance`, `ScalarLQ`, `ScalarLQNash`.
- **`Examples/ExtensiveForm/` (3 files):** `EntryDeterrence`, `Centipede`,
  `ImperfectRecall`.
- **`Examples/Information/` (3 files):** `TeamEstimation`, `NonconvexTeam`,
  `BinarySensor`.
- **`Examples/Repeated/` (2 files):** `TwoState`, `NoRegret`.

Additional hygiene inside `Examples/`:
- [ ] **Break the `PotentialPrisonersDilemma` → `HodgeDecomposition` coupling:**
  prove `not_isExactPotentialGame_matchingPennies` directly on
  `(MatchingPennies.game ℝ).toStrategicGame` (importing
  `Examples.NormalForm.MatchingPennies` instead of `HodgeDecomposition`).
- [ ] **Keep `GameTheoryLib.Examples.<Game>` namespaces stable** across all 32
  files so `website/Inspect.lean`, `Audit.lean`, `tests/ExamplesConsumer.lean`,
  and `website/test.mjs` (`landmarkChains`) stay clean. (Optional: move
  `Examples/Repeated/NoRegret.lean` out of `Examples.MatchingPennies` into
  `Examples.NoRegret` and update its 5 `Audit.lean` + 1 `website/test.mjs` lines.)

### Phase 2 Downstream Touchpoints

- [ ] `website/lib/guides.mjs` line 30: update
  `f.name === 'GameTheoryLib.Examples.MatchingPenniesExit'` →
  `f.name === 'GameTheoryLib.Examples.NormalForm.MatchingPenniesExit'`.
- [ ] `website/lib/notes.mjs`: update `modules` keys (`NormalForm.Potential.*`,
  `Dynamic.LQ.{ZeroSum,Nash}.*`, `Examples.NormalForm.MatchingPenniesExit`, etc.)
  and ensure unique `title`s for every `Defs.lean` / `Verification.lean`.
- [ ] `website/test.mjs`: update module-path assertions
  (`module-GameTheoryLib.Dynamic.LQ.Nash.Defs`,
  `module-GameTheoryLib.Examples.Information.BinarySensor`, etc.).
- [ ] `blueprint/src/chapters/03-static.tex` and `05-quadratic.tex`: update
  `\leanmod{...}` paths (automatically verified by `website/test.mjs`).
- [ ] `ARCHITECTURE.md`, `ROADMAP.md`, `PHASES.md`, `README.md`: update file
  tree and module links.

### Phase 2 Verification

Remove stale `GameTheoryLib` build artifacts without clearing cached Mathlib
`.olean`s (delete `.lake/build` and `docbuild/.lake/build`, or pass `--cache`
after `lake clean`), then run:

```sh
# Clean only package build outputs (keeps .lake/packages Mathlib cache intact)
rm -rf .lake/build docbuild/.lake/build   # PowerShell: Remove-Item -Recurse -Force .lake/build, docbuild/.lake/build
node check.mjs --refresh
node docbuild/build.mjs
node blueprint/build.mjs
node check.mjs
git diff --check
```

---

## Phase 3 · Lean 4 Conventions, Namespace Hygiene & API Polish

**Goal:** Align module visibility, `MathlibExtras` namespaces, automation
attributes, import minimality, and documentation metadata with Mathlib `v4.36.0`
best practices.

### 3.1 Relax `check.mjs` Visibility Check (Selective `@[expose]`)

- [ ] Update `check.mjs` line 230 to accept either `public section` or
  `@[expose] public section` on leaf modules.
- [ ] Convert theorem-only modules and modules with heavy `noncomputable def`s
  whose bodies shouldn't unfold downstream (e.g., `TrajectoryMeasure`,
  `Dynamic/LQ/*/Defs`, `NormalForm/ConcaveVI`, `NormalForm/Decomposition/Hodge`,
  `Repeated/Stochastic/Discounted`) to plain `public section` with explicit
  `@[expose]` only on `abbrev`s, structures, and defs meant to unfold.
- [ ] Document the selective `@[expose]` guideline and the `Defs.lean` vs.
  `Basic.lean` convention in `ARCHITECTURE.md` and `AGENTS.md`.

### 3.2 Namespace Hygiene for `MathlibExtras/`

- [ ] Move the 9 root-level `MathlibExtras/` modules (`StdSimplex`,
  `StdSimplexPMF`, `FirstOrder`, `MetricProjection`, `PiL2`,
  `VariationalInequality`, `SchurComplement`, `QuadraticOptimization`,
  `Hoeffding`) from bare `namespace GameTheoryLib` into
  `namespace GameTheoryLib.MathlibExtras` (keeping the `` `GameTheoryLib ``
  prefix so `website/Inspect.lean` retains all proof-graph edges into
  `MathlibExtras`; keep `TrajectoryMeasure.lean` in
  `GameTheoryLib.MathlibExtras.Trajectory` or `GameTheoryLib.Trajectory`).
- [ ] Update callers (`open MathlibExtras` inside library proofs, plus
  `tests/MathlibExtrasConsumer.lean`, `Audit.lean`,
  `website/lib/dependencies.mjs`, `website/test.mjs`, and
  `blueprint/src/chapters/{03-static,05-quadratic,06-stochastic,07-information}.tex`).

### 3.3 API Ergonomics & Import Minimality

- [ ] Add `@[ext]` lemmas to core record structures:
  `DynamicGame.History`, `ZeroSumStochasticGame.Step`, `TwoPlayerGame`,
  `ZeroSumGame`, `QuadraticGame`, `StateQuadraticGame`.
- [ ] Audit `StrategicGame.deviate` vs. `Function.update` in public signatures
  of `NormalForm/MixedStrategy.lean` and `NormalForm/Constrained.lean` so
  normal-form APIs use a consistent style.
- [ ] Remove transitively redundant direct `public import`s caught by
  `#min_imports` (starting with `ExtensiveForm/Kuhn.lean`'s redundant
  `public import GameTheoryLib.MathlibExtras.StdSimplex`).
- [ ] Review `TwoPlayerGame.toStrategicGame` and `ZeroSumGame.toStrategicGame`
  same-universe `{A B : Type u}` constraint (document explicitly in docstrings
  if keeping without `ULift` boilerplate).

### 3.4 Documentation & Metadata Sync

- [ ] Update `docbuild/build.mjs` line 154 pillar list from
  `(NormalForm, Dynamic, MathlibExtras)` to all 6 active theory pillars
  (`NormalForm, Dynamic, ExtensiveForm, Information, Repeated, MathlibExtras`).
- [ ] Update `README.md` library structure bullets so all active submodules
  (`NormalForm.Potential`, `NormalForm.Decomposition`,
  `NormalForm.ZeroSum.{Quadratic,StateQuadratic}`, `NormalForm.Correlated`,
  `MathlibExtras.{StdSimplexPMF,TrajectoryMeasure,Hoeffding}`, and all examples)
  are listed accurately.
- [ ] Sync `website/lib/notes.mjs` `pillarMeta` (either add entries for
  `ExtensiveForm`, `Information`, `Repeated`, or remove dead fallback entries
  now superseded by umbrella docstrings).

### Phase 3 Verification

```sh
node check.mjs --refresh
node docbuild/build.mjs
node blueprint/build.mjs
node check.mjs
git diff --check
```

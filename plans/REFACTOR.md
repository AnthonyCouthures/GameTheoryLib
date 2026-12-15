# Plan: Architecture Refactor & Rename to `GameTheoryLib`

Executable migration plan for renaming `Lean4Games` to **`GameTheoryLib`**
(avoiding collision with `leanprover-community/lean4game` and dropping the `4`)
and simultaneously transitioning from the Phase 0–3 layout (`Core/`,
`ZeroSum/`, `Dynamics/`, `Information/`, `Dynamic/`, `MathlibExtras/`,
`Examples/`) to the representation-first architecture defined in
[ARCHITECTURE.md](../ARCHITECTURE.md).

## Scope & Guardrails

* **Pure rename + structural refactor PR:** Do **not** add new Phase 2D or
  Phase 4 theorems in this change. Keep all 207 existing theorems
  mathematically equivalent with zero `sorry` and unchanged standard axioms.
* **Package, root library & namespace rename:**
  * Lake package & `[[lean_lib]]`: `Lean4Games` → `GameTheoryLib`
  * Root files & folder: `Lean4Games.lean` → `GameTheoryLib.lean`,
    `Lean4Games/` → `GameTheoryLib/`
  * Namespace: `namespace Lean4Games` → `namespace GameTheoryLib` (and
    `open Lean4Games` → `open GameTheoryLib`)
  * GitHub repository / Pages / citation URLs:
    `https://github.com/hassanmunif/GameTheoryLib` and
    `https://hassanmunif.github.io/GameTheoryLib/`
* **Keep `StrategicGame` bundled:** Leave `structure StrategicGame (N U : Type*)`
  with `strategy : N → Type*` as a field; keep `ZeroSumGame` defined in
  `NormalForm/TwoPlayer.lean`.
* **Field names carry the sign convention:** Preserve existing `payoff` /
  `cost` field names (keep `CongestionGame` cost-native with `toStrategicGame`
  as bridge).
* **No silent statement changes:** Only package/module/namespace names,
  imports, and the targeted file splits/merges below change.

---

## 1. Exact Module Migration Map

### Core library modules (27 existing → 27 content modules + 5 pillar umbrellas)

| Current path | Target path | Notes |
|---|---|---|
| `Lean4Games.lean` | `GameTheoryLib.lean` | Root theory umbrella (import-only, zero declarations) |
| `Lean4Games/Core/StrategicGame.lean` | `GameTheoryLib/NormalForm/Basic.lean` | Core `StrategicGame`, `Profile`, `deviate`, `IsBestResponse`, Nash |
| `Lean4Games/Core/TwoPlayer.lean` | `GameTheoryLib/NormalForm/TwoPlayer.lean` | Keeps `TwoPlayer`, `TwoPlayerGame`, `ZeroSumGame` def & bridges |
| `Lean4Games/Core/MixedStrategy.lean` | `GameTheoryLib/NormalForm/MixedStrategy.lean` | Keeps `MixedStrategy` (`StdSimplex ℝ`) |
| `Lean4Games/Core/ConstrainedGame.lean` | `GameTheoryLib/NormalForm/Constrained.lean` | Keeps `ConstrainedGame` & `toStrategicGame` |
| `Lean4Games/Core/Stackelberg.lean` | `GameTheoryLib/NormalForm/Stackelberg.lean` | Static two-player Stackelberg commitment |
| `Lean4Games/Core/VariationalInequality.lean` | `GameTheoryLib/NormalForm/ConcaveVI.lean` | Hilbert-space concave games & VI characterization |
| `Lean4Games/ZeroSum/SaddlePoint.lean` | `GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean` | Pure saddles & security values |
| `Lean4Games/ZeroSum/MixedStrategy.lean` | `GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean` | Expected cost, `mixedExtension`, support criteria |
| `Lean4Games/ZeroSum/Minimax.lean` | `GameTheoryLib/NormalForm/ZeroSum/Minimax.lean` | Continuous Sion & finite von Neumann minimax |
| `Lean4Games/ZeroSum/Stackelberg.lean` | `GameTheoryLib/NormalForm/ZeroSum/Stackelberg.lean` | Minimizing leader & upper security value |
| `Lean4Games/Dynamics/Dominance.lean` | `GameTheoryLib/NormalForm/Dominance.lean` | Strict dominance & IESDS |
| `Lean4Games/Dynamics/Defs.lean` + `Lean4Games/Dynamics/Improvement.lean` | `GameTheoryLib/NormalForm/Improvement.lean` | Merge `Improves`, `IsMaximalImprovementPath`, `isNashEquilibrium_iff_no_improvement`, and move `exists_maximalImprovementPath` here from `Dynamics/Potential.lean` (same full name `GameTheoryLib.StrategicGame.exists_maximalImprovementPath`) |
| `Lean4Games/Dynamics/Potential.lean` (+ potential defs from `Dynamics/Defs.lean`) | `GameTheoryLib/NormalForm/Potential.lean` | Move `IsExactPotential`, `IsOrdinalPotential`, `IsGeneralizedOrdinalPotential` here alongside convergence theorems; `public import GameTheoryLib.NormalForm.Improvement` |
| `Lean4Games/Dynamics/Congestion.lean` | `GameTheoryLib/NormalForm/Congestion.lean` | Keep cost-native (`cost` + `toStrategicGame`), state convention in docstring; promote `GameTheoryLib.NormalForm.Potential` to `public import` (needed for `IsExactPotential` in public signatures) |
| `Lean4Games/Information/Observation.lean` | `GameTheoryLib/Dynamic/Observation.lean` | Move into `Dynamic/` (eliminates `Dynamic` ↔ `Information` pillar-level cycle; already in `namespace DynamicGame` over `DynamicGame.History`); `public import GameTheoryLib.Dynamic.Defs` |
| `Lean4Games/Information/InvariantCover.lean` | `GameTheoryLib/Information/InvariantCover.lean` | Keep `namespace GameTheoryLib.DynamicGame` (preserves declaration names); switch to `public import GameTheoryLib.Dynamic.Invariance` (not `Dynamic.Defs`) and add any explicit Mathlib imports previously inherited from `Dynamic.Defs` |
| `Lean4Games/Dynamic/Defs.lean` | `GameTheoryLib/Dynamic/Defs.lean` | Remove `section WinningSets` (`controlledPre`, `IsControlledInvariant`, `safetySet`, `reachSet`) and drop winning-set wording from module docstring; keep `DynamicGame`, `History`, `trajectory`, `totalCost`, `costToGo` |
| *(split from `Dynamic/Defs.lean` & `Dynamic/Reachability.lean`)* | `GameTheoryLib/Dynamic/Invariance.lean` | **New file:** `controlledPre`, `IsControlledInvariant`, `safetySet`, `reachSet` + stationary set-theoretic lemmas (`controlledPre_mono`, `safetySet_*`, `reachSet_*`, `safetySet_stabilizes`, `isGreatest_safetySet`). Keep `namespace GameTheoryLib.DynamicGame` (without importing `Dynamic.Defs`) and depend only on Mathlib (`Mathlib.Data.Set.Card`, `Mathlib.Order.Iterate`, etc.) |
| `Lean4Games/Dynamic/Guarantees.lean` | `GameTheoryLib/Dynamic/Guarantees.lean` | Update namespace & imports (`GameTheoryLib.Dynamic.Observation`, `GameTheoryLib.NormalForm.ZeroSum.SaddlePoint`) |
| `Lean4Games/Dynamic/Minimax.lean` | `GameTheoryLib/Dynamic/Minimax.lean` | Update namespace & imports |
| `Lean4Games/Dynamic/FeedbackNash.lean` | `GameTheoryLib/Dynamic/FeedbackNash.lean` | Update namespace & imports (`GameTheoryLib.NormalForm.Basic`, `GameTheoryLib.Dynamic.Observation`) |
| `Lean4Games/Dynamic/Reachability.lean` | `GameTheoryLib/Dynamic/Reachability.lean` | `public import GameTheoryLib.Dynamic.Invariance` + `GameTheoryLib.Dynamic.Guarantees`; drop `Mathlib.Data.Set.Card` and `Mathlib.Order.Iterate`; keep `DynamicGame`-trajectory safety/reachability theorems & invariant-code trajectory theorem |
| `Lean4Games/MathlibExtras/*.lean` (5 files) | `GameTheoryLib/MathlibExtras/*.lean` | Update namespace & imports |
| `Lean4Games/Examples.lean` | `GameTheoryLib/Examples.lean` | Examples umbrella (import-only with module docstring, excluded from `GameTheoryLib.lean`) |
| `Lean4Games/Examples/*.lean` (11 files) | `GameTheoryLib/Examples/*.lean` | Update namespace & `import` statements to `GameTheoryLib.*`; promote `GameTheoryLib.NormalForm.Potential` to `public import` in `MatchingPenniesExit.lean` and drop the now-unnecessary `import Dynamic.Reachability` in `SignInvariance.lean` |

*(Remove `Lean4Games.lean` and the old `Lean4Games/` directory tree completely once all files have migrated.)*

### New Pillar Umbrella (Barrel) Modules (5 files — import-only with module docstring, zero declarations)

Each umbrella carries `module`, `public import` lines, and a short
`/-! # Title ... -/` module docstring (matching `GameTheoryLib.lean` and
`GameTheoryLib/Examples.lean`) so `doc-gen4` `(file)` pages and the website
module graph have clean titles and summaries:

1. `GameTheoryLib/MathlibExtras.lean` — `public import`s all 5 `GameTheoryLib.MathlibExtras.*` modules.
2. `GameTheoryLib/NormalForm/ZeroSum.lean` — `public import`s all 4 `GameTheoryLib.NormalForm.ZeroSum.*` modules.
3. `GameTheoryLib/NormalForm.lean` — `public import`s all `GameTheoryLib.NormalForm.*` leaf modules + `GameTheoryLib.NormalForm.ZeroSum`.
4. `GameTheoryLib/Information.lean` — `public import`s `GameTheoryLib.Information.InvariantCover`.
5. `GameTheoryLib/Dynamic.lean` — `public import`s `GameTheoryLib.Dynamic.Defs`, `Dynamic.Observation`, `Dynamic.Invariance`, `Dynamic.Guarantees`, `Dynamic.Minimax`, `Dynamic.FeedbackNash`, `Dynamic.Reachability`.

Update `GameTheoryLib.lean` to cleanly re-export the 4 theory pillars
(`MathlibExtras`, `NormalForm`, `Information`, `Dynamic`). Leaf modules never
import umbrella barrels.

---

## 2. Downstream Touchpoints Checklist

Every file below must be checked and updated in the same refactor PR:

* [ ] **Package configuration (`lakefile.toml` & `lake-manifest.json`):**
  * Rename `name = "GameTheoryLib"`, `defaultTargets = ["GameTheoryLib"]`,
    `[[lean_lib]] name = "GameTheoryLib"`, `globs = ["GameTheoryLib.*"]`.
  * Surgically update `"name": "GameTheoryLib"` in root `lake-manifest.json`
    (line 114) without running `lake update` so pinned dependency SHAs stay
    unchanged and CI's `git diff --exit-code` stays clean.
* [ ] **Root & umbrella exports:** `GameTheoryLib.lean`,
  `GameTheoryLib/Examples.lean`, and the 5 new pillar umbrella files (each with
  a short `/-! # ... -/` docstring and zero declarations).
* [ ] **Conventions script (`check.mjs`):**
  * Update all `Lean4Games` paths/module prefixes to `GameTheoryLib`.
  * Replace the hardcoded `barrels` set (`check.mjs:99`) with a recursive
    structural directory-umbrella check: every subdirectory `D` under
    `GameTheoryLib/` must have a sibling `D.lean` umbrella that `public import`s
    every immediate child `.lean` file and immediate child directory umbrella,
    and `GameTheoryLib.lean` must `public import` every top-level theory
    umbrella except `GameTheoryLib.Examples` (and zero `Examples` modules).
  * Enforce strictly that (a) umbrella files carry a `/-! ... -/` docstring and
    contain only `module` and `public import` lines outside comments/docstrings
    (zero declarations, `instance`, `opaque`, `axiom`, `namespace`, or `section`),
    and (b) leaf modules never import umbrella barrels.
* [ ] **Axiom audit (`Audit.lean`):** Update `Lean4Games` paths/imports to
  `GameTheoryLib` and verify every `#print axioms` headline theorem resolves.
* [ ] **Consumer test suites (`tests/`):**
  * Update `tests/Consumer.lean` (`import GameTheoryLib`) and
    `tests/ExamplesConsumer.lean` (`import GameTheoryLib.Examples`).
  * Realign pillar consumer suites so every umbrella is verified standalone:
    * `tests/MathlibExtrasConsumer.lean` (`import GameTheoryLib.MathlibExtras`) —
      move pure `FirstOrder`, `MetricProjection`, `PiL2`, `VariationalInequality`,
      and `StdSimplex` checks here from `CoreConsumer.lean` and
      `ZeroSumConsumer.lean` (game modules import those extras privately).
    * `tests/NormalFormConsumer.lean` (`import GameTheoryLib.NormalForm`) —
      consolidate game-level checks from `CoreConsumer.lean` and
      `DynamicsConsumer.lean`.
    * `tests/ZeroSumConsumer.lean` (`import GameTheoryLib.NormalForm.ZeroSum`) —
      keep zero-sum checks only.
    * `tests/DynamicConsumer.lean` (`import GameTheoryLib.Dynamic`) — covers
      `Defs`, `Observation`, `Invariance`, `Guarantees`, `Minimax`,
      `FeedbackNash`, and `Reachability` standalone.
    * `tests/InformationConsumer.lean` (`import GameTheoryLib.Information`) —
      covers `InvariantCover` (and its `Dynamic.Invariance` connection)
      standalone; move the cross-pillar `CanMaintainWith` + trajectory checks
      from `DynamicConsumer.lean` into `tests/Consumer.lean` (or `ExamplesConsumer.lean`
      already covers `SignInvariance` + `trajectory_mem_of_invariant_code`).
  * Remove superseded `tests/CoreConsumer.lean` and `tests/DynamicsConsumer.lean`.
* [ ] **Website metadata, assets & scripts (`website/` & `serve.bat`):**
  * Update `pillarMeta`, `modules`, **and `curated` (`descriptions`)** keys in
    `website/lib/notes.mjs` to the new pillars (`NormalForm`, `Dynamic`,
    `Information`, `MathlibExtras`, `Examples`) and `GameTheoryLib.*` names.
  * Update `pillarOrder` in `website/lib/catalog.mjs` and add `NormalForm` SVG
    artwork to `pillarArt` in `website/lib/home.mjs` (removing obsolete
    `Core`/`ZeroSum`/`Dynamics` keys).
  * Update all `Lean4Games` identifiers, titles, repo URLs, and module names
    across `website/Inspect.lean`, `website/build.mjs`, `website/test.mjs`,
    `website/README.md`, `website/assets/graph.js`,
    `website/lib/{catalog,home,dependencies,guides,html}.mjs`, and `serve.bat`.
  * Run `node website/build.mjs --refresh` and inspect `git diff -- website/catalog.json`.
* [ ] **API doc builder (`docbuild/`):**
  * Update `docbuild/lakefile.toml`, `docbuild/GenDocs.lean`, and
    `docbuild/build.mjs` (including `postProcessDocs()`'s `Lean4Games.html` /
    `Lean4Games/` link filter so internal `GameTheoryLib` doc links are not
    rewritten to `mathlib4_docs`).
  * Surgically update `"name": "GameTheoryLib"` in `docbuild/lake-manifest.json`
    (line 6) without running `lake update`.
* [ ] **Blueprint (`blueprint/`):**
  * Update titles, URLs, and Lean declaration/module references across
    `blueprint/src/web.tex`, `blueprint/src/print.tex`,
    `blueprint/src/macros/print.tex` (the `\lean{...}` doc-link base URL),
    `blueprint/src/extra_styles.css`, and `blueprint/src/chapters/*.tex`
    (including listing `\leanmod{GameTheoryLib.Dynamic.Observation}` and
    `\leanmod{GameTheoryLib.Dynamic.Invariance}` in `04-dynamic.tex`).
  * Fix the HTML rendering quirk in `blueprint/src/chapters/00-intro.tex` line
    43 where `$H^\infty$` inside the overview table renders as `∞ bounds` in
    plasTeX (also inspect `05-quadratic.tex` line 24 for the same pattern).
    Note: `node blueprint/build.mjs` checks `blueprint.pdf` only; verify the
    HTML fix with `leanblueprint web` (on Linux/WSL or via `.github/workflows/pages.yml`).
* [ ] **Metadata & CI (`CITATION.cff`, `.github/`):**
  * Update `CITATION.cff` title, abstract, `repository-code`, and `url` to
    `GameTheoryLib`.
  * Check `.github/workflows/check.yml`, `.github/workflows/pages.yml`, and
    `.github/ISSUE_TEMPLATE/*.md` for any hardcoded `Lean4Games` references.
* [ ] **Live documentation (`README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `ROADMAP.md`, `PHASES.md`, `ARCHITECTURE.md`, `REFERENCES.md`):**
  * Update `README.md`, `AGENTS.md`, and `CONTRIBUTING.md` to `GameTheoryLib`
    and the new live pillar list (`MathlibExtras/`, `NormalForm/` +
    `NormalForm/ZeroSum/`, `Dynamic/`, `Information/`, `Examples/`).
  * Update Phase 1–3 links in `ROADMAP.md` and `PHASES.md` to `GameTheoryLib/`
    paths, remove the transitional working-name note in `ARCHITECTURE.md`, and
    mark this refactor milestone **Done**.
* [ ] **GitHub repository rename (manual step):**
  * Rename the GitHub repository from `hassanmunif/Lean4Games` to
    `hassanmunif/GameTheoryLib` (and update local `git remote set-url origin`
    and local workspace folder name if desired).

---

## 3. Verification Commands

Before rebuilding, clean stale `Lean4Games` `.olean` artifacts in root and
`docbuild/` (leaving `.lake/packages/` untouched) so leftover build outputs
cannot mask a missed `import Lean4Games`:

```sh
lake clean
lake --dir=docbuild clean
node website/build.mjs --refresh
node check.mjs
node docbuild/build.mjs
node blueprint/build.mjs         # verifies blueprint.pdf; verify plasTeX HTML via `leanblueprint web` / pages.yml
git diff --check
```

Confirm:
1. All 207 existing theorems and 11 examples compile with `--wfail` and `-EhasSorry`.
2. `Audit.lean` reports standard axioms only across every declaration.
3. Every umbrella import (`GameTheoryLib`, `GameTheoryLib.MathlibExtras`, `GameTheoryLib.NormalForm`, `GameTheoryLib.NormalForm.ZeroSum`, `GameTheoryLib.Dynamic`, `GameTheoryLib.Information`, `GameTheoryLib.Examples`) works standalone in its matching `tests/*Consumer.lean` suite.
4. `doc-gen4` sidebar shows `(file)` beside `GameTheoryLib`, `MathlibExtras`, `NormalForm`, `ZeroSum`, `Information`, `Dynamic`, and `Examples`, each with a non-empty module docstring and working internal links.
5. No stray `Lean4Games` identifiers remain in active source, manifests, config, scripts (`serve.bat`), tests, website (`assets/graph.js` included), docbuild, or blueprint files (excluding historical `plans/1A.md`–`3D.md` and `archive/`).

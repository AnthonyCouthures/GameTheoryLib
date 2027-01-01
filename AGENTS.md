# Instructions for coding agents

**GameTheoryLib** is a Lean 4 + Mathlib library for game theory oriented toward
dynamic games, control systems, optimization, and information theory.
Read [ARCHITECTURE.md](ARCHITECTURE.md) for the representation-first
layout and conventions, [REFERENCES.md](REFERENCES.md) for canonical textbooks
and citation keys, [PHASES.md](PHASES.md) for the research subphases,
[ROADMAP.md](ROADMAP.md) for milestones, and [CONTRIBUTING.md](CONTRIBUTING.md)
for contributor details.

## Source authority

When sources disagree, follow this strict order:
1. Local Lean source and passing `node check.mjs` runs define current reality.
2. [ARCHITECTURE.md](ARCHITECTURE.md), [ROADMAP.md](ROADMAP.md),
   [PHASES.md](PHASES.md), and active `plans/*.md` files define approved target
   plans.
3. Exact cited sections of [REFERENCES.md](REFERENCES.md) define target
   mathematical statements, adapted to our documented conventions.

Never treat a planned refactor or planned theorem as already implemented, and
always inspect actual Lean files before relying on documentation.

**Consult local textbook PDFs first.** For mathematical references, open the
relevant PDF in `textbooks/` and read the cited section before searching online.
Check the edition, theorem statement, hypotheses, and proof against
[REFERENCES.md](REFERENCES.md). Git ignores `textbooks/`, so if a PDF is
missing in a linked worktree, check `textbooks/` in the main checkout listed
first by `git worktree list`. Use online sources to supplement the local
readings, fill gaps when a source is unavailable, or cross-check details.

## Working on a subphase

- Before starting a new subphase or branch, run `git fetch origin`, branch
  from `origin/main`, and check the latest phase/subphase numbering in
  [PHASES.md](PHASES.md).
- Work on **one subphase** from [PHASES.md](PHASES.md) at a time unless asked otherwise.
- Before writing Lean code, inspect existing definitions, the subphase's readings,
  and pinned Mathlib `v4.36.0` under `.lake/packages/mathlib`.
- For new multi-file mathematical subphases, write a short Markdown
  implementation plan (target statement, hypotheses, proof outline, worked
  example, and Lean file paths) before coding; skip this for small edits,
  bugfixes, or website/docs changes.
- If pausing before completion, record the first unfinished proof in the subphase
  notes; never commit `sorry` or `admit`.

## Formalizing a paper

- Start every new paper, including foundational papers, in a downstream Lean
  project in the author's repository or [GameTheoryLib/papers](https://github.com/GameTheoryLib/papers).
  Pin a GameTheoryLib commit, import its public API and check the paper in
  its own project. Keep edition notes, specialized models, notation, local
  proofs, numbered statements and errata there.
- Search Mathlib and GameTheoryLib first. Propose independently useful code
  in a separate library PR with a citation and consumer test. Put general
  mathematics in `MathlibExtras/`, reusable game theory in its owning pillar,
  and reusable games or counterexamples in `Examples/`. After merge, update
  the downstream pin and use the public declarations.
- Prove each needed premise or expose it as an explicit Lean hypothesis and
  report the claim as conditional. Never introduce an axiom, `sorry` or
  `admit` for missing material. Record excluded items and reasons separately.
- `GameTheoryLib/Papers/` is frozen to `Candogan2011` and
  `MondererShapley1996b`. Maintain the existing wrappers only. Do not add
  maps or numbered results, or rebuild CMOP11 downstream. See the
  [architecture policy](ARCHITECTURE.md#paper-formalizations) and
  [listing workflow](website/README.md#adding-a-formalized-paper).

## Before writing a declaration

- **Reuse Mathlib first.** Search Mathlib and `GameTheoryLib/` before defining anything
  new; never restate a Mathlib lemma under a new name. In Mathlib `v4.36.0`, prefer
  `Convexity.StdSimplex` over deprecated `stdSimplex`, and reuse `Order.SaddlePoint`,
  `Topology.Sion`, `Topology.MetricSpace.Contracting`,
  `InformationTheory.KullbackLeibler`, and `Probability.Kernel`.
- **Module placement.** Place files under the matching active pillar under
  `GameTheoryLib/` (inspect existing directories first). Create a new pillar
  directory (such as `Information/` or `Repeated/`) only when adding proved code.
- **Separate general math and definitions.** Put reusable analysis, matrix, or
  measure-theory lemmas in `GameTheoryLib/MathlibExtras/` under
  `namespace GameTheoryLib.MathlibExtras` (with `TrajectoryMeasure.lean` in
  `GameTheoryLib.MathlibExtras.Trajectory`) rather than inside game files.
  Within GameTheoryLib these modules may import only other
  `GameTheoryLib.MathlibExtras.*` leaves. Put game-specific applications in
  the owning pillar.
  For multi-file subfolders, follow Mathlib's `Defs.lean` (minimal definitions +
  trivial `rfl` lemmas) vs. `Basic.lean` (definitions + initial API) convention.
- **Keep theory, umbrellas, and examples separate.** Every subdirectory `D/`
  under `GameTheoryLib/` has an import-only sibling umbrella `D.lean` (with a
  `# Title` and one-sentence summary docstring, zero declarations). Re-export
  active theory pillar umbrellas in [GameTheoryLib.lean](GameTheoryLib.lean).
  Place worked games and counterexamples under `GameTheoryLib/Examples/` and
  re-export them only in [GameTheoryLib/Examples.lean](GameTheoryLib/Examples.lean).
  Leaf modules never import umbrella barrels.
- **Objective field names carry the sign convention.** On game structures, name
  objective fields `payoff` (higher is better) or `cost` / `loss` / `risk`
  (lower is better) — never a neutral `u` or `value`. See
  [ARCHITECTURE.md](ARCHITECTURE.md#payoff-vs-cost-sign-convention) for the
  per-pillar convention and the `CongestionGame` cost-native exception.
- **Lean 4 module header.** Every file under `GameTheoryLib/` starts with `module`,
  uses `public import` only for dependencies needed in public signatures, carries a
  `/-! # Title ... -/` module docstring, and opens `public section` (with explicit
  `@[expose]` only on `abbrev`s, structures, and defs meant to unfold — preferred
  on theorem-only modules and modules with heavy `noncomputable def`s) or
  `@[expose] public section` inside `namespace GameTheoryLib` (or sub-namespaces).

## Writing statements

- State the most general result the proof gives: prefer `Finite` over `Fintype` when
  computable enumeration is unused, avoid `LinearOrder` where `Preorder` suffices,
  and avoid baking finiteness into core definitions.
- Delete unused hypotheses; never silence linters with `_`.
- Prefer one fact per declaration: split statements with three or more `∧`-parts
  unless bundling a small worked-example witness (such as an improvement cycle).
- Do not put explicit `@`-plumbing in public declaration signatures.
- Annotate numeric binders with their type (e.g. `∃ c > (0 : ℝ), ...`) so Lean does
  not elaborate them as `ℕ`.
- Never change an existing public declaration's statement without updating callers
  and calling it out explicitly in the summary/PR.
- **Zero `sorry`, zero `admit`, standard axioms only** (`propext`,
  `Classical.choice`, `Quot.sound`). Keep [lean-toolchain](lean-toolchain) and
  [lake-manifest.json](lake-manifest.json) unchanged unless intentionally updating
  dependencies.

## Documentation and citations

- Give every module a `/-! # Title ... -/` header and every public definition,
  structure, inductive type, and non-`@[simp]` theorem a `/-- ... -/` docstring.
- For textbook or paper theorems, end the docstring with:
  `Reference: <Author>, *<Title>* (<edition or year>), <section or theorem>.`
  Omit `Reference:` on internal helper lemmas.
- **Math in Markdown:** GitHub applies Markdown before it reads `$...$`, which drops
  the backslash of `\{`, `\|` and `\,` and can turn `*` and `_` into emphasis. Write
  such formulas as `` $`...`$ `` or in a ```` ```math ```` block. Use `\mathrm` instead of
  `\operatorname`, which GitHub refuses. In link text, put a word before and after the
  formula. `node check.mjs --site` reports every formula that would break.
- `doc-gen4` (under `docbuild/`) builds the `/docs/` API reference and
  [website/Inspect.lean](website/Inspect.lean) extracts summaries and proof
  dependencies automatically; do **not** edit `website/lib/notes.mjs` unless
  curating short graph/search display titles.

## Editing and verification

- Edit Lean files surgically; never run bulk regex or `sed` rewrites over Lean source.
- Exercise new public theorems in the matching pillar suite under `tests/`
  (keeping [tests/Consumer.lean](tests/Consumer.lean) as a concise root-import
  quickstart) and worked examples under `tests/Examples/<Pillar>Consumer.lean`
  (keeping [tests/ExamplesConsumer.lean](tests/ExamplesConsumer.lean) as a small
  umbrella smoke test). List headline/landmark theorems in [Audit.lean](Audit.lean)
  under the matching phase or worked-example pillar subsection.
- Keep sections in `tests/Examples/<Pillar>Consumer.lean` and
  [tests/MathlibExtrasConsumer.lean](tests/MathlibExtrasConsumer.lean),
  tables in [REFERENCES.md](REFERENCES.md), and entries in
  [blueprint/src/references.bib](blueprint/src/references.bib) sorted
  alphabetically. Keep umbrella docstrings concise at the topic level rather than
  enumerating every leaf module, and record subphase completion in
  [PHASES.md](PHASES.md) and [ROADMAP.md](ROADMAP.md) instead of repeating
  phase-range lists in [README.md](README.md) or [ARCHITECTURE.md](ARCHITECTURE.md).
- Scope verification to what changed from the repository root:
  - **While proving inside a leaf module**, use `lean-lsp` MCP tools
    (`lean_goal`, `lean_diagnostic_messages`, `lean_multi_attempt`,
    `lean_hover_info`, and search tools) when available for fast feedback;
    defer umbrella updates, [Audit.lean](Audit.lean), and docs until leaf
    proofs stabilize.
  - **While iterating on a module and its tests**, build only the edited leaf
    module and its matching pillar consumer in one command
    (`lake build --wfail GameTheoryLib.<Module> tests.<Pillar>Consumer` or
    `tests.Examples.<Pillar>Consumer`, or `lake test --wfail` for the cached
    test suite).
  - **Docs-, `plans/`-, `blueprint/src/`-, or website-only changes
    (`website/` except `Inspect.lean`)** — and rebases where `origin/main`
    touched no Lean, `tests/`, `Audit.lean`, `lakefile.toml`, or `check.mjs`
    files (~3s; skips Lean while checking module/bibliography conventions, the
    catalog fingerprint, links, `doc-gen4` anchors, blueprint macros, and graph
    invariants):

```sh
node check.mjs --site
git diff --check
```

  - **Before finishing any Lean, `lakefile`, `check.mjs`, `Audit.lean`,
    `tests/`, or `website/Inspect.lean` change** — or any rebase where
    `origin/main` or conflict resolution touched those files (single-pass build
    of `GameTheoryLib` and cached `tests`, audit, catalog refresh when sources
    changed, and site tests):

```sh
node check.mjs
git diff --check
```

- For a completed subphase, add curated landmark definitions/theorems to
  `blueprint/src/`, tick the subphase in [PHASES.md](PHASES.md) (linking the
  proved result and example), update [ROADMAP.md](ROADMAP.md), and keep the
  pillar topic summary in [README.md](README.md) and module tree in
  [ARCHITECTURE.md](ARCHITECTURE.md) in sync before the final `node check.mjs`
  (so `\lean{...}`, `\uses{...}`, `references.bib`/`REFERENCES.md` sorting, and
  Markdown links/math are verified in one pass; if you make doc-only edits
  after `node check.mjs`, re-run `node check.mjs --site`).

# Contributing to GameTheoryLib

Keep pull requests focused and reviewable in one sitting: a clean theorem, a
reusable API lemma, a worked counterexample, or a documentation improvement is
a great start. Check [PHASES.md](PHASES.md) and [ROADMAP.md](ROADMAP.md) for
open subphases and milestones, and see [AGENTS.md](AGENTS.md) for concise rules
for coding agents. Open an issue to claim a theorem or discuss a new core
definition before building on it.

## Start a branch

Requirements: Git, [Lean via elan](https://lean-lang.org/install/), and
Node.js 20 or newer (no `npm install` is needed).

```sh
git clone https://github.com/GameTheoryLib/GameTheoryLib.git
cd GameTheoryLib
git switch main
git pull --ff-only
git switch -c feat/my-theorem
```

On a fresh checkout, run `node check.mjs --cache`. It automatically scans all
`Mathlib.*` imports in the repository, downloads only the matching Mathlib cache
files, and runs the full verification suite. Keep `lean-toolchain` and
`lake-manifest.json` unchanged unless making an intentional dependency update.

## Develop

| While working on | Quick feedback from the repository root |
|---|---|
| One Lean module + pillar tests | `lake build --wfail GameTheoryLib.NormalForm.TwoPlayer tests.NormalFormConsumer` (substitute your module/suite) |
| Cached consumer test suite | `lake test --wfail` |
| Full Lean + tests + audit | `lake build --wfail GameTheoryLib tests` then `lake env lean -EhasSorry Audit.lean` |
| Website / blueprint / docs only | `node check.mjs --site` or `node website/build.mjs --serve` |

### Library conventions

- **Pillar layout:** Place modules in the matching active pillar under
  `GameTheoryLib/` (inspect existing directories first). Create new pillar
  directories only when adding actual proofs.
- **Root, umbrellas, and examples:** Every subdirectory `D/` under
  `GameTheoryLib/` has an import-only sibling umbrella `D.lean` (with a
  `# Title` + summary docstring and zero declarations). Re-export active theory
  pillar umbrellas in [GameTheoryLib.lean](GameTheoryLib.lean). Keep worked
  games and counterexamples under `GameTheoryLib/Examples/` and re-export them
  in [GameTheoryLib/Examples.lean](GameTheoryLib/Examples.lean). Leaf modules
  must import specific leaf modules rather than umbrella barrels.
- **Papers.** Keep numbered results under the opt-in
  [Papers umbrella](GameTheoryLib/Papers.lean). Follow the
  [paper workflow](website/README.md#adding-a-formalized-paper) for edition
  checks, wrapper names, the consumer suite and the website table.
- **Lean 4 modules, linters & minimal assumptions:** Use Lean 4's `module` header
  (`module`, `public import`, `@[expose] public section`), keep declarations in
  the `GameTheoryLib` namespace, reuse Mathlib first, and prefer `Finite` over
  `Fintype` or `Preorder` over `LinearOrder` whenever the proof allows it.
  [lakefile.toml](lakefile.toml) enables `relaxedAutoImplicit = false` and
  `weak.linter.mathlibStandardSet = true`, and `node check.mjs` builds with
  `--wfail`. Avoid explicit `@`-plumbing in public signatures.
- **Docstrings & citations power API docs and the website automatically:** Write a
  clear module header (`/-! # Title ... -/`) and declaration docstrings
  (`/-- ... -/`). For textbook or paper results, end the docstring with
  `Reference: <Author>, *<Title>* (<edition or year>), <section or theorem>.`
  Give each cited work a [role and scope](REFERENCES.md#choosing-a-role) and
  add its full title and publication year to [the bibliography](blueprint/src/references.bib).
  Identify the version used when numbering differs between editions or drafts.
  `doc-gen4` (under `docbuild/`) generates the full `/docs/` API reference and
  [website/Inspect.lean](website/Inspect.lean) extracts summaries and proof
  dependencies — you do **not** need to edit `website/lib/notes.mjs` for new
  declarations or modules.
- **Axiom auditing:** [Audit.lean](Audit.lean) automatically verifies **every**
  declaration across all `GameTheoryLib/**/*.lean` files against
  `{propext, Classical.choice, Quot.sound}`. Add a `#print axioms` line in
  `Audit.lean` only for **headline / landmark theorems**, under the matching
  phase or worked-example pillar subsection.
- **Consumer tests & merge-friendly organization:** Add worked-example checks
  to the matching per-pillar suite under `tests/Examples/<Pillar>Consumer.lean`
  (keeping [tests/ExamplesConsumer.lean](tests/ExamplesConsumer.lean) as a small
  umbrella smoke test). Keep sections in `tests/Examples/<Pillar>Consumer.lean`
  and [tests/MathlibExtrasConsumer.lean](tests/MathlibExtrasConsumer.lean),
  tables in [REFERENCES.md](REFERENCES.md), and entries in
  [blueprint/src/references.bib](blueprint/src/references.bib) sorted
  alphabetically. Keep umbrella docstrings concise at the topic level (without
  listing every leaf file), and record subphase completion in
  [PHASES.md](PHASES.md) and [ROADMAP.md](ROADMAP.md) rather than repeating
  phase-range lists in [README.md](README.md) or [ARCHITECTURE.md](ARCHITECTURE.md).
- **Catalog generation & verification:** `website/catalog.json` is generated
  locally (and gitignored) whenever you run `node check.mjs` or
  `node website/build.mjs --refresh`. Keep both `website/catalog.json` and
  `website/dist/` out of Git.

### Contribute results from a paper

Paper-specific formalizations live either in the community archive
[GameTheoryLib/papers](https://github.com/GameTheoryLib/papers) (submitted via
pull request or the
[Submit or list a paper](https://github.com/GameTheoryLib/papers/issues/new?template=submit-paper.yml)
form, and published under `gametheorylib.org/papers/<Key>/`) or in their authors'
own repositories, and are listed on the
[papers page](https://gametheorylib.org/papers.html). Open a pull request here
for the parts that others can reuse: general lemmas, short worked examples, and
classic papers that the library should follow result by result. Check that:

- [ ] it builds with `node check.mjs`, without `sorry` and with standard axioms only;
- [ ] it uses the existing game structures and follows [AGENTS.md](AGENTS.md);
- [ ] docstrings cite the paper and the number of the result;
- [ ] general lemmas are separate from the notation of the paper.

To list a paper from the form, a maintainer adds one entry to
[external.mjs](website/lib/papers/external.mjs).

## Verify and submit

Run `node check.mjs` before opening a pull request that touches Lean, tests, or
build configuration (or `node check.mjs --site` for website-, blueprint-, or
docs-only changes, once a local `website/catalog.json` exists). `node check.mjs`
checks module/style and statement conventions, builds the library, examples,
papers, and cached consumer test suites under `tests/` (also runnable via
`lake test`) with `--wfail` and `-EhasSorry`, runs [Audit.lean](Audit.lean),
refreshes `website/catalog.json` when Lean sources changed, and runs all
website tests.

```sh
git status --short
git diff --cached --check
```

Open a pull request into `main` citing the textbook or paper reference for any
new mathematical statement. The [Check workflow](.github/workflows/check.yml)
runs `node check.mjs --cache` and verifies that tracked files stay clean.
Merging to `main` automatically deploys the verified site via
[pages.yml](.github/workflows/pages.yml).

# Contributing to Lean4Games

Keep a pull request small enough to review in one sitting. A short proof,
an example that tests an assumption or a clearer explanation is a good start.
Discuss a new definition or a dependency change before building on it.

## Start a branch

Use Git, [Lean via elan](https://lean-lang.org/install/) and Node.js 20 or
newer. With access to the private repository, clone it once.

```sh
git clone https://github.com/hassanmunif/Lean4Games.git
cd Lean4Games
```

Start each change from an up-to-date `main`. Choose a name for your branch
that describes the work.

```sh
git switch main
git pull --ff-only
git switch -c clarify-best-replies
```

On a fresh checkout, run `node check.mjs --cache` from the repository root.
It fetches the pinned dependencies and the relevant mathlib cache before
running the checks. Keep `lean-toolchain` and `lake-manifest.json` in place.
Reserve `lake update` for a deliberate dependency change. There are no npm
dependencies.

## Develop

| While working on | Quick feedback from the repository root |
|---|---|
| One Lean module | `lake build Lean4Games.Dominance` (substitute your module) |
| Library and examples | `lake build` then `lake env lean Audit.lean` |
| Website | `node --test website/test.mjs` or `node website/build.mjs --serve` |

Follow the module headers and proof style in the [library](Lean4Games/).
Keep game theory in the `Lean4Games` namespace and reuse mathlib for
general mathematics. State the hypotheses in the theorem and explain
why they matter.

- Import reusable modules in [Lean4Games.lean](Lean4Games.lean). Keep worked
  games behind separate imports such as [Examples](Lean4Games/Examples.lean).
  If a new module is reachable from neither entry point, import it in both
  [Audit.lean](Audit.lean) and [the inspector](website/Inspect.lean).
- Add one `#print axioms Lean4Games.your_theorem` line to `Audit.lean` for
  each new public theorem. Update the line when renaming or removing it.
- After editing Lean package sources, the toolchain, Lake configuration,
  manifest or inspector, run `node website/build.mjs --refresh`. Review
  `git diff -- website/catalog.json` and include it with the change.
  Keep generated pages in `website/dist` out of Git. The
  [website guide](website/README.md) covers previewing and testing the UI.

## Verify and submit

Run `node check.mjs` before requesting review. It builds the library and
examples, audits their axioms, compiles the [consumer example](tests/Consumer.lean),
compares the saved catalog with Lean and runs the website tests. It leaves
the tracked catalog untouched.

If Lean reports `sorry` or `admit`, finish the proof. If the audit names
an unexpected axiom, trace the indicated declaration and its dependencies.
Explain changes to the use of `propext`, `Classical.choice` or `Quot.sound`
in the pull request. Compare the output with the
[verification results](README.md#verification-results).

Inspect `git status --short` and stage just the intended files. This example
assumes a docstring change in the dominance module and a refreshed catalog.

```sh
git add Lean4Games/Dominance.lean website/catalog.json
git diff --cached --check
git diff --cached
git commit -m "Clarify which actions are available to a best reply"
git push -u origin HEAD
```

Open a pull request into `main`. Describe the change and the checks you ran.
Use a draft for early feedback. Push follow-up commits to the same branch.
If `main` changes the same Lean files, resolve those changes first and
regenerate the catalog from the combined sources.

The [Lean and website job](.github/workflows/check.yml) runs on pull requests
into `main` and pushes to `main`. Before merging, review the statement,
assumptions, examples and catalog diff as applicable, and wait for a passing
check on the latest revision. If CI is unavailable, run the full check in a
fresh checkout of that revision and record the result in the pull request.

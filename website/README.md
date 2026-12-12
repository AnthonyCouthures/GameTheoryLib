# Lean4Games website

From the repository root, use Node.js 20 or later. No npm installation,
browser extensions or external services are needed.

On Windows, double-click [serve.bat](../serve.bat) to build the site and
open it in your default browser. Keep the console window open while browsing.
Close it to stop the server. If port 4173 is busy, the launcher picks a free port.

To start the server from a terminal on any platform, run

```sh
node website/build.mjs --serve
```

Open [the local preview](http://127.0.0.1:4173/). The server binds to
loopback and serves only the files generated for this build. Stop it with
Ctrl+C. Set `PORT` to choose another port.

For offline use, run `node website/build.mjs` and open
`website/dist/index.html` in a browser. The generated directory is ignored
by Git. All pages, search data, styles and graphics use relative links.

## Updating the catalog

After changing Lean sources, run:

```sh
node website/build.mjs --refresh
node check.mjs
```

The refresh runs `lake build` and [Inspect.lean](Inspect.lean), writes
[catalog.json](catalog.json), and rebuilds the pages. The full check
(`node check.mjs`) compares a fresh Lean inspection against the saved catalog
without modifying it. For site-only edits, run `node --test website/test.mjs`
for fast feedback without invoking Lean.

## Architecture & scaling

- **Automatic docstring & Mathlib extraction:** [Inspect.lean](Inspect.lean)
  extracts module headers, declaration docstrings (`findDocString?`), local
  dependencies, axioms, and exact `Mathlib.*` module locations directly from
  the compiled Lean environment. New Lean modules and declarations appear on
  the site automatically with clickable `mathlib4_docs` links.
- **Optional editorial overrides:** [notes.mjs](lib/notes.mjs) holds optional
  curated titles, module ordering, and expanded explanations for flagship
  results. Contributors do not need to edit it when adding Lean theorems.
- **Pillar-grouped dependency graph:** [dependencies.mjs](lib/dependencies.mjs)
  renders an overview of all results, a module-import graph, and one focused
  subgraph per library pillar (with direct cross-pillar prerequisites), ordered
  deterministically from module and source positions.
- **Whole-package axiom sweep:** `Audit.lean` verifies every declaration across
  `Lean4Games/**/*.lean`; `progress.html` reports both whole-package status and
  headline `#print axioms` reports.
- **Tests:** [test.mjs](test.mjs) rebuilds the site and checks local links,
  fragments, exact Lean excerpts, doc-backed summaries, axiom safety, pillar
  and module graph paths, and the Lean-evaluated example payoff matrix.

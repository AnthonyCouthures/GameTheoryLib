# Lean4Games website

From the repository root, use Node.js 20 or later. No npm installation,
browser extensions or external services are needed.

```sh
node website/build.mjs --serve
```

Open [the local preview](http://127.0.0.1:4173/). The server binds to
loopback and serves only the files generated for this build. Stop it with
Ctrl+C. Set `PORT` to choose another port.

For offline use, run `node website/build.mjs` and open
`website/dist/index.html` in a browser. The generated directory is ignored
by Git. All the pages, search data, styles and graphics use relative links.
External references to GitHub and mathlib require an internet connection.
Run the build again and reload after edits. Restart the preview if the set
of pages changes.

## Updating the catalog

After changing the package, use the [project build instructions](../README.md#build-and-check)
to set up the pinned toolchain and dependencies. Then run

```sh
node website/build.mjs --refresh
node check.mjs
```

The refresh runs `lake build` and [Inspect.lean](Inspect.lean), then writes
[catalog.json](catalog.json) and rebuilds the pages. Review the catalog diff
with the Lean change. The [full check](../CONTRIBUTING.md) compares a fresh
inspection with the saved catalog without rewriting it. For site-only edits,
run `node --test website/test.mjs` for quick feedback without Lean.

The site uses Lean’s `collectAxioms` on each declaration. The “In
audit” column separately records which theorems have a `#print axioms`
command in [Audit.lean](../Audit.lean).

A normal site build checks a hash of the package sources, toolchain,
manifest, Lake configuration and inspector. It stops on stale inputs.
Line endings are normalized so the same catalog works across platforms.
The website sits outside the Lake targets. Editing it never requires
adding an import in the library.

## Extending the site

- The inspector reads the modules reachable from its imports. The build checks
  coverage of `Lean4Games/**/*.lean`. Follow the [contribution guide](../CONTRIBUTING.md)
  when adding modules and axiom reports.
- [notes.mjs](lib/notes.mjs) supplies reader-facing names, explanations
  and module introductions. New declarations fall back to their Lean name
  and type. Review the explanations when assumptions change.
- [catalog.mjs](lib/catalog.mjs) connects Lean declarations to source
  ranges. The catalog includes named theorems, types, definitions and
  instances with source locations, including derived instances. It omits
  constructors and compiler helpers. References are direct constants in
  the elaborated type or value, restricted to indexed names. References
  hidden inside generated helpers are outside this view.
- The [results graph](lib/dependencies.mjs) includes the theorems and
  `Improves`. It suppresses redundant arrows when a longer path already
  connects the same nodes. The detail panel keeps all direct local links.
  The module view uses imports within the package. Game definitions and
  elimination rules link to local sources. The [external links](lib/library.mjs)
  cover selected mathlib results.
- The [example](lib/guides.mjs) uses the evaluated Lean payoff pairs.
  Its walkthrough, the miniature illustrations and the mixed-strategy
  surface on the overview are editorial. Review them if the game changes.
- [Tests](test.mjs) rebuild the site and check local links, line anchors,
  excerpts, axiom coverage, graph paths and the payoffs used in the example.
  To check the UI, use the search shortcut `/`, follow a proof to its
  source, switch graph views, and step through both example sequences on
  a desktop and a narrow screen.

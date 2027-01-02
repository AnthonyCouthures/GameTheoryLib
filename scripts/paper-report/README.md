# Paper Audit Report & Blueprint Graph Toolkit

Zero-dependency Lean 4 + Node.js 20+ toolkit for turning a `GameTheoryLib` paper formalization
into human-readable, referee-ready deliverables:

- **`dep_graph.html` + `dep_graph.svg` + `dep_graph.dot`** — Full-screen interactive classical Lean
  blueprint dependency graph with lane-routed arrows (pan/zoom, search, status filters,
  `GameTheoryLib` toggle, collapsible legend, click-to-open KaTeX statement + errata modals, and
  1-click SVG export), plus static SVG/DOT exports.
- **`README.md`** — GitHub front page with an axiom & non-vacuity witness check, visual scorecard,
  "What Lean found" highlights, embedded `dep_graph.svg`, and paper-to-Lean status table.
- **`AUDIT_REPORT.html`** — Zero-install single-file interactive report: a map of the whole paper that opens
  the steps of a chosen proof as readable cards, a card for every result with its maths and its Lean
  statement, side-by-side errata cards with
  copy-pasteable LaTeX fixes, Copy BibTeX, KaTeX math, dark mode, and Print-to-PDF support.
- **`AUDIT_REPORT.tex`** — Referee-ready LaTeX source (standard packages: `amsmath`, `booktabs`,
  `longtable`, `needspace`, `tcolorbox`, `tikz`) with an axiom check, TikZ blueprint graph,
  results table linked to numbered findings, typeset blind LaTeX audit, and references to the paper
  and GameTheoryLib.

## Quick start (zero copying from any repo using GameTheoryLib)

Because Lake checks out `GameTheoryLib` inside `.lake/packages/GameTheoryLib/`, run directly from
your paper repository root:

```sh
# 1. Build, then inspect the same checkout you intend to publish
lake build --wfail
lake env lean --run \
  .lake/packages/GameTheoryLib/scripts/paper-report/InspectPaper.lean \
  MyPaper MyPaper inspect.json

# 2. Generate README.md, dep_graph.svg, dep_graph.dot, AUDIT_REPORT.html, AUDIT_REPORT.tex
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \
  --manifest paper.json \
  --inspect inspect.json \
  --audit BLIND_AUDIT.md \
  --out .

# 3. Optional: compile PDF report (or open AUDIT_REPORT.html and Print -> Save as PDF)
pdflatex AUDIT_REPORT.tex
```

Pass `--dot` to `generate.mjs` to render `dep_graph.svg` with native Graphviz (`dot -Tsvg`)
when installed; without Graphviz, a deterministic built-in blueprint SVG layout is used automatically.

The first `MyPaper` imports the root module. The second selects a shared prefix for
declaration names and imported module paths. The root module itself may have a different
path. Choose a prefix that covers every in-scope result. For example, inspecting only
`GameTheoryLib.Papers.MondererShapley1996b` misses the sample's results in other
namespaces. The bundled reports use `--catalog` to cover those results.

The report's map and cards are in `cards.mjs`, which takes plain card data and does not read
`paper.json`. Choosing a result on the map opens its last step: the result and what it directly rests
on. "Show the whole proof" adds the earlier steps. `lanes.mjs` gives every arrow that passes a row a
free lane there, so no arrow runs behind a node. Link to a proof with `AUDIT_REPORT.html#proof-<id>`.
The design follows the [proof figures](https://vineethsvarma.github.io/simulators/proof-figures/) of
Vineeth S. Varma.

Both `--catalog` and `InspectPaper.lean` export the complete pretty-printed Lean statements
(including structure fields and definition bodies) so result cards show collapsible Lean 4 code.
`InspectPaper.lean` also accepts `--lib Prefix1,Prefix2` (defaulting to `GameTheoryLib`) and
records `leanVersion` and `libraryModules` for deep doc-gen4 links. When
`provenance.nonVacuityWitness.leanDecl` is declared, the generator verifies that the witness
compiled with only standard axioms.

`graph-view.mjs` sizes, pans and zooms the full-screen graph. A graph too wide for the screen starts at
a readable size for the reader to drag or pinch.

## What the axiom check covers

The report's authors assign each result a status (`proved`, `fixed`, `counterexample` or
`out_of_scope`). These labels drive the scorecard and graph colors. They describe the
authors' assessment of the paper. Review the mathematical summaries, qualifications,
errata and curated dependency arrows against the original source and the Lean statements.

The report computes a separate axiom check from `--inspect` or the library's `--catalog`.
It ignores any axiom lists in `paper.json`.

| Axiom check | Meaning |
|---|---|
| Verified | At least one result is in scope. Every in-scope result has a matching Lean name and recorded axiom list. The inspection contains only permitted axioms. |
| Unverified | No results are in scope, or some names or axiom lists are missing. |
| Failed | The inspection reports an unexpected axiom, including `sorryAx`, or a recorded list contains one. |

Lean's allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. An inspected
empty list means the declaration needs no axioms. Library nodes show their own evidence
when available. The coverage count includes only in-scope result rows.

Omit both flags to preview an unverified report. With either flag, the CLI exits
unsuccessfully unless the check is Verified. A missing file, duplicate inspected name,
invalid status or malformed axiom list (even for a helper) is an error.

Supply exactly one JSON document to `--inspect`, either as raw JSON or in the inspector's
`PAPER_INSPECT <json>` format. Only `--catalog` labels the CLI report as coming from
`website/catalog.json`. For external projects, regenerate the inspector file from the
compiled revision on each build. The generator relies on that input for the association
between the revision and the inspected declarations.

## Reference example

See [`sample/paper.json`](sample/paper.json) and the generated reference outputs in [`sample/`](sample/)
(built from `GameTheoryLib`'s own formalization of Monderer & Shapley 1996, `MS96b`).
Coding agents can mirror `sample/paper.json` directly as a concrete few-shot template.

For the two bundled reports, `--catalog` uses the same source fingerprint check as the
website. This includes results in theory and example namespaces. To refresh the committed
sample from the library root after `node check.mjs`, run

```sh
node scripts/paper-report/generate.mjs --catalog \
  --manifest scripts/paper-report/sample/paper.json \
  --audit scripts/paper-report/sample/BLIND_AUDIT.md --out scripts/paper-report/sample
```

## Writing human-friendly reports (style guidance for authors & agents)

- **Use the paper's own mathematical notation** in graph labels, errata cards, summaries, and `BLIND_AUDIT.md` (e.g., *"Theorem A"*, *"Fictitious Play"*, *"Footnote 6 tie rule"* — not raw CamelCase Lean identifiers).
- Put short Lean names only in parentheses or witness footers so coauthors and referees can read the entire PDF without knowing Lean; full Lean identifiers are placed automatically in the PDF Appendix.
- **Copyright hygiene:** Paraphrase theorem statements in your own mathematical wording (or reconstruct them via the Blind LaTeX Audit) rather than copy-pasting verbatim paragraphs or figures from paywalled PDFs.

## `paper.json` schema

| Field | Required | Description |
|---|---|---|
| `paper` | yes | `{ title, authors[], journal/booktitle, volume, number, pages/articleNumber, year, doi, url }` |
| `formalizer` | no | Name(s) or GitHub handle of whoever made the formalization, shown as "Formalized by: …" |
| `repo`, `commit` | no | Repository URL and pinned commit SHA for source links |
| `lean`, `gtlRev` | no | Lean version (e.g. `"4.36.0"`) and pinned `GameTheoryLib` commit |
| `checkFile` | no | Axiom-check file name (e.g. `"Check.lean"` or `"Axioms.lean"`) |
| `libraryNodes` | no | Optional list of `GameTheoryLib` declarations (`{ id, label, kind, module, blueprintLabel, summary }`) to show as top-layer blueprint foundations |
| `results` | yes | Ordered paper entries: `{ id, label, kind ("definition"\|"theorem"), status ("proved"\|"fixed"\|"counterexample"\|"out_of_scope"), leanDecl, file, line, summary, statement, dependsOn[]/uses[], usesLibrary[] }` |
| `results[].anchor` | no | Stable HTML fragment for published rows. Defaults to `result-1`, `result-2`, etc. |
| `private` | no | When `true`, emits `<meta name="robots" content="noindex, nofollow">` on `AUDIT_REPORT.html` and `dep_graph.html` |
| `errata` | no | Audit finding cards: `{ id, kind ("counterexample"\|"fixed"\|"strengthening"\|"omitted_case"), title, paperRef, resultId, leanDecl, file, line, printed, issue, counterexample, latexFix, leanSnippet, blindTranslation }` |
| `modelingAssumptions` | no | Explicit modeling deltas beyond the paper: `{ scope, paper, lean, boundary }` |
| `blindAuditProtocol` | no | Optional 1–2 sentence metadata note explaining how `BLIND_AUDIT.md` was produced and checked |
| `provenance` | no | Optional audit disclosure metadata: `{ auditDate, paperVersion, formalizerModel, blindAuditModel, humanReviewedBy, nonVacuityWitness: { leanDecl, file, line, note }, errataStatus, license }` |

# Paper Audit Report & Blueprint Graph Toolkit

Zero-dependency Lean 4 + Node.js 20+ toolkit for turning a `GameTheoryLib` paper formalization
into human-readable, referee-ready deliverables:

- **`dep_graph.html` + `dep_graph.svg` + `dep_graph.dot`** — Full-screen interactive classical Lean
  blueprint dependency graph (pan/zoom, search, status filters, `GameTheoryLib` toggle, collapsible
  legend, and click-to-open KaTeX statement + errata modals), plus static SVG/DOT exports.
- **`README.md`** — GitHub front page with `0 sorry` / axiom badges, visual scorecard,
  "What Lean found" highlights, embedded `dep_graph.svg`, and paper-to-Lean status table.
- **`AUDIT_REPORT.html`** — Zero-install single-file interactive report with pan/zoom blueprint graph,
  collapsible legend, click-to-open LaTeX statement modals, side-by-side errata cards with
  copy-pasteable LaTeX fixes, KaTeX math, dark mode, and Print-to-PDF support.
- **`AUDIT_REPORT.tex`** — Referee-ready LaTeX source (standard packages: `amsmath`, `booktabs`,
  `longtable`, `needspace`, `tcolorbox`, `tikz`) with a verification certificate, TikZ blueprint graph,
  results table linked to numbered findings, typeset blind LaTeX audit, and references to the paper
  and GameTheoryLib.

## Quick start (zero copying from any repo using GameTheoryLib)

Because Lake checks out `GameTheoryLib` inside `.lake/packages/GameTheoryLib/`, run directly from
your paper repository root:

```sh
# 1. Extract Lean declaration graph + axioms from your compiled root module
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

## Reference example

See [`sample/paper.json`](sample/paper.json) and the generated reference outputs in [`sample/`](sample/)
(built from `GameTheoryLib`'s own formalization of Monderer & Shapley 1996, `MS96b`).
Coding agents can mirror `sample/paper.json` directly as a concrete few-shot template.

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
| `results` | yes | Ordered paper entries: `{ id, label, kind ("definition"\|"theorem"), status ("proved"\|"fixed"\|"counterexample"\|"out_of_scope"), leanDecl, file, line, summary, statement, dependsOn[], usesLibrary[] }` |
| `errata` | no | Audit finding cards: `{ id, kind ("counterexample"\|"fixed"\|"strengthening"\|"omitted_case"), title, paperRef, resultId, leanDecl, file, line, printed, issue, counterexample, latexFix, leanSnippet, blindTranslation }` |
| `modelingAssumptions` | no | Explicit modeling deltas beyond the paper: `{ scope, paper, lean, boundary }` |
| `blindAuditProtocol` | no | Optional 1–2 sentence metadata note explaining how `BLIND_AUDIT.md` was produced and checked |
| `provenance` | no | Optional audit disclosure metadata: `{ auditDate, paperVersion, formalizerModel, blindAuditModel, humanReviewedBy, nonVacuityWitness: { leanDecl, file, line, note }, errataStatus, license }` |

# Fictitious Play Property for Games with Identical Interests (Lean 4)

![Axioms Verified](https://img.shields.io/badge/axioms-Verified-146c43) ![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-4d227a) [![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/) ![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963) ![License Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-475569)

Lean 4 formalization of **Dov Monderer, Lloyd S. Shapley**, *Fictitious Play Property for Games with Identical Interests*, Journal of Economic Theory, 68(1), 258–265, (1996), built on [GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib).

[DOI](https://doi.org/10.1006/jeth.1996.0014) · [Interactive Audit Report](https://gametheorylib.org/sample-report.html) · [Interactive Blueprint Graph](https://gametheorylib.org/sample-dep-graph.html) · [LaTeX Source](AUDIT_REPORT.tex) · [Blind LaTeX Audit](BLIND_AUDIT.md)

## Formalization scorecard

**Lean axiom check** · Verified · 7/7 results checked · only standard axioms (website/catalog.json)

The report authors classify the paper results below. The axiom check covers the in-scope Lean declarations.

| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope |
|---:|---:|---:|---:|
| **4** | **1** | **2** | **1** |

## Audit provenance & disclosure

- **Paper version audited:** Published PDF (Journal of Economic Theory 68(1), 258–265, 1996) *(audited 2026-12-29)*
- **Formalization model / tooling:** Human + AI-assisted (GameTheoryLib maintainers)
- **Blind audit model:** Independent session (no PDF access)
- **Human semantic review:** GameTheoryLib maintainers
- **Non-vacuity witness:** [`GameTheoryLib.Papers.MondererShapley1996b.remark2`](https://github.com/GameTheoryLib/GameTheoryLib/blob/main/GameTheoryLib/Papers/MondererShapley1996b.lean#L87) *(Verified: compiled · standard axioms)* — Instantiates finite identical-interests coordination games and explicit fictitious play paths.
- **Errata / author status:** Documented in GameTheoryLib paper notes
- **License:** Apache-2.0

## Audit findings

*Summary: 3 discrepancies / counterexamples.*

- ❌ **Second-order error constant in eq. (1.6) is too small for n ≥ 3** (Eq. (1.6), p. 262 · *Counterexample*): The constant $1$ works for $n=2$ but fails for $n=3$ players. Theorem A itself still holds with any $O(1/(t+1)^2)$ constant. (`GameTheoryLib.Examples.FictitiousPlayStep.exists_isFictitiousPlay_rise_lt`)
- 🔧 **Remark 2 requires Footnote 6's tie-breaking rule** (Remark 2, p. 264 · *Discrepancy*): After round 2 beliefs are $(1/2, 1/2)$ and every action is a best response; arbitrary tie-breaking allows settling at $(1, 1)$ forever. (`GameTheoryLib.Papers.MondererShapley1996b.remark2`)
- ❌ **FPPS is NOT invariant under strictly increasing utility transformations** (Remark 3, p. 264 · *Counterexample*): Fictitious play evaluates expected payoffs against mixed empirical beliefs; nonlinear monotone maps shift mixed indifference thresholds. (`GameTheoryLib.Papers.MondererShapley1996b.remark3`)

## Modeling assumptions & verification scope

- **Discrete-time indexing:** Rounds are 0-indexed (`t : ℕ`) inside `IsFictitiousPlay` and `beliefs s t` so `t = 0` corresponds to round 1. *(Pure reindexing shift (`t ↦ t + 1`); asymptotic limits and Cesàro averages are invariant.)*
- **Tie-breaking rule (Footnote 6):** Separated into two explicit predicates: `IsFictitiousPlay` (arbitrary ties) and `StaysOnBestResponse` (Footnote 6 persistence). *(Makes Remark 2's dependence on Footnote 6 machine-explicit rather than implicit in prose.)*
- **Remark 3 open conjectures:** Marked Out of scope; not formalized. *(Excluded intentionally because no proofs are given in the paper.)*

## Dependency graph (classical Lean blueprint)

[![Blueprint dependency graph](dep_graph.svg)](https://gametheorylib.org/sample-dep-graph.html)

*Click the graph (or open [the interactive blueprint](https://gametheorylib.org/sample-dep-graph.html)) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*

> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.

## Paper-to-Lean map

| Paper result | Status | Lean declaration | Notes |
|---|---|---|---|
| **Beliefs & FPP** | ✅ Proved | [`GameTheoryLib.StrategicGame.HasFictitiousPlayProperty`](https://github.com/GameTheoryLib/GameTheoryLib/blob/main/GameTheoryLib/Repeated/Learning/FictitiousPlay/Basic.lean#L115) | Empirical beliefs $f(t) = \frac{1}{t}\sum_{s=1}^t y(s)$ and the Fictitious Play Property (FPP); fixes the index typo $y(t)$ in the printed text. |
| **Lemma 1** | ✅ Proved | [`GameTheoryLib.Papers.MondererShapley1996b.lemma1`](https://github.com/GameTheoryLib/GameTheoryLib/blob/main/GameTheoryLib/Papers/MondererShapley1996b.lean#L40) | Convergence in beliefs to equilibrium is equivalent to Cesàro convergence. |
| **Eq. (1.6) Bound** | ❌ Counterexample | [`GameTheoryLib.Examples.FictitiousPlayStep.exists_isFictitiousPlay_rise_lt`](https://github.com/GameTheoryLib/GameTheoryLib/blob/main/GameTheoryLib/Examples/Repeated/FictitiousPlayStep.lean#L102) | 3-player counterexample showing the printed constant $1/(t+1)^2$ in eq. (1.6) is too small ($3/32 < 1/8$); Theorem A still holds with $4Bn^2/(t+1)^2$. |
| **Theorem A** | ✅ Proved | [`GameTheoryLib.Papers.MondererShapley1996b.theoremA`](https://github.com/GameTheoryLib/GameTheoryLib/blob/main/GameTheoryLib/Papers/MondererShapley1996b.lean#L53) | Every finite game with identical interests has the Fictitious Play Property. |
| **Remark 1 (Miyasawa)** | ✅ Proved | [`GameTheoryLib.Papers.MondererShapley1996b.remark1`](https://github.com/GameTheoryLib/GameTheoryLib/blob/main/GameTheoryLib/Papers/MondererShapley1996b.lean#L71) | Every nondegenerate $2 \times 2$ game has the Fictitious Play Property. |
| **Remark 2 (Ties)** | 🔧 Proved (fixed) | [`GameTheoryLib.Papers.MondererShapley1996b.remark2`](https://github.com/GameTheoryLib/GameTheoryLib/blob/main/GameTheoryLib/Papers/MondererShapley1996b.lean#L87) | Coordination game converges to $(1/2, 1/2)$ under Footnote 6's tie-breaking rule, but can settle at $(1,1)$ without a tie rule. |
| **Remark 3 (FPPS)** | ❌ Counterexample | [`GameTheoryLib.Papers.MondererShapley1996b.remark3`](https://github.com/GameTheoryLib/GameTheoryLib/blob/main/GameTheoryLib/Papers/MondererShapley1996b.lean#L114) | Counterexample refuting invariance of FPPS under strictly increasing utility transformations; the two-player improvement principle holds. |
| **Remark 3 Conjectures** | ⏭️ Out of scope | — | Two open conjectures at the end of Remark 3 (generic FPPS for identical-interests games); unproved in the paper. |

## Verify locally

```sh
lake exe cache get          # download Mathlib binaries
lake build --wfail          # build with warnings as errors
lake env lean Audit.lean   # print axioms of headline theorems
```

Regenerate the reports with fresh axiom evidence.

```sh
# From a GameTheoryLib checkout after running `node check.mjs`:
node scripts/paper-report/generate.mjs --catalog \
  --manifest path/to/paper.json --audit path/to/BLIND_AUDIT.md --out path/to/out
```

# Plan · Complete Formalization of Candogan, Menache, Ozdaglar & Parrilo (2011)

A zoomed-out, phased plan to complete the formalization of
Candogan, Menache, Ozdaglar & Parrilo, *"Flows and Decompositions of Games:
Harmonic and Potential Games"* (`[CMOP11]`, *Mathematics of Operations Research*
36(3), 474–503, 2011) on top of existing Phase 2D, and use it as
**`GameTheoryLib`'s first end-to-end formalized paper showcase**.

Detailed Lean signatures and proof outlines will be drafted one phase at a time
when starting each session.

---

## Guiding Principles & Local Source Rule

1. **Read the local PDFs first.** Always consult the published journal PDF
   `textbooks/CMOP11_Candogan-Menache-Ozdaglar-Parrilo.pdf` directly for exact
   definitions, statements, hypotheses, counterexamples, numbering, and proofs
   before searching online.
2. **Reusable theory in `NormalForm/`, paper mapping in a thin showcase.**
   General concepts introduced along the way (Aumann correlated equilibria,
   Helmholtz graph decomposition, near-potential $\varepsilon$-equilibrium
   bounds, and optional Pareto optimality) belong in
   `GameTheoryLib/NormalForm/`, keeping the core library representation-first.
   A thin showcase module maps every numbered result of `[CMOP11]` 1-to-1 to
   those declarations.
3. **Zero Brouwer/Kakutani blockers.** Every theorem in `[CMOP11]` uses finite
   sums, finite-dimensional linear algebra, and inner-product geometry—fully
   compatible with Lean 4 + Mathlib `v4.36.0`.

---

## Local References (`textbooks/`)

Always read from these local PDFs first during each session (in linked
worktrees where gitignored `textbooks/` is absent, read from the main
checkout):

| Key | File | Role |
|---|---|---|
| `[CMOP11]` | `textbooks/CMOP11_Candogan-Menache-Ozdaglar-Parrilo.pdf` | **Primary target** — published *Math. Oper. Res.* 36(3), 474–503 (2011), including Appendices A & B. All numbering below follows this published version. |
| `[CMOP11-arXiv]` | `textbooks/CMOP11_Candogan-Menache-Ozdaglar-Parrilo-arXiv.pdf` | `arXiv:1005.2405v2` preprint (2010); contains the extra §5.3 non-strategic Pareto optimality result (Lemma 5.4 & Thm. 5.9, cited by footnote 7 of the published paper). |
| `[COP13a]` | `textbooks/COP13a_Candogan-Ozdaglar-Parrilo-Dynamics.pdf` | Optional sequel — *Dynamics in near-potential games*, *Games and Economic Behavior* 82, 66–90 (2013). |
| `[COP13b]` | `textbooks/COP13b_Candogan-Ozdaglar-Parrilo-Geometry.pdf` | Optional sequel — *Near-Potential Games: Geometry and Dynamics*, *ACM Trans. Econ. Comput.* 1(2), Art. 11 (2013). |

---

## Current Coverage vs. Remaining `[CMOP11]` (Published MOR 2011)

Phase 2D ([plans/2D.md](2D.md), `GameTheoryLib/NormalForm/Decomposition/`)
already covers the core Hodge decomposition backbone:

| Published `[CMOP11]` Section / Results | Status in `GameTheoryLib` | Notes |
|---|---|---|
| §2.1 Lemma 2.1 ($\varepsilon$-eq perturbation) | Missing | Needed for §6 Thm. 6.3 |
| §3 Curl $\delta_1$, $\Delta_0, \Delta_1$, Thm. 3.1 (Helmholtz) | Partial | Have $\delta_0, \delta_0^*$; missing $\delta_1, \Delta_0, \Delta_1$, Thm. 3.1 |
| §4.1–4.2 Lemmas 4.1–4.6, Thm. 4.1 (Hodge decomposition) | **Mostly done** | **Inner-product weight check** needed (see below) |
| §4.2 Prop. 4.1 (subspace dimensions) | Missing | Exact `Module.finrank` formulas |
| §4.3 Bimatrix closed form (eq. (31)) & Ex. 4.1 (Gen. RPS) | Missing | Explicit $(A_P, B_P), (A_H, B_H)$ |
| §5.1 Thm. 5.1, Cor. 5.1, Thm. 5.2 (Potential games) | **Mostly done** | Missing Cor. 5.1 dimension |
| §5.2 Thm. 5.3 (harmonic payoff-difference characterization) | Missing | Added in published MOR 2011 (p. 489) |
| §5.2.1 Lemma 5.1, Prop. 5.1, Thm. 5.4 (Pure NE & $\dim(\mathcal{H}\oplus\mathcal{N})$) | Missing | Generically no pure NE + dimension |
| §5.2.2 Prop. 5.2, Cor. 5.2, Lemma 5.2, Thm. 5.5–5.6 (Mixed & CE) | Partial | Have Thm. 5.5; missing Correlated Eq., Prop. 5.2, Cor. 5.2, Thm. 5.6 |
| §5.3 Lemma 5.3, Thm. 5.7, Tables 4–6 (Zero-sum & identical interest) | Missing | Intersection dimensions + counterexamples |
| §6 Thm. 6.1–6.3 (Weighted inner product, projections & $\varepsilon$-eq) | Partial | Have unweighted Thm. 6.1; missing Thm. 6.2–6.3 |
| App. B Thm. B.1, Ex. B.1, Lemma B.1, Thm. B.2, Cor. B.1, Thm. B.3 | Missing | 2-player basis, 2-player CE = mixed NE, $M > 2$ strict CE inclusion |
| *(Optional, `[CMOP11-arXiv]` §5.3)* Lemma 5.4 & Thm. 5.9 | Missing | Non-strategic component & Pareto optimality alignment |

### Crucial Alignment Catch: Edge vs. Game Inner-Product Weighting

In Phase 2D (`FlowGraph.lean`), `FlowSpace` divides player $i$'s edge terms by
$h_i = |A_i|$, giving `PayoffSpace` the unweighted inner product and
characterizing normalized harmonic games by $\sum_i u_i(a) = 0$.
In `[CMOP11]` (§3 eq. (7), Thm. 5.6, §6 eq. (44)), `FlowSpace` carries the
**unweighted** edge inner product and game space carries the **$h_i$-weighted**
inner product $\langle u, \tilde{u} \rangle_{\mathcal{M},E} = \sum_i h_i \langle u_i, \tilde{u}_i \rangle$,
characterizing normalized harmonic games by $\sum_i h_i u_i(a) = 0$.

These coincide whenever all players have equal action counts ($h_i = h$,
including all existing $2 \times 2$ examples in `HodgeDecomposition.lean`), but
**differ on asymmetric games** such as `[CMOP11]` Example B.1 ($2 \times 3$),
Theorem 5.6, Theorem B.2, and Theorem 6.3's $\frac{2\alpha}{\sqrt{h_m}}$ bound.
Phase C1 reconciles this cleanly up front so every remaining theorem matches
published `[CMOP11]` verbatim.

---

## Target Module Additions

```text
GameTheoryLib/NormalForm/
├── Correlated.lean                     [C2] Add IsCorrelatedEquilibrium, IsApproxCE & Nash ⊆ CE ⊆ CCE
├── Pareto.lean (optional, arXiv §5.3)  [C3] IsParetoOptimal & basic properties
└── Decomposition/
    ├── PayoffSpace.lean                [C1] Weighted CMOP inner product (or clean bridge)
    ├── FlowGraph.lean                  [C1] Align unweighted C₁ inner product & divergence
    ├── Helmholtz.lean                  [C1] 3-cliques, curl δ₁, Δ₀/Δ₁, Thm. 3.1 Helmholtz decomposition
    ├── Subspaces.lean                  [C1] Thm. 5.3, Thm. 5.6 (∑ h_i u_i = 0) & Prop. 4.1 / Cor. 5.1 / Thm. 5.4 finrank
    ├── Bimatrix.lean                   [C1/C3] §4.3 bimatrix formulas, App. B Thm. B.1 basis & §5.3 𝒵/ℐ intersections
    ├── Harmonic.lean                   [C2] §5.2.1 pure NE (Prop. 5.1), §5.2.2 CE/mixed NE & App. B (Thm. B.2–B.3)
    ├── Efficiency.lean (optional)      [C3] [CMOP11-arXiv] §5.3 Lemma 5.4 & Thm. 5.9 (Pareto alignment)
    ├── Hodge.lean                      (existing core decomposition, updated for alignment)
    └── NearPotential.lean              [C3] Lemma 2.1, Thm. 6.2 closest potential/harmonic, Thm. 6.3 ε-eq transfer

GameTheoryLib/Examples/NormalForm/
└── HodgeDecomposition.lean             [C4] Extend (or add CMOP11Examples.lean) with Ex. 1.1, 2.1, 4.1, Ex. B.1, Tables 5–6

[Proposed showcase layer]
Papers/Candogan2011.lean                [C4] Thin 1-to-1 paper map + website "Papers" showcase prototype
```

---

## Phased Execution Plan

### Phase C1 · Inner-Product Alignment, Helmholtz Decomposition & Dimensions (§§3–4, §5.1–5.2)
**Goal:** Align the existing `Decomposition/` inner product with published
`[CMOP11]`, complete the graph-flow Helmholtz decomposition, and prove all
subspace dimension and bimatrix closed-form formulas.

- **Reading:** `[CMOP11]` §§3, 4.1–4.3, §§5.1–5.2, Appendix A (Lemmas 4.1–4.4, Prop. 4.1).
- **Deliverables:**
  1. Reconcile `FlowGraph.lean` / `Subspaces.lean` / `Hodge.lean` to `[CMOP11]`'s unweighted edge inner product and $h_i$-weighted game inner product; prove **Theorem 5.3** (payoff-difference characterization of $\mathcal{H}\oplus\mathcal{N}$) and **Theorem 5.6** ($\sum_i h_i u_i(a) = 0$ on $\mathcal{N}^\perp$, with equal-cardinality corollary $\sum_i u_i(a) = 0$), keeping all existing Phase 2D results and examples passing.
  2. `Helmholtz.lean`: 3-clique triangular flows $C_2$, curl $\delta_1 : C_1 \to C_2$ and adjoint $\delta_1^*$, $\delta_1 \circ \delta_0 = 0$, $\delta_1 \circ D = 0$, Laplacians $\Delta_0, \Delta_1$, and **Theorem 3.1** ($C_1 = \operatorname{im}\delta_0 \oplus \ker\Delta_1 \oplus \operatorname{im}\delta_1^*$).
  3. Exact `Module.finrank` characterizations: **Lemmas 4.1–4.3**, **Proposition 4.1** ($\dim\mathcal{P}, \dim\mathcal{H}, \dim\mathcal{N}$), **Corollary 5.1** ($\dim(\mathcal{P}\oplus\mathcal{N})$), and **Theorem 5.4** ($\dim(\mathcal{H}\oplus\mathcal{N})$).
  4. **§4.3 Bimatrix closed forms** (eq. (31)) and **Example 4.1** (Generalized Rock–Paper–Scissors).

---

### Phase C2 · Correlated Equilibria & Harmonic Equilibrium Theory (§5.2 & Appendix B)
**Goal:** Add full Aumann correlated equilibria to `NormalForm/` and prove all
pure, mixed, and correlated equilibrium results for harmonic games.

- **Reading:** `[CMOP11]` §§5.2.1–5.2.2, Appendix A (Lemma 5.2, Lemma A.1, Prop. 5.2), Appendix B (Thm. B.1–B.3, Lemma B.1, Cor. B.1, Ex. B.1).
- **Deliverables:**
  1. Extend `NormalForm/Correlated.lean` with **`IsCorrelatedEquilibrium`** (and `IsApproxCE`), plus the inclusions `Mixed Nash ⊆ CE ⊆ CCE` and payoff-difference invariance of CE.
  2. **Pure equilibria (§5.2.1):** Lemma 5.1 (indifference across all actions at any pure NE) and **Proposition 5.1** (harmonic games admitting a pure NE lie in a finite union of strict proper subspaces of $\mathcal{H} \oplus \mathcal{N}$).
  3. **Correlated & mixed equilibria (§5.2.2):** **Proposition 5.2** (linear-equality characterization of CE), **Corollary 5.2** (full indifference over all pure actions at any mixed NE), and **Theorem 5.5** (uniform mixed NE—already proved, updated to aligned harmonic subspace).
  4. **Appendix B (2-player vs. $M$-player CE structure):**
     - **Theorem B.1 & Example B.1:** Explicit $(h_1-1)(h_2-1)$-element basis of 2-player normalized harmonic games and the $2 \times 3$ continuum of mixed NE.
     - **Lemma B.1, Theorem B.2 & Corollary B.1:** For 2-player harmonic games ($h_1 \ge h_2$) with $\operatorname{rank} A = h_2 - 1$, every CE is a mixed NE with Player 2 playing uniformly, and when $h_1 = h_2$ the uniform profile is the unique CE; plus genericity witnessed via the Thm. B.1 basis.
     - **Theorem B.3:** For $M > 2$ players with $h^M > M(h^2 - 1) + 1$, correlated equilibria strictly contain mixed Nash equilibria (proved cleanly via `finrank` counting: finding a nonzero zero-marginal vector $v$ in the CE subspace so $x_{\mathrm{unif}} + \varepsilon v$ is a non-product CE).

---

### Phase C3 · Zero-Sum Intersections, Near-Potential Projections & Optional Pareto Alignment (§5.3, §6)
**Goal:** Complete the zero-sum/identical-interest comparison and §6
near-potential projection & $\varepsilon$-equilibrium transfer theorems.

- **Reading:** `[CMOP11]` §2.1 (Lemma 2.1), §5.3 (Lemma 5.3, Thm. 5.7), §6 (Thm. 6.1–6.3), Appendix A (Thm. 5.7); optionally `[CMOP11-arXiv]` §5.3 (Lemma 5.4, Thm. 5.9).
- **Deliverables:**
  1. **§5.3 Zero-sum & identical-interest decomposition:** Lemma 5.3 ($\mathcal{G} = \mathcal{Z} \oplus \mathcal{I}$) and **Theorem 5.7** (all intersection dimensions in Table 4), plus Tables 5–6 counterexamples (zero-sum potential game; identical-interest part is not the closest potential game).
  2. **§2.1 & §6 Near-potential games (`NearPotential.lean`):**
     - **Lemma 2.1:** $\varepsilon$-equilibrium transfer under uniform payoff perturbation $\|u - \tilde{u}\|_\infty \le \epsilon_0$.
     - **Theorem 6.1 & Theorem 6.2:** Orthogonality under $\|\cdot\|_{\mathcal{M},E}$ and closed-form projections onto the closest potential game ($\mathcal{P} \oplus \mathcal{N}$) and closest harmonic game ($\mathcal{H} \oplus \mathcal{N}$).
     - **Theorem 6.3:** Every $\varepsilon_1$-equilibrium of the closest potential game $\hat{\mathcal{G}}$ (at distance $\alpha = \|\mathcal{G} - \hat{\mathcal{G}}\|_{\mathcal{M},E}$) is an $\varepsilon$-equilibrium of $\mathcal{G}$ with $\varepsilon \le \max_m \frac{2\alpha}{\sqrt{h_m}} + \varepsilon_1$, and conversely.
  3. *(Optional bonus from `[CMOP11-arXiv]` §5.3, cited in published footnote 7)*: Define **`IsParetoOptimal`** in `NormalForm/` and prove Lemma 5.4 & Theorem 5.9 (modifying only $\mathcal{N}$ makes pure NE coincide with Pareto-optimal profiles).

---

### Phase C4 · Examples, Paper Showcase & Website Prototype
**Goal:** Package `[CMOP11]` as the first complete formalized paper on
`gametheorylib.org` and establish the template for future papers.

- **Deliverables:**
  1. Worked examples from `[CMOP11]` (Road-sharing Ex. 1.1, Battle of the Sexes Ex. 2.1, Generalized RPS Ex. 4.1, $2 \times 3$ harmonic game Ex. B.1, Tables 5–6).
  2. Thin paper showcase file (`Papers/Candogan2011.lean`, or chosen layout) mapping every numbered Lemma / Proposition / Theorem / Corollary of published `[CMOP11]` 1-to-1 to library declarations.
  3. Website **"Papers"** showcase design (theorem table, citation, links to `/docs/` and dependency graph, plus a template/workflow guide for external users).
  4. Full verification: `node check.mjs --refresh`, `Audit.lean` axiom sweep, blueprint & `doc-gen4` sync, `git diff --check`.

---

## Optional Follow-Up Track · Near-Potential Games (`[COP13a]` & `[COP13b]`)

Once `[CMOP11]` is complete, the two 2013 sequel PDFs already in `textbooks/`
extend §6 naturally into learning and optimization dynamics:
- **`[COP13a]` (*GEB* 2013, discrete-time dynamics):** Maximum pairwise
  difference (MPD) distance to potential games, convergence of discrete-time
  **better/best-response dynamics** to $\varepsilon$-equilibria (extending
  `NormalForm/Potential/Approximate.lean`), **logit response** stationary
  behavior, and **fictitious play** convergence to approximate equilibria.
- **`[COP13b]` (*ACM TEAC* 2013, geometry & continuous dynamics):** Convex
  optimization for closest potential games under equilibrium-preserving
  equivalences (and nonconvexity for weighted/ordinal potentials), plus
  continuous-time perturbed best-response dynamics and continuous-action
  near-potential games (bridging `NormalForm/Potential/Concave.lean`).

---

## Open Decisions Before Starting Phase C1

1. **Reconciling the $h_i$-weighted inner product:** Update Phase 2D's
   `FlowGraph.lean` / `PayoffSpace.lean` in-place to published `[CMOP11]`'s
   exact unweighted-$C_1$ / $h_i$-weighted-game convention (cleaner single
   canonical API; only updates `mem_normalizedHarmonicSubspace_iff_sum_eq_zero`
   to include `Fintype.card (A i)`), or keep Phase 2D's unweighted-game API and
   add `[CMOP11]`'s weighted inner product alongside it?
2. **Optional arXiv §5.3 Pareto optimality theorem:** Include `[CMOP11-arXiv]`
   §5.3 (Pareto alignment via $\mathcal{N}$, footnote 7 of published MOR 2011)
   in Phase C3, or stick strictly to the published MOR 2011 body + Appendices A–B?
3. **Showcase location:** Add a sibling `GameTheoryLib/Papers/` (excluded from
   `GameTheoryLib.lean` just like `Examples/`) in Phase C4, or keep paper maps
   in a top-level `Papers/` directory?

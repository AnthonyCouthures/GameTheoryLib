# Plan · Complete Formalization of Candogan, Menache, Ozdaglar & Parrilo (2011)

A zoomed-out, phased plan to complete the formalization of
Candogan, Menache, Ozdaglar & Parrilo, *"Flows and Decompositions of Games:
Harmonic and Potential Games"* (`[CMOP11]`, *Mathematics of Operations Research*
36(3), 474–503, 2011) on top of existing Phase 2D, and use it as
**`GameTheoryLib`'s first end-to-end formalized paper showcase**.

Detailed Lean signatures and proof outlines will be drafted one subphase at a
time when starting each session. See the [errata and proof notes](CMOP11-errata.md)
for the journal and preprint page references, counterexamples and Lean evidence.

---

## Guiding Principles & Local Source Rule

1. **Read the local PDFs first.** Always consult the published journal PDF
   `textbooks/CMOP11_Candogan-Menache-Ozdaglar-Parrilo.pdf` directly for exact
   definitions, statements, hypotheses, counterexamples, numbering, and proofs
   before searching online. Inspect `page_image` (not just `page_text`) for
   figures and payoff tables (Figures 1–2, Example 2.1 p. 479, Tables 2, 4–6,
   and B.1) so arrows and entries are never misread from OCR.
2. **Reusable theory in `MathlibExtras/` and `NormalForm/`, paper mapping in a
   thin showcase.** General math (Moore–Penrose pseudoinverses, cochain-complex
   Helmholtz decomposition) belongs in `GameTheoryLib/MathlibExtras/`. General
   normal-form concepts (Aumann correlated equilibria, $\varepsilon$-equilibrium
   perturbation, Pareto optimality, Hodge decomposition) belong in
   `GameTheoryLib/NormalForm/`, keeping the core library representation-first.
   A thin showcase module under `GameTheoryLib/Papers/` maps every numbered
   result of `[CMOP11]` 1-to-1 to those declarations.
3. **Zero Brouwer/Kakutani blockers.** Every theorem in `[CMOP11]` uses finite
   sums, finite-dimensional linear algebra, and inner-product geometry—fully
   compatible with Lean 4 + Mathlib `v4.36.0`.

---

## Resolved Design Decisions

1. **Inner-product weighting (in-place `[CMOP11]` alignment):** Update Phase 2D's
   `PayoffSpace.lean` and `FlowGraph.lean` **in-place** to published `[CMOP11]`'s
   exact convention: unweighted `FlowSpace` inner product (eq. (8)) and
   unweighted `divergence` $`\delta_0^*`$ (eq. (13)), paired with a dedicated
   `structure PayoffSpace (A : N → Type*) (𝕜 : Type*)` (keeping `𝕜` to minimize
   caller type-signature churn) carrying `[CMOP11]`'s $h_i$-weighted inner
   product on `ℝ` (eq. (44)). Keeping Phase 2D's $1/h_i$-weighted `FlowSpace`
   would define a *different* harmonic subspace $\mathcal{H}$ on asymmetric
   games (breaking Thm. 5.3, Thm. 5.6, Thm. B.1, Ex. B.1, Laplacian closed
   forms, and Thm. 6.2–6.3); updating in-place yields a single canonical API
   where `D|_{𝒩ᗮ}` remains an exact `LinearIsometry`, `D* = D†` (matching the
   exact same operator `[D₁†; ...; D_M†]` as §4.1's unweighted $C_0^M$
   pseudoinverse), `Hodge.lean` stays `starProjection`-based, and unnecessary
   `[∀ i, Nonempty (A i)]` hypotheses drop out of `FlowSpace`, `PayoffSpace`,
   `divergence`, `adjoint_coboundary`, `orthogonal_range_coboundary`, and
   `mem_orthogonal_nonStrategicSubspace_iff`.
2. **arXiv §5.3 Pareto optimality (included as Footnote 7 companion, corrected):**
   Include general Pareto optimality in `GameTheoryLib/NormalForm/Pareto.lean`
   and `[CMOP11-arXiv]` §5.3 (Lemma 5.4 & Theorem 5.9, cited by published
   footnote 7) in `GameTheoryLib/NormalForm/Decomposition/Efficiency.lean` during
   Phase C3. Document and fix the missing hypothesis in `[CMOP11-arXiv]`
   Theorem 5.9: making *all pure NE Pareto optimal* holds unconditionally, while
   *exact coincidence* of pure NE and Pareto-optimal profiles requires that a
   pure NE exists (impossible when $N_{\mathcal{G}} = \emptyset$, since every
   finite nonempty game has a Pareto-optimal profile). Keep the main showcase
   table strictly numbered to published MOR 2011 and display arXiv §5.3 in a
   clearly separated Footnote 7 companion section.
3. **Showcase location (`GameTheoryLib/Papers/`):** Place paper maps under
   `GameTheoryLib/Papers/` with sibling umbrella `GameTheoryLib/Papers.lean`,
   **excluded from `GameTheoryLib.lean`** just like `GameTheoryLib/Examples/`
   (and allowed to import leaf modules from both theory pillars and `Examples/`).
   Use thin 1–3 line `theorem` wrappers (rather than bare `alias`) matching
   `[CMOP11]`'s exact numbered statements, reusing `lakefile.toml`
   (`globs = ["GameTheoryLib.*"]`, `-EhasSorry`), `Audit.lean`,
   `website/Inspect.lean`, `docbuild/GenDocs.lean`, and `check.mjs`. Give
   `Papers` a dedicated `'paper'` role across the website/test pipeline
   (`dependencies.mjs`, `guides.mjs`, `home.mjs`, `catalog.mjs`, `html.mjs`,
   `build.mjs`, `test.mjs`) plus a dedicated `papers.html` showcase page so
   paper wrappers get `doc-gen4` anchors and axiom audits without double-counting
   core library theorems or cluttering the pillar cards and proof workbench.
4. **Reusable abstractions & cohesive module sizing:** Add
   `MathlibExtras/Pseudoinverse.lean` (SVD-free Moore–Penrose pseudoinverse for
   Lemma 4.4 and closed-form $\phi = \Delta_0^\dagger \sum_m \Delta_{0,m} u_m$),
   `MathlibExtras/Helmholtz.lean` (abstract 3-term inner-product complex +
   general finite `SimpleGraph` Helmholtz decomposition using the canonical
   $1/6$ triangle weight, reused directly by `Decomposition/Helmholtz.lean` via
   `gameGraph A` and `flowSpaceEquivEdgeFlow` instead of duplicating
   `TriangularFlowSpace`), put per-player Lemma 2.1 in
   `NormalForm/Potential/Approximate.lean`, use departure functions
   (`f : G.strategy i → G.strategy i`) for `IsApproxCE` in
   `NormalForm/Correlated.lean`, split heavy modules cleanly and acyclically
   (`Decomposition/Operators.lean`, `Decomposition/Dimensions.lean`,
   `Decomposition/HarmonicCE.lean`, `Examples/NormalForm/CMOP11.lean`) while
   keeping `Harmonic.lean` and `Hodge.lean` free of `Correlated.lean` and
   `MeasureTheory`, update `blueprint/src/chapters/03-static.tex` and examples
   incrementally per phase, and split Phase C1 into **C1a** and **C1b**.

---

## Local References (`textbooks/`)

Always read from these local PDFs first during each session (in linked
worktrees where gitignored `textbooks/` is absent, read from the main
checkout):

| Key | File | Role |
|---|---|---|
| `[CMOP11]` | `textbooks/CMOP11_Candogan-Menache-Ozdaglar-Parrilo.pdf` | **Primary target** — published *Math. Oper. Res.* 36(3), 474–503 (2011), including Appendices A & B. All numbering below follows this published version. |
| `[CMOP11-arXiv]` | `textbooks/CMOP11_Candogan-Menache-Ozdaglar-Parrilo-arXiv.pdf` | `arXiv:1005.2405v2` preprint (2010); contains the §5.3 non-strategic Pareto optimality result (Lemma 5.4 & Thm. 5.9, cited by footnote 7 of the published paper). |
| `[COP13a]` | `textbooks/COP13a_Candogan-Ozdaglar-Parrilo-Dynamics.pdf` | Optional sequel — *Dynamics in near-potential games*, *Games and Economic Behavior* 82, 66–90 (2013). |
| `[COP13b]` | `textbooks/COP13b_Candogan-Ozdaglar-Parrilo-Geometry.pdf` | Optional sequel — *Near-Potential Games: Geometry and Dynamics*, *ACM Trans. Econ. Comput.* 1(2), Art. 11 (2013). |

---

## Coverage of `[CMOP11]` (Published MOR 2011)

The [Phase 2D](2D.md) Hodge decomposition now includes the
[C1a geometry](CMOP11-C1a.md), [C1b formulas](CMOP11-C1b.md),
[C2 equilibrium results](CMOP11-C2.md),
[C3 comparisons, projections and efficiency](CMOP11-C3.md) and
[C4 examples and paper map](CMOP11-C4.md).

| Published `[CMOP11]` Section / Results | Status in `GameTheoryLib` | Notes |
|---|---|---|
| §§1–2 Ex. 1.1 and Ex. 2.1 | Proved | [Road-sharing cube](CMOP11-errata.md#road-sharing) and [Battle of the Sexes](CMOP11-errata.md#battle-of-the-sexes), including all edge weights |
| §2.1 Lemma 2.1 ($\varepsilon$-eq perturbation) | Proved | [Player-specific and uniform bounds](../GameTheoryLib/NormalForm/Potential/Approximate.lean) for pure and mixed play |
| §3 Curl, Laplacians and Thm. 3.1 | Proved | Abstract, finite graph and game graph Helmholtz decompositions (C1a) |
| §§4.1–4.2 Lemmas 4.1–4.6, Thm. 4.1 | Proved | Player operators, both products, unique normalization, scalar potential and component formulas |
| §4.2 Prop. 4.1 | Proved | `Dimensions.lean` includes additive identities valid for zero players |
| §4.3 Eq. (31) and Ex. 4.1 | Proved | `TwoPlayerGame` formulas and all four panels of Table 2 |
| §5.1 Thm. 5.1, Cor. 5.1, Thm. 5.2 | Proved | `finrank_potentialSubspace` gives the dimension in Cor. 5.1 |
| §5.2 Thm. 5.3 | Proved | `mem_harmonicSubspace_iff_sum_sub_eq_zero` |
| §5.2.1 Lemma 5.1, Prop. 5.1, Thm. 5.4 | Proved | Pure indifference, dimension, open dense complement and Haar nullity [with two active players](CMOP11-errata.md#pure-equilibria) |
| §5.2.2 Prop. 5.2, Cor. 5.2, Lemma 5.2, Thm. 5.5–5.6 | Proved | Switch equations, full mixed indifference, equal opponent sums, uniform play and weighted payoffs |
| §5.3 Lemma 5.3, Thm. 5.7, Tables 4–6 (Zero-sum & identical interest) | Proved | [Direct sum and all nine dimensions](../GameTheoryLib/NormalForm/Decomposition/ZeroSum.lean) for $h \ge 1$ and [both examples](../GameTheoryLib/Examples/NormalForm/CMOP11.lean) |
| §6 Thm. 6.1–6.3 (Weighted inner product, projections & $\varepsilon$-eq) | Proved | C1a orthogonality gives [unique nearest games and bidirectional transfer](../GameTheoryLib/NormalForm/Decomposition/NearPotential.lean) |
| App. A Lemma A.1 | Proved | `sum_divergence_eq_cut` cancels internal edges for any set of profiles |
| App. B Thm. B.1, Ex. B.1, Lemma B.1, Thm. B.2, Cor. B.1, Thm. B.3 | Proved | Adjacent basis, [Table B.1](CMOP11-errata.md#rectangular-example), [generic two-player results](CMOP11-errata.md#two-player-equilibria) and a nonproduct CE under the heterogeneous size bound |
| *(Footnote 7 / `[CMOP11-arXiv]` §5.3)* Lemma 5.4 & corrected Thm. 5.9 | Proved | [Negative regret](../GameTheoryLib/NormalForm/Decomposition/Efficiency.lean) gives inclusion unconditionally and [exact coincidence iff a pure NE exists](CMOP11-errata.md#pareto-optimality) for finite nonempty games |

### Inner-Product Alignment Details (Phase C1a)

In Phase 2D (`FlowGraph.lean`), `FlowSpace` divides player $i$'s edge terms by
$h_i = |A_i|$, giving `PayoffSpace` the unweighted `PiLp 2` inner product and
characterizing normalized harmonic games by $\sum_i u_i(a) = 0$.
In published `[CMOP11]` (§3 eq. (8), (13), Thm. 5.6, §6 eq. (44)):
- `FlowSpace A` carries the **unweighted** edge inner product
  $`\langle X, Y \rangle_1 = \frac{1}{2} \sum_i \sum_{a, b} X(a,i,b)\,Y(a,i,b)`$
  and unweighted divergence $`(\delta_0^* X)(a) = \sum_i \sum_b X(a[i\mapsto b], i, a_i)`$
  (dropping `[∀ i, Nonempty (A i)]` from `FlowSpace`'s `InnerProductSpace`,
  `divergence`, `adjoint_coboundary`, `orthogonal_range_coboundary`, and
  `mem_orthogonal_nonStrategicSubspace_iff`).
- `PayoffSpace A 𝕜` (refactored from `abbrev PiLp 2` to
  `structure PayoffSpace (A : N → Type*) (𝕜 : Type*)` with `CoeFun`,
  `AddCommGroup`, `Module 𝕜`, `@[simp]` coordinate lemmas replacing
  `PiLp.add_apply` / `PiLp.sub_apply`, and an `InnerProductSpace.Core` on
  `PayoffSpace A ℝ`, mirroring `FlowSpace`) carries the **$`h_i`$-weighted** inner
  product $`\langle u, v \rangle_{\mathcal{M},E} = \sum_i h_i \sum_a u_i(a)\, v_i(a)`$.
  Note that `definite` holds even without `[∀ i, Nonempty (A i)]` (an element
  `a : ∀ j, A j` in `ext a i` automatically witnesses `Fintype.card (A i) > 0`).
- Normalized games $\mathcal{N}^\perp$ and `nonStrategicProj` remain **unchanged**
  (each player block is scaled by $h_i > 0$), `payoffDiffIsometry` remains an
  exact isometry $\mathcal{N}^\perp \hookrightarrow C_1$ (with $`D^* = D^\dagger`$),
  and normalized harmonic games satisfy $\sum_i h_i u_i(a) = 0$ (Theorem 5.6,
  with equal-cardinality corollary $\sum_i u_i(a) = 0$).

**Public signatures updated in C1a (callers updated in the same change):**
`PayoffSpace` (structure + `inner_eq_sum` + coordinate `@[simp]` lemmas),
`FlowSpace.inner_eq_sum` / `inner_eq_sum_ne`, `divergence` / `divergence_apply` /
`divergence_apply_eq_sum_ne`, `divergence_payoffDiff_apply`,
`divergence_payoffDiff_of_mem_orthogonal`, and
`mem_normalizedHarmonicSubspace_iff_sum_eq_zero` (with callers in
`Examples/NormalForm/HodgeDecomposition.lean`, `tests/DecompositionConsumer.lean`
— plus a new asymmetric $2 \times 3$ test exercising unequal $h_i$ — and an
immediate C1a update to `blueprint/src/chapters/03-static.tex`).

---

## Target Module Additions

```text
GameTheoryLib/MathlibExtras/
├── Pseudoinverse.lean                  [C1a] Moore–Penrose pseudoinverse on finite-dim inner product spaces
├── Helmholtz.lean                      [C1a] Abstract 3-term inner-product complex & finite SimpleGraph Helmholtz
└── Projection.lean                     [C3]  Nearest point in a subspace via starProjection

GameTheoryLib/NormalForm/
├── Potential/Approximate.lean          [C3]  Add general per-player & uniform Lemma 2.1 (IsApproxNashEquilibrium perturbation)
├── Correlated.lean                     [C2]  Departure-function IsApproxCE, IsCorrelatedEquilibrium, Nash ⊆ CE ⊆ CCE & perturbation transfer
├── Pareto.lean                         [C3]  ParetoDominates, IsParetoOptimal & finite existence
└── Decomposition/
    ├── PayoffSpace.lean                [C1a] structure PayoffSpace A 𝕜 with [CMOP11] eq. (44) h_i-weighted inner product on ℝ
    ├── FlowGraph.lean                  [C1a] Unweighted C₁ inner product (eq. (8)) & divergence δ₀* (eq. (13))
    ├── Helmholtz.lean                  [C1a] gameGraph A, 3-cliques, flowSpaceEquivEdgeFlow, transported curl/Δ₀/Δ₁, δ₁ ∘ D = 0 & Thm. 3.1
    ├── Subspaces.lean                  [C1a/C1b] Aligned divergence, Thm. 5.3, Thm. 5.6 & explicit ∃! Lemma 4.6
    ├── Harmonic.lean                   [C1a/C2] Aligned Thm. 5.5, §5.2.1 pure NE (Lemma 5.1, topological Prop. 5.1), direct Cor. 5.2 & Lemma 5.2
    ├── Hodge.lean                      [C1a] Aligned core orthogonal decomposition (kept lightweight & acyclic)
    ├── Operators.lean                  [C1b] D_m, Λ_m, Δ_{0,m}, Π_m, both pseudoinverses, closed-form φ & Thm. 4.1 component identities
    ├── Dimensions.lean                 [C1b] Exact finrank formulas: Prop. 4.1, Cor. 5.1 & Thm. 5.4 (ℕ-safe + additive forms)
    ├── Bimatrix.lean                   [C1b/C2] TwoPlayer bridges, §4.3 eq. (31), App. B Thm. B.1 basis
    ├── HarmonicCE.lean                 [C2]  Prop. 5.2, Haar-null pure equilibria and Thm. B.3
    ├── BimatrixCE.lean                 [C2]  Matrix kernels, Thm. B.2 and Cor. B.1 given centered rank, rectangular continua
    ├── GenericRank.lean                [C2]  Lemma B.1 and Haar-generic Thm. B.2 and Cor. B.1
    ├── ZeroSum.lean                    [C3]  §5.3 zero-sum and identical-interest components and dimensions
    ├── NearPotential.lean              [C3]  Thm. 6.1–6.3 (closest potential/harmonic projections & norm-to-ε-eq transfer)
    └── Efficiency.lean                 [C3]  [CMOP11-arXiv] §5.3 (Footnote 7): Lemma 5.4 & corrected Thm. 5.9

GameTheoryLib/Examples/NormalForm/
├── HodgeDecomposition.lean             [C1a] Update existing 2×2 benchmarks for aligned harmonic characterization
└── CMOP11.lean                         [C1b–C4] Incremental examples: Ex. 4.1 [C1b], Ex. B.1 [C2], Tables 5–6 [C3], Ex. 1.1 & 2.1 [C4]

GameTheoryLib/
├── Papers.lean                         [C4]  Umbrella for formalized paper showcases (excluded from GameTheoryLib.lean)
└── Papers/
    └── Candogan2011.lean               [C4]  Thin 1-to-1 published [CMOP11] theorem map + Footnote 7 companion
```

---

## Phased Execution Plan

### Phase C1a · Inner-Product Alignment, Pseudoinverses & Helmholtz Decomposition (§3, §4.1–4.2)
**Goal:** Reconcile `Decomposition/` with published `[CMOP11]`'s inner products,
add reusable Moore–Penrose pseudoinverse and Helmholtz infrastructure, and keep
all existing Phase 2D theorems and benchmarks passing.

- **Reading:** `[CMOP11]` §§3, 4.1–4.2, §6 eq. (44).
- **Deliverables:**
  1. Refactor `PayoffSpace.lean` (`structure PayoffSpace A 𝕜` with $h_i$-weighted
     eq. (44) inner product on `ℝ`) and `FlowGraph.lean` (unweighted `FlowSpace`
     inner product and `divergence`, dropping unused `[∀ i, Nonempty (A i)]`
     hypotheses); update `Subspaces.lean`, `Harmonic.lean`, `Hodge.lean`,
     `Examples/NormalForm/HodgeDecomposition.lean`, `tests/DecompositionConsumer.lean`
     (including a new asymmetric $2 \times 3$ test verifying `(3, -2)` is
     normalized harmonic while `(1, -1)` is not), and `blueprint/src/chapters/03-static.tex`.
  2. `MathlibExtras/Pseudoinverse.lean`: SVD-free Moore–Penrose pseudoinverse
     `pinv` on finite-dimensional inner product spaces (constructed directly via
     `LinearEquiv.ofBijective` on `(ker L)ᗮ → range L` composed with
     `(range L).orthogonalProjection`), proving the four Penrose equations,
     uniqueness (`pinv_eq_of_isPenrose`), projection identities
     `L† L = starProjection (ker L)ᗮ`, `L L† = starProjection (range L)`,
     `(L^* L)† L^* = L†`, `pinv_smul`, `pinv_eq_adjoint_of_isometry`, and
     `pinv_comp_eq_zero_of_isOrtho_range`.
  3. `MathlibExtras/Helmholtz.lean`: Abstract 3-term inner-product cochain
     complex Helmholtz decomposition (`d₁ ∘ d₀ = 0` ⇒
     `C₁ = range d₀ ⊕⊥ ker (d₁* d₁ + d₀ d₀*) ⊕⊥ range d₁*`) plus finite
     `SimpleGraph V` instantiation (`EdgeFlow G`, `TriangleFlow G`, `grad`,
     `curl`, `Δ₀`, `Δ₁`) using the canonical $1/6$ weight on ordered triangles in
     $\langle \cdot, \cdot \rangle_2$ so $`(\delta_1^* \Psi)(p,q) = \sum_r \Psi(p,q,r)`$
     has no spurious factor of $6$ (documenting that `[CMOP11]` eq. (8)'s
     omission of $1/6$ leaves all subspaces unchanged).
  4. `Decomposition/Helmholtz.lean`: Define `gameGraph A : SimpleGraph (∀ j, A j)`,
     characterize all 3-cliques as single-player triples, build the isometric
     equivalence `flowSpaceEquivEdgeFlow : FlowSpace A ≃ₗᵢ[ℝ] EdgeFlow (gameGraph A)`
     (avoiding a duplicate `TriangularFlowSpace` definition), transport curl
     $\delta_1$, $`\delta_1^*`$, $\Delta_0$, $\Delta_1$, and **Theorem 3.1** onto
     `FlowSpace A`, and prove $\delta_1 \circ \delta_0 = 0$ and
     $\delta_1 \circ D = 0$ (eq. (26)).

---

### Phase C1b · Operators, Laplacians, Dimensions, Harmonic Characterizations & Bimatrix Closed Forms (§4.1–4.3, §5.1–5.2)
**Goal:** Complete all §4 operator identities, exact `Module.finrank` formulas,
harmonic utility characterizations, and §4.3 bimatrix closed forms.

- **Reading:** `[CMOP11]` §§4.1–4.3, §§5.1–5.2, Appendix A (Lemmas 4.1–4.4,
  Prop. 4.1), inspecting `page_image` of Table 2 (p. 488). Both versions state
  Lemma 4.4(i) correctly but lose the reciprocal in Appendix A.
  [The Lean proof](CMOP11-errata.md#player-pseudoinverse) gives
  $`D_m^\dagger=h_m^{-1}D_m^*`$.
- **Deliverables:**
  1. `Subspaces.lean`: Prove **Theorem 5.3** (payoff-difference characterization
     of $\mathcal{H}\oplus\mathcal{N}$), **Theorem 5.6** ($\sum_i h_i u_i(a) = 0$
     on $\mathcal{N}^\perp$, plus equal-cardinality corollary
     $\sum_i u_i(a) = 0$), and explicit `∃!` **Lemma 4.6**.
  2. `Operators.lean` (imports `Hodge.lean` and `MathlibExtras/Pseudoinverse.lean`,
     keeping the module graph strictly acyclic): Define player operators
     $D_m, \Lambda_m, \Delta_{0,m}, \Delta_0$ and $\Pi_m$; prove **Lemmas 4.1–4.4**
     (confirming `[D₁†; ...; D_M†]` is the pseudoinverse of `D` under both
     eq. (44)'s $h_i$-weighted inner product and §4.1's unweighted $C_0^M$ inner
     product), the explicit potential formulas
     $\phi = \delta_0^\dagger D u = \Delta_0^\dagger \sum_m \Delta_{0,m} u_m$,
     and the closed-form Theorem 4.1 component identities
     (`potentialComponent`, `harmonicComponent`, `nonStrategicComponent`).
  3. `Dimensions.lean` (imports `Hodge.lean` and `Operators.lean`): Prove exact
     `Module.finrank` characterizations: **Proposition 4.1**
     ($\dim\mathcal{P}, \dim\mathcal{H}, \dim\mathcal{N}$), **Corollary 5.1**
     ($`\dim(\mathcal{P}\oplus\mathcal{N})`$), and **Theorem 5.4**
     ($`\dim(\mathcal{H}\oplus\mathcal{N})`$)—each with `[Nonempty N]` for the
     `ℕ`-subtraction forms (`(M - 1) * ∏ h_m + 1 - ∑ m, ∏_{k≠m} h_k` and
     `(M - 1) * ∏ h_m + 1`) alongside unconditional additive forms.
  4. `Bimatrix.lean`: Bridge `TwoPlayer` / `TwoPlayerGame.action` to
     `PayoffSpace` and prove **§4.3 bimatrix closed forms** (eq. (31)) directly
     via Hodge uniqueness (`potentialComponent_eq_of_hodge` /
     `harmonicComponent_eq_of_hodge`).
  5. `Examples/NormalForm/CMOP11.lean`: Formalize **Example 4.1** (Generalized
     Rock–Paper–Scissors, parametric in $x, y, z : \mathbb{R}$, with RPS
     specialization $x = y = z = 1/3$), and update
     `blueprint/src/chapters/03-static.tex`.

---

### Phase C2 · Correlated Equilibria & Harmonic Equilibrium Theory (§5.2 & Appendix B)
**Goal:** Add full Aumann correlated equilibria to `NormalForm/` and prove all
pure, mixed, and correlated equilibrium results for harmonic games.

- **Reading:** `[CMOP11]` §§5.2.1–5.2.2, Appendix A (Lemma 5.2, Lemma A.1,
  Prop. 5.2), Appendix B (Thm. B.1–B.3, Lemma B.1, Cor. B.1, Ex. B.1; inspect
  `page_image` of Table B.1 p. 501). The [printed ratio on p. 501](CMOP11-errata.md#payoff-ratio)
  is correct. Theorem 5.6 gives $h_1 A+h_2 B=0$, hence $A=-(h_2/h_1)B$.
  Use the genericity qualifications of Theorem B.2 and Corollary B.1
  when reading [Table 3 and §5.2.2](CMOP11-errata.md#two-player-equilibria).
- **Deliverables:**
  1. `NormalForm/Correlated.lean`: Define **`IsApproxCE`** via departure
     functions `f : G.strategy i → G.strategy i` using `μ.iConvexComb` (zero
     `Fintype`/`DecidableEq` on strategy types baked in) and
     **`IsCorrelatedEquilibrium μ := G.IsApproxCE μ 0`**; prove
     `IsApproxCE → IsApproxCCE`, `Mixed ε-NE ↔ ε-CE ↔ ε-CCE` on
     `independentProduct`, equivalence at $\varepsilon = 0$ with `[CMOP11]`
     Def. 5.1(ii)'s pairwise conditional inequalities, payoff-difference
     invariance of CE, and perturbation transfer for `IsApproxCE` / `IsApproxCCE`.
  2. `Decomposition/Harmonic.lean` (§§5.2.1–5.2.2, kept free of `Correlated.lean`
     and `MeasureTheory` so `Hodge.lean` stays lightweight):
     - **Lemma 5.1** (indifference across all actions at any pure NE) and
       topological **Proposition 5.1** (assuming at least two players have
       $\ge 2$ actions, harmonic games admitting a pure NE equal the finite
       union $\bigcup_p G_p$ of proper subspaces $G_p < \mathcal{H}\oplus\mathcal{N}$).
       Prove [properness for each profile](CMOP11-errata.md#pure-equilibria)
       using an embedded $2 \times 2$ witness with payoffs $(+h_j, -h_i)$
       and $(-h_j, +h_i)$ anchored at $p$. Deduce that the union is closed
       and nowhere dense, with open dense complement.
     - **Corollary 5.2** (full indifference over all pure actions at any mixed
       NE, proved directly in ~8 lines from Theorem 5.3 by taking expectation of
       $\sum_m \sum_{q^m}(u_m(p) - u_m(q^m, p^{-m})) = 0$ under $p \sim x$) and
       **Lemma 5.2** (via Lemma A.1). For general games, the corrected
       [eq. (40)](CMOP11-errata.md#mixed-strategy-support) guarantees equality
       for actions played with positive probability. Corollary 5.2 extends
       this to unused actions in harmonic games.
  3. `Decomposition/Bimatrix.lean` + `Decomposition/HarmonicCE.lean` (Prop. 5.2,
     measure-zero corollaries, and Appendix B):
     - **Proposition 5.2** (linear-equality characterization of CE for harmonic
       and normalized harmonic games) and Haar measure-zero corollaries for
       Prop. 5.1 via Mathlib's `MeasureTheory.Measure.addHaar_submodule`.
     - **Theorem B.1:** Explicit $(h_1-1)(h_2-1)$-element basis
       $(h_2 A^{ij}, -h_1 A^{ij})$ of 2-player normalized harmonic games.
     - **Lemma B.1:** For $h_1\ge h_2\ge 1$, match columns to distinct rows and
       delete one matched pair to get an $(h_2-1)$-minor. A normalized harmonic
       direction restricts to the identity there. The determinant has finitely
       many zeros on each parallel line. Fubini gives a Haar-null exceptional
       set, and the same construction gives an open dense set of maximal rank.
       Centering handles the full harmonic space.
     - **Theorem B.2 & Corollary B.1:** Deterministic theorems under
       `rank A = h₂ - 1` (for $h_1 \ge h_2 \ge 1$, every CE is a mixed NE with
       Player 2 playing uniformly, affine dimension $h_1 - h_2$; unique uniform
       CE when $h_1 = h_2$), combined with Lemma B.1 for genericity.
     - **Theorem B.3:** All three clauses for $\prod_m h_m > 1 + \sum_m (h_m^2 - 1)$
       (specializing to $h^M > M(h^2 - 1) + 1$, which automatically implies
       $M \ge 3$ and $h \ge 2$): (a) CE strictly contains mixed NE (proved via
       `finrank` counting using Prop. 5.2(ii)'s $h_m(h_m - 1)$ equations to find
       a nonzero zero-marginal vector $v$ so $x_{\mathrm{unif}} + \varepsilon v$
       is a non-product CE), (b) affine CE dimension lower bound
       $h^M - 1 - Mh(h-1)$, and (c) mixed NE affine dimension upper bound
       $\le M(h - 1)$ in the product space $\prod_m \mathbb{R}^{E_m}$.
  4. `Examples/NormalForm/CMOP11.lean`: Formalize **Example B.1** ($2 \times 3$
     normalized harmonic game basis, full equilibrium test including the
     [zero game](CMOP11-errata.md#rectangular-example) and continuum of mixed
     Nash equilibria even after nonstrategic shifts), and update
     `blueprint/src/chapters/03-static.tex`.

---

### Phase C3 · Zero-Sum Intersections, Near-Potential Projections & Pareto Alignment (§2.1, §5.3, §6, arXiv §5.3)
[C3 implementation and C4 handoff](CMOP11-C3.md) covers the zero-sum
and identical-interest comparison, §6 projections, equilibrium transfer
and the companion to footnote 7.

- **Reading:** `[CMOP11]` §2.1 (Lemma 2.1), §5.3 (Lemma 5.3, Thm. 5.7; inspect
  `page_image` of Tables 4–6 pp. 493–494), §6 (Thm. 6.1–6.3), Appendix A
  (Thm. 5.7); `[CMOP11-arXiv]` §5.3 (Lemma 5.4 & Thm. 5.9, pp. 31–34).
- **Deliverables:**
  1. **§5.3 Zero-sum & identical-interest decomposition (`Decomposition/ZeroSum.lean`):**
     **Lemma 5.3** ($\mathcal{G} = \mathcal{Z} \oplus \mathcal{I}$) and
     **Theorem 5.7** (with explicit `[Nonempty A]` / $h \ge 1$, all intersection
     dimensions in Table 4, using `ℕ`-safe `(h - 1)^2 + 1` for $h^2 - 2h + 2$),
     plus **Tables 5–6** counterexamples in `Examples/NormalForm/CMOP11.lean`
     (zero-sum potential game; identical-interest component is not the closest
     potential game).
  2. **§2.1 & §6 Near-potential games (`NormalForm/Potential/Approximate.lean` +
     `Decomposition/NearPotential.lean`):**
     - **Lemma 2.1** (general, in `Potential/Approximate.lean`):
       per-player $\varepsilon$-equilibrium transfer under
       $`|u_m(p) - \tilde{u}_m(p)| \le \varepsilon_0(m)`$ with uniform
       $\varepsilon_0 : \mathbb{R}$ specialization (pure and mixed).
     - **Theorem 6.1 & Theorem 6.2:** Orthogonality under $`\|\cdot\|_{\mathcal{M},E}`$
       and closed-form closest potential game ($\Pi_m \phi + (I - \Pi_m) u_m = u - u_H$)
       and closest harmonic game ($u_m - \Pi_m \phi = u - u_P$) minimizing
       $`\|\cdot\|_{\mathcal{M},E}`$ distance.
     - **Theorem 6.3:** Prove the general `PayoffSpace` norm-to-$`\varepsilon`$-equilibrium
       transfer $`|u_k(p) - v_k(p)| \le \|u - v\|_{\mathcal{M},E} / \sqrt{h_k}`$
       for arbitrary $u, v$, then specialize to $\hat{\mathcal{G}} = u - u_H$
       with $`\alpha = \|\mathcal{G} - \hat{\mathcal{G}}\|_{\mathcal{M},E}`$:
       every $\varepsilon_1$-equilibrium of $\hat{\mathcal{G}}$ is an
       $\varepsilon$-equilibrium of $\mathcal{G}$ with per-player bound
       $2\alpha / \sqrt{h_m} + \varepsilon_1$ and uniform bound
       $\max_m (2\alpha / \sqrt{h_m}) + \varepsilon_1$ (for `[Nonempty N]`), and
       vice versa (pure and mixed).
  3. **Pareto optimality & Footnote 7 / `[CMOP11-arXiv]` §5.3 (`NormalForm/Pareto.lean`
     + `Decomposition/Efficiency.lean`):**
     - Define `ParetoDominates` and **`IsParetoOptimal`** in `NormalForm/Pareto.lean`
       and prove finite existence (any maximizer of $\sum_m u_m(p)$ is Pareto optimal).
     - **Lemma 5.4 and footnote 7.** Subtract the best own-action payoff at
       each opponents' profile. This single shift preserves the potential
       and harmonic components. It makes every pure NE Pareto optimal.
     - [**Corrected Theorem 5.9**](CMOP11-errata.md#pareto-optimality).
       On a finite nonempty profile space, exact coincidence by a
       nonstrategic shift is possible precisely when a pure NE exists.
       Matching pennies witnesses the obstruction.
  4. Update `blueprint/src/chapters/03-static.tex`.

---

### Phase C4 · Remaining Examples, Paper Showcase & Website Prototype

The [implementation](CMOP11-C4.md) covers the 37 journal entries in
[Candogan2011](../GameTheoryLib/Papers/Candogan2011.lean) and keeps three
companion declarations in their own namespace. See the [ordered inventory](../website/lib/papers/candogan2011.mjs),
the [workflow for future papers](../website/README.md#adding-a-formalized-paper)
and the checks on [local consistency](CMOP11-errata.md#road-sharing) and
[graph products](CMOP11-errata.md#battle-of-the-sexes).

**Goal:** Package `[CMOP11]` as the first complete formalized paper on
`gametheorylib.org` and establish the template for future papers.

- **Reading:** Inspect `page_image` of `[CMOP11]` Example 1.1 / Fig. 1 (p. 475)
  and Example 2.1 / Fig. 2 (p. 479).
- **Deliverables:**
  1. Complete `GameTheoryLib/Examples/NormalForm/CMOP11.lean` with **Example 1.1**
     (Road-Sharing Game) and **Example 2.1** (Battle of the Sexes).
  2. Create `GameTheoryLib/Papers.lean` (excluded from `GameTheoryLib.lean`
     alongside `Examples.lean`) and `GameTheoryLib/Papers/Candogan2011.lean`
     providing named, doc-tagged thin `theorem` declarations (1–3 line proofs
     delegating to core modules) for every numbered Lemma / Proposition /
     Theorem / Corollary / Example of published `[CMOP11]`, plus a clearly
     separated Footnote 7 / arXiv §5.3 companion section.
  3. Wire `GameTheoryLib.Papers` across all repository checks and builders:
     `check.mjs` (root exclusion + `tests/PapersConsumer.lean` guard),
     `Audit.lean`, `tests/PapersConsumer.lean`, `website/Inspect.lean`,
     `docbuild/GenDocs.lean`, and `ARCHITECTURE.md` (documenting the `Papers/`
     boundary).
  4. Website **`papers.html`** showcase prototype with full site-invariant
     integration: dedicated `'paper'` role in `website/lib/dependencies.mjs`
     (excluding paper wrappers from core pillar cards and proof-workbench
     pillars), separate handling in `website/lib/guides.mjs` (`progress.html`
     counts), `website/lib/home.mjs` (not mixed into `"Library pillars"`),
     `website/lib/catalog.mjs` (`pillarOrder`), `website/lib/html.mjs` (nav &
     footer), `website/build.mjs` (`sitemap.xml`), and `website/test.mjs`;
     citation/BibTeX, validated theorem-mapping table linking `/docs/` and the
     dependency graph, plus a concise template/workflow note for future papers.
  5. Finalize `blueprint/src/chapters/03-static.tex`, `PHASES.md`, `ROADMAP.md`,
     and `Audit.lean`, and run full verification (`node check.mjs --refresh`,
     `git diff --check`).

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

## Errata and proof notes

Keep findings from all phases in [CMOP11-errata.md](CMOP11-errata.md).
For each new issue, check both editions and record the precise location,
the proposed correction, a derivation or counterexample, and any Lean proof.
Link the entry from the affected phase. Record any author response there
so later contributors can distinguish open questions from resolved checks.

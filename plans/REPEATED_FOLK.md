# Plan · Repeated Games, Folk Theorems & Observation Structures

A zoomed-out, multi-phase roadmap for adding **infinitely repeated non-zero-sum
games, Folk Theorems, and monitoring / observation structures** to
`GameTheoryLib`, while also establishing a reusable pattern for **standalone
paper showcases** on the website.

Detailed theorem signatures, helper lemmas, and proof outlines will be drafted
one phase at a time when starting each session.

---

## Guiding Principles

1. **Modern textbook foundations, paper showcases on top.** Build reusable
   theory under `GameTheoryLib/Repeated/` using clean modern notation from
   **Mailath & Samuelson (2006)** (`[MS06]`) and **Maschler, Solan & Zamir
   (2020)** (`[MSZ20]`), matching the policy in [REFERENCES.md](../REFERENCES.md).
   Instantiate landmark papers (starting with **Friedman 1971**) as thin,
   readable showcase wrappers on top of those general definitions.
2. **Representation-first & acyclic.** No new top-level pillar is needed—this
   work lives in new subdirectories inside `GameTheoryLib/Repeated/`. When
   imperfect monitoring arrives in Phase C, importing
   `Information/Experiments/` into `Repeated/PublicMonitoring/` keeps the pillar
   graph strictly acyclic (`NormalForm ──► Information ──► Repeated`).
3. **Payoff-maximizing sign convention.** Unlike cost-minimizing
   `Repeated/Stochastic/` and loss-minimizing `Repeated/NoRegret/`, classical
   repeated games wrap `StrategicGame N ℝ` and maximize `payoff` (matching
   `NormalForm/`, `ExtensiveForm/`, and `MeanField/`).
4. **Read local PDFs first.** Whenever a cited textbook or paper is present in
   `textbooks/`, read the relevant sections directly from the local PDF on disk
   (checking exact statements, hypotheses, notation, and proofs) rather than
   relying on memory or online summaries. Use online sources only to supplement
   local readings or when a reference is not available locally.
5. **Stay compatible with Mathlib `v4.36.0`.** Every core milestone below
   avoids Brouwer/Kakutani fixed-point blockers. Where an original paper uses
   Brouwer/Kakutani (e.g. Friedman 1971 Propositions 1, 3, 4 and the 1973
   correction), the plan flags that boundary explicitly.

---

## Local References (`textbooks/`)

Always consult these local PDFs first during each session before searching
online (if working in a linked worktree where gitignored `textbooks/` is
absent, read from `textbooks/` in the main checkout).

| Key | File | Role in this track |
|---|---|---|
| `[MS06]` | `textbooks/MS06_Mailath-Samuelson.pdf` | Primary working textbook: Ch. 2–3 (perfect monitoring), Ch. 7–9 (imperfect public monitoring), Ch. 12–14 (private monitoring). |
| `[MSZ20]` | `textbooks/MSZ20_Maschler-Solan-Zamir.pdf` | Primary library spine cross-check: Ch. 13 (repeated games, discounted payoffs, SPE, Folk Theorems). |
| `[Fri71]` | `textbooks/Fri71_Friedman.pdf` | Paper showcase #1: *A Non-cooperative Equilibrium for Supergames*, *Rev. Econ. Stud.* 38(1), 1–12 (1971). |
| `[Fri73]` | `textbooks/Fri73_Friedman-Correction.pdf` | Erratum note on `[Fri71]` Prop. 3 (*Rev. Econ. Stud.* 40(3), 435, 1973); clarifies why Prop. 3 requires Kakutani / Michael selection + Brouwer. |

*(Additional papers to add as needed in Phases C–E: Abreu 1988; Fudenberg &
Maskin 1986; Abreu, Pearce & Stacchetti 1990; Kandori 1992; Fudenberg, Levine &
Maskin 1994; Renault & Tomala 1998; Ely & Välimäki 2002.)*

---

## Target Module & Showcase Layout

```text
GameTheoryLib/
├── Repeated.lean                       (umbrella: add Discounted, later PublicMonitoring, ...)
├── Repeated/
│   ├── Stochastic/                     (existing Phase 5A)
│   ├── NoRegret/                       (existing Phase 5C)
│   ├── Learning/                       (existing Phase 5F)
│   ├── Discounted.lean                 (umbrella — Phases A–B)
│   ├── Discounted/
│   │   ├── Defs.lean                     [A] RepeatedGame, histories, strategies, discounted payoff, SPE
│   │   ├── OneShot.lean                  [A] One-Shot Deviation Principle
│   │   ├── NashReversion.lean            [A] Grim-trigger / Nash reversion & Friedman's theorem
│   │   ├── PenalCodes.lean               [B] Minmax payoffs, simple strategies & self-generation
│   │   └── FolkTheorem.lean              [B] Fudenberg–Maskin SPE Folk Theorem (2-player & N-player)
│   ├── PublicMonitoring.lean           (umbrella — Phases C–D; imports Information/Experiments)
│   ├── PublicMonitoring/
│   │   ├── Defs.lean                     [C] Public monitoring channel (Experiment A Y), public histories, PPE
│   │   ├── SelfGeneration.lean           [C] APS (1990) decomposability & operator B(W)
│   │   ├── BlackwellOrder.lean           [C] Kandori (1992): Blackwell garbling shrinks PPE set
│   │   └── FolkTheorem.lean              [D] Half-space bounds (FL94) & pairwise full-rank Folk Theorem (FLM94)
│   └── [Phase E — chosen by research focus]
│       ├── NetworkMonitoring/            Renault–Tomala (1998) 2-connected monitoring graphs
│       └── PrivateMonitoring/            Private channels, belief-free equilibria & strong self-generation
└── Examples/Repeated/
    ├── PrisonersDilemma.lean             [A] Exact grim-trigger threshold δ ≥ (T−R)/(T−P)
    ├── CournotCollusion.lean             [A] Collusion via Nash reversion (reusing Examples/NormalForm/Cournot)
    ├── MinimaxVsNashReversion.lean       [B] Payoff beating minimax but not stage Nash
    └── NoisyPrisonersDilemma.lean        [C] Noisy public signal & garbling threshold shift
```

**Paper showcase layer (proposed):**
Keep reusable theory strictly inside `GameTheoryLib/Repeated/`, and add a thin
showcase layer (e.g., `GameTheoryLib/Papers/Friedman1971.lean`, excluded from
`GameTheoryLib.lean` just like `Examples/`, or initially under
`Examples/Repeated/` until a dedicated `Papers/` directory + website tab is
wired into `check.mjs` and `website/`). Each paper file maps the paper's exact
numbered propositions/theorems to library declarations and notes any hypothesis
differences.

---

## Phased Execution Plan

### Phase A · Discounted Repeated Games Basics & Friedman (1971)
**Goal:** Establish the infinitely repeated non-zero-sum game foundation and
deliver the first end-to-end formalized paper showcase.

- **Reading:** `[MS06]` §§2.1–2.2, 2.5; `[MSZ20]` Ch. 13; `[Fri71]` §§III–IV, VI (and §V / `[Fri73]` for scope notes).
- **Library deliverables (`Repeated/Discounted/`):**
  1. `Defs.lean`: Discounted repeated `StrategicGame N ℝ` (supporting arbitrary action types and optionally player-specific discounts $`\delta_i \in [0,1)`$), finite histories, pure/behavioral strategies, outcome paths, normalized discounted payoffs $(1-\delta_i)\sum_{t=0}^\infty \delta_i^t u_i(a_t)$ under bounded stage payoffs, Bellman recursion, Nash equilibrium, and subgame-perfect equilibrium (SPE).
  2. `OneShot.lean`: Continuity at infinity and the **One-Shot Deviation Principle** (SPE $\iff$ no profitable one-shot deviation after any history).
  3. `NashReversion.lean`: Grim-trigger / Nash-reversion strategies and **Friedman's Theorem**—exact discount-factor threshold for sustaining any profile $`a^*`$ strictly dominating a stage Nash equilibrium $a^{\mathrm{NE}}$ (plus the convex-hull / feasible-payoff extension via public randomization or deterministic cycling, and `[Fri71]` §VI's time-varying extension if lightweight).
- **Worked examples:**
  - Repeated Prisoner's Dilemma with the sharp threshold $\delta \ge (T-R)/(T-P)$ (both sufficiency and failure below).
  - Repeated Cournot oligopoly collusion built directly on `Examples/NormalForm/Cournot.lean` (matching `[Fri71]` §VII's motivating application).
- **Paper showcase (`Friedman 1971`):**
  - Clean mapping of `[Fri71]` §§III–IV (Nash-reversion equilibrium & threshold), §V Prop. 2 (continuity of single-period best-response payoff $\phi_i$), and §VI (time-varying extension).
  - Explicitly document why `[Fri71]` Propositions 1, 3, 4 (and `[Fri73]`'s correction for the balanced-temptation Pareto point) require Kakutani/Brouwer in general $n$-player form (while noting the 2-player 1D IVT case as an optional extra).
- **Exit criterion:** Passing `node check.mjs --refresh`, zero `sorry`, standard axioms only, plus a reviewed design for how papers appear on the website.

---

### Phase B · Perfect-Monitoring Folk Theorems (Abreu 1988 & Fudenberg–Maskin 1986)
**Goal:** Upgrade punishments from stage-game Nash equilibria to minimax
payoffs, completing the classical perfect-monitoring Folk Theorem.

- **Reading:** `[MS06]` §§2.5–2.7, Ch. 3 (§§3.3–3.4, 3.7–3.8); `[MSZ20]` Ch. 13.
- **Library deliverables (`Repeated/Discounted/`):**
  1. `PenalCodes.lean`: Minmax payoffs (bridging `NormalForm/ZeroSum/Minimax`), automaton / simple strategy profiles, Abreu's **optimal penal codes**, and self-generating payoff sets under perfect monitoring.
  2. `FolkTheorem.lean`: Finite-length punishment phases + player-specific rewards, proving the **2-player** and **$`N`$-player (full-dimensionality)** discounted SPE Folk Theorems (Fudenberg & Maskin 1986), plus convexification via deterministic schedules (avoiding mandatory public randomization where feasible).
- **Worked example:** A game with feasible payoffs strictly above minimax that do *not* dominate any stage-game Nash equilibrium—separating Phase B from Phase A.

---

### Phase C · Imperfect Public Monitoring Foundations (APS 1990 & Kandori 1992)
**Goal:** Introduce noisy observation channels into repeated games and connect
them directly to `GameTheoryLib`'s existing Blackwell experiments pillar.

- **Reading:** `[MS06]` Ch. 7 (§§7.1–7.5); APS (1990); Kandori (1992).
- **Library deliverables (`Repeated/PublicMonitoring/`):**
  1. `Defs.lean`: Model a public monitoring channel directly as `Information/Experiments`'s `Experiment G.Profile Y` ($`\pi : A \to \Delta(Y)`$), public histories `Fin t → Y`, public strategies, path laws via `MathlibExtras/TrajectoryMeasure`, and **Perfect Public Equilibria (PPE)**. Embed perfect monitoring (`Experiment.deterministic id`) as a special case.
  2. `SelfGeneration.lean`: **Abreu–Pearce–Stacchetti (1990)**—enforceability of stage profiles via continuation promises $w : Y \to W$, the self-generation operator $B(W)$, and the theorem $W \subseteq B(W) \implies W \subseteq E(\delta)$ (with $E(\delta)$ as the largest bounded fixed point).
  3. `BlackwellOrder.lean`: **Kandori (1992)**—connect Phase 5D's `IsGarblingOf` to APS self-generation: if channel $Q$ is a garbling of $P$, then $B_Q(W) \subseteq B_P(W)$ and **$`E(\delta; Q) \subseteq E(\delta; P)`$**.
- **Worked example:** Noisy-signal Repeated Prisoner's Dilemma showing how garbling the public signal raises the minimum discount factor needed for cooperation (or shrinks attainable payoffs).
- **Paper showcases:** **APS (1990)** and **Kandori (1992)** (highlighting the cross-pillar reuse of `Information/Experiments/Blackwell.lean`).

---

### Phase D · Imperfect Public Monitoring Folk Theorem (Fudenberg–Levine 1994 & FLM 1994)
**Goal:** Establish statistical identifiability conditions for full efficiency
under noisy public observations, and upper bounds when identifiability fails.

- **Reading:** `[MS06]` Ch. 8 (§8.1) and Ch. 9 (§§9.1–9.2, 9.4); Fudenberg & Levine (1994); Fudenberg, Levine & Maskin (1994).
- **Library deliverables (`Repeated/PublicMonitoring/`):**
  1. Half-space decomposition & score upper bounds $`k^*(\lambda)`$ (Fudenberg & Levine 1994) when monitoring cannot sustain full efficiency.
  2. Individual and pairwise full-rank conditions (linear independence of signal distributions across deviations) and the **Imperfect Public Monitoring Folk Theorem** (FLM 1994) via APS self-generation on smooth compact convex sets.
- **Worked example:** Contrasting a 2-signal vs. 3-signal noisy Prisoner's Dilemma (`[MS06]` §8.4), showing where pairwise full rank fails vs. succeeds.

---

### Phase E · Frontier Observation Structures *(Supervisor-Aligned Branch)*
**Goal:** Extend the monitoring framework to whichever observation structure
aligns best with your ongoing research.

Two primary branches (not mutually exclusive; pick one after Phase C/D):
- **Branch E1 · Network / Local Monitoring (`Repeated/NetworkMonitoring/`):**
  Observation graph $G$ where each player sees neighbors' actions; formalize
  **Renault & Tomala (1998)** (*Repeated Proximity Games*: Nash Folk Theorem
  $\iff$ $G$ is 2-connected), then explore discounted/noisy/directed variants.
- **Branch E2 · Private Monitoring (`Repeated/PrivateMonitoring/`):**
  Private monitoring channels $A \to \Delta(\prod_i Y_i)$; formalize
  **belief-free equilibria** and strong self-generation (`[MS06]` Ch. 14;
  Ely–Välimäki 2002 / Ely–Hörner–Olszewski 2005) and almost-public robustness
  (`[MS06]` Ch. 13; Mailath–Morris 2002).
- **Branch E3 · Partially Observable Stochastic Games:**
  Bridge `Repeated/Stochastic/` (Phase 5A) with `Repeated/PublicMonitoring/`
  (Phase C) toward stochastic-game Folk Theorems (Dutta 1995; Hörner–Sugaya–Takahashi–Vieille 2011).

---

## Open Decisions to Confirm Before Starting Phase A

1. **Phase numbering in `PHASES.md`:** Add this track as **Phase 8** (`8A–8E`,
   matching `plans/7.md`), or keep it in this standalone plan until Phase A is
   proved?
2. **Paper showcase placement:** Start with a dedicated `GameTheoryLib/Papers/`
   directory (excluded from `GameTheoryLib.lean` like `Examples/`, plus a
   matching website **Papers** tab), or prototype `Friedman1971` under
   `Examples/Repeated/` first and promote to `Papers/` once 2–3 papers exist?
3. **Discount-factor generality in Phase A:** Should `RepeatedGame` take a
   common $\delta \in [0,1)$ (matching `[MS06]` Ch. 2–3) or player-specific
   $\delta : N \to \mathbb{R}$ (matching `[Fri71]` §IV directly, with common
   $\delta$ as a specialization)?
4. **Target for Phase E:** Once you check with your supervisor, note whether
   their main interest is **imperfect public/private monitoring**, **network
   monitoring graphs**, or **partially observable stochastic games**.

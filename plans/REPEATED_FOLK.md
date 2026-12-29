# Plan · Repeated Games, Folk Theorems & Observation Structures (Phase 10)

A zoomed-out, multi-phase roadmap for adding **infinitely repeated non-zero-sum
games, Folk Theorems, and monitoring / observation structures** to
`GameTheoryLib` as **Phase 10** (`10A–10E`, since Phase 8 is Coalitional games
and Phase 9 is Population games).

Detailed theorem signatures, helper lemmas, and proof outlines will be drafted
one subphase at a time (`plans/10A.md`, `plans/10B1.md`, …) before coding each
subphase. Add the Phase 10 summary and `10A` checklist to `PHASES.md` when
drafting `plans/10A.md` (keeping `10B–10E` concise until their subphase plans
are written, and keeping `ROADMAP.md` reserved for proved milestones).

---

## Guiding Principles

1. **Modern textbook foundations, audit-first paper showcases on top.** Build
   reusable theory under `GameTheoryLib/Repeated/` using clean modern notation
   from **Mailath & Samuelson (2006)** (`[MS06]`) and **Maschler, Solan & Zamir
   (2020)** (`[MSZ20]`), matching the policy in [REFERENCES.md](../REFERENCES.md).
   The opt-in paper-showcase layer (`GameTheoryLib/Papers/` and
   `website/lib/papers.mjs`) enforces a 1-to-1 bijection with every numbered
   result of a paper in print order. Never put a `Papers/` showcase on the
   critical path of a subphase without first placing the PDF in `textbooks/` and
   auditing every numbered result:
   - **Excluded:** **Friedman (1971)** (Prop. 3 hits `[Fri73]`'s erratum and
     Props. 3–5 concern balanced-temptation selection rather than Nash
     reversion; keep Friedman's Nash-reversion theorem as a core library
     theorem) and **Kandori (1992)** as a Phase 10C target (its strict
     monotonicity and comparative-statics theorems rely on APS's continuum-signal
     / Lyapunov setting).
   - **Audit-first candidates (10B1/10B2):** **Abreu (1988)** and **Fudenberg &
     Maskin (1986)**—only add a showcase after auditing the PDF theorem-by-theorem.
2. **Representation-first, DRY & acyclic.** No new top-level pillar is
   needed—this work lives in new subdirectories inside `GameTheoryLib/Repeated/`.
   Do **not** wrap `Repeated/Stochastic/NPlayer/` (`StochasticGame N Unit A`):
   classical repeated games wrap `StrategicGame N ℝ` directly so pure-strategy
   results work on arbitrary (including continuum) action spaces with zero
   measure theory. Reuse `RepeatedGame N` across `Repeated/Discounted/` (pure
   and behavioral) and `Repeated/PublicMonitoring/` (wrapping/extending
   `RepeatedGame N` with a monitoring channel). Importing
   `Information/Experiments/` into `Repeated/PublicMonitoring/` in Phase 10C
   keeps the pillar graph strictly acyclic (`NormalForm ──► Information ──► Repeated`,
   verified dynamically by `website/test.mjs`). Place pure-math helpers with zero
   game semantics (deterministic discounted telescoping, `Trajectory.integral_tsum_eq`,
   $`O(1-\delta)`$ simplex tracking, and finite-dimensional `isCompact_convexHull`)
   in `GameTheoryLib/MathlibExtras/`.
3. **Payoff-maximizing, normalized, lightweight common-discount core.** Unlike
   cost-minimizing `Repeated/Stochastic/` (zero-sum) and loss-minimizing
   `Repeated/NoRegret/`, classical repeated games maximize `payoff` (matching
   `NormalForm/`, `ExtensiveForm/`, `MeanField/`, and `Stochastic/NPlayer/`).
   Use **normalized** discounted payoffs $`(1-\delta)\sum_{t=0}^\infty \delta^t u_i(a_t)`$
   with a **common** discount factor $`\delta \in [0,1)`$ so repeated payoffs live
   in the same convex hull $`F^\dagger \subset \mathbb{R}^N`$ as stage payoffs
   (document this explicitly in `ARCHITECTURE.md` to contrast with unnormalized
   `Repeated/Stochastic/`). Match `StochasticGame` by keeping `RepeatedGame`
   free of a bundled boundedness field, passing per-player boundedness
   `∃ M, ∀ a, |G.stage.payoff a i| ≤ M` to theorems (automatically discharged
   from `[Finite G.stage.Profile]`). Because One-Shot Deviation and
   Nash-reversion checks are per-player inequalities, prove the underlying
   per-player stream lemmas for a single player's $`\delta_i \in [0,1)`$ so
   heterogeneous-discount Friedman thresholds follow as immediate corollaries
   without burdening Phases 10B–10D with `∀ i, discount i = δ` hypotheses.
4. **Separate pure-strategy and behavioral repeated games.** Keep Phases 10A and
   10B1 in pure strategies (`Strategy i := (t : ℕ) → (Fin t → G.Profile) → G.strategy i`)
   assuming only bounded stage payoffs—requiring zero measure theory and
   supporting continuum games such as `Examples/NormalForm/Cournot.lean`.
   Introduce behavioral strategies (`MixedStrategy`) on finite action types in
   Phase 10B2 and Phase 10C, reusing `MathlibExtras/TrajectoryMeasure.lean`
   (`Trajectory.law`) and `MathlibExtras/DiscountedTrajectory.lean`
   (`Trajectory.hasSum_integral_discounted`, `Trajectory.integral_tsum_le`).
5. **Read local PDFs first.** Whenever a cited textbook or paper is present in
   `textbooks/`, read the relevant sections directly from the local PDF on disk
   (checking exact statements, hypotheses, notation, and proofs) rather than
   relying on memory or online summaries.
6. **Stay lightweight and compatible with Mathlib `v4.36.0`.** Every milestone
   avoids $`C^2`$-submanifold machinery, continuum probability spaces, and
   Lyapunov's convexity theorem (and while `MathlibExtras/Brouwer.lean` and
   `NormalForm/Existence.lean` now exist in Phase 2I, the constructive
   alternatives below stay strictly cleaner and more general):
   - In Phase 10B1/10B2, replace Fudenberg–Maskin's rational-cycle construction
     and $`\delta`$-dependent punishment lengths $`L_\ell(\delta)`$ with an explicit
     $`O(1-\delta)`$ greedy simplex-tracking lemma (via Mathlib's `Caratheodory`).
   - In Phase 10C, model public correlation via **history-dependent finite-support
     randomization** on the fixed finite alphabet $`\Omega = \mathrm{Fin}(|N| + 1)`$,
     so the step space $`\Omega \times Y`$ stays finite for `Trajectory.law` while
     Carathéodory delivers $`E^{\mathrm{pc}}(\delta) = \mathrm{co}(B(E^{\mathrm{pc}}(\delta)))`$
     and convexity without continuum signals or Lyapunov.
   - In Phase 10D, prove local self-generation on **closed Euclidean balls**
     $`\overline{B}(c,r) \subset \mathrm{int}\, M`$ using a $`\delta`$-independent
     boundary neighborhood radius $\eta$ and decomposing interior points via
     *any* enforceable pair $`(\alpha, x)`$ extracted from $`k^*(\lambda) > -\infty`$
     (avoiding both smooth-body approximation and any Nash-existence or
     individual full-rank appeal in Fudenberg–Levine 1994), then use homothetic
     shrinks $`K_t = (1-t)M + t\{c_0\}`$ for Hausdorff convergence.

---

## Local References (`textbooks/`)

Always consult these local PDFs first during each session before searching
online (if working in a linked worktree where gitignored `textbooks/` is
absent, read from `textbooks/` in the main checkout).

| Key | File | Role in this track |
|---|---|---|
| `[MS06]` | `textbooks/MS06_Mailath-Samuelson.pdf` | Primary working textbook: Ch. 2–3 (perfect monitoring), Ch. 7–9 (imperfect public monitoring), Ch. 12–14 (private monitoring). |
| `[MSZ20]` | `textbooks/MSZ20_Maschler-Solan-Zamir.pdf` | Primary library spine cross-check: Ch. 13 (repeated games, discounted payoffs, SPE, Folk Theorems). |
| `[Fri71]` | `textbooks/Fri71_Friedman.pdf` | Historical source for Nash-reversion strategies (§IV, pp. 5–6; §VI, p. 10) and oligopoly motivation (§VII). Not a `Papers/` showcase (Prop. 3 hits `[Fri73]`'s erratum). |
| `[Fri73]` | `textbooks/Fri73_Friedman-Correction.pdf` | Erratum note on `[Fri71]` Prop. 3 (*Rev. Econ. Stud.* 40(3), 435, 1973); documents why balanced-temptation existence fails without stronger assumptions. |

*(Additional papers to consult/add as needed in Phases 10B–10E: Abreu 1988;
Fudenberg & Maskin 1986, 1991; Sorin 1986; Abreu, Dutta & Smith 1994; Abreu,
Pearce & Stacchetti 1990; Kandori 1992; Fudenberg & Levine 1994; Fudenberg,
Levine & Maskin 1994; Ely & Välimäki 2002; Dutta 1995; Renault & Tomala 1998.)*

---

## Target Module & Showcase Layout

```text
GameTheoryLib/
├── MathlibExtras/                      (reusable pure-math helpers added as needed)
│   ├── DiscountedStream.lean             [10A]   Normalized discounted averages & deterministic Bellman telescoping
│   ├── DiscountedExpectation.lean        [10B2]  Bounded Bellman values on arbitrary state spaces
│   ├── DiscountedOptimum.lean            [10C]   Discounted maximum and optimal selectors with observed labels
│   ├── DiscountedTrajectory.lean         [10B2]  Trajectory.integral_tsum_eq complements integral_tsum_le
│   ├── SimplexTracking.lean              [10B1]  Explicit O(1−δ) greedy simplex-tracking sequence (via Carathéodory)
│   └── ConcaveEnvelope.lean              [10C]   Reuse `isCompact_convexHull` in finite dimensions
├── Repeated.lean                       (umbrella)
├── Repeated/
│   ├── Approachability/                (existing Phase 5B)
│   ├── IncompleteInformation/          (existing Phase 5H)
│   ├── Learning/                       (existing Phase 5F)
│   ├── NoRegret/                       (existing Phase 5C)
│   ├── Stochastic/                     (existing Phases 5A & 5G, incl. Stochastic/NPlayer/)
│   ├── Discounted.lean                 (umbrella — Phases 10A–10B)
│   ├── Discounted/
│   │   ├── Defs.lean                     [10A]  RepeatedGame, pure histories/strategies, normalized discounted payoffs, SPE
│   │   ├── OneShot.lean                  [10A]  Bellman telescoping, continuity at infinity & One-Shot Deviation (per-player δ)
│   │   ├── NashReversion.lean            [10A]  Grim-trigger / Nash reversion & Friedman's theorem (pure profiles)
│   │   ├── PenalCodes.lean               [10B1] Automata, simple strategies, pure self-generation, compactness of E^p(δ) & Abreu's penal codes
│   │   ├── Convexification.lean          [10B1] Deterministic schedules on F† with O(1−δ) continuation tracking (Sorin 1986 & FM 1991)
│   │   ├── PureFolk.lean                 [10B1] Pure-minmax SPE Folk Theorems on F†p (2-player, N-player full-dim & NEU, fixed L, no public corr.)
│   │   ├── Behavioral.lean               [10B2] Behavioral strategies, trajectory payoffs and one-shot deviations
│   │   ├── BehavioralGeneration.lean     [10B2] Support indifference and behavioral self-generation
│   │   ├── MixedMinmax.lean              [10B2] Independent mixed minmax and two-player security values
│   │   ├── MixedIncentives.lean          [10B2] Restart after unsupported actions and the SPE lower bound
│   │   ├── MixedBlock.lean               [10B2] Realized-action compensation during fixed punishment blocks
│   │   └── MixedFolk.lean                [10B2] Mixed-minmax SPE Folk Theorem ([MS06] Prop. 3.8.1, fixed L + indifference continuations)
│   ├── PublicMonitoring.lean           (umbrella — Phases 10C–10D)
│   ├── PublicMonitoring/
│   │   ├── Defs.lean                     [10C]  Public experiment, signal-contingent promises and B(W)
│   │   ├── Strategies.lean               [10C]  Public plans and normalized payoffs
│   │   ├── Deviation.lean                [10C]  PPE against private deviations and the one-shot test
│   │   ├── BestReply.lean                [10C]  Deterministic public best replies
│   │   ├── SelfGeneration.lean           [10C]  APS self-generation and factorization with finite lotteries
│   │   ├── Perfect.lean                  [10C]  Equivalence with behavioral SPE
│   │   ├── Compact.lean                  [10C]  Compactness and nested intersections
│   │   ├── Iteration.lean                [10C]  Iteration from the feasible hull
│   │   ├── Discount.lean                 [10C]  Raising the discount and local self-generation
│   │   ├── BlackwellOrder.lean           [10C]  Kandori (1992): B_Q(W) ⊆ B_P(co(W)) & E^pc(δ; Q) ⊆ E^pc(δ; P)
│   │   ├── HalfSpace.lean                [10D]  Score upper bounds k*(λ) & bounding set M ⊆ F* (Fudenberg–Levine 1994)
│   │   └── FolkTheorem.lean              [10D]  Closed-ball local self-generation (FL 1994), pairwise full rank & FLM (1994) Folk Theorem
│   └── [Phase 10E — chosen by research focus]
│       ├── PrivateMonitoring/            Belief-free equilibria & strong self-generation ([MS06] Ch. 14)
│       ├── StochasticFolk/               Dutta (1995) irreducible stochastic-game Folk Theorem (bridging 5G + 10B/10C)
│       └── NetworkMonitoring/            Renault–Tomala (1998) 2-connected monitoring graphs (undiscounted)
├── Papers/                             (opt-in showcase layer; audit PDF line-by-line before committing)
│   └── [Abreu1988.lean / FudenbergMaskin1986.lean — optional, only after full PDF audit]
└── Examples/Repeated/
    ├── PrisonersDilemma.lean             [10A]  Sharp grim-trigger threshold δ ≥ (T−R)/(T−P) (reusing PotentialPrisonersDilemma.game)
    ├── CournotCollusion.lean             [10A]  Collusion via Nash reversion on Examples/NormalForm/Cournot (n ≥ 2, c < a)
    ├── MinimaxVsNashReversion.lean       [10B1] Payoff beating pure minmax but not any stage Nash, plus Fig. 3.4.1 3-player counterexample
    ├── MixedMinimaxPunishment.lean       [10B2] Game where mixed minmax strictly beats pure minmax
    └── NoisyPrisonersDilemma.lean        [10C/D] Garbling threshold shift & 2-signal (p−q = q−r > 0) vs. 3-signal efficiency ([MS06] §§7.2, 8.4)
```

---

## Phased Execution Plan

### Phase 10A · Pure Discounted Repeated Games & Nash Reversion
**Goal:** Establish the pure-strategy infinitely repeated non-zero-sum game
foundation—supporting arbitrary (including continuum) action spaces with zero
measure theory—and prove the One-Shot Deviation Principle and Friedman's
Nash-reversion theorem.

- **Reading:** `[MS06]` §§2.1–2.2, 2.6.1 (Remark 2.6.1), 3.3; `[MSZ20]` Ch. 13; `[Fri71]` §§III–IV, VI–VII.
- **Library deliverables (`MathlibExtras/DiscountedStream.lean` + `Repeated/Discounted/`):**
  1. `Defs.lean`: Lightweight `RepeatedGame N` wrapping `stage : StrategicGame N ℝ` with common `discount : ℝ` (`0 ≤ discount < 1`, no bundled boundedness field, matching `StochasticGame`), finite histories `Fin t → G.stage.Profile`, pure strategies `(t : ℕ) → (Fin t → G.stage.Profile) → G.stage.strategy i`, continuation strategies `σ|_h`, deterministic outcome paths, normalized discounted payoffs $`(1-\delta)\sum_{t=0}^\infty \delta^t u_i(a_t)`$ under per-player bounded stage payoffs (with per-player stream helpers parameterized by an arbitrary $`\delta_i \in [0,1)`$ and an automatic boundedness lemma for `[Finite G.stage.Profile]`), Bellman recursion, Nash equilibrium, and subgame-perfect equilibrium (SPE).
  2. `OneShot.lean`: Continuity at infinity and the **One-Shot Deviation Principle** (SPE $\iff$ no profitable one-shot deviation after any history), proved per player for arbitrary action spaces and bounded payoffs via a direct **deterministic Bellman telescoping lemma** (`MathlibExtras.discounted_tsum_le`, shared with `DiscountedTrajectory.integral_tsum_le`, avoiding contrapositive $T$-period strategy splicing and backward induction).
  3. `NashReversion.lean`: Grim-trigger / Nash-reversion strategies reverting to $`a^{\mathrm{NE}}`$ after *any* past profile $`\ne a^*`$ (`∀ k : Fin t, h k = a*`, simpler than unilateral-only detection and avoiding `[Fri71]` §IV p. 5's non-SPE bug where player $i$ ignores own deviations) and **Friedman's Theorem**:
     - Exact fixed-$`\delta`$ SPE characterization for genuine deviations `x ≠ a i` (and for all `x` when `u_i(p) ≤ u_i(a)`) with no `sSup`/`max` plumbing, valid for arbitrary `N` and continuum action spaces.
     - Sharp `IsLUB`-based threshold form `δ ≥ (d_i - u_i(a*)) / (d_i - u_i(a^NE))`, heterogeneous-$`\delta_i`$ corollary, and `[Finite N]` common-$`\delta_0 < 1`$ existence theorem. *Defer convex-hull / deterministic cycling to Phase 10B1.*
- **Worked examples:**
  - `Examples/Repeated/PrisonersDilemma.lean`: Built on `Examples/NormalForm/PotentialPrisonersDilemma.lean`'s `game t r p s` (avoiding a duplicate Prisoner's Dilemma stage game), proving the sharp grim-trigger threshold $\delta \ge (T-R)/(T-P)$ (both SPE sufficiency and failure below).
  - `Examples/Repeated/CournotCollusion.lean`: Symmetric $n$-firm Cournot collusion built directly on `Examples/NormalForm/Cournot.lean`, assuming `2 ≤ Fintype.card N`, `0 < b`, `c < a`, and `capacity i ≥ q^d = (n+1)(a-c)/(4bn)` (at $n = 1$, $`q^{\mathrm{coll}} = q^{\mathrm{NE}}`$ so collusion does not strictly dominate Nash; bounded intervals `[0, capacity i]` and unclamped linear price make stage payoffs bounded and $`q^d`$ the global quadratic maximizer with no `max · 0` splits), yielding the exact SPE threshold $\delta \ge (n+1)^2/((n+1)^2 + 4n)$—e.g. $9/17$ for duopoly.
- **Exit criterion:** Passing `node check.mjs` and `git diff --check`, zero `sorry`, standard axioms only, plus consumer tests in `tests/RepeatedConsumer.lean` and `tests/Examples/RepeatedConsumer.lean`.

---

### Phase 10B1 · Pure-Strategy Folk Theorems, Penal Codes & Deterministic Convexification

See the [implementation plan and proof notes](10B1.md) for the proved generality,
the exact test for simple profiles and the interfaces for 10B2 and 10C.

**Goal:** Upgrade punishments from stage Nash equilibria to pure-action minmax
payoffs, formalize Abreu's optimal penal codes, prove explicit $`O(1-\delta)`$
deterministic convexification on the simplex, and prove both the 2-player and
$`N`$-player pure-minmax SPE Folk Theorems directly on $`F^{\dagger p}`$ without
public correlation (including Abreu–Dutta–Smith NEU)—all still in pure
strategies with zero measure theory.

- **Reading:** `[MS06]` §§2.3–2.6, 3.3–3.5, 3.7; `[MSZ20]` Ch. 13; Abreu (1988); Fudenberg & Maskin (1986, 1991); Sorin (1986); Abreu, Dutta & Smith (1994).
- **Library deliverables (`MathlibExtras/SimplexTracking.lean` + `Repeated/Discounted/`):**
  1. `PenalCodes.lean`: Automata and simple strategy profiles $`\sigma(a^{(0)}, a^{(1)}, \dots, a^{(n)})`$, one-shot SPE characterization (`[MS06]` Lemma 2.6.1), pure-action self-generation (`[MS06]` Prop. 2.5.1), compactness of $`E^p(\delta)`$ for arbitrary compact topological action spaces with continuous payoffs (proved directly by showing $`\overline{E^p(\delta)}`$ is self-generating using fixed worst-case vectors $`p^{(i)} \in \overline{E^p(\delta)}`$ minimizing coordinate $i$ and cluster points in $`A \times \overline{E^p(\delta)}`$—no Tychonoff on `ℕ → G.Profile`, works for both finite and continuum compact games), and **Abreu's Optimal Penal Codes** (`[MS06]` Prop. 2.6.1, explicitly requiring `E^p(δ).Nonempty` since e.g. Matching Pennies has $`E^p(\delta) = \emptyset`$ for all $`\delta \in [0, 1)`$).
  2. `Convexification.lean` (backed by pure-math `MathlibExtras/SimplexTracking.lean`): Prove the **explicit $`O(1-\delta)`$ greedy simplex-tracking lemma** on $`\Delta_{K-1}`$ for $`\delta \in (1 - 1/K, 1)`$—maintaining exact continuation weights $`R_0 = \lambda`$, picking $`k(t) \in \arg\max_{\{k : R_t(k) \ge 1-\delta\}} (R_t(k) - \lambda_k)`$, and updating $`R_{t+1}(k) = (R_t(k) - (1-\delta)\mathbf{1}_{k=k(t)})/\delta`$, which satisfies $`-(K(1-\delta)/\delta) \le R_t(k) - \lambda_k`$ and $`\sum_k |R_t(k) - \lambda_k| \le \frac{2K(K-1)(1-\delta)}{\delta}`$ for all $t$. Combined with Mathlib's `Caratheodory` ($K \le |N|+1$), this gives exact discounted averages and uniform $`O(1-\delta)`$ continuation tracking for every $`v \in F^\dagger`$ (even on non-compact bounded stage games), subsuming both **Sorin (1986)** (`[MS06]` Lemma 3.7.1) and **Fudenberg & Maskin (1991)** (`[MS06]` Lemma 3.7.2) with zero rational cycles or compact subcovers (plus the convex-hull extension of Friedman's theorem as a bonus).
  3. `PureFolk.lean`: Pure-action minmax payoffs $`v_i^p`$ and pure minmax profiles $`\hat{a}^i`$ (with $`\hat{a}^i_i`$ a best reply to $`\hat{a}^i_{-i}`$ so $`u_i(\hat{a}^i) = v_i^p`$, required so player $i$ has no deviation during their own punishment). Because `Convexification.lean` tracks $`v \in F^\dagger`$ to order $`O(1-\delta)`$, the $d = j$ incentive constraint divides cleanly by $(1-\delta)$ and works with a **fixed punishment length $L$** via `PenalCodes.lean`'s simple strategy profiles—yielding the **2-player pure-minmax SPE Folk Theorem** (`[MS06]` Prop. 3.3.1), **$`N`$-player player-specific punishment Folk Theorem** (`[MS06]` Prop. 3.4.1), **full-dimensionality** (`[MS06]` Props. 3.4.2 & 3.7.1), and **Non-Equivalent Utilities (NEU)** (`[MS06]` Prop. 3.5.1, Cor. 3.5.1, including the lower boundary) all directly on $`F^{\dagger p}`$ **without public correlation**.
- **Worked examples:**
  - `Examples/Repeated/MinimaxVsNashReversion.lean`: A 2-player game with feasible payoffs strictly above pure minmax that do not dominate any stage-game Nash equilibrium (separating 10B1 from 10A), plus the 3-player identical-payoff game (`[MS06]` Fig. 3.4.1) showing why simultaneous minmaxing fails and why full-dimensionality/NEU is required (every SPE gives $\ge 1/4$ despite minmax $= 0$).
- **Optional paper showcase (audit-first):** Consider `Papers/Abreu1988.lean` (or `Papers/FudenbergMaskin1986.lean`) only after placing the PDF in `textbooks/` and auditing every numbered result.

---

### Phase 10B2 · Behavioral Strategies & Mixed-Minmax Folk Theorem

See the [implementation and handoff notes](10B2.md) for the full-dimensional
result including lower-boundary targets, the fixed-length construction and
the distinction between independent and privately correlated punishments.

**Goal:** Extend `Repeated/Discounted/` to finite-action behavioral strategies
and prove the full mixed-action individual rationality Folk Theorem without
observable mixtures or public correlation.

- **Reading:** `[MS06]` §§2.1.3–2.1.4, 2.7.1, 3.2.4, 3.8; Fudenberg & Maskin (1986, 1991).
- **Library deliverables (`Repeated/Discounted/`):**
  1. `Behavioral.lean`: Behavioral strategies on finite action types `(t : ℕ) → (Fin t → G.stage.Profile) → MixedStrategy (G.stage.strategy i)` on the same `RepeatedGame N`, path laws via `MathlibExtras/TrajectoryMeasure.lean` (`Trajectory.law`), normalized expected discounted payoffs and behavioral One-Shot Deviation via `MathlibExtras/DiscountedTrajectory.lean` (`Trajectory.hasSum_integral_discounted`, `Trajectory.integral_tsum_le`). Define independent mixed minmax uniformly across finite `N` as
     ```math
     v_i^{\mathrm{mix}} = \inf_{\alpha : G.\mathrm{mixedExtension.Profile}} \max_{a_i : A_i} G.\mathrm{expectedPayoff}\ (\mathrm{deviate}\ \alpha\ i\ (\mathrm{single}\ a_i))\ i
     ```
     (using full profiles `α` rather than a dependent `OtherProfile i` subtype so existence follows directly from `Pi.compactSpace` + `StdSimplex.compactSpace` and continuity, while choosing $`\hat{\alpha}^i_i`$ to be a pure best reply attaining $`v_i^{\mathrm{mix}}`$).
     - For **2 players**, bridge directly to `NormalForm/ZeroSum/Minimax.lean` (`ZeroSumGame.exists_mixed_saddlePoint`, `mixed_minimax`: minmax = maxmin).
     - For **$`N \ge 3`$ players**, the product $`\prod_{j \ne i}\Delta(A_j)`$ is convex. Its image as independent joint laws can be nonconvex. Expected payoff need not be jointly convex in the opponents' marginals, and private correlation can strictly lower minmax.
  2. `MixedFolk.lean`: **Mixed-minmax SPE Folk Theorem** (`[MS06]` Prop. 3.8.1) using Phase 10B1's $`O(1-\delta)`$ `Convexification.lean` bound—which allows a **single fixed integer punishment length $L$ independent of $\delta$** (eliminating `[MS06]`'s $\ell$, $`L_\ell(\delta) \approx \frac{2}{\ell(1-\delta)\kappa}`$, $`e^{-2/(\ell\kappa)}`$, and l'Hôpital's rule)—together with realized-history indifference continuations $`v'(z^j)`$ after mixed punishment phases (making sure every unilateral deviation outside support by any player $j$, including $j = k$, restarts Phase $j$, fixing the omission in `[MS06]` p. 103's transition prose).
- **Worked example:** `Examples/Repeated/MixedMinimaxPunishment.lean`—a finite game where mixed minmax is strictly below pure minmax (e.g., matching-pennies punishment gadget), separating 10B2 from 10B1.

---

### Phase 10C · Imperfect Public Monitoring Foundations (APS 1990 & Kandori 1992)

See the [implementation and handoff notes](10C.md) for the all-state PPE
test, the finite public lottery construction and the interface for 10D.

**Goal:** Introduce noisy public observation channels into repeated games,
connect them directly to `Information/Experiments/`, and formalize APS
self-generation and Kandori's Blackwell monotonicity theorem with public
correlation.

- **Reading:** `[MS06]` Ch. 7 (§§7.1–7.4); APS (1990); Kandori (1992).
- **Library deliverables (`MathlibExtras/` helpers + `Repeated/PublicMonitoring/`):**
  1. `Defs.lean`: Wrap/extend `RepeatedGame N` with a public monitoring channel modeled directly as `Information/Experiments`'s `Experiment G.stage.Profile Y` ($`\pi : A \to \Delta(Y)`$) for finite actions and finite public signals `Y`. Define public histories `Fin t → Y`, public strategies, path laws via `Trajectory.law` + `Trajectory.integral_tsum_le` and `Trajectory.integral_tsum_eq` from 10B2, **Perfect Public Equilibria (PPE)**, and the perfect-monitoring embedding (`Experiment.deterministic id`).
     - **Private-deviation immunity (`[MS06]` Lemma 7.1.1):** Prove via `Trajectory.integral_tsum_le` (mirroring `Stochastic/NPlayer/BestResponse.lean`) that against public opponents $`\sigma_{-i}`$, no private history-dependent strategy `(t : ℕ) → (Fin t → A_i × Y) → MixedStrategy (A_i)` can strictly beat $`\sigma_i`$—so PPE is genuine sequential optimality against all deviations, not just public ones.
     - **Finite-alphabet public correlation:** Represent publicly correlated strategies via history-dependent exogenous randomization $`\mu_t : (\mathrm{Fin}\, t \to \Omega \times Y) \to \mathrm{StdSimplex}\, \mathbb{R}\,\Omega`$ on the fixed finite alphabet $`\Omega = \mathrm{Fin}(|N| + 1)`$ and $`\sigma_i(t) : (\mathrm{Fin}\, t \to \Omega \times Y) \to \Omega \to \mathrm{MixedStrategy}(A_i)`$. Because $`\Omega \times Y`$ is finite, `Trajectory.law` applies directly, while Carathéodory on $`\mathbb{R}^N`$ ensures every point of $`\mathrm{co}(B(W))`$ is realized in one step without continuum signals or Lyapunov (`[MS06]` §7.5).
  2. `SelfGeneration.lean` (reuse `isCompact_convexHull` from `MathlibExtras/ConcaveEnvelope.lean`): **Abreu–Pearce–Stacchetti (1990)**—enforceability of stage profiles via continuation promises $\gamma : Y \to W$, operators $B(W)$ and $`\mathrm{co}(B(W))`$, self-generation ($W \subseteq B(W) \implies B(W) \subseteq E(\delta)$ and $`W \subseteq \mathrm{co}(B(W)) \implies \mathrm{co}(B(W)) \subseteq E^{\mathrm{pc}}(\delta)`$ for bounded $W$), factorization ($E(\delta) = B(E(\delta))$ and $`E^{\mathrm{pc}}(\delta) = \mathrm{co}(B(E^{\mathrm{pc}}(\delta)))`$), convexity and compactness of $`E^{\mathrm{pc}}(\delta)`$, iterative computation $`\bigcap_m B^m(F^\dagger) = E(\delta)`$, and discount-factor monotonicity for convex self-generating sets / $`E^{\mathrm{pc}}(\delta)`$ across $`0 \le \delta_1 < \delta_2 < 1`$ (`[MS06]` Props. 7.3.1–7.3.4, Cors. 7.3.2–7.3.3).
  3. `BlackwellOrder.lean`: **Kandori (1992)** (`[MS06]` Prop. 7.4.1)—connect Phase 5D's `Experiment.IsGarblingOf` to APS self-generation via `iConvexComb_assoc`:
     - In general (without convexity), if $Q$ is a garbling of $P$, then $`B_Q(W) \subseteq B_P(\mathrm{co}(W))`$ (since garbled continuation promises $`\gamma_P(y) = \sum_z K(y,z)\,\gamma_Q(z)`$ lie in $`\mathrm{co}(W)`$).
     - For convex $W$, $`B_Q(W) \subseteq B_P(W)`$; hence under public correlation, **$`E^{\mathrm{pc}}(\delta; Q) \subseteq E^{\mathrm{pc}}(\delta; P)`$** (and note why convexity is necessary for finite signal spaces).
- **Worked example:** `Examples/Repeated/NoisyPrisonersDilemma.lean` (Part 1, `[MS06]` §7.2): noisy-signal Repeated Prisoner's Dilemma showing grim-trigger / forgiving PPE thresholds and how Blackwell garbling raises the minimum discount factor / shrinks $`E^{\mathrm{pc}}(\delta)`$.

---

### Phase 10D · Imperfect Public Monitoring Folk Theorem (Fudenberg–Levine 1994 & FLM 1994)

See the [implementation plan and handoff](10D.md) for the proved assumptions,
the rank criterion and the three-signal example.

**Goal:** Establish half-space upper bounds when monitoring limits efficiency,
and prove both Fudenberg–Levine (1994) and the pairwise full-rank FLM (1994)
Folk Theorem via elementary closed-ball self-generation (avoiding
$`C^2`$-submanifolds, Nash existence, and unnecessary rank hypotheses).

- **Reading:** `[MS06]` Ch. 8 (§§8.1, 8.4) and Ch. 9 (§§9.1–9.2, 9.4); Fudenberg & Levine (1994); Fudenberg, Levine & Maskin (1994).
- **Library deliverables (`Repeated/PublicMonitoring/`):**
  1. `HalfSpace.lean`: Half-space decomposability, maximal scores $`k^*(\lambda)`$ (Fudenberg & Levine 1994), and the outer bound $`E(\delta) \subseteq E^{\mathrm{pc}}(\delta) \subseteq M = \bigcap_\lambda H^*(\lambda) \subseteq F^*`$ (`[MS06]` Prop. 8.1.1, using Mathlib's `geometric_hahn_banach_point_closed` for $`M \subseteq F^\dagger`$).
  2. `FolkTheorem.lean`:
     - **Closed-ball local self-generation (Fudenberg–Levine 1994, `[MS06]` Prop. 9.1.1):** Replace `[MS06]` Prop. 9.1.2's $`C^2`$-smooth convex sets with **closed Euclidean balls** $`W = \overline{B}(c, r) \subset \mathrm{int}\, M`$.
       - At every boundary point $`w \in \partial \overline{B}(c,r)`$ with outward normal $\lambda = w - c$, pick $`(\alpha, v^*, x^*)`$ with $`\langle \lambda, v^* \rangle - \langle \lambda, w \rangle = \varepsilon > 0`$. Expanding $`\|\tilde{\gamma}(y) - c\|^2`$ in the standard inner product with a **$`\delta`$-independent** neighborhood radius $\eta = \varepsilon/(2(D+1))$ gives $`\|\tilde{\gamma}(y) - c\|^2 \le r^2 + \frac{1-\delta}{\delta}(-\varepsilon + \frac{1-\delta}{\delta}D^2) \le r^2`$ for all $`\delta \in (\delta_w, 1)`$—zero manifolds, zero change of basis, zero $`\sqrt{1-\delta}`$ scaling.
       - At interior points $z \in B(c, r)$, extract *any* enforceable pair $(\alpha, x)$ directly from $`k^*(\lambda) \ge \lambda \cdot c > -\infty`$ and set $`\gamma_{\tilde{z}}(y) = \tilde{z} + \frac{1-\delta}{\delta}(x(y) - v_0 + \tilde{z})`$—eliminating both `[MS06]` p. 294's hidden Nash-existence appeal and any individual full-rank assumption.
       - Covering homothetic shrinks $`K_t = (1-t)M + t\{c_0\} \subset \mathrm{int}\, M`$ ($`c_0 \in \mathrm{int}\, M`$) by finitely many closed balls yields both pointwise convergence ($`\forall v \in \mathrm{int}\, M`$, eventually $`v \in E(\delta)`$) and Hausdorff convergence $`\lim_{\delta\to 1} E(\delta) = \lim_{\delta\to 1} E^{\mathrm{pc}}(\delta) = M`$ even **without** public correlation.
     - **Rank conditions & FLM (1994):** Individual full rank and pairwise full rank (linear independence of signal distributions via Mathlib linear algebra; require `[Nontrivial N]` so pairwise full rank implies individual full rank, and ensure each minmax profile $`\hat{\alpha}^i`$ sets $`\hat{\alpha}^i_i`$ to a best reply attaining $`v_i^{\mathrm{mix}}`$), orthogonal enforceability in pairwise directions (`[MS06]` Lemmas 9.2.1–9.2.2), and the **Imperfect Public Monitoring Folk Theorem** (`[MS06]` Prop. 9.2.1)—stating the pointwise result directly for `∀ v ∈ interior F*` (fixing `[MS06]` Prop. 9.2.1's imprecise "$`\underline{v}`$ is inefficient" wording, which does not rule out empty interior of $`F^*`$) and the Hausdorff-limit result under `(interior F*).Nonempty`.
- **Worked example.** Extend `Examples/Repeated/NoisyPrisonersDilemma.lean`
  (Part 2, `[MS06]` §8.4). With two signals, $p - q = q - r > 0$ and
  $p<1$, the total score bounds all PPE payoffs strictly below efficiency,
  including asymmetric mixtures (§§8.4.3, 8.4.5). With three signals,
  pairwise full rank recovers $`M = F^*`$.

---

### Phase 10E · Frontier Observation Structures *(Supervisor-Aligned Branch)*
**Goal:** Extend the framework to whichever observation structure aligns best
with ongoing research. Pick one branch after Phase 10C/10D:

- **Branch 10E1 · Private Monitoring (`Repeated/PrivateMonitoring/`) — *Recommended default; highest synergy with 10C–10D*:**
  Private monitoring channels $`A \to \Delta(\prod_i Y_i)`$; formalize
  **belief-free equilibria** and strong self-generation (`[MS06]` Ch. 14;
  Ely & Välimäki 2002 / Ely, Hörner & Olszewski 2005), reusing finite automata,
  self-generation, and `Information/Experiments/` without off-path Bayesian
  updating complexity, completing the Perfect → Public → Private monitoring arc.
- **Branch 10E2 · Irreducible Stochastic-Game Folk Theorem (`Repeated/StochasticFolk/`) — *Strong control/MDP bridge to Phase 5G*:**
  Bridge `Repeated/Stochastic/NPlayer/` (Phase 5G) with Phases 10B–10C to prove
  **Dutta (1995)** (*A Folk Theorem for Stochastic Games* with perfectly
  observed irreducible transitions). *(Note: requires irreducible Markov-chain
  limit geometry distinct from 10C–10D; general partially observable stochastic
  games such as Hörner, Sugaya, Takahashi & Vieille 2011 are substantially
  larger and would be a separate follow-on track.)*
- **Branch 10E3 · Network / Local Monitoring (`Repeated/NetworkMonitoring/`):**
  Observation graph $G$ where each player sees neighbors' actions; formalize
  **Renault & Tomala (1998)** (*Repeated Proximity Games*: Nash Folk Theorem
  $\iff$ $G$ is 2-connected). *(Note: undiscounted limit-of-means / uniform
  equilibrium model requiring Menger's theorem with minimal reuse of 10C–10D;
  pursue only if local/graph monitoring is specifically your research focus.)*

---

## Settled Decisions & Remaining Open Choices

### Settled by review
- **Phase numbering & `PHASES.md` timing:** Phase 10 (`10A–10E`), since Phase 8 is Coalitional games and Phase 9 is Population games. Add the Phase 10 summary row and `10A` checklist to `PHASES.md` when drafting `plans/10A.md`, keeping `ROADMAP.md` reserved for proved milestones.
- **Paper showcases (`Papers/`):** Audit-first policy only. Exclude `Friedman1971.lean` (`[Fri73]`) and drop `Kandori1992.lean` as a presumed 10C target (strict monotonicity & continuum/Lyapunov setting); only build `Abreu1988.lean` or `FudenbergMaskin1986.lean` after a full line-by-line PDF audit.
- **Discount factor, normalization & structure:** Lightweight `RepeatedGame N` (no bundled boundedness field, matching `StochasticGame`), normalized payoffs with common $`\delta \in [0,1)`$ plus per-player $`\delta_i`$ stream lemmas, and deterministic Bellman telescoping for One-Shot Deviation. Reuse `RepeatedGame N` in `PublicMonitoring`.
- **Pure vs. behavioral split & examples:** Keep 10A and 10B1 purely deterministic; reuse `PotentialPrisonersDilemma.game` and `Cournot.lean` (with `2 ≤ Fintype.card N`, `c < a`) in 10A; prove compactness of $`E^p(\delta)`$ via self-generation of $`\overline{E^p(\delta)}`$ (no Tychonoff on `ℕ → G.Profile`).
- **$`O(1-\delta)`$ simplex tracking & fixed-$`L`$ Folk Theorems:** Use greedy simplex tracking + Carathéodory in `MathlibExtras/SimplexTracking.lean` to subsume Sorin (1986) and Fudenberg–Maskin (1991), enabling fixed-$`L`$ pure Folk Theorems directly on $`F^{\dagger p}`$ (full-dim and NEU, no public correlation) in 10B1 and fixed-$`L`$ mixed-minmax Folk Theorem (no $`L_\ell(\delta)`$ or l'Hôpital's rule) in 10B2.
- **Public correlation, private deviations & closed balls:** Model 10C public correlation on the finite alphabet $`\Omega = \mathrm{Fin}(|N| + 1)`$ (compatible with `Trajectory.law` + Carathéodory) and prove private-deviation immunity (`[MS06]` Lemma 7.1.1). In 10D, use closed Euclidean balls with $`\delta`$-independent boundary radius $\eta$, *any* enforceable profile from $`k^*(\lambda) > -\infty`$ at interior points, homothetic shrinks for Hausdorff convergence, and `∀ v ∈ interior F*` + `[Nontrivial N]` for FLM (1994).

### Still open
1. **Target for Phase 10E:** Confirm with your supervisor whether **belief-free private monitoring (10E1, recommended default)**, **stochastic-game Folk Theorems / Dutta 1995 (10E2)**, or **network monitoring / Renault–Tomala 1998 (10E3)** best matches your research focus.
2. **Optional `Papers/` showcase PDF audit:** When reaching Phase 10B1, place `Abreu1988.pdf` (and/or `FudenbergMaskin1986.pdf`) in `textbooks/` and audit its numbered results before deciding whether to add a `Papers/` showcase.

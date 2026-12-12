# Lean4Games · Library Roadmap

**Lean4Games** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, with emphasis on **dynamic games, control systems,
optimization, and information theory**.

The library complements existing economics-focused Lean formalizations and aligns
with the mathematical tradition of Başar & Olsder (*Dynamic Noncooperative Game
Theory*), Başar & Bernhard (*$H_\infty$-Optimal Control and Related Minimax
Design Problems*), Isaacs (*Differential Games*), Bertsekas (*Dynamic
Programming*), and Polyanskiy & Wu (*Information Theory*).

## Design Principles

- **Anchor-theorem driven:** New abstractions are introduced to serve concrete
  landmark theorems, not built speculatively in a vacuum.
- **Finite and continuous actions:** Core definitions avoid baking in finiteness
  so the same framework supports discrete decision games, probability simplices,
  and continuous control spaces ($\mathbb{R}^n$).
- **Zero `sorry`, standard axioms only:** Every merged library module builds
  with `-EhasSorry` and passes the whole-package axiom sweep in
  [Audit.lean](Audit.lean). Planned theorems live here rather than as `sorry`
  stubs in `Lean4Games/`.
- **Reuse Mathlib first:** Wrap and build on Mathlib's `Order.SaddlePoint`,
  `Topology.Sion`, `Analysis.Convex.StdSimplex`, `Topology.MetricSpace.Contracting`,
  and `InformationTheory.KullbackLeibler` rather than duplicating general math.
- **Counterexamples alongside theorems:** Pair major results with worked games
  that show why hypotheses (move order, information availability, strict vs.
  weak dominance, payoff order) are necessary.
- **Examples outside the root import:** `import Lean4Games` brings in reusable
  theory only; worked benchmarks live under `Lean4Games/Examples/`.

## Module Architecture

Subdirectories are created progressively as theorems populate them:

```text
Lean4Games/
  Core/           Strategic games, best responses, Nash, two-player & zero-sum wrappers
  ZeroSum/        Saddle points (wrapping Mathlib), mixed extensions, minimax (Sion / von Neumann)
  Information/    Observation maps, invariance covering / bit-rate bounds, channels & KL minimax
  Dynamic/        Discrete-time dynamic games, feedback policies, Bellman–Isaacs DP, stochastic & LQ games
  Dynamics/       Dominance, improvement graphs, potential games, approachability & no-regret learning
  MathlibExtras/  General math lemmas staged for potential upstreaming to Mathlib
  Examples/       Canonical games, control/info benchmarks and counterexamples
```

## Milestones & Status

Status legend: **Proved** (in `Lean4Games/` with zero `sorry`), **Next** (active target), **Planned**.

### Current Baseline (Phases 0–2.5) · **Proved**

| Module | Contents | Status |
|---|---|---|
| `Lean4Games.Core.StrategicGame` | `StrategicGame`, `Profile`, `deviate`, `IsBestResponse`, `IsNashEquilibrium`, `IsStrictNashEquilibrium` | Proved |
| `Lean4Games.Core.TwoPlayer` | `TwoPlayer`, `TwoPlayerGame`, `ZeroSumGame`, saddle points & Nash equivalence | Proved |
| `Lean4Games.Dynamics.Dominance` | Strict dominance, simultaneous elimination (`Survives`), uniqueness & existence of pure Nash | Proved |
| `Lean4Games.Dynamics.Improvement` | Strict unilateral improvement (`Improves`), equilibrium = no outgoing improvement | Proved |
| `Lean4Games.Examples.MatchingPenniesExit` | Six-outcome dominance-solvable game with an improvement cycle | Proved |

---

### Phase 3 · Zero-Sum Minimax & Information-Constrained Invariance *(Preview `v0.1.0`)* · **Next**

| Target | Anchor Theorem / Deliverable | Status |
|---|---|---|
| `ZeroSum/SaddlePoint.lean` | Bridge `ZeroSumGame` to Mathlib's `IsSaddlePointOn` (`ℝ`/`EReal`), lower/upper values, interchangeability, security strategies | Planned |
| `ZeroSum/Mixed.lean` | Mixed strategies on `stdSimplex ℝ`, bilinear expected cost, support/indifference characterization | Planned |
| `ZeroSum/Minimax.lean` | **von Neumann Minimax Theorem** & continuous convex–concave saddle points via `Mathlib.Topology.Sion` | Planned |
| `Information/Invariance.lean` | **Memoryless Safety Covering Theorem:** a $k$-message sensor–controller guarantees invariance of $S$ iff $S \subseteq \bigcup_{j=1}^k C_{u_j}$ | Planned |
| `Examples/OneBitSafety.lean` | 2-state adversarial system $x_{k+1} = x_k + u_k + w_k$ on $\{-1, +1\}$ (0 bits fails, 1 bit guarantees safety) | Planned |

---

### Phase 4 · Discrete-Time Dynamic Games & Feedback Information *(Major `v0.2.0`)* · **Planned**

Develop dynamic information structures *alongside* discrete-time trajectories so definitions are validated directly by the dynamic programming proofs.

| Target | Anchor Theorem / Deliverable | Status |
|---|---|---|
| `Dynamic/Discrete.lean` | State evolution $x_{k+1} = f_k(x_k, u_k, w_k)$, trajectories, terminal + running costs | Planned |
| `Information/Feedback.lean` | Open-loop, state-feedback, output-feedback & history policies; monotonicity under observation refinement | Planned |
| `Dynamic/Bellman.lean` | **Finite-Horizon Minimax Dynamic Programming** ($V_k(x) = \min_u \max_w [\ell_k + V_{k+1}(f_k)]$) with explicit move order & optimal state-feedback policy | Planned |
| `Dynamic/Reachability.lean` | Robust controlled invariance & finite-horizon safety/reachability games | Planned |
| `Examples/ValueOfInformation.lean` | Worked dynamic examples showing open-loop $\neq$ feedback and strict value of state observation | Planned |

---

### Phase 5+ · Parallel Research Tracks · **Planned**

Once Phases 3 and 4 stabilize the core API, these tracks can advance independently:

#### Track A · Stochastic, LQ & Differential Control Games
- **Shapley's Theorem (1953):** Discounted zero-sum Markov/stochastic games via contraction of the Shapley operator (`Mathlib.Topology.MetricSpace.Contracting`).
- **Linear-Quadratic (LQ) & $H_\infty$ Games:** Quadratic games, completing the square, coupled Difference Riccati Equations, feedback saddle points, and disturbance attenuation (evaluating interoperability with `ControlLib`).
- **Differential Games (long-term):** Continuous-time trajectories, Isaacs' condition, and Hamilton–Jacobi–Isaacs verification theorems.

#### Track B · Information-Theoretic Games
- **Discrete Channel & KL Bridge:** Finite discrete channels (`PMF`/`stdSimplex ℝ`) linked to Mathlib's `InformationTheory.KullbackLeibler` and Data-Processing Inequality.
- **Channel Capacity Minimax Theorem:** $C(W) = \max_{P_X} I(X; Y) = \min_{Q_Y} \max_x D_{\mathrm{KL}}(W(\cdot \mid x) \| Q_Y)$ via Phase 3's saddle-point machinery.
- **Adversarial Jamming & Blackwell Order:** Mutual-information saddle points and garbling / informativeness monotonicity.

#### Track C · Multi-Agent Dynamics & Learning
- **Dominance Path Bound:** Bounded strictly improving best-reply path to the unique survivor in dominance-solvable games, plus order independence of strict dominance (with weak-dominance counterexample).
- **Potential & Distributed-Control Games:** Monderer–Shapley (FIP $\implies$ pure Nash) and Rosenthal congestion games.
- **Blackwell Approachability & No-Regret Learning:** Vector minimax via Hilbert projection, Hedge regret bound via KL potential, and convergence to Coarse Correlated & Minimax equilibria.

---

## Claiming an Item

Want to formalize one of the planned theorems above? Open a **Propose or claim a theorem** issue with your target Lean statement and textbook reference, and see [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow.

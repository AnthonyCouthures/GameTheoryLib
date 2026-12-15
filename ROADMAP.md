# GameTheoryLib · Library Roadmap

**GameTheoryLib** *(currently developed under the working package name
`Lean4Games`, migrating in [plans/REFACTOR.md](plans/REFACTOR.md))* is an
open-source Lean 4 + Mathlib library for the mathematical foundations of game
theory, oriented around **representation-first pillars** with emphasis on
**normal-form theory, dynamic & control games, optimization, information
structures, and strategic communication**.

The library complements existing economics-focused Lean formalizations and is
anchored on two complementary textbook spines — Başar & Olsder
(*Dynamic Noncooperative Game Theory*, `[BO99]`) and Maschler, Solan & Zamir
(*Game Theory*, `[MSZ20]`) — together with focused satellite references
registered in [REFERENCES.md](REFERENCES.md). See
[ARCHITECTURE.md](ARCHITECTURE.md) for the target representation-first pillar
layout and canonical conventions.

The [research plan](PHASES.md) covers six phases plus the immediate
[Architecture Refactor](plans/REFACTOR.md) milestone. Phases 1, 2 (2A–2C), and
3 are **Proved** with zero `sorry`:
* Phase 1: [saddle points and values](PHASES.md#1a-saddle-points-and-values),
  [mixed strategies](PHASES.md#1b-mixed-strategies), and
  [minimax theorems](PHASES.md#1c-minimax-theorems).
* Phase 2 (2A–2C): [potential and congestion games](PHASES.md#2a-potential-and-congestion-games),
  [Stackelberg games](PHASES.md#2b-stackelberg-games), and
  [continuous games and variational inequalities](PHASES.md#2c-continuous-games-and-variational-inequalities).
* Phase 3: [dynamics and information structures](PHASES.md#3a-dynamics-and-information-structures),
  [minimax dynamic programming](PHASES.md#3b-minimax-dynamic-programming),
  [feedback Nash equilibria](PHASES.md#3c-feedback-nash-equilibria), and
  [reachability and invariance](PHASES.md#3d-reachability-and-invariance).

**Next** is the [Architecture Refactor & Rename to `GameTheoryLib`](plans/REFACTOR.md)
to align existing modules with [ARCHITECTURE.md](ARCHITECTURE.md), followed by
[2D (harmonic games & Hodge decomposition)](PHASES.md#2d-harmonic-games-and-game-decomposition)
or [4A (quadratic games)](PHASES.md#4a-quadratic-games).

## Design Principles

- **Representation-first pillars:** Top-level directories represent distinct
  mathematical game representations or orthogonal structural layers
  (`NormalForm/`, `Dynamic/`, later `Information/`, `Repeated/`, and
  `ExtensiveForm/`), not payoff properties. Each representation owns its own
  zero-sum theory (`NormalForm/ZeroSum/`, `Dynamic/Minimax`, later
  `ExtensiveForm/ZeroSum/`), and bridges flow one way from richer
  representations down into `NormalForm/`. See [ARCHITECTURE.md](ARCHITECTURE.md).
- **Anchor-theorem driven:** New abstractions and subdirectories are created
  only when landing proved code for concrete landmark theorems, never as empty
  speculative stubs.
- **Finite and continuous actions:** Core definitions avoid baking in finiteness
  so the same framework supports discrete decision games, probability simplices,
  and continuous control spaces ($\mathbb{R}^n$).
- **Zero `sorry`, standard axioms only:** Every merged library module builds
  with `-EhasSorry` and passes the whole-package axiom sweep in
  [Audit.lean](Audit.lean). Planned theorems live here and in
  [PHASES.md](PHASES.md), never as `sorry` stubs in `Lean4Games/`.
- **Reuse Mathlib first:** Build on Mathlib's `Order.SaddlePoint`,
  `Topology.Sion`, `Convexity.StdSimplex`, `Topology.MetricSpace.Contracting`,
  `InformationTheory.KullbackLeibler`, and `Probability.Kernel` rather than
  duplicating general math.
- **Counterexamples alongside theorems:** Pair major results with worked games
  that show why hypotheses (move order, information availability, strict vs.
  weak dominance, payoff order) are necessary.
- **Examples outside the root import:** `import Lean4Games` brings in reusable
  theory only; worked benchmarks live under `Lean4Games/Examples/`.

## Target Module Architecture

Full conventions and planned files live in [ARCHITECTURE.md](ARCHITECTURE.md);
the migration from the current Phase 0–3 directories is specified in
[plans/REFACTOR.md](plans/REFACTOR.md):

```text
GameTheoryLib/
  MathlibExtras/  General math lemmas with zero game semantics (staged for Mathlib)
  NormalForm/     Strategic, two-player, mixed & constrained games; dominance, improvement,
                  potential, congestion, Stackelberg, concave VIs; ZeroSum/ & planned Decomposition/
  Dynamic/        Discrete-time state-space games, causal observations, invariance & covers, guarantees,
                  minimax DP, feedback Nash, reachability, and planned LQ/Riccati & H∞ control
  [planned] Information/    Decentralized teams (4D), Blackwell experiments (5D) & strategic communication (5E)
  [planned] Repeated/       Discounted stochastic games, approachability, and no-regret learning (Phase 5)
  [planned] ExtensiveForm/  Game trees, information sets, Kuhn's theorem, SPE & toNormalForm (Phase 6)
  Examples/       Canonical games, control/info benchmarks, and counterexamples
```

*(Until [plans/REFACTOR.md](plans/REFACTOR.md) lands, existing Phase 0–3 files
remain at their current paths linked below under `Core/`, `ZeroSum/`,
`Dynamics/`, `Information/`, `Dynamic/`, `MathlibExtras/`, and `Examples/`.)*

## Milestones & Status

Status legend: **Proved** (in `Lean4Games/` with zero `sorry`), **Next** (active target), **Planned**.

### Established foundations · **Proved**

| Current module | Contents | Status |
|---|---|---|
| [`Lean4Games.Core.StrategicGame`](Lean4Games/Core/StrategicGame.lean) | `StrategicGame`, `Profile`, `deviate`, `IsBestResponse`, `IsNashEquilibrium`, `IsStrictNashEquilibrium` | Proved |
| [`Lean4Games.Core.TwoPlayer`](Lean4Games/Core/TwoPlayer.lean) | `TwoPlayer`, `TwoPlayerGame`, `ZeroSumGame`, saddle points & Nash equivalence | Proved |
| [`Lean4Games.Dynamics.Dominance`](Lean4Games/Dynamics/Dominance.lean) | Strict dominance, simultaneous elimination (`Survives`), uniqueness & existence of pure Nash | Proved |
| [`Lean4Games.Dynamics.Improvement`](Lean4Games/Dynamics/Improvement.lean) | Strict unilateral improvement (`Improves`), equilibrium = no outgoing improvement | Proved |
| [`Lean4Games.Examples.MatchingPenniesExit`](Lean4Games/Examples/MatchingPenniesExit.lean) | Six-outcome dominance-solvable game with an improvement cycle | Proved |

### Research phases & refactor milestone

The [subphase checklist](PHASES.md) tracks individual theorem targets, examples,
and references.

| Milestone / Phase | Main result | Status |
|---|---|---|
| **[Architecture Refactor & Rename](plans/REFACTOR.md)** | Rename `Lean4Games` → `GameTheoryLib`, migrate Phases 0–3 to representation-first pillars (`NormalForm/` + `NormalForm/ZeroSum/`, `Dynamic/{Observation,Invariance,InvariantCover}`), add directory umbrellas, and update checks/docs/blueprint | **Next** |
| [1. Zero-sum normal-form games](PHASES.md#1-zero-sum-games) | Characterize pure saddles and mixed best responses, then prove mixed minimax via Sion | **Proved** · 1A, 1B, 1C |
| [2. Non-zero-sum normal-form games](PHASES.md#2-static-non-zero-sum-games) | Potential/congestion convergence, Stackelberg commitment, concave VIs, and harmonic Hodge decomposition (`[CMOP11]`) | **Proved** · 2A, 2B, 2C · **Planned** · 2D |
| [3. Dynamic games & information](PHASES.md#3-dynamic-games) | Compare observations, verify minimax DP and feedback Nash policies, and characterize safety/reachability & invariance codes | **Proved** · 3A, 3B, 3C, 3D |
| [4. Quadratic (LQ) & decentralized games](PHASES.md#4-quadratic-and-decentralized-games) | Derive Riccati feedback laws, prove finite-horizon $H_\infty$ bounds, non-zero-sum LQ feedback Nash, and Radner team optimality | **Planned** · 4A–4D |
| [5. Repeated, stochastic & communication games](PHASES.md#5-stochastic-and-repeated-games) | Prove discounted stochastic values, Blackwell approachability, no-regret bounds, Blackwell experiments, and strategic communication (persuasion & cheap talk) | **Planned** · 5A–5E |
| [6. Extensive-form games](PHASES.md#6-extensive-form-games) | Formalize finite game trees, information sets, `toNormalForm`, Kuhn's theorem, backward induction, and subgame-perfect equilibrium | **Planned** · 6A–6C |

---

### Summary of Proved Results (Phases 1–3)

In 1A, [`Lean4Games.ZeroSum.SaddlePoint`](Lean4Games/ZeroSum/SaddlePoint.lean)
proves interchangeability under a preorder. For finite nonempty actions and
linearly ordered costs, the [two security values coincide exactly when a pure
saddle exists](Lean4Games/ZeroSum/SaddlePoint.lean). In
[`Lean4Games.Examples.MatchingPennies`](Lean4Games/Examples/MatchingPennies.lean),
the lower value is 0 and the upper value is 1, so no pure saddle exists.

In 1B, [`MixedStrategy`](Lean4Games/Core/MixedStrategy.lean) models finitely
supported probability distributions and [`G.mixedExtension`](Lean4Games/ZeroSum/MixedStrategy.lean)
uses the expected cost of independent draws. For [both players](Lean4Games/ZeroSum/MixedStrategy.lean),
a mixture is a best response exactly when all actions in its support are
best responses. In [mixed matching pennies](Lean4Games/Examples/MixedMatchingPennies.lean),
either uniform strategy forces cost $1/2$, so the uniform pair is a saddle.

In 1C, [Sion's theorem gives a saddle](Lean4Games/ZeroSum/Minimax.lean)
for separately continuous convex–concave costs on nonempty compact convex
action sets. For finite nonempty games with real costs, [von Neumann's
theorem gives a mixed saddle](Lean4Games/ZeroSum/Minimax.lean) and
equal security values.
[Matching pennies](Lean4Games/Examples/MixedMatchingPennies.lean)
has mixed value $1/2$. In the [quadratic game](Lean4Games/Examples/QuadraticMinimax.lean)
on $[-1,1]^2$ with $\gamma\ge0$, a saddle exists exactly when $\gamma\ge1$,
including the boundary where the maximizing player's cost is affine in $w$.

In 2A, [every maximal strict improvement path](Lean4Games/Dynamics/Potential.lean)
in a finite potential game with linearly ordered payoffs reaches a pure Nash
equilibrium in fewer moves than there are profiles. The proof only needs
[strict increase along improvement edges](Lean4Games/Dynamics/Defs.lean).
[Rosenthal's exact potential](Lean4Games/Dynamics/Congestion.lean) gives
pure equilibrium existence for unweighted congestion games with finite nonempty
profile spaces (without requiring a finite resource type). On
[two parallel roads](Lean4Games/Examples/TwoRoute.lean) the equilibria
split the drivers. In [matching pennies with an exit](Lean4Games/Examples/MatchingPenniesExit.lean),
a unique equilibrium coexists with a cycle that rules out every such potential.

In 2B, [pure Stackelberg equilibria exist](Lean4Games/Core/Stackelberg.lean)
for finite nonempty actions and linearly ordered payoffs under both
optimistic and pessimistic tie-breaking.
The leader earns at least the pure Nash payoff
when the follower's best reply to the Nash row is unique. In a zero-sum
game the [minimizing leader pays the upper security value](Lean4Games/ZeroSum/Stackelberg.lean).
The [investment games](Lean4Games/Examples/Stackelberg.lean) show a strict gain
from commitment and distinct values under the two tie rules.

In 2C, finitely many players choose actions from convex sets in a
[constrained game](Lean4Games/Core/ConstrainedGame.lean). Each payoff
is differentiable and concave in the player's own action. For any positive
weights on the [negative payoff gradients](Lean4Games/Core/VariationalInequality.lean),
Nash equilibrium is equivalent to a variational inequality.
Strict monotonicity gives at most one equilibrium.
On nonempty closed action sets, strong monotonicity ($m>0$) and a Lipschitz bound
give existence and uniqueness
via a [contracting projected step](Lean4Games/MathlibExtras/VariationalInequality.lean).
The [projection characterization and nonexpansiveness](Lean4Games/MathlibExtras/MetricProjection.lean)
work on nonempty complete convex sets in real inner product spaces and are available
for [5B](PHASES.md#5b-approachability). In the
[coupled quadratic game](Lean4Games/Examples/CoupledQuadratic.lean),
the first player reaches the upper endpoint at the unique equilibrium $(1,1/2)$.

In 3A, a [finite-horizon game](Lean4Games/Dynamic/Defs.lean)
records past states and joint actions. When a finer signal determines a
coarser one, [composing the policy with the decoder](Lean4Games/Information/Observation.lean)
preserves [every trajectory and every worst-case cost bound](Lean4Games/Dynamic/Guarantees.lean).
For finite nonempty policy spaces, the upper value cannot increase.
In [sign cancellation](Lean4Games/Examples/SignCancellation.lean)
it drops from 1 for open-loop plans to 0 for state feedback.
The [adversary observation](Lean4Games/Dynamic/Guarantees.lean)
distinguishes simultaneous moves from controller-first play.

In 3B, the [minimax recursion](Lean4Games/Dynamic/Minimax.lean)
uses 1A's upper value at each state. For finite nonempty actions, linearly
ordered costs and monotone addition, one state policy
secures the value after every history, and a disturbance observing the control
forces the matching lower bound, characterizing achievable bounds
even for infinitely many states. With simultaneous moves, stage saddles
give a feedback saddle (`IsFeedbackSaddle`) against history-dependent deviations
from every history on arbitrary action spaces. In [one-stage matching pennies](Lean4Games/Examples/Minimax.lean),
the value is 1 when the controller moves first and 0 when it moves second.

In 3C, the [cost to go from any history](Lean4Games/Dynamic/Defs.lean)
records each player's remaining cost. Players move simultaneously. If a
state-feedback profile is Nash in each [stage game](Lean4Games/Dynamic/FeedbackNash.lean)
and realizes the proposed costs with the correct terminal condition, it
is Nash after every history (`IsFeedbackNash`).
The deviation bound allows a player to use the entire past and applies to
unbounded action spaces, including those in [4C](PHASES.md#4c-non-zero-sum-lq-games).
In [backup power](Lean4Games/Examples/BackupPower.lean), the
initial open-loop equilibrium fails after an outage, while the feedback
equilibrium prescribes the same maintenance and adds a repair if both users skip it.

In 3D, the controller sees the state before choosing an action. The
disturbance sees that action and the full history. With nonempty action
types, the [controlled predecessor](Lean4Games/Dynamic/Defs.lean)
determines which starts allow [safety through the deadline (`CanStaySafe`)
or safe arrival at a target by then (`CanReachSafely`)](Lean4Games/Dynamic/Reachability.lean).
For finite $S$, at most $|S|$ rounds give its greatest controlled invariant subset.
A memoryless encoder with $k\ge1$ messages suffices exactly when
[the safe regions of $k$ actions cover $S$](Lean4Games/Information/InvariantCover.lean),
and reusing the code [keeps every trajectory in $S$](Lean4Games/Dynamic/Reachability.lean).
In the [integer sign example](Lean4Games/Examples/SignInvariance.lean),
one message fails and two suffice.

### How the Upcoming Tracks Connect

* **2D (Harmonic games)** builds directly on `NormalForm/Potential` and
  Mathlib finite-dimensional inner product spaces, with zero dependence on
  Phases 3–4 — it can proceed anytime after the Architecture Refactor.
* **Phase 4 (LQ & teams)** builds on the verification theorems in
  [3B](PHASES.md#3b-minimax-dynamic-programming) and
  [3C](PHASES.md#3c-feedback-nash-equilibria) (while 4D decentralized teams
  can proceed independently under `Information/Teams/`).
* **Phase 5 (Repeated, stochastic & communication)** reuses finite minimax
  ([1C](PHASES.md#1c-minimax-theorems)) and metric projection
  ([2C](PHASES.md#2c-continuous-games-and-variational-inequalities)), while
  [5E (strategic communication)](PHASES.md#5e-strategic-communication-games)
  links [5D (Blackwell experiments)](PHASES.md#5d-information-theoretic-games)
  directly with [2B (Stackelberg commitment)](PHASES.md#2b-stackelberg-games).
* **Phase 6 (Extensive-form games)** introduces game trees and information sets
  with a clean one-way `toNormalForm` bridge into `NormalForm/`.

### Further Directions

- **Equilibrium dynamics.** Bound the length of a strictly improving best-reply
  path to the unique survivor in a dominance-solvable game. Study order
  independence under strict dominance and give a weak-dominance counterexample.
- **Continuous-time games.** Extend the discrete-time results to trajectories
  in continuous time, Isaacs' condition, and Hamilton–Jacobi–Isaacs verification (`[Isa65]`, `[BO99]`).
- **Channel capacity and jamming.** After comparison of experiments in
  [5D](PHASES.md#5d-information-theoretic-games), develop finite-channel
  relative entropy, information radius, and adversarial channel models (`[PW25]`).
- **Coalitional games.** Optional future `Coalitional/` pillar for TU games,
  the Core, Bondareva–Shapley, and the Shapley value (`[MSZ20]`).

## Claiming an Item

Want to formalize one of the planned theorems above? Open a **Propose or claim a theorem** issue with your target Lean statement and textbook reference from [REFERENCES.md](REFERENCES.md), and see [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow.

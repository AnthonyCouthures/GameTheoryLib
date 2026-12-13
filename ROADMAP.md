# Lean4Games · Library Roadmap

**Lean4Games** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, with emphasis on **dynamic games, control systems,
optimization, and information theory**.

The library complements existing economics-focused Lean formalizations and aligns
with the mathematical tradition of Başar & Olsder (*Dynamic Noncooperative Game
Theory*), Başar & Bernhard (*$H_\infty$-Optimal Control and Related Minimax
Design Problems*), Isaacs (*Differential Games*), Bertsekas (*Dynamic
Programming*), and Polyanskiy & Wu (*Information Theory*).

The [research plan](PHASES.md) covers 18 subphases with mathematical targets,
examples and readings. All three zero-sum subphases are complete,
from [saddle points and values](PHASES.md#1a-saddle-points-and-values)
through [mixed strategies](PHASES.md#1b-mixed-strategies) and
[minimax theorems](PHASES.md#1c-minimax-theorems).
Phase 2 is also complete, covering [potential and congestion games](PHASES.md#2a-potential-and-congestion-games),
[Stackelberg games](PHASES.md#2b-stackelberg-games) and
[continuous games and variational inequalities](PHASES.md#2c-continuous-games-and-variational-inequalities).
Phase 3 is complete, covering [dynamics and information structures](PHASES.md#3a-dynamics-and-information-structures),
[minimax dynamic programming](PHASES.md#3b-minimax-dynamic-programming),
[feedback Nash equilibria](PHASES.md#3c-feedback-nash-equilibria) and
[reachability and invariance](PHASES.md#3d-reachability-and-invariance).
Next is [4A (quadratic games)](PHASES.md#4a-quadratic-games).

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
  `Topology.Sion`, `Convexity.StdSimplex`, `Topology.MetricSpace.Contracting`,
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
  Core/           Strategic, two-player and constrained games, Nash and Stackelberg equilibria, variational inequalities
  ZeroSum/        Saddle points, security values, minimizing leaders, mixed extensions and minimax (Sion / von Neumann)
  Information/    Observations, invariant covers, limited feedback, decentralized teams and decision channels
  Dynamic/        Discrete-time games, feedback, dynamic programming, reachability and invariance, stochastic & LQ games
  Dynamics/       Dominance, improvement paths, potential and congestion games, approachability & no-regret learning
  MathlibExtras/  General math lemmas staged for potential upstreaming to Mathlib
  Examples/       Canonical games, control/info benchmarks and counterexamples
```

## Milestones & Status

Status legend: **Proved** (in `Lean4Games/` with zero `sorry`), **Next** (active target), **Planned**.

### Established foundations · **Proved**

| Module | Contents | Status |
|---|---|---|
| `Lean4Games.Core.StrategicGame` | `StrategicGame`, `Profile`, `deviate`, `IsBestResponse`, `IsNashEquilibrium`, `IsStrictNashEquilibrium` | Proved |
| `Lean4Games.Core.TwoPlayer` | `TwoPlayer`, `TwoPlayerGame`, `ZeroSumGame`, saddle points & Nash equivalence | Proved |
| `Lean4Games.Dynamics.Dominance` | Strict dominance, simultaneous elimination (`Survives`), uniqueness & existence of pure Nash | Proved |
| `Lean4Games.Dynamics.Improvement` | Strict unilateral improvement (`Improves`), equilibrium = no outgoing improvement | Proved |
| `Lean4Games.Examples.MatchingPenniesExit` | Six-outcome dominance-solvable game with an improvement cycle | Proved |

### Five research phases

The numbering below starts with the first research phase. Earlier setup
milestones 0–2.5 form the baseline above. The [subphase checklist](PHASES.md)
tracks the individual results.

| Phase | Main result | Status |
|---|---|---|
| [1. Zero-sum games](PHASES.md#1-zero-sum-games) | Characterize pure saddles and mixed best responses, then prove mixed minimax via Sion | **Proved** · 1A, 1B, 1C |
| [2. Static non-zero-sum games](PHASES.md#2-static-non-zero-sum-games) | Prove convergence in potential games, compare leader commitments and characterize Nash equilibria by variational inequalities | **Proved** · 2A, 2B, 2C |
| [3. Dynamic games](PHASES.md#3-dynamic-games) | Compare observations, verify minimax and feedback Nash policies, then solve safety and reachability problems | **Proved** · 3A, 3B, 3C, 3D |
| [4. Quadratic and decentralized games](PHASES.md#4-quadratic-and-decentralized-games) | Derive Riccati feedback laws, prove an $H_\infty$ gain bound and characterize optimal decisions in convex teams | **Next** · 4A |
| [5. Stochastic and repeated games](PHASES.md#5-stochastic-and-repeated-games) | Prove discounted stochastic game values, approachability, regret guarantees and comparisons of decision channels | Planned |

In 1A, [`Lean4Games.ZeroSum.SaddlePoint`](Lean4Games/ZeroSum/SaddlePoint.lean)
proves interchangeability under a preorder. For finite nonempty actions and
linearly ordered costs, the [two security values coincide exactly when a pure
saddle exists](Lean4Games/ZeroSum/SaddlePoint.lean#L116). In
[`Lean4Games.Examples.MatchingPennies`](Lean4Games/Examples/MatchingPennies.lean),
the lower value is 0 and the upper value is 1, so no pure saddle exists.

In 1B, [`G.mixedExtension`](Lean4Games/ZeroSum/MixedStrategy.lean#L35-L40)
uses the expected cost of independent draws. For [both players](Lean4Games/ZeroSum/MixedStrategy.lean#L77-L97),
a mixture is a best response exactly when all actions in its support are
best responses. In [mixed matching pennies](Lean4Games/Examples/MixedMatchingPennies.lean#L30-L49),
either uniform strategy forces cost $1/2$, so the uniform pair is a saddle.

In 1C, [Sion's theorem gives a saddle](Lean4Games/ZeroSum/Minimax.lean#L36)
for separately continuous convex–concave costs on nonempty compact convex
action sets. For finite nonempty games with real costs, [von Neumann's
theorem gives a mixed saddle](Lean4Games/ZeroSum/Minimax.lean#L107) and
[equal security values](Lean4Games/ZeroSum/Minimax.lean#L136).
[Matching pennies](Lean4Games/Examples/MixedMatchingPennies.lean#L52-L57)
has mixed value $1/2$. In the [quadratic game](Lean4Games/Examples/QuadraticMinimax.lean#L36-L78)
on $[-1,1]^2$ with $\gamma\ge0$, a saddle exists exactly when $\gamma\ge1$,
including the boundary where the maximizing player's cost is affine in $w$.

In 2A, [every maximal strict improvement path](Lean4Games/Dynamics/Potential.lean#L89)
in a finite potential game with linearly ordered payoffs reaches a pure Nash
equilibrium in fewer moves than there are profiles. The proof only needs
[strict increase along improvement edges](Lean4Games/Dynamics/Defs.lean#L50).
[Rosenthal's exact potential](Lean4Games/Dynamics/Congestion.lean#L85) gives
[pure equilibrium existence](Lean4Games/Dynamics/Congestion.lean#L98) for
unweighted congestion games with finite nonempty profile spaces. On
[two parallel roads](Lean4Games/Examples/TwoRoute.lean#L50) the equilibria
split the drivers. In [matching pennies with an exit](Lean4Games/Examples/MatchingPenniesExit.lean#L105-L133),
a unique equilibrium coexists with a cycle that rules out every such potential.

In 2B, [pure Stackelberg equilibria exist](Lean4Games/Core/Stackelberg.lean#L98)
for finite nonempty actions and linearly ordered payoffs under both
[optimistic and pessimistic tie-breaking](Lean4Games/Core/Defs.lean#L64-L77).
The [leader earns at least the pure Nash payoff](Lean4Games/Core/Stackelberg.lean#L145)
when the follower's best reply to the Nash row is unique. In a zero-sum
game the [minimizing leader pays the upper security value](Lean4Games/ZeroSum/Stackelberg.lean#L39-L63).
The investment games show a [strict gain from commitment](Lean4Games/Examples/Stackelberg.lean#L53)
and [distinct values under the two tie rules](Lean4Games/Examples/Stackelberg.lean#L92-L102).

In 2C, finitely many players choose actions from convex sets. Each payoff
is differentiable and concave in the player's own action. For any positive
weights on the [negative payoff gradients](Lean4Games/Core/VariationalInequality.lean#L72),
[Nash equilibrium is equivalent to a variational inequality](Lean4Games/Core/VariationalInequality.lean#L84).
[Strict monotonicity gives at most one equilibrium](Lean4Games/Core/VariationalInequality.lean#L110).
On nonempty closed action sets, strong monotonicity and a Lipschitz bound
give [existence and uniqueness](Lean4Games/Core/VariationalInequality.lean#L124)
via a [contracting projected step](Lean4Games/MathlibExtras/VariationalInequality.lean#L105).
The [projection characterization and nonexpansiveness](Lean4Games/MathlibExtras/MetricProjection.lean#L36-L75)
work on nonempty complete convex sets in real inner product spaces and are available
for [5B](PHASES.md#5b-approachability). In the
[coupled quadratic game](Lean4Games/Examples/CoupledQuadratic.lean#L30),
the first player reaches the upper endpoint at the
[unique equilibrium $(1,1/2)$](Lean4Games/Examples/CoupledQuadratic.lean#L113).

In 3A, a [finite-horizon game](Lean4Games/Dynamic/Defs.lean#L29)
records past states and joint actions. When a finer signal determines a
coarser one, [composing the policy with the decoder](Lean4Games/Information/Observation.lean#L68)
preserves [every trajectory](Lean4Games/Dynamic/Guarantees.lean#L55) and
[every worst-case cost bound](Lean4Games/Dynamic/Guarantees.lean#L84).
For finite nonempty policy spaces, the [upper value cannot increase](Lean4Games/Dynamic/Guarantees.lean#L116).
In [sign cancellation](Lean4Games/Examples/SignCancellation.lean#L28)
it drops from [1 for open-loop plans](Lean4Games/Examples/SignCancellation.lean#L64)
to [0 for state feedback](Lean4Games/Examples/SignCancellation.lean#L83).
The [adversary observation](Lean4Games/Dynamic/Guarantees.lean#L23-L33)
distinguishes simultaneous moves from controller-first play.

In 3B, the [minimax recursion](Lean4Games/Dynamic/Minimax.lean#L138-L154)
uses 1A's upper value at each state. For finite nonempty actions, linearly
ordered costs and monotone addition, [one state policy](Lean4Games/Dynamic/Minimax.lean#L191)
secures the value after every history. A [disturbance observing the control](Lean4Games/Dynamic/Minimax.lean#L206)
forces the matching lower bound. This [characterizes achievable bounds](Lean4Games/Dynamic/Minimax.lean#L228)
even for infinitely many states. With simultaneous moves, [stage saddles
give a feedback saddle](Lean4Games/Dynamic/Minimax.lean#L109) on arbitrary
action spaces. In [one-stage matching pennies](Lean4Games/Examples/Minimax.lean#L33-L58),
the value is 1 when the controller moves first and 0 when it moves second.

In 3C, the [cost to go from any history](Lean4Games/Dynamic/Defs.lean#L122-L142)
records each player's remaining cost. Players move simultaneously. If a
state-feedback profile is Nash in each [stage game](Lean4Games/Dynamic/FeedbackNash.lean#L64)
and realizes the proposed costs with the correct terminal condition, it
is [Nash after every history](Lean4Games/Dynamic/FeedbackNash.lean#L112).
The [deviation bound](Lean4Games/Dynamic/FeedbackNash.lean#L92) allows a
player to use the entire past. It applies to unbounded action spaces,
including those in [4C](PHASES.md#4c-non-zero-sum-lq-games).
In [backup power](Lean4Games/Examples/BackupPower.lean#L29), the
[initial open-loop equilibrium](Lean4Games/Examples/BackupPower.lean#L47)
[fails after an outage](Lean4Games/Examples/BackupPower.lean#L70).
The [feedback equilibrium](Lean4Games/Examples/BackupPower.lean#L103)
prescribes the same maintenance and adds a repair if both users skip it.

In 3D, the controller sees the state before choosing an action. The
disturbance sees that action and the full history. With nonempty action
types, the [controlled predecessor](Lean4Games/Dynamic/Defs.lean#L182)
determines which starts allow [safety through the deadline](Lean4Games/Dynamic/Reachability.lean#L208)
or [safe arrival at a target by then](Lean4Games/Dynamic/Reachability.lean#L195).
For finite $S$, [at most $|S|$ rounds](Lean4Games/Dynamic/Reachability.lean#L78)
give its [greatest controlled invariant subset](Lean4Games/Dynamic/Reachability.lean#L97).
A memoryless encoder with $k\ge1$ messages suffices exactly when
[the safe regions of $k$ actions cover $S$](Lean4Games/Information/InvariantCover.lean#L46).
In the [integer sign example](Lean4Games/Examples/SignInvariance.lean#L23-L30),
[one message fails](Lean4Games/Examples/SignInvariance.lean#L47) and
[two suffice](Lean4Games/Examples/SignInvariance.lean#L74).

The control results in Phase 4 build on the verification theorems in
[3B](PHASES.md#3b-minimax-dynamic-programming) and
[3C](PHASES.md#3c-feedback-nash-equilibria). The finite matrix game theorem in
[1C](PHASES.md#1c-minimax-theorems) also supports discounted stochastic games
and approachability. Information enters through the observations available to
players, the communication needed for safety and the coordination of teams.

The provisional release goals follow subject coverage. The `v0.1.0` preview
targets minimax and the safety cover in [3D](PHASES.md#3d-reachability-and-invariance).
The `v0.2.0` milestone targets discrete-time dynamic programming and feedback.

### Further directions

- **Equilibrium dynamics.** Bound the length of a strictly improving best-reply
  path to the unique survivor in a dominance-solvable game. Study order
  independence under strict dominance and give a weak-dominance counterexample.
- **Continuous-time games.** Extend the discrete-time results to trajectories
  in continuous time, Isaacs' condition and Hamilton–Jacobi–Isaacs verification.
- **Channel capacity and jamming.** After the comparison of experiments in
  [5D](PHASES.md#5d-information-theoretic-games), develop finite-channel
  relative entropy, information radius and explicit adversarial channel models.

## Claiming an Item

Want to formalize one of the planned theorems above? Open a **Propose or claim a theorem** issue with your target Lean statement and textbook reference, and see [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow.

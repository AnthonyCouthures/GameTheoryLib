# GameTheoryLib · Library Roadmap

**GameTheoryLib** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, oriented around **representation-first pillars** with
emphasis on **normal-form theory, dynamic & control games, optimization,
information structures, and strategic communication**.

The library complements existing economics-focused Lean formalizations and is
anchored on two complementary textbook spines — Başar & Olsder
(*Dynamic Noncooperative Game Theory*, `[BO99]`) and Maschler, Solan & Zamir
(*Game Theory*, `[MSZ20]`) — together with focused satellite references
registered in [REFERENCES.md](REFERENCES.md). See
[ARCHITECTURE.md](ARCHITECTURE.md) for the target representation-first pillar
layout and canonical conventions.

The [research plan](PHASES.md) tracks the individual subphase checklists and
the completed [Architecture Refactor](plans/REFACTOR.md) milestone. Current
phase status is summarized in [Milestones & Status](#milestones--status) below.

## Design Principles

- **Representation-first pillars:** Top-level directories represent distinct
  mathematical game representations or orthogonal structural layers
  (`NormalForm/`, `Dynamic/`, `ExtensiveForm/`, `Information/`, `Repeated/`,
  `MeanField/`, `Coalitional/`, and `Population/`). Each representation owns its own
  zero-sum theory (`NormalForm/ZeroSum/`, `Dynamic/Minimax` and
  `ExtensiveForm/ZeroSum/`). The tree pillar imports the state-space and
  strategic pillars. All bridges follow the [acyclic graph](ARCHITECTURE.md).
- **Anchor-theorem driven:** New abstractions and subdirectories are created
  only when landing proved code for concrete landmark theorems, never as empty
  speculative stubs.
- **Finite and continuous actions:** Core definitions avoid baking in finiteness
  so the same framework supports discrete decision games, probability simplices,
  and continuous control spaces ($\mathbb{R}^n$).
- **Zero `sorry`, standard axioms only:** Every merged library module builds
  with `-EhasSorry` and passes the whole-package axiom sweep in
  [Audit.lean](Audit.lean). Planned theorems live here and in
  [PHASES.md](PHASES.md), never as `sorry` stubs in `GameTheoryLib/`.
- **Reuse Mathlib first:** Build on Mathlib's `Order.SaddlePoint`,
  `Topology.Sion`, `Convexity.StdSimplex`, `Topology.MetricSpace.Contracting`,
  `InformationTheory.KullbackLeibler`, and `Probability.Kernel` rather than
  duplicating general math.
- **Counterexamples alongside theorems:** Pair major results with worked games
  that show why hypotheses (move order, information availability, strict vs.
  weak dominance, payoff order) are necessary.
- **Examples outside the root import:** `import GameTheoryLib` brings in reusable
  theory only; worked benchmarks live under `GameTheoryLib/Examples/`.

## Module Architecture

Full conventions and planned files live in [ARCHITECTURE.md](ARCHITECTURE.md):

```text
GameTheoryLib/
  MathlibExtras/  General math lemmas with zero game semantics (staged for Mathlib)
  NormalForm/     Strategic, two-player, mixed & constrained games; dominance, improvement,
                  potential, congestion, smooth games, Stackelberg, concave VIs; ZeroSum/ & Decomposition/
  Dynamic/        Discrete-time state-space games, causal observations, invariance & covers, guarantees,
                  minimax DP, feedback Nash, reachability, coupled LQ Riccati equations & H∞ control
  Information/    Static teams, Radner optimality, Blackwell experiments, Bayesian persuasion and cheap talk
  Repeated/       Discounted repeated games, public and private monitoring, stochastic games & folk
                  theorems, approachability, incomplete information, no-regret and regularized learning
  ExtensiveForm/  Finite trees, chance, information sets, terminal laws, normal-form reduction,
                  behavioral strategies, perfect recall, Kuhn's theorem, backward induction,
                  subgame perfection, pure saddle values and the feedback Nash bridge
  MeanField/      Discrete-time mean field games, population flows and equilibria
  Coalitional/    Games with transferable utility, imputations, the core and the Shapley value
  Population/     Games in large populations, evolutionary stability and the replicator dynamics
  Examples/       Canonical games, control/info benchmarks, and counterexamples
```

## Milestones & Status

Status legend: **Proved** / **Done** (in `GameTheoryLib/` with zero `sorry`), **Next** (active target), **Planned**.

### Established foundations · **Proved**

| Module | Contents | Status |
|---|---|---|
| [`GameTheoryLib.NormalForm.Basic`](GameTheoryLib/NormalForm/Basic.lean) | `StrategicGame`, `Profile`, `deviate`, `IsBestResponse`, `IsNashEquilibrium`, `IsStrictNashEquilibrium` | Proved |
| [`GameTheoryLib.NormalForm.TwoPlayer`](GameTheoryLib/NormalForm/TwoPlayer.lean) | `TwoPlayer`, `TwoPlayerGame`, `ZeroSumGame`, saddle points & Nash equivalence | Proved |
| [`GameTheoryLib.NormalForm.Dominance`](GameTheoryLib/NormalForm/Dominance.lean) | Strict dominance, simultaneous elimination (`Survives`), uniqueness & existence of pure Nash | Proved |
| [`GameTheoryLib.NormalForm.Improvement`](GameTheoryLib/NormalForm/Improvement.lean) | Strict unilateral improvement (`Improves`), maximal paths & equilibrium = no outgoing improvement | Proved |
| [`GameTheoryLib.Examples.NormalForm.MatchingPenniesExit`](GameTheoryLib/Examples/NormalForm/MatchingPenniesExit.lean) | Six-outcome dominance-solvable game with an improvement cycle | Proved |

### Research phases & refactor milestone

The [subphase checklist](PHASES.md) tracks individual theorem targets, examples,
and references.

| Milestone / Phase | Main result | Status |
|---|---|---|
| **[Architecture Refactor & Rename](plans/REFACTOR.md)** | Rename `Lean4Games` → `GameTheoryLib`, migrate Phases 0–3 to representation-first pillars (`NormalForm/` + `NormalForm/ZeroSum/`, `Dynamic/{Observation,Invariance,InvariantCover}`), add directory umbrellas, and update checks/docs/blueprint | **Done** |
| [1. Zero-sum normal-form games](PHASES.md#1-zero-sum-games) | Characterize pure saddles and mixed best responses, then prove mixed minimax via Sion | **Proved** · 1A, 1B, 1C |
| [2. Non-zero-sum normal-form games](PHASES.md#2-static-non-zero-sum-games) | Potential/congestion convergence, Stackelberg commitment, concave VIs, harmonic Hodge decomposition (`[CMOP11]`), recognizing, building and maximizing potentials, the price of anarchy, existence of Nash equilibria, continuous games, and monotone best responses | **Proved** · 2A–2K |
| [3. Dynamic games & information](PHASES.md#3-dynamic-games) | Compare observations, verify minimax DP and feedback Nash policies, and characterize safety/reachability & invariance codes | **Proved** · 3A, 3B, 3C, 3D |
| [4. Quadratic (LQ) & decentralized games](PHASES.md#4-quadratic-and-decentralized-games) | Quadratic saddles (4A), Riccati feedback laws & $H_\infty$ bounds (4B), non-zero-sum LQ feedback Nash (4C), and Radner team optimality (4D) | **Proved** · 4A–4D |
| [5. Repeated, stochastic & communication games](PHASES.md#5-stochastic-and-repeated-games) | Discounted stochastic values, Markov potential games, Blackwell approachability, repeated games with one informed player, no-regret bounds, Blackwell experiments, strategic communication and regularized learning | **Proved** · 5A–5H |
| [6. Extensive-form games](PHASES.md#6-extensive-form-games) | Strategic reduction, Kuhn's theorem, backward induction, subgame perfection, pure saddle values, the feedback Nash bridge and board games | **Proved** · 6A–6D |
| [7. Mean field games](PHASES.md#7-mean-field-games) | [Model](GameTheoryLib/MeanField/Basic.lean) of a large population, flows and equilibria, with a [two-site example](GameTheoryLib/Examples/MeanField/TwoSites.lean), [equilibrium as a variational inequality](GameTheoryLib/MeanField/Variational.lean), [uniqueness and existence](GameTheoryLib/MeanField/Monotone.lean) for monotone payoffs, [potential games](GameTheoryLib/MeanField/Potential.lean), [ε-Nash bounds](GameTheoryLib/MeanField/FinitePopulation.lean) for finitely many players, [computed policies](GameTheoryLib/MeanField/BestReplyAveraging.lean), a [bridge to population games](GameTheoryLib/MeanField/Population.lean) for one decision time, and [existence](GameTheoryLib/MeanField/Existence.lean) for continuous payoffs and transitions | **Proved** · 7A–7G |
| [8. Coalitional games](PHASES.md#8-coalitional-games) | [Model](GameTheoryLib/Coalitional/Defs.lean), [imputations and a convex, compact core](GameTheoryLib/Coalitional/Core.lean), [domination](GameTheoryLib/Coalitional/Domination.lean), with an [empty core](GameTheoryLib/Examples/Coalitional/Majority.lean), and the [Shapley value](GameTheoryLib/Coalitional/ShapleyAxioms.lean), which can lie [outside the core](GameTheoryLib/Examples/Coalitional/Glove.lean) and [characterizes exact potential games](GameTheoryLib/Coalitional/PotentialGames.lean), [convex games](GameTheoryLib/Coalitional/Convex.lean), and the [Bondareva–Shapley theorem](GameTheoryLib/Coalitional/Balanced.lean) | **Proved** · 8A–8E |
| [9. Population games](PHASES.md#9-population-games) | [Model](GameTheoryLib/Population/Defs.lean), [existence of equilibria](GameTheoryLib/Population/Equilibrium.lean), [evolutionary stability](GameTheoryLib/Population/Stability.lean), the [replicator dynamics](GameTheoryLib/Population/Replicator.lean) with [global solutions](GameTheoryLib/Population/Existence.lean) and [convergence to stable states](GameTheoryLib/Population/Convergence.lean), and [logit equilibria](GameTheoryLib/Population/Logit.lean) | **Proved** · 9A–9C |
| [10. Discounted repeated games](PHASES.md#10-discounted-repeated-games) | [One-shot deviations](GameTheoryLib/Repeated/Discounted/OneShot.lean), [Nash reversion](GameTheoryLib/Repeated/Discounted/NashReversion.lean), [optimal penal codes](GameTheoryLib/Repeated/Discounted/PenalCodes.lean), [pure](GameTheoryLib/Repeated/Discounted/PureFolk.lean) and [mixed-minmax folk theorems](GameTheoryLib/Repeated/Discounted/MixedFolk.lean), [public monitoring and self-generation](GameTheoryLib/Repeated/PublicMonitoring.lean), [public monitoring folk theorem](GameTheoryLib/Repeated/PublicMonitoring/FolkTheorem.lean), [belief-free equilibria and strong self-generation](GameTheoryLib/Repeated/PrivateMonitoring.lean), [stochastic-game folk theorems](GameTheoryLib/Repeated/StochasticFolk.lean) | **Proved** · 10A, 10B1, 10B2, 10C, 10D, 10E1, 10E2 |

---

### Summary of Proved Results

In 1A, [`GameTheoryLib.NormalForm.ZeroSum.SaddlePoint`](GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean)
proves interchangeability under a preorder. For finite nonempty actions and
linearly ordered costs, the [two security values coincide exactly when a pure
saddle exists](GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean). In
[`GameTheoryLib.Examples.NormalForm.MatchingPennies`](GameTheoryLib/Examples/NormalForm/MatchingPennies.lean),
the lower value is 0 and the upper value is 1, so no pure saddle exists.

In 1B, [`MixedStrategy`](GameTheoryLib/NormalForm/MixedStrategy.lean) models finitely
supported probability distributions and [`G.mixedExtension`](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean)
uses the expected cost of independent draws. For [both players](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean),
a mixture is a best response exactly when all actions in its support are
best responses. In [mixed matching pennies](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean),
either uniform strategy forces cost $1/2$, so the uniform pair is a saddle.

In 1C, [Sion's theorem gives a saddle](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean)
for separately continuous convex–concave costs on nonempty compact convex
action sets. For finite nonempty games with real costs, [von Neumann's
theorem gives a mixed saddle](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean) and
equal security values.
[Matching pennies](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean)
has mixed value $1/2$. In the [quadratic game](GameTheoryLib/Examples/NormalForm/QuadraticMinimax.lean)
on $[-1,1]^2$ with $\gamma\ge0$, a saddle exists exactly when $\gamma\ge1$,
including the boundary where the maximizing player's cost is affine in $w$.

In 2A, [every maximal strict improvement path](GameTheoryLib/NormalForm/Potential/Basic.lean)
in a finite potential game with linearly ordered payoffs reaches a pure Nash
equilibrium in fewer moves than there are profiles. The proof only needs
[strict increase along improvement edges](GameTheoryLib/NormalForm/Potential/Basic.lean).
[Rosenthal's exact potential](GameTheoryLib/NormalForm/Potential/Congestion.lean) gives
pure equilibrium existence for unweighted congestion games with finite nonempty
profile spaces (without requiring a finite resource type). On
[two parallel roads](GameTheoryLib/Examples/NormalForm/TwoRoute.lean) the equilibria
split the drivers. In [matching pennies with an exit](GameTheoryLib/Examples/NormalForm/MatchingPenniesExit.lean),
a unique equilibrium coexists with a cycle that rules out every such potential.

In 2E, a game has an exact potential
[exactly when payoff changes cancel around every four-move cycle](GameTheoryLib/NormalForm/Potential/Exact.lean),
even with infinitely many players. With finitely many players, that potential is
unique up to a constant.
Every [symmetric two-by-two game](GameTheoryLib/Examples/NormalForm/PotentialPrisonersDilemma.lean)
passes this test and matching pennies fails it. An exact potential is also the same as
[a common payoff plus dummy terms](GameTheoryLib/NormalForm/Potential/Constructions.lean),
and symmetric pairwise interactions give one, as in the
[max-cut game](GameTheoryLib/Examples/NormalForm/MaxCut.lean).
A [weighted potential](GameTheoryLib/NormalForm/Potential/Weighted.lean) allows each
player their own payoff scale.

In 2F, a game has an ordinal potential with values in some linear order
[exactly when it has no weak improvement cycle](GameTheoryLib/NormalForm/Potential/Ordinal.lean).
For countably many profiles the potential can be real-valued. [Two small games](GameTheoryLib/Examples/NormalForm/PotentialClasses.lean)
separate exact, ordinal, and generalized ordinal potentials.
Finite games with a [pseudo-potential](GameTheoryLib/NormalForm/Potential/BestResponse.lean)
have a pure equilibrium. Best-response play stops when there is a best-response
potential. In a [two-by-three game](GameTheoryLib/Examples/NormalForm/PseudoPotentialCycle.lean)
with a pseudo-potential it can cycle.

In 2B, [pure Stackelberg equilibria exist](GameTheoryLib/NormalForm/Stackelberg.lean)
for finite nonempty actions and linearly ordered payoffs under both
optimistic and pessimistic tie-breaking.
The leader earns at least the pure Nash payoff
when the follower's best reply to the Nash row is unique. In a zero-sum
game the [minimizing leader pays the upper security value](GameTheoryLib/NormalForm/ZeroSum/Stackelberg.lean).
The [investment games](GameTheoryLib/Examples/NormalForm/Stackelberg.lean) show a strict gain
from commitment and distinct values under the two tie rules.

In 2C, finitely many players choose actions from convex sets in a
[constrained game](GameTheoryLib/NormalForm/Constrained.lean). Each payoff
is differentiable and concave in the player's own action. For any positive
weights on the [negative payoff gradients](GameTheoryLib/NormalForm/ConcaveVI.lean),
Nash equilibrium is equivalent to a variational inequality.
Strict monotonicity gives at most one equilibrium.
On nonempty closed action sets, strong monotonicity ($m>0$) and a Lipschitz bound
give existence and uniqueness
via a [contracting projected step](GameTheoryLib/MathlibExtras/VariationalInequality.lean).
The [projection characterization and nonexpansiveness](GameTheoryLib/MathlibExtras/MetricProjection.lean)
work on nonempty complete convex sets in real inner product spaces, and
[5B](PHASES.md#5b-approachability) uses them. In the
[coupled quadratic game](GameTheoryLib/Examples/NormalForm/CoupledQuadratic.lean),
the first player reaches the upper endpoint at the unique equilibrium $(1,1/2)$.
On compact sets, a continuous [monotone field](GameTheoryLib/MathlibExtras/MonotoneVI.lean)
is enough for existence. The [cyclic crowding example](GameTheoryLib/Examples/NormalForm/CyclicCrowding.lean)
is monotone but not strictly, and has no potential.

In 2G, a pure equilibrium exists on compact action spaces when a
potential is upper semicontinuous. For a
[concave differentiable potential](GameTheoryLib/NormalForm/Potential/Concave.lean),
equilibria are exactly its maximizers, so strict concavity leaves at most one.
[Cournot competition](GameTheoryLib/Examples/NormalForm/Cournot.lean) with linear demand is
the worked example. A [potential with a kink](GameTheoryLib/Examples/NormalForm/ConcavePotentialTies.lean)
is strictly concave and still has many equilibria. Games with smooth payoffs on open
convex sets have an exact potential
[exactly when their cross-derivatives agree](GameTheoryLib/NormalForm/Potential/CrossDerivative.lean).
If an exact potential is bounded above,
[all $`\varepsilon`$-improvements stop at an $`\varepsilon`$-equilibrium](GameTheoryLib/NormalForm/Potential/Approximate.lean).
Bounded payoffs with an [ordinal potential](GameTheoryLib/Examples/NormalForm/UnboundedPotential.lean)
do not suffice.

In 2H, a [smooth game](GameTheoryLib/NormalForm/Smoothness.lean) bounds the cost of
every pure, mixed or coarse correlated equilibrium by a constant times the optimum. The
same constant covers [repeated play](GameTheoryLib/Repeated/NoRegret/PriceOfAnarchy.lean) up to
the regrets of 5C. For [congestion games with nonnegative affine costs](GameTheoryLib/NormalForm/Potential/AffineCongestion.lean)
the constant is $5/2$, and the best equilibrium costs at most $8/5$ times the optimum. A
[game with three players](GameTheoryLib/Examples/NormalForm/CyclicCongestion.lean) attains $5/2$.

In 2I, every finite game has a [Nash equilibrium in mixed strategies](GameTheoryLib/NormalForm/Existence.lean).
Games with finitely many players also have a Nash equilibrium if their action sets are nonempty, compact and
convex in finite dimension, and payoffs are continuous and concave in the own action. The proof goes through [Brouwer's fixed-point theorem](GameTheoryLib/MathlibExtras/Brouwer.lean).
If two players [choose the largest number](GameTheoryLib/Examples/NormalForm/LargestNumber.lean), there is
no equilibrium in mixed strategies with finite support.

In 2J, every game with compact metrizable action spaces and continuous payoffs has a
[Nash equilibrium in mixed strategies](GameTheoryLib/NormalForm/ContinuousGames.lean), where mixed strategies
are probability measures. The proof uses Ky Fan's inequality in infinite dimension. This inequality also gives
the fixed-point theorems of [Kakutani–Fan–Glicksberg and Schauder–Tychonoff](GameTheoryLib/MathlibExtras/KakutaniFan.lean).
[Berge's maximum theorem](GameTheoryLib/MathlibExtras/Berge.lean) shows how best responses depend on parameters.

In 2K, monotone best responses replace concavity. A [supermodular game](GameTheoryLib/NormalForm/Supermodular.lean)
has a greatest and a least pure equilibrium. If best responses are monotone and scale by less than their argument,
there is [at most one equilibrium](GameTheoryLib/NormalForm/StandardBestResponse.lean), and best-response play
converges to it. Both apply to wireless networks, where users choose their
[transmit powers](GameTheoryLib/Examples/NormalForm/PowerControl.lean) or
[split a power budget](GameTheoryLib/Examples/NormalForm/PowerAllocation.lean) over channels.

In 2D, [`PayoffSpace`](GameTheoryLib/NormalForm/Decomposition/PayoffSpace.lean)
and [`FlowGraph`](GameTheoryLib/NormalForm/Decomposition/FlowGraph.lean) equip
fixed-action finite games and skew-symmetric unilateral-deviation flows with
Hilbert-space inner products, proving adjointness between coboundary $\delta_0$
and divergence $`\delta_0^*`$. In
[`Subspaces`](GameTheoryLib/NormalForm/Decomposition/Subspaces.lean), own-action
averaging realizes the orthogonal projection onto non-strategic games
$\mathcal{N} = \ker D$, $D$ is an inner-product isometry on $\mathcal{N}^\perp$,
and normalized harmonic games satisfy $\sum_i |A_i| u_i(a) = 0$ at every profile.
Phase C1a aligns these inner products with `[CMOP11]` (8) and (44).
The [pseudoinverse](GameTheoryLib/MathlibExtras/Pseudoinverse.lean) and
[Helmholtz decomposition](GameTheoryLib/MathlibExtras/Helmholtz.lean) specialize
to the [game graph](GameTheoryLib/NormalForm/Decomposition/Helmholtz.lean),
where $`D^\dagger=D^*`$ and $\delta_1 D=0$.
In [`Harmonic`](GameTheoryLib/NormalForm/Decomposition/Harmonic.lean),
extending [`NormalForm/MixedStrategy`](GameTheoryLib/NormalForm/MixedStrategy.lean)
to general $N$-player mixed extensions, every finite harmonic game with nonempty
action sets admits the uniform profile as a mixed Nash equilibrium. In
[`Hodge`](GameTheoryLib/NormalForm/Decomposition/Hodge.lean), every finite game
decomposes uniquely and orthogonally as
$u = u_{\mathrm{pot}} + u_{\mathrm{harm}} + u_{\mathrm{nonstrat}}$
(`existsUnique_hodgeDecomposition`, `isInternal_hodgeSubspace`), preserving both
pure and mixed Nash equilibria under its strategic projection.
[`Examples/NormalForm/HodgeDecomposition`](GameTheoryLib/Examples/NormalForm/HodgeDecomposition.lean)
decomposes payoff-form matching pennies ($u_{\mathrm{pot}}=0$), two-route
congestion ($u_{\mathrm{harm}}=0$), and a composite $2\times 2$ benchmark with
all three components nonzero.

Phase C1b gives [explicit Hodge components](GameTheoryLib/NormalForm/Decomposition/Operators.lean)
from the scalar Laplacian and the [dimensions of all five game subspaces](GameTheoryLib/NormalForm/Decomposition/Dimensions.lean).
For $n$ profiles and $m$ players with nonempty action sets, the normalized
potential games have dimension $n-1$, and the full harmonic space has
dimension $(m-1)n+1$. The [square bimatrix formulas](GameTheoryLib/NormalForm/Decomposition/Bimatrix.lean)
apply after own-action centering. The [generalized rock-paper-scissors example](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
computes all three components for arbitrary real stakes.

Phase C2 adds [correlated equilibrium](GameTheoryLib/NormalForm/Correlated.lean)
and proves that every pure or mixed Nash equilibrium of a harmonic game
makes each player indifferent across all actions. With two active players,
the games with a pure equilibrium form a closed, nowhere dense,
[Haar-null set](GameTheoryLib/NormalForm/Decomposition/HarmonicCE.lean).
For two players with $m\ge n\ge 1$ actions,
[almost every harmonic game](GameTheoryLib/NormalForm/Decomposition/GenericRank.lean)
has a correlated equilibrium set of affine dimension $m-n$ consisting of
independent mixed equilibria. For larger games, a
[size bound](plans/CMOP11-C2.md) guarantees a correlated equilibrium
with uniform marginals that independent play cannot produce.

Phase C3 computes the [zero-sum and identical-interest intersections](GameTheoryLib/NormalForm/Decomposition/ZeroSum.lean)
with the potential and harmonic spaces. The unique
[nearest potential game](GameTheoryLib/NormalForm/Decomposition/NearPotential.lean)
discards the harmonic component. Between any two games at weighted distance
$\alpha$, a pure or mixed $\varepsilon$-equilibrium transfers with tolerance
$\varepsilon+2\alpha/\sqrt{h_i}$ for player $i$ with $h_i$ actions.
The [Table 6 example](GameTheoryLib/Examples/NormalForm/CMOP11.lean) shows
why averaging both players' payoffs can miss the nearest potential game.
On a finite nonempty profile space, [a nonstrategic shift](GameTheoryLib/NormalForm/Decomposition/Efficiency.lean)
can make the pure Nash and Pareto sets coincide exactly when a pure
equilibrium exists.

Phase C4 completes the [journal map](GameTheoryLib/Papers/Candogan2011.lean).
The [road-sharing cube](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
exhibits a curl-free flow with both gradient and harmonic components.
The same module verifies the four improving edges and two pure equilibria
of Battle of the Sexes. The [papers page](https://gametheorylib.org/papers.html#CMOP11)
separates the published numbering from the Pareto companion and links the
[edition checks](plans/CMOP11-errata.md).

In 3A, a [finite-horizon game](GameTheoryLib/Dynamic/Defs.lean)
records past states and joint actions. When a finer signal determines a
coarser one, [composing the policy with the decoder](GameTheoryLib/Dynamic/Observation.lean)
preserves [every trajectory and every worst-case cost bound](GameTheoryLib/Dynamic/Guarantees.lean).
For finite nonempty policy spaces, the upper value cannot increase.
In [sign cancellation](GameTheoryLib/Examples/Dynamic/SignCancellation.lean)
it drops from 1 for open-loop plans to 0 for state feedback.
The [adversary observation](GameTheoryLib/Dynamic/Guarantees.lean)
distinguishes simultaneous moves from controller-first play.

In 3B, the [minimax recursion](GameTheoryLib/Dynamic/Minimax.lean)
uses 1A's upper value at each state. For finite nonempty actions, linearly
ordered costs and monotone addition, one state policy
secures the value after every history, and a disturbance observing the control
forces the matching lower bound, characterizing achievable bounds
even for infinitely many states. With simultaneous moves, stage saddles
give a feedback saddle (`IsFeedbackSaddle`) against history-dependent deviations
from every history on arbitrary action spaces. In [one-stage matching pennies](GameTheoryLib/Examples/Dynamic/Minimax.lean),
the value is 1 when the controller moves first and 0 when it moves second.

In 3C, the [cost to go from any history](GameTheoryLib/Dynamic/Defs.lean)
records each player's remaining cost. Players move simultaneously. If a
state-feedback profile is Nash in each [stage game](GameTheoryLib/Dynamic/FeedbackNash.lean)
and realizes the proposed costs with the correct terminal condition, it
is Nash after every history (`IsFeedbackNash`).
The deviation bound allows a player to use the entire past and applies to
unbounded action spaces, including those in [4C](PHASES.md#4c-non-zero-sum-lq-games).
In [backup power](GameTheoryLib/Examples/Dynamic/BackupPower.lean), the
initial open-loop equilibrium fails after an outage, while the feedback
equilibrium prescribes the same maintenance and adds a repair if both users skip it.

In 3D, the controller sees the state before choosing an action. The
disturbance sees that action and the full history. With nonempty action
types, the [controlled predecessor](GameTheoryLib/Dynamic/Invariance.lean)
determines which starts allow [safety through the deadline (`CanStaySafe`)
or safe arrival at a target by then (`CanReachSafely`)](GameTheoryLib/Dynamic/Reachability.lean).
For finite $S$, at most $|S|$ rounds give its greatest controlled invariant subset.
A memoryless encoder with $k\ge1$ messages suffices exactly when
the safe regions of $k$ actions [cover](GameTheoryLib/Dynamic/InvariantCover.lean) $S$,
and reusing the code [keeps every trajectory](GameTheoryLib/Dynamic/Reachability.lean) in $S$.
In the [integer sign example](GameTheoryLib/Examples/Dynamic/SignInvariance.lean),
one message fails and two suffice.

In 4A, [`MathlibExtras/SchurComplement`](GameTheoryLib/MathlibExtras/SchurComplement.lean)
and [`MathlibExtras/QuadraticOptimization`](GameTheoryLib/MathlibExtras/QuadraticOptimization.lean)
provide `IsUnit`-based Schur-complement block inverses, positive definiteness of
saddle-block Schur complements, symmetric-matrix extensionality via polarization,
and completing-the-square global minimization/maximization characterizations on
`m → ℝ`. In [`NormalForm/ZeroSum/Quadratic`](GameTheoryLib/NormalForm/ZeroSum/Quadratic.lean),
`QuadraticGame` characterizes pure saddles by linear stationarity for positive
semidefinite curvatures (`isSaddlePoint_iff_stationarity`) and proves block
invertibility, unique saddle existence (`existsUnique_isSaddlePoint`),
Schur-complement elimination formulas, and closed-form saddle values when
$R, S \succ 0$; in [`NormalForm/ZeroSum/StateQuadratic`](GameTheoryLib/NormalForm/ZeroSum/StateQuadratic.lean),
`StateQuadraticGame` packages linear state-feedback gains
(`isSaddlePoint_gains`), the symmetric quadratic value form
(`cost_gains_eq_toQuadraticForm'`, `isSymm_valueMatrix`), and positive
semidefiniteness preservation (`posSemidef_valueMatrix_of_nonneg_zero`) for
4B's Riccati recursion. In
[`Examples/NormalForm/QuadraticSaddle`](GameTheoryLib/Examples/NormalForm/QuadraticSaddle.lean),
the unconstrained scalar game $(x+u+w)^2 + \rho u^2 - \gamma^2 w^2$ ($\rho > 0$)
admits a saddle iff $1 \le \gamma^2$, with a unique closed-form saddle for
$\gamma^2 > 1$, the unique affine-boundary saddle $(-x, \rho x)$ at
$\gamma^2 = 1$, and unbounded rows for $\gamma^2 < 1$.

In 4B, [`ZeroSumLQGame`](GameTheoryLib/Dynamic/LQ/ZeroSum/Defs.lean) specializes
3B to linear dynamics with time-varying quadratic weights. The
[Riccati proof](GameTheoryLib/Dynamic/LQ/ZeroSum/Riccati.lean) assumes nonnegative
state weights, positive definite control weights and strict disturbance
concavity at every step. It derives invertibility of $\Lambda_t$,
positive semidefinite value matrices and explicit linear feedback gains.
[Verification](GameTheoryLib/Dynamic/LQ/ZeroSum/Verification.lean) proves a saddle
after every history and bounds output plus terminal energy by
$`\gamma^2\sum_t\|w_t\|^2+x_0^\top P_0x_0`$. The strict concavity
[holds](GameTheoryLib/Dynamic/LQ/ZeroSum/Existence.lean) for all large $\gamma$. The
[two-stage scalar example](GameTheoryLib/Examples/Dynamic/ScalarLQ.lean) has
sharp gain $\sqrt{1+\sqrt{2}/2}$ including terminal energy. The boundary
saddle survives zero first-stage disturbance curvature. Below the threshold
the total cost is unbounded against every history-dependent controller.

In 4C, [`NashLQGame`](GameTheoryLib/Dynamic/LQ/Nash/Defs.lean) allows
different control dimensions and separate costs on the state and both
efforts. The [coupled Riccati equations](GameTheoryLib/Dynamic/LQ/Nash/CoupledRiccati.lean)
preserve symmetry of the cost matrices. With symmetric weights, strict
own-action convexity and joint invertibility at each step, the gains
give the unique Nash action pair in each continuation game.
[Feedback verification](GameTheoryLib/Dynamic/LQ/Nash/Verification.lean)
gives both quadratic costs and rules out profitable history-dependent
unilateral deviations after every history. In the [scalar example](GameTheoryLib/Examples/Dynamic/ScalarLQNash.lean),
effort prices $(1,2)$ give controls $(-2x/5,-x/5)$ and costs
$(8x^2/25,6x^2/25)$. Assume positive semidefinite state and cross-effort weights
and positive definite weights on each player's own effort. The recursion is
[solvable](GameTheoryLib/Dynamic/LQ/Nash/Existence.lean) if the state is scalar, if the players
have identical costs, or if all effort weights are multiplied by a sufficiently large common factor.
The [4C plan](plans/4C.md) records the conventions.

In 4D, [static teams](GameTheoryLib/Information/Teams/Defs.lean) minimize
a common cost under private signals. [Radner optimality](GameTheoryLib/Information/Teams/Radner.lean)
turns unilateral optimality into a global minimum under joint convexity and
differentiability within the feasible product at the candidate. In
[two-agent estimation](GameTheoryLib/Examples/Information/TeamEstimation.lean) this gives
coupled conditional equations and a unique two-bit solution of cost $7$.
The [nonconvex example](GameTheoryLib/Examples/Information/NonconvexTeam.lean) separates
the two optimality notions even with smooth, convex unilateral objectives.

In 5A, the [Shapley operator](GameTheoryLib/Repeated/Stochastic/Shapley.lean) contracts
in the sup norm with factor $\beta$. Its unique fixed point is the value
of the unnormalized discounted game. The [trajectory measure](GameTheoryLib/MathlibExtras/TrajectoryMeasure.lean)
and [explicit tail estimates](GameTheoryLib/Repeated/Stochastic/Discounted.lean)
show that [stationary mixed strategies](GameTheoryLib/Repeated/Stochastic/Optimality.lean)
secure that value against every behavioral deviation. In the
[two-state example](GameTheoryLib/Examples/Repeated/TwoState.lean), the greedy
policy costs $1/(2(1-\beta))$ while the value is $\min(1/(2(1-\beta)),1)$.
5B uses the same path law, as planned in [5A](plans/5A.md).

In 5G, any number of players maximize their own discounted payoffs. The
[value of stationary policies](GameTheoryLib/Repeated/Stochastic/NPlayer/Value.lean)
is the only solution of the one-step equations and equals the
[expected discounted sum over paths](GameTheoryLib/Repeated/Stochastic/NPlayer/Paths.lean).
Both rest on [discounted sums along a finite Markov chain](GameTheoryLib/MathlibExtras/DiscountedSum.lean).
When [two players prefer opposite states](GameTheoryLib/Examples/Repeated/OpposingStates.lean),
either one can fix all values by mixing equally.

A player has a [deterministic best response](GameTheoryLib/Repeated/Stochastic/NPlayer/BestResponse.lean)
to stationary opponents, even among strategies that remember the past. By Fink's theorem, every
finite game has a [Nash policy](GameTheoryLib/Repeated/Stochastic/NPlayer/Existence.lean) in
stationary mixed actions. Finite
[Markov potential games](GameTheoryLib/Repeated/Stochastic/NPlayer/MarkovPotential.lean)
have a deterministic Nash policy. In every stochastic game, a policy with small
[linearized gains](GameTheoryLib/Repeated/Stochastic/NPlayer/PolicyGradient.lean) is an
approximate Nash policy. In a Markov potential game,
[independent gradient play](GameTheoryLib/Repeated/Stochastic/NPlayer/GradientPlay.lean) reaches an
$\varepsilon$-Nash policy within a number of rounds of order $1/\varepsilon^2$. This rate is known
(`[ZRL24]`, Theorem 3). It is for the best round. That the gains tend to zero is not proved here. The constants of
`[LOPP22]` are [corrected](plans/LOPP22-errata.md), and small games show that the corrections are needed.

In 5B, a convex target is [approachable](GameTheoryLib/Repeated/Approachability/Basic.lean) if and
only if every opponent mixture has a
[response in the target](GameTheoryLib/Repeated/Approachability/Response.lean). A
[steering strategy](GameTheoryLib/Repeated/Approachability/Steering.lean) then keeps the expected squared
distance of the average vector payoff from the target below $4M^2/T$. Targets that are not convex
are approachable if they are [B-sets](GameTheoryLib/Repeated/Approachability/BSet.lean).

In 5H, a state is drawn once and only one player knows it. The lower and the upper [value of the repeated
game](GameTheoryLib/Repeated/IncompleteInformation/Value.lean) converge to the
[concave envelope](GameTheoryLib/MathlibExtras/ConcaveEnvelope.lean) of the value of the average game. The
uninformed player steers the costs of all states at once, by 5B. The informed player reveals part of
their information by a [private lottery](GameTheoryLib/Repeated/IncompleteInformation/Lottery.lean). The
[example](GameTheoryLib/Examples/Repeated/HiddenState.lean) shows when it is best to hide the information.
The same envelope appears in Bayesian persuasion (5E).

In 5C, [Hedge](GameTheoryLib/Repeated/NoRegret/Hedge.lean) uses only past losses.
For unit-interval losses, [Hoeffding's lemma for simplex averages](GameTheoryLib/MathlibExtras/Hoeffding.lean)
gives the regret bound $\log |A|/\eta+\eta T/8$.
In finite strategic games the average of the round-by-round product laws
is an [approximate coarse correlated equilibrium](GameTheoryLib/NormalForm/Correlated.lean)
[exactly when](GameTheoryLib/Repeated/NoRegret/CoarseCorrelated.lean) each player's average regret meets the same tolerance.
In [zero-sum play](GameTheoryLib/Repeated/NoRegret/ZeroSum.lean), the empirical
saddle gap equals the sum of the two average regrets. Given bounds
$\varepsilon_1,\varepsilon_2$, the cost at the empirical marginals is within
$\varepsilon_1+\varepsilon_2$ of minimax and the mean stage cost is within
$\max(\varepsilon_1,\varepsilon_2)$. In the [matching-pennies cycle](GameTheoryLib/Examples/Repeated/NoRegret.lean)
every last pair has gap one while complete periods give the exact fair saddle.
The [5C notes](plans/5C.md) cover one-step bounds for 5B and independent resampling.

In 5D, a [statistical experiment](GameTheoryLib/Information/Experiments/Defs.lean)
assigns a finitely supported signal law to each state. A decision maker can
simulate a garbling before applying any randomized rule, recovering its
entire action law. [Blackwell comparison](GameTheoryLib/Information/Experiments/Blackwell.lean)
therefore orders the attainable risk sets, optimal Bayes risks and minimax
risks. With finitely many states and signals, the
[converse](GameTheoryLib/Information/Experiments/BlackwellConverse.lean) holds: an
experiment that is at least as good for every loss can simulate the other. For a [binary symmetric sensor](GameTheoryLib/Examples/Information/BinarySensor.lean)
with equal priors and zero-one loss, both optimal errors equal the crossover
probability up to one half. Two successive one-quarter flips give error $3/8$.

In 5E, a sender commits to an experiment and a receiver then chooses a best action, with ties in favor
of the sender. The best payoff of the sender is the [concave envelope](GameTheoryLib/Information/Communication/Persuasion.lean) of their
payoff as a function of the receiver's belief. Recommendations of actions are enough, and at most as
many as there are states. Without commitment, every
[cheap talk equilibrium](GameTheoryLib/Information/Communication/CheapTalk.lean) gives the sender at most
this value. A [prosecutor](GameTheoryLib/Examples/Information/Prosecutor.lean) can double the
probability of a conviction.

In 5F, [dual averaging](GameTheoryLib/Repeated/NoRegret/DualAveraging.lean) has bounded
regret for any strongly convex regularizer, and
[Hedge](GameTheoryLib/Repeated/NoRegret/EntropicHedge.lean) is the entropic case. With
square-summable steps of infinite sum, the
[play itself approaches](GameTheoryLib/Repeated/Learning/Convergence.lean) every
variationally stable set, not only its average. Stability for
[unknown player weights](GameTheoryLib/Repeated/Learning/Decentralized.lean) is enough.
This covers strictly monotone games and
[concave potentials](GameTheoryLib/Repeated/Learning/Potential.lean), including
[Cournot competition](GameTheoryLib/Examples/Repeated/CournotLearning.lean).
[A bilinear game](GameTheoryLib/Examples/Repeated/BilinearDualAveraging.lean) shows that monotonicity
alone is not enough. In finite games with a potential, the beliefs of
[fictitious play](GameTheoryLib/Repeated/Learning/FictitiousPlay/Potential.lean) are eventually
approximate mixed equilibria for every positive tolerance.
The [5F notes](plans/5F.md) explain the step size argument shared by both proofs.

In 6A, [finite trees](GameTheoryLib/ExtensiveForm/Basic.lean) distinguish
terminal histories even when their payoffs agree. Drawing a complete plan
once per player gives the mixed terminal distribution. The
[normal-form reduction](GameTheoryLib/ExtensiveForm/NormalForm.lean) preserves
expected payoffs under every unilateral deviation, hence pure and mixed Nash
equilibria. In [entry deterrence](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
the threat to fight supports a Nash equilibrium even though the incumbent
strictly prefers accommodation after entry.

In 6B, the [terminal law of a behavioral profile](GameTheoryLib/ExtensiveForm/Behavioral.lean)
factors into chance weights and one realization weight per player. Under
[perfect recall](GameTheoryLib/ExtensiveForm/PerfectRecall.lean),
[Kuhn's theorem](GameTheoryLib/ExtensiveForm/Kuhn.lean) replaces every mixed
strategy by a behavioral strategy with the same realization weights, hence
the same terminal law against all opponents. Information sets that the mixed
strategy excludes may carry any local lottery. The product of the local
lotteries gives the converse whenever no history meets an information set
twice. A [player who forgets an earlier choice](GameTheoryLib/Examples/ExtensiveForm/ImperfectRecall.lean)
can correlate two actions with a mixed strategy but with no behavioral one.

In 6C, [backward induction](GameTheoryLib/ExtensiveForm/BackwardInduction.lean)
selects a pure profile in a finite perfect-information tree with chance.
It is Nash after every history and attains the recursively computed payoffs
even off path. In [zero-sum trees](GameTheoryLib/ExtensiveForm/ZeroSum/SaddlePoint.lean)
it attains both security values. [Entry deterrence](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
and a [short centipede](GameTheoryLib/Examples/ExtensiveForm/Centipede.lean) each have a
unique SPE and a pure Nash equilibrium that fails a continuation test.
The [feedback bridge](GameTheoryLib/ExtensiveForm/FeedbackNash.lean) unfolds
each history into a tree with simultaneous rounds. Its SPE condition tests
reachable continuations. Taking all starting histories gives exactly
Phase 3C's feedback Nash criterion.

In 6D, two sides move in turn between the positions of a
[board game](GameTheoryLib/ExtensiveForm/BoardGame/Defs.lean), and positions can repeat. From every
position, one side can force a win or [both can force at least a draw](GameTheoryLib/ExtensiveForm/BoardGame/Zermelo.lean),
with positional strategies. A [pile of stones](GameTheoryLib/Examples/ExtensiveForm/TakeAway.lean) is
solved completely, and an [endless game](GameTheoryLib/Examples/ExtensiveForm/EndlessPlay.lean) has no
forced win although no end is a draw.

In 7A–7C, a policy of a [mean field game](GameTheoryLib/MeanField/Basic.lean) generates a flow
of population laws. It is an equilibrium if it is a best reply to this flow. The results on
equilibria assume that transitions do not depend on the population. With finite states and
actions, the [flows of a player](GameTheoryLib/MeanField/Flow.lean) then form a convex compact set,
and equilibria solve a [variational inequality](GameTheoryLib/MeanField/Variational.lean) on it.
[Monotone continuous payoffs](GameTheoryLib/MeanField/Monotone.lean) give existence, and strict
monotonicity gives a unique flow. Maximizers of a
[potential](GameTheoryLib/MeanField/Potential.lean) are equilibria, and the converse holds if it is
concave. In the [pushing game](GameTheoryLib/Examples/MeanField/PushingCost.lean), transitions
depend on the population, and the maximizer is not an equilibrium.

In 7D, the empirical law [of $`N`$ players](GameTheoryLib/MeanField/FinitePopulation.lean) replaces
the population law. If all players use a mean field equilibrium, no player gains much by
deviating, even with their whole own history. For Lipschitz payoffs the gain is at most of order
$1/\sqrt N$, by a bound on the [error of an empirical law](GameTheoryLib/MathlibExtras/EmpiricalLaw.lean).
For payoffs that are affine in the population law it is of order $1/N$. In the
[two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) with $0<c<\kappa$, the best
deviation gains exactly $c(1-c/\kappa)/(2N)$.

In 7E, each round [mixes the flow of a best reply](GameTheoryLib/MeanField/BestReplyAveraging.lean)
into the population flow. This is [Frank–Wolfe](GameTheoryLib/MathlibExtras/FrankWolfe.lean) on the
flows. The gain of the best reply is known in each round, and it is the error of the current policy.
With a potential and Lipschitz payoffs, the total potential has bounded curvature. If the potential
is concave, suitable weights bound the error of the last of $K$ rounds by order $1/\sqrt K$, and
other weights bound the smallest error by order $1/K$. Without concavity, constant weights bound the
smallest error by order $1/\sqrt K$. With $N$ players, the error from 7D is added. In the
[two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) with $c=1/2$ and $\kappa=1$, two
rounds from "nobody moves" leave a gain of exactly $1/18+1/(9N)$.

In 7F, a mean field game with one decision time is a
[population game](GameTheoryLib/MeanField/Population.lean). Its actions are plans, which choose an
action for every initial state. Conversely, a population game is a mean field game with one decision
time and one state, and it is contractive exactly when the mean field game is monotone. In the
[game of owners and intruders](GameTheoryLib/Examples/MeanField/OwnersAndIntruders.lean), hawks and doves
who know their role earn $5$ on average instead of $12/5$.

In 7G, a mean field game with finitely many states and actions has an
[equilibrium](GameTheoryLib/MeanField/Existence.lean) if payoffs and transitions are continuous in the
population law. The mixed action of the policy maximizes the action value at every time and in every
state. The [notes on Phase 7](plans/7.md) explain the proofs.

In 8A, a [coalitional game](GameTheoryLib/Coalitional/Defs.lean) assigns a worth to every finite
set of players. An [imputation](GameTheoryLib/Coalitional/Core.lean) exists exactly when the players
are worth at least as much together as alone. The core is a convex and compact set of imputations.
It is empty in the [majority game](GameTheoryLib/Examples/Coalitional/Majority.lean) and has one vector in the
[glove game](GameTheoryLib/Examples/Coalitional/Glove.lean). It is the set of
[undominated imputations](GameTheoryLib/Coalitional/Domination.lean) under an assumption on the
worth, but not [in general](GameTheoryLib/Examples/Coalitional/Undominated.lean).

In 8B, the [potential of Hart and Mas-Colell](GameTheoryLib/Coalitional/HartMasColell.lean) gives a
number to every coalition. It is the only function, zero at the empty coalition, for which the
marginal contributions of the members add up to the worth. These contributions are the
[Shapley values](GameTheoryLib/Coalitional/ShapleyValue.lean). The Shapley value is also the only
rule that satisfies [four axioms](GameTheoryLib/Coalitional/ShapleyAxioms.lean): efficiency,
symmetry, null players and additivity. In the glove game it is $(2/3,1/6,1/6)$, outside the core.

In 8C, a strategic game with finitely many players has an exact potential if and only if its payoffs
are the [Shapley values of coalitional games](GameTheoryLib/Coalitional/PotentialGames.lean), one for
each profile, where a coalition's worth depends only on its members' actions. Equivalently, each
payoff is a sum of [terms of the coalitions](GameTheoryLib/NormalForm/Potential/Interaction.lean) that
contain the player. If players choose whether to join a coalition and its members share its worth, an
exact potential exists exactly when they share by the Shapley value. The
[investment game](GameTheoryLib/Examples/Coalitional/Investment.lean) is an example. With
[infinitely many players](GameTheoryLib/Examples/NormalForm/InfiniteLine.lean), local terms still give
an exact potential.

In 8D, a game is [convex](GameTheoryLib/Coalitional/Convex.lean) if players add more to larger
coalitions. This holds if and only if, for every order of the players, their
[marginal contributions](GameTheoryLib/Coalitional/MarginalVector.lean) form a vector in the core. The
Shapley value is the average of these vectors, so it is in the core of a convex game. This core is
also the only stable set. The
[square game](GameTheoryLib/Examples/Coalitional/SquareGame.lean) is an example.

In 8E, the [Bondareva–Shapley theorem](GameTheoryLib/Coalitional/Balanced.lean) says when the core is not
empty: for all balanced weights, the weighted sum of the worths is at most the worth of all players.
It is enough to check finitely many weights.
The [pair game](GameTheoryLib/Examples/Coalitional/PairGame.lean) shows the condition for three players.

In 9A, a [population game](GameTheoryLib/Population/Defs.lean) gives the payoff of every action as a
function of the population state. A state is
[evolutionarily stable](GameTheoryLib/Population/Stability.lean) if it earns more than the average in
every other nearby state. This holds if and only if there is one invasion barrier for all mutants. For
Lipschitz payoffs it is enough that a Nash equilibrium beats the nearby alternative best replies. This
is [false for continuous payoffs](GameTheoryLib/Examples/Population/RootPayoffs.lean), which corrects a
theorem of `[San15]`. For continuous payoffs,
[contractive games](GameTheoryLib/Population/Contractive.lean) have a Nash equilibrium, and strictly
contractive games have exactly one.

In 9B, the [replicator dynamics](GameTheoryLib/Population/Replicator.lean) let the share of an action
grow with its payoff. For Lipschitz payoffs, exactly one path
[starts at every state](GameTheoryLib/Population/Existence.lean).
[Strictly dominated actions](GameTheoryLib/Population/Dominance.lean) vanish if the actions that
dominate them are in use. If all actions are in use, this extends to iterated elimination.
[Evolutionarily stable states](GameTheoryLib/Population/Convergence.lean) attract all paths that start
nearby. In a strictly contractive game with continuous payoffs, all paths that use every action converge to the only Nash
equilibrium. In [rock, paper, scissors](GameTheoryLib/Examples/Population/RockPaperScissors.lean) the
dynamics converge to the equilibrium only if a win is worth more than a loss costs.

In 9C, the payoffs contain an entropy reward. The only best reply is the
[Gibbs distribution](GameTheoryLib/MathlibExtras/Gibbs.lean) of the payoffs. For continuous payoffs, a
[logit equilibrium](GameTheoryLib/Population/Logit.lean) exists, and a contractive game has exactly one.

In 10A, [one-shot deviations](GameTheoryLib/Repeated/Discounted/OneShot.lean) test subgame
perfection under perfect monitoring and bounded stage payoffs, even with continuous
action spaces. If all players strictly prefer a
constant target to a given stage Nash equilibrium, [permanent Nash reversion](GameTheoryLib/Repeated/Discounted/NashReversion.lean)
sustains the target for sufficiently patient players when the player set is finite.
The exact cutoffs are $(T-R)/(T-P)$ in the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/PrisonersDilemma.lean)
and $(n+1)^2/((n+1)^2+4n)$ for [Cournot collusion](GameTheoryLib/Examples/Repeated/CournotCollusion.lean)
with $n\ge2$ firms and enough capacity for the best deviation.

In 10B1, one [optimal penal code](GameTheoryLib/Repeated/Discounted/PenalCodes.lean)
supports every pure SPE path when actions are compact, payoffs continuous and
an equilibrium exists. For bounded games with finitely many players,
[deterministic paths](GameTheoryLib/Repeated/Discounted/Convexification.lean)
realize feasible targets exactly with a uniform $O(1-δ)$ error on tails.
[Fixed-length punishments](GameTheoryLib/Repeated/Discounted/PureFolk.lean)
sustain every target strictly above pure minmax for sufficiently patient
players in two-player games or under
[non-equivalent utilities](GameTheoryLib/Repeated/Discounted/NonEquivalentUtilities.lean).
The [three-player unanimity game](GameTheoryLib/Examples/Repeated/MinimaxVsNashReversion.lean)
shows why the unrestricted many-player claim fails.

In 10B2, [behavioral strategies](GameTheoryLib/Repeated/Discounted/Behavioral.lean)
condition independent mixtures on realized actions. Every behavioral SPE pays at
least the [independent mixed minmax](GameTheoryLib/Repeated/Discounted/MixedMinmax.lean).
For a finite game whose feasible hull has nonempty interior, the
[mixed-minmax folk theorem](GameTheoryLib/Repeated/Discounted/MixedFolk.lean)
sustains every feasible target strictly above that bound at all sufficiently
high discounts. One fixed punishment length suffices. Adjusting continuation
payoffs after each realized action keeps the punishers indifferent.
The [examples](GameTheoryLib/Examples/Repeated/MixedMinimaxPunishment.lean)
separate behavioral from pure SPE and show how privately correlated opponents
can enforce a lower value than independent opponents.

In 10C, a [public best reply](GameTheoryLib/Repeated/PublicMonitoring/BestReply.lean)
is optimal even against alternatives that remember private actions.
[Self-generation](GameTheoryLib/Repeated/PublicMonitoring/SelfGeneration.lean)
characterizes perfect public equilibrium payoffs with and without a public
lottery. With public correlation, [more informative signals](GameTheoryLib/Repeated/PublicMonitoring/BlackwellOrder.lean)
can only enlarge the payoff set, holding expected stage payoffs fixed.
In the [noisy prisoners' dilemma](GameTheoryLib/Examples/Repeated/NoisyPrisonersDilemma.lean),
suppressing one fifth of good reports raises the grim-trigger threshold
from $10/23$ to $25/46$. Replacing reports by a fair coin strictly shrinks
the correlated payoff set at $δ=1/2$.

In 10D, [directional scores](GameTheoryLib/Repeated/PublicMonitoring/HalfSpace.lean)
bound perfect public equilibrium payoffs at every discount. With nonempty
interior the intersection of maximal half-spaces is the
[Hausdorff limit](GameTheoryLib/Repeated/PublicMonitoring/Limit.lean) with or
without a public lottery. [Pairwise full rank](GameTheoryLib/Repeated/PublicMonitoring/Rank.lean)
at extreme feasible payoffs and individual full rank for each target's
opponents at its minmax profile identify the limit with the feasible, weakly
individually rational region. The target may mix among best replies.
The [public monitoring folk theorem](GameTheoryLib/Repeated/PublicMonitoring/FolkTheorem.lean)
also gives exact implementation of every interior target for patient players.
In the [noisy dilemma](GameTheoryLib/Examples/Repeated/NoisyPrisonersDilemma.lean),
naming the inspected player after failure makes common payoffs between one
and two attainable. Pooling failures rules them out at every discount.

In 10E1, each player sees only their own action and private report.
[Belief-free equilibria](GameTheoryLib/Repeated/PrivateMonitoring/BeliefFree.lean)
pass a one-shot test at every tuple of same-date histories. For two players,
[bounded sequences of payoff menus](GameTheoryLib/Repeated/PrivateMonitoring/Factorization.lean)
characterize the payoffs without public lotteries.
A [three-player example](GameTheoryLib/Examples/Repeated/PrivatePayoffRange.lean)
shows why the product argument stops at two players.
[Improving each marginal experiment](GameTheoryLib/Repeated/PrivateMonitoring/BlackwellOrder.lean)
can only enlarge the two-player payoff set. In the [private dilemma](GameTheoryLib/Examples/Repeated/PrivatePrisonersDilemma.lean),
good reports have probabilities $p>q$ after cooperation and defection
respectively. A nonempty bounded menu making both moves optimal exists
exactly when $3δ(p-q) ≥ 1$. For $p=0.9$, $q=0.1$ and $δ=1/2$, each
player's payoff can be chosen independently in $[1/8,15/8]$.

In 10E2, states and actions are public. A deviation can change the next state,
so [one-shot verification](GameTheoryLib/Repeated/StochasticFolk/Verification.lean)
uses the transition law at the changed action. [Pure self-generation](GameTheoryLib/Repeated/StochasticFolk/SelfGeneration.lean)
assigns promises to each next state. The [pure minmax converges](GameTheoryLib/Repeated/StochasticFolk/SecurityLimit.lean)
even when the game has several closed classes. With public correlation,
[player-specific punishment gaps](GameTheoryLib/Repeated/StochasticFolk/Limits.lean)
suffice for stationary targets or targets feasible from every state.
[Communication](GameTheoryLib/Repeated/StochasticFolk/Communication.lean)
makes feasibility independent of the initial state. Under irreducibility,
interior feasibility and strict individual rationality at a single state suffice.
In a [two-state dilemma](GameTheoryLib/Examples/Repeated/StochasticPrisonersDilemma.lean),
patient players sustain the exact cooperative payoff from a boom or a slump.
Both values approach $11/4$, while the pure minmax approaches $1/4$.

### How the Upcoming Tracks Connect

* **Information structures.** [5E](plans/5E.md) mixes the rows of an experiment
  from [5D](plans/5D.md) under the common prior and finds the posterior belief after
  each signal. The concave envelope that it needs also gives the value in 5H.
* **Phase 5 (Repeated, stochastic & communication)** reuses finite minimax
  ([1C](PHASES.md#1c-minimax-theorems)) and metric projection
  ([2C](PHASES.md#2c-continuous-games-and-variational-inequalities)), while
  [5E (strategic communication)](PHASES.md#5e-strategic-communication-games)
  uses the experiments of [5D](PHASES.md#5d-information-theoretic-games). A sender who commits is a
  leader as in [2B](PHASES.md#2b-stackelberg-games), but the two models are not linked in Lean.

### Further Directions

- **Optimization foundations.** [Farkas' lemma and linear programming duality](GameTheoryLib/MathlibExtras/LinearProgramming.lean),
  [Lagrangian duality under Slater's condition](GameTheoryLib/MathlibExtras/ConvexDuality.lean), and the
  [KKT theorem](GameTheoryLib/MathlibExtras/KKT.lean) are proved. Use them for games with shared
  constraints and for power allocation.
- **Equilibrium dynamics.** Bound the length of a strictly improving best-reply
  path to the unique survivor in a dominance-solvable game. Study order
  independence under strict dominance and give a weak-dominance counterexample.
- **Continuous-time games.** Extend the discrete-time results to trajectories
  in continuous time, Isaacs' condition, and Hamilton–Jacobi–Isaacs verification (`[Isa65]`, `[BO99]`).
- **Channel capacity and jamming.** After comparison of experiments in
  [5D](PHASES.md#5d-information-theoretic-games), develop finite-channel
  relative entropy, information radius, and adversarial channel models (`[PW25]`).

## Claiming an Item

Want to formalize one of the planned theorems above? Open a **Propose or claim a theorem** issue with your target Lean statement and textbook reference from [REFERENCES.md](REFERENCES.md), and see [CONTRIBUTING.md](CONTRIBUTING.md) for the workflow.

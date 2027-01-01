# GameTheoryLib · Research Plan

The library is organized around **representation-first pillars**
([ARCHITECTURE.md](ARCHITECTURE.md)) and anchored on canonical textbook and
paper references ([REFERENCES.md](REFERENCES.md)). In each model, specify the
representation, who moves first, what each player observes, and whether the
players share an objective.

Each subphase checklist below is the canonical record of completion (`[x]` vs.
`[ ]`). See [ROADMAP.md](ROADMAP.md) for high-level milestones and summaries of
proved results.

| Milestone / Phase | Subphases | Main question | Target pillar(s) |
|---|---|---|---|
| [0. Architecture Refactor & Rename](#0-architecture-refactor) | Refactor | Rename `Lean4Games` → `GameTheoryLib`, align Phases 0–3 with representation-first pillars & pillar umbrellas | All active pillars |
| [1. Zero-sum normal-form games](#1-zero-sum-games) | 1A–1C | When can both players guarantee the same value? | `NormalForm/ZeroSum/` |
| [2. Non-zero-sum normal-form games](#2-static-non-zero-sum-games) | 2A–2K | How do incentives, commitment, convexity & Hodge decomposition shape equilibrium, how costly is it, and does it exist? | `NormalForm/` |
| [3. Dynamic games & information](#3-dynamic-games) | 3A–3D | When do local decisions and observations certify optimal or safe behavior over a horizon? | `Dynamic/` |
| [4. Quadratic and decentralized games](#4-quadratic-and-decentralized-games) | 4A–4D | How do we construct LQ feedback laws or certify a team's joint decision? | `Dynamic/LQ/`, `Information/Teams/` |
| [5. Repeated, stochastic & communication games](#5-stochastic-and-repeated-games) | 5A–5H | What can players guarantee under uncertainty, repeated play, or strategic information design? | `Repeated/`, `Information/` |
| [6. Extensive-form games](#6-extensive-form-games) | 6A–6D | How do game trees, information sets & perfect recall relate to normal-form equilibria? | `ExtensiveForm/` |
| [7. Mean field games](#7-mean-field-games) | 7A–7G | When is a common policy optimal against the population flow that it generates? | `MeanField/` |
| [8. Coalitional games](#8-coalitional-games) | 8A–8E | How can a group share its joint worth, and which shares can no coalition improve on? | `Coalitional/` |
| [9. Population games](#9-population-games) | 9A–9C | Which population states are stable, and does the population reach them? | `Population/` |
| [10. Discounted repeated games](#10-discounted-repeated-games) | 10A–10E | Which paths can credible punishments sustain, and how does monitoring matter? | `Repeated/` |

## Working one subphase at a time

At the start of a subphase, inspect [ARCHITECTURE.md](ARCHITECTURE.md),
[REFERENCES.md](REFERENCES.md), existing Lean definitions, and the subphase's
readings. Write a short Markdown plan under `plans/` with the precise
statement, hypotheses, proof steps, worked example, and target module paths. A
large subphase may take several sessions. Record the first unfinished proof
when pausing and use the [completion checks](#completion-checks) when it is
done.

---

## 0 Architecture refactor

- [x] **Rename to `GameTheoryLib` and migrate Phases 0–3 to the
  representation-first layout.** Execute [plans/REFACTOR.md](plans/REFACTOR.md)
  as a pure structural PR (zero new theorems, zero `sorry`, unchanged axioms):
  1. Rename the Lake package, `[[lean_lib]]`, root directory/file, namespace,
     citation metadata, and site URLs from `Lean4Games` to `GameTheoryLib`.
  2. Consolidate `Core/` + `Dynamics/` into `NormalForm/` and move `ZeroSum/`
     to `NormalForm/ZeroSum/` (keeping `ZeroSumGame` defined in
     `NormalForm/TwoPlayer.lean`, `StrategicGame` bundled as-is, and
     `CongestionGame` cost-native with `toStrategicGame` as its bridge).
  3. Merge `Dynamics/Defs` + `Dynamics/Improvement` into
     `NormalForm/Improvement.lean` (including `exists_maximalImprovementPath`)
     and `NormalForm/Potential.lean`.
  4. Move `Information/Observation.lean` and `Information/InvariantCover.lean`
     into `Dynamic/` (deferring `Information/` until Phase 4D/5D so future
     `Information ──► Dynamic` stays acyclic) and extract stationary winning-set
     definitions and pure set-theoretic lemmas into `Dynamic/Invariance.lean`,
     placing `Invariance.lean` and `InvariantCover.lean` in
     `namespace GameTheoryLib.Invariance`.
  5. Add import-only (with heading + summary docstring) directory umbrella files
     (`MathlibExtras.lean`, `NormalForm.lean`, `NormalForm/ZeroSum.lean`,
     `Dynamic.lean`), enforced recursively with exact import sets and a
     no-umbrella-import rule for leaf modules in `check.mjs`.
  6. Update `lakefile.toml`, `lake-manifest.json`, `check.mjs`, `Audit.lean`,
     `tests/` (standalone consumer suite per umbrella, keeping `Consumer.lean`
     concise for `start.html`), `website/` (including `assets/graph.js`,
     `pillarOrder`, `pillarArt`, `notes.mjs`, and `\leanmod` validation in
     `test.mjs`), `serve.bat`, `docbuild/`, `blueprint/` (including
     `macros/print.tex`, `\leanmod` normalization, and the `$H^\infty$` table
     rendering fix), `CITATION.cff` (including `preferred-citation`),
     `.github/`, `README.md`, `AGENTS.md`, `CONTRIBUTING.md`, `ROADMAP.md`,
     and `PHASES.md`.

---

## 1 Zero-sum games

Start from [`ZeroSumGame`](GameTheoryLib/NormalForm/TwoPlayer.lean) (theory in
`NormalForm/ZeroSum/`). The controller minimizes cost and the adversary
maximizes it. Keep order arguments separate from assumptions that guarantee
extrema.

### 1A Saddle points and values

- [x] **Characterize pure saddle points by the value gap.** Under a preorder,
  [`G.IsSaddlePoint` is equivalent](GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean)
  to Mathlib's [`IsSaddlePointOn`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Order/SaddlePoint.lean)
  on the full action sets. The interchange theorem (`IsSaddlePoint.interchange`)
  pairs either saddle's row with the other saddle's column.

For finite nonempty action types and linearly ordered costs, the
`lowerValue` and `upperValue` satisfy

$$
L = \max_w\min_u c(u,w) \le \min_u\max_w c(u,w) = H.
$$

The main theorem (`lowerValue_eq_upperValue_iff`) states that
$L=H$ exactly when a pure saddle exists. Every saddle has that cost (`IsSaddlePoint.values_eq`).
When the values agree, the security bounds (`exists_cost_le_upperValue`, `exists_lowerValue_le_cost`)
give a saddle by pairing a row that guarantees at most $H$ with a column
that guarantees at least $L$.

**Example.** [Matching pennies](GameTheoryLib/Examples/NormalForm/MatchingPennies.lean)
costs 1 for equal signs and 0 otherwise. Every column contains a zero and
every row contains a one, so $L=0$ and $H=1$ and there is no pure saddle.
The cost type is a parameter, so 1B and 1C can reuse `MatchingPennies.game ℝ`.

**Plan & Read.** [Implementation plan](plans/1A.md). `[BO99]` §§2.2–2.3 and `[LaV06]` §9.3.2.

### 1B Mixed strategies

- [x] **Characterize mixed best responses by their support.** Against a fixed
  opponent, a mixture is optimal exactly when every action with positive
  probability is optimal. In [`NormalForm/ZeroSum/MixedStrategy.lean`](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean),
  the row player minimizes expected cost (`minimizes_expectedCost_iff`)
  and the column player maximizes it (`maximizes_expectedCost_iff`).

[`MixedStrategy`](GameTheoryLib/NormalForm/MixedStrategy.lean) wraps `Convexity.StdSimplex ℝ`, and the
`mixedExtension` of a real-cost game uses independent draws. Point masses recover the pure cost
(`expectedCost_single_single`). For finite action types the double-sum formula (`expectedCost_eq_sum`) gives

$$
M(p,q)=\sum_u\sum_w p(u)q(w)c(u,w).
$$

The [support proof](GameTheoryLib/MathlibExtras/StdSimplex.lean) works for
arbitrary action types and ordered semirings because [`Convexity.StdSimplex`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean)
gives each mixture finite support. Only the displayed sum needs `Fintype`
instances. The type of mixtures can be infinite even for two actions.

**Example.** In [mixed matching pennies](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean), a uniform row
or a uniform column forces expected cost $1/2$ against every opposing distribution.
Together they form a mixed saddle (`uniform_saddle`).

**Plan & Read.** [Implementation plan](plans/1B.md). `[LaV06]` §9.3.3 and `[BO99]` §2.4.

### 1C Minimax theorems

- [x] **Prove von Neumann's finite minimax theorem via Sion.** For finite
  nonempty action types and real costs, the [mixed extension has a saddle](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean)
  (`exists_mixed_saddlePoint`). Its strategies $p^\star,q^\star$ satisfy
  $M(p^\star,q)\le M(p^\star,q^\star)\le M(p,q^\star)$ for every $p,q$.

The continuous theorem (`exists_isSaddlePointOn`) applies
[`Sion.exists_isSaddlePointOn`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Topology/Sion.lean)
to nonempty compact convex action sets in real topological vector spaces.
The cost must be continuous in each action, convex in the minimizing action
and concave in the maximizing action.

Expected cost is [affine in each mixture](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean).
For finite action types it is jointly continuous (`continuous_expectedCost`).
The weight vectors form [convex sets](GameTheoryLib/MathlibExtras/StdSimplex.lean)
and inherit compactness from [Mathlib's simplex](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Geometry/Convex/ConvexSpace/CompactSpaceStdSimplex.lean).
Applying the continuous theorem to the bilinear cost on these sets gives a
mixed saddle. Both security values equal its cost (`mixed_values_eq`),
which proves the minimax equality (`mixed_minimax`).

**Examples.** In [matching pennies](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean)
both mixed values are $1/2$. For $(u+w)^2-\gamma^2w^2$ on $[-1,1]^2$ in
[`Examples/NormalForm/QuadraticMinimax.lean`](GameTheoryLib/Examples/NormalForm/QuadraticMinimax.lean),
a saddle exists exactly when $\gamma^2\ge1$ (`exists_saddle_iff`), and for $\gamma\ge0$
the origin is a saddle exactly when $\gamma\ge1$ (`zero_saddle_iff`).

**Plan & Read.** [Implementation plan](plans/1C.md). `[BO99]` Theorem 2.4, §4.3 Theorem 4.6 (historical: `[Sio58]` Theorem 3.4).

---

## 2 Static non-zero-sum games

Topics 2A–2D can proceed independently on top of `NormalForm/Basic` and
`NormalForm/TwoPlayer`. Topics 2E–2H build on 2A. Only the bound for
repeated play in 2H uses 5C. Topic 2I needs only constrained games and mixed strategies, and 2J
builds on the fixed-point theorems of 2I. Topic 2K needs only `NormalForm/Basic`, and its application to power
allocation uses 2G.

### 2A Potential and congestion games

- [x] **Prove convergence of strict improvements in finite potential games.**
  On a finite profile space with linearly ordered payoffs, [every maximal
  improvement path stabilizes at a pure Nash equilibrium](GameTheoryLib/NormalForm/Potential/Basic.lean)
  (`IsGeneralizedOrdinalPotential.converges`) if a potential increases on every strict improvement.
  A maximal path exists from every start ([`NormalForm/Improvement.lean`](GameTheoryLib/NormalForm/Improvement.lean),
  `exists_maximalImprovementPath`), so a nonempty profile
  space guarantees an equilibrium (`exists_isNashEquilibrium`).

In [`NormalForm/Potential/Basic.lean`](GameTheoryLib/NormalForm/Potential/Basic.lean), `IsExactPotential` reproduces unilateral
payoff differences and `IsOrdinalPotential` preserves and reflects strict payoff gains.
On an ordered additive group, exactness implies ordinality.
Convergence needs only `IsGeneralizedOrdinalPotential`: each move raises it, so
the number of moves is strictly less than the number of profiles (`length_lt_card`).
A maximal path (`IsMaximalImprovementPath`) repeats its last profile once no strict improvement is possible.

In an [unweighted congestion game](GameTheoryLib/NormalForm/Potential/Congestion.lean), a user
of resource $r$ pays $c_r(\ell_r)$ at load $\ell_r$. Players maximize negative
cost, so Rosenthal's potential (`rosenthalPotential`) sums $-\sum_{k=1}^{\ell_r}c_r(k)$
over the used resources. It is exact (`isExactPotential_rosenthalPotential`)
for finite player types, arbitrary (possibly infinite) resource types, and costs in an
additive commutative group, without requiring monotone costs.

**Examples.** On [two parallel roads](GameTheoryLib/Examples/NormalForm/TwoRoute.lean),
splitting the drivers raises the potential from $-3$ to $-2$, and exactly the
split profiles are equilibria. In [Matching Pennies with an Exit](GameTheoryLib/Examples/NormalForm/MatchingPenniesExit.lean),
the four-move cycle (`improvement_cycle`) rules out every strictly increasing potential
(`no_generalizedOrdinalPotential`) despite the unique equilibrium.

**Plan & Read.** [Implementation plan](plans/2A.md). `[MS96]` §2, with [notes on
misprints](plans/MS96-errata.md), and `[Ros73]`.

### 2B Stackelberg games

- [x] **Compare commitment with simultaneous play.** With finite nonempty
  action types and linearly ordered payoffs, a [pure Stackelberg equilibrium
  exists](GameTheoryLib/NormalForm/Stackelberg.lean) (`exists_isStackelbergEquilibrium`) under either tie rule.
  If the follower has a unique best reply to each row, both rules give
  the same value (`pessimisticValue_eq_optimisticValue`). The leader
  earns at least as much as at any pure Nash equilibrium (`nash_payoff_le_stackelbergValue`).

The leader commits to a row $a$. The follower observes it and chooses from
the best replies `IsFollowerBestResponse` $R(a)$. The `TieBreaking` rule
compares the leader's payoffs among these replies. Under optimism (`le_optimisticValue_iff`),
a row reaches a target if at least one best reply yields that much. Under
pessimism (`le_pessimisticValue_iff`), every best reply to that row must yield at least
the target. The two leader values are

$$
V_{\mathrm{opt}} = \max_a \max_{b\in R(a)} u_1(a,b), \qquad
V_{\mathrm{pess}} = \max_a \min_{b\in R(a)} u_1(a,b).
$$

The leader can always commit to the Nash row. For the payoff comparison,
uniqueness at that row alone suffices; optimism needs no uniqueness (`nash_payoff_le_optimisticValue`).

In a [zero-sum game](GameTheoryLib/NormalForm/ZeroSum/Stackelberg.lean) with costs in a linearly ordered
additive group, the follower maximizes cost in the chosen row. At equilibrium the minimizing
leader pays the upper security value $H = \min_u\max_w c(u,w)$ (`isStackelbergEquilibrium_iff`),
and the leader's payoff is $-H$ (`stackelbergValue_eq_neg_upperValue`) under either rule, even without a pure saddle.

**Examples.** In [investment and adoption](GameTheoryLib/Examples/NormalForm/Stackelberg.lean),
the unique Nash outcome pays the leader 1; committing to invest induces adoption and
raises the payoff to 2 (`strict_advantage`). Raising one follower payoff (`tiedInvestment`)
makes adoption without investment a Nash outcome; the optimistic leader skips investment (value 3),
while the pessimistic leader still invests (value 2, strictly below the Nash payoff of 3).

**Plan & Read.** [Implementation plan](plans/2B.md). `[BO99]` §3.6 and §§4.4–4.5.

### 2C Continuous games and variational inequalities

- [x] **Characterize Nash equilibria by a variational inequality.** For
  finitely many players, the [constrained game](GameTheoryLib/NormalForm/Constrained.lean)
  restricts deviations to each player's own action set. These sets can lie in
  different real Hilbert spaces, including Euclidean spaces. At a feasible
  profile $x$, assume each payoff is concave in the player's own action on
  its convex feasible set and differentiable in that action at $x_i$.

In [`NormalForm/ConcaveVI.lean`](GameTheoryLib/NormalForm/ConcaveVI.lean),
for positive weights $r_i$, set $F_i(x)=-r_i\nabla_i u_i(x)$ (`weightedGradient`).
The Nash characterization (`isNashEquilibrium_iff_solvesVI`) is

$$
x\text{ is Nash}\quad\Longleftrightarrow\quad
\langle F(x),y-x\rangle\ge 0 \quad \text{for every feasible }y.
$$

[Summing the individual first-order tests](GameTheoryLib/MathlibExtras/PiL2.lean)
gives the inequality. A deviation in one coordinate recovers that
[player's first-order test](GameTheoryLib/MathlibExtras/FirstOrder.lean), including at
the boundary. Strict monotonicity of $F$ gives at most one equilibrium
(`isNashEquilibrium_eq_of_strictlyMonotone`).

For nonempty closed action sets, assume these payoff conditions throughout
the product $K$. If $F$ is $m$-strongly monotone ($m>0$) and $L$-Lipschitz on $K$,
there is exactly one equilibrium (`existsUnique_isNashEquilibrium`).
For $\alpha>0$, the [projection inequality](GameTheoryLib/MathlibExtras/MetricProjection.lean)
identifies solutions of the variational inequality with [fixed points](GameTheoryLib/MathlibExtras/VariationalInequality.lean)
of $x\mapsto P_K(x-\alpha F(x))$. Nonexpansiveness gives the squared distance bound
with factor $1-2\alpha m+\alpha^2L^2$, which contracts for every $0<\alpha<2m/L^2$.

A Lipschitz bound and strong monotonicity are not needed for existence on compact sets.
In [`MathlibExtras/MonotoneVI.lean`](GameTheoryLib/MathlibExtras/MonotoneVI.lean), a continuous
monotone field on a nonempty compact convex set has a solution (`exists_solvesVI_of_monotone`).
Mathlib's Sion minimax theorem solves the inequalities at
finitely many test points, and compactness gives a common solution. A concave game with
such a field therefore has an equilibrium (`ConstrainedGame.exists_isNashEquilibrium_of_monotone`).

**Example.** For [coupled quadratic costs](GameTheoryLib/Examples/NormalForm/CoupledQuadratic.lean)
$a^2-(2+b)a$ and $b^2-(2-a)b$ on $[0,1]^2$, the unit-weight field has
modulus $2$ and Lipschitz constant $\sqrt{5}$.
The unique equilibrium is $(1,1/2)$, where $F=(-1/2,0)$ and every feasible
displacement has a nonpositive first component.
[Cyclic crowding](GameTheoryLib/Examples/NormalForm/CyclicCrowding.lean) on three sites has a monotone
field with $\langle F(x)-F(y),x-y\rangle=0$ for all $x,y$ and no potential. Its only solution
is the uniform distribution.

**Plan & Read.** [Implementation plan](plans/2C.md). `[FP03]` Vol. I, `[Min67]` (historical: `[Ros65]`).

### 2D Harmonic games and game decomposition

- [x] **Prove the orthogonal Hodge decomposition of finite normal-form games.**
  Under [`NormalForm/Decomposition/`](GameTheoryLib/NormalForm/Decomposition.lean),
  every finite game over fixed action sets `A : N → Type*` admits a
  [unique orthogonal decomposition](GameTheoryLib/NormalForm/Decomposition/Hodge.lean)
  (`hodge_add`, `existsUnique_hodgeDecomposition`, `isInternal_hodgeSubspace`)

$$
G = G_{\mathrm{pot}} + G_{\mathrm{harm}} + G_{\mathrm{nonstrat}}
$$

into normalized potential ($`\mathcal{P}_{\mathrm{norm}}`$), normalized harmonic
($`\mathcal{H}_{\mathrm{norm}}`$), and non-strategic ($\mathcal{N}$) components,
preserving both pure and mixed Nash equilibria when the non-strategic component
is dropped (`isNashEquilibrium_iff_strategic`,
`isNashEquilibrium_mixedExtension_iff_strategic`).

In [`PayoffSpace.lean`](GameTheoryLib/NormalForm/Decomposition/PayoffSpace.lean),
`PayoffSpace A ℝ` weights each player block by $h_i=|A_i|$ and provides
the bridge `StrategicGame.ofPayoff`. In
[`FlowGraph.lean`](GameTheoryLib/NormalForm/Decomposition/FlowGraph.lean),
`IsUnilateralEdge`, `PotentialSpace`, and skew-symmetric pairwise flows
`FlowSpace` count each unoriented edge once. The coboundary
operator `coboundary` ($\delta_0$) is adjoint to `divergence` ($`\delta_0^*`$,
`adjoint_coboundary`), giving $`(\mathrm{im}\,\delta_0)^\perp = \ker\delta_0^*`$
(`orthogonal_range_coboundary`).

In [`Subspaces.lean`](GameTheoryLib/NormalForm/Decomposition/Subspaces.lean),
own-action averaging `nonStrategicProj` realizes the orthogonal projection onto
$\mathcal{N} = \ker D$ (`starProjection_nonStrategicSubspace`), $D$ restricts to
an inner-product isometry on $\mathcal{N}^\perp$
(`inner_payoffDiff_of_mem_orthogonal`, `payoffDiffEquiv`),
$`\mathcal{P} = \mathcal{P}_{\mathrm{norm}} \sqcup \mathcal{N}`$ coincides with
`IsExactPotentialGame` (`mem_potentialSubspace_iff_isExactPotentialGame`), and
normalized harmonic games are characterized by $\sum_i h_i u_i(a) = 0$
(`mem_normalizedHarmonicSubspace_iff_sum_eq_zero`). In
[`Harmonic.lean`](GameTheoryLib/NormalForm/Decomposition/Harmonic.lean), extending
[`NormalForm/MixedStrategy.lean`](GameTheoryLib/NormalForm/MixedStrategy.lean)
with the general $N$-player `mixedExtension` and support optimality
(`isNashEquilibrium_mixedExtension_iff`), every finite harmonic game has the
uniform profile `StdSimplex.barycenter` as a mixed Nash equilibrium
(`isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic`).

**Example.** In [`Examples/NormalForm/HodgeDecomposition.lean`](GameTheoryLib/Examples/NormalForm/HodgeDecomposition.lean),
payoff-form Matching Pennies has $u_{\mathrm{pot}} = 0$,
$u_{\mathrm{nonstrat}} \equiv (1/2, 1/2)$, nonzero $u_{\mathrm{harm}}$, and
uniform mixed Nash equilibrium (`matchingPennies_uniform_nash`);
[two-route congestion](GameTheoryLib/Examples/NormalForm/TwoRoute.lean) inherits
Rosenthal's potential so $u_{\mathrm{harm}} = 0$ (`twoRoute_harmonicComponent`);
and the composite $2\times 2$ benchmark splits explicitly as
$2 u^{\mathrm{coord}} + u^{\mathrm{mp}} + \mathbf{1}$ with all three components
nonzero.

- [x] **C1a. Align the inner products and prove the Helmholtz decomposition.**
  The [Moore–Penrose inverse](GameTheoryLib/MathlibExtras/Pseudoinverse.lean)
  satisfies the four Penrose equations and is unique. The
  [general Helmholtz theorem](GameTheoryLib/MathlibExtras/Helmholtz.lean)
  splits edge flows into gradients, harmonic flows and triangle boundaries.
  On the [game graph](GameTheoryLib/NormalForm/Decomposition/Helmholtz.lean)
  every triangle changes one coordinate, so payoff differences have zero
  curl (`curl_comp_payoffDiff`). The theorem `pinv_payoffDiff` identifies
  the pseudoinverse with the weighted adjoint.
  The [asymmetric test](tests/DecompositionConsumer.lean) checks that the
  centered $2\times3$ example $(3M,-2M)$ is harmonic and $(M,-M)$ is not.

- [x] **C1b. Compute the Hodge components and dimensions.**
  [Normalization](GameTheoryLib/NormalForm/Decomposition/Subspaces.lean)
  gives a unique representative with the same payoff differences, and
  harmonicity is equivalent to zero total unilateral payoff loss at every
  profile. The [player operators](GameTheoryLib/NormalForm/Decomposition/Operators.lean)
  yield the same pseudoinverse blocks under both payoff products and compute
  $\phi=\Delta_0^\dagger\sum_i\Delta_{0,i}u_i$.
  [Kernel bases and rank-nullity](GameTheoryLib/NormalForm/Decomposition/Dimensions.lean)
  give Proposition 4.1, Corollary 5.1 and Theorem 5.4. The
  [bimatrix bridge](GameTheoryLib/NormalForm/Decomposition/Bimatrix.lean)
  proves (31) for normalized games with equal action counts. The
  [generalized rock-paper-scissors example](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  verifies all of Table 2, including the unit-stake specialization.

- [x] **C2. Characterize pure, mixed and correlated harmonic equilibria.**
  [Departure functions](GameTheoryLib/NormalForm/Correlated.lean) give the
  pairwise switch test and recover mixed Nash equilibrium for independent
  laws. [Harmonic indifference](GameTheoryLib/NormalForm/Decomposition/Harmonic.lean)
  makes the pure-equilibrium exception Haar-null with two active players.
  [Obedience equations](GameTheoryLib/NormalForm/Decomposition/HarmonicCE.lean)
  give the affine dimension bound and a nonproduct equilibrium in Theorem B.3.
  The [adjacent basis](GameTheoryLib/NormalForm/Decomposition/Bimatrix.lean),
  [matrix kernel test](GameTheoryLib/NormalForm/Decomposition/BimatrixCE.lean)
  and [generic rank](GameTheoryLib/NormalForm/Decomposition/GenericRank.lean)
  give the two-player results. The [worked examples](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  check all panels of Table B.1 and the need for genericity in Table 3.

- [x] **C3. Compare game subspaces and transfer equilibria.**
  The [zero-sum and identical-interest split](GameTheoryLib/NormalForm/Decomposition/ZeroSum.lean)
  gives all nine dimensions in Table 4 for $h\geq 1$.
  The [nearest potential and harmonic games](GameTheoryLib/NormalForm/Decomposition/NearPotential.lean)
  retain the nonstrategic component. [Payoff perturbation](GameTheoryLib/NormalForm/ApproximateNash.lean)
  transfers pure and mixed equilibrium bounds in either direction.
  [Pareto existence](GameTheoryLib/NormalForm/Pareto.lean) and
  [negative regret](GameTheoryLib/NormalForm/Decomposition/Efficiency.lean)
  show exactly when pure Nash and Pareto sets can coincide after a
  nonstrategic shift. The [examples](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  verify Tables 5–6 and the matching pennies obstruction.

- [x] **C4. Check the figures and map the journal results.**
  The [road-sharing and Battle of the Sexes examples](GameTheoryLib/Examples/NormalForm/CMOP11.lean)
  give every edge of Figures 1–2. The [paper module](GameTheoryLib/Papers/Candogan2011.lean)
  groups the 37 journal entries separately from the footnote and preprint.
  The [showcase](website/lib/papers.mjs) links each to its statement and proof.

**Plan & Read.** [Phase 2D](plans/2D.md), [C1a](plans/CMOP11-C1a.md),
[C1b](plans/CMOP11-C1b.md), [C2](plans/CMOP11-C2.md), [C3](plans/CMOP11-C3.md)
and [C4](plans/CMOP11-C4.md).
`[CMOP11]` §§1–6 and Appendices A–B, plus `[CMOP11-arXiv]` §5.3 with the
[correction to Theorem 5.9](plans/CMOP11-errata.md#pareto-optimality).

### 2E Recognizing and building exact potentials

- [x] **Test for an exact potential without guessing one.** For arbitrary player
  and action sets, a game has an exact potential
  [if and only if payoff changes cancel around every four-move cycle](GameTheoryLib/NormalForm/Potential/Exact.lean)
  (`isExactPotentialGame_iff_four_cycle`), equivalently around every closed path
  of unilateral moves (`isExactPotentialGame_iff_closed_path`). With finitely
  many players, the potential is unique up to a constant
  (`IsExactPotential.exists_eq_add_const`).
- [x] **Build potential games from their payoffs.** A function is an exact
  potential [if and only if each payoff is that function plus a dummy term](GameTheoryLib/NormalForm/Potential/Constructions.lean),
  which the player's own action does not affect (`isExactPotential_iff_exists_dummy`).
  Separable payoffs (`isExactPotential_sum_of_separable`) and symmetric pairwise
  interactions (`isExactPotential_of_symmetric_interactions`) have explicit
  potentials. Sums, scaling, and restricted or relabelled actions preserve exact
  potentials (`IsExactPotential.add`, `.smul`, `.comap`).
- [x] **Weighted potentials.** Payoff changes of player $i$ equal $w_i$ times the
  change in a [weighted potential](GameTheoryLib/NormalForm/Potential/Weighted.lean).
  For nonzero weights this is an exact potential of the game with player $i$'s payoff
  divided by $w_i$ (`isWeightedPotential_iff_isExactPotential`). With positive weights
  it is an ordinal potential (`IsWeightedPotential.isOrdinalPotential`).

For players $i\ne j$, let $i$ switch to $a$, $j$ switch to $b$, then $i$ and $j$
switch back, visiting $A\to B\to C\to D\to A$. The test asks that

$$
[u_i(B)-u_i(A)]+[u_j(C)-u_j(B)]+[u_i(D)-u_i(C)]+[u_j(A)-u_j(D)]=0.
$$

Payoffs take values in any additive commutative group, and no order is used.

A second characterization compares two players at a time. An exact potential exists
if and only if any players $i\ne j$ share an observation $g_{ij}=g_{ji}$ such that
$u_i-g_{ij}$ does not depend on $j$'s action
(`isExactPotentialGame_iff_symmetric_observations`).

**Examples.** Every [symmetric two-by-two game](GameTheoryLib/Examples/NormalForm/PotentialPrisonersDilemma.lean)
passes the test (`isExactPotentialGame`), including the prisoner's dilemma,
where mutual defection is the only equilibrium (`isNashEquilibrium_iff`).
Matching pennies fails it (`not_isExactPotentialGame_matchingPennies`).
In the [max-cut game](GameTheoryLib/Examples/NormalForm/MaxCut.lean), players pick a side and
collect the weights of their links to the other side. The weight of the cut is an
exact potential, and a cut is an equilibrium exactly when every player has at least
half of their link weight across it (`isNashEquilibrium_iff`).
Multiplying the two players' payoffs in a
[prisoner's dilemma](GameTheoryLib/Examples/NormalForm/WeightedPrisonersDilemma.lean) by two and
three leaves a weighted potential and no exact one.

**Plan & Read.** [Implementation plan](plans/2E.md). `[MS96]` §2 and `[LCS16]` §§2.3.2, 2.4.

### 2F Ordinal and best-response potentials

- [x] **Recognize ordinal potential games.** For arbitrary player and action sets,
  a game has an ordinal potential with values in some linear order
  [if and only if it has no weak improvement cycle](GameTheoryLib/NormalForm/Potential/Ordinal.lean)
  (`exists_isOrdinalPotentialGame_iff`). With countably many profiles, the
  potential can be rational or real (`isOrdinalPotentialGame_iff_of_countable`).
  With finitely many, it can count the profiles from which weak improvements arrive
  (`HasNoWeakImprovementCycle.isOrdinalPotential_ncard`).
- [x] **Best-response and pseudo-potentials.** A [best-response potential](GameTheoryLib/NormalForm/Potential/BestResponse.lean)
  has each player's best responses as its unilateral maximizers. For a
  pseudo-potential, unilateral maximizers are best responses, but there can be other
  best responses. A finite game with a pseudo-potential has a pure equilibrium
  (`IsPseudoPotential.exists_isNashEquilibrium`). Best-response play stops with a
  best-response potential (`IsBestResponsePotential.no_infinite_best_response_path`).
  With a pseudo-potential it stops when movers pick its maximizers
  (`IsPseudoPotential.no_infinite_path`).

A weak improvement is a unilateral move that does not lower the mover's payoff. In a
weak improvement cycle at least one move raises it strictly
(`HasNoWeakImprovementCycle` rules this out).

Ordinal potentials are best-response potentials, and best-response and generalized
ordinal potentials are pseudo-potentials. If a finite game has no best-response
cycle, counting the profiles from which best-response play arrives gives a
pseudo-potential (`isPseudoPotential_ncard`).

**Examples.** [Two small games](GameTheoryLib/Examples/NormalForm/PotentialClasses.lean) separate
the three classes. A prisoner's dilemma whose gains do not match has an ordinal
potential and no exact one. In the second game a single indifference closes a weak
improvement cycle, so only a generalized ordinal potential exists.
A [two-by-three game](GameTheoryLib/Examples/NormalForm/PseudoPotentialCycle.lean)
has a pseudo-potential and a cycle of four strict best responses. So Theorem 2.8 of
`[LCS16]` needs the restriction above. Counting profiles does not give a
pseudo-potential in this game, so Theorem 2.13 needs the assumption on cycles.

**Plan & Read.** [Implementation plan](plans/2F.md). `[VN97]`, `[Voo00]`, `[DHZ06]` and `[LCS16]` §§2.1.5, 2.1.6, 2.3.1.
As printed, Theorems 3.1 and 3.2 of `[Voo00]` fail for a game in which one player
[has no best response](GameTheoryLib/Examples/NormalForm/NoBestReply.lean), see the
[errata and proof notes](plans/Voo00-errata.md).

### 2G Potential games with continuous actions

- [x] **Find equilibria by maximizing a potential.** A pure equilibrium exists on
  [compact action spaces](GameTheoryLib/NormalForm/Potential/Concave.lean) when a
  generalized ordinal potential is upper semicontinuous
  (`exists_isNashEquilibrium_of_upperSemicontinuous`). For finitely many players
  and a concave ordinal potential, a profile where the potential is differentiable
  is an equilibrium if and only if it maximizes the potential
  (`isNashEquilibrium_iff_isMaxOn_potential`). Strict concavity then allows at
  most one equilibrium, and compact action sets give exactly one
  (`existsUnique_isNashEquilibrium_of_strictConcaveOn_potential`).
- [x] **Cross-derivative test.** On convex action sets in real normed spaces, equal
  cross-derivatives of the marginal payoffs
  [give an exact potential](GameTheoryLib/NormalForm/Potential/CrossDerivative.lean), also when
  constraints bind (`isExactPotentialGame_of_hasFDerivWithinAt`). On open convex sets and
  for twice continuously differentiable payoffs the condition is also necessary
  (`isExactPotentialGame_iff_cross_derivatives`).
- [x] **Approximate improvement.** If an exact potential is bounded above,
  [moves that each gain more than a fixed $`\varepsilon>0`$ must stop](GameTheoryLib/NormalForm/Potential/Approximate.lean)
  (`IsExactPotential.no_infinite_path`), so an $\varepsilon$-equilibrium exists
  (`IsExactPotential.exists_isApproxNashEquilibrium`). Bounded payoff gains with
  finitely many players bound the potential (`IsExactPotential.bddAbove_range`).

The first-order step is a [coordinate test](GameTheoryLib/MathlibExtras/PiL2.lean):
a concave function that is differentiable at a point is maximized there once no
change of a single coordinate increases it (`isMaxOn_pi_iff_forall_update`).

**Examples.** [Cournot competition](GameTheoryLib/Examples/NormalForm/Cournot.lean) with price
$a-b\sum_j q_j$ has an exact potential for any production costs. With $b>0$, convex
differentiable costs, and capacity limits it has exactly one equilibrium. With a
common marginal cost $c\le a$ and enough capacity, each of the $n$ firms produces
$(a-c)/(b(n+1))$ (`isNashEquilibrium_iff`).
The potential itself must be differentiable. In a
[two-player game](GameTheoryLib/Examples/NormalForm/ConcavePotentialTies.lean) on $[-1,1]^2$
with differentiable payoffs, $-|x-y|-(x^2+y^2)/4$ is a strictly concave ordinal
potential, yet every profile with $x=y$ is an equilibrium.
If player $i$ receives $x_i\sum_j A_{ij}x_j$, an exact potential exists
[if and only if $`A`$ is symmetric](GameTheoryLib/Examples/NormalForm/BilinearGame.lean)
(`BilinearGame.isExactPotentialGame_iff`).
Approximate improvement needs an exact potential. In a
[game](GameTheoryLib/Examples/NormalForm/UnboundedPotential.lean) with payoffs $\arctan(x-y)$ and $\arctan(y-x)$,
$x+y$ is an ordinal potential, but the players can gain $\pi/4$ with every move
forever and no $\varepsilon$-equilibrium exists for $\varepsilon<\pi/2$. So Theorem 2.7 of
`[LCS16]` does not hold for ordinal potentials.

**Plan & Read.** [Implementation plan](plans/2G.md). `[MS96]` §4 and `[LCS16]` §2.2.1.

### 2H Price of anarchy

- [x] **Bound the cost of every equilibrium.** In a
  [game that is $`(\lambda,\mu)`$-smooth](GameTheoryLib/NormalForm/Smoothness.lean) (`IsSmooth`) with $\mu<1$, a pure Nash equilibrium costs at most $\lambda/(1-\mu)$
  times any other profile (`IsSmoothAt.le_of_isNashEquilibrium`). The same bound holds
  for mixed equilibria (`IsSmoothAt.mul_iConvexComb_le_of_isNashEquilibrium`), and for
  $\varepsilon$-coarse correlated equilibria with an error of $\varepsilon$ per player
  (`IsSmoothAt.mul_iConvexComb_le_of_isApproxCCE`). In
  [repeated play](GameTheoryLib/Repeated/NoRegret/PriceOfAnarchy.lean) the error is the sum of
  the players' external regrets (`IsSmoothAt.mul_sum_iConvexComb_le`).
- [x] **Affine congestion games.** With costs $a_rn+b_r$ and $a_r,b_r\ge0$, a congestion game
  [is $`(5/3,1/3)`$-smooth](GameTheoryLib/NormalForm/Potential/AffineCongestion.lean)
  (`HasAffineCosts.isSmooth`). So every pure equilibrium costs at most $5/2$ times the
  optimum. In a finite game some pure equilibrium costs at most $8/5$ times the optimum
  (`HasAffineCosts.exists_isNashEquilibrium_socialCost_le`).

A strategic game maximizes payoffs, so the cost of player $i$ is $-u_i$. The game is
$(\lambda,\mu)$-smooth for an objective $C$ if, for all profiles $\sigma$ and $\tau$,

$$
\sum_i -u_i(\tau_i,\sigma_{-i})\le\lambda C(\tau)+\mu C(\sigma).
$$

The bounds only need this inequality at the profile $\tau$ used for comparison
(`IsSmoothAt`), and $C$ can be smaller than the sum of the costs.

**Example.** In a [cyclic congestion game](GameTheoryLib/Examples/NormalForm/CyclicCongestion.lean) with
three players and six resources, each player uses two resources of their own or three of
their neighbours'. Both unanimous choices are equilibria. They cost $6$ and $15$, and
$6$ is optimal, so $5/2$ is attained (`socialCost_neighbours_eq`).

**Plan & Read.** [Implementation plan](plans/2H.md). `[Rou15]` §§2–3 and 5.1, `[CK05a]` §3.1,
`[AAE05]` §3 and `[CK05b]` §§3–4. See the [notes on misprints](plans/CK05-errata.md).

### 2I Existence of Nash equilibria

- [x] **Prove Nash's theorem.** Every game with finitely many players and actions has a
  [Nash equilibrium in mixed strategies](GameTheoryLib/NormalForm/Existence.lean)
  (`StrategicGame.exists_isNashEquilibrium_mixedExtension`).

The same file proves a more general result. Let there be finitely many players, and let the action sets be nonempty,
compact and convex. If payoffs are continuous and each payoff is concave in the own action, then a Nash
equilibrium exists (`ConstrainedGame.exists_isNashEquilibrium_of_concaveOn`). Payoffs do not have to be
differentiable, and the gradient field of 2C does not have to be monotone.

The proof needs [Brouwer's fixed-point theorem](GameTheoryLib/MathlibExtras/Brouwer.lean), which compares
the volume of a ball with the volume of its image. A corollary is
[Ky Fan's inequality](GameTheoryLib/MathlibExtras/KyFan.lean) on a nonempty compact convex set: if $\psi(x,y)$ is continuous in $x$ and quasiconcave in $y$, and $\psi(x,x)\le0$, then some
$x$ in the set satisfies $\psi(x,y)\le0$ for all $y$ in the set. For equilibria, $\psi(x,y)$ is the sum of
the gains of all players from their own deviations, a function used by `[Ros65]`. It also gives
solutions of variational inequalities for all continuous fields on compact convex sets
(`exists_solvesVI_of_isCompact`).

**Example.** Two players [choose a number](GameTheoryLib/Examples/NormalForm/LargestNumber.lean), and the
larger number wins. There is no equilibrium in mixed strategies with finite support, so the theorem needs
finitely many actions.

**Plan & Read.** [Implementation plan](plans/2I.md). `[MSZ20]` §§5.1 and 5.3, `[FP03]` §2.2,
`[Ros65]` Theorem 1, for independent action sets.

### 2J Continuous games and fixed points in infinite dimension

- [x] **Prove Glicksberg's theorem.** Let finitely many players have nonempty compact metrizable spaces of
  actions and continuous payoffs. Then there is a
  [Nash equilibrium in mixed strategies](GameTheoryLib/NormalForm/ContinuousGames.lean)
  (`StrategicGame.exists_isNashEquilibrium_measureExtension`). A mixed strategy is a Borel probability
  measure. For bounded measurable payoffs, it is enough to check deviations to pure actions
  (`StrategicGame.isNashEquilibrium_measureExtension_iff`).
- [x] **Prove the fixed-point theorems for compact convex sets in infinite dimension.** In a locally convex
  Hausdorff space, there are the theorems of
  [Kakutani–Fan–Glicksberg](GameTheoryLib/MathlibExtras/KakutaniFan.lean) for set-valued maps
  (`exists_mem_of_isClosed_graph`) and of Schauder–Tychonoff for continuous maps
  (`exists_fixedPoint_of_isCompact_of_locallyConvexSpace`).
- [x] **Apply them to probability measures.** On a nonempty compact metrizable space, every continuous map from the
  [probability measures](GameTheoryLib/MathlibExtras/ProbabilityMeasureFixedPoint.lean) to themselves has a
  fixed point (`exists_fixedPoint_probabilityMeasure`). For payoff functions that depend continuously on the
  measures, there are measures that are best replies to each other (`exists_forall_integral_le`). With one
  measure, this is an equilibrium of a large population with a continuous set of actions.
- [x] **Prove [Berge's maximum theorem](GameTheoryLib/MathlibExtras/Berge.lean).** Maximize a continuous
  function over compact feasible sets that are upper and lower hemicontinuous. The maximum is continuous
  (`continuousAt_sSup_image`), and the set of maximizers is upper hemicontinuous
  (`upperHemicontinuousAt_setOf_isMaxOn`).

**Plan & Read.** [Implementation plan](plans/2J.md). `[AB06]` ch. 17, `[FT91]` §1.3 (historical: `[Gli52]`).

### 2K Monotone best responses

- [x] **Prove uniqueness and convergence for standard best responses.** Let actions be nonnegative numbers and let the
  best-response map be monotone and scalable, $`g(\alpha x)<\alpha g(x)`$ for $\alpha>1$. Then there is
  [at most one equilibrium](GameTheoryLib/NormalForm/StandardBestResponse.lean)
  (`StrategicGame.isNashEquilibrium_eq_of_isStandard`). It exists if and only if $g(y)\le y$ for some $y$, and
  best-response play converges to it (`StrategicGame.tendsto_iterate_of_isStandard`). Bounded actions always give
  exactly one equilibrium. The [fixed-point theorem](GameTheoryLib/MathlibExtras/StandardFunction.lean) does not
  assume continuity.
- [x] **Prove that supermodular games have a greatest and a least pure equilibrium.** Action sets are
  [compact lattices](GameTheoryLib/NormalForm/Supermodular.lean), and payoffs are upper semicontinuous in the own
  action (`IsSupermodular.exists_isGreatest_isNashEquilibrium`, `IsSupermodular.exists_isLeast_isNashEquilibrium`).
  The greatest equilibrium rises if payoffs reward higher actions more
  (`IsSupermodular.exists_isNashEquilibrium_ge`). Two-player submodular games also have a pure equilibrium, but
  [three players](GameTheoryLib/Examples/NormalForm/CyclicSubmodular.lean) can have none.
- [x] **Solve the [water-filling](GameTheoryLib/MathlibExtras/WaterFilling.lean) problem.** For a nonempty finite
  set of channels with $\alpha_i>0$ and a positive budget, the unique maximizer of
  $`\sum_i\log(\alpha_i+x_i)`$ is $`x_i=\max(\nu-\alpha_i,0)`$ (`isMaxOn_sum_log_iff_exists`).

**Examples.** In [energy-efficient power control](GameTheoryLib/Examples/NormalForm/PowerControl.lean), assume positive
gains, rates and noise power, with efficiency peaking at $\beta$ as in `IsPeak`. Without power limits, $K\ge 1$ users
have an equilibrium if and only if $(K-1)\beta<1$. With positive limits there is exactly one equilibrium. In
[power allocation over parallel channels](GameTheoryLib/Examples/NormalForm/PowerAllocation.lean) with positive gains
and noise powers, the equilibria are exactly the maximizers of a concave potential. With positive budgets and at
least one channel, each user's best response is given by water-filling.
[Price competition](GameTheoryLib/Examples/NormalForm/PriceCompetition.lean)
with substitutes is supermodular.

**Plan & Read.** [Implementation plan](plans/2K.md). `[LT11]` §§2.2.4, 2.3.2, 7.3 and 8.2–8.3 with the
[errata](plans/LT11-errata.md), `[BV04]` Example 5.2.

---

## 3 Dynamic games

Develop finite-horizon, discrete-time games. State who observes each move.
Prove verification theorems for proposed policies on general action spaces,
then use stronger hypotheses when constructing optimal policies.

### 3A Dynamics and information structures

- [x] **Show that finer observations preserve worst-case guarantees.**
  If a controller can keep the cost at most $c$ against every adversary
  policy, it [can still guarantee](GameTheoryLib/Dynamic/Guarantees.lean) $c$
  (`Refinement.canGuarantee`) when it can recover the old signal from the new one.
  The adversary keeps the same information and move order (`AdversaryObservation`).

In [`Dynamic/Defs.lean`](GameTheoryLib/Dynamic/Defs.lean), at time $t$ the `History`
contains the current state and the preceding $t$ state and joint-action pairs.
The `trajectory` follows $x_{t+1}=f_t(x_t,a_t)$, and `totalCost` sums
$\sum_{t<T}\ell_t(x_t,a_t)+g(x_T)$ (reducing to $g(x_0)$ when $T=0$).

In [`Dynamic/Observation.lean`](GameTheoryLib/Dynamic/Observation.lean),
for fixed $x_0$, `openLoop` uses time alone, `outputFeedback` reads a sensor,
`stateFeedback` observes the state, and `fullHistory` observes the full history.
In each case a `Refinement` decoder $d_t$ recovers the coarse signal from the fine one.
The lifted policy $p_t\circ d_t$ reproduces every trajectory prefix (`Refinement.trajectory_lift`)
against each fixed adversary policy without finiteness or attainment.
For finite nonempty policy spaces, the upper security value cannot increase (`Refinement.upperValue_le`).

**Example.** In [sign cancellation](GameTheoryLib/Examples/Dynamic/SignCancellation.lean)
the first disturbance sets the state to either sign and the controller must
choose the opposite sign on the second move. For each fixed open-loop plan,
the disturbance can match its second sign, whereas one feedback law cancels
both signs; the optimal worst-case cost drops strictly from 1 to 0.

**Plan & Read.** [Implementation plan](plans/3A.md). `[BO99]` ch. 5 and Bertsekas & Rhodes (1973).

### 3B Minimax dynamic programming

- [x] **Verify and construct optimal state feedback.** Both players observe
  the state. The controller moves first and the disturbance sees the control.
  For finite nonempty action types and linearly ordered costs, the
  [backward recursion](GameTheoryLib/Dynamic/Minimax.lean) (`minimaxValue`) takes
  the upper value of each `continuationGame`. It starts at $V_T=g$ and satisfies

```math
V_t(x)=\min_u\max_w\{\ell_t(x,u,w)+V_{t+1}(f_t(x,u,w))\}.
```

The [cost to go](GameTheoryLib/Dynamic/Defs.lean) starts at any history and agrees
at time zero with the forward trajectory sum (`costToGo_zero`).
For preordered costs with left-monotone addition, backward induction verifies
an upper bound for a proposed control (`costToGo_le_of_control`)
and a lower bound for a proposed response (`le_costToGo_of_response`)
on arbitrary action spaces.

For finite nonempty action types and linearly ordered costs, classical choice
selects `minimaxControl` and `worstResponse`. After every history
ending at $(t,x)$, one controller keeps the cost at most $V_t(x)$
(`costToGo_minimaxControl_le`) and one response forces at least $V_t(x)$
(`minimaxValue_le_costToGo_worstResponse`), characterizing achievable bounds
(`canGuarantee_iff_minimaxValue_le`) even for infinite state spaces.

With simultaneous moves, suppose the two feedback actions form a saddle
of each continuation game with cost $V_t(x)$ and $V_T=g$. The bounds hold
against history-dependent deviations after every history (`IsFeedbackSaddle`,
`isFeedbackSaddle_of_stageSaddle`) and give a full-horizon saddle
(`isSaddlePoint_of_stageSaddle`) on unbounded action spaces, ready for
[4B](#4b-zero-sum-lq-games-and-disturbance-attenuation).

**Example.** In [`Examples/Dynamic/Minimax.lean`](GameTheoryLib/Examples/Dynamic/Minimax.lean),
with zero stages the initial state determines the terminal cost; with one stage
of matching pennies, a disturbance observing the control forces 1A's upper value 1,
while reversing the moves gives the lower value 0 (`move_order_gap`).

**Plan & Read.** [Implementation plan](plans/3B.md). `[Ber17]` §1.6 and `[BO99]` Corollary 6.2.

### 3C Feedback Nash equilibria

- [x] **Verify a non-zero-sum equilibrium after every history.** Players
  observe the public state and move simultaneously. In
  [`Dynamic/FeedbackNash.lean`](GameTheoryLib/Dynamic/FeedbackNash.lean), a proposed feedback
  profile $p_t(x)$ is Nash in every subgame (`IsFeedbackNash`, `isFeedbackNash_of_stageNash`)
  if it is Nash in each `stageGame` and realizes the proposed continuation costs. For each player $i$, set

$$
Q_{i,t}(x,a)=\ell_{i,t}(x,a)+V_{i,t+1}(f_t(x,a)).
$$

Assume $V_{i,T}=g_i$ and $Q_{i,t}(x,p_t(x))=V_{i,t}(x)$ at every time
and state. These equalities alone [identify the remaining costs](GameTheoryLib/Dynamic/Defs.lean)
(`costToGo_eq_of_feedback`). For the Nash comparison, costs are preordered
with left-monotone addition; no player, state, or action set needs to be finite.

A unilateral change of policy (`profileRule_update`) replaces
only that player's action at each history. The deviator pays at least $V_{i,t}(x)$
(`le_costToGo_of_stageNash`) even when using the entire past, establishing
feedback Nash optimality including after off-path histories.

- [x] **Prove that feedback equilibria exist.** If the stage games have Nash equilibria for all costs to
  go, then [backward induction](GameTheoryLib/Dynamic/Existence.lean) gives a feedback Nash equilibrium
  (`exists_isFeedbackNash`). It is enough to consider costs to go with a property that each step keeps
  (`exists_isFeedbackNash_of_mem`). The same is true for feedback saddles (`exists_isFeedbackSaddle_of_mem`).
  If only one player moves at a time and all players have finitely many actions, then no assumption on the
  stage games is needed (`exists_isFeedbackNash_of_mover`).

**Example.** In [backup power](GameTheoryLib/Examples/Dynamic/BackupPower.lean),
either user can prevent an outage for 1. In the initial open-loop equilibrium (`plan_nash`),
Row maintains and neither schedules a repair; after an off-path outage, Row can
cut cost from 4 to 2 (`plan_not_nash_at_outage`). The feedback rule adds the
repair and is Nash after every history (`feedback_nash`).

**Plan & Read.** [Implementation plan](plans/3C.md). `[BO99]` §§6.2.1–6.2.2, Theorem 6.6, and §6.3, and `[MSZ20]` Theorem 7.9.

### 3D Reachability and invariance

- [x] **Characterize the states from which safety can be enforced.**
  The controller observes the state and moves first. The disturbance
  sees the full history and the current control. For nonempty action
  types, the [backward recursion](GameTheoryLib/Dynamic/Reachability.lean)
  (`canReachSafely_iff_of_recursion`) characterizes exactly when one state
  policy works against every response.

For $x^+=f(x,u,w)$ the [controlled predecessor](GameTheoryLib/Dynamic/Invariance.lean)
(`Invariance.controlledPre`) is $`\mathrm{Pre}(K)=\{x\mid\exists u\,\forall w,\ f(x,u,w)\in K\}`$.
The `safetySet` and `reachSet` iterations satisfy

```math
\begin{aligned}
K_0 &= S, & K_{n+1} &= S\cap\mathrm{Pre}(K_n),\\
R_0 &= G, & R_{n+1} &= G\cup(S\cap\mathrm{Pre}(R_n)).
\end{aligned}
```

From $K_n$ the controller can stay safe through time $n$ (`CanStaySafe`, `mem_safetySet_iff`).
For $G\subseteq S$, membership in $R_n$ means the controller can reach $G$ by time $n$
while staying safe through arrival (`CanReachSafely`, `mem_reachSet_iff`).
Every controlled invariant subset of $S$ survives every safety round.
For finite $S$ the sets stabilize within $|S|$ rounds (`Invariance.safetySet_stabilizes`)
at the greatest such subset (`Invariance.isGreatest_safetySet`), even when the state space is infinite.

In [`Dynamic/InvariantCover.lean`](GameTheoryLib/Dynamic/InvariantCover.lean),
a memoryless encoder and decoder can preserve $S$ with $k\ge1$ noiseless messages
(`Invariance.CanMaintainWith`) exactly when $k$ actions cover $S$ (`Invariance.canMaintainWith_iff_cover`):
$S\subseteq\bigcup_{j<k} C_{u_j}$, where $`C_u=\{x\in S\mid\forall w,\ f(x,u,w)\in S\}`$
(`Invariance.safeRegion`). Reusing the same [encoder and decoder at every step](GameTheoryLib/Dynamic/Reachability.lean)
(`trajectory_mem_of_invariant_code`) keeps the entire trajectory in $S$.

**Example.** In [integer sign invariance](GameTheoryLib/Examples/Dynamic/SignInvariance.lean)
($x^+=x+u+w$ with $`S=U=W=\{-1,1\}`$), each action protects only the opposite sign:
one message fails (`one_message_fails`) and two suffice (`two_messages_suffice`)
via $u=-x$. Both signs stay safe at every horizon, but the controller cannot force
a safe visit to the other sign (`reachSet_singleton`).

**Plan & Read.** [Implementation plan](plans/3D.md). `[BM15]` chs. 4–5 and `[TRZ19]` §§4.1 and 6.2.

---

## 4 Quadratic and decentralized games

Construct feedback laws for linear-quadratic (LQ) games under `Dynamic/LQ/`
(with static quadratic saddles in `NormalForm/ZeroSum/{Quadratic,StateQuadratic}.lean`) and use
Phase 3 to verify them. The independent static team theorem in 4D
(`Information/Teams/`) uses convex optimization on a product of decision rules.

### 4A Quadratic games

- [x] **Certify quadratic equilibria by completing the square.** In
  [`MathlibExtras/QuadraticOptimization.lean`](GameTheoryLib/MathlibExtras/QuadraticOptimization.lean),
  completing the square (`complete_square`, `complete_square_of_mulVec_add_eq_zero`)
  characterizes global minimizers of symmetric positive semidefinite quadratics
  by `H *ᵥ uStar + b = 0` (`isGlobalMin_quadratic_iff_mulVec_add_eq_zero`),
  establishes uniqueness (`existsUnique_isGlobalMin_quadratic`) and minimum value
  $c - b^\top H^{-1} b$ (`min_le_quadratic_of_posDef`, `min_lt_quadratic_of_posDef`)
  when $H \succ 0$, provides the concave maximization dual, and certifies
  unboundedness in indefinite directions.

In [`MathlibExtras/SchurComplement.lean`](GameTheoryLib/MathlibExtras/SchurComplement.lean),
`IsUnit`-based Schur complement equivalences and block inverses prove that
$S + M^\top R^{-1} M \succ 0$ (`posDef_schurComplement_right`) and
$`K = \begin{pmatrix} R & M \\ M^\top & -S \end{pmatrix}`$ is invertible
(`isUnit_fromBlocks_neg`, `inv_fromBlocks_neg`) whenever $R \succ 0$ and
$S \succ 0$, alongside polarization extensionality for symmetric matrices
(`isSymm_ext_dotProduct_mulVec`).

In [`NormalForm/ZeroSum/Quadratic.lean`](GameTheoryLib/NormalForm/ZeroSum/Quadratic.lean),
`QuadraticGame` formalizes $J(u,w) = u^\top R u - w^\top S w + 2 u^\top M w + 2 r^\top u + 2 s^\top w + c$.
For $R, S \succeq 0$, saddle points coincide with solutions of the linear
stationarity system (`isSaddlePoint_iff_stationarity`), covering singular
boundaries. For $R, S \succ 0$, the unique saddle point (`existsUnique_isSaddlePoint`,
`isSaddlePoint_iff`) satisfies the Schur-complement elimination formulas
(`saddleCol_eq_schurComplement`, `saddleRow_eq_neg_inv`) with saddle value
$c + r^\top u^\star + s^\top w^\star = c - \binom{r}{s}^\top K^{-1}\binom{r}{s}$
(`cost_saddleRow_saddleCol`, `cost_saddleRow_saddleCol_eq_sub_inv`). In
[`NormalForm/ZeroSum/StateQuadratic.lean`](GameTheoryLib/NormalForm/ZeroSum/StateQuadratic.lean),
for state-parameterized games (`StateQuadraticGame`), `rowGain` and `colGain` give
linear feedback saddle laws (`isSaddlePoint_gains`), `valueMatrix` gives a
symmetric quadratic value form (`isSymm_valueMatrix`,
`cost_gains_eq_dotProduct_valueMatrix`, `cost_gains_eq_toQuadraticForm'`), and
`posSemidef_valueMatrix_of_nonneg_zero` preserves positive semidefiniteness for
4B's Riccati backward recursion.

**Example.** In [`Examples/NormalForm/QuadraticSaddle.lean`](GameTheoryLib/Examples/NormalForm/QuadraticSaddle.lean),
the unconstrained scalar game $(x + u + w)^2 + \rho u^2 - \gamma^2 w^2$
($\rho > 0$) has a unique saddle point for $\gamma^2 > 1$
(`isSaddlePoint_iff_of_one_lt_sq`, `cost_saddle_of_one_lt_sq`), retains the
unique boundary saddle $(-x, \rho x)$ with value $\rho x^2$ at the affine
threshold $\gamma^2 = 1$ (`isSaddlePoint_iff_of_sq_eq_one`, `cost_boundary`),
and is unbounded above in $w$ with no saddle for $\gamma^2 < 1$
(`not_bddAbove_of_sq_lt_one`, `no_saddle_of_sq_lt_one`), giving
`exists_saddle_iff` ($\iff 1 \le \gamma^2$).

**Plan & Read.** [Implementation plan](plans/4A.md). `[BB95]` ch. 2 and `[BO99]` §4.3.
*Reuse in 4B and 4C.* Coordinate vectors use `m → ℝ` with `[Fintype m]`.
4B uses `StateQuadraticGame` and its saddle gains. For 4C,
[`isGlobalMin_affine_quadratic_iff`](GameTheoryLib/MathlibExtras/QuadraticOptimization.lean)
reduces a quadratic plus the cost of an affine next state to
`isGlobalMin_quadratic_iff_mulVec_add_eq_zero`.

### 4B Zero-sum LQ games and disturbance attenuation

- [x] **Derive a finite-horizon Riccati recursion and verify a linear feedback
  saddle.** [`ZeroSumLQGame`](GameTheoryLib/Dynamic/LQ/ZeroSum/Defs.lean) uses
  $x^+=A_tx+B_tu+D_tw$ and simultaneous state feedback. The controller
  minimizes $`\|z_t\|^2-\gamma^2\|w_t\|^2`$ plus continuation cost, where
  $`\|z_t\|^2=x_t^\top Q_tx_t+u_t^\top R_tu_t`$. The disturbance maximizes it.
  Starting with $P_T=Q_T$, `WellPosed` requires $\gamma>0$, $Q_s\succeq0$
  for all $s$, $R_t\succ0$ and $\gamma^2I-D_t^\top P_{t+1}D_t\succ0$
  at each decision.

The [Riccati proof](GameTheoryLib/Dynamic/LQ/ZeroSum/Riccati.lean) identifies the
continuation game with 4A's `StateQuadraticGame`. It proves invertibility of
$\Lambda_t$ and derives the update $P_t=Q_t+A_t^\top P_{t+1}\Lambda_t^{-1}A_t$
from the static value matrix (`riccati_eq_valueMatrix`). Each $P_s$ is
symmetric positive semidefinite (`posSemidef_riccati`). The closed forms
`controlGain_eq` and `disturbanceGain_eq` give the two linear laws.

[Verification](GameTheoryLib/Dynamic/LQ/ZeroSum/Verification.lean) applies 3B after
every history (`isFeedbackSaddle`, `costToGo_eq`) and from every initial state
(`isSaddlePoint`). Even when the disturbance sees the current control, the
controller guarantees
$`\sum_{t<T}\|z_t\|^2+x_T^\top Q_T x_T\le\gamma^2\sum_{t<T}\|w_t\|^2+x_0^\top P_0 x_0`$
(`energy_add_terminal_le`). Dropping the terminal cost gives `outputEnergy_le`
and starting from rest gives the finite-horizon $H_\infty$ bound (`hinf_bound`).

- [x] **Prove that the game is solvable for large $\gamma$.** If $Q_s\succeq0$ and $R_t\succ0$, then
  `WellPosed` [holds](GameTheoryLib/Dynamic/LQ/ZeroSum/Existence.lean) for all large $\gamma$
  (`eventually_wellPosed`). So a feedback saddle and an attenuating controller exist without a condition on
  the recursion (`eventually_exists_isFeedbackSaddle`, `eventually_exists_attenuation`).

**Example.** For [two scalar stages](GameTheoryLib/Examples/Dynamic/ScalarLQ.lean)
with $x^+=x+u+w$, $Q_0=0$ and all remaining weights one, the strict test
holds iff $\gamma^2>c=1+\sqrt{2}/2$ for $\gamma>0$ (`wellPosed_iff`).
At equality the first disturbance curvature vanishes. The first-stage
saddle $(-x,x/c)$ still has value $x^2$ (`boundary_saddle`). Below the threshold
every causal controller faces unbounded total cost (`not_bddAbove_of_lt`). Including terminal
energy, the exact achievable levels from rest are $\gamma\ge\sqrt c$
(`canGuarantee_iff`).

**Plan & Read.** [Implementation plan](plans/4B.md). `[BB95]` §§3.2.2, 3.2.4,
3.3.1–2, Theorem 3.2 and equations (3.27)–(3.28), (3.37).

*Reuse in 4C.* Both recursions use `Fin.reverseInduction` and
`DynamicGame.costToGo_eq_of_feedback`. The invertibility proof for a
single saddle matrix depends on the zero-sum structure.

### 4C Non-zero-sum LQ games

- [x] **Construct a two-player feedback Nash equilibrium.**
  [`NashLQGame`](GameTheoryLib/Dynamic/LQ/Nash/Defs.lean) models simultaneous
  controls in $x^+=A_tx+B_{1,t}u_1+B_{2,t}u_2$. Each player pays a separate
  quadratic cost on the state and both efforts. Starting at $P_{i,T}=Q_{i,T}$,
  `WellPosed` requires symmetric weights, positive definite own-action
  blocks $H_i=R_{ii}+B_i^\top P_{i,t+1}B_i$ and an invertible joint
  response matrix $\Phi$ at every decision.

The [coupled Riccati proof](GameTheoryLib/Dynamic/LQ/Nash/CoupledRiccati.lean)
identifies stage Nash profiles with the stacked stationarity equations
even for semidefinite own-action blocks (`isNashEquilibrium_iff_stationarity`).
The off-diagonal blocks $B_i^\top P_{i,t+1}B_j$ need not be transposes of one another.
Under `WellPosed`, $`\Phi K=[B_i^\top P_{i,t+1}A]_i`$ gives the unique
stage Nash actions $u_i=-K_ix$ (`isNashEquilibrium_stageGame_iff`).
For $F=A-B_1K_1-B_2K_2$ the update
$P_{i,t}=Q_{i,t}+\sum_j K_j^\top R_{ij,t}K_j+F^\top P_{i,t+1}F$
preserves symmetry (`isSymm_riccati`).

[Verification](GameTheoryLib/Dynamic/LQ/Nash/Verification.lean) identifies
each remaining cost with $x^\top P_{i,t}x$ (`costToGo_eq`). Phase 3C then
rules out improvements by arbitrary unilateral history-dependent policies
after every history (`le_costToGo`, `isFeedbackNash`).

- [x] **Prove that the recursion is solvable in common cases.** Let the state weights and the
  cross weights be positive semidefinite and the own effort weights positive definite. Then
  [only the joint invertibility remains](GameTheoryLib/Dynamic/LQ/Nash/Existence.lean). It holds
  for a scalar state, for two equal costs, and when the effort weights are multiplied by a large
  number. In [a game with a planar state](GameTheoryLib/Examples/Dynamic/PlanarLQNash.lean) it
  fails, and there is no feedback Nash equilibrium.

**Example.** In [the scalar game](GameTheoryLib/Examples/Dynamic/ScalarLQNash.lean)
with $x^+=x+u_1+u_2$ and costs $r_i u_i^2+(x^+)^2$ for $r_i>0$, the gains
are $(r_2,r_1)/(r_1r_2+r_1+r_2)$. Both unilateral bounds are explicit
(`row_deviation`, `col_deviation`). Prices $(1,2)$ give gains $(2/5,1/5)$
and costs $(8/25,6/25)x^2$. The [consumer tests](tests/Examples/DynamicConsumer.lean)
also show that at zero prices both own blocks are identities while the
joint system is singular.

**Plan & Read.** [Implementation plan](plans/4C.md). `[BO99]` §6.2.2,
Theorem 6.6, Corollary 6.1, (6.17a–c) and Remarks 6.4–6.5.

*Notes for 4D.* A unilateral minimum supplies a first-order inequality for
one decision rule. In a team, summing those inequalities uses a common
objective and joint convexity. The affine quadratic lemma can handle the
individual minimizations in the estimation example.

### 4D Decentralized teams

- [x] **Prove finite-signal Radner optimality.**
  [`StaticTeam`](GameTheoryLib/Information/Teams/Defs.lean) gives each agent a
  private observation and a set of admissible rules. Person-by-person
  optimality is Nash equilibrium of the constrained game paying $-J$.
  [`isPersonByPersonOptimal_iff_isTeamOptimal`](GameTheoryLib/Information/Teams/Radner.lean)
  proves equivalence with global optimality for a jointly convex expected cost
  differentiable within the feasible product at the candidate. The
  [product minimum lemma](GameTheoryLib/MathlibExtras/FirstOrder.lean) adds
  the directional inequalities along feasible unilateral segments.

**Examples.** [Quadratic estimation](GameTheoryLib/Examples/Information/TeamEstimation.lean)
reduces to a diagonal quadratic for each agent and gives the conditional
equations on positive-mass signals. For two fair bits, unit effort prices
and $\theta=4y_1+4y_2-1$, the unique rules $2y_i$ attain cost $7$.
For the [cost](GameTheoryLib/Examples/Information/NonconvexTeam.lean) $(ab-1)^2$, the smooth,
separately convex cost stays at $1$ under any unilateral move from zero,
but $(1,1)$ achieves $0$.

**Plan and reading.** [Plan and notes for 5D](plans/4D.md) ·
[Consumer tests](tests/InformationConsumer.lean) · [Blueprint §7.1](blueprint/src/chapters/07-information.tex) ·
`[YB13]` §§2.2, 2.6.1, Lemma 2.6.1 and Theorem 2.6.3, following `[Rad62]`.

---

## 5 Stochastic and repeated games

Subphases 5A–5C and 5F–5H belong to `Repeated/`. Phase 5D lives in
[`Information/Experiments/`](GameTheoryLib/Information/Experiments.lean).
Phase 5E lives in [`Information/Communication/`](GameTheoryLib/Information/Communication.lean).
The shared [Ionescu–Tulcea layer](GameTheoryLib/MathlibExtras/TrajectoryMeasure.lean)
constructs the law of infinite sequences from finite prefixes. 5B also uses its
one-step integral rule, for vector payoffs.

### 5A Stochastic games

- [x] **Prove Shapley's theorem for finite discounted zero-sum games.**
  In the [observed-state model](GameTheoryLib/Repeated/Stochastic/Defs.lean), actions
  are simultaneous and $0\le\beta<1$. Applying 1C to each matrix
  $c(s,u,w)+\beta\sum_{s'}P(s'\mid s,u,w)V(s')$ gives a
  [sup-norm contraction with a unique fixed point](GameTheoryLib/Repeated/Stochastic/Shapley.lean).
  The [discounted tail bound](GameTheoryLib/Repeated/Stochastic/Discounted.lean)
  holds pathwise and in expectation. At the fixed point, any statewise
  mixed saddle selection [secures the value](GameTheoryLib/Repeated/Stochastic/Optimality.lean)
  from every state against arbitrary history-dependent opponents
  (`stationary_guarantees`, `exists_stationary_saddle`).

**Example.** In [two-state matching pennies with exit](GameTheoryLib/Examples/Repeated/TwoState.lean),
fair play costs $1/(2(1-\beta))$ and exit costs one. Above $\beta=1/2$,
every optimal strategy must exit immediately in the active state.

**Plan and reading.** [Implementation plan and notes for 5B](plans/5A.md) ·
[Consumer tests](tests/RepeatedConsumer.lean) · `[Sol22]` ch. 5 and `[Sha53]` Theorems 1–2.

### 5B Approachability

- [x] **Prove Blackwell's approachability criterion.** In a finite game with simultaneous moves and
  observed vector payoffs, a nonempty closed convex target is
  [approachable](GameTheoryLib/Repeated/Approachability/Basic.lean) if and only if every opponent
  mixture has a response whose expected payoff lies in the target
  (`isApproachable_iff_isResponsive`). In infinite dimension, the target must be complete.

The [response condition](GameTheoryLib/Repeated/Approachability/Response.lean) holds exactly when the
first player can keep the expected payoff in every half-space that contains the target
(`isResponsive_iff_forall_halfspace`). In that case a
[steering strategy](GameTheoryLib/Repeated/Approachability/Steering.lean) gives
$`\mathbb E\,d(\bar g_T,S)^2\le 4M^2/T`$ against every opponent, where $M$ is the diameter of the
payoffs (`exists_forall_integral_sq_infDist_le`). The average payoff then converges to the target almost
surely, at a speed that does not depend on the opponent (`Approaches.ae_tendsto`).

A target that is not convex is approachable if it is a
[B-set](GameTheoryLib/Repeated/Approachability/BSet.lean) (`IsBSet.isApproachable`). For nonempty
complete convex targets, the B-sets are exactly the approachable sets (`isApproachable_iff_isBSet`).

**Examples.** In a [planar game](GameTheoryLib/Examples/Repeated/PlanarTargets.lean), the target
$x+y\ge c$ is approachable if and only if $c\le1/2$. A
[B-set of three points](GameTheoryLib/Examples/Repeated/TruncatedTarget.lean) stops being a B-set
when it is cut to a ball that contains the payoffs, although the rest is still approachable.

**Plan & Read.** [Implementation plan](plans/5B.md) and
[notes on the textbook proof](plans/MSZ20-errata.md). `[MSZ20]` ch. 14 (historical: `[Bla56]`).

### 5C No-regret learning

- [x] **Connect external regret to equilibrium.** For losses in $[0,1]$
  on a finite nonempty action set, [Hedge](GameTheoryLib/Repeated/NoRegret/Hedge.lean)
  has regret at most $\log |A|/\eta+\eta T/8$ for every $\eta>0$.
  Tuning gives $\sqrt{T\log |A|/2}$ when $T>0$ and $|A|>1$.
  In a finite game with independent draws within each round, the
  [empirical joint law](GameTheoryLib/Repeated/NoRegret/Defs.lean) is an
  $\varepsilon$-[coarse correlated equilibrium](GameTheoryLib/NormalForm/Correlated.lean)
  [exactly when](GameTheoryLib/Repeated/NoRegret/CoarseCorrelated.lean) every player's average external regret is at most $\varepsilon$
  (`isApproxCCE_empirical_iff`). In zero-sum games the
  [empirical saddle gap](GameTheoryLib/Repeated/NoRegret/ZeroSum.lean)
  equals the sum of both average regrets (`mixedSaddleGap_empirical_eq`).

**Example.** In [matching pennies](GameTheoryLib/Examples/Repeated/NoRegret.lean)
each iterate of the four-step cycle has gap one. After any positive number
of periods both regrets vanish and the marginals form the fair saddle.
Two tuned Hedge learners have empirical gap at most $\sqrt{2\log 2/T}$.

**Plan and reading.** [Implementation and reuse notes](plans/5C.md) ·
[Consumer tests](tests/RepeatedConsumer.lean) · [Blueprint §6.5](blueprint/src/chapters/06-stochastic.tex) ·
`[CBL06]` Theorem 2.2 and §§7.3–7.4.

### 5D Information-theoretic games

- [x] **Prove the garbling direction of Blackwell's comparison of experiments.**
  [Experiments and randomized rules](GameTheoryLib/Information/Experiments/Defs.lean)
  have finitely supported rows on arbitrary alphabets.
  [Simulating the garbling before acting](GameTheoryLib/Information/Experiments/Blackwell.lean)
  preserves the action law in every state. Hence the garbled experiment's
  attainable risk set is a subset of the original one, and neither optimal
  Bayes nor minimax risk decreases. Point-mass channels recover
  [3A's decoder lift](GameTheoryLib/Dynamic/Observation.lean) at a fixed time.
- [x] **Prove the converse for finitely many states and signals.** If one experiment has at most
  the [Bayes risk of another](GameTheoryLib/Information/Experiments/BlackwellConverse.lean) for
  every loss, under one prior with full support, then the second is a garbling of the first.

**Example.** For a fair bit with zero-one loss, copying a
[binary symmetric sensor](GameTheoryLib/Examples/Information/BinarySensor.lean)
minimizes both average and worst-case error. A second channel changes both
optima from $\varepsilon$ to $\varepsilon+\eta(1-2\varepsilon)$ for
$\varepsilon,\eta\in[0,1/2]$. The increase is strict if
$\varepsilon<1/2$ and $\eta>0$.

**Plan and reading.** [Implementation and reuse in 5E](plans/5D.md) ·
[Consumer tests](tests/InformationConsumer.lean) · [Blueprint §7.2](blueprint/src/chapters/07-information.tex) ·
`[PW25]` §§28.1, 28.3, 33.7 and `[YB13]` §4.3, following `[Bla53]`.
Capacity saddle points (`[PW25]` §5.2) remain a [further direction](ROADMAP.md#further-directions).

### 5E Strategic communication games

- [x] **Find the value of Bayesian persuasion.** A sender commits to an
  [experiment](GameTheoryLib/Information/Experiments/Defs.lean) about the state. A receiver with the same
  prior sees the signal and chooses a best action, and among several the best one for the sender.
  - The [posterior beliefs](GameTheoryLib/Information/Experiments/Posterior.lean) average to the prior
    (`IsPosterior.iConvexComb_eq`). Conversely, every way to write the prior as an average of beliefs
    comes from an experiment (`exists_isPosterior_id`).
  - The best payoff of the sender is the
    [concave envelope](GameTheoryLib/MathlibExtras/ConcaveEnvelope.lean) of their
    [payoff as a function of the belief](GameTheoryLib/Information/Communication/Persuasion.lean)
    (`expectedSenderPayoff_le`, `exists_expectedSenderPayoff_eq`). An optimal experiment recommends an
    action, and at most as many actions as there are states.
- [x] **Compare with cheap talk.** Without commitment, both players choose
  [rules](GameTheoryLib/Information/Communication/CheapTalk.lean), and in an equilibrium neither gains by
  a change. There is always a babbling equilibrium (`IsBestResponse.isCheapTalkEquilibrium`). No
  equilibrium gives the sender more than the best experiment
  (`IsCheapTalkEquilibrium.le_concaveEnvelope`).

**Examples.** A [prosecutor](GameTheoryLib/Examples/Information/Prosecutor.lean) chooses an investigation,
and the judge convicts if guilt is at least as likely as innocence. If the accused is guilty with
probability $x<1/2$, the judge convicts with probability $2x$ under the best investigation, $x$ if the
truth comes out, and $0$ without an investigation. In the example with
[biased advice](GameTheoryLib/Examples/Information/BiasedAdvice.lean), the sender cannot reveal the state,
but a partial message is an equilibrium and helps both players. A sender can have
[good news](GameTheoryLib/Examples/Information/UnsharedNews.lean) to share and still gain from no experiment.

**Plan and reading.** [Implementation plan](plans/5E.md) · [Notes on the paper](plans/KG11-errata.md) ·
[Consumer tests](tests/InformationConsumer.lean) · `[KG11]`, `[CS82]`, and `[ALB17]`.

---

### 5F Regularized learning in games

- [x] **Show when learning leads to an equilibrium.** Each player adds scaled payoff
  gradients to a score and plays the [mirror map](GameTheoryLib/MathlibExtras/MirrorMap.lean)
  of a strongly convex regularizer. This
  [dual averaging](GameTheoryLib/Repeated/NoRegret/DualAveraging.lean) has bounded regret for
  arbitrary payoff vectors (`sum_inner_le_fenchelCoupling`).
  [Hedge](GameTheoryLib/Repeated/NoRegret/EntropicHedge.lean) is the case of
  [negative entropy](GameTheoryLib/MathlibExtras/NegEntropy.lean) (`toLp_hedge_weights`).
  A set is [variationally stable](GameTheoryLib/MathlibExtras/VariationalInequality.lean) if
  the field points away from it. For payoff gradients such a set
  [consists of the Nash equilibria](GameTheoryLib/NormalForm/VariationalStability.lean).
  On a compact convex set with a continuous field, play
  [approaches every stable set](GameTheoryLib/Repeated/Learning/Convergence.lean) if
  $\sum_n\gamma_n=\infty$ and $\sum_n\gamma_n^2<\infty$ (`IsDualAveraging.tendsto_infDist`).
  If the field is strongly monotone, $n$ rounds with a suitable constant step give an average
  squared distance of order $1/\sqrt n$ (`IsDualAveraging.average_sq_norm_sub_le`).
  Stability for some positive player weights is enough, and the players
  [need not know the weights](GameTheoryLib/Repeated/Learning/Decentralized.lean).
  The maximizers of a concave differentiable potential are stable, so players
  [learn the pure Nash equilibria](GameTheoryLib/Repeated/Learning/Potential.lean).
- [x] **Extend potentials to mixed strategies.** The expected value of a weighted potential is a
  [potential of the mixed extension](GameTheoryLib/NormalForm/Potential/Mixed.lean) with the
  same weights.
- [x] **Learn in finite potential games.** The beliefs of every
  [fictitious play](GameTheoryLib/Repeated/Learning/FictitiousPlay/Potential.lean)
  are eventually an $\varepsilon$-equilibrium for each $\varepsilon>0$.

**Examples.** With [alternating payoffs](GameTheoryLib/Examples/Repeated/OnlineLinear.lean)
the bound exceeds the exact regret by at most $1/(2\eta)$ after every even number of rounds.
With [two actions](GameTheoryLib/Examples/Repeated/LogisticHedge.lean) Hedge is a logistic function.
[A square-root loss](GameTheoryLib/Examples/NormalForm/SquareRootLoss.lean) has a stable point
without monotonicity. Play converges in the
[coupled quadratic game](GameTheoryLib/Examples/Repeated/CoupledQuadraticLearning.lean), but not in
the [bilinear zero-sum game](GameTheoryLib/Examples/Repeated/BilinearDualAveraging.lean), whose
field is monotone but not strictly. In
[a game with two payoff scales](GameTheoryLib/Examples/Repeated/WeightedLearning.lean)
the equilibrium is stable only after weighting, and play still converges.
Firms in [Cournot competition](GameTheoryLib/Examples/Repeated/CournotLearning.lean)
learn the equilibrium quantities from their marginal profits.
In a [coordination game](GameTheoryLib/Examples/NormalForm/Coordination.lean) the uniform
equilibrium does not maximize the expected potential. The beliefs of
[a fictitious play](GameTheoryLib/Examples/Repeated/FictitiousPlay.lean) of this game
converge to it although the players never coordinate. If the players break a tie differently,
they agree forever; under Footnote 6's tie-breaking rule, every off-diagonal fictitious play
is uniquely forced into a period-4 cycle whose beliefs converge to the uniform equilibrium. A
[three-player game](GameTheoryLib/Examples/Repeated/FictitiousPlayStep.lean) shows that the constant in
bound (1.6) of `[MS96b]` is too small, and a
[2×2 utility transformation](GameTheoryLib/Examples/Repeated/FictitiousPlayTransform.lean)
disproves Remark 3's claim that FPPS is invariant under strictly increasing transformations.
All five numbered/named results and remarks of `[MS96b]` (including Lemma 1 and Miyasawa's
theorem for nondegenerate 2×2 games in
[Miyasawa.lean](GameTheoryLib/Repeated/Learning/FictitiousPlayTwoPlayer/Miyasawa.lean))
are mapped in [MondererShapley1996b.lean](GameTheoryLib/Papers/MondererShapley1996b.lean); see the
[errata and proof notes](plans/MS96b-errata.md).

**Plan and reading.** [Implementation notes](plans/5F.md) · [Consumer
tests](tests/RepeatedConsumer.lean) · [Blueprint §6.6](blueprint/src/chapters/06-stochastic.tex) ·
`[MZ19]` §§2–4 and 6, with [notes on (H3)](plans/MZ19-errata.md), which fails for [projections to a
disc](GameTheoryLib/Examples/Repeated/DiscProjection.lean), `[MS96]` Theorem 2.4 and Lemma 2.10, and
`[MS96b]` (complete journal map).

### 5G Stochastic games with any number of players

- [x] **Define the value of stationary policies and prove its one-step equations.**
  In the [payoff-maximizing model](GameTheoryLib/Repeated/Stochastic/NPlayer/Defs.lean),
  all players see the state, act simultaneously and share one discount
  factor $0\le\beta<1$. Each player's
  [value](GameTheoryLib/Repeated/Stochastic/NPlayer/Value.lean) is a
  [discounted sum along a finite Markov chain](GameTheoryLib/MathlibExtras/DiscountedSum.lean).
  The one-step equations have no other solution (`value_eq`,
  `value_eq_of_auxiliary_eq`). The value is also the
  [expected discounted sum over infinite paths](GameTheoryLib/Repeated/Stochastic/NPlayer/Paths.lean),
  whose law comes from `Trajectory.law` (`discountedPayoff_stationary`).
- [x] **Characterize Nash policies.** Against stationary opponents, one deterministic
  stationary policy is a [best response](GameTheoryLib/Repeated/Stochastic/NPlayer/BestResponse.lean)
  from every first state, among all strategies that depend on the past
  (`exists_deterministic_bestResponse`). A policy is a Nash policy if and only if no action
  improves on it in one step (`isNashPolicy_iff_actionValue_le`).
- [x] **Prove that Nash policies exist.** Every game with finitely many players and states, and finite
  nonempty action sets, has a [Nash policy](GameTheoryLib/Repeated/Stochastic/NPlayer/Existence.lean) in stationary
  mixed actions (`exists_isNashPolicy`, Fink's theorem). The proof applies the lemma behind 7G and
  9A to one simplex per player and state.
- [x] **Find Nash policies without mixing in Markov potential games.** A
  [Markov potential](GameTheoryLib/Repeated/Stochastic/NPlayer/MarkovPotential.lean)
  changes exactly as the value of the player who changes their policy. Finite Markov
  potential games have a deterministic Nash policy
  (`IsMarkovPotential.exists_deterministic_nash`). There is a Markov potential if the
  actions do not move the state and every state game has a potential, or if the
  players' payoffs differ only by constants.
- [x] **Relate stationary policies to Nash policies.** The
  [policy gradient](GameTheoryLib/Repeated/Stochastic/NPlayer/PolicyGradient.lean)
  is the expected discounted number of visits times the value of the action. It is the
  derivative of the value, and of a Markov potential. If no linearized gain exceeds
  $\varepsilon$, the policy is $D\varepsilon/(1-\beta)$-Nash
  (`IsApproxStationary.isApproxNashPolicy`). Here $D$ compares the visits from every first
  state with the law of the first state.
- [x] **Prove a rate for independent gradient play.** A Markov potential is
  [linear up to a quadratic error](GameTheoryLib/Repeated/Stochastic/NPlayer/Smoothness.lean)
  with constant $L=(1+\beta)R\sum_i|A_i|/(1-\beta)^3$. If all players take
  [projected steps](GameTheoryLib/Repeated/Stochastic/NPlayer/GradientPlay.lean) of size $1/L$
  along their own gradients, one of the first $T$ policies is $\varepsilon$-Nash, with $T$ of order
  $1/\varepsilon^2$ (`IsMarkovPotential.exists_isApproxNashPolicy_gradientPlay`). This holds for
  the best round and exact gradients. Theorem 3 of `[ZRL24]` also states that the gains tend to zero,
  without a rate. This is not proved here.

The rate is a known result: Theorem 3 of `[ZRL24]` bounds the average of the squared gains.
The proof here uses no derivatives. It corrects the constants in `[LOPP22]`, see the
[errata and proof notes](plans/LOPP22-errata.md):

- Lemma 4.2 needs the factor $\sqrt{2|S|}$ instead of $\sqrt{|S|}$, and $D$ must cover every
  first state, not only a random one.
- The smoothness constant of Lemma 4.4 has a factor $\beta$ that should not be there. The
  constant is too small for $\beta\le1/10$.
- Theorem 4.5 inherits these constants.

**Examples.** [Two players prefer opposite states](GameTheoryLib/Examples/Repeated/OpposingStates.lean)
and the state changes when their actions differ. If the state never changes, one
player collects $2/(1-\beta)$ and the other nothing. One player who mixes equally
in every state fixes all values. Every state game has a potential, but for $\beta>0$ no
deterministic policy is a Nash policy, so there is no Markov potential and Fink's theorem needs mixing.
A [policy with one mistake](GameTheoryLib/Examples/Repeated/OneMistake.lean) shows that both changes
to Lemma 4.2 are needed. In [repeated coordination](GameTheoryLib/Examples/Repeated/CoordinationPlay.lean)
every valid smoothness constant is at least $1/(1-\beta)$. Gradient play that starts at equal
mixing stays there, at half of the largest value.

**Plan and reading.** [Implementation plan](plans/5G.md) ·
[Consumer tests](tests/RepeatedConsumer.lean) · [Blueprint §6.3](blueprint/src/chapters/06-stochastic.tex) ·
`[MSZ20]` §15.3.6 (historical: `[Fin64]`), `[LOPP22]` §§2–4, `[ZRL24]` §§2–3, Theorem 3 and Lemma 18, and `[AKLM21]` Lemmas 4.1 and D.3.

### 5H Repeated games with incomplete information

- [x] **Prove the theorem of Aumann and Maschler.** A state is drawn once from a finite set. The
  second player learns it, and the first player only knows its distribution $p$. In the
  [repeated zero-sum game](GameTheoryLib/Repeated/IncompleteInformation/Defs.lean) of this state, both
  players observe all actions, but the first player does not observe the costs. Let $u(p)$ be the value
  of the one-stage game with the average cost matrix.
  - The informed player can [guarantee](GameTheoryLib/Repeated/IncompleteInformation/Informed.lean) the
    [concave envelope](GameTheoryLib/MathlibExtras/ConcaveEnvelope.lean) $`\mathrm{cav}\,u(p)`$ in every
    number of stages (`concaveEnvelope_le_lowerValue`).
  - In $T$ stages, the uninformed player can
    [guarantee](GameTheoryLib/Repeated/IncompleteInformation/Uninformed.lean) every number above
    $`\mathrm{cav}\,u(p)+2M/\sqrt T`$, where $M$ is the diameter of the cost vectors (`upperValue_le`).
  - Hence the lower and upper values of the finite games
    [converge](GameTheoryLib/Repeated/IncompleteInformation/Value.lean) to $`\mathrm{cav}\,u(p)`$, and
    this is the uniform value (`tendsto_upperValue`, `isUniformValue_concaveEnvelope`).

The informed player draws a signal from a lottery that depends on the state. A
[single strategy](GameTheoryLib/Repeated/IncompleteInformation/Lottery.lean) without this lottery gives
the same law of the actions (`exists_strategy_integral_eq`).

**Example.** The first player pays $c$ if [both actions match the hidden
state](GameTheoryLib/Examples/Repeated/HiddenState.lean). For $c\ge0$ the uniform value is $`c\,p_0p_1`$, and
the informed player reaches it by ignoring the state. For $c\le0$ it is zero, and they reveal the state.

**Plan and reading.** [Implementation plan](plans/5H.md) · [Notes on the textbook](plans/MSZ20-errata.md) ·
[Consumer tests](tests/RepeatedConsumer.lean) ·
`[MSZ20]` §14.7 and Exercises 14.29, 14.30 and 14.33 (historical: `[AM95]`).

## 6 Extensive-form games

The [extensive-form pillar](GameTheoryLib/ExtensiveForm.lean) reduces trees
to strategic games and unfolds state-space games into trees. It imports
both `NormalForm/` and `Dynamic/` without reverse imports.

### 6A Game trees, information sets and normal-form reduction

- [x] **Finite game trees and the normal-form reduction.**
  [Game trees](GameTheoryLib/ExtensiveForm/Basic.lean) have finite chance
  moves, player-specific information sets with nonempty menus and real
  terminal payoffs. `GameTree.expectedPayoff_eq` identifies recursive evaluation
  with expectation over terminal histories in every subtree.
  [`ExtensiveGame.toNormalForm`](GameTheoryLib/ExtensiveForm/NormalForm.lean)
  preserves pure and independently mixed Nash equilibria in both directions.
  `mixedOutcome_weights` gives the product-weighted law of the leaf, and
  `mixedExtension_payoff` evaluates the mixed payoff against that law.
  [Implementation plan](plans/6A.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean).

**Example.** [Sequential entry deterrence](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
has exactly two pure Nash equilibria, entry with accommodation and staying
out against a threat to fight. The incumbent strictly prefers accommodation
in the continuation after entry.

**From 6A to 6B and 6C.** In 6B a sampled plan fixes one action per label
even on repeated visits. The recorded edges let us compare a player's
earlier information sets and choices along two paths. In 6C each subtree
accepts the original plans, even off path. `GameTree.expectedPayoff_congr`
shows that labels outside that subtree cannot affect its payoff.

**Read.** `[MSZ20]` §§3.3, 3.5–3.6, 4.2, 5.1 and `[OR94]` chs. 6, 11.

### 6B Perfect recall and Kuhn's theorem

- [x] **Kuhn's equivalence of behavioral and mixed strategies.**
  [Behavioral strategies](GameTheoryLib/ExtensiveForm/Behavioral.lean) mix
  locally at each information set. `GameTree.behavioralOutcome_weights` factors
  their terminal law into chance weights and one realization weight per player.
  [Perfect recall](GameTheoryLib/ExtensiveForm/PerfectRecall.lean) says that the
  nodes of an information set share one ordered record of the player's own
  earlier moves. [`ExtensiveGame.kuhn`](GameTheoryLib/ExtensiveForm/Kuhn.lean)
  gives every mixed strategy an equivalent behavioral strategy and conversely.
  `GameTree.PerfectRecall.realizationEquivalent` accepts every local lottery at
  an information set that the mixed strategy excludes. The converse,
  `GameTree.realizationEquivalent_mixedOfBehavioral`, only needs each
  information set to be met at most once per history. Equivalent strategies
  have the same terminal law against all opponents
  (`RealizationEquivalent.behavioralOutcome_update`), so under perfect recall
  each mixed profile has a behavioral profile with the same law and payoffs
  (`exists_behavioralOutcome_eq_mixedOutcome`).
  [Implementation plan](plans/6B.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean).

**Example.** A [player who forgets the first of two choices](GameTheoryLib/Examples/ExtensiveForm/ImperfectRecall.lean)
meets each information set once but lacks perfect recall. Mixing evenly over
the two constant plans never mismatches the choices. Every behavioral strategy
either mismatches with positive probability or misses a matching history.

**From 6B to 6C.** `GameTree.Experience` records a player's earlier moves
on the way to a decision. A singleton label fixes that record, giving
`GameTree.PerfectInformation.perfectRecall`. The subgame-perfect equilibria
in 6C use pure plans.

**Read.** `[MSZ20]` ch. 6 and `[OR94]` §11.4.

### 6C Backward induction and subgame-perfect equilibria

- [x] **Backward induction and subgame perfection.**
  [Subgames](GameTheoryLib/ExtensiveForm/Subgame.lean) retain whole information
  sets, even across zero-probability branches. Perfect information implies
  perfect recall and makes every node a subgame root.
  [Backward induction](GameTheoryLib/ExtensiveForm/BackwardInduction.lean)
  yields a pure SPE (`ExtensiveGame.exists_isSubgamePerfect`) realizing its
  value vector at every node. The argument allows chance and arbitrary
  player types. In [two-player zero-sum trees](GameTheoryLib/ExtensiveForm/ZeroSum/SaddlePoint.lean),
  the same plans give a pure saddle in each continuation, with both security
  values equal to Column's payoff.
  [Simultaneous rounds](GameTheoryLib/ExtensiveForm/Simultaneous.lean)
  hide current actions. The [feedback bridge](GameTheoryLib/ExtensiveForm/FeedbackNash.lean)
  identifies SPE in a history tree with full-history Nash after every
  reachable continuation. Phase 3C's `IsFeedbackNash` is equivalent to SPE
  for the family of trees from all histories.
  [Implementation plan](plans/6C.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean).

**Examples.** [Entry with accommodation](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
is the unique SPE. The [three-move centipede](GameTheoryLib/Examples/ExtensiveForm/Centipede.lean)
has a unique SPE that stops everywhere. Prescribing a final pass preserves
root Nash but fails subgame perfection.

**Read.** `[MSZ20]` §7.1, Definition 7.2, Theorem 7.9 and Example 7.16,
and `[BO99]` §§5.2, 5.6 and 6.2.2.

### 6D Board games

- [x] **Prove Zermelo's theorem for games such as chess and Go.** Two sides move in turn between
  [positions](GameTheoryLib/ExtensiveForm/BoardGame/Defs.lean). The game ends when there is no move.
  Positions can repeat, there can be infinitely many of them, and an endless play counts as a draw.
  Finite game trees do not cover this case. From [every position](GameTheoryLib/ExtensiveForm/BoardGame/Zermelo.lean),
  one side can force a win, or both can force at least a draw (`canWin_or_canWin_or_canAvoidLoss`).
  - Strategies may use the whole past, but one positional strategy for each side is enough from all
    positions at once (`exists_positional_wins`, `exists_positional_neverLoses`).
  - If every play ends, and never with a draw, then one side can force a win (`canWin_or_canWin`).

The theorem says that one of the three cases holds for chess. It does not say which one.

**Examples.** Two sides [take up to three stones](GameTheoryLib/Examples/ExtensiveForm/TakeAway.lean) in
turn, and the last stone wins. The side to move can force a win exactly if the number of stones is not a
multiple of four. In a [game that only a mistake can end](GameTheoryLib/Examples/ExtensiveForm/EndlessPlay.lean),
every end has a winner, but no side can force a win.

**Plan and reading.** [Implementation notes](plans/6D.md) · [Consumer tests](tests/ExtensiveFormConsumer.lean) ·
[Blueprint chapter 8](blueprint/src/chapters/08-extensive.tex) · `[MSZ20]` ch. 1 and `[AE16]`
(historical: `[Zer13]`).

---

## 7 Mean field games

A [mean field game](GameTheoryLib/MeanField.lean) describes a large population of identical
players. One player does not change the law of the population.

### 7A Flows and equilibria

- [x] **Define equilibria and write them as a variational inequality.**
  [The model](GameTheoryLib/MeanField/Basic.lean) has decision times $0,\dots,T$. Payoffs and
  transitions of one player depend on the joint law of states and actions in the population.
  A policy generates a flow of such laws. It is an equilibrium if no policy earns more against
  that flow (`MeanFieldGame.IsEquilibrium`).

The [feasible flows](GameTheoryLib/MeanField/Flow.lean) of a player are exactly the flows of
policies (`mem_feasibleFlows_iff`), because conditioning on the state recovers a policy. It is
arbitrary at states without mass, so equilibrium is a condition on flows.

If transitions do not depend on the population and states and actions are finite, the flows form
a [convex compact set](GameTheoryLib/MeanField/Variational.lean) $K$. With
$`F(m)_{t,x,a}=-r_t(x,a,m_t)`$, a policy with flow $m$ is an equilibrium exactly when
$\langle F(m),v-m\rangle\ge0$ for all $v\in K$ (`IsDecoupled.isEquilibrium_iff_solvesVI`).

**Example.** Everyone starts at one of [two sites](GameTheoryLib/Examples/MeanField/TwoSites.lean).
Moving costs $c$, and the last payoff is $-\kappa$ times the share of people at the same site.
For $0\le c\le\kappa$ and $\kappa>0$, a policy is an equilibrium exactly when a share
$(1-c/\kappa)/2$ moves.

**Plan & Read.** [Implementation plan](plans/7.md). `[GL26]` ch. 2 and (3.3)–(3.4) (published, discounted: `[SBR18]`, `[GPL+22]`).

### 7B Monotone games

- [x] **Prove uniqueness of the population flow and existence for monotone payoffs.**
  Payoffs are [monotone](GameTheoryLib/MeanField/Monotone.lean) if, for each time $t$ and all
  laws $\nu,\nu'$, the change $\Delta=r_t(\cdot,\nu)-r_t(\cdot,\nu')$ has a mean under $\nu$ that
  is at most its mean under $\nu'$ (`IsMonotone`). Transitions do not depend on the population.

Two equilibria are then best replies to each other, and the two means of $\Delta$ agree at each
time. If they differ whenever a part of the law differs, this part is unique
(`eq_of_isStrictAt`). The part can be the state law or the joint law, and it is enough to ask for
this at the time in question. If the joint law is unique, the policies agree at each state with
mass. This argument allows infinite types.

For finite states and actions and continuous payoffs, the variational inequality of 7A is
monotone, so an equilibrium exists (`exists_isEquilibrium_of_isMonotone`). This proof needs no
fixed-point theorem. Continuity alone is enough for existence, see [7G](#7g-existence-for-continuous-payoffs).

**Example.** In the [two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) with $\kappa>0$ the
site shares at time $1$ are unique, and the last action is arbitrary. If players like company
($\kappa<0$) and moving is free, it is an equilibrium that everyone stays, and also that everyone
moves.

**Plan & Read.** [Implementation plan](plans/7.md#7b-monotone-games). `[GL26]` Definition 3.2 and Theorem 3.3
(published, for a related model: `[GMS10]` Theorem 6).

### 7C Potential games

- [x] **Show that maximizers of a potential over flows are equilibria.**
  A [potential](GameTheoryLib/MeanField/Potential.lean) is a function $\Phi_t$ of the population
  law. Its one-sided derivative at $\nu$ towards $\nu'$ is
  $\sum_z r_t(z,\nu)(\nu'(z)-\nu(z))$ (`IsPotential`). Only laws are used, so $\Phi_t$ needs no
  extension outside the simplex. Transitions do not depend on the population.

A policy whose flow maximizes $\sum_t\Phi_t(m_t)$ is an equilibrium, also if $\Phi$ is not concave
(`IsPotential.isEquilibrium_of_forall_le`). With finite types and continuous $\Phi$, an
equilibrium therefore exists. If each $\Phi_t$ is concave, the equilibria are exactly the
maximizers (`IsPotential.isEquilibrium_iff`), and the payoffs are monotone.

**Example.** The [two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) has the potential
$-\frac\kappa2\sum_x\nu(x)^2$ at time $1$, for both signs of $\kappa$. The factor $\frac12$ separates it
from the total payoff. If transitions depend on the population, the theorem fails:
[pushing](GameTheoryLib/Examples/MeanField/PushingCost.lean) costs $2/5$ and improves everyone's next
state. The potential is largest when everyone pushes, but in equilibrium nobody does.

**Plan & Read.** [Implementation plan](plans/7.md#7c-potential-games). `[GL26]` §2.7
(published, discounted: `[GPL+22]` Theorem 1 and Property 1).

### 7D Finitely many players

- [x] **Bound the gain from deviating in the $N$-player game.**
  In [the $`N`$-player game](GameTheoryLib/MeanField/FinitePopulation.lean), the empirical law of
  all players replaces the population law. A deviating player may use their whole own history of
  states and actions, but does not observe the others (`withHistory`, `finiteGame`). Transitions
  do not depend on the population.

Let the payoffs be $L$-Lipschitz in the law of a statistic with $d$ values, for the $\ell^1$
distance. This is the sum of the absolute differences, not the total variation. If all players
use an $\varepsilon_0$-equilibrium of the mean field game, no player gains more than
$$\varepsilon_0+(T+1)L\Bigl(2\sqrt{(d-1)/N}+2/N\Bigr)$$
by deviating (`IsPayoffLipschitz.isApproxNashEquilibrium`). If payoffs depend on the population
through states only, $d$ is the number of states. The proof uses the
[expected error of an empirical law](GameTheoryLib/MathlibExtras/EmpiricalLaw.lean). For
continuous payoffs and finite types, the additional error tends to zero
(`IsDecoupled.exists_forall_isApproxNashEquilibrium`).

If payoffs are affine in the population law, $r_t(z,\nu)=\sum_w C_t(z,w)\nu(w)$, the additional
error is $2(T+1)D/N$, where $D$ bounds $|C_t(z,w)-C_t(z,w')|$
(`IsDecoupled.isApproxNashEquilibrium_of_affine`). Only the player's own weight $1/N$ in the
empirical law matters, and the expected payoff has an exact formula.

**Example.** In the [two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) $L=\kappa$ and $d=2$.
With $\kappa=1$ and $10{,}000$ players, the first bound is $0.0404$. The payoffs are affine, and the
best deviation gains exactly $c(1-c/\kappa)/(2N)$. So order $1/N$ is attained for $0<c<\kappa$.

**Plan & Read.** [Implementation plan](plans/7.md#7d-finitely-many-players). `[GL26]` Theorem 2.1,
`[MER+22]` Theorem 23 (published, discounted: `[SBR18]` Theorem 4.1).

### 7E Computing equilibria

- [x] **Bound the error of Frank–Wolfe on flows, also in the $N$-player game.**
  In round $k$, take a [best reply](GameTheoryLib/MeanField/BestReplyAveraging.lean) to the
  population flow and give its flow the weight $\gamma_k$ in the next one (`IsBestReplyRun`). This
  is [Frank–Wolfe](GameTheoryLib/MathlibExtras/FrankWolfe.lean) on the flows. Its gap in a round
  is the most a single player can gain, so it is known during the run
  (`IsBestReplyRun.isApproxEquilibrium_iff`).

Let the transitions not depend on the population, and let states and actions be finite. All three
bounds need a potential and payoffs that are $L$-Lipschitz in the $\ell^1$ distance. The total
potential then has curvature at most $4L(T+1)$ (`IsPotential.hasCurvatureBound`).

| Policy | Weights | Concave potential? | Error in the mean field game |
|---|---|---|---|
| last round $K\ge2$ | $2/(k+2)$ | yes | $8(T+1)L/\sqrt{K+2}$ |
| round with the smallest gain among $0,\dots,K-1$, $K\ge2$ | $3/(k+3)$ | yes | $36(T+1)LK/((K+4)(K-1))$ |
| round with the smallest gain among $0,\dots,K-1$ | $1/\sqrt K$ | no | $(\Phi(m_K)-\Phi(m_0)+2(T+1)L)/\sqrt K$ |

If all $N$ players use this policy, add the error $(T+1)L(2\sqrt{(d-1)/N}+2/N)$ of 7D. These are
known kinds of bounds. For the last round, a bound of this order is Theorem 3 of `[GPL+22]`, for
discounted games. The other two rows apply known kinds of bounds for Frank–Wolfe (`[Jag13]` Theorem 2 and
`[LJ16]` Theorem 1) with other steps and constants. The error for $N$ players is of the kind in
`[MER+22]` Theorem 23, for (coarse) correlated equilibria and another Lipschitz condition.

**Example.** In the [two-site game](GameTheoryLib/Examples/MeanField/TwoSites.lean) with $c=1/2$ and
$\kappa=1$, start from "nobody moves". After two rounds a third of the population moves, and the best
deviation with $N$ players gains exactly $1/18+1/(9N)$.

**Plan & Read.** [Implementation plan](plans/7.md#7e-computing-equilibria). `[GPL+22]` Section 4.1 and
Theorem 3 (see the [notes](plans/GPL22-errata.md)), `[Jag13]`, `[LJ16]`, and `[MER+22]` Theorem 23 (see the
[notes](plans/MER22-errata.md)).

### 7F One decision time

- [x] **Show that games with one decision time are population games.**
  A plan chooses an action for every initial state. For $T=0$, a mean field game is a
  [population game](GameTheoryLib/MeanField/Population.lean) whose actions are the plans. A population
  state is a Nash equilibrium if and only if its policy is an equilibrium of the mean field game
  (`isNashEquilibrium_toPopulationGame_iff`).

If there are finitely many initial states, every policy comes from a population state
(`exists_planPolicy_eq`). With finitely many actions as well, continuous payoffs stay continuous
(`continuous_payoff_toPopulationGame`), so the results of Phase 9 apply. If the payoffs are monotone
in the sense of 7B, the population game is contractive (`IsMonotone.isContractive_toPopulationGame`).
The converse is false, because the law of the initial state is fixed. Conversely, every population
game is a mean field game with one decision time and one state
(`isEquilibrium_toMeanFieldGame_iff`). Then the payoffs are monotone if and only if the population
game is contractive (`isMonotone_toMeanFieldGame_iff`).

**Example.** In the game of [hawks and doves](GameTheoryLib/Examples/Population/HawkDove.lean), the only
equilibrium has one dove for every four hawks, and the average payoff is $12/5$. If the animals know
[who is the owner and who is the intruder](GameTheoryLib/Examples/MeanField/OwnersAndIntruders.lean),
every plan in which the two roles behave differently is evolutionarily stable, and the average
payoff is $5$.

**Plan & Read.** [Implementation plan](plans/7.md#7f-one-decision-time). The equivalence is not taken from
a source. The example follows an idea of `[MSP76]`, which was not compared with the statements here.

### 7G Existence for continuous payoffs

- [x] **Prove that equilibria exist if payoffs and transitions are continuous.**
  Let states and actions be finite, and let payoffs and transitions be continuous in the population law.
  Then the mean field game has an [equilibrium](GameTheoryLib/MeanField/Existence.lean)
  (`MeanFieldGame.exists_isEquilibrium`). Transitions can depend on the population.

The action value $Q_t(x,a)$ is the payoff from time $t$ on, if a player uses $a$ in $x$ and then follows
the policy $\pi$. The value of another policy minus the value of $\pi$ is a sum over time of averages of
action values (`value_occupation_sub`). So $\pi$ is an equilibrium if every mixed action $\pi_t(x)$
maximizes $Q_t(x,\cdot)$ against the flow of $\pi$. View each pair $(t,x)$ as a player. Then all of them
can have a [best reply at the same time](GameTheoryLib/MathlibExtras/SimplexProduct.lean)
(`exists_forall_iConvexComb_le`), by Ky Fan's inequality from 2I.

**Example.** The case of one player is a population game, so every
[population game](GameTheoryLib/Population/Equilibrium.lean) with continuous payoffs has a Nash
equilibrium. People who like a [bar](GameTheoryLib/Examples/Population/CrowdedBar.lean) if and only if at
most half of the population goes there have no equilibrium. Their payoffs are not continuous.

**Plan & Read.** [Implementation plan](plans/7.md#7g-existence-for-continuous-payoffs). `[GL26]` Theorem 3.2,
where the proof uses Kakutani's theorem.

---

## 8 Coalitional games

A [coalitional game](GameTheoryLib/Coalitional.lean) assigns a worth to every set of players,
who can share it in any way.

### 8A Imputations and the core

- [x] **Define the core and relate it to the imputations.**
  [The model](GameTheoryLib/Coalitional/Defs.lean) is a function $v$ on finite sets of players
  with $v(\emptyset)=0$. Games on the same players form a module.
  An [imputation](GameTheoryLib/Coalitional/Core.lean) shares $v(N)$ and gives each player $i$
  at least $`v(\{i\})`$. One exists exactly when $`\sum_i v(\{i\})\le v(N)`$
  (`imputations_nonempty_iff`). The core also gives every coalition $S$ at least $v(S)$.
  It is a convex and compact set of imputations (`core_subset_imputations`, `convex_core`,
  `isCompact_core`). [No payoff vector dominates](GameTheoryLib/Coalitional/Domination.lean) a
  vector of the core. Every undominated imputation is in the core if
  $`v(S)+\sum_{i\notin S}v(\{i\})\le v(N)`$ for all $S$ (`mem_core_iff_not_dominates`).

**Examples.** Three players share one unit that any two of them can obtain. This
[majority game](GameTheoryLib/Examples/Coalitional/Majority.lean) has imputations but an empty
core. In the [glove game](GameTheoryLib/Examples/Coalitional/Glove.lean) one player owns a left
glove and two own a right glove. The core is the single vector $(1,0,0)$. In a
[third game](GameTheoryLib/Examples/Coalitional/Undominated.lean) the core is empty, but the
imputation $(1/4,1/4,1/2)$ is undominated.

**Plan & Read.** [Implementation plan](plans/8.md). `[MSZ20]` Definitions 17.1, 17.16
and 18.2 and Theorem 18.3, `[Bon63]` §1 and Lemma 1.2.

### 8B Shapley value

- [x] **Characterize the Shapley value by its axioms and by the potential of Hart and Mas-Colell.**
  A coalition is worth the sum of the [dividends](GameTheoryLib/Coalitional/Dividend.lean) $d(T)$ of
  its subsets. This determines them (`eq_dividend`). The
  [Hart–Mas-Colell potential](GameTheoryLib/Coalitional/HartMasColell.lean)
  $P(A)=\sum_{\emptyset\ne T\subseteq A}d(T)/|T|$ is the only function with $P(\emptyset)=0$ and
  $\sum_{i\in A}(P(A)-P(A\setminus i))=v(A)$ for every coalition $A$
  (`existsUnique_hartMasColellPotential`). It is a function of the coalition, for one game. The
  [exact potential](GameTheoryLib/NormalForm/Potential/Basic.lean) of a strategic game is instead
  a function of the actions.

The [Shapley value](GameTheoryLib/Coalitional/ShapleyValue.lean) of player $i$ in the subgame $A$ is
$P(A)-P(A\setminus i)$ (`hartMasColellPotential_sub_erase_eq_shapleyValueOn`). It shares each dividend
equally among the members of its coalition, so the values add up to $v(A)$.

A rule that assigns payoffs to every game on a finite set of players is the Shapley value if and only
if it satisfies [four axioms](GameTheoryLib/Coalitional/ShapleyAxioms.lean): it shares $v(N)$, pays
interchangeable players equally, pays nothing to null players, and is additive
(`satisfiesShapleyAxioms_iff`).

**Example.** In the [glove game](GameTheoryLib/Examples/Coalitional/Glove.lean) the value is
$(\frac23,\frac16,\frac16)$. It is not in the core, whose only vector is $(1,0,0)$.

**Plan & Read.** [Implementation plan](plans/8.md#8b-shapley-value). `[HMC89]` Theorem A and
Proposition 2.4, `[MSZ20]` Theorems 19.15, 19.17 and 19.21, `[Ui00]` §4.

### 8C Shapley values and potential games

- [x] **Characterize exact potential games by payoffs that are Shapley values.**
  A strategic game with finitely many players has an exact potential if and only if each profile
  $\sigma$ has a coalitional game $v_\sigma$ such that the payoffs at $\sigma$ are its Shapley values,
  and $v_\sigma(S)$ depends only on the actions of the members of $S$
  ([`isExactPotentialGame_iff_exists_shapleyValue`](GameTheoryLib/Coalitional/PotentialGames.lean)).
  The Hart–Mas-Colell potential of $v_\sigma$ at the set of all players, as a function of $\sigma$, is
  then an exact potential.

This follows from a statement [without coalitional games](GameTheoryLib/NormalForm/Potential/Interaction.lean).
An exact potential exists if and only if $u_i=\sum_{S\ni i}\Phi_S$, where $\Phi_S$ depends only on the
actions of the players in $S$. The sum of all $\Phi_S$ is an exact potential
(`isExactPotentialGame_iff_exists_interaction`).

In the [participation game](GameTheoryLib/Coalitional/PotentialGames.lean) of a coalitional game, each
player joins or stays out, and those who join share their worth. For every payoff from staying out, it
has an exact potential if and only if the members of every coalition receive their Shapley values
(`isExactPotentialGame_participationGame_iff`).

**Example.** Each player [invests](GameTheoryLib/Examples/Coalitional/Investment.lean) $a_i$ at a cost
$c_i(a_i)$, and every pair in a coalition produces $a_ia_j$. By the Shapley value each pair divides its
product equally. Then $\frac12\sum_{i<j}a_ia_j-\sum_ic_i(a_i)$ is an exact potential.

With infinitely many players the sum of all $\Phi_S$ may not exist. If each player belongs to finitely
many sets with $\Phi_S\neq0$, there is still an exact potential (`isExactPotentialGame_of_interaction`).
An example has [one player for each integer](GameTheoryLib/Examples/NormalForm/InfiniteLine.lean).
Its exact potential can be neither bounded nor continuous. This makes a remark in the 1999 version of
`[Ui00]` precise, see the [errata and proof notes](plans/Ui00-errata.md).

**Plan & Read.** [Implementation plan](plans/8.md#8c-shapley-values-and-potential-games). `[Ui00]`
Theorems 2 and 3, `[MS96]` Theorem 6.1, `[HMC89]` Theorem A.

### 8D Convex games

- [x] **Show that the core of a convex game contains the marginal vectors and the Shapley value.**
  A game is [convex](GameTheoryLib/Coalitional/Convex.lean) if
  $v(S)+v(T)\le v(S\cup T)+v(S\cap T)$ for all coalitions. Equivalently, a player adds more to a
  larger coalition (`isConvex_iff_marginal_le`).

If the players enter one after the other, each adds some worth to the players already there. These
contributions form the [marginal vector](GameTheoryLib/Coalitional/MarginalVector.lean) of the order.
The Shapley value is the average of the marginal vectors over all orders
(`shapleyValue_eq_sum_marginalVector`).

A game with finitely many players is convex if and only if all its marginal vectors are in the core
(`isConvex_iff_forall_marginalVector_mem_core`). Equivalently, for any coalitions $S\subseteq T$,
some vector in the core gives both exactly their worths (`isConvex_iff_forall_exists_mem_core`).
Also equivalently, the core is not empty, and if a vector in the core gives two coalitions exactly
their worths, it does the same for their union and intersection (`isConvex_iff_core_regular`). The
core of a convex game is therefore not empty, and it contains the Shapley value
(`IsConvex.shapleyValue_mem_core`).

A set of feasible vectors is [stable](GameTheoryLib/Coalitional/Domination.lean) if it consists of the
feasible vectors that no vector of the set dominates. The core of a convex game is its only stable set
(`IsConvex.isStableSet_iff`).

**Examples.** If a coalition is worth the [square of its total
weight](GameTheoryLib/Examples/Coalitional/SquareGame.lean) and no weight is negative, the game is
convex. Its Shapley value is proportional to the weights. The
[majority game](GameTheoryLib/Examples/Coalitional/Majority.lean) has an empty core, so it is not convex.

**Plan & Read.** [Implementation plan](plans/8.md#8d-convex-games). `[Sha71]` §2 and Theorems 2, 4,
5, 7 and 8, `[MSZ20]` Theorems 18.54, 18.55, 18.60 and 19.32.

### 8E Balanced games

- [x] **Prove the Bondareva–Shapley theorem.**
  [Balanced weights](GameTheoryLib/Coalitional/Balanced.lean) are numbers $w_S\ge0$ with
  $\sum_{S\ni i}w_S=1$ for every player $i$. A game is balanced if $\sum_Sw_Sv(S)\le v(N)$ for all
  balanced weights. With finitely many players and real payoffs, the core is not empty if and only if
  the game is balanced (`core_nonempty_iff_isBalanced`).

It is enough to consider sets of nonempty coalitions with positive weights
(`isBalanced_iff_forall_collection`). A nonempty core implies the condition over every ordered
commutative ring. The converse uses the
[minimax theorem](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean).

Balanced weights are reduced if no other balanced weights are positive only where they are. There are
finitely many of them (`finite_setOf_isReducedWeights`), and it is enough to check these
(`core_nonempty_iff_forall_isReducedWeights`).

**Example.** Three players obtain $1$ together and nothing alone. If the
[pairs](GameTheoryLib/Examples/Coalitional/PairGame.lean) obtain $a$, $b$ and $c$, the core is not empty
if and only if $a+b+c\le2$ and $a,b,c\le1$.

**Plan & Read.** [Implementation plan](plans/8.md#8e-balanced-games). `[MSZ20]` §18.3, Theorems 18.14
and 18.19, `[Sha67]` §3 and Theorems 1 and 2, `[Bon63]` Theorem 2.1. Small mistakes in the last two are
in the notes on [Shapley](plans/Sha67-errata.md) and [Bondareva](plans/Bon63-errata.md).

---

## 9 Population games

In a [population game](GameTheoryLib/Population.lean), many agents choose actions, and payoffs depend
on the shares of the actions. Population games are the model. Evolutionary game theory studies the
stability of their states and how the shares change over time.

### 9A Population games and evolutionary stability

- [x] **Characterize evolutionarily stable states.**
  [The model](GameTheoryLib/Population/Defs.lean) assigns a payoff $F_a(x)$ to every action $a$ in every
  state $x$. Random matching in a symmetric two-player game is the case $F(x)=Ax$. A state $x$ is
  [evolutionarily stable](GameTheoryLib/Population/Stability.lean) if $y\cdot F(y)<x\cdot F(y)$ for all
  $y\ne x$ close to $x$. This holds if and only if $x$ has one invasion barrier for all mutants
  (`isEvolutionarilyStable_iff_hasInvasionBarrier`).

For Lipschitz payoffs, it is enough that $x$ is a Nash equilibrium that satisfies the inequality for the
nearby alternative best replies (`IsLipschitz.isEvolutionarilyStable`). In random matching, stability is
the definition of Maynard Smith and Price (`resistsMutants_matching_iff`,
`isEvolutionarilyStable_matching_iff`). A stable state that uses all actions is then globally stable and
the only Nash equilibrium.

Every population game with finitely many actions and continuous payoffs has a
[Nash equilibrium](GameTheoryLib/Population/Equilibrium.lean) (`exists_isNashEquilibrium`). For a
[contractive game](GameTheoryLib/Population/Contractive.lean), there is a proof without a fixed-point
theorem. If the game is strictly contractive, the equilibrium is unique and globally stable.

**Examples.** One [dove for every four hawks](GameTheoryLib/Examples/Population/HawkDove.lean) is
globally stable. With other payoffs, a population of hawks is a Nash equilibrium that is not stable. A
game with [square roots](GameTheoryLib/Examples/Population/RootPayoffs.lean) shows that continuous
payoffs are not enough above, so Theorem 13.8 of `[San15]` needs a stronger assumption. See the
[errata and proof notes](plans/San15-errata.md). In a game with
[polynomial payoffs](GameTheoryLib/Examples/Population/NoCommonBarrier.lean), every group of mutants
fails if it is small enough, but there is no common barrier, and the state is not stable. The
[crowded bar](GameTheoryLib/Examples/Population/CrowdedBar.lean) has no equilibrium, because its payoffs
are not continuous.

**Plan & Read.** [Implementation plan](plans/9.md#9a-population-games-and-evolutionary-stability).
`[San15]` §13.2.1 with Theorem 13.1, and §§13.7.1–13.7.4, `[MSZ20]` §5.9.

### 9B Replicator dynamics

- [x] **Prove that the replicator dynamics converge to evolutionarily stable states.**
  In the [replicator dynamics](GameTheoryLib/Population/Replicator.lean), the growth rate of an action is
  its payoff minus the average payoff. A globally stable state attracts every path that uses all of its
  actions, and an evolutionarily stable state is
  [asymptotically stable](GameTheoryLib/Population/Convergence.lean)
  (`IsGloballyEvolutionarilyStable.tendsto`, `IsEvolutionarilyStable.eventually_tendsto`).

For Lipschitz payoffs, exactly one path [starts at every state](GameTheoryLib/Population/Existence.lean).
[Strictly dominated actions](GameTheoryLib/Population/Dominance.lean) vanish if the actions that
dominate them are in use. If all actions are in use, this extends to iterated elimination. If all actions
are in use and the state converges, the limit is a Nash equilibrium. For Lipschitz payoffs, if paths that
start close to a state stay close to it, it is a Nash equilibrium. If matched agents always receive the same
payoff, the average payoff never decreases.

**Examples.** In [rock, paper, scissors](GameTheoryLib/Examples/Population/RockPaperScissors.lean), a win
yields $w$ and a loss costs $l$. The dynamics converge to $(1/3,1/3,1/3)$ from every state that uses all
actions if $w>l$. If $w\le l$, no path converges to it, except the constant one.
In a [game with two rounds of elimination](GameTheoryLib/Examples/Population/TwoRounds.lean), everybody
uses the same action in the long run.

**Plan & Read.** [Implementation plan](plans/9.md#9b-replicator-dynamics). `[San15]` Theorems 13.3 and
13.10, Lemma 13.1, §§13.5.1.3, 13.7.5.1, 13.8.1 and 13.9.1. The source proves many of these results for
all imitative dynamics.

### 9C Equilibria with an entropy reward

- [x] **Prove existence and uniqueness of logit equilibria.** Let the population maximize the average payoff
  plus $\eta$ times the entropy of its actions, with $\eta>0$.
  - The only best reply gives the action $a$ a weight proportional to $e^{F_a(x)/\eta}$. This is the
    [Gibbs variational principle](GameTheoryLib/MathlibExtras/Gibbs.lean) (`eq_gibbs_of_le`).
  - For continuous payoffs, a [logit equilibrium](GameTheoryLib/Population/Logit.lean) exists
    (`exists_isLogitEquilibrium`). A contractive game has exactly one
    (`IsContractive.existsUnique_isLogitEquilibrium`).
  - With $n$ actions, nobody gains more than $\eta\log n$ in payoff by a change
    (`IsLogitEquilibrium.groupPayoff_le`). If $\eta\to0$ and the equilibria converge, then the limit is a Nash
    equilibrium (`isNashEquilibrium_of_tendsto_isLogitEquilibrium`).

The set of actions is finite. Densities on a continuous set of actions are not covered.

**Example.** In [rock, paper, scissors](GameTheoryLib/Examples/Population/NoisyThrows.lean), the uniform state is a
logit equilibrium for every $\eta\ge0$. If a win is worth at least as much as a loss costs, it is the only one
for $\eta>0$.

**Plan & Read.** [Implementation notes](plans/9.md#9c-equilibria-with-an-entropy-reward) · `[MP95]`.

---

## 10 Discounted repeated games

The [Phase 10 outline](plans/REPEATED_FOLK.md) moves from perfect to imperfect
public monitoring, then to belief-free equilibria under private monitoring.

### 10A Pure strategies and Nash reversion

- [x] Define [pure play, normalized discounted payoffs and subgame perfection](GameTheoryLib/Repeated/Discounted/Defs.lean).
- [x] Prove [continuity at infinity and the one-shot deviation principle](GameTheoryLib/Repeated/Discounted/OneShot.lean)
  by [telescoping along a path](GameTheoryLib/MathlibExtras/DiscountedStream.lean).
- [x] Characterize [Nash reversion](GameTheoryLib/Repeated/Discounted/NashReversion.lean)
  and prove Friedman's patient-player theorem.
- [x] Compute sharp thresholds for the [prisoners' dilemma](GameTheoryLib/Examples/Repeated/PrisonersDilemma.lean)
  and [Cournot collusion](GameTheoryLib/Examples/Repeated/CournotCollusion.lean).

**Plan & Read.** [Implementation plan](plans/10A.md). `[MS06]` §§2.1–2.2, 2.6.1
and 3.3, `[MSZ20]` ch. 13 and `[Fri71]` §§III–IV, VI–VII.

### 10B1 Pure folk theorems and optimal penal codes

- [x] Prove [automaton verification](GameTheoryLib/Repeated/Discounted/Automaton.lean),
  [self-generation and compactness](GameTheoryLib/Repeated/Discounted/SelfGeneration.lean)
  and [Abreu's optimal penal codes](GameTheoryLib/Repeated/Discounted/PenalCodes.lean).
  Compactness allows an empty payoff set. Existence of an optimal code assumes a pure SPE.
- [x] [Track simplex weights](GameTheoryLib/MathlibExtras/SimplexTracking.lean) with explicit
  $O(1-δ)$ error. Realize [every convex-hull target](GameTheoryLib/Repeated/Discounted/Convexification.lean)
  exactly for patient players and extend Friedman's theorem.
- [x] Prove the [pure minmax bound and attainment](GameTheoryLib/Repeated/Discounted/PureMinmax.lean)
  and the [two-player and player-specific punishment theorems](GameTheoryLib/Repeated/Discounted/PureFolk.lean).
  A fixed punishment length suffices without public randomization.
- [x] Prove the [folk theorems under NEU and full dimension](GameTheoryLib/Repeated/Discounted/NonEquivalentUtilities.lean)
  using [coordinate separation](GameTheoryLib/MathlibExtras/CoordinateSeparation.lean).
  The result covers the lower boundary subject to strict individual rationality.
- [x] [Separate minmax punishment from Nash reversion and show failure for three players](GameTheoryLib/Examples/Repeated/MinimaxVsNashReversion.lean).

**Plan & Read.** [Implementation plan and proof notes](plans/10B1.md).
`[MS06]` §§2.3–2.6, 3.3–3.5 and 3.7, `[MSZ20]` §§13.6–13.7,
`[Abr88]`, `[ADS94]`, `[FM86]`, `[FM91]` and `[Sor86]`.

### 10B2 Behavioral strategies and the mixed-minmax folk theorem

- [x] Define [behavioral play and prove the one-shot deviation principle](GameTheoryLib/Repeated/Discounted/Behavioral.lean).
  Identify [bounded recursive values](GameTheoryLib/MathlibExtras/DiscountedExpectation.lean)
  with [expected discounted sums](GameTheoryLib/MathlibExtras/DiscountedTrajectory.lean).
  Embedding pure strategies preserves payoffs and subgame perfection.
- [x] Prove [self-generation and indifference on support](GameTheoryLib/Repeated/Discounted/BehavioralGeneration.lean),
  [independent mixed minmax attainment and two-player minimax](GameTheoryLib/Repeated/Discounted/MixedMinmax.lean)
  and the [lower bound for every behavioral SPE](GameTheoryLib/Repeated/Discounted/MixedIncentives.lean).
- [x] Use [realized-action compensation](GameTheoryLib/Repeated/Discounted/MixedBlock.lean)
  and fixed-length punishments to prove the [mixed-minmax folk theorem](GameTheoryLib/Repeated/Discounted/MixedFolk.lean).
  Full dimension and strict individual rationality suffice even on the lower boundary.
- [x] [Separate pure and behavioral payoffs, and independent and privately correlated punishments](GameTheoryLib/Examples/Repeated/MixedMinimaxPunishment.lean).

**Plan & Read.** [Implementation plan and proof notes](plans/10B2.md).
`[MS06]` §§2.1.3–2.1.4, 2.7.1, 3.2.4 and 3.8, `[FM86]` and `[FM91]`.

### 10C Imperfect public monitoring

- [x] Define [public plans](GameTheoryLib/Repeated/PublicMonitoring/Strategies.lean).
  Prove [public best replies](GameTheoryLib/Repeated/PublicMonitoring/BestReply.lean),
  the [one-shot test against private deviations](GameTheoryLib/Repeated/PublicMonitoring/Deviation.lean)
  and [equivalence with behavioral SPE under perfect monitoring](GameTheoryLib/Repeated/PublicMonitoring/Perfect.lean).
- [x] Prove [self-generation and factorization](GameTheoryLib/Repeated/PublicMonitoring/SelfGeneration.lean)
  with and without finite public lotteries, [compactness](GameTheoryLib/Repeated/PublicMonitoring/Compact.lean),
  [iteration from the feasible hull](GameTheoryLib/Repeated/PublicMonitoring/Iteration.lean)
  and [discount comparison and local self-generation](GameTheoryLib/Repeated/PublicMonitoring/Discount.lean).
- [x] Prove [Blackwell monotonicity with public correlation](GameTheoryLib/Repeated/PublicMonitoring/BlackwellOrder.lean).
  Solve the grim and forgiving incentives and exhibit strict payoff-set inclusion
  in the [noisy prisoners' dilemma](GameTheoryLib/Examples/Repeated/NoisyPrisonersDilemma.lean).

**Plan & Read.** [Implementation plan and proof notes](plans/10C.md).
`[MS06]` §§7.1–7.4, `[APS90]` and `[Kan92]`.

### 10D Public monitoring folk theorem

- [x] Prove [half-space bounds](GameTheoryLib/Repeated/PublicMonitoring/HalfSpace.lean)
  for every discount, including with finite public lotteries. The bounding
  set is compact, convex, feasible and weakly individually rational.
- [x] Prove [local self-generation and Hausdorff convergence](GameTheoryLib/Repeated/PublicMonitoring/Limit.lean)
  by [approximation from within](GameTheoryLib/MathlibExtras/ConvexApproximation.lean).
  Every compact subset of the interior is eventually sustainable without a lottery.
- [x] Derive [orthogonal transfers from rank](GameTheoryLib/Repeated/PublicMonitoring/Rank.lean)
  by [interpolating expectations](GameTheoryLib/MathlibExtras/SignalInterpolation.lean).
  Prove the [stage Nash and mixed minmax versions of the folk theorem](GameTheoryLib/Repeated/PublicMonitoring/FolkTheorem.lean).
- [x] [Compare pooled and named failures](GameTheoryLib/Examples/Repeated/NoisyPrisonersDilemma.lean)
  in the noisy prisoners' dilemma. Prove a binary welfare bound for arbitrary
  mixtures and full pairwise rank for the three-signal refinement.

**Plan & Read.** [Implementation plan and proof notes](plans/10D.md).
`[MS06]` §§8.1, 8.4, 9.1–9.2 and 9.4, `[FL94]` and `[FLM94]`.

### 10E1 Private monitoring

- [x] Define [joint private experiments and behavioral strategies](GameTheoryLib/Repeated/PrivateMonitoring/Strategies.lean)
  and [local automata](GameTheoryLib/Repeated/PrivateMonitoring/Automaton.lean)
  with each player's own action and signal history.
- [x] Prove [belief-free verification by one-shot deviations](GameTheoryLib/Repeated/PrivateMonitoring/BeliefFree.lean)
  against arbitrary private strategies. Each player's value is independent
  of their own state.
- [x] For two players, prove [strong self-generation](GameTheoryLib/Repeated/PrivateMonitoring/SelfGeneration.lean)
  and an [exact characterization by bounded sequences of menus](GameTheoryLib/Repeated/PrivateMonitoring/Factorization.lean)
  without public lotteries.
- [x] Exhibit a [three-player belief-free plan with a nonproduct payoff range](GameTheoryLib/Examples/Repeated/PrivatePayoffRange.lean)
  even though every tuple of states is reached with positive probability.
- [x] Prove [convexification within a regime and comparison of marginal experiments](GameTheoryLib/Repeated/PrivateMonitoring/BlackwellOrder.lean).
  Holding the marginal laws fixed preserves the two-player payoff set.
- [x] Solve the full-action regime in a [privately monitored prisoners' dilemma](GameTheoryLib/Examples/Repeated/PrivatePrisonersDilemma.lean).
  Derive the sharp cutoff, a finite implementation and a partial folk
  theorem for accurate, possibly correlated reports.

**Plan & Read.** [Implementation and handoff notes](plans/10E1.md).
`[MS06]` §12.2 and §§14.1–14.2, `[EV02]` §3 and `[EHO05]` §§2–3, 6.

### 10E2 Stochastic-game folk theorems

- [x] Connect [normalized public plans](GameTheoryLib/Repeated/StochasticFolk/Plan.lean)
  to the stationary values of 5G. Prove [one-shot verification](GameTheoryLib/Repeated/StochasticFolk/Verification.lean)
  against behavioral deviations and [pure self-generation](GameTheoryLib/Repeated/StochasticFolk/SelfGeneration.lean)
  indexed by the next physical state.
- [x] Attain the [pure dynamic minmax](GameTheoryLib/Repeated/StochasticFolk/Minmax.lean)
  with stationary policies and prove [convergence as patience increases](GameTheoryLib/Repeated/StochasticFolk/SecurityLimit.lean)
  by [finite Markov chain decomposition](GameTheoryLib/MathlibExtras/MarkovLimit.lean).
- [x] Use [public stopping rules](GameTheoryLib/Repeated/StochasticFolk/Renewal.lean)
  and [player-specific punishments](GameTheoryLib/Repeated/StochasticFolk/Punishment.lean)
  to sustain [stationary targets and targets feasible from every state](GameTheoryLib/Repeated/StochasticFolk/FolkTheorem.lean).
  Prove the [communicating and irreducible cases](GameTheoryLib/Repeated/StochasticFolk/Communication.lean),
  including the one-state test for interior targets under irreducibility.
- [x] In a [stochastic prisoners' dilemma](GameTheoryLib/Examples/Repeated/StochasticPrisonersDilemma.lean),
  verify a profitable deviation against unconditional cooperation and sustain
  its payoff in equilibrium for sufficiently high discounts.

**Plan & Read.** [Implementation and handoff notes](plans/10E2.md).
`[MS06]` §§5.5 and 5.7, especially Propositions 5.7.3–5.7.5 and p. 199.

---

## Completion checks

For each implementation subphase, follow [ARCHITECTURE.md](ARCHITECTURE.md),
[REFERENCES.md](REFERENCES.md), [AGENTS.md](AGENTS.md), and
[CONTRIBUTING.md](CONTRIBUTING.md).

1. Document assumptions in Lean, ending textbook/paper theorem docstrings with
   `Reference: <Author>, *<Title>* (<edition or year>), <section or theorem>.`
   Prove the main result and example without `sorry`, warnings, or new axioms.
2. Export reusable theory through the pillar umbrella and
   [GameTheoryLib.lean](GameTheoryLib.lean), and examples through
   [GameTheoryLib/Examples.lean](GameTheoryLib/Examples.lean). Exercise the public
   result in the matching pillar suite under `tests/` (keeping
   [tests/Consumer.lean](tests/Consumer.lean) as a concise quickstart), list
   the headline theorem in [Audit.lean](Audit.lean), and add curated landmark
   definitions/theorems to `blueprint/src/`.
3. Tick the subphase (linking the proved result and example), update
   [ROADMAP.md](ROADMAP.md) (plus the pillar topic summary in
   [README.md](README.md) and module tree in [ARCHITECTURE.md](ARCHITECTURE.md)
   when adding modules), and record any new dependency or assumption that
   affects the next subphase.
4. Run `node check.mjs` and `git diff --check` (if you make doc-only edits
   afterward, re-run `node check.mjs --site` and `git diff --check`).

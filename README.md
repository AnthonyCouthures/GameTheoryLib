# GameTheoryLib

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25460552.svg)](https://doi.org/10.5281/zenodo.25460552)

**GameTheoryLib** is an open-source Lean 4 + Mathlib library for the mathematical
foundations of game theory, with emphasis on **dynamic games, control systems,
optimization, and information theory**.

Explore the hosted site at **[gametheorylib.org](https://gametheorylib.org/)**
([API docs](https://gametheorylib.org/docs/),
[blueprint](https://gametheorylib.org/blueprint/),
[formalized papers](https://gametheorylib.org/papers.html),
[dependency graph](https://gametheorylib.org/dependencies.html)).

The [research plan](PHASES.md) covers normal-form games (zero-sum, potential,
Stackelberg, variational inequalities, and harmonic decomposition), dynamic
games, quadratic and decentralized control, stochastic/repeated and strategic
communication games, and extensive-form games. Each subphase pairs a theorem
with an example and readings from [REFERENCES.md](REFERENCES.md). See
[ARCHITECTURE.md](ARCHITECTURE.md) for the representation-first pillar
architecture, [ROADMAP.md](ROADMAP.md) for milestones, and
[CONTRIBUTING.md](CONTRIBUTING.md) to get involved.

## Quick start

With Git, [Lean via elan](https://lean-lang.org/install/) and Node.js 20 or
newer, run the full check from the repository root:

```sh
node check.mjs --cache   # first run: fetches only the Mathlib modules we import
node check.mjs           # subsequent runs
```

No `npm install` is needed. `node check.mjs` checks module/style conventions,
builds the library, examples and papers with `--wfail` and `-EhasSorry`, runs the
whole-package axiom sweep in [Audit.lean](Audit.lean), compiles the public-import
quickstart [tests/Consumer.lean](tests/Consumer.lean) and pillar suites under
`tests/`, verifies [website/catalog.json](website/catalog.json) against Lean,
and runs the website test suite (use `--jobs N` to cap parallel Lean checks).

The [toolchain](lean-toolchain) pins Lean `v4.36.0` and
[Mathlib `v4.36.0`](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)
as the sole direct dependency. Keep [lake-manifest.json](lake-manifest.json) in
place and reserve `lake update` for deliberate dependency updates.

## Explore locally

Run `node website/build.mjs --serve` (or double-click [serve.bat](serve.bat) on
Windows) to preview the landing page, interactive pillar-filtered dependency
graph, worked examples, formalized papers and axiom audit locally. To also generate the compact
`doc-gen4` API reference (`/docs/`) and printable monograph (`blueprint.pdf`)
locally, run `node docbuild/build.mjs` and `node blueprint/build.mjs` first.
See [website/README.md](website/README.md) for details.

## Formalized papers

The [Candogan et al. (2011) map](GameTheoryLib/Papers/Candogan2011.lean)
follows all 37 numbered results and examples in the journal. Each entry
links to a Lean statement and its proof graph on the
[papers page](https://gametheorylib.org/papers.html#CMOP11).
The [source notes](plans/CMOP11-errata.md) explain the hypotheses and
corrections. The separate companion covers footnote 7 and the preprint's
Pareto result, where exact coincidence requires a pure equilibrium.

```lean
import GameTheoryLib.Papers

#check GameTheoryLib.Papers.Candogan2011.theorem4_1
#check GameTheoryLib.Papers.Candogan2011.Companion.theorem5_9
```

Paper wrappers have their own theorem count and stay outside the root import.

## Library structure

```lean
import GameTheoryLib

open GameTheoryLib
```

`import GameTheoryLib` brings in all reusable theory pillars (Phases 0–4, 5A, 5C–5D, 5F, 6A–6C, and 7A–7E),
each with its own standalone umbrella import (`GameTheoryLib.MathlibExtras`,
`GameTheoryLib.NormalForm`, `GameTheoryLib.NormalForm.ZeroSum`,
`GameTheoryLib.Dynamic`, `GameTheoryLib.Information`, `GameTheoryLib.Repeated`,
`GameTheoryLib.ExtensiveForm`, `GameTheoryLib.ExtensiveForm.ZeroSum` and
`GameTheoryLib.MeanField`). Worked games and
counterexamples live separately behind `import GameTheoryLib.Examples`.

- **NormalForm** ([GameTheoryLib.NormalForm](GameTheoryLib/NormalForm.lean):
  [Basic](GameTheoryLib/NormalForm/Basic.lean),
  [TwoPlayer](GameTheoryLib/NormalForm/TwoPlayer.lean),
  [MixedStrategy](GameTheoryLib/NormalForm/MixedStrategy.lean),
  [Constrained](GameTheoryLib/NormalForm/Constrained.lean),
  [ConstrainedPiLp](GameTheoryLib/NormalForm/ConstrainedPiLp.lean),
  [Correlated](GameTheoryLib/NormalForm/Correlated.lean),
  [Dominance](GameTheoryLib/NormalForm/Dominance.lean),
  [Improvement](GameTheoryLib/NormalForm/Improvement.lean),
  [Pareto](GameTheoryLib/NormalForm/Pareto.lean),
  [Smoothness](GameTheoryLib/NormalForm/Smoothness.lean),
  [Stackelberg](GameTheoryLib/NormalForm/Stackelberg.lean),
  [ConcaveVI](GameTheoryLib/NormalForm/ConcaveVI.lean),
  [VariationalStability](GameTheoryLib/NormalForm/VariationalStability.lean), plus
  [NormalForm.Potential](GameTheoryLib/NormalForm/Potential.lean):
  [Basic](GameTheoryLib/NormalForm/Potential/Basic.lean),
  [Exact](GameTheoryLib/NormalForm/Potential/Exact.lean),
  [Constructions](GameTheoryLib/NormalForm/Potential/Constructions.lean),
  [Weighted](GameTheoryLib/NormalForm/Potential/Weighted.lean),
  [Ordinal](GameTheoryLib/NormalForm/Potential/Ordinal.lean),
  [BestResponse](GameTheoryLib/NormalForm/Potential/BestResponse.lean),
  [Congestion](GameTheoryLib/NormalForm/Potential/Congestion.lean),
  [AffineCongestion](GameTheoryLib/NormalForm/Potential/AffineCongestion.lean),
  [Concave](GameTheoryLib/NormalForm/Potential/Concave.lean),
  [Mixed](GameTheoryLib/NormalForm/Potential/Mixed.lean),
  [CrossDerivative](GameTheoryLib/NormalForm/Potential/CrossDerivative.lean),
  [Approximate](GameTheoryLib/NormalForm/Potential/Approximate.lean),
  [NormalForm.ZeroSum](GameTheoryLib/NormalForm/ZeroSum.lean):
  [SaddlePoint](GameTheoryLib/NormalForm/ZeroSum/SaddlePoint.lean),
  [MixedStrategy](GameTheoryLib/NormalForm/ZeroSum/MixedStrategy.lean),
  [Minimax](GameTheoryLib/NormalForm/ZeroSum/Minimax.lean),
  [Stackelberg](GameTheoryLib/NormalForm/ZeroSum/Stackelberg.lean),
  [Quadratic](GameTheoryLib/NormalForm/ZeroSum/Quadratic.lean),
  [StateQuadratic](GameTheoryLib/NormalForm/ZeroSum/StateQuadratic.lean), and
  [NormalForm.Decomposition](GameTheoryLib/NormalForm/Decomposition.lean):
  [PayoffSpace](GameTheoryLib/NormalForm/Decomposition/PayoffSpace.lean),
  [FlowGraph](GameTheoryLib/NormalForm/Decomposition/FlowGraph.lean),
  [Helmholtz](GameTheoryLib/NormalForm/Decomposition/Helmholtz.lean),
  [Subspaces](GameTheoryLib/NormalForm/Decomposition/Subspaces.lean),
  [Harmonic](GameTheoryLib/NormalForm/Decomposition/Harmonic.lean),
  [Hodge](GameTheoryLib/NormalForm/Decomposition/Hodge.lean),
  [Operators](GameTheoryLib/NormalForm/Decomposition/Operators.lean),
  [Dimensions](GameTheoryLib/NormalForm/Decomposition/Dimensions.lean),
  [Bimatrix](GameTheoryLib/NormalForm/Decomposition/Bimatrix.lean),
  [ZeroSum](GameTheoryLib/NormalForm/Decomposition/ZeroSum.lean),
  [NearPotential](GameTheoryLib/NormalForm/Decomposition/NearPotential.lean),
  [Efficiency](GameTheoryLib/NormalForm/Decomposition/Efficiency.lean),
  [HarmonicCE](GameTheoryLib/NormalForm/Decomposition/HarmonicCE.lean),
  [BimatrixCE](GameTheoryLib/NormalForm/Decomposition/BimatrixCE.lean),
  [GenericRank](GameTheoryLib/NormalForm/Decomposition/GenericRank.lean)):
  strategic, two-player, cost-form zero-sum, mixed, constrained, correlated, coarse correlated,
  and Stackelberg games; iterated strict dominance, unilateral improvement paths,
  exact / ordinal / generalized ordinal potential convergence, the four-cycle test
  for exact potentials and ways to build them, weighted potentials, the weak-cycle
  test for ordinal potentials, best-response and pseudo-potentials, Rosenthal's
  congestion potential, price of anarchy bounds for smooth and affine congestion
  games, variational-inequality existence/uniqueness on Hilbert spaces, existence for
  monotone fields on compact sets, equilibria as maximizers of concave potentials, the
  cross-derivative test, approximate equilibria, orthogonal Hodge decomposition into
  potential, harmonic, and non-strategic subspaces, generic equilibrium results
  for harmonic games, zero-sum and identical-interest intersections, equilibrium
  bounds for nearby games, Pareto optimality, saddle-point interchangeability,
  mixed best-response support criteria, convex–concave quadratic games, and Sion /
  von Neumann minimax theorems.
- **Dynamic** ([GameTheoryLib.Dynamic](GameTheoryLib/Dynamic.lean):
  [Defs](GameTheoryLib/Dynamic/Defs.lean),
  [Observation](GameTheoryLib/Dynamic/Observation.lean),
  [Invariance](GameTheoryLib/Dynamic/Invariance.lean),
  [InvariantCover](GameTheoryLib/Dynamic/InvariantCover.lean),
  [Guarantees](GameTheoryLib/Dynamic/Guarantees.lean),
  [Minimax](GameTheoryLib/Dynamic/Minimax.lean),
  [FeedbackNash](GameTheoryLib/Dynamic/FeedbackNash.lean),
  [LQ](GameTheoryLib/Dynamic/LQ.lean),
  [Reachability](GameTheoryLib/Dynamic/Reachability.lean)):
  finite-horizon trajectories and costs to go, causal observations and
  policy-lifting refinements, worst-case guarantee monotonicity, minimax dynamic
  programming and feedback saddles, feedback Nash verification, zero-sum
  Riccati feedback and disturbance attenuation, controlled invariance,
  safety, reachability, and noiseless invariance covers. For two controllers
  with separate quadratic costs, the [coupled Riccati equations](GameTheoryLib/Dynamic/LQ/Nash/CoupledRiccati.lean)
  give a [feedback Nash equilibrium](GameTheoryLib/Dynamic/LQ/Nash/Verification.lean)
  under symmetric weights, strict convexity in each player's action and
  invertibility of the joint response matrix at each step. Neither player
  can improve by deviating after any history.
- **[ExtensiveForm](GameTheoryLib/ExtensiveForm.lean)** covers
  [finite game trees](GameTheoryLib/ExtensiveForm/Basic.lean) with chance moves
  and information sets. The [normal-form reduction](GameTheoryLib/ExtensiveForm/NormalForm.lean)
  preserves expected terminal payoffs and both pure and mixed Nash equilibria.
  [Kuhn's theorem](GameTheoryLib/ExtensiveForm/Kuhn.lean) identifies mixed and
  [behavioral strategies](GameTheoryLib/ExtensiveForm/Behavioral.lean) under
  [perfect recall](GameTheoryLib/ExtensiveForm/PerfectRecall.lean).
  With perfect information, [backward induction](GameTheoryLib/ExtensiveForm/BackwardInduction.lean)
  yields a pure [subgame-perfect equilibrium](GameTheoryLib/ExtensiveForm/Subgame.lean)
  and, in zero-sum games, [pure saddle values](GameTheoryLib/ExtensiveForm/ZeroSum/SaddlePoint.lean)
  after every history. [History trees](GameTheoryLib/ExtensiveForm/FeedbackNash.lean)
  connect subgame perfection to feedback Nash. The [entry](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean)
  and [centipede](GameTheoryLib/Examples/ExtensiveForm/Centipede.lean) games show how
  off-path choices distinguish Nash equilibria from subgame-perfect ones.
- **[Information](GameTheoryLib/Information.lean)** models [static teams](GameTheoryLib/Information/Teams/Defs.lean)
  whose agents choose rules based on private signals. [Radner optimality](GameTheoryLib/Information/Teams/Radner.lean)
  shows when checking one agent at a time certifies a global minimum.
  The result allows binding constraints on rules and signals of probability zero.
  For [statistical experiments](GameTheoryLib/Information/Experiments/Defs.lean),
  [Blackwell comparison](GameTheoryLib/Information/Experiments/Blackwell.lean)
  shows that garbling a signal cannot reduce optimal Bayes or minimax risk.
  The proof works for arbitrary alphabets with finitely supported laws.
- **[Repeated](GameTheoryLib/Repeated.lean)** covers discounted zero-sum
  [stochastic games](GameTheoryLib/Repeated/Stochastic/Shapley.lean) (Shapley contraction
  and [stationary mixed saddles](GameTheoryLib/Repeated/Stochastic/Optimality.lean)) and
  [no-regret learning](GameTheoryLib/Repeated/NoRegret.lean) (finite-time
  [Hedge](GameTheoryLib/Repeated/NoRegret/Hedge.lean) and
  [dual averaging](GameTheoryLib/Repeated/NoRegret/DualAveraging.lean) regret bounds,
  [coarse correlated equilibria](GameTheoryLib/Repeated/NoRegret/CoarseCorrelated.lean),
  [empirical zero-sum saddle gaps](GameTheoryLib/Repeated/NoRegret/ZeroSum.lean), and
  [the price of anarchy of no-regret play](GameTheoryLib/Repeated/NoRegret/PriceOfAnarchy.lean)).
  [Learning in games](GameTheoryLib/Repeated/Learning.lean) proves that
  [dual averaging](GameTheoryLib/Repeated/Learning/Convergence.lean) approaches
  variationally stable sets, also when the players
  [do not know their weights](GameTheoryLib/Repeated/Learning/Decentralized.lean), and
  the equilibria of [concave potential games](GameTheoryLib/Repeated/Learning/Potential.lean).
  [Fictitious play](GameTheoryLib/Repeated/Learning/FictitiousPlay.lean) has approximate
  equilibrium beliefs in finite potential games.
- **MeanField** ([GameTheoryLib.MeanField](GameTheoryLib/MeanField.lean):
  [BestReplyAveraging](GameTheoryLib/MeanField/BestReplyAveraging.lean),
  [Basic](GameTheoryLib/MeanField/Basic.lean),
  [FinitePopulation](GameTheoryLib/MeanField/FinitePopulation.lean),
  [Flow](GameTheoryLib/MeanField/Flow.lean),
  [Monotone](GameTheoryLib/MeanField/Monotone.lean),
  [Potential](GameTheoryLib/MeanField/Potential.lean),
  [Variational](GameTheoryLib/MeanField/Variational.lean)):
  discrete-time mean field games, the flow generated by a policy, exact and
  approximate equilibria, equilibrium as a variational inequality over flows,
  uniqueness and existence for monotone payoffs, potential games,
  approximate Nash equilibria with finitely many players, and error bounds for
  policies computed by averaging best replies.
- **MathlibExtras** ([GameTheoryLib.MathlibExtras](GameTheoryLib/MathlibExtras.lean):
  [StdSimplex](GameTheoryLib/MathlibExtras/StdSimplex.lean),
  [SimplexSlice](GameTheoryLib/MathlibExtras/SimplexSlice.lean),
  [GenericMatrix](GameTheoryLib/MathlibExtras/GenericMatrix.lean),
  [StdSimplexPMF](GameTheoryLib/MathlibExtras/StdSimplexPMF.lean),
  [EmpiricalLaw](GameTheoryLib/MathlibExtras/EmpiricalLaw.lean),
  [FirstOrder](GameTheoryLib/MathlibExtras/FirstOrder.lean),
  [FrankWolfe](GameTheoryLib/MathlibExtras/FrankWolfe.lean),
  [MetricProjection](GameTheoryLib/MathlibExtras/MetricProjection.lean),
  [Projection](GameTheoryLib/MathlibExtras/Projection.lean),
  [Pseudoinverse](GameTheoryLib/MathlibExtras/Pseudoinverse.lean),
  [Helmholtz](GameTheoryLib/MathlibExtras/Helmholtz.lean),
  [MirrorMap](GameTheoryLib/MathlibExtras/MirrorMap.lean),
  [Mixture](GameTheoryLib/MathlibExtras/Mixture.lean),
  [MonotoneVI](GameTheoryLib/MathlibExtras/MonotoneVI.lean),
  [NegEntropy](GameTheoryLib/MathlibExtras/NegEntropy.lean),
  [MultiAffine](GameTheoryLib/MathlibExtras/MultiAffine.lean),
  [PiL2](GameTheoryLib/MathlibExtras/PiL2.lean),
  [VariationalInequality](GameTheoryLib/MathlibExtras/VariationalInequality.lean),
  [SchurComplement](GameTheoryLib/MathlibExtras/SchurComplement.lean),
  [StepSizes](GameTheoryLib/MathlibExtras/StepSizes.lean),
  [StrongConvexity](GameTheoryLib/MathlibExtras/StrongConvexity.lean),
  [QuadraticOptimization](GameTheoryLib/MathlibExtras/QuadraticOptimization.lean),
  [TrajectoryMeasure](GameTheoryLib/MathlibExtras/TrajectoryMeasure.lean),
  [Hoeffding](GameTheoryLib/MathlibExtras/Hoeffding.lean)):
  reusable convex-simplex, simplex PMF/Bochner-integral, exponential-moment
  (Hoeffding), Ionescu–Tulcea trajectory-measure, concave first-order optimality,
  Frank–Wolfe rates, quadratic minimization, block-matrix Schur-complement, Hilbert metric
  projection, mirror-map, entropy and softmax, and contracting projected-step lemmas.
- **Examples** ([GameTheoryLib.Examples](GameTheoryLib/Examples.lean), organized by pillar under
  [NormalForm](GameTheoryLib/Examples/NormalForm.lean),
  [Dynamic](GameTheoryLib/Examples/Dynamic.lean),
  [ExtensiveForm](GameTheoryLib/Examples/ExtensiveForm.lean),
  [Information](GameTheoryLib/Examples/Information.lean),
  [Repeated](GameTheoryLib/Examples/Repeated.lean), and
  [MeanField](GameTheoryLib/Examples/MeanField.lean)):
  worked games and counterexamples covering
  [pure](GameTheoryLib/Examples/NormalForm/MatchingPennies.lean) and
  [mixed](GameTheoryLib/Examples/NormalForm/MixedMatchingPennies.lean) matching pennies,
  [MatchingPenniesExit](GameTheoryLib/Examples/NormalForm/MatchingPenniesExit.lean),
  [quadratic minimax thresholds](GameTheoryLib/Examples/NormalForm/QuadraticMinimax.lean),
  [quadratic saddle thresholds](GameTheoryLib/Examples/NormalForm/QuadraticSaddle.lean),
  [two-route congestion](GameTheoryLib/Examples/NormalForm/TwoRoute.lean),
  [a congestion game with price of anarchy 5/2](GameTheoryLib/Examples/NormalForm/CyclicCongestion.lean),
  [exact potentials of symmetric two-by-two games](GameTheoryLib/Examples/NormalForm/PotentialPrisonersDilemma.lean),
  [the max-cut game](GameTheoryLib/Examples/NormalForm/MaxCut.lean),
  [a weighted potential without an exact one](GameTheoryLib/Examples/NormalForm/WeightedPrisonersDilemma.lean),
  [games separating the three kinds of potential](GameTheoryLib/Examples/NormalForm/PotentialClasses.lean),
  [a pseudo-potential game with a best-response cycle](GameTheoryLib/Examples/NormalForm/PseudoPotentialCycle.lean),
  [Stackelberg commitment and tie-breaking](GameTheoryLib/Examples/NormalForm/Stackelberg.lean),
  [coupled quadratic VIs](GameTheoryLib/Examples/NormalForm/CoupledQuadratic.lean),
  [cyclic crowding without a potential](GameTheoryLib/Examples/NormalForm/CyclicCrowding.lean),
  [variational stability without monotonicity](GameTheoryLib/Examples/NormalForm/SquareRootLoss.lean),
  [Cournot competition](GameTheoryLib/Examples/NormalForm/Cournot.lean) and
  [its learning dynamics](GameTheoryLib/Examples/Repeated/CournotLearning.lean),
  [learning in the coupled quadratic game](GameTheoryLib/Examples/Repeated/CoupledQuadraticLearning.lean),
  [monotone fields without convergence](GameTheoryLib/Examples/Repeated/BilinearDualAveraging.lean),
  [learning with two payoff scales](GameTheoryLib/Examples/Repeated/WeightedLearning.lean),
  [fictitious play that never coordinates](GameTheoryLib/Examples/Repeated/FictitiousPlay.lean),
  [a strictly concave potential with many equilibria](GameTheoryLib/Examples/NormalForm/ConcavePotentialTies.lean),
  [bilinear games with symmetric influence](GameTheoryLib/Examples/NormalForm/BilinearGame.lean),
  [a coordination game in mixed strategies](GameTheoryLib/Examples/NormalForm/Coordination.lean),
  [bounded payoffs with an unbounded ordinal potential](GameTheoryLib/Examples/NormalForm/UnboundedPotential.lean),
  [Hodge decompositions of 2×2 games](GameTheoryLib/Examples/NormalForm/HodgeDecomposition.lean),
  [CMOP11 flows, bimatrix examples, and Pareto counterexample](GameTheoryLib/Examples/NormalForm/CMOP11.lean),
  [sign cancellation](GameTheoryLib/Examples/Dynamic/SignCancellation.lean),
  [move-order gaps](GameTheoryLib/Examples/Dynamic/Minimax.lean),
  [backup-power feedback Nash](GameTheoryLib/Examples/Dynamic/BackupPower.lean),
  [controlled invariance covers](GameTheoryLib/Examples/Dynamic/SignInvariance.lean),
  [sharp two-stage attenuation](GameTheoryLib/Examples/Dynamic/ScalarLQ.lean),
  [scalar feedback Nash with unequal effort penalties](GameTheoryLib/Examples/Dynamic/ScalarLQNash.lean),
  [estimation from private bits](GameTheoryLib/Examples/Information/TeamEstimation.lean),
  [a nonconvex team](GameTheoryLib/Examples/Information/NonconvexTeam.lean),
  [optimal error after degrading a binary sensor](GameTheoryLib/Examples/Information/BinarySensor.lean),
  [sequential entry deterrence](GameTheoryLib/Examples/ExtensiveForm/EntryDeterrence.lean),
  [the centipede game](GameTheoryLib/Examples/ExtensiveForm/Centipede.lean),
  [imperfect recall](GameTheoryLib/Examples/ExtensiveForm/ImperfectRecall.lean),
  [two-state discounted stochastic play](GameTheoryLib/Examples/Repeated/TwoState.lean),
  [cycling and Hedge in repeated matching pennies](GameTheoryLib/Examples/Repeated/NoRegret.lean),
  [the exact regret of dual averaging](GameTheoryLib/Examples/Repeated/OnlineLinear.lean),
  [Hedge with two actions](GameTheoryLib/Examples/Repeated/LogisticHedge.lean),
  [a population that spreads over two sites](GameTheoryLib/Examples/MeanField/TwoSites.lean), and
  [a potential maximizer that is not an equilibrium](GameTheoryLib/Examples/MeanField/PushingCost.lean).

### Worked example: matching pennies with an exit

Each cell gives the row player's payoff first. `Exit` strictly dominates `Top`
and `Bottom`; once both disappear, `Left` strictly dominates `Right`, leaving
**(Exit, Left)** as the unique pure Nash equilibrium — yet the four cells of
the original 2×2 subgame form a cycle of strictly improving unilateral moves:

| Row action | Left | Right |
|---|---:|---:|
| Top | (1, 0) | (0, 1) |
| Bottom | (0, 1) | (1, 0) |
| Exit | **(2, 1)** | (2, 0) |

```text
(Top, Left)     → (Top, Right)
     ↑                  ↓
(Bottom, Left)  ← (Bottom, Right)
```

## Use GameTheoryLib in another project

Copy [lean-toolchain](lean-toolchain) into your downstream project and add
`GameTheoryLib` to `lakefile.toml` (replacing `COMMIT` with a commit SHA from
`git rev-parse HEAD`):

```toml
[[require]]
name = "GameTheoryLib"
git = "https://github.com/hassanmunif/GameTheoryLib"
rev = "COMMIT"
```

See [tests/Consumer.lean](tests/Consumer.lean) for a minimal downstream usage
example checked on every CI run.

## Verification

- **No unfinished proofs:** [lakefile.toml](lakefile.toml) passes `-EhasSorry`
  to every `GameTheoryLib` target.
- **Whole-package axiom sweep:** [Audit.lean](Audit.lean) walks every `.lean`
  file under `GameTheoryLib/` and verifies that every declaration (public and
  private) uses only Lean's standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), and prints explicit reports for headline theorems.

## License and citation

Licensed under the [Apache License 2.0](LICENSE) (matching Mathlib). If you use
GameTheoryLib in research, please cite it using [CITATION.cff](CITATION.cff)
(DOI: [10.5281/zenodo.25460552](https://doi.org/10.5281/zenodo.25460552)).

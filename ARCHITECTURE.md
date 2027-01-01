# GameTheoryLib · Architecture & Conventions

> **Authority & Status.** Local Lean source files and passing `node check.mjs`
> runs define **current** repository state under the package name
> `GameTheoryLib`. This document defines the library's representation-first
> architecture and canonical mathematical/Lean conventions (completed from the
> earlier Phase 0–3 layout in [plans/REFACTOR.md](plans/REFACTOR.md)).

---

## 1. Core Architectural Principle: Representation-First Pillars

Game theory has two orthogonal axes:

1. **Mathematical representation / structural layer:** normal form (strategic
   games), state-space dynamic form, extensive form (game trees), repeated /
   stochastic play, coalitional (characteristic-function) form, population
   games, mean field games, and information structures.
2. **Payoff / equilibrium properties:** zero-sum vs. non-zero-sum, potential /
   harmonic, Stackelberg commitment, Nash / minimax / feedback equilibria.

A directory tree is one-dimensional, so mixing both axes at the top level
creates collisions. `GameTheoryLib` therefore follows three strict structural rules:

1. **Top-level pillars correspond to representations and orthogonal layers, not
   payoff properties.**
   Zero-sum is a *payoff property*, not a representation, so each representation
   owns its own zero-sum theory: `NormalForm/ZeroSum/`, `Dynamic/Minimax`, and
   `ExtensiveForm/ZeroSum/`.
2. **One-way bridge rule.**
   Imports flow strictly upward from simpler to richer representations. Whenever
   a richer representation induces a normal-form game (such as `policyGame` in
   `Dynamic/Guarantees` or `ExtensiveGame.toNormalForm` in `ExtensiveForm/NormalForm`), that
   bridge lives in the **richer** representation's pillar and imports
   `NormalForm/`.
3. **Leaf-only cross-pillar bridges & emergent DAG depth.**
   Cross-pillar bridges must live in dedicated leaf modules (such as
   `ExtensiveForm/FeedbackNash.lean`, `MeanField/Population.lean`,
   `Population/NormalForm.lean`, or future `MeanField/LQ/`), never in a pillar's
   `Defs.lean` or `Basic.lean`, so core definitions stay low-coupling. Pillar
   layers (`L0`/`L1`/`L2`/`L3+` on the dependency graph) are emergent
   longest-path depths in the acyclic import DAG. The bridges from
   `Information/Experiments` to `Repeated/{PublicMonitoring, PrivateMonitoring}` leave the core
   `RepeatedGame` independent of experiments. Planned bridges include
   `Information ──► Dynamic` and `Dynamic/LQ ──► MeanField`.

Create a new top-level pillar or subdirectory **only** when landing proved,
`sorry`-free Lean code for it — never commit empty placeholder directories.

---

## 2. Module Layout

Active modules (see [PHASES.md](PHASES.md) for current phase status) and planned extensions follow
the tree below. Umbrella `.lean` files marked *(umbrella)* are import-only
and own zero declarations.

```text
GameTheoryLib.lean                      (umbrella) exports all reusable theory pillars
GameTheoryLib/
├── MathlibExtras.lean                  (umbrella)
├── MathlibExtras/                      general math with ZERO game semantics (staged for Mathlib; sorted)
│   ├── Berge.lean                        Berge's maximum theorem
│   ├── Brouwer.lean                      Brouwer's fixed-point theorem
│   ├── ConcaveEnvelope.lean              concave envelopes & optimal splittings on the simplex
│   ├── ConvexApproximation.lean          Euclidean balls and Hausdorff approximation from within
│   ├── ConvexDuality.lean                Slater's condition, strong duality & convex KKT conditions
│   ├── CoordinateSeparation.lean         opposite rankings and strict coordinate minima
│   ├── DiscountedChain.lean              discounted sums as expectations over paths
│   ├── DiscountedComparison.lean         bounded gaps and Markov averages on arbitrary memory spaces
│   ├── DiscountedExpectation.lean        bounded Bellman values with arbitrary states and finite draws
│   ├── DiscountedOptimum.lean            optimal selectors after observing a random label
│   ├── DiscountedStream.lean             normalized averages and Bellman inequalities for sequences
│   ├── DiscountedSum.lean                discounted sums and occupancies of a finite Markov chain
│   ├── DiscountedTrajectory.lean         bounds and identities for history-dependent discounted rewards
│   ├── EmpiricalLaw.lean                 expected ℓ¹ error of independent draws
│   ├── Entropy.lean                      Shannon entropy of finitely supported laws
│   ├── FinsetInversion.lean              inversion of sums over subsets
│   ├── FirstOrder.lean                   first-order optimality on convex sets and coordinate minima
│   ├── FrankWolfe.lean                   curvature bounds & Frank–Wolfe rates for value and gap
│   ├── GenericMatrix.lean                Haar-null singular sets in linear matrix families
│   ├── Gibbs.lean                        Gibbs distributions & their variational principle
│   ├── GlobalSolution.lean               global solutions of bounded Lipschitz differential equations
│   ├── Helmholtz.lean                    three-term complexes and finite simple graph flows
│   ├── Hoeffding.lean                    exponential moment bounds for real simplex averages
│   ├── KKT.lean                          Karush–Kuhn–Tucker theorem without convexity
│   ├── KakutaniFan.lean                  Kakutani–Fan–Glicksberg & Schauder–Tychonoff fixed points
│   ├── KyFan.lean                        Ky Fan's inequality & VIs without monotonicity
│   ├── LinearProgramming.lean            Farkas' lemma & linear programming duality
│   ├── MarkovLimit.lean                  harmonic decomposition and limits of finite Markov rewards
│   ├── MetricProjection.lean             Hilbert metric projection & nonexpansiveness
│   ├── MirrorMap.lean                    mirror maps, Fenchel coupling & products of regularizers
│   ├── Mixture.lean                      mixtures of two laws as paths in the simplex
│   ├── MonotoneVI.lean                   Minty's lemma & monotone existence on compact sets
│   ├── MultiAffine.lean                  first-order expansion of averages over players
│   ├── NegEntropy.lean                   negative entropy on the simplex & its mirror map softmax
│   ├── PiL2.lean                         feasible displacements in finite Hilbert products
│   ├── ProbabilityMeasureFixedPoint.lean fixed points & maximizers for probability measures
│   ├── ProductLaw.lean                   changing the factors of a product law
│   ├── ProductMeasure.lean               changing one factor of a product measure
│   ├── Projection.lean                   nearest point characterization of a subspace projection
│   ├── Pseudoinverse.lean                Moore–Penrose equations and orthogonal projections
│   ├── QuadraticOptimization.lean        completing the square & quadratic minimization
│   ├── RelativeEntropy.lean              relative entropy of finite distributions
│   ├── SchurComplement.lean              block-matrix Schur complements & invertibility
│   ├── SignalInterpolation.lean          interpolation under independent probability rows
│   ├── SimplexProjection.lean            nearest law to a vector on a finite set
│   ├── SimplexProduct.lean               simultaneous maximizers on products of simplices
│   ├── SimplexSlice.lean                 mass-preserving perturbations & affine dimension
│   ├── SimplexTopology.lean              neighborhoods in the simplex
│   ├── SimplexTracking.lean              exact discounted frequencies and uniform tail bounds
│   ├── SmallSupport.lean                 nonnegative combinations with few terms
│   ├── StandardFunction.lean             monotone scalable maps, unique fixed points & convergence
│   ├── StdSimplex.lean                   weighted averages, simplex convexity & extrema
│   ├── StdSimplexPMF.lean                PMF conversion & Bochner integral for real simplices
│   ├── StepSizes.lean                    limits along steps with infinite sum
│   ├── StrongConvexity.lean              quadratic growth at minimizers
│   ├── TrajectoryMeasure.lean            Ionescu–Tulcea laws and integration over finite prefixes
│   ├── VariationalInequality.lean        VIs, monotonicity, stable sets & contracting projected steps
│   └── WaterFilling.lean                 optimal split of a budget over logarithmic returns
│
├── NormalForm.lean                     (umbrella)
├── NormalForm/                         normal-form representation & general normal-form theory
│   ├── Basic.lean                        StrategicGame, Profile, deviate, BestResponse, Nash
│   ├── TwoPlayer.lean                    TwoPlayer, TwoPlayerGame, ZeroSumGame (def) & bridges
│   ├── MixedStrategy.lean                mixed extensions, expectations & two-player payoff formulas
│   ├── ApproximateNash.lean              ε-equilibria, ε-improvements & payoff perturbations
│   ├── BestResponseEquivalence.lean      mixed best responses & transfer of approximate equilibria
│   ├── Constrained.lean                  ConstrainedGame & toStrategicGame
│   ├── ConstrainedPiLp.lean              PiLp 2 product feasibility & profile equivalence
│   ├── ContinuousGames.lean              mixed equilibria of continuous games
│   ├── Correlated.lean                   departure functions, CE, CCE, product laws & perturbations
│   ├── Dominance.lean                    strict dominance, IESDS, dominance-solvable uniqueness
│   ├── Existence.lean                    Nash equilibria of concave games & finite games
│   ├── Improvement.lean                  Improves, maximal paths, existence & Nash ↔ no improvement
│   ├── Pareto.lean                       Pareto dominance, existence & payoff-sum maximizers
│   ├── Smoothness.lean                   smooth games & price of anarchy bounds
│   ├── Stackelberg.lean                  leader–follower commitment, tie-breaking & value bounds
│   ├── StandardBestResponse.lean         unique equilibria & convergence for standard best responses
│   ├── Supermodular.lean                 greatest & least pure equilibria, two-player submodular games
│   ├── ConcaveVI.lean                    Hilbert-space concave games & variational inequalities
│   ├── VariationalStability.lean         stable sets, Nash equilibria & concave potentials
│   ├── Potential.lean                  (umbrella)
│   ├── Potential/                        potential and congestion games (Phases 2A, 2E–2H, 8C)
│   │   ├── Basic.lean                      exact / ordinal / generalized potentials & convergence
│   │   ├── Exact.lean                      uniqueness, four-cycle & closed-path tests
│   │   ├── Constructions.lean              dummy terms, symmetric interactions, sums & restrictions
│   │   ├── Interaction.lean                exact potentials as sums of terms of groups of players
│   │   ├── Weighted.lean                   one payoff scale per player, reduction to exact potentials
│   │   ├── Ordinal.lean                    weak improvement cycles & existence of ordinal potentials
│   │   ├── BestResponse.lean               best-response & pseudo-potentials, best-response play
│   │   ├── Congestion.lean                 unweighted congestion games & Rosenthal's potential
│   │   ├── AffineCongestion.lean           social cost & equilibrium bounds for affine congestion games
│   │   ├── Concave.lean                    compact existence, Nash = maximizer for concave potentials
│   │   ├── Mixed.lean                      potentials of mixed extensions
│   │   ├── CrossDerivative.lean            equal cross-derivatives ↔ exact potential
│   │   └── Approximate.lean                bounded potential paths & re-export of ApproximateNash
│   ├── ZeroSum.lean                    (umbrella)
│   ├── ZeroSum/                          zero-sum normal-form theory
│   │   ├── SaddlePoint.lean                pure saddles, security values & interchangeability
│   │   ├── MixedStrategy.lean              expected cost, mixedExtension & support optimality
│   │   ├── Minimax.lean                    Sion continuous minimax & von Neumann finite minimax
│   │   ├── Stackelberg.lean                minimizing leader & upper security value
│   │   ├── Quadratic.lean                  convex–concave quadratic saddles & Schur complements
│   │   └── StateQuadratic.lean             state-parameterized feedback gains & quadratic value matrices
│   ├── Decomposition.lean              (umbrella)
│   └── Decomposition/                    Candogan–Menache–Ozdaglar–Parrilo decomposition (2D, C1–3)
│       ├── PayoffSpace.lean                fixed-action PayoffSpace A ℝ & StrategicGame.ofPayoff
│       ├── FlowGraph.lean                  unilateral-deviation graph & coboundary operator δ₀
│       ├── Helmholtz.lean                  game triangles, curl, Laplacians & orthogonal flow splitting
│       ├── Subspaces.lean                  potential, harmonic & non-strategic subspaces & isometry
│       ├── Harmonic.lean                   pure & mixed Nash, indifference, cut sums & genericity
│       ├── Hodge.lean                      unique orthogonal decomposition G = G_pot + G_harm + G_nonstrat
│       ├── Operators.lean                  player gradients, pseudoinverses & explicit Hodge components
│       ├── Dimensions.lean                 kernel bases, constant potentials & subspace dimensions
│       ├── Bimatrix.lean                   square formulas & rectangular checkerboard basis
│       ├── ZeroSum.lean                    zero-sum and identical-interest intersections
│       ├── NearPotential.lean              nearest potential and harmonic games & equilibrium bounds
│       ├── Efficiency.lean                 negative regret and Pareto optimality of pure equilibria
│       ├── HarmonicCE.lean                 Haar-null pure equilibria, CE equations & dimension bounds
│       ├── BimatrixCE.lean                 matrix kernels, independence & affine dimension
│       └── GenericRank.lean                generic rank & two-player equilibrium theorems
│
├── Dynamic.lean                        (umbrella)
├── Dynamic/                            state-space multi-stage & control games
│   ├── Defs.lean                         DynamicGame, History, JointRule, trajectory, totalCost, costToGo
│   ├── Observation.lean                  causal observations, policies & refinement decoders
│   ├── Invariance.lean                   stationary controlledPre, IsControlledInvariant, safetySet, reachSet (`Invariance` ns)
│   ├── InvariantCover.lean               noiseless memoryless invariance covers (`Invariance` ns)
│   ├── Guarantees.lean                   AdversaryObservation, policyGame bridge & observation monotonicity
│   ├── Minimax.lean                      minimax DP, continuationGame & feedback saddles
│   ├── FeedbackNash.lean                 stage games, subgames & feedback Nash verification
│   ├── Existence.lean                    feedback equilibria from equilibria of the stage games
│   ├── Reachability.lean                 CanStaySafe, CanReachSafely & invariant-code trajectories
│   ├── LQ.lean                         (umbrella)
│   └── LQ/                               finite-horizon linear-quadratic games
│       ├── ZeroSum.lean                  (umbrella)
│       ├── ZeroSum/                        zero-sum LQ games & disturbance attenuation (Phase 4B)
│       │   ├── Defs.lean                     ZeroSumLQGame, stageGame, riccati, WellPosed & feedback gains
│       │   ├── Riccati.lean                  invertibility, positive semidefiniteness & closed forms
│       │   ├── Verification.lean             feedback saddles, cost to go & H∞ energy bounds
│       │   └── Existence.lean                solvability for large attenuation levels
│       ├── Nash.lean                     (umbrella)
│       └── Nash/                           non-zero-sum LQ feedback Nash games (Phase 4C)
│           ├── Defs.lean                     NashLQGame, joint response matrix & coupled recursion
│           ├── CoupledRiccati.lean           symmetry, stationarity & unique stage Nash profiles
│           ├── Verification.lean             cost identities, unilateral bounds & feedback Nash
│           └── Existence.lean                solvability for scalar states, equal costs & large effort weights
│
├── Information.lean                    (umbrella)
├── Information/                        information structures and decentralized decisions
│   ├── Teams.lean                      (umbrella)
│   ├── Teams/                            decentralized teams (Phase 4D)
│   │   ├── Defs.lean                       StaticTeam, expected cost, policy game and optimality
│   │   └── Radner.lean                     convexity, differentiability and Radner optimality
│   ├── Experiments.lean                (umbrella)
│   ├── Experiments/                      comparison of experiments (Phase 5D)
│   │   ├── Defs.lean                       channels, randomized rules, garbling and risk
│   │   ├── Posterior.lean                  Bayes' rule & splittings of the prior
│   │   ├── Blackwell.lean                  simulation, risk-set inclusion and optimal risks
│   │   └── BlackwellConverse.lean          garbling from Bayes risks, finite states and signals
│   ├── Communication.lean              (umbrella)
│   └── Communication/                    strategic communication (Phase 5E)
│       ├── Persuasion.lean                 PersuasionGame, optimal experiments & their value
│       └── CheapTalk.lean                  equilibria without commitment & babbling
├── Repeated.lean                       (umbrella)
├── Repeated/                           stochastic games and repeated play
│   ├── Approachability.lean            (umbrella)
│   ├── Approachability/                  repeated games with vector payoffs (Phase 5B)
│   │   ├── Defs.lean                       VectorGame, strategies, path law & average payoff
│   │   ├── Response.lean                   responses in a target & half-spaces that contain it
│   │   ├── Steering.lean                   Blackwell's strategy & its mean-square rate
│   │   ├── Basic.lean                      approachable convex targets (Blackwell's theorem)
│   │   └── BSet.lean                       approachable targets that need not be convex
│   ├── Discounted.lean                 (umbrella)
│   ├── Discounted/                       pure and behavioral play with perfect monitoring
│   │   ├── Defs.lean                       histories, strategies, paths and normalized payoffs
│   │   ├── OneShot.lean                    subgame perfection via one-shot deviations
│   │   ├── NashReversion.lean              credible punishment and discount thresholds
│   │   ├── Automaton.lean                  public states, continuation and accessible-state tests
│   │   ├── SelfGeneration.lean             promises and compactness of pure SPE payoffs
│   │   ├── PenalCodes.lean                 simple strategies and optimal penal codes
│   │   ├── Convexification.lean            deterministic paths for feasible payoffs
│   │   ├── PureMinmax.lean                 pure individual rationality and attainment
│   │   ├── PureFolk.lean                   fixed-length punishments and pure folk theorems
│   │   ├── NonEquivalentUtilities.lean     NEU and full-dimensional games
│   │   ├── Behavioral.lean                 expected payoffs, one-shot deviations and pure embedding
│   │   ├── BehavioralGeneration.lean       indifference on support and self-generation
│   │   ├── MixedMinmax.lean                independent punishments and two-player security values
│   │   ├── MixedIncentives.lean            restart after unsupported actions and the minmax bound
│   │   ├── MixedBlock.lean                 compensation for realized payoffs during punishments
│   │   └── MixedFolk.lean                  mixed-minmax folk theorem with a fixed punishment length
│   ├── IncompleteInformation.lean      (umbrella)
│   ├── IncompleteInformation/            zero-sum play with one informed player (Phase 5H)
│   │   ├── Defs.lean                       IncompleteInfoGame, average game & expected average cost
│   │   ├── Lottery.lean                    private lotteries as strategies (Kuhn's theorem)
│   │   ├── Informed.lean                   splitting strategies of the informed player
│   │   ├── Uninformed.lean                 steering strategies of the uninformed player
│   │   └── Value.lean                      finite and uniform values (Aumann–Maschler)
│   ├── PublicMonitoring.lean           (umbrella)
│   ├── PublicMonitoring/                 repeated games with public signals
│   │   ├── Defs.lean                       PublicGame, signal promises and the generating operator
│   │   ├── Strategies.lean                 public plans, trajectories and payoff verification
│   │   ├── Deviation.lean                  perfect public equilibrium and private deviations
│   │   ├── BestReply.lean                  simultaneous deterministic public best replies
│   │   ├── SelfGeneration.lean             factorization with and without public correlation
│   │   ├── Perfect.lean                    identity experiment and behavioral SPE
│   │   ├── Compact.lean                    compact decompositions and payoff sets
│   │   ├── Iteration.lean                  decreasing iteration from the feasible hull
│   │   ├── Discount.lean                   patience and local self-generation
│   │   ├── BlackwellOrder.lean             comparison of public experiments
│   │   ├── HalfSpace.lean                  normalized transfers, scores and outer bounds
│   │   ├── Limit.lean                      local self-generation on balls and Hausdorff convergence
│   │   ├── Rank.lean                       deviation laws, rank and orthogonal transfers
│   │   └── FolkTheorem.lean                stage Nash and mixed minmax threats under public monitoring
│   ├── PrivateMonitoring.lean          (umbrella)
│   ├── PrivateMonitoring/                repeated games with private signals
│   │   ├── Strategies.lean                 joint report law, private histories and discounted payoffs
│   │   ├── Automaton.lean                  dated local states and belief-free profiles
│   │   ├── BeliefFree.lean                 one-shot verification and bounded payoff certificates
│   │   ├── Decomposition.lean              two-player regimes and strong decompositions
│   │   ├── SelfGeneration.lean             implementation by local promise states
│   │   ├── Factorization.lean              product menus, stationary converse and dated characterization
│   │   └── BlackwellOrder.lean             convexification and marginal experiment comparison
│   ├── Stochastic.lean                 (umbrella)
│   ├── Stochastic/                       discounted stochastic games (zero-sum: Phase 5A)
│   │   ├── Defs.lean                       ZeroSumStochasticGame, behavioral strategies and auxiliary games
│   │   ├── Shapley.lean                    Bellman contraction and unique fixed point
│   │   ├── Discounted.lean                 path measures, discounted costs and truncation bounds
│   │   ├── Optimality.lean                 verification and stationary mixed saddles
│   │   ├── NPlayer.lean                    (umbrella)
│   │   └── NPlayer/                        any number of payoff-maximizing players (Phase 5G)
│   │       ├── Defs.lean                     StochasticGame, stationary policies and auxiliary games
│   │       ├── Value.lean                    values and one-step equations
│   │       ├── Paths.lean                    history-dependent strategies and path expectations
│   │       ├── BestResponse.lean             deterministic best responses and Nash policies
│   │       ├── Existence.lean                Nash policies of finite games (Fink's theorem)
│   │       ├── MarkovPotential.lean          Markov potentials and deterministic Nash policies
│   │       ├── PolicyGradient.lean           visits, policy gradients and stationary policies
│   │       ├── Smoothness.lean               quadratic bound for Markov potentials
│   │       └── GradientPlay.lean             independent projected gradient play and its rate
│   ├── StochasticFolk.lean             (umbrella)
│   ├── StochasticFolk/                   public plans in observed stochastic games
│   │   ├── Plan.lean                       public memory and normalized payoffs
│   │   ├── Verification.lean               behavioral replies and one-shot deviations
│   │   ├── Pure.lean                       pure histories, stationary policies and statewise minmax
│   │   ├── SelfGeneration.lean             greatest bounded family of pure equilibrium payoffs
│   │   ├── Minmax.lean                     stationary threat and response certificates
│   │   ├── Renewal.lean                    geometric stopping and renewal values
│   │   ├── Punishment.lean                 public punishment and reward blocks
│   │   ├── Patience.lean                   discount limits and stopping probabilities
│   │   ├── SecurityLimit.lean              convergence of pure minmax values
│   │   ├── Implementation.lean             release lotteries and implementation
│   │   ├── Limits.lean                     feasible payoffs and strict cross-state gaps
│   │   ├── FolkTheorem.lean                stationary and commonly feasible targets
│   │   └── Communication.lean              reachability, security and irreducible games
│   ├── NoRegret.lean                   (umbrella)
│   ├── NoRegret/                         learning from repeated play
│   │   ├── Defs.lean                       external regret and empirical distributions
│   │   ├── Hedge.lean                      exponential weights and finite-time bounds
│   │   ├── DualAveraging.lean              scores, mirror steps and linear regret
│   │   ├── EntropicHedge.lean              Hedge as dual averaging with negative entropy
│   │   ├── CoarseCorrelated.lean           fixed deviations and empirical joint play
│   │   ├── PriceOfAnarchy.lean             price of anarchy of no-regret play
│   │   └── ZeroSum.lean                    empirical marginal gap and minimax errors
│   ├── Learning.lean                   (umbrella)
│   └── Learning/                         convergence of play to equilibria (Phase 5F)
│       ├── Convergence.lean                dual averaging & variationally stable sets
│       ├── Decentralized.lean              own gradients, unknown player weights
│       ├── Potential.lean                  equilibria of concave potential games
│       ├── FictitiousPlay.lean          (umbrella)
│       ├── FictitiousPlay/
│       │   ├── Basic.lean                  beliefs, existence, convergence criteria & tie-breaking
│       │   ├── Cesaro.lean                 equivalence with Cesàro convergence in beliefs
│       │   ├── Equivalence.lean            transfer under mixed best-response equivalence
│       │   └── Potential.lean              weighted potentials & identical interests
│       ├── FictitiousPlayTwoPlayer.lean (umbrella, also re-exports FictitiousPlay)
│       └── FictitiousPlayTwoPlayer/
│           ├── Switching.lean              improvement principle & eventual constancy
│           ├── Classification.lean         nondegenerate 2×2 games under best-response equivalence
│           ├── Interior.lean               sublinear deviations for interior switching thresholds
│           ├── Gaps.lean                   vanishing gains for all thresholds
│           └── Miyasawa.lean               convergence in nondegenerate 2×2 games
├── ExtensiveForm.lean                  (umbrella)
├── ExtensiveForm/                      finite trees, strategic reduction, Kuhn's theorem and subgames
│   ├── Basic.lean                        InformationSets, GameTree, terminal histories & ExtensiveGame
│   ├── NormalForm.lean                   toNormalForm, mixed outcomes & Nash correspondence
│   ├── Behavioral.lean                   behavioral strategies, terminal laws & realization weights
│   ├── PerfectRecall.lean                own-move records, perfect recall & plans reaching an information set
│   ├── Kuhn.lean                         realization equivalence & Kuhn's theorem
│   ├── Subgame.lean                      paths, whole information sets, perfect information & pure SPE
│   ├── BackwardInduction.lean            maximizing plans, continuation payoffs & pure SPE existence
│   ├── Simultaneous.lean                 shared labels within rounds & subgames after joint actions
│   ├── BoardGame.lean                  (umbrella)
│   ├── BoardGame/                        games on positions such as chess and Go (Phase 6D)
│   │   ├── Defs.lean                       BoardGame, plays, strategies & forced results
│   │   └── Zermelo.lean                    winning positions, positional strategies & determinacy
│   ├── FeedbackNash.lean                 history trees and the feedback Nash correspondence
│   ├── ZeroSum.lean                    (umbrella)
│   └── ZeroSum/
│       └── SaddlePoint.lean              pure continuation saddles & security values
├── MeanField.lean                      (umbrella)
├── MeanField/                          large populations of identical players
│   ├── BestReplyAveraging.lean           computed policies: Frank–Wolfe on flows & N-player error
│   ├── Basic.lean                        MeanFieldGame, flows, exact and approximate equilibria
│   ├── Existence.lean                    existence for continuous payoffs & transitions, action values
│   ├── FinitePopulation.lean             N-player game & ε-Nash bounds against own-history deviations
│   ├── Flow.lean                         feasible flows & the policies that generate them
│   ├── Monotone.lean                     monotone payoffs: uniqueness & existence
│   ├── Population.lean                   one decision time: bridge to population games
│   ├── Potential.lean                    potentials on laws: maximizers are equilibria
│   └── Variational.lean                  convex compact flow set & the variational inequality
├── Coalitional.lean                    (umbrella)
├── Coalitional/                        games with transferable utility
│   ├── Balanced.lean                     balanced weights & the Bondareva–Shapley theorem
│   ├── Convex.lean                       convex games & their cores
│   ├── Core.lean                         imputations, the core, convexity & compactness
│   ├── Defs.lean                         CoalitionalGame & the module of games
│   ├── Dividend.lean                     dividends & unanimity games
│   ├── Domination.lean                   undominated imputations & stable sets
│   ├── HartMasColell.lean                Hart–Mas-Colell potential of a coalition
│   ├── MarginalVector.lean               orders of the players & the Shapley value as an average
│   ├── PotentialGames.lean               Shapley values & exact potential games
│   ├── ShapleyAxioms.lean                the four axioms characterize the Shapley value
│   └── ShapleyValue.lean                 values of a game & its subgames, efficiency
├── Population.lean                     (umbrella)
├── Population/                         games in large populations
│   ├── Contractive.lean                  existence & uniqueness of equilibria in contractive games
│   ├── Convergence.lean                  stable states attract the replicator dynamics
│   ├── Defs.lean                         PopulationGame, Nash equilibrium & random-matching payoffs
│   ├── Dominance.lean                    dominated actions & iterated elimination
│   ├── Equilibrium.lean                  existence of Nash equilibria for continuous payoffs
│   ├── Existence.lean                    global solutions of the replicator dynamics, uniqueness
│   ├── Logit.lean                        logit equilibria: Gibbs best replies, existence & uniqueness
│   ├── NormalForm.lean                   random-matching equilibrium bridge to symmetric two-player games
│   ├── Replicator.lean                   replicator dynamics, rest points & limits
│   └── Stability.lean                    evolutionary stability & contractive games
│
├── Papers.lean                         (opt-in umbrella) legacy paper maps
├── Papers/                             frozen to two maps, maintained for compatibility
│   ├── Candogan2011.lean                 journal statements, then a separate Pareto companion
│   └── MondererShapley1996b.lean         fictitious play paper map (Lemma 1, Theorem A, Remarks 1–3)
├── Examples.lean                       (umbrella) exports all worked examples (NOT in GameTheoryLib.lean)
└── Examples/                           canonical games, control/info benchmarks & counterexamples
    ├── NormalForm.lean                 (umbrella)
    ├── NormalForm/                       normal-form benchmarks & counterexamples
    ├── Dynamic.lean                    (umbrella)
    ├── Dynamic/                          dynamic & LQ control benchmarks
    ├── ExtensiveForm.lean              (umbrella)
    ├── ExtensiveForm/                    extensive-form tree benchmarks
    ├── Information.lean                (umbrella)
    ├── Information/                      team & statistical-experiment benchmarks
    ├── MeanField.lean                  (umbrella)
    ├── MeanField/                        mean field game benchmarks
    ├── Coalitional.lean                (umbrella)
    ├── Coalitional/                      coalitional benchmarks & counterexamples
    ├── Population.lean                 (umbrella)
    ├── Population/                       population benchmarks & counterexamples
    ├── Repeated.lean                   (umbrella)
    └── Repeated/                         repeated and stochastic games, learning & counterexamples
```

### Dependency Flow (Acyclic at Both Pillar and Module Level)

```text
Active pillars (strictly acyclic):
  MathlibExtras ──► NormalForm ──► Dynamic
                         │            │
                         │            ▼
                         ├─────► ExtensiveForm
                         ├──► Information
                         ├──► Population ──► MeanField
                         ├──► Coalitional
                         └──► Repeated
  Each game pillar also uses MathlibExtras directly, and MeanField uses NormalForm directly.

Active module flow:
  MathlibExtras ──► NormalForm/ConcaveVI
                └──► NormalForm/ZeroSum/{MixedStrategy, Minimax}
  NormalForm/Basic ──► Dynamic/FeedbackNash
  NormalForm/Constrained ──► NormalForm/ConstrainedPiLp ──► NormalForm/{ConcaveVI, Potential/Concave}
  MathlibExtras/MonotoneVI ──► NormalForm/ConcaveVI
  MathlibExtras/MetricProjection ──► MathlibExtras/Brouwer
  MathlibExtras/{Brouwer, VariationalInequality} ──► MathlibExtras/KyFan
  MathlibExtras/KyFan + NormalForm/{Constrained, MixedStrategy} ──► NormalForm/Existence
  MathlibExtras/KyFan ──► MathlibExtras/KakutaniFan ──► MathlibExtras/ProbabilityMeasureFixedPoint
  MathlibExtras/{ProbabilityMeasureFixedPoint, ProductMeasure} + NormalForm/Basic ──► NormalForm/ContinuousGames
  MathlibExtras/{KyFan, StdSimplex} ──► MathlibExtras/SimplexProduct
  MathlibExtras/SimplexProduct + MeanField/Basic ──► MeanField/Existence
  NormalForm/ConcaveVI ──► NormalForm/VariationalStability
  MathlibExtras/StandardFunction + NormalForm/Basic ──► NormalForm/StandardBestResponse
  NormalForm/TwoPlayer ──► NormalForm/Supermodular
  MathlibExtras/VariationalInequality + MeanField/Flow ──► MeanField/Variational
  MathlibExtras/MonotoneVI + MeanField/Variational ──► MeanField/Monotone
  MathlibExtras/Mixture + MeanField/Monotone ──► MeanField/Potential
  Population/Defs + MeanField/Monotone ──► MeanField/Population
  {MathlibExtras/EmpiricalLaw, NormalForm/ApproximateNash} + MeanField/Flow ──► MeanField/FinitePopulation
  MathlibExtras/FrankWolfe + MeanField/{Potential, FinitePopulation} ──► MeanField/BestReplyAveraging
  NormalForm/Constrained ──► Information/Teams/Defs
  MathlibExtras/FirstOrder + Information/Teams/Defs ──► Information/Teams/Radner
  MathlibExtras/StdSimplex ──► Information/Experiments/Defs ──► Information/Experiments/{Blackwell, Posterior}
  MathlibExtras/StdSimplex + Information/Experiments/Blackwell ──► Information/Experiments/BlackwellConverse
  MathlibExtras/{ConcaveEnvelope, SmallSupport} + Information/Experiments/Posterior ──► Information/Communication/Persuasion
  Information/Experiments/Blackwell + Information/Communication/Persuasion ──► Information/Communication/CheapTalk
  NormalForm/MixedStrategy + ExtensiveForm/Basic ──► ExtensiveForm/NormalForm
  ExtensiveForm/NormalForm ──► ExtensiveForm/Behavioral ──► ExtensiveForm/Kuhn
  ExtensiveForm/Basic ──► ExtensiveForm/PerfectRecall ──► ExtensiveForm/Kuhn
  ExtensiveForm/{NormalForm, PerfectRecall} ──► ExtensiveForm/Subgame
  ExtensiveForm/Subgame ──► ExtensiveForm/{BackwardInduction, Simultaneous}
  NormalForm/ZeroSum/SaddlePoint + ExtensiveForm/BackwardInduction ──► ExtensiveForm/ZeroSum/SaddlePoint
  ExtensiveForm/BoardGame/Defs ──► ExtensiveForm/BoardGame/Zermelo
  Dynamic/FeedbackNash + ExtensiveForm/Simultaneous ──► ExtensiveForm/FeedbackNash
  MathlibExtras/DiscountedStream + MathlibExtras/TrajectoryMeasure ──► MathlibExtras/DiscountedTrajectory
  MathlibExtras/DiscountedStream + NormalForm/Basic ──► Repeated/Discounted/Defs ──► OneShot ──► NashReversion
  Repeated/Discounted/OneShot ──► Automaton ──► SelfGeneration ──► PenalCodes
  MathlibExtras/{DiscountedStream, EmpiricalLaw} ──► MathlibExtras/SimplexTracking
  MathlibExtras/{SimplexTracking, ProductLaw} + Repeated/Discounted/PenalCodes
      ──► Repeated/Discounted/Convexification ──► PureMinmax ──► PureFolk
  MathlibExtras/CoordinateSeparation + Repeated/Discounted/PureFolk ──► NonEquivalentUtilities
  MathlibExtras/{DiscountedExpectation, DiscountedTrajectory, ProductLaw} + NormalForm/MixedStrategy
      + Repeated/Discounted/OneShot ──► Behavioral ──► BehavioralGeneration
  NormalForm/ZeroSum/Minimax + Repeated/Discounted/PureMinmax ──► MixedMinmax
  Repeated/Discounted/{BehavioralGeneration, MixedMinmax} ──► MixedIncentives ──► MixedBlock
  Repeated/Discounted/{MixedBlock, NonEquivalentUtilities} ──► MixedFolk
  Information/Experiments/Defs + Repeated/Discounted/BehavioralGeneration
      ──► Repeated/PublicMonitoring/Defs ──► Strategies ──► Deviation ──► SelfGeneration
  MathlibExtras/DiscountedOptimum + Repeated/PublicMonitoring/Deviation ──► BestReply
  Repeated/PublicMonitoring/SelfGeneration ──► Perfect, Discount, Compact
  Repeated/PublicMonitoring/Compact ──► Iteration, BlackwellOrder, HalfSpace
  MathlibExtras/ConvexApproximation + Repeated/PublicMonitoring/{HalfSpace, Discount} ──► Limit
  MathlibExtras/{ProductLaw, SignalInterpolation} + Repeated/PublicMonitoring/HalfSpace ──► Rank
  Repeated/PublicMonitoring/{Limit, Rank} ──► Repeated/PublicMonitoring/FolkTheorem
  Information/Experiments/Defs + Repeated/Discounted/BehavioralGeneration
      ──► Repeated/PrivateMonitoring/Strategies ──► Automaton ──► BeliefFree
  Repeated/PrivateMonitoring/Strategies ──► Repeated/PrivateMonitoring/Decomposition
  Repeated/PrivateMonitoring/{BeliefFree, Decomposition} ──► SelfGeneration ──► Factorization
  Information/Experiments/{Blackwell, Posterior} + Repeated/PrivateMonitoring/Factorization
      ──► Repeated/PrivateMonitoring/BlackwellOrder
  NormalForm/ZeroSum/MixedStrategy ──► Repeated/Stochastic/Defs ──► Repeated/Stochastic/{Shapley, Discounted}
  NormalForm/ZeroSum/Minimax ──► Repeated/Stochastic/Shapley ──► Repeated/Stochastic/Optimality
  MathlibExtras/StdSimplexPMF ──► MathlibExtras/{TrajectoryMeasure, Hoeffding}
  MathlibExtras/TrajectoryMeasure ──► Repeated/Stochastic/Discounted ──► Repeated/Stochastic/Optimality
  MathlibExtras/StdSimplex ──► MathlibExtras/DiscountedSum
  MathlibExtras/{DiscountedSum, TrajectoryMeasure} ──► MathlibExtras/DiscountedChain
  NormalForm/MixedStrategy ──► Repeated/Stochastic/NPlayer/Defs
  MathlibExtras/DiscountedSum + Repeated/Stochastic/NPlayer/Defs ──► Repeated/Stochastic/NPlayer/Value
  MathlibExtras/TrajectoryMeasure + Repeated/Stochastic/NPlayer/Value ──► Repeated/Stochastic/NPlayer/Paths
  MathlibExtras/{DiscountedSum, TrajectoryMeasure} ──► MathlibExtras/DiscountedTrajectory
  MathlibExtras/EmpiricalLaw ──► MathlibExtras/ProductLaw
  MathlibExtras/{MetricProjection, NegEntropy} ──► MathlibExtras/SimplexProjection
  {MathlibExtras/DiscountedTrajectory, NormalForm/ApproximateNash} + Repeated/Stochastic/NPlayer/Paths
      ──► Repeated/Stochastic/NPlayer/BestResponse
  NormalForm/Potential/Mixed + Repeated/Stochastic/NPlayer/BestResponse ──► Repeated/Stochastic/NPlayer/MarkovPotential
  MathlibExtras/{Mixture, ProductLaw} + Repeated/Stochastic/NPlayer/MarkovPotential
      ──► Repeated/Stochastic/NPlayer/PolicyGradient ──► Repeated/Stochastic/NPlayer/Smoothness
  MathlibExtras/SimplexProduct + Repeated/Stochastic/NPlayer/Smoothness ──► Repeated/Stochastic/NPlayer/Existence
  MathlibExtras/SimplexProjection + Repeated/Stochastic/NPlayer/Smoothness ──► Repeated/Stochastic/NPlayer/GradientPlay
  MathlibExtras/{DiscountedExpectation, DiscountedSum} ──► DiscountedComparison ──► MarkovLimit
  MathlibExtras/DiscountedComparison + Repeated/Stochastic/NPlayer/Value ──► Repeated/StochasticFolk/Plan
  Repeated/StochasticFolk/Plan + Repeated/Discounted/PureMinmax ──► Pure ──► Minmax
  Repeated/StochasticFolk/{Pure, Verification} ──► SelfGeneration
  Repeated/StochasticFolk/{Minmax, Verification, Renewal} ──► Punishment ──► Patience ──► Implementation
  MathlibExtras/MarkovLimit + Repeated/StochasticFolk/Patience ──► SecurityLimit
  Repeated/StochasticFolk/{SecurityLimit, Implementation} ──► Limits ──► FolkTheorem ──► Communication
  MathlibExtras/Hoeffding ──► Repeated/NoRegret/Hedge
  NormalForm/MixedStrategy ──► NormalForm/ApproximateNash ──► NormalForm/{Correlated, BestResponseEquivalence}
  NormalForm/{ApproximateNash, Potential/Basic} ──► NormalForm/Potential/Approximate
  NormalForm/Correlated ──► NormalForm/Smoothness
  NormalForm/Correlated + Decomposition/Harmonic ──► Decomposition/HarmonicCE
  Decomposition/{Bimatrix,HarmonicCE} ──► Decomposition/BimatrixCE ──► Decomposition/GenericRank
  Decomposition/{Bimatrix,Dimensions} ──► Decomposition/ZeroSum
  NormalForm/Pareto + Decomposition/Hodge ──► Decomposition/Efficiency
  MathlibExtras/Projection + NormalForm/ApproximateNash + Decomposition/Operators ──► Decomposition/NearPotential
  NormalForm/Correlated ──► Repeated/NoRegret/CoarseCorrelated
  NormalForm/MixedStrategy ──► Repeated/NoRegret/Defs ──► Repeated/NoRegret/{Hedge, CoarseCorrelated, ZeroSum}
  NormalForm/ZeroSum/Minimax ──► Repeated/NoRegret/ZeroSum
  NormalForm/MixedStrategy + MathlibExtras/TrajectoryMeasure ──► Repeated/Approachability/Defs
  NormalForm/ZeroSum/Minimax + Repeated/Approachability/Defs ──► Repeated/Approachability/Response
  MathlibExtras/MetricProjection + Repeated/Approachability/Response ──► Repeated/Approachability/Steering ──► Basic ──► BSet
  MathlibExtras/ConcaveEnvelope + NormalForm/ZeroSum/Minimax + Repeated/Approachability/Defs ──► Repeated/IncompleteInformation/Defs
  Repeated/Approachability/Defs ──► Repeated/IncompleteInformation/Lottery
  Repeated/Approachability/Steering + Repeated/IncompleteInformation/Defs ──► Repeated/IncompleteInformation/Uninformed
  Repeated/IncompleteInformation/{Defs, Lottery} ──► Repeated/IncompleteInformation/Informed
  Repeated/IncompleteInformation/{Informed, Uninformed} ──► Repeated/IncompleteInformation/Value
  MathlibExtras/VariationalInequality + Repeated/NoRegret/DualAveraging ──► Repeated/Learning/Convergence
  NormalForm/VariationalStability + Repeated/Learning/Convergence ──► Repeated/Learning/Decentralized ──► Repeated/Learning/Potential
  NormalForm/ApproximateNash + Repeated/NoRegret/Defs ──► Repeated/Learning/FictitiousPlay/Basic
  FictitiousPlay/Basic ──► FictitiousPlay/Cesaro + FictitiousPlayTwoPlayer/Switching
  NormalForm/BestResponseEquivalence + FictitiousPlay/Basic ──► FictitiousPlay/Equivalence
  NormalForm/Potential/Mixed + FictitiousPlay/Equivalence ──► FictitiousPlay/Potential
  NormalForm/BestResponseEquivalence ──► FictitiousPlayTwoPlayer/Classification
  FictitiousPlayTwoPlayer/Interior ──► FictitiousPlayTwoPlayer/Gaps
  FictitiousPlay/Potential + FictitiousPlayTwoPlayer/{Classification, Gaps, Switching} ──► FictitiousPlayTwoPlayer/Miyasawa
  MathlibExtras/MirrorMap ──► Repeated/NoRegret/DualAveraging ──► Repeated/NoRegret/EntropicHedge
  MathlibExtras/MirrorMap ──► MathlibExtras/NegEntropy ──► Repeated/NoRegret/EntropicHedge
  NormalForm/Smoothness + NormalForm/Potential/{Congestion, Concave} ──► NormalForm/Potential/AffineCongestion
  NormalForm/Smoothness + Repeated/NoRegret/CoarseCorrelated ──► Repeated/NoRegret/PriceOfAnarchy
  NormalForm/ZeroSum/SaddlePoint ──► Dynamic/Guarantees
  Dynamic/Defs ──► Dynamic/Observation ──► Dynamic/{Guarantees, FeedbackNash}
  Dynamic/Guarantees ──► Dynamic/{Minimax, Reachability}
  Dynamic/{FeedbackNash, Minimax} ──► Dynamic/Existence
  NormalForm/ZeroSum/Quadratic ──► NormalForm/ZeroSum/StateQuadratic
  NormalForm/ZeroSum/StateQuadratic + Dynamic/Defs ──► Dynamic/LQ/ZeroSum/Defs
  MathlibExtras/SchurComplement + Dynamic/Minimax + Dynamic/LQ/ZeroSum/Defs
      ──► Dynamic/LQ/ZeroSum/Riccati ──► Dynamic/LQ/ZeroSum/Verification
      ──► Dynamic/LQ/ZeroSum/Existence
  NormalForm/TwoPlayer + Dynamic/Defs ──► Dynamic/LQ/Nash/Defs
  MathlibExtras/QuadraticOptimization + Dynamic/FeedbackNash + Dynamic/LQ/Nash/Defs
      ──► Dynamic/LQ/Nash/CoupledRiccati ──► Dynamic/LQ/Nash/Verification ──► Dynamic/LQ/Nash/Existence
  Dynamic/Invariance ──► Dynamic/{InvariantCover, Reachability}
  Coalitional/Defs ──► Coalitional/Core ──► Coalitional/Domination
  MathlibExtras/FinsetInversion + Coalitional/Defs ──► Coalitional/Dividend ──► Coalitional/HartMasColell
  Coalitional/HartMasColell ──► Coalitional/ShapleyValue ──► Coalitional/ShapleyAxioms
  NormalForm/Potential/{Constructions, Exact} ──► NormalForm/Potential/Interaction
  NormalForm/Potential/Interaction + Coalitional/ShapleyValue ──► Coalitional/PotentialGames
  Coalitional/ShapleyAxioms ──► Coalitional/MarginalVector
  Coalitional/{Domination, MarginalVector} ──► Coalitional/Convex
  NormalForm/ZeroSum/Minimax + Coalitional/Core ──► Coalitional/Balanced
  MathlibExtras/{EmpiricalLaw, StdSimplex} ──► Population/Defs ──► Population/{Stability, Replicator}
  NormalForm/MixedStrategy + Population/Defs ──► Population/NormalForm
  MathlibExtras/SimplexProduct + Population/Defs ──► Population/Equilibrium
  MathlibExtras/{Brouwer, Gibbs} + Population/Defs ──► Population/Logit
  MathlibExtras/GlobalSolution + Population/Replicator ──► Population/Existence
  MathlibExtras/MonotoneVI + Population/Stability ──► Population/Contractive
  MathlibExtras/{Entropy, RelativeEntropy} ──► MathlibExtras/Gibbs
  MathlibExtras/RelativeEntropy ──► Population/Replicator ──► Population/Dominance
  Population/{Contractive, Existence, Replicator, Stability} ──► Population/Convergence
```

Four choices keep the pillar and module graphs acyclic and low-coupling as the
library grows.

1. **`Dynamic/` owns causal observations and invariance covers.** These operate
   on `DynamicGame.History` or stationary control systems. Static teams observe
   functions of a state of nature. Experiments allow a random signal given
   the state. Neither imports histories. The [Information consumer](tests/InformationConsumer.lean)
   instantiates a deterministic garbling with a 3A decoder at one time,
   leaving `Information ──► Dynamic` open for future imperfect-state games.
2. **`Dynamic/Invariance.lean` is separated from `Dynamic/Defs.lean` under
   `namespace GameTheoryLib.Invariance`:** `controlledPre`,
   `IsControlledInvariant`, `safetySet`, and `reachSet` (and `safeRegion` /
   `CanMaintainWith` in `Dynamic/InvariantCover.lean`) depend only on a
   stationary transition `f : X → U → W → X` (Mathlib only, with no
   `DynamicGame` or `NormalForm` import), so they stay decoupled from
   `DynamicGame` and carry their own `Invariance` sub-namespace.
3. **`ExtensiveForm/` owns the history-tree expansion.** Its
   [feedback bridge](GameTheoryLib/ExtensiveForm/FeedbackNash.lean) imports
   [Phase 3C](GameTheoryLib/Dynamic/FeedbackNash.lean). The state-space
   definitions remain independent of trees. Full-history policies curry
   the time and history arguments of a plan. The tree from one history
   tests its reachable continuations. The family of all starting histories
   matches the quantifiers in `DynamicGame.IsFeedbackNash`.
4. **Future `Learning/` split and higher-layer directions.** Inside `Repeated/`,
   `NoRegret/` and `Learning/` study discrete-time adaptive dynamics on static
   normal-form games and have zero imports to or from `{Stochastic,
   Approachability, IncompleteInformation}`. Splitting `NoRegret/` + `Learning/`
   into a standalone `Learning/` pillar (keeping
   `Repeated/Stochastic/NPlayer/GradientPlay.lean` inside `Repeated/Stochastic/`)
   remains a separate structural change. Static-game learning has no
   dependency on the experiments used by public and private monitoring. Longer-term directions such as
   `Information/Bayesian/` → `MechanismDesign/` and `Matching/` will be added to
   the active tree only when proved code lands.

---

## 3. Canonical Mathematical & Lean Conventions

### Core Game Structures
* **[`CoalitionalGame N U`](GameTheoryLib/Coalitional/Defs.lean)** assigns a
  worth to every `Finset N`, and nothing to the empty coalition. Players can form
  an infinite type. The core assumes `[Fintype N]`, because it uses the coalition
  of all players. A subgame is given by a finite set of players, not by a new
  player type (`shapleyValueOn`).
* **Two kinds of convexity.** `CoalitionalGame.IsConvex` says that the worth is
  a supermodular function of the coalition. `CoalitionalGame.convex_core` says
  that the core is a convex set, which holds for every game.
* **Two kinds of potential.** `StrategicGame.IsExactPotential` is about a function
  of the action profile. `CoalitionalGame.hartMasColellPotential` is a function of
  the coalition, for one coalitional game. Never shorten the second name to
  `potential`. [Phase 8C](PHASES.md#8c-shapley-values-and-potential-games)
  relates them.
* **[`PopulationGame A`](GameTheoryLib/Population/Defs.lean)** assigns a payoff to
  every action in every population state, which is a `Convexity.StdSimplex ℝ A`.
  Payoffs can be any function of the state. Results assume continuous or
  Lipschitz payoffs where they need them. `PopulationGame.matching u` gives
  random-matching payoffs, and [`Population/NormalForm.lean`](GameTheoryLib/Population/NormalForm.lean)
  bridges its equilibria to symmetric two-player `MixedStrategy` profiles.
* **`StrategicGame (N : Type*) (U : Type*)`** keeps `strategy : N → Type*` as a
  field (bundled style). This keeps signatures concise across general game
  theory.
* **Fixed-action algebraic structure (e.g., Hodge decomposition):** For theorems
  requiring vector-space or inner-product structure over fixed action sets
  `A : N → Type*`, use `PayoffSpace A ℝ`. This structure wraps the pointwise
  payoff function `(∀ i, A i) → N → ℝ`. Each player block has weight `|A i|`
  in the real inner product of finite games ([CMOP11], eq. (44)). The edge
  inner product counts each unoriented edge once. Construct games with
  `PayoffSpace.ofFun` and use `StrategicGame.ofPayoff A` for equilibrium results.
  For a two-player payoff array use `TwoPlayerGame.toPayoffSpace`.
  `PayoffSpace.payoffBlocks` gives the ordinary product of player payoff
  functions used in [CMOP11] §4.1. This linear change of coordinates preserves
  the pseudoinverse blocks, while the weighted product determines the adjoint.
* **`ZeroSumGame U W C`** stays defined in `NormalForm/TwoPlayer.lean` right
  beside `TwoPlayerGame` and its `StrategicGame` bridges. Saddle-point
  theory lives under `NormalForm/ZeroSum/`. The linear subspace of
  payoff arrays with zero total payoff and its intersections with the
  Hodge subspaces live in `NormalForm/Decomposition/ZeroSum.lean`.
* **Linear-quadratic games** share zero-based `Fin.reverseInduction` indexing.
  `ZeroSumLQGame` uses a control–disturbance pair and one saddle cost.
  [`NashLQGame`](GameTheoryLib/Dynamic/LQ/Nash/Defs.lean) uses a dependent
  `TwoPlayer` profile so 3C can update just one policy. Both players minimize
  their own costs. The index of `R₁` or `R₂` identifies the payer and the
  subscript identifies the control. Stack the two gains with row first and
  apply the negative gains to the state. The resulting block system can be
  nonsymmetric, so `WellPosed.joint` records invertibility separately.
* **`ConstrainedGame N E U`** keeps ambient spaces `E : N → Type*` as a type
  parameter so Fréchet differentiation works cleanly even when feasible-set
  constraints bind.
* **`MixedStrategy A`** is `abbrev MixedStrategy (A : Type*) := Convexity.StdSimplex ℝ A`
  in `NormalForm/MixedStrategy.lean`, reserved strictly for players' randomized
  strategies. Non-strategy finite probability distributions (priors, Nature's
  chance lotteries, terminal leaf laws, correlated joint distributions,
  population laws, and Markov state transitions) use Mathlib's
  `Convexity.StdSimplex ℝ` directly.
  Its $N$-player `StrategicGame.mixedExtension` also evaluates independent draws
  of complete plans in extensive games.
* **[`StaticTeam N Ω Y E`](GameTheoryLib/Information/Teams/Defs.lean)** uses
  a common `Convexity.StdSimplex ℝ Ω` prior and private observations
  `signal i : Ω → Y i`. The policy type is `∀ i, Y i → E i`. Independent
  constraints apply to whole rules. Both optimality predicates require
  feasibility. The constrained `policyGame` pays each agent `-expectedCost`.
  For finite agents and signals with real normed action spaces, the Radner
  theorem assumes joint convexity of expected cost on the feasible product
  and differentiability within it at the candidate. The state space may
  be infinite because the prior has finite support.
* **[`Experiment Θ Y`](GameTheoryLib/Information/Experiments/Defs.lean)** abbreviates
  `Θ → Convexity.StdSimplex ℝ Y`. A randomized rule is an `Experiment Y A`.
  `P.postprocess K` runs `P` first and mixes the rows of `K` using the
  resulting signal law. A single such `K` witnesses `Q.IsGarblingOf P`.
  Finite support suffices for real statewise risk and prior averages.
  `bayesRisk` and `minimaxRisk` take extrema in `EReal` to cover unbounded
  losses and empty rule spaces. No measurable structure or enumeration
  of states, signals or actions is required.
* **`ZeroSumStochasticGame S U W`** uses `Convexity.StdSimplex ℝ` for
  transition probabilities and `MixedStrategy` for player actions. A history
  contains the initial state and a finite sequence of observed triples
  `(row, col, next)`. The generic `MathlibExtras.Trajectory.law` samples these
  triples from the distributions assigned to successive prefixes.
* **`RepeatedGame N`** wraps a `StrategicGame N ℝ` with common discount
  $0\le δ<1$. Players choose simultaneously, observe the entire action profile
  and condition their next actions on the history `Fin t → G.stage.Profile`.
  The normalized payoff $(1-δ)\sum_{t\ge0}δ^t u_i(a_t)$ keeps constant streams
  on the stage payoff scale. Stationary stochastic values use unnormalized sums.
  Per-player bounds `S.BoundedPayoff i` follow from finite profiles or compact
  actions with continuous payoffs. `G.BoundedPayoff i` uses that same predicate on `G.stage`.
  `payoffAt` and `IsOptimalAt` also accept individual discounts. The deterministic
  path and the one-shot test require no probability model. The stage game owns
  `feasiblePayoffs`, the convex hull of pure payoff vectors, and `pureIR`, its
  subset strictly above pure minmax. The repeated game owns `spePayoffs` at
  a fixed discount. `S.IsPatientSPEPayoff v` quantifies over all sufficiently
  high admissible discounts for one fixed target. Simple profiles restart
  only after a unilateral action change. In finite games a `BehavioralProfile`
  draws independently at each history. Its `behavioralPayoff` integrates
  normalized rewards against `Trajectory.law`. The stage game's `mixedIR`
  uses independent mixed minmax and the repeated game's `behavioralSPEPayoffs`
  allows arbitrary unilateral behavioral deviations. `Enforces` tests pure
  moves against continuations indexed by realized profiles. A state may also
  record a punishment target and the number of periods left.
* **`PublicGame N Y`** pairs a `RepeatedGame N` with an experiment from
  realized action profiles to public signals in `Y`. A `Plan Ω W` chooses a
  public lottery in each state, prescribes independent mixed actions after
  the draw and updates the state using the draw and signal. The state can
  be the entire public history. `Plan.IsPPE` tests deviations that also
  remember the player's own actions. Averaging signal promises conditional
  on the profile reuses `RepeatedGame.Enforces`. A singleton draw gives
  `ppePayoffs`. A fixed alphabet of player count plus one suffices for
  `correlatedPayoffs` with arbitrary finite public lotteries.
  `EnforcesTransfer` measures changes in promises in units of current payoff.
  The resulting `maxScore` and `boundingSet` depend only on the stage game
  and experiment. The stage game's `weakMixedIR` includes the minmax boundary.
  The limit argument uses closed Euclidean balls in the product topology on
  `N → ℝ`. Hausdorff distance uses the ambient sup norm.
* **`PrivateGame N Z`** pairs a `RepeatedGame N` with a joint experiment
  over `∀ i, Z i`. An outcome records the profile and all reports for
  payoff integration. Player `i` observes only their action and report.
  A `Plan W` gives each player a state in `W t i` and a local transition.
  Storing the full private history recovers every behavioral strategy.
  `Plan.IsBeliefFree` tests best replies at every tuple of same-date
  states. For two players, a state can store the payoff promised to
  the opponent. In `strongB two R j U`, player `j` makes the promise
  and `U` is the opponent's continuation menu.
* **`StochasticGame N S A`** has one payoff per player and a menu `A i` that does
  not depend on the state. A stationary policy is `∀ i, S → MixedStrategy (A i)`.
  Its `value` is a `MathlibExtras.discountedSum` over states, which needs no
  measure theory. For history-dependent strategies, `discountedPayoff` is an
  expectation over paths of steps `(action, next)`, whose law comes from
  `MathlibExtras.Trajectory.law`. Under perfect observation, `StochasticGame.Plan`
  carries a separate public memory, with a finite lottery after observing the
  realized actions and next state. Its `value` uses normalized rewards.
  `Plan.value_ofPolicy` recovers the stationary value multiplied by $1-δ$.
  The one-shot test checks every pair of memory and physical state.
* **`ExtensiveGame N`** bundles finite information sets and menus with a rooted
  `GameTree` and a proof that every label occurs. The same label may occur in
  multiple branches or repeatedly along a path. A subtree accepts the original
  plans, and its dependent leaf type records every edge on the terminal history.
  `GameTree.Path` distinguishes occurrences of equal subtrees. A subgame
  keeps every label it meets wholly inside. `expectedPayoff_congr` lets us
  ignore unused plan coordinates without rebuilding label types. Under
  perfect information, backward induction gives one unambiguous prescription
  per label. Simultaneous rounds instead pool nodes at each public history.

### Payoff vs. Cost Sign Convention
* **Field names carry the convention:** Every game structure's objective field
  must be named `payoff` (higher is better) or `cost` / `loss` / `risk` (lower
  is better) — never a neutral `u` or `value` on a structure — so the
  direction of `≤` is readable from the field name alone. (Derived quantities
  such as `minimaxValue` or `stackelbergValue` remain unambiguous.)
* **Payoff-maximizing (higher is better):** `StrategicGame`, `RepeatedGame`, `PublicGame`,
  `PrivateGame`, `StochasticGame`, `TwoPlayerGame`,
  `ConstrainedGame` (`ConcaveVI`), `Stackelberg`, `Potential`,
  `NormalForm/Decomposition/`, `ExtensiveForm/`, and
  `Information/Communication/`.
  The tree reduction `GameTree.toZeroSum` uses Column's expected payoff
  as Row's cost. `DynamicGame.historyTree` negates accumulated costs.
* **Cost/loss/risk-minimizing (lower is better):** `ZeroSumGame` and `ZeroSumStochasticGame` (row minimizes
  `cost`, column maximizes `cost`), `DynamicGame` (`stageCost`, `terminalCost`
  — controller minimizes cost in `Minimax`; each player minimizes cost in
  `FeedbackNash`), `Repeated/NoRegret`, `Information/Teams/` and
  `Information/Experiments/`. Online learners minimize losses. For strategic
  games use negative payoff. For zero-sum games use row cost and its
  complement for the column, preserving unit-interval bounds.
  The regret bound of dual averaging is the exception. Its payoff vectors are maximized.
  In `Repeated/Learning/` the field is the negative payoff gradient.
* **`CongestionGame` exception inside `NormalForm/`:** Although
  `CongestionGame` lives under `NormalForm/`, resource latencies are naturally
  costs (`cost`). Keep `CongestionGame` cost-native with `toStrategicGame` as
  its bridge to `StrategicGame`, and state this explicitly in its module
  docstring. `StrategicGame.socialCost` sums the negative payoffs, so it agrees
  with `CongestionGame.socialCost` along this bridge.
* **`CoalitionalGame` exception:** the objective field is `worth` (higher is
  better), the usual word for the value of a coalition. A cost game is the
  negative of a game.
* **Explicit bridges, not forced uniformity:** Do **not** force a single sign
  across the whole library or add a `minimize | maximize` flag to
  `StrategicGame`. Keep bridges localized (`OrderDual` `Cᵒᵈ` or negation) and
  expose convention-native public lemmas so `toDual` does not leak into
  downstream proof goals; state the sign convention in each pillar's module
  docstrings.

### Module & File Hygiene
* **Lean 4 module system & selective `@[expose]`:** Every file under
  `GameTheoryLib/` starts with `module`, uses `public import` only for
  dependencies needed in public signatures, carries a `/-! # Title ... -/`
  module docstring, and places declarations in either `public section` or
  `@[expose] public section` inside `namespace GameTheoryLib` (or
  sub-namespaces). Prefer plain `public section` on theorem-only modules and on
  modules with heavy `noncomputable def`s whose bodies should stay opaque
  downstream (adding explicit `@[expose]` only on `abbrev`s, structures, and
  defs meant to unfold), reserving `@[expose] public section` for lightweight
  definition and example modules.
* **`Defs.lean` vs. `Basic.lean` convention:** For multi-file subfolders, follow
  Mathlib's convention: name the entry module `Defs.lean` when it holds minimal
  core structures/definitions and trivial `rfl` lemmas, and `Basic.lean` when it
  pairs core definitions with initial API theorems.
* **Umbrella modules are import-only (with heading + summary docstring):**
  `GameTheoryLib.lean`, `Examples.lean`, `Papers.lean`, and every directory umbrella (`D.lean`
  paired with subdirectory `D/`) contain only
  `module`, exact `public import` statements for their immediate children, and
  a `/-! # Title` + one-sentence body summary docstring (zero mathematical
  declarations, `namespace`, or `section` blocks) so `doc-gen4` `(file)` pages
  and the website module graph render meaningful summaries. Leaf modules under
  `GameTheoryLib/` never import umbrella barrels (publicly or privately) — they
  import only the specific leaf modules they need.
* **`MathlibExtras/` boundary & namespace.** Each result should make sense
  without game-theoretic definitions or terminology and be a candidate for
  Mathlib. Within this package, these files may import only other
  `GameTheoryLib.MathlibExtras.*` leaves. A specialization to a game model
  belongs in the pillar that owns the model. Declarations in `MathlibExtras/` live
  under `namespace GameTheoryLib.MathlibExtras` (with `TrajectoryMeasure.lean`
  under `namespace GameTheoryLib.MathlibExtras.Trajectory`), keeping the
  `GameTheoryLib` prefix required by `website/Inspect.lean` while keeping the
  top-level `GameTheoryLib` namespace dedicated to game-theoretic concepts.
* **Import direction.** The root exports reusable theory. Theory never imports
  examples or paper maps. Worked games and counterexamples use the separate
  `GameTheoryLib.Examples` umbrella. The legacy `GameTheoryLib.Papers` maps may
  import theory and example leaves. Neither layer imports the maps.
* **Module sizing:** Keep individual modules cohesive (typically ~50–500 lines).
  Split a module into a subfolder (`Foo/Defs.lean`, `Foo/...`) once it exceeds
  ~600 lines or introduces heavier mathematical dependencies (e.g., topology,
  Hilbert spaces, measure theory). Both modes of `node check.mjs` reject
  library modules over 650 lines, including comments and blank lines.
* **Fictitious play imports.** The two-player umbrella keeps its original
  public import of `GameTheoryLib.Repeated.Learning.FictitiousPlay`, including
  the Cesàro criterion. For that criterion alone, import
  `GameTheoryLib.Repeated.Learning.FictitiousPlay.Cesaro`. Clients that used
  bimatrix decomposition through the old two-player module should import
  `GameTheoryLib.NormalForm.Decomposition.Bimatrix` directly.
* **General statements & zero `sorry`:** Prefer `Finite` over `Fintype` and
  `Preorder` over `LinearOrder` when the proof permits; split `∧`-bundles of 3+
  facts; ban `@`-plumbing in public signatures; reject `sorry`/`admit` via
  `-EhasSorry`; restrict all declarations to `{propext, Classical.choice,
  Quot.sound}` via [Audit.lean](Audit.lean).

### Paper formalizations

**Every new paper, including a foundational one, starts in a downstream Lean
project.** Pin a GameTheoryLib commit, import its public API and build the
paper independently. Use an author repository or a project in
[GameTheoryLib/papers](https://github.com/GameTheoryLib/papers). A paper can
motivate a library result and be its primary citation without determining the
library's module names, notation or scope.

| What the formalization needs | Where it belongs |
|---|---|
| An existing definition or theorem | Reuse Mathlib or GameTheoryLib. Prove any translation from the paper's conventions downstream. |
| A reusable mathematical lemma independent of games | Propose it separately under `MathlibExtras/` if Mathlib lacks it. |
| A reusable game model, property or theorem | Propose a separate library PR in the owning pillar with a descriptive name, source citation and consumer test. |
| A worked game or counterexample useful beyond this paper | Put it under `Examples/` and test it through the examples API. |
| A paper-specific model, notation, auxiliary proof, numbered result, table or correction | Keep it in the paper project with the edition, source location and scope notes. |
| A premise needed by a proof but left unproved | Expose it as an explicit Lean hypothesis. Label the result conditional and identify the remaining obligation. Never add an axiom or a proof gap. |
| Material outside the claim being proved | List it as excluded with a reason. If a conclusion depends on it, prove the dependency or state it as a hypothesis. |

For example, a paper about learning in a duopoly might use convergence of a
specific opinion process. Keep that process downstream. A general theorem on
best responses may warrant a library PR. Until convergence is proved, state
it as a hypothesis of the application. Simulations unused by the proof can
be excluded. After a library PR merges, update the downstream pin and use the
public result in the proof of the paper's independently stated claim.

**Frozen legacy maps.** The opt-in [Papers umbrella](GameTheoryLib/Papers.lean)
retains exactly [Candogan2011](GameTheoryLib/Papers/Candogan2011.lean) and
[MondererShapley1996b](GameTheoryLib/Papers/MondererShapley1996b.lean).
Maintain existing wrappers, citations and corrections for compatibility.
Add no maps or numbered results. Both stay in the consumer tests, axiom audit,
API and proof graphs, counted separately from theory. CMOP11 stays in place
with no downstream rebuild. See the [listing workflow](website/README.md#adding-a-formalized-paper).

---

## 4. Source Authority Hierarchy

When sources disagree during planning or implementation, resolve conflicts in
this strict order:

1. **Local Lean source and passing `node check.mjs` builds** determine current
   implementation facts.
2. **`ARCHITECTURE.md`, [ROADMAP.md](ROADMAP.md), [PHASES.md](PHASES.md), and
   active `plans/*.md` files** determine approved target architecture and
   research intent.
3. **Exact cited sections of sources in [REFERENCES.md](REFERENCES.md)**
   determine target mathematical statements, adapted to the conventions above.
4. **Git history and `archive/`** explain historical rationale only.

Never treat a planned theorem or refactor as already implemented, and never
guess an existing Lean declaration without inspecting its source file.

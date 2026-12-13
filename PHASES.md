# Lean4Games · Five-phase research plan

The library starts with strategic games and moves toward dynamic games and
control. In each model, specify who moves first, what each player observes
and whether the players share an objective.

**[Phase 1](#1-zero-sum-games), [Phase 2](#2-static-non-zero-sum-games)
and [Phase 3](#3-dynamic-games) are complete.**
Next up is [4A, quadratic games](#4a-quadratic-games).
The [roadmap](ROADMAP.md) lists the existing Lean results. Each checkbox below marks one subphase.
The suggested order reflects mathematical dependencies where they exist.

| Phase | Subphases | Main question |
|---|---|---|
| [1. Zero-sum games](#1-zero-sum-games) | 1A–1C | When can both players guarantee the same value? |
| [2. Static non-zero-sum games](#2-static-non-zero-sum-games) | 2A–2C | How do incentives, commitment and convexity shape equilibrium? |
| [3. Dynamic games](#3-dynamic-games) | 3A–3D | When do local decisions certify optimal behavior over a horizon? |
| [4. Quadratic and decentralized games](#4-quadratic-and-decentralized-games) | 4A–4D | How do we construct feedback laws or certify a team's joint decision? |
| [5. Stochastic and repeated games](#5-stochastic-and-repeated-games) | 5A–5D | What can players guarantee under uncertainty or repeated interaction? |

## Working one subphase at a time

At the start of a subphase, inspect the existing definitions and its readings.
Write a short Markdown plan for that subphase with the precise statement,
hypotheses, proof steps and example. Choose Lean modules then. A large
subphase may take several sessions. Record the first unfinished proof when
pausing and use the [completion checks](#completion-checks) when it is done.

## 1 Zero-sum games

Start from [`ZeroSumGame`](Lean4Games/Core/TwoPlayer.lean). The controller
minimizes cost and the adversary maximizes it. Keep order arguments separate
from assumptions that guarantee extrema.

### 1A Saddle points and values

- [x] **Characterize pure saddle points by the value gap.** Under a preorder,
  [`G.IsSaddlePoint` is equivalent](Lean4Games/ZeroSum/SaddlePoint.lean#L24)
  to Mathlib's [`IsSaddlePointOn`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Order/SaddlePoint.lean)
  on the full action sets. The [interchange theorem](Lean4Games/ZeroSum/SaddlePoint.lean#L31)
  pairs either saddle's row with the other saddle's column.

For finite nonempty action types and linearly ordered costs, the
[lower and upper values](Lean4Games/ZeroSum/SaddlePoint.lean#L54-L70) satisfy

$$
L = \max_w\min_u c(u,w) \le \min_u\max_w c(u,w) = H.
$$

The [main theorem](Lean4Games/ZeroSum/SaddlePoint.lean#L116) states that
$L=H$ exactly when a pure saddle exists. [Every saddle has that cost](Lean4Games/ZeroSum/SaddlePoint.lean#L75).
When the values agree, the [security bounds](Lean4Games/ZeroSum/SaddlePoint.lean#L103-L110)
give a saddle by pairing a row that guarantees at most $H$ with a column
that guarantees at least $L$.

**Example.** [Matching pennies](Lean4Games/Examples/MatchingPennies.lean#L22)
costs 1 for equal signs and 0 otherwise. Every column contains a zero and
every row contains a one, so [$L=0$ and $H=1$](Lean4Games/Examples/MatchingPennies.lean#L28-L46)
and there is no pure saddle. The cost type is a parameter, so 1B and 1C
can reuse `MatchingPennies.game ℝ`.

**Read.** Başar & Olsder, [*Dynamic Noncooperative Game Theory*, 2nd ed., §§2.2–2.3](https://doi.org/10.1137/1.9781611971132.ch2)
and LaValle, [*Planning Algorithms*, §9.3.2](https://msl.cs.uiuc.edu/~lavalle/planning/ch9.pdf#page=14). (also in textbooks folder here if needed)

### 1B Mixed strategies

- [x] **Characterize mixed best responses by their support.** Against a fixed
  opponent, a mixture is optimal exactly when every action with positive
  probability is optimal. The [row player minimizes expected cost](Lean4Games/ZeroSum/MixedStrategy.lean#L81)
  and the [column player maximizes it](Lean4Games/ZeroSum/MixedStrategy.lean#L92).

The [mixed extension](Lean4Games/ZeroSum/MixedStrategy.lean#L25-L40) of a real-cost
game uses independent draws. [Point masses recover the pure cost](Lean4Games/ZeroSum/MixedStrategy.lean#L49).
For finite action types the [double-sum formula](Lean4Games/ZeroSum/MixedStrategy.lean#L57) gives

$$
M(p,q)=\sum_u\sum_w p(u)q(w)c(u,w).
$$

The [support proof](Lean4Games/MathlibExtras/StdSimplex.lean#L47-L82) works for
arbitrary action types because [`Convexity.StdSimplex`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Geometry/Convex/ConvexSpace/Defs.lean)
gives each mixture finite support. Only the displayed sum needs `Fintype`
instances. The type of mixtures can be infinite even for two actions.

**Example.** In 1A's matching pennies game, a [uniform row](Lean4Games/Examples/MixedMatchingPennies.lean#L31)
or a [uniform column](Lean4Games/Examples/MixedMatchingPennies.lean#L39) forces
expected cost $1/2$ against every opposing distribution. Together they
form a [mixed saddle](Lean4Games/Examples/MixedMatchingPennies.lean#L47).

**Read.** LaValle, [*Planning Algorithms*, §9.3.3](https://msl.cs.uiuc.edu/~lavalle/planning/ch9.pdf#page=16).

### 1C Minimax theorems

- [x] **Prove von Neumann's finite minimax theorem via Sion.** For finite
  nonempty action types and real costs, the [mixed extension has a saddle](Lean4Games/ZeroSum/Minimax.lean#L107).
  Its strategies $p^\star,q^\star$ satisfy
  $M(p^\star,q)\le M(p^\star,q^\star)\le M(p,q^\star)$ for every $p,q$.

The [continuous theorem](Lean4Games/ZeroSum/Minimax.lean#L36) applies
[`Sion.exists_isSaddlePointOn`](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Topology/Sion.lean)
to nonempty compact convex action sets in real topological vector spaces.
The cost must be continuous in each action, convex in the minimizing action
and concave in the maximizing action.

Expected cost is [affine in each mixture](Lean4Games/ZeroSum/MixedStrategy.lean#L67-L75).
For finite action types it is [jointly continuous](Lean4Games/ZeroSum/Minimax.lean#L83).
The weight vectors form [convex sets](Lean4Games/MathlibExtras/StdSimplex.lean#L27)
and inherit compactness from [Mathlib's simplex](https://github.com/leanprover-community/mathlib4/blob/v4.36.0/Mathlib/Geometry/Convex/ConvexSpace/CompactSpaceStdSimplex.lean).
Applying the continuous theorem to the bilinear cost on these sets gives a
mixed saddle. [Both security values equal its cost](Lean4Games/ZeroSum/Minimax.lean#L92),
which proves the [minimax equality](Lean4Games/ZeroSum/Minimax.lean#L136).

**Examples.** In [matching pennies](Lean4Games/Examples/MixedMatchingPennies.lean#L52-L57)
both mixed values are $1/2$. For $(u+w)^2-\gamma^2w^2$ on $[-1,1]^2$,
[a saddle exists exactly when $\gamma^2\ge1$](Lean4Games/Examples/QuadraticMinimax.lean#L36).
For $\gamma\ge0$, [the origin is a saddle exactly when $\gamma\ge1$](Lean4Games/Examples/QuadraticMinimax.lean#L69).

**Read.** Sion, [*On general minimax theorems*, Theorem 3.4](https://msp.org/pjm/1958/8-1/pjm-v8-n1-p14-p.pdf)
and Başar & Olsder, [Theorem 2.4](https://doi.org/10.1137/1.9781611971132.ch2)
and [§4.3, Theorem 4.6](https://epubs.siam.org/doi/10.1137/1.9781611971132.ch4).

## 2 Static non-zero-sum games

These three topics can proceed independently. Each builds on the existing
[`StrategicGame`](Lean4Games/Core/StrategicGame.lean) and
[`TwoPlayerGame`](Lean4Games/Core/TwoPlayer.lean) definitions.

### 2A Potential and congestion games

- [x] **Prove convergence of strict improvements in finite potential games.**
  On a finite profile space with linearly ordered payoffs, [every maximal
  improvement path stabilizes at a pure Nash equilibrium](Lean4Games/Dynamics/Potential.lean#L89)
  if a potential increases on every strict improvement. A [path exists from
  every start](Lean4Games/Dynamics/Potential.lean#L51), so a nonempty profile
  space [guarantees an equilibrium](Lean4Games/Dynamics/Potential.lean#L110).

[Exact potentials](Lean4Games/Dynamics/Defs.lean#L26-L32) reproduce unilateral
payoff differences. [Ordinal potentials](Lean4Games/Dynamics/Defs.lean#L38-L44)
preserve and reflect strict payoff gains. On an ordered additive group,
[exactness implies ordinality](Lean4Games/Dynamics/Potential.lean#L24).
Convergence needs only a [generalized ordinal potential](Lean4Games/Dynamics/Defs.lean#L50).
Each move raises it, so [the number of moves is strictly less than the
number of profiles](Lean4Games/Dynamics/Potential.lean#L66).
A [maximal path](Lean4Games/Dynamics/Defs.lean#L55-L57) repeats its last
profile once no strict improvement is possible.

In an [unweighted congestion game](Lean4Games/Dynamics/Congestion.lean), a user
of resource $r$ pays $c_r(\ell_r)$ at load $\ell_r$. Players maximize negative
cost, so [Rosenthal's potential](Lean4Games/Dynamics/Congestion.lean#L43) is
$-\sum_r\sum_{k=1}^{\ell_r}c_r(k)$. It is [exact](Lean4Games/Dynamics/Congestion.lean#L85)
for finite player and resource types with costs in an additive commutative
group. The costs need not be monotone in load.

**Examples.** On [two parallel roads](Lean4Games/Examples/TwoRoute.lean#L22-L50),
splitting the drivers raises the potential from $-3$ to $-2$. Exactly the
split profiles are equilibria. In Matching Pennies with an Exit, the
[four-move cycle](Lean4Games/Examples/MatchingPenniesExit.lean#L110)
[rules out every strictly increasing potential](Lean4Games/Examples/MatchingPenniesExit.lean#L123)
despite the unique equilibrium.

**Read.** Monderer & Shapley, [*Potential Games*, §2](https://people.csail.mit.edu/jrennie/trg/papers/monderer-potential-96.pdf#page=5),
Rosenthal, [*A Class of Games Possessing Pure-Strategy Nash Equilibria*](https://ranger.uta.edu/~weems/NOTES6319/PAPERSONE/rosenthal1973.pdf),
and Marden & Shamma, *Game Theory and Distributed Control*, Handbook of Game Theory, vol. 4, ch. 16.

### 2B Stackelberg games

- [x] **Compare commitment with simultaneous play.** With finite nonempty
  action types and linearly ordered payoffs, a [pure Stackelberg equilibrium
  exists](Lean4Games/Core/Stackelberg.lean#L98) under either tie rule.
  If the follower has a unique best reply to each row, [both rules give
  the same value](Lean4Games/Core/Stackelberg.lean#L167). The leader
  [earns at least as much as at any pure Nash equilibrium](Lean4Games/Core/Stackelberg.lean#L145).

The leader commits to a row $a$. The follower observes it and chooses from
the [best replies](Lean4Games/Core/Stackelberg.lean) $R(a)$. The [tie rule](Lean4Games/Core/Stackelberg.lean)
compares the leader's payoffs among these replies. Under
[optimism](Lean4Games/Core/Stackelberg.lean#L116), a row reaches a target
if at least one best reply yields that much. Under
[pessimism](Lean4Games/Core/Stackelberg.lean#L130), every best reply to
that row must yield at least the target. The two leader values are

$$
V_{\mathrm{opt}} = \max_a \max_{b\in R(a)} u_1(a,b), \qquad
V_{\mathrm{pess}} = \max_a \min_{b\in R(a)} u_1(a,b).
$$

The leader can always commit to the Nash row. For the [payoff comparison](Lean4Games/Core/Stackelberg.lean#L64),
uniqueness at that row alone suffices. [Optimism needs no uniqueness](Lean4Games/Core/Stackelberg.lean#L152).

In a zero-sum game with costs in a linearly ordered additive group, the
follower maximizes cost in the chosen row. At equilibrium the minimizing
leader [pays the upper security value](Lean4Games/ZeroSum/Stackelberg.lean#L39)
$H = \min_u\max_w c(u,w)$. The [leader's payoff is $-H$](Lean4Games/ZeroSum/Stackelberg.lean#L59)
under either rule, even without a pure saddle.

**Examples.** In [investment and adoption](Lean4Games/Examples/Stackelberg.lean#L20),
the [unique Nash outcome](Lean4Games/Examples/Stackelberg.lean#L34) pays the
leader 1. Committing to invest induces adoption and [raises the payoff to 2](Lean4Games/Examples/Stackelberg.lean#L49-L58).
Changing [one follower payoff](Lean4Games/Examples/Stackelberg.lean#L61)
makes adoption without investment a [Nash outcome](Lean4Games/Examples/Stackelberg.lean#L72).
The [optimistic leader](Lean4Games/Examples/Stackelberg.lean#L78) now skips investment,
while the [pessimistic leader](Lean4Games/Examples/Stackelberg.lean#L85) still invests.
Their [values are 3 and 2](Lean4Games/Examples/Stackelberg.lean#L92-L102), respectively.
The pessimistic value is now below the Nash payoff of 3.

**Read.** Başar & Olsder, [§3.6 (finite Stackelberg equilibria)](https://epubs.siam.org/doi/10.1137/1.9781611971132.ch3)
and [§§4.4–4.5 (continuous games and reaction functions)](https://epubs.siam.org/doi/10.1137/1.9781611971132.ch4).

### 2C Continuous games and variational inequalities

- [x] **Characterize Nash equilibria by a variational inequality.** For
  finitely many players, the [constrained game](Lean4Games/Core/ConstrainedGame.lean)
  restricts deviations to each player's own action set. These sets can lie in
  different real Hilbert spaces, including Euclidean spaces. At a feasible
  profile $x$, assume each payoff is concave in the player's own action on
  its convex feasible set and differentiable in that action at $x_i$.

For positive weights $r_i$, set [$F_i(x)=-r_i\nabla_i u_i(x)$](Lean4Games/Core/VariationalInequality.lean#L72).
The [Nash characterization](Lean4Games/Core/VariationalInequality.lean#L84) is

$$
x\text{ is Nash}\quad\Longleftrightarrow\quad
\langle F(x),y-x\rangle\ge 0 \quad \text{for every feasible }y.
$$

[Summing the individual first-order tests](Lean4Games/MathlibExtras/PiL2.lean#L24)
gives the inequality. A deviation in one coordinate recovers that
[player's test](Lean4Games/MathlibExtras/FirstOrder.lean#L48), including at
the boundary. Strict monotonicity of $F$ gives
[at most one equilibrium](Lean4Games/Core/VariationalInequality.lean#L110).

For nonempty closed action sets, assume these payoff conditions throughout
the product $K$. If $F$ is $m$-strongly monotone and $L$-Lipschitz on $K$
with $m,L>0$, there is [exactly one equilibrium](Lean4Games/Core/VariationalInequality.lean#L124).
For $\alpha>0$, the [projection inequality](Lean4Games/MathlibExtras/MetricProjection.lean#L57)
identifies solutions of the variational inequality with [fixed points](Lean4Games/MathlibExtras/VariationalInequality.lean#L74)
of $x\mapsto P_K(x-\alpha F(x))$. [Nonexpansiveness](Lean4Games/MathlibExtras/MetricProjection.lean#L71)
gives the [squared distance bound](Lean4Games/MathlibExtras/VariationalInequality.lean#L83)
with factor $1-2\alpha m+\alpha^2L^2$.
The map [contracts for every $0<\alpha<2m/L^2$](Lean4Games/MathlibExtras/VariationalInequality.lean#L105).

**Example.** For [coupled quadratic costs](Lean4Games/Examples/CoupledQuadratic.lean#L30)
$a^2-(2+b)a$ and $b^2-(2-a)b$ on $[0,1]^2$, the unit-weight field has
[modulus $2$](Lean4Games/Examples/CoupledQuadratic.lean#L67) and
[Lipschitz constant $\sqrt{5}$](Lean4Games/Examples/CoupledQuadratic.lean#L77).
The [unique equilibrium is $(1,1/2)$](Lean4Games/Examples/CoupledQuadratic.lean#L113).
There $F=(-1/2,0)$. Since $a=1$, every feasible displacement has a
nonpositive first component and [satisfies the inequality](Lean4Games/Examples/CoupledQuadratic.lean#L102).

**Read.** Rosen, [*Existence and Uniqueness of Equilibrium Points for Concave N-Person Games*](https://ntrs.nasa.gov/api/citations/19650010164/downloads/19650010164.pdf),
Facchinei & Pang, [*Finite-Dimensional Variational Inequalities and Complementarity Problems*, vol. I](https://link.springer.com/book/10.1007/b97543),
and the [projected contraction estimate](https://link.springer.com/article/10.1186/s13660-018-1942-1).

## 3 Dynamic games

Develop finite-horizon, discrete-time games. State who observes each move.
Prove verification theorems for proposed policies on general action spaces,
then use stronger hypotheses when constructing optimal policies.

### 3A Dynamics and information structures

- [x] **Show that finer observations preserve worst-case guarantees.**
  If a controller can keep the cost at most $c$ against every adversary
  policy, it [can still guarantee $c$](Lean4Games/Dynamic/Guarantees.lean#L84)
  when it can recover the old signal from the new one. The adversary keeps
  the same information and [move order](Lean4Games/Dynamic/Guarantees.lean#L23-L33).

At time $t$ the [history](Lean4Games/Dynamic/Defs.lean#L40) contains the
current state and the preceding $t$ state and joint-action pairs. The
[trajectory](Lean4Games/Dynamic/Defs.lean#L64-L76) follows
$x_{t+1}=f_t(x_t,a_t)$. Its [total cost](Lean4Games/Dynamic/Defs.lean#L99)
is $\sum_{t<T}\ell_t(x_t,a_t)+g(x_T)$, which reduces to $g(x_0)$
[when $T=0$](Lean4Games/Dynamic/Defs.lean#L115).

For fixed $x_0$, an [open-loop plan](Lean4Games/Information/Observation.lean#L33)
uses time alone. [Output feedback](Lean4Games/Information/Observation.lean#L41)
can ignore the sensor reading to run that plan. A controller observing the
state can compute the reading, and a controller observing the full history
can read the current state. In each case a [decoder](Lean4Games/Information/Observation.lean#L79-L92)
$d_t$ recovers the coarse signal from the fine one. The
[lifted policy](Lean4Games/Information/Observation.lean#L68) $p_t\circ d_t$
reproduces [every trajectory prefix](Lean4Games/Dynamic/Guarantees.lean#L55)
against each fixed adversary policy. This argument needs no finiteness or
attainment. For finite nonempty policy spaces, the [upper security value
cannot increase](Lean4Games/Dynamic/Guarantees.lean#L116).

**Example.** In [sign cancellation](Lean4Games/Examples/SignCancellation.lean#L28)
the first disturbance sets the state to either sign. The controller must
choose the opposite sign on the second move. For each fixed controller plan,
the disturbance can [match its second sign](Lean4Games/Examples/SignCancellation.lean#L58).
One [feedback law cancels both signs](Lean4Games/Examples/SignCancellation.lean#L74-L80).
The optimal worst-case cost [falls strictly](Lean4Games/Examples/SignCancellation.lean#L87)
from [1](Lean4Games/Examples/SignCancellation.lean#L64) to
[0](Lean4Games/Examples/SignCancellation.lean#L83). In both games the
disturbance uses an open-loop plan and moves simultaneously with the controller.

**Read.** Başar & Olsder, [ch. 5](https://epubs.siam.org/doi/10.1137/1.9781611971132.ch5)
and Bertsekas & Rhodes, [*Sufficiently Informative Functions and the Minimax Feedback Control of Uncertain Dynamic Systems*, §§II and IV](https://web.mit.edu/dimitrib/www/Sufficiently_Informative.pdf).

### 3B Minimax dynamic programming

- [x] **Verify and construct optimal state feedback.** Both players observe
  the state. The controller moves first and the disturbance sees the control.
  For finite nonempty action types and linearly ordered costs, the
  [backward recursion](Lean4Games/Dynamic/Minimax.lean#L138-L154) takes
  the upper value of each [continuation game](Lean4Games/Dynamic/Minimax.lean#L29).
  It starts at $V_T=g$ and satisfies

$$
V_t(x)=\min_u\max_w\{\ell_t(x,u,w)+V_{t+1}(f_t(x,u,w))\}.
$$

The [cost to go](Lean4Games/Dynamic/Defs.lean#L122) starts at any history.
If costs form an additive commutative monoid, the cost to go at time zero
[equals the trajectory sum with terminal cost](Lean4Games/Dynamic/Defs.lean#L142).
For preordered costs, assume adding a fixed stage cost preserves inequalities.
Backward induction then verifies [an upper bound for a proposed control](Lean4Games/Dynamic/Minimax.lean#L53)
and [a lower bound for a proposed response](Lean4Games/Dynamic/Minimax.lean#L67).
Both proofs allow arbitrary action spaces.

For finite nonempty action types and linearly ordered costs, classical choice
selects [a securing row and a maximizing reply to each row](Lean4Games/Dynamic/Minimax.lean#L174-L182).
After every history
ending at $(t,x)$, [one controller keeps the cost at most $V_t(x)$](Lean4Games/Dynamic/Minimax.lean#L191)
and [one response forces at least $V_t(x)$](Lean4Games/Dynamic/Minimax.lean#L206)
against every controller. Thus a bound $c$ is [achievable exactly when
$V_0(x_0)\le c$](Lean4Games/Dynamic/Minimax.lean#L228), even for infinite state spaces.

With simultaneous moves, suppose the two feedback actions form a saddle
of each continuation game with cost $V_t(x)$ and $V_T=g$. The
[bounds hold against history-dependent deviations](Lean4Games/Dynamic/Minimax.lean#L89),
so the policies form a [feedback saddle](Lean4Games/Dynamic/Minimax.lean#L109).
This applies to the unbounded action spaces of [4B](#4b-zero-sum-lq-games-and-disturbance-attenuation).

**Example.** With [zero stages](Lean4Games/Examples/Minimax.lean#L28)
the initial state determines the terminal cost. With [one stage](Lean4Games/Dynamic/Minimax.lean#L158)
of matching pennies, a disturbance that sees the control matches it,
giving [1A's upper value of 1](Lean4Games/Examples/Minimax.lean#L33).
Reversing the moves lets the controller choose the opposite sign, giving
[the lower value of 0](Lean4Games/Examples/Minimax.lean#L48) and a
[strict gap](Lean4Games/Examples/Minimax.lean#L55).

**Read.** Bertsekas, [*Dynamic Programming and Optimal Control*, vol. I, 4th ed., §1.6](https://web.mit.edu/dimitrib/www/DP1_Short_View.pdf#page=69)
and [MIT 6.231, Lecture 5](https://ocw.mit.edu/courses/6-231-dynamic-programming-and-stochastic-control-fall-2015/a78d88f2a5420cf6d41349b096952740_MIT6_231F15_Lec5.pdf#page=8).
For simultaneous play see Başar & Olsder, [Corollary 6.2](https://epubs.siam.org/doi/10.1137/1.9781611971132.ch6).

### 3C Feedback Nash equilibria

- [x] **Verify a non-zero-sum equilibrium after every history.** Players
  observe the public state and move simultaneously. A proposed feedback
  profile $p_t(x)$ is [Nash in every subgame](Lean4Games/Dynamic/FeedbackNash.lean#L112)
  if it is Nash in each [stage game](Lean4Games/Dynamic/FeedbackNash.lean#L64)
  and realizes the proposed continuation costs. For each player $i$, set

$$
Q_{i,t}(x,a)=\ell_{i,t}(x,a)+V_{i,t+1}(f_t(x,a)).
$$

Assume $V_{i,T}=g_i$ and $Q_{i,t}(x,p_t(x))=V_{i,t}(x)$ at every time
and state. These equalities alone [identify the remaining costs](Lean4Games/Dynamic/Defs.lean#L163)
under the proposed policies. For the Nash comparison, costs are preordered
and adding a fixed stage cost on the left preserves inequalities. Each player
may have a different action type. No player, state or action set needs to be finite.

A [unilateral change of policy](Lean4Games/Dynamic/FeedbackNash.lean#L39) replaces
only that player's action at each history. The proof applies the stage Nash
inequality to the new action and the induction hypothesis to the history
that action produces. The [deviator pays at least $V_{i,t}(x)$](Lean4Games/Dynamic/FeedbackNash.lean#L92)
even when using the entire past. This proves [feedback Nash optimality](Lean4Games/Dynamic/FeedbackNash.lean#L75)
including after histories the proposed policies never reach.

**Example.** In [backup power](Lean4Games/Examples/BackupPower.lean#L29),
either user can prevent an outage for 1. In the [initial open-loop equilibrium](Lean4Games/Examples/BackupPower.lean#L47),
Row performs maintenance and neither user schedules a repair. If both skip
maintenance, the [resulting outage](Lean4Games/Examples/BackupPower.lean#L38-L39)
is [off the equilibrium path](Lean4Games/Examples/BackupPower.lean#L57).
Row can [cut the cost from 4 to 2](Lean4Games/Examples/BackupPower.lean#L63),
so the [plan fails in that subgame](Lean4Games/Examples/BackupPower.lean#L70).
The [feedback rule](Lean4Games/Examples/BackupPower.lean#L81) directs Row
to maintain and to repair if necessary. It [realizes the proposed costs](Lean4Games/Examples/BackupPower.lean#L97)
and is [Nash after every history](Lean4Games/Examples/BackupPower.lean#L103).

**Read.** Başar & Olsder, [§§6.2.1–6.2.2, Theorem 6.6 and §6.3](https://epubs.siam.org/doi/10.1137/1.9781611971132.ch6)
for discrete-time open-loop and feedback equilibria.

### 3D Reachability and invariance

- [x] **Characterize the states from which safety can be enforced.**
  The controller observes the state and moves first. The disturbance
  sees the full history and the current control. For nonempty action
  types, the [backward recursion](Lean4Games/Dynamic/Reachability.lean#L122)
  characterizes exactly when one state policy works against every response.

For $x^+=f(x,u,w)$ the [controlled predecessor](Lean4Games/Dynamic/Defs.lean#L182)
is $\mathrm{Pre}(K)=\{x\mid\exists u\,\forall w,\ f(x,u,w)\in K\}$.
The [safety sets](Lean4Games/Dynamic/Reachability.lean#L34-L42) and
[reachability sets](Lean4Games/Dynamic/Reachability.lean#L45-L51) satisfy

$$
\begin{aligned}
K_0 &= S, & K_{n+1} &= S\cap\mathrm{Pre}(K_n),\\
R_0 &= G, & R_{n+1} &= G\cup(S\cap\mathrm{Pre}(R_n)).
\end{aligned}
$$

From $K_n$ the controller can [stay safe through time $n$](Lean4Games/Dynamic/Reachability.lean#L208).
For $G\subseteq S$, membership in $R_n$ means the controller can
[reach $G$ by time $n$](Lean4Games/Dynamic/Reachability.lean#L195) while
staying safe through arrival. The arrival time may depend on the response.
Every [controlled invariant subset](Lean4Games/Dynamic/Defs.lean#L189)
of $S$ [survives every safety round](Lean4Games/Dynamic/Reachability.lean#L68).
For finite $S$ the sets [stabilize within $|S|$ rounds](Lean4Games/Dynamic/Reachability.lean#L78)
at the [greatest such subset](Lean4Games/Dynamic/Reachability.lean#L97),
even when the state space is infinite.

A [memoryless encoder and decoder](Lean4Games/Information/InvariantCover.lean#L31)
can preserve $S$ with $k\ge1$ noiseless messages [exactly when $k$ actions
cover $S$](Lean4Games/Information/InvariantCover.lean#L46). The cover condition is
$S\subseteq\bigcup_{j<k} C_{u_j}$, where the [region of action $u$](Lean4Games/Information/InvariantCover.lean#L23)
is $C_u=\{x\in S\mid\forall w,\ f(x,u,w)\in S\}$. Reusing the same
[encoder and decoder at every step](Lean4Games/Dynamic/Reachability.lean)
keeps the entire trajectory in $S$.

**Example.** For [integer dynamics](Lean4Games/Examples/SignInvariance.lean#L23-L26)
$x^+=x+u+w$ with $S=U=W=\{-1,1\}$, each action [protects only the
opposite sign](Lean4Games/Examples/SignInvariance.lean#L30).
[One message fails](Lean4Games/Examples/SignInvariance.lean#L47).
[Two suffice](Lean4Games/Examples/SignInvariance.lean#L74) because
the [code](Lean4Games/Examples/SignInvariance.lean#L57-L69) chooses
$u=-x$, leaving $x^+=w$. Both signs [stay safe at every horizon](Lean4Games/Examples/SignInvariance.lean#L80),
but the controller cannot [force a safe visit to the other sign](Lean4Games/Examples/SignInvariance.lean#L86).

**Read.** Blanchini & Miani, [*Set-Theoretic Methods in Control*, chs. 4–5](https://link.springer.com/book/10.1007/978-3-319-17933-9)
and Tomar, Rungger & Zamani, [*Invariance Feedback Entropy of Uncertain Control Systems*, §§4.1 and 6.2](https://arxiv.org/pdf/1706.05242).

## 4 Quadratic and decentralized games

Construct feedback laws for linear-quadratic (LQ) games and use Phase 3
to verify them. The static team theorem in 4D can proceed independently.

### 4A Quadratic games

- [ ] **Certify quadratic equilibria by completing the square.** Derive
  best responses for strictly convex quadratic costs and saddles for
  convex–concave quadratic games. Prove the matrix result under explicit
  definiteness and invertibility conditions. Record the optimized cost
  as a quadratic form for reuse in the Riccati recursions.

**Example.** Solve a scalar game with a cross term. Vary the disturbance
penalty until the maximizing problem becomes unbounded.

**Read.** Başar & Bernhard, [*$H_\infty$-Optimal Control and Related Minimax Design Problems*, ch. 2](https://link.springer.com/book/10.1007/978-0-8176-4757-5).

### 4B Zero-sum LQ games and disturbance attenuation

- [ ] **Derive a finite-horizon Riccati recursion and verify a linear feedback
  saddle.** Use 4A at each stage of a discrete-time linear system with
  quadratic costs. State the definiteness and solvability conditions at
  every backward step, then apply 3B.

For $\gamma>0$, use stage cost $\|z_t\|^2-\gamma^2\|w_t\|^2$ and a
nonnegative terminal cost. With $x_0=0$ and $V_0(0)=0$, deduce the
finite-horizon $H_\infty$ guarantee
$\sum_{t<T}\|z_t\|^2\le\gamma^2\sum_{t<T}\|w_t\|^2$ for every disturbance.
For general initial states keep the $V_0(x_0)$ term on the right.

**Example.** Compute the critical attenuation level for a scalar system.
Check the boundary separately if a matrix becomes singular.

**Read.** Başar & Bernhard, [ch. 3 on discrete-time minimax design with perfect-state measurements](https://link.springer.com/book/10.1007/978-0-8176-4757-5).

### 4C Non-zero-sum LQ games

- [ ] **Construct a two-player feedback Nash equilibrium.** Derive the
  coupled difference Riccati equations for a finite-horizon linear system
  with separate quadratic costs. Require each player's own-action Hessian
  to be positive definite and the joint best-response system to be
  invertible at every stage. Apply 3C to the resulting feedback gains.

**Example.** Two controllers act on a common scalar state and face different
effort penalties. Verify both unilateral deviation inequalities.

**Read.** Başar & Olsder, [§6.2.2 on discrete-time feedback Nash equilibria](https://epubs.siam.org/doi/10.1137/1.9781611971132.ch6).

### 4D Decentralized teams

- [ ] **Prove a finite-signal version of Radner's team optimality result.**
  Give each agent a private signal and a local decision rule. For a common
  differentiable, jointly convex expected cost on a product of convex
  policy sets, show that person-by-person optimality implies global team
  optimality. Sum the individual first-order inequalities.

**Example.** Solve a two-agent quadratic estimation problem. Show why joint
convexity matters using $(ab-1)^2$ at $(a,b)=(0,0)$, where only a joint
change can lower the cost.

**Read.** Radner, [*Team Decision Problems* (1962)](https://doi.org/10.1214/aoms/1177704455).

## 5 Stochastic and repeated games

Start with discounted stochastic games. The later subphases consider
repeated play and randomized observations, each with a separate guarantee.
Factor a shared trajectory-measure helper (via Mathlib's Ionescu–Tulcea
construction) for history-dependent mixed play in `Lean4Games/MathlibExtras/`
so 5A and 5B do not duplicate probability-space plumbing.

### 5A Stochastic games

- [ ] **Prove Shapley's theorem for finite discounted zero-sum games.** Use
  simultaneous mixed actions, observed states, finite nonempty state and
  action sets, and $0\le\beta<1$. Apply 1C to each state game with entries
  $c(s,u,w)+\beta\sum_{s'}P(s'\mid s,u,w)V(s')$. Prove that the resulting
  operator is a sup-norm contraction and has a unique fixed point.

Then verify that stationary saddle strategies selected at that fixed point
secure the discounted value against arbitrary history-dependent opponents.
Bound the discounted tail explicitly to pass from finite to infinite play.

**Example.** In a two-state game, compare the stagewise greedy policy with
the optimal policy when actions affect transitions.

**Read.** Shapley, [*Stochastic Games* (1953)](https://doi.org/10.1073/pnas.39.10.1095)
and Solan, [*A Course in Stochastic Game Theory*, ch. 5](https://www.cambridge.org/core/books/course-in-stochastic-game-theory/twoplayer-zerosum-discounted-games/1F099C13BE274DE84DB6315C9DC63244).

### 5B Approachability

- [ ] **Prove Blackwell's approachability criterion.** In a finite game
  with simultaneous moves and observed vector payoffs, prove that a
  nonempty closed convex target is approachable exactly when every
  opponent mixture admits a response whose expected payoff lies in the
  target. Use 1C and Euclidean projection to select a mixed action for
  the supporting half-space. Bound the expected squared distance of the
  average payoff by $C/T$, then establish almost sure convergence.
  Prove the converse by separation.

**Example.** Approach a target in the plane and exhibit a separating
direction for a second, unattainable target.

**Read.** Blackwell, [*An Analog of the Minimax Theorem for Vector Payoffs* (1956)](https://msp.org/pjm/1956/6-1/pjm-v6-n1-p01-p.pdf).

### 5C No-regret learning

- [ ] **Connect external regret to equilibrium.** Prove a finite-time
  Hedge bound for losses in $[0,1]$. In finite games, show that if every
  player's average external regret is at most $\varepsilon$, the empirical
  joint distribution is an $\varepsilon$-coarse correlated equilibrium.
  In two-player zero-sum games, bound the saddle gap of the empirical
  marginals by the sum of the two regret bounds.

**Example.** Return to matching pennies. Compare the average strategies
with the last action pair along a cycle.

**Read.** Cesa-Bianchi & Lugosi, [*Prediction, Learning, and Games*, chs. 2 and 7](https://assets.cambridge.org/97805218/41085/toc/9780521841085_toc.pdf)
and [the chapter on prediction and playing games](https://www.cambridge.org/core/books/abs/prediction-learning-and-games/prediction-and-playing-games/6187B5DAF837768D2F1302D8FE3100F8).

### 5D Information-theoretic games

- [ ] **Prove the garbling direction of Blackwell's comparison of experiments.**
  For finite channels and randomized decision rules, compose a rule with
  the garbling channel to reproduce its risk in every state. Deduce that
  garbling cannot decrease optimal Bayes or minimax risk. Compare this with
  the deterministic observation argument in 3A.

**Example.** Compute the optimal error for distinguishing two equally likely
states before and after a binary sensor is degraded.

**Read.** Blackwell, [*Equivalent Comparisons of Experiments* (1953)](https://doi.org/10.1214/aoms/1177729032).
For later work, see Polyanskiy & Wu, [MIT 6.441, ch. 4 on the capacity saddle point](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/62759bed38f742cf4ed72f344ba40a3e_MIT6_441S16_chapter_4.pdf#page=8).
Treat the information radius of a fixed channel and a jammer choosing a
channel under constraints as separate follow-up problems.

## Completion checks

For each implementation subphase, follow [AGENTS.md](AGENTS.md) and [CONTRIBUTING.md](CONTRIBUTING.md).

1. Document assumptions in Lean, ending textbook/paper theorem docstrings with
   `Reference: <Author>, *<Title>* (<edition or year>), <section or theorem>.`
   Prove the main result and example without `sorry`, warnings, or new axioms.
2. Export reusable theory through [Lean4Games.lean](Lean4Games.lean) and
   examples through [Lean4Games/Examples.lean](Lean4Games/Examples.lean).
   Exercise the public result in [tests/Consumer.lean](tests/Consumer.lean)
   and list the headline theorem in [Audit.lean](Audit.lean).
3. After Lean changes, run `node website/build.mjs --refresh`, review the
   catalog diff, then run `node check.mjs` and `git diff --check`.
4. Once the checks pass, tick the subphase, link the proved result and
   example, and update the [roadmap](ROADMAP.md). Record any new dependency
   or assumption that affects the next subphase.

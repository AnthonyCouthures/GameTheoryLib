# GameTheoryLib · Mathematical Reference Register

Canonical textbooks and landmark papers used to guide definitions, theorem
statements, and notation in `GameTheoryLib`.

Start with `[BO99]` for dynamic, control, continuous and zero-sum games and
`[MSZ20]` for classical normal-form, extensive-form, Bayesian, repeated and
coalitional games. Prefer a textbook that states the needed result with its
hypotheses. Use a paper for a specialized result, a sharper bound or a
particularly self-contained treatment such as `[MS96]` or `[Ros73]`.

## Choosing a role

The role describes how the library uses a source. The source column records
the publication and the version used for numbering.

* **Primary spine (textbook)** sets conventions across pillars. A
  **Specialist textbook** or **Survey chapter** supplies a particular topic.
  A **Background textbook** is for orientation or planned work.
* A **Source paper** supplies the model or main result. A **Supporting paper**
  supplies a lemma, an independent argument or a comparison.
* A **Source preprint** supplies a result from a specified draft. A
  **Preprint companion** records material specific to another version of a
  registered publication. A **Source thesis** supplies a result from a dissertation.
* **Historical** records attribution, including indirect citations.
  **Example source** identifies a worked example. **Related Lean work**
  records independent formalizations.

### Updating a contribution from the previous register

Keep the existing key and any new scope notes from your branch. In the primary
textbook rows, put the role before the source. When both branches add the
same bibliography entry, keep one copy and preserve its citation key.

| Previous role | How to choose the new role |
|---|---|
| Working textbook, Textbook | Use **Specialist textbook** for a book or **Survey chapter** for a contributed chapter. |
| Textbook, not compared | Use **Background textbook** and state the limits of the comparison in the scope. |
| Working paper, Frontier paper | Use **Source paper** for the main result or **Supporting paper** for an auxiliary result. |
| Working preprint, Working thesis | Use **Source preprint** for a draft or **Source thesis** for a dissertation. |
| Article, not compared | Use **Historical** for attribution and record which source was actually checked. |
| Motivation, Source of an example | Use **Example source** for a worked game or **Historical** for context. |

## Citing a result

End the Lean docstring with the source and a precise locator.

```text
Reference: <Author>, *<Title>* (<edition or year>), <section or theorem>.
```

Register each cited work here and in [the blueprint bibliography](blueprint/src/references.bib).
Use the same title, allowing for an omitted subtitle, and say which direction,
special case or adaptation the source supports. Keep the short keys here and
the existing BibTeX keys in the blueprint. Put the publication year in
parentheses after the italicized title, before any draft dates. For a series
spanning several years, use the first year of the range in BibTeX. A year in the
BibTeX key must match its year field. For example, `[TRZ19]` uses the 2019
draft for numbering and `TomarRunggerZamani2021` for the published article.
Name modules and blueprint sections
descriptively. Keep local PDFs under the gitignored `textbooks/` directory.
Never commit PDFs or reproduce copyrighted prose.

---

## Primary Spines

| Key | Role | Source | Scope |
|---|---|---|---|
| `[BO99]` | Primary spine (textbook) | Tamer Başar & Geert Jan Olsder, *Dynamic Noncooperative Game Theory* (2nd ed., SIAM, 1999) | `NormalForm/` (finite & continuous static games, zero-sum, Stackelberg), `Dynamic/` (multi-stage DP, information structures, feedback Nash, LQ/Riccati), future continuous-time games. |
| `[MSZ20]` | Primary spine (textbook) | Michael Maschler, Eilon Solan & Shmuel Zamir, *Game Theory* (2nd ed., Cambridge University Press, 2020) | `NormalForm/` (mixed Nash and its existence, correlated equilibrium in §8.2, Definitions 8.4 and 8.6 and Theorems 8.5 and 8.7), `ExtensiveForm/` (trees, info sets, Kuhn's theorem, SPE, sequential eq.), `Information/` (Bayesian games, signaling), `Repeated/` (approachability, repeated games), `Coalitional/`, `Population/` (evolutionarily stable strategies, §5.9). See the [errata and proof notes](plans/MSZ20-errata.md) on ch. 14. |

### Companion textbooks

| Key | Role | Source | Scope |
|---|---|---|---|
| `[LaV06]` | Example source | Steven M. LaValle, *Planning Algorithms* (Cambridge University Press, 2006) | Early worked examples and intuition, §9.3. |
| `[OR94]` | Specialist textbook | Martin J. Osborne & Ariel Rubinstein, *A Course in Game Theory* (MIT Press, 1994) | Concise definitions and extensive-form games. |

---

## Pillar Satellites & Papers

*(Keep each table sorted alphabetically by citation key.)*

### `NormalForm/` (including `ZeroSum/` and `Decomposition/`)

| Key | Role | Source | Scope |
|---|---|---|---|
| `[AAE05]` | Supporting paper | Baruch Awerbuch, Yossi Azar & Amir Epstein, *"The Price of Routing Unsplittable Flow"*, *Proc. 37th ACM STOC*, 57–66 (2005) | Independent proof of the bound $5/2$ (`NormalForm/Potential/AffineCongestion`, Phase 2H). Numbering of the version in the proceedings. |
| `[AB06]` | Background textbook | Charalambos D. Aliprantis & Kim C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide* (3rd ed., Springer, 2006) | Kakutani–Fan–Glicksberg and Schauder–Tychonoff fixed-point theorems, Berge's maximum theorem (`MathlibExtras/KakutaniFan`, `MathlibExtras/Berge`, Phase 2J). The source has not been compared with the formal statement. |
| `[Bub15]` | Supporting paper | Sébastien Bubeck, *Convex Optimization: Algorithms and Complexity*, *Foundations and Trends in Machine Learning* 8(3–4), 231–357 (2015), [arXiv:1405.4980v2](https://arxiv.org/abs/1405.4980v2) | Projection inequality (3.7) in the proof of Lemma 3.6, with the current policy as comparator (`Repeated/Stochastic/NPlayer/GradientPlay`), and the smoothness estimate in the [Frank–Wolfe notes](plans/GPL22-errata.md). |
| `[BV04]` | Specialist textbook | Stephen Boyd & Lieven Vandenberghe, *Convex Optimization* (Cambridge University Press, 2004) | Farkas' lemma and linear programming duality (`MathlibExtras/LinearProgramming`), Lagrangian duality and Slater's condition (`MathlibExtras/ConvexDuality`), and KKT conditions (`MathlibExtras/KKT`). The book proves the KKT conditions without convexity only under strong duality. Example 5.2, water-filling (`MathlibExtras/WaterFilling`, Phase 2K); the proof here uses the tangent of the logarithm instead of the KKT conditions. |
| `[CK05a]` | Source paper | George Christodoulou & Elias Koutsoupias, *"The Price of Anarchy of Finite Congestion Games"*, *Proc. 37th ACM STOC*, 67–73 (2005) | The bound $5/2$ for affine congestion games and a game that attains it (`NormalForm/Potential/AffineCongestion`, `Examples/NormalForm/CyclicCongestion`, Phase 2H). Numbering from the authors' version. See the [notes](plans/CK05-errata.md). |
| `[CK05b]` | Source paper | George Christodoulou & Elias Koutsoupias, *"On the Price of Anarchy and Stability of Correlated Equilibria of Linear Congestion Games"*, *Algorithms – ESA 2005*, LNCS 3669, 59–70 (2005) | The bound $8/5$ for the best equilibrium, and correlated equilibria (`NormalForm/Potential/AffineCongestion`, Phase 2H). Numbering from the authors' version. See the [notes](plans/CK05-errata.md). |
| `[CMOP11]` | Source paper | Ozan Candogan, Ishai Menache, Asuman Ozdaglar & Pablo A. Parrilo, *"Flows and Decompositions of Games: Harmonic and Potential Games"*, *Math. Oper. Res.* 36(3), 474–503 (2011) | Equilibrium stability, Helmholtz and Hodge decompositions, harmonic equilibria, bimatrix intersections and closest games (§§1–6, Appendices A–B, Phases 2D and C1–4). See the [journal map](GameTheoryLib/Papers/Candogan2011.lean), [source checks](plans/CMOP11-errata.md) and [examples](GameTheoryLib/Examples/NormalForm/CMOP11.lean). |
| `[CMOP11-arXiv]` | Preprint companion | Candogan, Menache, Ozdaglar & Parrilo, *"Flows and Decompositions of Games: Harmonic and Potential Games"*, [arXiv:1005.2405v2](https://arxiv.org/abs/1005.2405v2) (2010) | §5.3, Definition 5.3, Lemma 5.4 and [corrected Theorem 5.9](plans/CMOP11-errata.md#pareto-optimality) on Pareto optimality. The journal addresses inclusion in footnote 7. |
| `[DHZ06]` | Source paper | Pradeep Dubey, Ori Haimanko & Andriy Zapechelnyuk, *"Strategic Complements and Substitutes, and Potential Games"*, *Games and Economic Behavior* 54(1), 77–94 (2006) | Pseudo-potentials (`NormalForm/Potential/BestResponse`, Phase 2F). |
| `[Fan72]` | Historical | Ky Fan, *"A Minimax Inequality and Applications"*, in O. Shisha (ed.), *Inequalities III*, 103–113 (Academic Press, 1972) | Original source of Ky Fan's inequality (`MathlibExtras/KyFan`, Phase 2I). It was not compared with the statement here. |
| `[FP03]` | Specialist textbook | Francisco Facchinei & Jong-Shi Pang, *Finite-Dimensional Variational Inequalities and Complementarity Problems, Vol. I* (Springer, 2003) | Variational inequalities, strong monotonicity & projected contraction (`MathlibExtras/VariationalInequality`, `NormalForm/ConcaveVI`), existence for continuous fields, Corollary 2.2.5 (`MathlibExtras/KyFan`). |
| `[FT91]` | Background textbook | Drew Fudenberg & Jean Tirole, *Game Theory* (MIT Press, 1991) | Theorem 1.3, mixed equilibria of continuous games (`NormalForm/ContinuousGames`, Phase 2J). The source has not been compared with the formal statement. |
| `[Gli52]` | Historical | I. L. Glicksberg, *"A Further Generalization of the Kakutani Fixed Point Theorem, with Application to Nash Equilibrium Points"*, *Proc. Amer. Math. Soc.* 3(1), 170–174 (1952) | Mixed equilibria of continuous games (`NormalForm/ContinuousGames`, Phase 2J). It was not compared with the statement here. |
| `[Jag13]` | Source paper | Martin Jaggi, *"Revisiting Frank-Wolfe: Projection-Free Sparse Convex Optimization"*, *ICML* (2013) | Curvature constant & Frank–Wolfe rates for the value and the smallest gap (`MathlibExtras/FrankWolfe`). |
| `[LCS16]` | Specialist textbook | Quang Duy Lã, Yong Huat Chew & Boon-Hee Soong, *Potential Game Theory: Applications in Radio Resource Allocation* (Springer, 2016) | Chapter 2 covers approximate Nash equilibrium (Definition 2.9), identification and construction of potential games (Phase 2E, `NormalForm/Potential/Exact`, `NormalForm/Potential/Constructions`, `NormalForm/Potential/Weighted`); ordinal, best-response and pseudo-potentials (Phase 2F, `NormalForm/Potential/Ordinal`, `NormalForm/Potential/BestResponse`); continuous action sets (Phase 2G, `NormalForm/Potential/Concave`). |
| `[LJ16]` | Source preprint | Simon Lacoste-Julien, *"Convergence Rate of Frank-Wolfe for Non-Convex Objectives"*, arXiv:1607.00345 (2016) | Smallest gap without concavity (`MathlibExtras/FrankWolfe`). |
| `[LKF18]` | Supporting paper | Panisa Lohawech, Anchalee Kaewcharoen & Ali Farajzadeh, *"Algorithms for the Common Solution of the Split Variational Inequality Problems and Fixed Point Problems with Applications"*, *J. Inequal. Appl.* 2018:358 (2018) | Fixed points and contraction range of the projected step (`MathlibExtras/VariationalInequality`). |
| `[LL26]` | Related Lean work | Lyu & Li, *Formalizing Scarf, Brouwer, and Nash in Lean*, arXiv:2607.05987 (2026) | Independent Lean 4 proofs of Brouwer's theorem and of the existence of mixed Nash equilibria, by a combinatorial theorem of Scarf. No code from it is used here, and the proofs were not compared in detail. |
| `[LT11]` | Specialist textbook | Samson Lasaulce & Hamidou Tembine, *Game Theory and Learning for Wireless Networks: Fundamentals and Applications* (Academic Press, 2011) | Supermodular games, §2.2.4 (`NormalForm/Supermodular`), standard best responses, §2.3.2 (`NormalForm/StandardBestResponse`, `MathlibExtras/StandardFunction`), power control, §7.3 (`Examples/NormalForm/PowerControl`), and power allocation, §§8.2–8.3 (`Examples/NormalForm/PowerAllocation`), Phase 2K. Theorems 59 and 74 need more assumptions, see the [errata and proof notes](plans/LT11-errata.md). |
| `[Mil78]` | Historical | John Milnor, *"Analytic Proofs of the 'Hairy Ball Theorem' and the Brouwer Fixed Point Theorem"*, *Amer. Math. Monthly* 85(7), 521–524 (1978) | Idea of the volume proof (`MathlibExtras/Brouwer`). Simplified by C. A. Rogers, *Amer. Math. Monthly* 87, 525–527 (1980). Neither paper was compared with the proof here. |
| `[Min67]` | Source paper | George J. Minty, *"On the Generalization of a Direct Method of the Calculus of Variations"*, *Bull. Amer. Math. Soc.* 73(3), 315–321 (1967) | Minty's lemma (Lemma 1) and existence for monotone fields (Theorem 3) (`MathlibExtras/MonotoneVI`). |
| `[MS96]` | Source paper | Dov Monderer & Lloyd S. Shapley, *"Potential Games"*, *Games and Economic Behavior* 14(1), 124–143 (1996) | Exact, ordinal & generalized ordinal potentials, finite improvement property, cycle characterizations (`NormalForm/Potential/Basic`, `NormalForm/Potential/Exact`), compact existence (`NormalForm/Potential/Concave`), approximate equilibria (`NormalForm/Potential/Approximate`), cross-derivative test (`NormalForm/Potential/CrossDerivative`), mixed extensions (`NormalForm/Potential/Mixed`), participation games & the Shapley value, Theorem 6.1 (`Coalitional/PotentialGames`, Phase 8C). See the [notes on misprints](plans/MS96-errata.md). |
| `[Ney91]` | Historical | Abraham Neyman, *"Correlated Equilibrium and Potential Games"*, unpublished manuscript (1991) | Cited indirectly through `[MS96]`, footnote 4 and its bibliography. The remark concerns exact potentials and mixed equilibria. `NormalForm/Potential/Concave` treats pure equilibria and ordinal potentials. |
| `[Pok26]` | Related Lean work | Sebastian Pokutta, *Lemmata* archive, [ZIB-IOL/lemmata](https://github.com/ZIB-IOL/lemmata) (2026) | Independent Lean 4 proofs of Frank–Wolfe rates. No code from it is used here. |
| `[Ros65]` | Historical | J. B. Rosen, *"Existence and Uniqueness of Equilibrium Points for Concave N-Person Games"*, *Econometrica* 33(3), 520–534 (1965) | Original weighted-gradient & diagonal strict concavity result (working proof in `[FP03]`); existence, Theorem 1 (`NormalForm/Existence`, Phase 2I). The numbering follows the NASA report N65-19765 with the same title, which was not compared with the journal version. |
| `[Ros73]` | Source paper | Robert W. Rosenthal, *"A Class of Games Possessing Pure-Strategy Nash Equilibria"*, *Int. J. Game Theory* 2, 65–67 (1973) | Unweighted congestion games & Rosenthal's potential (`NormalForm/Potential/Congestion`). Also in `[MS96]` §3. |
| `[Rou15]` | Source paper | Tim Roughgarden, *"Intrinsic Robustness of the Price of Anarchy"*, *Journal of the ACM* 62(5), Article 32 (2015) | Product-law characterization of correlated equilibrium (§3.1), smooth games, bounds for coarse correlated equilibria and no-regret play (`NormalForm/Correlated`, `NormalForm/Smoothness`, `NormalForm/Potential/AffineCongestion`, `Repeated/NoRegret/PriceOfAnarchy`, Phase 2H). Numbering from the author's version of July 14, 2015. |
| `[Sio58]` | Historical | Maurice Sion, *"On General Minimax Theorems"*, *Pacific J. Math.* 8(1), 171–176 (1958) | Original continuous minimax theorem (formalized via Mathlib's `Topology.Sion` and `[BO99]`). |
| `[VN97]` | Source paper | Mark Voorneveld & Henk Norde, *"A Characterization of Ordinal Potential Games"*, *Games and Economic Behavior* 19(2), 235–242 (1997) | Ordinal potentials & weak improvement cycles (`NormalForm/Potential/Ordinal`, Phase 2F). Numbering of the 1996 memorandum FEW 734, which was not compared with the journal version. See the [notes](plans/VN97-errata.md). |
| `[Voo00]` | Source paper | Mark Voorneveld, *"Best-Response Potential Games"*, *Economics Letters* 66(3), 289–295 (2000) | Best-response potentials (`NormalForm/Potential/BestResponse`, Phase 2F). Theorems 3.1 and 3.2 need the assumption that best responses exist, see the [errata and proof notes](plans/Voo00-errata.md). |

### `Dynamic/` (Multi-Stage, Control, LQ & Invariance)

| Key | Role | Source | Scope |
|---|---|---|---|
| `[BB95]` | Specialist textbook | Tamer Başar & Pierre Bernhard, *H∞-Optimal Control and Related Minimax Design Problems: A Dynamic Game Approach* (2nd ed., Birkhäuser, 1995) | Quadratic games, finite-horizon Riccati recursions & $H_\infty$ disturbance attenuation (`Dynamic/LQ/`, Phases 4A–4B). |
| `[Ber17]` | Specialist textbook | Dimitri P. Bertsekas, *Dynamic Programming and Optimal Control, Vol. I* (4th ed., Athena Scientific, 2017) | Minimax dynamic programming & imperfect state information (`Dynamic/Minimax`, `Dynamic/Observation`). |
| `[BM15]` | Specialist textbook | Franco Blanchini & Stefano Miani, *Set-Theoretic Methods in Control* (2nd ed., Birkhäuser, 2015) | Controlled predecessor, controlled invariance, safety & reachability sets (`Dynamic/Invariance`, `Dynamic/Reachability`). |
| `[BR73]` | Source paper | Dimitri P. Bertsekas & Ian B. Rhodes, *"[Sufficiently Informative Functions and the Minimax Feedback Control of Uncertain Dynamic Systems](https://web.mit.edu/dimitrib/www/Sufficiently_Informative.pdf)"*, *IEEE Transactions on Automatic Control* 18(2), 117–124 (1973) | Observation-based policies and worst-case cost guarantees, §II (`Dynamic/Observation`, `Dynamic/Guarantees`, Phase 3A). |
| `[Isa65]` | Background textbook | Rufus Isaacs, *Differential Games* (Wiley, 1965) | Future continuous-time differential games & Hamilton–Jacobi–Isaacs theory (alongside `[BO99]`). |
| `[TRZ19]` | Source paper | Mahendra Singh Tomar, Matthias Rungger & Majid Zamani, *"Invariance Feedback Entropy of Uncertain Control Systems"*, *IEEE Transactions on Automatic Control* 66(12), 5680–5695 (2021). The key and section numbers follow [arXiv:1706.05242v2](https://arxiv.org/abs/1706.05242v2) (2019). | Memoryless invariance codes & safe-region covers (`Dynamic/InvariantCover`). |

### `Information/` (Information Structures, Teams & Strategic Communication)

| Key | Role | Source | Scope |
|---|---|---|---|
| `[ALB17]` | Source paper | Emrah Akyol, Cédric Langbort & Tamer Başar, *"Information-Theoretic Approach to Strategic Communication as a Hierarchical Game"*, *Proc. IEEE* 105(2), 205–218 (2017) | Stackelberg / hierarchical formulation of strategic communication (`Information/Communication/`, Phase 5E). It was not compared with the statements here. |
| `[Bla53]` | Historical | David Blackwell, *"Equivalent Comparisons of Experiments"*, *Ann. Math. Statist.* 24(2), 265–272 (1953) | Original comparison of experiments theorem. See `[PW25]` for the forward direction and `[YB13]` for the finite converse. |
| `[CS82]` | Source paper | Vincent P. Crawford & Joel Sobel, *"Strategic Information Transmission"*, *Econometrica* 50(6), 1431–1451 (1982) | Cheap talk & equilibrium partition structure (`Information/Communication/`, Phase 5E). It was not compared with the statements here. |
| `[KG11]` | Source paper | Emir Kamenica & Matthew Gentzkow, *"Bayesian Persuasion"*, *American Economic Review* 101(6), 2590–2615 (2011) | Sender–receiver information design & concavification (`Information/Communication/`, Phase 5E). See the [errata and proof notes](plans/KG11-errata.md). |
| `[PW25]` | Specialist textbook | Yury Polyanskiy & Yihong Wu, *Information Theory: From Coding to Learning* (Cambridge University Press, 2025) | Comparison of experiments, information-theoretic games & capacity saddle points (`Information/Experiments/`, Phase 5D). |
| `[Rad62]` | Historical | Roy Radner, *"Team Decision Problems"*, *Ann. Math. Statist.* 33(3), 857–881 (1962) | Original team optimality theorem (working treatment in `[YB13]`). |
| `[YB13]` | Specialist textbook | Serdar Yüksel & Tamer Başar, *Stochastic Networked Control Systems: Stabilization and Optimization under Information Constraints* (Birkhäuser, 2013) | Information structures in control, decentralized teams & stochastic signaling (`Information/Teams/`, Phase 4D). Remark 4.3.1 states the converse of Blackwell's theorem. The library gives a separation proof for finite experiments (`Information/Experiments/`, Phase 5D). |

### `ExtensiveForm/` (Game Trees & Board Games)

| Key | Role | Source | Scope |
|---|---|---|---|
| `[AE16]` | Source preprint | Rabah Amir & Igor V. Evstigneev, *"On Zermelo's Theorem"*, [arXiv:1610.07160](https://arxiv.org/abs/1610.07160) (2016) | Theorem 1 states Zermelo's result for chess. Theorem 2 treats finite-stage games with alternating moves. The library's proof also covers endless plays (`ExtensiveForm/BoardGame`, Phase 6D). |
| `[Zer13]` | Historical | Ernst Zermelo, *"Über eine Anwendung der Mengenlehre auf die Theorie des Schachspiels"*, *Proceedings of the Fifth International Congress of Mathematicians*, vol. 2, 501–504 (Cambridge University Press, 1913) | Original source on chess. The paper was not compared with the statements here. |

### `Repeated/` (Stochastic Games, Approachability & No-Regret)

| Key | Role | Source | Scope |
|---|---|---|---|
| `[Abr88]` | Historical | Dilip Abreu, *"[On the Theory of Infinitely Repeated Games with Discounting](https://ideas.repec.org/a/ecm/emetrp/v56y1988i2p383-96.html)"*, *Econometrica* 56(2), 383–396 (1988) | Optimal penal codes and simple strategies. Working treatment in `[MS06]` §2.6.1. |
| `[ADS94]` | Historical | Dilip Abreu, Prajit K. Dutta & Lones Smith, *"[The Folk Theorem for Repeated Games: A NEU Condition](https://lonessmith.com/research/repeated-games/the-folk-theorem-for-repeated-games-a-neu-condition/)"*, *Econometrica* 62(4), 939–948 (1994) | Non-equivalent utilities and player-specific punishments. Working treatment in `[MS06]` §3.5. |
| `[AKLM21]` | Supporting paper | Alekh Agarwal, Sham M. Kakade, Jason D. Lee & Gaurav Mahajan, *"On the Theory of Policy Gradient Methods: Optimality, Approximation, and Distribution Shift"*, *Journal of Machine Learning Research* 22(98), 1–76 (2021), [arXiv:1908.00261](https://arxiv.org/abs/1908.00261) | One player: gradient domination (Lemma 4.1) and smoothness (Lemma D.3) (`Repeated/Stochastic/NPlayer`, Phase 5G). Numbering follows arXiv:1908.00261v5. |
| `[AM95]` | Historical | Robert J. Aumann & Michael B. Maschler, with the collaboration of Richard E. Stearns, *Repeated Games with Incomplete Information* (MIT Press, 1995) | Original theorem on repeated games with one informed player (`Repeated/IncompleteInformation`, Phase 5H; working treatment in `[MSZ20]` §14.7 and Exercise 14.33). The book was not compared with the statements here. |
| `[APS90]` | Historical | Dilip Abreu, David Pearce & Ennio Stacchetti, *"[Toward a Theory of Discounted Repeated Games with Imperfect Monitoring](https://ideas.repec.org/a/ecm/emetrp/v58y1990i5p1041-63.html)"*, *Econometrica* 58(5), 1041–1063 (1990) | Self-generation and recursive equilibrium payoffs. The finite-signal, mixed-action formulation follows `[MS06]` §7.3. |
| `[Bla56]` | Historical | David Blackwell, *"An Analog of the Minimax Theorem for Vector Payoffs"*, *Pacific J. Math.* 6(1), 1–8 (1956) | Original approachability theorem (working treatment in `[MSZ20]` ch. 14). The paper was not compared with the statements here. |
| `[CBL06]` | Specialist textbook | Nicolò Cesa-Bianchi & Gábor Lugosi, *Prediction, Learning, and Games* (Cambridge University Press, 2006) | Hedge regret bounds, coarse correlated equilibria & zero-sum empirical play (`Repeated/NoRegret`, Phase 5C). |
| `[DWZJ22]` | Supporting paper | Dongsheng Ding, Chen-Yu Wei, Kaiqing Zhang & Mihailo Jovanovic, *"[Independent Policy Gradient for Large-Scale Markov Potential Games: Sharper Rates, Function Approximation, and Game-Agnostic Convergence](https://proceedings.mlr.press/v162/ding22b.html)"*, *ICML*, PMLR 162, 5166–5220 (2022), [arXiv:2202.04129v3](https://arxiv.org/abs/2202.04129v3) | Lemma 18 bounds the change in potential for rewards in $[0,1]$. `Repeated/Stochastic/NPlayer/MarkovPotential` adapts the argument to rewards in $[-R,R]$ (Phase 5G). |
| `[EHO05]` | Source paper | Jeffrey C. Ely, Johannes Hörner & Wojciech Olszewski, *"[Belief-Free Equilibria in Repeated Games](https://doi.org/10.1111/j.1468-0262.2005.00583.x)"*, *Econometrica* 73(2), 377–415 (2005) | All-history optimality (§2, Definition 1), fixed-regime generation and convexification (§3, Definition 3 and Propositions 2–3), scope of two-player factorization (§6). |
| `[EV02]` | Source paper | Jeffrey C. Ely & Juuso Välimäki, *"[A Robust Folk Theorem for the Prisoner's Dilemma](https://doi.org/10.1006/jeth.2000.2774)"*, *Journal of Economic Theory* 102(1), 84–105 (2002) | Marginal accuracy and the cooperation square (§3, equations (5)–(8)), specialized to the [private dilemma](plans/10E1.md). |
| `[Fin64]` | Historical | A. M. Fink, *"Equilibrium in a Stochastic n-Person Game"*, *J. Sci. Hiroshima Univ. Ser. A-I Math.* 28(1), 89–93 (1964) | Original existence theorem for stationary equilibria of discounted stochastic games (`Repeated/Stochastic/NPlayer/Existence`, Phase 5G; working treatment in `[MSZ20]` Theorem 15.41). The paper was not compared with the statement here. |
| `[FL94]` | Historical | Drew Fudenberg & David K. Levine, *"[Efficiency and Observability with Long-Run and Short-Run Players](https://www.sciencedirect.com/science/article/pii/S0022053184710064)"*, *Journal of Economic Theory* 62(1), 103–135 (1994) | Half-space bounds and limit payoffs. All players long-lived here, following `[MS06]` §§8.1 and 9.1. |
| `[FLM94]` | Historical | Drew Fudenberg, David K. Levine & Eric Maskin, *"[The Folk Theorem with Imperfect Public Information](https://economics.mit.edu/sites/default/files/inline-files/folk.pdf)"*, *Econometrica* 62(5), 997–1039 (1994) | Pairwise full rank and balanced transfers (§5). The Nash and minmax results here use the hypotheses of `[MS06]` §9.2. |
| `[FM86]` | Historical | Drew Fudenberg & Eric Maskin, *"[The Folk Theorem in Repeated Games with Discounting or with Incomplete Information](https://scholar.harvard.edu/files/maskin/files/folk_theorem_in_repeated_games_with_discounting_or_incomplete_information.pdf)"*, *Econometrica* 54(3), 533–554 (1986) | Two players, full dimension and the identical-payoff example. Pure-action treatment in `[MS06]` §§3.3–3.4. |
| `[FM91]` | Historical | Drew Fudenberg & Eric Maskin, *"[On the Dispensability of Public Randomization in Discounted Repeated Games](https://scholar.harvard.edu/files/maskin/files/on_the_dispensability_of_public_randomization_in_discounted_repeated_games.pdf)"*, *Journal of Economic Theory* 53(2), 428–438 (1991) | Uniform continuation tracking. Working treatment in `[MS06]` §3.7. |
| `[Fri71]` | Historical | James W. Friedman, *"A Non-cooperative Equilibrium for Supergames"*, *Review of Economic Studies* 38(1), 1–12 (1971) | Nash reversion and individual discount factors (§§III–IV), the all-player trigger (§VI, (6)–(7)) and oligopoly (§VII). We fix the target and the stage Nash equilibrium (`Repeated/Discounted`, Phase 10A). |
| `[Kan92]` | Historical | Michihiro Kandori, *"[The Use of Information in Repeated Games with Imperfect Monitoring](https://academic.oup.com/restud/article-abstract/59/3/581/1635321)"*, *Review of Economic Studies* 59(3), 581–593 (1992) | Blackwell comparison with public correlation. Working treatment in `[MS06]` §7.4. |
| `[LOPP22]` | Source paper | Stefanos Leonardos, Will Overman, Ioannis Panageas & Georgios Piliouras, *"Global Convergence of Multi-Agent Policy Gradient in Markov Potential Games"* (ICLR 2022, sections cited from [arXiv:2106.01969v4](https://arxiv.org/abs/2106.01969v4)) | Values and Nash policies with any number of players, Markov potential games, stationary policies and independent gradient play (`Repeated/Stochastic/NPlayer`, Phase 5G). The constants of Lemmas 4.2 and 4.4 and Theorem 4.5 are corrected, see the [errata and proof notes](plans/LOPP22-errata.md). |
| `[MS06]` | Specialist textbook | George J. Mailath & Larry Samuelson, *Repeated Games and Reputations: Long-Run Relationships* (Oxford University Press, 2006) | Normalized payoffs, one-shot deviations, automata, self-generation and penal codes (§§2.1–2.6), minmax with all players long-lived (§2.7.1), pure and behavioral folk theorems, NEU and convexification (§§3.2.4–3.5, 3.7–3.8), [stochastic self-generation and the communicating-game folk theorem](plans/10E2.md) (§§5.5, 5.7), [imperfect public monitoring](plans/10C.md) (§§7.1–7.4), [score bounds and public folk theorems](plans/10D.md) (§§8.1, 8.4, 9.1–9.2, 9.4) and [private monitoring and belief-free equilibria](plans/10E1.md) (§12.2, §§14.1–14.2). See the [notes on Lemma 2.6.1](plans/10B1.md) and [notes on Proposition 3.8.1](plans/10B2.md). |
| `[MS96b]` | Source paper | Dov Monderer & Lloyd S. Shapley, *"Fictitious Play Property for Games with Identical Interests"*, *Journal of Economic Theory* 68(1), 258–265 (1996) | Complete journal map: Cesàro equivalence (Lemma 1), FPP for identical-interests games (Theorem A), Miyasawa's theorem for nondegenerate $2\times 2$ games (Remark 1), and Remarks 2–3 (`Repeated/Learning/FictitiousPlay`, `Repeated/Learning/FictitiousPlayTwoPlayer`, Phase 5F). See the [journal map](GameTheoryLib/Papers/MondererShapley1996b.lean) and [errata and proof notes](plans/MS96b-errata.md). |
| `[MZ19]` | Source paper | Panayotis Mertikopoulos & Zhengyuan Zhou, *"Learning in Games with Continuous Action Sets and Unknown Payoff Functions"*, *Mathematical Programming* 173, 465–507 (2019). Numbering follows arXiv:1608.07310v2. | Mirror maps, variational stability & convergence of dual averaging (`MathlibExtras/{MirrorMap, NegEntropy, VariationalInequality}`, `NormalForm/VariationalStability`, `Repeated/NoRegret/DualAveraging`, `Repeated/Learning`, Phase 5F). See the [errata and proof notes](plans/MZ19-errata.md). |
| `[Sha53]` | Historical | Lloyd S. Shapley, *"Stochastic Games"*, *PNAS* 39(10), 1095–1100 (1953) | Original discounted stochastic games theorem (working treatment in `[Sol22]` ch. 5). |
| `[Sol22]` | Specialist textbook | Eilon Solan, *A Course in Stochastic Game Theory* (Cambridge University Press, 2022) | Discounted stochastic games & Shapley operator (`Repeated/Stochastic`, Phase 5A). |
| `[Sor86]` | Historical | Sylvain Sorin, *"[On Repeated Games with Complete Information](https://perso.imj-prg.fr/sylvain-sorin/wp-content/uploads/sorin-pub/On%20repeated%20games%20with%20complete%20information.pdf)"*, *Mathematics of Operations Research* 11(1), 147–160 (1986) | Exact deterministic convexification. Working treatment in `[MS06]` Lemma 3.7.1. |
| `[ZRL24]` | Source paper | Runyu Zhang, Zhaolin Ren & Na Li, *"Gradient Play in Stochastic Games: Stationary Points, Convergence, and Sample Complexity"*, *IEEE Transactions on Automatic Control* 69(10), 6499–6514 (2024). Numbering follows [arXiv:2106.00198v5](https://arxiv.org/abs/2106.00198v5). | Stationary policies & Nash policies (Theorem 1), smoothness of the potential (Lemma 18) and the rate of gradient play (Theorem 3) (`Repeated/Stochastic/NPlayer`, Phase 5G). |

### `MeanField/` (Large Populations of Identical Players)

| Key | Role | Source | Scope |
|---|---|---|---|
| `[GL26]` | Source preprint | Xin Guo & Mathieu Laurière, *Optimization Frameworks & Learning Algorithms for Discrete-Time Mean Field Games*, arXiv:2611.01754 (2026) | Finite-horizon model, equilibrium & flow constraints (`MeanField/Basic`, `MeanField/Flow`, `MeanField/Variational`, Phase 7A); monotone payoffs, uniqueness & existence (`MeanField/Monotone`, Phase 7B); potentials (`MeanField/Potential`, Phase 7C); $N$ players without a rate (`MeanField/FinitePopulation`, Phase 7D); existence for continuous payoffs & transitions, Theorem 3.2 (`MeanField/Existence`, Phase 7G). Not peer reviewed when added. |
| `[GMS10]` | Supporting paper | Diogo A. Gomes, Joana Mohr & Rafael Rigão Souza, *"Discrete Time, Finite State Space Mean Field Games"*, *J. Math. Pures Appl.* 93(3), 308–328 (2010), arXiv:0903.1620 | Published uniqueness for a related finite-state model (`MeanField/Monotone`, Phase 7B). Numbering of the arXiv version, whose title is *Discrete Mean Field Games*. |
| `[GPL+22]` | Source paper | Matthieu Geist et al., *"Concave Utility Reinforcement Learning: the Mean-Field Game Viewpoint"*, *AAMAS* (2022), arXiv:2106.03787 | Discounted flow constraints & optimality condition (`MeanField/Flow`, `MeanField/Variational`, Phase 7A); monotone payoffs (`MeanField/Monotone`, Phase 7B); potentials & concavity (`MeanField/Potential`, Phase 7C); gap of the last Frank–Wolfe iterate (`MathlibExtras/FrankWolfe`, `MeanField/BestReplyAveraging`, Phase 7E). Numbering of arXiv v4. See the [notes](plans/GPL22-errata.md). |
| `[MER+22]` | Source preprint | Paul Muller et al., *Learning Correlated Equilibria in Mean-Field Games*, arXiv:2208.10138 (2022) | $N$ players with a rate, for (coarse) correlated equilibria, Theorem 23 (`MeanField/FinitePopulation`, Phase 7D; `MeanField/BestReplyAveraging`, Phase 7E). See the [notes](plans/MER22-errata.md). |
| `[MSP76]` | Example source | John Maynard Smith & Geoffrey A. Parker, *"The Logic of Asymmetric Contests"*, *Animal Behaviour* 24(1), 159–175 (1976) | Hawks and doves with roles (`Examples/MeanField/OwnersAndIntruders`, Phase 7F). It was not compared with the statements here. |
| `[SBR18]` | Supporting paper | Naci Saldi, Tamer Başar & Maxim Raginsky, *"Markov–Nash Equilibria in Mean-Field Games with Discounted Cost"*, *SIAM J. Control Optim.* 56(6), 4256–4287 (2018), arXiv:1612.07878 | Published discounted model & equilibrium, with interaction through states only (`MeanField/Basic`, Phase 7A); $N$ players without a rate (`MeanField/FinitePopulation`, Phase 7D). Numbering of arXiv v2. |

### `Coalitional/` (Games with Transferable Utility)

| Key | Role | Source | Scope |
|---|---|---|---|
| `[Bon63]` | Source paper | Olga N. Bondareva, *"Several Applications of Linear Programming Methods to the Theory of Cooperative Games"*, *Problemy Kibernetiki* 10, 119–139 (1963, in Russian) | Core as the undominated imputations, and its inequalities (`Coalitional/Domination`, Phase 8A); games with a nonempty core, Theorem 2.1 (`Coalitional/Balanced`, Phase 8E). The assumptions on the worth are on the first page of §1. Title and numbering of the English translation by Eugene Wesley, in *Selected Russian Papers on Game Theory 1959–1965*, 79 ff. (Econometric Research Program, Princeton University, 1968). See the [errata and proof notes](plans/Bon63-errata.md). |
| `[HMC89]` | Source paper | Sergiu Hart & Andreu Mas-Colell, *"Potential, Value, and Consistency"*, *Econometrica* 57(3), 589–614 (1989) | Potential of a coalitional game & the Shapley value as its marginal contributions, Theorem A and Proposition 2.4 (`Coalitional/HartMasColell`, `Coalitional/ShapleyValue`, Phase 8B). |
| `[Sha67]` | Source paper | Lloyd S. Shapley, *"On Balanced Sets and Cores"*, *Naval Research Logistics Quarterly* 14(4), 453–460 (1967) | Balanced sets & games with a nonempty core, §3 and Theorems 1 and 2 (`Coalitional/Balanced`, Phase 8E). Numbering of the RAND memorandum RM-4601-PR (June 1965). See the [errata and proof notes](plans/Sha67-errata.md). |
| `[Sha71]` | Source paper | Lloyd S. Shapley, *"Cores of Convex Games"*, *Int. J. Game Theory* 1, 11–26 (1971) | Convex games, marginal vectors & the core, §2, Theorems 2, 4, 5, 7 and 8 and equation (20) (`Coalitional/MarginalVector`, `Coalitional/Convex`, Phase 8D); stable sets, §4.3 (`Coalitional/Domination`). Numbering of the RAND report P-4620 (April 1971). See the [errata and proof notes](plans/Sha71-errata.md). |
| `[Ui00]` | Source paper | Takashi Ui, *"A Shapley Value Representation of Potential Games"*, *Games and Economic Behavior* 31(1), 121–135 (2000) | Dividends & values of subgames, §4 (`Coalitional/Dividend`, `Coalitional/ShapleyValue`, Phase 8B); exact potential games & Shapley values, Theorems 2 and 3 (`NormalForm/Potential/Interaction`, `Coalitional/PotentialGames`, Phase 8C). Numbering of the author's version of February 1999. See the [errata and proof notes](plans/Ui00-errata.md). |

### `Population/` (Population Games & Evolutionary Dynamics)

| Key | Role | Source | Scope |
|---|---|---|---|
| `[MP95]` | Historical | Richard D. McKelvey & Thomas R. Palfrey, *"Quantal Response Equilibria for Normal Form Games"*, *Games and Economic Behavior* 10(1), 6–38 (1995) | Logit equilibria with finitely many players (`Population/Logit`, Phase 9C, treats large populations). The paper was not compared with the statements here. |
| `[San15]` | Survey chapter | William H. Sandholm, *"Population Games and Deterministic Evolutionary Dynamics"*, *Handbook of Game Theory with Economic Applications* 4, ch. 13, 703–778 (2015) | Population games, evolutionary stability & contractive games, §§13.2.1 and 13.7.1–13.7.4, and existence of equilibria, Theorem 13.1 (`Population/Defs`, `Population/Equilibrium`, `Population/Stability`, `Population/Contractive`, Phase 9A); replicator dynamics, Theorems 13.3 and 13.10, Lemma 13.1 and §§13.5.1.3, 13.7.5.1 and 13.8.1 (`Population/Replicator`, `Population/Existence`, `Population/Dominance`, `Population/Convergence`, Phase 9B). See the [errata and proof notes](plans/San15-errata.md). |

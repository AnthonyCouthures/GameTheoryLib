# Blind LaTeX Audit (MS96b sample)

Reconstructed purely from the formalized code without consulting the source paper, written in standard game-theoretic notation (with short Lean names in parentheses for cross-referencing).

## 1. Definitions

- **Empirical beliefs:** Given a finite strategic game $G = (N, (A_i), (u_i))$ and a play sequence $y : \mathbb{N} \to \prod_i A_i$, the empirical belief $f_i(t) \in \Delta(A_i)$ of player $i$ at stage $t \ge 1$ is the uniform average of $y_i(0), \dots, y_i(t-1)$.
- **Fictitious play** (`IsFictitiousPlay`): At every stage $t \ge 1$, each player chooses an action $y_i(t)$ maximizing expected payoff against the opponents' empirical beliefs $f_{-i}(t)$.
- **Footnote 6 tie-breaking rule** (`StaysOnBestResponse`): Whenever a player's previous action $y_i(t-1)$ remains a best response to $f_{-i}(t)$, the player keeps $y_i(t) = y_i(t-1)$.
- **FPP and FPPS:** A game has the *Fictitious Play Property* (`HasFictitiousPlayProperty`) if every fictitious play path has empirical beliefs entering the $\varepsilon$-Nash set eventually for every $\varepsilon > 0$. It has the *Fictitious Play Property in Strategies* (`HasFPPS`) if every tie-breaking fictitious play becomes eventually constant at a pure Nash equilibrium.

## 2. Main Formalized Statements

- **Lemma 1** (`lemma1`): For any fictitious play path in a finite game, convergence in beliefs to equilibrium is equivalent to Cesàro convergence:

```math
\forall \varepsilon > 0,\quad \lim_{T \to \infty} \frac{1}{T}\bigl|\{t < T : f(t) \text{ is } \varepsilon\text{-Nash}\}\bigr| = 1.
```
- **Theorem A** (`theoremA`): Every finite game that is mixed-best-response equivalent to an identical-payoff game has the Fictitious Play Property.
- **Remark 1 — Miyasawa's theorem** (`remark1`): Every nondegenerate finite $2 \times 2$ game has the Fictitious Play Property.
- **Remark 2 — Ties in the coordination game** (`remark2`): Starting from differing actions in the $2 \times 2$ coordination game, every path obeying Footnote 6's tie rule follows a period-4 cycle with beliefs converging to $(1/2, 1/2)$, while an unrestricted fictitious play path exists that settles at $(1, 1)$.
- **Remark 3 — Utility transformations** (`remark3`): Exhibits a symmetric $2 \times 2$ game lacking FPPS together with a strictly increasing transformation $T : \mathbb{R} \to \mathbb{R}$ whose transformed game has FPPS.

## 3. Non-Vacuity & Soundness Checks

- Concrete finite game instances (coordination game, $2 \times 2$ transformation witness, and 3-player step-bound witness) are explicitly constructed and verified, confirming that hypotheses are non-vacuous.
- Every theorem depends only on Lean's standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

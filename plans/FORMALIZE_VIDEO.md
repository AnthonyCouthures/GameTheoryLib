# Video Production Outline: "Formalize Your Paper in 30 Minutes"

This document pairs with the **Formalize your paper** guide (`formalize.html`,
backed by `tests/Formalize/*.lean`). It lays out a **hybrid format**:
roughly **85% zoomed VS Code + Lean InfoView screen recording** and **15% short
animated math inserts** (15–30 seconds each, rendered in Manim, Slidev, or
Keynote/PowerPoint Morph).

Why hybrid instead of pure Manim?
- Watching Lean's live **InfoView** discharge goals (`decide`, `nlinarith`,
  `HasAffineCosts.socialCost_le_of_isNashEquilibrium`) and catch missing
  hypotheses in real time is the core pitch for paper formalization.
- Short animated inserts cover the moments where geometry or game trees are
  hard to read in plain code (best-response curves, leader–follower trees,
  congestion loads, and simplex averages), and are easy to swap without
  re-recording the entire tutorial if a Lean API changes.

---

## Series Structure

Publish as **one short trailer + four standalone chapter videos** (each 5–7
minutes, ~25 minutes total). Chapters can be watched as a playlist or linked
directly from the matching section on `formalize.html`.

| Video | Target length | Matching Lean file | Main takeaway |
|---|---:|---|---|
| **Trailer** | 2 min | — | From a published theorem to `0 sorry` in Lean 4 with `GameTheoryLib` |
| **Ch. 1 — Custom Game & Nash** | 7 min | `tests/Formalize/CustomGameNash.lean` | Named discrete actions (`decide`) and continuous Cournot on `ℝ` (`nlinarith`) |
| **Ch. 2 — Stackelberg Commitment** | 6 min | `tests/Formalize/StackelbergCommitment.lean` | First-mover advantage on `ℝ` + optimistic vs. pessimistic ties on finite games |
| **Ch. 3 — Price of Anarchy** | 6 min | `tests/Formalize/PriceOfAnarchy.lean` | Out-of-the-box `5/2` affine congestion PoA + custom `IsSmooth` template |
| **Ch. 4 — No-Regret Learning** | 6 min | `tests/Formalize/NoRegretLearning.lean` | Chaining Hedge regret into `IsApproxCCE` and time-averaged smooth PoA |

---

## Recording Environment Checklist

- **Resolution & layout**: Record at `1920×1080` (or `2560×1440` scaled to 1080p),
  30 fps, crisp audio (cardioid mic + noise gate in OBS Studio).
- **VS Code tutorial profile**:
  - Editor font `18–20pt` (`Cascadia Mono` / `JetBrains Mono`), InfoView font `16–18pt`.
  - Split **60% code (left) / 40% Lean InfoView (right)**; hide Explorer, Minimap,
    Breadcrumbs, and Activity Bar (`Ctrl+B`, Zen Mode).
  - Match the light/dark theme of `gametheorylib.org` if cutting between the
    editor and the docs site.
- **Zero waiting on Lean**: Run `node check.mjs` (or `lake build`) *before*
  recording so `.olean` files are warm and elaboration is instant.
- **No dead typing time**: Prepare 3–4 incremental git commits or VS Code
  snippets per chapter so you reveal definitions cleanly and spend airtime on
  **proof ideas and InfoView states**, not typing boilerplate.
- **Focus cues**: Use smooth zoom/pan in post (DaVinci Resolve / Screen Studio)
  whenever calling attention to a specific hypothesis or goal line in the
  InfoView.

---

## Trailer (2:00) — Pitch & Tour

| Time | Spoken beat | Visual type | On-screen visual |
|---|---|---|---|
| 0:00–0:20 | Hook: "You just proved a Nash, Stackelberg, or PoA bound in a paper — how long does it take to machine-check it?" | Animated insert | Paper PDF theorem fading into a clean Lean 4 `theorem` with green `0 sorry` check |
| 0:20–0:55 | Quick tour of `GameTheoryLib` pillars and `gametheorylib.org` (`docs/`, dependency graph, formalized papers like CMOP11 & MS96b) | Browser capture | Scroll `gametheorylib.org/papers.html`, open one proof graph node |
| 0:55–1:40 | 45-second speedrun: define a 2-road affine congestion game and prove its `5/2` PoA bound in 3 lines | VS Code + InfoView | `commute` + `commute_affine` + `commute_poa` compiling live |
| 1:40–2:00 | Call to action: follow the four 6-minute tutorials on `gametheorylib.org/formalize.html` | Browser capture + end card | Show `formalize.html` under the `Papers` tab with QR/URL |

---

## Chapter 1 (7:00) — Custom Game & Nash Equilibrium

**Lean file:** `tests/Formalize/CustomGameNash.lean`

| Time | Spoken beat | Visual type | On-screen code / insert |
|---|---|---|---|
| 0:00–0:45 | Project setup: `lean-toolchain`, `lakefile.toml`, `import GameTheoryLib`, and the model-picker table | Browser capture + VS Code | Show `#setup` on `formalize.html`, open blank `.lean` file |
| 0:45–1:15 | Explain the 2×2 technology adoption game and why named `inductive` actions beat raw integers | Animated insert *(15s)* | 2×2 payoff matrix highlighting `(legacy, legacy)` = `(2, 2)` and `(upgrade, upgrade)` = `(4, 4)` |
| 1:15–3:00 | Define `Choice` and `adoption : TwoPlayerGame Choice Choice ℤ`; prove `adoption_upgrade_nash` and `adoption_nash_iff` | VS Code + InfoView | Pause on `rw [TwoPlayerGame.isNashEquilibrium_iff]` to show the two unilateral inequalities in InfoView |
| 3:00–3:30 | Deliberately break one payoff (change `4` to `0`) to show `decide` failing immediately, then revert | VS Code + InfoView | Red squiggle + error message proving the verifier is actually checking the math |
| 3:30–4:00 | Transition to continuous games: Cournot duopoly with symbolic parameters `a, c : ℝ` | Animated insert *(20s)* | Two linear best-response lines `q₁ = (a - c - q₂)/2` and `q₂ = (a - c - q₁)/2` intersecting at `((a - c)/3, (a - c)/3)` |
| 4:00–6:30 | Define `cournot (a c : ℝ)` and prove `cournot_nash_iff` via `nlinarith [sq_nonneg ...]` | VS Code + InfoView | Step line by line through both directions of `↔` in InfoView |
| 6:30–7:00 | Recap: one `IsNashEquilibrium` API covers finite games (`decide`) and continuous parametric models (`nlinarith`) | VS Code | Highlight both theorem signatures side by side |

---

## Chapter 2 (6:00) — Stackelberg Equilibrium & Value of Commitment

**Lean file:** `tests/Formalize/StackelbergCommitment.lean`

| Time | Spoken beat | Visual type | On-screen code / insert |
|---|---|---|---|
| 0:00–0:35 | Contrast simultaneous Cournot with leader–follower commitment | Animated insert *(25s)* | Follower best-response line `q₂(q₁) = (a - c - q₁)/2` with leader sliding along it from `(a - c)/3` to `(a - c)/2` |
| 0:35–2:30 | Prove `follower_bestResponse_iff` and `cournot_stackelberg` for both `TieBreaking` rules | VS Code + InfoView | Hover over `IsFollowerBestResponse` and `IsStackelbergEquilibrium` to show definitions |
| 2:30–3:30 | Reuse `IsStackelbergEquilibrium.nash_payoff_le` to prove `cournot_firstMover_advantage` in 6 lines | VS Code + InfoView | Show why `∃! q₂` uniqueness is required when applying `nash_payoff_le` |
| 3:30–4:05 | Why tie-breaking matters when the follower is indifferent | Animated insert *(25s)* | 2-stage commitment tree for `deterrence`: `false` branches to follower tie `(4,1)` vs `(1,1)`; `true` forces `(3,1)` |
| 4:05–5:40 | Define `deterrence`, prove `deterrence_optimistic`, `deterrence_pessimistic`, and `deterrence_values` (`3 < 4`) | VS Code + InfoView | Show `payoff_eq_stackelbergValue` turning equilibrium witnesses into exact value equalities |
| 5:40–6:00 | Recap & bridge to Chapter 3 | VS Code | Mention `GameTheoryLib.NormalForm.Stackelberg` docs page |

---

## Chapter 3 (6:00) — Price of Anarchy via Smoothness

**Lean file:** `tests/Formalize/PriceOfAnarchy.lean`

| Time | Spoken beat | Visual type | On-screen code / insert |
|---|---|---|---|
| 0:00–0:35 | Explain the payoff-vs-cost convention: `CongestionGame` is cost-native, `StrategicGame` maximizes `payoff = -cost` | Animated insert *(20s)* | Two parallel roads (`2x + 1` and `x + 4`) with `n` commuters; bar visual comparing Nash cost vs. `5/2 · OPT` |
| 0:35–2:45 | Define `commute (n : ℕ)`, prove `commute_affine` in 3 lines, and derive `commute_poa` (`5/2`), `commute_pos` (`8/5`), and `commute_cce_poa` | VS Code + InfoView | Emphasize how `HasAffineCosts` unlocks three theorems with zero manual algebra |
| 2:45–3:20 | What if your paper's game is *not* an affine congestion game? Introduce Roughgarden's `(λ, μ)`-smoothness inequality | Animated insert *(25s)* | Equation `∑ᵢ costᵢ(σ₋ᵢ, τᵢ) ≤ λ · C(τ) + μ · C(σ)` morphing into `(1 - μ) C(σ) ≤ λ C(τ)` |
| 3:20–5:35 | Define `pigou : StrategicGame TwoPlayer ℝ`, prove `pigou_isSmooth` for `(4/3, 0)`, and call `le_of_isNashEquilibrium` + `mul_iConvexComb_le_of_isApproxCCE` | VS Code + InfoView | Show `StrategicGame.socialCost` unfolding to `∑ i, -G.payoff σ i` in InfoView |
| 5:35–6:00 | Recap: reuse `HasAffineCosts` when applicable, or prove `IsSmooth` once to cover pure Nash, mixed Nash, and CCE | VS Code | Point to `Smoothness.lean` docs |

---

## Chapter 4 (6:00) — No-Regret Learning → CCE & PoA

**Lean file:** `tests/Formalize/NoRegretLearning.lean`

| Time | Spoken beat | Visual type | On-screen code / insert |
|---|---|---|---|
| 0:00–0:35 | Setup: `N` players run exponential weights (`NoRegret.hedge`) repeatedly over `T` rounds | Animated insert *(25s)* | Simplex weights `p t i` updating over `t = 0, …, T - 1` → time-averaged empirical joint law `empirical hT` |
| 0:35–2:00 | Normalize payoffs to `[-1, 0]` and prove `deviationLoss_mem_Icc` (`deviationLoss ∈ [0, 1]`) | VS Code + InfoView | Explain why `deviationLoss` negates expected payoff and why `iConvexComb` preserves `[0, 1]` bounds |
| 2:00–3:20 | Apply `externalRegret_hedge_tuned_le` to prove `hedge_regret_le` (`≤ √(T log |Aᵢ| / 2)`) | VS Code + InfoView | Show the tuned learning rate `√(8 * log |Aᵢ| / T)` matching the library theorem |
| 3:20–5:10 | Chain into both bridges: `hedge_empirical_isApproxCCE` (`isApproxCCE_of_externalRegret_le`) and `hedge_smooth_cost_le` (`IsSmoothAt.mul_sum_iConvexComb_le`) | VS Code + InfoView | Highlight that each bridge proof is under 6 lines once regret is bounded |
| 5:10–6:00 | Closing: run `#print axioms` and `lake env lean -EhasSorry` on all four files; point to `papers.html` for full published paper formalizations | Terminal + Browser | Show clean `0 sorry` run and `papers.html#CMOP11` / `#MS96b` |

---

## Optional Animated Insert Specs (Manim / Slidev / Keynote)

Only **four short inserts** are needed across the entire series (~15–25s each).
Keeping them isolated as standalone clips means you can produce them in **Slidev
or Keynote/PowerPoint Morph** first and upgrade any clip to **Manim** later:

1. **`insert_01_cournot.mp4`** *(Ch. 1, ~20s)*: Two linear reaction curves in the
   `(q₁, q₂)` plane intersecting at `((a - c)/3, (a - c)/3)`.
2. **`insert_02_stackelberg.mp4`** *(Ch. 2, ~25s)*: Two-stage leader–follower
   tree showing the follower tie at `commit = false` splitting optimistic (`4`)
   from pessimistic (`3`).
3. **`insert_03_smoothness.mp4`** *(Ch. 3, ~25s)*: Smoothness inequality
   `∑ᵢ cᵢ(σ₋ᵢ, τᵢ) ≤ λ C(τ) + μ C(σ)` rearranging to `C(σ) ≤ (λ / (1 - μ)) C(τ)`
   with `(5/3, 1/3) ↦ 5/2` and `(4/3, 0) ↦ 4/3`.
4. **`insert_04_hedge.mp4`** *(Ch. 4, ~25s)*: Player mixtures moving on a
   simplex, feeding into the empirical joint average with error shrinking as
   `O(√(log |A| / T))`.

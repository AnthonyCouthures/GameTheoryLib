# Lean4Games

If exactly one strategy profile survives iterated elimination of strictly
dominated pure actions, is it a Nash equilibrium? **Yes**, for finite action
sets and linearly ordered payoffs. It is the unique pure equilibrium. Players
can still cycle while making strictly profitable unilateral moves.

## Explore locally

With Node.js 20 or newer, run `node website/build.mjs` from the repository
root and open `website/dist/index.html`. The [website guide](website/README.md)
explains how to preview the site, refresh the catalog from Lean and test it.

## Build and check

Install [Lean via elan](https://lean-lang.org/install/) and Git. Run these
commands in the checkout containing `lean-toolchain`. For a clean test,
first run `git clone --no-local . ../check/Lean4Games` and change into
`../check/Lean4Games`. Set `MATHLIB_CACHE_DIR` to an empty directory to
test the download from scratch. The first run needs network access to
GitHub and the mathlib cache.

```sh
lake exe cache get Mathlib.Tactic.Linarith Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Basic
lake build
lake env lean Audit.lean
```

The first command limits the download to the mathlib imports used by the
library and its dependencies. The [toolchain](lean-toolchain) selects Lean
v4.36.0. [EconCSLib](https://github.com/gametheoryinlean/EconCSLib/tree/388387b4a6482e89eb11198710752b1565396ce4)
provides the strategic game definitions and requires mathlib v4.36.0.
The [manifest](lake-manifest.json) locks all ten dependencies to Git commits.
Keep it when building. Reserve `lake update` here for dependency changes.

Use traditional imports in files that import Lean4Games. The pinned
EconCSLib files lack a `module` header, so Lean 4.36 rejects importing them
from a file that starts with `module`. The [Lake configuration](lakefile.toml)
uses `allowNonModules` to acknowledge the mix with mathlib's newer imports.

The default build includes the example. [Audit.lean](Audit.lean) prints the
axioms of all six library theorems and all seven example theorems. Compare
the output with [the recorded results](#verification-results). A successful
exit alone does not check the printed names.

## A game with a cycle

In [the example](Lean4Games/Examples.lean) each cell gives the row player's
payoff first. Exit strictly dominates Top and Bottom. Once both disappear,
Left strictly dominates Right. The unique equilibrium is **(Exit, Left)**.

| Row action | Left | Right |
|---|---:|---:|
| Top | (1, 0) | (0, 1) |
| Bottom | (0, 1) | (1, 0) |
| Exit | **(2, 1)** | (2, 0) |

In the original game the column player can start the following cycle.
Every move raises the mover's payoff from 0 to 1. On either row move the
player could instead get 2 by choosing Exit.

```text
(Top, Left)     → (Top, Right)
     ↑                  ↓
(Bottom, Left)  ← (Bottom, Right)
```

## Library

`import Lean4Games` brings in the two proof files. Use
`import Lean4Games.Examples` for the game above.

* [Dominance](Lean4Games/Dominance.lean) uses simultaneous rounds of
  [strict dominance elimination](https://github.com/gametheoryinlean/EconCSLib/blob/388387b4a6482e89eb11198710752b1565396ce4/EconCSLib/GameTheory/StrategicGame/IESDS.lean).
  Every pure equilibrium survives all rounds. A best reply against a surviving
  profile also survives, since a proposed dominator would have to beat it at
  that profile. Thus replacing any action of the unique survivor by a best
  reply leaves the profile unchanged. The general proof assumes best replies
  exist. The finite theorem obtains them by maximizing over each player's
  actions. The player set itself can be infinite.
* [Improvement](Lean4Games/Improvement.lean) defines a strictly profitable
  unilateral move. For linearly ordered payoffs, a profile is a pure Nash
  equilibrium exactly when no such move is available.

## Try the library in a separate project

Create an empty directory called `Consumer` next to the `Lean4Games` checkout.
Copy [lean-toolchain](lean-toolchain) into it. In `Consumer`, create
`lakefile.toml` as follows, replacing `COMMIT` with the full output of
`git -C ../Lean4Games rev-parse HEAD`. Lake will fetch that commit from
the local repository.

```toml
name = "Consumer"
defaultTargets = ["Consumer"]

[[require]]
name = "Lean4Games"
git = "../Lean4Games"
rev = "COMMIT"

[[lean_lib]]
name = "Consumer"
```

Save this as `Consumer.lean`. It combines the two main results to show that
exactly one profile has no outgoing improvement.

```lean
import Lean4Games

example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Fintype (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, Lean4Games.Improves G σ τ := by
  simpa only [Lean4Games.isNash_iff_no_improvement] using
    Lean4Games.existsUnique_nash_of_dominanceSolvable h
```

From `Consumer`, run `lake update` to create its own manifest, then
`lake build`. To limit the initial download, set the environment variable
`MATHLIB_NO_CACHE_ON_UPDATE=1` for that update and run the cache command
above before building.

## Verification results

On Windows x64, a fresh local Git clone built all 13 theorems with an empty
initial mathlib cache and no package overrides. The separate consumer built
the proof above from the local Git commit. All ten dependency revisions
matched the manifest in both projects.

The first nine reports matched the pilot line for line. We ran the pilot's
original audit against its preserved compiled files and the pinned dependencies.
Its old override directory was unavailable. The four remaining checks cover
the intermediate results of the example. No report included `sorryAx` or any
other unexpected axiom. Names below omit the `Lean4Games.` prefix.

| Axioms | Library theorems | Example theorems in `Examples` |
|---|---|---|
| None | `bestReply_survives_succ` | `exit_left_nash`, `row_after_one` |
| `propext` | `deviate_bestReply_survives`, `isNash_iff_no_improvement` | `no_exit_left_improvement` |
| `Quot.sound` | — | `improvement_cycle` |
| `propext`, `Classical.choice`, `Quot.sound` | `nash_eq_of_dominanceSolvable`, `existsUnique_nash_of_bestReplies`, `existsUnique_nash_of_dominanceSolvable` | `unique_nash`, `column_after_two`, `solvable` |

The only warnings came from EconCSLib. They concern traditional imports in
`Basic.lean` and `IESDS.lean`, and one unused `simp` argument in `IESDS.lean`.
No check was blocked.

# Lean4Games

If exactly one strategy profile survives iterated elimination of strictly
dominated pure actions, is it a Nash equilibrium? **Yes**, for finite action
sets and linearly ordered payoffs. It is the unique pure equilibrium. Players
can still cycle while making strictly profitable unilateral moves.

## Contribute

Start with the [contribution guide](CONTRIBUTING.md) for branch, development
and review instructions. With Git, [Lean via elan](https://lean-lang.org/install/)
and Node.js 20 or newer, run `node check.mjs --cache` in a fresh checkout.
Use `node check.mjs` for subsequent checks. No npm installation is needed.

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
lake exe cache get Mathlib.Logic.Function.Basic Mathlib.Order.Defs.LinearOrder Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Basic Mathlib.Data.Finset.Insert
lake build
lake env lean Audit.lean
```

The first command limits the download to the mathlib modules we use and
their imports. The [toolchain](lean-toolchain) selects Lean v4.36.0.
[mathlib v4.36.0](https://github.com/leanprover-community/mathlib4/tree/v4.36.0)
is the only direct dependency. The [manifest](lake-manifest.json) pins it
and its eight dependencies. Keep it when building and reserve `lake update`
for dependency changes.

The default build includes the example and rejects unfinished proofs.
[Audit.lean](Audit.lean) checks every project module and allows only
`propext`, `Classical.choice` and `Quot.sound`. It prints a report for each
listed theorem. The full contribution check verifies report coverage and
compares the [catalog](website/catalog.json) with fresh data from Lean.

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

```lean
import Lean4Games

open Lean4Games
```

The main import brings in the reusable definitions and results. Games and
equilibria now live in `Lean4Games`. In existing code, open this namespace or
qualify `Lean4Games.StrategicGame` and `Lean4Games.IsNashEquilibrium`.
Use `import Lean4Games.Examples` for the game above.

* [StrategicGame](Lean4Games/StrategicGame.lean) defines games, strategy
  profiles, unilateral deviations and pure Nash equilibrium. Each player
  can have a different type of actions.
* [Dominance](Lean4Games/Dominance.lean) defines strict dominance on the
  remaining actions and simultaneous elimination rounds. Every pure
  equilibrium survives all rounds. A best reply against a surviving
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

Copy [tests/Consumer.lean](tests/Consumer.lean) into `Consumer` as
`Consumer.lean`. It combines the two main results to show that exactly one
profile has no outgoing improvement. The contribution check compiles this
file in the main checkout using just `import Lean4Games`.

From `Consumer`, run `lake update` to create its own manifest, then
`lake build`. To limit the initial download, set the environment variable
`MATHLIB_NO_CACHE_ON_UPDATE=1` for that update and run the cache command
above before building.

## Verification results

The [audit](Audit.lean) covers eight library theorems and seven example
theorems. No report included `sorryAx` or an unexpected axiom. Names below
omit the `Lean4Games.` prefix.

| Axioms | Library theorems | Example theorems in `Examples` |
|---|---|---|
| None | `StrategicGame.Survives.mono`, `bestReply_survives_succ`, `deviate_bestReply_survives`, `isNash_iff_no_improvement` | `exit_left_nash`, `row_after_one`, `no_exit_left_improvement` |
| `Quot.sound` | — | `improvement_cycle` |
| `propext`, `Classical.choice`, `Quot.sound` | `IsNashEquilibrium.survives`, `nash_eq_of_dominanceSolvable`, `existsUnique_nash_of_bestReplies`, `existsUnique_nash_of_dominanceSolvable` | `unique_nash`, `column_after_two`, `solvable` |

The [Phase 1 results](https://github.com/hassanmunif/Lean4Games/blob/9fcd7b4cabf1bf25e535f3857ccd756e6ff4b6c6/README.md#verification-results)
record the earlier pilot comparison and downstream build before the game
definitions moved into Lean4Games.

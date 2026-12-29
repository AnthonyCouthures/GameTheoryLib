module

public import GameTheoryLib.Dynamic.LQ.Nash.CoupledRiccati
public import GameTheoryLib.Dynamic.LQ.Nash.Defs
public import GameTheoryLib.Dynamic.LQ.Nash.Existence
public import GameTheoryLib.Dynamic.LQ.Nash.Verification

/-!
# Non-zero-sum linear-quadratic feedback Nash games

Two-player finite-horizon linear-quadratic games with separate costs, coupled
Riccati equations, stage Nash uniqueness, and feedback Nash verification after
every history. For positive semidefinite costs, existence holds for scalar states,
for equal costs, and for large effort weights.
-/

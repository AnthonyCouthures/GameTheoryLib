module

public import GameTheoryLib.Dynamic.LQ.Nash.CoupledRiccati
public import GameTheoryLib.Dynamic.LQ.Nash.Defs
public import GameTheoryLib.Dynamic.LQ.Nash.Existence
public import GameTheoryLib.Dynamic.LQ.Nash.Verification

/-!
# Non-zero-sum linear-quadratic feedback Nash games

Two-player finite-horizon linear-quadratic games with separate costs, coupled
Riccati equations, stage Nash uniqueness, and feedback Nash verification after
every history. Under `HasConvexCosts`, a feedback Nash equilibrium exists when
the state is scalar, when the players have identical costs, or when all effort
weights are multiplied by a sufficiently large common factor.
-/

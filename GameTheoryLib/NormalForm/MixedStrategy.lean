module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

/-!
# Mixed strategies

A mixed strategy is a finitely supported real probability distribution over
actions, represented by Mathlib's `Convexity.StdSimplex ℝ`. Keeping this
definition in `NormalForm` makes it reusable across zero-sum, non-zero-sum,
stochastic, and repeated games.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity

/-- A mixed strategy is a finitely supported probability distribution on actions.
The pure action `a` is represented by `StdSimplex.single a`. -/
abbrev MixedStrategy (A : Type*) := StdSimplex ℝ A

end

end GameTheoryLib

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Statistical experiments and decision rules

An experiment assigns a finitely supported signal law to each state.
The same type represents a randomized decision rule from signals to actions.
Statewise risks and their prior averages are real. Only the extrema use
extended reals, allowing arbitrary alphabets and unbounded losses.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

/-- A channel from states to signals. Each row has finite support.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §28.1. -/
abbrev Experiment (Θ Y : Type*) := Θ → StdSimplex ℝ Y

namespace Experiment

variable {Θ Y Z A : Type*}

/-- Observe the output of a function without additional noise. -/
noncomputable def deterministic (f : Θ → Y) : Experiment Θ Y := fun θ => .single (f θ)

/-- Run `P` first, then sample the output of `K` given only the signal of `P`. -/
noncomputable def postprocess (P : Experiment Θ Y) (K : Experiment Y Z) : Experiment Θ Z :=
  fun θ => (P θ).iConvexComb K

/-- The probability of an output is the average of its conditional probabilities. -/
theorem weights_postprocess (P : Experiment Θ Y) (K : Experiment Y Z) (θ : Θ) (z : Z) :
    (P.postprocess K θ).weights z = (P θ).iConvexComb fun y => (K y).weights z :=
  weights_iConvexComb_apply (P θ) K z

/-- A garbling of `P` can be simulated from its signal by a single channel
independent of the state.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §33.7. -/
def IsGarblingOf (Q : Experiment Θ Z) (P : Experiment Θ Y) : Prop :=
  ∃ K : Experiment Y Z, P.postprocess K = Q

variable (P : Experiment Θ Y) (loss : Θ → A → ℝ)

/-- Expected loss at each state under a randomized decision rule `δ`.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §28.1. -/
noncomputable def risk (δ : Experiment Y A) (θ : Θ) : ℝ :=
  (P.postprocess δ θ).iConvexComb (loss θ)

/-- The risk vectors attainable by varying the randomized decision rule. -/
noncomputable def riskSet : Set (Θ → ℝ) := Set.range (P.risk loss)

/-- Average the risk of a fixed rule with respect to the prior. -/
noncomputable def avgRisk (π : StdSimplex ℝ Θ) (δ : Experiment Y A) : ℝ :=
  π.iConvexComb (P.risk loss δ)

/-- Infimum of the prior average over all randomized decision rules.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §28.3.1. -/
noncomputable def bayesRisk (π : StdSimplex ℝ Θ) : EReal :=
  ⨅ δ, (P.avgRisk loss π δ : EReal)

/-- Infimum of the worst statewise risk over all randomized decision rules.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §28.3.2. -/
noncomputable def minimaxRisk : EReal :=
  ⨅ δ, ⨆ θ, (P.risk loss δ θ : EReal)

end Experiment

end

end GameTheoryLib

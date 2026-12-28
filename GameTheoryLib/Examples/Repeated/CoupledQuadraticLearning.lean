module

public import GameTheoryLib.Examples.NormalForm.CoupledQuadratic
public import GameTheoryLib.Repeated.Learning.Convergence

import GameTheoryLib.MathlibExtras.PiL2
import GameTheoryLib.MathlibExtras.StepSizes
import Mathlib.Tactic.Positivity

/-!
# Learning in the coupled quadratic game

The payoff gradients are strongly monotone, so dual averaging converges to the unique
equilibrium for every strongly convex regularizer and explicit step sizes.
-/

namespace GameTheoryLib.Examples.CoupledQuadratic

@[expose] public section

open Filter MathlibExtras Set Topology

/-- From any initial score, dual averaging with steps `1 / (n + 1) ^ p` and `1 / 2 < p ≤ 1`
converges to the equilibrium `(1, 1/2)` of the coupled quadratic game. -/
theorem tendsto_dualAveraging {p : ℝ} (hp₀ : 1 / 2 < p) (hp₁ : p ≤ 1)
    {h : EuclideanSpace ℝ Bool → ℝ}
    {Q : EuclideanSpace ℝ Bool → EuclideanSpace ℝ Bool} {m : ℝ}
    {Y : ℕ → EuclideanSpace ℝ Bool}
    (hY : IsDualAveraging field Q (fun n => 1 / ((n : ℝ) + 1) ^ p) Y)
    (hQ : IsMirrorMap game.feasible h Q)
    (hh : StrongConvexOn game.feasible m h) (hm : 0 < m) :
    Tendsto (fun n => Q (Y n)) atTop
      (𝓝 (game.profileEquiv solution)) := by
  have hK : IsCompact game.feasible := by
    have : game.feasible =
        (PiLp.homeomorph 2 fun _ : Bool => ℝ) ⁻¹' univ.pi fun _ => Icc 0 1 := by
      ext x
      exact ⟨fun hx i _ => hx i, fun hx i => hx i (mem_univ i)⟩
    rw [this]
    exact (Homeomorph.isCompact_preimage _).mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  exact hY.tendsto_of_solvesVI hQ hh hm hK lipschitz.continuous.continuousOn
    (stronglyMonotone.strict two_pos) solution_solvesVI
    (fun n => by positivity)
    (not_summable_one_div_add_one_rpow hp₁) (summable_one_div_add_one_rpow_sq hp₀)

end

end GameTheoryLib.Examples.CoupledQuadratic

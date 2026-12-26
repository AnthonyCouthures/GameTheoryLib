module

public import GameTheoryLib.NormalForm.Potential.Mixed

import Mathlib.Tactic.NormNum

/-!
# A coordination game in mixed strategies

Two players each gain one if they choose the same action. The common payoff is an exact
potential, and its expected value is a potential of the mixed extension. The uniform
profile is a mixed equilibrium with potential `1 / 2`, below the maximum `1` reached by
coordinating. Equilibria of a potential game therefore need not maximize the potential.
-/

namespace GameTheoryLib.Examples.Coordination

@[expose] public section

open Convexity MathlibExtras StrategicGame

/-- Both players receive one if their actions agree and zero otherwise. -/
abbrev game : StrategicGame Bool ℝ where
  strategy _ := Bool
  payoff σ _ := if σ false = σ true then 1 else 0

/-- The common payoff. -/
def potential (σ : game.Profile) : ℝ := if σ false = σ true then 1 else 0

/-- The common payoff is an exact potential. -/
theorem isExactPotential : game.IsExactPotential potential :=
  fun _ _ _ => rfl

/-- An action pays the probability that the opponent chooses it too. -/
theorem expectedPayoff_update (μ : game.mixedExtension.Profile) (i : Bool)
    (p : MixedStrategy Bool) : game.expectedPayoff (Function.update μ i p) i =
      p.iConvexComb fun a => (μ !i).weights a := by
  refine (game.expectedPayoff_update μ i p).trans (iConvexComb_congr fun a _ => ?_)
  have h := iConvexComb_independentProduct_mul μ (!i)
    (fun b => (StdSimplex.single (R := ℝ) b).weights a) (fun _ => 1) fun _ _ => rfl
  simp only [mul_one, iConvexComb_const, iConvexComb_weights_single] at h
  rw [← game.iConvexComb_independentProduct_deviate, ← h]
  refine iConvexComb_congr fun σ _ => ?_
  cases i <;> simp [deviate, Finsupp.single_apply, eq_comm] <;> rfl

variable {μ : game.mixedExtension.Profile} (hμ : ∀ i a, (μ i).weights a = 1 / 2)

include hμ

/-- Against a uniform opponent every mixed strategy pays one half. -/
theorem expectedPayoff_update_of_uniform (i : Bool) (p : MixedStrategy Bool) :
    game.expectedPayoff (Function.update μ i p) i = 1 / 2 := by
  rw [expectedPayoff_update]
  simp only [hμ, iConvexComb_const]

/-- The uniform profile is a mixed Nash equilibrium. -/
theorem isNashEquilibrium_of_uniform : game.mixedExtension.IsNashEquilibrium μ := by
  intro i p
  refine (expectedPayoff_update_of_uniform hμ i p).trans_le ?_
  have := expectedPayoff_update_of_uniform hμ i (μ i)
  rw [Function.update_eq_self] at this
  exact this.ge

/-- The uniform equilibrium does not maximize the expected potential. -/
theorem expectedValue_lt_of_uniform (a : Bool) :
    game.expectedValue potential μ <
      game.expectedValue potential (fun _ => .single a : game.mixedExtension.Profile) := by
  have h₁ : game.expectedValue potential μ = 1 / 2 := by
    have := expectedPayoff_update_of_uniform hμ true (μ true)
    rwa [Function.update_eq_self, expectedPayoff_eq_expectedValue] at this
  have h₂ : game.expectedValue potential (fun _ => .single a : game.mixedExtension.Profile) =
      1 := by
    have := expectedPayoff_update (fun _ => .single a) true (.single a)
    rw [Function.update_eq_self_iff.mpr rfl, expectedPayoff_eq_expectedValue,
      iConvexComb_single] at this
    refine Eq.trans this ?_
    simp
  rw [h₁, h₂]
  norm_num

end

end GameTheoryLib.Examples.Coordination

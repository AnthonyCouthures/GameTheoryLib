module

public import GameTheoryLib.NormalForm.Smoothness
public import GameTheoryLib.Repeated.NoRegret.CoarseCorrelated

import Mathlib.Tactic.Linarith

/-!
# The price of anarchy of no-regret play

In repeated play of a smooth game, the total expected objective satisfies the price of
anarchy bound up to the sum of the players' external regrets. The proof applies the bound
of `NormalForm/Smoothness.lean` in each round. Costs are negative payoffs.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Finset MathlibExtras NoRegret

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ} {C : G.Profile → ℝ}
  {lam mu : ℝ} {τ : G.Profile}

/-- In repeated play with independent draws in each round, the total expected objective
satisfies the price of anarchy bound up to the sum of the players' external regrets.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), Theorem 3.3
and Remark 3.4, with an explicit error. The remark allows any law in each round, and here the
draws of the players are independent. -/
theorem IsSmoothAt.mul_sum_iConvexComb_le [∀ i, Finite (G.strategy i)]
    (h : G.IsSmoothAt C lam mu τ) (hC : ∀ σ, C σ ≤ G.socialCost σ)
    (p : ℕ → G.mixedExtension.Profile) (T : ℕ) :
    (1 - mu) * ∑ t ∈ range T, (independentProduct (p t)).iConvexComb C ≤
      T * (lam * C τ) +
        ∑ i, externalRegret (fun t => p t i) (fun t => G.deviationLoss (p t) i) T := by
  have hround (t : ℕ) := h.mul_iConvexComb_le hC (independentProduct (p t))
    (ε := fun i => (p t i).iConvexComb (G.deviationLoss (p t) i) - G.deviationLoss (p t) i (τ i))
    fun i => by
      rw [iConvexComb_deviationLoss, deviationLoss, iConvexComb_independentProduct (p t) fun σ =>
        G.payoff σ i, expectedPayoff]
      linarith
  rw [mul_sum]
  refine (sum_le_sum fun t _ => hround t).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_comm]
  refine add_le_add_right (sum_le_sum fun i _ => ?_) _
  rw [sum_sub_distrib]
  exact (externalRegret_le_iff _ _).mp le_rfl (τ i)

end

end GameTheoryLib.StrategicGame

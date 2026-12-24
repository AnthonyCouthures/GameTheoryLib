module

public import GameTheoryLib.NormalForm.Potential.AffineCongestion
public import GameTheoryLib.NormalForm.Potential.Approximate
public import GameTheoryLib.Repeated.NoRegret.CoarseCorrelated

import Mathlib.Tactic.Linarith

/-!
# The price of anarchy beyond pure equilibria

The bound for pure Nash equilibria of a smooth game extends to mixed equilibria, to
approximate coarse correlated equilibria, and to repeated play. In repeated play the
error is the sum of the players' external regrets. Costs are negative payoffs.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity Finset NoRegret

namespace StrategicGame

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ} {C : G.Profile → ℝ}
  {lam mu : ℝ} {τ : G.Profile}

/-- The price of anarchy bound for an `ε`-coarse correlated equilibrium. The error is `ε`
for each player.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), Theorem 3.2,
with an additive error. -/
theorem IsSmoothAt.mul_iConvexComb_le_of_isApproxCCE (h : G.IsSmoothAt C lam mu τ)
    (hC : ∀ σ, C σ ≤ G.socialCost σ) {ν : StdSimplex ℝ G.Profile} {ε : ℝ}
    (hν : G.IsApproxCCE ν ε) :
    (1 - mu) * ν.iConvexComb C ≤ lam * C τ + Fintype.card N * ε := by
  simpa using h.mul_iConvexComb_le hC ν fun i => hν i (τ i)

/-- Independent mixed strategies form an `ε`-coarse correlated equilibrium if and only if
they form an `ε`-equilibrium of the mixed extension.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §3.1. -/
theorem isApproxCCE_independentProduct_iff (G : StrategicGame N ℝ)
    (p : G.mixedExtension.Profile) (ε : ℝ) :
    G.IsApproxCCE (independentProduct p) ε ↔ G.mixedExtension.IsApproxNashEquilibrium ε p := by
  refine forall_congr' fun i => ?_
  have hdev (a : G.strategy i) :
      ((independentProduct p).iConvexComb fun s => G.payoff (deviate s i a) i) =
        G.expectedPayoff (Function.update p i (.single a)) i :=
    neg_inj.mp (G.deviationLoss_eq p i a)
  simp only [hdev, iConvexComb_independentProduct]
  constructor
  · intro h q
    change G.expectedPayoff (Function.update p i q) i ≤ G.expectedPayoff p i + ε
    rw [expectedPayoff_update, ← iConvexComb_const q (G.expectedPayoff p i)]
    exact iConvexComb_le_add q fun a _ => h a
  · exact fun h a => h (.single a)

/-- The price of anarchy bound for the expected objective in a mixed Nash equilibrium.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §3.1 and
Theorem 3.2. -/
theorem IsSmoothAt.mul_iConvexComb_le_of_isNashEquilibrium (h : G.IsSmoothAt C lam mu τ)
    (hC : ∀ σ, C σ ≤ G.socialCost σ) {p : G.mixedExtension.Profile}
    (hp : G.mixedExtension.IsNashEquilibrium p) :
    (1 - mu) * (independentProduct p).iConvexComb C ≤ lam * C τ := by
  simpa using h.mul_iConvexComb_le_of_isApproxCCE hC
    ((G.isApproxCCE_independentProduct_iff p 0).mpr (isApproxNashEquilibrium_zero_iff.mpr hp))

/-- In repeated play with independent draws in each round, the total expected objective
satisfies the price of anarchy bound up to the sum of the players' external regrets.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), Theorem 3.3
and Remark 3.4, with an explicit error. -/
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

end StrategicGame

/-- With nonnegative affine costs, the expected social cost of an `ε`-coarse correlated
equilibrium is at most `5/2` times the cost of any profile, plus `3/2 * ε` for each player.

Reference: Christodoulou & Koutsoupias, *On the Price of Anarchy and Stability of Correlated
Equilibria of Linear Congestion Games* (2005), Theorem 4; Roughgarden, *Intrinsic Robustness
of the Price of Anarchy* (2015), Example 2.5 and Theorem 3.2. -/
theorem CongestionGame.HasAffineCosts.iConvexComb_socialCost_le {N R : Type*} [Fintype N]
    [DecidableEq N] [DecidableEq R] {G : CongestionGame N R ℝ} (hG : G.HasAffineCosts)
    {ν : StdSimplex ℝ G.toStrategicGame.Profile} {ε : ℝ} (hν : G.toStrategicGame.IsApproxCCE ν ε)
    (τ : ∀ i, G.strategy i) :
    ν.iConvexComb G.socialCost ≤ 5 / 2 * G.socialCost τ + 3 / 2 * (Fintype.card N * ε) := by
  have h := (hG.isSmooth τ).mul_iConvexComb_le_of_isApproxCCE
    (fun σ => (G.socialCost_toStrategicGame σ).ge) hν
  linarith

end

end GameTheoryLib

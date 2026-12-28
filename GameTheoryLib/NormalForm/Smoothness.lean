module

public import GameTheoryLib.NormalForm.Correlated

import Mathlib.Tactic.Linarith

/-!
# Smooth games and the price of anarchy

A strategic game maximizes payoffs, so the cost of a player is minus their payoff. In a
smooth game, the total cost of moving each player alone towards a profile `τ` is
bounded by the objective at `τ` and at the current profile. An equilibrium is then not
much worse than `τ`. The argument uses only one fixed deviation per player, so the same
bound holds on average for any law under which these deviations do not pay. This covers
mixed equilibria and coarse correlated equilibria.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Finset MathlibExtras

variable {N U : Type*} [Fintype N]

/-- The sum of the players' costs, where a cost is a negative payoff.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §2.1. -/
@[expose]
def socialCost [AddCommGroup U] (G : StrategicGame N U) (σ : G.Profile) : U :=
  ∑ i, -G.payoff σ i

variable [DecidableEq N]

/-- Let each player in turn move alone from `σ` to their action in `τ`. The movers' costs
add up to at most `lam * C τ + mu * C σ`, for every `σ`.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015),
Definition 2.1 and Remark 2.3. -/
@[expose]
def IsSmoothAt [Ring U] [LE U] (G : StrategicGame N U) (C : G.Profile → U) (lam mu : U)
    (τ : G.Profile) : Prop :=
  ∀ σ : G.Profile, ∑ i, -G.payoff (deviate σ i (τ i)) i ≤ lam * C τ + mu * C σ

/-- A game is `(lam, mu)`-smooth for the objective `C` if it is so at every profile.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015),
Definition 2.1. -/
@[expose]
def IsSmooth [Ring U] [LE U] (G : StrategicGame N U) (C : G.Profile → U) (lam mu : U) : Prop :=
  ∀ τ, G.IsSmoothAt C lam mu τ

/-- At a pure Nash equilibrium, the social cost is at most the total cost of any choice of
unilateral deviations. -/
theorem IsNashEquilibrium.socialCost_le [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
    {G : StrategicGame N U} {σ : G.Profile} (hσ : G.IsNashEquilibrium σ) (τ : G.Profile) :
    G.socialCost σ ≤ ∑ i, -G.payoff (deviate σ i (τ i)) i :=
  sum_le_sum fun i _ => neg_le_neg (hσ i (τ i))

/-- The price of anarchy bound without division. No sign conditions are needed.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §2.1,
inequalities (3)–(5). -/
theorem IsSmoothAt.mul_le_of_isNashEquilibrium [Ring U] [PartialOrder U] [IsOrderedAddMonoid U]
    {G : StrategicGame N U} {C : G.Profile → U} {lam mu : U} {σ τ : G.Profile}
    (h : G.IsSmoothAt C lam mu τ) (hC : C σ ≤ G.socialCost σ) (hσ : G.IsNashEquilibrium σ) :
    (1 - mu) * C σ ≤ lam * C τ := by
  rw [sub_mul, one_mul, sub_le_iff_le_add]
  exact hC.trans ((hσ.socialCost_le τ).trans (h σ))

/-- In a `(lam, mu)`-smooth game with `mu < 1`, a pure Nash equilibrium costs at most
`lam / (1 - mu)` times any other profile.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §2.1. -/
theorem IsSmoothAt.le_of_isNashEquilibrium [Field U] [LinearOrder U] [IsStrictOrderedRing U]
    {G : StrategicGame N U} {C : G.Profile → U} {lam mu : U} {σ τ : G.Profile}
    (h : G.IsSmoothAt C lam mu τ) (hmu : mu < 1) (hC : C σ ≤ G.socialCost σ)
    (hσ : G.IsNashEquilibrium σ) : C σ ≤ lam / (1 - mu) * C τ := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hmu)]
  exact h.mul_le_of_isNashEquilibrium hC hσ

/-- If player `i` gains at most `ε i` on average by always playing `τ i`, the expected
objective satisfies the price of anarchy bound up to the sum of these errors. The
players' actions can be correlated.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015),
proof of Theorem 3.2, with an error term for each player. -/
theorem IsSmoothAt.mul_iConvexComb_le {G : StrategicGame N ℝ} {C : G.Profile → ℝ} {lam mu : ℝ}
    {τ : G.Profile} (h : G.IsSmoothAt C lam mu τ) (hC : ∀ σ, C σ ≤ G.socialCost σ)
    (ν : StdSimplex ℝ G.Profile) {ε : N → ℝ}
    (hν : ∀ i, (ν.iConvexComb fun σ => G.payoff (deviate σ i (τ i)) i) ≤
      (ν.iConvexComb fun σ => G.payoff σ i) + ε i) :
    (1 - mu) * ν.iConvexComb C ≤ lam * C τ + ∑ i, ε i := by
  have hgain : (ν.iConvexComb fun σ =>
      ∑ i, (G.payoff (deviate σ i (τ i)) i - G.payoff σ i)) ≤ ∑ i, ε i := by
    calc
      _ = ∑ i, ((ν.iConvexComb fun σ => G.payoff (deviate σ i (τ i)) i) -
          ν.iConvexComb fun σ => G.payoff σ i) := by
        simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, mul_sum, ← sum_sub_distrib,
          ← mul_sub]
        exact sum_comm
      _ ≤ _ := sum_le_sum fun i _ => sub_le_iff_le_add'.mpr (hν i)
  rw [← iConvexComb_const_mul, add_comm]
  refine (iConvexComb_le_add ν (g := fun σ =>
    ∑ i, (G.payoff (deviate σ i (τ i)) i - G.payoff σ i)) fun σ _ => ?_).trans
      (add_le_add_left hgain _)
  have hs := h σ
  have hc := hC σ
  simp only [socialCost, sum_neg_distrib] at hs hc
  rw [sum_sub_distrib]
  linarith

variable {G : StrategicGame N ℝ} {C : G.Profile → ℝ} {lam mu : ℝ} {τ : G.Profile}

/-- The price of anarchy bound for an `ε`-coarse correlated equilibrium. The error is `ε`
for each player.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), Theorem 3.2,
which takes the best bound over all pairs `(lam, mu)`. Here the bound is for one pair and has an
additive error. Theorem 4.1 there has a multiplicative one. -/
theorem IsSmoothAt.mul_iConvexComb_le_of_isApproxCCE (h : G.IsSmoothAt C lam mu τ)
    (hC : ∀ σ, C σ ≤ G.socialCost σ) {ν : StdSimplex ℝ G.Profile} {ε : ℝ}
    (hν : G.IsApproxCCE ν ε) :
    (1 - mu) * ν.iConvexComb C ≤ lam * C τ + Fintype.card N * ε := by
  simpa using h.mul_iConvexComb_le hC ν fun i => hν i (τ i)

/-- The price of anarchy bound for the expected objective in a mixed Nash equilibrium.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §3.1 and
Theorem 3.2. -/
theorem IsSmoothAt.mul_iConvexComb_le_of_isNashEquilibrium (h : G.IsSmoothAt C lam mu τ)
    (hC : ∀ σ, C σ ≤ G.socialCost σ) {p : G.mixedExtension.Profile}
    (hp : G.mixedExtension.IsNashEquilibrium p) :
    (1 - mu) * (independentProduct p).iConvexComb C ≤ lam * C τ := by
  simpa using h.mul_iConvexComb_le_of_isApproxCCE hC
    ((G.isApproxCCE_independentProduct_iff p 0).mpr (isApproxNashEquilibrium_zero_iff.mpr hp))

end

end GameTheoryLib.StrategicGame

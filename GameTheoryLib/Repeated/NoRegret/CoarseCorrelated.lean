module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.Repeated.NoRegret.Defs

import Mathlib.Tactic.Linarith

/-!
# External regret and coarse correlated equilibrium

A strategic game maximizes payoff, so the learner incurs the negative
payoff. Players randomize independently within a round. Averaging the
resulting joint laws retains correlations across players due to time.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

open Convexity Finset NoRegret

variable {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ)

/-- No player gains more than `ε` in expectation by committing to a single
action before seeing the profile. At zero this is the Hannan set condition.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.4. -/
def IsApproxCCE (μ : MixedStrategy G.Profile) (ε : ℝ) : Prop :=
  ∀ i (a : G.strategy i),
    (μ.iConvexComb fun s => G.payoff (deviate s i a) i) ≤
      (μ.iConvexComb fun s => G.payoff s i) + ε

variable [Fintype N]

/-- The full-information loss vector for player `i` against the opponent
mixtures in `p`. The player's own draw is overwritten by the candidate action. -/
noncomputable def deviationLoss (p : G.mixedExtension.Profile) (i : N) (a : G.strategy i) : ℝ :=
  -((independentProduct p).iConvexComb fun s => G.payoff (deviate s i a) i)

/-- Averaging deviation losses against the current strategy recovers the
negative mixed-extension payoff. The independence assumption enters here. -/
theorem iConvexComb_deviationLoss (p : G.mixedExtension.Profile) (i : N) :
    (p i).iConvexComb (G.deviationLoss p i) = -G.expectedPayoff p i := by
  have h := iConvexComb_independentProduct_resample p i (fun s => G.payoff s i)
  rw [iConvexComb_independentProduct p (fun s => G.payoff s i)] at h
  simp only [deviationLoss, expectedPayoff, deviate, iConvexComb_eq_sum, Finsupp.sum,
    smul_neg, Finset.sum_neg_distrib] at h ⊢
  exact congrArg Neg.neg h

variable [∀ i, Finite (G.strategy i)] {T : ℕ}

/-- The empirical joint law satisfies exactly the fixed-deviation inequalities
encoded by the players' average external regrets.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.4. -/
theorem isApproxCCE_empirical_iff (hT : 0 < T) (p : ℕ → G.mixedExtension.Profile) (ε : ℝ) :
    G.IsApproxCCE (empirical hT fun t => independentProduct (p t)) ε ↔
      ∀ i, externalRegret (fun t => p t i) (fun t => G.deviationLoss (p t) i) T / T ≤ ε := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  refine forall_congr' fun i => ?_
  rw [div_le_iff₀ ht, externalRegret_le_iff]
  refine forall_congr' fun a => ?_
  rw [iConvexComb_empirical, iConvexComb_empirical, div_le_iff₀ ht, add_mul,
    div_mul_cancel₀ _ ht.ne']
  simp_rw [G.iConvexComb_deviationLoss, deviationLoss, sum_neg_distrib,
    iConvexComb_independentProduct, expectedPayoff]
  constructor <;> intro h <;> linarith only [h]

/-- With player-specific bounds the largest average regret bound suffices
for the whole joint distribution.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §7.4. -/
theorem isApproxCCE_of_externalRegret_le [Nonempty N] (hT : 0 < T)
    (p : ℕ → G.mixedExtension.Profile) (ε : N → ℝ)
    (h : ∀ i, externalRegret (fun t => p t i) (fun t => G.deviationLoss (p t) i) T / T ≤ ε i) :
    G.IsApproxCCE (empirical hT fun t => independentProduct (p t)) (⨆ i, ε i) :=
  (G.isApproxCCE_empirical_iff hT p _).mpr fun i =>
    (h i).trans (le_ciSup (Set.finite_range ε).bddAbove i)

end

end GameTheoryLib.StrategicGame

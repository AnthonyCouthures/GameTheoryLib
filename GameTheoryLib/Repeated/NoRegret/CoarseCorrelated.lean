module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.NormalForm.ApproximateImprovement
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

/-- The loss of an action is the negative expected payoff of switching to it while the
other players keep their mixed strategies. -/
theorem deviationLoss_eq (p : G.mixedExtension.Profile) (i : N) (a : G.strategy i) :
    G.deviationLoss p i a = -G.expectedPayoff (Function.update p i (.single a)) i := by
  classical
  have hone : ∑ b ∈ (p i).weights.support, (p i).weights b = 1 := (p i).total
  have hsupp (y : G.Profile) :
      y ∈ Fintype.piFinset (fun j => (Function.update p i (.single a) j).weights.support) ↔
        y i = a ∧ ∀ j ≠ i, y j ∈ (p j).weights.support := by
    rw [Fintype.mem_piFinset]
    refine ⟨fun h => ⟨?_, fun j hj => ?_⟩, fun h j => ?_⟩
    · simpa using h i
    · simpa [Function.update_of_ne hj] using h j
    · by_cases hj : j = i
      · subst hj
        simp [h.1]
      · simpa [Function.update_of_ne hj] using h.2 j hj
  have hexp : G.expectedPayoff (Function.update p i (.single a)) i =
      ∑ z ∈ (p i).weights.support ×ˢ
          Fintype.piFinset (fun j => (Function.update p i (.single a) j).weights.support),
        (p i).weights z.1 *
          ((∏ j, (Function.update p i (.single a) j).weights (z.2 j)) * G.payoff z.2 i) := by
    simp only [sum_product, ← mul_sum, ← sum_mul, hone, one_mul, expectedPayoff]
  rw [deviationLoss, neg_inj, iConvexComb_independentProduct, hexp]
  refine sum_nbij' (fun x => (x i, Function.update x i a)) (fun z => Function.update z.2 i z.1)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    refine mem_product.mpr ⟨hx i, (hsupp _).mpr ⟨by simp, fun j hj => ?_⟩⟩
    simpa [Function.update_of_ne hj] using hx j
  · intro x hx
    obtain ⟨hb, hy⟩ := mem_product.mp hx
    refine Fintype.mem_piFinset.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using hb
    · simpa [Function.update_of_ne hj] using ((hsupp _).mp hy).2 j hj
  · intro x _
    simp
  · rintro ⟨b, y⟩ hx
    have hy := ((hsupp _).mp (mem_product.mp hx).2).1
    simp [← hy]
  · intro x _
    have hrest : ∏ j, (Function.update p i (.single a) j).weights (Function.update x i a j) =
        ∏ j ∈ univ.erase i, (p j).weights (x j) := by
      rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, Function.update_self]
      simp only [StdSimplex.weights_single, Finsupp.single_eq_same, one_mul]
      exact prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
    dsimp only
    rw [hrest, ← mul_prod_erase _ _ (mem_univ i), mul_assoc]

/-- Independent mixed strategies form an `ε`-coarse correlated equilibrium if and only if
they form an `ε`-equilibrium of the mixed extension.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), §3.1. -/
theorem isApproxCCE_independentProduct_iff (p : G.mixedExtension.Profile) (ε : ℝ) :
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

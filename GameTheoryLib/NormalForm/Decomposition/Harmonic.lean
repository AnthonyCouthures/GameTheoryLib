module

public import GameTheoryLib.NormalForm.Decomposition.Subspaces
public import GameTheoryLib.NormalForm.MixedStrategy

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Equilibrium invariance and uniform mixed Nash in harmonic games

Games with the same unilateral payoff-difference flow share the exact same pure
and mixed Nash equilibria. In particular, subtracting the non-strategic
projection preserves equilibrium, and every finite harmonic game admits the
uniform mixed profile (`StdSimplex.barycenter`) as a mixed Nash equilibrium.
-/

namespace GameTheoryLib.PayoffSpace

@[expose] public section

open Convexity

variable {N : Type*} (A : N → Type*)

/-! ### Equilibrium invariance and uniform mixed Nash in harmonic games -/

section Equilibrium

variable [DecidableEq N]

private theorem isBestResponse_iff_of_payoffDiff_eq {u v : PayoffSpace A ℝ}
    (h : payoffDiff A u = payoffDiff A v) (σ : ∀ i, A i) (i : N) (a : A i) :
    (StrategicGame.ofPayoff A u).IsBestResponse σ i a ↔
      (StrategicGame.ofPayoff A v).IsBestResponse σ i a := by
  refine forall_congr' fun b => ?_
  have hdiff := congrArg (fun X : FlowSpace A => X (Function.update σ i a) i b) h
  simp only [payoffDiff_apply, Function.update_idem] at hdiff
  change u (Function.update σ i b) i ≤ u (Function.update σ i a) i ↔
    v (Function.update σ i b) i ≤ v (Function.update σ i a) i
  constructor <;> intro hle <;> linarith

/-- Games with the same unilateral payoff-difference flow share the same pure
Nash equilibria. -/
theorem isNashEquilibrium_iff_of_payoffDiff_eq {u v : PayoffSpace A ℝ}
    (h : payoffDiff A u = payoffDiff A v) (σ : ∀ i, A i) :
    (StrategicGame.ofPayoff A u).IsNashEquilibrium σ ↔
      (StrategicGame.ofPayoff A v).IsNashEquilibrium σ := by
  simp only [StrategicGame.isNashEquilibrium_iff_isBestResponse]
  exact forall_congr' fun i => isBestResponse_iff_of_payoffDiff_eq A h σ i (σ i)

variable [Fintype N]

private theorem expectedPayoff_ofPayoff_add (u v : PayoffSpace A ℝ)
    (μ : ∀ j, MixedStrategy (A j)) (i : N) :
    (StrategicGame.ofPayoff A (u + v)).expectedPayoff μ i =
      (StrategicGame.ofPayoff A u).expectedPayoff μ i +
        (StrategicGame.ofPayoff A v).expectedPayoff μ i := by
  simp only [StrategicGame.expectedPayoff, PiLp.add_apply,
    mul_add, Finset.sum_add_distrib]

private theorem expectedPayoff_ofPayoff_sub (u v : PayoffSpace A ℝ)
    (μ : ∀ j, MixedStrategy (A j)) (i : N) :
    (StrategicGame.ofPayoff A (u - v)).expectedPayoff μ i =
      (StrategicGame.ofPayoff A u).expectedPayoff μ i -
        (StrategicGame.ofPayoff A v).expectedPayoff μ i := by
  simp only [StrategicGame.expectedPayoff, PiLp.sub_apply,
    mul_sub, Finset.sum_sub_distrib]

private theorem expectedPayoff_update_single_eq_of_mem_nonStrategic {n : PayoffSpace A ℝ}
    (hn : n ∈ nonStrategicSubspace A) (μ : ∀ j, MixedStrategy (A j)) (i : N) (a b : A i) :
    (StrategicGame.ofPayoff A n).expectedPayoff (Function.update μ i (.single a)) i =
      (StrategicGame.ofPayoff A n).expectedPayoff (Function.update μ i (.single b)) i := by
  rw [mem_nonStrategicSubspace_iff] at hn
  simp only [StrategicGame.expectedPayoff]
  refine Finset.sum_nbij (fun σ => Function.update σ i b) ?_ ?_ ?_ ?_
  · intro σ hσ
    rw [Fintype.mem_piFinset] at hσ ⊢
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · simpa [Function.update_of_ne hj] using hσ j
  · intro σ₁ hσ₁ σ₂ hσ₂ heq
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hσ₁ hσ₂
    funext j
    by_cases hj : j = i
    · subst hj
      have h1 := hσ₁ j
      have h2 := hσ₂ j
      simp only [Function.update_self] at h1 h2
      rw [(StdSimplex.support_weights_eq_singleton (w := .single a) (x := a)).mpr rfl,
        Finset.mem_singleton] at h1 h2
      exact h1.trans h2.symm
    · have h := congrFun heq j
      simpa [Function.update_of_ne hj] using h
  · intro σ' hσ'
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hσ'
    have hσ'i : σ' i = b := by
      have h := hσ' i
      simp only [Function.update_self] at h
      rw [(StdSimplex.support_weights_eq_singleton (w := .single b) (x := b)).mpr rfl,
        Finset.mem_singleton] at h
      exact h
    refine ⟨Function.update σ' i a, ?_, ?_⟩
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using hσ' j
    · simp [Function.update_idem, hσ'i]
  · intro σ hσ
    have hσi : σ i = a := by
      have h := (Fintype.mem_piFinset.mp hσ) i
      simp only [Function.update_self] at h
      rw [(StdSimplex.support_weights_eq_singleton (w := .single a) (x := a)).mpr rfl,
        Finset.mem_singleton] at h
      exact h
    have hprod :
        ∏ j, (Function.update μ i (.single a) j).weights (σ j) =
          ∏ j, (Function.update μ i (.single b) j).weights (Function.update σ i b j) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hσi]
      · simp [Function.update_of_ne hj]
    rw [hprod, hn σ i b]

private theorem isBestResponse_mixedExtension_iff_of_payoffDiff_eq {u v : PayoffSpace A ℝ}
    (h : payoffDiff A u = payoffDiff A v) (μ : ∀ j, MixedStrategy (A j)) (i : N)
    (p : MixedStrategy (A i)) :
    (StrategicGame.ofPayoff A u).mixedExtension.IsBestResponse μ i p ↔
      (StrategicGame.ofPayoff A v).mixedExtension.IsBestResponse μ i p := by
  have hker : u - v ∈ nonStrategicSubspace A := by
    change payoffDiff A (u - v) = 0
    rw [map_sub, h, sub_self]
  rw [StrategicGame.isBestResponse_mixedExtension_iff,
    StrategicGame.isBestResponse_mixedExtension_iff]
  refine forall_congr' fun a => imp_congr_right fun _ => forall_congr' fun b => ?_
  have hsub := expectedPayoff_update_single_eq_of_mem_nonStrategic A hker μ i b a
  rw [expectedPayoff_ofPayoff_sub, expectedPayoff_ofPayoff_sub] at hsub
  constructor <;> intro hle <;> linarith

/-- Games with the same unilateral payoff-difference flow share the same mixed
Nash equilibria (on arbitrary, possibly infinite action types). -/
theorem isNashEquilibrium_mixedExtension_iff_of_payoffDiff_eq {u v : PayoffSpace A ℝ}
    (h : payoffDiff A u = payoffDiff A v) (μ : ∀ j, MixedStrategy (A j)) :
    (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium μ ↔
      (StrategicGame.ofPayoff A v).mixedExtension.IsNashEquilibrium μ := by
  simp only [StrategicGame.isNashEquilibrium_iff_isBestResponse]
  exact forall_congr' fun i =>
    isBestResponse_mixedExtension_iff_of_payoffDiff_eq A h μ i (μ i)

variable [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- In a normalized harmonic game `u ∈ ℋ_norm`, every pure action yields expected
payoff `0` against the uniform opponent mixed profile.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5. -/
theorem expectedPayoff_uniform_update_single_eq_zero_of_mem_normalizedHarmonic
    {u : PayoffSpace A ℝ} (hu : u ∈ normalizedHarmonicSubspace A) (i : N) (a_i : A i) :
    let unif : ∀ j, MixedStrategy (A j) := fun _ => .barycenter
    (StrategicGame.ofPayoff A u).expectedPayoff
        (Function.update unif i (.single a_i)) i = 0 := by
  intro unif
  rw [StrategicGame.expectedPayoff_uniform_update_single]
  suffices hsum : ∑ a : ∀ j, A j, u (Function.update a i a_i) i = 0 by
    simp only [hsum, mul_zero]
  obtain ⟨hnorm, hzero⟩ := (mem_normalizedHarmonicSubspace_iff_sum_eq_zero A).mp hu
  rw [mem_orthogonal_nonStrategicSubspace_iff] at hnorm
  have hpoint (a : ∀ j, A j) :
      u (Function.update a i a_i) i =
        - ∑ j ∈ Finset.univ.erase i, u (Function.update a i a_i) j := by
    have h0 := hzero (Function.update a i a_i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
    linarith
  simp_rw [hpoint, Finset.sum_neg_distrib]
  rw [neg_eq_zero, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hcard : (Fintype.card (A j) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul :
      (Fintype.card (A j) : ℝ) * ∑ a : ∀ k, A k, u (Function.update a i a_i) j = 0 := by
    calc
      (Fintype.card (A j) : ℝ) * ∑ a : ∀ k, A k, u (Function.update a i a_i) j
        = ∑ a : ∀ k, A k, ∑ _b : A j, u (Function.update a i a_i) j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ a : ∀ k, A k, ∑ b : A j, u (Function.update (Function.update a j b) i a_i) j :=
          (sum_update_swap (A := A) j (fun a _ => u (Function.update a i a_i) j)).symm
      _ = ∑ a : ∀ k, A k, ∑ b : A j, u (Function.update (Function.update a i a_i) j b) j := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Function.update_comm hji]
      _ = 0 := by
          simp [hnorm]
  exact (mul_eq_zero.mp hmul).resolve_left hcard

/-- In any finite harmonic game `u ∈ ℋ`, every pure action of player `i` earns
the same expected payoff against the uniform opponent mixed profile.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5. -/
theorem expectedPayoff_uniform_update_single_eq_of_mem_harmonic
    {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) (i : N) (a b : A i) :
    let unif : ∀ j, MixedStrategy (A j) := fun _ => .barycenter
    (StrategicGame.ofPayoff A u).expectedPayoff (Function.update unif i (.single a)) i =
      (StrategicGame.ofPayoff A u).expectedPayoff (Function.update unif i (.single b)) i := by
  intro unif
  have hnorm_harm : u - nonStrategicProj A u ∈ normalizedHarmonicSubspace A :=
    ⟨sub_nonStrategicProj_mem_orthogonal A u, by
      change divergence A (payoffDiff A (u - nonStrategicProj A u)) = 0
      rw [payoffDiff_sub_nonStrategicProj]
      exact hu⟩
  have hdecomp : u = (u - nonStrategicProj A u) + nonStrategicProj A u :=
    (sub_add_cancel _ _).symm
  conv_lhs => rw [hdecomp]
  conv_rhs => rw [hdecomp]
  rw [expectedPayoff_ofPayoff_add, expectedPayoff_ofPayoff_add,
    expectedPayoff_uniform_update_single_eq_zero_of_mem_normalizedHarmonic A hnorm_harm i a,
    expectedPayoff_uniform_update_single_eq_zero_of_mem_normalizedHarmonic A hnorm_harm i b,
    zero_add, zero_add]
  exact expectedPayoff_update_single_eq_of_mem_nonStrategic A (nonStrategicProj_mem A u) _ i a b

/-- The uniform mixed strategy profile is a mixed Nash equilibrium of every
finite harmonic game.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5. -/
theorem isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic
    {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) :
    (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium
      (fun j => (StdSimplex.barycenter : MixedStrategy (A j))) :=
  StrategicGame.isNashEquilibrium_mixedExtension_of_const_pure fun i a b =>
    expectedPayoff_uniform_update_single_eq_of_mem_harmonic A hu i a b

end Equilibrium

end

end GameTheoryLib.PayoffSpace

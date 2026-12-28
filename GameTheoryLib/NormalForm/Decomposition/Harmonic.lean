module

public import GameTheoryLib.NormalForm.Decomposition.Subspaces
public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Topology.GDelta.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibrium invariance and uniform mixed Nash in harmonic games

Games with the same unilateral payoff-difference flow share the exact same pure
and mixed Nash equilibria. In particular, subtracting the non-strategic
projection preserves equilibrium, and every finite harmonic game admits the
uniform mixed profile (`StdSimplex.barycenter`) as a mixed Nash equilibrium.
-/

namespace GameTheoryLib.PayoffSpace

public section

open Convexity

variable {N : Type*} (A : N → Type*)

/-- Opponents' pure actions, indexed by all players other than `i`. -/
abbrev OpponentProfile (i : N) := ∀ j : {j // j ≠ i}, A j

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
  simp only [StrategicGame.expectedPayoff, add_apply,
    mul_add, Finset.sum_add_distrib]

private theorem expectedPayoff_ofPayoff_sub (u v : PayoffSpace A ℝ)
    (μ : ∀ j, MixedStrategy (A j)) (i : N) :
    (StrategicGame.ofPayoff A (u - v)).expectedPayoff μ i =
      (StrategicGame.ofPayoff A u).expectedPayoff μ i -
        (StrategicGame.ofPayoff A v).expectedPayoff μ i := by
  simp only [StrategicGame.expectedPayoff, sub_apply,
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
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (mul_eq_zero.mp ?_).resolve_left hcard
  have hpoint (a : ∀ j, A j) :
      (Fintype.card (A i) : ℝ) * u (Function.update a i a_i) i =
        - ∑ j ∈ Finset.univ.erase i, (Fintype.card (A j) : ℝ) * u (Function.update a i a_i) j := by
    have h0 := hzero (Function.update a i a_i)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [Finset.mul_sum]
  simp_rw [hpoint, Finset.sum_neg_distrib]
  rw [neg_eq_zero, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  calc
    ∑ a, (Fintype.card (A j) : ℝ) * u (Function.update a i a_i) j =
        ∑ a, ∑ _b : A j, u (Function.update a i a_i) j := by simp [nsmul_eq_mul]
    _ = ∑ a, ∑ b : A j, u (Function.update (Function.update a j b) i a_i) j :=
      (sum_update_swap (A := A) j (fun a _ => u (Function.update a i a_i) j)).symm
    _ = 0 := by simp_rw [Function.update_comm hji, hnorm, Finset.sum_const_zero]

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

section Indifference

variable [DecidableEq N] [Fintype N] [∀ i, Fintype (A i)]

omit [DecidableEq N] in
private theorem losses_zero {L : (i : N) → A i → ℝ}
    (h : ∀ i a, 0 ≤ L i a) (hs : ∑ i, ∑ a, L i a = 0) (i : N) (a : A i) : L i a = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => h i b)).mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Finset.sum_nonneg fun b _ => h j b)).mp
      hs i (Finset.mem_univ _)) a (Finset.mem_univ _)

/-- A pure equilibrium of a harmonic game is exactly a profile at which
all unilateral deviations preserve the deviator's payoff.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.1, Lemma 5.1. -/
theorem isNashEquilibrium_iff_of_mem_harmonic {u : PayoffSpace A ℝ}
    (hu : u ∈ harmonicSubspace A) (p : ∀ i, A i) :
    (StrategicGame.ofPayoff A u).IsNashEquilibrium p ↔
      ∀ i (a : A i), u p i = u (Function.update p i a) i := by
  refine ⟨fun h i a => sub_eq_zero.mp ?_, fun h i a => (h i a).ge⟩
  exact losses_zero A (L := fun j b => u p j - u (Function.update p j b) j)
    (fun j b => sub_nonneg.mpr (h j b))
    ((mem_harmonicSubspace_iff_sum_sub_eq_zero A).mp hu p) i a

open MathlibExtras in
/-- In a harmonic game even actions outside a mixed equilibrium's support
earn the equilibrium payoff. Average the total loss identity before using
nonnegativity, so that no conditional probability is needed.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.2, Corollary 5.2. -/
theorem isNashEquilibrium_mixedExtension_iff_of_mem_harmonic {u : PayoffSpace A ℝ}
    (hu : u ∈ harmonicSubspace A) (p : ∀ j, MixedStrategy (A j)) :
    let G := StrategicGame.ofPayoff A u
    G.mixedExtension.IsNashEquilibrium p ↔ ∀ i (a : A i),
      G.expectedPayoff p i = G.expectedPayoff (Function.update p i (.single a)) i := by
  intro G
  refine ⟨fun h i a => sub_eq_zero.mp ?_, fun h =>
    StrategicGame.isNashEquilibrium_mixedExtension_of_const_pure fun i a b =>
      (h i a).symm.trans (h i b)⟩
  have he (j : N) : G.expectedPayoff p j =
      (independentProduct p).iConvexComb (fun s => u s j) :=
    (iConvexComb_independentProduct p _).symm
  apply losses_zero A (L := fun j b =>
    G.expectedPayoff p j - G.expectedPayoff (Function.update p j (.single b)) j)
    (fun j b => sub_nonneg.mpr (h j (.single b))) _ i a
  simp only [← G.iConvexComb_independentProduct_deviate, he]
  simp only [← iConvexComb_sub]
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := (independentProduct p).weights.support)]
  refine Finset.sum_eq_zero fun s _ => ?_
  simp only [← Finset.mul_sum]
  exact mul_eq_zero_of_right _ ((mem_harmonicSubspace_iff_sum_sub_eq_zero A).mp hu s)

end Indifference

section Pure

variable [DecidableEq N] [Fintype N] [∀ i, Fintype (A i)]

/-- Harmonic games in which the profile `p` is a pure equilibrium, viewed
as a subspace of the harmonic games including nonstrategic payoffs.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.1, Proposition 5.1. -/
noncomputable def pureEquilibriumSubspace (p : ∀ i, A i) :
    Submodule ℝ (harmonicSubspace A) where
  carrier := {u | ∀ i (a : A i), u.val p i = u.val (Function.update p i a) i}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun hu hv i a => congrArg₂ (· + ·) (hu i a) (hv i a)
  smul_mem' := fun c _ hu i a => congrArg (c * ·) (hu i a)

/-- Membership is exactly the original pure Nash predicate. -/
theorem mem_pureEquilibriumSubspace_iff (p : ∀ i, A i) (u : harmonicSubspace A) :
    u ∈ pureEquilibriumSubspace A p ↔ (StrategicGame.ofPayoff A u.val).IsNashEquilibrium p :=
  (isNashEquilibrium_iff_of_mem_harmonic A u.property p).symm

/-- The exceptional set is a finite union of linear subspaces. -/
theorem pureEquilibria_eq_iUnion :
    {u : harmonicSubspace A | ∃ p, (StrategicGame.ofPayoff A u.val).IsNashEquilibrium p} =
      ⋃ p, (pureEquilibriumSubspace A p : Set (harmonicSubspace A)) := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, mem_pureEquilibriumSubspace_iff]

/-- At each profile a two-player checkerboard gives a harmonic game with a
nonzero unilateral difference. The weights work for unequal action counts.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.1, Proposition 5.1. -/
theorem pureEquilibriumSubspace_ne_top {i j : N} (hij : i ≠ j)
    [Nontrivial (A i)] [Nontrivial (A j)] (p : ∀ k, A k) :
    pureEquilibriumSubspace A p ≠ ⊤ := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (p i)
  obtain ⟨b, hb⟩ := exists_ne (p j)
  let f (x : A i) : ℝ := (if x = p i then 1 else 0) - (if x = a then 1 else 0)
  let g (y : A j) : ℝ := (if y = p j then 1 else 0) - (if y = b then 1 else 0)
  have hf : ∑ x, f x = 0 := by simp [f, Finset.sum_sub_distrib]
  have hg : ∑ y, g y = 0 := by simp [g, Finset.sum_sub_distrib]
  let u := ofFun (A := A) fun s k =>
    (if k = i then (Fintype.card (A j) : ℝ) else 0) * (f (s i) * g (s j)) -
    (if k = j then (Fintype.card (A i) : ℝ) else 0) * (f (s i) * g (s j))
  have hu : u ∈ normalizedHarmonicSubspace A := by
    rw [mem_normalizedHarmonicSubspace_iff_sum_eq_zero, mem_orthogonal_nonStrategicSubspace_iff]
    constructor
    · intro s k
      by_cases hi : k = i
      · subst k
        simp [u, hij, hij.symm, ← Finset.mul_sum, ← Finset.sum_mul, hf]
      by_cases hj : k = j
      · subst k
        simp [u, hij, hij.symm, ← Finset.mul_sum, hg, Finset.sum_neg_distrib]
      simp [u, hi, hj]
    · intro s
      simp [u, mul_sub, Finset.sum_sub_distrib, ite_mul, mul_ite]
      ring
  intro h
  have hm : (⟨u, hu.2⟩ : harmonicSubspace A) ∈ pureEquilibriumSubspace A p := by
    rw [h]; exact Submodule.mem_top
  have he : u p i = u (Function.update p i a) i := hm i a
  simp [u, f, g, hij, hij.symm, ha, ha.symm, hb.symm] at he

/-- The games with a pure equilibrium form a closed subset of harmonic games. -/
theorem isClosed_pureEquilibria :
    IsClosed {u : harmonicSubspace A |
      ∃ p, (StrategicGame.ofPayoff A u.val).IsNashEquilibrium p} := by
  rw [pureEquilibria_eq_iUnion]
  exact isClosed_iUnion_of_finite fun p =>
    (pureEquilibriumSubspace A p).isClosed_of_finiteDimensional

/-- With two active players the exceptional closed set is nowhere dense.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.1, Proposition 5.1. -/
theorem isNowhereDense_pureEquilibria {i j : N} (hij : i ≠ j)
    [Nontrivial (A i)] [Nontrivial (A j)] :
    IsNowhereDense {u : harmonicSubspace A |
      ∃ p, (StrategicGame.ofPayoff A u.val).IsNashEquilibrium p} := by
  rw [pureEquilibria_eq_iUnion]
  refine IsNowhereDense.iUnion fun p => ?_
  rw [(pureEquilibriumSubspace A p).isClosed_of_finiteDimensional.isNowhereDense_iff]
  exact Set.not_nonempty_iff_eq_empty.mp fun h =>
    pureEquilibriumSubspace_ne_top A hij p
      ((pureEquilibriumSubspace A p).eq_top_of_nonempty_interior' h)

/-- Absence of pure equilibria is open and dense in the harmonic subspace. -/
theorem isOpen_dense_no_pureEquilibrium {i j : N} (hij : i ≠ j)
    [Nontrivial (A i)] [Nontrivial (A j)] :
    let S := {u : harmonicSubspace A |
      ¬ ∃ p, (StrategicGame.ofPayoff A u.val).IsNashEquilibrium p}
    IsOpen S ∧ Dense S :=
  isClosed_isNowhereDense_iff_compl.mp
    ⟨isClosed_pureEquilibria A, isNowhereDense_pureEquilibria A hij⟩

end Pure

section Cut

variable [DecidableEq N] [Fintype N] [∀ i, Fintype (A i)]

private theorem ite_fintype_sum {ι : Type*} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, if p then f i else 0 := by
  by_cases h : p <;> simp [h]

open Classical in
/-- The sum of the divergences over a set counts just the incoming flow
across the cut. Internal directed edges cancel in pairs.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix A, Lemma A.1. -/
theorem sum_divergence_eq_cut (X : FlowSpace A) (S : Set (∀ i, A i)) :
    ∑ p, (if p ∈ S then divergence A X p else 0) =
      ∑ p, if p ∈ S then ∑ i, ∑ b : A i,
        if Function.update p i b ∈ S then 0 else X (Function.update p i b) i (p i)
      else 0 := by
  classical
  have hint (i : N) :
      ∑ p, ∑ b : A i, (if p ∈ S ∧ Function.update p i b ∈ S then X p i b else 0) = 0 := by
    have hs := sum_update_swap (A := A) i fun p b =>
      if p ∈ S ∧ Function.update p i b ∈ S then X p i b else 0
    have swap (p : ∀ j, A j) (b : A i) :
        (if Function.update p i b ∈ S ∧ p ∈ S then X (Function.update p i b) i (p i) else 0) =
        -(if p ∈ S ∧ Function.update p i b ∈ S then X p i b else 0) := by
      by_cases hp : p ∈ S <;> by_cases hb : Function.update p i b ∈ S <;> simp [hp, hb, X.skew]
    simp only [Function.update_idem, Function.update_eq_self, swap, Finset.sum_neg_distrib] at hs
    linarith
  simp only [divergence_apply, ite_fintype_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun p i => ∑ b : A i,
    if p ∈ S then if Function.update p i b ∈ S then 0 else X (Function.update p i b) i (p i)
    else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg Neg.neg (hint i)).trans neg_zero)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hp : p ∈ S <;> by_cases hb : Function.update p i b ∈ S <;> simp [hp, hb, X.skew]

/-- Summing over the other players makes every action equally good.
A cut at one action expresses its total payoff as the average of these sums.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.2, Lemma 5.2. -/
theorem sum_opponents_sub_eq_zero_of_mem_harmonic {u : PayoffSpace A ℝ}
    (hu : u ∈ harmonicSubspace A) (i : N) (a b : A i) :
    ∑ q : OpponentProfile A i, (u ((Equiv.piSplitAt i A).symm (a, q)) i -
      u ((Equiv.piSplitAt i A).symm (b, q)) i) = 0 := by
  classical
  let e := Equiv.piSplitAt i A
  let F (c : A i) := ∑ q : OpponentProfile A i, u (e.symm (c, q)) i
  have he (c : A i) (q : OpponentProfile A i) : e.symm (c, q) i = c :=
    congrArg Prod.fst (e.apply_symm_apply (c, q))
  have hs (c : A i) : Fintype.card (A i) * F c = ∑ d, F d := by
    have h := sum_divergence_eq_cut A (payoffDiff A u) {p | p i = c}
    rw [(mem_harmonicSubspace_iff A).mp hu] at h
    have eq (p : ∀ j, A j) (hp : p i = c) :
        (∑ j, ∑ d : A j, if Function.update p j d i = c then (0 : ℝ)
          else payoffDiff A u (Function.update p j d) j (p j)) =
          ∑ d : A i, (u p i - u (Function.update p i d) i) := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : d = c
        · subst d
          simp [← hp]
        · simp only [Function.update_self, ite_eq_right hd, payoffDiff_apply,
            Function.update_idem, Function.update_eq_self]
      · intro j _ hj
        simp [Function.update_of_ne hj.symm, hp]
      · simp
    have ht : (∑ p : ∀ j, A j, if p i = c then ∑ d : A i,
        (u p i - u (Function.update p i d) i) else 0) = 0 := by
      refine Eq.trans ?_ (h.symm.trans (by simp))
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : p i = c
      · simpa only [Set.mem_ofPred_eq, ite_eq_left hp] using (eq p hp).symm
      · simp [hp]
    have upd (q : OpponentProfile A i) (d : A i) :
        Function.update (e.symm (c, q)) i d = e.symm (d, q) := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      refine Prod.ext (Function.update_self _ _ _) ?_
      exact (funext fun j : {j // j ≠ i} =>
        Function.update_of_ne j.property d (e.symm (c, q))).trans
          (congrArg Prod.snd (e.apply_symm_apply (c, q)))
    rw [← e.symm.sum_comp, Fintype.sum_prod_type] at ht
    simp only [he, ← ite_fintype_sum] at ht
    rw [show (∑ d, F d) = ∑ q, ∑ d, u (e.symm (d, q)) i from Finset.sum_comm]
    apply sub_eq_zero.mp
    simpa [F, upd, Finset.sum_sub_distrib, nsmul_eq_mul, ← Finset.mul_sum] using ht
  have : Nonempty (A i) := ⟨a⟩
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (A i) : ℝ) ≠ 0)
    ((hs a).trans (hs b).symm)

end Cut

end

end GameTheoryLib.PayoffSpace

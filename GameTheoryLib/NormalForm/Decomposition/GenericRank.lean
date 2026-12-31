module

public import GameTheoryLib.NormalForm.Decomposition.BimatrixCE
public import GameTheoryLib.MathlibExtras.GenericMatrix

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Generic rank and equilibria of two-player harmonic games

Choose a matching of the smaller action set into the larger one. Delete
one matched pair to get a square minor. The determinant is nonzero for an
explicit normalized harmonic game, and its zero set is Haar-null even on
the full harmonic space, where nonstrategic shifts are allowed.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

open TwoPlayer PayoffSpace Module MathlibExtras Convexity MeasureTheory

universe u

variable {A B : Type u} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- Linear centering from all harmonic games onto the normalized games. -/
@[expose] noncomputable def centerHarmonic (A B : Type u) [Fintype A] [Fintype B] :
    harmonicSubspace (action A B) →ₗ[ℝ] normalizedHarmonicSubspace (action A B) where
  toFun u := ⟨centered u.val, centered_mem u.property⟩
  map_add' u v := Subtype.ext (by simp [centered, add_sub_add_comm])
  map_smul' c u := Subtype.ext (by simp [centered, smul_sub])

omit [Nonempty A] [Nonempty B] in
/-- Centering fixes each normalized harmonic game. -/
theorem centerHarmonic_surjective : Function.Surjective (centerHarmonic A B) := by
  intro u
  refine ⟨⟨u.val, u.property.2⟩, Subtype.ext ?_⟩
  have he := (nonStrategicComponent_eq_zero_iff (action A B) u.val).mpr u.property.1
  rw [nonStrategicComponent_eq_nonStrategicProj] at he
  change u.val - nonStrategicProj _ u.val = u.val
  rw [he, sub_zero]

section Minor

variable [DecidableEq B]

private noncomputable def minor (e : B ↪ A) (b : B) :
    normalizedHarmonicSubspace (action A B) →ₗ[ℝ] Matrix {c // c ≠ b} {c // c ≠ b} ℝ where
  toFun u := (rowMatrix u.val).submatrix (fun c => e c.val) Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Nonempty A] in
private theorem one_mem_minor (e : B ↪ A) (b : B) : 1 ∈ LinearMap.range (minor e b) := by
  classical
  let f (a : A) (c : B) : ℝ := (if a = e c then 1 else 0) - (if a = e b then 1 else 0)
  let M (a : A) (c : B) := f a c - if c = b then ∑ d, f a d else 0
  have hcol (c : B) : ∑ a, M a c = 0 := by
    have hf (d : B) : ∑ a, f a d = 0 := by simp [f, Finset.sum_sub_distrib]
    by_cases h : c = b
    · simp only [M, h, ↓reduceIte, Finset.sum_sub_distrib, hf]
      rw [Finset.sum_comm]
      simp [hf]
    · simp [M, h, hf]
  have hrow (a : A) : ∑ c, M a c = 0 := by simp [M, Finset.sum_sub_distrib]
  let G : TwoPlayerGame A B ℝ :=
    ⟨M, fun a c => -((Fintype.card A : ℝ) / Fintype.card B) * M a c⟩
  have hG : G.toPayoffSpace ∈ normalizedHarmonicSubspace (action A B) := by
    rw [toPayoffSpace_mem_normalizedHarmonic_iff_weighted, toPayoffSpace_mem_orthogonal_iff]
    refine ⟨⟨hcol, fun a => ?_⟩, fun a c => ?_⟩
    · simp [G, ← Finset.mul_sum, hrow]
    · have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      dsimp [G]
      field_simp
      ring
  refine ⟨⟨_, hG⟩, ?_⟩
  ext i j
  change M (e i.val) j.val = _
  simp [M, f, i.property, j.property, Matrix.one_apply, Subtype.ext_iff]

private theorem rank_of_minor (e : B ↪ A) (b : B)
    (u : normalizedHarmonicSubspace (action A B)) (h : (minor e b u).det ≠ 0) :
    (rowMatrix u.val).rank = Fintype.card B - 1 := by
  have he := (rowMatrix u.val).rank_submatrix_le (fun c : {c // c ≠ b} => e c.val)
    (Subtype.val : {c // c ≠ b} → B)
  change (minor e b u).rank ≤ _ at he
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_subtype_compl (· = b)] at he
  exact le_antisymm (rank_rowMatrix_le u.property) (by simpa using he)

end Minor

/-- On the normalized subspace both payoff matrices have maximal possible
rank almost everywhere. Transposition preserves these ranks.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Lemma B.1. -/
theorem ae_rank_normalized [MeasurableSpace (normalizedHarmonicSubspace (action A B))]
    [BorelSpace (normalizedHarmonicSubspace (action A B))]
    (ν : Measure (normalizedHarmonicSubspace (action A B))) [ν.IsAddHaarMeasure]
    (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ u ∂ν, (rowMatrix u.val).rank = Fintype.card B - 1 ∧
      (colMatrix u.val).rank = Fintype.card B - 1 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let b := Classical.arbitrary B
  filter_upwards [ae_det_ne_zero_of_one_mem_range ν _ (one_mem_minor e b)] with u hu
  rw [← rank_rowMatrix_eq_colMatrix u.property]
  exact ⟨rank_of_minor e b u hu, rank_of_minor e b u hu⟩

omit [Nonempty A] in
private theorem one_mem_centered_minor [DecidableEq B] (e : B ↪ A) (b : B) :
    1 ∈ LinearMap.range ((minor e b).comp (centerHarmonic A B)) := by
  obtain ⟨v, hv⟩ := one_mem_minor e b
  obtain ⟨u, rfl⟩ := centerHarmonic_surjective v
  exact ⟨u, hv⟩

/-- A nonvanishing minor gives an open dense set of maximal centered rank
inside the entire harmonic space.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Lemma B.1. -/
theorem exists_isOpen_dense_rank (h : Fintype.card B ≤ Fintype.card A) :
    ∃ S : Set (harmonicSubspace (action A B)), IsOpen S ∧ Dense S ∧
      ∀ u ∈ S, (rowMatrix (centered u.val)).rank = Fintype.card B - 1 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let b := Classical.arbitrary B
  obtain ⟨ho, hd⟩ := isOpen_dense_det_ne_zero_of_one_mem_range _ (one_mem_centered_minor e b)
  exact ⟨_, ho, hd, fun u hu => rank_of_minor e b (centerHarmonic A B u) hu⟩

variable [MeasurableSpace (harmonicSubspace (action A B))]
  [BorelSpace (harmonicSubspace (action A B))]
  (ν : Measure (harmonicSubspace (action A B))) [ν.IsAddHaarMeasure]

/-- The nonstrategic parameters do not change genericity. -/
theorem ae_rank_centered (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ u ∂ν, (rowMatrix (centered u.val)).rank = Fintype.card B - 1 := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let b := Classical.arbitrary B
  filter_upwards [ae_det_ne_zero_of_one_mem_range ν _ (one_mem_centered_minor e b)] with u hu
  exact rank_of_minor e b (centerHarmonic A B u) hu

/-- Almost surely every correlated equilibrium is a product mixed Nash
equilibrium with uniform column strategy.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.2(i). -/
theorem ae_correlatedEquilibrium (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ u ∂ν, ∀ μ, (StrategicGame.ofPayoff _ u.val).IsCorrelatedEquilibrium μ →
      ∃ p : MixedStrategy A, μ = independentProduct (mixedPair p .barycenter) ∧
        (StrategicGame.ofPayoff _ u.val).mixedExtension.IsNashEquilibrium
          (mixedPair p .barycenter) :=
  (ae_rank_centered ν h).mono fun u hu _ hμ => correlatedEquilibrium_of_rank u.property hu hμ

/-- Generic affine dimension of the joint CE weights.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.2(ii). -/
theorem ae_finrank_correlatedWeights (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ u ∂ν, finrank ℝ (vectorSpan ℝ (correlatedWeights _ u.val)) =
      Fintype.card A - Fintype.card B :=
  (ae_rank_centered ν h).mono fun u hu => finrank_correlatedWeights_of_rank u.property hu

/-- Equal action counts give generic uniqueness of the uniform law.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Corollary B.1. -/
theorem ae_unique_uniform (h : Fintype.card A = Fintype.card B) :
    ∀ᵐ u ∂ν, ∀ μ, (StrategicGame.ofPayoff _ u.val).IsCorrelatedEquilibrium μ ↔ μ = .barycenter :=
  (ae_rank_centered ν h.ge).mono fun u hu =>
    isCorrelatedEquilibrium_iff_eq_uniform_of_rank u.property hu h

end

end GameTheoryLib.TwoPlayerGame

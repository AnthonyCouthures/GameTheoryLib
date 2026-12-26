module

public import GameTheoryLib.NormalForm.Decomposition.Hodge
public import GameTheoryLib.NormalForm.TwoPlayer

import Mathlib.Tactic.FieldSimp
import GameTheoryLib.NormalForm.Decomposition.Dimensions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bimatrix games in payoff space

A pair of payoff arrays gives a game on `TwoPlayerGame.action`. For
normalized games with equally many rows and columns, the mean and
half-difference of the two arrays, adjusted for their marginal sums,
give the potential and harmonic components of [CMOP11], eq. (31).
-/

namespace GameTheoryLib

@[expose] public section

open PayoffSpace TwoPlayer
open scoped RealInnerProductSpace

instance : Fintype TwoPlayer where
  elems := {row, col}
  complete i := by cases i <;> simp

/-- A sum over both players consists of the row and column terms. -/
theorem TwoPlayer.sum_eq {M : Type*} [AddCommMonoid M] (f : TwoPlayer → M) :
    ∑ i, f i = f row + f col := by
  change ∑ i ∈ ({row, col} : Finset TwoPlayer), f i = _
  simp

namespace TwoPlayerGame

variable {A B : Type u} {U : Type*}

/-- View a bimatrix as a fixed-action payoff vector. -/
def toPayoffSpace (G : TwoPlayerGame A B U) : PayoffSpace (action A B) U :=
  PayoffSpace.ofFun G.toStrategicGame.payoff

@[simp] theorem toPayoffSpace_row (G : TwoPlayerGame A B U) (a : ∀ i, action A B i) :
    G.toPayoffSpace a row = G.payoff₁ (a row) (a col) := rfl

@[simp] theorem toPayoffSpace_col (G : TwoPlayerGame A B U) (a : ∀ i, action A B i) :
    G.toPayoffSpace a col = G.payoff₂ (a row) (a col) := rfl

@[simp] theorem ofPayoff_toPayoffSpace (G : TwoPlayerGame A B U) :
    StrategicGame.ofPayoff (action A B) G.toPayoffSpace = G.toStrategicGame := rfl

variable [Fintype A] [Fintype B]

instance (i : TwoPlayer) : Fintype (action A B i) := by
  cases i
  · exact inferInstanceAs (Fintype A)
  · exact inferInstanceAs (Fintype B)

variable (G : TwoPlayerGame A B ℝ)

/-- Normalization means zero column sums for the row player and zero
row sums for the column player.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, before eq. (31). -/
theorem toPayoffSpace_mem_orthogonal_iff :
    G.toPayoffSpace ∈ (nonStrategicSubspace (action A B))ᗮ ↔
      (∀ b, ∑ a, G.payoff₁ a b = 0) ∧ (∀ a, ∑ b, G.payoff₂ a b = 0) := by
  rw [mem_orthogonal_nonStrategicSubspace_iff]
  constructor
  · intro h
    constructor
    · intro b
      rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
      · simp
      · exact h (G.profile a b) row
    · intro a
      rcases isEmpty_or_nonempty B with hB | ⟨⟨b⟩⟩
      · simp
      · exact h (G.profile a b) col
  · rintro ⟨h₁, h₂⟩ p i
    cases i
    · exact h₁ (p col)
    · exact h₂ (p row)

/-- With equally many actions, the normalized harmonic payoffs are zero-sum. -/
theorem toPayoffSpace_mem_normalizedHarmonic_iff (hc : Fintype.card A = Fintype.card B) :
    G.toPayoffSpace ∈ normalizedHarmonicSubspace (action A B) ↔
      G.toPayoffSpace ∈ (nonStrategicSubspace (action A B))ᗮ ∧
        ∀ a b, G.payoff₁ a b + G.payoff₂ a b = 0 := by
  have he (i : TwoPlayer) : Fintype.card (action A B i) = Fintype.card A := by
    cases i
    · rfl
    · exact hc.symm
  rw [mem_normalizedHarmonicSubspace_iff_of_card_eq _ he]
  simp_rw [TwoPlayer.sum_eq]
  exact and_congr_right fun _ =>
    ⟨fun h a b => h (G.profile a b), fun h p => h (p row) (p col)⟩

/-- Marginal correction Γ in the normalized square bimatrix formula.
It is half the difference of the row sum of the first payoff and
the column sum of the second, divided by the common action count.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, eq. (31). -/
noncomputable def bimatrixCorrection (a : A) (b : B) : ℝ :=
  ((∑ y, G.payoff₁ a y) - ∑ x, G.payoff₂ x b) / (Fintype.card A : ℝ) / 2

/-- Candidate potential pair `(S + Γ, S - Γ)`, with `S` the mean of the payoffs.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, eq. (31). -/
noncomputable def bimatrixPotential : TwoPlayerGame A B ℝ where
  payoff₁ a b := (G.payoff₁ a b + G.payoff₂ a b) / 2 + G.bimatrixCorrection a b
  payoff₂ a b := (G.payoff₁ a b + G.payoff₂ a b) / 2 - G.bimatrixCorrection a b

/-- Candidate harmonic pair `(D - Γ, -D + Γ)`, with `D` the half-difference.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, eq. (31). -/
noncomputable def bimatrixHarmonic : TwoPlayerGame A B ℝ where
  payoff₁ a b := (G.payoff₁ a b - G.payoff₂ a b) / 2 - G.bimatrixCorrection a b
  payoff₂ a b := (G.payoff₂ a b - G.payoff₁ a b) / 2 + G.bimatrixCorrection a b

/-- The two candidate games add up to the original payoff arrays. -/
theorem bimatrix_add :
    G.bimatrixPotential.toPayoffSpace + G.bimatrixHarmonic.toPayoffSpace = G.toPayoffSpace := by
  ext p i
  cases i <;> simp [bimatrixPotential, bimatrixHarmonic] <;> ring

/-- The two marginal terms in Γ each depend on a single action. Adding
both to the mean gives a common exact potential for the corrected pair. -/
theorem bimatrixPotential_mem_potential :
    G.bimatrixPotential.toPayoffSpace ∈ potentialSubspace (action A B) := by
  rw [mem_potentialSubspace_iff_isExactPotentialGame, ofPayoff_toPayoffSpace]
  let φ (a : A) (b : B) :=
    (G.payoff₁ a b + G.payoff₂ a b) / 2 +
    ((∑ y, G.payoff₁ a y) + ∑ x, G.payoff₂ x b) / (Fintype.card A : ℝ) / 2
  refine ⟨fun p => φ (p row) (p col), ?_⟩
  intro p i x
  cases i
  · change φ x (p col) - φ (p row) (p col) =
      G.bimatrixPotential.payoff₁ x (p col) - G.bimatrixPotential.payoff₁ (p row) (p col)
    simp only [φ, bimatrixPotential, bimatrixCorrection]
    ring
  · change φ (p row) x - φ (p row) (p col) =
      G.bimatrixPotential.payoff₂ (p row) x - G.bimatrixPotential.payoff₂ (p row) (p col)
    simp only [φ, bimatrixPotential, bimatrixCorrection]
    ring

/-- The correction cancels the residual row and column sums. The
resulting pair is zero-sum, so it is normalized harmonic.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, eq. (31). -/
theorem bimatrixHarmonic_mem_normalizedHarmonic (hc : Fintype.card A = Fintype.card B)
    (hu : G.toPayoffSpace ∈ (nonStrategicSubspace (action A B))ᗮ) :
    G.bimatrixHarmonic.toPayoffSpace ∈ normalizedHarmonicSubspace (action A B) := by
  obtain ⟨h₁, h₂⟩ := G.toPayoffSpace_mem_orthogonal_iff.mp hu
  rw [toPayoffSpace_mem_normalizedHarmonic_iff _ hc, toPayoffSpace_mem_orthogonal_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro b
    have : Nonempty B := ⟨b⟩
    have hn : (Fintype.card A : ℝ) ≠ 0 := by
      rw [hc]
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hs : ∑ a, ∑ y, G.payoff₁ a y = 0 := by rw [Finset.sum_comm]; simp [h₁]
    simp only [bimatrixHarmonic, bimatrixCorrection, Finset.sum_sub_distrib,
      ← Finset.sum_div, h₁, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · intro a
    have : Nonempty A := ⟨a⟩
    have hn : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hs : ∑ b, ∑ x, G.payoff₂ x b = 0 := by rw [Finset.sum_comm]; simp [h₂]
    simp only [bimatrixHarmonic, bimatrixCorrection, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.sum_div, h₂, hs, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hc]
    field_simp
    ring
  · intro a b
    simp only [bimatrixHarmonic]
    ring

private theorem potential_mem (hc : Fintype.card A = Fintype.card B)
    (hu : G.toPayoffSpace ∈ (nonStrategicSubspace (action A B))ᗮ) :
    G.bimatrixPotential.toPayoffSpace ∈ normalizedPotentialSubspace (action A B) := by
  refine ⟨?_, G.bimatrixPotential_mem_potential⟩
  have hh := (G.bimatrixHarmonic_mem_normalizedHarmonic hc hu).1
  rw [← G.bimatrix_add] at hu
  exact (Submodule.add_mem_iff_left _ hh).mp hu

/-- The normalized potential component of a square bimatrix is the mean
pair with opposite marginal corrections.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, eq. (31). -/
theorem potentialComponent_toPayoffSpace (hc : Fintype.card A = Fintype.card B)
    (hu : G.toPayoffSpace ∈ (nonStrategicSubspace (action A B))ᗮ) :
    potentialComponent (action A B) G.toPayoffSpace = G.bimatrixPotential.toPayoffSpace :=
  potentialComponent_eq_of_hodge _ (G.potential_mem hc hu)
    (G.bimatrixHarmonic_mem_normalizedHarmonic hc hu) (Submodule.zero_mem _)
    ((add_zero _).trans G.bimatrix_add)

/-- The normalized harmonic component of a square bimatrix is the corrected
half-difference pair.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, eq. (31). -/
theorem harmonicComponent_toPayoffSpace (hc : Fintype.card A = Fintype.card B)
    (hu : G.toPayoffSpace ∈ (nonStrategicSubspace (action A B))ᗮ) :
    harmonicComponent (action A B) G.toPayoffSpace = G.bimatrixHarmonic.toPayoffSpace :=
  harmonicComponent_eq_of_hodge _ (G.potential_mem hc hu)
    (G.bimatrixHarmonic_mem_normalizedHarmonic hc hu) (Submodule.zero_mem _)
    ((add_zero _).trans G.bimatrix_add)

/-- Rectangular games use the two action counts as the coefficients
of the pointwise cancellation identity.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.2, Theorem 5.6. -/
theorem toPayoffSpace_mem_normalizedHarmonic_iff_weighted :
    G.toPayoffSpace ∈ normalizedHarmonicSubspace (action A B) ↔
      G.toPayoffSpace ∈ (nonStrategicSubspace (action A B))ᗮ ∧
        ∀ a b, (Fintype.card A : ℝ) * G.payoff₁ a b +
          (Fintype.card B : ℝ) * G.payoff₂ a b = 0 := by
  rw [mem_normalizedHarmonicSubspace_iff_sum_eq_zero]
  simp_rw [TwoPlayer.sum_eq]
  exact and_congr_right fun _ =>
    ⟨fun h a b => h (G.profile a b), fun h p => h (p row) (p col)⟩

instance [Nonempty A] [Nonempty B] (i : TwoPlayer) : Nonempty (action A B i) := by
  cases i
  · exact inferInstanceAs (Nonempty A)
  · exact inferInstanceAs (Nonempty B)

/-- A profile of two players is equivalently a pair of actions. -/
def profileEquiv (A B : Type u) : A × B ≃ (∀ i, action A B i) where
  toFun p := fun | row => p.1 | col => p.2
  invFun p := (p row, p col)
  left_inv _ := rfl
  right_inv _ := funext fun i => by cases i <;> rfl

/-- Two-player normalized harmonic dimension, including singleton action sets.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.1. -/
theorem finrank_normalizedHarmonic [Nonempty A] [Nonempty B] :
    Module.finrank ℝ (normalizedHarmonicSubspace (action A B)) =
      (Fintype.card A - 1) * (Fintype.card B - 1) := by
  have he := finrank_normalizedHarmonicSubspace_add (action A B)
  have hc : Fintype.card TwoPlayer = 2 := by decide
  have hr : Fintype.card (action A B row) = Fintype.card A := rfl
  have ht : Fintype.card (action A B col) = Fintype.card B := rfl
  have hu : (Finset.univ : Finset TwoPlayer) = {row, col} := rfl
  rw [hc, TwoPlayer.sum_eq, hu] at he
  have her : ({row, col} : Finset TwoPlayer).erase col = {row} := by decide
  simp only [her, Finset.erase_insert (by decide : row ∉ ({col} : Finset TwoPlayer)),
    Finset.prod_insert (by decide : row ∉ ({col} : Finset TwoPlayer)),
    Finset.prod_singleton, hr, ht] at he
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := A))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := B))
  rw [hm, hn] at he ⊢
  simp only [Nat.succ_sub_one]
  nlinarith

section Adjacent

variable {m n : ℕ}

/-- The adjacent difference of two coordinate vectors. -/
noncomputable def adjacent (i : Fin m) (a : Fin (m + 1)) : ℝ :=
  (if a = i.castSucc then 1 else 0) - (if a = i.succ then 1 else 0)

/-- The weighted checkerboard on rows `i,i+1` and columns `j,j+1`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, eq. (B1). -/
noncomputable def adjacentGame (i : Fin m) (j : Fin n) :
    TwoPlayerGame (Fin (m + 1)) (Fin (n + 1)) ℝ :=
  ⟨fun a b => ((n : ℝ) + 1) * (adjacent i a * adjacent j b),
   fun a b => -((m : ℝ) + 1) * (adjacent i a * adjacent j b)⟩

private theorem sum_adjacent (i : Fin m) : ∑ a, adjacent i a = 0 := by
  simp [adjacent, Finset.sum_sub_distrib]

/-- Every adjacent checkerboard is normalized harmonic. -/
theorem adjacentGame_mem (i : Fin m) (j : Fin n) :
    (adjacentGame i j).toPayoffSpace ∈
      normalizedHarmonicSubspace (action (Fin (m + 1)) (Fin (n + 1))) := by
  rw [toPayoffSpace_mem_normalizedHarmonic_iff_weighted, toPayoffSpace_mem_orthogonal_iff]
  refine ⟨⟨fun b => ?_, fun a => ?_⟩, fun a b => ?_⟩
  · simp [adjacentGame, ← Finset.mul_sum, ← Finset.sum_mul, sum_adjacent]
  · simp [adjacentGame, ← Finset.mul_sum, sum_adjacent]
  · simp [adjacentGame]
    ring

private theorem sum_prefix_adjacent (k i : Fin m) :
    (∑ a : Fin (m + 1) with a.val ≤ k.val, adjacent i a) = if i = k then 1 else 0 := by
  simp only [adjacent, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_filter,
    Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> norm_num <;> omega

private noncomputable abbrev Harm (m n : ℕ) :=
  normalizedHarmonicSubspace (action (Fin (m + 1)) (Fin (n + 1)))

private noncomputable def rectangleSum (k : Fin m × Fin n) :
    Harm m n →ₗ[ℝ] ℝ where
  toFun u := ∑ a : Fin (m + 1) with a.val ≤ k.1.val,
    ∑ b : Fin (n + 1) with b.val ≤ k.2.val,
      u.val (profileEquiv _ _ (a, b)) row
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

private noncomputable def checker (k : Fin m × Fin n) : Harm m n :=
  ⟨_, adjacentGame_mem k.1 k.2⟩

private theorem rectangleSum_checker (k l : Fin m × Fin n) :
    rectangleSum k (checker l) = if l = k then (n : ℝ) + 1 else 0 := by
  change (∑ a : Fin (m + 1) with a.val ≤ k.1.val,
    ∑ b : Fin (n + 1) with b.val ≤ k.2.val,
      ((n : ℝ) + 1) * (adjacent l.1 a * adjacent l.2 b)) = _
  simp only [← Finset.mul_sum, ← Finset.sum_mul,
    sum_prefix_adjacent]
  by_cases h : l.1 = k.1 <;> simp [Prod.ext_iff, h, mul_ite]

private theorem checker_independent :
    LinearIndependent ℝ (checker (m := m) (n := n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have he := congrArg (rectangleSum k) hc
  simp [map_sum, rectangleSum_checker, mul_ite] at he
  exact he.resolve_right (by positivity)

/-- The adjacent checkerboards form a basis, with coefficients recovered
by summing over initial rectangles and dividing by the column count.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.1. -/
@[no_expose] noncomputable def harmonicBasis (m n : ℕ) :
    Module.Basis (Fin m × Fin n) ℝ
      (normalizedHarmonicSubspace (action (Fin (m + 1)) (Fin (n + 1)))) :=
  basisOfLinearIndependentOfCardEqFinrank' checker checker_independent
    (by simp [finrank_normalizedHarmonic])

@[simp] theorem harmonicBasis_apply (i : Fin m) (j : Fin n) :
    (harmonicBasis m n (i, j)).val = (adjacentGame i j).toPayoffSpace := by
  simp [harmonicBasis, checker]

end Adjacent

end TwoPlayerGame

end

end GameTheoryLib

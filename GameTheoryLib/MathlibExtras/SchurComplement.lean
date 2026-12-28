module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Abel

/-!
# Block matrices, Schur complements, and saddle-point systems

Reusable matrix lemmas with no game-theoretic semantics: `IsUnit`-based linear
system solvers and Schur-complement block inverses without `Invertible`
typeclass plumbing, positive definiteness of saddle-block Schur complements,
vertical block stacking via `Sum.elim`, and symmetric-matrix extensionality
from quadratic forms.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Matrix

section LinearSystems

variable {n α : Type*} [Fintype n] [DecidableEq n] [CommRing α]

/-- Multiplying an invertible matrix by its nonsingular inverse cancels on vectors. -/
theorem mulVec_inv_mulVec {A : Matrix n n α} (hA : IsUnit A) (b : n → α) :
    A *ᵥ (A⁻¹ *ᵥ b) = b := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det A |>.mp hA), one_mulVec]

/-- Multiplying a nonsingular inverse by its invertible matrix cancels on vectors. -/
theorem inv_mulVec_mulVec {A : Matrix n n α} (hA : IsUnit A) (x : n → α) :
    A⁻¹ *ᵥ (A *ᵥ x) = x := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_isUnit_det A |>.mp hA), one_mulVec]

/-- An invertible linear system `A *ᵥ x = b` is uniquely solved by `x = A⁻¹ *ᵥ b`. -/
theorem mulVec_eq_iff_eq_inv_mulVec {A : Matrix n n α} (hA : IsUnit A) {x b : n → α} :
    A *ᵥ x = b ↔ x = A⁻¹ *ᵥ b :=
  ⟨fun h => by rw [← h, inv_mulVec_mulVec hA], fun h => by rw [h, mulVec_inv_mulVec hA]⟩

/-- Every invertible square matrix defines a unique solution to `A *ᵥ x = b`. -/
theorem existsUnique_mulVec_eq {A : Matrix n n α} (hA : IsUnit A) (b : n → α) :
    ∃! x : n → α, A *ᵥ x = b :=
  ⟨A⁻¹ *ᵥ b, mulVec_inv_mulVec hA b, fun _ h => (mulVec_eq_iff_eq_inv_mulVec hA).mp h⟩

end LinearSystems

section BlockStacking

variable {m p n α : Type*}

/-- Matrix-vector multiplication distributes over vertically stacked blocks
`of (Sum.elim L₁ L₂)`. -/
theorem of_sumElim_mulVec [Fintype n] [NonUnitalNonAssocSemiring α]
    (L₁ : Matrix m n α) (L₂ : Matrix p n α) (x : n → α) :
    of (Sum.elim L₁ L₂) *ᵥ x = Sum.elim (L₁ *ᵥ x) (L₂ *ᵥ x) := by
  ext (_ | _) <;> rfl

/-- Multiplying a `2 × 2` block matrix by vertically stacked blocks yields the
stacked block linear combinations. -/
theorem fromBlocks_mul_of_sumElim [Fintype m] [Fintype p] [NonUnitalNonAssocSemiring α]
    (A : Matrix m m α) (B : Matrix m p α) (C : Matrix p m α) (D : Matrix p p α)
    (L₁ : Matrix m n α) (L₂ : Matrix p n α) :
    fromBlocks A B C D * of (Sum.elim L₁ L₂) =
      of (Sum.elim (A * L₁ + B * L₂) (C * L₁ + D * L₂)) := by
  ext (_ | _) j <;> (rw [Matrix.mul_apply, Fintype.sum_sum_type]; rfl)

/-- The transpose of vertically stacked blocks multiplied by another vertical stack
sums the products of matching blocks. -/
theorem transpose_of_sumElim_mul_of_sumElim [Fintype m] [Fintype p] [NonUnitalNonAssocSemiring α]
    (L₁ : Matrix m n α) (L₂ : Matrix p n α) (G₁ : Matrix m n α) (G₂ : Matrix p n α) :
    (of (Sum.elim L₁ L₂))ᵀ * of (Sum.elim G₁ G₂) = L₁ᵀ * G₁ + L₂ᵀ * G₂ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  rfl

/-- Dot product of vertically stacked vectors splits into the sum of block dot products. -/
theorem dotProduct_sumElim [Fintype m] [Fintype p] [Mul α] [AddCommMonoid α]
    (u₁ u₂ : m → α) (w₁ w₂ : p → α) :
    Sum.elim u₁ w₁ ⬝ᵥ Sum.elim u₂ w₂ = u₁ ⬝ᵥ u₂ + w₁ ⬝ᵥ w₂ := by
  rw [dotProduct_block]
  rfl

end BlockStacking

section BlockSchur

variable {m p α : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p] [CommRing α]

/-- When the top-left block `A` is invertible, a `2 × 2` block matrix is invertible
if and only if its Schur complement `D - C * A⁻¹ * B` is invertible. -/
theorem isUnit_fromBlocks_iff_of_isUnit₁₁ {A : Matrix m m α} (B : Matrix m p α)
    (C : Matrix p m α) (D : Matrix p p α) (hA : IsUnit A) :
    IsUnit (fromBlocks A B C D) ↔ IsUnit (D - C * A⁻¹ * B) := by
  let _ : Invertible A := hA.invertible
  simpa only [invOf_eq_nonsing_inv] using
    isUnit_fromBlocks_iff_of_invertible₁₁ (A := A) (B := B) (C := C) (D := D)

/-- When the bottom-right block `D` is invertible, a `2 × 2` block matrix is invertible
if and only if its Schur complement `A - B * D⁻¹ * C` is invertible. -/
theorem isUnit_fromBlocks_iff_of_isUnit₂₂ (A : Matrix m m α) (B : Matrix m p α)
    (C : Matrix p m α) {D : Matrix p p α} (hD : IsUnit D) :
    IsUnit (fromBlocks A B C D) ↔ IsUnit (A - B * D⁻¹ * C) := by
  let _ : Invertible D := hD.invertible
  simpa only [invOf_eq_nonsing_inv] using
    isUnit_fromBlocks_iff_of_invertible₂₂ (A := A) (B := B) (C := C) (D := D)

/-- Explicit block inverse of `fromBlocks A B C D` via the top-left Schur complement
`S = D - C * A⁻¹ * B`. -/
theorem inv_fromBlocks₁₁ {A : Matrix m m α} (B : Matrix m p α) (C : Matrix p m α)
    (D : Matrix p p α) (hA : IsUnit A) (hS : IsUnit (D - C * A⁻¹ * B)) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks
        (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
        (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹))
        (-((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹))
        (D - C * A⁻¹ * B)⁻¹ := by
  let _ : Invertible A := hA.invertible
  have hS' : IsUnit (D - C * ⅟A * B) := by simpa only [invOf_eq_nonsing_inv] using hS
  let _ : Invertible (D - C * ⅟A * B) := hS'.invertible
  let _ : Invertible (fromBlocks A B C D) := fromBlocks₁₁Invertible A B C D
  simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₁₁_eq A B C D

/-- Explicit block inverse of `fromBlocks A B C D` via the bottom-right Schur complement
`S = A - B * D⁻¹ * C`. -/
theorem inv_fromBlocks₂₂ (A : Matrix m m α) (B : Matrix m p α) (C : Matrix p m α)
    {D : Matrix p p α} (hD : IsUnit D) (hS : IsUnit (A - B * D⁻¹ * C)) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks
        (A - B * D⁻¹ * C)⁻¹
        (-((A - B * D⁻¹ * C)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹))
        (D⁻¹ + D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹) := by
  let _ : Invertible D := hD.invertible
  have hS' : IsUnit (A - B * ⅟D * C) := by simpa only [invOf_eq_nonsing_inv] using hS
  let _ : Invertible (A - B * ⅟D * C) := hS'.invertible
  let _ : Invertible (fromBlocks A B C D) := fromBlocks₂₂Invertible A B C D
  simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₂₂_eq A B C D

end BlockSchur

section SaddleBlock

variable {m p K : Type*}
  [Field K] [PartialOrder K] [StarRing K] [TrivialStar K] [AddLeftMono K]

/-- Over a ring with trivial star, congruence `Bᵀ * A * B` preserves positive
semidefiniteness. -/
theorem posSemidef_transpose_mul_mul_same {n m' R : Type*} [Fintype n] [CommRing R]
    [PartialOrder R] [StarRing R] [TrivialStar R] {A : Matrix n n R}
    (hA : A.PosSemidef) (B : Matrix n m' R) :
    (Bᵀ * A * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same B

/-- The Schur complement `S + Mᵀ * R⁻¹ * M` of a saddle-point block matrix is
positive definite whenever `R` and `S` are positive definite. -/
theorem posDef_schurComplement_right [Fintype m] [DecidableEq m]
    {R : Matrix m m K} {S : Matrix p p K}
    (hR : R.PosDef) (hS : S.PosDef) (M : Matrix m p K) :
    (S + Mᵀ * R⁻¹ * M).PosDef :=
  hS.add_posSemidef (posSemidef_transpose_mul_mul_same hR.inv.posSemidef M)

/-- The dual Schur complement `R + M * S⁻¹ * Mᵀ` of a saddle-point block matrix is
positive definite whenever `R` and `S` are positive definite. -/
theorem posDef_schurComplement_left [Fintype p] [DecidableEq p]
    {R : Matrix m m K} {S : Matrix p p K}
    (hR : R.PosDef) (hS : S.PosDef) (M : Matrix m p K) :
    (R + M * S⁻¹ * Mᵀ).PosDef := by
  simpa only [transpose_transpose] using posDef_schurComplement_right hS hR Mᵀ

/-- A symmetric saddle-point block matrix `fromBlocks R M Mᵀ (-S)` with positive
definite diagonal blocks `R` and `S` is invertible. -/
theorem isUnit_fromBlocks_neg [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {R : Matrix m m K} {S : Matrix p p K}
    (hR : R.PosDef) (hS : S.PosDef) (M : Matrix m p K) :
    IsUnit (fromBlocks R M Mᵀ (-S)) := by
  rw [isUnit_fromBlocks_iff_of_isUnit₁₁ _ _ _ hR.isUnit]
  have hsub : -S - Mᵀ * R⁻¹ * M = -(S + Mᵀ * R⁻¹ * M) := by abel
  rw [hsub]
  exact (posDef_schurComplement_right hR hS M).isUnit.neg

/-- Explicit block inverse of `fromBlocks R M Mᵀ (-S)` in terms of the positive
definite Schur complement `S + Mᵀ * R⁻¹ * M`. -/
theorem inv_fromBlocks_neg [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {R : Matrix m m K} {S : Matrix p p K}
    (hR : R.PosDef) (hS : S.PosDef) (M : Matrix m p K) :
    (fromBlocks R M Mᵀ (-S))⁻¹ =
      fromBlocks
        (R⁻¹ - R⁻¹ * M * (S + Mᵀ * R⁻¹ * M)⁻¹ * Mᵀ * R⁻¹)
        (R⁻¹ * M * (S + Mᵀ * R⁻¹ * M)⁻¹)
        ((S + Mᵀ * R⁻¹ * M)⁻¹ * Mᵀ * R⁻¹)
        (-(S + Mᵀ * R⁻¹ * M)⁻¹) := by
  set T := S + Mᵀ * R⁻¹ * M
  have hT : IsUnit T := (posDef_schurComplement_right hR hS M).isUnit
  have hsub : -S - Mᵀ * R⁻¹ * M = -T := by
    simp only [T]
    abel
  have hneg : (-T)⁻¹ = -T⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
      nonsing_inv_mul _ (isUnit_iff_isUnit_det T |>.mp hT)]
  have hinv := inv_fromBlocks₁₁ M Mᵀ (-S) hR.isUnit (hsub ▸ hT.neg)
  rw [hinv, hsub, hneg]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_eq_add_neg]

end SaddleBlock

section SymmExt

/-- Two symmetric matrices inducing the same quadratic form `x ↦ x ⬝ᵥ A *ᵥ x` are
equal. Over characteristic zero with no zero divisors, polarization recovers all
entries from the diagonal evaluations. -/
theorem isSymm_ext_dotProduct_mulVec {n α : Type*} [Fintype n] [CommRing α]
    [NoZeroDivisors α] [CharZero α] {A B : Matrix n n α}
    (hA : A.IsSymm) (hB : B.IsSymm) (h : ∀ x : n → α, x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) :
    A = B := by
  classical
  have hbilin (x y : n → α) : x ⬝ᵥ A *ᵥ y = x ⬝ᵥ B *ᵥ y := by
    have hxy := h (x + y)
    have hx := h x
    have hy := h y
    have htwo : 2 * (x ⬝ᵥ A *ᵥ y) = 2 * (x ⬝ᵥ B *ᵥ y) := by
      have expandA : (x + y) ⬝ᵥ A *ᵥ (x + y) =
          x ⬝ᵥ A *ᵥ x + 2 * (x ⬝ᵥ A *ᵥ y) + y ⬝ᵥ A *ᵥ y := by
        simp only [mulVec_add, add_dotProduct, dotProduct_add, hA.dotProduct_mulVec_comm (x := y)]
        rw [two_mul]
        abel
      have expandB : (x + y) ⬝ᵥ B *ᵥ (x + y) =
          x ⬝ᵥ B *ᵥ x + 2 * (x ⬝ᵥ B *ᵥ y) + y ⬝ᵥ B *ᵥ y := by
        simp only [mulVec_add, add_dotProduct, dotProduct_add, hB.dotProduct_mulVec_comm (x := y)]
        rw [two_mul]
        abel
      rw [expandA, expandB, hx, hy] at hxy
      exact add_left_cancel (add_right_cancel hxy)
    exact mul_left_cancel₀ two_ne_zero htwo
  ext i j
  simpa only [mulVec_single_one, single_dotProduct, one_mul, col_apply] using
    hbilin (Pi.single i 1) (Pi.single j 1)

end SymmExt

end

end GameTheoryLib.MathlibExtras

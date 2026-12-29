module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Farkas' lemma and linear programming duality

If a linear functional is nonnegative wherever finitely many others are, then it is a combination
of them with nonnegative coefficients. This holds on every vector space over an ordered field,
without topology or finite dimension. The proof is by induction on the number of functionals.

Two versions for affine inequalities follow. A system without solution has nonnegative multipliers
that add up to a contradiction. A lower bound for a linear functional on a nonempty polyhedron
follows from the inequalities by nonnegative multipliers.

For matrices, this gives the strong duality theorem of linear programming. The primal problem is to
minimize `c ⬝ᵥ x` over `x ≥ 0` with `b ≤ A *ᵥ x`, and the dual problem is to maximize `b ⬝ᵥ y`
over `y ≥ 0` with `y ᵥ* A ≤ c`.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section Farkas

variable {W : Type*} [AddCommGroup W] [Module K W]

private theorem exists_eq_sum_smul_fin (n : ℕ) (a : Fin n → W →ₗ[K] K) (b : W →ₗ[K] K)
    (h : ∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ b x) :
    ∃ l : Fin n → K, (∀ i, 0 ≤ l i) ∧ b = ∑ i, l i • a i := by
  induction n generalizing b with
  | zero =>
    refine ⟨0, fun i => i.elim0, LinearMap.ext fun x => ?_⟩
    have h₁ := h x fun i => i.elim0
    have h₂ := h (-x) fun i => i.elim0
    rw [map_neg] at h₂
    simpa using le_antisymm (by linarith) h₁
  | succ n ih =>
    by_cases hb : ∀ x, (∀ i : Fin n, 0 ≤ a i.succ x) → 0 ≤ b x
    · -- The first functional is not needed.
      obtain ⟨l, hl, he⟩ := ih (fun i => a i.succ) b hb
      exact ⟨Fin.cons 0 l, Fin.cases (by simp) (by simpa using hl), by simp [Fin.sum_univ_succ, he]⟩
    push Not at hb
    obtain ⟨z, hz, hbz⟩ := hb
    have haz : a 0 z < 0 := by
      by_contra! h0
      exact hbz.not_ge (h z (Fin.cases h0 hz))
    -- Project along `z` onto the kernel of the first functional.
    let r (d : W →ₗ[K] K) : W →ₗ[K] K := d - (d z / a 0 z) • a 0
    have hr (d : W →ₗ[K] K) (x : W) : r d x = d (x - (a 0 x / a 0 z) • z) := by
      simp only [r, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
      ring
    obtain ⟨l, hl, he⟩ := ih (fun i => r (a i.succ)) (r b) fun x hx => by
      rw [hr]
      refine h _ (Fin.cases ?_ fun i => ?_)
      · simp [div_mul_cancel₀ _ haz.ne]
      · rw [← hr]
        exact hx i
    refine ⟨Fin.cons ((b z - ∑ i, l i * a i.succ z) / a 0 z) l,
      Fin.cases ?_ (by simpa using hl), ?_⟩
    · refine LinearMap.ext fun x => ?_
      have hx := LinearMap.congr_fun he x
      simp only [r, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
        mul_sub, Finset.sum_sub_distrib] at hx
      have hs : ∑ i, l i * (a i.succ z / a 0 z * a 0 x) =
          (∑ i, l i * a i.succ z) / a 0 z * a 0 x := by
        rw [Finset.sum_div, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hs] at hx
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul, sub_div, sub_mul]
      linarith
    · have : 0 ≤ ∑ i, l i * a i.succ z := Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (hz i)
      have hs : b z - ∑ i, l i * a i.succ z ≤ 0 := by linarith
      simpa using div_nonneg_of_nonpos hs haz.le

variable {ι : Type*} [Fintype ι]

/-- **Farkas' lemma**. A linear functional `b` is nonnegative wherever all `a i` are nonnegative if
and only if it is a combination of the `a i` with nonnegative coefficients. The vector space can
have infinite dimension.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.8.3, for matrices. -/
theorem forall_nonneg_iff_exists_eq_sum_smul {a : ι → W →ₗ[K] K} {b : W →ₗ[K] K} :
    (∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ b x) ↔ ∃ l : ι → K, (∀ i, 0 ≤ l i) ∧ b = ∑ i, l i • a i := by
  constructor
  · intro h
    let e := Fintype.equivFin ι
    obtain ⟨l, hl, he⟩ := exists_eq_sum_smul_fin _ (fun j => a (e.symm j)) b fun x hx =>
      h x fun i => by simpa using hx (e i)
    refine ⟨fun i => l (e i), fun i => hl _, he.trans ?_⟩
    exact (Fintype.sum_equiv e _ _ fun i => by simp).symm
  · rintro ⟨l, hl, rfl⟩ x hx
    simpa using Finset.sum_nonneg fun i _ => mul_nonneg (hl i) (hx i)

/-- A finite system of linear inequalities `b i ≤ a i x` has no solution if and only if nonnegative
multiples of the inequalities add up to `1 ≤ 0`.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.8.3, for matrices. -/
theorem not_exists_forall_le_iff {a : ι → W →ₗ[K] K} {b : ι → K} :
    (¬ ∃ x, ∀ i, b i ≤ a i x) ↔
      ∃ l : ι → K, (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = 0 ∧ ∑ i, l i * b i = 1 := by
  constructor
  · intro h
    -- Make the system homogeneous with one more variable `t`.
    obtain ⟨l, hl, he⟩ := (forall_nonneg_iff_exists_eq_sum_smul
      (a := fun i => a i ∘ₗ .fst K W K - b i • .snd K W K) (b := -.snd K W K)).mp
      fun ⟨x, t⟩ hx => by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, sub_nonneg] at hx
        by_contra! ht
        replace ht : 0 < t := by simpa using ht
        refine h ⟨t⁻¹ • x, fun i => ?_⟩
        rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht]
        exact hx i
    refine ⟨l, hl, LinearMap.ext fun x => ?_, ?_⟩
    · simpa using (LinearMap.congr_fun he (x, 0)).symm
    · have := LinearMap.congr_fun he (0, 1)
      simp only [LinearMap.neg_apply, LinearMap.snd_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
        map_zero, smul_eq_mul, zero_sub, mul_one, mul_neg, Finset.sum_neg_distrib] at this
      exact (neg_injective this).symm
  · rintro ⟨l, hl, h0, h1⟩ ⟨x, hx⟩
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hx i) (hl i)
    have h0' := LinearMap.congr_fun h0 x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h0'
    rw [h1, h0'] at h
    exact one_pos.not_ge h

/-- The affine form of Farkas' lemma. On a nonempty polyhedron `b i ≤ a i x`, the number `v` is a
lower bound of the linear functional `c` if and only if this follows from nonnegative multiples of
the inequalities.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.2.4, for matrices. -/
theorem forall_le_iff_exists_sum_smul_eq {a : ι → W →ₗ[K] K} {b : ι → K} {c : W →ₗ[K] K} {v : K}
    (hne : ∃ x, ∀ i, b i ≤ a i x) :
    (∀ x, (∀ i, b i ≤ a i x) → v ≤ c x) ↔
      ∃ l : ι → K, (∀ i, 0 ≤ l i) ∧ ∑ i, l i • a i = c ∧ v ≤ ∑ i, l i * b i := by
  constructor
  · intro h
    obtain ⟨x₀, hx₀⟩ := hne
    -- Make the system homogeneous with one more variable `t ≥ 0`.
    obtain ⟨l, hl, he⟩ := (forall_nonneg_iff_exists_eq_sum_smul
      (a := fun i : Option ι => i.elim (.snd K W K) fun i => a i ∘ₗ .fst K W K - b i • .snd K W K)
      (b := c ∘ₗ .fst K W K - v • .snd K W K)).mp fun ⟨x, t⟩ hx => by
        have ht : 0 ≤ t := hx none
        have hx' (i) : b i * t ≤ a i x := by simpa using hx (some i)
        suffices v * t ≤ c x by simpa using this
        rcases ht.eq_or_lt with rfl | ht
        · -- A direction in which the polyhedron is unbounded.
          simp only [mul_zero] at hx' ⊢
          by_contra! hc
          have hs : 0 ≤ (c x₀ - v + 1) / -c x :=
            div_nonneg (by linarith [h x₀ hx₀]) (neg_nonneg.mpr hc.le)
          have := h (x₀ + ((c x₀ - v + 1) / -c x) • x) fun i => by
            rw [map_add, map_smul, smul_eq_mul]
            exact le_add_of_le_of_nonneg (hx₀ i) (mul_nonneg hs (hx' i))
          rw [map_add, map_smul, smul_eq_mul, div_neg, neg_mul, div_mul_cancel₀ _ hc.ne] at this
          linarith
        · have := h (t⁻¹ • x) fun i => by
            rw [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht]
            exact hx' i
          rwa [map_smul, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht] at this
    refine ⟨fun i => l (some i), fun i => hl _, LinearMap.ext fun x => ?_, ?_⟩
    · simpa [Fintype.sum_option] using (LinearMap.congr_fun he (x, 0)).symm
    · have := LinearMap.congr_fun he (0, 1)
      rw [Fintype.sum_option] at this
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, map_zero,
        LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, mul_one, zero_sub,
        LinearMap.add_apply, LinearMap.sum_apply, Option.elim_none, Option.elim_some, mul_neg,
        Finset.sum_neg_distrib] at this
      linarith [hl none]
  · rintro ⟨l, hl, rfl, hv⟩ x hx
    refine hv.trans ?_
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hx i) (hl i)

end Farkas

section Duality

variable {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n K} {b : m → K} {c : n → K}

/-- Weak duality of linear programming: every feasible dual point gives a lower bound for the
primal problem.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.2.2. -/
theorem dotProduct_le_dotProduct_of_feasible {x : n → K} {y : m → K} (hx : 0 ≤ x)
    (hAx : b ≤ A *ᵥ x) (hy : 0 ≤ y) (hyA : y ᵥ* A ≤ c) : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  calc b ⬝ᵥ y ≤ (A *ᵥ x) ⬝ᵥ y := dotProduct_le_dotProduct_of_nonneg_right hAx hy
    _ = (y ᵥ* A) ⬝ᵥ x := by rw [dotProduct_comm, dotProduct_mulVec]
    _ ≤ c ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hyA hx

/-- If `v` is a lower bound for a feasible primal problem, then some feasible dual point certifies
it.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.2.4. -/
theorem exists_dual_feasible_le (hP : ∃ x, 0 ≤ x ∧ b ≤ A *ᵥ x) {v : K}
    (hv : ∀ x, 0 ≤ x → b ≤ A *ᵥ x → v ≤ c ⬝ᵥ x) :
    ∃ y, 0 ≤ y ∧ y ᵥ* A ≤ c ∧ v ≤ b ⬝ᵥ y := by
  classical
  let a : m ⊕ n → (n → K) →ₗ[K] K :=
    Sum.elim (fun i => LinearMap.proj i ∘ₗ A.mulVecLin) fun j => LinearMap.proj j
  have ha (x : n → K) : (∀ i, Sum.elim b 0 i ≤ a i x) ↔ b ≤ A *ᵥ x ∧ 0 ≤ x := by
    simp [a, Sum.forall, Pi.le_def]
  obtain ⟨l, hl, he, hle⟩ := (forall_le_iff_exists_sum_smul_eq (a := a) (b := Sum.elim b 0)
    (c := dotProductBilin K K c) (v := v)
    (hP.imp fun x hx => (ha x).mpr hx.symm)).mp fun x hx => hv x ((ha x).mp hx).2 ((ha x).mp hx).1
  refine ⟨fun i => l (.inl i), fun i => hl _, fun j => ?_, ?_⟩
  · have := LinearMap.congr_fun he (Pi.single j 1)
    replace this : (∑ i, l (.inl i) * A i j) + l (.inr j) = c j := by
      simpa [Fintype.sum_sum_type, a, Pi.single_apply] using this
    rw [← this]
    simpa [vecMul, dotProduct] using hl (.inr j)
  · simpa [Fintype.sum_sum_type, dotProduct, mul_comm] using hle

/-- **Strong duality of linear programming**. If both problems are feasible, then both have
optimal solutions, with the same value. The field does not need to be complete.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.2.4. -/
theorem exists_dotProduct_eq_dotProduct (hP : ∃ x, 0 ≤ x ∧ b ≤ A *ᵥ x)
    (hD : ∃ y, 0 ≤ y ∧ y ᵥ* A ≤ c) :
    ∃ x y, (0 ≤ x ∧ b ≤ A *ᵥ x) ∧ (0 ≤ y ∧ y ᵥ* A ≤ c) ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  -- Solve all constraints together with `c ⬝ᵥ x ≤ b ⬝ᵥ y`.
  let L : (n → K) × (m → K) →ₗ[K] K :=
    dotProductBilin K K b ∘ₗ .snd K _ _ - dotProductBilin K K c ∘ₗ .fst K _ _
  let a : (m ⊕ n) ⊕ (n ⊕ m) ⊕ Unit → (n → K) × (m → K) →ₗ[K] K :=
    Sum.elim
      (Sum.elim (fun i => LinearMap.proj i ∘ₗ A.mulVecLin ∘ₗ .fst K _ _)
        fun j => LinearMap.proj j ∘ₗ .fst K _ _)
      (Sum.elim
        (Sum.elim (fun j => -(LinearMap.proj j ∘ₗ A.vecMulLinear ∘ₗ .snd K _ _))
          fun i => LinearMap.proj i ∘ₗ .snd K _ _)
        fun _ => L)
  let d : (m ⊕ n) ⊕ (n ⊕ m) ⊕ Unit → K := Sum.elim (Sum.elim b 0) (Sum.elim (Sum.elim (-c) 0) 0)
  by_cases h : ∃ z, ∀ i, d i ≤ a i z
  · obtain ⟨⟨x, y⟩, h⟩ := h
    simp only [Sum.forall, d, a, L, Sum.elim_inl, Sum.elim_inr] at h
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := h
    have hx : 0 ≤ x := h₂
    have hAx : b ≤ A *ᵥ x := h₁
    have hy : 0 ≤ y := h₄
    have hyA : y ᵥ* A ≤ c := fun j => neg_le_neg_iff.mp (h₃ j)
    refine ⟨x, y, ⟨hx, hAx⟩, ⟨hy, hyA⟩, le_antisymm ?_
      (dotProduct_le_dotProduct_of_feasible hx hAx hy hyA)⟩
    exact sub_nonneg.mp (h₅ ())
  · exfalso
    obtain ⟨l, hl, h0, h1⟩ := not_exists_forall_le_iff.mp h
    obtain ⟨x₀, hx₀, hAx₀⟩ := hP
    obtain ⟨y₀, hy₀, hyA₀⟩ := hD
    let p : m → K := fun i => l (.inl (.inl i))
    let q : n → K := fun j => l (.inr (.inl (.inl j)))
    let r : K := l (.inr (.inr ()))
    have hp : 0 ≤ p := fun _ => hl _
    have hq : 0 ≤ q := fun _ => hl _
    have hr : 0 ≤ r := hl _
    have hx {x : n → K} (hx : 0 ≤ x) : p ⬝ᵥ A *ᵥ x ≤ r * (c ⬝ᵥ x) := by
      have h := LinearMap.congr_fun h0 (x, (0 : m → K))
      have hu : 0 ≤ (fun j => l (.inl (.inr j))) ⬝ᵥ x :=
        dotProduct_nonneg_of_nonneg (fun _ => hl _) hx
      simp [Fintype.sum_sum_type, a, L] at h
      simp only [dotProduct, p, r] at hu ⊢ h
      linarith
    have hy {y : m → K} (hy : 0 ≤ y) : r * (b ⬝ᵥ y) ≤ (y ᵥ* A) ⬝ᵥ q := by
      have h := LinearMap.congr_fun h0 ((0 : n → K), y)
      have hu : 0 ≤ (fun i => l (.inr (.inl (.inr i)))) ⬝ᵥ y :=
        dotProduct_nonneg_of_nonneg (fun _ => hl _) hy
      simp [Fintype.sum_sum_type, a, L] at h
      rw [dotProduct_comm (y ᵥ* A)]
      simp only [dotProduct, q, r] at hu ⊢ h
      linarith
    have h1' : b ⬝ᵥ p - c ⬝ᵥ q = 1 := by
      simp [Fintype.sum_sum_type, d] at h1
      rw [dotProduct_comm b, dotProduct_comm c]
      simp only [dotProduct, p, q]
      linarith
    have hr0 : r = 0 := by
      have h₁ := hx hq
      have h₂ := hy hp
      rw [← dotProduct_mulVec] at h₂
      have : r * (b ⬝ᵥ p - c ⬝ᵥ q) ≤ 0 := by linarith
      rw [h1', mul_one] at this
      exact this.antisymm hr
    have h₁ : b ⬝ᵥ p ≤ 0 := by
      have := hx hx₀
      rw [hr0, zero_mul, dotProduct_comm] at this
      exact (dotProduct_le_dotProduct_of_nonneg_right hAx₀ hp).trans this
    have h₂ : 0 ≤ c ⬝ᵥ q := by
      have := hy hy₀
      rw [hr0, zero_mul] at this
      exact this.trans (dotProduct_le_dotProduct_of_nonneg_right hyA₀ hq)
    linarith

end Duality

end

end GameTheoryLib.MathlibExtras

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Bounds.Defs

import GameTheoryLib.MathlibExtras.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic optimization by completing the square

Pure algebraic completing-the-square identities and global optimality
characterizations for quadratic objectives `u ↦ u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c`
on finite coordinate spaces `m → ℝ`, with no game-theoretic semantics.

For a symmetric positive semidefinite Hessian `H`, global minimizers are
characterized by the linear stationarity equation `H *ᵥ uStar + b = 0`. When `H`
is positive definite, `uStar = -(H⁻¹ *ᵥ b)` is the unique global minimizer with
minimum value `c - b ⬝ᵥ H⁻¹ *ᵥ b`. Dual results characterize global maximizers
of concave quadratics `w ↦ -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c` and certify
unboundedness when curvature has the wrong sign in some direction.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Matrix

section AlgebraicIdentity

variable {m α : Type*} [Fintype m] [CommRing α]

/-- Completing the square around any stationary point `H *ᵥ uStar + b = 0` of a
symmetric quadratic objective. Works over any commutative ring without requiring
invertibility of `H`. -/
theorem complete_square_of_mulVec_add_eq_zero {H : Matrix m m α} (hH : H.IsSymm)
    {b uStar : m → α} (hstat : H *ᵥ uStar + b = 0) (c : α) (u : m → α) :
    u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c =
      (u - uStar) ⬝ᵥ H *ᵥ (u - uStar) + (c + b ⬝ᵥ uStar) := by
  have hHu : H *ᵥ uStar = -b := eq_neg_of_add_eq_zero_left hstat
  have hcomm : uStar ⬝ᵥ H *ᵥ u = u ⬝ᵥ H *ᵥ uStar := hH.dotProduct_mulVec_comm
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, hcomm, hHu, dotProduct_neg,
    dotProduct_comm u b, dotProduct_comm uStar b]
  ring

/-- Completing the square for a symmetric invertible matrix `H`, centered at
`uStar = -(H⁻¹ *ᵥ b)` with residual value `c - b ⬝ᵥ H⁻¹ *ᵥ b`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem complete_square [DecidableEq m] {H : Matrix m m α} (hH : H.IsSymm)
    (hunit : IsUnit H) (b : m → α) (c : α) (u : m → α) :
    u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c =
      (u + H⁻¹ *ᵥ b) ⬝ᵥ H *ᵥ (u + H⁻¹ *ᵥ b) + (c - b ⬝ᵥ H⁻¹ *ᵥ b) := by
  have hstat : H *ᵥ (-(H⁻¹ *ᵥ b)) + b = 0 := by
    rw [mulVec_neg, mulVec_inv_mulVec hunit, neg_add_cancel]
  simpa only [sub_neg_eq_add, dotProduct_neg, ← sub_eq_add_neg] using
    complete_square_of_mulVec_add_eq_zero hH hstat c u

/-- Evaluating a quadratic objective at `-(H⁻¹ *ᵥ b)` gives `c - b ⬝ᵥ H⁻¹ *ᵥ b`
whenever `H` is invertible. -/
theorem quadratic_eval_neg_inv_mulVec [DecidableEq m] {H : Matrix m m α}
    (hunit : IsUnit H) (b : m → α) (c : α) :
    (-(H⁻¹ *ᵥ b)) ⬝ᵥ H *ᵥ (-(H⁻¹ *ᵥ b)) + 2 * (b ⬝ᵥ (-(H⁻¹ *ᵥ b))) + c =
      c - b ⬝ᵥ H⁻¹ *ᵥ b := by
  rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, mulVec_inv_mulVec hunit,
    dotProduct_neg, dotProduct_comm (H⁻¹ *ᵥ b) b]
  ring

end AlgebraicIdentity

section RealOptimization

variable {m : Type*} [Fintype m]

private theorem nonneg_and_eq_zero_of_forall_quad_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t) : 0 ≤ a ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hne
    have hden : 0 < |a| + 1 := by positivity
    have ht := h (-b / (|a| + 1))
    have hval : a * (-b / (|a| + 1)) ^ 2 + 2 * b * (-b / (|a| + 1)) =
        b ^ 2 * (a - 2 * (|a| + 1)) / (|a| + 1) ^ 2 := by
      field_simp [hden.ne']
      ring
    rw [hval] at ht
    have hnum : b ^ 2 * (a - 2 * (|a| + 1)) < 0 := by
      have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      have hneg : a - 2 * (|a| + 1) < 0 := by
        have := le_abs_self a
        linarith [abs_nonneg a]
      exact mul_neg_of_pos_of_neg hsq hneg
    have hlt : b ^ 2 * (a - 2 * (|a| + 1)) / (|a| + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos hnum (sq_pos_of_pos hden)
    linarith
  refine ⟨?_, hb⟩
  simpa [hb] using h 1

private theorem exists_gt_quad_poly {a : ℝ} (ha : 0 < a) (b c B : ℝ) :
    ∃ t : ℝ, B < a * t ^ 2 + b * t + c := by
  let t : ℝ := max 1 ((|b| + |c| + |B| + 1) / a)
  refine ⟨t, ?_⟩
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hta : |b| + |c| + |B| + 1 ≤ a * t := by
    have hle : (|b| + |c| + |B| + 1) / a ≤ t := le_max_right _ _
    exact (div_le_iff₀' ha).mp hle
  have h1 : |c| + |B| + 1 ≤ a * t - |b| := by linarith
  have h2 : |c| + |B| + 1 ≤ t * (a * t - |b|) := by
    have hpos : 0 ≤ a * t - |b| := by linarith [abs_nonneg c, abs_nonneg B]
    nlinarith
  have h3 : -(|b| * t) ≤ b * t := by
    have := neg_abs_le b
    nlinarith
  have h4 : -|c| ≤ c := neg_abs_le c
  have h5 : B ≤ |B| := le_abs_self B
  nlinarith

private theorem quadratic_add_smul_sub {H : Matrix m m ℝ} (hH : H.IsSymm)
    (b uStar v : m → ℝ) (c t : ℝ) :
    ((uStar + t • v) ⬝ᵥ H *ᵥ (uStar + t • v) + 2 * (b ⬝ᵥ (uStar + t • v)) + c) -
      (uStar ⬝ᵥ H *ᵥ uStar + 2 * (b ⬝ᵥ uStar) + c) =
      (v ⬝ᵥ H *ᵥ v) * t ^ 2 + 2 * ((H *ᵥ uStar + b) ⬝ᵥ v) * t := by
  have hcomm : v ⬝ᵥ H *ᵥ uStar = uStar ⬝ᵥ H *ᵥ v := hH.dotProduct_mulVec_comm
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hcomm, dotProduct_comm (H *ᵥ uStar) v]
  ring

/-- A symmetric quadratic objective that admits a global minimizer on `m → ℝ` must
have a positive semidefinite Hessian. -/
theorem posSemidef_of_isGlobalMin_quadratic {H : Matrix m m ℝ} (hH : H.IsSymm)
    {b : m → ℝ} {c : ℝ} {uStar : m → ℝ}
    (hmin : ∀ u, uStar ⬝ᵥ H *ᵥ uStar + 2 * (b ⬝ᵥ uStar) + c ≤
      u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c) :
    H.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hH) fun v => ?_
  have hquad : ∀ t : ℝ, 0 ≤ (v ⬝ᵥ H *ᵥ v) * t ^ 2 + 2 * ((H *ᵥ uStar + b) ⬝ᵥ v) * t := by
    intro t
    rw [← quadratic_add_smul_sub hH b uStar v c t]
    exact sub_nonneg.mpr (hmin (uStar + t • v))
  simpa only [star_trivial] using (nonneg_and_eq_zero_of_forall_quad_nonneg hquad).1

/-- Every global minimizer of a symmetric quadratic objective on `m → ℝ` satisfies
the linear stationarity equation `H *ᵥ uStar + b = 0`. -/
theorem mulVec_add_eq_zero_of_isGlobalMin_quadratic {H : Matrix m m ℝ} (hH : H.IsSymm)
    {b : m → ℝ} {c : ℝ} {uStar : m → ℝ}
    (hmin : ∀ u, uStar ⬝ᵥ H *ᵥ uStar + 2 * (b ⬝ᵥ uStar) + c ≤
      u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c) :
    H *ᵥ uStar + b = 0 := by
  refine dotProduct_eq_zero _ fun v => ?_
  have hquad : ∀ t : ℝ, 0 ≤ (v ⬝ᵥ H *ᵥ v) * t ^ 2 + 2 * ((H *ᵥ uStar + b) ⬝ᵥ v) * t := by
    intro t
    rw [← quadratic_add_smul_sub hH b uStar v c t]
    exact sub_nonneg.mpr (hmin (uStar + t • v))
  exact (nonneg_and_eq_zero_of_forall_quad_nonneg hquad).2

/-- For a positive semidefinite matrix `H`, a vector globally minimizes the
quadratic objective `u ↦ u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c` if and only if it
satisfies the stationarity equation `H *ᵥ uStar + b = 0`. -/
theorem isGlobalMin_quadratic_iff_mulVec_add_eq_zero {H : Matrix m m ℝ} (hH : H.PosSemidef)
    {b : m → ℝ} {c : ℝ} {uStar : m → ℝ} :
    (∀ u, uStar ⬝ᵥ H *ᵥ uStar + 2 * (b ⬝ᵥ uStar) + c ≤
        u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c) ↔
      H *ᵥ uStar + b = 0 := by
  refine ⟨mulVec_add_eq_zero_of_isGlobalMin_quadratic hH.isHermitian.isSymm, fun hstat u => ?_⟩
  rw [complete_square_of_mulVec_add_eq_zero hH.isHermitian.isSymm hstat c u,
    complete_square_of_mulVec_add_eq_zero hH.isHermitian.isSymm hstat c uStar,
    sub_self, mulVec_zero, dotProduct_zero, zero_add]
  have hnonneg : 0 ≤ (u - uStar) ⬝ᵥ H *ᵥ (u - uStar) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (u - uStar)
  linarith

/-- Minimize a quadratic plus the pullback of a symmetric quadratic along
`u ↦ y + B u`. Only the combined curvature needs to be positive semidefinite. -/
theorem isGlobalMin_affine_quadratic_iff {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} {R : Matrix m m ℝ} {B : Matrix n m ℝ}
    (hP : P.IsSymm) (hH : (R + Bᵀ * P * B).PosSemidef) (c : ℝ) (y : n → ℝ) (u : m → ℝ) :
    (∀ v, c + u ⬝ᵥ R *ᵥ u + (y + B *ᵥ u) ⬝ᵥ P *ᵥ (y + B *ᵥ u) ≤
      c + v ⬝ᵥ R *ᵥ v + (y + B *ᵥ v) ⬝ᵥ P *ᵥ (y + B *ᵥ v)) ↔
      (R + Bᵀ * P * B) *ᵥ u + (Bᵀ * P) *ᵥ y = 0 := by
  have expand (v : m → ℝ) :
      c + v ⬝ᵥ R *ᵥ v + (y + B *ᵥ v) ⬝ᵥ P *ᵥ (y + B *ᵥ v) =
        v ⬝ᵥ (R + Bᵀ * P * B) *ᵥ v + 2 * (((Bᵀ * P) *ᵥ y) ⬝ᵥ v) + (c + y ⬝ᵥ P *ᵥ y) := by
    rw [dotProduct_comm ((Bᵀ * P) *ᵥ y) v]
    simp only [add_mulVec, ← mulVec_mulVec, mulVec_add, add_dotProduct, dotProduct_add,
      dotProduct_mulVec _ Bᵀ, vecMul_transpose, hP.dotProduct_mulVec_comm (x := y) (y := B *ᵥ v)]
    ring
  simp_rw [expand]
  exact isGlobalMin_quadratic_iff_mulVec_add_eq_zero hH

/-- For a positive definite matrix `H`, the value `c - b ⬝ᵥ H⁻¹ *ᵥ b` lower-bounds
the quadratic objective everywhere on `m → ℝ`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem min_le_quadratic_of_posDef [DecidableEq m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (b : m → ℝ) (c : ℝ) (u : m → ℝ) :
    c - b ⬝ᵥ H⁻¹ *ᵥ b ≤ u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c := by
  rw [complete_square hH.isHermitian.isSymm hH.isUnit b c u]
  have hnonneg : 0 ≤ (u + H⁻¹ *ᵥ b) ⬝ᵥ H *ᵥ (u + H⁻¹ *ᵥ b) := by
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (u + H⁻¹ *ᵥ b)
  linarith

/-- For a positive definite matrix `H`, any vector different from `-(H⁻¹ *ᵥ b)`
incurs strictly greater quadratic cost than `c - b ⬝ᵥ H⁻¹ *ᵥ b`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem min_lt_quadratic_of_posDef [DecidableEq m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (b : m → ℝ) (c : ℝ) {u : m → ℝ} (hu : u ≠ -(H⁻¹ *ᵥ b)) :
    c - b ⬝ᵥ H⁻¹ *ᵥ b < u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c := by
  rw [complete_square hH.isHermitian.isSymm hH.isUnit b c u]
  have hne : u + H⁻¹ *ᵥ b ≠ 0 := by
    intro hzero
    exact hu (eq_neg_of_add_eq_zero_left hzero)
  have hpos : 0 < (u + H⁻¹ *ᵥ b) ⬝ᵥ H *ᵥ (u + H⁻¹ *ᵥ b) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hne
  linarith

/-- For a positive definite matrix `H`, `uStar` is a global minimizer of
`u ↦ u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c` if and only if `uStar = -(H⁻¹ *ᵥ b)`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem isGlobalMin_quadratic_iff_eq_neg_inv_mulVec [DecidableEq m] {H : Matrix m m ℝ}
    (hH : H.PosDef) {b : m → ℝ} {c : ℝ} {uStar : m → ℝ} :
    (∀ u, uStar ⬝ᵥ H *ᵥ uStar + 2 * (b ⬝ᵥ uStar) + c ≤
        u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c) ↔
      uStar = -(H⁻¹ *ᵥ b) := by
  rw [isGlobalMin_quadratic_iff_mulVec_add_eq_zero hH.posSemidef, add_eq_zero_iff_eq_neg,
    mulVec_eq_iff_eq_inv_mulVec hH.isUnit, mulVec_neg]

/-- Every strictly convex quadratic objective (`H.PosDef`) has a unique global
minimizer on `m → ℝ`, namely `-(H⁻¹ *ᵥ b)`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem existsUnique_isGlobalMin_quadratic {H : Matrix m m ℝ}
    (hH : H.PosDef) (b : m → ℝ) (c : ℝ) :
    ∃! uStar : m → ℝ, ∀ u,
      uStar ⬝ᵥ H *ᵥ uStar + 2 * (b ⬝ᵥ uStar) + c ≤
        u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c := by
  classical
  refine ⟨-(H⁻¹ *ᵥ b), (isGlobalMin_quadratic_iff_eq_neg_inv_mulVec hH).mpr rfl,
    fun _ hu => (isGlobalMin_quadratic_iff_eq_neg_inv_mulVec hH).mp hu⟩

/-- Dual maximization criterion: for a positive semidefinite matrix `S`, `wStar`
globally maximizes `w ↦ -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c` if and only if
`S *ᵥ wStar = s`. -/
theorem isGlobalMax_neg_quadratic_iff_mulVec_eq {S : Matrix m m ℝ} (hS : S.PosSemidef)
    {s : m → ℝ} {c : ℝ} {wStar : m → ℝ} :
    (∀ w, -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c ≤
        -(wStar ⬝ᵥ S *ᵥ wStar) + 2 * (s ⬝ᵥ wStar) + c) ↔
      S *ᵥ wStar = s := by
  have hiff :
      (∀ w, -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c ≤
          -(wStar ⬝ᵥ S *ᵥ wStar) + 2 * (s ⬝ᵥ wStar) + c) ↔
        (∀ w, wStar ⬝ᵥ S *ᵥ wStar + 2 * ((-s) ⬝ᵥ wStar) + (-c) ≤
          w ⬝ᵥ S *ᵥ w + 2 * ((-s) ⬝ᵥ w) + (-c)) := by
    refine forall_congr' fun w => ?_
    simp only [neg_dotProduct]
    constructor <;> intro h <;> linarith
  rw [hiff, isGlobalMin_quadratic_iff_mulVec_add_eq_zero hS, ← sub_eq_add_neg, sub_eq_zero]

/-- Dual strict maximization criterion: for a positive definite matrix `S`, `wStar`
globally maximizes `w ↦ -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c` if and only if
`wStar = S⁻¹ *ᵥ s`. -/
theorem isGlobalMax_neg_quadratic_iff_eq_inv_mulVec [DecidableEq m] {S : Matrix m m ℝ}
    (hS : S.PosDef) {s : m → ℝ} {c : ℝ} {wStar : m → ℝ} :
    (∀ w, -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c ≤
        -(wStar ⬝ᵥ S *ᵥ wStar) + 2 * (s ⬝ᵥ wStar) + c) ↔
      wStar = S⁻¹ *ᵥ s := by
  rw [isGlobalMax_neg_quadratic_iff_mulVec_eq hS.posSemidef,
    mulVec_eq_iff_eq_inv_mulVec hS.isUnit]

/-- If `H` has a direction of negative curvature (`v ⬝ᵥ H *ᵥ v < 0`), then the
quadratic objective `u ↦ u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c` is unbounded below. -/
theorem not_bddBelow_quadratic_of_exists_neg {H : Matrix m m ℝ} {v : m → ℝ}
    (hv : v ⬝ᵥ H *ᵥ v < 0) (b : m → ℝ) (c : ℝ) :
    ¬ BddBelow (Set.range fun u : m → ℝ => u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c) := by
  rintro ⟨B, hB⟩
  obtain ⟨t, ht⟩ := exists_gt_quad_poly (neg_pos.mpr hv) (-(2 * (b ⬝ᵥ v))) (-c) (-B)
  have hle : B ≤ (t • v) ⬝ᵥ H *ᵥ (t • v) + 2 * (b ⬝ᵥ (t • v)) + c := hB ⟨t • v, rfl⟩
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hle
  nlinarith

/-- If `S` has a direction of negative curvature (`v ⬝ᵥ S *ᵥ v < 0`), then the
objective `w ↦ -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c` is unbounded above. -/
theorem not_bddAbove_neg_quadratic_of_exists_neg {S : Matrix m m ℝ} {v : m → ℝ}
    (hv : v ⬝ᵥ S *ᵥ v < 0) (s : m → ℝ) (c : ℝ) :
    ¬ BddAbove (Set.range fun w : m → ℝ => -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c) := by
  rintro ⟨B, hB⟩
  obtain ⟨t, ht⟩ := exists_gt_quad_poly (neg_pos.mpr hv) (2 * (s ⬝ᵥ v)) c B
  have hle : -((t • v) ⬝ᵥ S *ᵥ (t • v)) + 2 * (s ⬝ᵥ (t • v)) + c ≤ B := hB ⟨t • v, rfl⟩
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hle
  nlinarith

end RealOptimization

end

end GameTheoryLib.MathlibExtras

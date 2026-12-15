module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Feasible displacements in a finite Hilbert product

The inner product on `PiLp 2` sums the coordinate inner products. On a
Cartesian product one can test the sign of the sum one coordinate at a time.
-/

namespace GameTheoryLib

@[expose] public section

open scoped RealInnerProductSpace
open WithLp

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- A linear inequality on displacements from a point of a product set is
equivalent to one inequality per coordinate. The sets need no convexity. -/
theorem inner_sub_nonneg_on_pi_iff {s : ∀ i, Set (E i)} {x : PiLp 2 E}
    (hx : ∀ i, x i ∈ s i) (v : PiLp 2 E) :
    (∀ y : PiLp 2 E, (∀ i, y i ∈ s i) → 0 ≤ ⟪v, y - x⟫) ↔
      ∀ i, ∀ a ∈ s i, 0 ≤ ⟪v i, a - x i⟫ := by
  classical
  simp only [PiLp.inner_apply, PiLp.sub_apply]
  constructor
  · intro h i a ha
    let y : PiLp 2 E := toLp 2 (Function.update x.ofLp i a)
    have hy : ∀ j, y j ∈ s j :=
      (Function.forall_update_iff x.ofLp (fun j b => b ∈ s j)).mpr ⟨ha, fun j _ => hx j⟩
    have hsum := h y hy
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at hsum
    · simpa only [y, ofLp_toLp, Function.update_self] using hsum
    · intro j _ hji
      simp only [y, Function.update_of_ne hji, sub_self, inner_zero_right]
  · intro h y hy
    exact Finset.sum_nonneg fun i _ => h i (y i) (hy i)

end

end GameTheoryLib

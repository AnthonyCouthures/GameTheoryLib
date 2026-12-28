module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Filter.Extr

import GameTheoryLib.MathlibExtras.FirstOrder

/-!
# Feasible displacements in a finite Hilbert product

The inner product on `PiLp 2` sums the coordinate inner products. On a
Cartesian product one can test the sign of the sum one coordinate at a time.
For a concave function that is differentiable at a point, the same idea shows that
a maximum in each coordinate is a global maximum.
-/

namespace GameTheoryLib.MathlibExtras

public section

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

omit [Fintype ι] [∀ i, InnerProductSpace ℝ (E i)] in
/-- On a product set, a concave function that is differentiable at `x` is maximized
at `x` once no change of a single coordinate increases it. Differentiability is
needed: a concave function can have a kink that blocks every coordinate move. -/
theorem isMaxOn_pi_iff_forall_update [Finite ι] [DecidableEq ι]
    [∀ i, NormedSpace ℝ (E i)] {s : ∀ i, Set (E i)}
    {f : PiLp 2 E → ℝ} {x : PiLp 2 E} (hf : ConcaveOn ℝ {y | ∀ i, y i ∈ s i} f)
    (hx : ∀ i, x i ∈ s i) (hd : DifferentiableWithinAt ℝ f {y | ∀ i, y i ∈ s i} x) :
    IsMaxOn f {y | ∀ i, y i ∈ s i} x ↔
      ∀ i, ∀ a ∈ s i, f (toLp 2 (Function.update x.ofLp i a)) ≤ f x := by
  cases nonempty_fintype ι
  have hmem (i : ι) {a : E i} (ha : a ∈ s i) :
      ∀ j, toLp 2 (Function.update x.ofLp i a) j ∈ s j :=
    (Function.forall_update_iff x.ofLp (fun j b => b ∈ s j)).mpr ⟨ha, fun j _ => hx j⟩
  constructor
  · intro h i a ha
    exact h (hmem i ha)
  · intro h
    rw [isMaxOn_iff_fderiv_nonpos hf hx hd.hasFDerivWithinAt]
    intro y hy
    -- Points that differ from `x` in coordinate `i` only.
    have hslice (i : ι) : fderivWithin ℝ f {y | ∀ i, y i ∈ s i} x
        (toLp 2 (Function.update x.ofLp i (y i)) - x) ≤ 0 := by
      let t : Set (PiLp 2 E) := {z | (∀ j, z j ∈ s j) ∧ ∀ j ≠ i, z j = x j}
      have hts : t ⊆ {y | ∀ i, y i ∈ s i} := fun z hz => hz.1
      have ht : Convex ℝ t := by
        intro z hz w hw a b ha hb hab
        refine ⟨hf.1 hz.1 hw.1 ha hb hab, fun j hj => ?_⟩
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hz.2 j hj, hw.2 j hj,
          ← add_smul, hab, one_smul]
      have hmax : IsMaxOn f t x := by
        refine isMaxOn_iff.mpr fun z hz => ?_
        have hzx : z = toLp 2 (Function.update x.ofLp i (z i)) := by
          ext j
          rcases eq_or_ne j i with rfl | hj
          · simp
          · simp [hj, hz.2 j hj]
        rw [hzx]
        exact h i (z i) (hz.1 i)
      refine (isMaxOn_iff_fderiv_nonpos (hf.subset hts ht) ⟨hx, fun _ _ => rfl⟩
        (hd.hasFDerivWithinAt.mono hts)).mp hmax _ ⟨hmem i (hy i), fun j hj => ?_⟩
      simp [hj]
    have hsum : y - x = ∑ i, (toLp 2 (Function.update x.ofLp i (y i)) - x) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro i _ hij
        simp [hij.symm]
    rw [hsum, map_sum]
    exact Finset.sum_nonpos fun i _ => hslice i

end

end GameTheoryLib.MathlibExtras

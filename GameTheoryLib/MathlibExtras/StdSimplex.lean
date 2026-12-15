module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Weighted averages and simplex geometry

A convex combination attains the least or greatest possible average exactly
when each index with positive weight attains the corresponding extremum.
Only the support of the weights needs to be finite. For finite index types
we also describe the simplex as a convex set of weight vectors.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity

variable {ι R : Type*}

/-- On a finite index type, the simplex embeds as the intersection of the
coordinate half-spaces with the hyperplane of vectors summing to one. -/
theorem convex_range_weights [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (ι : Type*) [Finite ι] :
    Convex R (Set.range (fun p : StdSimplex R ι => (p.weights : ι → R))) := by
  let := Fintype.ofFinite ι
  rw [StdSimplex.range_toFun_comp_weights]
  refine (convex_iInter fun i => convex_halfSpace_ge ?_ 0).inter (convex_hyperplane ?_ 1)
  · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  · exact ⟨fun _ _ => Finset.sum_add_distrib, fun _ _ => by
      simp only [Pi.smul_apply, Finset.smul_sum]⟩

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]

private theorem iConvexComb_mono {p : StdSimplex R ι} {f g : ι → R}
    (h : ∀ i ∈ p.weights.support, f i ≤ g i) : p.iConvexComb f ≤ p.iConvexComb g := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.weights_nonneg i)

/-- A mixture minimizes the average of `f` iff every index in its support minimizes `f`. -/
theorem iConvexComb_min_iff (p : StdSimplex R ι) (f : ι → R) :
    (∀ q : StdSimplex R ι, p.iConvexComb f ≤ q.iConvexComb f) ↔
      ∀ i ∈ p.weights.support, ∀ j, f i ≤ f j := by
  constructor
  · intro h i hi j
    let m := p.iConvexComb f
    have hmin (k : ι) : m ≤ f k := by
      simpa only [iConvexComb_single] using h (.single k)
    suffices heq : m = f i from heq.ge.trans (hmin j)
    by_contra hne
    have hpos : 0 < p.weights i :=
      (p.weights_nonneg i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
    have hlt : p.iConvexComb (fun _ => m) < p.iConvexComb f := by
      simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
      exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hmin k) (p.weights_nonneg k))
        ⟨i, hi, mul_lt_mul_of_pos_left ((hmin i).lt_of_ne hne) hpos⟩
    rw [iConvexComb_const] at hlt
    exact lt_irrefl m hlt
  · intro h q
    calc
      p.iConvexComb f ≤ p.iConvexComb (fun _ => q.iConvexComb f) := by
        refine iConvexComb_mono fun i hi => ?_
        calc
          f i = q.iConvexComb (fun _ => f i) := (iConvexComb_const q _).symm
          _ ≤ q.iConvexComb f := iConvexComb_mono fun j _ => h i hi j
      _ = q.iConvexComb f := iConvexComb_const p _

/-- A mixture maximizes the average of `f` iff every index in its support maximizes `f`. -/
theorem iConvexComb_max_iff (p : StdSimplex R ι) (f : ι → R) :
    (∀ q : StdSimplex R ι, q.iConvexComb f ≤ p.iConvexComb f) ↔
      ∀ i ∈ p.weights.support, ∀ j, f j ≤ f i := by
  constructor
  · intro h i hi j
    let m := p.iConvexComb f
    have hmax (k : ι) : f k ≤ m := by
      simpa only [iConvexComb_single] using h (.single k)
    suffices heq : f i = m from (hmax j).trans heq.ge
    by_contra hne
    have hpos : 0 < p.weights i :=
      (p.weights_nonneg i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm
    have hlt : p.iConvexComb f < p.iConvexComb (fun _ => m) := by
      simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
      exact Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left (hmax k) (p.weights_nonneg k))
        ⟨i, hi, mul_lt_mul_of_pos_left ((hmax i).lt_of_ne hne) hpos⟩
    rw [iConvexComb_const] at hlt
    exact lt_irrefl m hlt
  · intro h q
    calc
      q.iConvexComb f ≤ q.iConvexComb (fun _ => p.iConvexComb f) := by
        refine iConvexComb_mono fun j _ => ?_
        calc
          f j = p.iConvexComb (fun _ => f j) := (iConvexComb_const p _).symm
          _ ≤ p.iConvexComb f := iConvexComb_mono fun i hi => h i hi j
      _ = p.iConvexComb f := iConvexComb_const q _

end Semiring

end

end GameTheoryLib

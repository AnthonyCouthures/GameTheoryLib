module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Weighted averages, independent products and simplex geometry

Independent products and mixtures of finitely supported distributions stay in
the standard simplex. A mixture on a dependent sum retains the branch index.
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

/-- The mass of a point in a mixture is the average of its conditional masses.
The index type and the outcome type may be different. -/
theorem weights_iConvexComb_apply {X : Type*} (p : StdSimplex R ι)
    (q : ι → StdSimplex R X) (x : X) :
    (p.iConvexComb q).weights x = p.iConvexComb fun i => (q i).weights x := by
  rw [iConvexComb_eq_sum p (fun i => (q i).weights x)]
  simp [iConvexComb, Finsupp.sum_mapDomain_index, add_smul, Finsupp.sum_apply]

/-- In a mixture that records the branch, each atom has exactly one source. -/
theorem weights_iConvexComb_sigma {X : ι → Type*} (p : StdSimplex R ι)
    (q : ∀ i, StdSimplex R (X i)) (i : ι) (x : X i) :
    (p.iConvexComb fun j => (q j).map (Sigma.mk j : X j → Σ k, X k)).weights ⟨i, x⟩ =
      p.weights i * (q i).weights x := by
  rw [weights_iConvexComb_apply, iConvexComb_eq_sum, Finsupp.sum_eq_single i]
  · rw [StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective sigma_mk_injective]
    rfl
  · intro j _ hji
    rw [StdSimplex.weights_map, Finsupp.mapDomain_of_notMem_range, smul_zero]
    rintro ⟨y, hy⟩
    exact hji (congrArg Sigma.fst hy)
  · exact fun _ => zero_smul _ _

private theorem iConvexComb_mono {p : StdSimplex R ι} {f g : ι → R}
    (h : ∀ i ∈ p.weights.support, f i ≤ g i) : p.iConvexComb f ≤ p.iConvexComb g := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.weights_nonneg i)

/-- Translating every entry translates its average by the same amount. -/
theorem iConvexComb_add_const (p : StdSimplex R ι) (f : ι → R) (c : R) :
    p.iConvexComb (fun i => f i + c) = p.iConvexComb f + c := by
  have hc := iConvexComb_const p c
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_add, Finset.sum_add_distrib] at hc ⊢
  rw [hc]

/-- Averaging preserves a uniform one-sided error bound on the support. -/
theorem iConvexComb_le_add (p : StdSimplex R ι) {f g : ι → R} {c : R}
    (h : ∀ i ∈ p.weights.support, f i ≤ g i + c) :
    p.iConvexComb f ≤ p.iConvexComb g + c :=
  (iConvexComb_mono (g := fun i => g i + c) h).trans_eq (iConvexComb_add_const p g c)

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

section Product

variable [CommSemiring R] [PartialOrder R]
  [Fintype ι] [DecidableEq ι] {X : ι → Type*}

/-- The joint law of finitely many independent draws, with arbitrary coordinate
types. Only the product of the supports needs to be enumerated. -/
noncomputable def independentProduct [IsOrderedRing R] (p : ∀ i, StdSimplex R (X i)) :
    StdSimplex R (∀ i, X i) where
  weights := Finsupp.onFinset (Fintype.piFinset fun i => (p i).weights.support)
    (fun x => ∏ i, (p i).weights (x i)) fun x hx =>
      Fintype.mem_piFinset.mpr fun i => Finsupp.mem_support_iff.mpr fun h =>
        hx (Finset.prod_eq_zero (Finset.mem_univ i) h)
  nonneg x := by
    exact Finset.prod_nonneg fun i _ => (p i).weights_nonneg (x i)
  total := by
    rw [Finsupp.sum_onFinset _ _ _ _ (by simp),
      ← Finset.prod_univ_sum _ (fun i a => (p i).weights a)]
    exact Finset.prod_eq_one fun i _ => (p i).total

@[simp]
theorem independentProduct_weights [IsOrderedRing R] (p : ∀ i, StdSimplex R (X i)) (x : ∀ i, X i) :
    (independentProduct p).weights x = ∏ i, (p i).weights (x i) := rfl

/-- Evaluate an independent product by summing over the product of the supports. -/
theorem iConvexComb_independentProduct [IsStrictOrderedRing R] (p : ∀ i, StdSimplex R (X i))
    (f : (∀ i, X i) → R) :
    (independentProduct p).iConvexComb f =
      ∑ x ∈ Fintype.piFinset (fun i => (p i).weights.support),
        (∏ i, (p i).weights (x i)) * f x := by
  rw [iConvexComb_eq_sum, independentProduct, Finsupp.sum_onFinset _ _ _ _ (by simp)]
  rfl

end Product

end

end GameTheoryLib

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

namespace GameTheoryLib.MathlibExtras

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

/-- With finitely many outcomes, an average is a finite sum over all of them. -/
theorem iConvexComb_eq_univ_sum [Fintype ι] (p : StdSimplex R ι) (f : ι → R) :
    p.iConvexComb f = ∑ i, p.weights i * f i := by
  simp [Finsupp.sum_fintype]

/-- The average of a function with at most one nonzero value. -/
theorem iConvexComb_ite [DecidableEq ι] (p : StdSimplex R ι) (i : ι) (c : R) :
    (p.iConvexComb fun j => if j = i then c else 0) = p.weights i * c := by
  rw [iConvexComb_eq_sum]
  simp +contextual [Finsupp.sum]

/-- Averages are monotone. Only the values on the support matter. -/
theorem iConvexComb_mono {p : StdSimplex R ι} {f g : ι → R}
    (h : ∀ i ∈ p.weights.support, f i ≤ g i) : p.iConvexComb f ≤ p.iConvexComb g := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (p.weights_nonneg i)

/-- The average of a sum is the sum of the averages. -/
theorem iConvexComb_add (p : StdSimplex R ι) (f g : ι → R) :
    (p.iConvexComb fun i => f i + g i) = p.iConvexComb f + p.iConvexComb g := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_add, Finset.sum_add_distrib]

/-- Translating every entry translates its average by the same amount. -/
theorem iConvexComb_add_const (p : StdSimplex R ι) (f : ι → R) (c : R) :
    p.iConvexComb (fun i => f i + c) = p.iConvexComb f + c := by
  rw [iConvexComb_add, iConvexComb_const]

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

/-- The total weight that a finitely supported law gives to a set of points. -/
noncomputable def eventWeight (p : StdSimplex R ι) (s : Set ι) : R :=
  p.iConvexComb (s.indicator fun _ => 1)

/-- Integrating over a set only involves the points of the support inside it. -/
theorem iConvexComb_indicator (p : StdSimplex R ι) (s : Set ι) [DecidablePred (· ∈ s)]
    (f : ι → R) :
    p.iConvexComb (s.indicator f) = ∑ x ∈ p.weights.support with x ∈ s, p.weights x * f x := by
  rw [iConvexComb_eq_sum, Finsupp.sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ s <;> simp [hx]

@[simp]
theorem eventWeight_univ (p : StdSimplex R ι) : eventWeight p Set.univ = 1 := by
  rw [eventWeight, Set.indicator_univ, iConvexComb_const]

/-- The weight of `p` at `i` is recovered by averaging the weights of point masses. -/
theorem iConvexComb_weights_single (p : StdSimplex R ι) (i : ι) :
    (p.iConvexComb fun j => (StdSimplex.single (R := R) j).weights i) = p.weights i := by
  rw [← weights_iConvexComb_apply, StdSimplex.iConvexComb_single]

end Semiring

section Conditioning

variable {K : Type*} [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]

open Classical in
/-- The law conditioned on a set. When the set has weight zero the law is
left unchanged, so that conditioning is defined for every set. -/
noncomputable def condOn (p : StdSimplex K ι) (s : Set ι) : StdSimplex K ι :=
  if hs : ∃ x ∈ s, p.weights x ≠ 0 then p.restrict s hs else p

/-- Averaging against the conditional law and rescaling by the weight of the
set integrates over the set. Both sides vanish when the set has weight zero. -/
theorem eventWeight_mul_iConvexComb_condOn (p : StdSimplex K ι) (s : Set ι) (f : ι → K) :
    eventWeight p s * (condOn p s).iConvexComb f = p.iConvexComb (s.indicator f) := by
  classical
  rw [eventWeight, iConvexComb_indicator, iConvexComb_indicator, condOn]
  split_ifs with hs
  · have hfilter : ∀ x ∈ p.weights.support.filter (· ∈ s),
        (p.weights.filter (· ∈ s)) x = p.weights x := fun x hx =>
      Finsupp.filter_apply_pos _ _ (Finset.mem_filter.mp hx).2
    have hsum : ((p.weights.filter (· ∈ s)).sum fun _ k => k) =
        ∑ x ∈ p.weights.support with x ∈ s, p.weights x := by
      rw [Finsupp.sum, Finsupp.support_filter]
      exact Finset.sum_congr rfl hfilter
    have hpos : ∑ x ∈ p.weights.support with x ∈ s, p.weights x ≠ 0 := by
      obtain ⟨x, hxs, hx⟩ := hs
      refine (Finset.sum_pos' (fun y _ => p.weights_nonneg y) ⟨x, ?_, ?_⟩).ne'
      · exact Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hx, hxs⟩
      · exact (p.weights_nonneg x).lt_of_ne' hx
    rw [iConvexComb_eq_sum, Finsupp.sum, StdSimplex.support_weights_restrict,
      StdSimplex.weights_restrict, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finsupp.smul_apply, hfilter x hx]
    simp only [mul_one, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  · have hempty : (p.weights.support.filter (· ∈ s)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hxs =>
        hs ⟨x, hxs, Finsupp.mem_support_iff.mp hx⟩
    rw [hempty, Finset.sum_empty, Finset.sum_empty, zero_mul]

/-- Bayes' rule: some distribution `q` is proportional to `p` times the likelihoods `L`. If all
likelihoods on the support of `p` are zero, every `q` satisfies the equation. -/
theorem exists_mul_iConvexComb_eq (p : StdSimplex K ι) {L : ι → K} (hL : ∀ i, 0 ≤ L i) :
    ∃ q : StdSimplex K ι, ∀ f : ι → K,
      p.iConvexComb L * q.iConvexComb f = p.iConvexComb fun i => L i * f i := by
  have hterm (i : ι) : 0 ≤ p.weights i * L i := mul_nonneg (p.weights_nonneg i) (hL i)
  have hsum (f : ι → K) : p.iConvexComb f = ∑ i ∈ p.weights.support, p.weights i * f i := by
    rw [iConvexComb_eq_sum]
    rfl
  rcases (Finset.sum_nonneg fun i (_ : i ∈ p.weights.support) => hterm i).eq_or_lt with h | h
  · refine ⟨p, fun f => ?_⟩
    have h₀ := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm i).mp h.symm
    rw [hsum L, ← h, zero_mul, hsum]
    exact (Finset.sum_eq_zero fun i hi => by rw [← mul_assoc, h₀ i hi, zero_mul]).symm
  · let c := ∑ i ∈ p.weights.support, p.weights i * L i
    let w : ι →₀ K := Finsupp.onFinset p.weights.support (fun i => c⁻¹ * (p.weights i * L i))
      fun i hi => by
        rw [Finsupp.mem_support_iff]
        rintro h'
        simp [h'] at hi
    have hw (g : ι → K → K) (hg : ∀ i, g i 0 = 0) :
        w.sum g = ∑ i ∈ p.weights.support, g i (c⁻¹ * (p.weights i * L i)) :=
      Finsupp.onFinset_sum _ hg
    have hw₀ : 0 ≤ w := fun i => mul_nonneg (inv_nonneg.mpr h.le) (hterm i)
    have hw₁ : (w.sum fun _ r => r) = 1 := by
      rw [hw _ fun _ => rfl, ← Finset.mul_sum]
      exact inv_mul_cancel₀ h.ne'
    refine ⟨⟨w, hw₀, hw₁⟩, fun f => ?_⟩
    · have hf := hw (fun i r => r • f i) fun _ => zero_smul _ _
      rw [hsum L, hsum, iConvexComb_eq_sum, hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul, mul_assoc]

end Conditioning

/-- Scalars factor out of averages. -/
theorem iConvexComb_const_mul [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (p : StdSimplex R ι) (c : R) (f : ι → R) :
    (p.iConvexComb fun i => c * f i) = c * p.iConvexComb f := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Averages respect differences. -/
theorem iConvexComb_sub [Ring R] [PartialOrder R] [IsStrictOrderedRing R] (p : StdSimplex R ι)
    (f g : ι → R) : (p.iConvexComb fun i => f i - g i) = p.iConvexComb f - p.iConvexComb g := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- Averages respect finite sums. -/
theorem iConvexComb_finsetSum [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {κ : Type*}
    (p : StdSimplex R ι) (s : Finset κ) (f : κ → ι → R) :
    (p.iConvexComb fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, p.iConvexComb (f k) := by
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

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

/-- Independent point masses give the point mass at the corresponding tuple. -/
theorem independentProduct_single [IsStrictOrderedRing R] (y : ∀ i, X i) :
    independentProduct (fun i => .single (y i)) = (.single y : StdSimplex R (∀ i, X i)) := by
  classical
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun z => ?_)
  simp [Finsupp.single_apply, Finset.prod_ite_zero, funext_iff]

/-- Evaluate an independent product by summing over the product of the supports. -/
theorem iConvexComb_independentProduct [IsStrictOrderedRing R] (p : ∀ i, StdSimplex R (X i))
    (f : (∀ i, X i) → R) :
    (independentProduct p).iConvexComb f =
      ∑ x ∈ Fintype.piFinset (fun i => (p i).weights.support),
        (∏ i, (p i).weights (x i)) * f x := by
  rw [iConvexComb_eq_sum, independentProduct, Finsupp.sum_onFinset _ _ _ _ (by simp)]
  rfl

/-- Under an independent product, a function of one coordinate is independent
of any quantity that ignores this coordinate. -/
theorem iConvexComb_independentProduct_mul [IsStrictOrderedRing R] (p : ∀ i, StdSimplex R (X i))
    (i : ι) (c : X i → R) (f : (∀ j, X j) → R) (hf : ∀ x b, f (Function.update x i b) = f x) :
    ((independentProduct p).iConvexComb fun x => c (x i) * f x) =
      (p i).iConvexComb c * (independentProduct p).iConvexComb f := by
  rw [iConvexComb_independentProduct, iConvexComb_independentProduct, iConvexComb_eq_sum,
    Finsupp.sum]
  simp only [smul_eq_mul]
  have hprod (x : ∀ j, X j) (b : X i) :
      ∏ j, (p j).weights (Function.update x i b j) =
        (p i).weights b * ∏ j ∈ Finset.univ.erase i, (p j).weights (x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hself (x : ∀ j, X j) :
      ∏ j, (p j).weights (x j) =
        (p i).weights (x i) * ∏ j ∈ Finset.univ.erase i, (p j).weights (x j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have swap (bx : X i × ∀ j, X j)
      (hbx : bx ∈ (p i).weights.support ×ˢ Fintype.piFinset fun j => (p j).weights.support) :
      (bx.2 i, Function.update bx.2 i bx.1) ∈
        (p i).weights.support ×ˢ Fintype.piFinset fun j => (p j).weights.support := by
    obtain ⟨hb, hx⟩ := Finset.mem_product.mp hbx
    rw [Fintype.mem_piFinset] at hx
    refine Finset.mem_product.mpr ⟨hx i, Fintype.mem_piFinset.mpr fun j => ?_⟩
    dsimp only
    by_cases hj : j = i
    · subst hj
      rwa [Function.update_self]
    · rw [Function.update_of_ne hj]
      exact hx j
  calc
    ∑ x ∈ Fintype.piFinset fun j => (p j).weights.support,
        (∏ j, (p j).weights (x j)) * (c (x i) * f x)
      = (∑ b ∈ (p i).weights.support, (p i).weights b) *
          ∑ x ∈ Fintype.piFinset fun j => (p j).weights.support,
            (∏ j, (p j).weights (x j)) * (c (x i) * f x) := by
        rw [show ∑ b ∈ (p i).weights.support, (p i).weights b = 1 from (p i).total, one_mul]
    _ = ∑ bx ∈ (p i).weights.support ×ˢ Fintype.piFinset fun j => (p j).weights.support,
          (p i).weights bx.1 * ((∏ j, (p j).weights (bx.2 j)) * (c (bx.2 i) * f bx.2)) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]
    _ = ∑ bx ∈ (p i).weights.support ×ˢ Fintype.piFinset fun j => (p j).weights.support,
          (p i).weights bx.1 * c bx.1 * ((∏ j, (p j).weights (bx.2 j)) * f bx.2) := by
        refine Finset.sum_nbij' (fun bx => (bx.2 i, Function.update bx.2 i bx.1))
          (fun bx => (bx.2 i, Function.update bx.2 i bx.1)) swap swap ?_ ?_ ?_
        · intro bx _
          simp
        · intro bx _
          simp
        · intro bx _
          dsimp only
          rw [hprod, hf, hself bx.2]
          ring
    _ = (∑ b ∈ (p i).weights.support, (p i).weights b * c b) *
          ∑ x ∈ Fintype.piFinset fun j => (p j).weights.support,
            (∏ j, (p j).weights (x j)) * f x := by
        rw [Finset.sum_mul_sum, Finset.sum_product]

/-- Resampling a single coordinate independently from its original marginal
leaves the expectation of any function under a product law unchanged. -/
theorem iConvexComb_independentProduct_resample [IsStrictOrderedRing R]
    (p : ∀ i, StdSimplex R (X i)) (i : ι) (f : (∀ j, X j) → R) :
    ((p i).iConvexComb fun a =>
      (independentProduct p).iConvexComb fun x => f (Function.update x i a)) =
      (independentProduct p).iConvexComb f := by
  classical
  have h (a : X i) :
      (p i).weights a * ((independentProduct p).iConvexComb fun x => f (Function.update x i a)) =
        (independentProduct p).iConvexComb fun x => if x i = a then f x else 0 := by
    rw [← iConvexComb_weights_single (p i) a, ← iConvexComb_independentProduct_mul p i
      (fun b => (StdSimplex.single (R := R) b).weights a)
      (fun x => f (Function.update x i a)) (by simp)]
    refine iConvexComb_congr fun x _ => ?_
    by_cases hx : x i = a
    · subst a
      simp
    · simp [hx, Ne.symm hx]
  rw [iConvexComb_eq_sum, Finsupp.sum]
  simp only [smul_eq_mul, h]
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hi : x i ∈ (p i).weights.support :=
    Finsupp.mem_support_iff.mpr fun he =>
      Finsupp.mem_support_iff.mp hx (Finset.prod_eq_zero (Finset.mem_univ i) he)
  rw [← Finset.mul_sum]
  simp [hi]

end Product

end

end GameTheoryLib.MathlibExtras

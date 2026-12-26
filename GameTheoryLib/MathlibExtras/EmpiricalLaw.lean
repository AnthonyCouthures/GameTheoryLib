module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The empirical law of independent draws

The empirical law of finitely many points gives each point the same weight.
Distances between laws are in the `ℓ¹` norm, the sum of the absolute differences
of the weights. This is twice the total variation distance.

For `n` independent draws from one law on `d` points, the expected distance
between the empirical law and this law is at most `√((d - 1) / n)`. The proof
only uses variances. If one of the draws has another law, the bound grows by at
most `2 / n`. The draws may be functions of independent variables with different
types, such as the positions of independent paths at one time.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

/-- The sum of the absolute differences of the weights. It is twice the total variation. -/
@[expose] noncomputable def l1Dist {Y : Type*} [Fintype Y] (p q : StdSimplex ℝ Y) : ℝ :=
  ∑ y, |p.weights y - q.weights y|

/-- The `ℓ¹` distance is nonnegative. -/
theorem l1Dist_nonneg {Y : Type*} [Fintype Y] (p q : StdSimplex ℝ Y) : 0 ≤ l1Dist p q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Two laws are at an `ℓ¹` distance of at most two. -/
theorem l1Dist_le_two {Y : Type*} [Fintype Y] (p q : StdSimplex ℝ Y) : l1Dist p q ≤ 2 := by
  calc l1Dist p q ≤ ∑ y, (p.weights y + q.weights y) := Finset.sum_le_sum fun y _ =>
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (p.weights_nonneg y),
          abs_of_nonneg (q.weights_nonneg y)])
    _ = 2 := by
      rw [Finset.sum_add_distrib, p.total_of_fintype, q.total_of_fintype]
      norm_num

/-- Two laws at distance zero are equal. -/
theorem eq_of_l1Dist_eq_zero {Y : Type*} [Fintype Y] {p q : StdSimplex ℝ Y}
    (h : l1Dist p q = 0) : p = q := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun y => sub_eq_zero.mp (abs_eq_zero.mp ?_))
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h y (Finset.mem_univ y)

/-- The `ℓ¹` distance is continuous in both laws. -/
theorem continuous_l1Dist {Y : Type*} [Fintype Y] :
    Continuous fun p : StdSimplex ℝ Y × StdSimplex ℝ Y => l1Dist p.1 p.2 :=
  continuous_finsetSum _ fun y _ => continuous_abs.comp
    (((StdSimplex.continuous_weights_apply ℝ y).comp continuous_fst).sub
      ((StdSimplex.continuous_weights_apply ℝ y).comp continuous_snd))

/-- A continuous function of the law is Lipschitz up to any positive error. -/
theorem exists_abs_sub_le_add_mul_l1Dist {Y : Type*} [Fintype Y] {f : StdSimplex ℝ Y → ℝ}
    (hf : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ), ∀ p q, |f p - f q| ≤ η + C * l1Dist p q := by
  let g (p : StdSimplex ℝ Y × StdSimplex ℝ Y) : ℝ := |f p.1 - f p.2|
  have hg : Continuous g :=
    continuous_abs.comp ((hf.comp continuous_fst).sub (hf.comp continuous_snd))
  have hK : IsCompact {p | η ≤ g p} := (isClosed_le continuous_const hg).isCompact
  rcases {p | η ≤ g p}.eq_empty_or_nonempty with h0 | h0
  · refine ⟨0, le_rfl, fun p q => ?_⟩
    have : (p, q) ∉ {p | η ≤ g p} := h0 ▸ Set.notMem_empty _
    rw [zero_mul, add_zero]
    exact (not_le.mp this).le
  · obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn h0 continuous_l1Dist.continuousOn
    obtain ⟨b, _, hmax⟩ := hK.exists_isMaxOn h0 hg.continuousOn
    have hpos : 0 < l1Dist a.1 a.2 := by
      refine (l1Dist_nonneg _ _).lt_of_ne fun h => ?_
      have : g a = 0 := by simp [g, eq_of_l1Dist_eq_zero h.symm]
      exact (hη.trans_le ha).ne' this
    have hC : 0 ≤ g b / l1Dist a.1 a.2 := div_nonneg (abs_nonneg _) hpos.le
    refine ⟨_, hC, fun p q => ?_⟩
    have hd := l1Dist_nonneg p q
    by_cases h : η ≤ g (p, q)
    · calc g (p, q) ≤ g b := hmax h
        _ = g b / l1Dist a.1 a.2 * l1Dist a.1 a.2 := (div_mul_cancel₀ _ hpos.ne').symm
        _ ≤ g b / l1Dist a.1 a.2 * l1Dist p q := mul_le_mul_of_nonneg_left (hmin h) hC
        _ ≤ _ := le_add_of_nonneg_left hη.le
    · exact (not_le.mp h).le.trans (le_add_of_nonneg_right (mul_nonneg hC hd))

/-- The law that gives each of finitely many points the same weight. -/
@[expose] noncomputable def empiricalLaw {ι Y : Type*} [Fintype ι] [Nonempty ι] (x : ι → Y) :
    StdSimplex ℝ Y :=
  StdSimplex.barycenter.map x

/-- The image of an empirical law is the empirical law of the images. -/
theorem map_empiricalLaw {ι Y Z : Type*} [Fintype ι] [Nonempty ι] (x : ι → Y) (g : Y → Z) :
    (empiricalLaw x).map g = empiricalLaw fun i => g (x i) :=
  StdSimplex.map_map ..

/-- An average under the empirical law is an arithmetic mean. -/
theorem iConvexComb_empiricalLaw {ι Y : Type*} [Fintype ι] [Nonempty ι] (x : ι → Y) (f : Y → ℝ) :
    (empiricalLaw x).iConvexComb f = (∑ i, f (x i)) / Fintype.card ι := by
  rw [empiricalLaw, iConvexComb_map, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp only [StdSimplex.weights_barycenter_apply, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

/-- The absolute value of an average is at most the average of the absolute values. -/
theorem abs_iConvexComb_le {ι : Type*} (p : StdSimplex ℝ ι) (f : ι → ℝ) :
    |p.iConvexComb f| ≤ p.iConvexComb fun i => |f i| := by
  refine abs_le.mpr ⟨?_, iConvexComb_mono fun i _ => le_abs_self _⟩
  have h : (p.iConvexComb fun i => -1 * f i) ≤ p.iConvexComb fun i => |f i| :=
    iConvexComb_mono fun i _ => by linarith [neg_abs_le (f i)]
  rw [iConvexComb_const_mul] at h
  linarith

/-- The square of an average is at most the average of the squares. -/
theorem sq_iConvexComb_le {ι : Type*} (p : StdSimplex ℝ ι) (f : ι → ℝ) :
    p.iConvexComb f ^ 2 ≤ p.iConvexComb fun i => f i ^ 2 := by
  let c := p.iConvexComb f
  have h : (p.iConvexComb fun i => 2 * c * f i) ≤ p.iConvexComb fun i => f i ^ 2 + c ^ 2 :=
    iConvexComb_mono fun i _ => by linarith [sq_nonneg (f i - c)]
  rw [iConvexComb_const_mul, iConvexComb_add_const] at h
  change c ^ 2 ≤ _
  change 2 * c * c ≤ _ at h
  linarith

private theorem iConvexComb_single_comp {α β : Type*} (q : StdSimplex ℝ α) (k : α → β) :
    (q.iConvexComb fun a => (.single (k a) : StdSimplex ℝ β)) = q.map k := by
  rw [← StdSimplex.iConvexComb_single (q.map k), iConvexComb_map]

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} (p : ∀ i, StdSimplex ℝ (Ω i))

/-- A function of one coordinate has the same average under the product law. -/
theorem iConvexComb_independentProduct_apply (i : ι) (f : Ω i → ℝ) :
    ((independentProduct p).iConvexComb fun x => f (x i)) = (p i).iConvexComb f := by
  have h := iConvexComb_independentProduct_mul p i f (fun _ => 1) fun _ _ => rfl
  simpa using h

/-- Independent centered variables are orthogonal, so the second moment of their sum is the
sum of their second moments. -/
theorem iConvexComb_sq_sum (s : Finset ι) (g : ∀ i, Ω i → ℝ)
    (hg : ∀ i ∈ s, (p i).iConvexComb (g i) = 0) :
    ((independentProduct p).iConvexComb fun x => (∑ i ∈ s, g i (x i)) ^ 2) =
      ∑ i ∈ s, (p i).iConvexComb fun ω => g i ω ^ 2 := by
  simp only [sq, Finset.sum_mul_sum, iConvexComb_finsetSum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact iConvexComb_independentProduct_apply p i fun ω => g i ω * g i ω
  · intro j _ hj
    rw [iConvexComb_independentProduct_mul p i (g i) (fun x => g j (x j)) fun x b => by
      rw [Function.update_of_ne hj], hg i hi, zero_mul]

/-- Under a product law, first draw coordinate `i`, then draw coordinate `j ≠ i`. -/
theorem iConvexComb_independentProduct_pair {i j : ι} (hij : j ≠ i) (f : Ω i → Ω j → ℝ) :
    ((independentProduct p).iConvexComb fun x => f (x i) (x j)) =
      (p i).iConvexComb fun a => (p j).iConvexComb (f a) := by
  rw [← iConvexComb_independentProduct_resample p i fun x => f (x i) (x j)]
  simp only [Function.update_self, Function.update_of_ne hij]
  exact iConvexComb_congr fun a _ => iConvexComb_independentProduct_apply p j (f a)

/-- If each coordinate is drawn in two steps, independently of the other coordinates, the
result is a product law. -/
theorem iConvexComb_independentProduct_kernel {Ψ : ι → Type*}
    (k : ∀ i, Ω i → StdSimplex ℝ (Ψ i)) :
    ((independentProduct p).iConvexComb fun x => independentProduct fun i => k i (x i)) =
      independentProduct fun i => (p i).iConvexComb (k i) := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun y => ?_)
  rw [weights_iConvexComb_apply, iConvexComb_independentProduct, independentProduct_weights]
  simp only [weights_iConvexComb_apply, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul,
    independentProduct_weights, ← Finset.prod_mul_distrib]
  exact (Finset.prod_univ_sum (fun i => (p i).weights.support)
    fun i a => (p i).weights a * (k i a).weights (y i)).symm

/-- Applying a function to each independent draw gives independent draws. -/
theorem map_independentProduct {Ψ : ι → Type*} (g : ∀ i, Ω i → Ψ i) :
    ((independentProduct p).map fun x i => g i (x i)) =
      independentProduct fun i => (p i).map (g i) := by
  have hsingle (y : ∀ i, Ψ i) : independentProduct (fun i => .single (y i)) =
      (.single y : StdSimplex ℝ (∀ i, Ψ i)) := by
    classical
    refine StdSimplex.weights_inj.mp (Finsupp.ext fun z => ?_)
    simp [Finsupp.single_apply, Finset.prod_ite_zero, funext_iff]
  have h := iConvexComb_independentProduct_kernel p fun i ω => .single (g i ω)
  simpa only [hsingle, iConvexComb_single_comp] using h

variable {Y : Type*} [Fintype Y] (f : ∀ i, Ω i → Y) {m : StdSimplex ℝ Y}

open Classical in
/-- The expected deviation of the counts of independent draws from one law on `d` points is
at most `√((d - 1) * n)`. With no draws both sides are zero. -/
theorem iConvexComb_sum_abs_count_le (s : Finset ι) (hf : ∀ i ∈ s, (p i).map (f i) = m) :
    ((independentProduct p).iConvexComb fun x =>
      ∑ y, |∑ i ∈ s, ((if f i (x i) = y then 1 else 0) - m.weights y)|) ≤
        √(((Fintype.card Y : ℝ) - 1) * s.card) := by
  let g (y : Y) (i : ι) (ω : Ω i) : ℝ := (if f i ω = y then 1 else 0) - m.weights y
  have hmean (y : Y) (i : ι) (hi : i ∈ s) :
      ((p i).iConvexComb fun ω => if f i ω = y then (1 : ℝ) else 0) = m.weights y := by
    rw [← hf i hi, ← iConvexComb_weights_single, iConvexComb_map]
    exact iConvexComb_congr fun ω _ => by simp [Finsupp.single_apply]
  have hzero (y : Y) (i : ι) (hi : i ∈ s) : (p i).iConvexComb (g y i) = 0 := by
    simp only [g]
    rw [iConvexComb_sub, hmean y i hi, iConvexComb_const, sub_self]
  have hsq (y : Y) (i : ι) (hi : i ∈ s) :
      ((p i).iConvexComb fun ω => g y i ω ^ 2) = m.weights y - m.weights y ^ 2 := by
    have h (ω : Ω i) : g y i ω ^ 2 =
        (1 - 2 * m.weights y) * (if f i ω = y then 1 else 0) + m.weights y ^ 2 := by
      simp only [g]
      split_ifs <;> ring
    simp only [h]
    rw [iConvexComb_add_const, iConvexComb_const_mul, hmean y i hi]
    ring
  refine Real.le_sqrt_of_sq_le ((sq_iConvexComb_le _ _).trans ?_)
  calc ((independentProduct p).iConvexComb fun x => (∑ y, |∑ i ∈ s, g y i (x i)|) ^ 2)
      ≤ (independentProduct p).iConvexComb fun x =>
          (Fintype.card Y : ℝ) * ∑ y, (∑ i ∈ s, g y i (x i)) ^ 2 :=
        iConvexComb_mono fun x _ => by
          simpa only [sq_abs, Finset.card_univ] using sq_sum_le_card_mul_sum_sq
            (s := Finset.univ) (f := fun y => |∑ i ∈ s, g y i (x i)|)
    _ = Fintype.card Y * (s.card * (1 - ∑ y, m.weights y ^ 2)) := by
        rw [iConvexComb_const_mul, iConvexComb_finsetSum]
        congr 1
        rw [Finset.sum_congr rfl fun y _ => (iConvexComb_sq_sum p s (g y) (hzero y)).trans
          (Finset.sum_congr rfl (hsq y))]
        simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
          m.total_of_fintype]
    _ ≤ (Fintype.card Y - 1) * s.card := by
        have h : 1 ≤ (Fintype.card Y : ℝ) * ∑ y, m.weights y ^ 2 := by
          simpa [m.total_of_fintype] using
            sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun y => m.weights y)
        linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) s.card)]

variable [Nonempty ι]

omit [DecidableEq ι] in
open Classical in
private theorem l1Dist_empiricalLaw (x : ι → Y) (m : StdSimplex ℝ Y) :
    l1Dist (empiricalLaw x) m =
      (∑ y, |∑ i, ((if x i = y then 1 else 0) - m.weights y)|) / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [l1Dist, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← abs_of_pos hn, ← abs_div, ← iConvexComb_weights_single,
    iConvexComb_empiricalLaw, Finset.sum_sub_distrib, sub_div]
  simp [Finsupp.single_apply, hn.ne']

/-- The empirical law of `n` independent draws from one law on `d` points is on average at
`ℓ¹` distance at most `√((d - 1) / n)` from this law. -/
theorem iConvexComb_l1Dist_empiricalLaw_le (hf : ∀ i, (p i).map (f i) = m) :
    ((independentProduct p).iConvexComb fun x => l1Dist (empiricalLaw fun i => f i (x i)) m) ≤
      √(((Fintype.card Y : ℝ) - 1) / Fintype.card ι) := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h := iConvexComb_sum_abs_count_le p f Finset.univ fun i _ => hf i
  simp only [l1Dist_empiricalLaw, div_eq_inv_mul]
  rw [iConvexComb_const_mul]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)).trans_eq ?_
  rw [Finset.card_univ, ← div_eq_inv_mul, ← div_eq_inv_mul, div_eq_iff hn.ne',
    ← Real.sqrt_sq hn.le, ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hn.le]
  congr 1
  field_simp

/-- If one of the draws may have another law, the bound grows by at most `2 / n`. This draw
is still independent of the others. -/
theorem iConvexComb_l1Dist_empiricalLaw_le_of_ne (i : ι) (hf : ∀ j ≠ i, (p j).map (f j) = m) :
    ((independentProduct p).iConvexComb fun x => l1Dist (empiricalLaw fun j => f j (x j)) m) ≤
      √(((Fintype.card Y : ℝ) - 1) / Fintype.card ι) + 2 / Fintype.card ι := by
  classical
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h := iConvexComb_sum_abs_count_le p f (Finset.univ.erase i) fun j hj =>
    hf j (Finset.ne_of_mem_erase hj)
  let R (x : ∀ j, Ω j) : ℝ := ∑ y, |∑ j ∈ Finset.univ.erase i,
    ((if f j (x j) = y then 1 else 0) - m.weights y)|
  have hpoint (x : ∀ j, Ω j) : l1Dist (empiricalLaw fun j => f j (x j)) m ≤
      (Fintype.card ι : ℝ)⁻¹ * (R x + 2) := by
    rw [l1Dist_empiricalLaw, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn.le)
    have htwo : ∑ y, |(if f i (x i) = y then (1 : ℝ) else 0) - m.weights y| ≤ 2 := by
      simpa [l1Dist, Finsupp.single_apply] using l1Dist_le_two (.single (f i (x i))) m
    refine le_trans ?_ (add_le_add_right htwo (R x))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact abs_add_le _ _
  refine (iConvexComb_mono fun x _ => hpoint x).trans ?_
  rw [iConvexComb_const_mul, iConvexComb_add_const, mul_add, ← div_eq_inv_mul, ← div_eq_inv_mul]
  refine add_le_add_left ((div_le_div_of_nonneg_right h hn.le).trans ?_) _
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_le_univ _
  rw [div_le_iff₀ hn]
  rcases (Nat.zero_le (Fintype.card Y)).eq_or_lt with h0 | h0
  · have : IsEmpty Y := Fintype.card_eq_zero_iff.mp h0.symm
    exact isEmptyElim (f i (Classical.choice (p i).nonempty))
  have hd : (0 : ℝ) ≤ Fintype.card Y - 1 := sub_nonneg.mpr (by exact_mod_cast h0)
  calc √(((Fintype.card Y : ℝ) - 1) * (Finset.univ.erase i).card)
      ≤ √(((Fintype.card Y : ℝ) - 1) * Fintype.card ι) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcard hd)
    _ = √(((Fintype.card Y : ℝ) - 1) / Fintype.card ι) * Fintype.card ι := by
        rw [← Real.sqrt_sq hn.le, ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hn.le]
        congr 1
        field_simp

end Product

end

end GameTheoryLib.MathlibExtras

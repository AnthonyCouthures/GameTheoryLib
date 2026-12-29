module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.SaddlePoint

import GameTheoryLib.MathlibExtras.FirstOrder
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lagrangian duality for convex problems

Minimize a convex function `f` over the points `x` of a convex set `S` with `g i x ≤ 0` for
finitely many convex functions `g i`. A vector of multipliers `l ≥ 0` gives the Lagrangian
`f x + ∑ i, l i * g i x`, which is at most `f x` at every feasible point.

Under Slater's condition, some point of `S` satisfies all constraints strictly. Then the multipliers
can be chosen such that the Lagrangian has the same infimum over `S` as `f` has over the feasible
points. So the constraints can be replaced by prices. The proof separates a point from an open
convex set, and `S` can lie in any real vector space without topology.

For differentiable functions this gives the Karush–Kuhn–Tucker conditions on `S`. In all results,
the direction from multipliers to minimizers needs neither Slater's condition nor, before
derivatives appear, convexity.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Set

section Lagrangian

variable {E ι : Type*} [Fintype ι] {S : Set E} {f : E → ℝ} {g : ι → E → ℝ}

/-- At a feasible point, the Lagrangian is at most the objective.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.1.3. -/
theorem add_sum_mul_le_of_feasible {l : ι → ℝ} (hl : 0 ≤ l) {x : E} (hx : ∀ i, g i x ≤ 0) :
    f x + ∑ i, l i * g i x ≤ f x :=
  add_le_of_nonpos_right (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i) (hx i))

/-- A feasible point that minimizes the Lagrangian for some multipliers, and has multiplier zero
for every slack constraint, solves the constrained problem. Nothing has to be convex. -/
theorem isMinOn_of_isMinOn_add_sum_mul {l : ι → ℝ} (hl : 0 ≤ l) {x : E}
    (hc : ∀ i, l i * g i x = 0) (hmin : IsMinOn (fun y => f y + ∑ i, l i * g i y) S x) :
    IsMinOn f {y ∈ S | ∀ i, g i y ≤ 0} x := by
  refine isMinOn_iff.mpr fun y hy => ?_
  have h := isMinOn_iff.mp hmin y hy.1
  simp only [hc, Finset.sum_const_zero, add_zero] at h
  exact h.trans (add_sum_mul_le_of_feasible hl hy.2)

/-- The point `x` of `S` and the multipliers `l` are a saddle point of the Lagrangian if and only if
`x` is feasible, only binding constraints have a positive multiplier, and `x` minimizes the
Lagrangian over `S`.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.4.2. -/
theorem isSaddlePointOn_add_sum_mul_iff {l : ι → ℝ} (hl : 0 ≤ l) {x : E} (hx : x ∈ S) :
    IsSaddlePointOn S {l | 0 ≤ l} (fun y (l : ι → ℝ) => f y + ∑ i, l i * g i y) x l ↔
      (∀ i, g i x ≤ 0) ∧ (∀ i, l i * g i x = 0) ∧
        IsMinOn (fun y => f y + ∑ i, l i * g i y) S x := by
  classical
  constructor
  · intro h
    have hle (l' : ι → ℝ) (hl' : 0 ≤ l') : ∑ i, l' i * g i x ≤ ∑ i, l i * g i x :=
      le_of_add_le_add_left (h x hx l' hl')
    have hg (i : ι) : g i x ≤ 0 := by
      have := hle (l + Pi.single i 1) (add_nonneg hl (Pi.single_nonneg.mpr zero_le_one))
      simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using this
    have h0 : ∑ i, l i * g i x = 0 :=
      le_antisymm (Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hl i) (hg i))
        (by simpa using hle 0 le_rfl)
    refine ⟨hg, fun i => ?_, isMinOn_iff.mpr fun y hy => h y hy l hl⟩
    exact (Finset.sum_eq_zero_iff_of_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hl i) (hg i)).mp h0 i (Finset.mem_univ i)
  · rintro ⟨hg, hc, hmin⟩ y hy l' hl'
    refine (add_sum_mul_le_of_feasible hl' hg).trans ?_
    simpa [hc] using isMinOn_iff.mp hmin y hy

/-- If the Lagrangian for `l` is at least `v` on `S`, then a point that satisfies the constraints
bounds the multipliers. At a Slater point `z`, every `l i` is at most `(f z - v) / -g i z`. -/
theorem mul_neg_le_sub_of_forall_le {l : ι → ℝ} (hl : 0 ≤ l) {v : ℝ}
    (hv : ∀ x ∈ S, v ≤ f x + ∑ i, l i * g i x) {z : E} (hz : z ∈ S) (hgz : ∀ i, g i z ≤ 0)
    (i : ι) : l i * -g i z ≤ f z - v := by
  have h := Finset.single_le_sum (f := fun j => l j * -g j z)
    (fun j _ => mul_nonneg (hl j) (neg_nonneg.mpr (hgz j))) (Finset.mem_univ i)
  simp only [mul_neg, Finset.sum_neg_distrib] at h ⊢
  linarith [hv z hz]

end Lagrangian

section Slater

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] {S : Set E} {f : E → ℝ}
  {g : ι → E → ℝ}

/-- **Lagrange multipliers for convex problems**. Suppose that some point of `S` satisfies all
constraints strictly, and that `f` is at least `v` at every feasible point. Then some multipliers
make the Lagrangian at least `v` on all of `S`.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.3.2. -/
theorem exists_multipliers_of_slater (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hs : ∃ x ∈ S, ∀ i, g i x < 0) {v : ℝ} (hv : ∀ x ∈ S, (∀ i, g i x ≤ 0) → v ≤ f x) :
    ∃ l : ι → ℝ, 0 ≤ l ∧ ∀ x ∈ S, v ≤ f x + ∑ i, l i * g i x := by
  classical
  -- The values strictly above those that a point of `S` reaches.
  let A : Set ((ι → ℝ) × ℝ) := {p | ∃ x ∈ S, (∀ i, g i x < p.1 i) ∧ f x < p.2}
  have hAo : IsOpen A := by
    have : A = ⋃ x ∈ S, {p | (∀ i, g i x < p.1 i) ∧ f x < p.2} := by
      ext
      simp [A, and_left_comm]
    rw [this]
    refine isOpen_biUnion fun x _ => ?_
    have h (i : ι) : IsOpen {p : (ι → ℝ) × ℝ | g i x < p.1 i} :=
      isOpen_lt continuous_const (by fun_prop)
    simp only [ofPred_and, ofPred_forall]
    exact (isOpen_iInter_of_finite h).inter (isOpen_lt continuous_const continuous_snd)
  have hAc : Convex ℝ A := by
    rintro p ⟨x, hx, hxg, hxf⟩ q ⟨y, hy, hyg, hyf⟩ a b ha hb hab
    have key {s t s' t' : ℝ} (h : s < s') (h' : t < t') : a * s + b * t < a * s' + b * t' := by
      rcases ha.eq_or_lt with rfl | ha
      · have : b = 1 := by linarith
        simpa [this] using h'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
          (mul_le_mul_of_nonneg_left h'.le hb)
    exact ⟨a • x + b • y, hf.1 hx hy ha hb hab,
      fun i => ((hg i).2 hx hy ha hb hab).trans_lt (key (hxg i) (hyg i)),
      (hf.2 hx hy ha hb hab).trans_lt (key hxf hyf)⟩
  have hv' : ((0 : ι → ℝ), v) ∉ A := fun ⟨x, hx, hxg, hxf⟩ =>
    (hv x hx fun i => (hxg i).le).not_gt hxf
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hAc hAo hv'
  let m (i : ι) : ℝ := φ (Pi.single i 1, 0)
  let k : ℝ := φ (0, 1)
  have hφ' (u : ι → ℝ) (t : ℝ) : φ (u, t) = ∑ i, u i * m i + t * k := by
    have hu : (u, t) =
        ∑ i, u i • ((Pi.single i 1 : ι → ℝ), (0 : ℝ)) + t • ((0 : ι → ℝ), (1 : ℝ)) := by
      refine Prod.ext (funext fun j => ?_) ?_
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [hu, map_add, map_sum, map_smul]
    simp only [map_smul, smul_eq_mul, m, k]
  have hφA {u : ι → ℝ} {t : ℝ} (h : (u, t) ∈ A) : v * k < ∑ i, u i * m i + t * k := by
    simpa [hφ'] using hφ _ h
  obtain ⟨z, hz, hgz⟩ := hs
  have hzA {u : ι → ℝ} (hu : 0 ≤ u) {t : ℝ} (ht : f z < t) : (u, t) ∈ A :=
    ⟨z, hz, fun i => (hgz i).trans_le (hu i), ht⟩
  have hk : 0 < k := by
    have h := hφA (hzA le_rfl (lt_add_of_pos_of_le one_pos (le_max_left (f z) v)))
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at h
    have h' : 0 < (1 + max (f z) v - v) * k := by linarith
    exact pos_of_mul_pos_right h' (by linarith [le_max_right (f z) v])
  have hm (i : ι) : 0 ≤ m i := by
    by_contra! hm
    -- Otherwise the values would be unbounded below when `u i` grows.
    let s : ℝ := (|(f z + 1 - v) * k|) / -m i
    have hs : 0 ≤ s := div_nonneg (abs_nonneg _) (neg_nonneg.mpr hm.le)
    have h := hφA (hzA (u := Pi.single i s) (Pi.single_nonneg.mpr hs) (lt_add_one (f z)))
    have hsm : s * m i = -|(f z + 1 - v) * k| := by
      simp only [s, div_neg, neg_mul]
      rw [div_mul_cancel₀ _ hm.ne]
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      hsm] at h
    linarith [le_abs_self ((f z + 1 - v) * k)]
  refine ⟨fun i => m i / k, fun i => div_nonneg (hm i) hk.le, fun x hx => ?_⟩
  have hle : v * k ≤ ∑ i, g i x * m i + f x * k := by
    refine le_of_forall_pos_lt_add fun e he => ?_
    have hc : 0 < ∑ i, m i + k := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hm i) hk
    have hd : 0 < e / (∑ i, m i + k) := div_pos he hc
    have h := hφA (u := fun i => g i x + e / (∑ i, m i + k)) (t := f x + e / (∑ i, m i + k))
      ⟨x, hx, fun i => lt_add_of_pos_right _ hd, lt_add_of_pos_right _ hd⟩
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    have he' : e / (∑ i, m i + k) * ∑ i, m i + e / (∑ i, m i + k) * k = e := by
      rw [← mul_add, div_mul_cancel₀ _ hc.ne']
    linarith
  have hsum : ∑ i, m i / k * g i x = (∑ i, g i x * m i) / k := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum, ← sub_nonneg]
  have : f x + (∑ i, g i x * m i) / k - v = (∑ i, g i x * m i + f x * k - v * k) / k := by
    rw [sub_div, add_div, mul_div_cancel_right₀ _ hk.ne', mul_div_cancel_right₀ _ hk.ne']
    ring
  rw [this]
  exact div_nonneg (by linarith) hk.le

/-- **Strong duality**. Under Slater's condition, the infimum of a convex problem that is bounded
below is the largest lower bound that a Lagrangian gives, and some multipliers attain it.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.2.3 and §5.3.2. -/
theorem isGreatest_sInf_of_slater (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hs : ∃ x ∈ S, ∀ i, g i x < 0) (hb : BddBelow (f '' {x ∈ S | ∀ i, g i x ≤ 0})) :
    IsGreatest {v | ∃ l : ι → ℝ, 0 ≤ l ∧ ∀ x ∈ S, v ≤ f x + ∑ i, l i * g i x}
      (sInf (f '' {x ∈ S | ∀ i, g i x ≤ 0})) := by
  constructor
  · exact exists_multipliers_of_slater hf hg hs fun x hx hgx => csInf_le hb ⟨x, ⟨hx, hgx⟩, rfl⟩
  · rintro v ⟨l, hl, hv⟩
    obtain ⟨z, hz, hgz⟩ := hs
    refine le_csInf ⟨f z, z, ⟨hz, fun i => (hgz i).le⟩, rfl⟩ ?_
    rintro _ ⟨x, ⟨hx, hgx⟩, rfl⟩
    exact (hv x hx).trans (add_sum_mul_le_of_feasible hl hgx)

/-- Under Slater's condition, a feasible point solves the convex problem if and only if it
minimizes the Lagrangian over `S` for some multipliers that vanish for every slack constraint.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.5.2. -/
theorem isMinOn_iff_exists_multipliers (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hs : ∃ x ∈ S, ∀ i, g i x < 0) {x : E} (hx : x ∈ S) (hgx : ∀ i, g i x ≤ 0) :
    IsMinOn f {y ∈ S | ∀ i, g i y ≤ 0} x ↔ ∃ l : ι → ℝ, 0 ≤ l ∧ (∀ i, l i * g i x = 0) ∧
      IsMinOn (fun y => f y + ∑ i, l i * g i y) S x := by
  constructor
  · intro h
    obtain ⟨l, hl, hv⟩ := exists_multipliers_of_slater hf hg hs fun y hy hgy =>
      isMinOn_iff.mp h y ⟨hy, hgy⟩
    have hnp (i : ι) (_ : i ∈ Finset.univ) : l i * g i x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hl i) (hgx i)
    have h0 : ∑ i, l i * g i x = 0 := (Finset.sum_nonpos hnp).antisymm (by linarith [hv x hx])
    refine ⟨l, hl, fun i => (Finset.sum_eq_zero_iff_of_nonpos hnp).mp h0 i (Finset.mem_univ i),
      isMinOn_iff.mpr fun y hy => ?_⟩
    simpa only [h0, add_zero] using hv y hy
  · rintro ⟨l, hl, hc, hmin⟩
    exact isMinOn_of_isMinOn_add_sum_mul hl hc hmin

/-- **Kuhn–Tucker saddle point theorem**. Under Slater's condition, a point of `S` is feasible and
solves the convex problem if and only if it belongs to a saddle point of the Lagrangian.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.4.2. -/
theorem isMinOn_iff_exists_isSaddlePointOn (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hs : ∃ x ∈ S, ∀ i, g i x < 0) {x : E} (hx : x ∈ S) :
    ((∀ i, g i x ≤ 0) ∧ IsMinOn f {y ∈ S | ∀ i, g i y ≤ 0} x) ↔ ∃ l : ι → ℝ, 0 ≤ l ∧
      IsSaddlePointOn S {l | 0 ≤ l} (fun y (l : ι → ℝ) => f y + ∑ i, l i * g i y) x l := by
  constructor
  · rintro ⟨hgx, hmin⟩
    obtain ⟨l, hl, hc, h⟩ := (isMinOn_iff_exists_multipliers hf hg hs hx hgx).mp hmin
    exact ⟨l, hl, (isSaddlePointOn_add_sum_mul_iff hl hx).mpr ⟨hgx, hc, h⟩⟩
  · rintro ⟨l, hl, h⟩
    obtain ⟨hgx, hc, h⟩ := (isSaddlePointOn_add_sum_mul_iff hl hx).mp h
    exact ⟨hgx, isMinOn_of_isMinOn_add_sum_mul hl hc h⟩

end Slater

section Derivative

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {S : Set E}
  {f : E → ℝ} {g : ι → E → ℝ} {f' : E →L[ℝ] ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}

private theorem isMinOn_add_sum_mul_iff (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hx : x ∈ S) (hf' : HasFDerivWithinAt f f' S x) (hg' : ∀ i, HasFDerivWithinAt (g i) (g' i) S x)
    {l : ι → ℝ} (hl : 0 ≤ l) :
    IsMinOn (fun y => f y + ∑ i, l i * g i y) S x ↔
      ∀ y ∈ S, 0 ≤ (f' + ∑ i, l i • g' i) (y - x) := by
  have hc : ConvexOn ℝ S fun y => f y + ∑ i, l i * g i y := by
    refine ⟨hf.1, fun y hy z hz a b ha hb hab => ?_⟩
    have h := add_le_add (hf.2 hy hz ha hb hab) (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left ((hg i).2 hy hz ha hb hab) (hl i))
    refine h.trans_eq ?_
    simp only [smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mul_left_comm (l _)]
    ring
  have hd : HasFDerivWithinAt (fun y => f y + ∑ i, l i * g i y) (f' + ∑ i, l i • g' i) S x :=
    hf'.add (HasFDerivWithinAt.fun_sum fun i _ => (hg' i).const_mul (l i))
  have h := isMaxOn_iff_fderiv_nonpos hc.neg hx hd.neg
  simpa only [isMaxOn_iff, isMinOn_iff, Pi.neg_apply, neg_le_neg_iff, neg_apply, neg_nonpos] using h

/-- **Karush–Kuhn–Tucker conditions** for a convex problem on a convex set `S`. Under Slater's
condition, a feasible point is optimal if and only if there are multipliers that vanish for every
slack constraint, such that the derivative of the Lagrangian is nonnegative in all directions
into `S`.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.5.3. -/
theorem isMinOn_iff_exists_fderiv_nonneg (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hs : ∃ x ∈ S, ∀ i, g i x < 0) (hx : x ∈ S) (hgx : ∀ i, g i x ≤ 0)
    (hf' : HasFDerivWithinAt f f' S x) (hg' : ∀ i, HasFDerivWithinAt (g i) (g' i) S x) :
    IsMinOn f {y ∈ S | ∀ i, g i y ≤ 0} x ↔ ∃ l : ι → ℝ, 0 ≤ l ∧ (∀ i, l i * g i x = 0) ∧
      ∀ y ∈ S, 0 ≤ (f' + ∑ i, l i • g' i) (y - x) := by
  rw [isMinOn_iff_exists_multipliers hf hg hs hx hgx]
  exact exists_congr fun l => and_congr_right fun hl => and_congr_right fun _ =>
    isMinOn_add_sum_mul_iff hf hg hx hf' hg' hl

/-- The Karush–Kuhn–Tucker conditions are sufficient for a convex problem, also without Slater's
condition.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.5.3. -/
theorem isMinOn_of_fderiv_nonneg (hf : ConvexOn ℝ S f) (hg : ∀ i, ConvexOn ℝ S (g i))
    (hx : x ∈ S) (hf' : HasFDerivWithinAt f f' S x)
    (hg' : ∀ i, HasFDerivWithinAt (g i) (g' i) S x) {l : ι → ℝ} (hl : 0 ≤ l)
    (hc : ∀ i, l i * g i x = 0) (h : ∀ y ∈ S, 0 ≤ (f' + ∑ i, l i • g' i) (y - x)) :
    IsMinOn f {y ∈ S | ∀ i, g i y ≤ 0} x :=
  isMinOn_of_isMinOn_add_sum_mul hl hc ((isMinOn_add_sum_mul_iff hf hg hx hf' hg' hl).mpr h)

end Derivative

end

end GameTheoryLib.MathlibExtras

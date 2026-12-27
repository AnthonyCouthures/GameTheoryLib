module

public import GameTheoryLib.MathlibExtras.MetricProjection
public import GameTheoryLib.MathlibExtras.StrongConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Mirror maps and the Fenchel coupling

A mirror map sends a score vector to a feasible point that maximizes the linear
score minus a regularizer. For a strongly convex regularizer, the Fenchel coupling
compares a feasible point with a score vector. It dominates the squared distance to
the mirrored point, and one score update changes it by a linear term plus a square.
No convex conjugate or derivative of the regularizer is used.

Mertikopoulos & Zhou (2019) allow any norm on a finite-dimensional space and measure scores
in the dual norm. Here the norm comes from an inner product and also measures the scores,
in any dimension.
-/

namespace GameTheoryLib.MathlibExtras

public section

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For every score `y`, the point `Q y` lies in `K` and maximizes `⟪y, x⟫ - h x` there.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Definition 3.1. -/
@[expose] def IsMirrorMap (K : Set E) (h : E → ℝ) (Q : E → E) : Prop :=
  ∀ y, Q y ∈ K ∧ IsMaxOn (fun x => ⟪y, x⟫ - h x) K (Q y)

/-- How far the regularized score at `p` falls below its maximum, attained at `Q y`.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Definition 4.2. -/
@[expose] def fenchelCoupling (h : E → ℝ) (Q : E → E) (p y : E) : ℝ :=
  h p - h (Q y) - ⟪y, p - Q y⟫

namespace IsMirrorMap

variable {K : Set E} {h : E → ℝ} {Q : E → E} {m : ℝ} {p : E}

/-- The Fenchel coupling with a feasible point is nonnegative for any regularizer. -/
theorem fenchelCoupling_nonneg (hQ : IsMirrorMap K h Q) (hp : p ∈ K) (y : E) :
    0 ≤ fenchelCoupling h Q p y := by
  have := isMaxOn_iff.mp (hQ y).2 p hp
  simp only [fenchelCoupling, inner_sub_right]
  linarith only [this]

/-- Moving the score from `y` to `z` increases the Fenchel coupling by at least a linear
term at the old mirrored point, for any regularizer. -/
theorem add_inner_le_fenchelCoupling (hQ : IsMirrorMap K h Q) (p y z : E) :
    fenchelCoupling h Q p y + ⟪z - y, Q y - p⟫ ≤ fenchelCoupling h Q p z := by
  have := isMaxOn_iff.mp (hQ z).2 (Q y) (hQ y).1
  simp only [fenchelCoupling, inner_sub_left, inner_sub_right]
  linarith only [this]

/-- The Fenchel coupling dominates the squared distance to the mirrored score.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 4.3(b). -/
theorem sq_norm_sub_le_fenchelCoupling (hQ : IsMirrorMap K h Q) (hh : StrongConvexOn K m h)
    (hp : p ∈ K) (y : E) : m / 2 * ‖p - Q y‖ ^ 2 ≤ fenchelCoupling h Q p y := by
  have hs : StrongConvexOn K m fun x => h x - ⟪y, x⟫ := by
    refine ⟨hh.1, fun a ha b hb s t hs ht hst => ?_⟩
    have := hh.2 ha hb hs ht hst
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right] at this ⊢
    linarith only [this]
  have hmin : IsMinOn (fun x => h x - ⟪y, x⟫) K (Q y) := by
    refine isMinOn_iff.mpr fun x hx => ?_
    linarith only [isMaxOn_iff.mp (hQ y).2 x hx]
  have := add_sq_norm_sub_le_of_isMinOn hs (hQ y).1 hmin hp
  simp only [fenchelCoupling, inner_sub_right]
  linarith only [this]

/-- Mirror maps of an `m`-strongly convex regularizer are Lipschitz with constant `1 / m`.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 3.2, part 3. -/
theorem norm_sub_le (hQ : IsMirrorMap K h Q) (hh : StrongConvexOn K m h) (hm : 0 < m) (y z : E) :
    ‖Q z - Q y‖ ≤ ‖z - y‖ / m := by
  have h₁ := hQ.sq_norm_sub_le_fenchelCoupling hh (hQ z).1 y
  have h₂ := hQ.sq_norm_sub_le_fenchelCoupling hh (hQ y).1 z
  have h₃ := real_inner_le_norm (z - y) (Q z - Q y)
  rw [norm_sub_rev (Q y)] at h₂
  simp only [fenchelCoupling, inner_sub_left, inner_sub_right] at h₁ h₂ h₃
  rw [le_div_iff₀ hm]
  rcases (norm_nonneg (Q z - Q y)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    linarith only [h₁, h₂, h₃]

/-- Moving the score from `y` to `z` changes the Fenchel coupling by at most a linear
term at the old mirrored point plus a multiple of the squared step.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 4.3(c). -/
theorem fenchelCoupling_le (hQ : IsMirrorMap K h Q) (hh : StrongConvexOn K m h) (hm : 0 < m)
    (p y z : E) :
    fenchelCoupling h Q p z ≤
      fenchelCoupling h Q p y + ⟪z - y, Q y - p⟫ + ‖z - y‖ ^ 2 / (2 * m) := by
  have h₁ := hQ.sq_norm_sub_le_fenchelCoupling hh (hQ z).1 y
  have h₂ := real_inner_le_norm (z - y) (Q z - Q y)
  have h₃ : ‖z - y‖ * ‖Q z - Q y‖ ≤ ‖z - y‖ ^ 2 / (2 * m) + m / 2 * ‖Q z - Q y‖ ^ 2 := by
    have : ‖z - y‖ ^ 2 / (2 * m) + m / 2 * ‖Q z - Q y‖ ^ 2 - ‖z - y‖ * ‖Q z - Q y‖ =
        (‖z - y‖ - m * ‖Q z - Q y‖) ^ 2 / (2 * m) := by
      field_simp
      ring
    rw [← sub_nonneg, this]
    positivity
  simp only [fenchelCoupling, inner_sub_left, inner_sub_right] at h₁ h₂ ⊢
  linarith only [h₁, h₂, h₃]

/-- Scaling a regularizer by `r > 0` scales the scores of its mirror map by `r`. -/
theorem const_mul (hQ : IsMirrorMap K h Q) {r : ℝ} (hr : 0 < r) :
    IsMirrorMap K (fun x => r * h x) fun y => Q (r⁻¹ • y) := by
  refine fun y => ⟨(hQ _).1, isMaxOn_iff.mpr fun x hx => ?_⟩
  have := mul_le_mul_of_nonneg_left (isMaxOn_iff.mp (hQ (r⁻¹ • y)).2 x hx) hr.le
  simpa only [mul_sub, real_inner_smul_left, mul_inv_cancel_left₀ hr.ne'] using this

end IsMirrorMap

/-- Every lower semicontinuous regularizer on a nonempty compact set has a mirror map. -/
theorem exists_isMirrorMap {K : Set E} {h : E → ℝ} (hne : K.Nonempty) (hK : IsCompact K)
    (hh : LowerSemicontinuousOn h K) : ∃ Q, IsMirrorMap K h Q := by
  have hex (y : E) : ∃ x ∈ K, IsMaxOn (fun x => ⟪y, x⟫ - h x) K x := by
    have hc : LowerSemicontinuousOn (fun x => -⟪y, x⟫) K :=
      (Continuous.lowerSemicontinuous (by fun_prop)).lowerSemicontinuousOn K
    obtain ⟨x, hx, hmin⟩ := (hh.add hc).exists_isMinOn hne hK
    refine ⟨x, hx, isMaxOn_iff.mpr fun z hz => ?_⟩
    linarith only [isMinOn_iff.mp hmin z hz]
  choose Q hQ using hex
  exact ⟨Q, hQ⟩

/-- Scaling by `r ≥ 0` multiplies the modulus of strong convexity by `r`. -/
theorem strongConvexOn_const_mul {K : Set E} {h : E → ℝ} {m r : ℝ} (hh : StrongConvexOn K m h)
    (hr : 0 ≤ r) : StrongConvexOn K (r * m) fun x => r * h x := by
  refine ⟨hh.1, fun x hx y hy a b ha hb hab => ?_⟩
  have := mul_le_mul_of_nonneg_left (hh.2 hx hy ha hb hab) hr
  simp only [smul_eq_mul] at this ⊢
  linarith only [this]

section Product

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {s : ∀ i, Set (V i)} {h : ∀ i, V i → ℝ}

/-- Applying a mirror map in each coordinate gives the mirror map of the summed
regularizers on the product set. Each component can therefore be computed separately. -/
theorem IsMirrorMap.pi {Q : ∀ i, V i → V i} (hQ : ∀ i, IsMirrorMap (s i) (h i) (Q i)) :
    IsMirrorMap {x : PiLp 2 V | ∀ i, x i ∈ s i} (fun x => ∑ i, h i (x i))
      fun y => WithLp.toLp 2 fun i => Q i (y i) := by
  refine fun y => ⟨fun i => (hQ i (y i)).1, isMaxOn_iff.mpr fun x hx => ?_⟩
  simp only [PiLp.inner_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => isMaxOn_iff.mp (hQ i (y i)).2 _ (hx i)

/-- A sum of `m`-strongly convex functions of the coordinates is `m`-strongly convex for the
`L²` norm on the product. -/
theorem strongConvexOn_pi_sum {m : ℝ} (hv : ∀ i, Convex ℝ (s i))
    (hh : ∀ i, StrongConvexOn (s i) m (h i)) :
    StrongConvexOn {x : PiLp 2 V | ∀ i, x i ∈ s i} m fun x => ∑ i, h i (x i) := by
  refine ⟨fun x hx y hy a b ha hb hab i => hv i (hx i) (hy i) ha hb hab,
    fun x hx y hy a b ha hb hab => ?_⟩
  have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hh i).2 (hx i) (hy i) ha hb hab
  simp only [smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    at this ⊢
  rw [PiLp.norm_sq_eq_of_L2]
  exact this

end Product

/-- Half the squared norm is `1`-strongly convex on any convex set. -/
theorem strongConvexOn_half_sq_norm {K : Set E} (hv : Convex ℝ K) :
    StrongConvexOn K 1 fun x : E => ‖x‖ ^ 2 / 2 := by
  rw [strongConvexOn_iff_convex]
  refine (convexOn_const 0 hv).congr fun x _ => ?_
  ring

/-- The metric projection is the mirror map of half the squared norm.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Example 3.1. -/
theorem isMirrorMap_metricProjection {K : Set E} (hne : K.Nonempty) (hc : IsComplete K)
    (hv : Convex ℝ K) :
    IsMirrorMap K (fun x => ‖x‖ ^ 2 / 2) fun y => metricProjection hne hc hv y := by
  refine fun y => ⟨(metricProjection hne hc hv y).property, isMaxOn_iff.mpr fun x hx => ?_⟩
  have h := metricProjection_inner_le_zero hne hc hv y x hx
  have hsq := norm_sub_sq_real x (metricProjection hne hc hv y : E)
  have h0 := sq_nonneg ‖x - (metricProjection hne hc hv y : E)‖
  simp only [inner_sub_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
  rw [real_inner_comm] at hsq
  linarith only [h, hsq, h0]

end

end GameTheoryLib.MathlibExtras

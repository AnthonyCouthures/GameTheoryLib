module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UnitInterval

/-!
# Frank–Wolfe with explicit constants

To maximize `f` over a convex set, repeatedly maximize the linear model `D x` at
the current point and move part of the way toward its maximizer. No projection
is needed. The largest first-order gain `D x (y - x)` over feasible `y` is the
gap at `x`. Every bound below is stated for all feasible `y`, so it bounds the gap.

The only smoothness needed is a quadratic lower bound along feasible segments.
Suboptimality and the gap of the last iterate need a supergradient. The gap of
the best iterate is of order `1 / K` with a supergradient and `1 / √K` without.
These are known rates. The first rate, and bounds on the smallest gap, are also
proved in Lean 4 in Pokutta's *Lemmata* archive.
-/

namespace GameTheoryLib.MathlibExtras

public section

section Algorithm

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Moving from `x` a fraction `γ` of the way to `y` loses at most `C / 2 * γ ^ 2`
compared with the linear model `D x`. Only feasible points and displacements matter.

Reference: Jaggi, *Revisiting Frank-Wolfe: Projection-Free Sparse Convex Optimization*
(2013), equation (3). -/
@[expose] def HasCurvatureBound (K : Set E) (f : E → ℝ) (D : E → E →ₗ[ℝ] ℝ) (C : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ γ ∈ Set.Icc (0 : ℝ) 1,
    f x + γ * D x (y - x) - C / 2 * γ ^ 2 ≤ f (x + γ • (y - x))

/-- A run of Frank–Wolfe with steps `γ`: the target `s k` maximizes the linear
model at `x k`, and the next point lies on the segment between them.

Reference: Jaggi, *Revisiting Frank-Wolfe: Projection-Free Sparse Convex Optimization*
(2013), Algorithm 1, with steps `2 / (k + 2)`. -/
structure IsFrankWolfe (K : Set E) (D : E → E →ₗ[ℝ] ℝ) (γ : ℕ → ℝ) (x s : ℕ → E) : Prop where
  /-- The starting point is feasible. -/
  start_mem : x 0 ∈ K
  /-- Every target is feasible. -/
  target_mem : ∀ k, s k ∈ K
  /-- The target maximizes the current linear model. -/
  isMaxOn : ∀ k, IsMaxOn (D (x k)) K (s k)
  /-- Move a fraction `γ k` of the way to the target. -/
  step : ∀ k, x (k + 1) = x k + γ k • (s k - x k)

variable {K : Set E} {f : E → ℝ} {D : E → E →ₗ[ℝ] ℝ} {C : ℝ} {γ : ℕ → ℝ} {x s : ℕ → E}

/-- The curvature constant of a nonempty set cannot be negative. -/
theorem HasCurvatureBound.nonneg (hC : HasCurvatureBound K f D C) (hK : K.Nonempty) : 0 ≤ C := by
  obtain ⟨x, hx⟩ := hK
  have h := hC x hx x hx 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_self, map_zero, smul_zero, add_zero] at h
  linarith

/-- The step sizes `c / (k + c)` lie between zero and one. -/
theorem div_add_mem_Icc {c : ℝ} (hc : 0 ≤ c) (k : ℕ) : c / (k + c) ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.div_mem hc (by positivity) (le_add_of_nonneg_left k.cast_nonneg)

namespace IsFrankWolfe

variable (h : IsFrankWolfe K D γ x s)

include h

/-- The gain at the target is the largest first-order gain. -/
theorem gain_le (k : ℕ) {y : E} (hy : y ∈ K) :
    D (x k) (y - x k) ≤ D (x k) (s k - x k) := by
  rw [map_sub, map_sub]
  exact sub_le_sub_right (h.isMaxOn k hy) _

variable (hK : Convex ℝ K)

include hK

/-- Steps between zero and one keep every iterate feasible. -/
theorem mem (hγ : ∀ k, γ k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) : x k ∈ K := by
  induction k with
  | zero => exact h.start_mem
  | succ k ih =>
    rw [h.step]
    exact hK.add_smul_sub_mem ih (h.target_mem k) (hγ k)

variable (hC : HasCurvatureBound K f D C)

include hC

/-- One step gains `γ` times the gap, up to a quadratic error. -/
theorem progress (hγ : ∀ k, γ k ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    f (x k) + γ k * D (x k) (s k - x k) - C / 2 * γ k ^ 2 ≤ f (x (k + 1)) := by
  rw [h.step]
  exact hC _ (h.mem hK hγ k) _ (h.target_mem k) _ (hγ k)

/-- The weighted sum of the gaps is bounded without any concavity. -/
theorem sum_gain_le (hγ : ∀ k, γ k ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, γ k * D (x k) (s k - x k) ≤
      f (x n) - f (x 0) + C / 2 * ∑ k ∈ Finset.range n, γ k ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
    linarith [h.progress hK hC hγ n]

/-- Without concavity, `n` steps of size `1 / √n` pass through a point whose gap
is of order `1 / √n`.

Reference: Lacoste-Julien, *Convergence Rate of Frank-Wolfe for Non-Convex Objectives*
(2016), Theorem 1, where the step is found by line search or is the smaller of `1` and
the gap divided by `C`. -/
theorem exists_gain_le_of_const {n : ℕ} (hn : 0 < n) (hγ : ∀ k, γ k = 1 / √n) :
    ∃ k < n, ∀ y ∈ K, D (x k) (y - x k) ≤ (f (x n) - f (x 0) + C / 2) / √n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn'
  have hpos : 0 < √(n : ℝ) := zero_lt_one.trans_le hs
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hγ' (k : ℕ) : γ k ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hγ]
    exact ⟨by positivity, (div_le_one hpos).mpr hs⟩
  obtain ⟨k, hk, hmin⟩ := (Finset.range n).exists_min_image
    (fun k => D (x k) (s k - x k)) ⟨0, Finset.mem_range.mpr hn⟩
  refine ⟨k, Finset.mem_range.mp hk, fun y hy => (h.gain_le k hy).trans ?_⟩
  have hsum := h.sum_gain_le hK hC hγ' n
  simp only [hγ, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hcard := Finset.card_nsmul_le_sum _ _ _ hmin
  rw [Finset.card_range, nsmul_eq_mul, ← hsq] at hcard
  have hone : (n : ℝ) * (1 / √n) ^ 2 = 1 := by
    rw [div_pow, one_pow, hsq, mul_one_div_cancel (by positivity)]
  rw [hone, mul_one] at hsum
  rw [le_div_iff₀ hpos]
  calc
    _ = 1 / √n * (√(n : ℝ) ^ 2 * D (x k) (s k - x k)) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcard (by positivity)).trans hsum

variable (hD : ∀ x ∈ K, ∀ y ∈ K, f y - f x ≤ D x (y - x))

include hD

/-- With a supergradient and steps `2 / (k + 2)`, the last iterate is within
`2 * C / (n + 2)` of every feasible value. The linear problems are solved exactly here.
The reference also allows approximate solutions, line search and corrective steps.

Reference: Jaggi, *Revisiting Frank-Wolfe: Projection-Free Sparse Convex Optimization*
(2013), Theorem 1. -/
theorem sub_le (hγ : ∀ k, γ k = 2 / (k + 2)) {n : ℕ} (hn : 0 < n) {y : E} (hy : y ∈ K) :
    f y - f (x n) ≤ 2 * C / (n + 2) := by
  have hγ' (k : ℕ) : γ k ∈ Set.Icc (0 : ℝ) 1 := hγ k ▸ div_add_mem_Icc (by norm_num) k
  have hC0 := hC.nonneg ⟨_, hy⟩
  have hrec (k : ℕ) : f y - f (x (k + 1)) ≤ (1 - γ k) * (f y - f (x k)) + C / 2 * γ k ^ 2 := by
    have hgap := (hD _ (h.mem hK hγ' k) y hy).trans (h.gain_le k hy)
    linarith [h.progress hK hC hγ' k, mul_le_mul_of_nonneg_left hgap (hγ' k).1]
  induction n, hn using Nat.le_induction with
  | base =>
    have h0 := hrec 0
    norm_num [hγ] at h0 ⊢
    linarith
  | succ n _ ih =>
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    have hn3 : (0 : ℝ) < n + 3 := by positivity
    refine (hrec n).trans ?_
    have h1 : 0 ≤ 1 - γ n := sub_nonneg.mpr (hγ' n).2
    refine (add_le_add_left (mul_le_mul_of_nonneg_left ih h1) _).trans ?_
    rw [hγ]
    push_cast
    have key : 2 * C / ((n : ℝ) + 1 + 2) -
        ((1 - 2 / ((n : ℝ) + 2)) * (2 * C / (n + 2)) + C / 2 * (2 / (n + 2)) ^ 2) =
          2 * C / ((n + 2) ^ 2 * (n + 3)) := by
      field_simp
      ring
    linarith [show 0 ≤ 2 * C / (((n : ℝ) + 2) ^ 2 * (n + 3)) by positivity]

/-- With a supergradient and steps `2 / (k + 2)`, the gap of the last iterate is at
most `2 * C / √(n + 2)`. A trial step of size `2 / √(n + 2)` would otherwise improve
on the previous bound.

Reference: Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game
Viewpoint* (2022), Theorem 3, for a Lipschitz gradient and other constants. -/
theorem gain_le_of_last (hγ : ∀ k, γ k = 2 / (k + 2)) {n : ℕ} (hn : 2 ≤ n) {y : E}
    (hy : y ∈ K) : D (x n) (y - x n) ≤ 2 * C / √(n + 2) := by
  have hγ' (k : ℕ) : γ k ∈ Set.Icc (0 : ℝ) 1 := hγ k ▸ div_add_mem_Icc (by norm_num) k
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let r := √((n : ℝ) + 2)
  have hr2 : r ^ 2 = n + 2 := Real.sq_sqrt (by positivity)
  have hr : 2 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  have hr0 : 0 < r := zero_lt_two.trans_le hr
  have ht : 2 / r ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hr0).mpr hr⟩
  have hx := h.mem hK hγ' n
  have h1 := hC _ hx y hy _ ht
  have h2 := h.sub_le hK hC hD hγ (zero_lt_two.trans_le hn) (hK.add_smul_sub_mem hx hy ht)
  rw [← hr2] at h2
  change _ ≤ 2 * C / r
  have h3 : 2 / r * D (x n) (y - x n) ≤ 2 / r * (2 * C / r) := by
    have e : 2 / r * (2 * C / r) = 2 * C / r ^ 2 + C / 2 * (2 / r) ^ 2 := by
      field_simp
      ring
    linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- With a supergradient and steps `3 / (k + 3)`, one of the first `n` iterates
`0, …, n - 1` has a gap of order `1 / n`.

The constant is not the best known one. The reference has steps `2 / (k + 2)` and the
bound `27 / 4 * C / (n + 2)` for one of the iterates `1, …, n`, while the bound here is
about `9 * C / n`.

Reference: Jaggi, *Revisiting Frank-Wolfe: Projection-Free Sparse Convex Optimization*
(2013), Theorem 2. -/
theorem exists_gain_le (hγ : ∀ k, γ k = 3 / (k + 3)) {n : ℕ} (hn : 2 ≤ n) :
    ∃ k < n, ∀ y ∈ K, D (x k) (y - x k) ≤ 9 * C * n / ((n + 4) * (n - 1)) := by
  have hγ' (k : ℕ) : γ k ∈ Set.Icc (0 : ℝ) 1 := hγ k ▸ div_add_mem_Icc (by norm_num) k
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hC0 := hC.nonneg ⟨_, h.start_mem⟩
  obtain ⟨k, hk, hmin⟩ := (Finset.Ico 1 n).exists_min_image
    (fun k => D (x k) (s k - x k)) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
  refine ⟨k, (Finset.mem_Ico.mp hk).2, fun y hy => (h.gain_le k hy).trans ?_⟩
  let g := D (x k) (s k - x k)
  -- Compare every value with the value of the last iterate.
  let e (j : ℕ) := f (x n) - f (x j)
  have hgap (j : ℕ) : e j ≤ D (x j) (s j - x j) :=
    (hD _ (h.mem hK hγ' j) _ (h.mem hK hγ' n)).trans (h.gain_le j (h.mem hK hγ' n))
  have hstep (j : ℕ) : e (j + 1) ≤ e j - γ j * D (x j) (s j - x j) + C / 2 * γ j ^ 2 := by
    dsimp only [e]
    linarith [h.progress hK hC hγ' j]
  have hinv (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ((j : ℝ) + 1) * (j + 2) * e j + g * ((j - 1) * (j + 4) / 2) ≤
        3 * C + 9 / 2 * C * (j - 1) := by
    induction j, hj using Nat.le_induction with
    | base =>
      have h0 := hstep 0
      have h0' := hgap 0
      rw [map_sub] at h0'
      norm_num [hγ] at h0 ⊢
      linarith
    | succ j hj ih =>
      have ih' := ih (by omega)
      have hg : g ≤ D (x j) (s j - x j) := hmin j (Finset.mem_Ico.mpr ⟨hj, hjn⟩)
      have hj3 : (0 : ℝ) < j + 3 := by positivity
      -- Split the gain into two thirds, bounded by concavity, and one third.
      have h1 : e (j + 1) ≤ e j - 3 / (j + 3) * (2 / 3 * e j + 1 / 3 * g) +
          C / 2 * (3 / (j + 3)) ^ 2 := by
        have hle : 2 / 3 * e j + 1 / 3 * g ≤ D (x j) (s j - x j) := by linarith [hgap j]
        have := mul_le_mul_of_nonneg_left hle (hγ' j).1
        have hs := hstep j
        rw [hγ] at this hs
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1
        (show (0 : ℝ) ≤ (j + 2) * (j + 3) by positivity)
      have h3 : ((j : ℝ) + 2) * (j + 3) * (e j - 3 / (j + 3) * (2 / 3 * e j + 1 / 3 * g) +
          C / 2 * (3 / (j + 3)) ^ 2) =
            (j + 1) * (j + 2) * e j - (j + 2) * g + 9 / 2 * C - 9 / 2 * C / (j + 3) := by
        field_simp
        ring
      have h4 : 0 ≤ 9 / 2 * C / ((j : ℝ) + 3) := by positivity
      push_cast
      linarith
  have hlast := hinv n (by omega) le_rfl
  have he : e n = 0 := sub_self _
  rw [he, mul_zero, zero_add] at hlast
  rw [le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  change g * _ ≤ _
  linarith

end IsFrankWolfe

end Algorithm

section Smoothness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A one-sided derivative that falls at rate at most `C` bounds a function from
below by its quadratic model. -/
theorem quadratic_le_of_deriv_right_ge {φ φ' : ℝ → ℝ} {C : ℝ} (hc : ContinuousOn φ (Set.Icc 0 1))
    (hd : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt φ (φ' u) (Set.Ici u) u)
    (hφ : ∀ u ∈ Set.Ico (0 : ℝ) 1, φ' 0 - C * u ≤ φ' u) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    φ 0 + t * φ' 0 - C / 2 * t ^ 2 ≤ φ t := by
  have hB (u : ℝ) : HasDerivAt (fun u => -φ 0 - u * φ' 0 + C / 2 * u ^ 2) (-φ' 0 + C * u) u := by
    exact ((((hasDerivAt_id' u).mul_const (φ' 0)).const_sub (-φ 0)).add
      ((hasDerivAt_pow 2 u).const_mul (C / 2))).congr_deriv (by norm_num; ring)
  have h := image_le_of_deriv_right_le_deriv_boundary (f := fun u => -φ u) hc.neg
    (fun u hu => (hd u hu).neg) (by simp) (fun u _ => (hB u).continuousAt.continuousWithinAt)
    (fun u _ => (hB u).hasDerivWithinAt) (fun u hu => by linarith [hφ u hu]) ht
  linarith

/-- If the derivative within `K` falls at rate at most `C` along feasible segments,
then `C` bounds the curvature. The set may have empty interior. -/
theorem hasCurvatureBound_of_fderivWithin {K : Set E} {f : E → ℝ} {D : E → E →L[ℝ] ℝ} {C : ℝ}
    (hK : Convex ℝ K) (hd : ∀ x ∈ K, HasFDerivWithinAt f (D x) K x)
    (hD : ∀ x ∈ K, ∀ y ∈ K, ∀ u ∈ Set.Ico (0 : ℝ) 1,
      D x (y - x) - C * u ≤ D (x + u • (y - x)) (y - x)) :
    HasCurvatureBound K f (fun x => (D x : E →ₗ[ℝ] ℝ)) C := by
  intro x hx y hy t ht
  let p (u : ℝ) := x + u • (y - x)
  have hp : Set.MapsTo p (Set.Icc 0 1) K := fun u hu => hK.add_smul_sub_mem hx hy hu
  have hdp (u : ℝ) : HasDerivAt p (y - x) u := by
    simpa only [one_smul] using ((hasDerivAt_id' u).smul_const (y - x)).const_add x
  have hφ (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivWithinAt (f ∘ p) (D (p u) (y - x)) (Set.Icc 0 1) u :=
    (hd _ (hp hu)).comp_hasDerivWithinAt u (hdp u).hasDerivWithinAt hp
  have h := quadratic_le_of_deriv_right_ge (φ := f ∘ p) (φ' := fun u => D (p u) (y - x)) (C := C)
    (fun u hu => (hφ u hu).continuousWithinAt)
    (fun u hu => (hφ u ⟨hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
    (fun u hu => by simpa [p] using hD x hx y hy u hu) ht
  simpa [p] using h

/-- An `L`-Lipschitz derivative on a set of diameter at most `R` has curvature at
most `L * R ^ 2`.

Reference: Jaggi, *Revisiting Frank-Wolfe: Projection-Free Sparse Convex Optimization*
(2013), Section 3. -/
theorem hasCurvatureBound_of_lipschitzOnWith {K : Set E} {f : E → ℝ} {D : E → E →L[ℝ] ℝ}
    {L : NNReal} {R : ℝ} (hK : Convex ℝ K) (hd : ∀ x ∈ K, HasFDerivWithinAt f (D x) K x)
    (hL : LipschitzOnWith L D K) (hR : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ R) :
    HasCurvatureBound K f (fun x => (D x : E →ₗ[ℝ] ℝ)) (L * R ^ 2) := by
  refine hasCurvatureBound_of_fderivWithin hK hd fun x hx y hy u hu => ?_
  have hz := hK.add_smul_sub_mem hx hy ⟨hu.1, hu.2.le⟩
  have h1 := hL.dist_le_mul x hx _ hz
  rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hu.1] at h1
  have h2 := (le_abs_self _).trans ((D x - D (x + u • (y - x))).le_opNorm (y - x))
  rw [sub_apply] at h2
  have h3 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (y - x))
  have h4 : ‖y - x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR x hx y hy) 2
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg L.coe_nonneg hu.1)
  linarith

end Smoothness

end

end GameTheoryLib.MathlibExtras

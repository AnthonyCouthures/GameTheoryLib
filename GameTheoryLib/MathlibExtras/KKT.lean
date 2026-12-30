module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Order.LocalExtr

import GameTheoryLib.MathlibExtras.LinearProgramming
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Karush–Kuhn–Tucker conditions

A local minimum of `f` under the constraints `g i y ≤ 0` and `h y = 0` has multipliers, provided
that the constraints are regular at this point. The functions do not have to be convex.

The Mangasarian–Fromovitz condition is one form of regularity. It asks that the derivative of `h` is
surjective, and that some direction in its kernel strictly decreases every binding constraint. By
the implicit function theorem, `f` cannot decrease in such directions. Farkas' lemma turns this
into multipliers.

Affine inequalities are always regular. For them no condition is needed.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Set Topology

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] {f : E → ℝ}
  {g : ι → E → ℝ} {f' : E →L[ℝ] ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}

/-- Farkas' lemma for derivatives. If `f'` is nonnegative in every direction of a subspace in which
no binding constraint increases, then `f'` plus a nonnegative combination of the derivatives of the
binding constraints vanishes on the subspace. -/
private theorem exists_multipliers_of_forall_nonneg (V : Submodule ℝ E) (I : Set ι)
    (h : ∀ d ∈ V, (∀ i ∈ I, g' i d ≤ 0) → 0 ≤ f' d) :
    ∃ l : ι → ℝ, 0 ≤ l ∧ (∀ i ∉ I, l i = 0) ∧ ∀ d ∈ V, (f' + ∑ i, l i • g' i) d = 0 := by
  classical
  obtain ⟨l, hl, he⟩ := (forall_nonneg_iff_exists_eq_sum_smul
    (a := fun i => if i ∈ I then -((g' i).toLinearMap ∘ₗ V.subtype) else 0)
    (b := f'.toLinearMap ∘ₗ V.subtype)).mp fun d hd => h d d.2 fun i hi => by
      simpa [hi] using hd i
  refine ⟨fun i => if i ∈ I then l i else 0, fun i => ?_, fun i hi => ite_eq_right hi,
    fun d hd => ?_⟩
  · dsimp only
    split_ifs
    exacts [hl i, le_rfl]
  · have hd' : f' d = ∑ i, l i * (if i ∈ I then -g' i d else 0) := by
      have := LinearMap.congr_fun he ⟨d, hd⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
      refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
      split_ifs <;> simp
    simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, hd',
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs <;> simp

omit [Fintype ι] in
/-- A local minimum cannot be improved along a differentiable curve whose direction strictly
decreases every binding constraint. -/
private theorem nonneg_of_isLocalMinOn_curve [Finite ι] {C : Set E}
    (hmin : IsLocalMinOn f {y ∈ C | ∀ i, g i y ≤ 0} x) (hgx : ∀ i, g i x ≤ 0)
    (hf : HasFDerivAt f f' x) (hg : ∀ i, HasFDerivAt (g i) (g' i) x) {c : ℝ → E} {d : E}
    (hc0 : c 0 = x) (hc : HasDerivAt c d 0) (hC : ∀ᶠ t in 𝓝[>] 0, c t ∈ C)
    (hd : ∀ i, g i x = 0 → g' i d < 0) : 0 ≤ f' d := by
  subst hc0
  have ht0 : Tendsto c (𝓝[>] 0) (𝓝 (c 0)) := hc.continuousAt.mono_left nhdsWithin_le_nhds
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, g i (c t) ≤ 0 := by
    refine eventually_all.mpr fun i => ?_
    rcases (hgx i).eq_or_lt with h0 | hlt
    · have hs := ((hg i).comp_hasDerivAt 0 hc).tendsto_slope_zero_right
      filter_upwards [hs.eventually_lt_const (hd i h0), self_mem_nhdsWithin] with t ht ht'
      simp only [zero_add, Function.comp_apply, h0, sub_zero, smul_eq_mul] at ht
      exact (neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt ht'))).le
    · filter_upwards [((hg i).continuousAt.tendsto.comp ht0).eventually_lt_const hlt] with t ht
      exact ht.le
  have hs := (hf.comp_hasDerivAt 0 hc).tendsto_slope_zero_right
  refine ge_of_tendsto hs ?_
  have hw : Tendsto c (𝓝[>] 0) (𝓝[{y ∈ C | ∀ i, g i y ≤ 0}] (c 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht0, hC.and hfeas⟩
  filter_upwards [hw.eventually hmin, self_mem_nhdsWithin] with t ht ht'
  simp only [zero_add, Function.comp_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (le_of_lt ht')) (sub_nonneg.mpr ht)

omit [Fintype ι] in
/-- If `f'` is nonnegative in all directions that strictly decrease the binding constraints, and if
there is such a direction, then `f'` is also nonnegative in the limits of these directions. -/
private theorem nonneg_of_forall_lt {V : Submodule ℝ E} {I : Set ι}
    (h : ∀ d ∈ V, (∀ i ∈ I, g' i d < 0) → 0 ≤ f' d) (hs : ∃ d ∈ V, ∀ i ∈ I, g' i d < 0) {d : E}
    (hd : d ∈ V) (hgd : ∀ i ∈ I, g' i d ≤ 0) : 0 ≤ f' d := by
  obtain ⟨z, hz, hgz⟩ := hs
  have ht : Tendsto (fun t : ℝ => f' (d + t • z)) (𝓝[>] 0) (𝓝 (f' d)) := by
    have : Continuous fun t : ℝ => f' (d + t • z) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine h _ (V.add_mem hd (V.smul_mem t hz)) fun i hi => ?_
  rw [map_add, map_smul, smul_eq_mul]
  exact add_neg_of_nonpos_of_neg (hgd i hi) (mul_neg_of_pos_of_neg ht (hgz i hi))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] in
private theorem mul_eq_zero_of_notMem {l : ι → ℝ} (h : ∀ i ∉ {i | g i x = 0}, l i = 0) (i : ι) :
    l i * g i x = 0 := by
  by_cases hi : g i x = 0
  · rw [hi, mul_zero]
  · rw [h i hi, zero_mul]

/-- **Karush–Kuhn–Tucker theorem** for inequality constraints. Suppose that some direction strictly
decreases every binding constraint. Then a local minimum has nonnegative multipliers that vanish for
every slack constraint and make the derivative of the Lagrangian zero.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.5.3. The book
assumes strong duality instead of a condition on the constraints. -/
theorem exists_multipliers_of_isLocalMinOn (hmin : IsLocalMinOn f {y | ∀ i, g i y ≤ 0} x)
    (hgx : ∀ i, g i x ≤ 0) (hf : HasFDerivAt f f' x) (hg : ∀ i, HasFDerivAt (g i) (g' i) x)
    (hs : ∃ d, ∀ i, g i x = 0 → g' i d < 0) :
    ∃ l : ι → ℝ, 0 ≤ l ∧ (∀ i, l i * g i x = 0) ∧ f' + ∑ i, l i • g' i = 0 := by
  have key (d : E) (_ : d ∈ (⊤ : Submodule ℝ E)) (hd : ∀ i ∈ {i | g i x = 0}, g' i d < 0) :
      0 ≤ f' d := by
    have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    exact nonneg_of_isLocalMinOn_curve (C := univ) (by simpa using hmin) hgx hf hg (by simp) hline
      (by simp) hd
  obtain ⟨l, hl, hc, he⟩ := exists_multipliers_of_forall_nonneg ⊤ {i | g i x = 0} fun _ =>
    nonneg_of_forall_lt key (hs.imp fun d hd => ⟨Submodule.mem_top, hd⟩)
  exact ⟨l, hl, mul_eq_zero_of_notMem hc, ContinuousLinearMap.ext fun d => he d trivial⟩

/-- The Karush–Kuhn–Tucker theorem for affine inequalities `a i y ≤ b i`. No regularity condition is
needed.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.5.3. The book
assumes strong duality instead of a condition on the constraints. -/
theorem exists_multipliers_of_isLocalMinOn_affine {a : ι → E →L[ℝ] ℝ} {b : ι → ℝ}
    (hmin : IsLocalMinOn f {y | ∀ i, a i y ≤ b i} x) (hx : ∀ i, a i x ≤ b i)
    (hf : HasFDerivAt f f' x) :
    ∃ l : ι → ℝ, 0 ≤ l ∧ (∀ i, l i * (a i x - b i) = 0) ∧ f' + ∑ i, l i • a i = 0 := by
  have key (d : E) (_ : d ∈ (⊤ : Submodule ℝ E)) (hd : ∀ i ∈ {i | a i x - b i = 0}, a i d ≤ 0) :
      0 ≤ f' d := by
    -- A short step from `x` in the direction `d` is feasible.
    have hline : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
    have hC : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, a i (x + t • d) ≤ b i := by
      refine eventually_all.mpr fun i => ?_
      rcases (hx i).eq_or_lt with h0 | hlt
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [map_add, map_smul, smul_eq_mul, h0]
        exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht)
          (hd i (sub_eq_zero.mpr h0)))
      · have : Tendsto (fun t : ℝ => a i (x + t • d)) (𝓝[>] 0) (𝓝 (a i x)) := by
          have : Continuous fun t : ℝ => a i (x + t • d) := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        exact (this.eventually_lt_const hlt).mono fun _ h => h.le
    exact nonneg_of_isLocalMinOn_curve (ι := Empty) (g := fun i => i.elim) (g' := fun i => i.elim)
      (C := {y | ∀ i, a i y ≤ b i}) (by simpa using hmin) (fun i => i.elim) hf (fun i => i.elim)
      (by simp) hline hC fun i => i.elim
  obtain ⟨l, hl, hc, he⟩ := exists_multipliers_of_forall_nonneg ⊤ {i | a i x - b i = 0} key
  exact ⟨l, hl, mul_eq_zero_of_notMem (g := fun i y => a i y - b i) hc,
    ContinuousLinearMap.ext fun d => he d trivial⟩

/-- **Karush–Kuhn–Tucker theorem** under the Mangasarian–Fromovitz condition. Let `x` be a local
minimum of `f` under the constraints `g i y ≤ 0` and `h y = h x`. Suppose that the strict derivative
of `h` at `x` is surjective, and that some direction in its kernel strictly decreases every binding
inequality. Then there are nonnegative multipliers `l` that vanish for every slack inequality, and a
multiplier `m` for the equation, such that the derivative of the Lagrangian is zero.

Reference: Boyd & Vandenberghe, *Convex Optimization* (2004), §5.5.3. The book
assumes strong duality instead of a condition on the constraints. -/
theorem exists_multipliers_of_isLocalMinOn_eq [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {h : E → F} {h' : E →L[ℝ] F}
    (hmin : IsLocalMinOn f {y | h y = h x ∧ ∀ i, g i y ≤ 0} x) (hgx : ∀ i, g i x ≤ 0)
    (hf : HasFDerivAt f f' x) (hg : ∀ i, HasFDerivAt (g i) (g' i) x)
    (hh : HasStrictFDerivAt h h' x) (hsurj : Function.Surjective h')
    (hs : ∃ d, h' d = 0 ∧ ∀ i, g i x = 0 → g' i d < 0) :
    ∃ (l : ι → ℝ) (m : F →L[ℝ] ℝ), 0 ≤ l ∧ (∀ i, l i * g i x = 0) ∧
      f' + ∑ i, l i • g' i + m ∘L h' = 0 := by
  have hr : h'.range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have key (d : E) (hd : d ∈ h'.ker) (hgd : ∀ i ∈ {i | g i x = 0}, g' i d < 0) : 0 ≤ f' d := by
    -- Follow the solutions of `h y = h x` in the direction `d`.
    let c (t : ℝ) : E := hh.implicitFunction h h' hr (h x) (t • ⟨d, hd⟩)
    have hline : HasDerivAt (fun t : ℝ => t • (⟨d, hd⟩ : h'.ker)) ⟨d, hd⟩ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (⟨d, hd⟩ : h'.ker)
    have hcd : HasDerivAt c d 0 := by
      have := (hh.to_implicitFunction hr).hasFDerivAt
      rw [← zero_smul ℝ (⟨d, hd⟩ : h'.ker)] at this
      exact this.comp_hasDerivAt 0 hline
    have hC : ∀ᶠ t in 𝓝[>] (0 : ℝ), h (c t) = h x := by
      have ht : Tendsto (fun t : ℝ => (h x, t • (⟨d, hd⟩ : h'.ker))) (𝓝[>] 0) (𝓝 (h x, 0)) := by
        have := (hline.continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        rw [zero_smul] at this
        exact tendsto_const_nhds.prodMk_nhds this
      exact ht.eventually (hh.map_implicitFunction_eq hr)
    have hc0 : c 0 = x := by
      change hh.implicitFunction h h' hr (h x) ((0 : ℝ) • _) = x
      rw [zero_smul, hh.implicitFunction_apply_image hr]
    exact nonneg_of_isLocalMinOn_curve (C := {y | h y = h x}) hmin hgx hf hg hc0 hcd hC hgd
  obtain ⟨l, hl, hc, he⟩ := exists_multipliers_of_forall_nonneg h'.ker {i | g i x = 0} fun _ =>
    nonneg_of_forall_lt key hs
  -- A functional that vanishes on the kernel of `h'` factors through `h'`.
  obtain ⟨s, hs⟩ := h'.toLinearMap.exists_rightInverse_of_surjective hr
  refine ⟨l, -LinearMap.toContinuousLinearMap ((f' + ∑ i, l i • g' i).toLinearMap ∘ₗ s), hl,
    mul_eq_zero_of_notMem hc, ContinuousLinearMap.ext fun d => ?_⟩
  have hd := he (d - s (h' d)) (by
    have := LinearMap.congr_fun hs (h' d)
    simpa [sub_eq_zero] using this.symm)
  rw [map_sub, sub_eq_zero] at hd
  rw [add_apply, hd]
  simp

end

end GameTheoryLib.MathlibExtras

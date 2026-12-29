module

public import GameTheoryLib.MathlibExtras.VariationalInequality
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import GameTheoryLib.MathlibExtras.Brouwer
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Ky Fan's inequality and variational inequalities

Let `ψ x y` be continuous in `x` and quasiconcave in `y`, with `ψ x x ≤ 0`. On a nonempty compact
convex set, some `x` satisfies `ψ x y ≤ 0` for all `y`. If `ψ x y` is the gain from moving from `x`
to `y`, then nobody gains from moving away from this `x`.

In finite dimension, the proof is by Brouwer's theorem. Otherwise, some move from every point has a
positive gain. Finitely many moves are enough, by compactness. Average them with weights
proportional to the positive parts of their gains. At a fixed point `x` of this map, quasiconcavity
gives `ψ x x > 0`.

In general, compactness reduces the claim to finitely many moves `y`. Their averages form the image
of a simplex, which has finite dimension.

As a corollary, a continuous field on such a set in finite dimension has a solution of its
variational inequality. The field does not have to be monotone.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Set
open scoped RealInnerProductSpace

/-- Ky Fan's inequality in finite dimension, see `exists_forall_nonpos_of_quasiconcaveOn`. -/
private theorem exists_forall_nonpos_of_finiteDimensional {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] {C : Set V} (hne : C.Nonempty) (hc : IsCompact C)
    {ψ : V → V → ℝ} (hψ : ∀ y ∈ C, ContinuousOn (fun x => ψ x y) C)
    (hq : ∀ x ∈ C, QuasiconcaveOn ℝ C (ψ x)) (h₀ : ∀ x ∈ C, ψ x x ≤ 0) :
    ∃ x ∈ C, ∀ y ∈ C, ψ x y ≤ 0 := by
  classical
  have hv : Convex ℝ C := hne.elim fun x hx => (hq x hx).convex
  by_contra! h
  choose! m hm hpos using h
  -- Finitely many moves are enough.
  obtain ⟨s, hs, hcover⟩ := hc.elim_nhdsWithin_subcover (fun z => {x | 0 < ψ x (m z)}) fun z hz =>
    (hψ (m z) (hm z hz) z hz).tendsto.eventually_const_lt (hpos z hz)
  have hcover' (x : V) (hx : x ∈ C) : ∃ z ∈ s, 0 < ψ x (m z) := by
    simpa using hcover hx
  let w : V → V → ℝ := fun z x => max (ψ x (m z)) 0
  have hw (z x : V) : 0 ≤ w z x := le_max_right _ _
  have hsum (x : V) (hx : x ∈ C) : 0 < ∑ z ∈ s, w z x := by
    obtain ⟨z, hz, hzx⟩ := hcover' x hx
    exact Finset.sum_pos' (fun z _ => hw z x) ⟨z, hz, hzx.trans_le (le_max_left _ _)⟩
  have hcont (z : V) (hz : z ∈ s) : ContinuousOn (w z) C :=
    (hψ _ (hm z (hs z hz))).sup continuousOn_const
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_of_isCompact_convex hne hc hv
    (f := fun x => s.centerMass (fun z => w z x) m)
    (((continuousOn_finsetSum s hcont).inv₀ fun x hx => (hsum x hx).ne').smul
      (continuousOn_finsetSum s fun z hz => (hcont z hz).smul continuousOn_const))
    fun x hx => hv.centerMass_mem (fun z _ => hw z x) (hsum x hx) fun z hz => hm z (hs z hz)
  -- All moves with a positive weight have a positive gain, so the average move has one too.
  obtain ⟨z₀, hz₀, hmin⟩ := (s.filter fun z => 0 < ψ x (m z)).exists_min_image
    (fun z => ψ x (m z)) (by simpa [Finset.Nonempty] using hcover' x hx)
  have hz₀' := (Finset.mem_filter.mp hz₀).2
  have hmem : s.centerMass (fun z => w z x) m ∈ {y ∈ C | ψ x (m z₀) ≤ ψ x y} := by
    rw [← Finset.centerMass_filter_ne_zero]
    refine (hq x hx _).centerMass_mem (fun z _ => hw z x) ?_ fun z hz => ?_
    · rw [Finset.sum_filter_ne_zero]
      exact hsum x hx
    · obtain ⟨hz, hzw⟩ := Finset.mem_filter.mp hz
      have hzx : 0 < ψ x (m z) := by
        by_contra! h
        exact hzw (max_eq_right h)
      exact ⟨hm z (hs z hz), hmin z (Finset.mem_filter.mpr ⟨hz, hzx⟩)⟩
  rw [hfix] at hmem
  exact (h₀ x hx).not_gt (hz₀'.trans_le hmem.2)

/-- **Ky Fan's inequality** for functions that are continuous in the first variable. If `ψ x y` is
the gain from moving from `x` to `y`, then some point has no move with a positive gain. The space
can have infinite dimension.

Reference: Fan, *A Minimax Inequality and Applications* (1972), the original source. The statement
here was not compared with it. -/
theorem exists_forall_nonpos_of_quasiconcaveOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] {C : Set V} (hne : C.Nonempty)
    (hc : IsCompact C) {ψ : V → V → ℝ} (hψ : ∀ y ∈ C, ContinuousOn (fun x => ψ x y) C)
    (hq : ∀ x ∈ C, QuasiconcaveOn ℝ C (ψ x)) (h₀ : ∀ x ∈ C, ψ x x ≤ 0) :
    ∃ x ∈ C, ∀ y ∈ C, ψ x y ≤ 0 := by
  classical
  have hv : Convex ℝ C := hne.elim fun x hx => (hq x hx).convex
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  -- By compactness, finitely many moves are enough.
  suffices h : (univ ∩ ⋂ y : C, {x : C | ψ x y ≤ 0}).Nonempty by
    obtain ⟨x, -, hx⟩ := h
    exact ⟨x, x.2, fun y hy => mem_iInter.mp hx ⟨y, hy⟩⟩
  refine isCompact_univ.inter_iInter_nonempty _ (fun y => isClosed_le
    (continuousOn_iff_continuous_domRestrict.mp (hψ y y.2)) continuous_const) fun s => ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨⟨hne.some, hne.some_mem⟩, by simp⟩
  -- Average these moves with weights from a simplex, which has finite dimension.
  let g : (s → ℝ) →ₗ[ℝ] V := Fintype.linearCombination ℝ fun z : s => (z : C).val
  have hg (w : s → ℝ) : g w = ∑ z, w z • (z : C).val := Fintype.linearCombination_apply ..
  let S : Set (s → ℝ) := convexHull ℝ (range fun z => Pi.single z 1)
  have hS (z : s) : Pi.single z 1 ∈ S := subset_convexHull ℝ _ (mem_range_self z)
  have hgC : MapsTo g S C := by
    refine (convexHull_min ?_ (hv.linear_preimage g) : S ⊆ g ⁻¹' C)
    rintro _ ⟨z, rfl⟩
    simp [hg, Pi.single_apply, ite_smul]
  have hgc : Continuous g := by
    simp only [funext hg]
    fun_prop
  obtain ⟨u, hu, h⟩ := exists_forall_nonpos_of_finiteDimensional
    (C := S) ⟨_, hS ⟨z₀, hz₀⟩⟩ ((finite_range _).isCompact_convexHull ℝ)
    (ψ := fun u v => ψ (g u) (g v))
    (fun v hv' => (hψ _ (hgC hv')).comp hgc.continuousOn hgC)
    (fun u hu r => by
      have : Convex ℝ (S ∩ _) := (convex_convexHull ℝ _).inter ((hq _ (hgC hu) r).linear_preimage g)
      convert this using 1
      ext v
      exact ⟨fun h => ⟨h.1, hgC h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩)
    fun u hu => h₀ _ (hgC hu)
  refine ⟨⟨g u, hgC hu⟩, mem_univ _, mem_iInter₂.mpr fun z hz => ?_⟩
  have := h _ (hS ⟨z, hz⟩)
  simpa [hg, Pi.single_apply, ite_smul] using this

/-- A continuous field on a nonempty compact convex set in finite dimension has a solution of its
variational inequality. The field does not have to be monotone.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and Complementarity
Problems* (2003), vol. I, Corollary 2.2.5, which also states that the set of solutions is compact.
The proof there uses degree theory. -/
theorem exists_solvesVI_of_isCompact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {F : E → E} (hne : K.Nonempty) (hc : IsCompact K)
    (hv : Convex ℝ K) (hF : ContinuousOn F K) : ∃ x : K, SolvesVI K F x := by
  have hq (x : E) : ConcaveOn ℝ K fun y => ⟪F x, x - y⟫ := by
    refine ⟨hv, fun y _ z _ a b _ _ hab => le_of_eq ?_⟩
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right, smul_eq_mul]
    linear_combination hab * ⟪F x, x⟫
  obtain ⟨x, hx, h⟩ := exists_forall_nonpos_of_quasiconcaveOn hne hc
    (ψ := fun x y => ⟪F x, x - y⟫)
    (fun y _ => hF.inner (continuousOn_id.sub continuousOn_const))
    (fun x _ => (hq x).quasiconcaveOn) (by simp)
  refine ⟨⟨x, hx⟩, fun y hy => ?_⟩
  have h₁ := h y hy
  rw [← neg_sub y x, inner_neg_right] at h₁
  exact neg_nonpos.mp h₁

end

end GameTheoryLib.MathlibExtras

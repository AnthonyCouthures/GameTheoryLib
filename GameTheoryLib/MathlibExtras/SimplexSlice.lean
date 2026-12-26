module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field

/-!
# Affine dimension of linear sections of a probability simplex

A linear subspace containing a strictly positive probability vector
loses exactly one dimension on intersection with the simplex.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Filter Module Set Topology

variable {ι : Type*} [Fintype ι]

/-- Probability vectors in a linear subspace, in real coordinates. -/
@[expose] def simplexSlice (K : Submodule ℝ (ι → ℝ)) : Set (ι → ℝ) :=
  {x | x ∈ K ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- Nonnegative vectors of total mass one are exactly the weights of simplex points. -/
theorem exists_weights_eq {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i = 1) :
    ∃ p : StdSimplex ℝ ι, (p.weights : ι → ℝ) = x := by
  change x ∈ Set.range (fun p : StdSimplex ℝ ι => (p.weights : ι → ℝ))
  rw [StdSimplex.range_toFun_comp_weights]
  exact ⟨Set.mem_iInter.mpr hx, hs⟩

/-- Total mass as a linear functional. -/
@[expose] noncomputable def totalMass (ι : Type*) [Fintype ι] : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum ..).symm

@[simp] theorem totalMass_apply (x : ι → ℝ) : totalMass ι x = ∑ i, x i := rfl

variable {K : Submodule ℝ (ι → ℝ)} {p : StdSimplex ℝ ι}

/-- A sufficiently small move along any mass-preserving direction stays
in the slice if the initial point has full support. -/
theorem eventually_mem_simplexSlice (hp : (p.weights : ι → ℝ) ∈ K)
    (hpos : ∀ i, 0 < p.weights i) {v : ι → ℝ} (hv : v ∈ K) (hs : ∑ i, v i = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, (p.weights : ι → ℝ) + t • v ∈ simplexSlice K := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < p.weights i + t * v i := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun t : ℝ => p.weights i + t * v i) :=
      continuous_const.add (continuous_id.mul continuous_const)
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using hpos i))
  filter_upwards [he] with t ht
  exact ⟨K.add_mem hp (K.smul_mem t hv), fun i => (ht i).le,
    by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hs]⟩

/-- Differences within the slice span exactly the mass-preserving directions. -/
theorem vectorSpan_simplexSlice (hp : (p.weights : ι → ℝ) ∈ K)
    (hpos : ∀ i, 0 < p.weights i) :
    vectorSpan ℝ (simplexSlice K) = K ⊓ LinearMap.ker (totalMass ι) := by
  have hmem : (p.weights : ι → ℝ) ∈ simplexSlice K :=
    ⟨hp, p.weights_nonneg, p.total_of_fintype⟩
  apply le_antisymm
  · rw [vectorSpan_eq_span_vsub_set_right ℝ hmem, Submodule.span_le]
    rintro _ ⟨x, ⟨hx, _, hs⟩, rfl⟩
    exact ⟨K.sub_mem hx hp, by simp [vsub_eq_sub, Finset.sum_sub_distrib, hs]⟩
  · intro v hv
    have he := eventually_mem_simplexSlice hp hpos hv.1 hv.2
    obtain ⟨t, ht, ht0⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0)).exists
    have hm := vsub_mem_vectorSpan ℝ ht hmem
    rw [vsub_eq_sub, add_sub_cancel_left] at hm
    simpa only [inv_smul_smul₀ ht0] using (vectorSpan ℝ (simplexSlice K)).smul_mem t⁻¹ hm

/-- With a strictly positive point the affine dimension is exactly one
less than the dimension of the homogeneous solution space. -/
theorem finrank_vectorSpan_simplexSlice (hp : (p.weights : ι → ℝ) ∈ K)
    (hpos : ∀ i, 0 < p.weights i) :
    finrank ℝ (vectorSpan ℝ (simplexSlice K)) + 1 = finrank ℝ K := by
  rw [vectorSpan_simplexSlice hp hpos]
  let S := K ⊓ LinearMap.ker (totalMass ι)
  let x : ι → ℝ := p.weights
  have hx : totalMass ι x = 1 := p.total_of_fintype
  have hne : x ∉ S := fun h => one_ne_zero (hx.symm.trans h.2)
  have he : S ⊔ Submodule.span ℝ {x} = K := by
    refine le_antisymm (sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem ..).mpr hp)) ?_
    intro v hv
    refine Submodule.mem_sup.mpr ⟨v - totalMass ι v • x,
      ⟨K.sub_mem hv (K.smul_mem _ hp), ?_⟩, totalMass ι v • x,
      Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), sub_add_cancel _ _⟩
    change totalMass ι (v - totalMass ι v • x) = 0
    rw [map_sub, map_smul, hx, smul_eq_mul, mul_one, sub_self]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℝ {x})
  rw [he, (Submodule.disjoint_span_singleton_of_notMem hne).eq_bot, finrank_bot, add_zero,
    finrank_span_singleton (show x ≠ 0 from fun e => hne (e.symm ▸ S.zero_mem))] at hd
  exact hd.symm

/-- The subspace of mass-preserving changes has codimension one on a
nonempty type. The truncated formula also holds on an empty type. -/
theorem finrank_ker_totalMass (ι : Type*) [Fintype ι] :
    finrank ℝ (LinearMap.ker (totalMass ι)) = Fintype.card ι - 1 := by
  classical
  have hd := (totalMass ι).finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at hd
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
  · rw [Fintype.card_eq_zero] at hd ⊢
    omega
  have he : LinearMap.range (totalMass ι) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun r => ⟨fun j => if j = i then r else 0, ?_⟩
    simp
  rw [he, finrank_top, finrank_self] at hd
  omega

end

end GameTheoryLib.MathlibExtras

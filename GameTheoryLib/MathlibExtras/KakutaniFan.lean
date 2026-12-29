module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import GameTheoryLib.MathlibExtras.KyFan
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Tactic.LinearCombination

/-!
# Fixed points of set-valued maps on compact convex sets

Let `C` be a nonempty compact convex set in a locally convex Hausdorff space. The space can have
infinite dimension.

* **Kakutani–Fan–Glicksberg**: a set-valued map from `C` to itself has a fixed point `x ∈ Φ x` if
  its values are nonempty, convex and closed, and its graph is closed.
* **Schauder–Tychonoff**: a continuous map from `C` to itself has a fixed point.

The proof uses Ky Fan's inequality. Without a fixed point, a continuous linear function `g`
separates every `x` from `Φ x`. The same `g` also separates `x'` from `Φ x'` for `x'` near `x`,
because the graph is closed. Combine finitely many of these functions with a partition of unity. The
gain from moving from `x` to `y` is the difference of their values. Then every point has a move with
a positive gain, against Ky Fan's inequality.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V] [T2Space V] {C : Set V}

/-- **Kakutani–Fan–Glicksberg fixed-point theorem.** A set-valued map from a nonempty compact convex
set to itself has a fixed point if its values are nonempty and convex, and its graph is closed. The
values are then closed too.

Reference: Aliprantis & Border, *Infinite Dimensional Analysis* (3rd ed., 2006), Corollary 17.55.
The statement here was not compared with it. -/
theorem exists_mem_of_isClosed_graph (hne : C.Nonempty) (hc : IsCompact C) (hv : Convex ℝ C)
    {Φ : V → Set V} (hΦ : ∀ x ∈ C, Φ x ⊆ C) (hΦne : ∀ x ∈ C, (Φ x).Nonempty)
    (hΦv : ∀ x ∈ C, Convex ℝ (Φ x)) (hgr : IsClosed {p : V × V | p.1 ∈ C ∧ p.2 ∈ Φ p.1}) :
    ∃ x ∈ C, x ∈ Φ x := by
  classical
  by_contra! h
  have : CompactSpace C := isCompact_iff_compactSpace.mp hc
  have hclosed (x : V) (hx : x ∈ C) : IsClosed (Φ x) := by
    have := hgr.preimage (f := fun y => (x, y)) (by fun_prop)
    simpa [preimage, hx] using this
  -- Separate every point from its values.
  choose! g u hgu hug using fun x (hx : x ∈ C) =>
    geometric_hahn_banach_point_closed (hΦv x hx) (hclosed x hx) (h x hx)
  have hg (z : V) {X : Type _} [TopologicalSpace X] {k : X → V} (hk : Continuous k) :
      Continuous fun x => g z (k x) := (g z).continuous.comp hk
  let U (z : C) : Set C :=
    {x | g z x < u z} ∩ (Prod.fst '' {p : C × C | (p.2 : V) ∈ Φ p.1 ∧ g z p.2 ≤ u z})ᶜ
  have hU (z : C) : IsOpen (U z) := by
    have h₁ : IsOpen {x : C | g z x < u z} :=
      isOpen_lt (hg z continuous_subtype_val) continuous_const
    have h₂ : IsClosed {p : C × C | (p.2 : V) ∈ Φ p.1 ∧ g z p.2 ≤ u z} := by
      have h₃ : Continuous fun p : C × C => g z p.2 := hg z (by fun_prop)
      have h₄ := hgr.preimage (f := fun p : C × C => ((p.1 : V), (p.2 : V))) (by fun_prop)
      convert h₄.inter (isClosed_le h₃ (continuous_const (y := u z))) using 1
      ext p
      simp
    exact h₁.inter (h₂.isCompact.image continuous_fst).isClosed.isOpen_compl
  have hmem (z : C) : z ∈ U z := by
    refine ⟨hgu z z.2, ?_⟩
    rintro ⟨p, ⟨hp, hle⟩, rfl⟩
    exact (hug p.1 p.1.2 _ hp).not_ge hle
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun z _ =>
    mem_iUnion.mpr ⟨z, hmem z⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ (fun z : t => U z)
    (fun z => hU z) (by simpa [iUnion_subtype] using ht)
  let r (z : t) (x : V) : ℝ := if hx : x ∈ C then ρ z ⟨x, hx⟩ else 0
  have hr (z : t) (x : C) : r z x = ρ z x := by simp [r]
  obtain ⟨x, hx, hmax⟩ := exists_forall_nonpos_of_quasiconcaveOn hne hc
    (ψ := fun x y => ∑ z, r z x * (g z y - g z x))
    (fun y _ => continuousOn_finsetSum _ fun z _ => ContinuousOn.mul
      (continuousOn_iff_continuous_domRestrict.mpr
        ((map_continuous (ρ z)).congr fun x => (hr z x).symm))
      (by fun_prop))
    (fun x _ => ConcaveOn.quasiconcaveOn ⟨hv, fun y _ y' _ a b _ _ hab => le_of_eq (by
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_add, map_smul]
      exact Finset.sum_congr rfl fun z _ => by linear_combination -(r z x * g z x) * hab)⟩)
    (fun x _ => by simp)
  obtain ⟨y, hy⟩ := hΦne x hx
  have hterm (z : t) (hz : 0 < ρ z ⟨x, hx⟩) : g z x < g z y := by
    have hxU : (⟨x, hx⟩ : C) ∈ U z := hρ z (subset_tsupport _ hz.ne')
    refine hxU.1.trans (lt_of_not_ge fun hle => hxU.2 ?_)
    exact ⟨(⟨x, hx⟩, ⟨y, hΦ x hx hy⟩), ⟨hy, hle⟩, rfl⟩
  obtain ⟨z, hz⟩ := ρ.exists_pos (mem_univ ⟨x, hx⟩)
  refine (hmax y (hΦ x hx hy)).not_gt (Finset.sum_pos' (fun z _ => ?_) ⟨z, Finset.mem_univ z, ?_⟩)
  · rw [hr z ⟨x, hx⟩]
    rcases (ρ.nonneg z ⟨x, hx⟩).eq_or_lt with h0 | h0
    · simp [← h0]
    · exact mul_nonneg h0.le (sub_nonneg.mpr (hterm z h0).le)
  · rw [hr z ⟨x, hx⟩]
    exact mul_pos hz (sub_pos.mpr (hterm z hz))

/-- **Schauder–Tychonoff fixed-point theorem.** A continuous map from a nonempty compact convex set
to itself has a fixed point.

Reference: Aliprantis & Border, *Infinite Dimensional Analysis* (3rd ed., 2006), Corollary 17.56,
as the Brouwer–Schauder–Tychonoff theorem. The statement here was not compared with it. -/
theorem exists_fixedPoint_of_isCompact_of_locallyConvexSpace (hne : C.Nonempty) (hc : IsCompact C)
    (hv : Convex ℝ C) {f : V → V} (hf : ContinuousOn f C) (hfC : MapsTo f C C) :
    ∃ x ∈ C, f x = x := by
  obtain ⟨x, hx, h⟩ := exists_mem_of_isClosed_graph hne hc hv (Φ := fun x => {f x})
    (fun x hx => singleton_subset_iff.mpr (hfC hx)) (fun _ _ => singleton_nonempty _)
    (fun _ _ => convex_singleton _) (by
      convert (hc.image_of_continuousOn (continuousOn_id.prodMk hf)).isClosed using 1
      ext ⟨x, y⟩
      simp +contextual [Prod.ext_iff, eq_comm])
  exact ⟨x, hx, h.symm⟩

end

end GameTheoryLib.MathlibExtras

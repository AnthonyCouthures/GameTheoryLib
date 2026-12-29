module

public import GameTheoryLib.MathlibExtras.DiscountedComparison

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Patient limits of finite Markov chains

Every reward is the sum of a harmonic function and a difference between a
function and its next conditional mean. Only the harmonic part survives
in the limit. Neither irreducibility nor aperiodicity is needed.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Convexity
open scoped Topology

variable {S : Type*} [Finite S] (P : S → StdSimplex ℝ S)

/-- Split a finite Markov reward into its harmonic component and a coboundary. -/
theorem exists_harmonic_decomposition (f : S → ℝ) :
    ∃ g h : S → ℝ, nextMean P g = g ∧ f = h - nextMean P h + g := by
  let T : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := nextMean P
      map_add' := fun a b => funext fun s => iConvexComb_add _ _ _
      map_smul' := fun c a => funext fun s => iConvexComb_const_mul _ _ _ }
  let D := LinearMap.id - T
  have hd : Disjoint (LinearMap.range D) (LinearMap.ker D) := by
    refine Submodule.disjoint_def.mpr ?_
    rintro g ⟨h, rfl⟩ hg
    have hg' : nextMean P (D h) = D h :=
      (sub_eq_zero.mp (LinearMap.mem_ker.mp hg : D h - T (D h) = 0)).symm
    have he (n : ℕ) (s : S) : (nextMean P)^[n] h s = h s - n * D h s := by
      induction n generalizing s with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', show (nextMean P)^[n] h = _ from funext ih,
          nextMean, iConvexComb_sub, iConvexComb_const_mul]
        have h₁ : (P s).iConvexComb (D h) = D h s := congrFun hg' s
        have h₂ : (P s).iConvexComb h = h s - D h s := (sub_sub_cancel (h s) (T h s)).symm
        rw [h₁, h₂, Nat.cast_succ]; ring
    obtain ⟨M, hM⟩ := (Set.finite_range fun s => |h s|).bddAbove
    have hb (s) : |h s| ≤ M := hM ⟨s, rfl⟩
    funext s
    by_contra hn
    obtain ⟨n, hn'⟩ := exists_nat_gt ((M + M) / |D h s|)
    have hv := (div_lt_iff₀ (abs_pos.mpr hn)).mp hn'
    have h₀ := abs_iterate_nextMean_le P hb n s
    rw [he] at h₀
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n), ← abs_mul] at hv
    exact (not_lt.mpr ((abs_sub (h s) (h s - n * D h s)).trans
      (add_le_add (hb s) h₀))) (by simpa using hv)
  have ht := Submodule.eq_top_of_disjoint _ _ D.finrank_range_add_finrank_ker.ge hd
  have hf : f ∈ LinearMap.range D ⊔ LinearMap.ker D := ht.symm ▸ Submodule.mem_top
  obtain ⟨_, ⟨h, rfl⟩, g, hg, he⟩ := Submodule.mem_sup.mp hf
  exact ⟨g, h, (sub_eq_zero.mp (LinearMap.mem_ker.mp hg : g - T g = 0)).symm, he.symm⟩

/-- Normalized discounted rewards on a finite Markov chain converge
as the discount approaches one. -/
theorem exists_tendsto_markovAverage {ι : Type*} {l : Filter ι} {d : ι → ℝ}
    (hd : Tendsto d l (𝓝 1)) (hδ : ∀ t, d t ∈ Set.Ico (0 : ℝ) 1) (f : S → ℝ) :
    ∃ g : S → ℝ, ∀ s, Tendsto (fun t => markovAverage P (d t) f s) l (𝓝 (g s)) := by
  obtain ⟨g, h, hg, rfl⟩ := exists_harmonic_decomposition P f
  obtain ⟨M, hM⟩ := (Set.finite_range fun s => |nextMean P h s|).bddAbove
  have hb (s) : |nextMean P h s| ≤ M := hM ⟨s, rfl⟩
  let V (t : ι) := markovAverage P (d t) (nextMean P h)
  let W (t : ι) (s : S) := (1 - d t) * (h s - V t s) + g s
  have he (t : ι) : W t = markovAverage P (d t) (h - nextMean P h + g) := by
    have ha : |d t| < 1 := (abs_of_nonneg (hδ t).1).trans_lt (hδ t).2
    have hw : W t = discountedSum P (d t) ((1 - d t) • (h - nextMean P h + g)) := by
      refine eq_discountedSum ha fun s => ?_
      have hv : V t s = (1 - d t) * (P s).iConvexComb h + d t * (P s).iConvexComb (V t) :=
        markovAverage_eq (hδ t).1 (hδ t).2 hb s
      simp only [W, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, nextMean,
        iConvexComb_add, iConvexComb_const_mul, iConvexComb_sub]
      rw [show (P s).iConvexComb g = g s from congrFun hg s, hv]
      ring
    rw [hw, discountedSum_smul ha]
    rfl
  refine ⟨g, fun s => ?_⟩
  have hz : Tendsto (fun t => (1 - d t) * (h s - V t s)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun t => norm_nonneg _)
      (g := fun t => (1 - d t) * (|h s| + M)) ?_ ?_
    · intro t
      have hh := sub_nonneg.mpr (hδ t).2.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add le_rfl
        (abs_markovAverage_le (hδ t).1 (hδ t).2 hb s))) hh
    · simpa using (hd.const_sub 1).mul_const (|h s| + M)
  simp_rw [← he]
  simpa only [zero_add] using hz.add_const (g s)

end

end GameTheoryLib.MathlibExtras

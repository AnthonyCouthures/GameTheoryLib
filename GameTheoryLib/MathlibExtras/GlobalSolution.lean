module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-!
# Global solutions of bounded Lipschitz differential equations

Mathlib solves a differential equation on a time interval that depends on the equation. If the
vector field is bounded and Lipschitz, then there is a solution for all nonnegative times.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded Lipschitz vector field on a Banach space has an integral curve on `[0, ∞)` from every
starting point. -/
theorem exists_forall_hasDerivWithinAt_Ici [CompleteSpace E] {f : E → E} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hL : ∀ y, ‖f y‖ ≤ L) (y₀ : E) :
    ∃ y : ℝ → E, y 0 = y₀ ∧ ∀ t, 0 ≤ t → HasDerivWithinAt y (f (y t)) (Ici 0) t := by
  -- Solutions on the intervals `[0, n]`.
  have hsol (n : ℕ) : ∃ y : ℝ → E, y 0 = y₀ ∧
      ∀ t ∈ Icc (0 : ℝ) n, HasDerivWithinAt y (f (y t)) (Icc 0 n) t := by
    have h : IsPicardLindelof (fun _ => f) (tmin := 0) (tmax := n)
        ⟨0, le_rfl, Nat.cast_nonneg n⟩ y₀ (L * n) 0 L K :=
      { lipschitzOnWith := fun _ _ => hf.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ y _ => hL y
        mul_max_le := by simp }
    exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose y hy₀ hy using hsol
  have hright {n : ℕ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) n) :
      HasDerivWithinAt (y n) (f (y n t)) (Ici 0) t :=
    (hy n t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds ht.2))
        fun _ hs => ⟨hs.1, hs.2.le⟩)
  -- The solutions agree where both are defined.
  have heq {m n : ℕ} (hmn : m ≤ n) : EqOn (y m) (y n) (Icc 0 m) := by
    have hmn' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => univ) (K := K)
      (fun _ _ => hf.lipschitzOnWith) (fun t ht => (hy m t ht).continuousWithinAt)
      (fun t ht => (hright ht).mono (Ici_subset_Ici.mpr ht.1)) (fun _ _ => mem_univ _)
      (fun t ht => ?_) (fun t ht => ?_) (fun _ _ => mem_univ _) (by rw [hy₀, hy₀])
    · exact (hy n t ⟨ht.1, ht.2.trans hmn'⟩).continuousWithinAt.mono (Icc_subset_Icc_right hmn')
    · exact (hright ⟨ht.1, ht.2.trans_le hmn'⟩).mono (Ici_subset_Ici.mpr ht.1)
  have hglue {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) n) : y (⌈t⌉₊ + 1) t = y n t := by
    have ht' : t ∈ Icc (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) := by
      refine ⟨ht.1, (Nat.le_ceil t).trans ?_⟩
      exact_mod_cast Nat.le_succ _
    rcases le_total (⌈t⌉₊ + 1) n with hn | hn
    · exact heq hn ht'
    · exact (heq hn ht).symm
  refine ⟨fun t => y (⌈t⌉₊ + 1) t, hy₀ _, fun t ht => ?_⟩
  have htn : t ∈ Ico (0 : ℝ) (⌈t⌉₊ + 1 : ℕ) := by
    refine ⟨ht, (Nat.le_ceil t).trans_lt ?_⟩
    exact_mod_cast Nat.lt_succ_self _
  refine (hright htn).congr_of_eventuallyEq ?_ rfl
  exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds htn.2))
    fun _ hs => hglue ⟨hs.1, hs.2.le⟩

end

end GameTheoryLib.MathlibExtras

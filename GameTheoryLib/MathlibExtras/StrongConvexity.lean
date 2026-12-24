module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Order.Filter.Extr

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Growth of strongly convex functions

A strongly convex function grows at least quadratically away from a minimizer on
its domain. The minimizer can lie on the boundary, and no derivative is needed.
-/

namespace GameTheoryLib.MathlibExtras

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {f : E → ℝ} {m : ℝ}
  {x y : E}

/-- On its domain, an `m`-strongly convex function exceeds its minimum by at least
`m / 2` times the squared distance to the minimizer. -/
theorem add_sq_norm_sub_le_of_isMinOn (hf : StrongConvexOn K m f) (hx : x ∈ K)
    (hmin : IsMinOn f K x) (hy : y ∈ K) : f x + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have key (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
      (1 - t) * (m / 2 * ‖y - x‖ ^ 2) ≤ f y - f x := by
    have hmem : t • y + (1 - t) • x ∈ K :=
      hf.1 hy hx ht.le (sub_nonneg.mpr ht'.le) (add_sub_cancel t 1)
    have h := (isMinOn_iff.mp hmin _ hmem).trans
      (hf.2 hy hx ht.le (sub_nonneg.mpr ht'.le) (add_sub_cancel t 1))
    simp only [smul_eq_mul] at h
    refine le_of_mul_le_mul_left ?_ ht
    linarith only [h]
  have hlim : Filter.Tendsto (fun t : ℝ => (1 - t) * (m / 2 * ‖y - x‖ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (m / 2 * ‖y - x‖ ^ 2)) := by
    have hc : Continuous fun t : ℝ => (1 - t) * (m / 2 * ‖y - x‖ ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using key t ht.1 ht.2)
  linarith only [hle]

end

end GameTheoryLib.MathlibExtras

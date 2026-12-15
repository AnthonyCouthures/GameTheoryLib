module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# First-order optimality on a convex set

Feasible line segments give the necessary directional inequalities, even at
a boundary point. Applying the same argument to the hypograph gives the
supporting inequality for a concave function.
-/

namespace GameTheoryLib

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {f : E → ℝ} {D : E →L[ℝ] ℝ} {x y : E}

/-- A derivative within the domain of a concave function gives an upper
bound on the gain from moving to any other point of the domain. -/
theorem sub_le_fderiv_of_concaveOn (hf : ConcaveOn ℝ s f) (hx : x ∈ s)
    (hd : HasFDerivWithinAt f D s x) (hy : y ∈ s) :
    f y - f x ≤ D (y - x) := by
  let H := {p : E × ℝ | p.1 ∈ s ∧ p.2 ≤ f p.1}
  have hmax : IsMaxOn (fun p : E × ℝ => p.2 - f p.1) H (x, f x) := by
    refine isMaxOn_iff.mpr fun p hp => ?_
    exact sub_nonpos.mpr hp.2 |>.trans_eq (sub_self (f x)).symm
  have hcomp := hd.comp (x, f x) hasFDerivWithinAt_fst
    (show Set.MapsTo Prod.fst H s from fun _ hp => hp.1)
  have hseg : segment ℝ (x, f x) (y, f y) ⊆ H :=
    hf.convex_hypograph.segment_subset ⟨hx, le_rfl⟩ ⟨hy, le_rfl⟩
  exact sub_nonpos.mp (hmax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hasFDerivWithinAt_snd.sub hcomp) (sub_mem_posTangentConeAt_of_segment_subset hseg))

/-- A feasible point maximizes a concave function exactly when its derivative
is nonpositive in every feasible direction. Differentiability within the
domain at the candidate alone suffices.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems* (2003), vol. I, §1.3. -/
theorem isMaxOn_iff_fderiv_nonpos (hf : ConcaveOn ℝ s f) (hx : x ∈ s)
    (hd : HasFDerivWithinAt f D s x) :
    IsMaxOn f s x ↔ ∀ y ∈ s, D (y - x) ≤ 0 := by
  constructor
  · intro hm y hy
    exact hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hd
      (sub_mem_posTangentConeAt_of_segment_subset (hf.1.segment_subset hx hy))
  · intro h
    exact isMaxOn_iff.mpr fun y hy =>
      sub_nonpos.mp ((sub_le_fderiv_of_concaveOn hf hx hd hy).trans (h y hy))

end

end GameTheoryLib

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Uniqueness of a nearest point in a subspace

The comparison with every point of the subspace characterizes the orthogonal projection.
-/

namespace GameTheoryLib.MathlibExtras

public section

/-- A point of a subspace minimizes distance exactly when it is the orthogonal projection. -/
theorem nearest_iff_eq_starProjection {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (u v : E) :
    (v ∈ K ∧ ∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖) ↔ v = K.starProjection u := by
  have hmin (w : E) (hw : w ∈ K) : ‖u - K.starProjection u‖ ≤ ‖u - w‖ := by
    rw [Submodule.starProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨w, hw⟩ : K)
  constructor
  · rintro ⟨hv, h⟩
    apply Eq.symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv
    rw [← K.norm_eq_iInf_iff_inner_eq_zero hv, ← Submodule.starProjection_minimal]
    exact le_antisymm (h _ (K.starProjection_apply_mem u)) (hmin v hv)
  · rintro rfl
    exact ⟨K.starProjection_apply_mem u, hmin⟩

end

end GameTheoryLib.MathlibExtras

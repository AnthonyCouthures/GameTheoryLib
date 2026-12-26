module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Moore–Penrose pseudoinverse

Project onto the range and invert the restriction to the orthogonal complement
of the kernel. This gives both projections and the Penrose equations without a
choice of bases or a singular value decomposition. The dagger in this module's
documentation denotes the pseudoinverse. In Lean we write `pinv L` to avoid a
collision with the notation for adjoints.
-/

namespace GameTheoryLib.MathlibExtras

public section

open LinearMap
open scoped InnerProductSpace

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- The four Penrose equations for a linear map `L` and a proposed inverse `P`. -/
structure IsPenrose [FiniteDimensional 𝕜 F] (L : E →ₗ[𝕜] F) (P : F →ₗ[𝕜] E) : Prop where
  /-- The composite acts as the identity on the range of `L`. -/
  left : L ∘ₗ P ∘ₗ L = L
  /-- The reverse composite acts as the identity on the range of `P`. -/
  right : P ∘ₗ L ∘ₗ P = P
  /-- The projection on the codomain is self-adjoint. -/
  range_adjoint : (L ∘ₗ P).adjoint = L ∘ₗ P
  /-- The projection on the domain is self-adjoint. -/
  domain_adjoint : (P ∘ₗ L).adjoint = P ∘ₗ L

/-- Moore–Penrose pseudoinverse of a finite-dimensional linear map.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §§4.1–4.2. -/
noncomputable def pinv (L : E →ₗ[𝕜] F) : F →ₗ[𝕜] E :=
  L.kerᗮ.subtype ∘ₗ (L.kerComplementEquivRange L.ker.isCompl_orthogonal.symm).symm.toLinearMap ∘ₗ
    L.range.orthogonalProjectionOnto.toLinearMap

/-- The pseudoinverse always returns a vector perpendicular to the kernel. -/
theorem pinv_apply_mem (L : E →ₗ[𝕜] F) (y : F) : pinv L y ∈ L.kerᗮ :=
  Subtype.property ((L.kerComplementEquivRange L.ker.isCompl_orthogonal.symm).symm
    (L.range.orthogonalProjectionOnto y))

/-- The fitted value is the orthogonal projection of the data onto the range. -/
theorem apply_pinv_apply (L : E →ₗ[𝕜] F) (y : F) :
    L (pinv L y) = L.range.starProjection y :=
  congrArg Subtype.val ((L.kerComplementEquivRange L.ker.isCompl_orthogonal.symm).apply_symm_apply
    (L.range.orthogonalProjectionOnto y))

/-- The pseudoinverse recovers exactly the component orthogonal to the kernel. -/
theorem pinv_apply_apply (L : E →ₗ[𝕜] F) (x : E) :
    pinv L (L x) = L.kerᗮ.starProjection x := by
  symm
  apply Submodule.eq_starProjection_of_mem_orthogonal (pinv_apply_mem L _)
  rw [Submodule.orthogonal_orthogonal, mem_ker, map_sub, apply_pinv_apply,
    Submodule.starProjection_eq_self_iff.mpr (L.mem_range_self x), sub_self]

/-- The projection identity `L L† = P_{im L}`. -/
theorem comp_pinv (L : E →ₗ[𝕜] F) : L ∘ₗ pinv L = L.range.starProjection.toLinearMap :=
  LinearMap.ext (apply_pinv_apply L)

/-- The projection identity `L† L = P_{(ker L)ᗮ}`. -/
theorem pinv_comp (L : E →ₗ[𝕜] F) : pinv L ∘ₗ L = L.kerᗮ.starProjection.toLinearMap :=
  LinearMap.ext (pinv_apply_apply L)

/-- The projection construction satisfies all four Penrose equations. -/
theorem isPenrose_pinv [FiniteDimensional 𝕜 F] (L : E →ₗ[𝕜] F) : IsPenrose L (pinv L) where
  left := by
    ext x
    rw [comp_apply, comp_apply, apply_pinv_apply,
      Submodule.starProjection_eq_self_iff.mpr (L.mem_range_self x)]
  right := by
    ext y
    rw [comp_apply, comp_apply, pinv_apply_apply,
      Submodule.starProjection_eq_self_iff.mpr (pinv_apply_mem L y)]
  range_adjoint := by rw [comp_pinv, L.range.starProjection_isSymmetric.adjoint_eq]
  domain_adjoint := by rw [pinv_comp, L.kerᗮ.starProjection_isSymmetric.adjoint_eq]

/-- Least-squares characterization of the minimum-norm solution. -/
theorem pinv_eq_of_mem_orthogonal (L : E →ₗ[𝕜] F) {x : E} {y : F}
    (hx : x ∈ L.kerᗮ) (hy : y - L x ∈ L.rangeᗮ) : pinv L y = x := by
  have he : L (pinv L y) = L x := (apply_pinv_apply L y).trans
    (Submodule.eq_starProjection_of_mem_orthogonal (L.mem_range_self x) hy)
  have h := congrArg (pinv L) he
  rwa [pinv_apply_apply, pinv_apply_apply,
    Submodule.starProjection_eq_self_iff.mpr (pinv_apply_mem L y),
    Submodule.starProjection_eq_self_iff.mpr hx] at h

/-- The pseudoinverse kills all components orthogonal to the range. -/
theorem pinv_comp_eq_zero_of_isOrtho_range {L : E →ₗ[𝕜] F} {M : G →ₗ[𝕜] F}
    (h : L.range ⟂ M.range) : pinv L ∘ₗ M = 0 := by
  ext x
  change pinv L (M x) = 0
  refine pinv_eq_of_mem_orthogonal L (Submodule.zero_mem _) ?_
  rw [map_zero, sub_zero]
  exact h.symm (M.mem_range_self x)

variable [FiniteDimensional 𝕜 F]

/-- Uniqueness of the Moore–Penrose pseudoinverse. -/
theorem pinv_eq_of_isPenrose {L : E →ₗ[𝕜] F} {P : F →ₗ[𝕜] E} (h : IsPenrose L P) :
    pinv L = P := by
  ext y
  apply pinv_eq_of_mem_orthogonal
  · rw [Submodule.mem_orthogonal]
    intro x hx
    have hP : (P ∘ₗ L) (P y) = P y := LinearMap.congr_fun h.right y
    rw [← hP, ← h.domain_adjoint, adjoint_inner_right, comp_apply, mem_ker.mp hx,
      map_zero, inner_zero_left]
  · rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    have hL : (L ∘ₗ P) (L x) = L x := LinearMap.congr_fun h.left x
    change ⟪L x, y - (L ∘ₗ P) y⟫_𝕜 = 0
    rw [inner_sub_right, ← h.range_adjoint, adjoint_inner_right, hL, sub_self]

/-- Computing the pseudoinverse by the normal equations.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.4(ii). -/
theorem pinv_adjoint_comp_self_comp_adjoint (L : E →ₗ[𝕜] F) :
    pinv (L.adjoint ∘ₗ L) ∘ₗ L.adjoint = pinv L := by
  ext y
  have hn := Submodule.sub_starProjection_mem_orthogonal (K := L.range) y
  rw [orthogonal_range, mem_ker, map_sub, sub_eq_zero, ← apply_pinv_apply] at hn
  rw [comp_apply, hn, ← comp_apply L.adjoint L, pinv_apply_apply, ker_adjoint_comp_self,
    Submodule.starProjection_eq_self_iff.mpr (pinv_apply_mem L y)]

/-- Scaling the operator scales the pseudoinverse reciprocally, including at zero. -/
theorem pinv_smul (c : 𝕜) (L : E →ₗ[𝕜] F) : pinv (c • L) = c⁻¹ • pinv L := by
  apply pinv_eq_of_isPenrose
  by_cases hc : c = 0
  · subst c
    constructor <;> simp
  have h := isPenrose_pinv L
  have h₁ : (c • L) ∘ₗ (c⁻¹ • pinv L) = L ∘ₗ pinv L := by
    rw [smul_comp, comp_smul, smul_inv_smul₀ hc]
  have h₂ : (c⁻¹ • pinv L) ∘ₗ (c • L) = pinv L ∘ₗ L := by
    rw [smul_comp, comp_smul, inv_smul_smul₀ hc]
  constructor
  · rw [h₂, smul_comp, h.left]
  · rw [h₁, smul_comp, h.right]
  · rw [h₁, h.range_adjoint]
  · rw [h₂, h.domain_adjoint]

/-- A partial isometry has its adjoint as pseudoinverse. It suffices to
preserve inner products on the orthogonal complement of the kernel. -/
theorem pinv_eq_adjoint_of_isometry (L : E →ₗ[𝕜] F)
    (h : ∀ x ∈ L.kerᗮ, ∀ z ∈ L.kerᗮ, ⟪L x, L z⟫_𝕜 = ⟪x, z⟫_𝕜) :
    pinv L = L.adjoint := by
  ext y
  apply ext_inner_right 𝕜
  intro x
  have h₁ : L.kerᗮ.starProjection (pinv L y) = pinv L y :=
    Submodule.starProjection_eq_self_iff.mpr (pinv_apply_mem L y)
  have h₂ : L.range.starProjection (L x) = L x :=
    Submodule.starProjection_eq_self_iff.mpr (L.mem_range_self x)
  have he := h _ (pinv_apply_mem L y) _ (pinv_apply_mem L (L x))
  rw [apply_pinv_apply, apply_pinv_apply, h₂, pinv_apply_apply,
    ← Submodule.inner_starProjection_left_eq_right, h₁,
    Submodule.inner_starProjection_left_eq_right, h₂] at he
  rw [adjoint_inner_left, he]

end

end GameTheoryLib.MathlibExtras

module

public import GameTheoryLib.NormalForm.Decomposition.Harmonic
public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Orthogonal Hodge decomposition of finite normal-form games

Every finite normal-form game over fixed action sets `A : N → Type*`
admits a unique orthogonal decomposition

`u = u_pot + u_harm + u_nonstrat`

into a normalized exact potential game (`𝒫_norm`), a normalized harmonic game
(`ℋ_norm`), and a non-strategic game (`𝒩`). Dropping the non-strategic
component leaves all unilateral payoff differences unchanged, preserving both
pure and mixed Nash equilibria.
-/

namespace GameTheoryLib.PayoffSpace

public section

open scoped RealInnerProductSpace

variable {N : Type*} (A : N → Type*)
variable [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]

/-! ### Orthogonal Hodge projections and basic orthogonality -/

/-- Normalized potential games are orthogonal to non-strategic games. -/
theorem isOrtho_normalizedPotential_nonStrategic :
    normalizedPotentialSubspace A ⟂ nonStrategicSubspace A :=
  inf_le_left

/-- Normalized harmonic games are orthogonal to non-strategic games. -/
theorem isOrtho_normalizedHarmonic_nonStrategic :
    normalizedHarmonicSubspace A ⟂ nonStrategicSubspace A :=
  inf_le_left

/-- Orthogonal projection onto the normalized potential subspace `𝒫_norm`. -/
noncomputable def potentialComponent : PayoffSpace A ℝ →ₗ[ℝ] PayoffSpace A ℝ :=
  (normalizedPotentialSubspace A).starProjection.toLinearMap

/-- Orthogonal projection onto the normalized harmonic subspace `ℋ_norm`. -/
noncomputable def harmonicComponent : PayoffSpace A ℝ →ₗ[ℝ] PayoffSpace A ℝ :=
  (normalizedHarmonicSubspace A).starProjection.toLinearMap

/-- Orthogonal projection onto the non-strategic subspace `𝒩`. -/
noncomputable def nonStrategicComponent : PayoffSpace A ℝ →ₗ[ℝ] PayoffSpace A ℝ :=
  (nonStrategicSubspace A).starProjection.toLinearMap

/-- The non-strategic component takes own-action averages. -/
theorem nonStrategicComponent_eq_nonStrategicProj (u : PayoffSpace A ℝ) :
    nonStrategicComponent A u = nonStrategicProj A u :=
  starProjection_nonStrategicSubspace A u

/-- The potential component lies in `𝒫_norm`. -/
theorem potentialComponent_mem (u : PayoffSpace A ℝ) :
    potentialComponent A u ∈ normalizedPotentialSubspace A :=
  Submodule.starProjection_apply_mem _ u

/-- The harmonic component lies in `ℋ_norm`. -/
theorem harmonicComponent_mem (u : PayoffSpace A ℝ) :
    harmonicComponent A u ∈ normalizedHarmonicSubspace A :=
  Submodule.starProjection_apply_mem _ u

/-- The non-strategic component lies in `𝒩`. -/
theorem nonStrategicComponent_mem (u : PayoffSpace A ℝ) :
    nonStrategicComponent A u ∈ nonStrategicSubspace A :=
  Submodule.starProjection_apply_mem _ u

/-- A game has zero non-strategic component if and only if it is normalized (`u ∈ 𝒩ᗮ`). -/
theorem nonStrategicComponent_eq_zero_iff (u : PayoffSpace A ℝ) :
    nonStrategicComponent A u = 0 ↔ u ∈ (nonStrategicSubspace A)ᗮ :=
  (nonStrategicSubspace A).starProjection_apply_eq_zero_iff

/-- Uniqueness of the non-strategic component in any Hodge decomposition `u = p + h + n`. -/
theorem nonStrategicComponent_eq_of_hodge {u p h n : PayoffSpace A ℝ}
    (hp : p ∈ normalizedPotentialSubspace A) (hh : h ∈ normalizedHarmonicSubspace A)
    (hn : n ∈ nonStrategicSubspace A) (hsum : p + h + n = u) :
    nonStrategicComponent A u = n := by
  rw [← hsum]
  change (nonStrategicSubspace A).starProjection (p + h + n) = n
  rw [map_add, map_add,
    (nonStrategicSubspace A).starProjection_apply_eq_zero_iff.mpr
      (isOrtho_normalizedPotential_nonStrategic A hp),
    (nonStrategicSubspace A).starProjection_apply_eq_zero_iff.mpr
      (isOrtho_normalizedHarmonic_nonStrategic A hh),
    Submodule.starProjection_eq_self_iff.mpr hn,
    zero_add, zero_add]

/-- Index type for the three orthogonal components of the Hodge decomposition. -/
inductive HodgePart where
  /-- Normalized exact potential games `𝒫_norm`. -/
  | potential
  /-- Normalized harmonic games `ℋ_norm`. -/
  | harmonic
  /-- Non-strategic games `𝒩`. -/
  | nonStrategic
  deriving DecidableEq

/-- The indexed family of the three Hodge subspaces `𝒫_norm`, `ℋ_norm`, `𝒩`. -/
noncomputable def hodgeSubspace : HodgePart → Submodule ℝ (PayoffSpace A ℝ)
  | .potential => normalizedPotentialSubspace A
  | .harmonic => normalizedHarmonicSubspace A
  | .nonStrategic => nonStrategicSubspace A

/-! ### Orthogonal Hodge decomposition on finite action sets -/

/-- Normalized potential games are orthogonal to normalized harmonic games.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 4.1. -/
theorem isOrtho_normalizedPotential_normalizedHarmonic :
    normalizedPotentialSubspace A ⟂ normalizedHarmonicSubspace A := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro p hp h hh
  rw [← inner_payoffDiff_of_mem_orthogonal A p hh.1]
  obtain ⟨φ, hφ⟩ := hp.2
  have hdiv : divergence A (payoffDiff A h) = 0 := hh.2
  rw [← hφ, inner_coboundary_left, hdiv, inner_zero_right]

private theorem sup_normalizedPotential_normalizedHarmonic :
    normalizedPotentialSubspace A ⊔ normalizedHarmonicSubspace A =
      (nonStrategicSubspace A)ᗮ := by
  apply le_antisymm (sup_le inf_le_left inf_le_left)
  intro u hu
  let K : Submodule ℝ (FlowSpace A) := LinearMap.range (coboundary A)
  let X_pot : FlowSpace A := K.starProjection (payoffDiff A u)
  let X_harm : FlowSpace A := payoffDiff A u - X_pot
  have hpot_mem_K : X_pot ∈ K := Submodule.starProjection_apply_mem K _
  have hpot_mem_D : X_pot ∈ LinearMap.range (payoffDiff A) :=
    range_coboundary_le_range_payoffDiff A hpot_mem_K
  have hharm_mem_ker : X_harm ∈ LinearMap.ker (divergence A) := by
    rw [← orthogonal_range_coboundary]
    exact Submodule.sub_starProjection_mem_orthogonal (K := K) (payoffDiff A u)
  have hharm_mem_D : X_harm ∈ LinearMap.range (payoffDiff A) :=
    Submodule.sub_mem _ ⟨u, rfl⟩ hpot_mem_D
  let p := (payoffDiffEquiv A).symm ⟨X_pot, hpot_mem_D⟩
  let h := (payoffDiffEquiv A).symm ⟨X_harm, hharm_mem_D⟩
  have hDp : payoffDiff A p.val = X_pot := by
    simpa only [payoffDiffEquiv_apply] using
      congrArg Subtype.val ((payoffDiffEquiv A).apply_symm_apply ⟨X_pot, hpot_mem_D⟩)
  have hDh : payoffDiff A h.val = X_harm := by
    simpa only [payoffDiffEquiv_apply] using
      congrArg Subtype.val ((payoffDiffEquiv A).apply_symm_apply ⟨X_harm, hharm_mem_D⟩)
  have hp : p.val ∈ normalizedPotentialSubspace A :=
    ⟨p.property, by change payoffDiff A p.val ∈ K; rw [hDp]; exact hpot_mem_K⟩
  have hh : h.val ∈ normalizedHarmonicSubspace A :=
    ⟨h.property, by change divergence A (payoffDiff A h.val) = 0; rw [hDh]; exact hharm_mem_ker⟩
  have hsum : p.val + h.val = u := by
    have hinj : payoffDiffEquiv A ⟨p.val + h.val, Submodule.add_mem _ p.property h.property⟩ =
        payoffDiffEquiv A ⟨u, hu⟩ := by
      apply Subtype.ext
      simp only [payoffDiffEquiv_apply, map_add, hDp, hDh, X_harm, add_sub_cancel]
    exact congrArg Subtype.val ((payoffDiffEquiv A).injective hinj)
  rw [Submodule.mem_sup]
  exact ⟨p.val, hp, h.val, hh, hsum⟩

/-- The three Hodge subspaces span the entire payoff space `PayoffSpace A ℝ`. -/
theorem sup_hodge_subspaces :
    normalizedPotentialSubspace A ⊔ normalizedHarmonicSubspace A ⊔
      nonStrategicSubspace A = ⊤ := by
  rw [sup_normalizedPotential_normalizedHarmonic, sup_comm,
    Submodule.sup_orthogonal_of_hasOrthogonalProjection]

/-- Uniqueness of the potential component in any Hodge decomposition `u = p + h + n`. -/
theorem potentialComponent_eq_of_hodge {u p h n : PayoffSpace A ℝ}
    (hp : p ∈ normalizedPotentialSubspace A) (hh : h ∈ normalizedHarmonicSubspace A)
    (hn : n ∈ nonStrategicSubspace A) (hsum : p + h + n = u) :
    potentialComponent A u = p := by
  rw [← hsum]
  change (normalizedPotentialSubspace A).starProjection (p + h + n) = p
  rw [map_add, map_add,
    Submodule.starProjection_eq_self_iff.mpr hp,
    (normalizedPotentialSubspace A).starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_normalizedPotential_normalizedHarmonic A).symm hh),
    (normalizedPotentialSubspace A).starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_normalizedPotential_nonStrategic A).symm hn),
    add_zero, add_zero]

/-- Uniqueness of the harmonic component in any Hodge decomposition `u = p + h + n`. -/
theorem harmonicComponent_eq_of_hodge {u p h n : PayoffSpace A ℝ}
    (hp : p ∈ normalizedPotentialSubspace A) (hh : h ∈ normalizedHarmonicSubspace A)
    (hn : n ∈ nonStrategicSubspace A) (hsum : p + h + n = u) :
    harmonicComponent A u = h := by
  rw [← hsum]
  change (normalizedHarmonicSubspace A).starProjection (p + h + n) = h
  rw [map_add, map_add,
    (normalizedHarmonicSubspace A).starProjection_apply_eq_zero_iff.mpr
      (isOrtho_normalizedPotential_normalizedHarmonic A hp),
    Submodule.starProjection_eq_self_iff.mpr hh,
    (normalizedHarmonicSubspace A).starProjection_apply_eq_zero_iff.mpr
      ((isOrtho_normalizedHarmonic_nonStrategic A).symm hn),
    zero_add, add_zero]

/-- Every finite game decomposes as the sum of its orthogonal potential,
harmonic, and non-strategic projections: `u_pot + u_harm + u_nonstrat = u`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 4.1. -/
theorem hodge_add (u : PayoffSpace A ℝ) :
    potentialComponent A u + harmonicComponent A u + nonStrategicComponent A u = u := by
  have hu : u ∈ normalizedPotentialSubspace A ⊔ normalizedHarmonicSubspace A ⊔
      nonStrategicSubspace A := by
    rw [sup_hodge_subspaces]
    exact Submodule.mem_top
  rw [Submodule.mem_sup] at hu
  obtain ⟨s, hs, n, hn, hsnu⟩ := hu
  rw [Submodule.mem_sup] at hs
  obtain ⟨p, hp, h, hh, hphs⟩ := hs
  have hsum : p + h + n = u := by rw [hphs, hsnu]
  rw [potentialComponent_eq_of_hodge A hp hh hn hsum,
    harmonicComponent_eq_of_hodge A hp hh hn hsum,
    nonStrategicComponent_eq_of_hodge A hp hh hn hsum]
  exact hsum

/-- Unique orthogonal Hodge decomposition theorem: every game in `PayoffSpace A ℝ`
splits uniquely into normalized potential, normalized harmonic, and non-strategic
summands.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 4.1. -/
theorem existsUnique_hodgeDecomposition (u : PayoffSpace A ℝ) :
    ∃! c : (normalizedPotentialSubspace A) × (normalizedHarmonicSubspace A) ×
        (nonStrategicSubspace A),
      (c.1 : PayoffSpace A ℝ) + c.2.1 + c.2.2 = u := by
  refine ⟨(⟨potentialComponent A u, potentialComponent_mem A u⟩,
      ⟨harmonicComponent A u, harmonicComponent_mem A u⟩,
      ⟨nonStrategicComponent A u, nonStrategicComponent_mem A u⟩),
    hodge_add A u, ?_⟩
  rintro ⟨⟨p, hp⟩, ⟨h, hh⟩, ⟨n, hn⟩⟩ hsum
  simp only [Prod.mk.injEq, Subtype.mk.injEq]
  exact ⟨(potentialComponent_eq_of_hodge A hp hh hn hsum).symm,
    (harmonicComponent_eq_of_hodge A hp hh hn hsum).symm,
    (nonStrategicComponent_eq_of_hodge A hp hh hn hsum).symm⟩

/-- Pythagorean norm identity for the orthogonal Hodge decomposition:
`‖u‖² = ‖u_pot‖² + ‖u_harm‖² + ‖u_nonstrat‖²`. -/
theorem norm_sq_eq_hodge (u : PayoffSpace A ℝ) :
    ‖u‖ ^ 2 = ‖potentialComponent A u‖ ^ 2 + ‖harmonicComponent A u‖ ^ 2 +
      ‖nonStrategicComponent A u‖ ^ 2 := by
  have hph : ⟪potentialComponent A u, harmonicComponent A u⟫ = 0 :=
    (isOrtho_normalizedPotential_normalizedHarmonic A).inner_eq
      (potentialComponent_mem A u) (harmonicComponent_mem A u)
  have hpn : ⟪potentialComponent A u, nonStrategicComponent A u⟫ = 0 :=
    (isOrtho_normalizedPotential_nonStrategic A).inner_eq
      (potentialComponent_mem A u) (nonStrategicComponent_mem A u)
  have hhn : ⟪harmonicComponent A u, nonStrategicComponent A u⟫ = 0 :=
    (isOrtho_normalizedHarmonic_nonStrategic A).inner_eq
      (harmonicComponent_mem A u) (nonStrategicComponent_mem A u)
  have hsn :
      ⟪potentialComponent A u + harmonicComponent A u, nonStrategicComponent A u⟫ = 0 := by
    rw [inner_add_left, hpn, hhn, add_zero]
  conv_lhs => rw [← hodge_add A u]
  simp only [sq]
  rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hsn,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hph]

/-- A game has zero harmonic component if and only if it is an exact potential game. -/
theorem harmonicComponent_eq_zero_iff (u : PayoffSpace A ℝ) :
    harmonicComponent A u = 0 ↔ u ∈ potentialSubspace A := by
  constructor
  · intro hz
    have hsum := hodge_add A u
    rw [hz, add_zero] at hsum
    rw [← hsum, potentialSubspace_eq_sup]
    exact Submodule.add_mem_sup (potentialComponent_mem A u) (nonStrategicComponent_mem A u)
  · intro hu
    rw [potentialSubspace_eq_sup, Submodule.mem_sup] at hu
    obtain ⟨p, hp, n, hn, hpn⟩ := hu
    exact harmonicComponent_eq_of_hodge A hp (Submodule.zero_mem _) hn (by simpa using hpn)

/-- A game has zero potential component if and only if it is a harmonic game. -/
theorem potentialComponent_eq_zero_iff (u : PayoffSpace A ℝ) :
    potentialComponent A u = 0 ↔ u ∈ harmonicSubspace A := by
  constructor
  · intro hz
    have hsum := hodge_add A u
    rw [hz, zero_add] at hsum
    rw [← hsum, harmonicSubspace_eq_sup]
    exact Submodule.add_mem_sup (harmonicComponent_mem A u) (nonStrategicComponent_mem A u)
  · intro hu
    rw [harmonicSubspace_eq_sup, Submodule.mem_sup] at hu
    obtain ⟨h, hh, n, hn, hhn⟩ := hu
    exact potentialComponent_eq_of_hodge A (Submodule.zero_mem _) hh hn (by simpa using hhn)

/-! ### Internal orthogonal direct sum -/

/-- The three Hodge subspaces form an orthogonal family in `PayoffSpace A ℝ`. -/
theorem orthogonalFamily_hodgeSubspace :
    OrthogonalFamily ℝ (fun p => hodgeSubspace A p)
      (fun p => (hodgeSubspace A p).subtypeₗᵢ) := by
  intro i j hij x y
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact (isOrtho_normalizedPotential_normalizedHarmonic A).inner_eq x.property y.property
  · exact (isOrtho_normalizedPotential_nonStrategic A).inner_eq x.property y.property
  · exact (isOrtho_normalizedPotential_normalizedHarmonic A).symm.inner_eq x.property y.property
  · exact (hij rfl).elim
  · exact (isOrtho_normalizedHarmonic_nonStrategic A).inner_eq x.property y.property
  · exact (isOrtho_normalizedPotential_nonStrategic A).symm.inner_eq x.property y.property
  · exact (isOrtho_normalizedHarmonic_nonStrategic A).symm.inner_eq x.property y.property
  · exact (hij rfl).elim

/-- `PayoffSpace A ℝ` is the internal orthogonal direct sum
`𝒫_norm ⊕⊥ ℋ_norm ⊕⊥ 𝒩`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 4.1. -/
theorem isInternal_hodgeSubspace : DirectSum.IsInternal (hodgeSubspace A) := by
  rw [(orthogonalFamily_hodgeSubspace A).isInternal_iff]
  have htop : ⨆ p, hodgeSubspace A p = ⊤ := by
    rw [eq_top_iff, ← sup_hodge_subspaces A]
    refine sup_le (sup_le ?_ ?_) ?_
    · exact le_iSup (hodgeSubspace A) .potential
    · exact le_iSup (hodgeSubspace A) .harmonic
    · exact le_iSup (hodgeSubspace A) .nonStrategic
  rw [htop, Submodule.top_orthogonal_eq_bot]

/-! ### Strategic equivalence with the strategic projection -/

/-- Dropping the nonstrategic component leaves the unilateral difference flow intact. -/
theorem payoffDiff_strategic_eq (u : PayoffSpace A ℝ) :
    payoffDiff A (potentialComponent A u + harmonicComponent A u) = payoffDiff A u := by
  conv_rhs =>
    rw [← hodge_add A u, map_add, LinearMap.mem_ker.mp (nonStrategicComponent_mem A u), add_zero]

/-- A game and its strategic projection `u_pot + u_harm` have the exact same
pure Nash equilibria.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
theorem isNashEquilibrium_iff_strategic (u : PayoffSpace A ℝ) (σ : ∀ i, A i) :
    (StrategicGame.ofPayoff A u).IsNashEquilibrium σ ↔
      (StrategicGame.ofPayoff A
        (potentialComponent A u + harmonicComponent A u)).IsNashEquilibrium σ :=
  isNashEquilibrium_iff_of_payoffDiff_eq A (payoffDiff_strategic_eq A u).symm σ

/-- A game and its strategic projection `u_pot + u_harm` have the exact same
mixed Nash equilibria.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
theorem isNashEquilibrium_mixedExtension_iff_strategic (u : PayoffSpace A ℝ)
    (μ : ∀ j, Convexity.StdSimplex ℝ (A j)) :
    (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium μ ↔
      (StrategicGame.ofPayoff A
        (potentialComponent A u + harmonicComponent A u)).mixedExtension.IsNashEquilibrium μ :=
  isNashEquilibrium_mixedExtension_iff_of_payoffDiff_eq A (payoffDiff_strategic_eq A u).symm μ

end

end GameTheoryLib.PayoffSpace

import GameTheoryLib.NormalForm.Decomposition

open GameTheoryLib GameTheoryLib.PayoffSpace Convexity
open scoped RealInnerProductSpace

section Decomposition

variable {N : Type*} (A : N → Type*) [Fintype N] [DecidableEq N]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

-- Coboundary and divergence are adjoint, so gradient flows are orthogonal to divergence-free flows.
example (φ : PotentialSpace A) (X : FlowSpace A) :
    ⟪coboundary A φ, X⟫ = ⟪φ, divergence A X⟫ :=
  inner_coboundary_left A φ X

example : (LinearMap.range (coboundary A))ᗮ = LinearMap.ker (divergence A) :=
  orthogonal_range_coboundary A

-- Own-action averaging realizes the orthogonal projection onto non-strategic games.
example (u : PayoffSpace A ℝ) :
    (nonStrategicSubspace A).starProjection u = nonStrategicProj A u :=
  starProjection_nonStrategicSubspace A u

-- On normalized games, the payoff-difference operator preserves inner products and norms.
example {u v : PayoffSpace A ℝ}
    (hu : u ∈ (nonStrategicSubspace A)ᗮ) (hv : v ∈ (nonStrategicSubspace A)ᗮ) :
    ⟪payoffDiff A u, payoffDiff A v⟫ = ⟪u, v⟫ :=
  inner_payoffDiff_of_mem_orthogonal A hu hv

-- Normalized harmonic games are precisely normalized zero-sum games across players.
example {u : PayoffSpace A ℝ} :
    u ∈ normalizedHarmonicSubspace A ↔
      u ∈ (nonStrategicSubspace A)ᗮ ∧ ∀ a : ∀ i, A i, ∑ i : N, u a i = 0 :=
  mem_normalizedHarmonicSubspace_iff_sum_eq_zero A

-- Every finite harmonic game admits the uniform mixed profile as a mixed Nash equilibrium.
example {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) :
    (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium
      (fun j => (StdSimplex.barycenter : MixedStrategy (A j))) :=
  isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic A hu

-- Every game splits uniquely into orthogonal potential, harmonic, and non-strategic components.
example (u : PayoffSpace A ℝ) :
    potentialComponent A u + harmonicComponent A u + nonStrategicComponent A u = u :=
  hodge_add A u

example (u : PayoffSpace A ℝ) :
    ∃! c : (normalizedPotentialSubspace A) × (normalizedHarmonicSubspace A) ×
        (nonStrategicSubspace A),
      (c.1 : PayoffSpace A ℝ) + c.2.1 + c.2.2 = u :=
  existsUnique_hodgeDecomposition A u

example (u : PayoffSpace A ℝ) :
    ‖u‖ ^ 2 = ‖potentialComponent A u‖ ^ 2 + ‖harmonicComponent A u‖ ^ 2 +
      ‖nonStrategicComponent A u‖ ^ 2 :=
  norm_sq_eq_hodge A u

example : DirectSum.IsInternal (hodgeSubspace A) :=
  isInternal_hodgeSubspace A

-- Exact potential games coincide with zero harmonic component, and harmonic games with zero potential.
example (u : PayoffSpace A ℝ) :
    harmonicComponent A u = 0 ↔ (StrategicGame.ofPayoff A u).IsExactPotentialGame :=
  (harmonicComponent_eq_zero_iff A u).trans (mem_potentialSubspace_iff_isExactPotentialGame A)

example (u : PayoffSpace A ℝ) :
    potentialComponent A u = 0 ↔ u ∈ harmonicSubspace A :=
  potentialComponent_eq_zero_iff A u

-- Dropping the non-strategic component preserves both pure and mixed Nash equilibria.
example (u : PayoffSpace A ℝ) (σ : ∀ i, A i) :
    (StrategicGame.ofPayoff A u).IsNashEquilibrium σ ↔
      (StrategicGame.ofPayoff A
        (potentialComponent A u + harmonicComponent A u)).IsNashEquilibrium σ :=
  isNashEquilibrium_iff_strategic A u σ

example (u : PayoffSpace A ℝ) (μ : ∀ j, MixedStrategy (A j)) :
    (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium μ ↔
      (StrategicGame.ofPayoff A
        (potentialComponent A u + harmonicComponent A u)).mixedExtension.IsNashEquilibrium μ :=
  isNashEquilibrium_mixedExtension_iff_strategic A u μ

end Decomposition

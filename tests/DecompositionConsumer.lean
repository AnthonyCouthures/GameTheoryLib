import GameTheoryLib.NormalForm.Decomposition
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.PayoffSpace Convexity
open scoped RealInnerProductSpace

section Decomposition

variable {N : Type*} (A : N → Type*) [Fintype N] [DecidableEq N]
  [∀ i, Fintype (A i)]

-- The geometry and the decomposition do not need inhabited action types.
example (u v : PayoffSpace A ℝ) :
    ⟪u, v⟫ = ∑ i, (Fintype.card (A i) : ℝ) * ∑ a, u a i * v a i :=
  PayoffSpace.inner_eq_sum u v

example (X Y : FlowSpace A) :
    ⟪X, Y⟫ = (1 / 2 : ℝ) * ∑ i, ∑ a, ∑ b, X a i b * Y a i b :=
  FlowSpace.inner_eq_sum X Y

example (X : FlowSpace A) (a : ∀ i, A i) :
    divergence A X a = ∑ i, ∑ b, X (Function.update a i b) i (a i) :=
  divergence_apply A X a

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
example (u : PayoffSpace A ℝ) {v : PayoffSpace A ℝ} (hv : v ∈ (nonStrategicSubspace A)ᗮ) :
    ⟪payoffDiff A u, payoffDiff A v⟫ = ⟪u, v⟫ :=
  inner_payoffDiff_of_mem_orthogonal A u hv

example : MathlibExtras.pinv (payoffDiff A) = (payoffDiff A).adjoint :=
  pinv_payoffDiff A

-- The harmonic condition weights each player by their number of actions.
example {u : PayoffSpace A ℝ} :
    u ∈ normalizedHarmonicSubspace A ↔
      u ∈ (nonStrategicSubspace A)ᗮ ∧ ∀ a, ∑ i, (Fintype.card (A i) : ℝ) * u a i = 0 :=
  mem_normalizedHarmonicSubspace_iff_sum_eq_zero A

example : curl A ∘ₗ coboundary A = 0 := curl_comp_coboundary A

example : curl A ∘ₗ payoffDiff A = 0 := curl_comp_payoffDiff A

example {u : PayoffSpace A ℝ} :
    u ∈ harmonicSubspace A ↔ payoffDiff A u ∈ (laplacian₁ A).ker :=
  mem_harmonicSubspace_iff_mem_ker_laplacian₁ A

example (X : FlowSpace A) :
    ∃! c : (coboundary A).range × (laplacian₁ A).ker × (curl A).adjoint.range,
      (c.1 : FlowSpace A) + c.2.1 + c.2.2 = X :=
  (helmholtz A).existsUnique X

example (T : MathlibExtras.GraphFlow.TriangleFlow (gameGraph A)) (a : ∀ j, A j)
    (i : N) (b : A i) :
    (curl A).adjoint T a i b = ∑ c, T a (Function.update a i b) c :=
  adjoint_curl_apply A T a i b

example : laplacian₀ A = MathlibExtras.GraphFlow.laplacian₀ (gameGraph A) := laplacian₀_eq A

example (X : FlowSpace A) : flowSpaceEquivEdgeFlow A (laplacian₁ A X) =
    MathlibExtras.GraphFlow.laplacian₁ (gameGraph A) (flowSpaceEquivEdgeFlow A X) :=
  flowSpaceEquivEdgeFlow_laplacian₁ A X

-- Every finite harmonic game admits the uniform mixed profile as a mixed Nash equilibrium.
example [∀ i, Nonempty (A i)] {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) :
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

namespace Asymmetric

-- The matrix M has rows (1,-1,0) and (-1,1,0). Both own-action sums vanish.
private abbrev Actions (i : Bool) := Fin (if i then 3 else 2)

private noncomputable def game (x y : ℝ) : PayoffSpace Actions ℝ :=
  PayoffSpace.ofFun fun a i =>
    (if i then y else x) * (if a false = 0 then 1 else -1) *
      (if a true = 0 then 1 else if a true = 1 then -1 else 0)

private theorem normalized (x y : ℝ) : game x y ∈ (nonStrategicSubspace Actions)ᗮ := by
  rw [mem_orthogonal_nonStrategicSubspace_iff]
  intro a i
  cases i
  · refine (Fin.sum_univ_two (fun b => game x y (Function.update a false b) false)).trans ?_
    norm_num [game, Actions]
    by_cases h₀ : a true = 0
    · simp [h₀]
    · by_cases h₁ : a true = 1 <;> simp [h₀, h₁]
  · refine (Fin.sum_univ_three (fun b => game x y (Function.update a true b) true)).trans ?_
    norm_num [game, Actions]

example : game 3 (-2) ∈ normalizedHarmonicSubspace Actions := by
  rw [mem_normalizedHarmonicSubspace_iff_sum_eq_zero]
  refine ⟨normalized _ _, fun a => ?_⟩
  norm_num [game, Actions]

example : game 1 (-1) ∉ harmonicSubspace Actions := by
  intro h
  have hz := (mem_normalizedHarmonicSubspace_iff_sum_eq_zero Actions).mp
    ⟨normalized 1 (-1), h⟩
  have he := hz.2 (fun i => ⟨0, by cases i <;> decide⟩)
  norm_num [game, Actions] at he

end Asymmetric

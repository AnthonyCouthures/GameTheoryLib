import GameTheoryLib.NormalForm.Decomposition
import Mathlib.LinearAlgebra.Eigenspace.Basic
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

section PlayerOperators

open MathlibExtras

variable {N : Type*} (A : N → Type*) [Fintype N] [DecidableEq N]
  [∀ i, Fintype (A i)]

example (u : PayoffSpace A ℝ) :
    ∃! v : PayoffSpace A ℝ, payoffDiff A v = payoffDiff A u ∧ v ∈ (nonStrategicSubspace A)ᗮ :=
  existsUnique_normalized_of_payoffDiff A u

example {u : PayoffSpace A ℝ} : u ∈ harmonicSubspace A ↔
    ∀ a, ∑ i, ∑ b : A i, (u a i - u (Function.update a i b) i) = 0 :=
  mem_harmonicSubspace_iff_sum_sub_eq_zero A

example {h : ℕ} (hc : ∀ i, Fintype.card (A i) = h) {u : PayoffSpace A ℝ} :
    u ∈ normalizedHarmonicSubspace A ↔
      u ∈ (nonStrategicSubspace A)ᗮ ∧ ∀ a, ∑ i, u a i = 0 :=
  mem_normalizedHarmonicSubspace_iff_of_card_eq A hc

example : ∑ i, playerEdges A i = LinearMap.id := sum_playerEdges A
example : ∑ i, playerDiff A i = coboundary A := sum_playerDiff A
example : ∑ i, (playerDiff A i).adjoint = divergence A := sum_adjoint_playerDiff A

example {i j : N} (h : i ≠ j) : pinv (playerDiff A i) ∘ₗ playerDiff A j = 0 :=
  pinv_playerDiff_comp_of_ne A h

example (i : N) : curl A ∘ₗ playerDiff A i = 0 := curl_comp_playerDiff A i

example (i : N) : playerLaplacian A i = (Fintype.card (A i) : ℝ) • playerProjection A i :=
  playerLaplacian_eq_smul_projection A i

example (i : N) : (playerProjection A i).ker = (playerLaplacian A i).ker :=
  (ker_playerProjection A i).trans (ker_playerLaplacian A i).symm

example (i : N) : pinv (playerDiff A i) = (Fintype.card (A i) : ℝ)⁻¹ • (playerDiff A i).adjoint :=
  pinv_playerDiff A i

example (i : N) : pinv (coboundary A) ∘ₗ playerDiff A i =
    pinv (laplacian₀ A) ∘ₗ playerLaplacian A i := pinv_coboundary_comp_playerDiff A i

-- Both products give the same stack of player inverses.
example (X : FlowSpace A) (i : N) :
    pinv (unweightedPayoffDiff A) X i = pinv (playerDiff A i) X := by
  rw [pinv_unweightedPayoffDiff]
  exact playerPayoff_pinv_payoffDiff A i X

example (v : PiLp 2 (fun _ : N => PotentialSpace A)) (i : N) :
    pinv (unweightedPayoffDiff A) (unweightedPayoffDiff A v) i = playerProjection A i (v i) :=
  pinv_unweightedPayoffDiff_apply A v i

example (φ : PotentialSpace A) :
    payoffDiff A (pinv (payoffDiff A) (coboundary A φ)) = coboundary A φ :=
  payoffDiff_pinv_coboundary A φ

example (u : PayoffSpace A ℝ) : hodgePotential A u =
    pinv (laplacian₀ A) (∑ i, playerLaplacian A i (playerPayoff A i u)) :=
  hodgePotential_eq_laplacian A u

example (u : PayoffSpace A ℝ) : potentialComponent A u =
    pinv (payoffDiff A) (coboundary A (pinv (coboundary A) (payoffDiff A u))) :=
  potentialComponent_eq_pinv A u

example (u : PayoffSpace A ℝ) : harmonicComponent A u =
    pinv (payoffDiff A) (payoffDiff A u - coboundary A (hodgePotential A u)) :=
  harmonicComponent_eq_pinv A u

example (u : PayoffSpace A ℝ) :
    nonStrategicComponent A u = u - pinv (payoffDiff A) (payoffDiff A u) :=
  nonStrategicComponent_eq_sub_pinv A u

example (u : PayoffSpace A ℝ) (i : N) :
    playerPayoff A i (harmonicComponent A u) =
      playerProjection A i (playerPayoff A i u) - playerProjection A i (hodgePotential A u) :=
  playerPayoff_harmonicComponent A i u

example (i : N) [Nonempty (A i)] [DecidableEq (OpponentProfile A i)]
    (q : OpponentProfile A i) (a : ∀ j, A j) :
    (playerKernelBasis A i q).val a =
      if (fun j : {j // j ≠ i} => a j.val) = q then 1 else 0 :=
  playerKernelBasis_apply A i q a

variable [∀ i, Nonempty (A i)]

-- No Nonempty N hypothesis in these additive identities.
example : Module.finrank ℝ (Module.End.eigenspace (laplacian₀ A) 0) = 1 := by
  rw [Module.End.eigenspace_zero, finrank_ker_laplacian₀]

example : Module.finrank ℝ (normalizedHarmonicSubspace A) +
    (∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j)) + (∏ i, Fintype.card (A i)) =
    Fintype.card N * (∏ i, Fintype.card (A i)) + 1 :=
  finrank_normalizedHarmonicSubspace_add A

example : Module.finrank ℝ (potentialSubspace A) + 1 =
    (∏ i, Fintype.card (A i)) + ∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) :=
  finrank_potentialSubspace_add_one A

end PlayerOperators

section Bimatrix

variable {A B : Type u} [Fintype A] [Fintype B] (G : TwoPlayerGame A B ℝ)
  (hc : Fintype.card A = Fintype.card B)
  (hu : G.toPayoffSpace ∈ (nonStrategicSubspace (TwoPlayerGame.action A B))ᗮ)

include hc hu

example : potentialComponent (TwoPlayerGame.action A B) G.toPayoffSpace =
    G.bimatrixPotential.toPayoffSpace := G.potentialComponent_toPayoffSpace hc hu

example : harmonicComponent (TwoPlayerGame.action A B) G.toPayoffSpace =
    G.bimatrixHarmonic.toPayoffSpace := G.harmonicComponent_toPayoffSpace hc hu

-- Check the opposite signs of the correction in the row player's two components.
example (a : A) (b : B) :
    potentialComponent (TwoPlayerGame.action A B) G.toPayoffSpace (G.profile a b) .row =
      (G.payoff₁ a b + G.payoff₂ a b) / 2 + G.bimatrixCorrection a b := by
  rw [G.potentialComponent_toPayoffSpace hc hu]
  rfl

example (a : A) (b : B) :
    harmonicComponent (TwoPlayerGame.action A B) G.toPayoffSpace (G.profile a b) .row =
      (G.payoff₁ a b - G.payoff₂ a b) / 2 - G.bimatrixCorrection a b := by
  rw [G.harmonicComponent_toPayoffSpace hc hu]
  rfl

end Bimatrix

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

-- The 12 payoff coordinates split as 5 potential, 2 harmonic and 5 non-strategic.
local instance (i : Bool) : Nonempty (Actions i) := by cases i <;> exact ⟨0⟩

example : Module.finrank ℝ (normalizedPotentialSubspace Actions) = 5 := by
  rw [finrank_normalizedPotentialSubspace]
  decide

example : Module.finrank ℝ (normalizedHarmonicSubspace Actions) = 2 := by
  rw [finrank_normalizedHarmonicSubspace]
  decide

example : Module.finrank ℝ (nonStrategicSubspace Actions) = 5 := by
  rw [finrank_nonStrategicSubspace]
  decide

example : Module.finrank ℝ (potentialSubspace Actions) = 10 := by
  rw [finrank_potentialSubspace]
  decide

example : Module.finrank ℝ (harmonicSubspace Actions) = 7 := by
  rw [finrank_harmonicSubspace]
  decide

end Asymmetric

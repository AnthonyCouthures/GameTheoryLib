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

-- In the corrected (43) the projection and payoff have the same index as the weight.
example (u : PayoffSpace A ℝ) :
    divergence A (payoffDiff A u) =
      ∑ i, (Fintype.card (A i) : ℝ) • playerProjection A i (playerPayoff A i u) := by
  rw [divergence_payoffDiff_eq_sum]
  simp only [playerLaplacian_eq_smul_projection, LinearMap.smul_apply]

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

section PayoffComparisons

open TwoPlayerGame Module

variable (A : Type*) [Fintype A] [Nonempty A]

local notation "F" => action A A
local notation "Z" => zeroSumSubspace F
local notation "I" => identicalInterestSubspace F
local notation "P" => potentialSubspace F
local notation "H" => harmonicSubspace F
local notation "h" => Fintype.card A

example : IsCompl Z I := isCompl_zeroSum_identicalInterest F
example (u : PayoffSpace F ℝ) :
    zeroSumComponent F u + identicalInterestComponent F u = u :=
  zeroSum_add_identicalInterest F u
example (u : PayoffSpace F ℝ) : zeroSumComponent F u ∈ Z := zeroSumComponent_mem F u
example (u : PayoffSpace F ℝ) : identicalInterestComponent F u ∈ P :=
  identicalInterestSubspace_le_potential F (identicalInterestComponent_mem F u)
example (u : PayoffSpace F ℝ) (p : ∀ i, F i) :
    identicalInterestComponent F u p .row = identicalInterestComponent F u p .col :=
  (mem_identicalInterestSubspace_iff F).mp (identicalInterestComponent_mem F u) p
example (u : PayoffSpace F ℝ) (p : ∀ i, F i) (hu : u ∈ normalizedHarmonicSubspace F) :
    u p .row + u p .col = 0 :=
  (mem_zeroSumSubspace_iff F).mp
    (normalizedHarmonicSubspace_le_zeroSum F
      (show ∀ j, Fintype.card (F j) = h from by intro j; cases j <;> rfl) hu) p

-- All nine cells of Table 4 in printed order, with safe subtraction.
example : finrank ℝ (P ⊓ Z : Submodule ℝ (PayoffSpace F ℝ)) = 2 * h - 1 := by
  rw [finrank_potential_inf_zeroSum, two_mul]
example : finrank ℝ (P ⊓ I : Submodule ℝ (PayoffSpace F ℝ)) = h ^ 2 := by
  rw [finrank_potential_inf_identicalInterest, sq]
example : finrank ℝ P = h ^ 2 + 2 * h - 1 := by
  rw [finrank_potential, sq, two_mul]
example : finrank ℝ (H ⊓ Z : Submodule ℝ (PayoffSpace F ℝ)) = (h - 1) ^ 2 + 1 :=
  finrank_harmonic_inf_zeroSum A A rfl
example : finrank ℝ (H ⊓ I : Submodule ℝ (PayoffSpace F ℝ)) = 1 :=
  finrank_harmonic_inf_identicalInterest F
example : finrank ℝ H = h ^ 2 + 1 := by rw [finrank_harmonic, sq]
example : finrank ℝ Z = h ^ 2 := by rw [finrank_zeroSum, sq]
example : finrank ℝ I = h ^ 2 := by rw [finrank_identicalInterest, sq]
example : finrank ℝ (PayoffSpace F ℝ) = 2 * h ^ 2 := by rw [finrank_bimatrix, sq]

end PayoffComparisons

section Singleton

open TwoPlayerGame Module

example : finrank ℝ (harmonicSubspace (action Unit Unit) ⊓ zeroSumSubspace (action Unit Unit) :
    Submodule ℝ (PayoffSpace (action Unit Unit) ℝ)) = 1 := by
  rw [finrank_harmonic_inf_zeroSum Unit Unit rfl, Fintype.card_unit]
  decide

end Singleton

section ClosestGames

variable {N : Type*} (A : N → Type*) [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]
  (u v : PayoffSpace A ℝ) (i : N) (p : ∀ i, A i)

example : normalizedHarmonicSubspace A ⟂ potentialSubspace A :=
  isOrtho_normalizedHarmonic_potential A
example : normalizedPotentialSubspace A ⟂ harmonicSubspace A :=
  isOrtho_normalizedPotential_harmonic A

example : u - (potentialSubspace A).starProjection u = harmonicComponent A u := by
  rw [starProjection_potentialSubspace, sub_sub_cancel]
example : u - (harmonicSubspace A).starProjection u = potentialComponent A u := by
  rw [starProjection_harmonicSubspace, sub_sub_cancel]

example (hv : v ∈ potentialSubspace A) :
    ‖u - (u - harmonicComponent A u)‖ ≤ ‖u - v‖ :=
  ((nearestPotential_iff A u _).mpr rfl).2 v hv

example (hv : v ∈ harmonicSubspace A) (h : ∀ w ∈ harmonicSubspace A, ‖u - v‖ ≤ ‖u - w‖) :
    v = u - potentialComponent A u :=
  (nearestHarmonic_iff A u v).mp ⟨hv, h⟩

example : playerPayoff A i ((potentialSubspace A).starProjection u) =
    playerProjection A i (hodgePotential A u) +
      (playerPayoff A i u - playerProjection A i (playerPayoff A i u)) :=
  playerPayoff_closestPotential A u i

example : playerPayoff A i ((harmonicSubspace A).starProjection u) =
    playerPayoff A i u - playerProjection A i (hodgePotential A u) :=
  playerPayoff_closestHarmonic A u i

example : |u p i - v p i| ≤ ‖u - v‖ / Real.sqrt (Fintype.card (A i)) :=
  abs_payoff_sub_le A u v p i

variable {ε : ℝ} (μ : ∀ i, MixedStrategy (A i))

example (hp : (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium ε p) (a : A i) :
    v (Function.update p i a) i ≤ v p i + (2 * ‖u - v‖ / Real.sqrt (Fintype.card (A i)) + ε) :=
  approxNash_player_of_norm A hp v i a

example (hμ : (StrategicGame.ofPayoff A u).mixedExtension.IsApproxNashEquilibrium ε μ)
    (a : MixedStrategy (A i)) :
    (StrategicGame.ofPayoff A v).expectedPayoff (Function.update μ i a) i ≤
      (StrategicGame.ofPayoff A v).expectedPayoff μ i +
        (2 * ‖u - v‖ / Real.sqrt (Fintype.card (A i)) + ε) :=
  approxNash_mixed_player_of_norm A hμ v i a

variable [Nonempty N]

example : 2 * ‖u - v‖ / Real.sqrt (Fintype.card (A i)) ≤ equilibriumError A ‖u - v‖ :=
  le_equilibriumError A _ i

example (hp : (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium ε p) :
    (StrategicGame.ofPayoff A v).IsApproxNashEquilibrium
      (Finset.univ.sup' Finset.univ_nonempty
        (fun j => 2 * ‖u - v‖ / Real.sqrt (Fintype.card (A j))) + ε) p :=
  approxNash_of_norm A hp v

example (hμ : (StrategicGame.ofPayoff A u).mixedExtension.IsApproxNashEquilibrium ε μ) :
    (StrategicGame.ofPayoff A v).mixedExtension.IsApproxNashEquilibrium
      (equilibriumError A ‖u - v‖ + ε) μ :=
  approxNash_mixed_of_norm A hμ v

example (hp : (StrategicGame.ofPayoff A
    ((potentialSubspace A).starProjection u)).IsApproxNashEquilibrium ε p) :
    (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium
      (equilibriumError A ‖harmonicComponent A u‖ + ε) p :=
  (approxNash_closestPotential A u p ε).1 hp

example (hμ : (StrategicGame.ofPayoff A u).mixedExtension.IsApproxNashEquilibrium ε μ) :
    StrategicGame.IsApproxNashEquilibrium
      (StrategicGame.ofPayoff A ((potentialSubspace A).starProjection u)).mixedExtension
      (equilibriumError A ‖harmonicComponent A u‖ + ε) μ :=
  (approxNash_mixed_closestPotential A u μ ε).2 hμ

end ClosestGames

section Efficiency

variable {N : Type*} (A : N → Type*) [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]
  (u : PayoffSpace A ℝ) (p : ∀ i, A i)

example : payoffDiff A (negativeRegret A u) = payoffDiff A u :=
  payoffDiff_negativeRegret A u

example (i : N) : negativeRegret A u p i ≤ 0 := negativeRegret_nonpos A u p i

example : payoffDiff A (negativeRegret A u) =
    payoffDiff A (potentialComponent A u + harmonicComponent A u) :=
  (payoffDiff_negativeRegret A u).trans (payoffDiff_strategic_eq A u).symm

example : potentialComponent A (negativeRegret A u) = potentialComponent A u ∧
    harmonicComponent A (negativeRegret A u) = harmonicComponent A u :=
  negativeRegret_components A u

example (hp : (StrategicGame.ofPayoff A u).IsNashEquilibrium p) :
    (StrategicGame.ofPayoff A (negativeRegret A u)).IsParetoOptimal p :=
  isParetoOptimal_negativeRegret_of_isNashEquilibrium A hp

example (hne : ∃ q, (StrategicGame.ofPayoff A u).IsNashEquilibrium q) :
    (StrategicGame.ofPayoff A (negativeRegret A u)).IsParetoOptimal p ↔
      ∀ i, negativeRegret A u p i = 0 :=
  (isParetoOptimal_negativeRegret_iff A hne p).trans (negativeRegret_eq_zero_iff A u p).symm

example [Nonempty (∀ i, A i)] (v : PayoffSpace A ℝ)
    (hp : potentialComponent A v = potentialComponent A u)
    (hh : harmonicComponent A v = harmonicComponent A u)
    (he : ∀ q, (StrategicGame.ofPayoff A v).IsParetoOptimal q ↔
      (StrategicGame.ofPayoff A v).IsNashEquilibrium q) :
    ∃ q, (StrategicGame.ofPayoff A u).IsNashEquilibrium q :=
  (exists_pareto_iff_nash_iff A u).mp
    ⟨v, (payoffDiff_eq_iff_components_eq A v u).mpr ⟨hp, hh⟩, he⟩

end Efficiency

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

section HarmonicEquilibria

open MathlibExtras Module MeasureTheory

variable {N : Type*} (A : N → Type*) [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]
  {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A)

include hu in
example {p : ∀ i, A i} (h : (StrategicGame.ofPayoff A u).IsNashEquilibrium p)
    (i : N) (a : A i) : u p i = u (Function.update p i a) i :=
  (isNashEquilibrium_iff_of_mem_harmonic A hu p).mp h i a

include hu in
example (i : N) (a b : A i) :
    ∑ q : OpponentProfile A i, (u ((Equiv.piSplitAt i A).symm (a, q)) i -
      u ((Equiv.piSplitAt i A).symm (b, q)) i) = 0 :=
  sum_opponents_sub_eq_zero_of_mem_harmonic A hu i a b

example {i j : N} (h : i ≠ j) [Nontrivial (A i)] [Nontrivial (A j)] :
    Dense {v : harmonicSubspace A |
      ¬ ∃ p, (StrategicGame.ofPayoff A v.val).IsNashEquilibrium p} :=
  (isOpen_dense_no_pureEquilibrium A h).2

example [MeasurableSpace (harmonicSubspace A)] [BorelSpace (harmonicSubspace A)]
    (ν : Measure (harmonicSubspace A)) [ν.IsAddHaarMeasure]
    {i j : N} (h : i ≠ j) [Nontrivial (A i)] [Nontrivial (A j)] :
    ν {v : harmonicSubspace A | ∃ p, (StrategicGame.ofPayoff A v.val).IsNashEquilibrium p} = 0 :=
  addHaar_pureEquilibria A ν h

include hu in
example {p : ∀ i, MixedStrategy (A i)}
    (h : (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium p) (i : N) (a : A i) :
    (StrategicGame.ofPayoff A u).expectedPayoff p i =
      (StrategicGame.ofPayoff A u).expectedPayoff (Function.update p i (.single a)) i :=
  (isNashEquilibrium_mixedExtension_iff_of_mem_harmonic A hu p).mp h i a

include hu in
example {μ : StdSimplex ℝ (∀ i, A i)}
    (h : (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ) (i : N) (a b : A i) :
    switchLoss A u i a b μ.weights = 0 :=
  (isCorrelatedEquilibrium_iff_switchLoss_eq_zero A hu μ).mp h i a b

open Classical in
example (hn : u ∈ normalizedHarmonicSubspace A) (μ : StdSimplex ℝ (∀ i, A i)) :
    (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ↔
      ∀ i (a b : A i), ∑ s : ∀ j, A j, (if s i = a then
        μ.weights s * u (Function.update s i b) i else 0) = 0 :=
  isCorrelatedEquilibrium_iff_of_mem_normalizedHarmonic A hn μ

example (μ : StdSimplex ℝ (∀ i, A i)) :
    (StrategicGame.ofPayoff A (u - nonStrategicProj A u)).IsCorrelatedEquilibrium μ ↔
      (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ :=
  isCorrelatedEquilibrium_iff_of_payoffDiff_eq A (payoffDiff_sub_nonStrategicProj A u) μ

variable [∀ i, Nonempty (A i)]

include hu in
example {h : ℕ} (hc : ∀ i, Fintype.card (A i) = h) :
    h ^ Fintype.card N - 1 - Fintype.card N * (h * (h - 1)) ≤
      finrank ℝ (vectorSpan ℝ (correlatedWeights A u)) := by
  simpa [hc] using le_finrank_correlatedWeights A hu

example {p : ∀ i, MixedStrategy (A i)}
    (hp : (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium p) :
    (fun i a => (p i).weights a) ∈ mixedEquilibriumWeights A u :=
  ⟨p, hp, rfl⟩

example {h : ℕ} (hc : ∀ i, Fintype.card (A i) = h) :
    finrank ℝ (vectorSpan ℝ (mixedEquilibriumWeights A u)) ≤ Fintype.card N * (h - 1) := by
  simpa [hc] using finrank_mixedEquilibriumWeights_le A u

include hu in
example {h : ℕ} (hc : ∀ i, Fintype.card (A i) = h)
    (hs : Fintype.card N * (h ^ 2 - 1) + 1 < h ^ Fintype.card N) :
    ∃ μ : StdSimplex ℝ (∀ i, A i), (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ∧
      ∀ p : ∀ i, MixedStrategy (A i), μ ≠ independentProduct p :=
  exists_nonproduct_correlatedEquilibrium A hu (by simpa [hc, add_comm] using hs)

end HarmonicEquilibria

section TwoPlayerEquilibria

universe u

open TwoPlayerGame MeasureTheory Module

example (i : Fin 1) (j : Fin 2) :
    (harmonicBasis 1 2 (i, j)).val = (adjacentGame i j).toPayoffSpace :=
  harmonicBasis_apply i j

variable {A B : Type u} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  [MeasurableSpace (harmonicSubspace (action A B))]
  [BorelSpace (harmonicSubspace (action A B))]
  (ν : Measure (harmonicSubspace (action A B))) [ν.IsAddHaarMeasure]

example (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ u ∂ν, (rowMatrix (centered u.val)).rank = Fintype.card B - 1 :=
  ae_rank_centered ν h

example (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ u ∂ν, ∀ μ, (StrategicGame.ofPayoff _ u.val).IsCorrelatedEquilibrium μ →
      ∃ p : MixedStrategy A, μ = MathlibExtras.independentProduct (mixedPair p .barycenter) ∧
        (StrategicGame.ofPayoff _ u.val).mixedExtension.IsNashEquilibrium
          (mixedPair p .barycenter) :=
  ae_correlatedEquilibrium ν h

example (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ u ∂ν, finrank ℝ (vectorSpan ℝ (correlatedWeights _ u.val)) =
      Fintype.card A - Fintype.card B :=
  ae_finrank_correlatedWeights ν h

example (h : Fintype.card A = Fintype.card B) :
    ∀ᵐ u ∂ν, ∀ μ, (StrategicGame.ofPayoff _ u.val).IsCorrelatedEquilibrium μ ↔ μ = .barycenter :=
  ae_unique_uniform ν h

example {u : PayoffSpace (action A B) ℝ} (hu : u ∈ harmonicSubspace (action A B))
    (hr : (rowMatrix (centered u)).rank = Fintype.card B - 1)
    {μ : StdSimplex ℝ (∀ i, action A B i)}
    (hμ : (StrategicGame.ofPayoff _ u).IsCorrelatedEquilibrium μ) :
    ∃ p : MixedStrategy A, μ = MathlibExtras.independentProduct (mixedPair p .barycenter) :=
  (correlatedEquilibrium_of_rank hu hr hμ).imp fun _ h => h.1

end TwoPlayerEquilibria

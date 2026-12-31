import GameTheoryLib.Papers

-- The opt-in umbrella supplies the published map without a root or examples import.
open GameTheoryLib GameTheoryLib.Papers.Candogan2011
open GameTheoryLib.Examples.CMOP11 GameTheoryLib.PayoffSpace
open GameTheoryLib.MathlibExtras GameTheoryLib.TwoPlayerGame
open Convexity MeasureTheory Module
open scoped RealInnerProductSpace

example (p : Fin 3 → Bool) (h : p 0 = p 1) :
    roadGains (potentialComponent Roads roadSharing) p 1 = 1 := by
  have he := example1_1 p
  simp only [Prod.mk.injEq] at he
  simpa [h] using congrFun he.2.1 1

example : ¬ battle.toStrategicGame.IsNashEquilibrium (battle.profile 1 0) :=
  (example2_1.2 1 0).not.mpr (by decide)

example : harmonicComponent Actions (generalizedRPS 1 2 3).toPayoffSpace =
    (rpsHarmonic 1 2 3).toPayoffSpace :=
  congrArg (fun t => t.2.2) (example4_1 1 2 3)

-- The zero game is the exceptional Table B.1 parameter.
example (p : MixedStrategy (Fin 2)) (q : MixedStrategy (Fin 3)) :
    (tableB 0 0).toStrategicGame.mixedExtension.IsNashEquilibrium (mixedPair p q) :=
  (exampleB_1.1 0 0 p q).mpr ⟨Or.inr ⟨rfl, rfl⟩, by simp⟩

section Games

variable {N : Type*} (A : N → Type*) [DecidableEq N] [Fintype N] [∀ i, Fintype (A i)]
  (u : PayoffSpace A ℝ)

example (v : PayoffSpace A ℝ) (ε δ : ℝ) (p : ∀ i, A i)
    (hd : ∀ q i, |v q i - u q i| ≤ δ)
    (h : (StrategicGame.ofPayoff A v).IsApproxNashEquilibrium ε p) :
    (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium (2 * δ + ε) p :=
  (lemma2_1 u v hd ε p).2 h

example :
    (GraphFlow.laplacian₁ (gameGraph A)).ker =
      (GraphFlow.curl (gameGraph A)).ker ⊓ (GraphFlow.grad (gameGraph A)).adjoint.ker :=
  (theorem3_1 (gameGraph A)).2

example (i : N) : playerLaplacian A i = (Fintype.card (A i) : ℝ) • playerProjection A i :=
  lemma4_1 A i

example (i : N) [Nonempty (A i)] : (playerProjection A i).ker = (playerDiff A i).ker := by
  classical
  exact congrArg Prod.fst (lemma4_2 A i).1

example (i : N) : pinv (playerDiff A i) = (Fintype.card (A i) : ℝ)⁻¹ • (playerDiff A i).adjoint :=
  (lemma4_4 A).1 i

example : ∃! v, payoffDiff A v = payoffDiff A u ∧ v ∈ (nonStrategicSubspace A)ᗮ :=
  (lemma4_6 A u).1

example : DirectSum.IsInternal (hodgeSubspace A) := (theorem4_1 A).1

example (hu : (StrategicGame.ofPayoff A u).IsExactPotentialGame) :
    u ∈ normalizedPotentialSubspace A ⊔ nonStrategicSubspace A :=
  (theorem5_1 A u).mp hu

example (hu : u ∈ normalizedHarmonicSubspace A) (p : ∀ i, A i) :
    ∑ i, (Fintype.card (A i) : ℝ) * u p i = 0 :=
  ((theorem5_6 A u).mp hu).2 p

example (hu : u ∈ normalizedHarmonicSubspace A) (p : ∀ i, A i) (i : N) :
    ∑ b : A i, u (Function.update p i b) i = 0 :=
  (lemma4_5 A u).1.mp hu.1 p i

example (hu : u ∈ normalizedHarmonicSubspace A) (p : ∀ i, A i) :
    ∑ i, ∑ b : A i, (u p i - u (Function.update p i b) i) = 0 :=
  (theorem5_3 A u).mp (Submodule.mem_sup_left hu) p

example (hu : u ∈ harmonicSubspace A) {p : ∀ i, A i}
    (hp : (StrategicGame.ofPayoff A u).IsNashEquilibrium p) (i : N) (a : A i) :
    u p i = u (Function.update p i a) i :=
  lemma5_1 A hu hp i a

example [MeasurableSpace (harmonicSubspace A)] [BorelSpace (harmonicSubspace A)]
    (ν : Measure (harmonicSubspace A)) [ν.IsAddHaarMeasure] {i j : N} (h : i ≠ j)
    [Nontrivial (A i)] [Nontrivial (A j)] :
    ν {v : harmonicSubspace A | ∃ p, (StrategicGame.ofPayoff A v.val).IsNashEquilibrium p} = 0 :=
  proposition5_1 A ν h

example (hu : u ∈ harmonicSubspace A) (μ : StdSimplex ℝ (∀ i, A i))
    (h : (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ) (i : N) (a b : A i) :
    switchLoss A u i a b μ.weights = 0 :=
  (proposition5_2 A hu μ).1.mp h i a b

example (hu : u ∈ harmonicSubspace A) (i : N) (a b : A i) :
    ∑ q : OpponentProfile A i, (u ((Equiv.piSplitAt i A).symm (a, q)) i -
      u ((Equiv.piSplitAt i A).symm (b, q)) i) = 0 :=
  lemma5_2 A hu i a b

example : OrthogonalFamily ℝ (fun p => hodgeSubspace A p)
    (fun p => (hodgeSubspace A p).subtypeₗᵢ) := theorem6_1 A

example (i : N) : playerPayoff A i ((harmonicSubspace A).starProjection u) =
    playerPayoff A i u - playerProjection A i (hodgePotential A u) :=
  (theorem6_2 A u i).2

example [Nonempty N] (ε : ℝ) (p : ∀ i, A i)
    (h : (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium ε p) :
    (StrategicGame.ofPayoff A ((potentialSubspace A).starProjection u)).IsApproxNashEquilibrium
      (equilibriumError A ‖harmonicComponent A u‖ + ε) p :=
  (theorem6_3 A u p ε).2 h

example (X : FlowSpace A) : ∑ p, divergence A X p = 0 := by
  simpa using lemmaA_1 A X Set.univ

variable [∀ i, Nonempty (A i)]

example : finrank ℝ (laplacian₀ A).ker = 1 := (lemma4_3 A).2

example [Nonempty N] : finrank ℝ (normalizedPotentialSubspace A) =
    (∏ i, Fintype.card (A i)) - 1 :=
  congrArg Prod.fst (proposition4_1 A)

example : finrank ℝ (potentialSubspace A) =
    (∏ i, Fintype.card (A i)) + (∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j)) - 1 :=
  corollary5_1 A

example [Nonempty N] : finrank ℝ (harmonicSubspace A) =
    (Fintype.card N - 1) * (∏ i, Fintype.card (A i)) + 1 := theorem5_4 A

example (φ : PotentialSpace A) (h : (StrategicGame.ofPayoff A u).IsExactPotential φ) :
    ∃ p, (StrategicGame.ofPayoff A u).IsNashEquilibrium p := (theorem5_2 A u φ h).2

example (hu : u ∈ harmonicSubspace A) (i : N) (a : A i) :
    let G := StrategicGame.ofPayoff A u
    let p : ∀ j, MixedStrategy (A j) := fun _ => .barycenter
    G.expectedPayoff p i = G.expectedPayoff (Function.update p i (.single a)) i :=
  (corollary5_2 A hu _).mp (theorem5_5 A hu) i a

example (hu : u ∈ harmonicSubspace A) {h : ℕ} (hc : ∀ i, Fintype.card (A i) = h)
    (hs : Fintype.card N * (h ^ 2 - 1) + 1 < h ^ Fintype.card N) :
    ∃ μ : StdSimplex ℝ (∀ i, A i), (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ∧
      ∀ p : ∀ i, MixedStrategy (A i), μ ≠ independentProduct p :=
  (theoremB_3 A hu (by simpa [hc, add_comm] using hs)).1

end Games

section TwoPlayers

example : IsCompl (zeroSumSubspace BinaryActions) (identicalInterestSubspace BinaryActions) :=
  lemma5_3 BinaryActions

-- Top-left cell of Table 4 at the smallest positive size.
example : finrank ℝ (potentialSubspace (action (Fin 1) (Fin 1)) ⊓
    zeroSumSubspace (action (Fin 1) (Fin 1)) :
    Submodule ℝ (PayoffSpace (action (Fin 1) (Fin 1)) ℝ)) = 1 :=
  congrArg (fun t => t.1.1) (theorem5_7 (Fin 1))

example : ∃ b : Basis (Fin 1 × Fin 2) ℝ (normalizedHarmonicSubspace RectActions),
    ∀ i j, (b (i, j)).val = (adjacentGame i j).toPayoffSpace :=
  theoremB_1 1 2

-- Unequal action counts alone do not imply the conclusion of Theorem B.3.
-- This 3 × 2 harmonic checkerboard has a nonzero 1 × 1 minor, hence full centered
-- rank for two columns. Every correlated equilibrium is a product Nash law.
example :
    let u := (adjacentGame (0 : Fin 2) (0 : Fin 1)).toPayoffSpace
    u ∈ harmonicSubspace (action (Fin 3) (Fin 2)) ∧
    ∀ μ, (StrategicGame.ofPayoff _ u).IsCorrelatedEquilibrium μ →
      ∃ p : ∀ i, MixedStrategy (action (Fin 3) (Fin 2) i), μ = independentProduct p ∧
        (StrategicGame.ofPayoff _ u).mixedExtension.IsNashEquilibrium p := by
  intro u
  have hu := adjacentGame_mem (0 : Fin 2) (0 : Fin 1)
  have he := (nonStrategicComponent_eq_zero_iff _ u).mpr hu.1
  rw [nonStrategicComponent_eq_nonStrategicProj] at he
  have hr : (rowMatrix (centered u)).rank = Fintype.card (Fin 2) - 1 := by
    rw [centered, he, sub_zero]
    refine le_antisymm (rank_rowMatrix_le hu) ?_
    have h : ((rowMatrix u).submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)).det ≠ 0 := by
      rw [Matrix.det_fin_one]
      change ((1 : ℝ) + 1) * (adjacent (0 : Fin 2) 0 * adjacent (0 : Fin 1) 0) ≠ 0
      norm_num [adjacent]
    have hb := (rowMatrix u).rank_submatrix_le (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
    rw [Matrix.rank_of_det_ne_zero h] at hb
    simpa using hb
  refine ⟨hu.2, fun μ hμ => ?_⟩
  obtain ⟨p, hp, hn⟩ := correlatedEquilibrium_of_rank hu.2 hr hμ
  exact ⟨mixedPair p .barycenter, hp, hn⟩

variable (B : Type*) [Fintype B] [Nonempty B]

example [MeasurableSpace (normalizedHarmonicSubspace (action B B))]
    [BorelSpace (normalizedHarmonicSubspace (action B B))]
    (μ : Measure (normalizedHarmonicSubspace (action B B))) [μ.IsAddHaarMeasure] :
    ∀ᵐ v ∂μ, (rowMatrix v.val).rank = Fintype.card B - 1 :=
  (lemmaB_1 μ le_rfl).mono fun _ hv => hv.1

variable [MeasurableSpace (harmonicSubspace (action B B))] [BorelSpace (harmonicSubspace (action B B))]
  (ν : Measure (harmonicSubspace (action B B))) [ν.IsAddHaarMeasure]

example : ∀ᵐ v ∂ν, finrank ℝ (vectorSpan ℝ (correlatedWeights _ v.val)) = 0 := by
  simpa only [Nat.sub_self] using (theoremB_2 ν le_rfl).mono fun _ hv => hv.2

example : ∀ᵐ v ∂ν, ∀ μ, (StrategicGame.ofPayoff _ v.val).IsCorrelatedEquilibrium μ ↔
    μ = .barycenter :=
  corollaryB_1 ν rfl

end TwoPlayers

-- Footnote 7 needs no existence assumption. Exact coincidence does.
section CompanionChecks

variable {N : Type*} (A : N → Type*) [DecidableEq N] [∀ i, Fintype (A i)]
  (u : PayoffSpace A ℝ) (p : ∀ i, A i)

example (hp : (StrategicGame.ofPayoff A u).IsNashEquilibrium p) :
    (StrategicGame.ofPayoff A (negativeRegret A u)).IsParetoOptimal p :=
  (Companion.footnote7 A u).2 p hp

example [Fintype N] : (∀ i, negativeRegret A u p i = 0) ↔
    (StrategicGame.ofPayoff A u).IsNashEquilibrium p :=
  (Companion.lemma5_4 A u).2 p

example [Finite N] [Nonempty (∀ i, A i)] (h : ¬ ∃ q, (StrategicGame.ofPayoff A u).IsNashEquilibrium q) :
    ¬ ∃ v, payoffDiff A v = payoffDiff A u ∧ ∀ q,
      (StrategicGame.ofPayoff A v).IsParetoOptimal q ↔
        (StrategicGame.ofPayoff A v).IsNashEquilibrium q :=
  mt (Companion.theorem5_9 A u).mp h

end CompanionChecks

section MondererShapley1996bChecks

open GameTheoryLib.Papers.MondererShapley1996b

example {N : Type*} [Fintype N] [DecidableEq N] (G : StrategicGame N ℝ)
    [∀ i, Finite (G.strategy i)] (s : ℕ → G.Profile) :
    G.ConvergesInBeliefs s ↔ G.ConvergesInBeliefsCesaro s :=
  lemma1 G s

example {N : Type*} [Fintype N] [DecidableEq N] (G : StrategicGame N ℝ)
    [∀ i, Finite (G.strategy i)] (h : G.HasIdenticalInterests) :
    G.HasFictitiousPlayProperty :=
  (theoremA G).2 h

example (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ) (h : G.IsNondegenerate) :
    G.toStrategicGame.HasFictitiousPlayProperty :=
  (remark1 G h).2

example (s : ℕ → Examples.Coordination.game.Profile)
    (hs : Examples.Coordination.game.IsFictitiousPlay s)
    (hstay : Examples.Coordination.game.StaysOnBestResponse s)
    (hne : s 0 true ≠ s 0 false) :
    Filter.Tendsto (fun t => (Examples.Coordination.game.beliefs s t true).weights true)
      Filter.atTop (nhds (1 / 2)) :=
  remark2.1 s hs hstay hne true true

example : ¬ Examples.Coordination.game.HasFPPS ∧
    Examples.FictitiousPlayTransform.transformed.toStrategicGame.HasFPPS ∧
    ¬ Examples.FictitiousPlayTransform.game.toStrategicGame.HasFPPS :=
  ⟨remark3.1, remark3.2.2.2.2.1, remark3.2.2.2.2.2⟩

end MondererShapley1996bChecks

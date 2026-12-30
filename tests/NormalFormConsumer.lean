import GameTheoryLib.NormalForm
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open GameTheoryLib GameTheoryLib.MathlibExtras

example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Fintype (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable h

example {A B U : Type*} {G₁ G₂ : TwoPlayerGame A B U}
    (h₁ : ∀ a b, G₁.payoff₁ a b = G₂.payoff₁ a b)
    (h₂ : ∀ a b, G₁.payoff₂ a b = G₂.payoff₂ a b) : G₁ = G₂ := by
  ext a b
  · exact h₁ a b
  · exact h₂ a b

example {U W C : Type*} {G₁ G₂ : ZeroSumGame U W C}
    (h : ∀ u w, G₁.cost u w = G₂.cost u w) : G₁ = G₂ := by
  ext u w
  exact h u w

section Potential

variable {N U V : Type*} [DecidableEq N] {G : StrategicGame N U} {Φ : G.Profile → V}

example [AddGroup U] [LT U] [AddRightStrictMono U] (h : G.IsExactPotentialGame) :
    G.IsOrdinalPotentialGame U :=
  h.isOrdinalPotentialGame

example [LinearOrder U] [LinearOrder V] (h : G.IsOrdinalPotential Φ)
    {σ : G.Profile} (hmax : ∀ τ, Φ τ ≤ Φ σ) : G.IsNashEquilibrium σ :=
  (h.isNashEquilibrium_iff σ).mpr fun _ _ => hmax _

-- Infinitely many players, each with a compact action space.
example [LinearOrder U] [LinearOrder V] [TopologicalSpace V] [OrderTopology V]
    [∀ i, TopologicalSpace (G.strategy i)]
    [∀ i, CompactSpace (G.strategy i)] [Nonempty G.Profile] (h : G.IsOrdinalPotential Φ)
    (hc : Continuous Φ) : ∃ σ, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    h.isGeneralizedOrdinalPotential.exists_isNashEquilibrium_of_upperSemicontinuous
      hc.upperSemicontinuous

variable [Finite G.Profile] [Preorder V]

example [LT U] (h : G.IsOrdinalPotential Φ) {n : ℕ} (p : Fin (n + 1) → G.Profile)
    (hp : ∀ i : Fin n, G.Improves (p i.castSucc) (p i.succ)) : n < Nat.card G.Profile :=
  h.isGeneralizedOrdinalPotential.length_lt_card p hp

example [LT U] (h : G.IsGeneralizedOrdinalPotential Φ) (p : ℕ → G.Profile) :
    ¬ ∀ n, G.Improves (p n) (p (n + 1)) :=
  fun hp => h.no_infinite_improvement_path ⟨p, hp⟩

variable [LinearOrder U]

-- A path from a specified start reaches equilibrium by the last possible move.
example (h : G.IsOrdinalPotential Φ) (σ : G.Profile) :
    ∃ p, p 0 = σ ∧ G.IsMaximalImprovementPath p ∧
      G.IsNashEquilibrium (p (Nat.card G.Profile - 1)) := by
  obtain ⟨p, hstart, hp⟩ := G.exists_maximalImprovementPath σ
  obtain ⟨n, hn, hne, htail⟩ := h.isGeneralizedOrdinalPotential.converges hp
  exact ⟨p, hstart, hp, (htail _ (Nat.le_sub_one_of_lt hn)).symm ▸ hne⟩

example [Nonempty G.Profile] (h : G.IsOrdinalPotentialGame V) :
    ∃ σ, G.IsNashEquilibrium σ := by
  obtain ⟨Φ, hΦ⟩ := h
  exact hΦ.isGeneralizedOrdinalPotential.exists_isNashEquilibrium

end Potential

section ExactPotential

variable {N U : Type*} [DecidableEq N] [AddCommGroup U] {G : StrategicGame N U}

-- Fixing the value at one profile determines the potential, even with infinite action sets.
example [Finite N] {Φ Ψ : G.Profile → U} (hΦ : G.IsExactPotential Φ) (hΨ : G.IsExactPotential Ψ)
    (σ : G.Profile) (h : Φ σ = Ψ σ) : Φ = Ψ := by
  obtain ⟨c, hc⟩ := hΦ.exists_eq_add_const hΨ
  have h0 : c = 0 := by simpa [h] using hc σ
  funext τ
  rw [hc τ, h0, add_zero]

-- A single player has no four-cycle to check.
example (G : StrategicGame Unit U) : G.IsExactPotentialGame :=
  StrategicGame.isExactPotentialGame_iff_four_cycle.mpr fun _ _ _ h => absurd rfl h

-- With infinitely many players, each paid their own action, the sum of all payoffs
-- need not exist, but an exact potential still does.
example : StrategicGame.IsExactPotentialGame
    { strategy := fun _ : ℕ => ℤ, payoff := fun σ i => σ i } := by
  rw [StrategicGame.isExactPotentialGame_iff_four_cycle]
  intro σ i j hij a b
  simp only [StrategicGame.deviate, Function.update_self, ne_eq, hij, hij.symm,
    not_false_eq_true, Function.update_of_ne]
  abel

-- Two paths with the same endpoints give the same total payoff change.
example {Φ : G.Profile → U} (hΦ : G.IsExactPotential Φ) (p q : ℕ → G.Profile)
    (d e : ℕ → N) {m n : ℕ}
    (hp : ∀ k < m, p (k + 1) = StrategicGame.deviate (p k) (d k) (p (k + 1) (d k)))
    (hq : ∀ k < n, q (k + 1) = StrategicGame.deviate (q k) (e k) (q (k + 1) (e k)))
    (h0 : p 0 = q 0) (h1 : p m = q n) :
    ∑ k ∈ Finset.range m, (G.payoff (p (k + 1)) (d k) - G.payoff (p k) (d k)) =
      ∑ k ∈ Finset.range n, (G.payoff (q (k + 1)) (e k) - G.payoff (q k) (e k)) := by
  rw [hΦ.sum_payoff_sub p d hp, hΦ.sum_payoff_sub q e hq, h0, h1]

/-- Player `false` is paid for equal actions and player `true` for different actions. -/
def pursuit : StrategicGame Bool ℤ where
  strategy _ := Bool
  payoff σ i := if (σ false ^^ σ true) = i then 1 else 0

-- Every mover loses along this closed path of four moves, so no exact potential exists.
example : ¬ pursuit.IsExactPotentialGame := by
  rw [StrategicGame.isExactPotentialGame_iff_closed_path]
  intro h
  let p : ℕ → Bool → Bool := fun k i => if i then k % 4 = 2 ∨ k % 4 = 3 else k % 4 = 1 ∨ k % 4 = 2
  have hpath : ∀ k < 4, p (k + 1) =
      StrategicGame.deviate (G := pursuit) (p k) (k % 2 = 1) (p (k + 1) (k % 2 = 1)) := by
    intro k hk
    funext i
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ => cases i <;> rfl
  have hclosed : p 4 = p 0 := by
    funext i
    cases i <;> rfl
  exact absurd (h p (fun k => k % 2 = 1) 4 hpath hclosed) (by decide)

end ExactPotential

section WeightedPotential

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} {w : N → ℝ} {Φ : G.Profile → ℝ}

example [Finite G.Profile] [Nonempty G.Profile] (h : G.IsWeightedPotential w Φ)
    (hw : ∀ i, 0 < w i) : ∃ σ, G.IsNashEquilibrium σ :=
  (h.isOrdinalPotential hw).isGeneralizedOrdinalPotential.exists_isNashEquilibrium

end WeightedPotential

section OrdinalPotential

variable {N U : Type*} [DecidableEq N] [LinearOrder U] {G : StrategicGame N U}

-- With finitely many profiles, a real-valued potential can be replaced by a counting one.
example [Finite G.Profile] (h : G.IsOrdinalPotentialGame ℝ) : G.IsOrdinalPotentialGame ℕ := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨_, hΦ.hasNoWeakImprovementCycle.isOrdinalPotential_ncard⟩

-- With countably many profiles, rational and real potentials exist for the same games.
example [Countable G.Profile] : G.IsOrdinalPotentialGame ℚ ↔ G.IsOrdinalPotentialGame ℝ := by
  rw [StrategicGame.isOrdinalPotentialGame_iff_of_countable,
    StrategicGame.isOrdinalPotentialGame_iff_of_countable]

end OrdinalPotential

section BestResponsePotential

variable {N U V : Type*} [DecidableEq N] [LinearOrder U] [LinearOrder V]
  {G : StrategicGame N U} {Φ : G.Profile → V} [Finite G.Profile]

example [Nonempty G.Profile] (h : G.IsGeneralizedOrdinalPotential Φ) :
    ∃ σ, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    h.isPseudoPotential.exists_isNashEquilibrium

-- Best-response play in an ordinal potential game stops after finitely many moves.
example (h : G.IsOrdinalPotential Φ) (p : ℕ → G.Profile) :
    ∃ n, ¬ G.BestResponds (p n) (p (n + 1)) := by
  by_contra! hp
  exact h.isBestResponsePotential.no_infinite_best_response_path ⟨p, hp⟩

end BestResponsePotential

section Congestion

variable {N R C : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] [AddCommGroup C]
    (G : CongestionGame N R C)

-- Potential gain is the player's saving, without assuming a finite resource type.
example (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) :
    G.rosenthalPotential (Function.update σ i a) - G.rosenthalPotential σ =
      G.playerCost σ i - G.playerCost (Function.update σ i a) i :=
  (G.isExactPotential_rosenthalPotential σ i a).trans (neg_sub_neg _ _)

example [LinearOrder C] [AddRightStrictMono C]
    [Finite G.toStrategicGame.Profile] [Nonempty G.toStrategicGame.Profile] :
    ∃ σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using G.exists_isNashEquilibrium

end Congestion

section PriceOfAnarchy

variable {N K : Type*} [Fintype N] [DecidableEq N] [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]

example {G : StrategicGame N K} {lam mu : K} (h : G.IsSmooth G.socialCost lam mu) (hmu : mu < 1)
    {σ : G.Profile} (hσ : G.IsNashEquilibrium σ) (τ : G.Profile) :
    G.socialCost σ ≤ lam / (1 - mu) * G.socialCost τ :=
  (h τ).le_of_isNashEquilibrium hmu le_rfl hσ

-- The same ratio bounds the expected cost of a coarse correlated equilibrium.
example {G : StrategicGame N ℝ} {lam mu : ℝ} (h : G.IsSmooth G.socialCost lam mu) (hmu : mu < 1)
    {ν : Convexity.StdSimplex ℝ G.Profile} (hν : G.IsApproxCCE ν 0) (τ : G.Profile) :
    ν.iConvexComb G.socialCost ≤ lam / (1 - mu) * G.socialCost τ := by
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hmu)]
  simpa using (h τ).mul_iConvexComb_le_of_isApproxCCE (fun _ => le_rfl) hν

end PriceOfAnarchy

section Stackelberg

variable {A B : Type u} {U : Type v} {G : TwoPlayerGame A B U}
  {rule : TieBreaking} {a x : A} {b y : B}

-- Ties remaining after the rule cannot affect the payoff comparison.
example [LE U] (h : G.IsStackelbergResponse rule a b) (h' : G.IsStackelbergResponse rule a y) :
    G.payoff₁ a b ≤ G.payoff₁ a y :=
  h.payoff_le h'

example [Preorder U] (h : G.IsStackelbergEquilibrium rule a b)
    (hy : G.IsFollowerBestResponse x y) (hu : ∃! z, G.IsFollowerBestResponse x z) :
    G.payoff₁ x y ≤ G.payoff₁ a b :=
  h.payoff_le (hy.isStackelbergResponse hu rule)

example [Preorder U] (h : G.IsStackelbergEquilibrium rule a b)
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile x y))
    (hu : ∃! z, G.IsFollowerBestResponse x z) : G.payoff₁ x y ≤ G.payoff₁ a b :=
  h.nash_payoff_le hn hu

example [Preorder U] (h : G.IsStackelbergEquilibrium .optimistic a b)
    (h' : G.IsStackelbergEquilibrium .pessimistic x y) : G.payoff₁ x y ≤ G.payoff₁ a b :=
  h.payoff_le_of_optimistic h'.1.1

example [PartialOrder U] (h : G.IsStackelbergEquilibrium rule a b)
    (h' : G.IsStackelbergEquilibrium rule x y) : G.payoff₁ a b = G.payoff₁ x y :=
  h.payoff_eq h'

variable [LinearOrder U] [Finite B] [Nonempty B]

-- A pessimistic response realizes a guarantee against every best reply to this row.
example (G : TwoPlayerGame A B U) (a : A) :
    ∃ b, G.IsFollowerBestResponse a b ∧ ∀ y, G.IsFollowerBestResponse a y →
      G.payoff₁ a b ≤ G.payoff₁ a y :=
  G.exists_isStackelbergResponse .pessimistic a

variable [Finite A] [Nonempty A]

example (G : TwoPlayerGame A B U) (rule : TieBreaking) :
    ∃ a b, G.IsFollowerBestResponse a b ∧ G.payoff₁ a b = G.stackelbergValue rule := by
  obtain ⟨a, b, h⟩ := G.exists_isStackelbergEquilibrium rule
  exact ⟨a, b, h.1.1, h.payoff_eq_stackelbergValue⟩

-- The usual global uniqueness hypothesis supplies the comparison at every Nash row.
example (rule : TieBreaking) (hu : ∀ a, ∃! b, G.IsFollowerBestResponse a b)
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile a b)) :
    G.payoff₁ a b ≤ G.stackelbergValue rule :=
  TwoPlayerGame.nash_payoff_le_stackelbergValue rule hn (hu a)

example (hu : ∀ a, ∃! b, G.IsFollowerBestResponse a b)
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile a b)) :
    G.payoff₁ a b ≤ G.stackelbergValue .pessimistic := by
  rw [TwoPlayerGame.pessimisticValue_eq_optimisticValue hu]
  exact TwoPlayerGame.nash_payoff_le_optimisticValue hn

-- With unique replies, any attainable target is also guaranteed.
example (hu : ∀ a, ∃! b, G.IsFollowerBestResponse a b) {v : U}
    (hv : ∃ a b, G.IsFollowerBestResponse a b ∧ v ≤ G.payoff₁ a b) :
    ∃ a, ∀ b, G.IsFollowerBestResponse a b → v ≤ G.payoff₁ a b := by
  rw [← G.le_pessimisticValue_iff, TwoPlayerGame.pessimisticValue_eq_optimisticValue hu]
  exact G.le_optimisticValue_iff.mpr hv

example (h : G.IsStackelbergEquilibrium .pessimistic a b) :
    G.payoff₁ a b ≤ G.stackelbergValue .optimistic :=
  h.payoff_eq_stackelbergValue.le.trans G.pessimisticValue_le_optimisticValue

end Stackelberg

section ContinuousGames

open scoped NNReal RealInnerProductSpace

variable {N : Type*} [DecidableEq N] {E : N → Type*} (G : ConstrainedGame N E ℝ)

-- The constrained game uses the same deviations as the original strategic API.
example {σ : G.toStrategicGame.Profile} (hn : G.toStrategicGame.IsNashEquilibrium σ)
    (i : N) (a : E i) (ha : a ∈ G.actions i) :
    G.ownPayoff (G.profileEquiv σ).val i a ≤ G.ownPayoff (G.profileEquiv σ).val i (σ i).val :=
  isMaxOn_iff.mp ((G.isNashEquilibrium_iff_isMaxOn σ).mp hn i) a ha

variable [Fintype N] [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] {r : N → ℝ}

variable (hr : ∀ i, 0 < r i)
  (hconc : ∀ x ∈ G.feasible, ∀ i, ConcaveOn ℝ (G.actions i) (G.ownPayoff x i))
  (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))

include hr hconc hd

example {σ : G.toStrategicGame.Profile} (hn : G.toStrategicGame.IsNashEquilibrium σ)
    (y : PiLp 2 E) (hy : y ∈ G.feasible) :
    0 ≤ ⟪G.weightedGradient r (G.profileEquiv σ), y - (G.profileEquiv σ).val⟫ :=
  (G.isNashEquilibrium_iff_solvesVI hr σ (hconc _ (G.profileEquiv σ).property)
    (hd _ (G.profileEquiv σ).property)).mp hn y hy

example (hs : StrictlyMonotoneOn G.feasible (G.weightedGradient r))
    {σ τ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hτ : G.toStrategicGame.IsNashEquilibrium τ) (i : N) : σ i = τ i :=
  congrFun (G.isNashEquilibrium_eq_of_strictlyMonotone hr hconc hd hs hσ hτ) i

example {m : ℝ} {L : ℝ≥0} (hm : 0 < m)
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsClosed (G.actions i))
    (hmono : StronglyMonotoneOn G.feasible (G.weightedGradient r) m)
    (hlip : LipschitzWith L (G.weightedGradient r)) :
    ∃! σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    G.existsUnique_isNashEquilibrium hr hconc hd hne hc hmono hlip.lipschitzOnWith hm

end ContinuousGames

section ConcavePotential

variable {N : Type*} [Finite N] [DecidableEq N] {E : N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {G : ConstrainedGame N E ℝ} {P : PiLp 2 E → ℝ}

-- Two equilibria of a concave potential game have the same potential.
example (hP : G.toStrategicGame.IsExactPotential fun σ => P (G.profileEquiv σ))
    (hconc : ConcaveOn ℝ G.feasible P) (hd : DifferentiableOn ℝ P G.feasible)
    {σ τ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hτ : G.toStrategicGame.IsNashEquilibrium τ) :
    P (G.profileEquiv σ) = P (G.profileEquiv τ) := by
  have h (υ : G.toStrategicGame.Profile) :=
    ConstrainedGame.isNashEquilibrium_iff_isMaxOn_potential hP.isOrdinalPotential hconc υ
      (hd _ (G.profileEquiv υ).property)
  exact le_antisymm ((h τ).mp hτ (G.profileEquiv σ).property)
    ((h σ).mp hσ (G.profileEquiv τ).property)

example (hP : G.toStrategicGame.IsOrdinalPotential fun σ => P (G.profileEquiv σ))
    (hconc : StrictConcaveOn ℝ G.feasible P) (hd : DifferentiableOn ℝ P G.feasible)
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsCompact (G.actions i)) :
    ∃! σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    ConstrainedGame.existsUnique_isNashEquilibrium_of_strictConcaveOn_potential hP hconc hd hne hc

end ConcavePotential

section CrossDerivative

-- A common payoff is its own potential, so the test recovers the symmetry of second
-- derivatives.
example {N : Type*} [Fintype N] [DecidableEq N] {f : (N → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : N → ℝ) (i j : N) :
    fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
  let G : ConstrainedGame N (fun _ => ℝ) ℝ := ⟨fun _ => Set.univ, fun x _ => f x⟩
  have h : G.toStrategicGame.IsExactPotentialGame :=
    ⟨fun σ => f fun i => (σ i).val, fun _ _ _ => rfl⟩
  exact (ConstrainedGame.isExactPotentialGame_iff_cross_derivatives (fun _ => convex_univ)
    (fun _ => isOpen_univ) fun _ => hf.contDiffOn).mp h x (fun _ _ => trivial) i j 1 1

end CrossDerivative

section ApproximateImprovement

variable {N : Type*} [Finite N] [DecidableEq N] {G : StrategicGame N ℝ} {Φ : G.Profile → ℝ}

-- Bounded payoffs give approximate equilibria, without compact action sets.
example [Nonempty G.Profile] (h : G.IsExactPotential Φ) {C ε : ℝ}
    (hC : ∀ σ i, |G.payoff σ i| ≤ C) (hε : 0 < ε) : ∃ σ, G.IsApproxNashEquilibrium ε σ := by
  refine h.exists_isApproxNashEquilibrium (h.bddAbove_range (C := 2 * C) fun σ i a => ?_) hε
  have h₁ := (abs_le.mp (hC (StrategicGame.deviate σ i a) i)).2
  have h₂ := (abs_le.mp (hC σ i)).1
  linarith

end ApproximateImprovement

section MixedExtension

open Convexity

variable {N : Type*} [Fintype N] [DecidableEq N] (G : StrategicGame N ℝ)

example (a : G.Profile) (i : N) :
    G.mixedExtension.payoff (fun j => .single (a j)) i = G.payoff a i :=
  G.expectedPayoff_single a i

example (μ : ∀ j, MixedStrategy (G.strategy j)) (i : N) (p : MixedStrategy (G.strategy i)) :
    G.mixedExtension.IsBestResponse μ i p ↔
      ∀ a ∈ p.weights.support, ∀ b : G.strategy i,
        G.expectedPayoff (Function.update μ i (.single b)) i ≤
          G.expectedPayoff (Function.update μ i (.single a)) i :=
  G.isBestResponse_mixedExtension_iff μ i p

example (μ : ∀ j, MixedStrategy (G.strategy j)) :
    G.mixedExtension.IsNashEquilibrium μ ↔
      ∀ i, ∀ a ∈ (μ i).weights.support, ∀ b : G.strategy i,
        G.expectedPayoff (Function.update μ i (.single b)) i ≤
          G.expectedPayoff (Function.update μ i (.single a)) i :=
  G.isNashEquilibrium_mixedExtension_iff μ

example (μ : G.mixedExtension.Profile) (i : N) (a : G.strategy i) :
    ((independentProduct μ).iConvexComb fun s => G.payoff (StrategicGame.deviate s i a) i) =
      G.expectedPayoff (StrategicGame.deviate μ i (.single a)) i :=
  G.iConvexComb_independentProduct_deviate μ i a

-- In a two-player game, expected payoffs average over the columns and then over the rows.
example (u v : ℕ → ℕ → ℝ) (p q : MixedStrategy ℕ) :
    (TwoPlayerGame.mk u v).toStrategicGame.expectedPayoff (fun | .row => p | .col => q) .col =
      p.iConvexComb fun a => q.iConvexComb fun b => v a b :=
  TwoPlayerGame.expectedPayoff_eq_iConvexComb _ _ _

end MixedExtension

section Pareto

variable {N U : Type*} (G : StrategicGame N U)

example [Preorder U] [Finite G.Profile] [Nonempty G.Profile] :
    ∃ p, ∀ q, ¬ G.ParetoDominates q p :=
  G.exists_isParetoOptimal

example [Fintype N] [AddCommMonoid U] [PartialOrder U] [IsOrderedCancelAddMonoid U]
    {p : G.Profile} (h : ∀ q, ∑ i, G.payoff q i ≤ ∑ i, G.payoff p i) :
    G.IsParetoOptimal p :=
  G.isParetoOptimal_of_max_sum h

end Pareto

section Correlated

open Convexity

variable {N : Type*} [DecidableEq N] (G : StrategicGame N ℝ)

-- A pure Nash equilibrium placed as a point mass is a zero-tolerance CCE.
example {σ : G.Profile} (h : G.IsNashEquilibrium σ) :
    G.IsApproxCCE (.single σ) 0 := by
  intro i a
  simpa only [iConvexComb_single, add_zero] using h i a

-- A recommendation can be used without decidable equality or finite action spaces.
example {σ : G.Profile} (h : G.IsNashEquilibrium σ) :
    G.IsCorrelatedEquilibrium (.single σ) := by
  intro i f
  simpa only [iConvexComb_single, add_zero] using h i (f (σ i))

example {μ : StdSimplex ℝ G.Profile} {ε : ℝ} (h : G.IsApproxCE μ ε) :
    G.IsApproxCCE μ ε := h.isApproxCCE

example {μ : StdSimplex ℝ G.Profile} (h : G.IsCorrelatedEquilibrium μ)
    (i : N) (a b : G.strategy i) :
    0 ≤ μ.iConvexComb ({s : G.Profile | s i = a}.indicator fun s =>
      G.payoff s i - G.payoff (StrategicGame.deviate s i b) i) :=
  (G.isCorrelatedEquilibrium_iff μ).mp h i a b

example [Fintype N] (p : G.mixedExtension.Profile) (ε : ℝ) :
    G.IsApproxCE (independentProduct p) ε ↔ G.IsApproxCCE (independentProduct p) ε :=
  (G.isApproxCE_independentProduct_iff p ε).trans (G.isApproxCCE_independentProduct_iff p ε).symm

example [Fintype N] {p : G.mixedExtension.Profile}
    (hp : G.mixedExtension.IsNashEquilibrium p) {i : N} {a : G.strategy i}
    (ha : 0 < (p i).weights a) :
    G.expectedPayoff p i = G.expectedPayoff (StrategicGame.deviate p i (.single a)) i :=
  StrategicGame.IsNashEquilibrium.expectedPayoff_eq_of_pos hp ha

example {μ : StdSimplex ℝ G.Profile} {ε δ : ℝ} {v : G.Profile → N → ℝ}
    (h : G.IsApproxCE μ ε) (hd : ∀ s i, |v s i - G.payoff s i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxCE μ (ε + 2 * δ) :=
  h.perturb hd

example {μ : StdSimplex ℝ G.Profile} {ε δ : ℝ} {v : G.Profile → N → ℝ}
    (h : G.IsApproxCCE μ ε) (hd : ∀ s i, |v s i - G.payoff s i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxCCE μ (ε + 2 * δ) :=
  h.perturb hd

-- Larger tolerances relax the coarse correlated equilibrium inequalities.
example {μ : StdSimplex ℝ G.Profile} {ε δ : ℝ} (h : G.IsApproxCCE μ ε) (hεδ : ε ≤ δ) :
    G.IsApproxCCE μ δ :=
  fun i a => (h i a).trans (add_le_add le_rfl hεδ)

-- A mixed Nash equilibrium is a coarse correlated equilibrium.
example [Fintype N] {p : G.mixedExtension.Profile} (hp : G.mixedExtension.IsNashEquilibrium p) :
    G.IsApproxCCE (independentProduct p) 0 :=
  (G.isApproxCCE_independentProduct_iff p 0).mpr
    (StrategicGame.isApproxNashEquilibrium_zero_iff.mpr hp)

end Correlated

section PotentialConstructions

open StrategicGame

variable {N U : Type*} [DecidableEq N] [AddCommGroup U]

-- A common payoff is its own exact potential.
example {S : N → Type*} (F : (∀ i, S i) → U) :
    (StrategicGame.mk S fun σ _ => F σ).IsExactPotential F :=
  isExactPotential_iff_exists_dummy.mpr
    ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ => (add_zero _).symm⟩

-- Imposing action constraints keeps the potential.
example {E : N → Type*} (G : ConstrainedGame N E U) {P : (∀ i, E i) → U}
    (hP : (StrategicGame.mk E G.payoff).IsExactPotential P) :
    G.toStrategicGame.IsExactPotential fun σ => P fun i => (σ i).val :=
  hP.comap fun _ => Subtype.val

-- Real linear combinations of exact potential games.
example {S : N → Type*} {u v : (∀ i, S i) → N → ℝ} {Φ Ψ : (∀ i, S i) → ℝ} (a b : ℝ)
    (hu : (StrategicGame.mk S u).IsExactPotential Φ)
    (hv : (StrategicGame.mk S v).IsExactPotential Ψ) :
    (StrategicGame.mk S (a • u + b • v)).IsExactPotential (a • Φ + b • Ψ) :=
  (hu.smul a).add (hv.smul b)

-- Three players on a line of integers, with pairwise products as interactions.
example : (StrategicGame.mk (fun _ : Fin 3 => ℤ) fun σ i =>
    ∑ j ∈ Finset.univ.erase i, σ i * σ j + σ i ^ 2).IsExactPotential fun σ =>
      ∑ i, ∑ j with j < i, σ i * σ j + ∑ i, σ i ^ 2 :=
  isExactPotential_of_symmetric_interactions (G := .mk (fun _ => ℤ) _)
    (fun _ _ (x y : ℤ) => x * y) (fun _ (x : ℤ) => x ^ 2)
    (fun _ _ _ (x y : ℤ) => mul_comm x y) fun _ _ => rfl

end PotentialConstructions

section Existence

open Set

variable {N : Type*} [Fintype N] [DecidableEq N]

-- Every finite game has a correlated equilibrium, because it has a mixed Nash equilibrium.
example (G : StrategicGame N ℝ) [∀ i, Finite (G.strategy i)] [∀ i, Nonempty (G.strategy i)] :
    ∃ μ, G.IsCorrelatedEquilibrium μ := by
  obtain ⟨p, hp⟩ := G.exists_isNashEquilibrium_mixedExtension
  exact ⟨_, (G.isCorrelatedEquilibrium_independentProduct_iff p).mpr hp⟩

-- The payoffs of a concave game do not have to be differentiable.
example : ∃ σ, (⟨fun _ => Icc 0 1, fun x i => -|x i - x (!i)|⟩ :
    ConstrainedGame Bool (fun _ => ℝ) ℝ).toStrategicGame.IsNashEquilibrium σ := by
  refine ConstrainedGame.exists_isNashEquilibrium_of_concaveOn (fun _ => ⟨0, by simp⟩)
    (fun _ => isCompact_Icc) (fun i => Continuous.continuousOn (by fun_prop)) fun x _ i => ?_
  have h : ConcaveOn ℝ (Icc 0 1) fun a : ℝ => -|a - x (!i)| :=
    ((convexOn_dist (x (!i)) (convex_Icc 0 1)).neg).congr fun a _ => by simp [Real.dist_eq]
  exact h.congr fun a _ => by simp [ConstrainedGame.ownPayoff]

-- One player wants to be close to the other player on an interval, who wants to be far away.
example : ∃ μ, (⟨fun _ => Icc (0 : ℝ) 1, fun x i => if i then dist (x i) (x (!i))
    else -dist (x i) (x (!i))⟩ : StrategicGame Bool ℝ).measureExtension.IsNashEquilibrium μ := by
  refine StrategicGame.exists_isNashEquilibrium_measureExtension fun i => ?_
  cases i <;> simp <;> fun_prop

-- In an equilibrium in probability measures, no player gains from a pure action.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, MeasurableSpace (G.strategy i)] {μ : G.measureExtension.Profile}
    (hm : ∀ i, Measurable fun a => G.payoff a i) (hb : ∀ i, ∃ C, ∀ a, |G.payoff a i| ≤ C)
    (h : G.measureExtension.IsNashEquilibrium μ) (i : N) (a : G.strategy i) :
    ∫ b, G.payoff (StrategicGame.deviate b i a) i
      ∂(MeasureTheory.ProbabilityMeasure.pi μ : MeasureTheory.Measure (∀ i, G.strategy i)) ≤
        G.measureExtension.payoff μ i :=
  (StrategicGame.isNashEquilibrium_measureExtension_iff hm hb).mp h i a

-- The payoff of a deviation is an average over pure actions.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, MeasurableSpace (G.strategy i)] {μ : G.measureExtension.Profile} {i : N}
    {ν : MeasureTheory.ProbabilityMeasure (G.strategy i)} {c : ℝ} (hc : ∀ a, G.payoff a i = c) :
    G.measureExtension.payoff (StrategicGame.deviate μ i ν) i = c := by
  rw [StrategicGame.measureExtension_payoff_deviate] <;> simp [hc]

end Existence

section MonotoneVI

-- A game with constant payoffs has a constant zero field.
example (a b : ℝ) (h : a ≤ b) (c : ℝ) :
    let G : ConstrainedGame Bool (fun _ => ℝ) ℝ := ⟨fun _ => Set.Icc a b, fun _ _ => c⟩
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  intro G
  have hG : G.weightedGradient (fun _ => 1) = 0 := by
    funext x
    ext i
    change (-1 : ℝ) • gradient (fun _ : ℝ => c) (x i) = 0
    rw [gradient_fun_const, smul_zero]
  refine G.exists_isNashEquilibrium_of_monotone (r := fun _ => 1) (fun _ => one_pos)
    (fun _ _ _ => concaveOn_const _ (convex_Icc a b)) (fun _ _ _ => differentiableAt_const _)
    (fun _ => Set.nonempty_Icc.mpr h) (fun _ => isCompact_Icc) ?_ ?_
  · rw [hG]
    exact continuousOn_const
  · rw [hG, stronglyMonotoneOn_zero_iff]
    simp

end MonotoneVI

section VariationalStability

variable {N : Type*} [Fintype N] [DecidableEq N] {V : N → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] [∀ i, CompleteSpace (V i)] {G : ConstrainedGame N V ℝ}

-- A stable set gives a pure equilibrium, although payoffs need not be concave.
example {r : N → ℝ} {S : Set (PiLp 2 V)} (hr : ∀ i, 0 < r i) (hv : ∀ i, Convex ℝ (G.actions i))
    (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))
    (hS : IsVariationallyStable G.feasible (G.weightedGradient r) S) :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  obtain ⟨p, hp⟩ := hS.nonempty
  exact ⟨G.profileEquiv.symm ⟨p, hS.subset hp⟩,
    (ConstrainedGame.isNashEquilibrium_iff_mem_of_isVariationallyStable hr hv hd hS _).mpr hp⟩

end VariationalStability

section StandardBestResponse

open Filter MathlibExtras Topology
open scoped NNReal

variable {N U : Type*} [Finite N] [DecidableEq N] [LE U] {g : (N → ℝ≥0) → N → ℝ≥0}
  {u : (N → ℝ≥0) → N → U}

-- Best-response play from two starts ends at the same profile.
example (hg : IsStandard g)
    (hbr : ∀ σ i a, StrategicGame.IsBestResponse
      (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ i a ↔ a = g σ i)
    {τ : N → ℝ≥0} (hτ : g τ ≤ τ) :
    ∃ σ, ∀ υ : N → ℝ≥0, Tendsto (fun n => g^[n] υ) atTop (𝓝 σ) := by
  obtain ⟨σ, hσ⟩ := (StrategicGame.exists_isNashEquilibrium_iff_of_isStandard hg hbr).mpr ⟨τ, hτ⟩
  exact ⟨σ, StrategicGame.tendsto_iterate_of_isStandard hg hbr hσ⟩

end StandardBestResponse

section Supermodular

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ} [∀ i, CompleteLattice (G.strategy i)]
  [∀ i, TopologicalSpace (G.strategy i)] [∀ i, CompactSpace (G.strategy i)]

-- If the least and the greatest equilibrium agree, then the equilibrium is unique.
example [∀ i, OrderClosedTopology (G.strategy i)] (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (StrategicGame.deviate σ i a) i)
    (h : ∀ σ τ, G.IsNashEquilibrium σ → G.IsNashEquilibrium τ → σ ≤ τ → σ = τ) :
    ∃! σ, G.IsNashEquilibrium σ := by
  obtain ⟨σ, τ, hσ, hτ, hb⟩ := hG.exists_isNashEquilibrium_bounds hc
  obtain rfl := h σ τ hσ hτ (hb σ hσ).2
  exact ⟨σ, hσ, fun υ hυ => le_antisymm (hb υ hυ).2 (hb υ hυ).1⟩

end Supermodular

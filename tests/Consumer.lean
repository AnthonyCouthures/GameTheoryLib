import Lean4Games

open Lean4Games

example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Fintype (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [isNash_iff_no_improvement] using
    existsUnique_nash_of_dominanceSolvable h

section Potential

variable {N U V : Type*} [DecidableEq N] {G : StrategicGame N U} {Φ : G.Profile → V}

example [AddGroup U] [LT U] [AddRightStrictMono U] (h : G.IsExactPotentialGame) :
    G.IsOrdinalPotentialGame U :=
  h.isOrdinalPotentialGame

example [LinearOrder U] [LinearOrder V] (h : G.IsOrdinalPotential Φ)
    {σ : G.Profile} (hmax : ∀ τ, Φ τ ≤ Φ σ) : G.IsNashEquilibrium σ :=
  (h.isNashEquilibrium_iff σ).mpr fun _ _ => hmax _

variable [Finite G.Profile] [Preorder V]

example [Preorder U] (h : G.IsOrdinalPotential Φ) {n : ℕ} (p : Fin (n + 1) → G.Profile)
    (hp : ∀ i : Fin n, G.Improves (p i.castSucc) (p i.succ)) : n < Nat.card G.Profile :=
  h.isGeneralizedOrdinalPotential.length_lt_card p hp

example [Preorder U] (h : G.IsGeneralizedOrdinalPotential Φ) (p : ℕ → G.Profile) :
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

section Congestion

variable {N R C : Type*} [Fintype N] [DecidableEq N] [DecidableEq R] [AddCommGroup C]
    (G : CongestionGame N R C)

-- Potential gain is the player's saving, also for actions using multiple resources.
example [Fintype R] (σ : ∀ i, G.strategy i) (i : N) (a : G.strategy i) :
    G.rosenthalPotential (Function.update σ i a) - G.rosenthalPotential σ =
      G.playerCost σ i - G.playerCost (Function.update σ i a) i :=
  (G.isExactPotential_rosenthalPotential σ i a).trans (neg_sub_neg _ _)

example [Finite R] [LinearOrder C] [AddRightStrictMono C]
    [Finite G.toStrategicGame.Profile] [Nonempty G.toStrategicGame.Profile] :
    ∃ σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [isNash_iff_no_improvement] using G.exists_isNashEquilibrium

end Congestion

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

example {U W : Type u} {C : Type v} [AddGroup C] [Preorder C] [AddLeftMono C] [AddRightMono C]
    (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔
      G.toStrategicGame.IsNashEquilibrium (G.toTwoPlayerGame.profile u w) :=
  G.isSaddlePoint_iff_isNashEquilibrium u w

section ZeroSum

variable {U W : Type u} {C : Type v} (G : ZeroSumGame U W C) {u u' : U} {w w' : W}

example [Preorder C] (h : IsSaddlePointOn Set.univ Set.univ G.cost u w)
    (h' : G.IsSaddlePoint u' w') : G.IsSaddlePoint u w' ∧ G.IsSaddlePoint u' w :=
  ((G.isSaddlePoint_iff_isSaddlePointOn u w).mpr h).interchange h'

example [PartialOrder C] (h : G.IsSaddlePoint u w) (h' : G.IsSaddlePoint u' w') :
    G.cost u w' = G.cost u w :=
  (h.interchange h').1.cost_eq h

example [PartialOrder C] [Neg C] :
    G.toTwoPlayerGame.IsStackelbergResponse .optimistic u w ↔
      G.toTwoPlayerGame.IsStackelbergResponse .pessimistic u w :=
  (G.isStackelbergResponse_iff _ u w).trans (G.isStackelbergResponse_iff _ u w).symm

variable [Finite U] [Nonempty U] [Finite W] [Nonempty W]

example [Lattice C] (h : G.IsSaddlePoint u w) : G.lowerValue = G.upperValue :=
  h.values_eq.1.trans h.values_eq.2.symm

example [LinearOrder C] : ∃ u w, G.lowerValue ≤ G.cost u w ∧ G.cost u w ≤ G.upperValue := by
  obtain ⟨u, hu⟩ := G.exists_cost_le_upperValue
  obtain ⟨w, hw⟩ := G.exists_lowerValue_le_cost
  exact ⟨u, w, hw u, hu w⟩

example [LinearOrder C] {c : C} (hu : ∃ u, ∀ w, G.cost u w ≤ c)
    (hw : ∃ w, ∀ u, c ≤ G.cost u w) : ∃ u w, G.IsSaddlePoint u w ∧ G.cost u w = c := by
  have hl := G.le_lowerValue_iff.mpr hw
  have hh := G.upperValue_le_iff.mpr hu
  obtain ⟨u, w, h⟩ := G.lowerValue_eq_upperValue_iff.mp
    (le_antisymm G.lowerValue_le_upperValue (hh.trans hl))
  obtain ⟨h₁, h₂⟩ := h.values_eq
  exact ⟨u, w, h, le_antisymm (h₂.ge.trans hh) (hl.trans h₁.le)⟩

variable [AddGroup C] [LinearOrder C] [AddLeftMono C] [AddRightMono C]

example (rule : TieBreaking) (h : G.IsSaddlePoint u w) :
    G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w :=
  (G.isStackelbergEquilibrium_iff rule u w).mpr
    ⟨((G.isSaddlePoint_iff u w).mp h).2, h.values_eq.2.symm⟩

-- A Stackelberg commitment secures the upper value against every column.
example {rule : TieBreaking} (h : G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w) :
    ∀ y, G.cost u y ≤ G.upperValue := by
  obtain ⟨hw, heq⟩ := (G.isStackelbergEquilibrium_iff rule u w).mp h
  exact fun y => (hw y).trans_eq heq

example : G.toTwoPlayerGame.stackelbergValue .optimistic =
    G.toTwoPlayerGame.stackelbergValue .pessimistic := by
  rw [G.stackelbergValue_eq_neg_upperValue, G.stackelbergValue_eq_neg_upperValue]

end ZeroSum

section Mixed

open Convexity

example {ι R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    (p q r : StdSimplex R ι) (f : ι → R)
    (hmin : ∀ i ∈ p.weights.support, ∀ j, f i ≤ f j)
    (hmax : ∀ i ∈ q.weights.support, ∀ j, f j ≤ f i) :
    p.iConvexComb f ≤ r.iConvexComb f ∧ r.iConvexComb f ≤ q.iConvexComb f :=
  ⟨(iConvexComb_min_iff p f).mpr hmin r, (iConvexComb_max_iff q f).mpr hmax r⟩

variable {U W : Type u} (G : ZeroSumGame U W ℝ) (p : MixedStrategy U) (q : MixedStrategy W)

example (u : U) (w : W) : G.mixedExtension.cost (.single u) (.single w) = G.cost u w := by
  simp

example [Fintype U] [Fintype W] :
    G.mixedExtension.cost p q = ∑ u, ∑ w, p.weights u * q.weights w * G.cost u w :=
  G.expectedCost_eq_sum p q

example (w : W) : G.expectedCost p (.single w) = p.iConvexComb fun u => G.cost u w := by
  rw [G.expectedCost_eq_iConvexComb_right, iConvexComb_single]

example {ι : Type*} (r : MixedStrategy ι) (rows : ι → MixedStrategy U) :
    G.expectedCost (r.iConvexComb rows) q = r.iConvexComb fun i => G.expectedCost (rows i) q :=
  (G.isAffineMap_expectedCost_left q).map_iConvexComb r rows

example {ι : Type*} (r : MixedStrategy ι) (cols : ι → MixedStrategy W) :
    G.expectedCost p (r.iConvexComb cols) = r.iConvexComb fun i => G.expectedCost p (cols i) :=
  (G.isAffineMap_expectedCost_right p).map_iConvexComb r cols

example : G.mixedExtension.IsSaddlePoint p q ↔
    (∀ u ∈ p.weights.support, ∀ u',
      G.expectedCost (.single u) q ≤ G.expectedCost (.single u') q) ∧
    (∀ w ∈ q.weights.support, ∀ w',
      G.expectedCost p (.single w') ≤ G.expectedCost p (.single w)) := by
  rw [G.mixedExtension.isSaddlePoint_iff]
  exact and_congr (G.minimizes_expectedCost_iff p q) (G.maximizes_expectedCost_iff p q)

example (h : G.mixedExtension.IsSaddlePoint p q) {u v : U}
    (hlt : G.expectedCost (.single v) q < G.expectedCost (.single u) q) :
    p.weights u = 0 := by
  have hmin := ((G.mixedExtension.isSaddlePoint_iff p q).mp h).1
  by_contra hu
  exact hlt.not_ge ((G.minimizes_expectedCost_iff p q).mp hmin u
    (Finsupp.mem_support_iff.mpr hu) v)

end Mixed

section Minimax

variable {U W : Type u}

example {C : Type*} [ConditionallyCompleteLattice C] {G : ZeroSumGame U W C}
    {u : U} {w : W} (h : G.IsSaddlePoint u w)
    (hrow : ∀ x, BddAbove (Set.range (G.cost x)))
    (hcol : ∀ y, BddBelow (Set.range fun x => G.cost x y)) :
    (⨆ y, ⨅ x, G.cost x y) = ⨅ x, ⨆ y, G.cost x y :=
  (h.iSup_iInf_eq hcol).trans (h.iInf_iSup_eq hrow).symm

variable (G : ZeroSumGame U W ℝ)

-- A cost continuous on the feasible product supplies both slice hypotheses.
example [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    {X : Set U} {Y : Set W} (hX : X.Nonempty) (kX : IsCompact X)
    (hY : Y.Nonempty) (kY : IsCompact Y)
    (hc : ContinuousOn (Function.uncurry G.cost) (X ×ˢ Y))
    (hconv : ∀ w ∈ Y, ConvexOn ℝ X (fun u => G.cost u w))
    (hconc : ∀ u ∈ X, ConcaveOn ℝ Y (G.cost u)) :
    ∃ u : X, ∃ w : Y, ∀ x : X, ∀ y : Y,
      G.cost u y ≤ G.cost u w ∧ G.cost u w ≤ G.cost x w := by
  obtain ⟨u, hu, w, hw, h⟩ := G.exists_isSaddlePointOn hX kX hY kY
    (fun w hw => hc.comp (Continuous.prodMk_left w).continuousOn fun _ hx => ⟨hx, hw⟩)
    (fun u hu => hc.comp (Continuous.prodMk_right u).continuousOn fun _ hy => ⟨hu, hy⟩)
    hconv hconc
  exact ⟨⟨u, hu⟩, ⟨w, hw⟩, fun x y => ⟨h u hu y y.2, h x x.2 w hw⟩⟩

variable [Finite U] [Finite W]

example (p p' : MixedStrategy U) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ r : MixedStrategy U,
      (r.weights : U → ℝ) = a • (p.weights : U → ℝ) + b • (p'.weights : U → ℝ) :=
  convex_range_weights (R := ℝ) U ⟨p, rfl⟩ ⟨p', rfl⟩ ha hb hab

example (p : MixedStrategy U) : Continuous (G.expectedCost p) :=
  G.continuous_expectedCost.uncurry_left p

example {p : MixedStrategy U} {q : MixedStrategy W} (h : G.mixedExtension.IsSaddlePoint p q) :
    G.expectedCost p q = ⨅ x, ⨆ y, G.expectedCost x y :=
  (G.mixed_values_eq h).2.symm

variable [Nonempty U] [Nonempty W]

example : ∃ p q, ∀ p' q',
    G.expectedCost p q' ≤ G.expectedCost p q ∧ G.expectedCost p q ≤ G.expectedCost p' q := by
  obtain ⟨p, q, h⟩ := G.exists_mixed_saddlePoint
  exact ⟨p, q, fun p' q' => ⟨h p q', h p' q⟩⟩

example : (⨆ q, ⨅ p, G.mixedExtension.cost p q) = ⨅ p, ⨆ q, G.mixedExtension.cost p q :=
  G.mixed_minimax

end Minimax

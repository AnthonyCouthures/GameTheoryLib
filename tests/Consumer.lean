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

section VariationalInequalities

open scoped NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} (hne : K.Nonempty) (hc : IsComplete K) (hv : Convex ℝ K)
  {F : E → E} {m α : ℝ} {L : ℝ≥0}

-- A supporting derivative and the first-order test both work at a boundary point.
example {f : E → ℝ} {x : E} (hx : x ∈ K) (hf : ConcaveOn ℝ K f)
    (hd : DifferentiableWithinAt ℝ f K x) (h : IsMaxOn f K x) (y : E) (hy : y ∈ K) :
    f y - f x ≤ fderivWithin ℝ f K x (y - x) ∧ fderivWithin ℝ f K x (y - x) ≤ 0 :=
  ⟨sub_le_fderiv_of_concaveOn hf hx hd.hasFDerivWithinAt hy,
    (isMaxOn_iff_fderiv_nonpos hf hx hd.hasFDerivWithinAt).mp h y hy⟩

example (x : K) : metricProjection hne hc hv x = x := by
  rw [metricProjection_eq_iff]
  intro y _
  simp

example (x : E) (y : K) :
    ⟪x - metricProjection hne hc hv x, (y : E) - metricProjection hne hc hv x⟫ ≤ 0 :=
  metricProjection_inner_le_zero hne hc hv x y y.property

example (x y : E) :
    dist (metricProjection hne hc hv x) (metricProjection hne hc hv y) ≤ dist x y := by
  simpa using (lipschitzWith_metricProjection hne hc hv).dist_le_mul x y

example {x y : K} (hx : SolvesVI K F x) (hy : SolvesVI K F y)
    (h : StronglyMonotoneOn K F m) (hm : 0 < m) : x = y :=
  hx.unique hy (h.strict hm)

example (h : StronglyMonotoneOn K F m) (hlip : LipschitzOnWith L F K)
    (hm : 0 < m) (hL : 0 < L) (hα : 0 < α) :
    ∃! x : K, Function.IsFixedPt (projectedStep hne hc hv F α) x := by
  simp_rw [← solvesVI_iff_isFixedPt hne hc hv hα]
  exact existsUnique_solvesVI hne hc hv h hlip hm hL

-- The estimate applies even for a step too large to guarantee contraction.
example (h : StronglyMonotoneOn K F m) (hlip : LipschitzOnWith L F K)
    (hα : 0 ≤ α) (x y : K) :
    dist (projectedStep hne hc hv F α x) (projectedStep hne hc hv F α y) ^ 2 ≤
      (1 - 2 * α * m + α ^ 2 * (L : ℝ) ^ 2) * dist x y ^ 2 :=
  projectedStep_dist_sq_le hne hc hv h hlip hα x y

example (h : StronglyMonotoneOn K F m) (hlip : LipschitzOnWith L F K) (hL : 0 < L)
    (hα : 0 < α) (hstep : α < 2 * m / (L : ℝ) ^ 2) :
    ∃ k, ContractingWith k (projectedStep hne hc hv F α) :=
  ⟨_, contractingWith_projectedStep hne hc hv h hlip hL hα hstep⟩

end VariationalInequalities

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

example {x v : PiLp 2 E} (hx : x ∈ G.feasible)
    (h : ∀ y ∈ G.feasible, 0 ≤ ⟪v, y - x⟫) (i : N) (a : G.actions i) :
    0 ≤ ⟪v i, a.val - x i⟫ :=
  (inner_sub_nonneg_on_pi_iff (s := G.actions) (x := x) hx v).mp h i a a.property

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
  congrFun (G.nash_eq_of_strictlyMonotone hr hconc hd hs hσ hτ) i

example {m : ℝ} {L : ℝ≥0} (hm : 0 < m) (hL : 0 < L)
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsClosed (G.actions i))
    (hmono : StronglyMonotoneOn G.feasible (G.weightedGradient r) m)
    (hlip : LipschitzWith L (G.weightedGradient r)) :
    ∃! σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [isNash_iff_no_improvement] using
    G.existsUnique_isNashEquilibrium hr hconc hd hne hc hmono hlip.lipschitzOnWith hm hL

end ContinuousGames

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

section Trajectories

open DynamicGame

variable {T : ℕ} {X A C : Type*} (G : DynamicGame T X A C) (x₀ : X)
  (play : JointRule T X A)

example : (G.trajectory x₀ play 0).state = x₀ := by simp

example (t : Fin T) :
    let h := G.trajectory x₀ play t.castSucc
    (G.trajectory x₀ play t.succ).state = G.transition t h.state (play t h) := by
  rw [trajectory_succ]

-- A completed history stores the action chosen on the corresponding prefix.
example (t : Fin T) :
    ((G.trajectory x₀ play (Fin.last T)).past t).2 =
      play t (G.trajectory x₀ play t.castSucc) :=
  congrArg Prod.snd (G.trajectory_past x₀ play (Fin.last T) t)

-- Backward evaluation takes the very same step as the forward trajectory.
example [Add C] (t : Fin T) :
    let h := G.trajectory x₀ play t.castSucc
    G.costToGo play t.castSucc h =
      G.stageCost t h.state (play t h) + G.costToGo play t.succ (G.trajectory x₀ play t.succ) :=
  G.costToGo_castSucc play t (G.trajectory x₀ play t.castSucc)

example [Add C] (G : DynamicGame 0 X A C) (play : JointRule 0 X A) :
    G.costToGo play 0 ⟨Fin.elim0, x₀⟩ = G.terminalCost x₀ :=
  G.costToGo_last play ⟨Fin.elim0, x₀⟩

variable [AddCommMonoid C]

example (G : DynamicGame 0 X A C) (play : JointRule 0 X A) :
    G.totalCost x₀ play = G.terminalCost x₀ := by simp

-- With one decision the stage cost uses the old state and the terminal cost the new one.
example (G : DynamicGame 1 X A C) (play : JointRule 1 X A) :
    let a := play 0 ⟨Fin.elim0, x₀⟩
    G.totalCost x₀ play = G.stageCost 0 x₀ a + G.terminalCost (G.transition 0 x₀ a) := by
  rw [totalCost_eq_sum, Fin.sum_univ_one]
  rfl

end Trajectories

section Observations

open DynamicGame

variable {T : ℕ} {X U W C : Type*} {Y Z V : Fin T → Type*}
  (G : DynamicGame T X (U × W) C) (x₀ : X)
  {fine : Observation X (U × W) Y} {coarse : Observation X (U × W) Z}
  (r : Refinement fine coarse) (p : Policy Z U)

example (t : Fin T) (h : History X (U × W) t) :
    r.lift p t (fine t h) = p t (coarse t h) :=
  r.lift_observe p t h

-- Even an adversary who sees the current action responds identically.
example (q : Fin T → X × U → W) :
    jointAction fine (controllerFirst stateFeedback) (r.lift p) q =
      jointAction coarse (controllerFirst stateFeedback) p q :=
  r.jointAction_lift _ p q

example (q : (t : Fin T) → History X (U × W) t → W) (s : Fin (T + 1)) :
    G.trajectory x₀ (jointAction fine (simultaneous fullHistory) (r.lift p) q) s =
      G.trajectory x₀ (jointAction coarse (simultaneous fullHistory) p q) s :=
  congrFun (r.trajectory_lift G x₀ _ p q) s

variable [AddCommMonoid C] (J : AdversaryObservation X U W V)

example (q : Policy V W) :
    G.totalCost x₀ (jointAction fine J (r.lift p) q) =
      G.totalCost x₀ (jointAction coarse J p q) :=
  r.totalCost_lift G x₀ J p q

-- Compare all four information structures with one fixed adversary.
example [LE C] (sensor : (t : Fin T) → X → Y t) {c : C}
    (h : G.CanGuarantee x₀ openLoop J c) : G.CanGuarantee x₀ fullHistory J c := by
  have ho := (refinesOpenLoop (outputFeedback sensor)).canGuarantee h
  have hs := (stateRefinesOutput sensor).canGuarantee ho
  exact (historyRefines stateFeedback).canGuarantee hs

example [LE C] (sensor : (t : Fin T) → X → Y t) {c : C}
    (h : G.CanGuarantee x₀ (outputFeedback sensor) J c) :
    G.CanGuarantee x₀ fullHistory J c :=
  ((historyRefines stateFeedback).trans (stateRefinesOutput sensor)).canGuarantee h

end Observations

section PolicyValues

open DynamicGame

variable {T : ℕ} {X U W : Type u} {C : Type*} [AddCommMonoid C]
  [Finite X] [Finite U] [Finite W] [Nonempty U] [Nonempty W]
  (G : DynamicGame T X (U × W) C) (x₀ : X)

example [LinearOrder C] :
    G.CanGuarantee x₀ stateFeedback (controllerFirst stateFeedback)
      (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue :=
  (G.upperValue_le_iff_canGuarantee x₀ _ _).mp le_rfl

-- Finiteness of history-dependent policies follows from the underlying spaces.
example [Lattice C] :
    (G.policyGame x₀ fullHistory (simultaneous stateFeedback)).upperValue ≤
      (G.policyGame x₀ stateFeedback (simultaneous stateFeedback)).upperValue :=
  (historyRefines stateFeedback).upperValue_le G x₀ (simultaneous stateFeedback)

end PolicyValues

section FeedbackVerification

open DynamicGame

variable {T : ℕ} {X U W : Type u} {C : Type*}
  (G : DynamicGame T X (U × W) C) (V : Fin (T + 1) → X → C)
  (p : Fin T → X → U)

-- For controller-first play the disturbance may use the observed row.
example [Add C] [Preorder C] [AddLeftMono C] (q : Fin T → X × U → W)
    (hT : V (Fin.last T) = G.terminalCost)
    (hp : ∀ t x w, (G.continuationGame t x (V t.succ)).cost (p t x) w ≤ V t.castSucc x)
    (hq : ∀ (t : Fin T) x u,
      V t.castSucc x ≤ (G.continuationGame t x (V t.succ)).cost u (q t (x, u)))
    (s : Fin (T + 1)) (h : History X (U × W) s)
    (p' : (t : Fin T) → History X (U × W) t → U)
    (q' : (t : Fin T) → History X (U × W) t × U → W) :
    G.costToGo (jointAction stateFeedback (controllerFirst fullHistory) p q') s h ≤
      G.costToGo (jointAction fullHistory (controllerFirst stateFeedback) p' q) s h :=
  (G.costToGo_le_of_control p (V := V) (fun x => (congrFun hT x).ge) hp
    (controllerFirst fullHistory) q' s h).trans
      (G.le_costToGo_of_response q (V := V) (fun x => (congrFun hT x).le) hq fullHistory p' s h)

-- Simultaneous saddles need no finite action spaces or bounds on costs.
example {X : Type} (G : DynamicGame T X (ℝ × ℝ) ℝ) (V : Fin (T + 1) → X → ℝ)
    (p q : Fin T → X → ℝ) (hT : V (Fin.last T) = G.terminalCost)
    (hs : ∀ t x, (G.continuationGame t x (V t.succ)).IsSaddlePoint (p t x) (q t x))
    (hv : ∀ t x, (G.continuationGame t x (V t.succ)).cost (p t x) (q t x) = V t.castSucc x)
    (x₀ : X) :
    let H := G.policyGame x₀ stateFeedback (simultaneous stateFeedback)
    H.IsSaddlePoint p q ∧ H.cost p q = V 0 x₀ := by
  refine ⟨G.isSaddlePoint_of_stageSaddle hT hs hv x₀, ?_⟩
  have bounds := G.costToGo_bounds_of_stageSaddle hT hs hv
    (fun t h => p t h.state) (fun t h => q t h.state) 0 ⟨Fin.elim0, x₀⟩
  rw [costToGo_zero, costToGo_zero] at bounds
  exact le_antisymm bounds.1 bounds.2

end FeedbackVerification

section MinimaxFeedback

open DynamicGame

variable {T : ℕ} {X U W : Type u} {C : Type*} [Finite U] [Nonempty U] [Finite W] [Nonempty W]
  (G : DynamicGame T X (U × W) C) (x₀ : X)

example [Add C] [Lattice C] (G : DynamicGame 1 X (U × W) C) :
    G.minimaxValue 0 x₀ = (G.continuationGame 0 x₀ (G.minimaxValue (Fin.last 1))).upperValue := by
  rw [minimaxValue_last, minimaxValue_one]

-- At every step the proposed value lies below any bound on a fixed row.
example [Add C] [LinearOrder C] (t : Fin T) (u : U) {c : C}
    (h : ∀ w, G.stageCost t x₀ (u, w) + G.minimaxValue t.succ (G.transition t x₀ (u, w)) ≤ c) :
    G.minimaxValue t.castSucc x₀ ≤ c := by
  rw [minimaxValue_castSucc, ZeroSumGame.upperValue_le_iff]
  exact ⟨u, h⟩

-- The two constructed policies attain the value from every history.
example [Add C] [LinearOrder C] [AddLeftMono C] (s : Fin (T + 1)) (h : History X (U × W) s) :
    G.costToGo (jointAction stateFeedback (controllerFirst stateFeedback)
      G.minimaxControl G.worstResponse) s h = G.minimaxValue s h.state :=
  le_antisymm (G.costToGo_minimaxControl_le (controllerFirst stateFeedback) G.worstResponse s h)
    (G.minimaxValue_le_costToGo_worstResponse stateFeedback G.minimaxControl s h)

-- Finite states let us compare with the normal form from 3A.
example [Finite X] [AddCommMonoid C] [LinearOrder C] [AddLeftMono C] :
    (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue =
      G.minimaxValue 0 x₀ := by
  have bounds (c : C) :
      (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue ≤ c ↔
        G.minimaxValue 0 x₀ ≤ c :=
    (G.upperValue_le_iff_canGuarantee x₀ _ _).trans (G.canGuarantee_iff_minimaxValue_le x₀)
  exact le_antisymm ((bounds _).mpr le_rfl) ((bounds _).mp le_rfl)

end MinimaxFeedback

section FeedbackNash

open DynamicGame

variable {T : ℕ} {N X C : Type*} {A : N → Type*} [DecidableEq N]
  (G : DynamicGame T X (∀ i, A i) (N → C))
  (p : Fin T → X → ∀ i, A i) (V : Fin (T + 1) → X → N → C)

-- A deviation can use more information than the proposed state rules.
example (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i)
    (t : Fin T) (h : History X (∀ j, A j) t) :
    profileRule fullHistory (Function.update
      (fun j (u : Fin T) (k : History X (∀ j, A j) u) => p u k.state j) i d) t h =
      Function.update (p t h.state) i (d t h) := by
  rw [profileRule_update]
  rfl

-- At time zero the verified vector is the sum along the forward trajectory.
example [AddCommMonoid C] (hT : V (Fin.last T) = G.terminalCost)
    (hv : ∀ t x, G.stageCost t x (p t x) + V t.succ (G.transition t x (p t x)) = V t.castSucc x)
    (x₀ : X) :
    G.totalCost x₀ (fun t h => p t h.state) = V 0 x₀ := by
  rw [← costToGo_zero]
  exact G.costToGo_eq_of_feedback hT hv 0 ⟨Fin.elim0, x₀⟩

variable [Add C] [Preorder C] [AddLeftMono C]

-- With no moves, every rule is Nash regardless of the terminal cost.
example (G : DynamicGame 0 X (∀ i, A i) (N → C)) (p : Fin 0 → X → ∀ i, A i) :
    G.IsFeedbackNash p :=
  G.isFeedbackNash_of_stageNash (V := fun _ => G.terminalCost) rfl
    (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)

variable (hT : V (Fin.last T) = G.terminalCost)
  (hv : ∀ t x, G.stageCost t x (p t x) + V t.succ (G.transition t x (p t x)) = V t.castSucc x)

include hT hv

-- Compare actual costs, with no total order or finite action spaces.
example (hs : ∀ t x, (G.stageGame t x (V t.succ)).IsNashEquilibrium (p t x))
    (s : Fin (T + 1)) (h : History X (∀ j, A j) s)
    (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i) :
    G.costToGo (fun t k => p t k.state) s h i ≤
      G.costToGo (fun t k => Function.update (p t k.state) i (d t k)) s h i := by
  rw [G.costToGo_eq_of_feedback hT hv]
  exact G.le_costToGo_of_stageNash hT hs hv i d s h

-- Stage inequalities in cost order suffice for the strategic game of all history policies.
example (hs : ∀ (t : Fin T) x i (a : A i),
      let b := Function.update (p t x) i a
      V t.castSucc x i ≤ G.stageCost t x b i + V t.succ (G.transition t x b) i)
    (s : Fin (T + 1)) (h : History X (∀ i, A i) s) :
    (G.subgame fullHistory s h).IsNashEquilibrium (fun i t k => p t k.state i) := by
  refine G.isFeedbackNash_of_stageNash (p := p) hT ?_ hv s h
  intro t x i a
  have hi := hs t x i a
  rw [← hv t x] at hi
  exact hi

end FeedbackNash

section Safety

open DynamicGame

variable {T k : ℕ} {X U W C : Type*} (f : X → U → W → X) (S D : Set X) (x : X)

-- One control works for every disturbance, even on infinite action spaces.
example : x ∈ safetySet f S 1 ↔ x ∈ S ∧ ∃ u, ∀ w, f x u w ∈ S := by
  rw [safetySet_succ, safetySet_zero]
  rfl

-- A control that buys a longer safe continuation also buys a shorter one.
example {m n : ℕ} (hmn : m ≤ n) :
    controlledPre f (safetySet f S n) ⊆ controlledPre f (safetySet f S m) :=
  controlledPre_mono f (safetySet_antitone f S hmn)

-- For a finite state type the cardinality of the whole space is also a valid bound.
example [Finite X] :
    IsGreatest {K | K ⊆ S ∧ IsControlledInvariant f K} (safetySet f S (Nat.card X)) := by
  obtain ⟨n, hn, h⟩ := safetySet_stabilizes f S S.toFinite
  rw [h _ (hn.trans (Set.ncard_le_card S)), ← h _ hn]
  exact isGreatest_safetySet f S S.toFinite

-- Overlapping regions and unused messages are allowed.
example (hk : 0 < k) (u : Fin k → U) (hc : S ⊆ ⋃ j, safeRegion f S (u j)) :
    S ⊆ safetySet f S T :=
  ((canMaintainWith_iff_cover f S k hk).mpr ⟨u, hc⟩).isControlledInvariant.subset_safetySet
    Set.Subset.rfl T

variable [Nonempty U] [Nonempty W]

-- With no moves, both the safety constraint and the target must hold now.
example (G : DynamicGame 0 X (U × W) C) :
    G.CanReachSafely x S (fun _ => D) ↔ x ∈ S ∩ D :=
  G.canReachSafely_iff_of_recursion x (V := fun _ => S ∩ D) rfl (fun t => Fin.elim0 t)

-- A goal already reached needs no safe exit.
example (G : DynamicGame 1 X (U × W) C)
    (hf : ∀ t y u w, G.transition t y (u, w) = f y u w) (hD : D ⊆ S) :
    G.CanReachSafely x S (fun _ => D) ↔ x ∈ D ∨ (x ∈ S ∧ ∃ u, ∀ w, f x u w ∈ D) := by
  rw [← G.mem_reachSet_iff x hf hD, reachSet_succ, reachSet_zero]
  rfl

variable (G : DynamicGame T X (U × W) C)
  (hf : ∀ t y u w, G.transition t y (u, w) = f y u w)

include hf

-- The same target can be reached with a later deadline.
example {n : ℕ} (hD : D ⊆ S) (hn : n ≤ T) (hx : x ∈ reachSet f S D n) :
    G.CanReachSafely x S (fun _ => D) :=
  (G.mem_reachSet_iff x hf hD).mp (reachSet_monotone f S D hn hx)

-- A memoryless code guarantees safety through the terminal time against a
-- response that can inspect the complete history and the current control.
example (hc : CanMaintainWith f S k) (hx : x ∈ S) :
    ∃ p : Fin T → X → U, ∀ q : (t : Fin T) → History X (U × W) t × U → W,
      (G.trajectory x (jointAction stateFeedback (controllerFirst fullHistory) p q)
        (Fin.last T)).state ∈ S := by
  have hw := hc.isControlledInvariant.subset_safetySet Set.Subset.rfl T hx
  obtain ⟨p, hp⟩ := (G.mem_safetySet_iff x hf).mp hw
  exact ⟨p, fun q => hp q (Fin.last T)⟩

-- Use the very same code at every time, independently of what the disturbance observes.
example {Y : Fin T → Type*} (hc : CanMaintainWith f S k) (hx : x ∈ S)
    (J : AdversaryObservation X U W Y) :
    ∃ (encode : X → Fin k) (decode : Fin k → U), ∀ (q : Policy Y W) (s : Fin (T + 1)),
      (G.trajectory x (jointAction (outputFeedback (fun _ => encode)) J
        (fun _ => decode) q) s).state ∈ S := by
  obtain ⟨encode, decode, h⟩ := hc
  refine ⟨encode, decode, G.trajectory_mem_of_invariant_code encode decode ?_ hx J⟩
  intro t y hy w
  rw [hf]
  exact h y hy w

end Safety

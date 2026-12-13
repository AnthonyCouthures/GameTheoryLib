import Lean4Games.Core.Stackelberg
import Lean4Games.Core.VariationalInequality
import Lean4Games.Dynamics.Improvement
import Lean4Games.MathlibExtras.FirstOrder
import Lean4Games.MathlibExtras.PiL2

open Lean4Games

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
    (hm : 0 < m) (hα : 0 < α) :
    ∃! x : K, Function.IsFixedPt (projectedStep hne hc hv F α) x := by
  simp_rw [← solvesVI_iff_isFixedPt hne hc hv hα]
  exact existsUnique_solvesVI hne hc hv h hlip hm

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
  congrFun (G.isNashEquilibrium_eq_of_strictlyMonotone hr hconc hd hs hσ hτ) i

example {m : ℝ} {L : ℝ≥0} (hm : 0 < m)
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsClosed (G.actions i))
    (hmono : StronglyMonotoneOn G.feasible (G.weightedGradient r) m)
    (hlip : LipschitzWith L (G.weightedGradient r)) :
    ∃! σ, ¬ ∃ τ, G.toStrategicGame.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    G.existsUnique_isNashEquilibrium hr hconc hd hne hc hmono hlip.lipschitzOnWith hm

end ContinuousGames

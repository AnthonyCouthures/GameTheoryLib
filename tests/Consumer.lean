import GameTheoryLib

open GameTheoryLib

-- Dominance solvability implies a unique profile with no strictly profitable unilateral move.
example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Finite (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [StrategicGame.isNashEquilibrium_iff_no_improvement] using
    StrategicGame.existsUnique_isNashEquilibrium_of_dominanceSolvable h

-- Cost-form zero-sum saddle points coincide with two-player Nash equilibria.
example {U W : Type u} {C : Type v} [AddGroup C] [Preorder C] [AddLeftMono C] [AddRightMono C]
    (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔
      G.toStrategicGame.IsNashEquilibrium (G.toTwoPlayerGame.profile u w) :=
  G.isSaddlePoint_iff_isNashEquilibrium u w

-- Every finite nonempty real zero-sum game has equal mixed maximin and minimax values.
example {U : Type u} {W : Type v} [Finite U] [Nonempty U] [Finite W] [Nonempty W]
    (G : ZeroSumGame U W ℝ) :
    (⨆ q, ⨅ p, G.expectedCost p q) = ⨅ p, ⨆ q, G.expectedCost p q :=
  G.mixed_minimax

-- Finite-horizon minimax dynamic programming characterizes achievable worst-case cost bounds.
example {T : ℕ} {X U W C : Type*} [Finite U] [Nonempty U] [Finite W] [Nonempty W]
    [AddCommMonoid C] [LinearOrder C] [AddLeftMono C]
    (G : DynamicGame T X (U × W) C) (x₀ : X) {c : C} :
    G.CanGuarantee x₀ DynamicGame.stateFeedback
      (DynamicGame.controllerFirst DynamicGame.stateFeedback) c ↔
      G.minimaxValue 0 x₀ ≤ c :=
  G.canGuarantee_iff_minimaxValue_le x₀

module

public import GameTheoryLib.MathlibExtras.TrajectoryMeasure
public import GameTheoryLib.NormalForm.MixedStrategy

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Repeated games with vector payoffs

Two players repeatedly choose actions at the same time and observe both choices. Each stage
yields a vector. The first player wants the average vector to come close to a target set,
whatever the second player does.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras MeasureTheory

/-- A two-player game whose payoffs are vectors. The vectors are not ordered: the aim of a player
is a target set, not a large payoff.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 14.1. -/
structure VectorGame (U W E : Type*) where
  /-- The vector that a pair of actions yields. -/
  payoff : U → W → E

namespace VectorGame

variable {U W A E : Type*}

/-- A behavioral strategy with action type `A`, usually `U` or `W`. The mixture at date `n` can
depend on both players' earlier actions. -/
abbrev Strategy (U W A : Type*) := (n : ℕ) → (Fin n → U × W) → MixedStrategy A

/-- The two actions at date `n` are drawn independently, given the earlier actions. -/
noncomputable def playDist (σ : Strategy U W U) (τ : Strategy U W W) (n : ℕ)
    (h : Fin n → U × W) : StdSimplex ℝ (U × W) :=
  (σ n h).iConvexComb fun u => (τ n h).map (Prod.mk u)

/-- Averages over a pair of actions can be taken one player at a time. -/
theorem playDist_average (σ : Strategy U W U) (τ : Strategy U W W) (n : ℕ)
    (h : Fin n → U × W) (f : U × W → ℝ) :
    (playDist σ τ n h).iConvexComb f =
      (σ n h).iConvexComb fun u => (τ n h).iConvexComb fun w => f (u, w) := by
  simp only [playDist, ← iConvexComb_assoc, iConvexComb_map]

/-- The law of the infinite sequence of action pairs. -/
noncomputable def pathLaw [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    (σ : Strategy U W U) (τ : Strategy U W W) : Measure (ℕ → U × W) :=
  Trajectory.law (playDist σ τ)

instance [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass W]
    (σ : Strategy U W U) (τ : Strategy U W W) : IsProbabilityMeasure (pathLaw σ τ) := by
  unfold pathLaw
  infer_instance

variable [AddCommGroup E] [Module ℝ E] (G : VectorGame U W E)

/-- The average vector over the first `n` stages. It is zero for `n = 0`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (14.17). -/
noncomputable def average {n : ℕ} (h : Fin n → U × W) : E :=
  (n : ℝ)⁻¹ • ∑ i, G.payoff (h i).1 (h i).2

/-- The sum of the vectors is `n` times their average. -/
theorem smul_average {n : ℕ} (h : Fin n → U × W) :
    (n : ℝ) • G.average h = ∑ i, G.payoff (h i).1 (h i).2 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · rw [average, smul_inv_smul₀ (Nat.cast_ne_zero.mpr hn.ne')]

/-- One more stage adds its vector to the sum. -/
theorem smul_average_past_succ (n : ℕ) (x : ℕ → U × W) :
    ((n + 1 : ℕ) : ℝ) • G.average (Trajectory.past (n + 1) x) =
      (n : ℝ) • G.average (Trajectory.past n x) + G.payoff (x n).1 (x n).2 := by
  rw [smul_average, smul_average, Fin.sum_univ_castSucc]
  rfl

attribute [local instance] ConvexSpace.ofModule in
/-- The expected vector when the players draw their actions independently. -/
noncomputable def expectedPayoff (p : MixedStrategy U) (q : MixedStrategy W) : E :=
  p.iConvexComb fun u => q.iConvexComb (G.payoff u)

/-- The expected vector as a finite sum. -/
theorem expectedPayoff_eq_sum [Fintype U] [Fintype W] (p : MixedStrategy U)
    (q : MixedStrategy W) :
    G.expectedPayoff p q = ∑ u, p.weights u • ∑ w, q.weights w • G.payoff u w := by
  simp [expectedPayoff, Finsupp.sum_fintype]

/-- A linear form of the expected vector is the expected value of the linear form. -/
theorem map_expectedPayoff (f : E →ₗ[ℝ] ℝ) (p : MixedStrategy U) (q : MixedStrategy W) :
    f (G.expectedPayoff p q) =
      p.iConvexComb fun u => q.iConvexComb fun w => f (G.payoff u w) := by
  simp only [expectedPayoff, iConvexComb_eq_sum, Finsupp.sum, map_sum, map_smul]

end VectorGame

end

end GameTheoryLib

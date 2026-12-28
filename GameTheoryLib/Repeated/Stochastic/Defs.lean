module

public import GameTheoryLib.NormalForm.ZeroSum.MixedStrategy
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Discounted zero-sum stochastic games

The row player minimizes cost and the column player maximizes it. Both observe
the initial state and each completed step, including both actions. A mixed
action is sampled afresh at each step. The discounted sum is unnormalized.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity

/-- A stage cost, a conditional distribution of the next state and a discount
factor in `[0, 1)`. Finiteness is imposed by the results that need it.

Reference: Solan, *A Course in Stochastic Game Theory* (2022), ch. 5. -/
structure ZeroSumStochasticGame (S U W : Type*) where
  /-- Immediate cost to the minimizing player. -/
  cost : S → U → W → ℝ
  /-- State distribution given the current state and both actions. -/
  transition : S → U → W → StdSimplex ℝ S
  /-- Weight applied to each successive continuation. -/
  discount : ℝ
  /-- The discount preserves the direction of cost comparisons. -/
  discount_nonneg : 0 ≤ discount
  /-- The discount is strictly less than one. -/
  discount_lt_one : discount < 1

namespace ZeroSumStochasticGame

variable {S U W A : Type*}

/-- One observation, recorded after the simultaneous moves and the transition. -/
structure Step (S U W : Type*) where
  /-- Action of the minimizing player. -/
  row : U
  /-- Action of the maximizing player. -/
  col : W
  /-- State reached after the two actions. -/
  next : S

/-- Two recorded steps are equal if both actions and the realized next state agree. -/
@[ext (iff := false)]
theorem Step.ext {z₁ z₂ : Step S U W}
    (hrow : z₁.row = z₂.row) (hcol : z₁.col = z₂.col) (hnext : z₁.next = z₂.next) :
    z₁ = z₂ := by
  cases z₁; cases z₂; cases hrow; cases hcol; cases hnext; rfl

instance [Finite S] [Finite U] [Finite W] : Finite (Step S U W) :=
  Finite.of_injective (fun z => (z.row, z.col, z.next))
    (by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; simpa using h)

/-- Initial state and all completed steps before stage `n`. -/
abbrev History (S U W : Type*) (n : ℕ) := S × (Fin n → Step S U W)

/-- The last state in a history, including the initial state at time zero. -/
def current : {n : ℕ} → History S U W n → S
  | 0, h => h.1
  | n + 1, h => (h.2 (Fin.last n)).next

/-- A behavioral strategy with action type `A`, usually `U` or `W`. -/
abbrev Strategy (S U W A : Type*) := (n : ℕ) → History S U W n → MixedStrategy A

/-- Play a fixed mixture at each state independently of time and earlier observations. -/
def stationary (p : S → MixedStrategy A) : Strategy S U W A :=
  fun _ h => p (current h)

variable (G : ZeroSumStochasticGame S U W)

/-- Draw the two actions independently and then draw the next state conditionally. -/
noncomputable def stepDist (s : S) (p : MixedStrategy U) (q : MixedStrategy W) :
    StdSimplex ℝ (Step S U W) :=
  p.iConvexComb fun u => q.iConvexComb fun w => (G.transition s u w).map (Step.mk u w)

/-- Test functions of one step can be averaged in sampling order. -/
theorem stepDist_average (s : S) (p : MixedStrategy U) (q : MixedStrategy W)
    (f : Step S U W → ℝ) :
    (G.stepDist s p q).iConvexComb f =
      p.iConvexComb fun u => q.iConvexComb fun w =>
        (G.transition s u w).iConvexComb fun y => f ⟨u, w, y⟩ := by
  simp only [stepDist, ← iConvexComb_assoc, iConvexComb_map]

/-- Matrix game of immediate cost plus discounted expected continuation.

Reference: Solan, *A Course in Stochastic Game Theory* (2022), ch. 5. -/
noncomputable def auxiliary (v : S → ℝ) (s : S) : ZeroSumGame U W ℝ where
  cost u w := G.cost s u w + G.discount * (G.transition s u w).iConvexComb v

/-- Expected cost of a step including the discounted terminal continuation. -/
theorem stepDist_auxiliary (v : S → ℝ) (s : S) (p : MixedStrategy U) (q : MixedStrategy W) :
    (G.stepDist s p q).iConvexComb (fun z => G.cost s z.row z.col + G.discount * v z.next) =
      (G.auxiliary v s).expectedCost p q := by
  rw [stepDist_average, ZeroSumGame.expectedCost]
  refine iConvexComb_congr fun u _ => iConvexComb_congr fun w _ => ?_
  have h := iConvexComb_const (G.transition s u w) (G.cost s u w)
  simp only [auxiliary, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum] at h ⊢
  rw [h]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => mul_left_comm ..)

end ZeroSumStochasticGame

end

end GameTheoryLib

module

public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# External regret and empirical play

The learner minimizes loss. Streams start at time zero, and horizon `T`
includes exactly the rounds strictly before `T`. Only the empirical
distribution requires a positive horizon.
-/

namespace GameTheoryLib.NoRegret

@[expose] public section

open Convexity Finset

variable {A : Type*} {T : ℕ}

/-- Cumulative expected loss minus the loss of the best fixed action in hindsight.
On finite action sets the infimum is attained. Regret can be negative.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §4.4. -/
noncomputable def externalRegret (p : ℕ → MixedStrategy A) (loss : ℕ → A → ℝ) (T : ℕ) : ℝ :=
  (∑ t ∈ range T, (p t).iConvexComb (loss t)) - ⨅ a, ∑ t ∈ range T, loss t a

/-- Bounding external regret is equivalent to competing with each fixed action. -/
theorem externalRegret_le_iff [Finite A] (p : ℕ → MixedStrategy A) (loss : ℕ → A → ℝ)
    {r : ℝ} :
    externalRegret p loss T ≤ r ↔
      ∀ a, (∑ t ∈ range T, (p t).iConvexComb (loss t)) - (∑ t ∈ range T, loss t a) ≤ r := by
  have := (p 0).nonempty
  unfold externalRegret
  rw [sub_le_comm]
  constructor
  · intro h a
    exact sub_le_comm.mp (h.trans (ciInf_le (Set.finite_range _).bddBelow a))
  · exact fun h => le_ciInf fun a => sub_le_comm.mp (h a)

/-- The empirical law draws a round uniformly, then samples that round's law.
This works for joint distributions and for individual mixed strategies. -/
noncomputable def empirical (hT : 0 < T) (p : ℕ → MixedStrategy A) : MixedStrategy A :=
  haveI : NeZero T := ⟨hT.ne'⟩
  (StdSimplex.barycenter (K := ℝ) (M := Fin T)).iConvexComb fun t => p t

/-- Integrating under the empirical law averages the round-by-round expectations. -/
theorem iConvexComb_empirical (hT : 0 < T) (p : ℕ → MixedStrategy A) (f : A → ℝ) :
    (empirical hT p).iConvexComb f =
      (∑ t ∈ range T, (p t).iConvexComb f) / T := by
  have : NeZero T := ⟨hT.ne'⟩
  rw [empirical, ← iConvexComb_assoc, iConvexComb_eq_sum,
    Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul, StdSimplex.weights_barycenter_apply, Fintype.card_fin]
  rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, div_eq_inv_mul]

end

end GameTheoryLib.NoRegret

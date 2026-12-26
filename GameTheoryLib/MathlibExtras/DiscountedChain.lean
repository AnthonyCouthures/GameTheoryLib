module

public import GameTheoryLib.MathlibExtras.DiscountedSum
public import GameTheoryLib.MathlibExtras.TrajectoryMeasure

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Discounted sums as expectations over paths

A path lists the states after the first one, which is a separate parameter.
Averaging `n` times with the transition law is the expectation of the state at
date `n`. Hence the discounted sum of the averages is the expectation of the
discounted sum along the random path.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity MeasureTheory

variable {S : Type*} (P : S → StdSimplex ℝ S)

/-- State at date `n` on the path `x` that starts at `s`. -/
@[expose] def chainState (s : S) : ℕ → (ℕ → S) → S
  | 0, _ => s
  | n + 1, x => x n

private theorem cons_past_last (s : S) (n : ℕ) (x : ℕ → S) :
    Fin.cons (α := fun _ => S) s (Trajectory.past n x) (Fin.last n) = chainState s n x := by
  cases n <;> rfl

variable [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]

/-- Law of the successive states of the Markov chain `P` after the first state `s`. -/
@[expose] noncomputable def chainLaw (s : S) : Measure (ℕ → S) :=
  Trajectory.law fun n (h : Fin n → S) => P (Fin.cons (α := fun _ => S) s h (Fin.last n))

instance (s : S) : IsProbabilityMeasure (chainLaw P s) := by
  unfold chainLaw
  infer_instance

private theorem integrable_chainState (s : S) (n : ℕ) (f : S → ℝ) {μ : Measure (ℕ → S)}
    [IsFiniteMeasure μ] : Integrable (fun x => f (chainState s n x)) μ := by
  simp_rw [← cons_past_last]
  exact Trajectory.integrable_past n fun h => f (Fin.cons (α := fun _ => S) s h (Fin.last n))

/-- The expectation of `f` at date `n` is the average of `f` after `n` steps. -/
theorem integral_chainState (s : S) (n : ℕ) (f : S → ℝ) :
    ∫ x, f (chainState s n x) ∂chainLaw P s = (nextMean P)^[n] f s := by
  induction n generalizing f with
  | zero => simp [chainState]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    refine (Trajectory.integral_step _ n fun _ y => f y).trans ?_
    simp_rw [cons_past_last]
    rfl

/-- A discounted sum of averages is the expected discounted sum along the path. -/
theorem integral_tsum_chainState {β : ℝ} (hβ : |β| < 1) (f : S → ℝ) (s : S) :
    ∫ x, ∑' n : ℕ, β ^ n * f (chainState s n x) ∂chainLaw P s = discountedSum P β f s := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun s => |f s|).bddAbove
  have hb (n : ℕ) (x : ℕ → S) : ‖β ^ n * f (chainState s n x)‖ ≤ C * |β| ^ n := by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC ⟨_, rfl⟩) (by positivity)
  have hi (n : ℕ) : Integrable (fun x => β ^ n * f (chainState s n x)) (chainLaw P s) :=
    (integrable_chainState s n f).const_mul _
  have hs : Summable fun n : ℕ => ∫ x, ‖β ^ n * f (chainState s n x)‖ ∂chainLaw P s := by
    refine .of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (abs_nonneg β) hβ).mul_left C)
    refine (integral_mono (hi n).norm (integrable_const _) (hb n)).trans_eq ?_
    simp
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [integral_const_mul, integral_chainState]
  rfl

end

end GameTheoryLib.MathlibExtras

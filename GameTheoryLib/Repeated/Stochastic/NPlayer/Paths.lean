module

public import GameTheoryLib.MathlibExtras.TrajectoryMeasure
public import GameTheoryLib.Repeated.Stochastic.NPlayer.Value

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Discounted payoffs over infinite paths

A path records the joint action and the next state at each date. The first
state is a separate parameter. A strategy may depend on the first state and
on all past actions and states. After each history the players draw their
actions independently. Under stationary policies, the expected discounted sum
of payoffs over paths is the value.
-/

namespace GameTheoryLib.StochasticGame

public section

open Convexity MathlibExtras MeasureTheory

variable {N S : Type*} {A : N → Type*}

/-- One observation, recorded after the simultaneous moves and the transition. -/
structure Step (S : Type*) (A : N → Type*) where
  /-- Actions of all players. -/
  action : ∀ i, A i
  /-- State reached after these actions. -/
  next : S

instance [Finite N] [Finite S] [∀ i, Finite (A i)] : Finite (Step S A) :=
  Finite.of_injective (fun z => (z.action, z.next))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h)

instance : MeasurableSpace (Step S A) := ⊤

instance : MeasurableSingletonClass (Step S A) := ⟨fun _ => trivial⟩

/-- First state and all completed steps before date `n`. -/
abbrev History (S : Type*) (A : N → Type*) (n : ℕ) := S × (Fin n → Step S A)

/-- The last state in a history, which is the first state at date zero. -/
@[expose] def current : {n : ℕ} → History S A n → S
  | 0, h => h.1
  | n + 1, h => (h.2 (Fin.last n)).next

/-- Player `i`'s mixed action after each history of joint actions and states. -/
abbrev Strategy (S : Type*) (A : N → Type*) (i : N) :=
  (n : ℕ) → History S A n → MixedStrategy (A i)

/-- Play a fixed mixed action in each state, whatever the date and the past. -/
@[expose] def stationary {i : N} (p : S → MixedStrategy (A i)) : Strategy S A i :=
  fun _ h => p (current h)

/-- State just before the actions at date `n` on the path `x` that starts at `s`. -/
@[expose] def state (s : S) (n : ℕ) (x : ℕ → Step S A) : S := current (s, Trajectory.past n x)

variable (G : StochasticGame N S A)

/-- Player `i`'s undiscounted payoff at date `n` along a path. -/
@[expose] def stage (s : S) (i : N) (n : ℕ) (x : ℕ → Step S A) : ℝ :=
  G.payoff (state s n x) (x n).action i

variable [Fintype N] [DecidableEq N]

/-- Draw the actions independently and then draw the next state conditionally. -/
@[expose] noncomputable def stepDist (s : S) (p : ∀ i, MixedStrategy (A i)) :
    StdSimplex ℝ (Step S A) :=
  (independentProduct p).iConvexComb fun a => (G.transition s a).map (Step.mk a)

/-- Test functions of one step can be averaged in sampling order. -/
theorem stepDist_average (s : S) (p : ∀ i, MixedStrategy (A i)) (f : Step S A → ℝ) :
    (G.stepDist s p).iConvexComb f =
      (independentProduct p).iConvexComb fun a =>
        (G.transition s a).iConvexComb fun y => f ⟨a, y⟩ := by
  simp only [stepDist, ← iConvexComb_assoc, iConvexComb_map]

variable [Finite S] [∀ i, Finite (A i)]

/-- Probability law of the whole play from `s` when each player follows their strategy. -/
@[expose] noncomputable def pathMeasure (s : S) (σ : ∀ i, Strategy S A i) :
    Measure (ℕ → Step S A) :=
  Trajectory.law fun n h => G.stepDist (current (s, h)) fun j => σ j n (s, h)

instance (s : S) (σ : ∀ i, Strategy S A i) : IsProbabilityMeasure (G.pathMeasure s σ) := by
  unfold pathMeasure
  infer_instance

/-- Expectation of player `i`'s discounted sum of payoffs over the infinite path from `s`.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), §2, equation (1). -/
@[expose] noncomputable def discountedPayoff (s : S) (σ : ∀ i, Strategy S A i) (i : N) : ℝ :=
  ∫ x, ∑' n : ℕ, G.discount ^ n * G.stage s i n x ∂G.pathMeasure s σ

variable (π : Policy S A) (s : S)

/-- Under stationary policies the state moves as the chain with law `nextState`. -/
private theorem integral_state (n : ℕ) (f : S → ℝ) :
    ∫ x, f (state s n x) ∂G.pathMeasure s (fun j => stationary (π j)) =
      (nextMean (G.nextState π))^[n] f s := by
  induction n generalizing f with
  | zero => simp [state, current]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    refine (Trajectory.integral_step _ n fun _ (z : Step S A) => f z.next).trans ?_
    simp_rw [stepDist_average, iConvexComb_assoc]
    rfl

private theorem integral_stage (i : N) (n : ℕ) :
    ∫ x, G.stage s i n x ∂G.pathMeasure s (fun j => stationary (π j)) =
      (nextMean (G.nextState π))^[n]
        (fun y => (G.stateGame y).expectedPayoff (fun j => π j y) i) s := by
  rw [← integral_state]
  refine (Trajectory.integral_step _ n fun h z =>
    G.payoff (current (s, h)) z.action i).trans ?_
  simp_rw [stepDist_average, iConvexComb_const, iConvexComb_independentProduct]
  rfl

/-- Under stationary policies, the expectation over paths is the value.

The source takes the left side as the definition of the value and uses the
one-step equations without proof. -/
theorem discountedPayoff_stationary (i : N) :
    G.discountedPayoff s (fun j => stationary (π j)) i = G.value π s i := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun z : S × ∀ j, A j => |G.payoff z.1 z.2 i|).bddAbove
  let μ := G.pathMeasure s fun j => stationary (π j)
  have hb (n : ℕ) (x : ℕ → Step S A) :
      ‖G.discount ^ n * G.stage s i n x‖ ≤ C * G.discount ^ n := by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg G.discount_nonneg n), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC ⟨(state s n x, (x n).action), rfl⟩)
      (pow_nonneg G.discount_nonneg n)
  have hi (n : ℕ) : Integrable (fun x => G.discount ^ n * G.stage s i n x) μ :=
    (Trajectory.integrable_past (n + 1) fun h : Fin (n + 1) → Step S A =>
      G.payoff (current (s, Fin.init h)) (h (Fin.last n)).action i).const_mul _
  have hs : Summable fun n : ℕ => ∫ x, ‖G.discount ^ n * G.stage s i n x‖ ∂μ := by
    refine .of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_left C)
    refine (integral_mono (hi n).norm (integrable_const _) (hb n)).trans_eq ?_
    simp
  rw [discountedPayoff, ← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [μ, integral_const_mul, integral_stage]
  rfl

end

end GameTheoryLib.StochasticGame

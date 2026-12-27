module

public import GameTheoryLib.Repeated.Approachability.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Private lotteries over strategies

A player can draw one of several strategies at the start and then follow it. The lottery is private,
but the opponent observes the actions, which depend on the result. One strategy with an independent
draw before every choice gives the same law of the actions. This is Kuhn's theorem for repeated
games and lotteries with finitely many results.
-/

namespace GameTheoryLib.VectorGame

public section

open Convexity MathlibExtras MeasureTheory

variable {U W A : Type*}

/-- The probability that a strategy chooses its player's actions in a history, if the opponent
chooses theirs. The function `a` selects the player's own action. -/
private noncomputable def actionProb (τ : Strategy U W A) (a : U × W → A) :
    (n : ℕ) → (Fin n → U × W) → ℝ
  | 0, _ => 1
  | n + 1, h => actionProb τ a n (Fin.init h) * (τ n (Fin.init h)).weights (a (h (Fin.last n)))

private theorem actionProb_nonneg (τ : Strategy U W A) (a : U × W → A) (n : ℕ)
    (h : Fin n → U × W) : 0 ≤ actionProb τ a n h := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg (ih _) ((τ n _).weights_nonneg _)

variable [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
  [MeasurableSingletonClass U] [MeasurableSingletonClass W]

/-- The probability of a history is the product of the probabilities of the two players'
choices. -/
private theorem integral_past_eq_sum [Fintype U] [Fintype W] (σ : Strategy U W U)
    (τ : Strategy U W W) (n : ℕ) (f : (Fin n → U × W) → ℝ) :
    ∫ x, f (Trajectory.past n x) ∂pathLaw σ τ =
      ∑ h, actionProb σ Prod.fst n h * actionProb τ Prod.snd n h * f h := by
  classical
  induction n with
  | zero =>
    have h (x : ℕ → U × W) : Trajectory.past 0 x = Fin.elim0 := Subsingleton.elim _ _
    simp [h, actionProb, Subsingleton.elim (default : Fin 0 → U × W) Fin.elim0]
  | succ n ih =>
    have hstep := Trajectory.integral_step (playDist σ τ) n fun h s => f (Fin.snoc h s)
    have hf (x : ℕ → U × W) :
        f (Trajectory.past (n + 1) x) = f (Fin.snoc (Trajectory.past n x) (x n)) :=
      congrArg f (Fin.snoc_init_self (Trajectory.past (n + 1) x)).symm
    simp_rw [hf]
    refine (hstep.trans (ih fun h => (playDist σ τ n h).iConvexComb fun s =>
      f (Fin.snoc h s))).trans ?_
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => U × W).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [playDist_average, iConvexComb_eq_univ_sum, Fintype.sum_prod_type]
    simp only [iConvexComb_eq_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, actionProb, Fin.init_snoc, Fin.snoc_last]
    ring

/-- A private lottery over strategies can be replaced by a single strategy: before every choice,
the player draws a strategy from the conditional distribution given the history. This distribution
only depends on the probabilities of their own earlier choices. The law of the actions does not
change, for any opponent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.26, which is Kuhn's
theorem for infinite games. -/
theorem exists_strategy_integral_eq {κ : Type*} (m : StdSimplex ℝ κ) (τ : κ → Strategy U W W) :
    ∃ τ' : Strategy U W W, ∀ (σ : Strategy U W U) (n : ℕ) (f : (Fin n → U × W) → ℝ),
      ∫ x, f (Trajectory.past n x) ∂pathLaw σ τ' =
        m.iConvexComb fun k => ∫ x, f (Trajectory.past n x) ∂pathLaw σ (τ k) := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite W
  choose q hq using fun (n : ℕ) (h : Fin n → U × W) => exists_mul_iConvexComb_eq m
    (L := fun k => actionProb (τ k) Prod.snd n h) fun k => actionProb_nonneg _ _ _ _
  let τ' : Strategy U W W := fun n h => (q n h).iConvexComb fun k => τ k n h
  have key (n : ℕ) (h : Fin n → U × W) :
      actionProb τ' Prod.snd n h = m.iConvexComb fun k => actionProb (τ k) Prod.snd n h := by
    induction n with
    | zero => exact (iConvexComb_const m 1).symm
    | succ n ih =>
      rw [actionProb, ih, weights_iConvexComb_apply]
      exact hq n (Fin.init h) fun k => (τ k n (Fin.init h)).weights (h (Fin.last n)).2
  refine ⟨τ', fun σ n f => ?_⟩
  simp only [integral_past_eq_sum, key]
  rw [iConvexComb_finsetSum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← iConvexComb_const_mul, mul_comm, ← iConvexComb_const_mul]
  congr 1
  funext k
  ring

end

end GameTheoryLib.VectorGame

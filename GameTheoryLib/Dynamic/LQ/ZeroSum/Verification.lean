module

public import GameTheoryLib.Dynamic.LQ.ZeroSum.Riccati

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Feedback saddles and finite-horizon disturbance attenuation

Stage saddles verify a simultaneous feedback saddle after every history.
The controller's upper bound also holds against disturbances that see the
current control. Measuring both energies on the same completed history
keeps this distinction independent of the choice of trajectory.
-/

namespace GameTheoryLib.ZeroSumLQGame

@[expose] public section

open DynamicGame Matrix ZeroSumGame

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  (G : ZeroSumLQGame T n m p) (γ : ℝ)

/-- Accumulated regulated output energy, excluding the terminal penalty. -/
def outputEnergy (h : History (n → ℝ) ((m → ℝ) × (p → ℝ)) T) : ℝ :=
  ∑ t, G.outputSq t (h.past t).1 (h.past t).2.1

/-- Accumulated squared Euclidean norm of the realized disturbance. -/
def disturbanceEnergy (h : History (n → ℝ) ((m → ℝ) × (p → ℝ)) T) : ℝ :=
  ∑ t, (h.past t).2.2 ⬝ᵥ (h.past t).2.2

/-- The soft-constrained objective splits into output, disturbance and
terminal terms for any causal joint rule. -/
theorem totalCost_eq (x₀ : n → ℝ) (play : JointRule T (n → ℝ) ((m → ℝ) × (p → ℝ))) :
    let k := (G.toDynamicGame γ).trajectory x₀ play (Fin.last T)
    (G.toDynamicGame γ).totalCost x₀ play =
      G.outputEnergy k - γ ^ 2 * disturbanceEnergy k +
        (G.toDynamicGame γ).terminalCost k.state := by
  simp only [DynamicGame.totalCost, outputEnergy, disturbanceEnergy, toDynamicGame,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rfl

variable [DecidableEq n] [DecidableEq m]

@[simp]
theorem costToGo_last : G.costToGo γ (Fin.last T) = (G.toDynamicGame γ).terminalCost := by
  funext x
  rw [ZeroSumLQGame.costToGo, riccati_last]
  rfl

namespace WellPosed

variable [DecidableEq p] {G γ} (h : G.WellPosed γ)
include h

/-- The two feedback actions are the unique saddle of every continuation game.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(i). -/
theorem isSaddlePoint_continuation_iff (t : Fin T) (x : n → ℝ) (u : m → ℝ) (w : p → ℝ) :
    ((G.toDynamicGame γ).continuationGame t x (G.costToGo γ t.succ)).IsSaddlePoint u w ↔
      u = G.controller γ t x ∧ w = G.disturbance γ t x := by
  have hP := h.posSemidef_riccati t.succ
  unfold ZeroSumLQGame.costToGo
  rw [G.continuationGame_eq γ t hP.isHermitian.isSymm]
  exact (G.stageGame γ t _).isSaddlePoint_atState_iff
    (rowQuad_posDef (h.control t) hP) (h.disturbance t) x u w

/-- At every time and state the feedback pair solves the one-stage game. -/
theorem stageSaddle (t : Fin T) (x : n → ℝ) :
    ((G.toDynamicGame γ).continuationGame t x (G.costToGo γ t.succ)).IsSaddlePoint
      (G.controller γ t x) (G.disturbance γ t x) :=
  (h.isSaddlePoint_continuation_iff t x _ _).mpr ⟨rfl, rfl⟩

/-- The saddle cost satisfies the quadratic Bellman identity. -/
theorem stageCost_eq (t : Fin T) (x : n → ℝ) :
    ((G.toDynamicGame γ).continuationGame t x (G.costToGo γ t.succ)).cost
      (G.controller γ t x) (G.disturbance γ t x) = G.costToGo γ t.castSucc x := by
  have hP := h.posSemidef_riccati t.succ
  unfold ZeroSumLQGame.costToGo
  rw [G.continuationGame_eq γ t hP.isHermitian.isSymm, h.riccati_eq_valueMatrix]
  exact (G.stageGame γ t _).cost_gains_eq_dotProduct_valueMatrix
    (rowQuad_posDef (h.control t) hP) (h.disturbance t) x

/-- The quadratic form equals the cost of following both laws from any
history, including histories off the equilibrium trajectory.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(ii), (3.11). -/
theorem costToGo_eq (s : Fin (T + 1)) (k : History (n → ℝ) ((m → ℝ) × (p → ℝ)) s) :
    (G.toDynamicGame γ).costToGo
      (jointAction stateFeedback (simultaneous stateFeedback) (G.controller γ) (G.disturbance γ))
      s k = G.costToGo γ s k.state :=
  (G.toDynamicGame γ).costToGo_eq_of_feedback
    (p := fun t x => (G.controller γ t x, G.disturbance γ t x))
    (G.costToGo_last γ) h.stageCost_eq s k

/-- The linear feedback laws form a saddle against arbitrary history-dependent
deviations after every history.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(ii). -/
theorem isFeedbackSaddle :
    (G.toDynamicGame γ).IsFeedbackSaddle (G.controller γ) (G.disturbance γ) :=
  (G.toDynamicGame γ).isFeedbackSaddle_of_stageSaddle (G.costToGo_last γ)
    h.stageSaddle h.stageCost_eq

/-- The policies also form a saddle in the full-horizon state-feedback game
for every initial state.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(ii). -/
theorem isSaddlePoint (x₀ : n → ℝ) :
    ((G.toDynamicGame γ).policyGame x₀ stateFeedback (simultaneous stateFeedback)).IsSaddlePoint
      (G.controller γ) (G.disturbance γ) :=
  (G.toDynamicGame γ).isSaddlePoint_of_stageSaddle (G.costToGo_last γ)
    h.stageSaddle h.stageCost_eq x₀

variable {Y : Fin T → Type*} (J : AdversaryObservation (n → ℝ) (m → ℝ) (p → ℝ) Y)
  (q : Policy Y (p → ℝ))

/-- The controller guarantees the energy inequality with terminal cost,
even against an adversary that sees the current control.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.3.1, (3.27b). -/
theorem energy_add_terminal_le (x₀ : n → ℝ) :
    let play := jointAction stateFeedback J (G.controller γ) q
    let k := (G.toDynamicGame γ).trajectory x₀ play (Fin.last T)
    G.outputEnergy k + (G.toDynamicGame γ).terminalCost k.state ≤
      γ ^ 2 * disturbanceEnergy k + G.costToGo γ 0 x₀ := by
  have hb := (G.toDynamicGame γ).costToGo_le_of_control (G.controller γ) (V := G.costToGo γ)
    (fun x => (congrFun (G.costToGo_last γ) x).ge)
    (fun t x w => (h.stageSaddle t x (G.controller γ t x) w).trans_eq (h.stageCost_eq t x))
    J q 0 ⟨Fin.elim0, x₀⟩
  rw [DynamicGame.costToGo_zero, totalCost_eq] at hb
  dsimp only at hb ⊢
  linarith only [hb]

/-- The general initial-state output bound includes the initial quadratic
cost to go.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.3.1, (3.27b). -/
theorem outputEnergy_le (x₀ : n → ℝ) :
    let play := jointAction stateFeedback J (G.controller γ) q
    let k := (G.toDynamicGame γ).trajectory x₀ play (Fin.last T)
    G.outputEnergy k ≤ γ ^ 2 * disturbanceEnergy k + G.costToGo γ 0 x₀ := by
  refine le_trans (le_add_of_nonneg_right ?_) (h.energy_add_terminal_le J q x₀)
  simpa only [star_trivial, toDynamicGame] using
    (h.state (Fin.last T)).dotProduct_mulVec_nonneg
      ((G.toDynamicGame γ).trajectory x₀ (jointAction stateFeedback J (G.controller γ) q)
        (Fin.last T)).state

/-- From rest the finite-horizon squared output energy is at most `γ²`
times the squared disturbance energy.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.3.1, (3.28a). -/
theorem hinf_bound :
    let play := jointAction stateFeedback J (G.controller γ) q
    let k := (G.toDynamicGame γ).trajectory 0 play (Fin.last T)
    G.outputEnergy k ≤ γ ^ 2 * disturbanceEnergy k := by
  simpa only [ZeroSumLQGame.costToGo, zero_dotProduct, add_zero] using h.outputEnergy_le J q 0

end WellPosed

end

end GameTheoryLib.ZeroSumLQGame

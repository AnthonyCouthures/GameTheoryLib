module

public import GameTheoryLib.Dynamic.Observation
public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
public import Mathlib.Order.OrderDual

import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

/-!
# Feedback Nash equilibria

Players observe a public state and act simultaneously. A single transition
updates the state, while each player pays their own component of the cost.
The stage game and the game of policies use the dual order so that maximizing
a payoff means minimizing that cost.

The proposed policies use only time and state. A deviator may use the entire
history, including all earlier joint actions. Verification starts at any
history, even one the proposed policies never reach.
-/

namespace GameTheoryLib.DynamicGame

@[expose] public section

open OrderDual

variable {T : ℕ} {N X C : Type*} {A : N → Type*} {Y : Fin T → Type*}

/-- Evaluate each player's policy on the same signal, before any player
observes the others' current actions. -/
def profileRule (I : Observation X (∀ i, A i) Y) (p : ∀ i, Policy Y (A i)) :
    JointRule T X (∀ i, A i) :=
  fun t h i => p i t (I t h)

/-- Changing one policy changes just that player's action at each history. -/
theorem profileRule_update [DecidableEq N] (I : Observation X (∀ i, A i) Y)
    (p : ∀ i, Policy Y (A i)) (i : N) (d : Policy Y (A i)) :
    profileRule I (Function.update p i d) =
      fun t h => Function.update (profileRule I p t h) i (d t (I t h)) := by
  funext t h
  exact funext (Function.apply_update (fun j (q : Policy Y (A j)) => q t (I t h)) p i d)

variable (G : DynamicGame T X (∀ i, A i) (N → C)) [Add C]

/-- The normal form starting at a given history. Each player chooses a
policy for observation `I` and pays only costs still to come. In particular,
`openLoop` gives time-only plans and `fullHistory` permits all causal rules.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§§6.2.1–6.2.2. -/
def subgame (I : Observation X (∀ i, A i) Y) (s : Fin (T + 1))
    (h : History X (∀ i, A i) s) : StrategicGame N Cᵒᵈ where
  strategy i := Policy Y (A i)
  payoff p i := toDual (G.costToGo (profileRule I p) s h i)

/-- Each player pays the current stage cost plus their proposed continuation
cost at the state reached by the joint action.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, equation (6.16). -/
def stageGame (t : Fin T) (x : X) (v : X → N → C) : StrategicGame N Cᵒᵈ where
  strategy := A
  payoff a i := toDual (G.stageCost t x a i + v (G.transition t x a) i)

variable [DecidableEq N] [Preorder C]

/-- A state-feedback profile is Nash after every history, allowing each
player to deviate to any history-dependent policy for the remaining horizon.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Definition 6.2. -/
def IsFeedbackNash (p : Fin T → X → ∀ i, A i) : Prop :=
  ∀ (s : Fin (T + 1)) (h : History X (∀ i, A i) s),
    (G.subgame fullHistory s h).IsNashEquilibrium (fun i t k => p t k.state i)

variable [AddLeftMono C] {p : Fin T → X → ∀ i, A i} {V : Fin (T + 1) → X → N → C}
  (hT : V (Fin.last T) = G.terminalCost)
  (hs : ∀ t x, (G.stageGame t x (V t.succ)).IsNashEquilibrium (p t x))
  (hv : ∀ t x, G.stageCost t x (p t x) + V t.succ (G.transition t x (p t x)) = V t.castSucc x)

include hT hs hv

/-- A player who changes actions throughout the remaining horizon pays at
least the proposed cost. At each step the induction follows the new history
created by the deviation, so the other players react to the new state.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Theorem 6.6. -/
theorem le_costToGo_of_stageNash (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i)
    (s : Fin (T + 1)) (h : History X (∀ j, A j) s) :
    V s h.state i ≤ G.costToGo (fun t k => Function.update (p t k.state) i (d t k)) s h i := by
  induction s using Fin.reverseInduction with
  | last => rw [costToGo_last, hT]
  | cast t ih =>
    let a := Function.update (p t h.state) i (d t h)
    have step : V t.castSucc h.state i ≤
        G.stageCost t h.state a i + V t.succ (G.transition t h.state a) i := by
      rw [← hv t h.state]
      exact hs t h.state i (d t h)
    rw [costToGo_castSucc]
    exact step.trans (add_le_add_right (ih (G.nextHistory t h a)) _)

/-- If the simultaneous actions are Nash in every stage game and realize
the proposed values, the feedback policies are Nash in every subgame.
Players, states and actions need no finiteness assumptions.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Theorem 6.6. -/
theorem isFeedbackNash_of_stageNash : G.IsFeedbackNash p := by
  intro s h i d
  change (t : Fin T) → History X (∀ j, A j) t → A i at d
  let σ := fun i (t : Fin T) (k : History X (∀ j, A j) t) => p t k.state i
  change G.costToGo (fun t k => p t k.state) s h i ≤
    G.costToGo (profileRule fullHistory (Function.update σ i d)) s h i
  rw [G.costToGo_eq_of_feedback hT hv, profileRule_update]
  exact G.le_costToGo_of_stageNash hT hs hv i d s h

end

end GameTheoryLib.DynamicGame

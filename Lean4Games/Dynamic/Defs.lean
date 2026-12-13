module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Prod

/-!
# Finite-horizon trajectories, costs and winning sets

A decision at time `t` can use the current state and the preceding `t`
state and joint-action pairs. The trajectory records one such history at
each time, including the terminal time when no further action is taken.
The cost to go charges only the remaining moves and the terminal cost.
For stationary transitions, safety and reachability depend only on the states.
-/

namespace Lean4Games

@[expose] public section

/-- A deterministic game over `T` stages with state type `X`, joint actions
in `A` and costs in `C`. The joint action can be a pair or a player profile.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§5.2, Definitions 5.1 and 5.3. -/
structure DynamicGame (T : ℕ) (X A C : Type*) where
  /-- Next state given the current state and joint action. -/
  transition : Fin T → X → A → X
  /-- Cost incurred at a decision time. -/
  stageCost : Fin T → X → A → C
  /-- Cost incurred at the final state. -/
  terminalCost : X → C

namespace DynamicGame

/-- A history just before the decision at time `t`, or at termination if `t = T`. -/
structure History (X A : Type*) (t : ℕ) where
  /-- Earlier states paired with the actions taken there, in chronological order. -/
  past : Fin t → X × A
  /-- State reached after the preceding actions. -/
  state : X

/-- Finite states and actions give finitely many possible histories at each time. -/
instance {X A : Type*} {t : ℕ} [Finite X] [Finite A] : Finite (History X A t) :=
  Finite.of_injective (fun h => (h.past, h.state)) (by
    rintro ⟨p, x⟩ ⟨q, y⟩ h
    simpa using h)

/-- A causal rule for choosing the joint action at each decision time. -/
abbrev JointRule (T : ℕ) (X A : Type*) := (t : Fin T) → History X A t → A

variable {T : ℕ} {X A C : Type*} (G : DynamicGame T X A C) (x₀ : X)
  (play : JointRule T X A)

/-- Append one move to a history and advance the state. -/
def nextHistory (t : Fin T) (h : History X A t) (a : A) : History X A t.succ :=
  ⟨Fin.snoc h.past (h.state, a), G.transition t h.state a⟩

/-- Starting from `x₀`, record the state and action before each transition.
The history at time `t` contains exactly the first `t` moves. -/
def trajectory (t : Fin (T + 1)) : History X A t :=
  Fin.induction (motive := fun i => History X A i) ⟨Fin.elim0, x₀⟩
    (fun i h => G.nextHistory i h (play i h)) t

@[simp]
theorem trajectory_zero : G.trajectory x₀ play 0 = ⟨Fin.elim0, x₀⟩ := rfl

/-- One move appends the current state and joint action and updates the state. -/
theorem trajectory_succ (t : Fin T) :
    G.trajectory x₀ play t.succ =
      let h := G.trajectory x₀ play t.castSucc
      let a := play t h
      ⟨Fin.snoc h.past (h.state, a), G.transition t h.state a⟩ := rfl

/-- A stored pair at an earlier time is exactly the state and action
computed at that time, even when the joint rule uses the full history. -/
theorem trajectory_past (s : Fin (T + 1)) (t : Fin s.val) :
    (G.trajectory x₀ play s).past t =
      let i := t.castLE (Nat.le_of_lt_succ s.isLt)
      let h := G.trajectory x₀ play i.castSucc
      (h.state, play i h) := by
  induction s using Fin.induction with
  | zero => exact Fin.elim0 t
  | succ s ih =>
    rw [trajectory_succ]
    change Fin (s.val + 1) at t
    cases t using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; rfl
    | cast j => simp only [Fin.snoc_castSucc]; exact ih j

/-- Sum the costs of the moves in the completed history and charge the
terminal cost once.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§5.2, Definition 5.3. -/
def totalCost [AddCommMonoid C] : C :=
  let h := G.trajectory x₀ play (Fin.last T)
  (∑ t, G.stageCost t (h.past t).1 (h.past t).2) + G.terminalCost h.state

/-- Evaluate each stage at its own trajectory prefix and the terminal cost
at the last state. -/
theorem totalCost_eq_sum [AddCommMonoid C] :
    G.totalCost x₀ play =
      (∑ t : Fin T,
        let h := G.trajectory x₀ play t.castSucc
        G.stageCost t h.state (play t h)) +
        G.terminalCost (G.trajectory x₀ play (Fin.last T)).state := by
  simp only [totalCost, trajectory_past]
  rfl

@[simp]
theorem totalCost_zero [AddCommMonoid C] (G : DynamicGame 0 X A C) (play : JointRule 0 X A) :
    G.totalCost x₀ play = G.terminalCost x₀ := by
  change 0 + G.terminalCost x₀ = _
  exact zero_add _

/-- Remaining cost from a given history, including histories that would
never arise under the specified joint rule. -/
def costToGo [Add C] (s : Fin (T + 1)) : History X A s → C :=
  Fin.reverseInduction (motive := fun i => History X A i → C)
    (fun h => G.terminalCost h.state)
    (fun t rest h =>
      let a := play t h
      G.stageCost t h.state a + rest (G.nextHistory t h a)) s

@[simp]
theorem costToGo_last [Add C] (h : History X A T) :
    G.costToGo play (Fin.last T) h = G.terminalCost h.state := by
  rw [costToGo, Fin.reverseInduction_last]

/-- Split off the current stage and continue from the extended history. -/
theorem costToGo_castSucc [Add C] (t : Fin T) (h : History X A t) :
    G.costToGo play t.castSucc h =
      G.stageCost t h.state (play t h) + G.costToGo play t.succ (G.nextHistory t h (play t h)) := by
  rw [costToGo, Fin.reverseInduction_castSucc]
  rfl

/-- Starting with the empty history recovers the sum over the forward trajectory. -/
theorem costToGo_zero [AddCommMonoid C] :
    G.costToGo play 0 ⟨Fin.elim0, x₀⟩ = G.totalCost x₀ play := by
  let cost (i : Fin T) :=
    let h := G.trajectory x₀ play i.castSucc
    G.stageCost i h.state (play i h)
  have split (s : Fin (T + 1)) :
      G.costToGo play 0 ⟨Fin.elim0, x₀⟩ =
        (∑ i : Fin s.val, cost (i.castLE (Nat.le_of_lt_succ s.isLt))) +
          G.costToGo play s (G.trajectory x₀ play s) := by
    induction s using Fin.induction with
    | zero => exact (zero_add _).symm
    | succ t ih =>
      change _ = (∑ i : Fin (t.val + 1), cost (i.castLE t.isLt)) + _
      rw [Fin.sum_univ_castSucc, add_assoc, ih, costToGo_castSucc]
      rfl
  rw [totalCost_eq_sum, split (Fin.last T), costToGo_last]
  rfl

/-- A feedback rule realizes the proposed cost from every history if its
one-step costs agree with the recursion and the terminal cost is correct.
This identity needs no order or optimality assumption. -/
theorem costToGo_eq_of_feedback [Add C] {p : Fin T → X → A} {V : Fin (T + 1) → X → C}
    (hT : V (Fin.last T) = G.terminalCost)
    (hv : ∀ t x, G.stageCost t x (p t x) + V t.succ (G.transition t x (p t x)) = V t.castSucc x)
    (s : Fin (T + 1)) (h : History X A s) :
    G.costToGo (fun t k => p t k.state) s h = V s h.state := by
  induction s using Fin.reverseInduction with
  | last => rw [costToGo_last, hT]
  | cast t ih =>
    rw [costToGo_castSucc, ih]
    exact hv t h.state

section WinningSets

variable {U W : Type*} (f : X → U → W → X)

/-- States from which a single control forces the next state into `K`.
The disturbance may observe that control before choosing its response.

Reference: Blanchini & Miani, *Set-Theoretic Methods in Control* (2nd ed.), §5.1. -/
def controlledPre (K : Set X) : Set X :=
  {x | ∃ u, ∀ w, f x u w ∈ K}

/-- At every state in `K`, some control keeps all possible successors in `K`.

Reference: Tomar, Rungger & Zamani, *Invariance Feedback Entropy of Uncertain
Control Systems* (2019), §4.3. -/
def IsControlledInvariant (K : Set X) : Prop :=
  K ⊆ controlledPre f K

/-- Work backward from `S` for `n` moves, requiring safety also at the current state.

Reference: Blanchini & Miani, *Set-Theoretic Methods in Control* (2nd ed.), §5.1. -/
def safetySet (S : Set X) (n : ℕ) : Set X :=
  (fun K => S ∩ controlledPre f K)^[n] S

/-- States from which the controller can force arrival in `D` within `n` moves,
staying in `S` before arrival. A state already in `D` needs no further move. -/
def reachSet (S D : Set X) (n : ℕ) : Set X :=
  (fun R => D ∪ (S ∩ controlledPre f R))^[n] D

end WinningSets

end DynamicGame

end

end Lean4Games

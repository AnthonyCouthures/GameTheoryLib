module

public import GameTheoryLib.Dynamic.Guarantees

import Mathlib.Algebra.Order.Monoid.Unbundled.OrderDual

/-!
# Minimax dynamic programming

The controller sees the state and moves first. The disturbance observes
both the state and the control. One-step inequalities bound the remaining
cost after every history. For simultaneous moves, a saddle of each
continuation game supplies both inequalities without observing the other
player's current action.

Verification allows arbitrary action spaces. Finite nonempty actions give
a backward recursion and a choice of both policies for every state.
-/

namespace GameTheoryLib.DynamicGame

@[expose] public section

variable {T : ℕ} {X U W C : Type*} {Y : Fin T → Type*}
  (G : DynamicGame T X (U × W) C)

/-- The one-stage game charges the current cost and the proposed value
`v` of the next state. -/
def continuationGame [Add C] (t : Fin T) (x : X) (v : X → C) : ZeroSumGame U W C where
  cost u w := G.stageCost t x (u, w) + v (G.transition t x (u, w))

section Verification

variable [Add C] [Preorder C] [AddLeftMono C] {V : Fin (T + 1) → X → C}

private theorem costToGo_le_of_step {A : Type*} (G : DynamicGame T X A C)
    (play : JointRule T X A) (hT : ∀ x, G.terminalCost x ≤ V (Fin.last T) x)
    (step : ∀ (t : Fin T) (h : History X A t), G.stageCost t h.state (play t h) +
      V t.succ (G.transition t h.state (play t h)) ≤ V t.castSucc h.state)
    (s : Fin (T + 1)) (h : History X A s) : G.costToGo play s h ≤ V s h.state := by
  induction s using Fin.reverseInduction with
  | last => rw [costToGo_last]; exact hT h.state
  | cast t ih =>
    rw [costToGo_castSucc]
    exact (add_le_add_right (ih (G.nextHistory t h (play t h))) _).trans (step t h)

/-- A state policy securing the proposed bound in every continuation game
secures it from every history. The disturbance may even see the full
history and the current control.

Reference: Bertsekas, *Dynamic Programming and Optimal Control*, vol. I
(4th ed.), §1.6. -/
theorem costToGo_le_of_control (p : Fin T → X → U)
    (hT : ∀ x, G.terminalCost x ≤ V (Fin.last T) x)
    (hp : ∀ t x w, (G.continuationGame t x (V t.succ)).cost (p t x) w ≤ V t.castSucc x)
    (J : AdversaryObservation X U W Y) (q : Policy Y W)
    (s : Fin (T + 1)) (h : History X (U × W) s) :
    G.costToGo (jointAction stateFeedback J p q) s h ≤ V s h.state :=
  G.costToGo_le_of_step _ hT (fun t k => hp t k.state (q t (J t k (p t k.state)))) s h

/-- A disturbance that observes the control can respond to every row.
One response policy enforces the lower bound against all controllers,
including those that use the full history.

Reference: Bertsekas, *Dynamic Programming and Optimal Control*, vol. I
(4th ed.), §1.6. -/
theorem le_costToGo_of_response (q : Fin T → X × U → W)
    (hT : ∀ x, V (Fin.last T) x ≤ G.terminalCost x)
    (hq : ∀ (t : Fin T) x u,
      V t.castSucc x ≤ (G.continuationGame t x (V t.succ)).cost u (q t (x, u)))
    (I : Observation X (U × W) Y) (p : Policy Y U)
    (s : Fin (T + 1)) (h : History X (U × W) s) :
    V s h.state ≤ G.costToGo (jointAction I (controllerFirst stateFeedback) p q) s h :=
  costToGo_le_of_step (C := Cᵒᵈ) G (jointAction I (controllerFirst stateFeedback) p q)
    (V := V) hT (fun t k => hq t k.state (p t (I t k))) s h

end Verification

section Simultaneous

variable {V : Fin (T + 1) → X → C} {p : Fin T → X → U} {q : Fin T → X → W}

/-- A pair of state-feedback policies forms a feedback saddle if, starting
from every history, neither player can beat the other by switching to any
history-dependent policy.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.1, Definition 6.1. -/
def IsFeedbackSaddle [Add C] [LE C] (p : Fin T → X → U) (q : Fin T → X → W) : Prop :=
  ∀ (s : Fin (T + 1)) (h : History X (U × W) s)
    (p' : (t : Fin T) → History X (U × W) t → U)
    (q' : (t : Fin T) → History X (U × W) t → W),
    G.costToGo (jointAction stateFeedback (simultaneous fullHistory) p q') s h ≤
      G.costToGo (jointAction fullHistory (simultaneous stateFeedback) p' q) s h

/-- At simultaneous stage saddles attaining the proposed values, each
feedback policy secures its side of the value against every unilateral
history-dependent deviation, even after an off-path history.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
Corollary 6.2. -/
theorem costToGo_bounds_of_stageSaddle [Add C] [Preorder C] [AddLeftMono C]
    (hT : V (Fin.last T) = G.terminalCost)
    (hs : ∀ t x, (G.continuationGame t x (V t.succ)).IsSaddlePoint (p t x) (q t x))
    (hv : ∀ t x, (G.continuationGame t x (V t.succ)).cost (p t x) (q t x) = V t.castSucc x)
    (p' : (t : Fin T) → History X (U × W) t → U)
    (q' : (t : Fin T) → History X (U × W) t → W)
    (s : Fin (T + 1)) (h : History X (U × W) s) :
    G.costToGo (jointAction stateFeedback (simultaneous fullHistory) p q') s h ≤ V s h.state ∧
      V s h.state ≤ G.costToGo (jointAction fullHistory (simultaneous stateFeedback) p' q) s h :=
  ⟨G.costToGo_le_of_control p (V := V) (fun x => (congrFun hT x).ge)
    (fun t x w => (hs t x (p t x) w).trans_eq (hv t x)) (simultaneous fullHistory) q' s h,
   G.le_costToGo_of_response (fun t xu => q t xu.1) (V := V) (fun x => (congrFun hT x).le)
    (fun t x u => (hv t x).symm.trans_le (hs t x u (q t x))) fullHistory p' s h⟩

/-- If the simultaneous continuation games have saddles of cost `V` at every
time and state, the two feedback policies form a feedback saddle after every
history, even against history-dependent deviations.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
Corollary 6.2. -/
theorem isFeedbackSaddle_of_stageSaddle [Add C] [Preorder C] [AddLeftMono C]
    (hT : V (Fin.last T) = G.terminalCost)
    (hs : ∀ t x, (G.continuationGame t x (V t.succ)).IsSaddlePoint (p t x) (q t x))
    (hv : ∀ t x, (G.continuationGame t x (V t.succ)).cost (p t x) (q t x) = V t.castSucc x) :
    G.IsFeedbackSaddle p q := fun s h p' q' =>
  let bounds := G.costToGo_bounds_of_stageSaddle hT hs hv p' q' s h
  bounds.1.trans bounds.2

/-- If the simultaneous continuation games have saddles of cost `V` at
every time and state, the two feedback policies form a saddle for the
whole horizon. The action spaces may be unbounded.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
Corollary 6.2. -/
theorem isSaddlePoint_of_stageSaddle [AddCommMonoid C] [Preorder C]
    [AddLeftMono C] {V : Fin (T + 1) → X → C}
    {p : Fin T → X → U} {q : Fin T → X → W}
    (hT : V (Fin.last T) = G.terminalCost)
    (hs : ∀ t x, (G.continuationGame t x (V t.succ)).IsSaddlePoint (p t x) (q t x))
    (hv : ∀ t x, (G.continuationGame t x (V t.succ)).cost (p t x) (q t x) = V t.castSucc x)
    (x₀ : X) :
    (G.policyGame x₀ stateFeedback (simultaneous stateFeedback)).IsSaddlePoint p q := by
  intro p' q'
  have h := G.isFeedbackSaddle_of_stageSaddle hT hs hv 0 ⟨Fin.elim0, x₀⟩
    (fun t h => p' t h.state) (fun t h => q' t h.state)
  rw [costToGo_zero, costToGo_zero] at h
  exact h

end Simultaneous

section FiniteActions

variable [Finite U] [Nonempty U] [Finite W] [Nonempty W]

section Recursion

variable [Add C] [Lattice C]

/-- Work backward from the terminal cost, taking the upper security value
of each continuation game. In a linear order this minimizes the row maximum.

Reference: Bertsekas, *Dynamic Programming and Optimal Control*, vol. I
(4th ed.), §1.6, equations (1.22)–(1.23). -/
noncomputable def minimaxValue (s : Fin (T + 1)) : X → C :=
  Fin.reverseInduction (motive := fun _ => X → C) G.terminalCost
    (fun t v x => (G.continuationGame t x v).upperValue) s

@[simp]
theorem minimaxValue_last : G.minimaxValue (Fin.last T) = G.terminalCost := by
  rw [minimaxValue, Fin.reverseInduction_last]

/-- The controller picks a row before the disturbance picks a column.

Reference: Bertsekas, *Dynamic Programming and Optimal Control*, vol. I
(4th ed.), §1.6, equation (1.23). -/
theorem minimaxValue_castSucc (t : Fin T) (x : X) :
    G.minimaxValue t.castSucc x =
      (G.continuationGame t x (G.minimaxValue t.succ)).upperValue := by
  rw [minimaxValue, Fin.reverseInduction_castSucc]
  rfl

/-- With a single decision the static game includes the terminal cost of
the state reached by that decision. -/
theorem minimaxValue_one (G : DynamicGame 1 X (U × W) C) (x : X) :
    G.minimaxValue 0 x = (G.continuationGame 0 x G.terminalCost).upperValue := by
  rw [← G.minimaxValue_last]
  exact G.minimaxValue_castSucc 0 x

end Recursion

section Selection

variable [Add C] [LinearOrder C]

/-- Choose one securing row at every time and state, independently of
the disturbance policy.

Reference: Bertsekas, *Dynamic Programming and Optimal Control*, vol. I
(4th ed.), §1.6. -/
noncomputable def minimaxControl (t : Fin T) (x : X) : U :=
  (G.continuationGame t x (G.minimaxValue t.succ)).exists_cost_le_upperValue.choose

/-- Choose a maximizing disturbance for each observed state and control,
including controls outside the proposed minimizing policy. -/
noncomputable def worstResponse (t : Fin T) (xu : X × U) : W :=
  ((G.continuationGame t xu.1 (G.minimaxValue t.succ)).exists_max_cost_in_row xu.2).choose

variable [AddLeftMono C]

/-- The same minimizing feedback secures the upper value at every time
and state, whatever the disturbance observes.

Reference: Bertsekas, *Dynamic Programming and Optimal Control*, vol. I
(4th ed.), §1.6. -/
theorem costToGo_minimaxControl_le (J : AdversaryObservation X U W Y) (q : Policy Y W)
    (s : Fin (T + 1)) (h : History X (U × W) s) :
    G.costToGo (jointAction stateFeedback J G.minimaxControl q) s h ≤
      G.minimaxValue s h.state := by
  refine G.costToGo_le_of_control G.minimaxControl (V := G.minimaxValue)
    (fun x => (congrFun G.minimaxValue_last x).ge) ?_ J q s h
  intro t x w
  rw [minimaxValue_castSucc]
  exact (G.continuationGame t x (G.minimaxValue t.succ)).exists_cost_le_upperValue.choose_spec w

/-- Seeing the current control lets one response force at least the
upper value against every controller from every history.

Reference: Bertsekas, *Dynamic Programming and Optimal Control*, vol. I
(4th ed.), §1.6. -/
theorem minimaxValue_le_costToGo_worstResponse (I : Observation X (U × W) Y) (p : Policy Y U)
    (s : Fin (T + 1)) (h : History X (U × W) s) :
    G.minimaxValue s h.state ≤
      G.costToGo (jointAction I (controllerFirst stateFeedback) p G.worstResponse) s h := by
  refine G.le_costToGo_of_response G.worstResponse (V := G.minimaxValue)
    (fun x => (congrFun G.minimaxValue_last x).le) ?_ I p s h
  intro t x u
  rw [minimaxValue_castSucc]
  exact (G.continuationGame t x (G.minimaxValue t.succ)).upperValue_le_iff.mpr
    ⟨u, ((G.continuationGame t x (G.minimaxValue t.succ)).exists_max_cost_in_row u).choose_spec⟩

end Selection

/-- With full state observation and the controller moving first, the
achievable bounds are exactly those above the initial minimax value.
Neither states nor policies need to form a finite type.

Reference: Bertsekas, *Dynamic Programming and Optimal Control*, vol. I
(4th ed.), §1.6. -/
theorem canGuarantee_iff_minimaxValue_le [AddCommMonoid C] [LinearOrder C] [AddLeftMono C]
    (x₀ : X) {c : C} :
    G.CanGuarantee x₀ stateFeedback (controllerFirst stateFeedback) c ↔
      G.minimaxValue 0 x₀ ≤ c := by
  constructor
  · rintro ⟨p, hp⟩
    have h := G.minimaxValue_le_costToGo_worstResponse stateFeedback p 0 ⟨Fin.elim0, x₀⟩
    rw [costToGo_zero] at h
    exact h.trans (hp G.worstResponse)
  · intro hc
    refine ⟨G.minimaxControl, fun q => ?_⟩
    have h := G.costToGo_minimaxControl_le (controllerFirst stateFeedback) q 0 ⟨Fin.elim0, x₀⟩
    rw [costToGo_zero] at h
    exact h.trans hc

end FiniteActions

end

end GameTheoryLib.DynamicGame

import GameTheoryLib.Dynamic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open GameTheoryLib DynamicGame Invariance

section Trajectories

variable {T : ℕ} {X A C : Type*} (G : DynamicGame T X A C) (x₀ : X)
  (play : JointRule T X A)

example : (G.trajectory x₀ play 0).state = x₀ := by simp

example {t : ℕ} {h₁ h₂ : History X A t}
    (hp : h₁.past = h₂.past) (hx : h₁.state = h₂.state) : h₁ = h₂ := by
  ext1 <;> assumption

example (t : Fin T) :
    let h := G.trajectory x₀ play t.castSucc
    (G.trajectory x₀ play t.succ).state = G.transition t h.state (play t h) := by
  rw [trajectory_succ]

-- A completed history stores the action chosen on the corresponding prefix.
example (t : Fin T) :
    ((G.trajectory x₀ play (Fin.last T)).past t).2 =
      play t (G.trajectory x₀ play t.castSucc) :=
  congrArg Prod.snd (G.trajectory_past x₀ play (Fin.last T) t)

-- Backward evaluation takes the very same step as the forward trajectory.
example [Add C] (t : Fin T) :
    let h := G.trajectory x₀ play t.castSucc
    G.costToGo play t.castSucc h =
      G.stageCost t h.state (play t h) + G.costToGo play t.succ (G.trajectory x₀ play t.succ) :=
  G.costToGo_castSucc play t (G.trajectory x₀ play t.castSucc)

example [Add C] (G : DynamicGame 0 X A C) (play : JointRule 0 X A) :
    G.costToGo play 0 ⟨Fin.elim0, x₀⟩ = G.terminalCost x₀ :=
  G.costToGo_last play ⟨Fin.elim0, x₀⟩

variable [AddCommMonoid C]

example (G : DynamicGame 0 X A C) (play : JointRule 0 X A) :
    G.totalCost x₀ play = G.terminalCost x₀ := by simp

-- With one decision the stage cost uses the old state and the terminal cost the new one.
example (G : DynamicGame 1 X A C) (play : JointRule 1 X A) :
    let a := play 0 ⟨Fin.elim0, x₀⟩
    G.totalCost x₀ play = G.stageCost 0 x₀ a + G.terminalCost (G.transition 0 x₀ a) := by
  rw [totalCost_eq_sum, Fin.sum_univ_one]
  rfl

end Trajectories

section Observations

variable {T : ℕ} {X U W C : Type*} {Y Z V : Fin T → Type*}
  (G : DynamicGame T X (U × W) C) (x₀ : X)
  {fine : Observation X (U × W) Y} {coarse : Observation X (U × W) Z}
  (r : Refinement fine coarse) (p : Policy Z U)

example (t : Fin T) (h : History X (U × W) t) :
    r.lift p t (fine t h) = p t (coarse t h) :=
  r.lift_observe p t h

-- Even an adversary who sees the current action responds identically.
example (q : Fin T → X × U → W) :
    jointAction fine (controllerFirst stateFeedback) (r.lift p) q =
      jointAction coarse (controllerFirst stateFeedback) p q :=
  r.jointAction_lift _ p q

example (q : (t : Fin T) → History X (U × W) t → W) (s : Fin (T + 1)) :
    G.trajectory x₀ (jointAction fine (simultaneous fullHistory) (r.lift p) q) s =
      G.trajectory x₀ (jointAction coarse (simultaneous fullHistory) p q) s :=
  congrFun (r.trajectory_lift G x₀ _ p q) s

variable [AddCommMonoid C] (J : AdversaryObservation X U W V)

example (q : Policy V W) :
    G.totalCost x₀ (jointAction fine J (r.lift p) q) =
      G.totalCost x₀ (jointAction coarse J p q) :=
  r.totalCost_lift G x₀ J p q

-- Compare all four information structures with one fixed adversary.
example [LE C] (sensor : (t : Fin T) → X → Y t) {c : C}
    (h : G.CanGuarantee x₀ openLoop J c) : G.CanGuarantee x₀ fullHistory J c := by
  have ho := (refinesOpenLoop (outputFeedback sensor)).canGuarantee h
  have hs := (stateRefinesOutput sensor).canGuarantee ho
  exact (historyRefines stateFeedback).canGuarantee hs

example [LE C] (sensor : (t : Fin T) → X → Y t) {c : C}
    (h : G.CanGuarantee x₀ (outputFeedback sensor) J c) :
    G.CanGuarantee x₀ fullHistory J c :=
  ((historyRefines stateFeedback).trans (stateRefinesOutput sensor)).canGuarantee h

end Observations

section PolicyValues

variable {T : ℕ} {X U W C : Type*} [AddCommMonoid C]
  [Finite X] [Finite U] [Finite W] [Nonempty U] [Nonempty W]
  (G : DynamicGame T X (U × W) C) (x₀ : X)

example [LinearOrder C] :
    G.CanGuarantee x₀ stateFeedback (controllerFirst stateFeedback)
      (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue :=
  (G.upperValue_le_iff_canGuarantee x₀ _ _).mp le_rfl

-- Finiteness of history-dependent policies follows from the underlying spaces.
example [Lattice C] :
    (G.policyGame x₀ fullHistory (simultaneous stateFeedback)).upperValue ≤
      (G.policyGame x₀ stateFeedback (simultaneous stateFeedback)).upperValue :=
  (historyRefines stateFeedback).upperValue_le G x₀ (simultaneous stateFeedback)

end PolicyValues

section FeedbackVerification

variable {T : ℕ} {X U W C : Type*}
  (G : DynamicGame T X (U × W) C) (V : Fin (T + 1) → X → C)
  (p : Fin T → X → U)

-- For controller-first play the disturbance may use the observed row.
example [Add C] [Preorder C] [AddLeftMono C] (q : Fin T → X × U → W)
    (hT : V (Fin.last T) = G.terminalCost)
    (hp : ∀ t x w, (G.continuationGame t x (V t.succ)).cost (p t x) w ≤ V t.castSucc x)
    (hq : ∀ (t : Fin T) x u,
      V t.castSucc x ≤ (G.continuationGame t x (V t.succ)).cost u (q t (x, u)))
    (s : Fin (T + 1)) (h : History X (U × W) s)
    (p' : (t : Fin T) → History X (U × W) t → U)
    (q' : (t : Fin T) → History X (U × W) t × U → W) :
    G.costToGo (jointAction stateFeedback (controllerFirst fullHistory) p q') s h ≤
      G.costToGo (jointAction fullHistory (controllerFirst stateFeedback) p' q) s h :=
  (G.costToGo_le_of_control p (V := V) (fun x => (congrFun hT x).ge) hp
    (controllerFirst fullHistory) q' s h).trans
      (G.le_costToGo_of_response q (V := V) (fun x => (congrFun hT x).le) hq fullHistory p' s h)

-- Simultaneous stage saddles certify a feedback saddle after every history.
example {X : Type*} (G : DynamicGame T X (ℝ × ℝ) ℝ) (V : Fin (T + 1) → X → ℝ)
    (p q : Fin T → X → ℝ) (hT : V (Fin.last T) = G.terminalCost)
    (hs : ∀ t x, (G.continuationGame t x (V t.succ)).IsSaddlePoint (p t x) (q t x))
    (hv : ∀ t x, (G.continuationGame t x (V t.succ)).cost (p t x) (q t x) = V t.castSucc x) :
    G.IsFeedbackSaddle p q :=
  G.isFeedbackSaddle_of_stageSaddle hT hs hv

-- Simultaneous saddles need no finite action spaces or bounds on costs.
example {X : Type*} (G : DynamicGame T X (ℝ × ℝ) ℝ) (V : Fin (T + 1) → X → ℝ)
    (p q : Fin T → X → ℝ) (hT : V (Fin.last T) = G.terminalCost)
    (hs : ∀ t x, (G.continuationGame t x (V t.succ)).IsSaddlePoint (p t x) (q t x))
    (hv : ∀ t x, (G.continuationGame t x (V t.succ)).cost (p t x) (q t x) = V t.castSucc x)
    (x₀ : X) :
    let H := G.policyGame x₀ stateFeedback (simultaneous stateFeedback)
    H.IsSaddlePoint p q ∧ H.cost p q = V 0 x₀ := by
  refine ⟨G.isSaddlePoint_of_stageSaddle hT hs hv x₀, ?_⟩
  have bounds := G.costToGo_bounds_of_stageSaddle hT hs hv
    (fun t h => p t h.state) (fun t h => q t h.state) 0 ⟨Fin.elim0, x₀⟩
  rw [costToGo_zero, costToGo_zero] at bounds
  exact le_antisymm bounds.1 bounds.2

end FeedbackVerification

section MinimaxFeedback

variable {T : ℕ} {X U W C : Type*} [Finite U] [Nonempty U] [Finite W] [Nonempty W]
  (G : DynamicGame T X (U × W) C) (x₀ : X)

example [Add C] [Lattice C] (G : DynamicGame 1 X (U × W) C) :
    G.minimaxValue 0 x₀ = (G.continuationGame 0 x₀ (G.minimaxValue (Fin.last 1))).upperValue := by
  rw [minimaxValue_last, minimaxValue_one]

-- At every step the proposed value lies below any bound on a fixed row.
example [Add C] [LinearOrder C] (t : Fin T) (u : U) {c : C}
    (h : ∀ w, G.stageCost t x₀ (u, w) + G.minimaxValue t.succ (G.transition t x₀ (u, w)) ≤ c) :
    G.minimaxValue t.castSucc x₀ ≤ c := by
  rw [minimaxValue_castSucc, ZeroSumGame.upperValue_le_iff]
  exact ⟨u, h⟩

-- The two constructed policies attain the value from every history.
example [Add C] [LinearOrder C] [AddLeftMono C] (s : Fin (T + 1)) (h : History X (U × W) s) :
    G.costToGo (jointAction stateFeedback (controllerFirst stateFeedback)
      G.minimaxControl G.worstResponse) s h = G.minimaxValue s h.state :=
  le_antisymm (G.costToGo_minimaxControl_le (controllerFirst stateFeedback) G.worstResponse s h)
    (G.minimaxValue_le_costToGo_worstResponse stateFeedback G.minimaxControl s h)

-- Finite states let us compare with the normal form from 3A.
example [Finite X] [AddCommMonoid C] [LinearOrder C] [AddLeftMono C] :
    (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue =
      G.minimaxValue 0 x₀ := by
  have bounds (c : C) :
      (G.policyGame x₀ stateFeedback (controllerFirst stateFeedback)).upperValue ≤ c ↔
        G.minimaxValue 0 x₀ ≤ c :=
    (G.upperValue_le_iff_canGuarantee x₀ _ _).trans (G.canGuarantee_iff_minimaxValue_le x₀)
  exact le_antisymm ((bounds _).mpr le_rfl) ((bounds _).mp le_rfl)

end MinimaxFeedback

section FeedbackNash

variable {T : ℕ} {N X C : Type*} {A : N → Type*} [DecidableEq N]
  (G : DynamicGame T X (∀ i, A i) (N → C))
  (p : Fin T → X → ∀ i, A i) (V : Fin (T + 1) → X → N → C)

-- A deviation can use more information than the proposed state rules.
example (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i)
    (t : Fin T) (h : History X (∀ j, A j) t) :
    profileRule fullHistory (Function.update
      (fun j (u : Fin T) (k : History X (∀ j, A j) u) => p u k.state j) i d) t h =
      Function.update (p t h.state) i (d t h) := by
  rw [profileRule_update]
  rfl

-- At time zero the verified vector is the sum along the forward trajectory.
example [AddCommMonoid C] (hT : V (Fin.last T) = G.terminalCost)
    (hv : ∀ t x, G.stageCost t x (p t x) + V t.succ (G.transition t x (p t x)) = V t.castSucc x)
    (x₀ : X) :
    G.totalCost x₀ (fun t h => p t h.state) = V 0 x₀ := by
  rw [← costToGo_zero]
  exact G.costToGo_eq_of_feedback hT hv 0 ⟨Fin.elim0, x₀⟩

variable [Add C] [Preorder C] [AddLeftMono C]

-- With no moves, every rule is Nash regardless of the terminal cost.
example (G : DynamicGame 0 X (∀ i, A i) (N → C)) (p : Fin 0 → X → ∀ i, A i) :
    G.IsFeedbackNash p :=
  G.isFeedbackNash_of_stageNash (V := fun _ => G.terminalCost) rfl
    (fun t => Fin.elim0 t) (fun t => Fin.elim0 t)

variable (hT : V (Fin.last T) = G.terminalCost)
  (hv : ∀ t x, G.stageCost t x (p t x) + V t.succ (G.transition t x (p t x)) = V t.castSucc x)

include hT hv

-- Compare actual costs, with no total order or finite action spaces.
example (hs : ∀ t x, (G.stageGame t x (V t.succ)).IsNashEquilibrium (p t x))
    (s : Fin (T + 1)) (h : History X (∀ j, A j) s)
    (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i) :
    G.costToGo (fun t k => p t k.state) s h i ≤
      G.costToGo (fun t k => Function.update (p t k.state) i (d t k)) s h i := by
  rw [G.costToGo_eq_of_feedback hT hv]
  exact G.le_costToGo_of_stageNash hT hs hv i d s h

-- Stage inequalities in cost order suffice for the strategic game of all history policies.
example (hs : ∀ (t : Fin T) x i (a : A i),
      let b := Function.update (p t x) i a
      V t.castSucc x i ≤ G.stageCost t x b i + V t.succ (G.transition t x b) i)
    (s : Fin (T + 1)) (h : History X (∀ i, A i) s) :
    (G.subgame fullHistory s h).IsNashEquilibrium (fun i t k => p t k.state i) := by
  refine G.isFeedbackNash_of_stageNash (p := p) hT ?_ hv s h
  intro t x i a
  have hi := hs t x i a
  rw [← hv t x] at hi
  exact hi

end FeedbackNash

section Safety

variable {T k : ℕ} {X U W C : Type*} (f : X → U → W → X) (S D : Set X) (x : X)

-- One control works for every disturbance, even on infinite action spaces.
example : x ∈ safetySet f S 1 ↔ x ∈ S ∧ ∃ u, ∀ w, f x u w ∈ S := by
  rw [safetySet_succ, safetySet_zero]
  rfl

-- A control that buys a longer safe continuation also buys a shorter one.
example {m n : ℕ} (hmn : m ≤ n) :
    controlledPre f (safetySet f S n) ⊆ controlledPre f (safetySet f S m) :=
  controlledPre_mono f (safetySet_antitone f S hmn)

-- For a finite state type the cardinality of the whole space is also a valid bound.
example [Finite X] :
    IsGreatest {K | K ⊆ S ∧ IsControlledInvariant f K} (safetySet f S (Nat.card X)) := by
  obtain ⟨n, hn, h⟩ := safetySet_stabilizes f S S.toFinite
  rw [h _ (hn.trans (Set.ncard_le_card S)), ← h _ hn]
  exact isGreatest_safetySet f S S.toFinite

-- Overlapping regions and unused messages are allowed.
example (hk : 0 < k) (u : Fin k → U) (hc : S ⊆ ⋃ j, safeRegion f S (u j)) :
    S ⊆ safetySet f S T :=
  ((canMaintainWith_iff_cover f S k hk).mpr ⟨u, hc⟩).isControlledInvariant.subset_safetySet
    Set.Subset.rfl T

variable [Nonempty U] [Nonempty W]

-- With no moves, both the safety constraint and the target must hold now.
example (G : DynamicGame 0 X (U × W) C) :
    G.CanReachSafely x S (fun _ => D) ↔ x ∈ S ∩ D :=
  G.canReachSafely_iff_of_recursion x (V := fun _ => S ∩ D) rfl (fun t => Fin.elim0 t)

-- A goal already reached needs no safe exit.
example (G : DynamicGame 1 X (U × W) C)
    (hf : ∀ t y u w, G.transition t y (u, w) = f y u w) (hD : D ⊆ S) :
    G.CanReachSafely x S (fun _ => D) ↔ x ∈ D ∨ (x ∈ S ∧ ∃ u, ∀ w, f x u w ∈ D) := by
  rw [← G.mem_reachSet_iff x hf hD, reachSet_succ, reachSet_zero]
  rfl

variable (G : DynamicGame T X (U × W) C)
  (hf : ∀ t y u w, G.transition t y (u, w) = f y u w)

include hf

-- The same target can be reached with a later deadline.
example {n : ℕ} (hD : D ⊆ S) (hn : n ≤ T) (hx : x ∈ reachSet f S D n) :
    G.CanReachSafely x S (fun _ => D) :=
  (G.mem_reachSet_iff x hf hD).mp (reachSet_monotone f S D hn hx)

-- A memoryless code guarantees safety through the terminal time against a
-- response that can inspect the complete history and the current control.
example (hc : CanMaintainWith f S k) (hx : x ∈ S) :
    G.CanStaySafe x S :=
  (G.mem_safetySet_iff x hf).mp (hc.isControlledInvariant.subset_safetySet Set.Subset.rfl T hx)

-- Use the very same code at every time, independently of what the disturbance observes.
example {Y : Fin T → Type*} (hc : CanMaintainWith f S k) (hx : x ∈ S)
    (J : AdversaryObservation X U W Y) :
    ∃ (encode : X → Fin k) (decode : Fin k → U), ∀ (q : Policy Y W) (s : Fin (T + 1)),
      (G.trajectory x (jointAction (outputFeedback (fun _ => encode)) J
        (fun _ => decode) q) s).state ∈ S := by
  obtain ⟨encode, decode, h⟩ := hc
  refine ⟨encode, decode, G.trajectory_mem_of_invariant_code encode decode ?_ hx J⟩
  intro t y hy w
  rw [hf]
  exact h y hy w

end Safety

section ZeroSumLQ

open Matrix ZeroSumLQGame

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq n] [DecidableEq m] [DecidableEq p]
  {G : ZeroSumLQGame T n m p} {γ : ℝ} (h : G.WellPosed γ)

-- A zero-stage system has no curvature tests or gains to evaluate.
example (H : ZeroSumLQGame 0 n m p) : H.riccati γ 0 = H.Q 0 :=
  H.riccati_last γ

example (t : Fin T) (P : Matrix n n ℝ) (hP : P.IsSymm) (x : n → ℝ) :
    (G.toDynamicGame γ).continuationGame t x (fun y => y ⬝ᵥ P *ᵥ y) =
      ((G.stageGame γ t P).atState x).toZeroSumGame :=
  G.continuationGame_eq γ t hP x

example (x : n → ℝ) (play : JointRule T (n → ℝ) ((m → ℝ) × (p → ℝ))) :
    let k := (G.toDynamicGame γ).trajectory x play (Fin.last T)
    (G.toDynamicGame γ).totalCost x play =
      G.outputEnergy k - γ ^ 2 * disturbanceEnergy k + G.costToGo γ (Fin.last T) k.state := by
  rw [G.costToGo_last]
  exact G.totalCost_eq γ x play

include h

-- Test the matrix API independently of the feedback verifier.
example (t : Fin T) (P : Matrix n n ℝ) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    IsUnit (G.lambda γ t P) :=
  isUnit_lambda h.level.ne' (h.control t) hP hS

example (t : Fin T) (P : Matrix n n ℝ) (hP : P.PosSemidef)
    (hS : (G.curvature γ t P).PosDef) :
    (G.stageGame γ t P).valueMatrix =
      G.Q t.castSucc + (G.A t)ᵀ * P * (G.lambda γ t P)⁻¹ * G.A t :=
  ZeroSumLQGame.valueMatrix_eq h.level.ne' (h.control t) hP hS

example (t : Fin T) :
    (G.stageGame γ t (G.riccati γ t.succ)).rowQuad.PosDef :=
  rowQuad_posDef (h.control t) (h.posSemidef_riccati _)

example (t : Fin T) :
    (G.stageGame γ t (G.riccati γ t.succ)).valueMatrix =
      G.Q t.castSucc + (G.A t)ᵀ * G.riccati γ t.succ *
        (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t := by
  rw [← h.riccati_eq_valueMatrix, riccati_castSucc]

example (s : Fin (T + 1)) : (G.riccati γ s).IsSymm :=
  (h.posSemidef_riccati s).isHermitian.isSymm

example (t : Fin T) : IsUnit (G.lambda γ t (G.riccati γ t.succ)) :=
  h.lambda_isUnit t

example (t : Fin T) :
    G.controlGain γ t = -((G.R t)⁻¹ * (G.B t)ᵀ * G.riccati γ t.succ *
      (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t) :=
  h.controlGain_eq t

example (t : Fin T) :
    G.disturbanceGain γ t = (γ ^ 2)⁻¹ • ((G.D t)ᵀ * G.riccati γ t.succ *
      (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t) :=
  h.disturbanceGain_eq t

example (t : Fin T) (x : n → ℝ) (u : m → ℝ) (w : p → ℝ)
    (hs : ((G.toDynamicGame γ).continuationGame t x (G.costToGo γ t.succ)).IsSaddlePoint u w) :
    u = G.controller γ t x ∧ w = G.disturbance γ t x :=
  (h.isSaddlePoint_continuation_iff t x u w).mp hs

example (t : Fin T) (x : n → ℝ) (w : p → ℝ) :
    ((G.toDynamicGame γ).continuationGame t x (G.costToGo γ t.succ)).cost
      (G.controller γ t x) w ≤ G.costToGo γ t.castSucc x :=
  (h.stageSaddle t x (G.controller γ t x) w).trans_eq (h.stageCost_eq t x)

example : (G.toDynamicGame γ).IsFeedbackSaddle (G.controller γ) (G.disturbance γ) :=
  h.isFeedbackSaddle

example (x : n → ℝ) :
    ((G.toDynamicGame γ).policyGame x stateFeedback (simultaneous stateFeedback)).IsSaddlePoint
      (G.controller γ) (G.disturbance γ) :=
  h.isSaddlePoint x

-- Compute the full-horizon saddle cost via the empty history.
example (x : n → ℝ) :
    ((G.toDynamicGame γ).policyGame x stateFeedback (simultaneous stateFeedback)).cost
      (G.controller γ) (G.disturbance γ) = x ⬝ᵥ G.riccati γ 0 *ᵥ x := by
  have he := h.costToGo_eq 0 ⟨Fin.elim0, x⟩
  rw [DynamicGame.costToGo_zero] at he
  exact he

-- The disturbance can use the full history and even the current control.
example (x : n → ℝ)
    (q : (t : Fin T) → History (n → ℝ) ((m → ℝ) × (p → ℝ)) t × (m → ℝ) → p → ℝ) :
    let play := jointAction stateFeedback (controllerFirst fullHistory) (G.controller γ) q
    let k := (G.toDynamicGame γ).trajectory x play (Fin.last T)
    G.outputEnergy k + (G.toDynamicGame γ).terminalCost k.state ≤
      γ ^ 2 * disturbanceEnergy k + x ⬝ᵥ G.riccati γ 0 *ᵥ x :=
  h.energy_add_terminal_le (controllerFirst fullHistory) q x

example (x : n → ℝ) (q : (t : Fin T) → History (n → ℝ) ((m → ℝ) × (p → ℝ)) t → p → ℝ) :
    let play := jointAction stateFeedback (simultaneous fullHistory) (G.controller γ) q
    let k := (G.toDynamicGame γ).trajectory x play (Fin.last T)
    G.outputEnergy k ≤ γ ^ 2 * disturbanceEnergy k + G.costToGo γ 0 x :=
  h.outputEnergy_le (simultaneous fullHistory) q x

-- Open-loop disturbances recover the usual bound for arbitrary input sequences.
example (w : Fin T → p → ℝ) :
    let play := jointAction stateFeedback (simultaneous openLoop) (G.controller γ) (fun t _ => w t)
    let k := (G.toDynamicGame γ).trajectory 0 play (Fin.last T)
    G.outputEnergy k ≤ γ ^ 2 * ∑ t, w t ⬝ᵥ w t := by
  have hb := h.hinf_bound (simultaneous openLoop) (fun t _ => w t)
  simp only [disturbanceEnergy, trajectory_past, jointAction] at hb
  exact hb

end ZeroSumLQ

section NashLQ

open Matrix NashLQGame

universe u

variable {T : ℕ} {n : Type*} {m p : Type u} [Fintype n] [Fintype m] [Fintype p]
  {G : NashLQGame T n m p}

-- This equivalence still works for singular best-response systems.
example (t : Fin T) (P : TwoPlayer → Matrix n n ℝ) (hP : ∀ i, (P i).IsSymm)
    (h₁ : (G.rowCurvature t P).PosSemidef) (h₂ : (G.colCurvature t P).PosSemidef)
    (x : n → ℝ) (a : Actions m p) :
    (G.toDynamicGame.stageGame t x (fun y i => y ⬝ᵥ P i *ᵥ y)).IsNashEquilibrium a ↔
      G.responseMatrix t P *ᵥ Sum.elim (a .row) (a .col) + G.stateLin t P *ᵥ x = 0 :=
  G.isNashEquilibrium_iff_stationarity t P hP h₁ h₂ x a

variable [DecidableEq m] [DecidableEq p]

example (H : NashLQGame 0 n m p) : H.riccati 0 = H.Q 0 := H.riccati_last

example (t : Fin T) (x : n → ℝ) :
    G.toDynamicGame.stageCost t x (G.feedback t x) +
      G.costToGo t.succ (G.closedLoop t (G.riccati t.succ) *ᵥ x) =
        fun i => x ⬝ᵥ G.riccatiStep t (G.riccati t.succ) i *ᵥ x := by
  rw [← G.transition_feedback, G.stageCost_eq, ← G.riccati_castSucc]
  rfl

-- Policy evaluation requires no definiteness hypotheses.
example (x : n → ℝ) (i : TwoPlayer) :
    G.toDynamicGame.totalCost x (fun t h => G.feedback t h.state) i =
      x ⬝ᵥ G.riccati 0 i *ᵥ x := by
  rw [← DynamicGame.costToGo_zero, G.costToGo_eq]
  rfl

variable (h : G.WellPosed)
include h

example (s : Fin (T + 1)) (i : TwoPlayer) : (G.riccati s i).IsSymm :=
  G.isSymm_riccati h.state h.rowWeight h.colWeight s i

example (t : Fin T) :
    G.responseMatrix t (G.riccati t.succ) * G.gain t (G.riccati t.succ) =
      G.stateLin t (G.riccati t.succ) :=
  G.responseMatrix_mul_gain t _ (h.joint t)

example (t : Fin T) (x : n → ℝ) :
    ∃! a, (G.toDynamicGame.stageGame t x (G.costToGo t.succ)).IsNashEquilibrium a :=
  ⟨G.feedback t x, h.stageNash t x, fun a ha => (h.isNashEquilibrium_stageGame_iff t x a).mp ha⟩

example : G.toDynamicGame.IsFeedbackNash G.feedback := h.isFeedbackNash

-- A row deviator can observe the entire history of both controls.
example (s : Fin (T + 1)) (k : History (n → ℝ) (Actions m p) s)
    (d : (t : Fin T) → History (n → ℝ) (Actions m p) t → m → ℝ) :
    G.costToGo s k.state .row ≤
      G.toDynamicGame.costToGo (fun t l => Function.update (G.feedback t l.state) .row (d t l))
        s k .row :=
  h.le_costToGo .row d s k

omit h

-- With a scalar state, each decision has exactly one Nash equilibrium.
example [Subsingleton n] (hG : G.HasConvexCosts) (t : Fin T) (x : n → ℝ) :
    ∃! a, (G.toDynamicGame.stageGame t x (G.costToGo t.succ)).IsNashEquilibrium a :=
  let h := hG.wellPosed_of_subsingleton
  ⟨G.feedback t x, h.stageNash t x, fun a ha => (h.isNashEquilibrium_stageGame_iff t x a).mp ha⟩

example (hG : G.HasConvexCosts) :
    ∀ᶠ ρ in Filter.atTop, (G.scaleEffort ρ).toDynamicGame.IsFeedbackNash
      (G.scaleEffort ρ).feedback :=
  hG.eventually_wellPosed.mono fun _ h => h.isFeedbackNash

end NashLQ

section Existence

open DynamicGame Filter Matrix

-- Two players take turns. Whoever moves pays for the action, and the states can be infinite.
example {T : ℕ} (c : Fin T → ℤ → Bool → ℝ) (g : ℤ → Fin 2 → ℝ) (f : ℤ → Bool → ℤ) :
    ∃ p, (⟨fun t x a => f x (a (Fin.ofNat 2 t)), fun t x a _ => c t x (a (Fin.ofNat 2 t)), g⟩ :
      DynamicGame T ℤ (Fin 2 → Bool) (Fin 2 → ℝ)).IsFeedbackNash p :=
  exists_isFeedbackNash_of_mover (A := fun _ => Bool) (fun t _ => Fin.ofNat 2 t)
    (fun _ _ _ _ h => by simp only [h]) fun _ _ _ _ h => by simp only [h]

-- With unit weights, all large levels are attained, whatever the dynamics.
example {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
    [DecidableEq m] [DecidableEq p] (A : Fin T → Matrix n n ℝ) (B : Fin T → Matrix n m ℝ)
    (D : Fin T → Matrix n p ℝ) :
    ∀ᶠ γ in atTop, (⟨A, B, D, fun _ => 1, fun _ => 1⟩ : ZeroSumLQGame T n m p).WellPosed γ :=
  ZeroSumLQGame.eventually_wellPosed (fun _ => .one) fun _ => .one

end Existence

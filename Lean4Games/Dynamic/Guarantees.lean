module

public import Lean4Games.Information.Observation
public import Lean4Games.ZeroSum.SaddlePoint

/-!
# Worst-case guarantees under finer observations

The controller chooses an action from its signal. A fixed observation map
determines what the adversary sees of the history and the current control.
Decoding the controller's signal preserves both actions on every history,
so the same adversary policy produces the same play at every time.
-/

namespace Lean4Games.DynamicGame

@[expose] public section

variable {T : ℕ} {X U W C : Type*} {Y Z V : Fin T → Type*}

/-- The adversary receives only the signal computed by this map. Its
dependence on the current control specifies the order of observation. -/
abbrev AdversaryObservation (X U W : Type*) (V : Fin T → Type*) :=
  (t : Fin T) → History X (U × W) t → U → V t

/-- Simultaneous moves hide the current control from the adversary. -/
def simultaneous (I : Observation X (U × W) V) : AdversaryObservation X U W V :=
  fun t h _ => I t h

/-- When the controller moves first, the adversary also sees its action. -/
def controllerFirst (I : Observation X (U × W) V) :
    AdversaryObservation X U W (fun t => V t × U) :=
  fun t h u => (I t h, u)

/-- Combine a controller policy and an adversary policy using their
respective signals. -/
def jointAction (I : Observation X (U × W) Y) (J : AdversaryObservation X U W V)
    (p : Policy Y U) (q : Policy V W) : JointRule T X (U × W) :=
  fun t h =>
    let u := p t (I t h)
    (u, q t (J t h u))

variable {fine : Observation X (U × W) Y} {coarse : Observation X (U × W) Z}
  (G : DynamicGame T X (U × W) C) (x₀ : X) (J : AdversaryObservation X U W V)

/-- The two joint rules agree even on histories that neither policy reaches. -/
theorem Refinement.jointAction_lift (r : Refinement fine coarse) (p : Policy Z U)
    (q : Policy V W) :
    jointAction fine J (r.lift p) q = jointAction coarse J p q := by
  funext t h
  simp only [jointAction, r.lift_observe]

/-- One lifted policy reproduces every prefix of the coarse trajectory,
against every adversary policy and from every initial state. -/
theorem Refinement.trajectory_lift (r : Refinement fine coarse) (p : Policy Z U)
    (q : Policy V W) :
    G.trajectory x₀ (jointAction fine J (r.lift p) q) =
      G.trajectory x₀ (jointAction coarse J p q) := by
  rw [r.jointAction_lift]

variable [AddCommMonoid C]

/-- The same adversary yields identical total costs under the two policies. -/
theorem Refinement.totalCost_lift (r : Refinement fine coarse) (p : Policy Z U)
    (q : Policy V W) :
    G.totalCost x₀ (jointAction fine J (r.lift p) q) =
      G.totalCost x₀ (jointAction coarse J p q) := by
  rw [r.jointAction_lift]

/-- The controller can keep total cost at most `c` against every admissible
adversary policy. The controller must choose one policy for all opponents.

Reference: Bertsekas & Rhodes, *Sufficiently Informative Functions and the
Minimax Feedback Control of Uncertain Dynamic Systems* (1973), §II. -/
def CanGuarantee [LE C] (I : Observation X (U × W) Y) (J : AdversaryObservation X U W V)
    (c : C) : Prop :=
  ∃ p, ∀ q, G.totalCost x₀ (jointAction I J p q) ≤ c

variable {G x₀ J}

/-- Finer controller observations preserve every worst-case cost bound.
The adversary's information and the order of moves stay fixed. No optimum
needs to be attained. -/
theorem Refinement.canGuarantee [LE C] (r : Refinement fine coarse) {c : C}
    (h : G.CanGuarantee x₀ coarse J c) : G.CanGuarantee x₀ fine J c := by
  obtain ⟨p, hp⟩ := h
  refine ⟨r.lift p, fun q => ?_⟩
  rw [r.totalCost_lift]
  exact hp q

section PolicyGame

variable {U W : Type u} {Y Z V : Fin T → Type u}
  (G : DynamicGame T X (U × W) C) (x₀ : X)

/-- The normal form at a fixed initial state. Each player selects a complete
policy before the trajectory is evaluated.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§5.2, p. 221. -/
def policyGame (I : Observation X (U × W) Y) (J : AdversaryObservation X U W V) :
    ZeroSumGame (Policy Y U) (Policy V W) C where
  cost p q := G.totalCost x₀ (jointAction I J p q)

variable [Finite (Policy Y U)] [Nonempty (Policy Y U)]
  [Finite (Policy V W)] [Nonempty (Policy V W)]

/-- For finite nonempty policy spaces a bound is achievable exactly when
it is at least the upper security value. -/
theorem upperValue_le_iff_canGuarantee [LinearOrder C] (I : Observation X (U × W) Y)
    (J : AdversaryObservation X U W V) {c : C} :
    (G.policyGame x₀ I J).upperValue ≤ c ↔ G.CanGuarantee x₀ I J c :=
  (G.policyGame x₀ I J).upperValue_le_iff

/-- Finer observations can only lower the controller's upper security value. -/
theorem Refinement.upperValue_le [Lattice C] [Finite (Policy Z U)] [Nonempty (Policy Z U)]
    {fine : Observation X (U × W) Y} {coarse : Observation X (U × W) Z}
    (J : AdversaryObservation X U W V) (r : Refinement fine coarse) :
    (G.policyGame x₀ fine J).upperValue ≤ (G.policyGame x₀ coarse J).upperValue := by
  classical
  let := Fintype.ofFinite (Policy Y U)
  let := Fintype.ofFinite (Policy Z U)
  let := Fintype.ofFinite (Policy V W)
  refine Finset.le_inf' _ _ fun p _ =>
    Finset.inf'_le_of_le _ (Finset.mem_univ (r.lift p)) ?_
  simp only [policyGame, r.totalCost_lift, le_refl]

end PolicyGame

end

end Lean4Games.DynamicGame

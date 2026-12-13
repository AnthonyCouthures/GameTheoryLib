module

public import Lean4Games.Dynamic.Guarantees

import Mathlib.Tactic.Choose

/-!
# Noiseless messages for invariance

The encoder sees the current state and sends one symbol. The controller
uses only that symbol, with the same decoder at every step. The disturbance
can respond to the decoded action. A symbol can serve several states when
one action protects all of them.
-/

namespace Lean4Games.DynamicGame

@[expose] public section

variable {X U W : Type*} (f : X → U → W → X) (S : Set X) (k : ℕ)

/-- The safe states at which action `u` keeps every successor in `S`. -/
def safeRegion (u : U) : Set X :=
  {x ∈ S | ∀ w, f x u w ∈ S}

/-- A fixed encoder and decoder with `k` messages preserve `S` at each step.
The encoder is defined on the whole state space, including outside `S`.

Reference: Tomar, Rungger & Zamani, *Invariance Feedback Entropy of Uncertain
Control Systems* (2019), §6.2. -/
def CanMaintainWith : Prop :=
  ∃ (encode : X → Fin k) (decode : Fin k → U), ∀ x ∈ S, ∀ w, f x (decode (encode x)) w ∈ S

/-- A memoryless code supplies a safe control at every state of `S`. -/
theorem CanMaintainWith.isControlledInvariant {f : X → U → W → X} {S : Set X} {k : ℕ}
    (h : CanMaintainWith f S k) : IsControlledInvariant f S := by
  obtain ⟨encode, decode, hsafe⟩ := h
  exact fun x hx => ⟨decode (encode x), hsafe x hx⟩

/-- A positive number of messages suffices exactly when the corresponding
actions cover the safe set. Regions may overlap and actions may repeat.
An unused state outside `S` can be assigned any message.

Reference: Tomar, Rungger & Zamani, *Invariance Feedback Entropy of Uncertain
Control Systems* (2019), §§4.1 and 6.2. -/
theorem canMaintainWith_iff_cover (hk : 0 < k) :
    CanMaintainWith f S k ↔ ∃ u : Fin k → U, S ⊆ ⋃ j, safeRegion f S (u j) := by
  constructor
  · rintro ⟨encode, decode, hsafe⟩
    exact ⟨decode, fun x hx => Set.mem_iUnion.mpr ⟨encode x, hx, hsafe x hx⟩⟩
  · rintro ⟨u, hcover⟩
    have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp hk
    have h (x : X) (hx : x ∈ S) : ∃ j, x ∈ safeRegion f S (u j) :=
      Set.mem_iUnion.mp (hcover hx)
    choose! encode he using h
    exact ⟨encode, u, fun x hx => (he x hx).2⟩

/-- Reusing the same encoder and decoder keeps every trajectory safe if
their decoded control preserves the constraint at each step. The message
alphabet, disturbance observations and stage transitions are arbitrary. -/
theorem trajectory_mem_of_invariant_code {T : ℕ} {C M : Type*} {Y : Fin T → Type*}
    (G : DynamicGame T X (U × W) C) {S : Set X} {x₀ : X}
    (encode : X → M) (decode : M → U)
    (h : ∀ t x, x ∈ S → ∀ w, G.transition t x (decode (encode x), w) ∈ S)
    (hx : x₀ ∈ S) (J : AdversaryObservation X U W Y) (q : Policy Y W)
    (s : Fin (T + 1)) :
    (G.trajectory x₀ (jointAction (outputFeedback (fun _ => encode)) J
      (fun _ => decode) q) s).state ∈ S := by
  induction s using Fin.induction with
  | zero => exact hx
  | succ t ih =>
    let play := jointAction (outputFeedback (fun _ => encode)) J (fun _ => decode) q
    let k := G.trajectory x₀ play t.castSucc
    exact h t k.state ih (play t k).2

end

end Lean4Games.DynamicGame

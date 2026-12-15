module

public import GameTheoryLib.Dynamic.Guarantees
public import GameTheoryLib.Dynamic.Invariance

import Mathlib.Tactic.Choose

/-!
# Safety and reachability under state feedback

The controller sees the state and moves first. The disturbance sees the
whole history and the current control. A safe trajectory stays in the
constraint set through the deadline. A trajectory reaching a target only
has to stay safe through arrival.

The backward sets in `Invariance` count remaining moves and match these
state-feedback trajectory guarantees for stationary transitions.
-/

namespace GameTheoryLib.DynamicGame

@[expose] public section

open Invariance

variable {X U W : Type*}

section Trajectories

variable {T : ℕ} {C : Type*} (G : DynamicGame T X (U × W) C) (x₀ : X)

/-- One state policy keeps every trajectory inside `S` from time zero
through the terminal state against every history-dependent response
observing the current control. -/
def CanStaySafe (S : Set X) : Prop :=
  ∃ p : Fin T → X → U, ∀ q : (t : Fin T) → History X (U × W) t × U → W,
    ∀ s, (G.trajectory x₀ (jointAction stateFeedback (controllerFirst fullHistory) p q)
      s).state ∈ S

/-- One state policy forces a visit to a possibly time-dependent target.
The arrival time may depend on the response. Safety includes the arrival
state and imposes no condition on later states. -/
def CanReachSafely (S : Set X) (target : Fin (T + 1) → Set X) : Prop :=
  ∃ p : Fin T → X → U, ∀ q : (t : Fin T) → History X (U × W) t × U → W,
    let path := G.trajectory x₀ (jointAction stateFeedback (controllerFirst fullHistory) p q)
    ∃ τ, (path τ).state ∈ target τ ∧ ∀ s ≤ τ, (path s).state ∈ S

variable [Nonempty U] [Nonempty W]

/-- A backward recursion with a stopping option characterizes exactly the
states from which feedback can force safe arrival. The disturbance observes
the whole history and the current control. No finiteness is required. -/
theorem canReachSafely_iff_of_recursion {S : Set X} {target V : Fin (T + 1) → Set X}
    (hT : V (Fin.last T) = S ∩ target (Fin.last T))
    (step : ∀ t : Fin T, V t.castSucc = S ∩ (target t.castSucc ∪
      controlledPre (fun x u w => G.transition t x (u, w)) (V t.succ))) :
    G.CanReachSafely x₀ S target ↔ x₀ ∈ V 0 := by
  let pre (t : Fin T) := controlledPre (fun x u w => G.transition t x (u, w)) (V t.succ)
  constructor
  · rintro ⟨p, hp⟩
    -- Outside the predecessor, every control has a spoiling response.
    have spoil (t : Fin T) (x : X) (u : U) (hx : x ∉ pre t) :
        ∃ w, G.transition t x (u, w) ∉ V t.succ :=
      not_forall.mp fun h => hx ⟨u, h⟩
    choose! r hr using spoil
    let q := fun (t : Fin T) (z : History X (U × W) t × U) => r t z.1.state z.2
    let path := G.trajectory x₀ (jointAction stateFeedback (controllerFirst fullHistory) p q)
    obtain ⟨τ, hτ, hs⟩ := hp q
    by_contra h₀
    have outside (s : Fin (T + 1)) (h : s ≤ τ) : (path s).state ∉ V s := by
      induction s using Fin.induction with
      | zero => exact h₀
      | succ t ih =>
        have ht := Fin.castSucc_lt_succ.trans_le h
        have hn := ih ht.le
        rw [step t] at hn
        let x := (path t.castSucc).state
        exact hr t x (p t x) fun hx => hn ⟨hs _ ht.le, .inr hx⟩
    have stop (s : Fin (T + 1)) : S ∩ target s ⊆ V s := by
      cases s using Fin.lastCases with
      | last => rw [hT]
      | cast t => rw [step]; exact Set.inter_subset_inter_right S Set.subset_union_left
    exact outside τ le_rfl (stop τ ⟨hs τ le_rfl, hτ⟩)
  · intro h₀
    -- Choose a single control at each time and state before seeing the response.
    have control (t : Fin T) (x : X) (hx : x ∈ pre t) :
        ∃ u, ∀ w, G.transition t x (u, w) ∈ V t.succ := hx
    choose! p hp using control
    refine ⟨p, fun q => ?_⟩
    let path := G.trajectory x₀ (jointAction stateFeedback (controllerFirst fullHistory) p q)
    by_contra miss
    have win (s : Fin (T + 1)) :
        (path s).state ∈ V s ∧ ∀ i ≤ s, (path i).state ∈ S := by
      have safe (i : Fin (T + 1)) : V i ⊆ S := by
        cases i using Fin.lastCases with
        | last => rw [hT]; exact Set.inter_subset_left
        | cast t => rw [step]; exact Set.inter_subset_left
      induction s using Fin.induction with
      | zero =>
        refine ⟨h₀, fun i hi => ?_⟩
        rw [le_antisymm hi (Fin.zero_le i)]
        exact safe 0 h₀
      | succ t ih =>
        have h := ih.1
        rw [step t] at h
        have hpre := h.2.resolve_left fun hd => miss ⟨t.castSucc, hd, ih.2⟩
        let k := path t.castSucc
        have hn : (path t.succ).state ∈ V t.succ :=
          hp t k.state hpre (q t (k, p t k.state))
        refine ⟨hn, fun i hi => ?_⟩
        rcases hi.lt_or_eq with hi | rfl
        · exact ih.2 i (Fin.le_castSucc_iff.mpr hi)
        · exact safe _ hn
    obtain ⟨h, hs⟩ := win (Fin.last T)
    rw [hT] at h
    exact miss ⟨Fin.last T, h.2, hs⟩

variable {f : X → U → W → X} {S D : Set X}
  (hf : ∀ t x u w, G.transition t x (u, w) = f x u w)

include hf

/-- The reachability iteration allows arrival at any time up to the
deadline, including time zero. With a safe target this is precisely the
state-feedback guarantee on the forward trajectory. -/
theorem mem_reachSet_iff (hD : D ⊆ S) :
    x₀ ∈ reachSet f S D T ↔ G.CanReachSafely x₀ S (fun _ => D) := by
  symm
  apply G.canReachSafely_iff_of_recursion x₀ (V := fun s => reachSet f S D s.rev.val)
  · simp only [Fin.rev_last, Fin.val_zero, reachSet_zero, Set.inter_eq_self_of_subset_right hD]
  · intro t
    simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ, Fin.val_castSucc, reachSet_succ,
      Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_right hD, hf]

/-- Membership in the safety iteration means one state policy keeps every
trajectory safe from time zero through the terminal state.

Reference: Blanchini & Miani, *Set-Theoretic Methods in Control* (2nd ed.), §5.1. -/
theorem mem_safetySet_iff :
    x₀ ∈ safetySet f S T ↔ G.CanStaySafe x₀ S := by
  let target (s : Fin (T + 1)) := if s = Fin.last T then S else ∅
  have h : G.CanReachSafely x₀ S target ↔ x₀ ∈ safetySet f S T := by
    apply G.canReachSafely_iff_of_recursion x₀ (V := fun s => safetySet f S s.rev.val)
    · simp [target]
    · intro t
      simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.val_succ, Fin.val_castSucc,
        safetySet_succ, target, ite_eq_right (Fin.castSucc_lt_last t).ne, Set.empty_union, hf]
  rw [← h]
  refine exists_congr fun p => forall_congr' fun q => ?_
  constructor
  · rintro ⟨τ, hτ, hs⟩ s
    have he : τ = Fin.last T := by
      by_contra hne
      simp [target, hne] at hτ
    exact hs s (he.symm ▸ Fin.le_last s)
  · intro hs
    exact ⟨Fin.last T, by simpa [target] using hs (Fin.last T), fun s _ => hs s⟩

end Trajectories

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

end GameTheoryLib.DynamicGame

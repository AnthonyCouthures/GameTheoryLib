module

public import GameTheoryLib.Dynamic.Defs

/-!
# Observations and policies

An observation selects the information available at each decision time.
The signal type can grow with the history. A decoder from a finer signal
to a coarser one lets the controller run any policy for the coarser signal.
-/

namespace GameTheoryLib.DynamicGame

@[expose] public section

variable {T : ℕ} {X A U : Type*} {Y Z V : Fin T → Type*}

/-- The signal a player receives from the history before choosing an action.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§5.2, Definition 5.1. -/
abbrev Observation (X A : Type*) (Y : Fin T → Type*) :=
  (t : Fin T) → History X A t → Y t

/-- A deterministic action for each time and observed signal.

Reference: Bertsekas & Rhodes, *Sufficiently Informative Functions and the
Minimax Feedback Control of Uncertain Dynamic Systems* (1973), §II. -/
abbrev Policy (Y : Fin T → Type*) (U : Type*) := (t : Fin T) → Y t → U

/-- With the initial state fixed, an open-loop plan uses only time. -/
def openLoop : Observation X A (fun _ : Fin T => Unit) :=
  fun _ _ => ()

/-- State feedback observes the current state at each decision. -/
def stateFeedback : Observation X A (fun _ : Fin T => X) :=
  fun _ h => h.state

/-- Output feedback observes the current reading of a time-varying sensor. -/
def outputFeedback (sensor : (t : Fin T) → X → Y t) : Observation X A Y :=
  fun t h => sensor t h.state

/-- History-dependent policies can use the current state and every earlier
state and joint action. -/
def fullHistory : Observation X A (fun t : Fin T => History X A t) :=
  fun _ h => h

/-- A refinement recovers the coarse signal from the fine one at each
time, uniformly over all histories. -/
structure Refinement (fine : Observation X A Y) (coarse : Observation X A Z) where
  /-- Decode a fine signal without access to the underlying history. -/
  decode : (t : Fin T) → Y t → Z t
  /-- The decoded signal agrees with the original observation. -/
  decode_observe : ∀ t h, decode t (fine t h) = coarse t h

namespace Refinement

variable {fine : Observation X A Y} {coarse : Observation X A Z}

/-- Successive losses of information compose in the order of the decoders. -/
def trans {other : Observation X A V} (r : Refinement fine coarse)
    (s : Refinement coarse other) : Refinement fine other where
  decode t := s.decode t ∘ r.decode t
  decode_observe t h := by rw [Function.comp_apply, r.decode_observe, s.decode_observe]

/-- Run a coarse policy on the decoded signal. -/
def lift (r : Refinement fine coarse) (p : Policy Z U) : Policy Y U :=
  fun t => p t ∘ r.decode t

@[simp]
theorem lift_observe (r : Refinement fine coarse) (p : Policy Z U)
    (t : Fin T) (h : History X A t) : r.lift p t (fine t h) = p t (coarse t h) :=
  congrArg (p t) (r.decode_observe t h)

end Refinement

/-- Any observation permits a time-only plan by ignoring the signal. -/
def refinesOpenLoop (I : Observation X A Y) : Refinement I openLoop where
  decode _ _ := ()
  decode_observe _ _ := rfl

/-- A controller observing the state can evaluate any current-state sensor. -/
def stateRefinesOutput (sensor : (t : Fin T) → X → Y t) :
    Refinement (stateFeedback (A := A)) (outputFeedback sensor) where
  decode := sensor
  decode_observe _ _ := rfl

/-- Any causal observation can be read from the full history. -/
def historyRefines (I : Observation X A Y) : Refinement fullHistory I where
  decode := I
  decode_observe _ _ := rfl

end

end GameTheoryLib.DynamicGame

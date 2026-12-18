module

public import GameTheoryLib.ExtensiveForm.Kuhn
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import Mathlib.Tactic.NormNum

/-!
# A player who forgets the first choice

One player chooses between two actions twice and earns one when the choices
match. At the second decision the first choice is forgotten, so both
continuations lie in one information set. A lottery on the two constant plans
always matches. No behavioral strategy has the same terminal law, although no
history meets an information set twice.
-/

namespace GameTheoryLib.Examples.ImperfectRecall

@[expose] public section

open Convexity

/-- The first decision is information set `false` and the second is `true`.
Both offer two actions. -/
abbrev info : InformationSets Unit where
  label _ := Bool
  action _ _ := Bool

/-- The second decision after first choice `a`. The label does not depend on `a`. -/
noncomputable def second (a : Bool) : GameTree info :=
  .decision () true fun c => .terminal fun _ => if c = a then 1 else 0

/-- The player chooses twice and is paid one for matching choices. -/
noncomputable abbrev game : ExtensiveGame Unit where
  info := info
  tree := .decision () false second
  occurs := by
    rintro ⟨⟩ (_ | _)
    · exact Or.inl rfl
    · exact Or.inr ⟨false, Or.inl rfl⟩

/-- The terminal history with first choice `a` and second choice `c`. -/
def leaf (a c : Bool) : game.Leaf := ⟨a, c, PUnit.unit⟩

/-- The lottery that plays each of the two constant plans with probability one half. -/
noncomputable def matching : MixedStrategy (game.Strategy ()) :=
  (StdSimplex.barycenter : MixedStrategy Bool).map fun c _ => c

/-- The second information set is reached with two different records. -/
theorem not_perfectRecall : ¬ game.PerfectRecall () := by
  intro h
  have h₁ : game.tree.Experience () true [] [⟨false, false⟩] :=
    Or.inr ⟨false, Or.inl ⟨rfl, rfl⟩⟩
  have h₂ : game.tree.Experience () true [] [⟨false, true⟩] :=
    Or.inr ⟨true, Or.inl ⟨rfl, rfl⟩⟩
  have key := congrArg (fun e : List (info.Move ()) => e.map fun x => (x.2 : Bool))
    (h true _ _ h₁ h₂)
  exact absurd (key : [false] = [true]) (by decide)

/-- Each information set is met once on every history. -/
theorem noAbsentMindedness : game.NoAbsentMindedness () := by
  refine fun a => ⟨fun _ h => ?_, fun c => ⟨fun _ h => h, trivial⟩⟩
  obtain h | ⟨_, h⟩ := h
  · exact Bool.false_ne_true (congrArg (fun x : Σ j, info.label j => (x.2 : Bool)) h)
  · exact h

/-- The player's own choices follow a history with the product of the two
local probabilities. -/
theorem realization_leaf (i : Unit) (β : game.BehavioralStrategy i) (a c : Bool) :
    game.tree.realization i β (leaf a c) = (β false).weights a * (β true).weights c := by
  change game.info.localWeight i β i false a * (game.info.localWeight i β i true c * 1) = _
  rw [game.info.localWeight_self, game.info.localWeight_self, mul_one]

/-- Local randomization chooses the two actions independently. -/
theorem behavioralOutcome_weights (β : game.BehavioralProfile) (a c : Bool) :
    (game.behavioralOutcome β).weights (leaf a c) =
      (β () false).weights a * (β () true).weights c := by
  rw [ExtensiveGame.behavioralOutcome, GameTree.behavioralOutcome_weights, Fintype.prod_unique,
    realization_leaf]
  exact one_mul _

/-- Averaging against the lottery weighs the two constant plans equally. -/
theorem iConvexComb_matching (f : game.Strategy () → ℝ) :
    matching.iConvexComb f = (f (fun _ => false) + f fun _ => true) / 2 := by
  rw [matching, iConvexComb_map, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp only [StdSimplex.weights_barycenter_apply, Fintype.sum_bool, Fintype.card_bool,
    smul_eq_mul]
  ring

/-- The lottery puts mass one half on each of the two matching histories. -/
theorem mixedOutcome_weights (a c : Bool) :
    (game.mixedOutcome fun _ => matching).weights (leaf a c) = if a = c then 1 / 2 else 0 := by
  rw [game.mixedOutcome_weights_eq_prod, Fintype.prod_unique, iConvexComb_matching,
    realization_leaf, realization_leaf]
  change 1 * _ = _
  cases a <;> cases c <;> norm_num [InformationSets.toBehavioral, Finsupp.single_apply]

/-- No behavioral strategy has the terminal law of the lottery on the two
constant plans.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 6.8. -/
theorem behavioralOutcome_ne_mixedOutcome (β : game.BehavioralProfile) :
    game.behavioralOutcome β ≠ game.mixedOutcome fun _ => matching := by
  intro h
  have w (a c : Bool) := congrArg (fun p : MixedStrategy game.Leaf => p.weights (leaf a c)) h
  simp only [behavioralOutcome_weights, mixedOutcome_weights] at w
  have hft := w false true
  have hff := w false false
  have htt := w true true
  have hzero : (β () false).weights false = 0 ∨ (β () true).weights true = 0 := by
    simpa using hft
  rcases hzero with h0 | h0
  · rw [h0, zero_mul] at hff
    norm_num at hff
  · rw [h0, mul_zero] at htt
    norm_num at htt

/-- The conclusion of Kuhn's theorem fails for the forgetful player. -/
theorem not_exists_realizationEquivalent :
    ¬ ∃ β, game.RealizationEquivalent () matching β := by
  rintro ⟨β, hβ⟩
  exact behavioralOutcome_ne_mixedOutcome (fun _ => β)
    (game.behavioralOutcome_eq_mixedOutcome fun _ => hβ)

end

end GameTheoryLib.Examples.ImperfectRecall

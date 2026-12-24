module

public import GameTheoryLib.NormalForm.Potential.Ordinal
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Order.Defs.LinearOrder

import GameTheoryLib.NormalForm.Potential.Exact
import Mathlib.Algebra.Order.Ring.Int

/-!
# Exact, ordinal, and generalized ordinal potentials differ

Two two-by-two games separate the three classes. A variant of the prisoner's dilemma
has an ordinal potential and no exact one. In the second game one player is indifferent
at one point. This closes a weak improvement cycle, so there is no ordinal potential,
although a generalized ordinal potential exists.
-/

namespace GameTheoryLib.Examples.PotentialClasses

@[expose] public section

/-- A two-by-two game from the payoff tables of the player `false`, who picks the
first argument, and the player `true`, who picks the second. -/
def tableGame (u v : Bool → Bool → ℤ) : StrategicGame Bool ℤ where
  strategy _ := Bool
  payoff σ i := if i then v (σ false) (σ true) else u (σ false) (σ true)

/-- Defecting (`true`) is always strictly better, by amounts that do not match. -/
def dilemma : StrategicGame Bool ℤ :=
  tableGame (fun x y => if x then (if y then -4 else 0) else (if y then -9 else -1))
    (fun x y => if x then (if y then -5 else -8) else (if y then 0 else -2))

/-- Counting the players who defect gives an ordinal potential.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Example 2.3. -/
theorem dilemma_isOrdinalPotential :
    dilemma.IsOrdinalPotential fun σ : Bool → Bool => (σ false).toNat + (σ true).toNat := by
  intro σ i a
  change Bool → Bool at σ
  change Bool at a
  cases i <;> cases a <;> cases h₀ : σ false <;> cases h₁ : σ true <;>
    simp [dilemma, tableGame, h₀, h₁]

/-- The four-cycle test fails, so no potential matches the payoff changes exactly. -/
theorem dilemma_not_isExactPotentialGame : ¬ dilemma.IsExactPotentialGame := by
  intro h
  have hc := StrategicGame.isExactPotentialGame_iff_four_cycle.mp h
    (fun _ => false) false true (by decide) true true
  simp [dilemma, tableGame] at hc

/-- The player `true` is indifferent when the player `false` picks `false`. -/
def indifference : StrategicGame Bool ℤ :=
  tableGame (fun x y => if x = y then 4 else 3) (fun x y => if x && !y then 4 else 3)

/-- A function that increases along every strict improvement.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Example 2.4. -/
theorem indifference_isGeneralizedOrdinalPotential :
    indifference.IsGeneralizedOrdinalPotential fun σ : Bool → Bool =>
      if σ false then (if σ true then 1 else 2) else (if σ true then 0 else 3) := by
  rintro σ _ ⟨i, a, rfl, h⟩
  change Bool → Bool at σ
  change Bool at a
  revert h
  cases i <;> cases a <;> cases h₀ : σ false <;> cases h₁ : σ true <;>
    simp [indifference, tableGame, h₀, h₁]

/-- The profile in which the players `false` and `true` pick `x` and `y`. -/
private def pair (x y : Bool) : Bool → Bool := fun i => if i then y else x

private theorem deviate_pair_false (x y a : Bool) :
    pair a y = Function.update (pair x y) false a := by
  funext i; cases i <;> rfl

private theorem deviate_pair_true (x y a : Bool) :
    pair x a = Function.update (pair x y) true a := by
  funext i; cases i <;> rfl

/-- The indifferent move closes a weak improvement cycle, so no linear order carries an
ordinal potential. -/
theorem indifference_not_isOrdinalPotentialGame {V : Type*} [LinearOrder V] :
    ¬ indifference.IsOrdinalPotentialGame V := by
  rintro ⟨Φ, hΦ⟩
  refine hΦ.hasNoWeakImprovementCycle (pair true false) (pair false false)
    ⟨false, false, deviate_pair_false _ _ _, by decide⟩ ?_
  have h₁ : indifference.WeaklyImproves (pair false false) (pair false true) :=
    ⟨true, true, deviate_pair_true _ _ _, by decide⟩
  have h₂ : indifference.WeaklyImproves (pair false true) (pair true true) :=
    ⟨false, true, deviate_pair_false _ _ _, by decide⟩
  have h₃ : indifference.WeaklyImproves (pair true true) (pair true false) :=
    ⟨true, false, deviate_pair_true _ _ _, by decide⟩
  exact ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃

end

end GameTheoryLib.Examples.PotentialClasses

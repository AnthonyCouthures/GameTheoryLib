module

public import GameTheoryLib.ExtensiveForm.BackwardInduction
public import GameTheoryLib.NormalForm.ZeroSum.SaddlePoint

/-!
# Saddle values in game trees

Column's expected payoff is the cost minimized by Row. In a zero-sum tree
backward induction realizes both pure security bounds at every node.
-/

namespace GameTheoryLib.GameTree

@[expose] public section

open TwoPlayer

variable {I : InformationSets TwoPlayer} {t r : GameTree I}

/-- The two players have opposite payoffs at each terminal history. -/
def IsZeroSum (t : GameTree I) : Prop :=
  ∀ z, t.payoff z col = -t.payoff z row

/-- Opposite payoffs persist after every history. -/
theorem IsZeroSum.subtree (hz : t.IsZeroSum) (p : Path t r) : r.IsZeroSum := by
  induction p with
  | root => exact hz
  | chance b _ ih => exact ih fun z => hz ⟨b, z⟩
  | decision a _ ih => exact ih fun z => hz ⟨a, z⟩

/-- Chance averaging preserves the zero-sum identity. -/
theorem IsZeroSum.expectedPayoff_col (hz : t.IsZeroSum) (s : I.Profile) :
    t.expectedPayoff s col = -t.expectedPayoff s row := by
  rw [expectedPayoff_eq, expectedPayoff_eq]
  unfold IsZeroSum at hz
  simp only [Convexity.iConvexComb_eq_sum, Finsupp.sum, hz, smul_neg, Finset.sum_neg_distrib]

/-- Assemble the two contingency plans on the original information sets. -/
def plans (x : I.Strategy row) (y : I.Strategy col) : I.Profile
  | .row => x
  | .col => y

/-- Cost-form reduction of a subtree, with Column's payoff as Row's cost. -/
noncomputable def toZeroSum (t : GameTree I) : ZeroSumGame (I.Strategy row) (I.Strategy col) ℝ where
  cost x y := t.expectedPayoff (plans x y) col

@[simp]
theorem toZeroSum_cost (t : GameTree I) (s : I.Profile) :
    t.toZeroSum.cost (s row) (s col) = t.expectedPayoff s col := by
  have he : plans (s row) (s col) = s := by funext i; cases i <;> rfl
  change t.expectedPayoff (plans _ _) col = _
  rw [he]

/-- Nash in a zero-sum continuation is precisely a pure saddle in cost form. -/
theorem IsZeroSum.isSaddlePoint_iff (hz : t.IsZeroSum) (s : I.Profile) :
    t.toZeroSum.IsSaddlePoint (s row) (s col) ↔ t.IsNashEquilibrium s := by
  have hrow (x : I.Strategy row) :
      t.toZeroSum.cost x (s col) = -t.expectedPayoff (Function.update s row x) row := by
    rw [← hz.expectedPayoff_col, ← toZeroSum_cost]
    rfl
  have hcol (y : I.Strategy col) :
      t.toZeroSum.cost (s row) y = t.expectedPayoff (Function.update s col y) col := by
    rw [← toZeroSum_cost]
    rfl
  rw [ZeroSumGame.isSaddlePoint_iff, toZeroSum_cost]
  simp only [hrow, hcol]
  constructor
  · rintro ⟨hx, hy⟩ (_ | _) d
    · exact neg_le_neg_iff.mp ((hz.expectedPayoff_col s).symm.trans_le (hx d))
    · exact hy d
  · intro hn
    refine ⟨fun x => ?_, hn col⟩
    rw [hz.expectedPayoff_col]
    exact neg_le_neg (hn row x)

/-- A single backward-induction profile supplies a pure saddle after every
history in a perfect-information zero-sum game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 7.9. -/
theorem IsZeroSum.backwardInduction_saddle (hz : t.IsZeroSum) (ht : t.PerfectInformation)
    (p : Path t r) :
    r.toZeroSum.IsSaddlePoint (t.backwardInduction row) (t.backwardInduction col) :=
  ((hz.subtree p).isSaddlePoint_iff _).mpr (ht.isSubgamePerfect p (ht.isSubgame p))

/-- The lower and upper pure security values both equal the folded payoff
to Column in this continuation.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Theorem 2.2. -/
theorem IsZeroSum.backwardInduction_values (hz : t.IsZeroSum) (ht : t.PerfectInformation)
    (p : Path t r) :
    r.toZeroSum.lowerValue = r.backwardValue col ∧
      r.toZeroSum.upperValue = r.backwardValue col := by
  have hv := (hz.backwardInduction_saddle ht p).values_eq
  rw [toZeroSum_cost, (ht.followsBackwardInduction.subtree p).expectedPayoff]
    at hv
  exact hv

/-- The same cost is the negative of Row's backward-induction payoff. -/
theorem IsZeroSum.backwardValue_col (hz : t.IsZeroSum) (ht : t.PerfectInformation) :
    t.backwardValue col = -t.backwardValue row := by
  have hs := ht.followsBackwardInduction
  rw [← hs.expectedPayoff, ← hs.expectedPayoff, hz.expectedPayoff_col]

end

end GameTheoryLib.GameTree

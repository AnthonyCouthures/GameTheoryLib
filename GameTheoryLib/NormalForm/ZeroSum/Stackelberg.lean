module

public import GameTheoryLib.NormalForm.Stackelberg
public import GameTheoryLib.NormalForm.ZeroSum.SaddlePoint

/-!
# A minimizing leader and the upper security value

In a zero-sum game the follower observes the minimizing player's commitment
and chooses a column of maximum cost in that row. Ties leave the cost unchanged.
The leader therefore secures the upper value even when there is no pure saddle.
-/

namespace GameTheoryLib.ZeroSumGame

public section

universe u v w

variable {U : Type u} {W : Type v} {C : Type w} (G : ZeroSumGame U W C)

/-- Every row maximizer satisfies both tie rules because all maximizers
give the leader the same payoff. -/
theorem isStackelbergResponse_iff [PartialOrder C] [Neg C] (rule : TieBreaking) (u : U) (w : W) :
    G.toTwoPlayerGame.IsStackelbergResponse rule u w ↔ ∀ y, G.cost u y ≤ G.cost u w := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  have heq (y : W) (hy : G.toTwoPlayerGame.IsFollowerBestResponse u y) :
      G.toTwoPlayerGame.payoff₁ u y = G.toTwoPlayerGame.payoff₁ u w :=
    congrArg Neg.neg (le_antisymm (h y) (hy w))
  cases rule with
  | optimistic => exact fun y hy => (heq y hy).le
  | pessimistic => exact fun y hy => (heq y hy).ge

variable [AddGroup C] [LinearOrder C] [AddLeftMono C] [AddRightMono C]
  [Finite U] [Nonempty U] [Finite W] [Nonempty W]

/-- A Stackelberg outcome for the minimizing leader is exactly a row maximum
whose cost equals the upper security value. No pure saddle or unique reply is needed.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §§2.2 and 3.6. -/
theorem isStackelbergEquilibrium_iff (rule : TieBreaking) (u : U) (w : W) :
    G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w ↔
      (∀ y, G.cost u y ≤ G.cost u w) ∧ G.cost u w = G.upperValue := by
  constructor
  · intro h
    have hw := (G.isStackelbergResponse_iff rule u w).mp h.1
    obtain ⟨x, hx⟩ := G.exists_cost_le_upperValue
    obtain ⟨y, _, hxy⟩ := h.2 x
    exact ⟨hw, le_antisymm ((le_of_neg_le_neg hxy).trans (hx y))
      (G.upperValue_le_iff.mpr ⟨u, hw⟩)⟩
  · rintro ⟨hw, heq⟩
    refine ⟨(G.isStackelbergResponse_iff rule u w).mpr hw, fun x => ?_⟩
    obtain ⟨y, hy⟩ := G.toTwoPlayerGame.exists_isStackelbergResponse rule x
    have hx : G.upperValue ≤ G.cost x y := G.upperValue_le_iff.mpr ⟨x, hy.1⟩
    exact ⟨y, hy, neg_le_neg_iff.mpr (heq.le.trans hx)⟩

/-- The minimizing leader maximizes negative cost, so the optimal payoff
is the negative of the upper value under either tie rule.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §§2.2 and 3.6. -/
theorem stackelbergValue_eq_neg_upperValue (rule : TieBreaking) :
    G.toTwoPlayerGame.stackelbergValue rule = -G.upperValue := by
  obtain ⟨u, w, h⟩ := G.toTwoPlayerGame.exists_isStackelbergEquilibrium rule
  rw [← h.payoff_eq_stackelbergValue]
  exact congrArg Neg.neg ((G.isStackelbergEquilibrium_iff rule u w).mp h).2

end

end GameTheoryLib.ZeroSumGame

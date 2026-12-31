module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Basic.ExistsUnique
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Stackelberg equilibria and the value of commitment

The row player commits first. The column player observes the row and maximizes
the column payoff. The tie rule compares row payoffs only among column best
responses. The leader can commit to the row of a pure Nash equilibrium; if the
follower has a unique best response there, this reproduces the Nash payoff.
Finite nonempty action types ensure that both tie rules attain an optimum.
-/

namespace GameTheoryLib

@[expose] public section

/-- How the follower resolves a tie between actions that maximize their own payoff. -/
inductive TieBreaking where
  /-- Choose a best response most favorable to the leader. -/
  | optimistic
  /-- Choose a best response least favorable to the leader. -/
  | pessimistic

namespace TwoPlayerGame

universe u v w

section Defs

variable {A : Type u} {B : Type v} {U : Type w} [LE U] (G : TwoPlayerGame A B U)

/-- After observing row `a`, the follower cannot improve on column `b`.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Definition 3.26. -/
def IsFollowerBestResponse (a : A) (b : B) : Prop :=
  ∀ b', G.payoff₂ a b' ≤ G.payoff₂ a b

/-- A follower best response that realizes the chosen extreme of the leader's
payoff among all best responses to the same commitment. -/
def IsStackelbergResponse (rule : TieBreaking) (a : A) (b : B) : Prop :=
  G.IsFollowerBestResponse a b ∧
    match rule with
    | .optimistic => ∀ b', G.IsFollowerBestResponse a b' → G.payoff₁ a b' ≤ G.payoff₁ a b
    | .pessimistic => ∀ b', G.IsFollowerBestResponse a b' → G.payoff₁ a b ≤ G.payoff₁ a b'

/-- The follower obeys the rule at the chosen row. Each row has a response
under that same rule giving the leader at most the equilibrium payoff.
For the pessimistic rule this realizes the leader's guaranteed payoff.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Definitions 3.27–3.28. -/
def IsStackelbergEquilibrium (rule : TieBreaking) (a : A) (b : B) : Prop :=
  G.IsStackelbergResponse rule a b ∧
    ∀ a', ∃ b', G.IsStackelbergResponse rule a' b' ∧ G.payoff₁ a' b' ≤ G.payoff₁ a b

end Defs

variable {A : Type u} {B : Type v} {U : Type w} {G : TwoPlayerGame A B U}
  {rule : TieBreaking} {a x : A} {b y : B}

/-- Two responses to the same commitment under the same rule are equally
good for the leader, even if the follower still has several choices. -/
theorem IsStackelbergResponse.payoff_le [LE U] (h : G.IsStackelbergResponse rule a b)
    (h' : G.IsStackelbergResponse rule a y) : G.payoff₁ a b ≤ G.payoff₁ a y := by
  cases rule with
  | optimistic => exact h'.2 b h.1
  | pessimistic => exact h.2 y h'.1

section Preorder

variable [Preorder U]

/-- A unique best response satisfies either tie rule. -/
theorem IsFollowerBestResponse.isStackelbergResponse (h : G.IsFollowerBestResponse a b)
    (hu : ∃! y, G.IsFollowerBestResponse a y) (rule : TieBreaking) :
    G.IsStackelbergResponse rule a b := by
  refine ⟨h, ?_⟩
  cases rule <;> intro y hy <;> rw [hu.unique hy h]

/-- No commitment paired with a response under the same rule can beat
the leader's equilibrium payoff. -/
theorem IsStackelbergEquilibrium.payoff_le (h : G.IsStackelbergEquilibrium rule a b)
    (hr : G.IsStackelbergResponse rule x y) : G.payoff₁ x y ≤ G.payoff₁ a b := by
  obtain ⟨z, hz, hle⟩ := h.2 x
  exact (hr.payoff_le hz).trans hle

/-- Optimistic commitment does at least as well as any pair in which the
follower best responds, including a pure Nash equilibrium. -/
theorem IsStackelbergEquilibrium.payoff_le_of_optimistic
    (h : G.IsStackelbergEquilibrium .optimistic a b) (hy : G.IsFollowerBestResponse x y) :
    G.payoff₁ x y ≤ G.payoff₁ a b := by
  obtain ⟨z, hz, hle⟩ := h.2 x
  exact (hz.2 y hy).trans hle

/-- Committing to the Nash row reproduces its outcome when the follower's
best response there is unique. Other rows may have ties.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Proposition 3.16. -/
theorem IsStackelbergEquilibrium.nash_payoff_le {A B : Type u} {G : TwoPlayerGame A B U}
    {a x : A} {b y : B} (h : G.IsStackelbergEquilibrium rule a b)
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile x y))
    (hu : ∃! z, G.IsFollowerBestResponse x z) : G.payoff₁ x y ≤ G.payoff₁ a b := by
  have hy : G.IsFollowerBestResponse x y := ((G.isNashEquilibrium_iff x y).mp hn).2
  exact h.payoff_le (hy.isStackelbergResponse hu rule)

end Preorder

/-- The leader's payoff is independent of the equilibrium chosen under a fixed rule.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Remark 3.17. -/
theorem IsStackelbergEquilibrium.payoff_eq [PartialOrder U]
    (h : G.IsStackelbergEquilibrium rule a b) (h' : G.IsStackelbergEquilibrium rule x y) :
    G.payoff₁ a b = G.payoff₁ x y :=
  le_antisymm (h'.payoff_le h.1) (h.payoff_le h'.1)

variable [LinearOrder U] [Finite B] [Nonempty B]

/-- First maximize the follower payoff, then optimize the leader payoff
over the nonempty set of best responses. Only the column type must be finite. -/
theorem exists_isStackelbergResponse (G : TwoPlayerGame A B U) (rule : TieBreaking) (a : A) :
    ∃ b, G.IsStackelbergResponse rule a b := by
  let replies := {b | G.IsFollowerBestResponse a b}
  have h : replies.Nonempty := Finite.exists_max (G.payoff₂ a)
  cases rule with
  | optimistic => exact Set.exists_max_image replies (G.payoff₁ a) replies.toFinite h
  | pessimistic => exact Set.exists_min_image replies (G.payoff₁ a) replies.toFinite h

variable [Finite A] [Nonempty A]

/-- Every finite nonempty game has a pure Stackelberg equilibrium under
either tie rule. Choose a response in each row and maximize the resulting payoff.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Theorem 3.3. -/
theorem exists_isStackelbergEquilibrium (G : TwoPlayerGame A B U) (rule : TieBreaking) :
    ∃ a b, G.IsStackelbergEquilibrium rule a b := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice (G.exists_isStackelbergResponse rule)
  obtain ⟨a, ha⟩ := Finite.exists_max (fun x => G.payoff₁ x (f x))
  exact ⟨a, f a, hf a, fun x => ⟨f x, hf x, ha x⟩⟩

/-- The optimal pure commitment payoff, evaluated at any equilibrium for the given rule. -/
noncomputable def stackelbergValue (G : TwoPlayerGame A B U) (rule : TieBreaking) : U :=
  let h := G.exists_isStackelbergEquilibrium rule
  G.payoff₁ h.choose h.choose_spec.choose

/-- Every equilibrium realizes the value of its tie rule. -/
theorem IsStackelbergEquilibrium.payoff_eq_stackelbergValue
    (h : G.IsStackelbergEquilibrium rule a b) : G.payoff₁ a b = G.stackelbergValue rule :=
  h.payoff_eq (G.exists_isStackelbergEquilibrium rule).choose_spec.choose_spec

/-- Under optimism a target payoff is attainable exactly when some
commitment and one of its best replies give the leader at least that much. -/
theorem le_optimisticValue_iff (G : TwoPlayerGame A B U) {v : U} :
    v ≤ G.stackelbergValue .optimistic ↔
      ∃ a b, G.IsFollowerBestResponse a b ∧ v ≤ G.payoff₁ a b := by
  obtain ⟨a, b, h⟩ := G.exists_isStackelbergEquilibrium .optimistic
  rw [← h.payoff_eq_stackelbergValue]
  constructor
  · exact fun hv => ⟨a, b, h.1.1, hv⟩
  · rintro ⟨x, y, hy, hv⟩
    exact hv.trans (h.payoff_le_of_optimistic hy)

/-- Under pessimism a target payoff is attainable exactly when one commitment
guarantees it against every follower best reply.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Definition 3.27. -/
theorem le_pessimisticValue_iff (G : TwoPlayerGame A B U) {v : U} :
    v ≤ G.stackelbergValue .pessimistic ↔
      ∃ a, ∀ b, G.IsFollowerBestResponse a b → v ≤ G.payoff₁ a b := by
  obtain ⟨a, b, h⟩ := G.exists_isStackelbergEquilibrium .pessimistic
  rw [← h.payoff_eq_stackelbergValue]
  constructor
  · exact fun hv => ⟨a, fun y hy => hv.trans (h.1.2 y hy)⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, hle⟩ := h.2 x
    exact (hx y hy.1).trans hle

/-- Either tie rule gives the leader at least the payoff at any pure Nash
equilibrium with a unique follower best response to its row.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Proposition 3.16. -/
theorem nash_payoff_le_stackelbergValue {A B : Type u} [Finite A] [Nonempty A]
    [Finite B] [Nonempty B] {G : TwoPlayerGame A B U} {x : A} {y : B} (rule : TieBreaking)
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile x y))
    (hu : ∃! z, G.IsFollowerBestResponse x z) : G.payoff₁ x y ≤ G.stackelbergValue rule := by
  obtain ⟨a, b, h⟩ := G.exists_isStackelbergEquilibrium rule
  exact (h.nash_payoff_le hn hu).trans_eq h.payoff_eq_stackelbergValue

/-- Under optimism the Nash payoff bound holds even if the follower is indifferent. -/
theorem nash_payoff_le_optimisticValue {A B : Type u} [Finite A] [Nonempty A]
    [Finite B] [Nonempty B] {G : TwoPlayerGame A B U} {x : A} {y : B}
    (hn : G.toStrategicGame.IsNashEquilibrium (G.profile x y)) :
    G.payoff₁ x y ≤ G.stackelbergValue .optimistic :=
  G.le_optimisticValue_iff.mpr ⟨x, y, ((G.isNashEquilibrium_iff x y).mp hn).2, le_rfl⟩

/-- Optimistic tie-breaking can only increase the leader's optimal payoff. -/
theorem pessimisticValue_le_optimisticValue (G : TwoPlayerGame A B U) :
    G.stackelbergValue .pessimistic ≤ G.stackelbergValue .optimistic := by
  obtain ⟨a, b, h⟩ := G.exists_isStackelbergEquilibrium .pessimistic
  exact G.le_optimisticValue_iff.mpr ⟨a, b, h.1.1, h.payoff_eq_stackelbergValue.ge⟩

/-- If each row has a unique follower best response, tie-breaking leaves
the optimal leader payoff unchanged.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Remark 3.18. -/
theorem pessimisticValue_eq_optimisticValue
    (hu : ∀ a, ∃! b, G.IsFollowerBestResponse a b) :
    G.stackelbergValue .pessimistic = G.stackelbergValue .optimistic := by
  obtain ⟨a, b, hb, hv⟩ := G.le_optimisticValue_iff.mp le_rfl
  refine le_antisymm G.pessimisticValue_le_optimisticValue
    (G.le_pessimisticValue_iff.mpr ⟨a, fun y hy => ?_⟩)
  rw [(hu a).unique hy hb]
  exact hv

end TwoPlayerGame

end

end GameTheoryLib

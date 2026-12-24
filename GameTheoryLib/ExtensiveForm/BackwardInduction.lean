module

public import GameTheoryLib.ExtensiveForm.Subgame

public import Mathlib.Data.Fintype.Lattice

/-!
# Backward induction

Fold the tree by selecting a maximizing action at each decision and averaging
at chance nodes. Perfect information makes the resulting prescriptions
consistent as one profile. Optimality holds against changes of entire plans.
-/

namespace GameTheoryLib

@[expose] public section

open MathlibExtras

universe u v w

variable {N : Type u} {I : InformationSets.{u, v, w} N}

namespace GameTree

variable {t r : GameTree I}

/-- In a perfect-information tree a label determines the continuation menu. -/
theorem PerfectInformation.unique_decision (ht : t.PerfectInformation)
    {i : N} {h : I.label i} {f g : I.action i h → GameTree I}
    (p : Path t (.decision i h f)) (q : Path t (.decision i h g)) : f = g := by
  induction t with
  | terminal => cases p
  | chance l next ih =>
    cases p with
    | chance a p =>
      cases q with
      | chance b q =>
        have hba := ht.1 a (p.occurs (Or.inl rfl)) (q.occurs (Or.inl rfl))
        subst b
        exact ih a (ht.2 a) p q
  | decision j k next ih =>
    cases p with
    | root =>
      cases q with
      | root => rfl
      | decision a q => exact absurd (q.occurs (Or.inl rfl)) (ht.2 a).1
    | decision a p =>
      cases q with
      | root => exact absurd (p.occurs (Or.inl rfl)) (ht.2 a).1
      | decision b q =>
        have hba := ht.1 a (p.occurs (Or.inl rfl)) (q.occurs (Or.inl rfl))
        subst b
        exact ih a (ht.2 a).2 p q

/-- Select one maximizing action, resolving ties by choice. -/
noncomputable def bestAction {A : Type*} [Finite A] [Nonempty A] (i : N) (V : A → N → ℝ) : A :=
  (Finite.exists_max fun a => V a i).choose

/-- A decision takes the whole payoff vector of a branch best for its mover.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §7.1, Remark 7.12. -/
noncomputable def backwardValue : GameTree I → N → ℝ
  | .terminal u => u
  | .chance (finite := _) p next => fun i => p.iConvexComb fun b => (next b).backwardValue i
  | .decision i _ next =>
      let V := fun a => (next a).backwardValue
      V (bestAction i V)

/-- Read the backward-induction prescription at the decision with this label.
Unused labels receive an arbitrary legal action. -/
noncomputable def backwardInduction (t : GameTree I) : I.Profile := by
  classical
  exact fun i h =>
    if hnext : ∃ f, Nonempty (Path t (.decision i h f)) then
      bestAction i fun a => (hnext.choose a).backwardValue
    else Classical.arbitrary _

/-- The selected action is implemented at every occurrence, even off path. -/
theorem PerfectInformation.backwardInduction_eq (ht : t.PerfectInformation)
    {i : N} {h : I.label i} {f : I.action i h → GameTree I} (p : Path t (.decision i h f)) :
    t.backwardInduction i h = bestAction i (fun a => (f a).backwardValue) := by
  have hex : ∃ g, Nonempty (Path t (.decision i h g)) := ⟨f, ⟨p⟩⟩
  rw [backwardInduction, dite_eq_left hex, ht.unique_decision hex.choose_spec.some p]

/-- Every decision follows the selected maximizing branch of the folded tree. -/
def FollowsBackwardInduction (t : GameTree I) (s : I.Profile) : Prop :=
  ∀ ⦃i h f⦄, Path t (.decision i h f) →
    s i h = bestAction i (fun a => (f a).backwardValue)

/-- Singleton labels implement all the selected moves in a common profile. -/
theorem PerfectInformation.followsBackwardInduction (ht : t.PerfectInformation) :
    t.FollowsBackwardInduction t.backwardInduction :=
  fun _ _ _ p => ht.backwardInduction_eq p

variable {s : I.Profile}

/-- A continuation of the selected plan still follows backward induction. -/
theorem FollowsBackwardInduction.subtree (hs : t.FollowsBackwardInduction s) (p : Path t r) :
    r.FollowsBackwardInduction s := by
  induction p with
  | root => exact hs
  | chance b _ ih => exact ih fun _ _ _ q => hs (.chance b q)
  | decision a _ ih => exact ih fun _ _ _ q => hs (.decision a q)

/-- The selected plan realizes the recursively computed payoff vector. -/
theorem FollowsBackwardInduction.expectedPayoff (hs : t.FollowsBackwardInduction s) (i : N) :
    t.expectedPayoff s i = t.backwardValue i := by
  induction t with
  | terminal => rfl
  | chance p next ih =>
    rw [GameTree.expectedPayoff, backwardValue]
    exact congrArg p.iConvexComb (funext fun b => ih b (hs.subtree (.chance b .root)))
  | decision j h next ih =>
    rw [GameTree.expectedPayoff, ih _ (hs.subtree (.decision _ .root)), hs .root, backwardValue]

variable [DecidableEq N]

/-- A deviator can change the first action only when moving there. In
either case the remaining deviation is bounded by the chosen child's value. -/
theorem FollowsBackwardInduction.isNashEquilibrium (hs : t.FollowsBackwardInduction s) :
    t.IsNashEquilibrium s := by
  intro i d
  induction t with
  | terminal => exact le_rfl
  | chance p next ih =>
    rw [GameTree.expectedPayoff, GameTree.expectedPayoff]
    exact (iConvexComb_le_add p (c := 0)
      (g := fun b => (next b).expectedPayoff s i)
      (fun b _ => (ih b (hs.subtree (.chance b .root))).trans_eq (add_zero _).symm)).trans_eq
        (add_zero _)
  | decision j h next ih =>
    rw [GameTree.expectedPayoff, GameTree.expectedPayoff]
    by_cases hj : j = i
    · subst j
      rw [Function.update_self]
      apply (ih (d h) (hs.subtree (.decision _ .root))).trans
      rw [(hs.subtree (.decision (d h) .root)).expectedPayoff,
        (hs.subtree (.decision (s i h) .root)).expectedPayoff, hs .root]
      exact (Finite.exists_max fun a => (next a).backwardValue i).choose_spec (d h)
    · rw [Function.update_of_ne hj]
      exact ih _ (hs.subtree (.decision _ .root))

/-- The selected plan is Nash in every continuation, including all subgames. -/
theorem FollowsBackwardInduction.isSubgamePerfect (hs : t.FollowsBackwardInduction s) :
    t.IsSubgamePerfect s :=
  fun _ p _ => (hs.subtree p).isNashEquilibrium

/-- Backward induction gives a pure subgame-perfect equilibrium even when
nature has moves.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 7.9. -/
theorem PerfectInformation.isSubgamePerfect (ht : t.PerfectInformation) :
    t.IsSubgamePerfect t.backwardInduction :=
  ht.followsBackwardInduction.isSubgamePerfect

end GameTree

namespace ExtensiveGame

variable (G : ExtensiveGame N)

/-- The initial profile realizes the folded payoff in every continuation. -/
theorem backwardInduction_payoff (h : G.PerfectInformation) {r : GameTree G.info}
    (p : GameTree.Path G.tree r) (i : N) :
    r.expectedPayoff G.tree.backwardInduction i = r.backwardValue i :=
  (h.followsBackwardInduction.subtree p).expectedPayoff i

/-- Zermelo–Kuhn existence of a pure subgame-perfect equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 7.9. -/
theorem exists_isSubgamePerfect [DecidableEq N] (h : G.PerfectInformation) :
    ∃ s, G.IsSubgamePerfect s :=
  ⟨_, h.isSubgamePerfect⟩

end ExtensiveGame

end

end GameTheoryLib

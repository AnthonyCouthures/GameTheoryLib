module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module

import GameTheoryLib.MathlibExtras.StdSimplex

/-!
# Finite extensive games

Nodes are occurrences in a finitely branching inductive tree. An edge followed
by a child leaf specifies a leaf of the parent, so even identical continuations
have distinct histories. Decision nodes sharing a label use the same menu and
the same action in a pure plan. A label may recur along a path.

A player's objective is to maximize expected terminal payoff. The recursion
works on any subtree with the original plans, even off the path of play.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

universe u v w

/-- Player-specific information-set labels with a common nonempty menu at
every occurrence of a label. A player with no decisions has no labels.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §3.6. -/
structure InformationSets (N : Type u) where
  /-- Index of the information sets of each player. -/
  label : N → Type v
  /-- Actions, with the same interpretation throughout an information set. -/
  action : (i : N) → label i → Type w
  [finiteLabel : ∀ i, Finite (label i)]
  [finiteAction : ∀ i h, Finite (action i h)]
  [nonemptyAction : ∀ i h, Nonempty (action i h)]

attribute [instance] InformationSets.finiteLabel InformationSets.finiteAction
  InformationSets.nonemptyAction

variable {N : Type u}

namespace InformationSets

/-- A pure contingency plan chooses an action even at unreached information sets.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 3.27. -/
abbrev Strategy (I : InformationSets N) (i : N) := ∀ h, I.action i h

/-- A complete assignment of pure plans to players. -/
abbrev Profile (I : InformationSets N) := ∀ i, I.Strategy i

end InformationSets

/-- A finite rooted tree. Nature's lottery ensures that every chance node
has at least one branch. At a decision the label determines the edge type.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §§3.3, 3.5–3.6. -/
inductive GameTree (I : InformationSets.{u, v, w} N) where
  /-- The game ends with one real payoff per player. -/
  | terminal (payoff : N → ℝ)
  /-- Nature draws a branch from a finite distribution. -/
  | chance {B : Type w} [finite : Finite B] (p : StdSimplex ℝ B) (next : B → GameTree I)
  /-- Player `i` acts at information set `h`. -/
  | decision (i : N) (h : I.label i) (next : I.action i h → GameTree I)

namespace GameTree

variable {I : InformationSets.{u, v, w} N}

/-- The label occurs somewhere in the tree, including zero-probability branches. -/
def Occurs (k : Σ i, I.label i) : GameTree I → Prop
  | .terminal _ => False
  | .chance (finite := _) _ next => ∃ b, (next b).Occurs k
  | .decision i h next => k = ⟨i, h⟩ ∨ ∃ a, (next a).Occurs k

/-- Terminal histories. Each nonterminal step records the actual edge and
the remaining history in that child. -/
def Leaf : GameTree I → Type w
  | .terminal _ => PUnit
  | .chance (B := B) (finite := _) _ next => Σ b : B, (next b).Leaf
  | .decision i h next => Σ a : I.action i h, (next a).Leaf

instance (t : GameTree I) : Finite t.Leaf := by
  induction t with
  | terminal => exact inferInstanceAs (Finite PUnit.{w + 1})
  | chance p next ih => exact inferInstanceAs (Finite (Σ b, (next b).Leaf))
  | decision i h next ih => exact inferInstanceAs (Finite (Σ a, (next a).Leaf))

/-- The payoff at the end of a terminal history. -/
def payoff : (t : GameTree I) → t.Leaf → N → ℝ
  | .terminal u, _ => u
  | .chance (finite := _) _ next, z => (next z.1).payoff z.2
  | .decision _ _ next, z => (next z.1).payoff z.2

/-- The terminal law of pure plans. Every draw retains the chosen edge in
the history. At a decision only the prescribed action has positive mass. -/
noncomputable def outcome (s : I.Profile) : (t : GameTree I) → StdSimplex ℝ t.Leaf
  | .terminal _ => .single PUnit.unit
  | .chance (finite := _) p next => p.iConvexComb fun b =>
      ((next b).outcome s).map fun z => (⟨b, z⟩ : Σ j, (next j).Leaf)
  | .decision i h next => (Convexity.StdSimplex.single (R := ℝ) (s i h)).iConvexComb fun a =>
      ((next a).outcome s).map fun z => (⟨a, z⟩ : Σ j, (next j).Leaf)

variable (s : I.Profile)

@[simp]
theorem outcome_terminal (u : N → ℝ) :
    (terminal (I := I) u).outcome s = .single PUnit.unit := rfl

/-- Chance multiplies the continuation probability by the probability of the edge. -/
theorem outcome_chance_weights {B : Type w} [Finite B] (p : StdSimplex ℝ B)
    (next : B → GameTree I) (b : B) (z : (next b).Leaf) :
    ((chance p next).outcome s).weights ⟨b, z⟩ =
      p.weights b * ((next b).outcome s).weights z :=
  weights_iConvexComb_sigma p (fun j => (next j).outcome s) b z

/-- A path incompatible with the prescribed action has mass zero. -/
theorem outcome_decision_weights (i : N) (h : I.label i) [DecidableEq (I.action i h)]
    (next : I.action i h → GameTree I) (a : I.action i h) (z : (next a).Leaf) :
    ((decision i h next).outcome s).weights ⟨a, z⟩ =
      if s i h = a then ((next a).outcome s).weights z else 0 := by
  refine (weights_iConvexComb_sigma (Convexity.StdSimplex.single (R := ℝ) (s i h))
    (fun j => (next j).outcome s) a z).trans ?_
  simp [Finsupp.single_apply, ite_mul]

/-- Evaluate a continuation by averaging at chance nodes and following
the prescribed branch at each decision. -/
noncomputable def expectedPayoff (s : I.Profile) : GameTree I → N → ℝ
  | .terminal u, i => u i
  | .chance (finite := _) p next, i => p.iConvexComb fun b => (next b).expectedPayoff s i
  | .decision j h next, i => (next (s j h)).expectedPayoff s i

/-- Recursive evaluation agrees with integrating the terminal payoff against
the distribution of histories, for every subtree. -/
theorem expectedPayoff_eq (t : GameTree I) (i : N) :
    t.expectedPayoff s i = (t.outcome s).iConvexComb fun z => t.payoff z i := by
  induction t with
  | terminal u =>
    exact (Convexity.iConvexComb_single (R := ℝ) (PUnit.unit : PUnit.{w + 1})
      (fun _ => u i)).symm
  | chance p next ih =>
    rw [expectedPayoff]
    simp_rw [ih]
    exact Convexity.iConvexComb_assoc'' p (fun j => (next j).outcome s)
      (fun j z => (next j).payoff z i)
  | decision j h next ih =>
    rw [expectedPayoff, ih]
    exact (Convexity.iConvexComb_single (R := ℝ) (s j h) _).symm.trans
      (Convexity.iConvexComb_assoc'' _ (fun a => (next a).outcome s)
        (fun a z => (next a).payoff z i))

end GameTree

/-- A rooted extensive game. Occurrence makes the fibers of the player and
information labels a partition with no empty blocks.

Reference: Osborne & Rubinstein, *A Course in Game Theory* (1994), §11.1. -/
structure ExtensiveGame (N : Type u) where
  /-- The players' information sets and menus. -/
  info : InformationSets.{u, v, w} N
  /-- The tree starting at the initial history. -/
  tree : GameTree info
  /-- Every declared information set contains a decision node. -/
  occurs : ∀ i h, tree.Occurs ⟨i, h⟩

end

end GameTheoryLib

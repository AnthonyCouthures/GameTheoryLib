module

public import GameTheoryLib.ExtensiveForm.NormalForm

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Behavioral strategies

A behavioral strategy holds one lottery per information set and draws afresh
at every visit. The probability of a terminal history is nature's weight
times, for each player, the product of that player's own local probabilities
along the history. Point masses recover pure plans.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

universe u v w

variable {N : Type u}

namespace InformationSets

variable (I : InformationSets.{u, v, w} N)

/-- A behavioral strategy randomizes separately at each information set.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 6.2. -/
abbrev BehavioralStrategy (i : N) := ∀ h, MixedStrategy (I.action i h)

/-- One behavioral strategy per player. -/
abbrev BehavioralProfile := ∀ i, I.BehavioralStrategy i

/-- The behavioral strategy that follows a pure plan with certainty. -/
noncomputable def toBehavioral {i : N} (s : I.Strategy i) : I.BehavioralStrategy i :=
  fun h => .single (s h)

variable [DecidableEq N]

/-- The probability with which player `i` takes action `a` at a decision of
player `j`. Decisions of other players get weight one. -/
noncomputable def localWeight (i : N) (β : I.BehavioralStrategy i) :
    ∀ j (h : I.label j), I.action j h → ℝ :=
  Function.update (fun _ _ _ => 1) i fun h a => (β h).weights a

@[simp]
theorem localWeight_self (i : N) (β : I.BehavioralStrategy i) (h : I.label i)
    (a : I.action i h) : I.localWeight i β i h a = (β h).weights a := by
  rw [localWeight, Function.update_self]

/-- Decisions of other players contribute weight one. -/
theorem localWeight_of_ne {i j : N} (hj : j ≠ i) (β : I.BehavioralStrategy i) (h : I.label j)
    (a : I.action j h) : I.localWeight i β j h a = 1 := by
  rw [localWeight, Function.update_of_ne hj]

end InformationSets

namespace GameTree

variable {I : InformationSets.{u, v, w} N}

/-- The terminal law when every decision is drawn from the lottery of its
information set, independently at each visit.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §6.1. -/
noncomputable def behavioralOutcome (b : I.BehavioralProfile) :
    (t : GameTree I) → StdSimplex ℝ t.Leaf
  | .terminal _ => .single PUnit.unit
  | .chance (finite := _) p next => p.iConvexComb fun c =>
      ((next c).behavioralOutcome b).map fun z => (⟨c, z⟩ : Σ j, (next j).Leaf)
  | .decision i h next => (b i h).iConvexComb fun a =>
      ((next a).behavioralOutcome b).map fun z => (⟨a, z⟩ : Σ j, (next j).Leaf)

/-- Nature's probability of the chance edges along a terminal history. -/
noncomputable def chanceWeight : (t : GameTree I) → t.Leaf → ℝ
  | .terminal _, _ => 1
  | .chance (finite := _) p next, z => p.weights z.1 * (next z.1).chanceWeight z.2
  | .decision _ _ next, z => (next z.1).chanceWeight z.2

section Outcome

variable (b : I.BehavioralProfile)

@[simp]
theorem behavioralOutcome_terminal (u : N → ℝ) :
    (terminal (I := I) u).behavioralOutcome b = .single PUnit.unit := rfl

/-- Chance multiplies the continuation probability by the probability of the edge. -/
theorem behavioralOutcome_chance_weights {B : Type w} [Finite B] (p : StdSimplex ℝ B)
    (next : B → GameTree I) (c : B) (z : (next c).Leaf) :
    ((chance p next).behavioralOutcome b).weights ⟨c, z⟩ =
      p.weights c * ((next c).behavioralOutcome b).weights z :=
  weights_iConvexComb_sigma p (fun j => (next j).behavioralOutcome b) c z

/-- A decision multiplies the continuation probability by the local
probability of the chosen action. -/
theorem behavioralOutcome_decision_weights (i : N) (h : I.label i)
    (next : I.action i h → GameTree I) (a : I.action i h) (z : (next a).Leaf) :
    ((decision i h next).behavioralOutcome b).weights ⟨a, z⟩ =
      (b i h).weights a * ((next a).behavioralOutcome b).weights z :=
  weights_iConvexComb_sigma (b i h) (fun j => (next j).behavioralOutcome b) a z

/-- Point masses at the actions of pure plans give the pure terminal law. -/
theorem behavioralOutcome_toBehavioral (s : I.Profile) (t : GameTree I) :
    t.behavioralOutcome (fun i => I.toBehavioral (s i)) = t.outcome s := by
  induction t with
  | terminal u => rfl
  | chance p next ih =>
    rw [behavioralOutcome, outcome]
    exact congrArg p.iConvexComb (funext fun c => by rw [ih])
  | decision i h next ih =>
    rw [behavioralOutcome, outcome]
    exact congrArg _ (funext fun a => by rw [ih])

end Outcome

section Realization

variable [DecidableEq N]

/-- The probability with which a behavioral strategy of player `i` takes all
of `i`'s own actions along a terminal history.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §6.2.2. -/
noncomputable def realization (i : N) (β : I.BehavioralStrategy i) :
    (t : GameTree I) → t.Leaf → ℝ
  | .terminal _, _ => 1
  | .chance (finite := _) _ next, z => (next z.1).realization i β z.2
  | .decision j h next, z => I.localWeight i β j h z.1 * (next z.1).realization i β z.2

variable (i : N) (β : I.BehavioralStrategy i)

@[simp]
theorem realization_terminal (u : N → ℝ) (z : (terminal (I := I) u).Leaf) :
    (terminal u).realization i β z = 1 := rfl

@[simp]
theorem realization_chance {B : Type w} [Finite B] (p : StdSimplex ℝ B)
    (next : B → GameTree I) (c : B) (z : (next c).Leaf) :
    (chance p next).realization i β ⟨c, z⟩ = (next c).realization i β z := rfl

@[simp]
theorem realization_decision (j : N) (h : I.label j) (next : I.action j h → GameTree I)
    (a : I.action j h) (z : (next a).Leaf) :
    (decision j h next).realization i β ⟨a, z⟩ =
      I.localWeight i β j h a * (next a).realization i β z := rfl

/-- The realization weight only reads the lotteries at information sets that
occur in the tree. -/
theorem realization_congr {i : N} {β β' : I.BehavioralStrategy i} (t : GameTree I)
    (hβ : ∀ h, t.Occurs ⟨i, h⟩ → β h = β' h) (z : t.Leaf) :
    t.realization i β z = t.realization i β' z := by
  induction t with
  | terminal u => rfl
  | chance p next ih =>
    obtain ⟨c, z⟩ := z
    exact ih c (fun h hh => hβ h ⟨c, hh⟩) z
  | decision j k next ih =>
    obtain ⟨a, z⟩ := z
    rw [realization_decision, realization_decision,
      ih a (fun h hh => hβ h (Or.inr ⟨a, hh⟩)) z]
    congr 1
    by_cases hj : j = i
    · subst hj
      rw [I.localWeight_self, I.localWeight_self, hβ k (Or.inl rfl)]
    · rw [I.localWeight_of_ne hj, I.localWeight_of_ne hj]

/-- Against fixed behavioral strategies of the other players, the probability
of a terminal history is proportional to player `i`'s own realization weight. -/
theorem exists_behavioralOutcome_update_weights (b : I.BehavioralProfile) (i : N)
    (t : GameTree I) (z : t.Leaf) :
    ∃ c : ℝ, ∀ β : I.BehavioralStrategy i,
      (t.behavioralOutcome (Function.update b i β)).weights z = c * t.realization i β z := by
  induction t with
  | terminal u =>
    exact ⟨((terminal u).behavioralOutcome b).weights z, fun β => (mul_one _).symm⟩
  | chance p next ih =>
    obtain ⟨c, z⟩ := z
    obtain ⟨r, hr⟩ := ih c z
    refine ⟨p.weights c * r, fun β => ?_⟩
    rw [behavioralOutcome_chance_weights, hr, realization_chance, mul_assoc]
  | decision j k next ih =>
    obtain ⟨a, z⟩ := z
    obtain ⟨r, hr⟩ := ih a z
    by_cases hj : j = i
    · subst hj
      refine ⟨r, fun β => ?_⟩
      rw [behavioralOutcome_decision_weights, hr, realization_decision, I.localWeight_self,
        Function.update_self]
      ring
    · refine ⟨(b j k).weights a * r, fun β => ?_⟩
      rw [behavioralOutcome_decision_weights, hr, realization_decision,
        I.localWeight_of_ne hj, Function.update_of_ne hj]
      ring

/-- A behavioral profile gives a terminal history nature's weight times
every player's own realization weight.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §6.2.2. -/
theorem behavioralOutcome_weights [Fintype N] (b : I.BehavioralProfile) (t : GameTree I)
    (z : t.Leaf) :
    (t.behavioralOutcome b).weights z = t.chanceWeight z * ∏ i, t.realization i (b i) z := by
  induction t with
  | terminal u =>
    obtain ⟨⟩ := z
    change (StdSimplex.single (R := ℝ) PUnit.unit).weights PUnit.unit = 1 * ∏ _i : N, (1 : ℝ)
    rw [StdSimplex.weights_single, Finsupp.single_eq_same, Finset.prod_const_one, one_mul]
  | chance p next ih =>
    obtain ⟨c, z⟩ := z
    rw [behavioralOutcome_chance_weights, ih]
    exact (mul_assoc _ _ _).symm
  | decision j k next ih =>
    obtain ⟨a, z⟩ := z
    have hlocal : ∏ i, I.localWeight i (b i) j k a = (b j k).weights a := by
      rw [Finset.prod_eq_single j (fun i _ hij => I.localWeight_of_ne (Ne.symm hij) _ _ _)
        (fun hj => absurd (Finset.mem_univ j) hj), I.localWeight_self]
    rw [behavioralOutcome_decision_weights, ih]
    simp only [realization_decision]
    rw [Finset.prod_mul_distrib, hlocal]
    exact mul_left_comm _ _ _

end Realization

end GameTree

namespace ExtensiveGame

variable (G : ExtensiveGame N)

/-- Behavioral strategies of a single player. -/
abbrev BehavioralStrategy (i : N) := G.info.BehavioralStrategy i

/-- A profile of behavioral strategies. -/
abbrev BehavioralProfile := G.info.BehavioralProfile

/-- The probability distribution on terminal histories under local randomization.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §6.1. -/
noncomputable abbrev behavioralOutcome (b : G.BehavioralProfile) : StdSimplex ℝ G.Leaf :=
  G.tree.behavioralOutcome b

/-- Point masses at the actions of pure plans give the pure terminal law. -/
theorem behavioralOutcome_toBehavioral (s : G.Profile) :
    G.behavioralOutcome (fun i => G.info.toBehavioral (s i)) = G.outcome s :=
  G.tree.behavioralOutcome_toBehavioral s

end ExtensiveGame

end

end GameTheoryLib

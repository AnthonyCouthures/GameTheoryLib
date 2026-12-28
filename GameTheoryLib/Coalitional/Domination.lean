module

public import GameTheoryLib.Coalitional.Core
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Fintype.Sets

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Domination and the core

A payoff vector dominates another one if some coalition prefers it and can obtain it alone.
Some authors define the core as the set of undominated imputations. This set always contains
the core. The two sets agree if every coalition can receive its worth while each other player
receives what they are worth alone.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N U : Type*}

/-- The payoff vector `x` dominates `y` if every member of some nonempty coalition receives more
in `x` than in `y`, and the coalition is worth at least what it receives in `x`.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), equation (21); Bondareva, *Several
Applications of Linear Programming Methods to the Theory of Cooperative Games* (1963), §1, for
imputations and without the word "nonempty". -/
@[expose]
def Dominates [AddCommMonoid U] [Preorder U] (G : CoalitionalGame N U) (x y : N → U) : Prop :=
  ∃ S : Finset N, S.Nonempty ∧ ∑ i ∈ S, x i ≤ G.worth S ∧ ∀ i ∈ S, y i < x i

variable [Fintype N]

/-- No payoff vector dominates a vector of the core. -/
theorem not_dominates_of_mem_core [AddCommMonoid U] [PartialOrder U] [IsOrderedCancelAddMonoid U]
    {G : CoalitionalGame N U} {x : N → U} (hx : x ∈ G.core) (y : N → U) : ¬G.Dominates y x := by
  rintro ⟨S, hS, hy, h⟩
  exact ((Finset.sum_lt_sum_of_nonempty hS h).trans_le (hy.trans (hx.2 S))).false

/-- A set of payoff vectors is stable if it consists of the feasible vectors that no vector of the
set dominates. A vector is feasible if all players together do not receive more than their worth.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), §4.3. Von Neumann and Morgenstern
also ask that every player receives at least what they are worth alone. -/
@[expose]
def IsStableSet [AddCommMonoid U] [Preorder U] (G : CoalitionalGame N U) (V : Set (N → U)) : Prop :=
  ∀ x, x ∈ V ↔ ∑ i, x i ≤ G.worth Finset.univ ∧ ∀ y ∈ V, ¬G.Dominates y x

/-- Every stable set contains the core.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), §4.3. -/
theorem IsStableSet.core_subset [AddCommMonoid U] [PartialOrder U] [IsOrderedCancelAddMonoid U]
    {G : CoalitionalGame N U} {V : Set (N → U)} (hV : G.IsStableSet V) : G.core ⊆ V :=
  fun x hx => (hV x).mpr ⟨hx.1.le, fun y _ => not_dominates_of_mem_core hx y⟩

/-- The core is the set of undominated imputations if every coalition can receive its worth while
each other player receives what they are worth alone. The source assumes that single players are
worth nothing and that no coalition is worth more than all players together.

Reference: Bondareva, *Several Applications of Linear Programming Methods to the Theory of
Cooperative Games* (1963), Lemma 1.2. -/
theorem mem_core_iff_not_dominates [DecidableEq N] [Field U] [LinearOrder U]
    [IsStrictOrderedRing U] {G : CoalitionalGame N U}
    (hG : ∀ S, G.worth S + ∑ i ∈ Sᶜ, G.worth {i} ≤ G.worth Finset.univ) {x : N → U} :
    x ∈ G.core ↔ x ∈ G.imputations ∧ ∀ y ∈ G.imputations, ¬G.Dominates y x := by
  refine ⟨fun hx => ⟨core_subset_imputations hx, fun y _ => not_dominates_of_mem_core hx y⟩,
    fun ⟨hx, h⟩ => ⟨hx.1, fun S => ?_⟩⟩
  by_contra! hS
  have hne : S.Nonempty := by
    by_contra! he
    simp [he] at hS
  have hne' : Sᶜ.Nonempty := by
    by_contra! he
    rw [(Finset.compl_eq_empty_iff S).mp he, hx.1] at hS
    exact hS.false
  have hc : (0 : U) < S.card := by exact_mod_cast hne.card_pos
  have hc' : (0 : U) < Sᶜ.card := by exact_mod_cast hne'.card_pos
  -- Members of `S` share the gain, and the other players share what is left.
  let y i := if i ∈ S then x i + (G.worth S - ∑ j ∈ S, x j) / S.card else
    G.worth {i} + (G.worth Finset.univ - G.worth S - ∑ j ∈ Sᶜ, G.worth {j}) / Sᶜ.card
  have hyS : ∑ i ∈ S, y i = G.worth S := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_left hi, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_div_cancel₀ _ hc.ne', add_sub_cancel]
  have hyS' : ∑ i ∈ Sᶜ, y i = G.worth Finset.univ - G.worth S := by
    rw [Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_compl.mp hi),
      Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc'.ne',
      add_sub_cancel]
  have hgain : 0 < (G.worth S - ∑ j ∈ S, x j) / S.card := div_pos (sub_pos.mpr hS) hc
  have hrest : 0 ≤ (G.worth Finset.univ - G.worth S - ∑ j ∈ Sᶜ, G.worth {j}) / Sᶜ.card :=
    div_nonneg (by linarith only [hG S]) hc'.le
  refine h y ⟨by rw [← Finset.sum_add_sum_compl S, hyS, hyS', add_sub_cancel], fun i => ?_⟩
    ⟨S, hne, hyS.le, fun i hi => ?_⟩
  · by_cases hi : i ∈ S
    · simp only [y, ite_eq_left hi]
      linarith only [hx.2 i, hgain]
    · simp only [y, ite_eq_right hi]
      linarith only [hrest]
  · simp only [y, ite_eq_left hi]
    linarith only [hgain]

end

end GameTheoryLib.CoalitionalGame

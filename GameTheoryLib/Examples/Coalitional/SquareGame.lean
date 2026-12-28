module

public import GameTheoryLib.Coalitional.Convex

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Squares of total weights

Every player has a nonnegative weight, and a coalition is worth the square of its total weight.
This game is convex. A player of weight `a` who enters after others of total weight `s` adds
`a * (a + 2 * s)`, so late players receive more. On average over all orders, the players share the
worth in proportion to their weights. By convexity, this division is in the core.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), §2.2 and Figure 2, where four
players have the weights 1, 2, 3 and 4.
-/

namespace GameTheoryLib.Examples.SquareGame

@[expose] public section

open CoalitionalGame

variable {N K : Type*} [Field K] (m : N → K)

/-- A coalition is worth the square of its total weight. -/
def game : CoalitionalGame N K where
  worth S := (∑ i ∈ S, m i) ^ 2
  worth_empty := by simp

/-- The marginal contribution of a player, for a given order. -/
theorem marginalVector_eq [Fintype N] {ι : Type*} [LinearOrder ι] {e : N → ι}
    (he : Function.Injective e) (i : N) :
    (game m).marginalVector e i = m i * (m i + 2 * ∑ j with e j < e i, m j) := by
  classical
  rw [marginalVector, filter_le_eq_insert he]
  simp only [game]
  rw [Finset.sum_insert (by simp)]
  ring

/-- The Shapley value shares the worth in proportion to the weights. -/
theorem shapleyValue_eq [Fintype N] [DecidableEq N] [CharZero K] (i : N) :
    (game m).shapleyValue i = m i * ∑ j, m j := by
  have hP (A : Finset N) : ((∑ j ∈ A, m j) ^ 2 + ∑ j ∈ A, m j ^ 2) / 2 =
      (game m).hartMasColellPotential A :=
    eq_hartMasColellPotential (P := fun A => ((∑ j ∈ A, m j) ^ 2 + ∑ j ∈ A, m j ^ 2) / 2)
      (by simp) fun B _ => by
        have hB : (game m).worth B = ∑ j ∈ B, m j * ∑ k ∈ B, m k := by
          rw [← Finset.sum_mul, ← sq, game]
        refine (Finset.sum_congr rfl fun j hj => ?_).trans hB.symm
        rw [← Finset.add_sum_erase B m hj, ← Finset.add_sum_erase B (fun j => m j ^ 2) hj]
        ring
  rw [shapleyValue, ← hartMasColellPotential_sub_erase_eq_shapleyValueOn, ← hP, ← hP,
    ← Finset.add_sum_erase _ m (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => m j ^ 2) (Finset.mem_univ i)]
  ring

variable {m} [LinearOrder K] [IsStrictOrderedRing K]

/-- The game is convex if no weight is negative. -/
theorem isConvex [DecidableEq N] (hm : ∀ i, 0 ≤ m i) : (game m).IsConvex := by
  intro S T
  have hle {A B : Finset N} (h : A ⊆ B) : ∑ i ∈ A, m i ≤ ∑ i ∈ B, m i :=
    Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hm i
  have hS := hle (Finset.subset_union_left (s₁ := S) (s₂ := T))
  have hT := hle (Finset.subset_union_right (s₁ := S) (s₂ := T))
  have hsum := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := m)
  simp only [game]
  rw [eq_sub_of_add_eq' hsum]
  nlinarith [mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hT)]

/-- With positive weights, the inequality of convexity is strict for two coalitions if neither
contains the other. Shapley calls such a game strictly convex. -/
theorem worth_add_worth_lt [DecidableEq N] (hm : ∀ i, 0 < m i) {S T : Finset N} (hST : ¬S ⊆ T)
    (hTS : ¬T ⊆ S) :
    (game m).worth S + (game m).worth T < (game m).worth (S ∪ T) + (game m).worth (S ∩ T) := by
  have hlt {A B : Finset N} (h : A ⊂ B) : ∑ i ∈ A, m i < ∑ i ∈ B, m i :=
    have ⟨i, hi, hiA⟩ := Finset.exists_of_ssubset h
    Finset.sum_lt_sum_of_subset h.subset hi hiA (hm i) fun j _ _ => (hm j).le
  have hS := hlt (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_left (s₁ := S) (s₂ := T), fun h => hTS (h ▸ Finset.subset_union_right)⟩)
  have hT := hlt (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_union_right (s₁ := S) (s₂ := T), fun h => hST (h ▸ Finset.subset_union_left)⟩)
  have hsum := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := m)
  simp only [game]
  rw [eq_sub_of_add_eq' hsum]
  nlinarith [mul_pos (sub_pos.mpr hS) (sub_pos.mpr hT)]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- If player `i` has the weight zero, the inequality is an equality for `{i}` and `{j}`. So a
strictly convex function of the total weight need not give a strictly convex game. -/
theorem worth_add_worth_eq [DecidableEq N] {i j : N} (hi : m i = 0) (hij : i ≠ j) :
    (game m).worth {i} + (game m).worth {j} =
      (game m).worth ({i} ∪ {j}) + (game m).worth ({i} ∩ {j}) := by
  simp [game, hi, Finset.sum_pair hij, hij]

/-- To share the worth in proportion to the weights is in the core. -/
theorem proportional_mem_core [Fintype N] (hm : ∀ i, 0 ≤ m i) :
    (fun i => m i * ∑ j, m j) ∈ (game m).core := by
  classical
  rw [← funext (shapleyValue_eq m)]
  exact (isConvex hm).shapleyValue_mem_core

end

end GameTheoryLib.Examples.SquareGame

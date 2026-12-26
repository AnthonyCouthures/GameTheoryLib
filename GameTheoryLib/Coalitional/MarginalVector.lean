module

public import GameTheoryLib.Coalitional.ShapleyAxioms
public import Mathlib.Data.Fintype.Perm

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin

/-!
# Marginal vectors

The players enter a room one after the other, and each player receives what they add to the
worth of the players who are already there. This gives one payoff vector for every order of the
players. The Shapley value is the average of these vectors over all orders.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N U ι : Type*} [Fintype N] [LinearOrder ι]

/-- The marginal contributions of the players when they enter in the order of `e`. Each player
receives the worth of the players up to them, minus the worth of the players before them. The
order is given by an injective function to any linear order.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), equations (16) and (17);
Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (18.138). -/
@[expose]
def marginalVector [AddCommGroup U] (G : CoalitionalGame N U) (e : N → ι) (i : N) : U :=
  G.worth {j | e j ≤ e i} - G.worth {j | e j < e i}

/-- The set of players up to `i` consists of `i` and the players before `i`. -/
theorem filter_le_eq_insert [DecidableEq N] {e : N → ι} (he : Function.Injective e) (i : N) :
    ({j | e j ≤ e i} : Finset N) = insert i ({j | e j < e i} : Finset N) := by
  ext j
  simp [le_iff_eq_or_lt, he.eq_iff]

section Sum

variable [AddCommGroup U] (G : CoalitionalGame N U) {e : N → ι}

/-- The players who enter first receive exactly the worth of their coalition.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), §3.3. -/
theorem sum_marginalVector_of_forall_le (he : Function.Injective e) {S : Finset N}
    (hS : ∀ i ∈ S, ∀ j, e j ≤ e i → j ∈ S) : ∑ i ∈ S, G.marginalVector e i = G.worth S := by
  classical
  induction S using Finset.induction_on_max_value e with
  | empty => simp
  | insert i S hi hmax ih =>
    have hlt (j : N) (hj : j ∈ S) : e j < e i :=
      (hmax j hj).lt_of_ne fun h => hi (he h ▸ hj)
    have hSi : ({j | e j < e i} : Finset N) = S := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hj => ?_, hlt j⟩
      exact (Finset.mem_insert.mp (hS i (Finset.mem_insert_self i S) j hj.le)).resolve_left
        fun h => hj.ne (congrArg e h)
    rw [Finset.sum_insert hi, marginalVector, filter_le_eq_insert he, hSi,
      ih fun k hk j hj => (Finset.mem_insert.mp
        (hS k (Finset.mem_insert_of_mem hk) j hj)).resolve_left fun h =>
          (hj.trans_lt (hlt k hk)).ne (congrArg e h),
      sub_add_cancel]

/-- A marginal vector shares the worth of all players. -/
theorem sum_marginalVector (he : Function.Injective e) :
    ∑ i, G.marginalVector e i = G.worth Finset.univ :=
  G.sum_marginalVector_of_forall_le he fun _ _ j _ => Finset.mem_univ j

end Sum

section Average

variable [DecidableEq N]

omit [Fintype N] in
/-- Exchanging two interchangeable players does not change the worth of a coalition. -/
theorem AreInterchangeable.worth_map_swap [Zero U] {G : CoalitionalGame N U} {i j : N}
    (h : G.AreInterchangeable i j) (S : Finset N) :
    G.worth (S.map (Equiv.swap i j).toEmbedding) = G.worth S := by
  wlog hi : i ∈ S generalizing i j
  · by_cases hj : j ∈ S
    · rw [Equiv.swap_comm]
      exact this (fun T hj hi => (h T hi hj).symm) hj
    · congr 1
      ext k
      rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs with h₁ h₂ <;> simp_all
  by_cases hj : j ∈ S
  · congr 1
    ext k
    rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
    split_ifs with h₁ h₂ <;> simp_all
  · have hmap : S.map (Equiv.swap i j).toEmbedding = insert j (S.erase i) := by
      ext k
      rw [Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]
      split_ifs with h₁ h₂
      · simp [h₁, hj, ne_of_mem_of_not_mem hi hj]
      · simp [h₂, hi]
      · simp [h₁, h₂]
    rw [hmap, ← h _ (Finset.notMem_erase i S) fun h' => hj (Finset.mem_of_mem_erase h'),
      Finset.insert_erase hi]

/-- If two interchangeable players exchange their places in the order, they exchange their
marginal contributions. -/
theorem AreInterchangeable.marginalVector_comp_swap [AddCommGroup U] {G : CoalitionalGame N U}
    {i j : N} (h : G.AreInterchangeable i j) (e : N → ι) :
    G.marginalVector (e ∘ Equiv.swap i j) i = G.marginalVector e j := by
  have hle : ({k | e (Equiv.swap i j k) ≤ e j} : Finset N) =
      ({k | e k ≤ e j} : Finset N).map (Equiv.swap i j).toEmbedding := by
    ext k
    simp [Finset.mem_map_equiv]
  have hlt : ({k | e (Equiv.swap i j k) < e j} : Finset N) =
      ({k | e k < e j} : Finset N).map (Equiv.swap i j).toEmbedding := by
    ext k
    simp [Finset.mem_map_equiv]
  simp only [marginalVector, Function.comp_apply, Equiv.swap_apply_left]
  rw [hle, hlt, h.worth_map_swap, h.worth_map_swap]

open scoped Nat

/-- The Shapley value is the average of the marginal vectors over all orders of the players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 19.14 and equation
(19.27), where this is the definition of the Shapley value;
Shapley, *Cores of Convex Games* (RAND P-4620, 1971), equation (20). -/
theorem shapleyValue_eq_sum_marginalVector {K : Type*} [Field K] [CharZero K]
    (G : CoalitionalGame N K) (i : N) :
    G.shapleyValue i =
      (∑ e : N ≃ Fin (Fintype.card N), G.marginalVector e i) / (Fintype.card N)! := by
  have hcard : Fintype.card (N ≃ Fin (Fintype.card N)) = (Fintype.card N)! :=
    Fintype.card_equiv (Fintype.equivFin N)
  have hne : ((Fintype.card N)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  -- The average satisfies the four axioms.
  have key : SatisfiesShapleyAxioms fun (G : CoalitionalGame N K) i =>
      (∑ e : N ≃ Fin (Fintype.card N), G.marginalVector e i) / ((Fintype.card N)! : K) :=
    { sum_eq := fun G => by
        rw [← Finset.sum_div, Finset.sum_comm,
          Finset.sum_congr rfl fun e _ => G.sum_marginalVector e.injective, Finset.sum_const,
          Finset.card_univ, hcard, nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
      eq_of_areInterchangeable := fun G i j h => by
        rw [← Equiv.sum_comp ((Equiv.swap i j).equivCongr (Equiv.refl (Fin (Fintype.card N))))]
        exact congrArg (· / _) (Finset.sum_congr rfl fun e _ => h.marginalVector_comp_swap e)
      eq_zero_of_isNullPlayer := fun G i h => by
        rw [Finset.sum_eq_zero fun e _ => ?_, zero_div]
        rw [marginalVector, filter_le_eq_insert e.injective, h, sub_self]
      map_add := fun G H => funext fun i => by
        rw [Pi.add_apply, ← add_div, ← Finset.sum_add_distrib]
        exact congrArg (· / _) (Finset.sum_congr rfl fun e _ => add_sub_add_comm _ _ _ _) }
  exact (congrFun (congrFun (satisfiesShapleyAxioms_iff.mp key) G) i).symm

end Average

end

end GameTheoryLib.CoalitionalGame

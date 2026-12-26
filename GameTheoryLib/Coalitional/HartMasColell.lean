module

public import GameTheoryLib.Coalitional.Dividend
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Hart–Mas-Colell potential of a coalitional game

Hart and Mas-Colell assign one number to every coalition so that the marginal contributions of
its members to these numbers add up to its worth. This condition determines the numbers.

This potential belongs to a single coalitional game, and its argument is a coalition. It differs
from a potential of a strategic game (`StrategicGame.IsExactPotential`), whose argument is a
profile of actions and which follows the players' gains from changing their action.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open scoped Nat

variable {N K : Type*} [Field K]

/-- The potential of Hart and Mas-Colell for the subgame of the players in `A`. Each subset of
`A` adds its dividend, divided by its number of members. This is not the potential of a
strategic game (`StrategicGame.IsExactPotential`).

Reference: Hart & Mas-Colell, *Potential, Value, and Consistency* (1989), equation (2.3). -/
@[expose]
def hartMasColellPotential (G : CoalitionalGame N K) (A : Finset N) : K :=
  ∑ T ∈ A.powerset, G.dividend T / T.card

variable (G : CoalitionalGame N K)

@[simp]
theorem hartMasColellPotential_empty : G.hartMasColellPotential ∅ = 0 := by
  simp [hartMasColellPotential]

variable [DecidableEq N]

/-- A player's marginal contribution to the Hart–Mas-Colell potential collects their share of
the dividend of each coalition that they belong to. -/
theorem hartMasColellPotential_sub_erase (A : Finset N) (i : N) :
    G.hartMasColellPotential A - G.hartMasColellPotential (A.erase i) =
      ∑ T ∈ A.powerset with i ∈ T, G.dividend T / T.card := by
  have h : (A.erase i).powerset = {T ∈ A.powerset | i ∉ T} := by
    ext T
    simp [Finset.subset_erase]
  rw [sub_eq_iff_eq_add, hartMasColellPotential, hartMasColellPotential, h,
    Finset.sum_filter_add_sum_filter_not]

variable [CharZero K]

/-- The marginal contributions of the members of a coalition to the Hart–Mas-Colell potential
add up to its worth.

Reference: Hart & Mas-Colell, *Potential, Value, and Consistency* (1989), equation (2.1). -/
theorem sum_hartMasColellPotential_sub_erase (A : Finset N) :
    ∑ i ∈ A, (G.hartMasColellPotential A - G.hartMasColellPotential (A.erase i)) =
      G.worth A := by
  simp_rw [hartMasColellPotential_sub_erase, Finset.sum_filter]
  rw [Finset.sum_comm, ← G.sum_powerset_dividend A]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.mem_powerset.mp hT), Finset.sum_const, nsmul_eq_mul]
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hne.card_ne_zero)

variable {G}

/-- The Hart–Mas-Colell potential of a coalition is determined by the condition that marginal
contributions add up to the worth, for this coalition and its subsets.

Reference: Hart & Mas-Colell, *Potential, Value, and Consistency* (1989), Theorem A, last
sentence. -/
theorem eq_hartMasColellPotential {P : Finset N → K} {A : Finset N} (h₀ : P ∅ = 0)
    (h : ∀ B ⊆ A, ∑ i ∈ B, (P B - P (B.erase i)) = G.worth B) :
    P A = G.hartMasColellPotential A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · rw [h₀, hartMasColellPotential_empty]
    · have hsub (i : N) (hi : i ∈ A) :
          P (A.erase i) = G.hartMasColellPotential (A.erase i) :=
        ih _ (Finset.erase_ssubset hi) fun B hB => h B (hB.trans (Finset.erase_subset _ _))
      have h₁ := h A subset_rfl
      have h₂ := G.sum_hartMasColellPotential_sub_erase A
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h₁ h₂
      rw [Finset.sum_congr rfl hsub] at h₁
      refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr hne.card_ne_zero : (A.card : K) ≠ 0) ?_
      linear_combination h₁ - h₂

variable (G)

/-- Exactly one function on coalitions vanishes at the empty coalition and has marginal
contributions that add up to the worth of every coalition. It is `hartMasColellPotential`.

Reference: Hart & Mas-Colell, *Potential, Value, and Consistency* (1989), Theorem A. The paper
states this for a function of all games. Here the game is fixed, and its subgames are the
coalitions. -/
theorem existsUnique_hartMasColellPotential :
    ∃! P : Finset N → K, P ∅ = 0 ∧ ∀ A, ∑ i ∈ A, (P A - P (A.erase i)) = G.worth A :=
  ⟨G.hartMasColellPotential,
    ⟨G.hartMasColellPotential_empty, G.sum_hartMasColellPotential_sub_erase⟩,
    fun _ h => funext fun _ => eq_hartMasColellPotential h.1 fun B _ => h.2 B⟩

omit [DecidableEq N] in
/-- The Hart–Mas-Colell potential as a weighted sum of worths.

Reference: Hart & Mas-Colell, *Potential, Value, and Consistency* (1989), Proposition 2.4,
equation (2.5). -/
theorem hartMasColellPotential_eq_sum_worth (A : Finset N) :
    G.hartMasColellPotential A =
      ∑ S ∈ A.powerset, ((S.card - 1)! * (A.card - S.card)! / A.card ! : K) * G.worth S := by
  classical
  symm
  refine eq_hartMasColellPotential (P := fun A => ∑ S ∈ A.powerset,
    ((S.card - 1)! * (A.card - S.card)! / A.card ! : K) * G.worth S) (by simp) fun B _ => ?_
  -- A subset `S` of `B` is counted once for each player in `B \ S`.
  have hswap : ∑ i ∈ B, ∑ S ∈ (B.erase i).powerset,
      ((S.card - 1)! * ((B.erase i).card - S.card)! / (B.erase i).card ! : K) * G.worth S =
      ∑ S ∈ B.powerset, ((B.card - S.card : ℕ) : K) *
        (((S.card - 1)! * (B.card - 1 - S.card)! / (B.card - 1)! : K) * G.worth S) := by
    rw [Finset.sum_comm' (t' := B.powerset) (s' := fun S => B \ S) fun i S => by
      simp only [Finset.mem_powerset, Finset.mem_sdiff, Finset.subset_erase]
      tauto]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_congr rfl fun i hi => by
      rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hi).1], Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hswap, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  -- The two weights of a proper subset cancel.
  rw [Finset.sum_eq_single_of_mem B (Finset.mem_powerset_self B)]
  · rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
      have h₁ : ((b ! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr b.factorial_ne_zero
      have h₂ : ((b : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero b
      simp only [hb, Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.sub_self, Nat.factorial_zero,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul,
        sub_zero, mul_one]
      field_simp
  · intro S hS hSB
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hlt : S.card < B.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hS, hSB⟩)
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
      have e₁ : B.card - S.card = k + 1 := by omega
      have e₂ : B.card - 1 - S.card = k := by omega
      have e₃ : B.card - 1 = s + 1 + k := by omega
      have e₄ : B.card = (s + 1 + k) + 1 := by omega
      have h₁ : (((s + 1 + k)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h₂ : (((s + 1 + k : ℕ) : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
      rw [e₁, e₂, e₃, e₄, Nat.factorial_succ (s + 1 + k), Nat.factorial_succ k, Nat.cast_mul,
        Nat.cast_mul, Nat.cast_succ (s + 1 + k), Nat.cast_succ k]
      field_simp
      ring

end

end GameTheoryLib.CoalitionalGame

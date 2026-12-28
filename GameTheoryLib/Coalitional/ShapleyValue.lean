module

public import GameTheoryLib.Coalitional.HartMasColell

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Shapley value

The Shapley value pays each player a weighted average of their marginal contributions to the
coalitions that they belong to. It is defined here for every finite set of players, which gives
the value of each subgame. The value of a player is their marginal contribution to the
Hart–Mas-Colell potential, and it shares the worth of the coalition.
-/

namespace GameTheoryLib.CoalitionalGame

public section

open scoped Nat

variable {N K : Type*} [DecidableEq N] [Field K]

/-- The Shapley value of player `i` in the subgame of the players in `A`. It is zero for players
outside `A`.

Reference: Ui, *A Shapley Value Representation of Potential Games* (February 1999 version), §4,
for the formula and for the value of a subgame. -/
@[expose]
def shapleyValueOn (G : CoalitionalGame N K) (A : Finset N) (i : N) : K :=
  ∑ S ∈ A.powerset with i ∈ S,
    ((S.card - 1)! * (A.card - S.card)! / A.card ! : K) * (G.worth S - G.worth (S.erase i))

/-- The Shapley value of a game with finitely many players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.17. The book defines the
value as an average over the orders of the players (Definition 19.14). -/
@[expose]
def shapleyValue [Fintype N] (G : CoalitionalGame N K) (i : N) : K :=
  G.shapleyValueOn Finset.univ i

variable (G : CoalitionalGame N K)

/-- Players outside a coalition receive nothing in its subgame. -/
theorem shapleyValueOn_of_notMem {A : Finset N} {i : N} (hi : i ∉ A) :
    G.shapleyValueOn A i = 0 := by
  rw [shapleyValueOn, Finset.filter_false_of_mem fun S hS h => hi (Finset.mem_powerset.mp hS h),
    Finset.sum_empty]

/-- The Shapley value in terms of the coalitions that player `i` can join.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.17, for the game with the
players in `insert i B`. -/
theorem shapleyValueOn_insert {B : Finset N} {i : N} (hi : i ∉ B) :
    G.shapleyValueOn (insert i B) i = ∑ S ∈ B.powerset,
      (S.card ! * (B.card - S.card)! / (B.card + 1)! : K) *
        (G.worth (insert i S) - G.worth S) := by
  rw [shapleyValueOn, Finset.sum_filter, Finset.sum_powerset_insert hi,
    Finset.sum_eq_zero fun S hS => ite_eq_right fun h => hi (Finset.mem_powerset.mp hS h), zero_add]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' : i ∉ S := fun h => hi (Finset.mem_powerset.mp hS h)
  rw [ite_eq_left (Finset.mem_insert_self i S), Finset.card_insert_of_notMem hS',
    Finset.card_insert_of_notMem hi, Finset.erase_insert hS', Nat.add_sub_cancel,
    Nat.add_sub_add_right]

section CharZero

variable [CharZero K]

/-- The Shapley value of a player in a subgame is their marginal contribution to the
Hart–Mas-Colell potential.

Reference: Hart & Mas-Colell, *Potential, Value, and Consistency* (1989), Theorem A. -/
theorem hartMasColellPotential_sub_erase_eq_shapleyValueOn (A : Finset N) (i : N) :
    G.hartMasColellPotential A - G.hartMasColellPotential (A.erase i) =
      G.shapleyValueOn A i := by
  by_cases hi : i ∈ A
  · obtain ⟨B, hB, rfl⟩ : ∃ B, i ∉ B ∧ insert i B = A :=
      ⟨A.erase i, Finset.notMem_erase i A, Finset.insert_erase hi⟩
    rw [Finset.erase_insert hB, G.shapleyValueOn_insert hB, hartMasColellPotential_eq_sum_worth,
      hartMasColellPotential_eq_sum_worth, Finset.sum_powerset_insert hB,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSB := Finset.mem_powerset.mp hS
    rw [Finset.card_insert_of_notMem hB, Finset.card_insert_of_notMem fun h => hB (hSB h),
      Nat.add_sub_cancel, Nat.add_sub_add_right]
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hne.card_ne_zero
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.card_le_card hSB)
      have e₁ : B.card - S.card = k := by omega
      have e₂ : B.card + 1 - S.card = k + 1 := by omega
      have e₃ : B.card = s + 1 + k := by omega
      have e₄ : S.card - 1 = s := by omega
      have h₁ : (((s + 1 + k)! : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h₂ : (((s + 1 + k : ℕ) : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
      rw [e₁, e₂, e₄, e₃, hs, Nat.succ_eq_add_one, Nat.factorial_succ (s + 1 + k),
        Nat.factorial_succ k, Nat.factorial_succ s]
      push_cast at h₂ ⊢
      field_simp
      ring
  · rw [Finset.erase_eq_of_notMem hi, sub_self, G.shapleyValueOn_of_notMem hi]

/-- The Shapley value shares the dividend of each coalition equally among its members.

Reference: Hart & Mas-Colell, *Potential, Value, and Consistency* (1989), proof of Theorem A;
Ui, *A Shapley Value Representation of Potential Games* (February 1999 version), equation (5). -/
theorem shapleyValueOn_eq_sum_dividend (A : Finset N) (i : N) :
    G.shapleyValueOn A i = ∑ T ∈ A.powerset with i ∈ T, G.dividend T / T.card := by
  rw [← hartMasColellPotential_sub_erase_eq_shapleyValueOn, hartMasColellPotential_sub_erase]

/-- In every subgame, the Shapley value shares the worth of the coalition.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Claim 19.18. -/
theorem sum_shapleyValueOn (A : Finset N) : ∑ i ∈ A, G.shapleyValueOn A i = G.worth A := by
  simp_rw [← hartMasColellPotential_sub_erase_eq_shapleyValueOn]
  exact G.sum_hartMasColellPotential_sub_erase A

end CharZero

section Restrict

/-- The game in which only the players in `A` matter. A coalition is worth what its members in
`A` are worth.

Reference: Ui, *A Shapley Value Representation of Potential Games* (February 1999 version), §4. -/
@[expose]
def restrict {U : Type*} [Zero U] (G : CoalitionalGame N U) (A : Finset N) :
    CoalitionalGame N U where
  worth S := G.worth (S ∩ A)
  worth_empty := by simp

/-- The dividends of a restricted game are those of the subsets of `A`. -/
theorem dividend_restrict {U : Type*} [AddCommGroup U] (G : CoalitionalGame N U)
    (A S : Finset N) : (G.restrict A).dividend S = if S ⊆ A then G.dividend S else 0 := by
  refine (congrFun (eq_dividend (G := G.restrict A)
    (d := fun T => if T ⊆ A then G.dividend T else 0) fun T => ?_) S).symm
  rw [← Finset.sum_filter, restrict, ← G.sum_powerset_dividend]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext R
  simp [Finset.subset_inter_iff]

/-- The value of a subgame is the Shapley value of the restricted game. -/
theorem shapleyValue_restrict [Fintype N] [CharZero K] (A : Finset N) (i : N) :
    (G.restrict A).shapleyValue i = G.shapleyValueOn A i := by
  rw [shapleyValue, shapleyValueOn_eq_sum_dividend, shapleyValueOn_eq_sum_dividend]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun T hT => ?_) (fun T hT => ?_) fun T hT => ?_
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    exact ⟨Finset.subset_univ T, hT.2⟩
  · have hTA : ¬ T ⊆ A := fun h => by simp_all
    rw [dividend_restrict, ite_eq_right hTA, zero_div]
  · rw [dividend_restrict, ite_eq_left (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)]

end Restrict

/-- The Shapley value shares the worth of all players. -/
theorem sum_shapleyValue [Fintype N] [CharZero K] :
    ∑ i, G.shapleyValue i = G.worth Finset.univ :=
  G.sum_shapleyValueOn Finset.univ

end

end GameTheoryLib.CoalitionalGame

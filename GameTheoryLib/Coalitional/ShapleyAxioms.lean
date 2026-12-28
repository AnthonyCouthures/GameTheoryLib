module

public import GameTheoryLib.Coalitional.ShapleyValue

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Ring

/-!
# Shapley's axioms

A rule assigns a payoff vector to every game on a finite set of players. Exactly one rule shares
the worth of all players, pays interchangeable players equally, pays nothing to players who never
contribute, and is additive. It is the Shapley value.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N U K : Type*} [DecidableEq N]

/-- A null player never changes the worth of a coalition by joining it.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 19.6. -/
@[expose]
def IsNullPlayer [Zero U] (G : CoalitionalGame N U) (i : N) : Prop :=
  ∀ S, G.worth (insert i S) = G.worth S

/-- Two players are interchangeable if every coalition without them gains equally from either.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 19.3, where they are called
symmetric players. -/
@[expose]
def AreInterchangeable [Zero U] (G : CoalitionalGame N U) (i j : N) : Prop :=
  ∀ S, i ∉ S → j ∉ S → G.worth (insert i S) = G.worth (insert j S)

/-- The axioms that characterize the Shapley value: efficiency, symmetry, null players and
additivity.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definitions 19.2, 19.4, 19.7
and 19.8. -/
structure SatisfiesShapleyAxioms [Fintype N] [AddCommMonoid U]
    (φ : CoalitionalGame N U → N → U) : Prop where
  /-- The payoffs share the worth of all players. -/
  sum_eq : ∀ G, ∑ i, φ G i = G.worth Finset.univ
  /-- Interchangeable players receive the same payoff. -/
  eq_of_areInterchangeable : ∀ G i j, G.AreInterchangeable i j → φ G i = φ G j
  /-- Null players receive nothing. -/
  eq_zero_of_isNullPlayer : ∀ G i, G.IsNullPlayer i → φ G i = 0
  /-- The payoffs in a sum of games are the sums of the payoffs. -/
  map_add : ∀ G H, φ (G + H) = φ G + φ H

variable [Field K]

section Value

variable {G : CoalitionalGame N K} {i j : N}

/-- A null player has the Shapley value zero in every subgame. -/
theorem IsNullPlayer.shapleyValueOn_eq_zero (h : G.IsNullPlayer i) (A : Finset N) :
    G.shapleyValueOn A i = 0 := by
  refine Finset.sum_eq_zero fun S hS => ?_
  have hS' := h (S.erase i)
  rw [Finset.insert_erase (Finset.mem_filter.mp hS).2] at hS'
  rw [hS', sub_self, mul_zero]

/-- The Shapley value is additive in every subgame. -/
theorem shapleyValueOn_add (G H : CoalitionalGame N K) (A : Finset N) (i : N) :
    (G + H).shapleyValueOn A i = G.shapleyValueOn A i + H.shapleyValueOn A i := by
  simp only [shapleyValueOn, ← Finset.sum_add_distrib, worth_add]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- Interchangeable members of a coalition have the same Shapley value in its subgame. -/
theorem AreInterchangeable.shapleyValueOn_eq [CharZero K] (h : G.AreInterchangeable i j)
    {A : Finset N} (hi : i ∈ A) (hj : j ∈ A) : G.shapleyValueOn A i = G.shapleyValueOn A j := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  -- Without `j` or without `i`, the potential of the other players is the same.
  let C := (A.erase i).erase j
  have hiC : i ∉ C := fun h => Finset.notMem_erase i A (Finset.mem_of_mem_erase h)
  have hjC : j ∉ C := Finset.notMem_erase j _
  have ei : A.erase i = insert j C :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hj⟩)).symm
  have ej : A.erase j = insert i C := by
    rw [show C = (A.erase j).erase i from Finset.erase_right_comm,
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hij, hi⟩)]
  rw [← hartMasColellPotential_sub_erase_eq_shapleyValueOn,
    ← hartMasColellPotential_sub_erase_eq_shapleyValueOn, ei, ej, sub_right_inj,
    hartMasColellPotential_eq_sum_worth, hartMasColellPotential_eq_sum_worth,
    Finset.sum_powerset_insert hiC, Finset.sum_powerset_insert hjC,
    Finset.card_insert_of_notMem hiC, Finset.card_insert_of_notMem hjC]
  refine congrArg _ (Finset.sum_congr rfl fun S hS => ?_)
  have hiS : i ∉ S := fun h => hiC (Finset.mem_powerset.mp hS h)
  have hjS : j ∉ S := fun h => hjC (Finset.mem_powerset.mp hS h)
  rw [Finset.card_insert_of_notMem hiS, Finset.card_insert_of_notMem hjS, h S hiS hjS]

end Value

variable [Fintype N] [CharZero K]

/-- The Shapley value satisfies the axioms.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Claim 19.18, which also covers
strategic equivalence. -/
theorem satisfiesShapleyAxioms_shapleyValue :
    SatisfiesShapleyAxioms (shapleyValue : CoalitionalGame N K → N → K) where
  sum_eq G := G.sum_shapleyValue
  eq_of_areInterchangeable _ i j h := h.shapleyValueOn_eq (Finset.mem_univ i) (Finset.mem_univ j)
  eq_zero_of_isNullPlayer _ _ h := h.shapleyValueOn_eq_zero Finset.univ
  map_add G H := funext (shapleyValueOn_add G H Finset.univ)

/-- The axioms determine the payoffs in a multiple of a unanimity game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.21, which does not assume
additivity. The proof here does not use it either. -/
theorem SatisfiesShapleyAxioms.smul_unanimityGame {φ : CoalitionalGame N K → N → K}
    (h : SatisfiesShapleyAxioms φ) (c : K) (R : Finset N) (i : N) :
    φ (c • unanimityGame R) i = if i ∈ R then c / R.card else 0 := by
  have hnull (j : N) (hj : j ∉ R) : φ (c • unanimityGame R) j = 0 :=
    h.eq_zero_of_isNullPlayer _ j fun S => by
      simp only [worth_smul, unanimityGame, Finset.subset_insert_iff_of_notMem hj]
  split_ifs with hi
  · have hsym (j : N) (hj : j ∈ R) : φ (c • unanimityGame R) j = φ (c • unanimityGame R) i := by
      refine h.eq_of_areInterchangeable _ j i fun S hjS hiS => ?_
      rcases eq_or_ne j i with rfl | hji
      · rfl
      · have h₁ : ¬ R ⊆ insert j S := fun hR =>
          (Finset.mem_insert.mp (hR hi)).elim hji.symm hiS
        have h₂ : ¬ R ⊆ insert i S := fun hR => (Finset.mem_insert.mp (hR hj)).elim hji hjS
        simp only [worth_smul, unanimityGame, h₁, h₂, and_false]
    have hR : R.Nonempty := ⟨i, hi⟩
    have hsum := h.sum_eq (c • unanimityGame R)
    rw [← Finset.sum_subset (Finset.subset_univ R) fun j _ hj => hnull j hj,
      Finset.sum_congr rfl hsym, Finset.sum_const, nsmul_eq_mul] at hsum
    rw [eq_div_iff (Nat.cast_ne_zero.mpr hR.card_ne_zero), mul_comm, hsum]
    simp [unanimityGame, hR]
  · exact hnull i hi

/-- A rule satisfies the axioms if and only if it is the Shapley value. Homogeneity is not
assumed. The result is due to Shapley, *A Value for n-Person Games* (1953).

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.15. -/
theorem satisfiesShapleyAxioms_iff {φ : CoalitionalGame N K → N → K} :
    SatisfiesShapleyAxioms φ ↔ φ = shapleyValue := by
  constructor
  · intro h
    have hsum {ψ : CoalitionalGame N K → N → K} (hψ : SatisfiesShapleyAxioms ψ)
        (G : CoalitionalGame N K) : ψ G = ∑ R, ψ (G.dividend R • unanimityGame R) := by
      conv_lhs => rw [← G.sum_dividend_smul_unanimityGame]
      exact _root_.map_sum (AddMonoidHom.mk' ψ hψ.map_add) _ _
    funext G
    rw [hsum h, hsum satisfiesShapleyAxioms_shapleyValue]
    refine Finset.sum_congr rfl fun R _ => funext fun i => ?_
    rw [h.smul_unanimityGame, satisfiesShapleyAxioms_shapleyValue.smul_unanimityGame]
  · rintro rfl
    exact satisfiesShapleyAxioms_shapleyValue

end

end GameTheoryLib.CoalitionalGame

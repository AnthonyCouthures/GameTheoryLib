module

public import GameTheoryLib.Coalitional.PotentialGames

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Investments before sharing a worth

Each player `i` first chooses an investment `a i` at the cost `c i (a i)`. Every pair of players
in a coalition then produces the product of their investments. The players share the worth by the
Shapley value, so each pair divides its product equally. The investments form an exact potential
game.

This is similar to the model of Hart and Moore that Ui, *A Shapley Value Representation of Potential
Games* (February 1999 version), discusses in §6. There, investments lie in an interval.
-/

namespace GameTheoryLib.Examples.Investment

public section

open CoalitionalGame StrategicGame

variable {N K : Type*} [DecidableEq N] [Field K] (c : N → K → K) (a : N → K)

/-- The worth of a coalition after the investments `a`. It is the sum of the products over the
pairs of members, minus the costs of the members. The sum over pairs is written as half the
difference between the square of the sum and the sum of the squares. -/
@[expose]
def coalitionGame : CoalitionalGame N K where
  worth S := ((∑ i ∈ S, a i) ^ 2 - ∑ i ∈ S, a i ^ 2) / 2 - ∑ i ∈ S, c i (a i)
  worth_empty := by simp

/-- The strategic game of investments. Each player receives half of each of their products and
pays their own cost. -/
@[expose]
def investmentGame [Fintype N] : StrategicGame N K where
  strategy _ := K
  payoff a i := a i * (∑ j ∈ Finset.univ.erase i, a j) / 2 - c i (a i)

variable [CharZero K]

omit [DecidableEq N] in
/-- The Hart–Mas-Colell potential gives half of each product to the coalition. -/
theorem hartMasColellPotential_eq (A : Finset N) :
    (coalitionGame c a).hartMasColellPotential A =
      ((∑ i ∈ A, a i) ^ 2 - ∑ i ∈ A, a i ^ 2) / 4 - ∑ i ∈ A, c i (a i) := by
  classical
  symm
  refine eq_hartMasColellPotential (P := fun A =>
    ((∑ i ∈ A, a i) ^ 2 - ∑ i ∈ A, a i ^ 2) / 4 - ∑ i ∈ A, c i (a i)) (by simp) fun B _ => ?_
  have h (i : N) (hi : i ∈ B) :
      (((∑ j ∈ B, a j) ^ 2 - ∑ j ∈ B, a j ^ 2) / 4 - ∑ j ∈ B, c j (a j)) -
        (((∑ j ∈ B.erase i, a j) ^ 2 - ∑ j ∈ B.erase i, a j ^ 2) / 4 -
          ∑ j ∈ B.erase i, c j (a j)) =
      (∑ j ∈ B, a j) / 2 * a i - a i ^ 2 / 2 - c i (a i) := by
    rw [Finset.sum_erase_eq_sub hi, Finset.sum_erase_eq_sub hi, Finset.sum_erase_eq_sub hi]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_div, coalitionGame]
  ring

variable [Fintype N]

/-- Each pair of players divides its product equally. -/
theorem shapleyValue_eq (i : N) :
    (coalitionGame c a).shapleyValue i = (investmentGame c).payoff a i := by
  change _ = a i * (∑ j ∈ Finset.univ.erase i, a j) / 2 - c i (a i)
  rw [shapleyValue, ← hartMasColellPotential_sub_erase_eq_shapleyValueOn,
    hartMasColellPotential_eq, hartMasColellPotential_eq,
    Finset.sum_erase_eq_sub (Finset.mem_univ i), Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  ring

/-- Half of the total product minus the costs is an exact potential. The total product itself
is in general not one, because each player receives only half of the products that they contribute
to. -/
theorem isExactPotential : (investmentGame c).IsExactPotential fun a : N → K =>
    ((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) / 4 - ∑ i, c i (a i) := by
  have h := isExactPotential_hartMasColellPotential (G := investmentGame c)
    (v := fun a : N → K => coalitionGame c a) (fun S (a b : N → K) hab => ?_)
    fun a i => (shapleyValue_eq c a i).symm
  · have e : (fun a : N → K => (coalitionGame c a).hartMasColellPotential Finset.univ) =
        fun a : N → K => ((∑ i, a i) ^ 2 - ∑ i, a i ^ 2) / 4 - ∑ i, c i (a i) :=
      funext fun a => hartMasColellPotential_eq c a Finset.univ
    exact e ▸ h
  · have h₁ (f : N → K → K) : ∑ i ∈ S, f i (a i) = ∑ i ∈ S, f i (b i) :=
      Finset.sum_congr rfl fun i hi => by rw [hab i hi]
    simp only [coalitionGame, h₁ fun _ x => x, h₁ fun _ x => x ^ 2, h₁ c]

end

end GameTheoryLib.Examples.Investment

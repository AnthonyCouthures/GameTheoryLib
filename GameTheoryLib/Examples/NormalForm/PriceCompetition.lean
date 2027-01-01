module

public import GameTheoryLib.NormalForm.Supermodular
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Price competition with differentiated products

Firm `i` sets a price in `[0, M]` and sells `a i - p i + ∑ b i j * p j` units, where the sum is over
its competitors. If the goods are substitutes, then a higher price of a competitor makes a higher
own price more attractive. The game is supermodular, so it has a lowest and a highest pure
equilibrium, whatever the size of the cross effects.
-/

namespace GameTheoryLib.Examples.PriceCompetition

@[expose] public section

open Function Set

variable {N : Type*} [Fintype N] [DecidableEq N] (a : N → ℝ) (b : N → N → ℝ) (M : ℝ)

/-- The revenue is the price times the demand. -/
def game : StrategicGame N ℝ where
  strategy _ := Icc 0 M
  payoff p i := p i * (a i - p i + ∑ j ∈ Finset.univ.erase i, b i j * p j)

variable {a b M}

private theorem payoff_update (p : N → Icc 0 M) (i : N) (x : Icc 0 M) :
    (game a b M).payoff (update p i x) i =
      x * (a i - x + ∑ j ∈ Finset.univ.erase i, b i j * p j) := by
  change ((update p i x i : Icc 0 M) : ℝ) * (a i - (update p i x i : Icc 0 M) +
    ∑ j ∈ Finset.univ.erase i, b i j * (update p i x j : Icc 0 M)) = _
  rw [update_self, Finset.sum_congr rfl fun j hj => by
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]]

/-- With substitutes, higher prices of the others reward a higher own price. -/
theorem increasing_differences (hb : ∀ i j, 0 ≤ b i j) {p q : N → Icc 0 M} (hpq : p ≤ q) (i : N)
    {x y : Icc 0 M} (hxy : x ≤ y) :
    (game a b M).payoff (update p i y) i - (game a b M).payoff (update p i x) i ≤
      (game a b M).payoff (update q i y) i - (game a b M).payoff (update q i x) i := by
  rw [payoff_update, payoff_update, payoff_update, payoff_update]
  have hsum : ∑ j ∈ Finset.univ.erase i, b i j * (p j : ℝ) ≤
      ∑ j ∈ Finset.univ.erase i, b i j * (q j : ℝ) :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hpq j) (hb i j)
  have hxy' : (x : ℝ) ≤ y := hxy
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy') (sub_nonneg.mpr hsum)]

/-- **There is a lowest and a highest equilibrium price vector.** -/
theorem exists_isNashEquilibrium_bounds (hb : ∀ i j, 0 ≤ b i j) (hM : 0 ≤ M) :
    ∃ p q : N → Icc 0 M, (game a b M).IsNashEquilibrium p ∧ (game a b M).IsNashEquilibrium q ∧
      ∀ r : N → Icc 0 M, (game a b M).IsNashEquilibrium r → p ≤ r ∧ r ≤ q := by
  have := Fact.mk hM
  let _ (i : N) : CompleteLattice ((game a b M).strategy i) :=
    (inferInstance : CompleteLattice (Icc 0 M))
  let _ (i : N) : TopologicalSpace ((game a b M).strategy i) :=
    (inferInstance : TopologicalSpace (Icc 0 M))
  have _ (i : N) : CompactSpace ((game a b M).strategy i) :=
    (inferInstance : CompactSpace (Icc 0 M))
  have _ (i : N) : ClosedIciTopology ((game a b M).strategy i) :=
    (inferInstance : ClosedIciTopology (Icc 0 M))
  have _ (i : N) : ClosedIicTopology ((game a b M).strategy i) :=
    (inferInstance : ClosedIicTopology (Icc 0 M))
  have hG : (game a b M).IsSupermodular :=
    .of_total (fun _ => le_total (α := Icc 0 M)) fun _ _ hpq => increasing_differences hb hpq
  refine hG.exists_isNashEquilibrium_bounds fun (p : N → Icc 0 M) i =>
    Continuous.upperSemicontinuous ?_
  refine (?_ : Continuous fun x : Icc 0 M => (x : ℝ) *
    (a i - x + ∑ j ∈ Finset.univ.erase i, b i j * p j)).congr
      fun x => (payoff_update p i x).symm
  fun_prop

end

end GameTheoryLib.Examples.PriceCompetition

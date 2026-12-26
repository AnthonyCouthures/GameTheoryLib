module

public import GameTheoryLib.NormalForm.Decomposition.Bimatrix
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized rock-paper-scissors

Rows and columns are indexed by rock, paper and scissors in that order.
The three edge stakes are `3x`, `3y` and `3z`. The harmonic component
depends on their average, while differences between the stakes determine
the other two components. These are all four panels of [CMOP11], Table 2.
-/

namespace GameTheoryLib.Examples.CMOP11

@[expose] public section

open TwoPlayer TwoPlayerGame PayoffSpace

/-- Both players use the three actions rock, paper and scissors. -/
abbrev Actions := action (Fin 3) (Fin 3)

/-- A zero-sum cycle with payoffs `s` for paper over rock, `t` for rock
over scissors and `v` for scissors over paper. -/
noncomputable def cycleGame (s t v : ℝ) : TwoPlayerGame (Fin 3) (Fin 3) ℝ :=
  let M : Fin 3 → Fin 3 → ℝ := ![![0, -s, t], ![s, 0, -v], ![-t, v, 0]]
  ⟨M, fun a b => -M a b⟩

/-- Generalized rock-paper-scissors with real parameters.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1, Table 2(a). -/
noncomputable def generalizedRPS (x y z : ℝ) := cycleGame (3 * x) (3 * y) (3 * z)

/-- The three own-action averages in the order rock, paper, scissors. -/
noncomputable def meanPayoff (x y z : ℝ) : Fin 3 → ℝ := ![x - y, z - x, y - z]

/-- Each player receives the average indexed by the opponent's action.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Table 2(b). -/
noncomputable def rpsNonStrategic (x y z : ℝ) : TwoPlayerGame (Fin 3) (Fin 3) ℝ :=
  ⟨fun _ b => meanPayoff x y z b, fun a _ => meanPayoff x y z a⟩

/-- Each player receives the negative average indexed by their own action.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Table 2(c). -/
noncomputable def rpsPotential (x y z : ℝ) : TwoPlayerGame (Fin 3) (Fin 3) ℝ :=
  ⟨fun a _ => -meanPayoff x y z a, fun _ b => -meanPayoff x y z b⟩

/-- The remaining game has the common stake `x + y + z`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Table 2(d). -/
noncomputable def rpsHarmonic (x y z : ℝ) : TwoPlayerGame (Fin 3) (Fin 3) ℝ :=
  cycleGame (x + y + z) (x + y + z) (x + y + z)

variable (x y z : ℝ)

private theorem nonStrategic_mem :
    (rpsNonStrategic x y z).toPayoffSpace ∈ nonStrategicSubspace Actions := by
  rw [mem_nonStrategicSubspace_iff]
  intro a i b
  cases i <;> rfl

private theorem potential_mem :
    (rpsPotential x y z).toPayoffSpace ∈ normalizedPotentialSubspace Actions := by
  rw [normalizedPotentialSubspace, Submodule.mem_inf, toPayoffSpace_mem_orthogonal_iff,
    mem_potentialSubspace_iff_isExactPotentialGame, ofPayoff_toPayoffSpace]
  constructor
  · constructor <;> intro i <;> simp [rpsPotential, Fin.sum_univ_three, meanPayoff]
  · refine ⟨fun p => -meanPayoff x y z (p row) - meanPayoff x y z (p col), ?_⟩
    intro p i b
    cases i
    · change -meanPayoff x y z b - meanPayoff x y z (p col) -
        (-meanPayoff x y z (p row) - meanPayoff x y z (p col)) = _
      change _ = -meanPayoff x y z b - -meanPayoff x y z (p row)
      ring
    · change -meanPayoff x y z (p row) - meanPayoff x y z b -
        (-meanPayoff x y z (p row) - meanPayoff x y z (p col)) = _
      change _ = -meanPayoff x y z b - -meanPayoff x y z (p col)
      ring

/-- Equal stakes give a normalized harmonic game. -/
theorem cycleGame_mem_normalizedHarmonic (s : ℝ) :
    (cycleGame s s s).toPayoffSpace ∈ normalizedHarmonicSubspace Actions := by
  rw [toPayoffSpace_mem_normalizedHarmonic_iff _ rfl, toPayoffSpace_mem_orthogonal_iff]
  refine ⟨⟨?_, ?_⟩, fun a b => add_neg_cancel _⟩
  · intro b
    fin_cases b <;> simp [cycleGame, Fin.sum_univ_three]
  · intro a
    fin_cases a <;> simp [cycleGame, Fin.sum_univ_three]

private theorem table_add :
    (rpsPotential x y z).toPayoffSpace + (rpsHarmonic x y z).toPayoffSpace +
      (rpsNonStrategic x y z).toPayoffSpace = (generalizedRPS x y z).toPayoffSpace := by
  have he (a b : Fin 3) : -meanPayoff x y z a + (rpsHarmonic x y z).payoff₁ a b +
      meanPayoff x y z b = (generalizedRPS x y z).payoff₁ a b := by
    fin_cases a <;> fin_cases b <;>
      simp [meanPayoff, rpsHarmonic, generalizedRPS, cycleGame] <;> ring
  ext p i
  cases i
  · exact he (p row) (p col)
  · change -meanPayoff x y z (p col) + -(rpsHarmonic x y z).payoff₁ (p row) (p col) +
      meanPayoff x y z (p row) = -(generalizedRPS x y z).payoff₁ (p row) (p col)
    rw [← he (p row) (p col)]
    ring

/-- The non-strategic component of generalized rock-paper-scissors.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1, Table 2(b). -/
theorem generalizedRPS_nonStrategicComponent :
    nonStrategicComponent Actions (generalizedRPS x y z).toPayoffSpace =
      (rpsNonStrategic x y z).toPayoffSpace :=
  nonStrategicComponent_eq_of_hodge Actions (potential_mem x y z)
    (cycleGame_mem_normalizedHarmonic (x + y + z)) (nonStrategic_mem x y z) (table_add x y z)

/-- The potential component of generalized rock-paper-scissors.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1, Table 2(c). -/
theorem generalizedRPS_potentialComponent :
    potentialComponent Actions (generalizedRPS x y z).toPayoffSpace =
      (rpsPotential x y z).toPayoffSpace :=
  potentialComponent_eq_of_hodge Actions (potential_mem x y z)
    (cycleGame_mem_normalizedHarmonic (x + y + z)) (nonStrategic_mem x y z) (table_add x y z)

/-- The harmonic component of generalized rock-paper-scissors.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1, Table 2(d). -/
theorem generalizedRPS_harmonicComponent :
    harmonicComponent Actions (generalizedRPS x y z).toPayoffSpace =
      (rpsHarmonic x y z).toPayoffSpace :=
  harmonicComponent_eq_of_hodge Actions (potential_mem x y z)
    (cycleGame_mem_normalizedHarmonic (x + y + z)) (nonStrategic_mem x y z) (table_add x y z)

/-- The specialization at one third is ordinary rock-paper-scissors with unit stakes.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1. -/
theorem generalizedRPS_one_third :
    generalizedRPS (1 / 3) (1 / 3) (1 / 3) = cycleGame 1 1 1 := by
  norm_num [generalizedRPS]

/-- Ordinary rock-paper-scissors has no potential component.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1. -/
theorem rockPaperScissors_potentialComponent :
    potentialComponent Actions (generalizedRPS (1 / 3) (1 / 3) (1 / 3)).toPayoffSpace = 0 := by
  rw [generalizedRPS_one_third, potentialComponent_eq_zero_iff]
  exact (cycleGame_mem_normalizedHarmonic 1).2

end

end GameTheoryLib.Examples.CMOP11

module

public import GameTheoryLib.Examples.Population.RockPaperScissors
public import GameTheoryLib.Population.Logit

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rock, paper, scissors with an entropy reward

A win yields `w` and a loss costs `l`. Members of the population also value the entropy of their
throws. The state in which all three actions are equally frequent is a logit equilibrium for all
weights `η ≥ 0` of the entropy. If a win is worth at least as much as a loss costs, then it is the
only one for `η > 0`.
-/

namespace GameTheoryLib.Examples.NoisyThrows

public section

open Convexity MathlibExtras PopulationGame RockPaperScissors

variable {w l η : ℝ}

/-- The uniform state is a logit equilibrium for every weight `η ≥ 0` of the entropy. -/
theorem isLogitEquilibrium_center (hη : 0 ≤ η) :
    (matching (payoffs w l)).IsLogitEquilibrium η center := by
  intro y
  refine add_le_add (isNashEquilibrium_center y) (mul_le_mul_of_nonneg_left ?_ hη)
  exact (entropy_le_log_card y).trans_eq entropy_barycenter.symm

/-- If a win is worth at least as much as a loss costs, then the game is contractive. -/
theorem isContractive (h : l ≤ w) : (matching (payoffs w l)).IsContractive := by
  intro x y
  have hx : x.weights 2 = 1 - x.weights 0 - x.weights 1 := by
    linarith [x.total_of_fintype, Fin.sum_univ_three fun a => x.weights a]
  have hy : y.weights 2 = 1 - y.weights 0 - y.weights 1 := by
    linarith [y.total_of_fintype, Fin.sum_univ_three fun a => y.weights a]
  simp only [groupPayoff, matching, iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp only [payoffs, Matrix.cons_val, hx, hy]
  have hsq := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (add_nonneg
    (sq_nonneg (x.weights 0 - y.weights 0)) (sq_nonneg (x.weights 1 - y.weights 1)))
    (sq_nonneg (x.weights 0 - y.weights 0 + (x.weights 1 - y.weights 1))))
  linarith

/-- If a win is worth at least as much as a loss costs, then the uniform state is the only logit
equilibrium. -/
theorem isLogitEquilibrium_iff_eq_center (h : l ≤ w) (hη : 0 < η) {x : StdSimplex ℝ (Fin 3)} :
    (matching (payoffs w l)).IsLogitEquilibrium η x ↔ x = center :=
  ⟨fun hx => (isContractive h).eq_of_isLogitEquilibrium hη hx (isLogitEquilibrium_center hη.le),
    fun hx => hx ▸ isLogitEquilibrium_center hη.le⟩

end

end GameTheoryLib.Examples.NoisyThrows

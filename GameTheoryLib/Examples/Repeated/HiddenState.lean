module

public import GameTheoryLib.Repeated.Approachability.Basic
public import GameTheoryLib.Repeated.IncompleteInformation.Value

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# When to use private information

There are two states, `0` and `1`, and only the second player knows the state. The first player
pays `c` if both players choose the action with the number of the state, and nothing otherwise.

If `c` is positive, the second player likes the action of the state, but this action also tells
the first player what to avoid. In long games, the best choice is to ignore the information. The
value is `c * p₀ * p₁`, which is `c / 4` for equally likely states. If `c` is negative, the second
player wants to avoid the action of the state. Then they can reveal the state at once, and the
value is zero.

For `c = 1` the first player can keep the average costs in the two states below `p₁ ^ 2` and
`p₀ ^ 2`. The textbook uses `p₁ / 2` and `p₀ / 2`. This works for equally likely states only.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Figure 14.11 and Exercise 14.29
for `c = 1`, and Exercise 14.30 for `c = -1`.
-/

namespace GameTheoryLib.Examples.HiddenState

@[expose] public section

open Convexity IncompleteInfoGame MathlibExtras

/-- The first player pays `c` if both actions agree with the state. -/
noncomputable def game (c : ℝ) : IncompleteInfoGame (Fin 2) (Fin 2) (Fin 2) :=
  ⟨fun s u w => if u = s ∧ w = s then c else 0⟩

variable (c : ℝ) (p : StdSimplex ℝ (Fin 2))

private theorem total (r : StdSimplex ℝ (Fin 2)) : r.weights 0 + r.weights 1 = 1 := by
  simp [← Fin.sum_univ_two]

/-- The mixture that exchanges the two probabilities. -/
private noncomputable def swap : MixedStrategy (Fin 2) := p.map (Equiv.swap 0 1)

private theorem swap_zero : (swap p).weights 0 = p.weights 1 := by
  simp [swap]

private theorem swap_one : (swap p).weights 1 = p.weights 0 := by
  simp [swap]

/-- Both players choose each action with the probability of the other state. This makes the
opponent indifferent in the average game. -/
theorem averageGameValue_eq :
    (game c).averageGameValue p = c * (p.weights 0 * p.weights 1) := by
  apply le_antisymm
  · refine averageGameValue_le (x := swap p) _ fun w => le_of_eq ?_
    simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_two, swap_zero, swap_one, game]
    fin_cases w <;> simp <;> ring
  · refine le_averageGameValue (y := swap p) _ fun u => ge_of_eq ?_
    simp only [iConvexComb_eq_univ_sum, Fin.sum_univ_two, swap_zero, swap_one, game]
    fin_cases u <;> simp <;> ring

/-- If `c` is not negative, the value of the average game lies below its tangent at `p`, which is
written as a linear function of the distribution. -/
theorem averageGameValue_le_iConvexComb (hc : 0 ≤ c) (q : StdSimplex ℝ (Fin 2)) :
    (game c).averageGameValue q ≤
      q.iConvexComb ![c * p.weights 1 ^ 2, c * p.weights 0 ^ 2] := by
  rw [averageGameValue_eq, iConvexComb_eq_univ_sum, Fin.sum_univ_two]
  have h : q.weights 0 * (c * p.weights 1 ^ 2) + q.weights 1 * (c * p.weights 0 ^ 2) -
      c * (q.weights 0 * q.weights 1) =
        c * (q.weights 0 * p.weights 1 - q.weights 1 * p.weights 0) ^ 2 := by
    have hp : p.weights 1 = 1 - p.weights 0 := by linarith [total p]
    have hq : q.weights 1 = 1 - q.weights 0 := by linarith [total q]
    rw [hp, hq]
    ring
  change _ ≤ q.weights 0 * (c * p.weights 1 ^ 2) + q.weights 1 * (c * p.weights 0 ^ 2)
  linarith [mul_nonneg hc (sq_nonneg (q.weights 0 * p.weights 1 - q.weights 1 * p.weights 0))]

/-- If `c` is not negative, the value of the average game is concave. -/
theorem concaveEnvelope_eq (hc : 0 ≤ c) :
    concaveEnvelope (game c).averageGameValue p = c * (p.weights 0 * p.weights 1) := by
  apply le_antisymm
  · refine (concaveEnvelope_le_iConvexComb (averageGameValue_le_iConvexComb c p hc) p).trans_eq ?_
    rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
    change p.weights 0 * (c * p.weights 1 ^ 2) + p.weights 1 * (c * p.weights 0 ^ 2) = _
    linear_combination c * p.weights 0 * p.weights 1 * total p
  · rw [← averageGameValue_eq]
    exact le_concaveEnvelope (isCompact_range (game c).continuous_averageGameValue).bddAbove p

/-- If `c` is not positive, the concave envelope is zero. It is attained by the splitting that
reveals the state. -/
theorem concaveEnvelope_eq_zero (hc : c ≤ 0) :
    concaveEnvelope (game c).averageGameValue p = 0 := by
  apply le_antisymm
  · refine (concaveEnvelope_le_iConvexComb (a := 0) (fun q => ?_) p).trans_eq
      (iConvexComb_const p 0)
    rw [averageGameValue_eq]
    exact (mul_nonpos_of_nonpos_of_nonneg hc
      (mul_nonneg (q.weights_nonneg 0) (q.weights_nonneg 1))).trans_eq (iConvexComb_const q 0).symm
  · have h := iConvexComb_le_concaveEnvelope
      (isCompact_range (game c).continuous_averageGameValue).bddAbove
        (p.map StdSimplex.single)
    rw [sConvexComb_map, StdSimplex.iConvexComb_single, iConvexComb_map] at h
    refine le_of_eq_of_le ?_ h
    rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two, averageGameValue_eq, averageGameValue_eq]
    simp

/-- The second player can guarantee the value of the average game without using their information,
in every number of stages. -/
theorem exists_forall_le_expectedCost : ∃ y : MixedStrategy (Fin 2),
    ∀ (σ : VectorGame.Strategy (Fin 2) (Fin 2) (Fin 2)) (n : ℕ), 0 < n →
      c * (p.weights 0 * p.weights 1) ≤ (game c).expectedCost p σ (fun _ _ _ => y) n := by
  rw [← averageGameValue_eq]
  exact exists_forall_averageGameValue_le_expectedCost _ p

/-- If `c` is not negative, the uniform value is the value of the average game. So the information
of the second player has no value in long games. -/
theorem isUniformValue_of_nonneg (hc : 0 ≤ c) :
    (game c).IsUniformValue p (c * (p.weights 0 * p.weights 1)) := by
  rw [← concaveEnvelope_eq c p hc]
  exact isUniformValue_concaveEnvelope _ p

/-- If `c` is not positive, the uniform value is zero. For `c < 0`, this is more than the value of
the average game if both states are possible. -/
theorem isUniformValue_zero (hc : c ≤ 0) : (game c).IsUniformValue p 0 := by
  rw [← concaveEnvelope_eq_zero c p hc]
  exact isUniformValue_concaveEnvelope _ p

/-- The first player can keep the average costs in the two states below `p₁ ^ 2` and `p₀ ^ 2`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.29 (d), with a corrected
target. -/
theorem isResponsive_below :
    (game 1).costVector.IsResponsive (below ![p.weights 1 ^ 2, p.weights 0 ^ 2]) := by
  have h := averageGameValue_le_iConvexComb 1 p zero_le_one
  simp only [one_mul] at h
  exact isResponsive_costVector _ h

/-- If the states are not equally likely, the first player cannot keep the average costs in the two
states below `p₁ / 2` and `p₀ / 2`. The textbook asks to prove that they can.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.29 (c) and (d). -/
theorem not_isApproachable_of_subset_below (hp : p.weights 0 ≠ 1 / 2)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : C ⊆ below ![p.weights 1 / 2, p.weights 0 / 2])
    (hne : C.Nonempty) (hcl : IsClosed C) (hv : Convex ℝ C) :
    ¬ (game 1).costVector.IsApproachable C := by
  rw [VectorGame.isApproachable_iff_isResponsive hne hcl.isComplete hv]
  intro h
  have h₀ := p.weights_nonneg 0
  have h₁ := p.weights_nonneg 1
  have hx : p.weights 0 = 1 - p.weights 1 := by linarith [total p]
  -- The second player chooses the first action with a probability between `1 / 2` and `p₁`.
  let q : MixedStrategy (Fin 2) := .duple 0 1 (s := (1 / 2 + p.weights 1) / 2)
    (t := (1 / 2 + p.weights 0) / 2) (by linarith) (by linarith) (by linarith)
  obtain ⟨r, hr⟩ := h q
  have e₀ : r.weights 0 * ((1 / 2 + p.weights 1) / 2) ≤ p.weights 1 / 2 := by
    simpa [VectorGame.expectedPayoff_eq_sum, Fin.sum_univ_two, costVector, game, q,
      StdSimplex.duple] using hC hr 0
  have e₁ : r.weights 1 * ((1 / 2 + p.weights 0) / 2) ≤ p.weights 0 / 2 := by
    simpa [VectorGame.expectedPayoff_eq_sum, Fin.sum_univ_two, costVector, game, q,
      StdSimplex.duple] using hC hr 1
  have hr₁ : r.weights 1 = 1 - r.weights 0 := by linarith [total r]
  rw [hr₁, hx] at e₁
  have hsq : 0 < (p.weights 1 - 1 / 2) ^ 2 := by
    refine sq_pos_of_ne_zero fun h => hp ?_
    linarith
  have hs : 0 ≤ (1 / 2 + (1 - p.weights 1)) / 2 := by linarith
  have ht : 0 ≤ (1 / 2 + p.weights 1) / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left e₀ hs, mul_le_mul_of_nonneg_left e₁ ht]

end

end GameTheoryLib.Examples.HiddenState

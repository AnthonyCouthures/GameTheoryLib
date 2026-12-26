module

public import GameTheoryLib.Repeated.IncompleteInformation.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.Repeated.IncompleteInformation.Lottery

/-!
# What the informed player can guarantee

The second player knows the state. They can draw a signal from a lottery that depends on the state
and then play as if only the signal mattered. This splits the distribution of the state into the
conditional distributions given the signal. In this way, they guarantee every average of the value
of the average game over a splitting, and therefore its concave envelope.
-/

namespace GameTheoryLib.IncompleteInfoGame

public section

open Convexity MathlibExtras MeasureTheory VectorGame

variable {S U W : Type*} [Finite S] [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
  [MeasurableSingletonClass U] [MeasurableSingletonClass W] [Nonempty U] [Nonempty W]
  (G : IncompleteInfoGame S U W)

/-- The second player can ignore the state. If they always play optimally in the average game, they
guarantee its value, in every number of stages and against every strategy of the first player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33 (a). -/
theorem exists_forall_averageGameValue_le_expectedCost (p : StdSimplex ℝ S) :
    ∃ y : MixedStrategy W, ∀ (σ : Strategy U W U) (n : ℕ), 0 < n →
      G.averageGameValue p ≤ G.expectedCost p σ (fun _ _ _ => y) n := by
  let := Fintype.ofFinite S
  obtain ⟨y, hy⟩ := G.exists_forall_averageGameValue_le p
  refine ⟨y, fun σ n hn => ?_⟩
  let H : VectorGame U W ℝ := ⟨fun u w => p.iConvexComb fun s => G.cost s u w⟩
  have hH (h : Fin n → U × W) : H.average h = p.iConvexComb fun s => (G.stateGame s).average h := by
    simp only [average, stateGame, H, smul_eq_mul]
    rw [iConvexComb_const_mul, iConvexComb_finsetSum]
  refine (le_integral_average (G := H) (fun _ _ => hy) σ hn).trans_eq ?_
  simp_rw [hH, expectedCost, iConvexComb_eq_univ_sum]
  rw [integral_finsetSum _ fun s _ =>
    Trajectory.integrable_past n fun h => p.weights s * (G.stateGame s).average h]
  exact Finset.sum_congr rfl fun s _ => integral_const_mul _ _

/-- If the distribution of the state is the average of distributions `q` with the law `μ`, the
second player can guarantee the average over `μ` of the value of the average game, in every number
of stages and against every strategy of the first player. In state `s`, they draw `q` with a
probability proportional to the product of its weights in `μ` and at `s`, and always play optimally
in the average game of `q`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33 (b) and (c),
equation (14.132). -/
theorem exists_forall_iConvexComb_le_expectedCost (μ : StdSimplex ℝ (StdSimplex ℝ S)) :
    ∃ τ : S → Strategy U W W, ∀ (σ : Strategy U W U) (n : ℕ), 0 < n →
      μ.iConvexComb G.averageGameValue ≤ G.expectedCost μ.sConvexComb σ τ n := by
  let := Fintype.ofFinite S
  choose y hy using G.exists_forall_averageGameValue_le_expectedCost
  choose m hm using fun s : S =>
    exists_mul_iConvexComb_eq μ (L := fun q => q.weights s) fun q => q.weights_nonneg s
  choose τ hτ using fun s : S => exists_strategy_integral_eq (U := U) (m s) fun q _ _ => y q
  refine ⟨τ, fun σ n hn => ?_⟩
  let I (s : S) (q : StdSimplex ℝ S) : ℝ :=
    ∫ x, (G.stateGame s).average (Trajectory.past n x) ∂pathLaw σ fun _ _ => y q
  have hweights (s : S) : μ.sConvexComb.weights s = μ.iConvexComb fun q => q.weights s := by
    rw [← iConvexComb_id, weights_iConvexComb_apply]
    rfl
  calc μ.iConvexComb G.averageGameValue
      ≤ μ.iConvexComb fun q => q.iConvexComb fun s => I s q :=
        iConvexComb_mono fun q _ => hy q σ n hn
    _ = μ.iConvexComb fun q => ∑ s, q.weights s * I s q := by simp only [iConvexComb_eq_univ_sum]
    _ = ∑ s, μ.iConvexComb fun q => q.weights s * I s q := iConvexComb_finsetSum _ _ _
    _ = ∑ s, μ.sConvexComb.weights s * (m s).iConvexComb (I s) :=
        Finset.sum_congr rfl fun s _ => by rw [hweights, hm]
    _ = G.expectedCost μ.sConvexComb σ τ n := by
        rw [expectedCost, iConvexComb_eq_univ_sum]
        exact Finset.sum_congr rfl fun s _ => by rw [hτ s σ n (G.stateGame s).average]

/-- The informed player has a strategy that guarantees the concave envelope of the value of the
average game, in every number of stages.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33 (d). -/
theorem exists_forall_concaveEnvelope_le_expectedCost (p : StdSimplex ℝ S) :
    ∃ τ : S → Strategy U W W, ∀ (σ : Strategy U W U) (n : ℕ), 0 < n →
      concaveEnvelope G.averageGameValue p ≤ G.expectedCost p σ τ n := by
  obtain ⟨μ, rfl, hμ⟩ := exists_iConvexComb_eq_concaveEnvelope G.continuous_averageGameValue p
  rw [← hμ]
  exact G.exists_forall_iConvexComb_le_expectedCost μ

end

end GameTheoryLib.IncompleteInfoGame

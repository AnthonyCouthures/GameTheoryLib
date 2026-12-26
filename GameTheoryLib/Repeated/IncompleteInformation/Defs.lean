module

public import GameTheoryLib.MathlibExtras.ConcaveEnvelope
public import GameTheoryLib.NormalForm.ZeroSum.Minimax
public import GameTheoryLib.Repeated.Approachability.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.Linarith

/-!
# Repeated games in which one player knows the state

A state is drawn once from a finite set, and each state has its own zero-sum game. The second
player learns the state, and the first player only knows its distribution. Both players then
repeat the game of this state. They observe all actions, but the first player does not observe the
costs. The first player pays the average cost to the second player.

If the second player ignores the state, the players repeat the average game. Its value as a
function of the distribution determines the value of the repeated game.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras MeasureTheory
open scoped Topology

/-- A family of zero-sum games with the same actions. The state selects one of them. The second
player knows the state, and the first player does not.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Remark 14.32. There, the informed
player is Player 1. -/
structure IncompleteInfoGame (S U W : Type*) where
  /-- In each state, the cost of the first player, which the second player receives. -/
  cost : S → U → W → ℝ

namespace IncompleteInfoGame

variable {S U W : Type*} (G : IncompleteInfoGame S U W)

/-- The repeated game in one state. Its payoff is the cost of the first player. -/
@[expose]
def stateGame (s : S) : VectorGame U W ℝ := ⟨G.cost s⟩

/-- The average game for a distribution of the state. The players play it if nobody uses
information about the state.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33. -/
@[expose]
noncomputable def averageGame (p : StdSimplex ℝ S) : ZeroSumGame U W ℝ :=
  ⟨fun u w => p.iConvexComb fun s => G.cost s u w⟩

/-- The value in mixed strategies of the average game. -/
@[expose]
noncomputable def averageGameValue (p : StdSimplex ℝ S) : ℝ :=
  ⨅ x, ⨆ y, (G.averageGame p).expectedCost x y

/-- The expected average cost of the first `n` stages. The state has the distribution `p`. The
strategy of the second player may depend on the state.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (14.78). -/
@[expose]
noncomputable def expectedCost [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSingletonClass U] [MeasurableSingletonClass W] (p : StdSimplex ℝ S)
    (σ : VectorGame.Strategy U W U) (τ : S → VectorGame.Strategy U W W) (n : ℕ) : ℝ :=
  p.iConvexComb fun s =>
    ∫ x, (G.stateGame s).average (Trajectory.past n x) ∂VectorGame.pathLaw σ (τ s)

section AverageGame

variable [Finite U] [Finite W] [Nonempty U] [Nonempty W] (p : StdSimplex ℝ S)

/-- In the average game, the first player has a mixture whose expected cost is at most the value,
against every action. -/
theorem exists_forall_le_averageGameValue :
    ∃ x : MixedStrategy U, ∀ w,
      x.iConvexComb (fun u => p.iConvexComb fun s => G.cost s u w) ≤ G.averageGameValue p := by
  obtain ⟨x, y, h⟩ := (G.averageGame p).exists_mixed_saddlePoint
  refine ⟨x, fun w => ?_⟩
  rw [averageGameValue, ((G.averageGame p).mixed_values_eq h).2]
  have h₁ : (G.averageGame p).expectedCost x (.single w) ≤ (G.averageGame p).expectedCost x y :=
    h x (.single w)
  rwa [ZeroSumGame.expectedCost_eq_iConvexComb_right, iConvexComb_single] at h₁

/-- In the average game, the second player has a mixture whose expected gain is at least the
value, against every action. -/
theorem exists_forall_averageGameValue_le :
    ∃ y : MixedStrategy W, ∀ u,
      G.averageGameValue p ≤ y.iConvexComb fun w => p.iConvexComb fun s => G.cost s u w := by
  obtain ⟨x, y, h⟩ := (G.averageGame p).exists_mixed_saddlePoint
  refine ⟨y, fun u => ?_⟩
  rw [averageGameValue, ((G.averageGame p).mixed_values_eq h).2]
  refine (h (.single u) y).trans_eq ?_
  rw [ZeroSumGame.mixedExtension_cost, ZeroSumGame.expectedCost, iConvexComb_single]
  rfl

variable {p} in
/-- If a mixture of the first player has an expected cost of at most `c` against every action,
then the value of the average game is at most `c`. -/
theorem averageGameValue_le {x : MixedStrategy U} {c : ℝ}
    (hx : ∀ w, x.iConvexComb (fun u => p.iConvexComb fun s => G.cost s u w) ≤ c) :
    G.averageGameValue p ≤ c := by
  obtain ⟨y, hy⟩ := G.exists_forall_averageGameValue_le p
  calc G.averageGameValue p = x.iConvexComb fun _ => G.averageGameValue p :=
        (iConvexComb_const x _).symm
    _ ≤ x.iConvexComb fun u => y.iConvexComb fun w => p.iConvexComb fun s => G.cost s u w :=
        iConvexComb_mono fun u _ => hy u
    _ = y.iConvexComb fun w => x.iConvexComb fun u => p.iConvexComb fun s => G.cost s u w :=
        iConvexComb_comm _ _ _
    _ ≤ y.iConvexComb fun _ => c := iConvexComb_mono fun w _ => hx w
    _ = c := iConvexComb_const y c

variable {p} in
/-- If a mixture of the second player has an expected gain of at least `c` against every action,
then the value of the average game is at least `c`. -/
theorem le_averageGameValue {y : MixedStrategy W} {c : ℝ}
    (hy : ∀ u, c ≤ y.iConvexComb fun w => p.iConvexComb fun s => G.cost s u w) :
    c ≤ G.averageGameValue p := by
  obtain ⟨x, hx⟩ := G.exists_forall_le_averageGameValue p
  calc c = x.iConvexComb fun _ => c := (iConvexComb_const x c).symm
    _ ≤ x.iConvexComb fun u => y.iConvexComb fun w => p.iConvexComb fun s => G.cost s u w :=
        iConvexComb_mono fun u _ => hy u
    _ = y.iConvexComb fun w => x.iConvexComb fun u => p.iConvexComb fun s => G.cost s u w :=
        iConvexComb_comm _ _ _
    _ ≤ y.iConvexComb fun _ => G.averageGameValue p := iConvexComb_mono fun w _ => hx w
    _ = G.averageGameValue p := iConvexComb_const y _

/-- The value of the average game depends continuously on the distribution. -/
theorem continuous_averageGameValue [Finite S] : Continuous G.averageGameValue := by
  let := Fintype.ofFinite S
  have hcost (u : U) (w : W) :
      Continuous fun p : StdSimplex ℝ S => p.iConvexComb fun s => G.cost s u w := by
    simp_rw [iConvexComb_eq_univ_sum]
    exact continuous_finsetSum _ fun s _ =>
      (StdSimplex.continuous_weights_apply (R := ℝ) s).mul continuous_const
  have key {p q : StdSimplex ℝ S} {ε : ℝ} (h : ∀ u w,
      p.iConvexComb (fun s => G.cost s u w) ≤ q.iConvexComb (fun s => G.cost s u w) + ε) :
      G.averageGameValue p ≤ G.averageGameValue q + ε := by
    obtain ⟨x, hx⟩ := G.exists_forall_le_averageGameValue q
    exact G.averageGameValue_le (x := x) fun w =>
      (iConvexComb_le_add x fun u _ => h u w).trans (add_le_add_left (hx w) ε)
  refine continuous_iff_continuousAt.mpr fun p => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hev : ∀ᶠ q in 𝓝 p, ∀ u w, dist (q.iConvexComb fun s => G.cost s u w)
      (p.iConvexComb fun s => G.cost s u w) < ε / 2 :=
    Filter.eventually_all.mpr fun u => Filter.eventually_all.mpr fun w =>
      Metric.tendsto_nhds.mp (hcost u w).continuousAt _ (half_pos hε)
  filter_upwards [hev] with q hq
  have h₁ := key (p := q) (q := p) (ε := ε / 2) fun u w => by
    linarith [(abs_lt.mp (hq u w)).2]
  have h₂ := key (p := p) (q := q) (ε := ε / 2) fun u w => by
    linarith [(abs_lt.mp (hq u w)).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end AverageGame

end IncompleteInfoGame

end

end GameTheoryLib

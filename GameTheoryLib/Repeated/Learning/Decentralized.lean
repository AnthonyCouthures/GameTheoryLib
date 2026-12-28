module

public import GameTheoryLib.NormalForm.VariationalStability
public import GameTheoryLib.Repeated.Learning.Convergence

import Mathlib.Data.Fintype.Order

/-!
# Learning without knowing the weights

Each player runs dual averaging on their own payoff gradient with their own regularizer.
Stability and monotonicity often hold only after scaling the gradients by player weights.
Scaling the scores and the regularizers by the same weights leaves the play unchanged, so
convergence does not require the players to know the weights.
-/

namespace GameTheoryLib

public section

open Filter MathlibExtras Topology WithLp

variable {N : Type*} [Fintype N] {V : N → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] {Q : ∀ i, V i → V i} {h : ∀ i, V i → ℝ} {m r : N → ℝ}
  {γ : ℕ → ℝ} {Y : ℕ → PiLp 2 V}

/-- Scaling the scores of dual averaging by player weights gives dual averaging for the
scaled field, with mirror maps that undo the scaling. -/
theorem IsDualAveraging.rescale {F F' : PiLp 2 V → PiLp 2 V} (hr : ∀ i, r i ≠ 0)
    (hF : ∀ x i, F' x i = r i • F x i)
    (hY : IsDualAveraging F (fun y => toLp 2 fun i => Q i (y i)) γ Y) :
    IsDualAveraging F' (fun y => toLp 2 fun i => Q i ((r i)⁻¹ • y i)) γ
      fun n => toLp 2 fun i => r i • Y n i := by
  intro n
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, hF, hY n, inv_smul_smul₀ (hr _), smul_sub]
  rw [smul_comm]

namespace ConstrainedGame

variable [DecidableEq N] [∀ i, CompleteSpace (V i)] {G : ConstrainedGame N V ℝ}

/-- Unweighted dual averaging lets each player add their own scaled payoff gradient to
their own score. -/
theorem isDualAveraging_iff :
    IsDualAveraging (G.weightedGradient fun _ => 1) (fun y => toLp 2 fun i => Q i (y i)) γ Y ↔
      ∀ n i, Y (n + 1) i = Y n i +
        γ n • gradient (G.ownPayoff (fun j => Q j (Y n j)) i) (Q i (Y n i)) := by
  refine forall_congr' fun n => ⟨fun h i => ?_, fun h => ?_⟩
  · rw [h]
    simp [weightedGradient]
  · ext i
    rw [h]
    simp [weightedGradient]

variable (hY : IsDualAveraging (G.weightedGradient fun _ => 1)
    (fun y => toLp 2 fun i => Q i (y i)) γ Y)
  (hQ : ∀ i, IsMirrorMap (G.actions i) (h i) (Q i))
  (hh : ∀ i, StrongConvexOn (G.actions i) (m i) (h i)) (hm : ∀ i, 0 < m i) (hr : ∀ i, 0 < r i)
  (hK : IsCompact G.feasible) (hF : ContinuousOn (G.weightedGradient r) G.feasible)
  (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2)

include hY hQ hh hm hr hK hF hγ hdiv hsq

/-- If a set is variationally stable for some positive player weights, players who follow
their unweighted payoff gradients approach it.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Theorem 4.7, for exact gradients and weights equal
to one. See `IsDualAveraging.tendsto_infDist` for the step sizes of Theorem 4.6. -/
theorem tendsto_infDist_of_isVariationallyStable {S : Set (PiLp 2 V)}
    (hS : IsVariationallyStable G.feasible (G.weightedGradient r) S) :
    Tendsto (fun n => Metric.infDist (toLp 2 fun i => Q i (Y n i)) S) atTop (𝓝 0) := by
  obtain ⟨c, hc, hle⟩ : ∃ c > (0 : ℝ), ∀ i, c ≤ r i * m i := by
    rcases isEmpty_or_nonempty N with _ | _
    · exact ⟨1, one_pos, isEmptyElim⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min fun i => r i * m i
      exact ⟨_, mul_pos (hr j) (hm j), hj⟩
  have hY' := hY.rescale (F' := G.weightedGradient r) (fun i => (hr i).ne') fun x i => by
    simp [weightedGradient]
  have := hY'.tendsto_infDist (IsMirrorMap.pi fun i => (hQ i).const_mul (hr i))
    (strongConvexOn_pi_sum (fun i => (hh i).1) fun i =>
      (strongConvexOn_const_mul (hh i) (hr i).le).mono (hle i)) hc hK hF hS hγ hdiv hsq
  simpa only [inv_smul_smul₀ (hr _).ne'] using this

/-- If the payoff gradients are strictly monotone for some positive player weights,
unweighted dual averaging converges to the Nash equilibrium. -/
theorem tendsto_of_strictlyMonotoneOn {σ : G.toStrategicGame.Profile}
    (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hd : ∀ i, DifferentiableAt ℝ (G.ownPayoff (G.profileEquiv σ).val i) (σ i).val)
    (hmono : StrictlyMonotoneOn G.feasible (G.weightedGradient r)) :
    Tendsto (fun n => toLp 2 fun i => Q i (Y n i)) atTop (𝓝 (G.profileEquiv σ : PiLp 2 V)) := by
  have := tendsto_infDist_of_isVariationallyStable hY hQ hh hm hr hK hF hγ hdiv hsq
    (isVariationallyStable_of_strictlyMonotoneOn hr (fun i => (hh i).1) hσ hd hmono)
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Metric.infDist_singleton] using this)

end ConstrainedGame

end

end GameTheoryLib

module

public import GameTheoryLib.Repeated.Learning.Decentralized

/-!
# Dual averaging in games with a concave potential

If a game on compact action sets has a concave differentiable potential, dual averaging
on the players' own payoff gradients approaches the set of pure Nash equilibria. This
also holds for a weighted potential, and the players need not know their weights.
-/

namespace GameTheoryLib.ConstrainedGame

public section

open Filter Finset MathlibExtras Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] {G : ConstrainedGame N E ℝ}
  {w : N → ℝ} {P : PiLp 2 E → ℝ} {h : PiLp 2 E → ℝ} {Q : PiLp 2 E → PiLp 2 E} {m : ℝ}
  {γ : ℕ → ℝ} {Y : ℕ → PiLp 2 E}

section Joint

variable (hw : ∀ i, 0 < w i)
  (hP : G.toStrategicGame.IsWeightedPotential w fun σ => P (G.profileEquiv σ))
  (hconc : ConcaveOn ℝ G.feasible P) (hPd : DifferentiableOn ℝ P G.feasible)
  (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))
  (hY : IsDualAveraging (G.weightedGradient fun i => (w i)⁻¹) Q γ Y)
  (hQ : IsMirrorMap G.feasible h Q) (hh : StrongConvexOn G.feasible m h) (hm : 0 < m)
  (hγ : ∀ n, 0 ≤ γ n)

include hw hP hconc hPd hd hY hQ hh hm hγ

/-- The weighted potential gaps along dual averaging are bounded. Dividing by the total step
size bounds the smallest gap and the weighted average gap.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Theorem 6.2, for exact gradients. The reference bounds the
inner product of the gradients with the displacement to the equilibria. The potential gap is
at most this inner product (`sub_le_inner_weightedGradient`). -/
theorem sum_potential_sub_le {p : PiLp 2 E} (hp : p ∈ G.feasible) (n : ℕ) :
    ∑ k ∈ range n, γ k * (P p - P (Q (Y k))) ≤
      fenchelCoupling h Q p (Y 0) + (∑ k ∈ range n,
        γ k ^ 2 * ‖G.weightedGradient (fun i => (w i)⁻¹) (Q (Y k))‖ ^ 2) / (2 * m) :=
  (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (sub_le_inner_weightedGradient hw hP hconc hPd hd (hQ (Y k)).1 hp) (hγ k)).trans
      (hY.sum_inner_le hQ hh hm hp n)

/-- In a game with compact action sets and a concave differentiable weighted potential, dual
averaging on the scaled gradients approaches the pure Nash equilibria. The regularizer can
couple the players.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Corollary 4.9, for exact gradients. See
`IsDualAveraging.tendsto_infDist` for the step sizes of Theorem 4.6. -/
theorem tendsto_infDist_isNashEquilibrium (hne : G.feasible.Nonempty)
    (hK : IsCompact G.feasible)
    (hF : ContinuousOn (G.weightedGradient fun i => (w i)⁻¹) G.feasible)
    (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Metric.infDist (Q (Y n))
      ((fun σ => (G.profileEquiv σ : PiLp 2 E)) '' {σ | G.toStrategicGame.IsNashEquilibrium σ}))
      atTop (𝓝 0) := by
  rw [image_isNashEquilibrium_eq hw hP hconc hPd]
  exact hY.tendsto_infDist hQ hh hm hK hF (isVariationallyStable_of_concaveOn_potential hw hP
    hconc hPd hd (hK.exists_isMaxOn hne hPd.continuousOn)) hγ hdiv hsq

end Joint

/-- With a concave differentiable weighted potential, players who follow their own payoff
gradients approach the pure Nash equilibria. They need not know the weights.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Corollary 4.9, for exact gradients and potentials. See
`IsDualAveraging.tendsto_infDist` for the step sizes of Theorem 4.6. -/
theorem tendsto_infDist_isNashEquilibrium_of_potential {Q : ∀ i, E i → E i} {h : ∀ i, E i → ℝ}
    {m : N → ℝ} (hw : ∀ i, 0 < w i)
    (hP : G.toStrategicGame.IsWeightedPotential w fun σ => P (G.profileEquiv σ))
    (hconc : ConcaveOn ℝ G.feasible P) (hPd : DifferentiableOn ℝ P G.feasible)
    (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))
    (hY : IsDualAveraging (G.weightedGradient fun _ => 1)
      (fun y => WithLp.toLp 2 fun i => Q i (y i)) γ Y)
    (hQ : ∀ i, IsMirrorMap (G.actions i) (h i) (Q i))
    (hh : ∀ i, StrongConvexOn (G.actions i) (m i) (h i)) (hm : ∀ i, 0 < m i)
    (hne : G.feasible.Nonempty) (hK : IsCompact G.feasible)
    (hF : ContinuousOn (G.weightedGradient fun i => (w i)⁻¹) G.feasible)
    (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Metric.infDist (WithLp.toLp 2 fun i => Q i (Y n i))
      ((fun σ => (G.profileEquiv σ : PiLp 2 E)) '' {σ | G.toStrategicGame.IsNashEquilibrium σ}))
      atTop (𝓝 0) := by
  rw [image_isNashEquilibrium_eq hw hP hconc hPd]
  exact tendsto_infDist_of_isVariationallyStable hY hQ hh hm (fun i => inv_pos.mpr (hw i)) hK hF
    hγ hdiv hsq (isVariationallyStable_of_concaveOn_potential hw hP hconc hPd hd
      (hK.exists_isMaxOn hne hPd.continuousOn))

end

end GameTheoryLib.ConstrainedGame

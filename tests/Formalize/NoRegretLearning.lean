import GameTheoryLib.Repeated.NoRegret
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Tutorial 4: Prove a no-regret bound and bridge to CCE and Price of Anarchy

In any finite strategic game whose payoffs lie in `[-1, 0]` (equivalently,
costs in `[0, 1]`), independent players running horizon-tuned Hedge achieve
`√(T log |Aᵢ| / 2)` external regret. Feeding this bound into GameTheoryLib's
bridges yields both an explicit `ε`-CCE convergence rate and a finite-time
Price of Anarchy bound for smooth games.
-/

open GameTheoryLib Convexity Finset MathlibExtras NoRegret Real

namespace Formalize.NoRegretLearning

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- Payoffs in `[-1, 0]` keep every player's expected deviation loss in `[0, 1]`. -/
theorem deviationLoss_mem_Icc (hpay : ∀ σ i, G.payoff σ i ∈ Set.Icc (-1 : ℝ) 0)
    (p : G.mixedExtension.Profile) (i : N) (a : G.strategy i) :
    G.deviationLoss p i a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold StrategicGame.deviationLoss
  have hlo : (independentProduct p).iConvexComb
      (fun s => G.payoff (StrategicGame.deviate s i a) i) ≤ 0 := by
    rw [← iConvexComb_const (independentProduct p) (0 : ℝ)]
    exact iConvexComb_mono fun s _ => (hpay _ i).2
  have hhi : (-1 : ℝ) ≤ (independentProduct p).iConvexComb
      (fun s => G.payoff (StrategicGame.deviate s i a) i) := by
    rw [← iConvexComb_const (independentProduct p) (-1 : ℝ)]
    exact iConvexComb_mono fun s _ => (hpay _ i).1
  exact ⟨by linarith, by linarith⟩

variable [∀ i, Fintype (G.strategy i)] [∀ i, Nonempty (G.strategy i)]

/-- Each player running tuned Hedge against their deviation losses incurs external
regret at most `√(T log |Aᵢ| / 2)`. The hypothesis `hp` is not circular: `hedge _ _ t`
only reads the losses of rounds before `t`. -/
theorem hedge_regret_le {T : ℕ} (hT : 0 < T)
    (hpay : ∀ σ i, G.payoff σ i ∈ Set.Icc (-1 : ℝ) 0)
    (p : ℕ → G.mixedExtension.Profile) (i : N) (hcard : 1 < Fintype.card (G.strategy i))
    (hp : ∀ t < T,
      p t i = hedge (√(8 * log (Fintype.card (G.strategy i)) / T))
        (fun s => G.deviationLoss (p s) i) t) :
    externalRegret (fun t => p t i) (fun t => G.deviationLoss (p t) i) T ≤
      √(T * log (Fintype.card (G.strategy i)) / 2) := by
  have h := externalRegret_hedge_tuned_le hT hcard
    (loss := fun s => G.deviationLoss (p s) i)
    fun t _ a => deviationLoss_mem_Icc hpay (p t) i a
  refine le_trans (le_of_eq ?_) h
  unfold externalRegret
  congr 1
  exact sum_congr rfl fun t ht => by dsimp only; rw [hp t (mem_range.mp ht)]

/-- When all players run tuned Hedge, the empirical joint distribution is an
explicit `ε`-coarse correlated equilibrium with `ε = maxᵢ √(T log |Aᵢ| / 2) / T`. -/
theorem hedge_empirical_isApproxCCE [Nonempty N] {T : ℕ} (hT : 0 < T)
    (hpay : ∀ σ i, G.payoff σ i ∈ Set.Icc (-1 : ℝ) 0)
    (p : ℕ → G.mixedExtension.Profile) (hcard : ∀ i, 1 < Fintype.card (G.strategy i))
    (hp : ∀ i, ∀ t < T,
      p t i = hedge (√(8 * log (Fintype.card (G.strategy i)) / T))
        (fun s => G.deviationLoss (p s) i) t) :
    G.IsApproxCCE (empirical hT fun t => independentProduct (p t))
      (⨆ i, √(T * log (Fintype.card (G.strategy i)) / 2) / T) := by
  refine G.isApproxCCE_of_externalRegret_le hT p _ fun i => ?_
  exact div_le_div_of_nonneg_right
    (hedge_regret_le hT hpay p i (hcard i) (hp i)) (by positivity)

/-- In a `(λ, μ)`-smooth game, combining smoothness with Hedge regret bounds the
total expected objective over `T` rounds directly in terms of `C τ`. Dividing by `T`
gives a bound on the time average. -/
theorem hedge_smooth_cost_le {C : G.Profile → ℝ} {lam mu : ℝ} {τ : G.Profile} {T : ℕ}
    (hT : 0 < T) (hSmooth : G.IsSmoothAt C lam mu τ) (hC : ∀ σ, C σ ≤ G.socialCost σ)
    (hpay : ∀ σ i, G.payoff σ i ∈ Set.Icc (-1 : ℝ) 0)
    (p : ℕ → G.mixedExtension.Profile) (hcard : ∀ i, 1 < Fintype.card (G.strategy i))
    (hp : ∀ i, ∀ t < T,
      p t i = hedge (√(8 * log (Fintype.card (G.strategy i)) / T))
        (fun s => G.deviationLoss (p s) i) t) :
    (1 - mu) * ∑ t ∈ range T, (independentProduct (p t)).iConvexComb C ≤
      T * (lam * C τ) + ∑ i, √(T * log (Fintype.card (G.strategy i)) / 2) := by
  refine (hSmooth.mul_sum_iConvexComb_le hC p T).trans ?_
  gcongr with i
  exact hedge_regret_le hT hpay p i (hcard i) (hp i)

end Formalize.NoRegretLearning

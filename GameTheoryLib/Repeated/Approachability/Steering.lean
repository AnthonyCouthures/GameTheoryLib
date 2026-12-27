module

public import GameTheoryLib.MathlibExtras.MetricProjection
public import GameTheoryLib.Repeated.Approachability.Response

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steering the average payoff toward a target

Blackwell's strategy looks at the point of the target closest to the current average. It chooses
a mixture whose expected payoff lies on the side of the target, whatever the opponent does. The
expected squared distance of the average from the target is then at most a constant divided by
the number of stages.
-/

namespace GameTheoryLib.VectorGame

public section

open Convexity MathlibExtras MeasureTheory
open scoped RealInnerProductSpace

variable {U W E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (G : VectorGame U W E) {S : Set E} (hne : S.Nonempty) (hc : IsComplete S) (hv : Convex ℝ S)

/-- After every history, let `a` be the average payoff and `y` the closest point of the target.
The strategy steers toward the target if it chooses a mixture whose expected payoff lies in the
half-space that contains the target and is bounded by the hyperplane through `y` orthogonal to
`a - y`, for every action of the opponent. If `a` is in the target, this is no restriction.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 14.12 and the proof of
Theorem 14.14. -/
@[expose]
def Steers (σ : Strategy U W U) : Prop :=
  ∀ (n : ℕ) (h : Fin n → U × W) (w : W),
    (σ n h).iConvexComb (fun u =>
      ⟪G.average h - metricProjection hne hc hv (G.average h), G.payoff u w⟫) ≤
        ⟪G.average h - metricProjection hne hc hv (G.average h),
          metricProjection hne hc hv (G.average h)⟫

variable {G}

/-- If every mixture of the opponent has a response in the target, some strategy steers toward
the target.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 14.24, (a) implies (b). -/
theorem IsResponsive.exists_steers [Finite U] [Finite W] [Nonempty U] [Nonempty W]
    (h : G.IsResponsive S) : ∃ σ, G.Steers hne hc hv σ := by
  have key (a : E) : ∃ p : MixedStrategy U, ∀ w,
      p.iConvexComb (fun u => ⟪a - metricProjection hne hc hv a, G.payoff u w⟫) ≤
        ⟪a - metricProjection hne hc hv a, metricProjection hne hc hv a⟫ :=
    h.exists_iConvexComb_le (innerₛₗ ℝ (a - metricProjection hne hc hv a)) fun z hz => by
      have h₁ := metricProjection_inner_le_zero hne hc hv a z hz
      rw [inner_sub_right, sub_nonpos] at h₁
      exact h₁
  choose p hp using key
  exact ⟨fun _ h => p (G.average h), fun _ h => hp (G.average h)⟩

/-- The squared distance of the sum of the vectors from `n` times the target. -/
private noncomputable def energy (G : VectorGame U W E) (S : Set E) {n : ℕ}
    (h : Fin n → U × W) : ℝ :=
  (n * Metric.infDist (G.average h) S) ^ 2

/-- The change of the energy in one stage, before taking expectations. Here `y` is a point of `S`
closest to the current average. -/
private theorem energy_succ_le {y : E} (hyS : y ∈ S) {K : ℝ} (n : ℕ) (x : ℕ → U × W)
    (hy : ‖G.average (Trajectory.past n x) - y‖ =
      Metric.infDist (G.average (Trajectory.past n x)) S)
    (hg : ‖G.payoff (x n).1 (x n).2 - y‖ ≤ K) :
    energy G S (Trajectory.past (n + 1) x) ≤ energy G S (Trajectory.past n x) +
      2 * n * ⟪G.average (Trajectory.past n x) - y, G.payoff (x n).1 (x n).2 - y⟫ + K ^ 2 := by
  set a := G.average (Trajectory.past n x)
  set g := G.payoff (x n).1 (x n).2
  set a' := G.average (Trajectory.past (n + 1) x)
  have hsum : ((n + 1 : ℕ) : ℝ) • (a' - y) = (n : ℝ) • (a - y) + (g - y) := by
    rw [smul_sub, G.smul_average_past_succ n x]
    push_cast
    module
  have hdist : ((n + 1 : ℕ) : ℝ) * Metric.infDist a' S ≤ ‖(n : ℝ) • (a - y) + (g - y)‖ := by
    rw [← hsum, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hyS) (Nat.cast_nonneg _)
  have h₀ : 0 ≤ ((n + 1 : ℕ) : ℝ) * Metric.infDist a' S :=
    mul_nonneg (Nat.cast_nonneg _) Metric.infDist_nonneg
  calc energy G S (Trajectory.past (n + 1) x)
      ≤ ‖(n : ℝ) • (a - y) + (g - y)‖ ^ 2 := pow_le_pow_left₀ h₀ hdist 2
    _ = (n * Metric.infDist a S) ^ 2 + 2 * n * ⟪a - y, g - y⟫ + ‖g - y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n), hy,
          real_inner_smul_left]
        ring
    _ ≤ _ := by
        have := pow_le_pow_left₀ (norm_nonneg _) hg 2
        simp only [energy]
        linarith

variable [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
  [MeasurableSingletonClass U] [MeasurableSingletonClass W]

/-- Suppose that the first player always finds a point `y` of the target closest to the current
average, and a mixture whose expected payoff lies on the side of `y` away from the average. If no
payoff is farther than `K` from these points, then the expected squared distance of the average
payoff from the target after `n` stages is at most `K² / n`, for every strategy of the opponent. The
target need not be convex or closed.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Lemma 14.15. There, `K` is twice a
bound on the norms of the payoffs and of the points of the target. -/
theorem integral_sq_infDist_le_of_closest {σ : Strategy U W U} {y : (n : ℕ) → (Fin n → U × W) → E}
    (hyS : ∀ n h, 0 < n → y n h ∈ S) {K : ℝ}
    (hy : ∀ n h, 0 < n → ‖G.average h - y n h‖ = Metric.infDist (G.average h) S)
    (hK : ∀ n h u w, 0 < n → ‖G.payoff u w - y n h‖ ≤ K)
    (hσ : ∀ n h w, 0 < n →
      (σ n h).iConvexComb (fun u => ⟪G.average h - y n h, G.payoff u w - y n h⟫) ≤ 0)
    (τ : Strategy U W W) {n : ℕ} (hn : 0 < n) :
    ∫ x, Metric.infDist (G.average (Trajectory.past n x)) S ^ 2 ∂pathLaw σ τ ≤ K ^ 2 / n := by
  have hE (n : ℕ) : ∫ x, energy G S (Trajectory.past n x) ∂pathLaw σ τ ≤ n * K ^ 2 := by
    induction n with
    | zero => simp [energy]
    | succ n ih =>
      let F (h : Fin n → U × W) (s : U × W) : ℝ := energy G S h +
        2 * n * ⟪G.average h - y n h, G.payoff s.1 s.2 - y n h⟫ + K ^ 2
      have hstage (x : ℕ → U × W) : energy G S (Trajectory.past (n + 1) x) ≤
          F (Trajectory.past n x) (x n) := by
        rcases n.eq_zero_or_pos with rfl | hn
        · -- The first average is a payoff.
          have h₁ : G.average (Trajectory.past 1 x) = G.payoff (x 0).1 (x 0).2 := by
            simp [average, Trajectory.past]
          have h₀ : Metric.infDist (G.payoff (x 0).1 (x 0).2) S ≤ K :=
            (Metric.infDist_le_dist_of_mem (hyS 1 (fun _ => x 0) one_pos)).trans
              ((dist_eq_norm _ _).trans_le (hK 1 _ _ _ one_pos))
          have h₂ := pow_le_pow_left₀ Metric.infDist_nonneg h₀ 2
          simpa [F, energy, h₁] using h₂
        · exact energy_succ_le (hyS n _ hn) n x (hy n _ hn) (hK n _ _ _ hn)
      have hstep (h : Fin n → U × W) :
          (playDist σ τ n h).iConvexComb (F h) ≤ energy G S h + K ^ 2 := by
        rw [playDist_average, iConvexComb_comm]
        refine (iConvexComb_mono fun w _ => ?_).trans_eq (iConvexComb_const (τ n h) _)
        have hF : (fun u => F h (u, w)) = fun u =>
            2 * n * ⟪G.average h - y n h, G.payoff u w - y n h⟫ + (energy G S h + K ^ 2) := by
          funext u
          simp only [F]
          ring
        rw [hF, iConvexComb_add_const, iConvexComb_const_mul]
        rcases n.eq_zero_or_pos with rfl | hn
        · simp
        · have h₁ := mul_le_mul_of_nonneg_left (hσ n h w hn) (by positivity : (0 : ℝ) ≤ 2 * n)
          linarith
      calc ∫ x, energy G S (Trajectory.past (n + 1) x) ∂pathLaw σ τ
          ≤ ∫ x, F (Trajectory.past n x) (x n) ∂pathLaw σ τ :=
            integral_mono (Trajectory.integrable_past (n + 1) fun h => energy G S h)
              (Trajectory.integrable_past (n + 1) fun h =>
                F (fun i => h i.castSucc) (h (Fin.last n)))
              hstage
        _ = ∫ x, (playDist σ τ n (Trajectory.past n x)).iConvexComb (F (Trajectory.past n x))
              ∂pathLaw σ τ := Trajectory.integral_step (playDist σ τ) n F
        _ ≤ ∫ x, (energy G S (Trajectory.past n x) + K ^ 2) ∂pathLaw σ τ :=
            integral_mono (Trajectory.integrable_past n fun h =>
              (playDist σ τ n h).iConvexComb (F h))
              (Trajectory.integrable_past n fun h => energy G S h + K ^ 2)
              fun x => hstep _
        _ = ∫ x, energy G S (Trajectory.past n x) ∂pathLaw σ τ + K ^ 2 := by
            rw [integral_add (Trajectory.integrable_past n fun h => energy G S h)
              (integrable_const _), integral_const, probReal_univ, one_smul]
        _ ≤ ((n + 1 : ℕ) : ℝ) * K ^ 2 := by
            push_cast
            linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h₁ := hE n
  simp only [energy, mul_pow (n : ℝ), integral_const_mul] at h₁
  rw [le_div_iff₀ hn']
  refine le_of_mul_le_mul_left ?_ hn'
  linarith

/-- Let `z` be a point of the target within `M` of every payoff. If the first player steers toward
the target, then the expected squared distance of the average payoff from the target after `n`
stages is at most `4 M² / n`, for every strategy of the opponent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Lemma 14.15. There, `M` bounds the
norms of the payoffs and of the points of the target. -/
theorem Steers.integral_sq_infDist_le {σ : Strategy U W U} (hσ : G.Steers hne hc hv σ)
    (τ : Strategy U W W) {z : E} (hz : z ∈ S) {M : ℝ} (hM : ∀ u w, ‖G.payoff u w - z‖ ≤ M)
    {n : ℕ} (hn : 0 < n) :
    ∫ x, Metric.infDist (G.average (Trajectory.past n x)) S ^ 2 ∂pathLaw σ τ ≤
      (2 * M) ^ 2 / n := by
  let y (n : ℕ) (h : Fin n → U × W) : E := metricProjection hne hc hv (G.average h)
  have hyS (n : ℕ) (h : Fin n → U × W) : y n h ∈ S := (metricProjection hne hc hv _).2
  refine integral_sq_infDist_le_of_closest (y := y) (fun n h _ => hyS n h)
    (fun _ _ _ => norm_sub_metricProjection hne hc hv _) (fun n h u w hn => ?_)
    (fun n h w _ => ?_) τ hn
  · -- The projection is nonexpansive, so the closest point is within `M` of `z` too.
    have h₁ : ‖y n h - z‖ ≤ M := by
      have hPz : (metricProjection hne hc hv z : E) = z := by
        have := (metricProjection_eq_iff hne hc hv z ⟨z, hz⟩).mpr fun w _ => by simp
        exact congrArg Subtype.val this
      have h₂ := (lipschitzWith_metricProjection hne hc hv).dist_le_mul (G.average h) z
      rw [Subtype.dist_eq, hPz, NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h₂
      exact h₂.trans (norm_average_sub_le hM hn _)
    calc ‖G.payoff u w - y n h‖
        = ‖(G.payoff u w - z) - (y n h - z)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖G.payoff u w - z‖ + ‖y n h - z‖ := norm_sub_le _ _
      _ ≤ 2 * M := by linarith [hM u w]
  · have h₁ : (fun u => ⟪G.average h - y n h, G.payoff u w - y n h⟫) =
        fun u => ⟪G.average h - y n h, G.payoff u w⟫ + -⟪G.average h - y n h, y n h⟫ := by
      funext u
      rw [inner_sub_right, sub_eq_add_neg]
    rw [h₁, iConvexComb_add_const]
    linarith [hσ n h w]

/-- If every mixture of the opponent has a response in the target, some strategy keeps the
expected squared distance of the average payoff from the target below `4 M² / n` after `n` stages,
against every opponent. Here `M` bounds the distances between payoffs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Lemma 14.15 and Theorem 14.24. -/
theorem IsResponsive.exists_forall_integral_sq_infDist_le [Nonempty U] [Nonempty W]
    (h : G.IsResponsive S) (hc : IsComplete S) (hv : Convex ℝ S) {M : ℝ}
    (hM : ∀ u w u' w', ‖G.payoff u w - G.payoff u' w'‖ ≤ M) :
    ∃ σ : Strategy U W U, ∀ (τ : Strategy U W W) (n : ℕ), 0 < n →
      ∫ x, Metric.infDist (G.average (Trajectory.past n x)) S ^ 2 ∂pathLaw σ τ ≤
        (2 * M) ^ 2 / n := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite W
  let q : MixedStrategy W := .single (Classical.arbitrary W)
  obtain ⟨p, hp⟩ := h q
  obtain ⟨σ, hσ⟩ := h.exists_steers ⟨_, hp⟩ hc hv
  refine ⟨σ, fun τ n hn => hσ.integral_sq_infDist_le _ hc hv τ hp (fun u w => ?_) hn⟩
  -- The expected payoff is an average of payoffs, so it is within `M` of each of them.
  have hball : G.expectedPayoff p q ∈ Metric.closedBall (G.payoff u w) M := by
    rw [expectedPayoff_eq_sum]
    refine (convex_closedBall _ _).sum_mem (fun i _ => p.weights_nonneg i) ?_ fun u' _ =>
      (convex_closedBall _ _).sum_mem (fun i _ => q.weights_nonneg i) ?_ fun w' _ => ?_
    · simp
    · simp
    · rw [mem_closedBall_iff_norm]
      exact hM _ _ _ _
  rw [norm_sub_rev]
  exact mem_closedBall_iff_norm.mp hball

end

end GameTheoryLib.VectorGame

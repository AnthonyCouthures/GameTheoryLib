module

public import GameTheoryLib.MathlibExtras.VariationalInequality
public import GameTheoryLib.Repeated.NoRegret.DualAveraging
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import GameTheoryLib.MathlibExtras.StepSizes
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of dual averaging

All players run dual averaging on their own payoff gradients, which gives one recursion
driven by the joint field. If a set is variationally stable and the steps are square
summable but not summable, the actual play approaches this set, not only its average.
The regularizer can be any strongly convex function, and the field need not be Lipschitz.
-/

namespace GameTheoryLib

public section

open Filter Finset MathlibExtras NoRegret Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K S : Set E} {F : E → E}
  {h : E → ℝ} {Q : E → E} {m : ℝ} {γ : ℕ → ℝ} {Y : ℕ → E}

/-- Scores `Y` follow dual averaging for the field `F` when each round subtracts the field at
the mirrored score, scaled by the step size. For payoff gradients `v` the field is `F = -v`,
so the sign is opposite to the reference.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), §3, equation (DA), with exact gradients. -/
@[expose] def IsDualAveraging (F Q : E → E) (γ : ℕ → ℝ) (Y : ℕ → E) : Prop :=
  ∀ n, Y (n + 1) = Y n - γ n • F (Q (Y n))

namespace IsDualAveraging

/-- The recursion is the regret-minimizing score process for the payoff vectors `-F (Q (Y k))`. -/
theorem eq_score (hY : IsDualAveraging F Q γ Y) (n : ℕ) :
    Y n = score γ (fun k => -F (Q (Y k))) (Y 0) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [score_succ, ← ih, hY n, smul_neg, sub_eq_add_neg]

/-- Along dual averaging, the weighted inner products of the field with the displacement
from any feasible point are bounded by the initial coupling and the squared steps.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), equation (6.9) with exact gradients. -/
theorem sum_inner_le (hY : IsDualAveraging F Q γ Y) (hQ : IsMirrorMap K h Q)
    (hh : StrongConvexOn K m h) (hm : 0 < m) {p : E} (hp : p ∈ K) (n : ℕ) :
    ∑ k ∈ range n, γ k * ⟪F (Q (Y k)), Q (Y k) - p⟫ ≤
      fenchelCoupling h Q p (Y 0) +
        (∑ k ∈ range n, γ k ^ 2 * ‖F (Q (Y k))‖ ^ 2) / (2 * m) := by
  have := sum_inner_le_fenchelCoupling hQ hh hm γ (fun k => -F (Q (Y k))) (Y 0) hp n
  simp only [← hY.eq_score, norm_neg] at this
  refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) this
  rw [inner_neg_left, ← inner_neg_right, neg_sub]

/-- For a strongly monotone field, the weighted squared distances to a solution of the
variational inequality are bounded. Dividing by the total step size bounds the weighted
average and the smallest squared distance. This is not a rate for the last iterate.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), a consequence of equation (6.9) with exact gradients. In the
reference, §6.1 assumes strong stability, which is weaker than strong monotonicity. -/
theorem sum_sq_norm_sub_le (hY : IsDualAveraging F Q γ Y) (hQ : IsMirrorMap K h Q)
    (hh : StrongConvexOn K m h) (hm : 0 < m) (hγ : ∀ n, 0 ≤ γ n) {μ : ℝ}
    (hF : StronglyMonotoneOn K F μ) {p : K} (hp : SolvesVI K F p) (n : ℕ) :
    μ * ∑ k ∈ range n, γ k * ‖Q (Y k) - p‖ ^ 2 ≤
      fenchelCoupling h Q p (Y 0) +
        (∑ k ∈ range n, γ k ^ 2 * ‖F (Q (Y k))‖ ^ 2) / (2 * m) := by
  refine le_trans ?_ (hY.sum_inner_le hQ hh hm p.property n)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have h₁ := hF _ (hQ (Y k)).1 p p.property
  have h₂ := hp _ (hQ (Y k)).1
  rw [inner_sub_left] at h₁
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂]) (hγ k)

/-- For a strongly monotone field with modulus `μ`, `n` rounds with the constant step
`√(2 * m * Ω / n) / V` bring the average squared distance to the solution down to
`V * √(2 * Ω / (m * n)) / μ`. Here `V` bounds the field and `Ω` bounds the initial coupling. The
step depends on the horizon, and this is not a rate for the last iterate.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Corollary 6.3, for exact gradients. The reference bounds the
average distance under strong stability, which is weaker than strong monotonicity. -/
theorem average_sq_norm_sub_le {V Ω : ℝ} {n : ℕ}
    (hY : IsDualAveraging F Q (fun _ => √(2 * m * Ω / n) / V) Y) (hQ : IsMirrorMap K h Q)
    (hh : StrongConvexOn K m h) (hm : 0 < m) {μ : ℝ} (hF : StronglyMonotoneOn K F μ) {p : K}
    (hp : SolvesVI K F p) (hV : 0 < V) (hFV : ∀ x ∈ K, ‖F x‖ ≤ V) (hΩ : 0 < Ω)
    (hpΩ : fenchelCoupling h Q p (Y 0) ≤ Ω) :
    μ * ((∑ k ∈ range n, ‖Q (Y k) - p‖ ^ 2) / n) ≤ V * √(2 * Ω / (m * n)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let s := √(2 * Ω / (m * n))
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs₂ : m * n * s ^ 2 = 2 * Ω := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hstep : √(2 * m * Ω / n) = m * s := by
    rw [show 2 * m * Ω / n = m ^ 2 * (2 * Ω / (m * n)) by field_simp,
      Real.sqrt_mul (sq_nonneg m), Real.sqrt_sq hm.le]
  rw [hstep] at hY
  have hsum := hY.sum_sq_norm_sub_le hQ hh hm (fun _ => by positivity) hF hp n
  have hsq : ∑ k ∈ range n, (m * s / V) ^ 2 * ‖F (Q (Y k))‖ ^ 2 ≤ n * (m * s) ^ 2 := by
    refine (sum_le_card_nsmul _ _ ((m * s) ^ 2) fun k _ => ?_).trans_eq (by simp)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_mul_eq_mul_div, div_le_iff₀ hV]
    exact mul_le_mul_of_nonneg_left (hFV _ (hQ (Y k)).1) (by positivity)
  have hdiv := div_le_div_of_nonneg_right hsq (by positivity : 0 ≤ 2 * m)
  have hfin : n * (m * s) ^ 2 / (2 * m) = Ω := by
    rw [div_eq_iff (by positivity)]
    linear_combination m * hs₂
  rw [← mul_sum] at hsum
  have h2 : (m * s) * (μ * ∑ k ∈ range n, ‖Q (Y k) - p‖ ^ 2) ≤ (m * s) * (V * s * n) := by
    have := mul_le_mul_of_nonneg_left (show μ * (m * s / V * ∑ k ∈ range n, ‖Q (Y k) - p‖ ^ 2) ≤
      2 * Ω by linarith only [hsum, hdiv, hfin, hpΩ]) hV.le
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
    · field_simp
    · rw [← hs₂]
      ring
  rw [mul_div_assoc', div_le_iff₀ hn']
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- With square-summable but not summable steps, dual averaging approaches every
variationally stable set of a continuous field on a compact set, from any initial score.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Theorem 4.7, for exact gradients. The hypotheses (H3) on
the regularizer and (H4) on the field are not needed here. (H3) fails for projections to a disc,
see `Examples/Repeated/DiscProjection.lean`. For exact gradients, Theorem 4.6
allows more step sizes, namely `(∑ γ k ^ 2) / ∑ γ k → 0`, but needs (H3). -/
theorem tendsto_infDist (hY : IsDualAveraging F Q γ Y) (hQ : IsMirrorMap K h Q)
    (hh : StrongConvexOn K m h) (hm : 0 < m) (hK : IsCompact K) (hF : ContinuousOn F K)
    (hS : IsVariationallyStable K F S) (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ)
    (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Metric.infDist (Q (Y n)) S) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨V, hV⟩ := hK.exists_bound_of_continuousOn hF
  have hX (n : ℕ) : Q (Y n) ∈ K := (hQ (Y n)).1
  have hγ₀ : Tendsto γ atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq.tendsto_atTop_zero
    simpa only [Function.comp_def, Real.sqrt_sq (hγ _), Real.sqrt_zero] using this
  have hsum : Summable fun n => γ n * ⟪F (Q (Y n)), Q (Y n) - p⟫ := by
    refine summable_of_sum_range_le (c := fenchelCoupling h Q p (Y 0) +
      (V ^ 2 * ∑' k, γ k ^ 2) / (2 * m)) (fun n => mul_nonneg (hγ n) (hS.nonneg p hp _ (hX n)))
      fun n => (hY.sum_inner_le hQ hh hm (hS.subset hp) n).trans ?_
    gcongr
    calc ∑ k ∈ range n, γ k ^ 2 * ‖F (Q (Y k))‖ ^ 2
        ≤ ∑ k ∈ range n, V ^ 2 * γ k ^ 2 := by
          refine sum_le_sum fun k _ => ?_
          rw [mul_comm]
          gcongr
          exact hV _ (hX k)
      _ ≤ V ^ 2 * ∑' k, γ k ^ 2 := by
          rw [← mul_sum]
          gcongr
          exact hsq.sum_le_tsum _ fun k _ => sq_nonneg _
  have hstep (n : ℕ) : Metric.infDist (Q (Y (n + 1))) S ≤
      Metric.infDist (Q (Y n)) S + V / m * γ n := by
    refine (Metric.infDist_le_infDist_add_dist (y := Q (Y n))).trans (add_le_add_right ?_ _)
    rw [dist_eq_norm]
    refine (hQ.norm_sub_le hh hm (Y n) (Y (n + 1))).trans ?_
    rw [hY n, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (hγ n),
      div_mul_eq_mul_div, mul_comm V]
    gcongr
    exacts [hγ n, hV _ (hX n)]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le Metric.infDist_nonneg, fun ε hε =>
      eventually_lt_of_summable_indicator hγ hγ₀ hdiv hstep (fun δ hδ => ?_) hε⟩
  let C := K ∩ {x | δ ≤ Metric.infDist x S}
  have hC : IsCompact C :=
    hK.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt S))
  obtain ⟨c, hc, hcC⟩ : ∃ c > (0 : ℝ), ∀ x ∈ C, c ≤ ⟪F x, x - p⟫ := by
    rcases C.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne (f := fun x => ⟪F x, x - p⟫)
        ((hF.mono Set.inter_subset_left).inner (continuousOn_id.sub continuousOn_const))
      refine ⟨_, (hS.nonneg p hp z hz.1).lt_of_ne fun h0 => ?_, fun x hx => hmin hx⟩
      have hzS := (hS.eq_zero_iff p hp z hz.1).mp h0.symm
      exact absurd (hz.2.trans_eq (Metric.infDist_zero_of_mem hzS)) hδ.not_ge
  refine (hsum.mul_left c⁻¹).of_nonneg_of_le (Set.indicator_nonneg fun n _ => hγ n) fun n => ?_
  by_cases hn : δ ≤ Metric.infDist (Q (Y n)) S
  · rw [Set.indicator_of_mem (show n ∈ {n | δ ≤ Metric.infDist (Q (Y n)) S} from hn),
      inv_mul_eq_div, le_div_iff₀ hc]
    exact mul_le_mul_of_nonneg_left (hcC _ ⟨hX n, hn⟩) (hγ n)
  · rw [Set.indicator_of_notMem (show n ∉ {n | δ ≤ Metric.infDist (Q (Y n)) S} from hn)]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (mul_nonneg (hγ n) (hS.nonneg p hp _ (hX n)))

/-- If a single point is variationally stable, dual averaging converges to it. -/
theorem tendsto_of_isVariationallyStable (hY : IsDualAveraging F Q γ Y) (hQ : IsMirrorMap K h Q)
    (hh : StrongConvexOn K m h) (hm : 0 < m) (hK : IsCompact K) (hF : ContinuousOn F K) {p : E}
    (hp : IsVariationallyStable K F {p}) (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ)
    (hsq : Summable fun n => γ n ^ 2) : Tendsto (fun n => Q (Y n)) atTop (𝓝 p) := by
  have h := hY.tendsto_infDist hQ hh hm hK hF hp hγ hdiv hsq
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Metric.infDist_singleton] using h)

/-- For a strictly monotone field, dual averaging converges to the solution of the
variational inequality.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Corollary 4.8, for exact gradients. See `tendsto_infDist`
for the step sizes of Theorem 4.6. -/
theorem tendsto_of_solvesVI (hY : IsDualAveraging F Q γ Y) (hQ : IsMirrorMap K h Q)
    (hh : StrongConvexOn K m h) (hm : 0 < m) (hK : IsCompact K) (hF : ContinuousOn F K)
    (hmono : StrictlyMonotoneOn K F) {p : K} (hp : SolvesVI K F p) (hγ : ∀ n, 0 ≤ γ n)
    (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Q (Y n)) atTop (𝓝 p) :=
  hY.tendsto_of_isVariationallyStable hQ hh hm hK hF (hp.isVariationallyStable hmono) hγ hdiv hsq

/-- If dual averaging converges and the total step size is infinite, the limit solves the
variational inequality. Neither stability nor strong convexity is needed.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Theorem 4.1, for exact gradients. There, the
limit is a Nash equilibrium, for games with concave payoffs. -/
theorem solvesVI_of_tendsto (hY : IsDualAveraging F Q γ Y) (hQ : IsMirrorMap K h Q)
    (hb : BddBelow (h '' K)) (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ) {x : K}
    (hF : ContinuousWithinAt F K x) (hx : Tendsto (fun n => Q (Y n)) atTop (𝓝 x)) :
    SolvesVI K F x := by
  intro z hz
  by_contra! hneg
  obtain ⟨B, hB⟩ := hb
  let c := -⟪F x, z - x⟫ / 2
  have hc : 0 < c := by simp only [c]; linarith
  have hFX : Tendsto (fun n => F (Q (Y n))) atTop (𝓝 (F x)) :=
    hF.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall fun n => (hQ _).1⟩)
  -- Field and displacement can be evaluated at different late rounds.
  have hjoint : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, ⟪F (Q (Y q.1)), z - Q (Y q.2)⟫ < -c := by
    refine ((hFX.comp tendsto_fst).inner (tendsto_const_nhds.sub
      (hx.comp tendsto_snd))).eventually_lt_const ?_
    simp only [c]
    linarith
  rw [prod_atTop_atTop_eq] at hjoint
  obtain ⟨⟨a, b⟩, hab⟩ := eventually_atTop.mp hjoint
  let M := max a b
  have hlow (n : ℕ) : ⟪Y M, z - Q (Y (M + n))⟫ + c * ∑ k ∈ range n, γ (M + k) ≤ h z - B := by
    have hYn : Y (M + n) = Y M - ∑ k ∈ range n, γ (M + k) • F (Q (Y (M + k))) := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ← sub_sub, ← ih, ← Nat.add_assoc, hY]
    have hmax := isMaxOn_iff.mp (hQ (Y (M + n))).2 z hz
    have hBn := hB ⟨_, (hQ (Y (M + n))).1, rfl⟩
    have hinner : ⟪Y (M + n), z - Q (Y (M + n))⟫ ≤ h z - B := by
      rw [inner_sub_right]
      linarith only [hmax, hBn]
    have hexp (v : E) : ⟪Y (M + n), v⟫ =
        ⟪Y M, v⟫ - ∑ k ∈ range n, γ (M + k) * ⟪F (Q (Y (M + k))), v⟫ := by
      rw [hYn, inner_sub_left, sum_inner]
      simp only [real_inner_smul_left]
    have hsum : c * ∑ k ∈ range n, γ (M + k) ≤
        -∑ k ∈ range n, γ (M + k) * ⟪F (Q (Y (M + k))), z - Q (Y (M + n))⟫ := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_le_sum fun k _ => ?_
      have := hab (M + k, M + n) ⟨(le_max_left a b).trans (Nat.le_add_right _ _),
        (le_max_right a b).trans (Nat.le_add_right _ _)⟩
      rw [mul_comm c, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [this]) (hγ _)
    rw [hexp] at hinner
    linarith only [hinner, hsum]
  have hdiv' : Tendsto (fun n => ∑ k ∈ range n, γ (M + k)) atTop atTop := by
    refine (not_summable_iff_tendsto_nat_atTop_of_nonneg fun k => hγ _).mp fun hs => hdiv ?_
    exact (summable_nat_add_iff M).mp (by simpa only [Nat.add_comm] using hs)
  have hlim : Tendsto (fun n => ⟪Y M, z - Q (Y (M + n))⟫) atTop (𝓝 ⟪Y M, z - x⟫) := by
    refine tendsto_const_nhds.inner (tendsto_const_nhds.sub ?_)
    simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat M).mpr hx
  exact not_tendsto_atTop_of_tendsto_nhds (tendsto_const_nhds (x := h z - B))
    (tendsto_atTop_mono hlow (hlim.add_atTop (hdiv'.const_mul_atTop hc)))

end IsDualAveraging

end

end GameTheoryLib

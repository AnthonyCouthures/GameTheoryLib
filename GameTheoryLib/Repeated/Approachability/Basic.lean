module

public import GameTheoryLib.Repeated.Approachability.Steering

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Blackwell's approachability theorem

A target is approachable if some strategy brings the average payoff close to it and keeps it
there, with a high probability and at a speed that does not depend on the opponent. A closed
convex target is approachable exactly when every mixture of the opponent has a response whose
expected payoff lies in the target.
-/

namespace GameTheoryLib.VectorGame

public section

open Convexity Filter MathlibExtras MeasureTheory
open scoped Topology

variable {U W E : Type*} [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
  [MeasurableSingletonClass U] [MeasurableSingletonClass W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] (G : VectorGame U W E) {S : Set E}

variable (S) in
/-- A strategy approaches the target if, for every `ε`, there is a date after which the average
payoff stays within `ε` of the target with probability more than `1 - ε`. The date does not
depend on the opponent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 14.2. -/
@[expose]
def Approaches (σ : Strategy U W U) : Prop :=
  ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ τ : Strategy U W W, (pathLaw σ τ).real
    {x | ∃ n ≥ N, ε ≤ Metric.infDist (G.average (Trajectory.past n x)) S} < ε

variable (S) in
/-- The first player has a strategy that approaches the target.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 14.2, for nonempty targets.
Here the empty target is approachable, because the distance `Metric.infDist` from it is zero. -/
@[expose]
def IsApproachable : Prop := ∃ σ, G.Approaches S σ

variable {G}

/-- A target that contains a nonempty approachable set is approachable.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 14.7, first part. -/
theorem IsApproachable.mono {T : Set E} (h : G.IsApproachable S) (hS : S.Nonempty) (hST : S ⊆ T) :
    G.IsApproachable T := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun ε hε => (hσ ε hε).imp fun N hN τ => (measureReal_mono ?_).trans_lt (hN τ)⟩
  exact fun x ⟨n, hn, hx⟩ => ⟨n, hn, hx.trans (Metric.infDist_le_infDist_of_subset hST hS)⟩

/-- If a strategy approaches the target, then the distance of the average payoff from the target
converges to zero almost surely, against every opponent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (14.19). -/
theorem Approaches.ae_tendsto {σ : Strategy U W U} (h : G.Approaches S σ)
    (τ : Strategy U W W) : ∀ᵐ x ∂pathLaw σ τ,
      Tendsto (fun n => Metric.infDist (G.average (Trajectory.past n x)) S) atTop (𝓝 0) := by
  have key (m : ℕ) : ∀ᵐ x ∂pathLaw σ τ, ∃ N, ∀ n ≥ N,
      Metric.infDist (G.average (Trajectory.past n x)) S < 1 / ((m : ℝ) + 1) := by
    rw [ae_iff]
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    have hpos : 0 < min (ε : ℝ) (1 / ((m : ℝ) + 1)) := lt_min (by exact_mod_cast hε) (by positivity)
    obtain ⟨N, hN⟩ := h _ hpos
    rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
    calc pathLaw σ τ {x | ¬ ∃ N, ∀ n ≥ N,
          Metric.infDist (G.average (Trajectory.past n x)) S < 1 / ((m : ℝ) + 1)}
        ≤ pathLaw σ τ {x | ∃ n ≥ N, min (ε : ℝ) (1 / ((m : ℝ) + 1)) ≤
            Metric.infDist (G.average (Trajectory.past n x)) S} := by
          refine measure_mono fun x hx => ?_
          simp only [Set.mem_ofPred_eq, not_exists, not_forall, not_lt] at hx
          obtain ⟨n, hn, hx⟩ := hx N
          exact ⟨n, hn, (min_le_right _ _).trans hx⟩
      _ ≤ ENNReal.ofReal ε := by
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal ((hN τ).le.trans (min_le_left _ _))
  filter_upwards [ae_all_iff.mpr key] with x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hx m
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
  exact (hN n hn).trans hm

section Rate

omit [Finite U] [Finite W] [MeasurableSpace U] [MeasurableSpace W]
  [MeasurableSingletonClass U] [MeasurableSingletonClass W]

/-- Between the dates `m` and `n`, the average payoff moves by at most `(n - m) / n` times the
diameter of the payoffs. -/
private theorem mul_norm_average_sub_average_le {M : ℝ}
    (hM : ∀ u w u' w', ‖G.payoff u w - G.payoff u' w'‖ ≤ M) (x : ℕ → U × W) {m n : ℕ}
    (hm : 0 < m) (hmn : m ≤ n) :
    n * ‖G.average (Trajectory.past n x) - G.average (Trajectory.past m x)‖ ≤ (n - m) * M := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    set a := G.average (Trajectory.past m x)
    have h₁ : ((n + 1 : ℕ) : ℝ) • (G.average (Trajectory.past (n + 1) x) - a) =
        (n : ℝ) • (G.average (Trajectory.past n x) - a) + (G.payoff (x n).1 (x n).2 - a) := by
      rw [smul_sub, G.smul_average_past_succ n x]
      push_cast
      module
    have h₂ : ‖G.payoff (x n).1 (x n).2 - a‖ ≤ M := by
      rw [norm_sub_rev]
      exact norm_average_sub_le (fun u w => hM u w _ _) hm _
    calc ((n + 1 : ℕ) : ℝ) * ‖G.average (Trajectory.past (n + 1) x) - a‖
        = ‖(n : ℝ) • (G.average (Trajectory.past n x) - a) +
            (G.payoff (x n).1 (x n).2 - a)‖ := by
          rw [← h₁, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ n * ‖G.average (Trajectory.past n x) - a‖ + ‖G.payoff (x n).1 (x n).2 - a‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (((n + 1 : ℕ) : ℝ) - m) * M := by
          push_cast
          linarith

end Rate

/-- If the expected squared distance after `n` stages is at most a constant divided by `n`,
against every opponent, then the strategy approaches the target. It suffices to look at the dates
`k ^ 2`: the bounds at these dates have a finite sum, and the average payoff hardly moves between
two of them.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Lemma 14.17 and the proof of
Theorem 14.14. The dates there are `k ^ 3`. -/
theorem approaches_of_integral_sq_infDist_le {σ : Strategy U W U} {C : ℝ}
    (h : ∀ (τ : Strategy U W W) (n : ℕ), 0 < n →
      ∫ x, Metric.infDist (G.average (Trajectory.past n x)) S ^ 2 ∂pathLaw σ τ ≤ C / n) :
    G.Approaches S σ := by
  intro ε hε
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧
      ∀ u w u' w', ‖G.payoff u w - G.payoff u' w'‖ ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun s : (U × W) × U × W =>
      ‖G.payoff s.1.1 s.1.2 - G.payoff s.2.1 s.2.2‖).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun u w u' w' =>
      (hM ⟨((u, w), u', w'), rfl⟩).trans (le_max_left _ _)⟩
  let b (k : ℕ) : ENNReal := ENNReal.ofReal (C / (ε / 2) ^ 2 * (1 / (k : ℝ) ^ 2))
  have hb : ∑' k, b k ≠ ⊤ :=
    ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _).tsum_ofReal_ne_top
  obtain ⟨K, hK, hK₁⟩ := (((ENNReal.tendsto_sum_nat_add b hb).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).and
      (eventually_gt_atTop ⌈4 * M / ε⌉₊)).exists
  have hK₀ : 0 < K := (Nat.zero_le _).trans_lt hK₁
  have hKM : 4 * M < K * ε := (div_lt_iff₀ hε).mp (Nat.lt_of_ceil_lt hK₁)
  refine ⟨K ^ 2, fun τ => ENNReal.toReal_lt_of_lt_ofReal (lt_of_le_of_lt ?_ hK)⟩
  calc pathLaw σ τ {x | ∃ n ≥ K ^ 2, ε ≤ Metric.infDist (G.average (Trajectory.past n x)) S}
      ≤ pathLaw σ τ (⋃ j, {x | ε / 2 ≤
          Metric.infDist (G.average (Trajectory.past ((j + K) ^ 2) x)) S}) := by
        refine measure_mono fun x ⟨n, hn, hx⟩ => ?_
        have hk : K ≤ n.sqrt := Nat.le_sqrt'.mpr hn
        have hk₀ : 0 < n.sqrt := hK₀.trans_le hk
        refine Set.mem_iUnion.mpr ⟨n.sqrt - K, ?_⟩
        rw [Set.mem_ofPred_eq, Nat.sub_add_cancel hk]
        have h₁ : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
        have h₂ : (n : ℝ) ≤ (n.sqrt : ℝ) ^ 2 + 2 * n.sqrt := by
          have := Nat.sqrt_le_add n
          have h' : n ≤ n.sqrt ^ 2 + 2 * n.sqrt := by nlinarith
          exact_mod_cast h'
        have hmove := mul_norm_average_sub_average_le hM x (pow_pos hk₀ 2) (Nat.sqrt_le' n)
        have hd := Metric.infDist_le_infDist_add_dist (s := S)
          (x := G.average (Trajectory.past n x)) (y := G.average (Trajectory.past (n.sqrt ^ 2) x))
        rw [dist_eq_norm] at hd
        set r := ‖G.average (Trajectory.past n x) -
          G.average (Trajectory.past (n.sqrt ^ 2) x)‖ with hr
        have hr₀ : 0 ≤ r := norm_nonneg _
        have hk' : (0 : ℝ) < n.sqrt := Nat.cast_pos.mpr hk₀
        have hkK : (K : ℝ) ≤ n.sqrt := Nat.cast_le.mpr hk
        -- The move is at most `2 * M / k`.
        have h₃ : (n.sqrt : ℝ) * r ≤ 2 * M := by
          refine le_of_mul_le_mul_left ?_ hk'
          push_cast at hmove
          nlinarith [mul_le_mul_of_nonneg_right h₁ hr₀, mul_le_mul_of_nonneg_right h₂ hM₀]
        have h₄ : r < ε / 2 := by
          refine lt_of_mul_lt_mul_left ?_ hk'.le
          nlinarith [mul_le_mul_of_nonneg_right hkK hε.le]
        linarith
    _ ≤ ∑' j, pathLaw σ τ {x | ε / 2 ≤
          Metric.infDist (G.average (Trajectory.past ((j + K) ^ 2) x)) S} := measure_iUnion_le _
    _ ≤ ∑' j, b (j + K) := by
        refine tsum_le_tsum fun j => ?_
        rw [← ofReal_measureReal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hn : 0 < (j + K) ^ 2 := by positivity
        have h₁ := (mul_meas_ge_le_integral_of_nonneg
          (f := fun x => Metric.infDist (G.average (Trajectory.past ((j + K) ^ 2) x)) S ^ 2)
          (.of_forall fun x => sq_nonneg _)
          (Trajectory.integrable_past (μ := pathLaw σ τ) _
            fun h => Metric.infDist (G.average h) S ^ 2) ((ε / 2) ^ 2)).trans (h τ _ hn)
        have h₂ : {x : ℕ → U × W | (ε / 2) ^ 2 ≤
            Metric.infDist (G.average (Trajectory.past ((j + K) ^ 2) x)) S ^ 2} =
            {x | ε / 2 ≤ Metric.infDist (G.average (Trajectory.past ((j + K) ^ 2) x)) S} := by
          ext x
          exact pow_le_pow_iff_left₀ (half_pos hε).le Metric.infDist_nonneg two_ne_zero
        rw [h₂, ← le_div_iff₀' (by positivity)] at h₁
        refine h₁.trans_eq ?_
        push_cast
        field_simp

/-- If a strategy approaches a closed convex target, then every mixture of the opponent has a
response in the target. Otherwise the opponent repeats a mixture without a response. The expected
average payoff then stays on the wrong side of a hyperplane.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.16; compare Theorem
14.24, (c) implies (a). -/
theorem Approaches.isResponsive {σ : Strategy U W U} (h : G.Approaches S σ) (hne : S.Nonempty)
    (hc : IsClosed S) (hv : Convex ℝ S) : G.IsResponsive S := by
  intro q
  by_contra! hq
  obtain ⟨f, a, b, ha, hab, hb⟩ := exists_separation hc hv hq
  obtain ⟨z, hz⟩ := hne
  obtain ⟨D, hD₀, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ u w, ‖G.payoff u w - z‖ ≤ D := by
    obtain ⟨D, hD⟩ := (Set.finite_range fun s : U × W => ‖G.payoff s.1 s.2 - z‖).bddAbove
    exact ⟨max D 0, le_max_right _ _, fun u w => (hD ⟨(u, w), rfl⟩).trans (le_max_left _ _)⟩
  let τ : Strategy U W W := fun _ _ => q
  -- The expected value of `f` at the average payoff is at least `b`.
  let H : VectorGame U W ℝ := ⟨fun u w => f (G.payoff u w)⟩
  have hH {n : ℕ} (h : Fin n → U × W) : H.average h = f (G.average h) := by
    simp [average, H]
  have hmean {n : ℕ} (hn : 0 < n) :
      b ≤ ∫ x, f (G.average (Trajectory.past n x)) ∂pathLaw σ τ := by
    simp_rw [← hH]
    refine le_integral_average (fun _ _ u => ?_) σ hn
    have h₁ := G.map_expectedPayoff f.toLinearMap (.single u) q
    rw [iConvexComb_single] at h₁
    exact (hb (.single u)).le.trans_eq h₁
  let L := ‖f‖ + 1
  have hL : 0 < L := by positivity
  have hf (y : E) : f y ≤ a + L * Metric.infDist y S := by
    rw [← sub_le_iff_le_add', ← div_le_iff₀' hL, Metric.le_infDist ⟨z, hz⟩]
    intro w hw
    rw [div_le_iff₀' hL, dist_eq_norm]
    have h₁ : f y - f w ≤ ‖f‖ * ‖y - w‖ := by
      rw [← map_sub]
      exact (le_abs_self _).trans (f.le_opNorm _)
    nlinarith [ha w hw, norm_nonneg (y - w)]
  let ε := (b - a) / (2 * L * (1 + D))
  have hε : 0 < ε := div_pos (sub_pos.mpr hab) (by positivity)
  obtain ⟨N, hN⟩ := h ε hε
  let n := N + 1
  let A : Set (ℕ → U × W) := {x | ε ≤ Metric.infDist (G.average (Trajectory.past n x)) S}
  have hA : MeasurableSet A := Trajectory.measurable_past n
    (t := {h | ε ≤ Metric.infDist (G.average h) S}) (Set.toFinite _).measurableSet
  have hAN : A ⊆ {x | ∃ n ≥ N, ε ≤ Metric.infDist (G.average (Trajectory.past n x)) S} :=
    fun x hx => ⟨n, N.le_succ, hx⟩
  have hAε : (pathLaw σ τ).real A ≤ ε := (measureReal_mono hAN).trans (hN τ).le
  have hpt (x : ℕ → U × W) : f (G.average (Trajectory.past n x)) ≤
      a + L * ε + A.indicator (fun _ => L * D) x := by
    have h₁ := hf (G.average (Trajectory.past n x))
    by_cases hx : x ∈ A
    · have h₂ : Metric.infDist (G.average (Trajectory.past n x)) S ≤ D :=
        (Metric.infDist_le_dist_of_mem hz).trans
          ((dist_eq_norm _ _).trans_le (norm_average_sub_le hD N.succ_pos _))
      rw [Set.indicator_of_mem hx]
      nlinarith [mul_le_mul_of_nonneg_left h₂ hL.le, mul_pos hL hε]
    · have h₂ : Metric.infDist (G.average (Trajectory.past n x)) S < ε := not_le.mp hx
      rw [Set.indicator_of_notMem hx, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left h₂.le hL.le]
  have h₁ : b ≤ a + L * ε * (1 + D) := by
    calc b ≤ _ := hmean N.succ_pos
      _ ≤ ∫ x, (a + L * ε + A.indicator (fun _ => L * D) x) ∂pathLaw σ τ :=
          integral_mono (Trajectory.integrable_past n fun h => f (G.average h))
            ((integrable_const _).add ((integrable_const _).indicator hA)) hpt
      _ = a + L * ε + (pathLaw σ τ).real A * (L * D) := by
          rw [integral_add (integrable_const _) ((integrable_const _).indicator hA),
            integral_indicator_const _ hA]
          simp
      _ ≤ _ := by
          have : 0 ≤ L * D := by positivity
          nlinarith [mul_le_mul_of_nonneg_right hAε this]
  have h₂ : L * ε * (1 + D) = (b - a) / 2 := by
    simp only [ε]
    field_simp
  linarith

section InnerProduct

variable {U W E : Type*} [Finite U] [Finite W] [Nonempty U] [Nonempty W] [MeasurableSpace U]
  [MeasurableSpace W] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : VectorGame U W E} {S : Set E}

/-- Blackwell's theorem for convex targets: a nonempty complete convex target is approachable if
and only if every mixture of the opponent has a response whose expected payoff lies in the target.
In a space of finite dimension, every closed set is complete.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.16. Theorem 14.24 has
an equivalent condition on half-spaces, see `isResponsive_iff_forall_halfspace`. -/
theorem isApproachable_iff_isResponsive (hne : S.Nonempty) (hc : IsComplete S)
    (hv : Convex ℝ S) : G.IsApproachable S ↔ G.IsResponsive S := by
  refine ⟨fun ⟨_, hσ⟩ => hσ.isResponsive hne hc.isClosed hv, fun h => ?_⟩
  obtain ⟨M, hM⟩ := (Set.finite_range fun s : (U × W) × U × W =>
    ‖G.payoff s.1.1 s.1.2 - G.payoff s.2.1 s.2.2‖).bddAbove
  obtain ⟨σ, hσ⟩ := h.exists_forall_integral_sq_infDist_le hc hv
    fun u w u' w' => hM ⟨((u, w), u', w'), rfl⟩
  exact ⟨σ, approaches_of_integral_sq_infDist_le hσ⟩

end InnerProduct

end

end GameTheoryLib.VectorGame

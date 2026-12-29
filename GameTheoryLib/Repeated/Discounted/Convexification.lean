module

public import GameTheoryLib.Repeated.Discounted.PenalCodes
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.SetTheory.Cardinal.NatCard

import GameTheoryLib.MathlibExtras.SimplexTracking
import GameTheoryLib.MathlibExtras.ProductLaw
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic convexification of stage payoffs

At most one more profile than players suffices. The path realizes the
target exactly, with a linear error bound on every continuation, uniform
over the whole convex hull. No compactness of the hull is needed.
-/

namespace GameTheoryLib

public section

open Filter MathlibExtras Convexity
open scoped Topology

variable {N : Type*}

namespace StrategicGame

variable (S : StrategicGame N ℝ)

/-- The convex hull of pure stage payoffs, without taking a closure. -/
@[expose] def feasiblePayoffs := convexHull ℝ (Set.range S.payoff)

/-- All sufficiently patient repetitions have a pure SPE with exactly this payoff.
The cutoff may depend on the target. -/
@[expose] def IsPatientSPEPayoff [DecidableEq N] (v : N → ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1), v ∈ (S.repeated δ h₀ h₁).spePayoffs

/-- Extract an inclusive discount cutoff from a patient-player theorem. -/
theorem IsPatientSPEPayoff.exists_cutoff [DecidableEq N] {S : StrategicGame N ℝ}
    {v : N → ℝ} (h : S.IsPatientSPEPayoff v) :
    ∃ δ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1), δ₀ ≤ δ →
      v ∈ (S.repeated δ h₀ h₁).spePayoffs := by
  obtain ⟨b, hb, hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
  exact ⟨max 0 b, ⟨le_max_left _ _, max_lt zero_lt_one hb⟩, fun δ h₀ h₁ hδ =>
    hs ⟨(le_max_right _ _).trans hδ, h₁⟩ h₀ h₁⟩

end StrategicGame

namespace RepeatedGame

variable [Finite N] (G : RepeatedGame N)

/-- Exact realization with explicit coordinate error, simultaneously for
all times. The condition on the discount depends only on the player count.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemmas 3.7.1–2. -/
theorem exists_tracking_path (hd : 0 < G.discount)
    (hn : (Nat.card N + (1 : ℝ)) * (1 - G.discount) ≤ 1) {v : N → ℝ}
    (hv : v ∈ G.stage.feasiblePayoffs) :
    ∃ y, G.pathPayoff G.discount y = v ∧
      ∀ t i (M : ℝ), (∀ a, |G.stage.payoff a i| ≤ M) →
        |G.tailPayoff y t i - v i| ≤
          M * (2 * (Nat.card N + (1 : ℝ)) * Nat.card N * (1 - G.discount) / G.discount) := by
  classical
  let := Fintype.ofFinite N
  obtain ⟨ι, _, z, w, hz, hind, hw, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hv
  have hcard : Fintype.card ι ≤ Nat.card N + 1 := by
    conv_rhs => rw [Nat.card_eq_fintype_card, ← Module.finrank_fintype_fun_eq_card ℝ]
    exact hind.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  have hk : (Fintype.card ι : ℝ) ≤ Nat.card N + (1 : ℝ) := by exact_mod_cast hcard
  choose a ha using fun i => show ∃ b, G.stage.payoff b = z i from hz ⟨i, rfl⟩
  have hmem : w ∈ Set.range (fun p : StdSimplex ℝ ι => (p.weights : ι → ℝ)) := by
    rw [StdSimplex.range_toFun_comp_weights]
    exact ⟨Set.mem_iInter.mpr fun i => (hw i).le, hw₁⟩
  obtain ⟨p, rfl⟩ := hmem
  have hδ := sub_nonneg.mpr G.discount_lt_one.le
  obtain ⟨k, R, h⟩ := exists_simplexTracking p hd
    ((mul_le_mul_of_nonneg_right hk hδ).trans hn)
  let f (i : N) (j : ι) := G.stage.payoff (a j) i
  have he (i : N) : (∑ j, p.weights j • z j) i = p.iConvexComb (f i) := by
    rw [iConvexComb_eq_univ_sum]
    simp [Finset.sum_apply, f, ha]
  let y (t : ℕ) := a (k t)
  have ht (t : ℕ) (i : N) : G.tailPayoff y t i = (R t).iConvexComb (f i) :=
    h.discountedAverage_eq hd.le G.discount_lt_one (f i) t
  refine ⟨y, ?_, ?_⟩
  · funext i
    rw [← G.tailPayoff_zero, ht, h.initial, he]
  · intro t i M hM
    rw [ht, he]
    refine (abs_iConvexComb_sub_le (fun j => hM (a j)) _ _).trans ?_
    have hM₀ := (abs_nonneg _).trans (hM (y 0))
    apply mul_le_mul_of_nonneg_left _ hM₀
    refine (h.l1Dist_le hd G.discount_lt_one.le t).trans ?_
    have hcard₀ : (1 : ℝ) ≤ Fintype.card ι := by
      have := p.nonempty
      exact_mod_cast Fintype.card_pos
    have hk' : (Fintype.card ι : ℝ) - 1 ≤ Nat.card N := by linarith
    gcongr

variable (S : StrategicGame N ℝ)

/-- One error coefficient per player works for all feasible targets and all
sufficiently high discounts. This form lets a punishment length be fixed first. -/
theorem eventually_tracking (hb : ∀ i, S.BoundedPayoff i) :
    ∃ C : N → ℝ, ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      let H := S.repeated δ h₀ h₁
      ∀ v ∈ S.feasiblePayoffs, ∃ y, H.pathPayoff δ y = v ∧
        ∀ t i, |H.tailPayoff y t i - v i| ≤ (1 - δ) * C i := by
  choose M hM using hb
  let D := 2 * (Nat.card N + (1 : ℝ)) * Nat.card N
  refine ⟨fun i => 2 * M i * D, ?_⟩
  have hc : Continuous (fun δ : ℝ => (Nat.card N + (1 : ℝ)) * (1 - δ)) := by fun_prop
  have hnear : ∀ᶠ δ in 𝓝 (1 : ℝ), (Nat.card N + (1 : ℝ)) * (1 - δ) < 1 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp))
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hnear, lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num)]
    with δ hn hd h₀ h₁ H v hv
  have hd' : 0 < δ := by linarith
  obtain ⟨y, hy, ht⟩ := H.exists_tracking_path hd' hn.le hv
  refine ⟨y, hy, fun t i => (ht t i (M i) (hM i)).trans ?_⟩
  change M i * (D * (1 - δ) / δ) ≤ _
  rw [← mul_div_assoc, div_le_iff₀ hd']
  have hp := (abs_nonneg _).trans (hM i (y 0))
  have hpos : 0 ≤ (1 - δ) * (2 * M i * D) := by
    have := sub_nonneg.mpr h₁.le
    unfold D
    positivity
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hd.le hpos)

/-- Fudenberg–Maskin uniform approximation of every tail with exact initial payoff.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 3.7.2. -/
theorem eventually_exists_path (hb : ∀ i, S.BoundedPayoff i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      let H := S.repeated δ h₀ h₁
      ∀ v ∈ S.feasiblePayoffs, ∃ y, H.pathPayoff δ y = v ∧
        ∀ t i, |H.tailPayoff y t i - v i| < ε := by
  obtain ⟨C, hC⟩ := eventually_tracking S hb
  have he : ∀ᶠ δ in 𝓝 (1 : ℝ), ∀ i, (1 - δ) * C i < ε := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun δ : ℝ => (1 - δ) * C i) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC, he.filter_mono nhdsWithin_le_nhds] with δ hδ h h₀ h₁ H v hv
  obtain ⟨y, hy, ht⟩ := hδ h₀ h₁ v hv
  exact ⟨y, hy, fun t i => (ht t i).trans_lt (h i)⟩

/-- Friedman's reversion argument for any feasible target strictly above a
stage Nash payoff, even when the target requires a nonconstant path.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 2.6.1 and §3.7. -/
theorem friedman_feasible [DecidableEq N] (hb : ∀ i, S.BoundedPayoff i)
    {a : S.Profile} (ha : S.IsNashEquilibrium a) {v : N → ℝ} (hv : v ∈ S.feasiblePayoffs)
    (hgt : ∀ i, S.payoff a i < v i) : S.IsPatientSPEPayoff v := by
  obtain ⟨C, hC⟩ := eventually_tracking S hb
  choose M hM using fun i => hb i
  have he : ∀ᶠ δ in 𝓝 (1 : ℝ), ∀ i,
      (1 - δ) * M i + δ * S.payoff a i < v i - (1 - δ) * C i := by
    refine eventually_all.mpr fun i => ?_
    have hl : Continuous (fun δ : ℝ => (1 - δ) * M i + δ * S.payoff a i) := by fun_prop
    have hr : Continuous (fun δ : ℝ => v i - (1 - δ) * C i) := by fun_prop
    exact hl.continuousAt.eventually_lt hr.continuousAt (by simpa using hgt i)
  unfold StrategicGame.IsPatientSPEPayoff
  filter_upwards [hC, he.filter_mono nhdsWithin_le_nhds] with δ hδ h h₀ h₁
  let H := S.repeated δ h₀ h₁
  let p : N → ℕ → S.Profile := fun _ _ => a
  obtain ⟨y, hy, ht⟩ := hδ h₀ h₁ v hv
  have hp (i : N) : H.pathPayoff δ (fun _ => a) i = S.payoff a i :=
    discountedAverage_const h₀ h₁ (S.payoff a i)
  refine ⟨H.simpleProfile y p, H.isSubgamePerfect_simpleProfile _ p hb ?_ ?_, ?_⟩
  · intro t i x
    change (1 - δ) * S.payoff _ i + δ * H.pathPayoff δ (p i) i ≤ H.tailPayoff y t i
    rw [hp i]
    refine (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM i _))
      (sub_nonneg.mpr h₁.le)) le_rfl).trans ((h i).le.trans ?_)
    linarith only [(abs_le.mp (ht t i)).1]
  · intro j t i x
    change (1 - δ) * S.payoff (StrategicGame.deviate a i x) i +
      δ * H.pathPayoff δ (p i) i ≤ H.pathPayoff δ (p j) i
    rw [hp i]
    linarith only [mul_le_mul_of_nonneg_left (ha i x) (sub_nonneg.mpr h₁.le)]
  · exact (congrArg (H.pathPayoff δ) (H.outcome_simpleProfile y p)).trans hy

end RepeatedGame

end

end GameTheoryLib

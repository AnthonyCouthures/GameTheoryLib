module

public import GameTheoryLib.Repeated.Discounted.MixedBlock
public import GameTheoryLib.Repeated.Discounted.NonEquivalentUtilities

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# The mixed-minmax folk theorem

In finite games with full-dimensional feasible payoffs, player-specific
interior rewards support every feasible target strictly above mixed minmax.
One fixed punishment length works at every sufficiently high discount.
Deterministic schedules realize the target exactly. Mixtures occur only
during punishments, and only realized actions affect the continuation.
-/

namespace GameTheoryLib

public section

open Set Filter MathlibExtras
open scoped Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {S : StrategicGame N ℝ}
  {v b : N → ℝ}

namespace StrategicGame

/-- All sufficiently patient repetitions realize the exact payoff in a behavioral SPE. -/
@[expose] def IsPatientBehavioralSPEPayoff (S : StrategicGame N ℝ) [Finite S.Profile]
    (v : N → ℝ) : Prop :=
  ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
    v ∈ (S.repeated δ h₀ h₁).behavioralSPEPayoffs

/-- Extract a strictly positive discount cutoff, inclusive at its lower end. -/
theorem IsPatientBehavioralSPEPayoff.exists_cutoff [Finite S.Profile]
    (h : S.IsPatientBehavioralSPEPayoff v) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1), δ₀ ≤ δ →
      v ∈ (S.repeated δ h₀ h₁).behavioralSPEPayoffs := by
  obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp h
  obtain ⟨d, hd, hd'⟩ := exists_between (max_lt zero_lt_one ha)
  exact ⟨d, ⟨(le_max_left _ _).trans_lt hd, hd'⟩, fun δ h₀ h₁ hδ =>
    hs ⟨(le_max_right _ _).trans (hd.le.trans hδ), h₁⟩ h₀ h₁⟩

end StrategicGame

namespace RepeatedGame

variable [∀ i, Finite (S.strategy i)] [∀ i, Nonempty (S.strategy i)]

/-- One positive length works for every patient discount and every feasible
target above the same floor. The punished player receives the discounted
mixture of minmax for that length and the floor thereafter.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.8.1. -/
theorem exists_fixed_mixed_punishment_length (hb : ∀ i, S.mixedMinmax i < b i)
    (r : N → N → ℝ) (hr : ∀ k, r k ∈ interior S.feasiblePayoffs)
    (he : ∀ k, r k k = b k) (hgt : ∀ k i, i ≠ k → b i < r k i) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      let G := S.repeated δ h₀ h₁
      (∀ i, ∃ z ∈ G.behavioralSPEPayoffs, z i = G.blockPayoff b L i) ∧
        ∀ v ∈ S.feasiblePayoffs, b ≤ v → v ∈ G.behavioralSPEPayoffs := by
  obtain ⟨C, hC⟩ := eventually_tracking S S.boundedPayoff_of_finite
  choose M hM using S.boundedPayoff_of_finite
  have large : ∀ᶠ L : ℕ in atTop, ∀ i,
      M i - b i + |C i| < L * (b i - S.mixedMinmax i) := by
    refine eventually_all.mpr fun i => ?_
    have hp := sub_pos.mpr (hb i)
    exact (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((M i - b i + |C i|) / (b i - S.mixedMinmax i)))).mono
        fun L h => (div_lt_iff₀ hp).mp h
  obtain ⟨L, hL, hpos⟩ := (large.and (eventually_gt_atTop 0)).exists
  have hsafe := eventually_all.mpr fun i => eventually_discounted_block_le (hL i)
  have hready := eventually_all.mpr fun k =>
    StrategicGame.eventually_blockReady (hr k) (he k) (hgt k) L
  refine ⟨L, hpos, ?_⟩
  filter_upwards [hC, hsafe, hready.filter_mono nhdsWithin_le_nhds,
    (lt_mem_nhds zero_lt_one : ∀ᶠ δ : ℝ in 𝓝 1, 0 < δ).filter_mono nhdsWithin_le_nhds]
      with δ hc hs ha hδ h₀ h₁ G
  let d (i : N) := b i - (1 - δ) * |C i|
  have hd := sub_nonneg.mpr h₁.le
  refine behavioralGeneration_of_blocks (G := G) (d := d) (L := L) hδ (fun i => (hb i).le)
    (fun i => sub_le_self _ (mul_nonneg hd (abs_nonneg _))) (fun k => ⟨_, ha k⟩) ?_ ?_
  · intro i a
    exact (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM i a)) hd)
      le_rfl).trans (hs i)
  · intro z hz hle
    obtain ⟨y, hy, ht⟩ := hc h₀ h₁ z hz
    refine ⟨y, hy, fun t i => ?_⟩
    unfold d
    have hu : b i ≤ z i := hle i
    linarith only [hu, (abs_le.mp (ht t i)).1, mul_le_mul_of_nonneg_left (le_abs_self (C i)) hd]

/-- Non-equivalent utilities separate rewards above the mixed minmax.
Each player's own mixed punishment supplies a feasible low point. -/
theorem allowsPlayerSpecificPunishments_mixedIR (hne : S.NonEquivalentUtilities)
    (hv : v ∈ S.mixedIR) : AllowsPlayerSpecificPunishments S.mixedIR v := by
  refine allowsPlayerSpecificPunishments_of_neu hne hv.1 ?_ hv.2
  intro i
  obtain ⟨α, ha⟩ := S.exists_isMixedMinmax i
  exact ⟨_, S.expectedPayoff_mem_feasiblePayoffs α, ha.payoff_eq.trans_lt (hv.2 i)⟩

/-- Full dimension lets each player have a distinct interior reward. Their
diagonal need not itself be feasible. Thus even a lower-boundary target
strictly above mixed minmax is an exact behavioral SPE payoff for patient
players, with no observable mixtures or public randomization.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §§3.5, 3.8. -/
theorem mixedFolk_of_interior (hi : (interior S.feasiblePayoffs).Nonempty)
    (hv : v ∈ S.mixedIR) : S.IsPatientBehavioralSPEPayoff v := by
  obtain ⟨w, hw, hlt, hsep⟩ := allowsPlayerSpecificPunishments_mixedIR
    (StrategicGame.nonEquivalentUtilities_of_interior hi) hv
  obtain ⟨z, hz⟩ := hi
  let r (t : ℝ) (i : N) := w i + t • (z - w i)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, r t i i ∈ Ioo (S.mixedMinmax i) (v i) := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous fun t => r t i i := by unfold r; fun_prop
    exact hc.continuousAt.eventually (Ioo_mem_nhds (by simpa [r] using (hw i).2 i)
      (by simpa [r] using hlt i))
  obtain ⟨t, ht, ht₀, ht₁⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1)).exists
  have hc : Convex ℝ S.feasiblePayoffs := convex_convexHull _ _
  have hr (i) : r t i ∈ interior S.feasiblePayoffs :=
    hc.add_smul_sub_mem_interior (hw i).1 hz ⟨ht₀, ht₁.le⟩
  have hs (k i : N) (hne : i ≠ k) : r t i i < r t k i := by
    simp only [r, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linarith only [mul_lt_mul_of_pos_left (hsep i k hne) (sub_pos.mpr ht₁)]
  obtain ⟨L, _, H⟩ := exists_fixed_mixed_punishment_length (S := S) (b := fun i => r t i i)
    (fun i => (ht i).1) (r t) hr (fun _ => rfl) hs
  exact H.mono fun _ h h₀ h₁ => (h h₀ h₁).2 v hv.1 (fun i => (ht i).2.le)

/-- The textbook mixed-minmax folk theorem. A strictly individually rational
payoff strictly below the target suffices under the book's interior hypothesis.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.8.1. -/
theorem mixedFolk (hi : (interior S.mixedIR).Nonempty) (hv : v ∈ S.feasiblePayoffs)
    (hl : ∃ w ∈ S.mixedIR, ∀ i, w i < v i) : S.IsPatientBehavioralSPEPayoff v := by
  obtain ⟨w, hw, hlt⟩ := hl
  exact mixedFolk_of_interior (hi.mono (interior_mono (sep_subset _ _)))
    ⟨hv, fun i => (hw.2 i).trans (hlt i)⟩

end RepeatedGame

end

end GameTheoryLib

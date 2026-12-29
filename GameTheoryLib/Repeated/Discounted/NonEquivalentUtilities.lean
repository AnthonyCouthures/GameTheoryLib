module

public import GameTheoryLib.Repeated.Discounted.PureFolk

import GameTheoryLib.MathlibExtras.CoordinateSeparation
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-equivalent utilities and the lower boundary

Separate the players' coordinates on a finite menu in the convex hull.
A common contraction toward the target preserves all strict rankings and
moves every reward above the specified reservation payoffs. No point
strictly below the target in all coordinates is required.
-/

namespace GameTheoryLib

public section

open Set Filter MathlibExtras
open scoped Topology

variable {N : Type*} {S : StrategicGame N ℝ} {v : N → ℝ}

namespace StrategicGame

/-- No two players' pure stage payoffs agree up to a positive affine transformation.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 3.5.1. -/
@[expose] def NonEquivalentUtilities (S : StrategicGame N ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬∃ c d : ℝ, 0 < d ∧ ∀ a, S.payoff a i = c + d * S.payoff a j

/-- Full dimension excludes even a single pair of equivalent utilities. -/
theorem nonEquivalentUtilities_of_interior (h : (interior S.feasiblePayoffs).Nonempty) :
    S.NonEquivalentUtilities := by
  classical
  rintro i j hij ⟨c, d, _, he⟩
  have hh : S.feasiblePayoffs ⊆ {z : N → ℝ | z i = c + d * z j} := by
    refine convexHull_min (forall_mem_range.mpr he) ?_
    intro x hx y hy a b _ _ hab
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    linear_combination a * hx + b * hy + c * hab
  obtain ⟨z, hz⟩ := h
  let f (t : ℝ) := Function.update z i (z i + t)
  have hc : Continuous f := continuous_const.update i (continuous_const.add continuous_id)
  have hf : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ S.feasiblePayoffs :=
    hc.continuousAt.eventually (by simpa [f] using mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨t, ht, ht₀⟩ := ((hf.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)).exists
  have h₀ : z i = c + d * z j := hh (interior_subset hz)
  have h₁ : f t i = c + d * f t j := hh ht
  simp only [f, Function.update_self, Function.update_of_ne hij.symm] at h₁
  linarith

end StrategicGame

namespace RepeatedGame

/-- The NEU construction for any vector of reservation payoffs. Each
coordinate must be capable of falling below the target somewhere in the
feasible hull. The witnesses need not be the same point.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.5.1. -/
theorem allowsPlayerSpecificPunishments_of_neu [Finite N] (hne : S.NonEquivalentUtilities)
    (hv : v ∈ S.feasiblePayoffs) (hl : ∀ i, ∃ z ∈ S.feasiblePayoffs, z i < v i)
    {m : N → ℝ} (hm : ∀ i, m i < v i) :
    AllowsPlayerSpecificPunishments {z ∈ S.feasiblePayoffs | ∀ i, m i < z i} v := by
  have hc : Convex ℝ S.feasiblePayoffs := convex_convexHull _ _
  have ha (i j : N) (hij : i ≠ j) :
      ¬∃ c d : ℝ, 0 < d ∧ ∀ z ∈ S.feasiblePayoffs, z i = c + d * z j := by
    rintro ⟨c, d, hd, he⟩
    exact hne i j hij ⟨c, d, hd, fun a => he _ (subset_convexHull ℝ _ ⟨a, rfl⟩)⟩
  obtain ⟨w, hw, hlt, hs⟩ := exists_strict_coordinate_minima hc hv hl ha
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j i, m i < (1 - t) * v i + t * w j i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    have hcont : Continuous fun t : ℝ => (1 - t) * v i + t * w j i := by fun_prop
    exact hcont.continuousAt.eventually (lt_mem_nhds (by simpa using hm i))
  obtain ⟨t, ht, ht₀, ht₁⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1)).exists
  refine ⟨fun j => (1 - t) • v + t • w j, fun j =>
    ⟨hc hv (hw j) (sub_nonneg.mpr ht₁.le) ht₀.le (sub_add_cancel _ _), ht j⟩, ?_, ?_⟩
  · intro i
    change (1 - t) * v i + t * w i i < v i
    linarith only [mul_lt_mul_of_pos_left (hlt i) ht₀]
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_left (hs i j hij) ht₀) _

variable [DecidableEq N] [Finite N]

/-- Under NEU, every feasible vector strictly above pure minmax admits
player-specific punishments.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.5.1. -/
theorem allowsPlayerSpecificPunishments_pureIR (hb : ∀ i, S.BoundedPayoff i)
    (hne : S.NonEquivalentUtilities) (hv : v ∈ S.pureIR) :
    AllowsPlayerSpecificPunishments S.pureIR v := by
  have : Nonempty S.Profile :=
    range_nonempty_iff_nonempty.mp (convexHull_nonempty_iff.mp ⟨v, hv.1⟩)
  refine allowsPlayerSpecificPunishments_of_neu hne hv.1 ?_ hv.2
  intro i
  obtain ⟨a, d, hd, ha⟩ := StrategicGame.exists_punishment_of_pureMinmax_lt (hb i) (hv.2 i)
  exact ⟨_, subset_convexHull ℝ _ ⟨_, rfl⟩, (ha (a i)).trans_lt hd⟩

/-- The pure-minmax folk theorem under non-equivalent utilities. This
includes the lower boundary and needs no public randomization.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Corollary 3.5.1. -/
theorem pureFolk_of_neu (hb : ∀ i, S.BoundedPayoff i)
    (hne : S.NonEquivalentUtilities) (hv : v ∈ S.pureIR) : S.IsPatientSPEPayoff v :=
  pureFolk_of_playerSpecific hb hv.1 (allowsPlayerSpecificPunishments_pureIR hb hne hv)

/-- A full-dimensional feasible hull suffices for every strictly individually
rational target, even on its lower boundary.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §§3.4, 3.7. -/
theorem pureFolk_of_interior (hb : ∀ i, S.BoundedPayoff i)
    (h : (interior S.feasiblePayoffs).Nonempty) (hv : v ∈ S.pureIR) :
    S.IsPatientSPEPayoff v :=
  pureFolk_of_neu hb (StrategicGame.nonEquivalentUtilities_of_interior h) hv

end RepeatedGame

end

end GameTheoryLib

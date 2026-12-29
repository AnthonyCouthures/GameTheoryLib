module

public import GameTheoryLib.Repeated.Discounted.Convexification
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Pure-action minmax payoffs

Use full profiles to represent the opponents' move. Replacing the player's
own component leaves the response problem unchanged. A strict payoff gap
allows approximate punishments even if neither extremum is attained.
-/

namespace GameTheoryLib

public section

open Set

variable {N : Type*} [DecidableEq N]

namespace StrategicGame

variable (S : StrategicGame N ℝ) (i : N)

/-- The lowest best-response payoff opponents can impose using pure actions.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §3.3. -/
@[expose] noncomputable def pureMinmax : ℝ :=
  ⨅ a : S.Profile, ⨆ x : S.strategy i, S.payoff (deviate a i x) i

/-- A pure minmax profile includes the punished player's best reply. -/
@[expose] def IsPureMinmax (a : S.Profile) : Prop :=
  S.IsBestResponse a i (a i) ∧ S.payoff a i = S.pureMinmax i

/-- Feasible payoffs strictly above every player's pure minmax. -/
@[expose] def pureIR : Set (N → ℝ) :=
  {v ∈ S.feasiblePayoffs | ∀ j, S.pureMinmax j < v j}

variable {S i} {b : ℝ}

/-- A uniform upper bound against one opponent profile bounds the minmax from above. -/
theorem pureMinmax_le (hb : S.BoundedPayoff i) (a : S.Profile)
    (h : ∀ x, S.payoff (deviate a i x) i ≤ b) : S.pureMinmax i ≤ b := by
  obtain ⟨M, hM⟩ := hb
  have : Nonempty (S.strategy i) := ⟨a i⟩
  refine (ciInf_le ?_ a).trans (ciSup_le h)
  refine ⟨-M, ?_⟩
  rintro _ ⟨c, rfl⟩
  exact ((abs_le.mp (hM (deviate c i (c i)))).1).trans
    (le_ciSup ⟨M, forall_mem_range.mpr fun x =>
      (abs_le.mp (hM (deviate c i x))).2⟩ (c i))

/-- If a reply worth at least `b` always exists then the pure minmax is at least `b`. -/
theorem le_pureMinmax [Nonempty S.Profile] (hb : S.BoundedPayoff i)
    (h : ∀ a : S.Profile, ∃ x, b ≤ S.payoff (deviate a i x) i) : b ≤ S.pureMinmax i := by
  obtain ⟨M, hM⟩ := hb
  refine le_ciInf fun a => ?_
  obtain ⟨x, hx⟩ := h a
  exact hx.trans (le_ciSup ⟨M, forall_mem_range.mpr fun y =>
    (abs_le.mp (hM (deviate a i y))).2⟩ x)

/-- A strict gap allows a single pure punishment with a uniform strict
margin against all replies. -/
theorem exists_punishment_of_pureMinmax_lt [Nonempty S.Profile]
    (hb : S.BoundedPayoff i) (h : S.pureMinmax i < b) :
    ∃ (a : S.Profile) (d : ℝ), d < b ∧ ∀ x, S.payoff (deviate a i x) i ≤ d := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨a, ha⟩ := exists_lt_of_ciInf_lt h
  exact ⟨a, _, ha, fun x => le_ciSup ⟨M, forall_mem_range.mpr fun y =>
    (abs_le.mp (hM (deviate a i y))).2⟩ x⟩

/-- Compact actions and continuous payoffs suffice for an attained minmax
with a best reply. Minimize over the closed set of best-response profiles. -/
theorem exists_isPureMinmax [Nonempty S.Profile] [∀ j, TopologicalSpace (S.strategy j)]
    [∀ j, CompactSpace (S.strategy j)] (hc : Continuous S.payoff) (i : N) :
    ∃ a, S.IsPureMinmax i a := by
  let B := {a : S.Profile | ∀ x, S.payoff (deviate a i x) i ≤ S.payoff a i}
  have hu := (continuous_apply i).comp hc
  have hB : IsCompact B := by
    apply IsClosed.isCompact
    simp only [B, ofPred_forall]
    exact isClosed_iInter fun x =>
      isClosed_le (hu.comp (continuous_id.update i continuous_const)) hu
  have best (a : S.Profile) : ∃ x, deviate a i x ∈ B := by
    have : Nonempty (S.strategy i) := ⟨a i⟩
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (hu.comp (continuous_const.update i continuous_id : Continuous (deviate a i))).continuousOn
    refine ⟨x, fun y => ?_⟩
    rw [deviate, deviate, Function.update_idem]
    exact hx (mem_univ y)
  obtain ⟨x, hx⟩ := best (Classical.arbitrary S.Profile)
  obtain ⟨p, hp, hmin⟩ := hB.exists_isMinOn ⟨_, hx⟩ hu.continuousOn
  have hb := S.boundedPayoff_of_continuous hc i
  refine ⟨p, ?_, le_antisymm (le_pureMinmax hb ?_) (pureMinmax_le hb p hp)⟩
  · unfold IsBestResponse
    rw [deviate_eq_self]
    exact hp
  · intro b
    obtain ⟨y, hy⟩ := best b
    exact ⟨y, hmin hy⟩

end StrategicGame

namespace RepeatedGame

variable {G : RepeatedGame N}

/-- Every pure SPE gives at least the pure minmax, even without compactness.
Take the infimum over equilibrium promises in the one-shot inequalities.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §3.3. -/
theorem pureMinmax_le_of_mem_spePayoffs (hb : ∀ i, G.BoundedPayoff i)
    {v : N → ℝ} (hv : v ∈ G.spePayoffs) (i : N) : G.stage.pureMinmax i ≤ v i := by
  obtain ⟨M, hM⟩ := hb i
  let P := (fun w : N → ℝ => w i) '' G.spePayoffs
  have hP : BddBelow P := by
    refine ⟨-M, ?_⟩
    rintro _ ⟨_, ⟨σ, _, rfl⟩, rfl⟩
    exact (abs_le.mp (G.abs_payoffAt_le G.discount_nonneg G.discount_lt_one hM σ)).1
  have hv' : v i ∈ P := ⟨v, hv, rfl⟩
  have hd := sub_pos.mpr G.discount_lt_one
  have hh : (1 - G.discount) * G.stage.pureMinmax i + G.discount * sInf P ≤ sInf P := by
    refine le_csInf ⟨_, hv'⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, γ, _, hi⟩ := G.decomposable_of_mem_spePayoffs hb hw
    rw [← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ hd]
    apply StrategicGame.pureMinmax_le (hb i) a
    intro x
    rw [le_div_iff₀ hd, mul_comm, le_sub_iff_add_le]
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (csInf_le hP ⟨_, (γ (StrategicGame.deviate a i x)).property, rfl⟩)
      G.discount_nonneg)) (hi i x)
  refine le_trans ?_ (csInf_le hP hv')
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh]

end RepeatedGame

end

end GameTheoryLib

module

public import GameTheoryLib.Repeated.Discounted.BehavioralGeneration
public import GameTheoryLib.Repeated.Discounted.MixedMinmax

import Mathlib.Tactic.Linarith

/-!
# Detecting changes outside support

Only realized profiles can be observed. A single action outside support
triggers that player's punishment. Within support the continuation can
depend on every realized action, but the expected return must be constant.
-/

namespace GameTheoryLib.RepeatedGame

public section

open MathlibExtras Convexity StrategicGame

variable {N W : Type*} [Fintype N] [DecidableEq N] (G : RepeatedGame N)

/-- Use the prescribed next state unless exactly one action lies outside
its prescribed support. That player starts their own punishment. -/
@[expose] noncomputable def restart (α : G.stage.mixedExtension.Profile)
    (next : G.stage.Profile → W) (p : N → W) (a : G.stage.Profile) : W := by
  classical
  exact if h : ∃! i, a i ∉ (α i).weights.support then p h.exists.choose else next a

/-- Supported play stays on schedule. -/
theorem restart_of_supported (α : G.stage.mixedExtension.Profile)
    (next : G.stage.Profile → W) (p : N → W) {a : G.stage.Profile}
    (h : ∀ i, a i ∈ (α i).weights.support) : G.restart α next p a = next a := by
  rw [restart, dite_eq_right]
  exact fun ⟨i, hi, _⟩ => hi (h i)

/-- A unique unsupported choice always restarts the corresponding block,
including if the player is already being punished. -/
theorem restart_deviate (α : G.stage.mixedExtension.Profile)
    (next : G.stage.Profile → W) (p : N → W) {a : G.stage.Profile}
    (h : ∀ i, a i ∈ (α i).weights.support) {i : N} {x : G.stage.strategy i}
    (hx : x ∉ (α i).weights.support) : G.restart α next p (deviate a i x) = p i := by
  have hi : deviate a i x i ∉ (α i).weights.support := by rw [deviate_self]; exact hx
  have hu : ∃! j, deviate a i x j ∉ (α j).weights.support := by
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    exact hj (by rw [deviate_of_ne _ _ hji]; exact h j)
  rw [restart, dite_eq_left hu, hu.unique hu.exists.choose_spec hi]

/-- A constant continuation after a pure move leaves only the player's
expected stage payoff to calculate. -/
theorem pureReturn_eq_of_const (α : G.stage.mixedExtension.Profile)
    (γ : G.stage.Profile → N → ℝ) (i : N) (x : G.stage.strategy i) {c : ℝ}
    (h : ∀ a : G.stage.Profile, (∀ j, a j ∈ (α j).weights.support) → γ (deviate a i x) i = c) :
    G.pureReturn α γ i x =
      (1 - G.discount) * G.stage.expectedPayoff (deviate α i (.single x)) i + G.discount * c := by
  rw [← iConvexComb_independentProduct_deviate, ← iConvexComb_const_mul,
    ← iConvexComb_add_const]
  refine iConvexComb_congr fun a ha => ?_
  rw [independentProduct_weights] at ha
  dsimp only
  rw [h a fun j =>
    Finsupp.mem_support_iff.mpr (Finset.prod_ne_zero_iff.mp ha j (Finset.mem_univ _))]

/-- Verify a prescription by separating supported choices from detectable
changes of action. The transition rule depends only on realized play. -/
theorem enforces_restart (α : G.stage.mixedExtension.Profile) (V : W → N → ℝ)
    (next : G.stage.Profile → W) (p : N → W) (v : N → ℝ)
    (hin : ∀ i x, x ∈ (α i).weights.support →
      G.pureReturn α (fun a => V (next a)) i x = v i)
    (hout : ∀ i x, x ∉ (α i).weights.support →
      (1 - G.discount) * G.stage.expectedPayoff (deviate α i (.single x)) i +
        G.discount * V (p i) i ≤ v i) :
    G.Enforces α (fun a => V (G.restart α next p a)) v := by
  intro i x
  constructor
  · intro hx
    refine Eq.trans ?_ (hin i x hx)
    refine iConvexComb_congr fun a ha => ?_
    have hs (j : N) : deviate a i x j ∈ (α j).weights.support := by
      by_cases hj : j = i
      · subst j
        rw [deviate_self]
        exact hx
      rw [deviate_of_ne _ _ hj]
      rw [independentProduct_weights] at ha
      exact Finsupp.mem_support_iff.mpr (Finset.prod_ne_zero_iff.mp ha j (Finset.mem_univ _))
    dsimp only
    rw [restart_of_supported _ _ _ _ hs]
  · intro hx
    refine le_trans (le_of_eq (G.pureReturn_eq_of_const _ _ _ _ ?_)) (hout i x hx)
    intro a ha
    rw [restart_deviate _ _ _ _ ha hx]

/-- Every behavioral SPE satisfies mixed-action individual rationality.
The infimum ranges over all continuations of the given equilibrium.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.7.1. -/
theorem mixedMinmax_le_of_mem_behavioralSPEPayoffs [∀ j, Finite (G.stage.strategy j)]
    {v : N → ℝ} (hv : v ∈ G.behavioralSPEPayoffs) (i : N) : G.stage.mixedMinmax i ≤ v i := by
  obtain ⟨σ, hs, rfl⟩ := hv
  let P := {r : ℝ | ∃ n, ∃ h : G.History n,
    G.behavioralPayoff (G.behavioralContinuation σ h) i = r}
  have h₀ : G.behavioralPayoff σ i ∈ P := ⟨0, Fin.elim0, by simp⟩
  have hb : BddBelow P := by
    obtain ⟨M, hM⟩ := G.boundedPayoff_of_finite i
    refine ⟨-M, ?_⟩
    rintro _ ⟨n, h, rfl⟩
    exact (abs_le.mp (G.abs_behavioralPayoff_le hM _)).1
  have hd := sub_pos.mpr G.discount_lt_one
  have hrec : (1 - G.discount) * G.stage.mixedMinmax i + G.discount * sInf P ≤ sInf P := by
    refine le_csInf ⟨_, h₀⟩ ?_
    rintro _ ⟨n, h, rfl⟩
    rw [← le_sub_iff_add_le, mul_comm, ← le_div_iff₀ hd]
    apply G.stage.mixedMinmax_le (G.behavioralAction σ h)
    intro x
    rw [le_div_iff₀ hd, mul_comm, le_sub_iff_add_le]
    have hi := (G.isBehavioralSPE_iff σ).mp hs n h i x
    rw [← iConvexComb_independentProduct_deviate, ← iConvexComb_const_mul,
      ← iConvexComb_add_const]
    apply le_trans _ hi
    apply iConvexComb_mono
    intro a _
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (csInf_le hb ⟨_, Fin.snoc h (deviate a i x), rfl⟩) G.discount_nonneg)
  refine le_trans ?_ (csInf_le hb h₀)
  apply le_of_mul_le_mul_left _ hd
  linarith only [hrec]

end

end GameTheoryLib.RepeatedGame

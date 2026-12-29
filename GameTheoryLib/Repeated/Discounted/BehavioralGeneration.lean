module

public import GameTheoryLib.Repeated.Discounted.Behavioral

/-!
# Behavioral self-generation

A state can remember more than its promised payoff, for example who is being
punished and how many periods remain. Equality on support delivers each
promise and removes any gain from changing the probabilities on that support.
-/

namespace GameTheoryLib.RepeatedGame

public section

open MathlibExtras Convexity

variable {N W : Type*} [Fintype N] [DecidableEq N] (G : RepeatedGame N)

/-- A prescription delivers today's promise against every supported action.
Other actions can only lower the return. -/
@[expose] def Enforces (α : G.stage.mixedExtension.Profile)
    (γ : G.stage.Profile → N → ℝ) (v : N → ℝ) : Prop :=
  ∀ i (x : G.stage.strategy i),
    (x ∈ (α i).weights.support → G.pureReturn α γ i x = v i) ∧
    (x ∉ (α i).weights.support → G.pureReturn α γ i x ≤ v i)

/-- Averaging the indifference equations gives the expected promise. -/
theorem Enforces.deliver {G : RepeatedGame N} {α : G.stage.mixedExtension.Profile}
    {γ : G.stage.Profile → N → ℝ} {v : N → ℝ} (h : G.Enforces α γ v) (i : N) :
    ((independentProduct α).iConvexComb fun a =>
      (1 - G.discount) * G.stage.payoff a i + G.discount * γ a i) = v i := by
  rw [← iConvexComb_independentProduct_resample α i]
  refine (iConvexComb_congr (g := fun _ => v i) ?_).trans (iConvexComb_const _ _)
  exact fun x hx => (h i x).1 (Finsupp.mem_support_iff.mpr hx)

/-- No pure action can improve on an enforceable promise. -/
theorem Enforces.pureReturn_le {G : RepeatedGame N} {α : G.stage.mixedExtension.Profile}
    {γ : G.stage.Profile → N → ℝ} {v : N → ℝ} (h : G.Enforces α γ v) (i : N)
    (x : G.stage.strategy i) : G.pureReturn α γ i x ≤ v i := by
  by_cases hx : x ∈ (α i).weights.support
  · exact ((h i x).1 hx).le
  · exact (h i x).2 hx

/-- Delivery in expectation and all the pure deviation inequalities force
indifference on support. -/
theorem enforces_iff (α : G.stage.mixedExtension.Profile) (γ : G.stage.Profile → N → ℝ)
    (v : N → ℝ) : G.Enforces α γ v ↔
      (∀ i, ((independentProduct α).iConvexComb fun a =>
        (1 - G.discount) * G.stage.payoff a i + G.discount * γ a i) = v i) ∧
      ∀ i x, G.pureReturn α γ i x ≤ v i := by
  refine ⟨fun h => ⟨h.deliver, h.pureReturn_le⟩, ?_⟩
  rintro ⟨he, hle⟩ i x
  refine ⟨fun hx => le_antisymm (hle i x) ?_, fun _ => hle i x⟩
  have hav : (α i).iConvexComb (G.pureReturn α γ i) = v i := by
    specialize he i
    rw [← iConvexComb_independentProduct_resample α i] at he
    exact he
  have hmax := (iConvexComb_max_iff (α i) (G.pureReturn α γ i)).mp
    (fun q => (iConvexComb_mono (g := fun _ => v i) (fun y _ => hle i y)).trans_eq
      ((iConvexComb_const q _).trans hav.symm)) x hx
  exact hav.ge.trans ((iConvexComb_mono (g := fun _ => G.pureReturn α γ i x)
    (fun y _ => hmax y)).trans_eq (iConvexComb_const _ _))

private def readState (step : W → G.stage.Profile → W) (w : W) :
    {n : ℕ} → G.History n → W
  | 0, _ => w
  | n + 1, h => step (readState step w (Fin.init h)) (h (Fin.last n))

variable [Finite G.stage.Profile]

/-- At every history a behavioral equilibrium enforces its own continuation
payoff, and conversely. No positive-probability hypothesis is needed. -/
theorem isBehavioralSPE_iff_enforces (σ : G.BehavioralProfile) :
    G.IsBehavioralSPE σ ↔ ∀ t (h : G.History t),
      G.Enforces (G.behavioralAction σ h)
        (fun a => G.behavioralPayoff (G.behavioralContinuation σ (Fin.snoc h a)))
        (G.behavioralPayoff (G.behavioralContinuation σ h)) := by
  rw [G.isBehavioralSPE_iff]
  refine ⟨fun hs t h => (G.enforces_iff _ _ _).mpr ⟨?_, hs t h⟩,
    fun hs t h => (hs t h).pureReturn_le⟩
  intro i
  simpa only [draw, behavioralAction_continuation, behavioralContinuation_snoc] using
    (G.behavioralPayoff_eq (G.behavioralContinuation σ h) i).symm

/-- Every bounded system of enforceable promises generates behavioral SPEs.
Taking the states to be the promised vectors gives ordinary self-generation.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §§2.5, 3.8. -/
theorem behavioralGeneration (V : W → N → ℝ) (hb : ∀ i, ∃ M : ℝ, ∀ w, |V w i| ≤ M)
    (gen : ∀ w, ∃ (α : G.stage.mixedExtension.Profile) (step : G.stage.Profile → W),
      G.Enforces α (fun a => V (step a)) (V w)) (w : W) : V w ∈ G.behavioralSPEPayoffs := by
  choose α step hs using gen
  let z (n : ℕ) (h : G.History n) := G.readState step w h
  have hz {t : ℕ} (h : G.History t) (a : G.stage.Profile) :
      z (t + 1) (Fin.snoc h a) = step (z t h) a := by
    simp [z, readState]
  let σ : G.BehavioralProfile := fun i n h => α (z n h) i
  have he (t : ℕ) (h : G.History t) (i : N) :
      G.behavioralPayoff (G.behavioralContinuation σ h) i = V (z t h) i := by
    obtain ⟨M, hM⟩ := hb i
    refine (G.behavioralPayoff_eq_of_rec _ i
      (V := fun n k => V (z (t + n) (Fin.append h k)) i)
      (fun _ _ => hM _) ?_).trans (by simp [Fin.append_elim0])
    intro n k
    have had (a) : z (t + (n + 1)) (Fin.append h (Fin.snoc k a)) =
        step (z (t + n) (Fin.append h k)) a := by
      rw [Fin.append_snoc]
      exact hz _ _
    simp only [had]
    exact (hs (z (t + n) (Fin.append h k))).deliver i
  refine ⟨σ, (G.isBehavioralSPE_iff σ).mpr ?_, funext fun i => ?_⟩
  · intro t h i x
    have H (a : G.stage.Profile) :
        G.behavioralPayoff (G.behavioralContinuation σ (Fin.snoc h a)) = V (step (z t h) a) := by
      funext j
      rw [he, hz]
    simp only [H, he]
    exact (hs (z t h)).pureReturn_le i x
  · simpa only [behavioralContinuation_empty, z, readState] using he 0 Fin.elim0 i

end

end GameTheoryLib.RepeatedGame

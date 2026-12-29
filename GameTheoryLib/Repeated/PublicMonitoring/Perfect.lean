module

public import GameTheoryLib.Repeated.PublicMonitoring.SelfGeneration

/-!
# Perfect monitoring as the identity experiment

Revealing the realized action profile recovers the behavioral payoff and
subgame-perfection test at every profile. The two models also have the
same set of equilibrium payoffs without public lotteries.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame

variable {N : Type*} (H : RepeatedGame N)

/-- Under the identity experiment, a signal-contingent promise is already
a promise conditional on the realized action profile. -/
@[simp]
theorem perfect_promise (γ : H.stage.Profile → N → ℝ) :
    (perfect H).promise γ = γ := by
  funext a i
  exact iConvexComb_single a (fun b => γ b i)

variable [Fintype N] [DecidableEq N] [∀ j, Finite (H.stage.strategy j)]

/-- On the identity channel the public and behavioral continuation values
agree after every history, for arbitrary strategies. -/
theorem payoff_perfect (σ : H.BehavioralProfile) :
    ((perfect H).ofPublicProfile σ).payoff =
      fun h => H.behavioralPayoff (H.behavioralContinuation σ h.2) := by
  apply Plan.payoff_eq_of_eval
  · intro i
    obtain ⟨M, hM⟩ := H.boundedPayoff_of_finite i
    exact ⟨M, fun _ => H.abs_behavioralPayoff_le hM _⟩
  · rintro ⟨t, h⟩ i
    simp only [ofPublicProfile, iConvexComb_single, eval_eq, perfect_promise]
    rw [H.behavioralPayoff_eq (H.behavioralContinuation σ h) i]
    simp only [RepeatedGame.draw, RepeatedGame.behavioralAction_continuation,
      RepeatedGame.behavioralContinuation_snoc]
    rfl

/-- Every behavioral profile is a public plan on the identity channel,
and the two equilibrium tests agree at that profile. -/
theorem isPPE_perfect_iff (σ : H.BehavioralProfile) :
    ((perfect H).ofPublicProfile σ).IsPPE ↔ H.IsBehavioralSPE σ := by
  let τ := (perfect H).ofPublicProfile σ
  have he (h) (o : Unit) : τ.conditional h o = τ.payoff h := by
    funext i
    simpa only [show τ.lottery h = .single o from Subsingleton.elim _ _, iConvexComb_single]
      using (τ.payoff_eq h i).symm
  rw [Plan.isPPE_iff_enforces, H.isBehavioralSPE_iff_enforces]
  unfold τ at he
  simp only [he, payoff_perfect, Enforces, perfect_promise]
  exact ⟨fun h t u => h ⟨t, u⟩ (), fun h u _ => h u.1 u.2⟩

/-- A behavioral SPE induces a perfect public equilibrium on the same histories. -/
theorem mem_ppePayoffs_perfect {σ : H.BehavioralProfile} (hs : H.IsBehavioralSPE σ) :
    H.behavioralPayoff σ ∈ (perfect H).ppePayoffs := by
  have h := ((perfect H).ofPublicProfile σ).mem_payoffs
    ((isPPE_perfect_iff H σ).mpr hs) ⟨0, Fin.elim0⟩
  simpa only [ppePayoffs, payoff_perfect, RepeatedGame.behavioralContinuation_empty] using h

/-- Revealing the realized profile recovers exactly the behavioral SPE payoff set. -/
theorem ppePayoffs_perfect :
    (perfect H).ppePayoffs = H.behavioralSPEPayoffs := by
  refine Set.Subset.antisymm ?_ ?_
  · intro v hv
    let K := (perfect H).ppePayoffs
    refine H.behavioralGeneration (W := K) (fun s => s.val) ?_ ?_ ⟨v, hv⟩
    · intro i
      obtain ⟨M, hM⟩ := (perfect H).payoffs_bounded Unit i
      exact ⟨M, fun s => hM _ s.property⟩
    · intro s
      obtain ⟨α, γ, hγ, he⟩ := (perfect H).ppePayoffs_eq.subset s.property
      rw [Enforces, perfect_promise] at he
      exact ⟨α, fun a => ⟨γ a, hγ a⟩, he⟩
  · rintro _ ⟨σ, hs, rfl⟩
    exact mem_ppePayoffs_perfect H hs

end

end GameTheoryLib.PublicGame

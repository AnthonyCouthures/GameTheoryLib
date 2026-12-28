module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.Repeated.Discounted.NashReversion

/-!
# Grim trigger in the repeated prisoners' dilemma

Mutual cooperation earns the reward until the first defection by either
player. Mutual defection then gives the punishment payoff forever.
-/

namespace GameTheoryLib.Examples.RepeatedPrisonersDilemma

@[expose] public section

open PotentialPrisonersDilemma

variable {t r p s δ : ℝ}

/-- The repeated version of the symmetric two-action game. -/
def repeated (t r p s : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1) : RepeatedGame Bool :=
  ⟨game t r p s, δ, h₀, h₁⟩

/-- Cooperate until the first defection, then defect forever. -/
noncomputable def grimTrigger (t r p s : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (repeated t r p s h₀ h₁).Profile :=
  (repeated t r p s h₀ h₁).nashReversion (fun _ => false) (fun _ => true)

/-- The temptation payoff is the best unilateral payoff against cooperation. -/
theorem temptation_isGreatest (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hr : r ≤ t) (p s : ℝ) (i : Bool) :
    IsGreatest ((repeated t r p s h₀ h₁).deviationPayoffs (fun _ => false) i) t := by
  constructor
  · refine ⟨true, ?_⟩
    cases i <;> simp [repeated, game, pairPayoff]
  · rintro _ ⟨x, rfl⟩
    change Bool at x
    cases i <;> cases x <;> simp [repeated, game, pairPayoff, hr]

/-- Grim trigger is subgame perfect exactly at and above the temptation threshold.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §§1.2, 2.2. -/
theorem grimTrigger_iff (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hr : r < t) (hp : p < r) (hs : s < p) :
    (repeated t r p s h₀ h₁).IsSubgamePerfect (grimTrigger t r p s h₀ h₁) ↔
      (t - r) / (t - p) ≤ δ := by
  let G := repeated t r p s h₀ h₁
  have hne : G.stage.IsNashEquilibrium (fun _ => true) :=
    (isNashEquilibrium_iff hr hs _).mpr rfl
  have hgain (i : Bool) :
      G.stage.payoff (fun _ => true) i < G.stage.payoff (fun _ => false) i := by
    cases i <;> exact hp
  let : Finite G.stage.Profile := inferInstanceAs (Finite (Bool → Bool))
  unfold grimTrigger
  rw [G.isSubgamePerfect_nashReversion_iff_threshold (d := fun _ => t)
    G.boundedPayoff_of_finite hne hgain (fun i => (temptation_isGreatest h₀ h₁ hr.le p s i).isLUB)]
  constructor
  · exact fun h => h false
  · intro h i
    cases i <;> exact h

end

end GameTheoryLib.Examples.RepeatedPrisonersDilemma

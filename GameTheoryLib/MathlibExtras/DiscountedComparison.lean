module

public import GameTheoryLib.MathlibExtras.DiscountedExpectation
public import GameTheoryLib.MathlibExtras.DiscountedSum

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Tactic.Linarith

/-!
# Discounted Markov averages on arbitrary state spaces

Finitely supported transition laws suffice to average bounded rewards
over any memory space. Comparison uses the supremum of a bounded gap.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

variable {X : Type*} {δ M : ℝ}

/-- If every upper bound on a gap can be discounted, the gap is nonpositive. -/
theorem le_of_discounted_gap {f g : X → ℝ} (hδ : δ < 1)
    (hb : ∃ K : ℝ, ∀ x, f x ≤ g x + K)
    (h : ∀ K : ℝ, (∀ x, f x ≤ g x + K) → ∀ x, f x ≤ g x + δ * K) : f ≤ g := by
  intro x
  let R := Set.range fun y => f y - g y
  obtain ⟨B, hB⟩ := hb
  have hu : BddAbove R := ⟨B, by rintro _ ⟨y, rfl⟩; linarith [hB y]⟩
  have he (y) : f y ≤ g y + sSup R := by linarith [le_csSup hu (show f y - g y ∈ R from ⟨y, rfl⟩)]
  have hs : sSup R ≤ δ * sSup R := by
    refine csSup_le ⟨_, x, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    linarith [h _ he y]
  by_contra! hgt
  have hp : 0 < sSup R := by linarith [he x]
  exact (not_lt.mpr hs) (by nlinarith)

/-- Normalized discounted sum of expected rewards, starting at a fixed state. -/
@[expose] noncomputable def markovAverage (P : X → StdSimplex ℝ X) (δ : ℝ)
    (f : X → ℝ) (x : X) : ℝ :=
  discountedAverage δ fun t => (nextMean P)^[t] f x

variable {P : X → StdSimplex ℝ X} {f : X → ℝ}

/-- The normalized average satisfies the same bound as the reward. -/
theorem abs_markovAverage_le (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hf : ∀ x, |f x| ≤ M) (x : X) :
    |markovAverage P δ f x| ≤ M :=
  abs_discountedAverage_le h₀ h₁ fun t => abs_iterate_nextMean_le P hf t x

/-- Bellman equation for a bounded reward without finiteness of the state space. -/
theorem markovAverage_eq (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hf : ∀ x, |f x| ≤ M) (x : X) :
    markovAverage P δ f x = (1 - δ) * f x + δ * (P x).iConvexComb (markovAverage P δ f) := by
  unfold markovAverage
  rw [discountedAverage_eq h₀ h₁ (fun t => abs_iterate_nextMean_le P hf t x),
    ← discountedAverage_iConvexComb (P x) (fun t => (nextMean P)^[t] f)
      h₀ h₁ (abs_iterate_nextMean_le P hf)]
  simp only [Function.iterate_succ_apply']
  rfl

end

end GameTheoryLib.MathlibExtras

module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.MathlibExtras.DiscountedStream

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Discounted expectations with arbitrary states

An observation has a finitely supported distribution at each state and
determines the next state. Iterating conditional means constructs a bounded
solution to the normalized Bellman equation without a topology on states.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

variable {X W : Type*} {δ M : ℝ}

/-- A finite mixture commutes with the normalized discounted average. -/
theorem discountedAverage_iConvexComb (p : StdSimplex ℝ X) (f : ℕ → X → ℝ)
    (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hf : ∀ t x, |f t x| ≤ M) :
    discountedAverage δ (fun t => p.iConvexComb (f t)) =
      p.iConvexComb (fun x => discountedAverage δ fun t => f t x) := by
  have hb (t : ℕ) : |p.iConvexComb (f t)| ≤ M :=
    (abs_iConvexComb_le _ _).trans ((iConvexComb_mono (g := fun _ => M)
      (fun x _ => hf t x)).trans_eq (iConvexComb_const _ _))
  apply (hasSum_discountedAverage h₀ h₁ hb).unique
  simp_rw [← iConvexComb_const_mul, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  exact hasSum_sum fun x _ =>
    (hasSum_discountedAverage h₀ h₁ (r := fun t => f t x) (fun t => hf t x)).mul_left (p.weights x)

/-- Bounded observations have a bounded normalized discounted value on any
state space, even when different states use different observation laws. -/
theorem exists_discounted_value (p : W → StdSimplex ℝ X) (step : W → X → W)
    (r : W → X → ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hr : ∀ w x, |r w x| ≤ M) :
    ∃ V : W → ℝ, (∀ w, |V w| ≤ M) ∧ ∀ w,
      V w = (p w).iConvexComb fun x => (1 - δ) * r w x + δ * V (step w x) := by
  let f : ℕ → W → ℝ := Nat.rec (fun w => (p w).iConvexComb (r w))
    (fun _ g w => (p w).iConvexComb fun x => g (step w x))
  have bound (w : W) (g : X → ℝ) (h : ∀ x, |g x| ≤ M) : |(p w).iConvexComb g| ≤ M :=
    (abs_iConvexComb_le _ _).trans ((iConvexComb_mono (g := fun _ => M)
      (fun x _ => h x)).trans_eq (iConvexComb_const _ _))
  have hf (t w) : |f t w| ≤ M := by
    induction t generalizing w with
    | zero => exact bound w _ (hr w)
    | succ t ih => exact bound w _ (fun x => ih (step w x))
  refine ⟨fun w => discountedAverage δ (fun t => f t w),
    fun w => abs_discountedAverage_le h₀ h₁ (fun t => hf t w), fun w => ?_⟩
  dsimp only
  rw [discountedAverage_eq h₀ h₁ (fun t => hf t w), iConvexComb_add,
    iConvexComb_const_mul, iConvexComb_const_mul,
    ← discountedAverage_iConvexComb (p w) (fun t x => f t (step w x)) h₀ h₁
      (fun t x => hf t (step w x))]
  rfl

end

end GameTheoryLib.MathlibExtras

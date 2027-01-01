module

public import GameTheoryLib.Examples.Repeated.NoisyPrisonersDilemma
public import GameTheoryLib.Repeated.PrivateMonitoring.Factorization

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A nonproduct continuation set with three players

In [MS06] Remark 14.1.1 the product conclusion follows for two players.
With three, two players' values can depend on the very same opponent.
Here each player plays their last private fair bit. All joint states are
reachable in one step and the last two payoffs agree at every state.
-/

namespace GameTheoryLib.Examples.PrivatePayoffRange

@[expose] public section

open MathlibExtras Convexity
open NoisyPrisonersDilemma (coin coin_eq)

/-- Player zero determines the payoffs of both others and receives zero. -/
noncomputable abbrev stage : StrategicGame (Fin 3) ℝ where
  strategy _ := Bool
  payoff a i := if i = 0 then 0 else if a 0 then 1 else -1

variable {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)

/-- The three private reports are independent fair bits, regardless of play. -/
noncomputable abbrev monitored : PrivateGame (Fin 3) (fun _ => Bool) :=
  ⟨stage.repeated δ h₀ h₁, fun _ => independentProduct fun _ =>
    coin ⟨1/2, by constructor <;> norm_num⟩⟩

/-- Play the stored bit, then replace it with the new private report. -/
noncomputable def copy : (monitored h₀ h₁).Plan (fun _ _ => Bool) where
  play _ _ b := .single b
  next _ _ _ z := z.2

/-- Under the prescribed actions every possible next state has positive probability. -/
theorem reachable (t : ℕ) (u w : Fin 3 → Bool) :
    ∃ o ∈ ((monitored h₀ h₁).draw ((copy h₀ h₁).action t u)).weights.support,
      (copy h₀ h₁).step t u o = w := by
  refine ⟨(u, w), ?_, rfl⟩
  have ha : independentProduct ((copy h₀ h₁).action t u) = .single u :=
    independentProduct_single u
  rw [PrivateGame.draw, ha, iConvexComb_single]
  have hp (b : Bool) : (coin ⟨1/2, by constructor <;> norm_num⟩).weights b ≠ 0 := by
    cases b <;> norm_num [coin, StdSimplex.duple]
  simp [monitored, Finset.prod_ne_zero_iff, -one_div, hp]

private noncomputable def values (δ : ℝ) : ℕ → (Fin 3 → Bool) → Fin 3 → ℝ :=
  fun _ w i => (1 - δ) * stage.payoff w i

private theorem bounded : PrivateGame.Plan.Bounded (values δ) := by
  intro i
  exact ⟨|1 - δ|, fun _ w => by
    by_cases h : i = 0 <;> cases hw : w 0 <;> simp [values, h, hw, abs_sub_comm δ 1]⟩

private theorem enforces : (copy h₀ h₁).Enforces (values δ) := by
  intro t w i x
  have he (a : stage.Profile) :
      (monitored h₀ h₁).promise (fun o => values δ (t + 1) ((copy h₀ h₁).step t w o)) a i = 0 := by
    let p : Set.Icc (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
    let f (z : Bool) : ℝ := (1 - δ) * (if i = 0 then 0 else if z then 1 else -1)
    refine (iConvexComb_independentProduct_apply (fun _ : Fin 3 => coin p) 0 f).trans ?_
    rw [coin_eq]
    by_cases h : i = 0 <;> simp [f, p, h]
    linarith
  have ha : independentProduct ((copy h₀ h₁).action t w) = .single w :=
    independentProduct_single w
  suffices (monitored h₀ h₁).game.pureReturn ((copy h₀ h₁).action t w)
      ((monitored h₀ h₁).promise fun o => values δ (t + 1) ((copy h₀ h₁).step t w o)) i x =
      values δ t w i from ⟨fun _ => this, fun _ => this.le⟩
  rw [RepeatedGame.pureReturn, ha, iConvexComb_single]
  simp only [he, mul_zero, add_zero]
  by_cases h : i = 0 <;> simp [stage, values, h, Ne.symm]

/-- Every tuple gives mutual best replies. -/
theorem isBeliefFree : (copy h₀ h₁).IsBeliefFree :=
  (enforces h₀ h₁).isBeliefFree bounded

/-- Only the current bit contributes to the expected payoff. -/
theorem payoff (t : ℕ) (w : Fin 3 → Bool) (i : Fin 3) :
    (copy h₀ h₁).payoff t w i = (1 - δ) * stage.payoff w i := by
  rw [(enforces h₀ h₁).payoff_eq bounded]
  rfl

/-- Choosing one positive and one negative coordinate from the two
nonconstant projections cannot give a joint continuation payoff. -/
theorem range_ne_product (t : ℕ) :
    Set.range ((copy h₀ h₁).payoff t) ≠ {v | ∀ i, v i ∈ (copy h₀ h₁).menu t i} := by
  intro he
  let v (i : Fin 3) := (copy h₀ h₁).payoff t (fun _ => decide (i = 1)) i
  have hv : v ∈ Set.range ((copy h₀ h₁).payoff t) := he.symm.subset (fun _ => ⟨_, rfl⟩)
  obtain ⟨w, hw⟩ := hv
  have h := congrFun hw 1
  have k := congrFun hw 2
  cases e : w 0 <;> simp [v, payoff, e] at h k <;> linarith

end

end GameTheoryLib.Examples.PrivatePayoffRange

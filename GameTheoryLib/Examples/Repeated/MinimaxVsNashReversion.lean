module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.Repeated.Discounted.PureFolk

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minmax punishments versus Nash reversion

With two players, a target below the only Nash payoff can still be sustained.
With three identically paid players, even a target above all individual
minmax values may be impossible. Both examples concern pure strategies.
-/

namespace GameTheoryLib.Examples.MinimaxVsNashReversion

@[expose] public section

open RepeatedGame StrategicGame PotentialPrisonersDilemma

/-- Switching to `true` is strictly dominant. Payoffs at the two unanimous
profiles are zero and four. -/
noncomputable abbrev two : StrategicGame Bool ℝ := game 1 0 4 2

private theorem bounded_two (i : Bool) : two.BoundedPayoff i := by
  let : Finite two.Profile := inferInstanceAs (Finite (Bool → Bool))
  exact two.boundedPayoff_of_finite i

/-- Each opponent can hold the player to one by choosing `false`. -/
theorem two_pureMinmax (i : Bool) : two.pureMinmax i = 1 := by
  have : Nonempty two.Profile := ⟨fun _ => false⟩
  apply le_antisymm
  · apply pureMinmax_le (bounded_two i) (fun _ => false)
    intro x
    change Bool at x
    cases i <;> cases x <;> simp [two, game, pairPayoff]
  · apply le_pureMinmax (bounded_two i)
    intro a
    refine ⟨true, ?_⟩
    change Bool → Bool at a
    cases i <;> cases hf : a false <;> cases ht : a true <;>
      simp [two, game, pairPayoff, hf, ht]

/-- The midpoint of the two unanimous payoffs is feasible and strictly
individually rational. -/
theorem two_target_mem : (fun _ => (2 : ℝ)) ∈ two.pureIR := by
  refine ⟨?_, fun i => by rw [two_pureMinmax]; norm_num⟩
  have h (x : Bool) : two.payoff (fun _ => x) ∈ two.feasiblePayoffs :=
    subset_convexHull ℝ _ ⟨_, rfl⟩
  have he : (1 / 2 : ℝ) • two.payoff (fun _ => false) +
      (1 / 2 : ℝ) • two.payoff (fun _ => true) = fun _ => (2 : ℝ) := by
    funext i
    cases i <;> simp [two, game, pairPayoff] <;> norm_num
  rw [← he]
  exact convex_convexHull ℝ _ (h false) (h true) (by norm_num) (by norm_num) (by norm_num)

/-- A finite spell of mutual punishment supports the exact midpoint. -/
theorem two_target_patient : two.IsPatientSPEPayoff (fun _ => 2) :=
  pureFolk_two (by simp [Nat.card_eq_fintype_card]) bounded_two two_target_mem

/-- Every stage Nash payoff strictly dominates the target for both players. -/
theorem two_nash_payoff {p : two.Profile} (hp : two.IsNashEquilibrium p) (i : Bool) :
    two.payoff p i = 4 := by
  have he := (PotentialPrisonersDilemma.isNashEquilibrium_iff
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) < 4) p).mp hp
  rw [he]
  cases i <;> rfl

/-- For discounts above one half, immediate reversion to a stage Nash
equilibrium rewards even a costly change of action. No prescribed path
paying two can pass this test. -/
theorem two_no_reversion {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hd : 1 / 2 < δ)
    {p : two.Profile} (hp : two.IsNashEquilibrium p) (y : ℕ → two.Profile)
    (hy : (two.repeated δ h₀ h₁).pathPayoff δ y false = 2) :
    let H := two.repeated δ h₀ h₁
    ¬ H.IsSubgamePerfect (H.simpleProfile y (fun _ _ => p)) := by
  intro H hs
  let x := !(y 0 false)
  have hx : x ≠ y 0 false := by unfold x; cases y 0 false <;> decide
  have hi := (H.isSubgamePerfect_simpleProfile_iff y (fun _ _ => p) bounded_two).mp hs
    none 0 ⟨0, Fin.elim0, rfl⟩ false x hx
  have he : H.pathPayoff δ (fun _ => p) false = 4 :=
    (MathlibExtras.discountedAverage_const h₀ h₁ (two.payoff p false)).trans
      (two_nash_payoff hp false)
  have hnn (a : two.Profile) : 0 ≤ two.payoff a false := by
    change Bool → Bool at a
    cases hf : a false <;> cases ht : a true <;> simp [two, game, pairPayoff, hf, ht]
  change (1 - δ) * two.payoff (deviate (y 0) false x) false +
    δ * H.pathPayoff δ (fun _ => p) false ≤ H.tailPayoff y 0 false at hi
  rw [he, tailPayoff_zero, hy] at hi
  linarith only [hi, hd, mul_nonneg (sub_nonneg.mpr h₁.le) (hnn (deviate (y 0) false x))]

/-- Three players earn one for unanimity and zero otherwise.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Figure 3.4.1. -/
noncomputable abbrev three : StrategicGame (Fin 3) ℝ where
  strategy _ := Bool
  payoff a _ := if ∀ j, a j = a 0 then 1 else 0

/-- Each player can be held to zero by opponents who disagree. -/
theorem three_pureMinmax (i : Fin 3) : three.pureMinmax i = 0 := by
  have : Nonempty three.Profile := ⟨fun _ => false⟩
  have block : ∀ i : Fin 3, ∃ a : Fin 3 → Bool, ∀ x : Bool,
      ¬∀ j, Function.update a i x j = Function.update a i x 0 := by decide
  apply le_antisymm
  · obtain ⟨a, ha⟩ := block i
    apply pureMinmax_le (three.boundedPayoff_of_finite i) a
    intro x
    change Bool at x
    simp [three, deviate, ha x]
  · apply le_pureMinmax (three.boundedPayoff_of_finite i)
    intro a
    refine ⟨false, ?_⟩
    simp only [three]
    split <;> norm_num

/-- Someone can always match the other two. Thus no profile simultaneously
minmaxes everyone. -/
theorem three_can_match (a : three.Profile) :
    ∃ i x, three.payoff (deviate a i x) i = 1 := by
  have matchable : ∀ b : Fin 3 → Bool, ∃ i x, ∀ j,
      Function.update b i x j = Function.update b i x 0 := by decide
  obtain ⟨i, x, hx⟩ := matchable a
  exact ⟨i, x, ite_eq_left hx⟩

/-- Pure play strengthens the textbook's quarter bound to one. At a
minimum equilibrium, someone can earn one now and receive at least that
same minimum tomorrow. All players have identical payoffs.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §3.4.1. -/
theorem three_spe_lower_bound {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) {v : Fin 3 → ℝ}
    (hv : v ∈ (three.repeated δ h₀ h₁).spePayoffs) (i : Fin 3) : 1 ≤ v i := by
  let H := three.repeated δ h₀ h₁
  have hcompact := H.isCompact_spePayoffs continuous_of_discreteTopology
  obtain ⟨w, hw, hmin⟩ := hcompact.exists_isMinOn ⟨v, hv⟩ (continuous_apply i).continuousOn
  have same (z) (hz : z ∈ H.spePayoffs) (j : Fin 3) : z j = z i := by
    obtain ⟨σ, _, rfl⟩ := hz
    rfl
  obtain ⟨a, γ, _, hi⟩ := H.decomposable_of_mem_spePayoffs three.boundedPayoff_of_finite hw
  obtain ⟨j, x, hx⟩ := three_can_match a
  specialize hi j x
  let b := deviate a j x
  change (1 - δ) * three.payoff b j + δ * (γ b).val j ≤ w j at hi
  rw [hx, same _ (γ b).property j, same _ hw j] at hi
  have hle : w i ≤ (γ b).val i := hmin (γ b).property
  refine le_trans ?_ (hmin hv)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h₁)
  linarith only [hi, mul_le_mul_of_nonneg_left hle h₀]

/-- The constant vector one eighth is feasible and strictly above all
minmax values, yet impossible at any discount. -/
theorem three_counterexample {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (fun _ => (1 / 8 : ℝ)) ∈ three.pureIR ∧
      (fun _ => (1 / 8 : ℝ)) ∉ (three.repeated δ h₀ h₁).spePayoffs := by
  refine ⟨⟨?_, fun i => by rw [three_pureMinmax]; norm_num⟩, fun h => ?_⟩
  · let a : three.Profile := fun j => decide (j = 0)
    let b : three.Profile := fun _ => false
    have h (x : three.Profile) : three.payoff x ∈ three.feasiblePayoffs :=
      subset_convexHull ℝ _ ⟨_, rfl⟩
    have he : (7 / 8 : ℝ) • three.payoff a + (1 / 8 : ℝ) • three.payoff b =
        fun _ => (1 / 8 : ℝ) := by
      have ha : ¬∀ j, a j = a 0 := fun h => Bool.false_ne_true (h 1)
      funext i
      simp [ha, b]
    rw [← he]
    exact convex_convexHull ℝ _ (h a) (h b) (by norm_num) (by norm_num) (by norm_num)
  · have := three_spe_lower_bound h₀ h₁ h 0
    norm_num at this

end

end GameTheoryLib.Examples.MinimaxVsNashReversion

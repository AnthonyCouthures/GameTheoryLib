module

public import GameTheoryLib.Information.Teams.Radner
public import GameTheoryLib.MathlibExtras.StdSimplex

import GameTheoryLib.MathlibExtras.QuadraticOptimization
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimation from two private signals

Two agents add their estimates of a target and pay for both squared error
and individual effort. Grouping by an agent's signal makes the unilateral
quadratic diagonal. Its normal equations constrain only signals of positive
probability. Radner optimality then certifies the joint solution.
-/

namespace GameTheoryLib.Examples.TeamEstimation

@[expose] public section

open Convexity MathlibExtras Matrix

variable {Ω : Type*} {Y : Bool → Type*}

/-- Squared error of the sum of the two actions, plus individual effort costs. -/
noncomputable def loss (t : ℝ) (ρ x : Bool → ℝ) : ℝ :=
  (x false + x true - t) ^ 2 + ρ false * x false ^ 2 + ρ true * x true ^ 2

/-- Both agents may use arbitrary real-valued rules on their own signal spaces. -/
noncomputable def team (p : StdSimplex ℝ Ω) (h : ∀ i, Ω → Y i) (θ : Ω → ℝ)
    (ρ : Bool → ℝ) : StaticTeam Bool Ω Y (fun _ => ℝ) where
  prior := p
  signal := h
  admissible _ := Set.univ
  cost ω := loss (θ ω) ρ

variable (p : StdSimplex ℝ Ω) (h : ∀ i, Ω → Y i) (θ : Ω → ℝ) {ρ : Bool → ℝ}

private theorem loss_gap (t : ℝ) (ρ x z : Bool → ℝ) (a b : ℝ) (hab : a + b = 1) :
    a • loss t ρ x + b • loss t ρ z - loss t ρ (a • x + b • z) =
      a * b * loss 0 ρ (x - z) := by
  obtain rfl : b = 1 - a := by linarith
  simp only [loss, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- Even zero effort prices give a convex expected cost. -/
theorem convexOn_expectedCost (hρ : ∀ i, 0 ≤ ρ i) :
    ConvexOn ℝ (team p h θ ρ).feasible (team p h θ ρ).expectedCost := by
  refine (StaticTeam.convexOn_expectedCost _ ?_).subset (Set.subset_univ _)
    (StaticTeam.convex_feasible _ fun _ => convex_univ)
  intro ω _
  refine ⟨convex_univ, fun x _ z _ a b ha hb hab => sub_nonneg.mp ?_⟩
  change 0 ≤ a • loss (θ ω) ρ x + b • loss (θ ω) ρ z - loss (θ ω) ρ (a • x + b • z)
  rw [loss_gap _ _ _ _ _ _ hab]
  exact mul_nonneg (mul_nonneg ha hb) (add_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg (hρ false) (sq_nonneg _)))
    (mul_nonneg (hρ true) (sq_nonneg _)))

/-- With positive prices and every signal reached, distinct rule pairs
give a strict convexity inequality. -/
theorem strictConvexOn_expectedCost (hρ : ∀ i, 0 < ρ i)
    (hs : ∀ i y, ∃ ω ∈ p.weights.support, h i ω = y) :
    StrictConvexOn ℝ Set.univ (team p h θ ρ).expectedCost := by
  refine StaticTeam.strictConvexOn_expectedCost _ (fun ω _ => ?_) hs
  refine ⟨convex_univ, fun x _ z _ hne a b ha hb hab => sub_pos.mp ?_⟩
  change 0 < a • loss (θ ω) ρ x + b • loss (θ ω) ρ z - loss (θ ω) ρ (a • x + b • z)
  rw [loss_gap _ _ _ _ _ _ hab]
  apply mul_pos (mul_pos ha hb)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  have hp := mul_pos (hρ i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
  have hf := hρ false
  have ht := hρ true
  simp only [loss, Pi.sub_apply]
  cases i <;> positivity

/-- The expected quadratic is differentiable at every pair of policies. -/
theorem differentiable_expectedCost [∀ i, Finite (Y i)] (ρ : Bool → ℝ) :
    Differentiable ℝ (team p h θ ρ).expectedCost := by
  intro γ
  apply StaticTeam.differentiableAt_expectedCost
  intro ω _
  simp only [team]
  unfold loss
  fun_prop

section Conditional

variable {S : Type*} (s : Ω → S) (y : S)

/-- Mean under the prior conditioned on the signal. As with `condOn`, a
null signal leaves the prior unchanged and imposes no optimality test. -/
noncomputable def conditionalMean (f : Ω → ℝ) : ℝ :=
  (condOn p {ω | s ω = y}).iConvexComb f

private theorem mass_eq_sum [DecidableEq S] :
    eventWeight p {ω | s ω = y} = ∑ ω ∈ p.weights.support with s ω = y, p.weights ω := by
  rw [eventWeight, iConvexComb_indicator]
  simp only [Set.mem_ofPred_eq, mul_one]

private theorem scaled_mean [DecidableEq S] (f : Ω → ℝ) :
    eventWeight p {ω | s ω = y} * conditionalMean p s y f =
      ∑ ω ∈ p.weights.support with s ω = y, p.weights ω * f ω := by
  exact (eventWeight_mul_iConvexComb_condOn p {ω | s ω = y} f).trans
    (iConvexComb_indicator p {ω | s ω = y} f)

/-- For a fixed contribution from the other agent, the quadratic in the local
rule has one diagonal entry per signal. The optimality condition is vacuous
on cells of mass zero, even when the signal alphabet contains unused letters. -/
theorem best_rule_iff [Finite S] (other k : Ω → ℝ) (r : ℝ) (hr : 0 ≤ r) (u : S → ℝ) :
    (∀ v : S → ℝ,
      (∑ ω ∈ p.weights.support, p.weights ω *
        (r * u (s ω) ^ 2 + 2 * (other ω - θ ω) * u (s ω) + k ω)) ≤
      ∑ ω ∈ p.weights.support, p.weights ω *
        (r * v (s ω) ^ 2 + 2 * (other ω - θ ω) * v (s ω) + k ω)) ↔
      ∀ y, 0 < eventWeight p {ω | s ω = y} →
        r * u y + conditionalMean p s y other = conditionalMean p s y θ := by
  classical
  let := Fintype.ofFinite S
  have hm (y : S) : 0 ≤ eventWeight p {ω | s ω = y} := by
    rw [mass_eq_sum]
    exact Finset.sum_nonneg fun ω _ => p.weights_nonneg ω
  let d := fun y => eventWeight p {ω | s ω = y} * r
  let b := fun y => ∑ ω ∈ p.weights.support with s ω = y, p.weights ω * (other ω - θ ω)
  let c := ∑ ω ∈ p.weights.support, p.weights ω * k ω
  have expand (v : S → ℝ) :
      (∑ ω ∈ p.weights.support, p.weights ω *
        (r * v (s ω) ^ 2 + 2 * (other ω - θ ω) * v (s ω) + k ω)) =
      v ⬝ᵥ diagonal d *ᵥ v + 2 * (b ⬝ᵥ v) + c := by
    rw [← Finset.sum_fiberwise _ s, show c = _ from (Finset.sum_fiberwise
      p.weights.support s (fun ω => p.weights ω * k ω)).symm]
    simp only [dotProduct, mulVec_diagonal, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [d, mass_eq_sum, b, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω hω => ?_
    rw [(Finset.mem_filter.mp hω).2]
    ring
  simp_rw [expand]
  have hd : (diagonal d).PosSemidef :=
    PosSemidef.diagonal fun y => mul_nonneg (hm y) hr
  rw [isGlobalMin_quadratic_iff_mulVec_add_eq_zero hd, funext_iff]
  refine forall_congr' fun y => ?_
  simp only [Pi.add_apply, Pi.zero_apply, mulVec_diagonal, d, b, mul_sub, Finset.sum_sub_distrib]
  rw [← scaled_mean p s y other, ← scaled_mean p s y θ, ← mul_sub, mul_assoc,
    ← mul_add, ← add_sub_assoc]
  rcases (hm y).eq_or_lt with he | hp
  · simp [← he]
  · simp [hp, hp.ne', sub_eq_zero]

end Conditional

variable [∀ i, Finite (Y i)]

/-- The two conditional normal equations characterize global optimality.
Each agent uses the conditional target less the predicted contribution of
the other agent. Unobserved signals impose no restrictions.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013),
§2.6.1, (2.24)–(2.26) and Theorem 2.6.3. -/
theorem isTeamOptimal_iff (hρ : ∀ i, 0 ≤ ρ i) (γ : ∀ i, Y i → ℝ) :
    (team p h θ ρ).IsTeamOptimal γ ↔
      ∀ i y, 0 < eventWeight p {ω | h i ω = y} →
        (1 + ρ i) * γ i y + conditionalMean p (h i) y (fun ω => γ (!i) (h (!i) ω)) =
          conditionalMean p (h i) y θ := by
  let T := team p h θ ρ
  rw [← T.isPersonByPersonOptimal_iff_isTeamOptimal (convexOn_expectedCost p h θ hρ)
    (differentiable_expectedCost p h θ ρ γ).differentiableWithinAt]
  refine (and_iff_right (show γ ∈ T.feasible from fun _ => Set.mem_univ _)).trans ?_
  refine forall_congr' fun i => ?_
  let other := fun ω => γ (!i) (h (!i) ω)
  let k := fun ω => (other ω - θ ω) ^ 2 + ρ (!i) * other ω ^ 2
  have expand (v : Y i → ℝ) :
      T.expectedCost (Function.update γ i v) =
        ∑ ω ∈ p.weights.support, p.weights ω *
          ((1 + ρ i) * v (h i ω) ^ 2 + 2 * (other ω - θ ω) * v (h i ω) + k ω) := by
    rw [StaticTeam.expectedCost, iConvexComb_eq_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    apply congrArg (p.weights ω * ·)
    cases i
    · change loss (θ ω) ρ _ = (1 + ρ false) * v (h false ω) ^ 2 +
        2 * (γ true (h true ω) - θ ω) * v (h false ω) +
        ((γ true (h true ω) - θ ω) ^ 2 + ρ true * γ true (h true ω) ^ 2)
      simp [StaticTeam.actionsAt, T, team, loss]
      ring
    · change loss (θ ω) ρ _ = (1 + ρ true) * v (h true ω) ^ 2 +
        2 * (γ false (h false ω) - θ ω) * v (h true ω) +
        ((γ false (h false ω) - θ ω) ^ 2 + ρ false * γ false (h false ω) ^ 2)
      simp [StaticTeam.actionsAt, T, team, loss]
      ring
  refine Iff.trans ?_ (best_rule_iff p θ (h i) other k (1 + ρ i)
    (add_nonneg zero_le_one (hρ i)) (γ i))
  have hself := expand (γ i)
  rw [Function.update_eq_self] at hself
  change (∀ δ ∈ (Set.univ : Set (Y i → ℝ)), T.expectedCost γ ≤
    T.expectedCost (Function.update γ i δ)) ↔ _
  simp only [Set.mem_univ, forall_const, hself, expand]

/-- Two independent fair bits. Each agent sees just one bit. -/
def bitSignal (i : Bool) (ω : Bool × Bool) : Bool := if i then ω.2 else ω.1

/-- The target takes values `-1, 3, 3, 7` on the four equally likely states. -/
noncomputable def target (ω : Bool × Bool) : ℝ :=
  (if ω.1 then 4 else 0) + (if ω.2 then 4 else 0) - 1

/-- The two-bit estimation team has unit effort prices. -/
noncomputable def binary : StaticTeam Bool (Bool × Bool) (fun _ => Bool) (fun _ => ℝ) :=
  team .barycenter bitSignal target 1

/-- Contribute two on seeing a high bit, and zero otherwise. -/
noncomputable def estimate : Bool → Bool → ℝ := fun _ y => if y then 2 else 0

private theorem fair_support :
    (StdSimplex.barycenter (K := ℝ) (M := Bool × Bool)).weights.support = Finset.univ := by
  ext ω
  norm_num [Finsupp.mem_support_iff, StdSimplex.weights_barycenter_apply]

/-- The conditional equations certify the proposed decentralized rule pair. -/
theorem estimate_isTeamOptimal : binary.IsTeamOptimal estimate := by
  apply (isTeamOptimal_iff .barycenter bitSignal target (ρ := 1)
    (fun _ => zero_le_one) estimate).mpr
  intro i y hy
  apply mul_left_cancel₀ hy.ne'
  rw [mul_add, scaled_mean, scaled_mean]
  simp only [mass_eq_sum, fair_support, Finset.sum_filter,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases i <;> cases y <;>
    norm_num [StdSimplex.weights_barycenter_apply, estimate, bitSignal, target]

/-- The optimal cost is seven, including both effort charges. -/
theorem expectedCost_estimate : binary.expectedCost estimate = 7 := by
  norm_num [binary, StaticTeam.expectedCost, StaticTeam.actionsAt, team, loss,
    iConvexComb_eq_sum, Finsupp.sum, fair_support, Fintype.sum_prod_type, Fintype.sum_bool,
    StdSimplex.weights_barycenter_apply, estimate, bitSignal, target]

/-- Both bits have full support, so the optimal pair is unique even as a pair of functions. -/
theorem binary_isTeamOptimal_iff (γ : Bool → Bool → ℝ) :
    binary.IsTeamOptimal γ ↔ γ = estimate := by
  have hs : ∀ i y, ∃ ω ∈ (StdSimplex.barycenter (K := ℝ) (M := Bool × Bool)).weights.support,
      bitSignal i ω = y := by
    intro i y
    exact ⟨(y, y), by rw [fair_support]; exact Finset.mem_univ _, by simp [bitSignal]⟩
  have hc := strictConvexOn_expectedCost .barycenter bitSignal target
    (ρ := 1) (fun _ => zero_lt_one) hs
  have hu : binary.feasible = Set.univ := by
    ext
    simp [binary, StaticTeam.feasible, team]
  change StrictConvexOn ℝ Set.univ binary.expectedCost at hc
  rw [← hu] at hc
  exact ⟨fun hγ => hc.eq_of_isMinOn hγ.2 estimate_isTeamOptimal.2 hγ.1 estimate_isTeamOptimal.1,
    fun he => he.symm ▸ estimate_isTeamOptimal⟩

end

end GameTheoryLib.Examples.TeamEstimation

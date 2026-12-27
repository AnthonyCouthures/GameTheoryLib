module

public import GameTheoryLib.Population.Convergence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rock, paper, scissors in a population

A win yields `w` and a loss costs `l`. The state in which all three actions are equally frequent is
always a Nash equilibrium. If `w > l`, the replicator dynamics converge to it from every state that
uses all actions. If `w ≤ l`, no path converges to it, except the constant one. Along paths that use
all actions, the relative entropy of the equilibrium is constant if `w = l`, and it never decreases
if `w < l`.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Example
13.20 for the game, Section 13.7.5.1 for `w > l`, Section 13.5.1.4 for `w = l`, and Example 13.26
for `w < l`. The source also says that this state is always the only Nash equilibrium, and that for
`w < l` the paths approach a cycle along the edges. Neither is proved here.
-/

namespace GameTheoryLib.Examples.RockPaperScissors

@[expose] public section

open Convexity Filter MathlibExtras PopulationGame Set
open scoped Topology

/-- Every action loses against the next one. -/
def payoffs (w l : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0, -l, w], ![w, 0, -l], ![-l, w, 0]]

/-- All three actions are equally frequent. -/
noncomputable def center : MixedStrategy (Fin 3) := .barycenter

private theorem center_weights (a : Fin 3) : center.weights a = 1 / 3 := by
  simp [center, StdSimplex.weights_barycenter_apply]

private theorem total (x : MixedStrategy (Fin 3)) :
    x.weights 0 + x.weights 1 + x.weights 2 = 1 := by
  simp [← Fin.sum_univ_three]

variable {w l : ℝ}

private theorem groupPayoff_eq (y x : MixedStrategy (Fin 3)) :
    (matching (payoffs w l)).groupPayoff y x =
      y.weights 0 * (x.weights 1 * -l + x.weights 2 * w) +
        y.weights 1 * (x.weights 0 * w + x.weights 2 * -l) +
          y.weights 2 * (x.weights 0 * -l + x.weights 1 * w) := by
  simp only [groupPayoff, matching, iConvexComb_eq_univ_sum, Fin.sum_univ_three]
  simp [payoffs]

/-- The payoff of the center minus the average payoff has the sign of `w - l`. It is proportional to
the squared distance between the center and the state. -/
theorem groupPayoff_center_sub (y : MixedStrategy (Fin 3)) :
    (matching (payoffs w l)).groupPayoff center y - (matching (payoffs w l)).groupPayoff y y =
      (w - l) / 2 * ((y.weights 0 - 1 / 3) ^ 2 + (y.weights 1 - 1 / 3) ^ 2 +
        (y.weights 2 - 1 / 3) ^ 2) := by
  have h : y.weights 2 = 1 - y.weights 0 - y.weights 1 := by linarith [total y]
  rw [groupPayoff_eq, groupPayoff_eq]
  simp only [center_weights, h]
  ring

/-- The center is a Nash equilibrium for all payoffs of a win and a loss. -/
theorem isNashEquilibrium_center : (matching (payoffs w l)).IsNashEquilibrium center := by
  intro y
  rw [groupPayoff_eq, groupPayoff_eq]
  simp only [center_weights]
  exact le_of_eq (by linear_combination (w - l) / 3 * total y)

private theorem sq_dist_pos {y : MixedStrategy (Fin 3)} (hy : y ≠ center) :
    0 < (y.weights 0 - 1 / 3) ^ 2 + (y.weights 1 - 1 / 3) ^ 2 + (y.weights 2 - 1 / 3) ^ 2 := by
  by_contra h
  refine hy (StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_))
  have h₀ := sq_nonneg (y.weights 0 - 1 / 3)
  have h₁ := sq_nonneg (y.weights 1 - 1 / 3)
  have h₂ := sq_nonneg (y.weights 2 - 1 / 3)
  rw [center_weights, ← sub_eq_zero, ← sq_eq_zero_iff]
  fin_cases a
  · change (y.weights 0 - 1 / 3) ^ 2 = 0
    linarith
  · change (y.weights 1 - 1 / 3) ^ 2 = 0
    linarith
  · change (y.weights 2 - 1 / 3) ^ 2 = 0
    linarith

/-- If a win is worth more than a loss costs, then the center is globally evolutionarily stable. -/
theorem isGloballyEvolutionarilyStable_center (h : l < w) :
    (matching (payoffs w l)).IsGloballyEvolutionarilyStable center := by
  intro y hy
  refine sub_pos.mp ?_
  rw [groupPayoff_center_sub]
  exact mul_pos (by linarith) (sq_dist_pos hy)

variable {x : ℝ → MixedStrategy (Fin 3)}

/-- If a win is worth more than a loss costs, then the replicator dynamics converge to the center
from every state that uses all actions. -/
theorem tendsto_center (h : l < w) (hx : (matching (payoffs w l)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) : Tendsto x atTop (𝓝 center) :=
  (isGloballyEvolutionarilyStable_center h).tendsto (continuous_payoff_matching _) hx
    fun a _ => h₀ a

private theorem hasDerivWithinAt_relEntropy
    (hx : (matching (payoffs w l)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun t => relEntropy center (x t))
      ((l - w) / 2 * (((x t).weights 0 - 1 / 3) ^ 2 + ((x t).weights 1 - 1 / 3) ^ 2 +
        ((x t).weights 2 - 1 / 3) ^ 2)) (Ici 0) t := by
  refine (hx.hasDerivWithinAt_relEntropy ht fun a _ =>
    hx.weights_pos (continuous_payoff_matching _) (h₀ a) ht).congr_deriv ?_
  linarith [groupPayoff_center_sub (w := w) (l := l) (x t)]

/-- If a win is worth at most as much as a loss costs, then the relative entropy of the center never
decreases along a path that uses all actions. -/
theorem monotoneOn_relEntropy (h : w ≤ l) (hx : (matching (payoffs w l)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) :
    MonotoneOn (fun t => relEntropy center (x t)) (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hasDerivWithinAt_relEntropy hx h₀ ht).continuousWithinAt)
    (f' := fun t => (l - w) / 2 * (((x t).weights 0 - 1 / 3) ^ 2 +
      ((x t).weights 1 - 1 / 3) ^ 2 + ((x t).weights 2 - 1 / 3) ^ 2)) (fun t ht => ?_) fun t _ => ?_
  · rw [interior_Ici] at ht ⊢
    exact (hasDerivWithinAt_relEntropy hx h₀ ht.le).mono Ioi_subset_Ici_self
  · exact mul_nonneg (by linarith) (by positivity)

/-- If a win is worth as much as a loss costs, then the relative entropy of the center is constant
along a path that uses all actions. -/
theorem relEntropy_eq (hx : (matching (payoffs w w)).IsReplicatorSolution x)
    (h₀ : ∀ a, 0 < (x 0).weights a) {t : ℝ} (ht : 0 ≤ t) :
    relEntropy center (x t) = relEntropy center (x 0) := by
  refine le_antisymm ?_ (monotoneOn_relEntropy le_rfl hx h₀ self_mem_Ici ht ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := fun _ => 0)
    (f := fun t => relEntropy center (x t))
    (fun t ht => (hasDerivWithinAt_relEntropy hx h₀ ht).continuousWithinAt) (fun t ht => ?_)
    (fun _ _ => le_rfl) self_mem_Ici ht ht
  rw [interior_Ici] at ht ⊢
  exact ((hasDerivWithinAt_relEntropy hx h₀ ht.le).mono Ioi_subset_Ici_self).congr_deriv (by simp)

/-- If a win is worth at most as much as a loss costs, then no path of the replicator dynamics
converges to the center, except the constant one. -/
theorem not_tendsto_center (h : w ≤ l) (hx : (matching (payoffs w l)).IsReplicatorSolution x)
    (h₀ : x 0 ≠ center) : ¬ Tendsto x atTop (𝓝 center) := by
  intro hlim
  by_cases hpos : ∀ a, 0 < (x 0).weights a
  · -- The relative entropy cannot converge to zero.
    have hent : Tendsto (fun t => relEntropy center (x t)) atTop (𝓝 0) := by
      rw [← relEntropy_self center]
      exact ((continuousAt_relEntropy (p := center) fun _ => id).tendsto).comp hlim
    have hle : relEntropy center (x 0) ≤ 0 := ge_of_tendsto hent
      ((eventually_ge_atTop 0).mono fun t ht =>
        monotoneOn_relEntropy h hx hpos self_mem_Ici ht ht)
    refine h₀ (StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_))
    have h₁ := sq_weights_sub_le_relEntropy (p := center) (fun a _ => hpos a) a
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (h₁.trans (by linarith)) (sq_nonneg _)))).symm
  · -- An action that is not in use never appears.
    push Not at hpos
    obtain ⟨a, ha⟩ := hpos
    have h₁ : Tendsto (fun t => (x t).weights a) atTop (𝓝 (center.weights a)) :=
      ((StdSimplex.continuous_weights_apply ℝ a).tendsto center).comp hlim
    have h₂ : Tendsto (fun t => (x t).weights a) atTop (𝓝 0) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
        (hx.weights_eq_zero (continuous_payoff_matching _)
          (le_antisymm ha ((x 0).weights_nonneg a)) ht).symm)
    have h₃ := tendsto_nhds_unique h₁ h₂
    rw [center_weights] at h₃
    norm_num at h₃

end

end GameTheoryLib.Examples.RockPaperScissors

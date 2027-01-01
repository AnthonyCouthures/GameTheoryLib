module

public import GameTheoryLib.MathlibExtras.Gibbs
public import GameTheoryLib.Population.Defs

import GameTheoryLib.MathlibExtras.Brouwer
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith

/-!
# Equilibria with an entropy reward

Members of a large population maximize their average payoff plus `η` times the entropy of their
mixed action. The entropy rewards exploration, or it describes small mistakes. The best reply is
then unique, and it is the Gibbs distribution of the payoffs. A population state that is its own
best reply is a logit equilibrium.

Logit equilibria exist for all continuous payoffs, and there is only one if the game is contractive.
They are approximate Nash equilibria, and exact ones in the limit of a vanishing `η`.
-/

namespace GameTheoryLib.PopulationGame

@[expose] public section

open Convexity Filter MathlibExtras
open scoped Topology

variable {A : Type*} {G : PopulationGame A} {η : ℝ} {x y : StdSimplex ℝ A}

/-- A state is a logit equilibrium if no group does better than the population, when `η` times the
entropy is added to the payoffs.

Reference: McKelvey & Palfrey, *Quantal Response Equilibria for Normal Form Games* (1995), for
finitely many players. -/
def IsLogitEquilibrium (G : PopulationGame A) (η : ℝ) (x : StdSimplex ℝ A) : Prop :=
  ∀ y, G.groupPayoff y x + η * entropy y ≤ G.groupPayoff x x + η * entropy x

/-- Without the entropy, a logit equilibrium is a Nash equilibrium. -/
theorem isLogitEquilibrium_zero : G.IsLogitEquilibrium 0 x ↔ G.IsNashEquilibrium x := by
  simp [IsLogitEquilibrium, IsNashEquilibrium]

/-- A logit equilibrium gains at most `η * log n` from a change of actions, where `n` is the number
of actions. -/
theorem IsLogitEquilibrium.groupPayoff_le [Fintype A] (hη : 0 ≤ η)
    (h : G.IsLogitEquilibrium η x) (y : StdSimplex ℝ A) :
    G.groupPayoff y x ≤ G.groupPayoff x x + η * Real.log (Fintype.card A) := by
  have h₁ := mul_nonneg hη (entropy_nonneg y)
  have h₂ := mul_le_mul_of_nonneg_left (entropy_le_log_card x) hη
  linarith [h y]

/-- If logit equilibria converge while `η` tends to zero, then the limit is a Nash equilibrium.

Reference: McKelvey & Palfrey, *Quantal Response Equilibria for Normal Form Games* (1995), for
finitely many players. -/
theorem isNashEquilibrium_of_tendsto_isLogitEquilibrium [Finite A]
    (hG : ∀ a, Continuous fun x => G.payoff x a)
    {ι : Type*} {l : Filter ι} [l.NeBot] {temp : ι → ℝ} {state : ι → StdSimplex ℝ A}
    (h₀ : ∀ i, 0 ≤ temp i) (h : ∀ i, G.IsLogitEquilibrium (temp i) (state i))
    (htemp : Tendsto temp l (𝓝 0)) (hstate : Tendsto state l (𝓝 x)) : G.IsNashEquilibrium x := by
  have := Fintype.ofFinite A
  intro y
  have hc := continuous_groupPayoff hG
  have hl : Tendsto (fun i => G.groupPayoff y (state i)) l (𝓝 (G.groupPayoff y x)) :=
    ((hc.comp (Continuous.prodMk_right y)).tendsto x).comp hstate
  have hr : Tendsto (fun i => G.groupPayoff (state i) (state i) +
      temp i * Real.log (Fintype.card A)) l (𝓝 (G.groupPayoff x x)) := by
    simpa using (((hc.comp (continuous_id.prodMk continuous_id)).tendsto x).comp hstate).add
      (htemp.mul_const (Real.log (Fintype.card A)))
  exact le_of_tendsto_of_tendsto' hl hr fun i => (h i).groupPayoff_le (h₀ i) y

/-- A state is a logit equilibrium if and only if it is the Gibbs distribution of its payoffs. -/
theorem isLogitEquilibrium_iff [Fintype A] [Nonempty A] (hη : 0 < η) :
    G.IsLogitEquilibrium η x ↔ x = gibbs η (G.payoff x) := by
  refine ⟨fun h => eq_gibbs_of_le hη (h _), fun h y => ?_⟩
  have := iConvexComb_add_entropy_le hη (G.payoff x) y
  rwa [← h] at this

/-- All actions are in use at a logit equilibrium. -/
theorem IsLogitEquilibrium.weights_pos [Finite A] (hη : 0 < η) (h : G.IsLogitEquilibrium η x)
    (a : A) : 0 < x.weights a := by
  have := Fintype.ofFinite A
  have : Nonempty A := ⟨a⟩
  rw [(isLogitEquilibrium_iff hη).mp h]
  exact gibbs_weights_pos η _ a

/-- Every population game with finitely many actions and continuous payoffs has a logit
equilibrium. -/
theorem exists_isLogitEquilibrium [Finite A] [Nonempty A] (hη : 0 < η)
    (hG : ∀ a, Continuous fun x => G.payoff x a) : ∃ x, G.IsLogitEquilibrium η x := by
  have := Fintype.ofFinite A
  let e (x : StdSimplex ℝ A) : A → ℝ := ⇑x.weights
  have he : Topology.IsEmbedding e := StdSimplex.isEmbedding_toFun_comp_weights ℝ A
  have : Nonempty (StdSimplex ℝ A) := ⟨.single (Classical.arbitrary A)⟩
  let f (x : StdSimplex ℝ A) : StdSimplex ℝ A := gibbs η (G.payoff x)
  have hf : Continuous f := (continuous_gibbs η).comp (continuous_pi hG)
  have hinv := Function.leftInverse_invFun he.injective
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_fixedPoint_of_isCompact_convex (Set.range_nonempty e)
    (isCompact_range he.continuous) (convex_range_weights A)
    (f := fun v => e (f (Function.invFun e v)))
    (by
      rintro _ ⟨x, rfl⟩
      rw [ContinuousWithinAt, ← he.isInducing.map_nhds_eq, tendsto_map'_iff]
      refine Continuous.tendsto (f := fun x => e (f (Function.invFun e (e x)))) ?_ x
      simp only [hinv _]
      exact he.continuous.comp hf)
    (fun _ _ => ⟨_, rfl⟩)
  rw [hinv] at hx
  exact ⟨x, (isLogitEquilibrium_iff hη).mpr (he.injective hx).symm⟩

/-- A contractive game has at most one logit equilibrium. It may have many Nash equilibria. -/
theorem IsContractive.eq_of_isLogitEquilibrium [Finite A] (hG : G.IsContractive)
    (hη : 0 < η) (hx : G.IsLogitEquilibrium η x) (hy : G.IsLogitEquilibrium η y) : x = y := by
  have := Fintype.ofFinite A
  have : Nonempty A := x.nonempty
  have h : G.groupPayoff x x + η * entropy x ≤ G.groupPayoff y x + η * entropy y := by
    linarith [hy x, hG x y]
  have hgx := (isLogitEquilibrium_iff hη).mp hx
  rw [hgx]
  refine (eq_gibbs_of_le hη ?_).symm
  rwa [← hgx]

/-- A contractive game with continuous payoffs has exactly one logit equilibrium. -/
theorem IsContractive.existsUnique_isLogitEquilibrium [Finite A] [Nonempty A]
    (hG : G.IsContractive) (hη : 0 < η) (hc : ∀ a, Continuous fun x => G.payoff x a) :
    ∃! x, G.IsLogitEquilibrium η x :=
  (exists_isLogitEquilibrium hη hc).imp fun _ hx =>
    ⟨hx, fun _ hy => hG.eq_of_isLogitEquilibrium hη hy hx⟩

end

end GameTheoryLib.PopulationGame

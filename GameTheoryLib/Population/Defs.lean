module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw
public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import GameTheoryLib.MathlibExtras.ProductLaw
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Population games

A large population is described by its state, the share of its members that use each action. The
payoff of an action depends on the state. Random matching in a symmetric two-player game is the case
where this dependence is an average.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

/-- A game in a large population. The population state gives the share of each action, and it
determines the payoff of every action.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.2.1. There, payoffs are continuous in the state. -/
structure PopulationGame (A : Type*) where
  /-- The payoff of an action in a population state. -/
  payoff : MixedStrategy A → A → ℝ

namespace PopulationGame

variable {A : Type*}

/-- The average payoff of a small group in the population state `x`, when `y` gives the shares of
the actions in the group. -/
noncomputable def groupPayoff (G : PopulationGame A) (y x : MixedStrategy A) : ℝ :=
  y.iConvexComb (G.payoff x)

/-- A state is a Nash equilibrium if no group does better than the population.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), equations
(13.1) and (13.2). -/
def IsNashEquilibrium (G : PopulationGame A) (x : MixedStrategy A) : Prop :=
  ∀ y, G.groupPayoff y x ≤ G.groupPayoff x x

/-- Members of the population are matched at random to play a symmetric two-player game. Here
`u a b` is the payoff of `a` against `b`.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Example
13.1. -/
noncomputable def matching (u : A → A → ℝ) : PopulationGame A where
  payoff x a := x.iConvexComb (u a)

variable (G : PopulationGame A) {x y : MixedStrategy A}

@[simp]
theorem groupPayoff_single (a : A) (x : MixedStrategy A) :
    G.groupPayoff (.single a) x = G.payoff x a :=
  iConvexComb_single a _

/-- The payoff of a group as a finite sum. -/
theorem groupPayoff_eq_sum [Fintype A] (y x : MixedStrategy A) :
    G.groupPayoff y x = ∑ a, y.weights a * G.payoff x a :=
  iConvexComb_eq_univ_sum y _

variable {G}

/-- A state is a Nash equilibrium if and only if no action earns more than the average. -/
theorem isNashEquilibrium_iff_forall_payoff_le :
    G.IsNashEquilibrium x ↔ ∀ a, G.payoff x a ≤ G.groupPayoff x x := by
  refine ⟨fun h a => by simpa using h (.single a), fun h y => ?_⟩
  exact (iConvexComb_mono fun a _ => h a).trans_eq (iConvexComb_const y _)

/-- A state is a Nash equilibrium if and only if every action in use has the highest payoff. -/
theorem isNashEquilibrium_iff_forall_mem_support :
    G.IsNashEquilibrium x ↔ ∀ a ∈ x.weights.support, ∀ b, G.payoff x b ≤ G.payoff x a :=
  iConvexComb_max_iff x (G.payoff x)

/-- An action in use at a Nash equilibrium earns the average payoff. -/
theorem IsNashEquilibrium.payoff_eq (h : G.IsNashEquilibrium x) {a : A}
    (ha : a ∈ x.weights.support) : G.payoff x a = G.groupPayoff x x := by
  refine le_antisymm (isNashEquilibrium_iff_forall_payoff_le.mp h a) ?_
  exact (iConvexComb_mono fun b _ => isNashEquilibrium_iff_forall_mem_support.mp h a ha b).trans_eq
    (iConvexComb_const x _)

/-- The state `x` is a Nash equilibrium of random matching if and only if the profile in which both
players use the mixed strategy `x` is a Nash equilibrium of the symmetric two-player game. -/
theorem isNashEquilibrium_matching_iff {A : Type*} {u : A → A → ℝ} {x : MixedStrategy A} :
    (matching u).IsNashEquilibrium x ↔
      (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.IsNashEquilibrium
        (fun | .row => x | .col => x) := by
  constructor
  · rintro h (_ | _) p
    · rw [StrategicGame.mixedExtension_payoff, StrategicGame.mixedExtension_payoff,
        TwoPlayerGame.expectedPayoff_eq_iConvexComb, TwoPlayerGame.expectedPayoff_eq_iConvexComb]
      exact h p
    · rw [StrategicGame.mixedExtension_payoff, StrategicGame.mixedExtension_payoff,
        TwoPlayerGame.expectedPayoff_eq_iConvexComb, TwoPlayerGame.expectedPayoff_eq_iConvexComb]
      exact (iConvexComb_comm x p fun a b => u b a).trans_le
        ((h p).trans_eq (iConvexComb_comm x x u))
  · intro h y
    have h₁ := h .row y
    rw [StrategicGame.mixedExtension_payoff, StrategicGame.mixedExtension_payoff,
      TwoPlayerGame.expectedPayoff_eq_iConvexComb,
      TwoPlayerGame.expectedPayoff_eq_iConvexComb] at h₁
    exact h₁

section Topology

variable [Finite A]

/-- If payoffs are continuous in the state, then the payoff of a group is continuous in the pair of
the group and the state. -/
theorem continuous_groupPayoff (hG : ∀ a, Continuous fun x => G.payoff x a) :
    Continuous fun z : MixedStrategy A × MixedStrategy A => G.groupPayoff z.1 z.2 := by
  let := Fintype.ofFinite A
  simp only [groupPayoff_eq_sum]
  exact continuous_finsetSum _ fun a _ =>
    ((StdSimplex.continuous_weights_apply ℝ a).comp continuous_fst).mul
      ((hG a).comp continuous_snd)

/-- If payoffs are continuous in the state, then so is the difference between the payoff of an
action and the average payoff. -/
theorem continuous_payoff_sub_groupPayoff (hG : ∀ a, Continuous fun x => G.payoff x a) (a : A) :
    Continuous fun x => G.payoff x a - G.groupPayoff x x := by
  let := Fintype.ofFinite A
  simp only [groupPayoff_eq_sum]
  exact (hG a).sub (continuous_finsetSum _ fun b _ =>
    (StdSimplex.continuous_weights_apply ℝ b).mul (hG b))

/-- The payoffs of random matching are continuous in the state. -/
theorem continuous_payoff_matching (u : A → A → ℝ) (a : A) :
    Continuous fun x => (matching u).payoff x a := by
  let := Fintype.ofFinite A
  simp only [matching, iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun b _ =>
    (StdSimplex.continuous_weights_apply ℝ b).mul continuous_const

end Topology

/-- Payoffs change by at most `K` times the `ℓ¹` distance of the states. -/
def IsLipschitz [Fintype A] (G : PopulationGame A) (K : ℝ) : Prop :=
  ∀ x y a, |G.payoff x a - G.payoff y a| ≤ K * l1Dist x y

/-- Lipschitz payoffs are continuous. -/
theorem IsLipschitz.continuous_payoff [Fintype A] {G : PopulationGame A} {K : ℝ}
    (hK : G.IsLipschitz K) (a : A) : Continuous fun x => G.payoff x a := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hc : Continuous fun y : MixedStrategy A => K * l1Dist y x :=
    continuous_const.mul (continuous_l1Dist.comp (Continuous.prodMk_left x))
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun y => hK y x a) ?_)
  simpa [l1Dist] using hc.tendsto x

/-- The payoffs of random matching are Lipschitz. The constant is a bound on the payoffs. -/
theorem isLipschitz_matching [Fintype A] {u : A → A → ℝ} {K : ℝ} (hK : ∀ a b, |u a b| ≤ K) :
    (matching u).IsLipschitz K :=
  fun x y a => abs_iConvexComb_sub_le (hK a) x y

/-- Moving does not become more attractive after others have moved: replacing the shares `x` by `y`
gains at most as much in the state `y` as in the state `x`.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), equation
(13.38). -/
def IsContractive (G : PopulationGame A) : Prop :=
  ∀ x y, G.groupPayoff y y - G.groupPayoff x y ≤ G.groupPayoff y x - G.groupPayoff x x

/-- The inequality of `IsContractive` is strict between different states. -/
def IsStrictlyContractive (G : PopulationGame A) : Prop :=
  ∀ x y, x ≠ y → G.groupPayoff y y - G.groupPayoff x y < G.groupPayoff y x - G.groupPayoff x x

end PopulationGame

end

end GameTheoryLib

module

public import GameTheoryLib.MeanField.Monotone
public import GameTheoryLib.Population.Defs

import Mathlib.Tactic.Linarith

/-!
# Mean field games with one decision time and population games

A mean field game with one decision time is a population game. A plan chooses an action for every
initial state. The population state gives the share of the population that uses each plan. If
players draw their plans from a population state, their actions are those of a mixed policy, and
this policy is an equilibrium exactly when the population state is a Nash equilibrium. If there are
finitely many initial states, every policy arises in this way.

Conversely, every population game is a mean field game with one decision time and one state. Then
the payoffs of the mean field game are monotone exactly when the population game is contractive.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

namespace MeanFieldGame

variable {X A : Type*}

/-- The policy of a player who draws a plan from `y`. A plan is an action for each initial
state. -/
noncomputable def planPolicy (y : StdSimplex ℝ (X → A)) : Policy 0 X A :=
  fun _ x => y.map fun f => f x

/-- If everybody uses the plan `f`, the policy chooses the action `f x` in the state `x`. -/
@[simp]
theorem planPolicy_single (f : X → A) : planPolicy (.single f) = fun _ x => .single (f x) :=
  funext fun _ => funext fun x => StdSimplex.map_single f fun f => f x

/-- A mean field game with one decision time, as a population game. The actions of the population
game are the plans. A plan earns its average payoff over the initial states. -/
noncomputable def toPopulationGame (G : MeanFieldGame 0 X A) : PopulationGame (X → A) where
  payoff y f := G.initial.iConvexComb fun x => G.payoff 0 x (f x) (G.flow (planPolicy y) 0)

variable {G : MeanFieldGame 0 X A} {y z : StdSimplex ℝ (X → A)}

/-- With one decision time, the value of a policy is an average over the initial state and the
action. -/
theorem value_occupation_of_horizon_zero (π : Policy 0 X A) (ν : Flow 0 X A) :
    G.value ν (G.occupation π ν) =
      G.initial.iConvexComb fun x => (π 0 x).iConvexComb fun a => G.payoff 0 x a (ν 0) := by
  rw [value, Fin.sum_univ_one, occupation_zero, iConvexComb_joint]

/-- A group with the plans `z` earns the value of the policy that belongs to `z`. -/
theorem groupPayoff_toPopulationGame : G.toPopulationGame.groupPayoff z y =
    G.value (G.flow (planPolicy y)) (G.occupation (planPolicy z) (G.flow (planPolicy y))) := by
  rw [value_occupation_of_horizon_zero, PopulationGame.groupPayoff]
  simp only [toPopulationGame, planPolicy, iConvexComb_map]
  exact iConvexComb_comm z G.initial _

/-- **One-shot mean field games are population games.** A population state over the plans is a Nash
equilibrium if and only if its policy is an equilibrium of the mean field game. -/
theorem isNashEquilibrium_toPopulationGame_iff :
    G.toPopulationGame.IsNashEquilibrium y ↔ G.IsEquilibrium (planPolicy y) := by
  constructor
  · intro h π
    let r (x : X) (a : A) : ℝ := G.payoff 0 x a (G.flow (planPolicy y) 0)
    -- In each state, some action earns at least as much as the mixed action of `π`.
    have hbest (x : X) : ∃ a, (π 0 x).iConvexComb (r x) ≤ r x a := by
      obtain ⟨a, _, ha⟩ := Finset.exists_max_image (π 0 x).weights.support (r x)
        (π 0 x).support_weights_nonempty
      exact ⟨a, (iConvexComb_mono ha).trans_eq (iConvexComb_const _ _)⟩
    choose f hf using hbest
    have hy := PopulationGame.isNashEquilibrium_iff_forall_payoff_le.mp h f
    rw [groupPayoff_toPopulationGame, occupation_flow] at hy
    rw [value_occupation_of_horizon_zero]
    exact (iConvexComb_mono fun x _ => hf x).trans hy
  · intro h z
    rw [groupPayoff_toPopulationGame, groupPayoff_toPopulationGame, occupation_flow]
    exact h (planPolicy z)

/-- If there are finitely many initial states, every policy is the policy of a population state
over the plans. For example, the actions in different states can be independent. -/
theorem exists_planPolicy_eq [Finite X] (π : Policy 0 X A) : ∃ y, planPolicy y = π := by
  classical
  let := Fintype.ofFinite X
  refine ⟨independentProduct (π 0), funext fun t => funext fun x => ?_⟩
  obtain rfl : t = 0 := Fin.fin_one_eq_zero t
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  rw [planPolicy, ← iConvexComb_weights_single, iConvexComb_map]
  exact (iConvexComb_independentProduct_apply (π 0) x fun b =>
    (StdSimplex.single (R := ℝ) b).weights a).trans (iConvexComb_weights_single _ a)

/-- If there are finitely many states and actions, and the payoffs of the mean field game are
continuous in the population law, then the payoffs of the population game are continuous in the
state. So the results on population games with continuous payoffs apply. -/
theorem continuous_payoff_toPopulationGame [Finite X] [Finite A]
    (hG : ∀ x a, Continuous (G.payoff 0 x a)) (f : X → A) :
    Continuous fun y => G.toPopulationGame.payoff y f := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  classical
  have hflow : Continuous fun y : StdSimplex ℝ (X → A) => G.flow (planPolicy y) 0 := by
    refine (StdSimplex.isEmbedding_toFun_comp_weights ℝ (X × A)).isInducing.continuous_iff.mpr
      (continuous_pi fun ⟨x, a⟩ => ?_)
    have h (y : StdSimplex ℝ (X → A)) : (G.flow (planPolicy y) 0).weights (x, a) =
        G.initial.weights x *
          ∑ g, y.weights g * (StdSimplex.single (R := ℝ) (g x)).weights a := by
      rw [flow_zero, joint_weights, planPolicy, ← iConvexComb_weights_single (y.map _),
        iConvexComb_map, iConvexComb_eq_univ_sum]
    change Continuous fun y : StdSimplex ℝ (X → A) => (G.flow (planPolicy y) 0).weights (x, a)
    simp only [h]
    exact continuous_const.mul (continuous_finsetSum _ fun g _ =>
      (StdSimplex.continuous_weights_apply ℝ g).mul continuous_const)
  simp only [toPopulationGame, iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun x _ => continuous_const.mul ((hG x (f x)).comp hflow)

/-- If the payoffs of the mean field game are monotone, then the population game is contractive. The
converse is false. Monotonicity compares all laws of states and actions, but in the population game
the law of the initial state is fixed. -/
theorem IsMonotone.isContractive_toPopulationGame (h : G.IsMonotone) :
    G.toPopulationGame.IsContractive := by
  intro x y
  have hG : G.IsDecoupled := fun t => t.elim0
  have hsum := sum_crossGain (G := G) (G.flow (planPolicy y)) (G.flow (planPolicy x))
  have hle := Finset.sum_nonpos fun t (_ : t ∈ Finset.univ) =>
    h t (G.flow (planPolicy y) t) (G.flow (planPolicy x) t)
  simp only [groupPayoff_toPopulationGame, hG.occupation_eq]
  linarith

end MeanFieldGame

namespace PopulationGame

open MeanFieldGame

variable {A : Type*} {G : PopulationGame A}

/-- A population game, as a mean field game with one decision time and one state. -/
noncomputable def toMeanFieldGame (G : PopulationGame A) : MeanFieldGame 0 Unit A where
  initial := .single ()
  transition t := t.elim0
  payoff _ _ a ν := G.payoff (ν.map Prod.snd) a

/-- A policy is an equilibrium of the mean field game if and only if its mixed action is a Nash
equilibrium of the population game. -/
theorem isEquilibrium_toMeanFieldGame_iff {π : Policy 0 Unit A} :
    G.toMeanFieldGame.IsEquilibrium π ↔ G.IsNashEquilibrium (π 0 ()) := by
  have hflow : (G.toMeanFieldGame.flow π 0).map Prod.snd = π 0 () := by
    rw [flow_zero, joint, toMeanFieldGame, iConvexComb_single, StdSimplex.map_map]
    exact StdSimplex.map_id _
  have hvalue (π' : Policy 0 Unit A) : G.toMeanFieldGame.value (G.toMeanFieldGame.flow π)
      (G.toMeanFieldGame.occupation π' (G.toMeanFieldGame.flow π)) =
        G.groupPayoff (π' 0 ()) (π 0 ()) := by
    rw [value_occupation_of_horizon_zero]
    simp only [toMeanFieldGame, iConvexComb_single]
    exact congrArg (fun x => (π' 0 ()).iConvexComb (G.payoff x)) hflow
  have hself := hvalue π
  rw [occupation_flow] at hself
  constructor
  · intro h y
    have hy := h fun _ _ => y
    rwa [hvalue, hself] at hy
  · intro h π'
    rw [hvalue, hself]
    exact h (π' 0 ())

/-- The payoffs of the mean field game are monotone if and only if the population game is
contractive. -/
theorem isMonotone_toMeanFieldGame_iff : G.toMeanFieldGame.IsMonotone ↔ G.IsContractive := by
  have hcross (t : Fin 1) (ν ν' : StdSimplex ℝ (Unit × A)) :
      G.toMeanFieldGame.crossGain t ν ν' =
        G.groupPayoff (ν.map Prod.snd) (ν.map Prod.snd) -
          G.groupPayoff (ν.map Prod.snd) (ν'.map Prod.snd) -
        (G.groupPayoff (ν'.map Prod.snd) (ν.map Prod.snd) -
          G.groupPayoff (ν'.map Prod.snd) (ν'.map Prod.snd)) := by
    simp only [crossGain, toMeanFieldGame, iConvexComb_sub, groupPayoff, iConvexComb_map]
  constructor
  · intro h x y
    have hxy := h 0 (y.map (Prod.mk ())) (x.map (Prod.mk ()))
    have hmap (x : StdSimplex ℝ A) : (x.map (Prod.mk ())).map Prod.snd = x := by
      rw [StdSimplex.map_map]
      exact StdSimplex.map_id _
    rw [hcross, hmap, hmap] at hxy
    linarith
  · intro h t ν ν'
    rw [hcross]
    linarith [h (ν'.map Prod.snd) (ν.map Prod.snd)]

end PopulationGame

end

end GameTheoryLib

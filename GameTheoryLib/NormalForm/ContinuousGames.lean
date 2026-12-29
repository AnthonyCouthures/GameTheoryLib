module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

import GameTheoryLib.MathlibExtras.ProbabilityMeasureFixedPoint
import GameTheoryLib.MathlibExtras.ProductMeasure
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Mixed equilibria of continuous games

A continuous game has finitely many players, a compact metrizable space of actions for every player,
and continuous payoffs. A mixed strategy is a Borel probability measure on the actions. The players
draw their actions independently of each other.

* **Glicksberg's theorem**: every continuous game has a Nash equilibrium in mixed strategies.
* A mixed profile is an equilibrium if no player gains from a deviation to a pure action.

For finitely many actions, `StrategicGame.mixedExtension` uses finitely supported laws instead.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

open Function MathlibExtras MeasureTheory

variable {N : Type*} [Fintype N] (G : StrategicGame N ℝ) [∀ i, MeasurableSpace (G.strategy i)]

/-- The game in which every player chooses a probability measure on their actions. The payoff is the
expected payoff for independent draws of the actions. If the payoff is not integrable, then its
expectation has the value zero. -/
noncomputable def measureExtension : StrategicGame N ℝ where
  strategy i := ProbabilityMeasure (G.strategy i)
  payoff μ i := ∫ a, G.payoff a i ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i))

variable {G} [DecidableEq N]

private theorem pi_update (μ : ∀ i, ProbabilityMeasure (G.strategy i)) (i : N)
    (ν : ProbabilityMeasure (G.strategy i)) :
    (ProbabilityMeasure.pi (update μ i ν) : Measure (∀ i, G.strategy i)) =
      Measure.pi (update (fun j => (μ j : Measure (G.strategy j))) i ν) := by
  rw [ProbabilityMeasure.toMeasure_pi]
  congr 1 with j : 1
  exact apply_update (fun j (ρ : ProbabilityMeasure (G.strategy j)) =>
    (ρ : Measure (G.strategy j))) μ i ν j

private theorem integral_payoff_update {μ : ∀ i, ProbabilityMeasure (G.strategy i)} {i : N}
    {ν : ProbabilityMeasure (G.strategy i)}
    (hint : Integrable (fun a => G.payoff a i)
      (ProbabilityMeasure.pi (update μ i ν) : Measure (∀ i, G.strategy i))) :
    ∫ a, G.payoff a i ∂(ProbabilityMeasure.pi (update μ i ν) : Measure (∀ i, G.strategy i)) =
      ∫ a, ∫ b, G.payoff (deviate b i a) i
        ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i)) ∂(ν : Measure (G.strategy i)) := by
  rw [pi_update] at hint ⊢
  exact integral_pi_update hint

private theorem integrable_payoff_update {μ : ∀ i, ProbabilityMeasure (G.strategy i)} {i : N}
    {ν : ProbabilityMeasure (G.strategy i)}
    (hint : Integrable (fun a => G.payoff a i)
      (ProbabilityMeasure.pi (update μ i ν) : Measure (∀ i, G.strategy i))) :
    Integrable (fun a => ∫ b, G.payoff (deviate b i a) i
      ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i))) (ν : Measure (G.strategy i)) := by
  rw [pi_update] at hint
  exact integrable_integral_update hint

/-- The expected payoff of a deviation to `ν` is the average over `a` of the expected payoffs of the
deviations to the pure action `a`. -/
theorem measureExtension_payoff_deviate {μ : G.measureExtension.Profile} {i : N}
    {ν : ProbabilityMeasure (G.strategy i)}
    (hint : Integrable (fun a => G.payoff a i)
      (ProbabilityMeasure.pi (deviate μ i ν) : Measure (∀ i, G.strategy i))) :
    G.measureExtension.payoff (deviate μ i ν) i =
      ∫ a, ∫ b, G.payoff (deviate b i a) i
        ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i)) ∂(ν : Measure (G.strategy i)) :=
  integral_payoff_update hint

/-- For bounded measurable payoffs, a mixed profile is a Nash equilibrium if and only if no player
gains from a deviation to a pure action. -/
theorem isNashEquilibrium_measureExtension_iff {μ : G.measureExtension.Profile}
    (hm : ∀ i, Measurable fun a => G.payoff a i) (hb : ∀ i, ∃ C, ∀ a, |G.payoff a i| ≤ C) :
    G.measureExtension.IsNashEquilibrium μ ↔ ∀ i a,
      ∫ b, G.payoff (deviate b i a) i ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i)) ≤
        G.measureExtension.payoff μ i := by
  have hint (i : N) (ρ : ∀ i, ProbabilityMeasure (G.strategy i)) :
      Integrable (fun a => G.payoff a i)
        (ProbabilityMeasure.pi ρ : Measure (∀ i, G.strategy i)) :=
    (hb i).elim fun C hC => .of_bound (hm i).aestronglyMeasurable C (.of_forall hC)
  refine ⟨fun h i a => ?_, fun h i (ν : ProbabilityMeasure _) => ?_⟩
  · refine Eq.trans_le ?_ (h i (diracProba a))
    refine Eq.trans ?_ (measureExtension_payoff_deviate (ν := diracProba a) (hint i _)).symm
    refine (integral_dirac' (fun a => ∫ b, G.payoff (deviate b i a) i
      ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i))) a ?_).symm
    exact ((hm i).comp (measurable_update_prod i)).stronglyMeasurable.integral_prod_right'
  · refine (measureExtension_payoff_deviate (hint i _)).trans_le ?_
    refine (integral_mono (integrable_payoff_update (hint i _)) (integrable_const _)
      (h i)).trans_eq ?_
    simp

/-- **Glicksberg's theorem.** A game with finitely many players, nonempty compact metrizable spaces
of actions and continuous payoffs has a Nash equilibrium in mixed strategies.

Reference: Fudenberg & Tirole, *Game Theory* (1991), Theorem 1.3, after Glicksberg, *A Further
Generalization of the Kakutani Fixed Point Theorem, with Application to Nash Equilibrium Points*
(1952). The statement here was not compared with them. -/
theorem exists_isNashEquilibrium_measureExtension [∀ i, TopologicalSpace (G.strategy i)]
    [∀ i, CompactSpace (G.strategy i)] [∀ i, TopologicalSpace.MetrizableSpace (G.strategy i)]
    [∀ i, BorelSpace (G.strategy i)] [∀ i, Nonempty (G.strategy i)]
    (hG : ∀ i, Continuous fun a : (∀ i, G.strategy i) => G.payoff a i) :
    ∃ μ, G.measureExtension.IsNashEquilibrium μ := by
  have hint (i : N) (ρ : ∀ i, ProbabilityMeasure (G.strategy i)) :
      Integrable (fun a => G.payoff a i) (ProbabilityMeasure.pi ρ : Measure (∀ i, G.strategy i)) :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, hG i⟩).integrable _
  -- The payoff function of player `i` for their own action, given the profile of the others.
  let U (i : N) : C(G.strategy i, C((∀ i, G.strategy i), ℝ)) :=
    ContinuousMap.curry ⟨fun p => G.payoff (deviate p.2 i p.1) i,
      (hG i).comp (continuous_snd.update i continuous_fst)⟩
  have hU (i : N) : Continuous fun p : (∀ i, ProbabilityMeasure (G.strategy i)) × G.strategy i =>
      ∫ b, U i p.2 b ∂(ProbabilityMeasure.pi p.1 : Measure (∀ i, G.strategy i)) :=
    continuous_integral_continuousMap.comp
      (((U i).continuous.comp continuous_snd).prodMk
        (ProbabilityMeasure.continuous_pi.comp continuous_fst))
  let F (i : N) (μ : ∀ i, ProbabilityMeasure (G.strategy i)) : C(G.strategy i, ℝ) :=
    ⟨fun a => ∫ b, U i a b ∂(ProbabilityMeasure.pi μ : Measure (∀ i, G.strategy i)),
      (hU i).comp (Continuous.prodMk_right μ)⟩
  obtain ⟨μ, hμ⟩ := exists_forall_integral_le (F := F) fun i =>
    ContinuousMap.continuous_of_continuous_uncurry _ (hU i)
  refine ⟨μ, fun i ν => ?_⟩
  have h₂ := measureExtension_payoff_deviate (hint i (update μ i (μ i)))
  have h₃ := congrArg (G.measureExtension.payoff · i) (update_eq_self i μ)
  exact ((measureExtension_payoff_deviate (hint i _)).trans_le (hμ i ν)).trans_eq (h₂.symm.trans h₃)

end

end GameTheoryLib.StrategicGame

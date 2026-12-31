module

public import GameTheoryLib.NormalForm.ConstrainedPiLp
public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Semicontinuity.Defs

import GameTheoryLib.MathlibExtras.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Maximizers of a potential

A global maximizer of a potential is a pure Nash equilibrium, so compact action
sets and an upper semicontinuous potential give existence. The converse fails in
general. It holds when the potential is concave and differentiable: every
equilibrium then maximizes it, and strict concavity leaves at most one.
-/

namespace GameTheoryLib

public section

open MathlibExtras

namespace StrategicGame

variable {N U V : Type*} [DecidableEq N] [LinearOrder U] {G : StrategicGame N U}
  {Φ : G.Profile → V}

/-- A global maximizer of a generalized ordinal potential is a pure Nash equilibrium.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.1. -/
theorem IsGeneralizedOrdinalPotential.isNashEquilibrium_of_forall_le [Preorder V]
    (hΦ : G.IsGeneralizedOrdinalPotential Φ) {σ : G.Profile} (hσ : ∀ τ, Φ τ ≤ Φ σ) :
    G.IsNashEquilibrium σ :=
  isNashEquilibrium_iff_no_improvement.mpr fun ⟨τ, h⟩ => (hΦ h).not_ge (hσ τ)

/-- Compact action spaces and an upper semicontinuous potential guarantee a pure
Nash equilibrium. The player type can be infinite.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 4.3, which assumes continuous
payoffs and an exact potential instead. -/
theorem IsGeneralizedOrdinalPotential.exists_isNashEquilibrium_of_upperSemicontinuous
    [LinearOrder V] [∀ i, TopologicalSpace (G.strategy i)] [∀ i, CompactSpace (G.strategy i)]
    [Nonempty G.Profile] (hΦ : G.IsGeneralizedOrdinalPotential Φ)
    (hc : UpperSemicontinuous Φ) : ∃ σ, G.IsNashEquilibrium σ := by
  obtain ⟨σ, _, hσ⟩ := (hc.upperSemicontinuousOn Set.univ).exists_isMaxOn
    Set.univ_nonempty isCompact_univ
  exact ⟨σ, hΦ.isNashEquilibrium_of_forall_le fun τ => hσ (Set.mem_univ τ)⟩

end StrategicGame

namespace ConstrainedGame

variable {N U : Type*} {E : N → Type*} [DecidableEq N] [Finite N] [LinearOrder U]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {G : ConstrainedGame N E U} {P : PiLp 2 E → ℝ}

/-- With a concave ordinal potential, a profile at which the potential is
differentiable is a pure Nash equilibrium if and only if it maximizes the potential.

Reference: Monderer & Shapley, *Potential Games* (1996), footnote 4, which cites
Neyman, *Correlated Equilibrium and Potential Games* (1991), for exact potentials
and mixed equilibria. -/
theorem isNashEquilibrium_iff_isMaxOn_potential
    (hP : G.toStrategicGame.IsOrdinalPotential fun σ => P (G.profileEquiv σ))
    (hconc : ConcaveOn ℝ G.feasible P) (σ : G.toStrategicGame.Profile)
    (hd : DifferentiableWithinAt ℝ P G.feasible (G.profileEquiv σ)) :
    G.toStrategicGame.IsNashEquilibrium σ ↔ IsMaxOn P G.feasible (G.profileEquiv σ) := by
  have hupdate (i : N) (a : G.actions i) :
      (G.profileEquiv (Function.update σ i a)).val =
        WithLp.toLp 2 (Function.update (G.profileEquiv σ).val.ofLp i a.val) :=
    congrArg (WithLp.toLp 2)
      (funext (Function.apply_update (fun j (b : G.actions j) => b.val) σ i a))
  rw [hP.isNashEquilibrium_iff]
  refine Iff.trans ?_ (isMaxOn_pi_iff_forall_update hconc (G.profileEquiv σ).property hd).symm
  refine forall_congr' fun i => ⟨fun h a ha => ?_, fun h a => ?_⟩
  · rw [← hupdate i ⟨a, ha⟩]
    exact h ⟨a, ha⟩
  · rw [StrategicGame.deviate, hupdate i a]
    exact h a.val a.property

/-- A strictly concave differentiable ordinal potential allows at most one pure
Nash equilibrium. The action sets need not be closed or bounded.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.3, with
differentiability of the potential added. -/
theorem isNashEquilibrium_eq_of_strictConcaveOn_potential
    (hP : G.toStrategicGame.IsOrdinalPotential fun σ => P (G.profileEquiv σ))
    (hconc : StrictConcaveOn ℝ G.feasible P) (hd : DifferentiableOn ℝ P G.feasible)
    {σ τ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hτ : G.toStrategicGame.IsNashEquilibrium τ) : σ = τ := by
  have hmax (υ : G.toStrategicGame.Profile) :=
    isNashEquilibrium_iff_isMaxOn_potential hP hconc.concaveOn υ
      (hd _ (G.profileEquiv υ).property)
  exact G.profileEquiv.injective <| Subtype.ext <|
    hconc.eq_of_isMaxOn ((hmax σ).mp hσ) ((hmax τ).mp hτ) (G.profileEquiv σ).property
      (G.profileEquiv τ).property

/-- On nonempty compact action sets, a strictly concave differentiable ordinal
potential gives exactly one pure Nash equilibrium.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.3, with
differentiability of the potential added. -/
theorem existsUnique_isNashEquilibrium_of_strictConcaveOn_potential
    (hP : G.toStrategicGame.IsOrdinalPotential fun σ => P (G.profileEquiv σ))
    (hconc : StrictConcaveOn ℝ G.feasible P) (hd : DifferentiableOn ℝ P G.feasible)
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsCompact (G.actions i)) :
    ∃! σ, G.toStrategicGame.IsNashEquilibrium σ := by
  cases nonempty_fintype N
  let _ (i : N) : TopologicalSpace (G.toStrategicGame.strategy i) :=
    inferInstanceAs (TopologicalSpace (G.actions i))
  have _ (i : N) : CompactSpace (G.toStrategicGame.strategy i) :=
    isCompact_iff_compactSpace.mp (hc i)
  have _ : Nonempty G.toStrategicGame.Profile := ⟨fun i => ⟨_, (hne i).some_mem⟩⟩
  have hcont : Continuous fun σ : G.toStrategicGame.Profile => P (G.profileEquiv σ) := by
    refine hd.continuousOn.comp_continuous ?_ fun σ => (G.profileEquiv σ).property
    exact (PiLp.continuous_toLp 2 E).comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  obtain ⟨σ, hσ⟩ := hP.isGeneralizedOrdinalPotential
    |>.exists_isNashEquilibrium_of_upperSemicontinuous hcont.upperSemicontinuous
  exact ⟨σ, hσ, fun τ hτ => isNashEquilibrium_eq_of_strictConcaveOn_potential hP hconc hd hτ hσ⟩

end ConstrainedGame

end

end GameTheoryLib

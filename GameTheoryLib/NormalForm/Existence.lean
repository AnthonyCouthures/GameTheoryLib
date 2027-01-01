module

public import GameTheoryLib.NormalForm.Constrained
public import GameTheoryLib.NormalForm.MixedStrategy
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import GameTheoryLib.MathlibExtras.KyFan
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Existence of Nash equilibria

A game with finitely many players has a Nash equilibrium if every action set is nonempty, compact
and convex, payoffs are continuous, and the payoff of every player is concave in their own action.
The action spaces have finite dimension.

The mixed strategies on finitely many actions form such a set, and expected payoffs are linear in
the own mixed strategy. So every finite game has a Nash equilibrium in mixed strategies.

The first result follows from Ky Fan's inequality for the sum of the gains of all players from their
own deviations. If this sum is at most zero for all deviations, then no player gains from deviating
alone. Up to a term that does not depend on the deviations, this sum is the function `ρ` of Rosen
(1965), equation (2.2). Rosen applies Kakutani's theorem to it. Here Ky Fan's inequality is enough.
-/

namespace GameTheoryLib

public section

open Convexity Function MathlibExtras Set

namespace ConstrainedGame

/-- A concave game with continuous payoffs and nonempty compact action sets has a Nash equilibrium.
The actions can be in spaces of infinite dimension. Payoffs only have to be concave and continuous
for feasible actions.

Reference: Rosen, *Existence and Uniqueness of Equilibrium Points for Concave N-Person Games*
(1965), Theorem 1, in finite dimension and for action sets that are independent of each other. Rosen
also allows constraints that couple the actions of the players. -/
theorem exists_isNashEquilibrium_of_concaveOn {N : Type*} [Finite N] [DecidableEq N]
    {E : N → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalAddGroup (E i)]
    [∀ i, ContinuousSMul ℝ (E i)]
    {G : ConstrainedGame N E ℝ} (hne : ∀ i, (G.actions i).Nonempty)
    (hc : ∀ i, IsCompact (G.actions i))
    (hcont : ∀ i, ContinuousOn (fun x => G.payoff x i) (univ.pi G.actions))
    (hconc : ∀ x ∈ univ.pi G.actions, ∀ i, ConcaveOn ℝ (G.actions i) (G.ownPayoff x i)) :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ := by
  let := Fintype.ofFinite N
  obtain ⟨x₀, hx₀⟩ := univ_pi_nonempty_iff.mpr hne
  have hv : Convex ℝ (univ.pi G.actions) := convex_pi fun i _ => (hconc x₀ hx₀ i).1
  have hup {x y : ∀ i, E i} (hx : x ∈ univ.pi G.actions) (hy : y ∈ univ.pi G.actions) (i : N) :
      update x i (y i) ∈ univ.pi G.actions := by
    intro j _
    rcases eq_or_ne j i with rfl | hj
    · simpa using hy j (mem_univ j)
    · simpa [hj] using hx j (mem_univ j)
  obtain ⟨x, hx, h⟩ := exists_forall_nonpos_of_quasiconcaveOn ⟨x₀, hx₀⟩ (isCompact_univ_pi hc)
    (ψ := fun x y => ∑ i, (G.ownPayoff x i (y i) - G.payoff x i))
    (fun y hy => continuousOn_finsetSum _ fun i _ => ((hcont i).comp
      (continuous_id.update i continuous_const).continuousOn fun x hx => hup hx hy i).sub
        (hcont i))
    (fun x hx => by
      refine ConcaveOn.quasiconcaveOn ⟨hv, fun y hy z hz a b ha hb hab => ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h₁ := (hconc x hx i).2 (hy i (mem_univ i)) (hz i (mem_univ i)) ha hb hab
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h₁ ⊢
      linear_combination h₁ - hab * G.payoff x i)
    (fun x _ => by simp [ownPayoff])
  refine ⟨fun i => ⟨x i, hx i (mem_univ i)⟩, fun i ⟨a, ha⟩ => ?_⟩
  -- Only player `i` deviates.
  have h₁ := h (update x i a) fun j _ => by
    rcases eq_or_ne j i with rfl | hj
    · simpa using ha
    · simpa [hj] using hx j (mem_univ j)
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [ownPayoff, hj]) (by simp), update_self] at h₁
  have h₂ : (fun j => (StrategicGame.deviate (G := G.toStrategicGame)
      (fun j => ⟨x j, hx j (mem_univ j)⟩) i ⟨a, ha⟩ j).val) = update x i a := by
    ext1 j
    exact apply_update (fun j (y : G.actions j) => y.val) _ i _ j
  change G.payoff _ i ≤ G.payoff x i
  rw [h₂]
  exact sub_nonpos.mp h₁

end ConstrainedGame

namespace StrategicGame

/-- **Nash's theorem.** Every game with finitely many players and finitely many actions for each of
them has a Nash equilibrium in mixed strategies.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 5.10. -/
theorem exists_isNashEquilibrium_mixedExtension {N : Type*} [Fintype N] [DecidableEq N]
    (G : StrategicGame N ℝ) [∀ i, Finite (G.strategy i)] [∀ i, Nonempty (G.strategy i)] :
    ∃ μ, G.mixedExtension.IsNashEquilibrium μ := by
  let (i : N) := Fintype.ofFinite (G.strategy i)
  -- Describe mixed strategies by their weights.
  let H : ConstrainedGame N (fun i => G.strategy i → ℝ) ℝ :=
    { actions := fun i => range fun p : MixedStrategy (G.strategy i) => ⇑p.weights
      payoff := fun x i => ∑ a : G.Profile, (∏ j, x j (a j)) * G.payoff a i }
  have hH (μ : G.mixedExtension.Profile) (i : N) :
      H.payoff (fun j => ⇑(μ j).weights) i = G.expectedPayoff μ i :=
    (G.expectedPayoff_eq_sum μ i).symm
  have hconc (x : ∀ i, G.strategy i → ℝ) (i : N) :
      ConcaveOn ℝ (H.actions i) (H.ownPayoff x i) := by
    refine ⟨convex_range_weights _, fun y _ z _ a b _ _ _ => le_of_eq ?_⟩
    have hprod (c : G.strategy i → ℝ) (s : G.Profile) :
        ∏ j, update x i c j (s j) = c (s i) * ∏ j ∈ Finset.univ.erase i, x j (s j) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
      exact congrArg _ (Finset.prod_congr rfl fun j hj => by
        rw [update_of_ne (Finset.ne_of_mem_erase hj)])
    simp only [ConstrainedGame.ownPayoff, H, hprod, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun s _ => by ring
  obtain ⟨σ, hσ⟩ := H.exists_isNashEquilibrium_of_concaveOn (fun i => range_nonempty _)
    (fun i => isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous)
    (fun i => Continuous.continuousOn (by dsimp only [H]; fun_prop)) fun x _ => hconc x
  choose μ hμ using fun i => (σ i).property
  obtain rfl : σ = fun i => ⟨_, μ i, rfl⟩ := funext fun i => Subtype.ext (hμ i).symm
  refine ⟨μ, fun i p => ?_⟩
  have h := hσ i ⟨_, p, rfl⟩
  have hdev : (fun j => (deviate (G := H.toStrategicGame) (fun i => ⟨_, μ i, rfl⟩) i
      ⟨_, p, rfl⟩ j).val) = fun j => ⇑(deviate (G := G.mixedExtension) μ i p j).weights := by
    ext1 j
    exact (apply_update (fun j (y : H.actions j) => y.val) _ i _ j).trans
      (apply_update (fun j (q : MixedStrategy (G.strategy j)) => ⇑q.weights) μ i p j).symm
  change H.payoff _ i ≤ H.payoff (fun j => ⇑(μ j).weights) i at h
  rw [hdev, hH, hH] at h
  exact h

end StrategicGame

end

end GameTheoryLib

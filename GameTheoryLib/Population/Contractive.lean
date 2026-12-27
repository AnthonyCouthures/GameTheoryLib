module

public import GameTheoryLib.Population.Stability

import GameTheoryLib.MathlibExtras.MonotoneVI
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equilibria of contractive games

A contractive game with continuous payoffs has a Nash equilibrium, and its equilibria form a convex
set. The proof of existence does not need a fixed-point theorem. The negative payoffs form a
monotone field on the simplex, so its variational inequality has a solution.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped RealInnerProductSpace Topology

variable {A : Type*} [Finite A] {G : PopulationGame A} {x y : MixedStrategy A}

/-- A mixture of two Nash equilibria of a contractive game is a Nash equilibrium.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.9. -/
theorem IsContractive.isNashEquilibrium_mix (h : G.IsContractive)
    (hG : ∀ a, Continuous fun x => G.payoff x a) (hx : G.IsNashEquilibrium x)
    (hy : G.IsNashEquilibrium y) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    G.IsNashEquilibrium (mix x y s) := by
  rw [h.isNashEquilibrium_iff hG] at hx hy ⊢
  intro z
  have h₁ : G.groupPayoff (mix x y s) z =
      (1 - s) * G.groupPayoff x z + s * G.groupPayoff y z := iConvexComb_mix x y hs _
  rw [h₁]
  linarith [mul_le_mul_of_nonneg_left (hx z) (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left (hy z) hs.1]

/-- A contractive game with continuous payoffs has a Nash equilibrium.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.4, which refers to an argument of Minty. -/
theorem IsContractive.exists_isNashEquilibrium [Nonempty A] (h : G.IsContractive)
    (hG : ∀ a, Continuous fun x => G.payoff x a) : ∃ x, G.IsNashEquilibrium x := by
  let := Fintype.ofFinite A
  -- Represent the states as points of Euclidean space.
  let e (x : MixedStrategy A) : EuclideanSpace ℝ A := WithLp.toLp 2 fun a => x.weights a
  have he : Topology.IsInducing e :=
    (PiLp.homeomorph 2 fun _ : A => ℝ).symm.isInducing.comp
      (StdSimplex.isEmbedding_toFun_comp_weights ℝ A).isInducing
  have hinj : Function.Injective e := fun x y hxy => StdSimplex.weights_inj.mp
    (Finsupp.ext fun a => congrArg (fun v : EuclideanSpace ℝ A => v a) hxy)
  have : Nonempty (MixedStrategy A) := ⟨.single (Classical.arbitrary A)⟩
  let F (v : EuclideanSpace ℝ A) : EuclideanSpace ℝ A :=
    WithLp.toLp 2 fun a => -G.payoff (Function.invFun e v) a
  have hF (x : MixedStrategy A) : F (e x) = WithLp.toLp 2 fun a => -G.payoff x a := by
    simp only [F, Function.leftInverse_invFun hinj x]
  have hinner (x y z : MixedStrategy A) :
      ⟪F (e x), e y - e z⟫ = G.groupPayoff z x - G.groupPayoff y x := by
    rw [hF, groupPayoff_eq_sum, groupPayoff_eq_sum, ← Finset.sum_sub_distrib, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (y.weights a - z.weights a) * -G.payoff x a = _
    ring
  have hcont : ContinuousOn F (range e) := by
    rintro _ ⟨x, rfl⟩
    rw [ContinuousWithinAt, ← he.map_nhds_eq, tendsto_map'_iff]
    have hc : Continuous (F ∘ e) := by
      simp only [Function.comp_def, hF]
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => (hG a).neg)
    exact hc.tendsto x
  have hconv : Convex ℝ (range e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b ha hb hab
    refine ⟨mix x y b, ?_⟩
    ext i
    change (mix x y b).weights i = a * x.weights i + b * y.weights i
    rw [weights_mix x y ⟨hb, by linarith⟩, ← hab]
    ring
  have hmono : StronglyMonotoneOn (range e) F 0 := by
    rw [stronglyMonotoneOn_zero_iff]
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [inner_sub_left, hinner, hinner]
    linarith [h x y]
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := exists_solvesVI_of_monotone (range_nonempty e)
    (isCompact_range he.continuous) hconv hcont hmono
  refine ⟨p, fun y => ?_⟩
  have h₁ := hp (e y) ⟨y, rfl⟩
  rw [hinner] at h₁
  exact sub_nonneg.mp h₁

omit [Finite A] in
/-- A strictly contractive game is contractive. -/
theorem IsStrictlyContractive.isContractive (h : G.IsStrictlyContractive) : G.IsContractive := by
  intro x y
  by_cases hxy : x = y
  · rw [hxy]
  · exact (h x y hxy).le

/-- A strictly contractive game with continuous payoffs has exactly one Nash equilibrium.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.4. -/
theorem IsStrictlyContractive.existsUnique_isNashEquilibrium [Nonempty A]
    (h : G.IsStrictlyContractive) (hG : ∀ a, Continuous fun x => G.payoff x a) :
    ∃! x, G.IsNashEquilibrium x := by
  obtain ⟨x, hx⟩ := h.isContractive.exists_isNashEquilibrium hG
  exact ⟨x, hx, fun _ hy => (h.isGloballyEvolutionarilyStable hx).eq_of_isNashEquilibrium hy⟩

end

end GameTheoryLib.PopulationGame

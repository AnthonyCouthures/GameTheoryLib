module

public import GameTheoryLib.Information.Teams.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function

import GameTheoryLib.MathlibExtras.FirstOrder
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Radner optimality for decentralized teams

Private observations evaluate each rule linearly. Convex state costs therefore
give a jointly convex expected cost. With a derivative at the candidate,
unilateral tests suffice even on the boundary of the policy constraints.
-/

namespace GameTheoryLib.StaticTeam

public section

open Convexity MathlibExtras

variable {N Ω : Type*} {Y E : N → Type*} (T : StaticTeam N Ω Y E)

private theorem average_mix (γ δ : ∀ i, Y i → E i) (a b : ℝ) :
    a • T.expectedCost γ + b • T.expectedCost δ =
      ∑ ω ∈ T.prior.weights.support, T.prior.weights ω *
        (a • T.cost ω (T.actionsAt γ ω) + b • T.cost ω (T.actionsAt δ ω)) := by
  simp only [expectedCost, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib, mul_add, mul_left_comm]

section Convexity

variable [∀ i, AddCommMonoid (E i)] [∀ i, Module ℝ (E i)]

/-- Convex constraints on whole rules give a convex feasible product. -/
theorem convex_feasible (hc : ∀ i, Convex ℝ (T.admissible i)) : Convex ℝ T.feasible :=
  fun _ hx _ hy _ _ ha hb hab i => hc i (hx i) (hy i) ha hb hab

/-- Only states in the support of the prior need jointly convex costs. -/
theorem convexOn_expectedCost
    (hc : ∀ ω ∈ T.prior.weights.support, ConvexOn ℝ Set.univ (T.cost ω)) :
    ConvexOn ℝ Set.univ T.expectedCost := by
  refine ⟨convex_univ, fun γ _ δ _ a b ha hb hab => ?_⟩
  rw [T.average_mix, expectedCost, iConvexComb_eq_sum]
  exact Finset.sum_le_sum fun ω hω => mul_le_mul_of_nonneg_left
    ((hc ω hω).2 (Set.mem_univ (T.actionsAt γ ω)) (Set.mem_univ (T.actionsAt δ ω)) ha hb hab)
    (T.prior.weights_nonneg ω)

/-- Strict convexity lifts to all policies if every signal is observed in
some state of positive mass. Otherwise distinct rules can agree almost surely.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), Theorem 2.6.2. -/
theorem strictConvexOn_expectedCost
    (hc : ∀ ω ∈ T.prior.weights.support, StrictConvexOn ℝ Set.univ (T.cost ω))
    (hs : ∀ i y, ∃ ω ∈ T.prior.weights.support, T.signal i ω = y) :
    StrictConvexOn ℝ Set.univ T.expectedCost := by
  refine ⟨convex_univ, fun γ _ δ _ hne a b ha hb hab => ?_⟩
  rw [T.average_mix, expectedCost, iConvexComb_eq_sum]
  refine Finset.sum_lt_sum (fun ω hω => mul_le_mul_of_nonneg_left
    ((hc ω hω).convexOn.2 (Set.mem_univ (T.actionsAt γ ω))
      (Set.mem_univ (T.actionsAt δ ω)) ha.le hb.le hab) (T.prior.weights_nonneg ω)) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hi
  obtain ⟨ω, hω, he⟩ := hs i y
  have hdiff : T.actionsAt γ ω ≠ T.actionsAt δ ω := by
    intro h
    exact hy (by simpa only [actionsAt, he] using congrFun h i)
  exact ⟨ω, hω, mul_lt_mul_of_pos_left
    ((hc ω hω).2 (Set.mem_univ _) (Set.mem_univ _) hdiff ha hb hab)
    ((T.prior.weights_nonneg ω).lt_of_ne (Finsupp.mem_support_iff.mp hω).symm)⟩

end Convexity

variable [Finite N] [∀ i, Finite (Y i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {γ : ∀ i, Y i → E i}

/-- Differentiability at the realized actions suffices to differentiate
the finite expectation at the proposed profile. -/
theorem differentiableAt_expectedCost
    (hd : ∀ ω ∈ T.prior.weights.support, DifferentiableAt ℝ (T.cost ω) (T.actionsAt γ ω)) :
    DifferentiableAt ℝ T.expectedCost γ := by
  let := Fintype.ofFinite N
  let : ∀ i, Fintype (Y i) := fun i => Fintype.ofFinite (Y i)
  unfold expectedCost
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  apply DifferentiableAt.fun_sum (A := fun ω δ => T.prior.weights ω * T.cost ω (T.actionsAt δ ω))
  intro ω hω
  apply DifferentiableAt.const_mul
  have he : DifferentiableAt ℝ (fun δ => T.actionsAt δ ω) γ := by
    unfold actionsAt
    fun_prop
  exact (hd ω hω).comp γ he

/-- Finite-signal Radner optimality. A jointly convex expected cost with
a Fréchet derivative within the feasible product at the candidate has the
same person-by-person and global minimizers there. This constrained version
uses feasible directional inequalities, including at boundary points.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013),
§2.6.1, Lemma 2.6.1 and Theorem 2.6.3. -/
theorem isPersonByPersonOptimal_iff_isTeamOptimal [DecidableEq N]
    (hc : ConvexOn ℝ T.feasible T.expectedCost)
    (hd : DifferentiableWithinAt ℝ T.expectedCost T.feasible γ) :
    T.IsPersonByPersonOptimal γ ↔ T.IsTeamOptimal γ := by
  refine ⟨fun h => ⟨h.1, ?_⟩, IsTeamOptimal.isPersonByPersonOptimal⟩
  let : ∀ i, Fintype (Y i) := fun i => Fintype.ofFinite (Y i)
  exact isMinOn_of_coordinatewise (S := T.admissible) hc h.1 hd h.2

end

end GameTheoryLib.StaticTeam

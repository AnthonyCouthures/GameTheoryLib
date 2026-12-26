module

public import GameTheoryLib.Information.Experiments.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Posterior beliefs

After the signal of an experiment, Bayes' rule turns the prior into a posterior belief about the
state. The posterior beliefs average to the prior. Conversely, every way to write the prior as an
average of finitely many beliefs comes from an experiment.
-/

namespace GameTheoryLib.Experiment

@[expose] public section

open Convexity MathlibExtras

variable {Ω S : Type*} {μ : StdSimplex ℝ Ω} {P : Experiment Ω S} {q : S → StdSimplex ℝ Ω}

/-- The belief `q s` follows from the prior `μ` and the signal `s` by Bayes' rule. If the signal has
probability zero, every belief is allowed.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Section I. -/
def IsPosterior (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) (q : S → StdSimplex ℝ Ω) : Prop :=
  ∀ s (f : Ω → ℝ), (μ.iConvexComb P).weights s * (q s).iConvexComb f =
    μ.iConvexComb fun ω => (P ω).weights s * f ω

/-- There are posterior beliefs for every prior and every experiment. -/
theorem exists_isPosterior (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) :
    ∃ q, IsPosterior μ P q := by
  choose q hq using fun s =>
    exists_mul_iConvexComb_eq μ (L := fun ω => (P ω).weights s) fun ω => (P ω).weights_nonneg s
  exact ⟨q, fun s f => by rw [weights_iConvexComb_apply, hq]⟩

/-- Averages over the state and then the signal are sums over the signals that can occur. -/
theorem iConvexComb_iConvexComb_eq_sum (μ : StdSimplex ℝ Ω) (P : Experiment Ω S)
    (f : Ω → S → ℝ) : (μ.iConvexComb fun ω => (P ω).iConvexComb (f ω)) =
      ∑ s ∈ (μ.iConvexComb P).weights.support,
        μ.iConvexComb fun ω => (P ω).weights s * f ω s := by
  rw [← iConvexComb_finsetSum]
  refine iConvexComb_congr fun ω hω => ?_
  rw [iConvexComb_eq_sum]
  refine Finsupp.sum_of_support_subset _ (fun s hs => ?_) _ fun _ _ => zero_smul _ _
  rw [Finsupp.mem_support_iff] at hs ⊢
  rw [weights_iConvexComb_apply]
  have hpos : 0 < μ.weights ω * (P ω).weights s :=
    mul_pos ((μ.weights_nonneg ω).lt_of_ne' hω) (((P ω).weights_nonneg s).lt_of_ne' hs)
  refine (hpos.trans_le ?_).ne'
  rw [iConvexComb_eq_sum]
  exact Finset.single_le_sum (f := fun ω => μ.weights ω • (P ω).weights s)
    (fun ω' _ => mul_nonneg (μ.weights_nonneg ω') ((P ω').weights_nonneg s))
    (Finsupp.mem_support_iff.mpr hω)

/-- To average over the state and then the signal, one can average over the signal and then the
posterior belief. -/
theorem IsPosterior.iConvexComb_iConvexComb (hq : IsPosterior μ P q) (f : Ω → S → ℝ) :
    ((μ.iConvexComb P).iConvexComb fun s => (q s).iConvexComb fun ω => f ω s) =
      μ.iConvexComb fun ω => (P ω).iConvexComb (f ω) := by
  rw [iConvexComb_iConvexComb_eq_sum μ P f, iConvexComb_eq_sum (μ.iConvexComb P)]
  exact Finset.sum_congr rfl fun s _ => hq s fun ω => f ω s

/-- The posterior beliefs average to the prior.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Section I. -/
theorem IsPosterior.iConvexComb_eq (hq : IsPosterior μ P q) :
    (μ.iConvexComb P).iConvexComb q = μ := by
  classical
  ext ω
  rw [weights_iConvexComb_apply]
  simpa only [iConvexComb_ite, mul_one, iConvexComb_const] using
    hq.iConvexComb_iConvexComb fun ω' _ => if ω' = ω then 1 else 0

/-- Every way to write the prior as an average of beliefs comes from an experiment. Its signals are
the posterior beliefs, and `τ` is their law.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1. -/
theorem exists_isPosterior_id [Finite Ω] (τ : StdSimplex ℝ (StdSimplex ℝ Ω)) :
    ∃ P : Experiment Ω (StdSimplex ℝ Ω),
      τ.sConvexComb.iConvexComb P = τ ∧ IsPosterior τ.sConvexComb P id := by
  classical
  let := Fintype.ofFinite Ω
  choose P hP using fun ω =>
    exists_mul_iConvexComb_eq τ (L := fun q => q.weights ω) fun q => q.weights_nonneg ω
  have hw (ω : Ω) (q : StdSimplex ℝ Ω) :
      τ.sConvexComb.weights ω * (P ω).weights q = τ.weights q * q.weights ω := by
    have h := hP ω fun q' => if q' = q then 1 else 0
    have h₁ : (fun q' : StdSimplex ℝ Ω => q'.weights ω * if q' = q then 1 else 0) =
        fun q' => if q' = q then q.weights ω else 0 := by
      ext q'
      split_ifs with hq <;> simp [hq]
    rw [h₁, iConvexComb_ite, iConvexComb_ite, mul_one] at h
    rw [← h, ← iConvexComb_id, weights_iConvexComb_apply]
    rfl
  have hlaw (q : StdSimplex ℝ Ω) (f : Ω → ℝ) :
      (τ.sConvexComb.iConvexComb fun ω => (P ω).weights q * f ω) =
        τ.weights q * q.iConvexComb f := by
    simp_rw [iConvexComb_eq_univ_sum, ← mul_assoc, hw, mul_assoc, ← Finset.mul_sum]
  have h₁ : τ.sConvexComb.iConvexComb P = τ := by
    ext q
    rw [weights_iConvexComb_apply]
    simpa using hlaw q fun _ => 1
  exact ⟨P, h₁, fun q f => by rw [h₁, hlaw, id]⟩

end

end GameTheoryLib.Experiment

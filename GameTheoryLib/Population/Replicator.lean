module

public import GameTheoryLib.MathlibExtras.RelativeEntropy
public import GameTheoryLib.Population.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The replicator dynamics

The share of an action grows at a rate equal to the difference between its payoff and the average
payoff. Actions that nobody uses never appear, and the others never vanish in finite time. Nash
equilibria are rest points. Conversely, if all actions are in use and the state converges, then the
limit is a Nash equilibrium. If matched agents always receive the same payoff, then the average
payoff never decreases. The relative entropy of a state `p` with respect to the current state
changes at the rate of the average payoff minus the payoff of `p`.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*}

/-- The path `x` follows the replicator dynamics from time `0` on: the growth rate of every share is
the payoff of its action minus the average payoff.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Example
13.6 and equation (13.8). -/
@[expose] def IsReplicatorSolution (G : PopulationGame A) (x : ℝ → MixedStrategy A) : Prop :=
  ∀ t, 0 ≤ t → ∀ a, HasDerivWithinAt (fun s => (x s).weights a)
    ((x t).weights a * (G.payoff (x t) a - G.groupPayoff (x t) (x t))) (Ici 0) t

variable {G : PopulationGame A} {x : ℝ → MixedStrategy A} {t : ℝ}

/-- A function on `[0, ∞)` whose derivative is never negative is monotone. -/
private theorem monotoneOn_Ici {f f' : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t) (hf' : ∀ t, 0 ≤ t → 0 ≤ f' t) :
    MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun t ht => (hf t ht).continuousWithinAt) (f' := f') (fun t ht => ?_) fun t ht => ?_
  all_goals rw [interior_Ici] at ht
  · rw [interior_Ici]
    exact (hf t ht.le).mono Ioi_subset_Ici_self
  · exact hf' t ht.le

/-- If the growth rate of a nonnegative function is at least `c`, then the function grows at least
exponentially with the rate `c`. -/
private theorem mul_exp_le {f g : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f t * g t) (Ici 0) t) (hf₀ : ∀ t, 0 ≤ t → 0 ≤ f t)
    (hg : ∀ t, 0 ≤ t → c ≤ g t) (ht : 0 ≤ t) : f 0 * Real.exp (c * t) ≤ f t := by
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt (fun s => f s * Real.exp (-(c * s)))
      (f s * Real.exp (-(c * s)) * (g s - c)) (Ici 0) s := by
    have h₁ : HasDerivAt (fun s => Real.exp (-(c * s))) (Real.exp (-(c * s)) * -c) s := by
      simpa using (((hasDerivAt_id s).const_mul c).neg).exp
    exact ((hf s hs).mul h₁.hasDerivWithinAt).congr_deriv (by ring)
  have h₁ := monotoneOn_Ici hd (fun s hs => mul_nonneg
    (mul_nonneg (hf₀ s hs) (Real.exp_pos _).le) (sub_nonneg.mpr (hg s hs))) self_mem_Ici ht ht
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at h₁
  calc f 0 * Real.exp (c * t) ≤ f t * Real.exp (-(c * t)) * Real.exp (c * t) :=
        mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
    _ = f t := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

namespace IsReplicatorSolution

/-- The dynamics do not depend on time, so a later part of a solution is a solution. -/
theorem shift (h : G.IsReplicatorSolution x) {T : ℝ} (hT : 0 ≤ T) :
    G.IsReplicatorSolution fun t => x (t + T) := by
  intro t ht a
  have h₁ := h (t + T) (add_nonneg ht hT) a
  have h₂ := h₁.scomp t (((hasDerivAt_id t).add_const T).hasDerivWithinAt (s := Ici 0))
    fun s (hs : 0 ≤ s) => add_nonneg hs hT
  exact h₂.congr_deriv (one_smul ℝ _)

/-- The shares are continuous in time. -/
theorem continuousOn_weights (h : G.IsReplicatorSolution x) (a : A) :
    ContinuousOn (fun t => (x t).weights a) (Ici 0) :=
  fun t ht => (h t ht a).continuousWithinAt

/-- Along the replicator dynamics, the relative entropy of `p` changes at the rate of the average
payoff minus the payoff of `p`.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.5.1. -/
theorem hasDerivWithinAt_relEntropy [Fintype A]
    (h : G.IsReplicatorSolution x) {p : MixedStrategy A} (ht : 0 ≤ t)
    (hp : ∀ a, 0 < p.weights a → 0 < (x t).weights a) :
    HasDerivWithinAt (fun s => relEntropy p (x s))
      (G.groupPayoff (x t) (x t) - G.groupPayoff p (x t)) (Ici 0) t := by
  have hsum : G.groupPayoff (x t) (x t) - G.groupPayoff p (x t) =
      ∑ a, p.weights a * (G.groupPayoff (x t) (x t) - G.payoff (x t) a) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype,
      one_mul, ← groupPayoff_eq_sum]
  rw [hsum]
  refine HasDerivWithinAt.fun_sum fun a _ => ?_
  rcases (p.weights_nonneg a).eq_or_lt with ha | ha
  · simp only [← ha, zero_mul]
    exact hasDerivWithinAt_const _ _ _
  · have hx := hp a ha
    have h₁ := ((hasDerivWithinAt_const t (Ici 0) (p.weights a)).fun_div (h t ht a) hx.ne').log
      (div_pos ha hx).ne'
    refine (h₁.const_mul (p.weights a)).congr_deriv ?_
    have h₂ := hx.ne'
    have h₃ := ha.ne'
    field_simp
    ring

/-- An action that is in use cannot earn more than the average payoff by a fixed amount forever. -/
theorem exists_payoff_sub_lt (h : G.IsReplicatorSolution x) {a : A} (ha : 0 < (x 0).weights a)
    {c : ℝ} (hc : 0 < c) :
    ∃ t, 0 ≤ t ∧ G.payoff (x t) a - G.groupPayoff (x t) (x t) < c := by
  by_contra! hge
  -- Otherwise the share of `a` would grow exponentially.
  have hinf : Tendsto (fun t => (x 0).weights a * Real.exp (c * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).const_mul_atTop ha
  obtain ⟨t, ht, ht₀⟩ := ((hinf.eventually_gt_atTop 1).and (eventually_ge_atTop 0)).exists
  have hle := mul_exp_le (fun s hs => h s hs a) (fun s _ => (x s).weights_nonneg a) hge ht₀
  exact absurd (hle.trans ((x t).weights_apply_le_one a)) (not_le.mpr ht)

section Finite

variable [Finite A] (hG : ∀ a, Continuous fun x => G.payoff x a)

include hG

private theorem exists_abs_sub_le :
    ∃ C, ∀ x a, |G.payoff x a - G.groupPayoff x x| ≤ C := by
  have hc (a : A) : Continuous fun x => |G.payoff x a - G.groupPayoff x x| :=
    (continuous_payoff_sub_groupPayoff hG a).abs
  choose C hC using fun a => (isCompact_range (hc a)).bddAbove
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  exact ⟨D, fun x a => (hC a ⟨x, rfl⟩).trans (hD ⟨a, rfl⟩)⟩

/-- An action that is in use at time `0` never disappears.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.5.1.3, for all imitative dynamics. -/
theorem weights_pos (h : G.IsReplicatorSolution x) {a : A} (ha : 0 < (x 0).weights a)
    (ht : 0 ≤ t) : 0 < (x t).weights a := by
  obtain ⟨C, hC⟩ := exists_abs_sub_le hG
  exact (mul_pos ha (Real.exp_pos _)).trans_le (mul_exp_le (c := -C) (fun s hs => h s hs a)
    (fun s _ => (x s).weights_nonneg a) (fun s _ => (abs_le.mp (hC (x s) a)).1) ht)

/-- An action that is not in use at time `0` never appears.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.5.1.3, for all imitative dynamics. -/
theorem weights_eq_zero (h : G.IsReplicatorSolution x) {a : A} (ha : (x 0).weights a = 0)
    (ht : 0 ≤ t) : (x t).weights a = 0 := by
  obtain ⟨C, hC⟩ := exists_abs_sub_le hG
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt
      (fun s => -((x s).weights a * Real.exp (-(C * s))))
      ((x s).weights a * Real.exp (-(C * s)) *
        (C - (G.payoff (x s) a - G.groupPayoff (x s) (x s)))) (Ici 0) s := by
    have h₁ : HasDerivAt (fun s => Real.exp (-(C * s))) (Real.exp (-(C * s)) * -C) s := by
      simpa using (((hasDerivAt_id s).const_mul C).neg).exp
    exact ((h s hs a).mul h₁.hasDerivWithinAt).neg.congr_deriv (by ring)
  have h₁ := monotoneOn_Ici hd (fun s _ => mul_nonneg
    (mul_nonneg ((x s).weights_nonneg a) (Real.exp_pos _).le)
    (sub_nonneg.mpr (abs_le.mp (hC (x s) a)).2)) self_mem_Ici ht ht
  simp only [ha, zero_mul, neg_zero] at h₁
  refine le_antisymm ?_ ((x t).weights_nonneg a)
  exact nonpos_of_mul_nonpos_left (neg_nonneg.mp h₁) (Real.exp_pos _)

/-- If every action is in use at time `0` and the state converges, then the limit is a Nash
equilibrium.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.5.1.3, for all imitative dynamics. -/
theorem isNashEquilibrium_of_tendsto (h : G.IsReplicatorSolution x)
    (hx : ∀ a, 0 < (x 0).weights a) {p : MixedStrategy A} (hp : Tendsto x atTop (𝓝 p)) :
    G.IsNashEquilibrium p := by
  rw [isNashEquilibrium_iff_forall_payoff_le]
  by_contra! hne
  obtain ⟨a, ha⟩ := hne
  obtain ⟨c, hc₀, hc⟩ := exists_between (sub_pos.mpr ha)
  have hlim : Tendsto (fun t => G.payoff (x t) a - G.groupPayoff (x t) (x t)) atTop
      (𝓝 (G.payoff p a - G.groupPayoff p p)) :=
    ((continuous_payoff_sub_groupPayoff hG a).tendsto p).comp hp
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hlim.eventually_const_lt hc).and (eventually_ge_atTop (0 : ℝ)))
  have hT₀ : 0 ≤ T := (hT T le_rfl).2
  obtain ⟨t, ht, hlt⟩ := (h.shift hT₀).exists_payoff_sub_lt (a := a)
    (h.weights_pos hG (hx a) (add_nonneg le_rfl hT₀)) hc₀
  exact absurd (hT (t + T) (le_add_of_nonneg_left ht)).1 (not_lt.mpr hlt.le)

end Finite

/-- Suppose that two matched agents always receive the same payoff. Then the average payoff never
decreases along the replicator dynamics.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Lemma 13.1
and Example 13.15. The lemma covers all potential games and all dynamics with positive correlation,
and the potential increases strictly except at rest. -/
theorem monotoneOn_groupPayoff_matching [Finite A] {u : A → A → ℝ} (hu : ∀ a b, u a b = u b a)
    (h : (matching u).IsReplicatorSolution x) :
    MonotoneOn (fun t => (matching u).groupPayoff (x t) (x t)) (Ici 0) := by
  let := Fintype.ofFinite A
  have hF (t : ℝ) (a : A) : (matching u).payoff (x t) a = ∑ b, (x t).weights b * u a b :=
    iConvexComb_eq_univ_sum _ _
  let d (t : ℝ) (a : A) : ℝ := (x t).weights a *
    ((matching u).payoff (x t) a - (matching u).groupPayoff (x t) (x t))
  refine monotoneOn_Ici (f' := fun t => 2 * ∑ a, (x t).weights a *
    ((matching u).payoff (x t) a - (matching u).groupPayoff (x t) (x t)) ^ 2) (fun t ht => ?_)
    fun t _ => mul_nonneg zero_le_two (Finset.sum_nonneg fun a _ =>
      mul_nonneg ((x t).weights_nonneg a) (sq_nonneg _))
  have hd (a : A) : HasDerivWithinAt (fun s => (matching u).payoff (x s) a)
      (∑ b, d t b * u a b) (Ici 0) t := by
    simp only [hF]
    exact HasDerivWithinAt.fun_sum fun b _ => (h t ht b).mul_const (u a b)
  have hsum : HasDerivWithinAt (fun s => (matching u).groupPayoff (x s) (x s))
      (∑ a, (d t a * (matching u).payoff (x t) a + (x t).weights a * ∑ b, d t b * u a b))
      (Ici 0) t := by
    simp only [groupPayoff_eq_sum]
    exact HasDerivWithinAt.fun_sum fun a _ => by
      simpa only [d, groupPayoff_eq_sum] using (h t ht a).fun_mul (hd a)
  refine hsum.congr_deriv ?_
  -- Both parts of the derivative agree, because the payoffs are symmetric.
  have hsymm : ∑ a, (x t).weights a * ∑ b, d t b * u a b =
      ∑ a, d t a * (matching u).payoff (x t) a := by
    simp only [hF, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hu b a]
    ring
  have hzero : ∑ a, d t a = 0 := by
    simp only [d, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, StdSimplex.total_of_fintype,
      one_mul, ← groupPayoff_eq_sum, sub_self]
  have hsq : ∑ a, (x t).weights a *
      ((matching u).payoff (x t) a - (matching u).groupPayoff (x t) (x t)) ^ 2 =
        ∑ a, d t a * (matching u).payoff (x t) a -
          (∑ a, d t a) * (matching u).groupPayoff (x t) (x t) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [Finset.sum_add_distrib, hsymm, hsq, hzero]
  ring

end IsReplicatorSolution

/-- A constant path follows the replicator dynamics if and only if all actions in use earn the
average payoff.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.5.1.3, for all imitative dynamics. -/
theorem isReplicatorSolution_const_iff {p : MixedStrategy A} :
    G.IsReplicatorSolution (fun _ => p) ↔
      ∀ a ∈ p.weights.support, G.payoff p a = G.groupPayoff p p := by
  constructor
  · intro h a ha
    have h₁ := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (h 0 le_rfl a)
      (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (p.weights a))
    exact sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (Finsupp.mem_support_iff.mp ha))
  · intro h t _ a
    refine (hasDerivWithinAt_const t (Ici 0) (p.weights a)).congr_deriv ?_
    by_cases ha : a ∈ p.weights.support
    · rw [h a ha, sub_self, mul_zero]
    · rw [Finsupp.notMem_support_iff.mp ha, zero_mul]

/-- Every Nash equilibrium is a rest point of the replicator dynamics. -/
theorem IsNashEquilibrium.isReplicatorSolution {p : MixedStrategy A} (h : G.IsNashEquilibrium p) :
    G.IsReplicatorSolution fun _ => p :=
  isReplicatorSolution_const_iff.mpr fun _ ha => h.payoff_eq ha

end

end GameTheoryLib.PopulationGame

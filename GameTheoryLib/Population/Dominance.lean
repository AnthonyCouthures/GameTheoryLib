module

public import GameTheoryLib.Population.Replicator

import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dominated actions and the replicator dynamics

Suppose that a group with fixed shares always earns more than an action, and that the actions of
the group are in use at time `0`. Then the other action disappears in the long run. If all actions
are in use at time `0`, the same holds for the actions that are removed by iterated elimination:
once some actions have almost disappeared, it is enough to compare payoffs in the states without
them.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*}

/-- The actions in the set can be removed one after the other. Each of them earns less than some
mixture `q` of actions, in every state without the actions that were removed before. -/
inductive IsEliminated (G : PopulationGame A) : Set A → Prop
  /-- At the start, no action is removed. -/
  | empty : G.IsEliminated ∅
  /-- Remove an action that is strictly dominated in the states without the actions in `S`. -/
  | insert {S : Set A} {a : A} (q : MixedStrategy A) (hS : G.IsEliminated S)
      (h : ∀ y : MixedStrategy A, (∀ b ∈ S, y.weights b = 0) →
        G.payoff y a < G.groupPayoff q y) : G.IsEliminated (insert a S)

variable [Finite A] {G : PopulationGame A} {x : ℝ → MixedStrategy A}

namespace IsReplicatorSolution

/-- If a mixture `q` of actions in use earns more than the action `a` by a fixed amount from some
time on, then the share of `a` converges to zero. -/
theorem tendsto_weights_zero_of_eventually (hG : ∀ a, Continuous fun x => G.payoff x a)
    (h : G.IsReplicatorSolution x) {a : A} {q : MixedStrategy A}
    (hq : ∀ b, 0 < q.weights b → 0 < (x 0).weights b) {c : ℝ} (hc : 0 < c)
    (hle : ∀ᶠ t in atTop, c ≤ G.groupPayoff q (x t) - G.payoff (x t) a) :
    Tendsto (fun t => (x t).weights a) atTop (𝓝 0) := by
  let := Fintype.ofFinite A
  rcases ((x 0).weights_nonneg a).eq_or_lt with ha | ha
  · exact tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun t ht =>
      (h.weights_eq_zero hG ha.symm ht).symm)
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hle.and (eventually_ge_atTop (0 : ℝ)))
  have hT₀ : 0 ≤ T := (hT T le_rfl).2
  have hat (t : ℝ) (ht : 0 ≤ t) : 0 < (x t).weights a := h.weights_pos hG ha ht
  have hqt (t : ℝ) (ht : 0 ≤ t) (b : A) (hb : 0 < q.weights b) : 0 < (x t).weights b :=
    h.weights_pos hG (hq b hb) ht
  -- The logarithm of the share plus the relative entropy of `q` decreases at least at the rate `c`.
  let f (t : ℝ) : ℝ := Real.log ((x t).weights a) + relEntropy q (x t) + c * t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt f
      (G.payoff (x t) a - G.groupPayoff q (x t) + c) (Ici 0) t := by
    refine ((((h t ht a).log (hat t ht).ne').add (h.hasDerivWithinAt_relEntropy ht
      (hqt t ht))).add ((hasDerivAt_id t).const_mul c).hasDerivWithinAt).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ (hat t ht).ne']
    ring
  have hanti : AntitoneOn f (Ici T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T)
      (f' := fun t => G.payoff (x t) a - G.groupPayoff q (x t) + c)
      (fun t ht => (hd t (hT₀.trans ht)).continuousWithinAt.mono (Ici_subset_Ici.mpr hT₀))
      (fun t ht => ?_) fun t ht => ?_
    all_goals rw [interior_Ici] at ht
    · rw [interior_Ici]
      exact (hd t (hT₀.trans ht.le)).mono
        (Ioi_subset_Ici_self.trans (Ici_subset_Ici.mpr hT₀))
    · linarith [(hT t ht.le).1]
  have hbound (t : ℝ) (ht : T ≤ t) : (x t).weights a ≤ Real.exp (f T) * Real.exp (-(c * t)) := by
    have h₁ : f t ≤ f T := hanti self_mem_Ici ht ht
    have h₂ := relEntropy_nonneg (hqt t (hT₀.trans ht))
    rw [← Real.exp_add, ← Real.log_le_iff_le_exp (hat t (hT₀.trans ht))]
    simp only [f] at h₁ ⊢
    linarith
  have hlim : Tendsto (fun t => Real.exp (f T) * Real.exp (-(c * t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hc)).const_mul (Real.exp (f T))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun t => (x t).weights_nonneg a)
    ((eventually_ge_atTop T).mono hbound)

/-- If all actions are in use at time `0`, then the shares of the actions that are removed by
iterated elimination converge to zero.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.8.1, where an action has to be dominated by another action. -/
theorem tendsto_weights_zero_of_isEliminated (hG : ∀ a, Continuous fun x => G.payoff x a)
    (h : G.IsReplicatorSolution x) (hx : ∀ a, 0 < (x 0).weights a) {S : Set A}
    (hS : G.IsEliminated S) : ∀ a ∈ S, Tendsto (fun t => (x t).weights a) atTop (𝓝 0) := by
  classical
  let := Fintype.ofFinite A
  induction hS with
  | empty => exact fun a ha => absurd ha (notMem_empty a)
  | @insert S a q _ hq ih =>
    rintro b (rfl | hb)
    swap
    · exact ih b hb
    -- The advantage of `q` plus the total share of `S` is at least some `c > 0`.
    let m (y : MixedStrategy A) : ℝ := ∑ s, if s ∈ S then y.weights s else 0
    let g (y : MixedStrategy A) : ℝ := max (G.groupPayoff q y - G.payoff y b) 0 + m y
    have hm (y : MixedStrategy A) : 0 ≤ m y := Finset.sum_nonneg fun s _ => by
      split_ifs
      exacts [y.weights_nonneg s, le_rfl]
    have hpos (y : MixedStrategy A) : 0 < g y := by
      rcases (hm y).eq_or_lt with hy | hy
      · refine add_pos_of_pos_of_nonneg (lt_max_of_lt_left (sub_pos.mpr (hq y fun s hs => ?_)))
          (hm y)
        have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => by
          split_ifs
          exacts [y.weights_nonneg s, le_rfl]).mp hy.symm s (Finset.mem_univ s)
        rwa [ite_eq_left hs] at h₁
      · exact add_pos_of_nonneg_of_pos (le_max_right _ _) hy
    have hgp : Continuous fun y => G.groupPayoff q y := by
      simp only [groupPayoff_eq_sum]
      exact continuous_finsetSum _ fun s _ => continuous_const.mul (hG s)
    have hmc : Continuous m := continuous_finsetSum _ fun s _ => by
      split_ifs
      exacts [StdSimplex.continuous_weights_apply ℝ s, continuous_const]
    have hgc : Continuous g := ((hgp.sub (hG b)).max continuous_const).add hmc
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn ⟨x 0, mem_univ _⟩ hgc.continuousOn
    have hmx : Tendsto (fun t => m (x t)) atTop (𝓝 0) := by
      have h₁ : ∑ _s : A, (0 : ℝ) = 0 := Finset.sum_const_zero
      rw [← h₁]
      refine tendsto_finsetSum _ fun s _ => ?_
      by_cases hs : s ∈ S
      · simpa [hs] using ih s hs
      · simp [hs]
    refine h.tendsto_weights_zero_of_eventually (q := q) hG (fun s _ => hx s)
      (half_pos (hpos y₀)) ?_
    filter_upwards [hmx.eventually_lt_const (half_pos (hpos y₀))] with t ht
    have h₁ : g y₀ ≤ g (x t) := hy₀ (mem_univ _)
    have h₂ : g y₀ / 2 < max (G.groupPayoff q (x t) - G.payoff (x t) b) 0 := by
      simp only [g] at h₁ ht ⊢
      linarith
    exact ((lt_max_iff.mp h₂).resolve_right (not_lt.mpr (half_pos (hpos y₀)).le)).le

/-- If the action `a` always yields less than a mixture `q` of actions that are in use at time `0`,
then the share of `a` converges to zero.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.10, where `q` is a single action and all actions are in use at time `0`. Footnote 39 there refers
to results on mixtures. -/
theorem tendsto_weights_zero (hG : ∀ a, Continuous fun x => G.payoff x a)
    (h : G.IsReplicatorSolution x) {a : A} {q : MixedStrategy A}
    (hq : ∀ b, 0 < q.weights b → 0 < (x 0).weights b)
    (hab : ∀ y, G.payoff y a < G.groupPayoff q y) :
    Tendsto (fun t => (x t).weights a) atTop (𝓝 0) := by
  let := Fintype.ofFinite A
  -- By compactness, the difference of the payoffs is at least some `c > 0`.
  have hgp : Continuous fun y => G.groupPayoff q y := by
    simp only [groupPayoff_eq_sum]
    exact continuous_finsetSum _ fun s _ => continuous_const.mul (hG s)
  obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.exists_isMinOn ⟨x 0, mem_univ _⟩
    (hgp.sub (hG a)).continuousOn
  exact h.tendsto_weights_zero_of_eventually hG hq (sub_pos.mpr (hab y₀))
    (Eventually.of_forall fun t => hy₀ (mem_univ (x t)))

/-- If iterated elimination removes all actions except `b`, and all actions are in use at time `0`,
then in the long run everybody uses `b`. -/
theorem tendsto_single (hG : ∀ a, Continuous fun x => G.payoff x a)
    (h : G.IsReplicatorSolution x) (hx : ∀ a, 0 < (x 0).weights a) {b : A}
    (hb : G.IsEliminated {b}ᶜ) : Tendsto x atTop (𝓝 (.single b)) := by
  classical
  let := Fintype.ofFinite A
  have hzero (a : A) (ha : a ≠ b) : Tendsto (fun t => (x t).weights a) atTop (𝓝 0) :=
    h.tendsto_weights_zero_of_isEliminated hG hx hb a ha
  have hone : Tendsto (fun t => (x t).weights b) atTop (𝓝 1) := by
    have h₁ (t : ℝ) : (x t).weights b = 1 - ∑ a ∈ Finset.univ.erase b, (x t).weights a := by
      rw [← StdSimplex.total_of_fintype (x t), ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
      ring
    simp only [h₁]
    simpa using (tendsto_finsetSum (Finset.univ.erase b) fun a ha =>
      hzero a (Finset.ne_of_mem_erase ha)).const_sub 1
  refine (nhds_basis_weights _).tendsto_right_iff.mpr fun δ hδ => ?_
  refine eventually_all.mpr fun a => ?_
  have hlim : Tendsto (fun t => (x t).weights a) atTop
      (𝓝 ((StdSimplex.single b : MixedStrategy A).weights a)) := by
    by_cases ha : a = b
    · subst ha
      simpa using hone
    · simpa [Finsupp.single_apply, Ne.symm ha] using hzero a ha
  simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp hlim) δ hδ

end IsReplicatorSolution

end

end GameTheoryLib.PopulationGame

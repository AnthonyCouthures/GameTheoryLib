module

public import GameTheoryLib.MeanField.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import GameTheoryLib.MathlibExtras.SimplexProduct
import Mathlib.Algebra.BigOperators.Fin

/-!
# Existence of equilibria in mean field games

A mean field game with finitely many states and actions has an equilibrium if payoffs and
transitions are continuous in the population law. Transitions can depend on the population.

The proof works with action values. The action value is the payoff of an action now if the player
follows the policy `π` later. The difference of the values of two policies is an average of
differences of action values. So a policy is optimal if, at every time and in every state, its mixed
action maximizes the action value. If a policy and the flow that it generates change, the action
values change continuously. So this condition can hold at all times and in all states together.
-/

namespace GameTheoryLib.MeanFieldGame

public section

open Convexity MathlibExtras

variable {T : ℕ} {X A : Type*} (G : MeanFieldGame T X A)

/-- The expected payoff from time `t` on, if the player uses an action in a state at time `t` and
then follows `π`, while the population follows `ν`. -/
noncomputable def actionValue (ν : Flow T X A) (π : Policy T X A) : Fin (T + 1) → X → A → ℝ :=
  Fin.reverseInduction (motive := fun _ => X → A → ℝ)
    (fun x a => G.payoff (Fin.last T) x a (ν (Fin.last T)))
    fun t Q x a => G.payoff t.castSucc x a (ν t.castSucc) +
      (G.transition t x a (ν t.castSucc)).iConvexComb fun y => (π t.succ y).iConvexComb (Q y)

variable {G} {ν : Flow T X A} {π : Policy T X A}

/-- At the last time, the action value is the payoff. -/
@[simp]
theorem actionValue_last (x : X) (a : A) :
    G.actionValue ν π (Fin.last T) x a = G.payoff (Fin.last T) x a (ν (Fin.last T)) := by
  rw [actionValue, Fin.reverseInduction_last]

/-- Before the last time, the action value is the payoff plus the average action value at the next
time. -/
theorem actionValue_castSucc (t : Fin T) (x : X) (a : A) : G.actionValue ν π t.castSucc x a =
    G.payoff t.castSucc x a (ν t.castSucc) + (G.transition t x a (ν t.castSucc)).iConvexComb
      fun y => (π t.succ y).iConvexComb (G.actionValue ν π t.succ y) := by
  rw [actionValue, Fin.reverseInduction_castSucc]

/-- The law of the player at time `t` is the joint law of their state and the action of their
policy. -/
private theorem joint_stateLaw_occupation (π' : Policy T X A) (t : Fin (T + 1)) :
    joint (stateLaw (G.occupation π' ν t)) (π' t) = G.occupation π' ν t := by
  cases t using Fin.cases with
  | zero => rw [occupation_zero, stateLaw_joint]
  | succ t => rw [occupation_succ, stateLaw_joint]

/-- The value of `π'` in terms of the action values of `π`. -/
private theorem value_occupation_eq (π' : Policy T X A) : G.value ν (G.occupation π' ν) =
    (∑ t, (stateLaw (G.occupation π' ν t)).iConvexComb fun x =>
      (π' t x).iConvexComb (G.actionValue ν π t x) -
        (π t x).iConvexComb (G.actionValue ν π t x)) +
      G.initial.iConvexComb fun x => (π 0 x).iConvexComb (G.actionValue ν π 0 x) := by
  let m := G.occupation π' ν
  let V (t : Fin (T + 1)) : ℝ :=
    (stateLaw (m t)).iConvexComb fun x => (π t x).iConvexComb (G.actionValue ν π t x)
  let S (t : Fin (T + 1)) : ℝ := (m t).iConvexComb fun z => G.actionValue ν π t z.1 z.2
  have hS (t : Fin (T + 1)) : S t = (stateLaw (m t)).iConvexComb fun x =>
      (π' t x).iConvexComb (G.actionValue ν π t x) := by
    change (G.occupation π' ν t).iConvexComb _ = _
    rw [← joint_stateLaw_occupation π' t]
    exact iConvexComb_joint _ _ _
  -- At each time, the payoff is the action value minus the value of the next state.
  have hstep (t : Fin T) : ((m t.castSucc).iConvexComb fun z =>
      G.payoff t.castSucc z.1 z.2 (ν t.castSucc)) = S t.castSucc - V t.succ := by
    have hV : V t.succ = (m t.castSucc).iConvexComb fun z =>
        (G.transition t z.1 z.2 (ν t.castSucc)).iConvexComb fun y =>
          (π t.succ y).iConvexComb (G.actionValue ν π t.succ y) := by
      change (stateLaw (G.occupation π' ν t.succ)).iConvexComb _ = _
      rw [occupation_succ, stateLaw_joint, nextState, ← iConvexComb_assoc]
    rw [hV, ← iConvexComb_sub]
    simp only [actionValue_castSucc, add_sub_cancel_right]
  have hV₀ : V 0 = G.initial.iConvexComb fun x => (π 0 x).iConvexComb (G.actionValue ν π 0 x) := by
    change (stateLaw (G.occupation π' ν 0)).iConvexComb _ = _
    rw [occupation_zero, stateLaw_joint]
  have hvalue : G.value ν m = ∑ t, S t - ∑ t : Fin T, V t.succ := by
    rw [value, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := S)]
    simp only [hstep, Finset.sum_sub_distrib, S, actionValue_last]
    ring
  have hsum : (∑ t, (stateLaw (G.occupation π' ν t)).iConvexComb fun x =>
      (π' t x).iConvexComb (G.actionValue ν π t x) -
        (π t x).iConvexComb (G.actionValue ν π t x)) = ∑ t, S t - ∑ t, V t := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ => by rw [iConvexComb_sub, hS]
  rw [← hV₀, hsum, hvalue, Fin.sum_univ_succ (f := V)]
  ring

/-- **Performance difference.** Against a fixed flow of the population, the value of `π'` minus the
value of `π` is a sum over all times. The term at time `t` is an average over the states of a player
who uses `π'`. It compares the mixed actions of `π'` and `π` by the action values of `π`. -/
theorem value_occupation_sub (π' : Policy T X A) :
    G.value ν (G.occupation π' ν) - G.value ν (G.occupation π ν) =
      ∑ t, (stateLaw (G.occupation π' ν t)).iConvexComb fun x =>
        (π' t x).iConvexComb (G.actionValue ν π t x) -
          (π t x).iConvexComb (G.actionValue ν π t x) := by
  rw [value_occupation_eq (π := π) π', value_occupation_eq (π := π) π]
  simp only [sub_self, iConvexComb_const, Finset.sum_const_zero, zero_add, add_sub_cancel_right]

/-- A policy is an equilibrium if, at every time and in every state, no mixed action has a higher
average action value than the one of the policy. States that nobody reaches are included, so this
condition is not necessary. -/
theorem isEquilibrium_of_forall_actionValue_le (h : ∀ t x (q : MixedStrategy A),
    q.iConvexComb (G.actionValue (G.flow π) π t x) ≤
      (π t x).iConvexComb (G.actionValue (G.flow π) π t x)) : G.IsEquilibrium π := by
  intro π'
  have hsub := value_occupation_sub (G := G) (ν := G.flow π) (π := π) π'
  rw [occupation_flow] at hsub
  refine sub_nonpos.mp (hsub.trans_le (Finset.sum_nonpos fun t _ => ?_))
  exact (iConvexComb_mono fun x _ => sub_nonpos.mpr (h t x (π' t x))).trans_eq
    (iConvexComb_const _ (0 : ℝ))

section Continuity

variable [Finite X] [Finite A]

/-- If transitions are continuous in the population law, then the flow of the population is
continuous in the policy. -/
theorem continuous_flow (hP : ∀ t x a, Continuous (G.transition t x a)) : Continuous G.flow := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  have hlaw {Y : Type _} [TopologicalSpace Y] {f : Y → StdSimplex ℝ (X × A)}
      (hf : ∀ z, Continuous fun y => (f y).weights z) : Continuous f :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (X × A)).isInducing.continuous_iff.mpr
      (continuous_pi hf)
  have hπ (t : Fin (T + 1)) (x : X) (a : A) :
      Continuous fun π : Policy T X A => (π t x).weights a :=
    (StdSimplex.continuous_weights_apply ℝ a).comp
      ((continuous_apply x).comp (continuous_apply t))
  refine continuous_pi fun t => ?_
  induction t using Fin.induction with
  | zero =>
    refine hlaw fun ⟨x, a⟩ => ?_
    simp only [flow_zero, joint_weights]
    exact continuous_const.mul (hπ 0 x a)
  | succ t ih =>
    refine hlaw fun ⟨x, a⟩ => ?_
    simp only [flow_succ, joint_weights, nextState, weights_iConvexComb_apply,
      iConvexComb_eq_univ_sum]
    exact (continuous_finsetSum _ fun z _ =>
      ((StdSimplex.continuous_weights_apply ℝ z).comp ih).mul
        ((StdSimplex.continuous_weights_apply ℝ x).comp ((hP t z.1 z.2).comp ih))).mul (hπ _ x a)

variable (hP : ∀ t x a, Continuous (G.transition t x a))
  (hr : ∀ t x a, Continuous (G.payoff t x a))

include hP hr

/-- If payoffs and transitions are continuous in the population law, then the action values against
the flow of a policy are continuous in the policy. -/
theorem continuous_actionValue_flow (t : Fin (T + 1)) (x : X) (a : A) :
    Continuous fun π => G.actionValue (G.flow π) π t x a := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  have hflow (t : Fin (T + 1)) : Continuous fun π => G.flow π t :=
    (continuous_apply t).comp (continuous_flow hP)
  induction t using Fin.reverseInduction generalizing x a with
  | last =>
    simp only [actionValue_last]
    exact (hr _ x a).comp (hflow _)
  | cast t ih =>
    simp only [actionValue_castSucc, iConvexComb_eq_univ_sum]
    exact ((hr _ x a).comp (hflow _)).add (continuous_finsetSum _ fun y _ =>
      ((StdSimplex.continuous_weights_apply ℝ y).comp ((hP t x a).comp (hflow _))).mul
        (continuous_finsetSum _ fun b _ => ((StdSimplex.continuous_weights_apply ℝ b).comp
          ((continuous_apply y).comp (continuous_apply t.succ))).mul (ih y b)))

/-- A mean field game with finitely many states and actions has an equilibrium if payoffs and
transitions are continuous in the population law. Payoffs do not have to be monotone, and
transitions can depend on the population.

Reference: Guo & Laurière, *Optimization Frameworks & Learning Algorithms for Discrete-Time Mean
Field Games* (preprint, arXiv:2611.01754, 2026), Theorem 3.2. The proof there uses Kakutani's
theorem. -/
theorem exists_isEquilibrium [Nonempty A] : ∃ π, G.IsEquilibrium π := by
  -- Every time and state is a player who maximizes the action value.
  obtain ⟨p, hp⟩ := exists_forall_iConvexComb_le (ι := Fin (T + 1) × X) (A := fun _ => A)
    (F := fun p i => G.actionValue (G.flow fun t x => p (t, x)) (fun t x => p (t, x)) i.1 i.2)
    fun i a => (continuous_actionValue_flow hP hr i.1 i.2 a).comp
      (continuous_pi fun t => continuous_pi fun x => continuous_apply (t, x))
  exact ⟨fun t x => p (t, x), isEquilibrium_of_forall_actionValue_le fun t x => hp (t, x)⟩

end Continuity

end

end GameTheoryLib.MeanFieldGame

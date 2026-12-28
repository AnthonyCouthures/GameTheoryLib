module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.MeanField.Basic

/-!
# Flows and policies

A flow is feasible in an environment if its state laws start from the initial
law and follow the transitions. Every policy generates a feasible flow. The
converse also holds: conditioning each joint law on the state gives a policy
that generates the flow. At a state without mass the policy is arbitrary.
Equilibrium is therefore a condition on flows alone.
-/

namespace GameTheoryLib.MeanFieldGame

public section

open Convexity MathlibExtras

variable {T : ℕ} {X A : Type*}

/-- The law of the action given the state, under a joint law. At a state without
mass, this is the law of the action without conditioning. -/
noncomputable def condAction (m : StdSimplex ℝ (X × A)) (x : X) : MixedStrategy A :=
  (condOn m (Prod.fst ⁻¹' {x})).map Prod.snd

/-- The weight of a state, as the weight of an event. -/
theorem stateLaw_weights (m : StdSimplex ℝ (X × A)) (x : X) :
    (stateLaw m).weights x = eventWeight m (Prod.fst ⁻¹' {x}) := by
  classical
  rw [← iConvexComb_weights_single, stateLaw, iConvexComb_map, eventWeight]
  refine iConvexComb_congr fun z _ => ?_
  simp [Finsupp.single_apply, Set.indicator_apply]

/-- A joint law is recovered from its state law and the actions given the state. -/
@[simp] theorem joint_condAction (m : StdSimplex ℝ (X × A)) :
    joint (stateLaw m) (condAction m) = m := by
  classical
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun ⟨x, a⟩ => ?_)
  rw [joint_weights, stateLaw_weights, ← iConvexComb_weights_single (condAction m x),
    condAction, iConvexComb_map, eventWeight_mul_iConvexComb_condOn,
    ← iConvexComb_weights_single m]
  refine iConvexComb_congr fun ⟨y, b⟩ _ => ?_
  by_cases h : y = x <;> simp [Finsupp.single_apply, h]

/-- At a state with mass, the policy is determined by the joint law. -/
theorem condAction_joint {μ : StdSimplex ℝ X} (κ : X → MixedStrategy A) {x : X}
    (hx : μ.weights x ≠ 0) : condAction (joint μ κ) x = κ x := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  have h := joint_weights (stateLaw (joint μ κ)) (condAction (joint μ κ)) x a
  rw [joint_condAction, joint_weights, stateLaw_joint] at h
  exact (mul_left_cancel₀ hx h).symm

variable (G : MeanFieldGame T X A)

/-- The flows of a single player while the population follows `ν`. A published discounted
version is equation (2) of Geist et al., *Concave Utility Reinforcement Learning: the
Mean-Field Game Viewpoint* (2022).

Reference: Guo & Laurière, *Optimization Frameworks & Learning Algorithms for
Discrete-Time Mean Field Games* (preprint, arXiv:2611.01754, 2026), constraints of the
linear program (3.3)–(3.4). -/
@[expose] def feasibleFlows (ν : Flow T X A) : Set (Flow T X A) :=
  {m | stateLaw (m 0) = G.initial ∧
    ∀ t : Fin T, stateLaw (m t.succ) = G.nextState t (ν t.castSucc) (m t.castSucc)}

variable {G} {π : Policy T X A} {ν m : Flow T X A} {ε : ℝ}

/-- The flow of a policy is feasible. -/
theorem occupation_mem_feasibleFlows : G.occupation π ν ∈ G.feasibleFlows ν :=
  ⟨by rw [occupation_zero, stateLaw_joint], fun t => by rw [occupation_succ, stateLaw_joint]⟩

/-- Conditioning on the state turns a feasible flow into a policy that generates it. -/
theorem occupation_condAction (h : m ∈ G.feasibleFlows ν) :
    G.occupation (fun t => condAction (m t)) ν = m := by
  funext t
  induction t using Fin.induction with
  | zero => rw [occupation_zero, ← h.1, joint_condAction]
  | succ t ih => rw [occupation_succ, ih, ← h.2 t, joint_condAction]

/-- The feasible flows are exactly the flows of policies. -/
theorem mem_feasibleFlows_iff : m ∈ G.feasibleFlows ν ↔ ∃ π, G.occupation π ν = m :=
  ⟨fun h => ⟨_, occupation_condAction h⟩, by rintro ⟨π, rfl⟩; exact occupation_mem_feasibleFlows⟩

/-- The flows that are feasible in their own environment are the population flows. -/
theorem self_mem_feasibleFlows_iff : m ∈ G.feasibleFlows m ↔ ∃ π, G.flow π = m := by
  constructor
  · intro h
    refine ⟨fun t => condAction (m t), ?_⟩
    funext t
    induction t using Fin.induction with
    | zero => rw [flow_zero, ← h.1, joint_condAction]
    | succ t ih => rw [flow_succ, ih, ← h.2 t, joint_condAction]
  · rintro ⟨π, rfl⟩
    simpa only [occupation_flow] using
      occupation_mem_feasibleFlows (G := G) (π := π) (ν := G.flow π)

/-- The joint law at each time consists of the state law and the policy. -/
theorem joint_stateLaw_flow (t : Fin (T + 1)) :
    joint (stateLaw (G.flow π t)) (π t) = G.flow π t := by
  cases t using Fin.cases with
  | zero => rw [flow_zero, stateLaw_joint]
  | succ t => rw [flow_succ, stateLaw_joint]

/-- Two policies with the same joint law at time `t` agree at each state with mass. -/
theorem policy_eq_of_flow_eq {π' : Policy T X A} {t : Fin (T + 1)}
    (h : G.flow π t = G.flow π' t) {x : X} (hx : (stateLaw (G.flow π t)).weights x ≠ 0) :
    π t x = π' t x := by
  rw [← condAction_joint (π t) hx, joint_stateLaw_flow, h, ← joint_stateLaw_flow t,
    condAction_joint (π' t) (h ▸ hx)]

/-- A policy is an approximate equilibrium when its flow is approximately the best
feasible flow in its own environment. -/
theorem isApproxEquilibrium_iff_flow : G.IsApproxEquilibrium ε π ↔
    ∀ m ∈ G.feasibleFlows (G.flow π), G.value (G.flow π) m ≤ G.value (G.flow π) (G.flow π) + ε := by
  simp only [IsApproxEquilibrium, mem_feasibleFlows_iff, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- Equilibrium depends on a policy only through its flow. -/
theorem isEquilibrium_iff_flow : G.IsEquilibrium π ↔
    ∀ m ∈ G.feasibleFlows (G.flow π), G.value (G.flow π) m ≤ G.value (G.flow π) (G.flow π) := by
  simp only [← isApproxEquilibrium_zero_iff, isApproxEquilibrium_iff_flow, add_zero]

/-- In a decoupled game, the feasible flows do not depend on the environment. -/
theorem IsDecoupled.feasibleFlows_eq (h : G.IsDecoupled) (ν ν' : Flow T X A) :
    G.feasibleFlows ν = G.feasibleFlows ν' := by
  ext m
  simp only [mem_feasibleFlows_iff, h.occupation_eq]

/-- In a decoupled game, the feasible flows are the population flows. -/
theorem IsDecoupled.mem_feasibleFlows_iff (h : G.IsDecoupled) :
    m ∈ G.feasibleFlows ν ↔ ∃ π, G.flow π = m := by
  simp only [MeanFieldGame.mem_feasibleFlows_iff, h.occupation_eq]

end

end GameTheoryLib.MeanFieldGame

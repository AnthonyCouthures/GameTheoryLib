module

public import GameTheoryLib.MathlibExtras.VariationalInequality
public import GameTheoryLib.MeanField.Flow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Topology

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith

/-!
# Mean field equilibria and variational inequalities

For finite states and actions, list the weights of a flow as one Euclidean
vector. If the transitions do not depend on the population, the vectors of the
population flows form a nonempty convex compact set. A policy is an equilibrium
exactly when its vector solves the variational inequality of the negative
payoffs over this set. The minus sign accounts for payoff maximization.

The payoffs are only defined at laws, so the field is extended by zero to the
other vectors. The variational inequality never evaluates it there.
-/

namespace GameTheoryLib.MeanFieldGame

public section

open Convexity MathlibExtras Set
open scoped RealInnerProductSpace

variable {T : ℕ} {X A : Type*}

/-- The Euclidean space of vectors indexed by time, state and action. -/
abbrev FlowSpace (T : ℕ) (X A : Type*) := EuclideanSpace ℝ (Fin (T + 1) × X × A)

/-- The weights of a flow, listed as one vector. -/
@[expose] noncomputable def toVec (m : Flow T X A) : FlowSpace T X A :=
  WithLp.toLp 2 fun i => (m i.1).weights i.2

@[simp] theorem toVec_apply (m : Flow T X A) (i : Fin (T + 1) × X × A) :
    toVec m i = (m i.1).weights i.2 := rfl

/-- A flow is determined by its weights. -/
theorem toVec_injective : Function.Injective (toVec (T := T) (X := X) (A := A)) := fun _ _ h =>
  funext fun t => StdSimplex.weights_inj.mp <| Finsupp.ext fun z =>
    congrFun (congrArg WithLp.ofLp h) (t, z)

variable (G : MeanFieldGame T X A)

/-- The vectors of the population flows. -/
@[expose] noncomputable def flowSet : Set (FlowSpace T X A) := range fun π => toVec (G.flow π)

/-- The negative payoff of each time, state and action, as a function of the
population flow. It is zero at vectors that are not flows. -/
noncomputable def costField : FlowSpace T X A → FlowSpace T X A :=
  Function.extend toVec
    (fun ν => WithLp.toLp 2 fun i => -G.payoff i.1 i.2.1 i.2.2 (ν i.1)) 0

variable {G}

/-- The vector of a population flow, as a point of the feasible set. -/
@[expose] noncomputable def flowPoint (G : MeanFieldGame T X A) (π : Policy T X A) : G.flowSet :=
  ⟨toVec (G.flow π), π, rfl⟩

@[simp] theorem costField_toVec (ν : Flow T X A) (i : Fin (T + 1) × X × A) :
    G.costField (toVec ν) i = -G.payoff i.1 i.2.1 i.2.2 (ν i.1) := by
  rw [costField, toVec_injective.extend_apply]

/-- In a decoupled game, the feasible set consists of the vectors of feasible flows. -/
theorem IsDecoupled.flowSet_eq (h : G.IsDecoupled) (ν : Flow T X A) :
    G.flowSet = toVec '' G.feasibleFlows ν := by
  ext v
  simp only [flowSet, mem_range, mem_image, h.mem_feasibleFlows_iff]
  constructor
  · rintro ⟨π, rfl⟩
    exact ⟨_, ⟨π, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨π, rfl⟩, rfl⟩
    exact ⟨π, rfl⟩

/-- A population flow exists as soon as there is an action. -/
theorem flowSet_nonempty [Nonempty A] : G.flowSet.Nonempty :=
  ⟨_, fun _ _ => .single (Classical.arbitrary A), rfl⟩

section Fintype

variable [Fintype X] [Fintype A]

/-- The value is minus the inner product of the field and the player's flow. -/
theorem inner_costField (ν m : Flow T X A) :
    ⟪G.costField (toVec ν), toVec m⟫ = -G.value ν m := by
  rw [value, PiLp.inner_apply, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [iConvexComb_eq_sum, Finsupp.sum_fintype]

/-- In a decoupled game, a policy is an approximate equilibrium when no feasible flow
violates its variational inequality by more than `ε`. -/
theorem IsDecoupled.isApproxEquilibrium_iff_inner (h : G.IsDecoupled) {ε : ℝ}
    {π : Policy T X A} : G.IsApproxEquilibrium ε π ↔
      ∀ v ∈ G.flowSet, -ε ≤ ⟪G.costField (toVec (G.flow π)), v - toVec (G.flow π)⟫ := by
  rw [isApproxEquilibrium_iff_flow, h.flowSet_eq (G.flow π), forall_mem_image]
  refine forall₂_congr fun m _ => ?_
  rw [inner_sub_right, inner_costField, inner_costField]
  constructor <;> intro h <;> linarith

/-- In a decoupled game, a policy is an equilibrium exactly when its flow solves the
variational inequality of the negative payoffs over the population flows.

Reference: Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game
Viewpoint* (2022), proof of Theorem 1, for discounted potential games. -/
theorem IsDecoupled.isEquilibrium_iff_solvesVI (h : G.IsDecoupled) {π : Policy T X A} :
    G.IsEquilibrium π ↔ SolvesVI G.flowSet G.costField (G.flowPoint π) := by
  rw [← isApproxEquilibrium_zero_iff, h.isApproxEquilibrium_iff_inner, neg_zero]
  rfl

/-- An equilibrium exists exactly when the variational inequality has a solution. -/
theorem IsDecoupled.exists_isEquilibrium_iff (h : G.IsDecoupled) :
    (∃ π, G.IsEquilibrium π) ↔ ∃ v, SolvesVI G.flowSet G.costField v := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨_, h.isEquilibrium_iff_solvesVI.mp hπ⟩
  · rintro ⟨⟨_, π, rfl⟩, hv⟩
    exact ⟨π, h.isEquilibrium_iff_solvesVI.mpr hv⟩

/-- In a decoupled game, the population flows are the solutions of finitely many linear
equations with nonnegative entries.

Reference: Guo & Laurière, *Optimization Frameworks & Learning Algorithms for
Discrete-Time Mean Field Games* (preprint, arXiv:2611.01754, 2026), constraints of the
linear program (3.3)–(3.4). -/
theorem IsDecoupled.mem_flowSet_iff (h : G.IsDecoupled) (ν : StdSimplex ℝ (X × A))
    {v : FlowSpace T X A} : v ∈ G.flowSet ↔ (∀ i, 0 ≤ v i) ∧
      (∀ x, ∑ a, v (0, x, a) = G.initial.weights x) ∧
      ∀ (t : Fin T) (y : X), ∑ a, v (t.succ, y, a) =
        ∑ z : X × A, v (t.castSucc, z) * (G.transition t z.1 z.2 ν).weights y := by
  have hstate (m : StdSimplex ℝ (X × A)) (x : X) :
      (stateLaw m).weights x = ∑ a, m.weights (x, a) := by
    classical
    rw [stateLaw_weights, eventWeight, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp),
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x (by
      intro y _ hy
      exact Finset.sum_eq_zero fun a _ => by simp [hy]) (by simp)]
    simp
  have hnext (t : Fin T) (m : StdSimplex ℝ (X × A)) (y : X) : (G.nextState t ν m).weights y =
      ∑ z : X × A, m.weights z * (G.transition t z.1 z.2 ν).weights y := by
    rw [nextState, weights_iConvexComb_apply, iConvexComb_eq_sum,
      Finsupp.sum_fintype _ _ (by simp)]
    rfl
  rw [h.flowSet_eq fun _ => ν]
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨fun i => (m i.1).weights_nonneg _, fun x => ?_, fun t y => ?_⟩
    · exact (hstate _ x).symm.trans (by rw [hm.1])
    · exact (hstate _ y).symm.trans (by rw [hm.2 t, hnext])
  · rintro ⟨h0, hinit, hstep⟩
    have htotal (t : Fin (T + 1)) : ∑ z : X × A, v (t, z) = 1 := by
      induction t using Fin.induction with
      | zero =>
        rw [Fintype.sum_prod_type]
        simp only [hinit, StdSimplex.total_of_fintype]
      | succ t ih =>
        rw [Fintype.sum_prod_type]
        simp only [hstep]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one, ih]
    let m : Flow T X A := fun t =>
      { weights := Finsupp.equivFunOnFinite.symm fun z => v (t, z)
        nonneg := fun z => h0 (t, z)
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          exact htotal t }
    refine ⟨m, ⟨?_, fun t => ?_⟩, rfl⟩
    · exact StdSimplex.weights_inj.mp (Finsupp.ext fun x => (hstate _ x).trans (hinit x))
    · exact StdSimplex.weights_inj.mp (Finsupp.ext fun y =>
        (hstate _ y).trans ((hstep t y).trans (hnext t (m t.castSucc) y).symm))

end Fintype

section Finite

variable [Finite X] [Finite A]

/-- In a decoupled game, the population flows form a convex set. -/
theorem IsDecoupled.convex_flowSet (h : G.IsDecoupled) : Convex ℝ G.flowSet := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  intro v hv w hw a b ha hb hab
  obtain ⟨π, _⟩ := id hv
  rw [h.mem_flowSet_iff (G.flow π 0)] at hv hw ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hv.2.1, hw.2.1, hv.2.2, hw.2.2, add_mul, mul_assoc]
  exact ⟨fun i => add_nonneg (mul_nonneg ha (hv.1 i)) (mul_nonneg hb (hw.1 i)),
    fun x => by rw [← add_mul, hab, one_mul], fun _ _ => trivial⟩

/-- In a decoupled game, the population flows form a compact set. -/
theorem IsDecoupled.isCompact_flowSet (h : G.IsDecoupled) : IsCompact G.flowSet := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  rcases G.flowSet.eq_empty_or_nonempty with he | ⟨_, π, _⟩
  · rw [he]
    exact isCompact_empty
  have hbox := (isCompact_univ_pi fun _ : Fin (T + 1) × X × A =>
    isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (PiLp.continuous_toLp 2 fun _ => ℝ)
  refine hbox.of_isClosed_subset ?_ ?_
  · have hset : G.flowSet = {v | ∀ i, 0 ≤ v i} ∩
        ({v | ∀ x, ∑ a, v (0, x, a) = G.initial.weights x} ∩
          {v | ∀ (t : Fin T) (y : X), ∑ a, v (t.succ, y, a) =
            ∑ z : X × A, v (t.castSucc, z) *
              (G.transition t z.1 z.2 (G.flow π 0)).weights y}) :=
      Set.ext fun v => h.mem_flowSet_iff (G.flow π 0)
    rw [hset]
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const).inter
        (isClosed_iInter fun t => isClosed_iInter fun y =>
          isClosed_eq (by fun_prop) (by fun_prop)))
  · rintro _ ⟨π', rfl⟩
    exact ⟨_, fun i _ => ⟨(G.flow π' i.1).weights_nonneg _,
      (G.flow π' i.1).weights_apply_le_one _⟩, rfl⟩

omit [Finite X] [Finite A] in
/-- The weights depend continuously on the flow. -/
theorem continuous_toVec : Continuous (toVec (T := T) (X := X) (A := A)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (StdSimplex.continuous_weights_apply ℝ i.2).comp (continuous_apply i.1))

/-- For finite states and actions, flows and their vectors have the same topology. -/
theorem isInducing_toVec : Topology.IsInducing (toVec (T := T) (X := X) (A := A)) :=
  (continuous_toVec.isClosedEmbedding toVec_injective).isInducing

/-- If the payoffs are continuous in the population law, the cost field is continuous on the
population flows. -/
theorem continuousOn_costField (hc : ∀ t x a, Continuous (G.payoff t x a)) :
    ContinuousOn G.costField G.flowSet := by
  rintro _ ⟨π, rfl⟩
  have h : Continuous fun ν : Flow T X A => G.costField (toVec ν) := by
    refine ((PiLp.continuous_toLp 2 fun _ => ℝ).comp (continuous_pi fun i =>
      ((hc i.1 i.2.1 i.2.2).comp (continuous_apply i.1)).neg)).congr fun ν => ?_
    ext i
    exact (costField_toVec ν i).symm
  refine ContinuousWithinAt.mono ?_ (range_comp_subset_range G.flow toVec)
  rw [ContinuousWithinAt, ← isInducing_toVec.map_nhds_eq]
  exact h.continuousAt

end Finite

end

end GameTheoryLib.MeanFieldGame

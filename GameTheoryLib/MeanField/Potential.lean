module

public import GameTheoryLib.MathlibExtras.Mixture
public import GameTheoryLib.MeanField.Monotone

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Potential mean field games

A potential is a function of the population law whose derivative towards another
law is the average payoff difference between the two laws. The derivative is
one-sided and taken along mixtures of laws, so the potential does not have to be
defined outside the simplex.

If transitions do not depend on the population, a flow that maximizes the total
potential comes from an equilibrium. No concavity is needed. If the potential is
concave, every equilibrium is a maximizer, and the payoffs are monotone.
-/

namespace GameTheoryLib.MeanFieldGame

public section

open Convexity MathlibExtras Set

variable {T : ℕ} {X A : Type*}

variable (G : MeanFieldGame T X A)

/-- The gain at time `t`, in the environment `ν`, from drawing states and actions from `ν'`
instead of `ν`. -/
@[expose] noncomputable def lawGain (t : Fin (T + 1)) (ν ν' : StdSimplex ℝ (X × A)) : ℝ :=
  (ν'.iConvexComb fun z => G.payoff t z.1 z.2 ν) - ν.iConvexComb fun z => G.payoff t z.1 z.2 ν

/-- The derivative of `Φ t` at `ν` towards any law `ν'` is the gain from `ν` to `ν'`. Only
mixtures of laws are used, so `Φ` needs no extension outside the simplex. A published
version is equation (6) of Geist et al., *Concave Utility Reinforcement Learning: the
Mean-Field Game Viewpoint* (2022), for discounted games and a differentiable potential.

Reference: Guo & Laurière, *Optimization Frameworks & Learning Algorithms for
Discrete-Time Mean Field Games* (preprint, arXiv:2611.01754, 2026), Section 2.7, for
differentiable potentials. There, the potential is only for the part of the payoff that depends on
the population, and transitions do not depend on the population. -/
@[expose] def IsPotential (Φ : Fin (T + 1) → StdSimplex ℝ (X × A) → ℝ) : Prop :=
  ∀ t ν ν', HasDerivWithinAt (fun s => Φ t (mix ν ν' s)) (G.lawGain t ν ν') (Icc 0 1) 0

variable {G} {Φ : Fin (T + 1) → StdSimplex ℝ (X × A) → ℝ} {π π' : Policy T X A}
  {ν m m' : Flow T X A}

/-- The gains over all times add up to a difference of values. -/
theorem sum_lawGain (ν m : Flow T X A) :
    ∑ t, G.lawGain t (ν t) (m t) = G.value ν m - G.value ν ν := by
  simp only [lawGain, value, Finset.sum_sub_distrib]

/-- Mixtures of feasible flows are feasible. -/
theorem mix_mem_feasibleFlows (hm : m ∈ G.feasibleFlows ν) (hm' : m' ∈ G.feasibleFlows ν)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (fun t => mix (m t) (m' t) s) ∈ G.feasibleFlows ν := by
  have hstate (p q : StdSimplex ℝ (X × A)) : stateLaw (mix p q s) =
      mix (stateLaw p) (stateLaw q) s := by
    classical
    refine StdSimplex.weights_inj.mp (Finsupp.ext fun x => ?_)
    rw [weights_mix _ _ hs]
    simp only [stateLaw_weights, eventWeight, iConvexComb_mix _ _ hs]
  have hnext (t : Fin T) (p q ν : StdSimplex ℝ (X × A)) : G.nextState t ν (mix p q s) =
      mix (G.nextState t ν p) (G.nextState t ν q) s := by
    refine StdSimplex.weights_inj.mp (Finsupp.ext fun x => ?_)
    rw [weights_mix _ _ hs]
    simp only [nextState, weights_iConvexComb_apply, iConvexComb_mix _ _ hs]
  refine ⟨?_, fun t => ?_⟩
  · refine StdSimplex.weights_inj.mp (Finsupp.ext fun x => ?_)
    rw [hstate, hm.1, hm'.1, weights_mix _ _ hs]
    ring
  · rw [hstate, hm.2, hm'.2, hnext]

/-- In a decoupled potential game, a policy whose flow maximizes the total potential is an
equilibrium. The potential does not have to be concave.

Reference: Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game
Viewpoint* (2022), Theorem 1, for discounted games with a concave potential. -/
theorem IsPotential.isEquilibrium_of_forall_le (hΦ : G.IsPotential Φ) (hG : G.IsDecoupled)
    (h : ∀ π', ∑ t, Φ t (G.flow π' t) ≤ ∑ t, Φ t (G.flow π t)) : G.IsEquilibrium π := by
  rw [isEquilibrium_iff_flow]
  intro m hm
  have hflow : G.flow π ∈ G.feasibleFlows (G.flow π) := self_mem_feasibleFlows_iff.mpr ⟨π, rfl⟩
  have hd := HasDerivWithinAt.fun_sum fun t (_ : t ∈ Finset.univ) => hΦ t (G.flow π t) (m t)
  rw [← sub_nonpos, ← sum_lawGain]
  refine hasDerivWithinAt_le_of_forall hd fun s hs => ?_
  obtain ⟨π', hπ'⟩ := hG.mem_feasibleFlows_iff.mp
    (mix_mem_feasibleFlows hflow hm (Ioc_subset_Icc_self hs))
  simp only [mix_zero, mul_zero, sub_nonpos]
  simpa only [← congrFun hπ'] using h π'

/-- A decoupled potential game with finitely many states and actions and a continuous
potential has an equilibrium. The proof maximizes the potential.

If the payoffs are continuous, no potential is needed for existence: see Theorem 3.2 of Guo &
Laurière, *Optimization Frameworks & Learning Algorithms for Discrete-Time Mean Field Games*
(preprint, arXiv:2611.01754, 2026), which uses Kakutani's theorem. -/
theorem IsPotential.exists_isEquilibrium [Finite X] [Finite A] [Nonempty A]
    (hΦ : G.IsPotential Φ) (hG : G.IsDecoupled) (hc : ∀ t, Continuous (Φ t)) :
    ∃ π, G.IsEquilibrium π := by
  have hemb := (continuous_toVec (T := T) (X := X) (A := A)).isClosedEmbedding toVec_injective
  have hK : IsCompact (range G.flow) := by
    have hpre : range G.flow = toVec ⁻¹' G.flowSet := by
      ext m
      constructor
      · rintro ⟨π, rfl⟩
        exact ⟨π, rfl⟩
      · rintro ⟨π, hπ⟩
        exact ⟨π, toVec_injective hπ⟩
    rw [hpre]
    exact hemb.isCompact_preimage hG.isCompact_flowSet
  obtain ⟨_, ⟨π, rfl⟩, hmax⟩ := hK.exists_isMaxOn
    ⟨_, fun _ _ => .single (Classical.arbitrary A), rfl⟩
    (f := fun m => ∑ t, Φ t (m t))
    (continuous_finsetSum _ fun t _ => (hc t).comp (continuous_apply t)).continuousOn
  exact ⟨π, hΦ.isEquilibrium_of_forall_le hG fun π' => hmax ⟨π', rfl⟩⟩

/-- A concave potential lies below its tangents. -/
theorem IsPotential.sub_le_lawGain (hΦ : G.IsPotential Φ) {t : Fin (T + 1)}
    (hc : IsConcaveOnSimplex (Φ t)) (ν ν' : StdSimplex ℝ (X × A)) :
    Φ t ν' - Φ t ν ≤ G.lawGain t ν ν' := by
  have h := hasDerivWithinAt_le_of_forall (c := -(Φ t ν' - Φ t ν)) (hΦ t ν ν').neg fun s hs => by
    have := hc ν ν' s (Ioc_subset_Icc_self hs)
    simp only [Pi.neg_apply, mix_zero]
    linarith
  linarith

/-- In a decoupled game with a concave potential, the equilibria are exactly the policies
whose flow maximizes the total potential.

Reference: Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game
Viewpoint* (2022), Theorem 1, for discounted games. -/
theorem IsPotential.isEquilibrium_iff (hΦ : G.IsPotential Φ) (hG : G.IsDecoupled)
    (hc : ∀ t, IsConcaveOnSimplex (Φ t)) : G.IsEquilibrium π ↔
      ∀ π', ∑ t, Φ t (G.flow π' t) ≤ ∑ t, Φ t (G.flow π t) := by
  refine ⟨fun h π' => ?_, hΦ.isEquilibrium_of_forall_le hG⟩
  have h1 := h π'
  rw [hG.occupation_eq, ← sub_nonpos, ← sum_lawGain] at h1
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum fun t _ => hΦ.sub_le_lawGain (hc t) _ _).trans h1

/-- A game with a concave potential is monotone. The reference proves an equivalence, and also
a strict version. Only this direction is proved here.

Reference: Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game
Viewpoint* (2022), Property 1, for discounted games. -/
theorem IsPotential.isMonotone (hΦ : G.IsPotential Φ) (hc : ∀ t, IsConcaveOnSimplex (Φ t)) :
    G.IsMonotone := by
  intro t ν ν'
  have h1 := hΦ.sub_le_lawGain (hc t) ν ν'
  have h2 := hΦ.sub_le_lawGain (hc t) ν' ν
  rw [lawGain] at h1 h2
  rw [crossGain, iConvexComb_sub, iConvexComb_sub]
  linarith

end

end GameTheoryLib.MeanFieldGame

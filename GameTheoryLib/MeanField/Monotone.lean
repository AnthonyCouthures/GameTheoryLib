module

public import GameTheoryLib.MeanField.Variational

import GameTheoryLib.MathlibExtras.MonotoneVI
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Monotone mean field games

Let the population law change from `ν'` to `ν`. Payoffs are monotone if, for all
such changes, the average payoff change under `ν` is at most the one under `ν'`.
Crowding costs are an example: they rise where the population goes.

If transitions do not depend on the population, two equilibria of a monotone
game are best replies to each other. A strict inequality at one time makes the
corresponding part of the population law unique at this time. Strictness in the
state law gives a unique state law. Strictness in the joint law gives a unique
joint law, and then the policies agree at each state with mass. They can still
differ at the other states.
-/

namespace GameTheoryLib.MeanFieldGame

public section

open Convexity MathlibExtras

variable {T : ℕ} {X A : Type*} (G : MeanFieldGame T X A)

/-- The average under `ν`, minus the average under `ν'`, of the payoff change at time `t`
when the population law changes from `ν'` to `ν`. -/
@[expose] noncomputable def crossGain (t : Fin (T + 1)) (ν ν' : StdSimplex ℝ (X × A)) : ℝ :=
  (ν.iConvexComb fun z => G.payoff t z.1 z.2 ν - G.payoff t z.1 z.2 ν') -
    ν'.iConvexComb fun z => G.payoff t z.1 z.2 ν - G.payoff t z.1 z.2 ν'

/-- The payoffs are monotone in the sense of Lasry and Lions: the cross gain is never
positive. The reference also asks for decoupled transitions, and for a strict inequality
between distinct laws. The strict inequality fails if payoffs depend on the population
through states only. Section 2.2 of Geist et al., *Concave Utility Reinforcement Learning:
the Mean-Field Game Viewpoint* (2022), has the condition without strictness, as here.

Reference: Guo & Laurière, *Optimization Frameworks & Learning Algorithms for
Discrete-Time Mean Field Games* (preprint, arXiv:2611.01754, 2026), Definition 3.2. -/
@[expose] def IsMonotone : Prop := ∀ t ν ν', G.crossGain t ν ν' ≤ 0

/-- At time `t`, two laws with different images under `s` have a negative cross gain. Take
the state law for `s` if payoffs depend on the population through states only. -/
@[expose] def IsStrictAt {α : Type*} (t : Fin (T + 1)) (s : StdSimplex ℝ (X × A) → α) : Prop :=
  ∀ ν ν', s ν ≠ s ν' → G.crossGain t ν ν' < 0

variable {G} {π π' : Policy T X A}

/-- The cross gains of two flows add up to the difference of four values. -/
theorem sum_crossGain (ν ν' : Flow T X A) : ∑ t, G.crossGain t (ν t) (ν' t) =
    G.value ν ν - G.value ν ν' + (G.value ν' ν' - G.value ν' ν) := by
  simp only [value, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [crossGain, iConvexComb_sub, iConvexComb_sub]
  ring

variable (hG : G.IsDecoupled) (hm : G.IsMonotone) (h : G.IsEquilibrium π)
  (h' : G.IsEquilibrium π')

include hG hm h h'

/-- Between two equilibria of a monotone game, every cross gain is zero. -/
theorem crossGain_eq_zero (t : Fin (T + 1)) : G.crossGain t (G.flow π t) (G.flow π' t) = 0 := by
  have h1 := h π'
  have h2 := h' π
  rw [hG.occupation_eq] at h1 h2
  have hsum := sum_crossGain (G := G) (G.flow π) (G.flow π')
  refine (Finset.sum_eq_zero_iff_of_nonpos fun t _ => hm t _ _).mp ?_ t (Finset.mem_univ t)
  exact le_antisymm (Finset.sum_nonpos fun t _ => hm t _ _) (by linarith)

/-- Two equilibria of a monotone game are best replies to each other. -/
theorem value_eq_of_isMonotone :
    G.value (G.flow π) (G.flow π') = G.value (G.flow π) (G.flow π) := by
  have h1 := h π'
  have h2 := h' π
  rw [hG.occupation_eq] at h1 h2
  have hsum := sum_crossGain (G := G) (G.flow π) (G.flow π')
  simp only [crossGain_eq_zero hG hm h h', Finset.sum_const_zero] at hsum
  linarith

/-- Uniqueness at one time. If the cross gain is strict in `s`, two equilibria have the same
image under `s`. With `s` the identity, this is uniqueness of the joint law. A published
uniqueness theorem for a related finite-state model is Theorem 6 of Gomes, Mohr & Souza,
*Discrete Time, Finite State Space Mean Field Games* (2010).

Reference: Guo & Laurière, *Optimization Frameworks & Learning Algorithms for
Discrete-Time Mean Field Games* (preprint, arXiv:2611.01754, 2026), Theorem 3.3, for
the joint law. The reference adds that the policy is unique if the best reply to the flow is
unique. This is not stated here. -/
theorem eq_of_isStrictAt {α : Type*} {t : Fin (T + 1)} {s : StdSimplex ℝ (X × A) → α}
    (hs : G.IsStrictAt t s) : s (G.flow π t) = s (G.flow π' t) := by
  by_contra hne
  exact (hs _ _ hne).ne (crossGain_eq_zero hG hm h h' t)

/-- If the cross gain is strict in the joint law, the policies of two equilibria agree at each
state with mass. -/
theorem policy_eq_of_isStrictAt {t : Fin (T + 1)} (hs : G.IsStrictAt t id) {x : X}
    (hx : (stateLaw (G.flow π t)).weights x ≠ 0) : π t x = π' t x :=
  policy_eq_of_flow_eq (eq_of_isStrictAt hG hm h h' hs) hx

omit h h'

/-- A decoupled monotone game with finitely many states and actions and continuous payoffs
has an equilibrium. Our proof uses monotonicity instead of a fixed-point theorem.

Existence itself does not need it: Theorem 3.2 of Guo & Laurière, *Optimization Frameworks &
Learning Algorithms for Discrete-Time Mean Field Games* (preprint, arXiv:2611.01754, 2026),
uses only continuous payoffs and transitions, with Kakutani's theorem. -/
theorem exists_isEquilibrium_of_isMonotone [Finite X] [Finite A] [Nonempty A]
    (hc : ∀ t x a, Continuous (G.payoff t x a)) : ∃ π, G.IsEquilibrium π := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  rw [hG.exists_isEquilibrium_iff]
  refine exists_solvesVI_of_monotone flowSet_nonempty hG.isCompact_flowSet hG.convex_flowSet
    (continuousOn_costField hc) (stronglyMonotoneOn_zero_iff.mpr ?_)
  rintro _ ⟨π, rfl⟩ _ ⟨π', rfl⟩
  have hsum := sum_crossGain (G := G) (G.flow π) (G.flow π')
  have hle := Finset.sum_nonpos fun t (_ : t ∈ Finset.univ) => hm t (G.flow π t) (G.flow π' t)
  simp only [inner_sub_left, inner_sub_right, inner_costField]
  linarith

end

end GameTheoryLib.MeanFieldGame

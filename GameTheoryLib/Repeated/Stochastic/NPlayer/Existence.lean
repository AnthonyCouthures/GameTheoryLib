module

public import GameTheoryLib.Repeated.Stochastic.NPlayer.BestResponse

import GameTheoryLib.MathlibExtras.SimplexProduct
import GameTheoryLib.Repeated.Stochastic.NPlayer.Smoothness

/-!
# Existence of Nash policies

Every discounted stochastic game with finitely many players and states, and finite nonempty action
sets, has a Nash policy. Treat each player in each state as a separate agent, whose payoffs are the
action values. These are continuous in the policy, so some policy maximizes all of their averages at
once. The average under the policy itself is the value, so no action improves on it in one step.
-/

namespace GameTheoryLib.StochasticGame

public section

open Convexity MathlibExtras

variable {N S : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Finite S]
  [∀ i, Finite (A i)]

/-- Action values are continuous in the policies of all players. -/
theorem continuous_actionValue (G : StochasticGame N S A) (i : N) (s : S) (a : A i) :
    Continuous fun π : Policy S A => G.actionValue π i s a := by
  let := Fintype.ofFinite S
  let (j : N) := Fintype.ofFinite (A j)
  obtain ⟨R, hR⟩ :=
    (Set.finite_range fun z : S × (∀ j, A j) × N => |G.payoff z.1 z.2.1 z.2.2|).bddAbove
  refine continuous_iff_continuousAt.mpr fun π => ?_
  -- The total distance to `π` over all players and states bounds the change.
  have hσ : Continuous fun ρ : Policy S A => ∑ y, ∑ j, l1Dist (ρ j y) (π j y) :=
    continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun j _ =>
      continuous_l1Dist.comp (f := fun ρ : Policy S A => (ρ j y, π j y))
        ((continuous_apply_apply j y).prodMk continuous_const)
  have hlim := ((hσ.const_mul R).div_const ((1 - G.discount) ^ 2)).tendsto π
  have hπ : R * (∑ y, ∑ j, l1Dist (π j y) (π j y)) / (1 - G.discount) ^ 2 = 0 := by
    simp only [l1Dist, sub_self, abs_zero, Finset.sum_const_zero, mul_zero, zero_div]
  rw [hπ] at hlim
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun ρ => ?_) hlim)
  have hd (y : S) : ∑ j, l1Dist (ρ j y) (π j y) ≤ ∑ y, ∑ j, l1Dist (ρ j y) (π j y) :=
    Finset.single_le_sum (f := fun y => ∑ j, l1Dist (ρ j y) (π j y))
      (fun y _ => Finset.sum_nonneg fun j _ => l1Dist_nonneg _ _) (Finset.mem_univ y)
  rw [Real.dist_eq]
  exact abs_actionValue_sub_actionValue_le (fun s a i => hR ⟨(s, a, i), rfl⟩) hd i s a

/-- **Fink's theorem.** Every discounted stochastic game with finitely many players and states,
and finite nonempty action sets, has a Nash policy: stationary mixed actions from which no player
gains by a change of policy, from any first state. By `isNashPolicy_iff_forall_strategy`,
strategies that depend on the past do not help either.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), §15.3.6, Theorem 15.41. The
historical source is Fink, *Equilibrium in a Stochastic n-Person Game* (1964). -/
theorem exists_isNashPolicy (G : StochasticGame N S A) [∀ i, Nonempty (A i)] :
    ∃ π, G.IsNashPolicy π := by
  obtain ⟨p, hp⟩ := exists_forall_iConvexComb_le (ι := N × S) (A := fun z => A z.1)
    (F := fun p z => G.actionValue (fun i s => p (i, s)) z.1 z.2) fun z a =>
      (G.continuous_actionValue z.1 z.2 a).comp
        (continuous_pi fun i => continuous_pi fun s => continuous_apply (i, s))
  refine ⟨fun i s => p (i, s), isNashPolicy_iff_actionValue_le.mpr fun i s a => ?_⟩
  have h := hp (i, s) (.single a)
  rw [iConvexComb_single] at h
  exact h.trans_eq (G.value_eq_iConvexComb_actionValue _ s i).symm

end

end GameTheoryLib.StochasticGame

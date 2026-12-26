module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Function.DependsOn

import GameTheoryLib.NormalForm.Potential.Constructions
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

/-!
# Exact potentials from interactions within groups of players

Suppose that each set of players has a term that depends only on the actions of its members, and
that a player's payoff is the sum of the terms of the sets that contain them. Then the sum of all
terms is an exact potential. Every exact potential game with finitely many players has this form.
-/

namespace GameTheoryLib.StrategicGame

public section

variable {N U : Type*} [DecidableEq N] [Fintype N] [AddCommGroup U] {G : StrategicGame N U}

/-- If each player's payoff adds the terms of the sets of players that contain them, and each
term depends only on the actions of the members, then the sum of all terms is an exact potential.

Reference: Ui, *A Shapley Value Representation of Potential Games* (February 1999 version),
Theorem 3, equation (10). -/
theorem isExactPotential_sum_interaction {Φ : Finset N → G.Profile → U}
    (hΦ : ∀ S : Finset N, DependsOn (Φ S) S)
    (h : ∀ σ i, G.payoff σ i = ∑ S with i ∈ S, Φ S σ) :
    G.IsExactPotential fun σ => ∑ S, Φ S σ := by
  intro σ i a
  have hout : ∑ S with i ∉ S, Φ S (deviate σ i a) = ∑ S with i ∉ S, Φ S σ := by
    refine Finset.sum_congr rfl fun S hS => hΦ S fun j hj => deviate_of_ne σ a ?_
    rintro rfl
    exact (Finset.mem_filter.mp hS).2 hj
  change ∑ S, Φ S (deviate σ i a) - ∑ S, Φ S σ = _
  rw [h, h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·) fun S =>
    Φ S (deviate σ i a), ← Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·) fun S => Φ S σ,
    hout, add_sub_add_right_eq_sub]

/-- A game with finitely many players has an exact potential if and only if each payoff is a sum,
over the sets of players that contain the player, of terms that depend only on the actions of the
members.

Reference: Ui, *A Shapley Value Representation of Potential Games* (February 1999 version),
Theorem 3. -/
theorem isExactPotentialGame_iff_exists_interaction :
    G.IsExactPotentialGame ↔ ∃ Φ : Finset N → G.Profile → U,
      (∀ S : Finset N, DependsOn (Φ S) S) ∧ ∀ σ i, G.payoff σ i = ∑ S with i ∈ S, Φ S σ := by
  constructor
  · rintro ⟨V, hV⟩
    obtain ⟨Q, hQ, h⟩ := isExactPotential_iff_exists_dummy.mp hV
    -- All players share `V` and the dummy terms, and all but `j` repay the term of `j`.
    refine ⟨fun S σ => (if S = Finset.univ then V σ + ∑ j, Q j σ else 0) -
      ∑ j, if S = Finset.univ.erase j then Q j σ else 0, fun S σ τ hστ => ?_, fun σ i => ?_⟩
    · by_cases hS : S = Finset.univ
      · rw [show σ = τ from funext fun i => hστ i (by simp [hS])]
      · simp only [hS, ite_false]
        refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
        split_ifs with hj
        · have hτ : deviate σ j (τ j) = τ := by
            funext k
            rcases eq_or_ne k j with rfl | hk
            · exact deviate_self σ k (τ k)
            · rw [deviate_of_ne σ (τ j) hk]
              exact hστ k (by simp [hj, hk])
          rw [← hQ j σ (τ j), hτ]
        · rfl
    · rw [h, Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_ite_eq',
        ite_eq_left (show Finset.univ ∈ ({S | i ∈ S} : Finset (Finset N)) by simp)]
      have hj (j : N) : ∑ S : Finset N with i ∈ S,
          (if S = Finset.univ.erase j then Q j σ else 0) = if j = i then 0 else Q j σ := by
        rw [Finset.sum_ite_eq']
        rcases eq_or_ne j i with rfl | hji
        · simp
        · simp [hji, hji.symm]
      rw [Finset.sum_congr rfl fun j _ => hj j,
        ← Finset.add_sum_erase Finset.univ (fun j => Q j σ) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => if j = i then 0 else Q j σ)
          (Finset.mem_univ i), ite_eq_left rfl,
        Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)]
      abel
  · rintro ⟨Φ, hΦ, h⟩
    exact ⟨_, isExactPotential_sum_interaction hΦ h⟩

end

end GameTheoryLib.StrategicGame

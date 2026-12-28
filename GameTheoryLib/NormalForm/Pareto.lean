module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

import Mathlib.Order.Preorder.Finite

/-!
# Pareto optimality

A profile is efficient if no other profile improves one payoff without
reducing another. Maximal payoff vectors exist for finite nonempty profile
spaces, even when the payoffs cannot be added.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*} (G : StrategicGame N U)

/-- Moving from `p` to `q` makes every player weakly better off and some player
strictly better off.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (arXiv v2, 2010), §5.3, eq. (53). -/
def ParetoDominates [Preorder U] (q p : G.Profile) : Prop :=
  (∀ i, G.payoff p i ≤ G.payoff q i) ∧ ∃ i, G.payoff p i < G.payoff q i

/-- No other profile Pareto dominates `p`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (arXiv v2, 2010), Definition 5.3. -/
def IsParetoOptimal [Preorder U] (p : G.Profile) : Prop :=
  ∀ q, ¬ G.ParetoDominates q p

/-- A maximal payoff vector gives a Pareto optimum in any finite nonempty profile space. -/
theorem exists_isParetoOptimal [Preorder U] [Finite G.Profile] [Nonempty G.Profile] :
    ∃ p, G.IsParetoOptimal p := by
  obtain ⟨p, _, hp⟩ := (Set.finite_univ : (Set.univ : Set G.Profile).Finite).exists_maximalFor
    G.payoff _ Set.univ_nonempty
  refine ⟨p, ?_⟩
  rintro q ⟨h, i, hi⟩
  exact hi.not_ge (hp (Set.mem_univ q) h i)

/-- Any maximizer of the sum of payoffs is Pareto optimal. -/
theorem isParetoOptimal_of_max_sum [Fintype N] [AddCommMonoid U] [PartialOrder U]
    [IsOrderedCancelAddMonoid U] {p : G.Profile}
    (h : ∀ q, ∑ i, G.payoff q i ≤ ∑ i, G.payoff p i) : G.IsParetoOptimal p := by
  rintro q ⟨hw, i, hi⟩
  exact (Finset.sum_lt_sum (fun j _ => hw j) ⟨i, Finset.mem_univ i, hi⟩).not_ge (h q)

end

end GameTheoryLib.StrategicGame

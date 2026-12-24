module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Fintype.Defs

import GameTheoryLib.NormalForm.Potential.Exact
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

/-!
# Building exact potential games

An exact potential game is a common payoff plus, for each player, a dummy term
that the player's own action does not affect. This covers payoffs that split into
own-action and dummy terms, and symmetric pairwise interactions. Exact potentials
also survive sums, scaling, and a restriction or relabelling of the actions.
Payoffs take values in an additive commutative group, and no order is used.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*}

section Constructions

variable [DecidableEq N] [AddCommGroup U] {G : StrategicGame N U}

/-- `Φ` is an exact potential if and only if each player's payoff is `Φ` plus a
dummy term, which does not depend on the player's own action.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.20. -/
theorem isExactPotential_iff_exists_dummy {Φ : G.Profile → U} :
    G.IsExactPotential Φ ↔ ∃ Q : N → G.Profile → U,
      (∀ i σ (a : G.strategy i), Q i (deviate σ i a) = Q i σ) ∧
        ∀ σ i, G.payoff σ i = Φ σ + Q i σ := by
  constructor
  · intro h
    refine ⟨fun i σ => G.payoff σ i - Φ σ, fun i σ a => ?_, fun σ i => ?_⟩
    · exact sub_eq_sub_iff_sub_eq_sub.mp (h σ i a).symm
    · rw [add_sub_cancel]
  · rintro ⟨Q, hQ, h⟩ σ i a
    rw [h, h, hQ, add_sub_add_right_eq_sub]

/-- If each payoff is a function of the player's own action plus a dummy term, the
sum of the own-action terms is an exact potential.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.19. -/
theorem isExactPotential_sum_of_separable [Fintype N] (P : ∀ i, G.strategy i → U)
    (Q : N → G.Profile → U) (hQ : ∀ i σ (a : G.strategy i), Q i (deviate σ i a) = Q i σ)
    (h : ∀ σ i, G.payoff σ i = P i (σ i) + Q i σ) :
    G.IsExactPotential fun σ => ∑ i, P i (σ i) := by
  intro σ i a
  rw [h, h, hQ, add_sub_add_right_eq_sub, deviate_self, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), deviate_self]
  intro j _ hj
  rw [deviate_of_ne σ a hj, sub_self]

/-- A game has an exact potential if and only if any two players `i ≠ j` share an
observation `g i j = g j i` such that `i`'s payoff is `g i j` plus a term that `j`'s
action does not affect. The reference proves that such games have an exact potential.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.22. -/
theorem isExactPotentialGame_iff_symmetric_observations :
    G.IsExactPotentialGame ↔ ∃ g Q : N → N → G.Profile → U,
      (∀ i j, i ≠ j → g i j = g j i) ∧
      (∀ i j, i ≠ j → ∀ σ (b : G.strategy j), Q i j (deviate σ j b) = Q i j σ) ∧
        ∀ i j, i ≠ j → ∀ σ, G.payoff σ i = g i j σ + Q i j σ := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨D, hD, h⟩ := isExactPotential_iff_exists_dummy.mp hΦ
    refine ⟨fun i j σ => Φ σ + (D i σ + D j σ), fun _ j σ => -D j σ, fun i j _ => ?_,
      fun i j _ σ b => ?_, fun i j _ σ => ?_⟩
    · exact funext fun σ => congrArg (Φ σ + ·) (add_comm (D i σ) (D j σ))
    · exact congrArg Neg.neg (hD j σ b)
    · change _ = Φ σ + (D i σ + D j σ) + -D j σ
      rw [h, ← add_assoc, add_neg_cancel_right]
  · rintro ⟨g, Q, hg, hQ, h⟩
    rw [isExactPotentialGame_iff_four_cycle]
    intro σ i j hij a b
    have hcomm : deviate (deviate σ i a) j b = deviate (deviate σ j b) i a :=
      Function.update_comm hij a b σ
    have h₁ : Q i j (deviate (deviate σ i a) j b) = Q i j (deviate σ i a) := hQ i j hij _ b
    have h₂ : Q j i (deviate (deviate σ i a) j b) = Q j i (deviate σ j b) := by
      rw [hcomm, hQ j i hij.symm]
    simp only [h i j hij, h j i hij.symm, h₁, h₂, hQ i j hij σ b, hQ j i hij.symm σ a,
      hg j i hij.symm]
    abel

variable {S : N → Type*} {u v : (∀ i, S i) → N → U} {Φ Ψ : (∀ i, S i) → U}

/-- Adding the payoffs of two games on the same actions adds their exact potentials.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.18. -/
theorem IsExactPotential.add (hu : (StrategicGame.mk S u).IsExactPotential Φ)
    (hv : (StrategicGame.mk S v).IsExactPotential Ψ) :
    (StrategicGame.mk S (u + v)).IsExactPotential (Φ + Ψ) := by
  intro σ i a
  have h₁ := hu σ i a
  have h₂ := hv σ i a
  simp only [Pi.add_apply, add_sub_add_comm] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- Scaling all payoffs by the same factor scales an exact potential. The factor can
be zero or negative.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.18. -/
theorem IsExactPotential.smul {R : Type*} [DistribSMul R U] (c : R)
    (hu : (StrategicGame.mk S u).IsExactPotential Φ) :
    (StrategicGame.mk S (c • u)).IsExactPotential (c • Φ) := by
  intro σ i a
  have h := congrArg (c • ·) (hu σ i a)
  simpa only [smul_sub, Pi.smul_apply] using h

/-- Reading each player's action through a map `f i` preserves exact potentials.
Restricting players to subsets of their actions is the case of inclusion maps. -/
theorem IsExactPotential.comap {Φ : G.Profile → U} (hΦ : G.IsExactPotential Φ)
    (f : ∀ i, S i → G.strategy i) :
    (StrategicGame.mk S fun τ => G.payoff fun i => f i (τ i)).IsExactPotential
      fun τ => Φ fun i => f i (τ i) := by
  intro τ i a
  have hu : (fun j => f j (deviate (G := .mk S fun τ => G.payoff fun i => f i (τ i)) τ i a j)) =
      deviate (fun j => f j (τ j)) i (f i a) :=
    funext (Function.apply_update f τ i a)
  simp only [hu]
  exact hΦ _ i (f i a)

end Constructions

section PairwiseInteraction

variable [Fintype N] [LinearOrder N] [AddCommGroup U]

/-- Separate the pairs that contain `k` from a sum over unordered pairs. -/
private theorem sum_lt_eq_add {w : N → N → U} (hw : ∀ i j, i ≠ j → w i j = w j i) (k : N) :
    ∑ i, ∑ j with j < i, w i j = ∑ j ∈ Finset.univ.erase k, w k j +
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k with j < i, w i j := by
  have hk : ∑ j with j < k, w k j =
      ∑ j ∈ Finset.univ.erase k, if j < k then w k j else 0 := by
    rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ite_eq_right (lt_irrefl k), zero_add]
  have hi : ∑ i ∈ Finset.univ.erase k, ∑ j with j < i, w i j =
      ∑ i ∈ Finset.univ.erase k, ((if k < i then w k i else 0) +
        ∑ j ∈ Finset.univ.erase k with j < i, w i j) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), ← Finset.sum_filter,
      hw i k (Finset.ne_of_mem_erase hi)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk, hi, Finset.sum_add_distrib,
    ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rcases (Finset.ne_of_mem_erase hj).lt_or_gt with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]

/-- Suppose each payoff adds up symmetric interactions with every other player and an
own-action term. Counting each pair once gives an exact potential. The order on the
players only selects one representative of each pair.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.21 and
Remark 2.6. -/
theorem isExactPotential_of_symmetric_interactions {G : StrategicGame N U}
    (w : ∀ i j, G.strategy i → G.strategy j → U) (P : ∀ i, G.strategy i → U)
    (hw : ∀ i j, i ≠ j → ∀ x y, w i j x y = w j i y x)
    (h : ∀ σ i, G.payoff σ i = ∑ j ∈ Finset.univ.erase i, w i j (σ i) (σ j) + P i (σ i)) :
    G.IsExactPotential fun σ =>
      ∑ i, ∑ j with j < i, w i j (σ i) (σ j) + ∑ i, P i (σ i) := by
  intro σ k a
  have hsum (τ : G.Profile) := sum_lt_eq_add (w := fun i j => w i j (τ i) (τ j))
    (fun i j hij => hw i j hij _ _) k
  have hrest : ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k with j < i,
        w i j (deviate σ k a i) (deviate σ k a j) =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k with j < i, w i j (σ i) (σ j) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [deviate_of_ne σ a (Finset.ne_of_mem_erase hi),
      deviate_of_ne σ a (Finset.ne_of_mem_erase (Finset.mem_filter.mp hj).1)]
  have hown : ∑ i ∈ Finset.univ.erase k, P i (deviate σ k a i) =
      ∑ i ∈ Finset.univ.erase k, P i (σ i) :=
    Finset.sum_congr rfl fun i hi => by rw [deviate_of_ne σ a (Finset.ne_of_mem_erase hi)]
  simp only [hsum, hrest, h]
  rw [← Finset.add_sum_erase _ (fun i => P i (deviate σ k a i)) (Finset.mem_univ k),
    ← Finset.add_sum_erase _ (fun i => P i (σ i)) (Finset.mem_univ k), hown]
  abel

end PairwiseInteraction

end

end GameTheoryLib.StrategicGame

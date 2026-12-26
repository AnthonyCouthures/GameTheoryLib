module

public import GameTheoryLib.Coalitional.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Topology.Order.Compact

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Group

/-!
# Imputations and the core

A payoff vector shares the worth of the set of all players. It is an imputation if every
player receives at least what they are worth alone, and it lies in the core if every
coalition receives at least its worth.

The core is defined here by these inequalities. Some authors define it as the set of
undominated imputations, which can be larger for general games. See
`GameTheoryLib.Coalitional.Domination`.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N U : Type*} [Fintype N]

section Defs

variable [AddCommMonoid U] [LE U] (G : CoalitionalGame N U)

/-- The payoff vectors that share the worth of all players and give each player at least
what they are worth alone.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 17.16, for the
coalition of all players. -/
@[expose]
def imputations : Set (N → U) :=
  {x | ∑ i, x i = G.worth Finset.univ ∧ ∀ i, G.worth {i} ≤ x i}

/-- The payoff vectors that share the worth of all players and give each coalition at least
its own worth. Bondareva (1963) defines the core as the set of undominated imputations. The two
definitions agree under the assumption of `mem_core_iff_not_dominates`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.2. -/
@[expose]
def core : Set (N → U) :=
  {x | ∑ i, x i = G.worth Finset.univ ∧ ∀ S, G.worth S ≤ ∑ i ∈ S, x i}

variable {G} {x : N → U}

/-- Membership in the set of imputations, by definition. -/
theorem mem_imputations :
    x ∈ G.imputations ↔ ∑ i, x i = G.worth Finset.univ ∧ ∀ i, G.worth {i} ≤ x i := Iff.rfl

/-- Membership in the core, by definition. -/
theorem mem_core :
    x ∈ G.core ↔ ∑ i, x i = G.worth Finset.univ ∧ ∀ S, G.worth S ≤ ∑ i ∈ S, x i := Iff.rfl

/-- Every payoff vector in the core is an imputation. -/
theorem core_subset_imputations : G.core ⊆ G.imputations :=
  fun x hx => ⟨hx.1, fun i => (hx.2 {i}).trans_eq (Finset.sum_singleton x i)⟩

end Defs

/-- A game has an imputation if and only if all players together are worth at least the sum
of what they are worth alone. -/
theorem imputations_nonempty_iff [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
    {G : CoalitionalGame N U} :
    G.imputations.Nonempty ↔ ∑ i, G.worth {i} ≤ G.worth Finset.univ := by
  classical
  constructor
  · rintro ⟨x, hx, h⟩
    exact (Finset.sum_le_sum fun i _ => h i).trans_eq hx
  · intro h
    rcases isEmpty_or_nonempty N with hN | ⟨⟨j⟩⟩
    · exact ⟨0, by simp [Finset.univ_eq_empty], fun i => hN.elim i⟩
    · -- Player `j` receives the whole surplus.
      refine ⟨fun i => G.worth {i} +
        (Pi.single j (G.worth Finset.univ - ∑ k, G.worth {k}) : N → U) i, ?_, fun i => ?_⟩
      · rw [Finset.sum_add_distrib, Finset.sum_pi_single', ite_eq_left (Finset.mem_univ j),
          add_sub_cancel]
      · have hs : (0 : N → U) ≤ Pi.single j (G.worth Finset.univ - ∑ k, G.worth {k}) :=
          Pi.single_nonneg.mpr (sub_nonneg.mpr h)
        exact le_add_of_nonneg_right (hs i)

/-- The core is convex. By definition it is an intersection of finitely many half-spaces, as the
cited theorem says.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.3. -/
theorem convex_core {K : Type*} [Semiring K] [PartialOrder K] [AddCommMonoid U] [PartialOrder U]
    [IsOrderedAddMonoid U] [Module K U] [PosSMulMono K U] (G : CoalitionalGame N U) :
    Convex K G.core := by
  intro x hx y hy a b ha hb hab
  have hsum (S : Finset N) :
      ∑ i ∈ S, (a • x + b • y) i = a • ∑ i ∈ S, x i + b • ∑ i ∈ S, y i := by
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, Finset.smul_sum]
  have hworth (S : Finset N) : a • G.worth S + b • G.worth S = G.worth S := by
    rw [← add_smul, hab, one_smul]
  refine ⟨by rw [hsum, hx.1, hy.1, hworth], fun S => ?_⟩
  rw [hsum, ← hworth S]
  exact add_le_add (smul_le_smul_of_nonneg_left (hx.2 S) ha)
    (smul_le_smul_of_nonneg_left (hy.2 S) hb)

/-- The core is compact, for example if the payoffs are real.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.3. -/
theorem isCompact_core [AddCommGroup U] [LinearOrder U] [IsOrderedAddMonoid U]
    [TopologicalSpace U] [OrderTopology U] [CompactIccSpace U] (G : CoalitionalGame N U) :
    IsCompact G.core := by
  classical
  refine (isCompact_Icc (a := fun i => G.worth {i})
    (b := fun i => G.worth Finset.univ - ∑ j ∈ Finset.univ.erase i, G.worth {j})).of_isClosed_subset
    ?_ fun x hx => ?_
  · have hcont (S : Finset N) : Continuous fun x : N → U => ∑ i ∈ S, x i :=
      continuous_finsetSum S fun i _ => continuous_apply i
    have hS : IsClosed {x : N → U | ∀ S, G.worth S ≤ ∑ i ∈ S, x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun S => isClosed_le continuous_const (hcont S)
    exact (isClosed_eq (hcont _) continuous_const).inter hS
  · have h := (core_subset_imputations hx).2
    refine ⟨h, fun i => le_sub_iff_add_le.mpr ?_⟩
    rw [← hx.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    gcongr with j
    exact h j

end

end GameTheoryLib.CoalitionalGame

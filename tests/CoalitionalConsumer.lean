import GameTheoryLib.Coalitional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas

open GameTheoryLib

section Model

variable {N U : Type*}

-- Players can form an infinite type, and games are added and scaled coalition by coalition.
example [AddCommGroup U] (G H : CoalitionalGame N U) (S : Finset N) :
    (G - (2 : ℕ) • H).worth S = G.worth S - 2 • H.worth S := by simp

example {K : Type*} [Semiring K] [AddCommMonoid U] [Module K U] (a b : K)
    (G H : CoalitionalGame N U) : (a + b) • (G + H) = a • G + a • H + (b • G + b • H) := by
  rw [add_smul, smul_add, smul_add]

-- Finite sums of games are available, which the unanimity decomposition will need.
example [AddCommMonoid U] (s : Finset ℕ) (G : ℕ → CoalitionalGame N U) :
    (∑ k ∈ s, G k).worth ∅ = 0 := by simp

end Model

section Core

variable {N U : Type*} [Fintype N]

-- The core of a sum contains the sums of core vectors.
example [AddCommMonoid U] [PartialOrder U] [IsOrderedAddMonoid U] {G H : CoalitionalGame N U}
    {x y : N → U} (hx : x ∈ G.core) (hy : y ∈ H.core) : x + y ∈ (G + H).core := by
  refine ⟨?_, fun S => ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, hx.1, hy.1, CoalitionalGame.worth_add]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, CoalitionalGame.worth_add]
    exact add_le_add (hx.2 S) (hy.2 S)

-- If the players are worth more alone than together, the core is empty.
example [AddCommGroup U] [LinearOrder U] [IsOrderedAddMonoid U] {G : CoalitionalGame N U}
    (h : G.worth Finset.univ < ∑ i, G.worth {i}) : G.core = ∅ := by
  by_contra hne
  exact h.not_ge (CoalitionalGame.imputations_nonempty_iff.mp
    ((Set.nonempty_iff_ne_empty.mpr hne).mono CoalitionalGame.core_subset_imputations))

-- Without players the only payoff vector is in the core.
example [AddCommGroup U] [PartialOrder U] (G : CoalitionalGame (Fin 0) U) : 0 ∈ G.core := by
  refine ⟨by simp, fun S => ?_⟩
  rw [Finset.eq_empty_of_isEmpty S]
  simp

-- The average of two core vectors is in the core.
example (G : CoalitionalGame N ℝ) {x y : N → ℝ} (hx : x ∈ G.core) (hy : y ∈ G.core) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ G.core :=
  G.convex_core hx hy (by norm_num) (by norm_num) (by norm_num)

-- A nonempty core has a vector that is best for player `i`.
example (G : CoalitionalGame N ℝ) (h : G.core.Nonempty) (i : N) :
    ∃ x ∈ G.core, ∀ y ∈ G.core, y i ≤ x i :=
  G.isCompact_core.exists_isMaxOn h (continuous_apply i).continuousOn

-- The assumptions of Bondareva (1963): single players are worth nothing, and no coalition is worth
-- more than all players.
example [DecidableEq N] {G : CoalitionalGame N ℝ} (h₁ : ∀ i, G.worth {i} = 0)
    (hG : ∀ S, G.worth S ≤ G.worth Finset.univ) :
    G.core = {x ∈ G.imputations | ∀ y ∈ G.imputations, ¬G.Dominates y x} :=
  Set.ext fun _ => CoalitionalGame.mem_core_iff_not_dominates fun S => by simpa [h₁] using hG S

end Core

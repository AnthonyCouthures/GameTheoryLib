import GameTheoryLib.Coalitional
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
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

section HartMasColell

variable {N K : Type*} [DecidableEq N] [Field K] [CharZero K] (G : CoalitionalGame N K)

-- For one player, the Hart–Mas-Colell potential is the worth.
example (i : N) : G.hartMasColellPotential {i} = G.worth {i} := by
  simpa using G.sum_hartMasColellPotential_sub_erase {i}

-- Any function with the defining property gives the Shapley values, whatever its formula is.
example {P : Finset N → K} (h₀ : P ∅ = 0)
    (h : ∀ A, ∑ i ∈ A, (P A - P (A.erase i)) = G.worth A) (A : Finset N) (i : N) :
    G.shapleyValueOn A i = P A - P (A.erase i) := by
  rw [← G.hartMasColellPotential_sub_erase_eq_shapleyValueOn,
    CoalitionalGame.eq_hartMasColellPotential h₀ fun B _ => h B,
    CoalitionalGame.eq_hartMasColellPotential h₀ fun B _ => h B]

-- Without the condition `P ∅ = 0`, the potential is not unique: a constant can be added.
example (c : K) (A : Finset N) :
    ∑ i ∈ A, ((G.hartMasColellPotential A + c) - (G.hartMasColellPotential (A.erase i) + c)) =
      G.worth A := by
  simpa using G.sum_hartMasColellPotential_sub_erase A

-- In an additive game, everyone receives what they are worth alone.
example (x : N → K) (h : ∀ S, G.worth S = ∑ i ∈ S, x i) {A : Finset N} {i : N} (hi : i ∈ A) :
    G.shapleyValueOn A i = x i := by
  have hP (B : Finset N) : ∑ j ∈ B, x j = G.hartMasColellPotential B :=
    CoalitionalGame.eq_hartMasColellPotential (P := fun B => ∑ j ∈ B, x j) (by simp) fun C _ => by
      rw [h C]
      exact Finset.sum_congr rfl fun j hj => by rw [← Finset.add_sum_erase C x hj]; ring
  rw [← G.hartMasColellPotential_sub_erase_eq_shapleyValueOn, ← hP, ← hP,
    ← Finset.add_sum_erase A x hi]
  ring

end HartMasColell

section ShapleyValue

variable {N K : Type*} [DecidableEq N] [Field K] [CharZero K]

-- The value of a player in a subgame depends only on the worths of its coalitions.
example [Fintype N] (G : CoalitionalGame N K) (A : Finset N) :
    ∑ i, (G.restrict A).shapleyValue i = G.worth A := by
  rw [CoalitionalGame.sum_shapleyValue]
  simp [CoalitionalGame.restrict]

-- Homogeneity follows from the axioms, although it is not one of them.
example [Fintype N] {φ : CoalitionalGame N K → N → K}
    (h : CoalitionalGame.SatisfiesShapleyAxioms φ) (c : K) (R : Finset N) (i : N) :
    φ (c • CoalitionalGame.unanimityGame R) i = c * φ (CoalitionalGame.unanimityGame R) i := by
  have h₁ := h.smul_unanimityGame 1 R i
  rw [one_smul] at h₁
  rw [h.smul_unanimityGame, h₁]
  split_ifs <;> ring

-- Paying everyone what they are worth alone is not efficient, so it is not the Shapley value.
example : ¬ CoalitionalGame.SatisfiesShapleyAxioms
    fun (G : CoalitionalGame (Fin 2) ℚ) i => G.worth {i} := by
  intro h
  have := h.sum_eq (CoalitionalGame.unanimityGame Finset.univ)
  simp [CoalitionalGame.unanimityGame, Finset.univ_fin2, Finset.insert_subset_iff] at this
  exact absurd this (by decide)

end ShapleyValue

section PotentialGames

open CoalitionalGame StrategicGame

variable {N K : Type*} [DecidableEq N] [Fintype N] [Field K] [CharZero K]

-- If the members share by the Shapley value, the payoffs for staying out do not matter.
example (G : CoalitionalGame N K) (c : N → K) :
    (participationGame G.shapleyValueOn c).IsExactPotentialGame :=
  (isExactPotentialGame_participationGame_iff G.sum_shapleyValueOn c).mpr fun _ _ _ => rfl

-- Changing the payoffs for staying out never creates or destroys an exact potential.
example {G : CoalitionalGame N K} {ψ : Finset N → N → K} (hψ : ∀ S, ∑ i ∈ S, ψ S i = G.worth S)
    (c c' : N → K) (h : (participationGame ψ c).IsExactPotentialGame) :
    (participationGame ψ c').IsExactPotentialGame :=
  (isExactPotentialGame_participationGame_iff hψ c').mpr
    ((isExactPotentialGame_participationGame_iff hψ c).mp h)

-- A game in which all players have the same payoff has an exact potential.
example (S : N → Type*) (u : (∀ i, S i) → K) :
    ∃ v : (∀ i, S i) → CoalitionalGame N K,
      (∀ T : Finset N, DependsOn (fun σ => (v σ).worth T) T) ∧
        ∀ σ i, u σ = (v σ).shapleyValue i :=
  isExactPotentialGame_iff_exists_shapleyValue (G := ⟨S, fun σ _ => u σ⟩).mp
    ⟨u, fun _ _ _ => rfl⟩

end PotentialGames

section ConvexGames

variable {N U : Type*} [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U]
  {G : CoalitionalGame N U}

-- Convexity does not need finitely many players.
example [DecidableEq N] (h : G.IsConvex) {S : Finset N} {i : N} (hi : i ∉ S) :
    G.worth {i} ≤ G.worth (insert i S) - G.worth S := by
  simpa using CoalitionalGame.isConvex_iff_marginal_le.mp h (Finset.empty_subset S) i hi

-- In a convex game, some vector in the core gives a coalition exactly its worth.
example [DecidableEq N] [Fintype N] (h : G.IsConvex) (S : Finset N) :
    ∃ x ∈ G.core, ∑ i ∈ S, x i = G.worth S :=
  let ⟨x, hx, hS, _⟩ := CoalitionalGame.isConvex_iff_forall_exists_mem_core.mp h
    (Finset.Subset.refl S)
  ⟨x, hx, hS⟩

-- In a convex game, two coalitions that receive exactly their worths leave none to be gained
-- together.
example {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [DecidableEq N]
    [Fintype N] {G : CoalitionalGame N V} (h : G.IsConvex) {x : N → V} (hx : x ∈ G.core)
    {S T : Finset N} (hS : ∑ i ∈ S, x i = G.worth S) (hT : ∑ i ∈ T, x i = G.worth T) :
    ∑ i ∈ S ∪ T, x i = G.worth (S ∪ T) :=
  ((CoalitionalGame.isConvex_iff_core_regular.mp h).2 x hx S T hS hT).1

-- If a game is not convex but has a nonempty core, some vector in the core gives two coalitions
-- exactly their worths, but not both their union and their intersection.
example {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V] [DecidableEq N]
    [Fintype N] {G : CoalitionalGame N V} (h : ¬ G.IsConvex) (hne : G.core.Nonempty) :
    ∃ x ∈ G.core, ∃ S T, ∑ i ∈ S, x i = G.worth S ∧ ∑ i ∈ T, x i = G.worth T ∧
      ¬ (∑ i ∈ S ∪ T, x i = G.worth (S ∪ T) ∧ ∑ i ∈ S ∩ T, x i = G.worth (S ∩ T)) := by
  by_contra hreg
  exact h (CoalitionalGame.isConvex_iff_core_regular.mpr ⟨hne, fun x hx S T hS hT =>
    by_contra fun hn => hreg ⟨x, hx, S, T, hS, hT, hn⟩⟩)

-- The player who enters first receives what they are worth alone.
example [Fintype N] {e : N → ℕ} (he : Function.Injective e) {i : N} (hi : ∀ j, e i ≤ e j) :
    G.marginalVector e i = G.worth {i} := by
  simpa using G.sum_marginalVector_of_forall_le he (S := {i}) fun k hk j hj => by
    rw [Finset.mem_singleton] at hk ⊢
    exact he (le_antisymm (hk ▸ hj) (hi j))

-- In a convex game, a feasible vector is in the core exactly if no vector of the core
-- dominates it.
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq N] [Fintype N]
    {G : CoalitionalGame N K} (h : G.IsConvex) {x : N → K}
    (hx : ∑ i, x i ≤ G.worth Finset.univ) : x ∈ G.core ↔ ∀ y ∈ G.core, ¬G.Dominates y x :=
  (h.isStableSet_iff.mpr rfl x).trans (and_iff_right hx)

-- An empty core shows that a game is not convex.
example [DecidableEq N] [Fintype N] (h : G.core = ∅) : ¬ G.IsConvex := fun hG =>
  hG.core_nonempty.ne_empty h

end ConvexGames

section BalancedGames

variable {N : Type*} [Fintype N] [DecidableEq N] {G : CoalitionalGame N ℝ}

-- A game whose core is empty has balanced weights with a larger total worth.
example (h : G.core = ∅) : ∃ w : Finset N → ℝ, CoalitionalGame.IsBalancedWeights w ∧
    G.worth Finset.univ < ∑ S, w S * G.worth S := by
  have h' : ¬ G.IsBalanced := fun hG =>
    (CoalitionalGame.core_nonempty_iff_isBalanced.mpr hG).ne_empty h
  simpa [CoalitionalGame.IsBalanced] using h'

-- Convex games are balanced.
example (h : G.IsConvex) : G.IsBalanced :=
  CoalitionalGame.isBalanced_of_core_nonempty h.core_nonempty

-- Balanced weights share an additive worth exactly.
example {w : Finset N → ℝ} (hw : CoalitionalGame.IsBalancedWeights w) :
    ∑ S, w S * (S.card : ℝ) = Fintype.card N := by
  simpa using hw.sum_mul_sum fun _ => 1

-- In a balanced game, a coalition and the other players gain by joining.
example (h : G.IsBalanced) (S : Finset N) :
    G.worth S + G.worth Sᶜ ≤ G.worth Finset.univ := by
  obtain ⟨x, hx, hle⟩ := CoalitionalGame.core_nonempty_iff_isBalanced.mpr h
  rw [← hx, ← Finset.sum_add_sum_compl S]
  exact add_le_add (hle S) (hle Sᶜ)

-- An empty core is shown by reduced weights, and there are finitely many of them.
example (h : G.core = ∅) : ∃ w ∈ {w : Finset N → ℝ | CoalitionalGame.IsReducedWeights w},
    G.worth Finset.univ < ∑ S, w S * G.worth S := by
  by_contra! h'
  exact (CoalitionalGame.core_nonempty_iff_forall_isReducedWeights.mpr h').ne_empty h

-- Finiteness needs no field: there are finitely many reduced weights in the natural numbers.
example : {w : Finset N → ℕ | CoalitionalGame.IsReducedWeights w}.Finite :=
  CoalitionalGame.finite_setOf_isReducedWeights

-- Reduced weights give nothing to the empty coalition.
example {w : Finset N → ℝ} (hw : CoalitionalGame.IsReducedWeights w) : w ∅ = 0 := by
  have h := hw.eq_of_forall (fun S => if S = ∅ then 0 else w S)
    ⟨fun S => by split_ifs; exacts [le_rfl, hw.isBalancedWeights.nonneg S], fun i => by
      rw [← hw.isBalancedWeights.sum_eq_one i]
      exact Finset.sum_congr rfl fun S hS =>
        ite_eq_right (Finset.ne_empty_of_mem (Finset.mem_filter.mp hS).2)⟩
    fun S hS => by simp [hS]
  simpa using (congrFun h ∅).symm

end BalancedGames

module

public import GameTheoryLib.Repeated.Approachability.Defs
public import Mathlib.Analysis.LocallyConvex.Separation

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Responses that reach a target

The first player can answer every known mixture of the second player with an expected payoff in
the target. By the minimax theorem, they can then keep the expected payoff in any half-space that
contains the target, without knowing the opponent's mixture. For closed convex targets the
converse holds too.
-/

namespace GameTheoryLib.VectorGame

public section

open Convexity MathlibExtras

variable {U W E : Type*} [AddCommGroup E] [Module ℝ E] {G : VectorGame U W E} {S : Set E}

variable (G S) in
/-- Every mixture of the second player has a response whose expected payoff lies in the target. -/
@[expose]
def IsResponsive : Prop :=
  ∀ q : MixedStrategy W, ∃ p : MixedStrategy U, G.expectedPayoff p q ∈ S

variable [Finite U] [Finite W]

/-- If no response to `q` has its expected payoff in a closed convex target, then a hyperplane
separates the target from the expected payoffs of all responses. -/
theorem exists_separation [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (hc : IsClosed S) (hv : Convex ℝ S)
    {q : MixedStrategy W} (hq : ∀ p : MixedStrategy U, G.expectedPayoff p q ∉ S) :
    ∃ (f : StrongDual ℝ E) (a b : ℝ), (∀ z ∈ S, f z < a) ∧ a < b ∧
      ∀ p : MixedStrategy U, b < f (G.expectedPayoff p q) := by
  classical
  let := Fintype.ofFinite U
  let := Fintype.ofFinite W
  -- The expected payoffs against `q` form a compact convex set, which avoids `S`.
  let L : (U → ℝ) →ₗ[ℝ] E :=
    Fintype.linearCombination ℝ fun u => ∑ w, q.weights w • G.payoff u w
  let K : Set (U → ℝ) := Set.range fun p : MixedStrategy U => (p.weights : U → ℝ)
  have hL (p : MixedStrategy U) : L p.weights = G.expectedPayoff p q := by
    rw [expectedPayoff_eq_sum, Fintype.linearCombination_apply]
  have hK : IsCompact (L '' K) :=
    (isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ U).continuous).image
      (LinearMap.continuous_of_finiteDimensional L)
  have hd : Disjoint S (L '' K) := by
    rw [Set.disjoint_right]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [hL]
    exact hq p
  obtain ⟨f, a, b, ha, hab, hb⟩ :=
    geometric_hahn_banach_closed_compact hv hc ((convex_range_weights U).linear_image L) hK hd
  exact ⟨f, a, b, ha, hab, fun p => hb _ ⟨_, ⟨p, rfl⟩, hL p⟩⟩

variable [Nonempty U] [Nonempty W]

/-- If every mixture has a response in `S`, some mixture of the first player keeps the expected
payoff in a given half-space that contains `S`, against every action of the opponent.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 14.21. -/
theorem IsResponsive.exists_iConvexComb_le (h : G.IsResponsive S) (f : E →ₗ[ℝ] ℝ) {c : ℝ}
    (hS : ∀ z ∈ S, f z ≤ c) :
    ∃ p : MixedStrategy U, ∀ w, p.iConvexComb (fun u => f (G.payoff u w)) ≤ c := by
  let H : ZeroSumGame U W ℝ := ⟨fun u w => f (G.payoff u w)⟩
  obtain ⟨p, q, hpq⟩ := H.exists_mixed_saddlePoint
  obtain ⟨p', hp'⟩ := h q
  refine ⟨p, fun w => ?_⟩
  have h₁ : H.expectedCost p (.single w) ≤ H.expectedCost p' q := hpq p' (.single w)
  have h₂ : H.expectedCost p' q = f (G.expectedPayoff p' q) := (G.map_expectedPayoff f p' q).symm
  rw [ZeroSumGame.expectedCost_eq_iConvexComb_right, iConvexComb_single] at h₁
  exact h₁.trans (h₂.trans_le (hS _ hp'))

/-- For a closed convex target, every mixture has a response in the target if and only if the
first player can keep the expected payoff in every half-space that contains the target.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), where the condition on half-spaces is
(a) of Theorem 14.24 and the condition on responses is that of Exercise 14.16. -/
theorem isResponsive_iff_forall_halfspace [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] (hc : IsClosed S) (hv : Convex ℝ S) :
    G.IsResponsive S ↔ ∀ (f : StrongDual ℝ E) (c : ℝ), (∀ z ∈ S, f z ≤ c) →
      ∃ p : MixedStrategy U, ∀ w, p.iConvexComb (fun u => f (G.payoff u w)) ≤ c := by
  refine ⟨fun h f c hS => h.exists_iConvexComb_le f.toLinearMap hS, fun h q => ?_⟩
  by_contra! hq
  obtain ⟨f, a, b, ha, hab, hb⟩ := exists_separation hc hv hq
  obtain ⟨p, hp⟩ := h f a fun z hz => (ha z hz).le
  have h₁ : f (G.expectedPayoff p q) ≤ a := by
    have h₂ := G.map_expectedPayoff f.toLinearMap p q
    change f (G.expectedPayoff p q) = _ at h₂
    rw [h₂, iConvexComb_comm]
    exact (iConvexComb_mono fun w _ => hp w).trans_eq (iConvexComb_const q a)
  exact absurd (hb p) (h₁.trans hab.le).not_gt

end

end GameTheoryLib.VectorGame

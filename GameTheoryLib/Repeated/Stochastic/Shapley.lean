module

public import GameTheoryLib.Repeated.Stochastic.Defs
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Contracting

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.NormalForm.ZeroSum.Minimax
import Mathlib.Tactic.Choose

/-!
# Shapley's operator and discounted value

The statewise mixed minimax cost changes by at most the largest change of
a matrix entry. Comparing the minimizing row from one saddle with the
maximizing column from the other gives this bound directly.
-/

namespace GameTheoryLib.ZeroSumStochasticGame

public section

open MathlibExtras

variable {S U W : Type*} (G : ZeroSumStochasticGame S U W)

/-- The Bellman operator takes the mixed minimax value at each state.

Reference: Solan, *A Course in Stochastic Game Theory* (2022), ch. 5. -/
noncomputable def shapley (v : S → ℝ) (s : S) : ℝ :=
  ⨅ p, ⨆ q, (G.auxiliary v s).expectedCost p q

variable [Finite U] [Finite W]

/-- Every mixed saddle of the auxiliary game computes the same Bellman update. -/
theorem shapley_eq_of_saddle {v : S → ℝ} {s : S} {p : MixedStrategy U} {q : MixedStrategy W}
    (h : (G.auxiliary v s).mixedExtension.IsSaddlePoint p q) :
    G.shapley v s = (G.auxiliary v s).expectedCost p q :=
  ((G.auxiliary v s).mixed_values_eq h).2

variable [Nonempty U] [Nonempty W]

/-- Simultaneous selection of optimal mixtures for a given continuation vector. -/
theorem exists_auxiliary_saddles (v : S → ℝ) :
    ∃ (p : S → MixedStrategy U) (q : S → MixedStrategy W),
      ∀ s, (G.auxiliary v s).mixedExtension.IsSaddlePoint (p s) (q s) := by
  choose p q h using fun s => (G.auxiliary v s).exists_mixed_saddlePoint
  exact ⟨p, q, h⟩

/-- A pointwise upper bound on the change of continuation costs propagates
through the operator with the discount factor. -/
theorem shapley_le_add {v v' : S → ℝ} {d : ℝ} (h : ∀ s, v s ≤ v' s + d) (s : S) :
    G.shapley v s ≤ G.shapley v' s + G.discount * d := by
  obtain ⟨p, q, hpq⟩ := (G.auxiliary v s).exists_mixed_saddlePoint
  obtain ⟨p', q', hpq'⟩ := (G.auxiliary v' s).exists_mixed_saddlePoint
  rw [G.shapley_eq_of_saddle hpq, G.shapley_eq_of_saddle hpq']
  refine (hpq p' q).trans (le_trans ?_ (add_le_add_left (hpq' p' q) _))
  refine iConvexComb_le_add p' fun u _ => iConvexComb_le_add q fun w _ => ?_
  have he := iConvexComb_le_add (G.transition s u w) (fun y _ => h y)
  dsimp only [auxiliary]
  rw [add_assoc, ← mul_add]
  exact add_le_add_right (mul_le_mul_of_nonneg_left he G.discount_nonneg) _

section SupNorm

variable [Fintype S]

/-- The statewise mixed minimax operator is Lipschitz for the supremum norm.

Reference: Shapley, *Stochastic Games* (1953), equation (3). -/
theorem norm_shapley_sub_le (v v' : S → ℝ) :
    ‖G.shapley v - G.shapley v'‖ ≤ G.discount * ‖v - v'‖ := by
  have h (x y : S → ℝ) (s : S) : G.shapley x s - G.shapley y s ≤ G.discount * ‖x - y‖ := by
    refine sub_le_iff_le_add'.mpr <| G.shapley_le_add (fun z => sub_le_iff_le_add'.mp ?_) s
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (norm_le_pi_norm (x - y) z))
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg G.discount_nonneg (norm_nonneg _))).mpr fun s => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨h v v' s, by rw [norm_sub_rev]; exact h v' v s⟩

/-- Banach contraction with the specified discount, including discount zero.

Reference: Solan, *A Course in Stochastic Game Theory* (2022), ch. 5. -/
theorem contracting_shapley :
    ContractingWith ⟨G.discount, G.discount_nonneg⟩ G.shapley := by
  refine ⟨G.discount_lt_one, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact G.norm_shapley_sub_le x y

end SupNorm

variable [Finite S]

/-- There is a unique solution of the discounted Bellman equations.

Reference: Shapley, *Stochastic Games* (1953), Theorem 1. -/
theorem existsUnique_fixedPoint : ∃! v, G.shapley v = v := by
  let := Fintype.ofFinite S
  exact ⟨G.contracting_shapley.fixedPoint _, G.contracting_shapley.fixedPoint_isFixedPt,
    fun _ h => G.contracting_shapley.fixedPoint_unique h⟩

/-- The value vector of unnormalized discounted costs. -/
noncomputable def value : S → ℝ := G.existsUnique_fixedPoint.choose

@[simp]
theorem shapley_value : G.shapley G.value = G.value :=
  G.existsUnique_fixedPoint.choose_spec.1

/-- Identify the value by verifying a candidate solution. -/
theorem value_eq_of_fixedPoint {v : S → ℝ} (h : G.shapley v = v) : G.value = v :=
  G.existsUnique_fixedPoint.unique G.shapley_value h

end

end GameTheoryLib.ZeroSumStochasticGame

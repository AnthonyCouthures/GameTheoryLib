module

public import GameTheoryLib.NormalForm.ConcaveVI

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coupled quadratic costs on the unit square

The first player benefits from a larger second action. The second player
prefers a smaller first action. These cross terms cancel in the monotonicity
test. At equilibrium the first player's upper constraint binds, while the
second player chooses an interior action.
-/

namespace GameTheoryLib.Examples.CoupledQuadratic

@[expose] public section

open scoped RealInnerProductSpace
open MathlibExtras Set

/-- With `a = x false` and `b = x true`, the players maximize the negatives
of the costs `a² - (2+b)a` and `b² - (2-a)b` on the unit interval. -/
noncomputable def game : ConstrainedGame Bool (fun _ => ℝ) ℝ where
  actions _ := Icc 0 1
  payoff x i := (if i then 2 - x false else 2 + x true) * x i - x i ^ 2

/-- The negative payoff gradients with both player weights equal to one. -/
noncomputable abbrev field : EuclideanSpace ℝ Bool → EuclideanSpace ℝ Bool :=
  game.weightedGradient (fun _ => 1)

private theorem ownPayoff_eq (x : EuclideanSpace ℝ Bool) (i : Bool) :
    game.ownPayoff x i =
      fun t => (if i then 2 - x false else 2 + x true) * t - t ^ 2 := by
  cases i <;> rfl

private theorem concave (x : EuclideanSpace ℝ Bool) (i : Bool) :
    ConcaveOn ℝ (game.actions i) (game.ownPayoff x i) := by
  rw [ownPayoff_eq]
  have hs : ConvexOn ℝ (Icc 0 1) (fun t : ℝ => t ^ 2) :=
    even_two.convexOn_pow.subset (subset_univ _) (convex_Icc _ _)
  let c := if i then 2 - x false else 2 + x true
  exact ((c • LinearMap.id : ℝ →ₗ[ℝ] ℝ).concaveOn hs.1).sub hs

private theorem deriv_ownPayoff (x : EuclideanSpace ℝ Bool) (i : Bool) :
    HasDerivAt (game.ownPayoff x i)
      ((if i then 2 - x false else 2 + x true) - 2 * x i) (x i) := by
  rw [ownPayoff_eq]
  let c := if i then 2 - x false else 2 + x true
  have h := hasDerivAt_pow 2 (x i)
  norm_num at h
  exact (hasDerivAt_const_mul c).sub h

/-- The field at `(a,b)` is `(2a - 2 - b, 2b - 2 + a)`. -/
theorem field_apply (x : EuclideanSpace ℝ Bool) (i : Bool) :
    field x i = 2 * x i - (if i then 2 - x false else 2 + x true) := by
  change (-1 : ℝ) • gradient (game.ownPayoff x i) (x i) = _
  rw [(deriv_ownPayoff x i).hasGradientAt'.gradient, smul_eq_mul, neg_one_mul, neg_sub]

/-- The opposite cross terms cancel, giving strong monotonicity with modulus two. -/
theorem stronglyMonotone : StronglyMonotoneOn game.feasible field 2 := by
  intro x _ y _
  apply le_of_eq
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fintype.sum_bool, PiLp.sub_apply, Real.inner_apply, field_apply]
  norm_num
  ring

/-- The squared norm of every field difference is five times the squared
distance between the profiles. -/
theorem lipschitz : LipschitzWith (NNReal.sqrt 5) field := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))
  rw [mul_pow, ← NNReal.coe_pow, NNReal.sq_sqrt, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  apply le_of_eq
  simp only [PiLp.inner_apply, Fintype.sum_bool, PiLp.sub_apply, Real.inner_apply, field_apply]
  norm_num
  ring

/-- The projected step contracts on the square, giving a unique equilibrium. -/
theorem unique_nash : ∃! σ, game.toStrategicGame.IsNashEquilibrium σ :=
  game.existsUnique_isNashEquilibrium (r := fun _ => 1) (fun _ => zero_lt_one)
    (fun x _ => concave x) (fun x _ i => (deriv_ownPayoff x i).differentiableAt)
    (fun _ => nonempty_Icc.mpr zero_le_one) (fun _ => isClosed_Icc)
    stronglyMonotone lipschitz.lipschitzOnWith (by norm_num)

/-- The first player chooses one and the second chooses one half. -/
noncomputable def solution : game.toStrategicGame.Profile
  | false => ⟨1, by change (1 : ℝ) ∈ Icc 0 1; norm_num⟩
  | true => ⟨1 / 2, by change (1 / 2 : ℝ) ∈ Icc 0 1; norm_num⟩

/-- At the candidate the field is `(-1/2, 0)`. The first coordinate of any
feasible displacement is nonpositive, so the VI holds. -/
theorem solution_solvesVI : SolvesVI game.feasible field (game.profileEquiv solution) := by
  intro y hy
  have h : y false ≤ 1 := (hy false).2
  have ha : (game.profileEquiv solution).val false = 1 := rfl
  have hb : (game.profileEquiv solution).val true = 1 / 2 := rfl
  simp only [PiLp.inner_apply, Fintype.sum_bool, PiLp.sub_apply, Real.inner_apply,
    field_apply, ha, hb]
  norm_num
  linarith

/-- The constrained equilibrium is exactly `(1, 1/2)`. -/
theorem isNashEquilibrium_iff (σ : game.toStrategicGame.Profile) :
    game.toStrategicGame.IsNashEquilibrium σ ↔ σ = solution := by
  have hn := (game.isNashEquilibrium_iff_solvesVI (r := fun _ => 1) (fun _ => zero_lt_one)
    solution (concave _) (fun i => (deriv_ownPayoff _ i).differentiableAt)).mpr solution_solvesVI
  exact ⟨fun h => unique_nash.unique h hn, fun h => h.symm ▸ hn⟩

end

end GameTheoryLib.Examples.CoupledQuadratic

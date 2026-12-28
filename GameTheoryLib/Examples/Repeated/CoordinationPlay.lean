module

public import GameTheoryLib.Repeated.Stochastic.NPlayer.GradientPlay

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Repeated coordination

Two players repeat one game forever and earn one at each date where their actions agree. If both
mix equally, no change of a single player matters, so all linearized gains are zero. But
if both change together and never agree, the common value falls by `1 / (2 * (1 - β))`.
The squared distance of the two policies is one. So every constant `L` in the quadratic bound for
the potential is at least `1 / (1 - β)`, for every discount factor including zero.

Gradient play that starts at equal mixing stays there. This is a Nash policy with half of the
largest value, so gradient play need not find the best Nash policy.

The stage game and its three equilibria are in Zhang, Ren & Li, *Gradient Play in Stochastic Games:
Stationary Points, Convergence, and Sample Complexity* (arXiv:2106.00198v5), Table 1.
-/

namespace GameTheoryLib.Examples.CoordinationPlay

public section

open Convexity MathlibExtras StochasticGame

variable (b : Set.Ico (0 : ℝ) 1)

/-- One state and two actions. Both players earn one if their actions agree. -/
@[expose] noncomputable def game : StochasticGame Bool Unit (fun _ => Bool) where
  payoff _ a _ := if a false = a true then 1 else 0
  transition _ _ := .single ()
  discount := b.val
  discount_nonneg := b.property.1
  discount_lt_one := b.property.2

/-- Both players mix equally. -/
@[expose] noncomputable def uniform : Policy Unit (fun _ : Bool => Bool) := fun _ _ => .barycenter

/-- The value is the probability of agreement, received at every date. -/
theorem value_eq (π : Policy Unit (fun _ : Bool => Bool)) (s : Unit) (i : Bool) :
    (game b).value π s i =
      (∑ a, (π false ()).weights a * (π true ()).weights a) / (1 - b.val) := by
  have h : (fun y => ((game b).stateGame y).expectedPayoff (fun j => π j y) i) =
      fun _ => ∑ a, (π false ()).weights a * (π true ()).weights a := by
    funext y
    refine (iConvexComb_independentProduct (fun j => π j y)
      fun a : Bool → Bool => if a false = a true then (1 : ℝ) else 0).symm.trans ?_
    rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp),
      ← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp [Equiv.boolArrowEquivProd, mul_comm]
  rw [value, h, discountedSum_const (game b).abs_discount_lt_one]
  rfl

/-- The common value is a Markov potential. -/
theorem isMarkovPotential : (game b).IsMarkovPotential fun s π => (game b).value π s false := by
  intro s (π : Policy Unit (fun _ : Bool => Bool)) i (q : Unit → MixedStrategy Bool)
  change (game b).value (Function.update π i q) s false - (game b).value π s false =
    (game b).value (Function.update π i q) s i - (game b).value π s i
  simp only [value_eq]

private theorem value_update_uniform (i : Bool) (q : Unit → MixedStrategy Bool) (s : Unit)
    (j : Bool) : (game b).value (Function.update uniform i q) s j = 1 / 2 / (1 - b.val) := by
  have h := (q ()).total_of_fintype
  rw [Fintype.sum_bool] at h
  rw [value_eq]
  congr 1
  cases i <;> simp [uniform, StdSimplex.weights_barycenter_apply] <;>
    linarith only [h]

/-- Against a player who mixes equally, every policy has the same value. -/
theorem linearGain_uniform (μ : StdSimplex ℝ Unit) (i : Bool) (q : Unit → MixedStrategy Bool) :
    (game b).linearGain μ uniform i q = 0 := by
  have hb : 1 - b.val ≠ 0 := (sub_pos.mpr b.property.2).ne'
  have h := (game b).value_update_sub uniform i q ()
  have hv : (game b).value uniform () i = 1 / 2 / (1 - b.val) := by
    have := value_update_uniform b i (uniform i) () i
    rwa [Function.update_eq_self] at this
  rw [value_update_uniform, hv, sub_self,
    show (fun y => (q y).iConvexComb ((game b).actionValue uniform i y) -
      (game b).value uniform y i) = fun _ =>
        (q ()).iConvexComb ((game b).actionValue uniform i ()) -
          (game b).value uniform () i from rfl,
    discountedSum_const (game b).abs_discount_lt_one] at h
  have h₀ := (div_eq_zero_iff.mp h.symm).resolve_right hb
  rw [linearGain_eq_sum]
  exact Finset.sum_eq_zero fun s _ => by rw [show s = () from rfl, h₀, mul_zero]

/-- Both players mixing equally is a Nash policy. -/
theorem isNashPolicy_uniform : (game b).IsNashPolicy uniform :=
  (isApproxStationary_zero_iff (μ := .single ()) fun s => by simp).mp fun i q =>
    (linearGain_uniform b _ i q).le

/-- Gradient play that starts at equal mixing never moves, for any positive step size. -/
theorem gradientPlay_uniform (μ : StdSimplex ℝ Unit) {η : ℝ} (hη : 0 < η) (t : ℕ) :
    (game b).gradientPlay μ η uniform t = uniform :=
  Function.iterate_fixed ((gradientStep_eq_self_iff hη).mpr fun i q =>
    (linearGain_uniform b μ i q).le) t

/-- The Nash policy that mixes equally does not maximize the potential. Agreement on one action
has twice its value. -/
theorem value_uniform_lt (a : Bool) (s : Unit) (i : Bool) :
    (game b).value uniform s i < (game b).value (fun _ _ => .single a) s i := by
  have hb : 0 < 1 - b.val := sub_pos.mpr b.property.2
  rw [value_eq, value_eq]
  refine div_lt_div_of_pos_right ?_ hb
  cases a <;> simp [uniform, StdSimplex.weights_barycenter_apply, Finsupp.single_apply] <;> norm_num

/-- The players never agree: each always chooses the action with their own name. -/
@[expose] noncomputable def opposite : Policy Unit (fun _ : Bool => Bool) :=
  fun i _ => .single i

private theorem sqDist_opposite_uniform : sqDist opposite uniform = 1 := by
  simp only [sqDist, opposite, uniform, Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton,
    StdSimplex.weights_barycenter_apply, StdSimplex.weights_single, Finsupp.single_apply]
  norm_num

private theorem value_opposite : (game b).value opposite () false = 0 := by
  rw [value_eq]
  simp [opposite, Finsupp.single_apply]

/-- Every constant in the quadratic lower bound for the potential is at least `1 / (1 - β)`. -/
theorem one_div_le_of_lower_bound {L : ℝ} {μ : StdSimplex ℝ Unit}
    (h : ∀ π π', ∑ i, (game b).linearGain μ π i (π' i) - L / 2 * sqDist π' π ≤
      (μ.iConvexComb fun s => (game b).value π' s false) -
        μ.iConvexComb fun s => (game b).value π s false) : 1 / (1 - b.val) ≤ L := by
  have h₁ := h uniform opposite
  have hu : (game b).value uniform () false = 1 / 2 / (1 - b.val) := by
    have := value_update_uniform b false (uniform false) () false
    rwa [Function.update_eq_self] at this
  have hc (π : Policy Unit (fun _ : Bool => Bool)) :
      (μ.iConvexComb fun s => (game b).value π s false) = (game b).value π () false :=
    iConvexComb_const μ ((game b).value π () false)
  have hg : ∑ i, (game b).linearGain μ uniform i (opposite i) = 0 :=
    Finset.sum_eq_zero fun i _ => linearGain_uniform b μ i (opposite i)
  rw [hg, sqDist_opposite_uniform, hc, hc, value_opposite, hu, div_right_comm] at h₁
  linarith only [h₁]

/-- The smoothness constant `2 * n * β * max i, |A i| / (1 - β) ^ 3` of the source is too small
for this game if `β ≤ 1 / 10`. A gradient with this Lipschitz constant would give the
quadratic bound with it. For `β = 0` the constant is zero, but the potential is not affine.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Lemma 4.4. -/
theorem not_lower_bound (hb : b.val ≤ 1 / 10) (μ : StdSimplex ℝ Unit) :
    ¬ ∀ π π', ∑ i, (game b).linearGain μ π i (π' i) -
      2 * 2 * b.val * 2 / (1 - b.val) ^ 3 / 2 * sqDist π' π ≤
        (μ.iConvexComb fun s => (game b).value π' s false) -
          μ.iConvexComb fun s => (game b).value π s false := by
  intro h
  have h₁ := one_div_le_of_lower_bound b h
  have hb₀ : 0 < 1 - b.val := sub_pos.mpr b.property.2
  rw [div_le_div_iff₀ hb₀ (by positivity)] at h₁
  have h₂ : (1 - b.val) ^ 2 ≤ 2 * 2 * b.val * 2 := by
    refine le_of_mul_le_mul_right ?_ hb₀
    linarith only [h₁]
  nlinarith only [h₂, hb, b.property.1]

end

end GameTheoryLib.Examples.CoordinationPlay

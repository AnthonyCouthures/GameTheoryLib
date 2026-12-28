module

public import GameTheoryLib.NormalForm.Constrained
public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A strictly concave potential with many equilibria

Two players choose from `[-1, 1]`. The function `-|x - y| - (x² + y²) / 4` is a
continuous and strictly concave ordinal potential, and the payoffs are
differentiable. Still, every profile with equal actions is an equilibrium. The
kink of the potential on the diagonal blocks each player alone, although moving
together towards zero raises it. Uniqueness therefore needs a differentiable
potential, not only differentiable payoffs.
-/

namespace GameTheoryLib.Examples.ConcavePotentialTies

@[expose] public section

open Set

/-- The potential, with a kink where the two actions agree. -/
noncomputable def potential (x : Bool → ℝ) : ℝ :=
  -|x false - x true| - (x false ^ 2 + x true ^ 2) / 4

/-- Players choose from `[-1, 1]`. A player with action `a` against `b` receives
`-(|a - b| + (a² - b²) / 4)²`. The base is the drop of the potential from its
value at `(b, b)`, and squaring it removes the kink. -/
noncomputable def game : ConstrainedGame Bool (fun _ => ℝ) ℝ where
  actions _ := Icc (-1) 1
  payoff x i := -(|x i - x (!i)| + (x i ^ 2 - x (!i) ^ 2) / 4) ^ 2

private theorem drop_nonneg {a b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (hb : b ∈ Icc (-1 : ℝ) 1) :
    0 ≤ |a - b| + (a ^ 2 - b ^ 2) / 4 := by
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
    nlinarith [ha.1, ha.2, hb.1, hb.2]

private theorem payoff_lt_iff {a a' b : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (ha' : a' ∈ Icc (-1 : ℝ) 1)
    (hb : b ∈ Icc (-1 : ℝ) 1) :
    -(|a - b| + (a ^ 2 - b ^ 2) / 4) ^ 2 < -(|a' - b| + (a' ^ 2 - b ^ 2) / 4) ^ 2 ↔
      -|a - b| - (a ^ 2 + b ^ 2) / 4 < -|a' - b| - (a' ^ 2 + b ^ 2) / 4 := by
  rw [neg_lt_neg_iff, sq_lt_sq₀ (drop_nonneg ha' hb) (drop_nonneg ha hb)]
  constructor <;> intro h <;> linarith

/-- A move raises the mover's payoff exactly when it raises the potential. -/
theorem isOrdinalPotential :
    game.toStrategicGame.IsOrdinalPotential fun σ => potential fun i => (σ i).val := by
  intro σ i x
  cases i
  · exact payoff_lt_iff (σ false).property x.property (σ true).property
  · change _ ↔ -|(σ false).val - (σ true).val| - ((σ false).val ^ 2 + (σ true).val ^ 2) / 4 <
      -|(σ false).val - x.val| - ((σ false).val ^ 2 + x.val ^ 2) / 4
    rw [abs_sub_comm (σ false).val, abs_sub_comm (σ false).val,
      add_comm ((σ false).val ^ 2) ((σ true).val ^ 2), add_comm ((σ false).val ^ 2) (x.val ^ 2)]
    exact payoff_lt_iff (σ true).property x.property (σ false).property

/-- Every payoff is differentiable in both actions jointly, on the whole plane. -/
theorem differentiable_payoff (i : Bool) : Differentiable ℝ fun x => game.payoff x i := by
  have habs : Differentiable ℝ fun t : ℝ => |t| * t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · refine HasDerivAt.differentiableAt (f' := 0) (hasDerivAt_iff_tendsto_slope_zero.mpr ?_)
      have h : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine h.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
      have ht : t ≠ 0 := ht
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
      field_simp
    · exact (differentiableAt_abs ht).mul differentiableAt_id
  have hexpand : (fun x => game.payoff x i) = fun x : Bool → ℝ =>
      -((x i - x (!i)) ^ 2 + |x i - x (!i)| * (x i - x (!i)) * (x i + x (!i)) / 2 +
        ((x i ^ 2 - x (!i) ^ 2) / 4) ^ 2) := by
    funext x
    change -(|x i - x (!i)| + (x i ^ 2 - x (!i) ^ 2) / 4) ^ 2 = _
    rw [← sq_abs (x i - x (!i))]
    ring
  have hcomp : Differentiable ℝ fun x : Bool → ℝ => |x i - x (!i)| * (x i - x (!i)) :=
    habs.comp ((differentiable_apply i).sub (differentiable_apply (!i)))
  rw [hexpand]
  fun_prop

/-- The potential is strictly concave on the whole plane. -/
theorem strictConcaveOn_potential : StrictConcaveOn ℝ univ potential := by
  refine ⟨convex_univ, fun x _ y _ hxy s t hs ht hst => ?_⟩
  have habs : |(s * x false + t * y false) - (s * x true + t * y true)| ≤
      s * |x false - x true| + t * |y false - y true| := by
    calc _ = |s * (x false - x true) + t * (y false - y true)| := by ring_nf
      _ ≤ |s * (x false - x true)| + |t * (y false - y true)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_pos ht]
  have hpos : 0 < (x false - y false) ^ 2 + (x true - y true) ^ 2 := by
    by_contra! h
    refine hxy (funext fun i => ?_)
    cases i <;> nlinarith [sq_nonneg (x false - y false), sq_nonneg (x true - y true)]
  have hst' := mul_pos (mul_pos hs ht) hpos
  obtain rfl : t = 1 - s := by linarith
  simp only [potential, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  nlinarith

/-- Every profile in which both players choose the same action is an equilibrium,
because it gives both players the largest possible payoff, zero. -/
theorem isNashEquilibrium_diagonal {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) :
    game.toStrategicGame.IsNashEquilibrium fun _ => ⟨c, hc⟩ := by
  intro i x
  change -_ ^ 2 ≤ -(|c - c| + (c ^ 2 - c ^ 2) / 4) ^ 2
  simp only [sub_self, abs_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- A continuous, strictly concave ordinal potential does not make the equilibrium
unique: both `(0, 0)` and `(1, 1)` are equilibria.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.3, whose
uniqueness claim does not ask the potential to be differentiable. -/
theorem exists_isNashEquilibrium_ne : ∃ σ τ, game.toStrategicGame.IsNashEquilibrium σ ∧
    game.toStrategicGame.IsNashEquilibrium τ ∧ σ ≠ τ :=
  ⟨_, _, isNashEquilibrium_diagonal (c := 0) (by norm_num),
    isNashEquilibrium_diagonal (c := 1) (by norm_num),
    fun h => zero_ne_one (congrArg Subtype.val (congrFun h false))⟩

end

end GameTheoryLib.Examples.ConcavePotentialTies

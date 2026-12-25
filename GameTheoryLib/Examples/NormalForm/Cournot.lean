module

public import GameTheoryLib.NormalForm.Potential.Concave
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cournot competition with linear demand

Firms choose quantities up to a capacity, and the price falls linearly in total
output. The game has an exact potential for arbitrary production costs. With
convex differentiable costs the potential is strictly concave, so there is
exactly one equilibrium. With equal constant marginal costs it is explicit.
-/

namespace GameTheoryLib.Examples.Cournot

@[expose] public section

open Set

variable {N : Type*} [Fintype N]

/-- Firm `i` produces `q i` up to `capacity i` at production cost `C i (q i)`.
The price is `a - b * ∑ j, q j`, which can be negative. -/
def game (a b : ℝ) (C : N → ℝ → ℝ) (capacity : N → ℝ) :
    ConstrainedGame N (fun _ => ℝ) ℝ where
  actions i := Icc 0 (capacity i)
  payoff q i := (a - b * ∑ j, q j) * q i - C i (q i)

/-- The potential: `∑ i, (a * q i - C i (q i))` minus half of `b` times the sum of
squared outputs plus the squared total output. -/
noncomputable def potential (a b : ℝ) (C : N → ℝ → ℝ) (q : N → ℝ) : ℝ :=
  ∑ i, (a * q i - C i (q i)) - b / 2 * (∑ i, q i ^ 2 + (∑ i, q i) ^ 2)

variable {a b : ℝ} {C : N → ℝ → ℝ} {capacity : N → ℝ}

private theorem deviate_val_self [DecidableEq N] (σ : (game a b C capacity).toStrategicGame.Profile)
    (i : N) (x : (game a b C capacity).toStrategicGame.strategy i) :
    (StrategicGame.deviate σ i x i).val = x.val :=
  congrArg Subtype.val (Function.update_self i x σ)

private theorem sum_deviate [DecidableEq N] (σ : (game a b C capacity).toStrategicGame.Profile)
    (i : N) (x : (game a b C capacity).toStrategicGame.strategy i) (f : N → ℝ → ℝ) :
    ∑ j, f j (StrategicGame.deviate σ i x j).val =
      ∑ j, f j (σ j).val + (f i x.val - f i (σ i).val) := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ i), deviate_val_self]
  intro j _ hj
  rw [StrategicGame.deviate, Function.update_of_ne hj, sub_self]

/-- Linear demand gives an exact potential, whatever the production costs are.

Reference: Monderer & Shapley, *Potential Games* (1996), equation (1.2), without capacity
limits. -/
theorem isExactPotential [DecidableEq N] :
    (game a b C capacity).toStrategicGame.IsExactPotential
      fun σ => potential a b C fun i => (σ i).val := by
  intro σ i x
  have h₁ := sum_deviate σ i x fun _ t => t
  have h₂ := sum_deviate σ i x fun _ t => t ^ 2
  have h₃ := sum_deviate σ i x fun j t => a * t - C j t
  change potential a b C (fun j => (StrategicGame.deviate σ i x j).val) -
      potential a b C (fun j => (σ j).val) =
    ((a - b * ∑ j, (StrategicGame.deviate σ i x j).val) * (StrategicGame.deviate σ i x i).val -
      C i (StrategicGame.deviate σ i x i).val) -
      ((a - b * ∑ j, (σ j).val) * (σ i).val - C i (σ i).val)
  rw [potential, potential, h₁, h₂, h₃, deviate_val_self]
  ring

/-- Convex costs and a strictly decreasing price make the potential strictly concave. -/
theorem strictConcaveOn_potential (hb : 0 < b)
    (hC : ∀ i, ConvexOn ℝ (Icc 0 (capacity i)) (C i)) :
    StrictConcaveOn ℝ (game a b C capacity).feasible
      fun q : EuclideanSpace ℝ N => potential a b C q.ofLp := by
  have hfeas : Convex ℝ (game a b C capacity).feasible := by
    intro x hx y hy s t hs ht hst i
    exact convex_Icc 0 (capacity i) (hx i) (hy i) hs ht hst
  refine ⟨hfeas, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have hcost : ∑ i, C i (s * x i + t * y i) ≤ s * ∑ i, C i (x i) + t * ∑ i, C i (y i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hC i).2 (hx i) (hy i) hs.le ht.le hst
  have hlin (c : ℝ) : ∑ i, c * (s * x i + t * y i) =
      s * ∑ i, c * x i + t * ∑ i, c * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsum : ∑ i, (s * x i + t * y i) = s * ∑ i, x i + t * ∑ i, y i := by
    simpa only [one_mul] using hlin 1
  obtain rfl : t = 1 - s := by linarith
  have hsq : ∑ i, (s * x i + (1 - s) * y i) ^ 2 = s * ∑ i, x i ^ 2 + (1 - s) * ∑ i, y i ^ 2 -
      s * (1 - s) * ∑ i, (x i - y i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hpos : 0 < ∑ i, (x i - y i) ^ 2 := by
    refine (Finset.sum_nonneg fun i _ => sq_nonneg (x i - y i)).lt_of_ne' fun h => hxy ?_
    ext i
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i - y i)).mp h i
        (Finset.mem_univ i)))
  have hgap : 0 < b / 2 * (s * (1 - s)) *
      (∑ i, (x i - y i) ^ 2 + (∑ i, x i - ∑ i, y i) ^ 2) := by positivity
  simp only [potential, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, hlin, hsum, hsq]
  linarith

/-- The potential is differentiable when the costs are. -/
theorem differentiableOn_potential
    (hd : ∀ i, DifferentiableOn ℝ (C i) (Icc 0 (capacity i))) :
    DifferentiableOn ℝ (fun q : EuclideanSpace ℝ N => potential a b C q.ofLp)
      (game a b C capacity).feasible := by
  have hp (i : N) : DifferentiableOn ℝ (fun q : EuclideanSpace ℝ N => q i)
      (game a b C capacity).feasible :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ N →L[ℝ] ℝ).differentiableOn
  have hcost (i : N) := (hd i).comp (hp i) fun q hq => hq i
  exact (DifferentiableOn.fun_sum fun i _ => ((hp i).const_mul a).sub (hcost i)).sub
    (((DifferentiableOn.fun_sum fun i _ => (hp i).pow 2).add
      ((DifferentiableOn.fun_sum fun i _ => hp i).pow 2)).const_mul (b / 2))

/-- Convex differentiable costs and a strictly decreasing price give exactly one
equilibrium for any capacities. -/
theorem existsUnique_isNashEquilibrium [DecidableEq N] (hb : 0 < b)
    (hC : ∀ i, ConvexOn ℝ (Icc 0 (capacity i)) (C i))
    (hd : ∀ i, DifferentiableOn ℝ (C i) (Icc 0 (capacity i))) (hcap : ∀ i, 0 ≤ capacity i) :
    ∃! σ, (game a b C capacity).toStrategicGame.IsNashEquilibrium σ :=
  ConstrainedGame.existsUnique_isNashEquilibrium_of_strictConcaveOn_potential
    (P := fun q : EuclideanSpace ℝ N => potential a b C q.ofLp)
    isExactPotential.isOrdinalPotential (strictConcaveOn_potential hb hC)
    (differentiableOn_potential hd) (fun i => nonempty_Icc.mpr (hcap i)) fun _ => isCompact_Icc

/-- With a common constant marginal cost `c` and enough capacity, the only
equilibrium has each of the `n` firms produce `(a - c) / (b * (n + 1))`. -/
theorem isNashEquilibrium_iff [DecidableEq N] {c : ℝ} (hb : 0 < b) (hca : c ≤ a)
    (hcap : ∀ i, (a - c) / (b * (Fintype.card N + 1)) ≤ capacity i)
    (σ : (game a b (fun _ t => c * t) capacity).toStrategicGame.Profile) :
    (game a b (fun _ t => c * t) capacity).toStrategicGame.IsNashEquilibrium σ ↔
      ∀ i, (σ i).val = (a - c) / (b * (Fintype.card N + 1)) := by
  set q := (a - c) / (b * (Fintype.card N + 1)) with hq
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hca) (by positivity)
  have hqa : a - c = b * (Fintype.card N + 1) * q := by rw [hq]; field_simp
  let τ : (game a b (fun _ t => c * t) capacity).toStrategicGame.Profile :=
    fun i => ⟨q, hq0, hcap i⟩
  have hτ : (game a b (fun _ t => c * t) capacity).toStrategicGame.IsNashEquilibrium τ := by
    intro i x
    have hsum : ∑ j, (StrategicGame.deviate τ i x j).val = ∑ _ : N, q + (x.val - q) :=
      sum_deviate τ i x fun _ t => t
    have hgap : 0 ≤ b * (x.val - q) ^ 2 := by positivity
    change (a - b * ∑ j, (StrategicGame.deviate τ i x j).val) *
        (StrategicGame.deviate τ i x i).val -
      c * (StrategicGame.deviate τ i x i).val ≤ (a - b * ∑ _ : N, q) * q - c * q
    rw [hsum, deviate_val_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination hgap + (x.val - q) * hqa
  have hunique := existsUnique_isNashEquilibrium (a := a) (C := fun _ t => c * t) hb
    (fun i => (LinearMap.mulLeft ℝ c).convexOn (convex_Icc 0 (capacity i)))
    (fun _ => (differentiable_id.const_mul c).differentiableOn) fun i => hq0.trans (hcap i)
  constructor
  · intro hσ i
    rw [hunique.unique hσ hτ]
  · intro hσ
    rwa [show σ = τ from funext fun i => Subtype.ext (hσ i)]

end

end GameTheoryLib.Examples.Cournot

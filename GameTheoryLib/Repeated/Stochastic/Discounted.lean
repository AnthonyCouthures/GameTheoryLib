module

public import GameTheoryLib.MathlibExtras.TrajectoryMeasure
public import GameTheoryLib.Repeated.Stochastic.Defs
public import Mathlib.Analysis.Normed.Group.Constructions

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Discounted costs on infinite paths

The path records both actions and the next state at each date. The initial
state is a separate parameter. Truncating with a terminal cost approximates
the infinite discounted cost uniformly over paths and over strategies.
-/

namespace GameTheoryLib.ZeroSumStochasticGame

public section

open Convexity MathlibExtras MeasureTheory Filter
open scoped Topology

variable {S U W : Type*}

instance : MeasurableSpace (Step S U W) := ⊤

instance : MeasurableSingletonClass (Step S U W) := ⟨fun _ => trivial⟩

/-- History immediately before the actions at date `n`. -/
@[expose] def history (s : S) (n : ℕ) (x : ℕ → Step S U W) : History S U W n :=
  (s, Trajectory.past n x)

/-- State just before the actions at date `n`. -/
@[expose] def state (s : S) (n : ℕ) (x : ℕ → Step S U W) : S := current (history s n x)

@[simp]
theorem state_zero (s : S) (x : ℕ → Step S U W) : state s 0 x = s := rfl

@[simp]
theorem state_succ (s : S) (n : ℕ) (x : ℕ → Step S U W) :
    state s (n + 1) x = (x n).next := rfl

variable (G : ZeroSumStochasticGame S U W) (s : S)
  (σ : Strategy S U W U) (τ : Strategy S U W W)

/-- The next observation given the initial state and the preceding observations. -/
@[expose] noncomputable def playDist (n : ℕ) (h : Fin n → Step S U W) : StdSimplex ℝ (Step S U W) :=
  G.stepDist (current (s, h)) (σ n (s, h)) (τ n (s, h))

/-- The undiscounted stage cost along a path. -/
@[expose] def stage (n : ℕ) (x : ℕ → Step S U W) : ℝ :=
  G.cost (state s n x) (x n).row (x n).col

/-- The sum of discounted costs along an infinite path. -/
noncomputable def total (x : ℕ → Step S U W) : ℝ :=
  ∑' n : ℕ, G.discount ^ n * G.stage s n x

/-- Discounted cost through date `n - 1` with continuation `v` at date `n`. -/
@[expose] noncomputable def truncated (v : S → ℝ) (n : ℕ) (x : ℕ → Step S U W) : ℝ :=
  (∑ t ∈ Finset.range n, G.discount ^ t * G.stage s t x) + G.discount ^ n * v (state s n x)

section Bounds

variable [Fintype S] [Fintype U] [Fintype W]

private theorem norm_term_le (x : ℕ → Step S U W) (n : ℕ) :
    ‖G.discount ^ n * G.stage s n x‖ ≤ ‖G.cost‖ * G.discount ^ n := by
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg G.discount_nonneg n), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg G.discount_nonneg n)
  exact (norm_le_pi_norm (G.cost (state s n x) (x n).row) (x n).col).trans
    ((norm_le_pi_norm (G.cost (state s n x)) (x n).row).trans
      (norm_le_pi_norm G.cost (state s n x)))

/-- The error of stopping after `n` terms, uniformly over all paths. -/
theorem tail_bound (n : ℕ) (x : ℕ → Step S U W) :
    ‖(∑ t ∈ Finset.range n, G.discount ^ t * G.stage s t x) - G.total s x‖ ≤
      ‖G.cost‖ * G.discount ^ n / (1 - G.discount) := by
  have hs : Summable (fun t : ℕ => G.discount ^ t * G.stage s t x) :=
    .of_norm_bounded
      ((summable_geometric_of_lt_one G.discount_nonneg G.discount_lt_one).mul_left ‖G.cost‖)
      (G.norm_term_le s x)
  exact norm_sub_le_of_geometric_bound_of_hasSum G.discount_lt_one
    (G.norm_term_le s x) hs.hasSum n

/-- Explicit pathwise error including the discounted terminal continuation.

Reference: Shapley, *Stochastic Games* (1953), proof of Theorem 2. -/
theorem truncated_error (v : S → ℝ) (n : ℕ) (x : ℕ → Step S U W) :
    ‖G.truncated s v n x - G.total s x‖ ≤
      G.discount ^ n * (‖G.cost‖ / (1 - G.discount) + ‖v‖) := by
  rw [truncated, add_sub_right_comm]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg G.discount_nonneg n), mul_add,
    ← mul_div_assoc, mul_comm (G.discount ^ n) ‖G.cost‖]
  exact add_le_add (G.tail_bound s n x)
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (pow_nonneg G.discount_nonneg _))

end Bounds

variable [Finite S] [Finite U] [Finite W]

/-- Probability law of the whole play for the specified behavioral strategies. -/
@[expose] noncomputable def pathMeasure : Measure (ℕ → Step S U W) :=
  Trajectory.law (G.playDist s σ τ)

instance : IsProbabilityMeasure (G.pathMeasure s σ τ) := by
  unfold pathMeasure
  infer_instance

/-- The expected discounted cost, integrating the actual infinite sum.

Reference: Solan, *A Course in Stochastic Game Theory* (2022), ch. 5. -/
noncomputable def discountedCost : ℝ := ∫ x, G.total s x ∂G.pathMeasure s σ τ

variable {μ : Measure (ℕ → Step S U W)} [IsFiniteMeasure μ]

/-- Each stage is a function of finitely many observations. -/
theorem integrable_stage (n : ℕ) : Integrable (G.stage s n) μ :=
  Trajectory.integrable_past (n + 1) fun h =>
    G.cost (current (s, Fin.init h)) (h (Fin.last n)).row (h (Fin.last n)).col

/-- Integrability of finite discounted sums with terminal costs. -/
theorem integrable_truncated (v : S → ℝ) (n : ℕ) : Integrable (G.truncated s v n) μ := by
  refine Integrable.add (integrable_finsetSum _ fun t _ =>
    (G.integrable_stage s t).const_mul _) ?_
  exact (Trajectory.integrable_past n (fun h => v (current (s, h)))).const_mul _

/-- The infinite sum is measurable and bounded by the geometric series. -/
theorem integrable_total : Integrable (G.total s) μ := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite U
  let := Fintype.ofFinite W
  refine (integrable_const (‖G.cost‖ / (1 - G.discount))).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · exact .tsum fun n => ((G.integrable_stage s n).const_mul (G.discount ^ n)).1
  · simpa using G.tail_bound s 0 x

/-- Expected cost of a finite prefix with the indicated terminal cost. -/
@[expose] noncomputable def estimate (v : S → ℝ) (n : ℕ) : ℝ :=
  ∫ x, G.truncated s v n x ∂G.pathMeasure s σ τ

@[simp]
theorem estimate_zero (v : S → ℝ) : G.estimate s σ τ v 0 = v s := by
  simp [estimate, truncated]

/-- The same error bound holds in expectation, uniformly over both strategies. -/
theorem estimate_error [Fintype S] [Fintype U] [Fintype W] (v : S → ℝ) (n : ℕ) :
    ‖G.estimate s σ τ v n - G.discountedCost s σ τ‖ ≤
      G.discount ^ n * (‖G.cost‖ / (1 - G.discount) + ‖v‖) := by
  rw [estimate, discountedCost,
    ← integral_sub (G.integrable_truncated s v n) (G.integrable_total s)]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := G.pathMeasure s σ τ)
      (Eventually.of_forall (G.truncated_error s v n))

/-- Any bounded terminal continuation disappears in the infinite-horizon limit. -/
theorem tendsto_estimate (v : S → ℝ) :
    Tendsto (G.estimate s σ τ v) atTop (𝓝 (G.discountedCost s σ τ)) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite U
  let := Fintype.ofFinite W
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (G.estimate_error s σ τ v) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one G.discount_nonneg G.discount_lt_one).mul_const
    (‖G.cost‖ / (1 - G.discount) + ‖v‖)

end

end GameTheoryLib.ZeroSumStochasticGame

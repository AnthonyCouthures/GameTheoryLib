module

public import GameTheoryLib.Information.Experiments.Blackwell
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degrading a binary symmetric sensor

For a fair bit with zero-one loss, copying the signal achieves both optimal
errors when the crossover probability is at most one half. A second noisy
channel increases both errors strictly unless the first signal was already
uninformative or the second channel never flips.
-/

namespace GameTheoryLib.Examples.BinarySensor

@[expose] public section

open Convexity Experiment

variable (ε η : Set.Icc (0 : ℝ) (1 / 2))

/-- The observed bit differs from the state with probability `ε`. -/
noncomputable def sensor : Experiment Bool Bool := fun θ => {
  weights := Finsupp.equivFunOnFinite.symm fun y => if y = θ then 1 - ε.val else ε.val
  nonneg y := by
    change 0 ≤ if y = θ then 1 - ε.val else ε.val
    split
    · linarith [ε.property.2]
    · exact ε.property.1
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_bool]
    cases θ <;> simp
}

@[simp]
theorem weights_sensor (θ y : Bool) :
    (sensor ε θ).weights y = if y = θ then 1 - ε.val else ε.val := rfl

/-- Zero-one loss charges one for a wrong guess. -/
noncomputable def loss (θ a : Bool) : ℝ := if a = θ then 0 else 1

private theorem average (p : StdSimplex ℝ Bool) (f : Bool → ℝ) :
    p.iConvexComb f = p.weights true * f true + p.weights false * f false := by
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_bool]
  rfl

/-- Copying the signal makes an error exactly when the sensor flips. -/
theorem risk_copy (θ : Bool) :
    (sensor ε).risk loss (deterministic id) θ = ε.val := by
  rw [risk, postprocess_id, average]
  cases θ <;> simp [loss]

/-- The excess mean error is proportional to the sum of the probabilities
of reversing each observed bit. -/
theorem avgRisk_eq (δ : Experiment Bool Bool) :
    (sensor ε).avgRisk loss .barycenter δ =
      ε.val + (1 / 2 - ε.val) * ((δ false).weights true + (δ true).weights false) := by
  have ht := (δ true).total_of_fintype
  have hf := (δ false).total_of_fintype
  rw [Fintype.sum_bool] at ht hf
  simp only [avgRisk, average, risk_eq]
  rw [eq_sub_of_add_eq ht, eq_sub_of_add_eq' hf]
  simp [StdSimplex.weights_barycenter_apply, loss]
  ring

/-- Among all randomized decisions the fair-prior Bayes error is the crossover. -/
theorem bayesRisk_eq : (sensor ε).bayesRisk loss .barycenter = (ε.val : EReal) := by
  apply le_antisymm
  · refine iInf_le_of_le (deterministic id) ?_
    rw [avgRisk, funext (risk_copy ε), iConvexComb_const]
  · refine le_iInf fun δ => EReal.coe_le_coe ?_
    rw [avgRisk_eq]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ε.property.2)
      (add_nonneg ((δ false).weights_nonneg _) ((δ true).weights_nonneg _)))

/-- The fair-prior lower bound matches the worst-case error of copying the bit. -/
theorem minimaxRisk_eq : (sensor ε).minimaxRisk loss = (ε.val : EReal) := by
  apply le_antisymm
  · refine iInf_le_of_le (deterministic id) (iSup_le fun θ => ?_)
    exact (congrArg Real.toEReal (risk_copy ε θ)).le
  · exact (bayesRisk_eq ε).ge.trans ((sensor ε).bayesRisk_le_minimaxRisk loss .barycenter)

/-- The probability that exactly one of two successive channels flips. -/
noncomputable def crossover : Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨ε.val + η.val * (1 - 2 * ε.val), by
    constructor
    · exact add_nonneg ε.property.1 (mul_nonneg η.property.1 (by linarith [ε.property.2]))
    · nlinarith [mul_nonneg (sub_nonneg.mpr ε.property.2) (sub_nonneg.mpr η.property.2)]⟩

/-- Cascading two binary symmetric channels gives another such channel. -/
theorem sensor_postprocess :
    (sensor ε).postprocess (sensor η) = sensor (crossover ε η) := by
  ext θ y
  rw [weights_postprocess, average]
  cases θ <;> cases y <;> simp [crossover] <;> ring

/-- Blackwell comparison applied to the two sensors gives the weak error inequality. -/
theorem le_crossover : ε.val ≤ (crossover ε η).val := by
  have h : (sensor (crossover ε η)).IsGarblingOf (sensor ε) :=
    ⟨sensor η, sensor_postprocess ε η⟩
  simpa only [bayesRisk_eq, EReal.coe_le_coe_iff] using h.bayesRisk_le loss .barycenter

/-- Both optimal errors increase strictly when an informative sensor is
followed by a channel with positive crossover probability. -/
theorem lt_crossover (hε : ε.val < 1 / 2) (hη : 0 < η.val) :
    ε.val < (crossover ε η).val :=
  lt_add_of_pos_right _ (mul_pos hη (by linarith))

end

end GameTheoryLib.Examples.BinarySensor

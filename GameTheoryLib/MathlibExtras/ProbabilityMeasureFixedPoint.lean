module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Metrizable.Basic

import GameTheoryLib.MathlibExtras.KakutaniFan
import GameTheoryLib.MathlibExtras.KyFan
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Fixed points and simultaneous maximizers for probability measures

The probability measures on a compact metrizable space form a compact convex set. The topology is
that of convergence in distribution.

* A continuous map from the probability measures to themselves has a fixed point.
* Let `F i μ` be continuous functions on finitely many compact spaces that depend continuously on
  the probability measures `μ i` on these spaces. Then for some `μ`, every `μ i` maximizes the
  integral of `F i μ`.

In the second result, `F i μ a` can be the expected payoff of player `i` for the action `a` when the
players use the mixed strategies `μ`. With one space, it can be the payoff in a large population
with the distribution `μ` of actions.

Both proofs describe a probability measure by the integrals of all continuous functions.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Function MeasureTheory Set
open scoped BoundedContinuousFunction Topology

section Integral

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- The integral of a continuous function on a compact space is jointly continuous in the function
and the probability measure. -/
theorem continuous_integral_continuousMap :
    Continuous fun p : C(X, ℝ) × ProbabilityMeasure X => ∫ x, p.1 x ∂(p.2 : Measure X) := by
  have hint (f : C(X, ℝ)) (μ : ProbabilityMeasure X) : Integrable f (μ : Measure X) :=
    (BoundedContinuousFunction.mkOfCompact f).integrable _
  refine continuous_iff_continuousAt.mpr fun ⟨f, μ⟩ => ?_
  have h₁ : Filter.Tendsto (fun p : C(X, ℝ) × ProbabilityMeasure X =>
      ∫ x, f x ∂(p.2 : Measure X)) (𝓝 (f, μ)) (𝓝 (∫ x, f x ∂(μ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (continuous_snd.tendsto (f, μ))
      (BoundedContinuousFunction.mkOfCompact f)
  have h₂ : Filter.Tendsto (fun p : C(X, ℝ) × ProbabilityMeasure X =>
      ∫ x, (p.1 - f) x ∂(p.2 : Measure X)) (𝓝 (f, μ)) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun p => ‖p.1 - f‖) (fun p => ?_) ?_
    · simpa using norm_integral_le_of_norm_le_const (μ := (p.2 : Measure X))
        (.of_forall fun x => (p.1 - f).norm_coe_le_norm x)
    · have : Continuous fun p : C(X, ℝ) × ProbabilityMeasure X => ‖p.1 - f‖ := by fun_prop
      simpa using this.tendsto (f, μ)
  have h := h₂.add h₁
  rw [zero_add] at h
  refine h.congr fun p => ?_
  rw [← integral_add (hint _ _) (hint _ _)]
  simp

end Integral

section Embedding

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The integrals of all continuous functions. -/
private noncomputable def integrals (μ : ProbabilityMeasure X) (f : C(X, ℝ)) : ℝ :=
  ∫ x, f x ∂(μ : Measure X)

variable [CompactSpace X] [BorelSpace X]

private theorem continuous_integrals : Continuous (integrals (X := X)) :=
  continuous_pi fun f => continuous_integral_continuousMap.comp (Continuous.prodMk_right f)

omit [CompactSpace X] in
private theorem injective_integrals [TopologicalSpace.MetrizableSpace X] :
    Injective (integrals (X := X)) := fun μ ν h =>
  Subtype.ext (ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := (μ : Measure X))
    (ν := (ν : Measure X)) fun f => congrFun h f.toContinuousMap)

private theorem isClosedEmbedding_integrals [TopologicalSpace.MetrizableSpace X] :
    Topology.IsClosedEmbedding (integrals (X := X)) :=
  continuous_integrals.isClosedEmbedding injective_integrals

private theorem convex_range_integrals : Convex ℝ (range (integrals (X := X))) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  have hprob : IsProbabilityMeasure
      (ENNReal.ofReal a • (μ : Measure X) + ENNReal.ofReal b • (ν : Measure X)) := by
    refine ⟨?_⟩
    simp [← ENNReal.ofReal_add ha hb, hab]
  refine ⟨⟨_, hprob⟩, funext fun f => ?_⟩
  have hint (μ : ProbabilityMeasure X) (c : ℝ) :
      Integrable f (ENNReal.ofReal c • (μ : Measure X)) :=
    ((BoundedContinuousFunction.mkOfCompact f).integrable _).smul_measure ENNReal.ofReal_ne_top
  simp only [integrals, ProbabilityMeasure.coe_mk]
  rw [integral_add_measure (hint μ a) (hint ν b), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

end Embedding

/-- A continuous map from the probability measures on a nonempty compact metrizable space to
themselves has a fixed point. This is the Schauder–Tychonoff theorem for this compact convex set. -/
theorem exists_fixedPoint_probabilityMeasure {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {T : ProbabilityMeasure X → ProbabilityMeasure X} (hT : Continuous T) : ∃ μ, T μ = μ := by
  have hinj := injective_integrals (X := X)
  have : Nonempty (ProbabilityMeasure X) := ⟨diracProba (Classical.arbitrary X)⟩
  obtain ⟨_, ⟨μ, rfl⟩, hμ⟩ := exists_fixedPoint_of_isCompact_of_locallyConvexSpace
    (C := range (integrals (X := X))) (f := integrals ∘ T ∘ invFun integrals)
    (range_nonempty _) (isCompact_range continuous_integrals) convex_range_integrals
    (by
      rintro _ ⟨μ, rfl⟩
      rw [ContinuousWithinAt, ← isClosedEmbedding_integrals.isInducing.map_nhds_eq,
        Filter.tendsto_map'_iff]
      refine Continuous.tendsto ?_ μ
      simpa [comp_assoc, invFun_comp hinj] using continuous_integrals.comp hT)
    (fun _ _ => mem_range_self _)
  refine ⟨μ, hinj ?_⟩
  simpa [leftInverse_invFun hinj μ] using hμ

/-- Let `F i μ` be continuous functions on finitely many compact metrizable spaces that depend
continuously on the probability measures `μ i` on these spaces. Then for some `μ`, every `μ i`
maximizes the integral of `F i μ`. The proof applies Ky Fan's inequality to the sum of the
differences of these integrals. -/
theorem exists_forall_integral_le {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, TopologicalSpace.MetrizableSpace (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    {F : ∀ i, (∀ i, ProbabilityMeasure (A i)) → C(A i, ℝ)} (hF : ∀ i, Continuous (F i)) :
    ∃ μ, ∀ i (ν : ProbabilityMeasure (A i)),
      ∫ a, F i μ a ∂(ν : Measure (A i)) ≤ ∫ a, F i μ a ∂(μ i : Measure (A i)) := by
  classical
  let := Fintype.ofFinite ι
  have : Nonempty (∀ i, ProbabilityMeasure (A i)) :=
    ⟨fun i => diracProba (Classical.arbitrary (A i))⟩
  let e : (∀ i, ProbabilityMeasure (A i)) → ∀ i, C(A i, ℝ) → ℝ := Pi.map fun _ => integrals
  have he : Topology.IsInducing e := .piMap fun i => isClosedEmbedding_integrals.isInducing
  have hinj : Injective e := .piMap fun i => injective_integrals
  have hconv : Convex ℝ (range e) := by
    rw [range_piMap]
    exact convex_pi fun i _ => convex_range_integrals
  let ψ (u v : ∀ i, C(A i, ℝ) → ℝ) : ℝ :=
    ∑ i, (v i (F i (invFun e u)) - u i (F i (invFun e u)))
  have hψ (μ ν : ∀ i, ProbabilityMeasure (A i)) : ψ (e μ) (e ν) =
      ∑ i, (∫ a, F i μ a ∂(ν i : Measure (A i)) - ∫ a, F i μ a ∂(μ i : Measure (A i))) := by
    simp only [ψ, leftInverse_invFun hinj μ]
    rfl
  obtain ⟨_, ⟨μ, rfl⟩, hμ⟩ := exists_forall_nonpos_of_quasiconcaveOn (ψ := ψ) (range_nonempty e)
    (isCompact_range he.continuous)
    (by
      rintro _ ⟨ν, rfl⟩ _ ⟨μ, rfl⟩
      rw [ContinuousWithinAt, ← he.map_nhds_eq, Filter.tendsto_map'_iff]
      refine Continuous.tendsto (f := fun μ => ψ (e μ) (e ν)) ?_ μ
      simp only [hψ]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_integral_continuousMap.comp ((hF i).prodMk continuous_const)).sub
          (continuous_integral_continuousMap.comp ((hF i).prodMk (continuous_apply i))))
    (fun u _ => by
      refine ConcaveOn.quasiconcaveOn ⟨hconv, fun v _ w _ a b _ _ hab => le_of_eq ?_⟩
      simp only [ψ, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
        Pi.smul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      linear_combination -hab * u i (F i (invFun e u)))
    (fun u _ => by simp [ψ])
  refine ⟨μ, fun i ν => ?_⟩
  -- Only component `i` changes.
  have h := hμ _ ⟨update μ i ν, rfl⟩
  rw [hψ, Finset.sum_eq_single i (fun j _ hj => by rw [update_of_ne hj, sub_self]) (by simp),
    update_self] at h
  exact sub_nonpos.mp h

end

end GameTheoryLib.MathlibExtras

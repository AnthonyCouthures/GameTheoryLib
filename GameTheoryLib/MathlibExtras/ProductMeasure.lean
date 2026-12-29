module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Changing one factor of a product measure

To integrate for a product of probability measures with factor `i` replaced by `ν`, draw coordinate
`i` from `ν` and the other coordinates from the old product measure. This is the version for general
probability measures of `iConvexComb_independentProduct_update`.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Function MeasureTheory

variable {ι : Type*} [DecidableEq ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- The replacement of coordinate `i` is measurable in the new coordinate and the old point. -/
theorem measurable_update_prod (i : ι) :
    Measurable fun p : X i × (∀ j, X j) => update p.2 i p.1 := by
  refine measurable_pi_iff.mpr fun j => ?_
  rcases eq_or_ne j i with rfl | hj
  · simpa using measurable_fst
  · simp only [update_of_ne hj]
    exact (measurable_pi_apply j).comp measurable_snd

variable [Fintype ι]

/-- Draw a point from a product of probability measures and redraw coordinate `i` from `ν`. This
gives the product measure in which `ν` is factor `i`. -/
theorem map_update_prod_pi (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    (ν : Measure (X i)) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.pi μ)).map (fun p => update p.2 i p.1) = Measure.pi (update μ i ν) := by
  have hprob (j : ι) : IsProbabilityMeasure (update μ i ν j) := by
    rcases eq_or_ne j i with rfl | hj
    · simpa
    · simpa [hj] using inferInstanceAs (IsProbabilityMeasure (μ j))
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (measurable_update_prod i) (.univ_pi hs)]
  have hpre : (fun p : X i × (∀ j, X j) => update p.2 i p.1) ⁻¹' Set.univ.pi s =
      s i ×ˢ Set.univ.pi (update s i Set.univ) := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    refine ⟨fun h => ⟨by simpa using h i, fun j => ?_⟩, fun h j => ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using h j
    · rcases eq_or_ne j i with rfl | hj
      · simpa using h.1
      · simpa [hj] using h.2 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [update_self, measure_univ, one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)])

variable {μ : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (μ i)] {i : ι} {ν : Measure (X i)}
  [IsProbabilityMeasure ν] {f : (∀ i, X i) → ℝ}

/-- The integral over the other coordinates is an integrable function of coordinate `i`. -/
theorem integrable_integral_update (hf : Integrable f (Measure.pi (update μ i ν))) :
    Integrable (fun a => ∫ b, f (update b i a) ∂Measure.pi μ) ν := by
  rw [← map_update_prod_pi] at hf
  exact (hf.comp_measurable (measurable_update_prod i)).integral_prod_left

/-- To integrate for a product measure with factor `i` replaced by `ν`, draw coordinate `i` from `ν`
and the other coordinates from the old product measure. -/
theorem integral_pi_update (hf : Integrable f (Measure.pi (update μ i ν))) :
    ∫ x, f x ∂Measure.pi (update μ i ν) = ∫ a, ∫ b, f (update b i a) ∂Measure.pi μ ∂ν := by
  rw [← map_update_prod_pi] at hf ⊢
  rw [integral_map (measurable_update_prod i).aemeasurable hf.aestronglyMeasurable]
  exact integral_prod _ (hf.comp_measurable (measurable_update_prod i))

end

end GameTheoryLib.MathlibExtras

module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Generic invertibility of a linear family of matrices

If a linear family contains the identity, the singular matrices form a
Haar-null closed subset of parameter space. On every line parallel to
an identity parameter the exceptions are roots of a characteristic polynomial.
-/

namespace GameTheoryLib.MathlibExtras

public section

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A closed set meeting each line in a fixed direction in a null set is
Haar-null. Interchange the line and ambient parameters, then translate back. -/
theorem addHaar_eq_zero_of_line_null [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {s : Set E} (hs : IsClosed s) (v : E)
    (h : ∀ x : E, volume {t : ℝ | x + t • v ∈ s} = 0) : μ s = 0 := by
  have hm : MeasurableSet {z : E × ℝ | z.1 + z.2 • v ∉ s} :=
    (hs.isOpen_compl.preimage (continuous_fst.add
      (continuous_snd.smul continuous_const))).measurableSet
  have ha : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, x + t • v ∉ s :=
    Filter.Eventually.of_forall fun x => by simpa [ae_iff] using h x
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm hm).mp ha).exists
  rw [← measure_preimage_add_right μ (t • v) s]
  simpa [ae_iff, Set.preimage] using ht

/-- A linear family containing the identity is invertible almost everywhere
for every additive Haar measure on its parameter space. -/
theorem ae_det_ne_zero_of_one_mem_range [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (L : E →ₗ[ℝ] Matrix ι ι ℝ)
    (hL : 1 ∈ LinearMap.range L) : ∀ᵐ x ∂μ, (L x).det ≠ 0 := by
  obtain ⟨v, hv⟩ := hL
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine addHaar_eq_zero_of_line_null μ
    (isClosed_eq L.continuous_of_finiteDimensional.matrix_det continuous_const) v fun x => ?_
  have hpoly (t : ℝ) : (-L x).charpoly.eval t = (L (x + t • v)).det := by
    rw [Matrix.eval_charpoly, map_add, map_smul, hv, sub_neg_eq_add, add_comm,
      Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  apply Set.Finite.measure_zero
  refine (Multiset.finite_toSet ((-L x).charpoly.roots)).subset fun t ht => ?_
  exact (Polynomial.mem_roots ((-L x).charpoly_monic.ne_zero)).mpr
    (show (-L x).charpoly.eval t = 0 by rw [hpoly]; exact ht)

/-- Nonsingularity on a linear family containing the identity holds on
an open dense set. -/
theorem isOpen_dense_det_ne_zero_of_one_mem_range (L : E →ₗ[ℝ] Matrix ι ι ℝ)
    (hL : 1 ∈ LinearMap.range L) :
    IsOpen {x | (L x).det ≠ 0} ∧ Dense {x | (L x).det ≠ 0} := by
  let := borel E
  let : BorelSpace E := ⟨rfl⟩
  exact ⟨isOpen_ne_fun L.continuous_of_finiteDimensional.matrix_det continuous_const,
    Measure.dense_of_ae (ae_det_ne_zero_of_one_mem_range Measure.addHaar L hL)⟩

end

end GameTheoryLib.MathlibExtras

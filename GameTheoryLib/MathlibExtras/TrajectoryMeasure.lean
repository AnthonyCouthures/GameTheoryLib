module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Infinite sequences from finite conditional distributions

A distribution on the next symbol may depend on the entire finite prefix.
The Ionescu–Tulcea measure realizes all these distributions simultaneously.
The integral rule also applies to vector-valued functions of a prefix and
its next symbol, without any condition on the probability of that prefix.
-/

namespace GameTheoryLib.Trajectory

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

variable {X E : Type*}

/-- The probability mass function of a finitely supported real simplex. -/
noncomputable def toPMF (p : StdSimplex ℝ X) : PMF X :=
  PMF.ofFinset (fun x => ENNReal.ofReal (p.weights x)) p.weights.support
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => p.weights_nonneg i),
      show ∑ i ∈ p.weights.support, p.weights i = 1 from p.total, ENNReal.ofReal_one])
    (fun x hx => by simp [Finsupp.notMem_support_iff.mp hx])

@[simp]
theorem toPMF_apply (p : StdSimplex ℝ X) (x : X) :
    toPMF p x = ENNReal.ofReal (p.weights x) := rfl

/-- The first `n` coordinates in chronological order. -/
def past (n : ℕ) (x : ℕ → X) : Fin n → X := fun i => x i

variable [MeasurableSpace X]

@[fun_prop]
theorem measurable_past (n : ℕ) : Measurable (past (X := X) n) :=
  Measurable.of_eval fun i => measurable_pi_apply i.val

variable [Finite X] [MeasurableSingletonClass X]

/-- Every function of a finite prefix is integrable under any finite measure. -/
theorem integrable_past [NormedAddCommGroup E] {μ : Measure (ℕ → X)} [IsFiniteMeasure μ]
    (n : ℕ) (f : (Fin n → X) → E) :
    Integrable (fun x => f (past n x)) μ :=
  (Integrable.of_finite (μ := μ.map (past n)) (f := f)).comp_measurable (measurable_past n)

variable (p : (n : ℕ) → (Fin n → X) → StdSimplex ℝ X)

/-- Index the coordinates through time `n` by `Fin (n + 1)` in their original order. -/
def tuple (n : ℕ) (h : Finset.Iic n → X) (i : Fin (n + 1)) : X :=
  h ⟨i.val, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩

/-- Conditional kernel after coordinates zero through `n` have been sampled. -/
noncomputable def kernel (n : ℕ) : Kernel (Finset.Iic n → X) X where
  toFun h := (toPMF (p (n + 1) (tuple n h))).toMeasure
  measurable' := measurable_of_finite _

instance (n : ℕ) : IsMarkovKernel (kernel p n) :=
  ⟨fun h => inferInstanceAs (IsProbabilityMeasure (toPMF (p (n + 1) (tuple n h))).toMeasure)⟩

/-- Ionescu–Tulcea law with the first draw specified at the empty prefix. -/
noncomputable def law : Measure (ℕ → X) :=
  Kernel.trajMeasure (X := fun _ => X) (toPMF (p 0 Fin.elim0)).toMeasure (kernel p)

instance : IsProbabilityMeasure (law p) := by
  unfold law
  infer_instance

/-- Coordinate zero has the prescribed initial distribution. -/
theorem map_zero : (law p).map (fun x => x 0) = (toPMF (p 0 Fin.elim0)).toMeasure := by
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic (0 : ℕ) => X)
  have he : (fun x : ℕ → X => x 0) = e ∘ frestrictLe 0 := rfl
  rw [he, ← Measure.map_map e.measurable (measurable_frestrictLe _), law, Kernel.trajMeasure,
    Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp, Measure.map_map e.measurable e.symm.measurable,
    e.self_comp_symm, Measure.map_id]

section Integral

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

attribute [local instance] ConvexSpace.ofModule

/-- Integration against the discrete measure agrees with the weighted average. -/
theorem integral_toPMF (q : StdSimplex ℝ X) (f : X → E) :
    ∫ x, f x ∂(toPMF q).toMeasure = q.iConvexComb f := by
  let := Fintype.ofFinite X
  rw [PMF.integral_eq_sum, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp only [toPMF_apply, ENNReal.toReal_ofReal (q.weights_nonneg _)]

/-- Integrate the next coordinate first, retaining the observed prefix as a parameter. -/
theorem integral_step (n : ℕ) (f : (Fin n → X) → X → E) :
    ∫ x, f (past n x) (x n) ∂law p =
      ∫ x, (p n (past n x)).iConvexComb (f (past n x)) ∂law p := by
  cases n with
  | zero =>
    have h (x : ℕ → X) : past 0 x = Fin.elim0 := Subsingleton.elim _ _
    simp_rw [h]
    rw [integral_const, probReal_univ, one_smul, ← integral_toPMF, ← map_zero,
      integral_map (measurable_pi_apply _).aemeasurable .of_discrete]
  | succ n =>
    let r := frestrictLe (π := fun _ : ℕ => X) n
    let F (z : (Finset.Iic n → X) × X) := f (tuple n z.1) z.2
    let H (h : Finset.Iic n → X) := ∫ y, F (h, y) ∂kernel p n h
    have hr : Measurable r := measurable_frestrictLe _
    calc
      _ = ∫ z, F z ∂(law p).map (fun x => (r x, x (n + 1))) :=
        (integral_map (hr.prodMk (measurable_pi_apply _)).aemeasurable
          (f := F) .of_discrete).symm
      _ = ∫ h, H h ∂(law p).map r := by
        have h : (law p).map r ⊗ₘ kernel p n =
            (law p).map (fun x => (r x, x (n + 1))) :=
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ => X) (κ := kernel p) (μ₀ := (toPMF (p 0 Fin.elim0)).toMeasure)
        rw [← h, Measure.integral_compProd .of_finite]
      _ = _ := by
        rw [integral_map hr.aemeasurable .of_discrete]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
          integral_toPMF (p (n + 1) (past (n + 1) x)) (f (past (n + 1) x)))

end Integral

/-- The probability of a specified prefix and one more symbol factors into
the prefix probability times the next conditional mass, even at a null prefix. -/
theorem cylinder_step (n : ℕ) (u : Fin n → X) (y : X) :
    (law p).real {x | past n x = u ∧ x n = y} =
      (law p).real {x | past n x = u} * (p n u).weights y := by
  classical
  let := Fintype.ofFinite X
  let f (h : Fin n → X) (z : X) : ℝ := if h = u ∧ z = y then 1 else 0
  have ha : MeasurableSet {x | past n x = u} := measurable_past n (measurableSet_singleton u)
  have hb : MeasurableSet {x | past n x = u ∧ x n = y} :=
    ha.inter (measurable_pi_apply n (measurableSet_singleton y))
  have he (x : ℕ → X) :
      (p n (past n x)).iConvexComb (f (past n x)) =
        {x | past n x = u}.indicator (fun _ => (p n u).weights y) x := by
    by_cases h : past n x = u <;> simp [Set.indicator, f, h, Finsupp.sum_fintype]
  have hf : {x : ℕ → X | past n x = u ∧ x n = y}.indicator (1 : (ℕ → X) → ℝ) =
      fun x => f (past n x) (x n) := by
    funext x
    simp [Set.indicator, f]
  rw [← integral_indicator_one hb, hf, integral_step p n f]
  simp_rw [he]
  rw [integral_indicator_const _ ha, smul_eq_mul]

/-- The one-step integral identities determine the probability of every cylinder,
and hence the entire probability law. -/
theorem law_unique {μ : Measure (ℕ → X)} [IsProbabilityMeasure μ]
    (hμ : ∀ (n : ℕ) (f : (Fin n → X) → X → ℝ),
      ∫ x, f (past n x) (x n) ∂μ =
        ∫ x, (p n (past n x)).iConvexComb (f (past n x)) ∂μ) :
    μ = law p := by
  have h (n : ℕ) (f : (Fin n → X) → ℝ) :
      ∫ x, f (past n x) ∂μ = ∫ x, f (past n x) ∂law p := by
    induction n with
    | zero =>
      have he (x : ℕ → X) : past 0 x = Fin.elim0 := Subsingleton.elim _ _
      simp [he]
    | succ n ih =>
      let g (u : Fin n → X) (y : X) := f (Fin.snoc u y)
      have hg (x : ℕ → X) : f (past (n + 1) x) = g (past n x) (x n) :=
        congrArg f (Fin.snoc_init_self (past (n + 1) x)).symm
      simp_rw [hg]
      rw [hμ n g, integral_step p n g]
      exact ih fun u => (p n u).iConvexComb (g u)
  refine IsProjectiveLimit.unique (α := fun _ : ℕ => X)
    (P := fun I => (law p).map I.restrict) ?_ (fun _ => rfl)
  intro I
  let r (u : Fin (I.sup id + 1) → X) (i : I) := u ⟨i.val, Nat.lt_succ_of_le
    (Finset.le_sup (f := id) i.property)⟩
  ext s hs
  have hm : Measurable (I.restrict (π := fun _ => X)) := by fun_prop
  rw [Measure.map_apply hm hs, Measure.map_apply hm hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change μ.real _ = (law p).real _
  rw [← integral_indicator_one (hm hs), ← integral_indicator_one (hm hs)]
  exact h _ ((r ⁻¹' s).indicator (fun _ => 1))

end

end GameTheoryLib.Trajectory

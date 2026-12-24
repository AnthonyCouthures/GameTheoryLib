module

public import GameTheoryLib.MathlibExtras.NegEntropy
public import GameTheoryLib.MathlibExtras.VariationalInequality
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import GameTheoryLib.MathlibExtras.MonotoneVI
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclic crowding on three sites

A unit mass spreads over three sites in a circle. The cost of a site is the mass
at the next site minus the mass at the site after that. The cost field is
monotone, but the monotonicity inequality is always an equality. Results for
strictly monotone fields therefore do not apply, and the costs have no potential.
Compactness and monotonicity still give a solution, which is the uniform one.
-/

namespace GameTheoryLib.Examples.CyclicCrowding

@[expose] public section

open scoped RealInnerProductSpace
open MathlibExtras Set

/-- The cost of each site: the mass at the next site minus the mass after it. -/
noncomputable def field (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i => x (i + 1) - x (i + 2)

@[simp] theorem field_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    field x i = x (i + 1) - x (i + 2) := rfl

/-- The cross terms cancel, so the monotonicity inequality is an equality. -/
theorem inner_field_sub (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪field x - field y, x - y⟫ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The field is monotone. -/
theorem monotone : StronglyMonotoneOn (probabilitySimplex (Fin 3)) field 0 :=
  fun x _ y _ => by rw [zero_mul, inner_field_sub]

private theorem vertex_mem (i : Fin 3) :
    EuclideanSpace.single i (1 : ℝ) ∈ probabilitySimplex (Fin 3) := by
  refine ⟨fun j => ?_, by simp⟩
  rw [PiLp.single_apply]
  split_ifs <;> norm_num

/-- The field is not strictly monotone, so the uniqueness theorem does not apply. -/
theorem not_strictlyMonotone : ¬ StrictlyMonotoneOn (probabilitySimplex (Fin 3)) field := by
  intro h
  refine (h _ (vertex_mem 0) _ (vertex_mem 1) fun h' => ?_).ne' (inner_field_sub _ _)
  simpa using congrFun (congrArg WithLp.ofLp h') 0

private theorem isCompact_simplex : IsCompact (probabilitySimplex (Fin 3)) := by
  have h := (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (PiLp.continuous_toLp 2 fun _ => ℝ)
  refine h.of_isClosed_subset ?_ fun x hx => ⟨WithLp.ofLp x, fun i _ => ⟨hx.1 i, ?_⟩, rfl⟩
  · have hs : IsClosed {x : EuclideanSpace ℝ (Fin 3) | ∑ i, x i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h0 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | ∀ i, 0 ≤ x i} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
    exact h0.inter hs
  · exact hx.2 ▸ Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)

/-- The existence theorem for monotone fields applies. -/
theorem exists_solvesVI :
    ∃ x : probabilitySimplex (Fin 3), SolvesVI (probabilitySimplex (Fin 3)) field x :=
  exists_solvesVI_of_monotone ⟨_, vertex_mem 0⟩ isCompact_simplex convex_probabilitySimplex
    (by unfold field; fun_prop) monotone

/-- The only solution is the uniform distribution. -/
theorem solvesVI_iff (x : probabilitySimplex (Fin 3)) :
    SolvesVI (probabilitySimplex (Fin 3)) field x ↔ ∀ i, x.val i = 1 / 3 := by
  constructor
  · intro h
    have test (i : Fin 3) := h _ (vertex_mem i)
    have h0 := test 0
    have h1 := test 1
    have h2 := test 2
    have hs := x.property.2
    simp [PiLp.inner_apply, Fin.sum_univ_three] at h0 h1 h2 hs
    intro i
    fin_cases i <;> simp <;> linarith
  · intro h y _
    have h0 : field x = 0 := by
      ext i
      simp [h]
    rw [h0, inner_zero_left]

/-- No function on the simplex has the costs as its derivative. Its value
would drop by one along each edge of the triangle, and so by three on a closed loop. -/
theorem not_exists_potential : ¬ ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
    ∀ x ∈ probabilitySimplex (Fin 3),
      HasFDerivWithinAt f (innerSL ℝ (field x)) (probabilitySimplex (Fin 3)) x := by
  rintro ⟨f, hf⟩
  let e (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
  have edge (i : Fin 3) : f (e (i + 1)) = f (e i) - 1 := by
    let p (t : ℝ) := e i + t • (e (i + 1) - e i)
    have hp : MapsTo p (Icc 0 1) (probabilitySimplex (Fin 3)) := fun t ht =>
      convex_probabilitySimplex.add_smul_sub_mem (vertex_mem i) (vertex_mem _) ht
    have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivWithinAt (fun t => f (p t) + t) 0 (Icc 0 1) t := by
      have h1 : HasDerivAt p (e (i + 1) - e i) t := by
        simpa only [one_smul] using
          ((hasDerivAt_id' t).smul_const (e (i + 1) - e i)).const_add (e i)
      have h2 := ((hf _ (hp ht)).comp_hasDerivWithinAt t h1.hasDerivWithinAt hp).add
        (hasDerivWithinAt_id t _)
      refine h2.congr_deriv ?_
      fin_cases i <;> simp [p, e, PiLp.inner_apply, Fin.sum_univ_three]
    have h := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) 1
      (right_mem_Icc.mpr zero_le_one)
    simp only [p, one_smul, zero_smul, add_zero, add_sub_cancel] at h
    linarith
  have h0 := edge 0
  have h1 := edge 1
  have h2 := edge 2
  norm_num at h0 h1 h2
  linarith

end

end GameTheoryLib.Examples.CyclicCrowding

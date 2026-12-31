module

public import GameTheoryLib.Information.Experiments.Blackwell

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The converse of Blackwell's theorem

If the experiment `P` is at least as good as `Q` in every decision problem, then `Q` is a garbling
of `P`. States and signals are finite here. It is enough to compare Bayes risks for one prior with
full support, with the signals of `Q` as actions.

The garblings of `P` form a compact convex set. If `Q` is not in this set, then a linear functional
separates them, and this functional is the average loss of a decision problem in which `Q` is
better.
-/

namespace GameTheoryLib.Experiment

public section

open Convexity MathlibExtras

variable {Θ Y Z : Type*} [Finite Θ] [Finite Y] [Finite Z] {P : Experiment Θ Y}
  {Q : Experiment Θ Z}

/-- The converse direction for one prior: if each state has positive probability, and `P` has at
most the Bayes risk of `Q` for all losses, then `Q` is a garbling of `P`.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), §4.3,
Remark 4.3.1. -/
theorem isGarblingOf_of_forall_bayesRisk_le {π : StdSimplex ℝ Θ} (hπ : ∀ θ, 0 < π.weights θ)
    (h : ∀ loss : Θ → Z → ℝ, P.bayesRisk loss π ≤ Q.bayesRisk loss π) : Q.IsGarblingOf P := by
  classical
  have := Fintype.ofFinite Θ
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  -- The matrices of all garblings of `P`.
  let L : (Y → Z → ℝ) →ₗ[ℝ] (Θ → Z → ℝ) :=
    { toFun := fun k θ z => ∑ y, (P θ).weights y * k y z
      map_add' := fun k k' => by
        ext θ z
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c k => by
        ext θ z
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_left_comm] }
  let D : Set (Z → ℝ) := Set.range fun p : StdSimplex ℝ Z => p.weights
  have hD : IsCompact D := isCompact_range
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ Z).continuous
  let S : Set (Θ → Z → ℝ) := L '' Set.univ.pi fun _ => D
  have hconv : Convex ℝ S := (convex_pi fun _ _ => convex_range_weights Z).linear_image L
  have hclosed : IsClosed S :=
    ((isCompact_univ_pi fun _ => hD).image
      L.continuous_of_finiteDimensional).isClosed
  have hL (K : Experiment Y Z) (θ : Θ) (z : Z) :
      L (fun y => (K y).weights) θ z = (P.postprocess K θ).weights z := by
    rw [weights_postprocess, iConvexComb_eq_univ_sum]
    rfl
  by_contra hQ
  have hnot : (fun θ => ((Q θ).weights : Z → ℝ)) ∉ S := by
    rintro ⟨k, hk, he⟩
    choose K hK using fun y => hk y (Set.mem_univ y)
    refine hQ ⟨K, funext fun θ => StdSimplex.weights_inj.mp (Finsupp.ext fun z => ?_)⟩
    rw [← hL, ← congrFun (congrFun he θ) z]
    exact congrFun (congrFun (congrArg L (funext hK)) θ) z
  obtain ⟨f, u, hu, hS⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
  -- The separating functional is the average of this loss.
  let e (θ : Θ) (z : Z) : ℝ := f (Pi.single θ (Pi.single z 1))
  let loss (θ : Θ) (z : Z) : ℝ := e θ z / π.weights θ
  have hf (m : Θ → Z → ℝ) : f m = ∑ θ, ∑ z, m θ z * e θ z := by
    have hm : m = ∑ θ, ∑ z, m θ z • Pi.single θ (Pi.single z 1) := by
      ext θ z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single θ (fun θ' _ h => by simp [Pi.single_eq_of_ne h.symm]) (by simp),
        Finset.sum_eq_single z (fun z' _ h => by simp [Pi.single_eq_of_ne h.symm]) (by simp)]
      simp
    conv_lhs => rw [hm]
    simp only [map_sum, map_smul, smul_eq_mul, e]
  have havg (R : Experiment Θ Z) : (π.iConvexComb fun θ => (R θ).iConvexComb (loss θ)) =
      f fun θ => (R θ).weights := by
    rw [hf, iConvexComb_eq_univ_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [iConvexComb_eq_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := (hπ θ).ne'
    simp only [loss]
    field_simp
  have hP : (u : EReal) ≤ P.bayesRisk loss π := by
    refine le_iInf fun δ => EReal.coe_le_coe ?_
    refine LE.le.trans_eq (hS _ ⟨fun y => (δ y).weights, fun y _ => ?_, ?_⟩).le
      (havg (P.postprocess δ)).symm
    · exact ⟨δ y, rfl⟩
    · exact funext fun θ => funext fun z => hL δ θ z
  have hQ' : Q.bayesRisk loss π < u := by
    refine (iInf_le _ (deterministic id)).trans_lt (EReal.coe_lt_coe ?_)
    exact (havg (Q.postprocess (deterministic id))).trans_lt (by rwa [postprocess_id])
  exact (hP.trans (h loss)).not_gt hQ'

/-- **Blackwell's theorem** for finitely many states and signals. The experiment `Q` is a garbling
of `P` if and only if `P` has at most the Bayes risk of `Q` for every prior and every loss. It is
enough to use the signals of `Q` as actions.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), §4.3,
Theorem 4.3.2 and Remark 4.3.1. -/
theorem isGarblingOf_iff_forall_bayesRisk_le [Nonempty Θ] :
    Q.IsGarblingOf P ↔
      ∀ (loss : Θ → Z → ℝ) (π : StdSimplex ℝ Θ), P.bayesRisk loss π ≤ Q.bayesRisk loss π := by
  refine ⟨fun h loss π => h.bayesRisk_le loss π, fun h => ?_⟩
  classical
  have := Fintype.ofFinite Θ
  -- The uniform prior has full support.
  have hcard : (0 : ℝ) < Fintype.card Θ := Nat.cast_pos.mpr Fintype.card_pos
  let π : StdSimplex ℝ Θ :=
    { weights := Finsupp.equivFunOnFinite.symm fun _ => (Fintype.card Θ : ℝ)⁻¹
      nonneg := fun _ => (inv_pos.mpr hcard).le
      total := by simp [Finsupp.sum_fintype, hcard.ne'] }
  exact isGarblingOf_of_forall_bayesRisk_le (π := π) (fun _ => inv_pos.mpr hcard) fun loss =>
    h loss π

end

end GameTheoryLib.Experiment

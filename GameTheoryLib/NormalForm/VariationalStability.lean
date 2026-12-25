module

public import GameTheoryLib.NormalForm.ConcaveVI
public import GameTheoryLib.NormalForm.Potential.Weighted

import GameTheoryLib.MathlibExtras.FirstOrder
import GameTheoryLib.MathlibExtras.PiL2
import GameTheoryLib.NormalForm.Potential.Concave
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith

/-!
# Variational stability in games

A variationally stable set for the weighted payoff gradients consists of the pure Nash
equilibria, also when payoffs are not concave. Strict monotonicity makes the unique
equilibrium stable. The maximizers of a concave weighted potential are stable when each
gradient is scaled by the inverse weight. The gradients can differ from those of the
potential, which only constrains payoffs at feasible profiles, but the two agree along
feasible displacements.
-/

namespace GameTheoryLib.ConstrainedGame

public section

open MathlibExtras Set
open scoped RealInnerProductSpace

section Nash

variable {N : Type*} [Fintype N] [DecidableEq N] {V : N → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] [∀ i, CompleteSpace (V i)] {G : ConstrainedGame N V ℝ}
  {r : N → ℝ} {T : Set (PiLp 2 V)}

/-- A pure Nash equilibrium of a game with convex action sets solves the variational
inequality for the weighted payoff gradients. The payoffs need not be concave.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 2.1. -/
theorem solvesVI_of_isNashEquilibrium (hr : ∀ i, 0 < r i) (hv : ∀ i, Convex ℝ (G.actions i))
    {σ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hd : ∀ i, DifferentiableAt ℝ (G.ownPayoff (G.profileEquiv σ).val i) (σ i).val) :
    SolvesVI G.feasible (G.weightedGradient r) (G.profileEquiv σ) := by
  let x := G.profileEquiv σ
  refine (inner_sub_nonneg_on_pi_iff x.property (G.weightedGradient r x)).mpr fun i a ha => ?_
  have h := ((G.isNashEquilibrium_iff_isMaxOn σ).mp hσ i).isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hd i).hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset ((hv i).segment_subset (σ i).property ha))
  change 0 ≤ ⟪(-r i) • gradient (G.ownPayoff x.val i) (σ i).val, a - (σ i).val⟫
  rw [real_inner_smul_left, inner_gradient_left, neg_mul, ← mul_neg]
  exact mul_nonneg (hr i).le (neg_nonneg.mpr h)

/-- A stable set for the weighted payoff gradients consists of exactly the pure Nash
equilibria. The payoffs need not be concave and the gradients need not be continuous.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Proposition 2.7(c). -/
theorem isNashEquilibrium_iff_mem_of_isVariationallyStable (hr : ∀ i, 0 < r i)
    (hv : ∀ i, Convex ℝ (G.actions i))
    (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))
    (hT : IsVariationallyStable G.feasible (G.weightedGradient r) T)
    (σ : G.toStrategicGame.Profile) :
    G.toStrategicGame.IsNashEquilibrium σ ↔ (G.profileEquiv σ : PiLp 2 V) ∈ T := by
  refine ⟨fun hσ => hT.mem_of_solvesVI (solvesVI_of_isNashEquilibrium hr hv hσ
    (hd _ (G.profileEquiv σ).property)), fun hσ => ?_⟩
  refine (G.isNashEquilibrium_iff_isMaxOn σ).mpr fun i => isMaxOn_iff.mpr fun a ha => ?_
  let p : PiLp 2 V := G.profileEquiv σ
  -- Along the segment from `p i` to `a`, the payoff of player `i` never increases.
  let c : ℝ → V i := fun t => p i + t • (a - p i)
  let z : ℝ → PiLp 2 V := fun t => WithLp.toLp 2 (Function.update p.ofLp i (c t))
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z t ∈ G.feasible :=
    (Function.forall_update_iff p.ofLp fun j b => b ∈ G.actions j).mpr
      ⟨(hv i).add_smul_sub_mem (σ i).property ha ht, fun j _ => (σ j).property⟩
  have hzi (t : ℝ) : z t i = c t := by simp [z]
  have hown (t : ℝ) : G.ownPayoff (z t) i = G.ownPayoff p i := by
    funext b
    simp [ownPayoff, z]
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t => G.ownPayoff p i (c t))
      (fderiv ℝ (G.ownPayoff p i) (c t) (a - p i)) t := by
    have h := hd _ (hz t ht) i
    rw [hown, hzi] at h
    have hc : HasDerivAt c (a - p i) t := by
      simpa [c] using ((hasDerivAt_id t).smul_const (a - p i)).const_add (p i)
    exact h.hasFDerivAt.comp_hasDerivAt t hc
  have hanti : AntitoneOn (fun t => G.ownPayoff p i (c t)) (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
    all_goals rw [interior_Icc]
    · exact fun t ht => (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h := hT.nonneg p hσ _ (hz t (Ioo_subset_Icc_self ht))
      rw [PiLp.inner_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        fun j _ hj => by simp [z, hj]] at h
      change 0 ≤ ⟪(-r i) • gradient (G.ownPayoff (z t) i) (z t i), z t i - p i⟫ at h
      rw [hown, hzi, add_sub_cancel_left, real_inner_smul_left, real_inner_smul_right,
        inner_gradient_left] at h
      rw [(hderiv t (Ioo_subset_Icc_self ht)).deriv]
      by_contra! hpos
      linarith only [h, mul_pos (hr i) (mul_pos ht.1 hpos)]
  change G.ownPayoff p i a ≤ G.ownPayoff p i (p i)
  have h := hanti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [c, zero_smul, add_zero, one_smul, add_sub_cancel] using h

/-- If the weighted payoff gradients are strictly monotone, the pure Nash equilibrium is
variationally stable.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), Corollary 2.4. -/
theorem isVariationallyStable_of_strictlyMonotoneOn (hr : ∀ i, 0 < r i)
    (hv : ∀ i, Convex ℝ (G.actions i)) {σ : G.toStrategicGame.Profile}
    (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hd : ∀ i, DifferentiableAt ℝ (G.ownPayoff (G.profileEquiv σ).val i) (σ i).val)
    (hmono : StrictlyMonotoneOn G.feasible (G.weightedGradient r)) :
    IsVariationallyStable G.feasible (G.weightedGradient r) {(G.profileEquiv σ : PiLp 2 V)} :=
  (solvesVI_of_isNashEquilibrium hr hv hσ hd).isVariationallyStable hmono

end Nash

section Potential

variable {N : Type*} [Fintype N] [DecidableEq N] {E : N → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] {G : ConstrainedGame N E ℝ}
  {w : N → ℝ} {P : PiLp 2 E → ℝ}

omit [Fintype N] [∀ i, CompleteSpace (E i)] in
private theorem fderiv_ownPayoff_eq [Finite N] (hv : Convex ℝ G.feasible)
    (hP : G.toStrategicGame.IsWeightedPotential w fun σ => P (G.profileEquiv σ))
    {x y : PiLp 2 E} (hx : x ∈ G.feasible) (hy : y ∈ G.feasible) {D : PiLp 2 E →L[ℝ] ℝ}
    (hD : HasFDerivWithinAt P D G.feasible x) (i : N)
    (hd : DifferentiableAt ℝ (G.ownPayoff x i) (x i)) :
    fderiv ℝ (G.ownPayoff x i) (x i) (y i - x i) =
      w i * D (WithLp.toLp 2 (Function.update x.ofLp i (y i)) - x) := by
  cases nonempty_fintype N
  let z : PiLp 2 E := WithLp.toLp 2 (Function.update x.ofLp i (y i))
  have hz : z ∈ G.feasible :=
    (Function.forall_update_iff x.ofLp (fun j b => b ∈ G.actions j)).mpr ⟨hy i, fun j _ => hx j⟩
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • (z - x) ∈ G.feasible :=
    hv.add_smul_sub_mem hx hz ht
  have hcoord (t : ℝ) : (x + t • (z - x)) i = x i + t • (y i - x i) := by simp [z]
  have hline (t : ℝ) : x + t • (z - x) =
      WithLp.toLp 2 (Function.update x.ofLp i (x i + t • (y i - x i))) := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [z]
    · simp [z, hj]
  have hu : HasDerivWithinAt (fun t : ℝ => G.ownPayoff x i (x i + t • (y i - x i)))
      (fderiv ℝ (G.ownPayoff x i) (x i) (y i - x i)) (Icc 0 1) 0 := by
    have hc : HasDerivAt (fun t : ℝ => x i + t • (y i - x i)) (y i - x i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y i - x i)).const_add (x i)
    have hf : HasFDerivAt (G.ownPayoff x i) (fderiv ℝ (G.ownPayoff x i) (x i))
        (x i + (0 : ℝ) • (y i - x i)) := by simpa using hd.hasFDerivAt
    exact (hf.comp_hasDerivAt 0 hc).hasDerivWithinAt
  have hp : HasDerivWithinAt (fun t : ℝ => P (x + t • (z - x))) (D (z - x)) (Icc 0 1) 0 := by
    have hc : HasDerivWithinAt (fun t : ℝ => x + t • (z - x)) (z - x) (Icc 0 1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).const_add x).hasDerivWithinAt
    have hf : HasFDerivWithinAt P D G.feasible (x + (0 : ℝ) • (z - x)) := by simpa using hD
    exact hf.comp_hasDerivWithinAt 0 hc hmem
  have hrel : ∀ t ∈ Icc (0 : ℝ) 1, G.ownPayoff x i (x i + t • (y i - x i)) =
      w i * P (x + t • (z - x)) + (G.ownPayoff x i (x i) - w i * P x) := by
    intro t ht
    let σ := G.profileEquiv.symm ⟨x, hx⟩
    let a : G.actions i := ⟨x i + t • (y i - x i), hcoord t ▸ hmem t ht i⟩
    have h := hP σ i a
    have hval : (fun j => (Function.update σ i a j).val) = Function.update x.ofLp i a.val :=
      funext (Function.apply_update (fun j (b : G.actions j) => b.val) σ i a)
    have hpay : G.toStrategicGame.payoff (Function.update σ i a) i = G.ownPayoff x i a.val :=
      congrArg (fun v => G.payoff v i) hval
    have hself : G.toStrategicGame.payoff σ i = G.ownPayoff x i (x i) :=
      congrArg (fun v => G.payoff v i) (Function.update_eq_self i x.ofLp).symm
    have hpot : (G.profileEquiv (Function.update σ i a) : PiLp 2 E) = x + t • (z - x) :=
      (congrArg (WithLp.toLp 2) hval).trans (hline t).symm
    simp only [StrategicGame.deviate, hpay, hself, hpot, smul_eq_mul] at h
    have hσ : (G.profileEquiv σ : PiLp 2 E) = x := rfl
    rw [hσ] at h
    linarith only [h]
  have hu' := ((hp.const_mul (w i)).add_const (G.ownPayoff x i (x i) - w i * P x)).congr hrel
    (hrel 0 (left_mem_Icc.mpr zero_le_one))
  exact (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one)).eq_deriv _ hu hu'

/-- Scaling the payoff gradients by the inverse weights gives the negative derivative of a
weighted potential along every feasible displacement. -/
theorem inner_weightedGradient_sub (hw : ∀ i, 0 < w i) (hv : Convex ℝ G.feasible)
    (hP : G.toStrategicGame.IsWeightedPotential w fun σ => P (G.profileEquiv σ))
    {x y : PiLp 2 E} (hx : x ∈ G.feasible) (hy : y ∈ G.feasible) {D : PiLp 2 E →L[ℝ] ℝ}
    (hD : HasFDerivWithinAt P D G.feasible x)
    (hd : ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i)) :
    ⟪G.weightedGradient (fun i => (w i)⁻¹) x, x - y⟫ = D (y - x) := by
  have hsum : y - x = ∑ i, (WithLp.toLp 2 (Function.update x.ofLp i (y i)) - x) := by
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp
    · intro i _ hij
      simp [hij.symm]
  rw [hsum, map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪(-(w i)⁻¹) • gradient (G.ownPayoff x i) (x i), x i - y i⟫ = _
  rw [real_inner_smul_left, inner_gradient_left, ← neg_sub (y i), map_neg, neg_mul_neg,
    fderiv_ownPayoff_eq hv hP hx hy hD i (hd i), inv_mul_cancel_left₀ (hw i).ne']

omit [Fintype N] [∀ i, CompleteSpace (E i)] in
/-- For a concave differentiable weighted potential, the Nash profiles are exactly the
maximizers of the potential. -/
theorem image_isNashEquilibrium_eq [Finite N] (hw : ∀ i, 0 < w i)
    (hP : G.toStrategicGame.IsWeightedPotential w fun σ => P (G.profileEquiv σ))
    (hconc : ConcaveOn ℝ G.feasible P) (hPd : DifferentiableOn ℝ P G.feasible) :
    (fun σ => (G.profileEquiv σ : PiLp 2 E)) '' {σ | G.toStrategicGame.IsNashEquilibrium σ} =
      {p | p ∈ G.feasible ∧ IsMaxOn P G.feasible p} := by
  cases nonempty_fintype N
  have hiff (σ : G.toStrategicGame.Profile) :=
    isNashEquilibrium_iff_isMaxOn_potential (hP.isOrdinalPotential hw) hconc σ
      (hPd _ (G.profileEquiv σ).property)
  ext p
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨(G.profileEquiv σ).property, (hiff σ).mp hσ⟩
  · rintro ⟨hp, hmax⟩
    exact ⟨G.profileEquiv.symm ⟨p, hp⟩, (hiff _).mpr hmax, rfl⟩

variable (hw : ∀ i, 0 < w i)
  (hP : G.toStrategicGame.IsWeightedPotential w fun σ => P (G.profileEquiv σ))
  (hconc : ConcaveOn ℝ G.feasible P) (hPd : DifferentiableOn ℝ P G.feasible)
  (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))

include hw hP hconc hPd hd

/-- The potential gap to any feasible point is at most the inner product of the scaled
payoff gradients with the displacement from this point. -/
theorem sub_le_inner_weightedGradient {x y : PiLp 2 E} (hx : x ∈ G.feasible)
    (hy : y ∈ G.feasible) :
    P y - P x ≤ ⟪G.weightedGradient (fun i => (w i)⁻¹) x, x - y⟫ := by
  rw [inner_weightedGradient_sub hw hconc.1 hP hx hy (hPd x hx).hasFDerivWithinAt (hd x hx)]
  exact sub_le_fderiv_of_concaveOn hconc hx (hPd x hx).hasFDerivWithinAt hy

/-- The maximizers of a concave differentiable weighted potential form a variationally
stable set for the payoff gradients scaled by the inverse weights.

Reference: Mertikopoulos & Zhou, *Learning in games with continuous action sets and
unknown payoff functions* (2019), §2.4, Example 2.4, for exact potentials. -/
theorem isVariationallyStable_of_concaveOn_potential
    (hne : ∃ p ∈ G.feasible, IsMaxOn P G.feasible p) :
    IsVariationallyStable G.feasible (G.weightedGradient fun i => (w i)⁻¹)
      {p | p ∈ G.feasible ∧ IsMaxOn P G.feasible p} := by
  have hle {x p : PiLp 2 E} (hx : x ∈ G.feasible) (hp : p ∈ G.feasible) :=
    sub_le_inner_weightedGradient hw hP hconc hPd hd hx hp
  refine ⟨hne, fun p hp => hp.1, fun p hp x hx => ?_, fun p hp x hx => ⟨fun h0 => ?_, fun h => ?_⟩⟩
  · exact (sub_nonneg.mpr (isMaxOn_iff.mp hp.2 x hx)).trans (hle hx hp.1)
  · refine ⟨hx, isMaxOn_iff.mpr fun y hy => ?_⟩
    have := (hle hx hp.1).trans_eq h0
    linarith only [this, isMaxOn_iff.mp hp.2 y hy]
  · refine le_antisymm ?_ ((sub_nonneg.mpr (isMaxOn_iff.mp hp.2 x hx)).trans (hle hx hp.1))
    rw [inner_weightedGradient_sub hw hconc.1 hP hx hp.1 (hPd x hx).hasFDerivWithinAt (hd x hx)]
    exact (isMaxOn_iff_fderiv_nonpos hconc hx (hPd x hx).hasFDerivWithinAt).mp h.2 p hp.1

end Potential

end

end GameTheoryLib.ConstrainedGame

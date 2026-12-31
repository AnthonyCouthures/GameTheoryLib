module

public import GameTheoryLib.Dynamic.LQ.ZeroSum.Verification
public import Mathlib.Order.Filter.AtTopBot.Defs

import GameTheoryLib.MathlibExtras.SchurComplement
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Instances.Matrix

/-!
# Solvability for a large weight of the disturbance

The theorems on finite-horizon zero-sum linear-quadratic games assume `WellPosed`. If the state
weights are positive semidefinite and the control weights are positive definite, then this holds for
all large `γ`. So such a game has a feedback saddle and a disturbance attenuation bound for all
large `γ`, without a condition on the Riccati recursion.

For large `γ`, the Riccati matrices converge to those of the game without a disturbance. So they are
bounded, and `γ ^ 2` exceeds the quadratic gain of the disturbance at each step.
-/

namespace GameTheoryLib.ZeroSumLQGame

public section

open DynamicGame Filter MathlibExtras Matrix Topology

/-- A bounded family of quadratic forms is eventually dominated by `γ ^ 2`. -/
private theorem eventually_posDef_sq_smul_one_sub {p : Type*} [Finite p] [DecidableEq p]
    {M : ℝ → Matrix p p ℝ} {M₀ : Matrix p p ℝ} (hM : Tendsto M atTop (𝓝 M₀))
    (hs : ∀ᶠ γ in atTop, (M γ).IsSymm) :
    ∀ᶠ γ in atTop, (γ ^ 2 • (1 : Matrix p p ℝ) - M γ).PosDef := by
  have := Fintype.ofFinite p
  let C := ∑ i, ∑ j, |M₀ i j| + 1
  have hC : ∀ᶠ γ in atTop, ∀ i j, |M γ i j| ≤ C := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h : Tendsto (fun γ => |M γ i j|) atTop (𝓝 |M₀ i j|) :=
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i)) j).abs
    refine (h.eventually_lt_const (lt_of_le_of_lt ?_ (lt_add_one _))).mono fun _ h => h.le
    exact (Finset.single_le_sum (f := fun j => |M₀ i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M₀ i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hC₀ : 0 ≤ C := by positivity
  filter_upwards [hC, hs, (tendsto_pow_atTop two_ne_zero).eventually_gt_atTop
    (C * Fintype.card p)] with γ hγ hs hlt
  refine .of_dotProduct_mulVec_pos ((isSymm_one.smul _).sub hs) fun x hx => ?_
  have hx₂ : 0 < x ⬝ᵥ x := by simpa using dotProduct_star_self_pos_iff.mpr hx
  have hbound : x ⬝ᵥ M γ *ᵥ x ≤ C * Fintype.card p * (x ⬝ᵥ x) := by
    calc x ⬝ᵥ M γ *ᵥ x = ∑ i, ∑ j, x i * (M γ i j * x j) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, C * (|x i| * |x j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          calc x i * (M γ i j * x j) ≤ |x i * (M γ i j * x j)| := le_abs_self _
            _ = |M γ i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul, mul_left_comm]
            _ ≤ _ := mul_le_mul_of_nonneg_right (hγ i j) (by positivity)
      _ = C * (∑ i, |x i|) ^ 2 := by
          simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
      _ ≤ C * (Fintype.card p * ∑ i, |x i| ^ 2) :=
          mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := Finset.univ)) hC₀
      _ = _ := by simp only [sq_abs, dotProduct, ← sq, mul_assoc]
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  linarith [mul_lt_mul_of_pos_right hlt hx₂]

variable {T : ℕ} {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq n]
  [DecidableEq m] [DecidableEq p] {G : ZeroSumLQGame T n m p}

omit [DecidableEq p] in
/-- One backward step: if the next Riccati matrices converge, then so do the current ones. -/
private theorem tendsto_riccati_castSucc (hR : ∀ t, (G.R t).PosDef) {t : Fin T}
    {P : Matrix n n ℝ} (hP : P.PosSemidef)
    (hlim : Tendsto (fun γ => G.riccati γ t.succ) atTop (𝓝 P)) :
    ∃ P', Tendsto (fun γ => G.riccati γ t.castSucc) atTop (𝓝 P') := by
  classical
  have hzero : Tendsto (fun γ : ℝ => (γ ^ 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero)
  let L := 1 + G.B t * (G.R t)⁻¹ * (G.B t)ᵀ * P
  have hL : Tendsto (fun γ => G.lambda γ t (G.riccati γ t.succ)) atTop (𝓝 L) := by
    have h : Continuous fun z : ℝ × Matrix n n ℝ =>
        1 + (G.B t * (G.R t)⁻¹ * (G.B t)ᵀ - z.1 • (G.D t * (G.D t)ᵀ)) * z.2 := by fun_prop
    have h' := (h.tendsto (0, P)).comp (hzero.prodMk_nhds hlim)
    simp only [zero_smul, sub_zero] at h'
    exact h'
  -- The limit is the matrix of the game without a disturbance, which is invertible.
  have hunit : IsUnit L := by
    let H : ZeroSumLQGame T n m p := { G with D := 0 }
    have := isUnit_lambda (G := H) (γ := 1) (t := t) one_ne_zero (hR t) hP
      (by simpa [H, curvature] using PosDef.one)
    simpa [H, lambda, L] using this
  have hinv : Tendsto (fun γ => (G.lambda γ t (G.riccati γ t.succ))⁻¹) atTop (𝓝 L⁻¹) := by
    refine (continuousAt_matrix_inv L ?_).tendsto.comp hL
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ((isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have h : Continuous fun z : Matrix n n ℝ × Matrix n n ℝ =>
      G.Q t.castSucc + (G.A t)ᵀ * z.1 * z.2 * G.A t := by fun_prop
  refine ⟨_, ((h.tendsto (P, L⁻¹)).comp (hlim.prodMk_nhds hinv)).congr fun γ => ?_⟩
  exact (G.riccati_castSucc γ t).symm

/-- **Solvability for a large weight of the disturbance.** If the state weights are positive
semidefinite and the control weights are positive definite, then the game is well posed for all
large `γ`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.3.1, (3.29a). -/
theorem eventually_wellPosed (hQ : ∀ s, (G.Q s).PosSemidef) (hR : ∀ t, (G.R t).PosDef) :
    ∀ᶠ γ in atTop, G.WellPosed γ := by
  have hcurv (t : Fin T) {P : Matrix n n ℝ}
      (hlim : Tendsto (fun γ => G.riccati γ t.succ) atTop (𝓝 P))
      (hpos : ∀ᶠ γ in atTop, (G.riccati γ t.succ).PosSemidef) :
      ∀ᶠ γ in atTop, (G.curvature γ t (G.riccati γ t.succ)).PosDef := by
    have h : Continuous fun P : Matrix n n ℝ => (G.D t)ᵀ * P * G.D t := by fun_prop
    exact eventually_posDef_sq_smul_one_sub ((h.tendsto P).comp hlim)
      (hpos.mono fun γ h => (posSemidef_transpose_mul_mul_same h (G.D t)).isHermitian)
  have key (s : Fin (T + 1)) : (∀ᶠ γ in atTop, (G.riccati γ s).PosSemidef) ∧
      ∃ P, Tendsto (fun γ => G.riccati γ s) atTop (𝓝 P) := by
    induction s using Fin.reverseInduction with
    | last => simpa only [riccati_last] using ⟨.of_forall fun _ => hQ _, _, tendsto_const_nhds⟩
    | cast t ih =>
      obtain ⟨hpos, P, hlim⟩ := ih
      have hP := isClosed_setOfPred_posSemidef.mem_of_tendsto hlim hpos
      refine ⟨?_, tendsto_riccati_castSucc hR hP hlim⟩
      filter_upwards [hpos, hcurv t hlim hpos, eventually_gt_atTop 0] with γ hP hS hγ
      exact posSemidef_riccati_castSucc hγ.ne' (hQ _) (hR t) hP hS
  have hall : ∀ᶠ γ in atTop, ∀ t, (G.curvature γ t (G.riccati γ t.succ)).PosDef :=
    eventually_all.mpr fun t =>
      let ⟨hpos, _, hlim⟩ := key t.succ
      hcurv t hlim hpos
  filter_upwards [hall, eventually_gt_atTop 0] with γ hS hγ
  exact ⟨hγ, hQ, hR, hS⟩

omit [DecidableEq n] [DecidableEq m] [DecidableEq p] in
/-- **Feedback saddles for large attenuation levels.** With positive semidefinite state weights
and positive definite control weights, a feedback saddle exists for all sufficiently large `γ`.
No additional condition on the Riccati recursion is needed.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(ii) and (3.29a). -/
theorem eventually_exists_isFeedbackSaddle (hQ : ∀ s, (G.Q s).PosSemidef)
    (hR : ∀ t, (G.R t).PosDef) :
    ∀ᶠ γ in atTop, ∃ (u : Fin T → (n → ℝ) → m → ℝ) (w : Fin T → (n → ℝ) → p → ℝ),
      (G.toDynamicGame γ).IsFeedbackSaddle u w := by
  classical
  exact (eventually_wellPosed hQ hR).mono fun γ h => ⟨_, _, h.isFeedbackSaddle⟩

omit [DecidableEq n] [DecidableEq m] [DecidableEq p] in
/-- **Disturbance attenuation.** Assume positive semidefinite state weights and positive definite
control weights. For all sufficiently large `γ`, some state feedback keeps the output energy from
rest at or below `γ²` times the disturbance energy, even if the disturbance sees the control.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.3.1, (3.28b) and (3.29a). -/
theorem eventually_exists_attenuation (hQ : ∀ s, (G.Q s).PosSemidef)
    (hR : ∀ t, (G.R t).PosDef) :
    ∀ᶠ γ in atTop, ∃ u : Fin T → (n → ℝ) → m → ℝ, ∀ {Y : Fin T → Type*}
      (J : AdversaryObservation (n → ℝ) (m → ℝ) (p → ℝ) Y) (q : Policy Y (p → ℝ)),
      let play := jointAction stateFeedback J u q
      let k := (G.toDynamicGame γ).trajectory 0 play (Fin.last T)
      G.outputEnergy k ≤ γ ^ 2 * disturbanceEnergy k := by
  classical
  exact (eventually_wellPosed hQ hR).mono fun γ h => ⟨_, h.hinf_bound⟩

end

end GameTheoryLib.ZeroSumLQGame

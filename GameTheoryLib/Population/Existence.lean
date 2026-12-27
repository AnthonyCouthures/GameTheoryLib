module

public import GameTheoryLib.Population.Replicator

import GameTheoryLib.MathlibExtras.GlobalSolution
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence and uniqueness for the replicator dynamics

If payoffs are Lipschitz, then exactly one path of the replicator dynamics starts at every state,
and it exists for all nonnegative times.

The proof of existence works with scores. The score of an action is its accumulated payoff, and its
share is proportional to its initial share times the exponential of its score. The scores solve a
differential equation with a bounded Lipschitz vector field on the whole space, so the state never
has to be kept inside the simplex.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity MathlibExtras Set
open scoped NNReal

variable {A : Type*} [Fintype A] {G : PopulationGame A} {K : ℝ}

/-- The normalization of the exponential weights. -/
private noncomputable def mass (p : MixedStrategy A) (S : A → ℝ) : ℝ :=
  ∑ a, p.weights a * Real.exp (S a)

private theorem mass_pos (p : MixedStrategy A) (S : A → ℝ) : 0 < mass p S := by
  refine (Finset.sum_nonneg fun a _ => mul_nonneg (p.weights_nonneg a)
    (Real.exp_pos _).le).lt_of_ne fun h => ?_
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (p.weights_nonneg a)
    (Real.exp_pos _).le).mp h.symm
  have h₂ : ∑ a, p.weights a = 0 := Finset.sum_eq_zero fun a ha =>
    (mul_eq_zero.mp (h₁ a ha)).resolve_right (Real.exp_pos _).ne'
  rw [StdSimplex.total_of_fintype] at h₂
  exact one_ne_zero h₂

/-- The initial shares `p`, reweighted by the exponentials of the scores. -/
private noncomputable def tilt (p : MixedStrategy A) (S : A → ℝ) : MixedStrategy A where
  weights := Finsupp.equivFunOnFinite.symm fun a => p.weights a * Real.exp (S a) / mass p S
  nonneg a := div_nonneg (mul_nonneg (p.weights_nonneg a) (Real.exp_pos _).le) (mass_pos p S).le
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ a, p.weights a * Real.exp (S a) / mass p S = 1
    rw [← Finset.sum_div]
    exact div_self (mass_pos p S).ne'

private theorem tilt_weights (p : MixedStrategy A) (S : A → ℝ) (a : A) :
    (tilt p S).weights a = p.weights a * Real.exp (S a) / mass p S := rfl

private theorem tilt_zero (p : MixedStrategy A) : tilt p 0 = p := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  simp [tilt_weights, mass, StdSimplex.total_of_fintype]

private theorem exp_mul_tilt_le (p : MixedStrategy A) (S T : A → ℝ) (a : A) :
    Real.exp (-(2 * ‖S - T‖)) * (tilt p T).weights a ≤ (tilt p S).weights a := by
  have hd (b : A) : |S b - T b| ≤ ‖S - T‖ := norm_le_pi_norm (S - T) b
  have hmass : mass p S ≤ Real.exp ‖S - T‖ * mass p T := by
    rw [mass, mass, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hd b)).2]))
      (p.weights_nonneg b)
  rw [tilt_weights, tilt_weights, le_div_iff₀ (mass_pos p S)]
  have hexp : Real.exp (-(2 * ‖S - T‖)) * Real.exp (T a) * Real.exp ‖S - T‖ ≤ Real.exp (S a) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hd a)).1])
  have hT := mass_pos p T
  calc Real.exp (-(2 * ‖S - T‖)) * (p.weights a * Real.exp (T a) / mass p T) * mass p S
      ≤ Real.exp (-(2 * ‖S - T‖)) * (p.weights a * Real.exp (T a) / mass p T) *
          (Real.exp ‖S - T‖ * mass p T) :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg (Real.exp_pos _).le
          (div_nonneg (mul_nonneg (p.weights_nonneg a) (Real.exp_pos _).le) hT.le))
    _ = p.weights a * (Real.exp (-(2 * ‖S - T‖)) * Real.exp (T a) * Real.exp ‖S - T‖) := by
        field_simp
    _ ≤ p.weights a * Real.exp (S a) := mul_le_mul_of_nonneg_left hexp (p.weights_nonneg a)

/-- The shares are a Lipschitz function of the scores. -/
private theorem l1Dist_tilt_le (p : MixedStrategy A) (S T : A → ℝ) :
    l1Dist (tilt p S) (tilt p T) ≤ 4 * ‖S - T‖ := by
  have hexp : 1 - 2 * ‖S - T‖ ≤ Real.exp (-(2 * ‖S - T‖)) := by
    linarith [Real.add_one_le_exp (-(2 * ‖S - T‖))]
  have key (a : A) : |(tilt p S).weights a - (tilt p T).weights a| ≤
      2 * ‖S - T‖ * ((tilt p S).weights a + (tilt p T).weights a) := by
    have h₁ := exp_mul_tilt_le p S T a
    have h₂ := exp_mul_tilt_le p T S a
    rw [norm_sub_rev] at h₂
    have hs := (tilt p S).weights_nonneg a
    have ht := (tilt p T).weights_nonneg a
    have h₃ := mul_le_mul_of_nonneg_right hexp hs
    have h₄ := mul_le_mul_of_nonneg_right hexp ht
    have h₅ := mul_nonneg (norm_nonneg (S - T)) hs
    have h₆ := mul_nonneg (norm_nonneg (S - T)) ht
    rw [abs_le]
    constructor <;> linarith
  refine (Finset.sum_le_sum fun a _ => key a).trans_eq ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, StdSimplex.total_of_fintype,
    StdSimplex.total_of_fintype]
  ring

/-- Lipschitz payoffs are bounded, and the constant can be taken nonnegative. -/
private theorem IsLipschitz.exists_bound (hK : G.IsLipschitz K) (p : MixedStrategy A) :
    ∃ L M : ℝ≥0, G.IsLipschitz L ∧ ∀ x a, |G.payoff x a| ≤ M := by
  have hL : G.IsLipschitz K.toNNReal := fun x y a => (hK x y a).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (l1Dist_nonneg x y))
  refine ⟨K.toNNReal, ⟨∑ a, |G.payoff p a| + K.toNNReal * 2, by positivity⟩, hL, fun x a => ?_⟩
  have h₁ := (hL x p a).trans (mul_le_mul_of_nonneg_left (l1Dist_le_two x p)
    K.toNNReal.coe_nonneg)
  have h₂ : |G.payoff p a| ≤ ∑ a, |G.payoff p a| :=
    Finset.single_le_sum (f := fun a => |G.payoff p a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ a)
  have h₃ := abs_sub_abs_le_abs_sub (G.payoff x a) (G.payoff p a)
  change |G.payoff x a| ≤ ∑ a, |G.payoff p a| + K.toNNReal * 2
  linarith

/-- If payoffs are Lipschitz, then a path of the replicator dynamics starts at every state and
exists for all nonnegative times.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.3. There, for every mean dynamic with a Lipschitz vector field. -/
theorem IsLipschitz.exists_isReplicatorSolution (hK : G.IsLipschitz K) (p : MixedStrategy A) :
    ∃ x, G.IsReplicatorSolution x ∧ x 0 = p := by
  obtain ⟨L, M, hL, hM⟩ := hK.exists_bound p
  have hlip : LipschitzWith (L * 4) fun S : A → ℝ => G.payoff (tilt p S) := by
    refine LipschitzWith.of_dist_le_mul fun S T => ?_
    rw [dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    refine (hL (tilt p S) (tilt p T) a).trans ?_
    rw [NNReal.coe_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (l1Dist_tilt_le p S T) L.coe_nonneg
  obtain ⟨S, hS₀, hS⟩ := exists_forall_hasDerivWithinAt_Ici hlip (L := M)
    (fun S => (pi_norm_le_iff_of_nonneg M.coe_nonneg).mpr fun a => hM _ a) 0
  refine ⟨fun t => tilt p (S t), fun t ht a => ?_, (congrArg (tilt p) hS₀).trans (tilt_zero p)⟩
  have hd (b : A) : HasDerivWithinAt (fun s => p.weights b * Real.exp (S s b))
      (p.weights b * Real.exp (S t b) * G.payoff (tilt p (S t)) b) (Ici 0) t :=
    (((hasDerivWithinAt_pi.mp (hS t ht) b).exp).const_mul (p.weights b)).congr_deriv (by ring)
  have hmass : HasDerivWithinAt (fun s => mass p (S s))
      (∑ b, p.weights b * Real.exp (S t b) * G.payoff (tilt p (S t)) b) (Ici 0) t :=
    HasDerivWithinAt.fun_sum fun b _ => hd b
  have hZ := (mass_pos p (S t)).ne'
  have havg : ∑ b, p.weights b * Real.exp (S t b) * G.payoff (tilt p (S t)) b =
      mass p (S t) * G.groupPayoff (tilt p (S t)) (tilt p (S t)) := by
    rw [groupPayoff_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [tilt_weights]
    field_simp
  rw [havg] at hmass
  refine ((hd a).fun_div hmass hZ).congr_deriv ?_
  rw [tilt_weights]
  field_simp

/-- If payoffs are Lipschitz, then two paths of the replicator dynamics that start at the same state
agree at all nonnegative times.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.3. There, for every mean dynamic with a Lipschitz vector field. -/
theorem IsReplicatorSolution.eqOn (hK : G.IsLipschitz K) {x y : ℝ → MixedStrategy A}
    (hx : G.IsReplicatorSolution x) (hy : G.IsReplicatorSolution y) (h₀ : x 0 = y 0) :
    EqOn x y (Ici 0) := by
  obtain ⟨L, M, hL, hM⟩ := hK.exists_bound (x 0)
  let e (z : MixedStrategy A) : A → ℝ := fun a => z.weights a
  have he : Function.Injective e := fun z w h =>
    StdSimplex.weights_inj.mp (Finsupp.ext fun a => congrFun h a)
  let g (z : MixedStrategy A) (a : A) : ℝ :=
    z.weights a * (G.payoff z a - G.groupPayoff z z)
  have : Nonempty (MixedStrategy A) := ⟨x 0⟩
  let v (w : A → ℝ) : A → ℝ := g (Function.invFun e w)
  have hv (z : MixedStrategy A) : v (e z) = g z :=
    congrArg g (Function.leftInverse_invFun he z)
  have hgp (z : MixedStrategy A) : |G.groupPayoff z z| ≤ M := by
    rw [abs_le]
    constructor
    · rw [← iConvexComb_const z (-(M : ℝ))]
      exact iConvexComb_mono fun a _ => (abs_le.mp (hM z a)).1
    · rw [← iConvexComb_const z (M : ℝ)]
      exact iConvexComb_mono fun a _ => (abs_le.mp (hM z a)).2
  let n : ℝ≥0 := Fintype.card A
  have hsum (z w : MixedStrategy A) : l1Dist z w ≤ n * ‖e z - e w‖ := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => norm_le_pi_norm (e z - e w) a).trans_eq ?_
    simp [n]
  have hdiff (z w : MixedStrategy A) : |G.groupPayoff z z - G.groupPayoff w w| ≤
      (L + M) * (n * ‖e z - e w‖) := by
    have h₁ : G.groupPayoff z z - G.groupPayoff w w =
        ∑ a, (z.weights a * (G.payoff z a - G.payoff w a) +
          (z.weights a - w.weights a) * G.payoff w a) := by
      rw [groupPayoff_eq_sum, groupPayoff_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h₂ (a : A) : |z.weights a * (G.payoff z a - G.payoff w a) +
        (z.weights a - w.weights a) * G.payoff w a| ≤
          z.weights a * (L * l1Dist z w) +
            |z.weights a - w.weights a| * M := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (z.weights_nonneg a)]
        exact mul_le_mul_of_nonneg_left (hL z w a) (z.weights_nonneg a)
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hM w a) (abs_nonneg _)
    rw [h₁]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => h₂ a)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, StdSimplex.total_of_fintype]
    change 1 * (L * l1Dist z w) + l1Dist z w * M ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (hsum z w) (add_nonneg L.coe_nonneg M.coe_nonneg)]
  have hlip : LipschitzOnWith (2 * M + (2 * L + M) * n) v (range e) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
    rw [hv, hv, dist_eq_norm, dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro a
    have h₁ : g z a - g w a = (z.weights a - w.weights a) * (G.payoff z a - G.groupPayoff z z) +
        w.weights a * ((G.payoff z a - G.payoff w a) -
          (G.groupPayoff z z - G.groupPayoff w w)) := by
      simp only [g]
      ring
    have h₂ : |z.weights a - w.weights a| ≤ ‖e z - e w‖ := norm_le_pi_norm (e z - e w) a
    have h₃ : |G.payoff z a - G.groupPayoff z z| ≤ 2 * M :=
      (abs_sub _ _).trans (by linarith [hM z a, hgp z])
    have h₄ : |(G.payoff z a - G.payoff w a) - (G.groupPayoff z z - G.groupPayoff w w)| ≤
        (2 * L + M) * n * ‖e z - e w‖ := by
      refine (abs_sub _ _).trans ?_
      have := (hL z w a).trans (mul_le_mul_of_nonneg_left (hsum z w) L.coe_nonneg)
      linarith [hdiff z w]
    change |g z a - g w a| ≤ (2 * M + (2 * L + M) * n) * ‖e z - e w‖
    rw [h₁]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (w.weights_nonneg a), add_mul]
    refine add_le_add ?_ ?_
    · rw [mul_comm]
      exact mul_le_mul h₃ h₂ (abs_nonneg _) (by positivity)
    · exact (mul_le_of_le_one_left (abs_nonneg _) (w.weights_apply_le_one a)).trans h₄
  have hd {z : ℝ → MixedStrategy A} (hz : G.IsReplicatorSolution z) (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => e (z s)) (v (e (z t))) (Ici 0) t := by
    rw [hv]
    exact hasDerivWithinAt_pi.mpr fun a => hz t ht a
  intro t ht
  refine he (ODE_solution_unique_of_mem_Icc_right (a := 0) (b := t) (v := fun _ => v)
    (s := fun _ => range e) (f := fun s => e (x s)) (g := fun s => e (y s))
    (fun _ _ => hlip) (fun s hs => ?_) (fun s hs => ?_) (fun s _ => ⟨x s, rfl⟩)
    (fun s hs => ?_) (fun s hs => ?_) (fun s _ => ⟨y s, rfl⟩) (congrArg e h₀) ⟨ht, le_rfl⟩)
  · exact (hd hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  · exact (hd hx s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  · exact (hd hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  · exact (hd hy s hs.1).mono (Ici_subset_Ici.mpr hs.1)

end

end GameTheoryLib.PopulationGame

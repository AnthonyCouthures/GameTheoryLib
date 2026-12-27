module

public import GameTheoryLib.Repeated.NoRegret.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

import GameTheoryLib.MathlibExtras.Hoeffding
import Mathlib.Tactic.Linarith

/-!
# Hedge with full loss feedback

Hedge minimizes cumulative loss. At round `t` it uses only the loss
vectors before `t`. A one-step exponential moment estimate controls the
change in the logarithm of the total weight for any positive learning rate.
-/

namespace GameTheoryLib.NoRegret

@[expose] public section

open Convexity Finset MathlibExtras Real

variable {A : Type*} [Fintype A] [Nonempty A] (η : ℝ) (loss : ℕ → A → ℝ)

/-- Sum of the unnormalized exponential weights just before round `t`. -/
noncomputable def hedgeMass (t : ℕ) : ℝ :=
  ∑ a, exp (-η * ∑ s ∈ range t, loss s a)

/-- The Hedge normalization is strictly positive even for signed losses. -/
theorem hedgeMass_pos (t : ℕ) : 0 < hedgeMass η loss t :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- Exponential weights normalized over all actions, with a uniform prior.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), §2.1, p. 14,
and for distributions over actions §4.2, p. 72. -/
noncomputable def hedge (t : ℕ) : MixedStrategy A where
  weights := Finsupp.equivFunOnFinite.symm fun a =>
    exp (-η * ∑ s ∈ range t, loss s a) / hedgeMass η loss t
  nonneg a := (div_pos (exp_pos _) (hedgeMass_pos η loss t)).le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ a, exp (-η * ∑ s ∈ range t, loss s a) / hedgeMass η loss t) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (hedgeMass_pos η loss t).ne'

/-- The probability of an action depends only on losses strictly before this round. -/
theorem hedge_weights (t : ℕ) (a : A) :
    (hedge η loss t).weights a =
      exp (-η * ∑ s ∈ range t, loss s a) / ∑ b, exp (-η * ∑ s ∈ range t, loss s b) := rfl

@[simp]
theorem hedge_zero : hedge η loss 0 = .barycenter := by
  ext a
  simp [hedge_weights, StdSimplex.weights_barycenter_apply, one_div]

private theorem log_mass_step (t : ℕ) (ht : ∀ a, loss t a ∈ Set.Icc (0 : ℝ) 1) :
    log (hedgeMass η loss (t + 1)) - log (hedgeMass η loss t) ≤
      -η * (hedge η loss t).iConvexComb (loss t) + η ^ 2 / 8 := by
  have hratio : hedgeMass η loss (t + 1) / hedgeMass η loss t =
      (hedge η loss t).iConvexComb fun a => exp (-η * loss t a) := by
    rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
    unfold hedgeMass
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_range_succ, mul_add, exp_add, smul_eq_mul, hedge_weights, div_mul_eq_mul_div,
      div_eq_mul_inv]
  rw [← log_div (hedgeMass_pos η loss _).ne' (hedgeMass_pos η loss _).ne',
    log_le_iff_le_exp (div_pos (hedgeMass_pos η loss _) (hedgeMass_pos η loss _)), hratio]
  simpa only [sub_zero, one_pow, mul_one, neg_sq] using
    iConvexComb_exp_le (hedge η loss t) ht (-η)

variable {η loss} {T : ℕ}

/-- Hedge competes with the best fixed action for every positive rate and
every prefix of losses in the unit interval, including the empty prefix.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), Theorem 2.2, in
the form for distributions over actions in §4.2, p. 72. -/
theorem externalRegret_hedge_le (hη : 0 < η)
    (hl : ∀ t < T, ∀ a, loss t a ∈ Set.Icc (0 : ℝ) 1) :
    externalRegret (hedge η loss) loss T ≤ log (Fintype.card A) / η + η * T / 8 := by
  have h := Finset.sum_le_sum (s := range T) fun t ht =>
    log_mass_step η loss t (hl t (mem_range.mp ht))
  have hzero : hedgeMass η loss 0 = Fintype.card A := by simp [hedgeMass]
  rw [sum_range_sub (fun t => log (hedgeMass η loss t)), hzero,
    sum_add_distrib, ← Finset.mul_sum, sum_const,
    card_range, nsmul_eq_mul] at h
  refine (externalRegret_le_iff _ _).mpr fun a => ?_
  have hlow : exp (-η * ∑ t ∈ range T, loss t a) ≤ hedgeMass η loss T :=
    single_le_sum (f := fun b => exp (-η * ∑ t ∈ range T, loss t b))
      (fun _ _ => (exp_pos _).le) (mem_univ a)
  have hlower := log_le_log (exp_pos _) hlow
  rw [log_exp] at hlower
  rw [← sub_le_iff_le_add, le_div_iff₀ hη]
  linarith only [h, hlower]

/-- At the horizon-dependent rate the cumulative regret is at most
`√(T log |A| / 2)`. Two or more actions ensure a positive rate.

Reference: Cesa-Bianchi & Lugosi, *Prediction, Learning, and Games* (2006), Theorem 2.2, in
the form for distributions over actions in §4.2, p. 72. -/
theorem externalRegret_hedge_tuned_le (hT : 0 < T) (hA : 1 < Fintype.card A)
    (hl : ∀ t < T, ∀ a, loss t a ∈ Set.Icc (0 : ℝ) 1) :
    externalRegret (hedge (√(8 * log (Fintype.card A) / T)) loss) loss T ≤
      √(T * log (Fintype.card A) / 2) := by
  let L := log (Fintype.card A)
  let r := √(8 * L / T)
  have hL : 0 < L := log_pos (by exact_mod_cast hA)
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 * T = 8 * L := by
    rw [show r ^ 2 = 8 * L / T from sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
  refine (externalRegret_hedge_le hr hl).trans_eq ?_
  change L / r + r * T / 8 = √(T * L / 2)
  rw [show L / r = r * T / 8 by rw [div_eq_iff hr.ne']; linarith only [hr2]]
  symm
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  linarith only [congrArg (fun x : ℝ => x * T) hr2]

end

end GameTheoryLib.NoRegret

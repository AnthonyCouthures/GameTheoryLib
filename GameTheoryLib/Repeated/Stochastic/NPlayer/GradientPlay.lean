module

public import GameTheoryLib.MathlibExtras.SimplexProjection
public import GameTheoryLib.Repeated.Stochastic.NPlayer.Smoothness

import GameTheoryLib.MathlibExtras.ProductLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent gradient play

At each round every player takes a step along their own policy gradient and projects the
result onto the mixed actions, state by state. They do not coordinate. In a Markov potential
game each round raises the potential, so some round has a small step, and its policy is an
approximate Nash policy.

The number of rounds is of order `1 / ε ^ 2`. This is a bound for the best round, with exact
gradients. It does not say that the last policy is close to a Nash policy, nor that the
policies converge. The mismatch bound `D` enters as `D ^ 2` and can be as large as the inverse
of the smallest probability of a first state.
-/

namespace GameTheoryLib.StochasticGame

public section

open Convexity Function MathlibExtras

variable {N S : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Fintype S] [DecidableEq S]
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- All players take a step of size `η` along their own policy gradients and project onto the
mixed actions in each state.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), equation (PGA),
with the projection in each state and for each player, as in Lemma 4.1. -/
@[expose] noncomputable def gradientStep (G : StochasticGame N S A) (μ : StdSimplex ℝ S) (η : ℝ)
    (π : Policy S A) : Policy S A :=
  fun i s => simplexProjection fun a => (π i s).weights a + η * G.policyGradient μ π i s a

/-- The policy after `t` rounds of independent gradient play from `π₀`. -/
@[expose] noncomputable def gradientPlay (G : StochasticGame N S A) (μ : StdSimplex ℝ S) (η : ℝ)
    (π₀ : Policy S A) (t : ℕ) : Policy S A :=
  (G.gradientStep μ η)^[t] π₀

variable {G : StochasticGame N S A} {μ : StdSimplex ℝ S} {π : Policy S A} {η : ℝ}

/-- For a positive step size, the policies that gradient play does not change are exactly the
policies without a positive linearized gain.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), the text after Definition 2. -/
theorem gradientStep_eq_self_iff (hη : 0 < η) :
    G.gradientStep μ η π = π ↔ G.IsApproxStationary μ 0 π := by
  have hstate : G.gradientStep μ η π = π ↔ ∀ i s (q : MixedStrategy (A i)),
      ∑ a, G.policyGradient μ π i s a * (q.weights a - (π i s).weights a) ≤ 0 := by
    have h (x : ℝ) : η * x ≤ 0 ↔ x ≤ 0 := by rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left hη]
    simp only [funext_iff, gradientStep, simplexProjection_eq_iff, add_sub_cancel_left, mul_assoc,
      ← Finset.mul_sum, h]
  rw [hstate]
  constructor
  · intro h i q
    exact Finset.sum_nonpos fun s _ => h i s (q s)
  · intro h i s q
    have := h i (update (π i) s q)
    rwa [linearGain, Finset.sum_eq_single_of_mem s (Finset.mem_univ s), update_self] at this
    intro y _ hy
    simp [update_of_ne hy]

section Step

variable {Φ : S → Policy S A → ℝ} {R L D C ε : ℝ}

/-- Toward any policy `q`, the linearized gain exceeds the gain of the step by at most `L` times
the inner product of the step with the remaining displacement. -/
private theorem linearGain_sub_le (hL : 0 < L) (i : N) (q : S → MixedStrategy (A i)) :
    G.linearGain μ π i q - G.linearGain μ π i (G.gradientStep μ (1 / L) π i) ≤
      L * ∑ s, ∑ a, ((G.gradientStep μ (1 / L) π i s).weights a - (π i s).weights a) *
        ((q s).weights a - (G.gradientStep μ (1 / L) π i s).weights a) := by
  simp only [linearGain, ← Finset.sum_sub_distrib, Finset.mul_sum (a := L)]
  refine Finset.sum_le_sum fun s _ => ?_
  have h := sum_sub_simplexProjection_mul_le_zero
    (fun a => (π i s).weights a + 1 / L * G.policyGradient μ π i s a) (q s)
  have h' := mul_nonpos_of_nonneg_of_nonpos hL.le h
  rw [Finset.mul_sum] at h'
  rw [← sub_nonpos, ← Finset.sum_sub_distrib]
  refine le_of_eq_of_le (Finset.sum_congr rfl fun a _ => ?_) h'
  change _ = L * (((π i s).weights a + 1 / L * G.policyGradient μ π i s a -
    (G.gradientStep μ (1 / L) π i s).weights a) *
      ((q s).weights a - (G.gradientStep μ (1 / L) π i s).weights a))
  field_simp
  ring

/-- The gain of the step is at least `L` times its squared length. -/
private theorem mul_sum_sq_le_linearGain (hL : 0 < L) (i : N) :
    L * ∑ s, ∑ a, ((G.gradientStep μ (1 / L) π i s).weights a - (π i s).weights a) ^ 2 ≤
      G.linearGain μ π i (G.gradientStep μ (1 / L) π i) := by
  have h := linearGain_sub_le (G := G) (μ := μ) (π := π) hL i (π i)
  have h₀ : G.linearGain μ π i (π i) = 0 := by simp [linearGain]
  have he : ∑ s, ∑ a, ((G.gradientStep μ (1 / L) π i s).weights a - (π i s).weights a) *
      ((π i s).weights a - (G.gradientStep μ (1 / L) π i s).weights a) =
        -∑ s, ∑ a, ((G.gradientStep μ (1 / L) π i s).weights a - (π i s).weights a) ^ 2 := by
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h₀, he] at h
  linarith only [h]

/-- With step size `1 / L`, one round raises a Markov potential by at least `L / 2` times the
squared length of the step.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), equation (9), which
has `1 / (2 * L)` in place of `L / 2`, and another `L`. For the projection use Bubeck,
*Convex Optimization: Algorithms and Complexity* (2015), equation (3.7) in the proof of
Lemma 3.6, with the current policy as comparator. The one-step bound then uses smoothness
without requiring concavity of the potential. -/
theorem IsMarkovPotential.mul_sqDist_gradientStep_le (hΦ : G.IsMarkovPotential Φ)
    (hR : ∀ s a i, |G.payoff s a i| ≤ R) (hL₀ : 0 < L) (hL : G.smoothness R ≤ L)
    (μ : StdSimplex ℝ S) (π : Policy S A) :
    L / 2 * sqDist (G.gradientStep μ (1 / L) π) π ≤
      (μ.iConvexComb fun s => Φ s (G.gradientStep μ (1 / L) π)) - μ.iConvexComb fun s => Φ s π := by
  have h₁ := hΦ.sum_linearGain_sub_le hR μ π (G.gradientStep μ (1 / L) π)
  have h₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    mul_sum_sq_le_linearGain (G := G) (μ := μ) (π := π) hL₀ i
  rw [← Finset.mul_sum] at h₂
  change L * sqDist (G.gradientStep μ (1 / L) π) π ≤ _ at h₂
  have h₃ := mul_le_mul_of_nonneg_right hL (sqDist_nonneg (G.gradientStep μ (1 / L) π) π)
  linarith only [h₁, h₂, h₃]

/-- If a round moves the policies by the distance `√d`, then the policy before it is stationary
up to `2 * √(2 * |S|) * L * √d`. No potential is needed. -/
theorem isApproxStationary_of_gradientStep (hR : ∀ s a i, |G.payoff s a i| ≤ R) (hL₀ : 0 < L)
    (hL : G.smoothness R ≤ L) (μ : StdSimplex ℝ S) (π : Policy S A) :
    G.IsApproxStationary μ
      (2 * √(2 * Fintype.card S) * L * √(sqDist (G.gradientStep μ (1 / L) π) π)) π := by
  intro i q
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hβ₀ := G.discount_nonneg
  obtain ⟨s₀⟩ := μ.nonempty
  have hS : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨s₀⟩
  have hR₀ : 0 ≤ R := (abs_nonneg _).trans (hR s₀ (fun j => (π j s₀).nonempty.some) i)
  set π' := G.gradientStep μ (1 / L) π
  let d : ℝ := ∑ s, ∑ a, ((π' i s).weights a - (π i s).weights a) ^ 2
  have hd : d ≤ sqDist π' π := Finset.single_le_sum
    (f := fun i => ∑ s, ∑ a, ((π' i s).weights a - (π i s).weights a) ^ 2)
    (fun i _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _)
    (Finset.mem_univ i)
  have hd' : √d ≤ √(sqDist π' π) := Real.sqrt_le_sqrt hd
  -- The part of the displacement after the step.
  have h₁ : ∑ s, ∑ a, ((π' i s).weights a - (π i s).weights a) *
      ((q s).weights a - (π' i s).weights a) ≤ √d * √(2 * Fintype.card S) := by
    simp only [← Fintype.sum_prod_type'
      (f := fun s a => ((π' i s).weights a - (π i s).weights a) *
        ((q s).weights a - (π' i s).weights a))]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
    · rw [Fintype.sum_prod_type]
    · rw [Fintype.sum_prod_type]
      exact Real.sqrt_le_sqrt (sum_sq_sub_le q (π' i))
  -- The gain of the step itself.
  have h₂ : G.linearGain μ π i (π' i) ≤ L * √d := by
    have hstate (s : S) : (π' i s).iConvexComb (G.actionValue π i s) - G.value π s i ≤
        R / (1 - G.discount) * (√(Fintype.card (A i)) * √d) := by
      rw [G.value_eq_iConvexComb_actionValue]
      refine (le_abs_self _).trans ((abs_iConvexComb_sub_le (abs_actionValue_le hR π i s) _ _).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      exact l1Dist_le_sqrt (π' i) (π i) s
    rw [linearGain_eq_sum]
    calc _ ≤ ∑ s, G.visits μ π s * (R / (1 - G.discount) * (√(Fintype.card (A i)) * √d)) :=
          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hstate s) (G.visits_nonneg μ π s)
      _ = R / (1 - G.discount) ^ 2 * √(Fintype.card (A i)) * √d := by
          rw [← Finset.sum_mul, sum_visits]
          field_simp
      _ ≤ G.smoothness R * √d := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg d)
          have hA : (1 : ℝ) ≤ Fintype.card (A i) := by exact_mod_cast Fintype.card_pos
          have hsum : (Fintype.card (A i) : ℝ) ≤ ∑ i, (Fintype.card (A i) : ℝ) :=
            Finset.single_le_sum (f := fun i => (Fintype.card (A i) : ℝ))
              (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
          have hsqrt : √(Fintype.card (A i)) ≤ ∑ i, (Fintype.card (A i) : ℝ) :=
            (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith only [hA]⟩).trans hsum
          have hsum₀ : 0 ≤ ∑ i, (Fintype.card (A i) : ℝ) := (Real.sqrt_nonneg _).trans hsqrt
          rw [smoothness, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have e₁ : R * √(Fintype.card (A i)) * (1 - G.discount) ^ 3 ≤
              R * (∑ i, (Fintype.card (A i) : ℝ)) * (1 - G.discount) ^ 2 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hR₀)
              (pow_le_pow_of_le_one hβ.le (by linarith only [hβ₀]) (by norm_num))
              (by positivity) (by positivity)
          have e₂ : 0 ≤ G.discount * (R * (∑ i, (Fintype.card (A i) : ℝ)) *
              (1 - G.discount) ^ 2) := by positivity
          linarith only [e₁, e₂]
      _ ≤ _ := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg d)
  have h₃ := linearGain_sub_le (G := G) (μ := μ) (π := π) hL₀ i q
  have h₄ := mul_le_mul_of_nonneg_left h₁ hL₀.le
  have hr : 1 ≤ √(2 * Fintype.card S : ℝ) := Real.one_le_sqrt.mpr (by linarith only [hS])
  have h₅ : L * √d ≤ L * √d * √(2 * Fintype.card S : ℝ) := le_mul_of_one_le_right (by positivity) hr
  have h₆ : 2 * √(2 * Fintype.card S) * L * √d ≤
      2 * √(2 * Fintype.card S) * L * √(sqDist π' π) :=
    mul_le_mul_of_nonneg_left hd' (by positivity)
  linarith only [h₂, h₃, h₄, h₅, h₆]

end Step

section Rate

variable {Φ : S → Policy S A → ℝ} {R L D C ε : ℝ}

/-- In a Markov potential game, one of the first `T` policies of independent gradient play is an
`ε`-Nash policy if `T` is at least `16 * |S| * L * C * D ^ 2 / ((1 - β) ^ 2 * ε ^ 2)`. The step
size is `1 / L`, where `L` is at least `G.smoothness R`. The number `C` bounds every increase of
the potential.

The theorem is about the best round and exact gradients. It does not identify the round, and
later rounds may be worse. Theorem 3 of Zhang, Ren & Li also states that the gains tend to zero,
without a rate. This is not proved here.

This is a known result with other constants. Zhang, Ren & Li bound the average of the
squared gains, which also bounds the best round, for a fixed law of the first state. They need only
that every policy visits every state, while a mismatch bound here forces `μ` to be positive. They
have `64` where `L = G.smoothness R` gives `16 * (1 + β)`. Their power of `1 - β` is lower by two,
because their mismatch `M` compares any two policies and is at most `D / (1 - β)`.

Theorem 4.5 of Leonardos et al. has the factor `β` in place of `1 + β`. With `β = 0` its step
size is not defined, and for small `β` its number of rounds is less than one. That theorem also
needs a law `μ` that is positive at every state, and a bound for the increase of the potential
instead of its largest value.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), Theorem 3. Leonardos, Overman, Panageas &
Piliouras, *Global Convergence of Multi-Agent Policy Gradient in Markov Potential Games*
(arXiv:2106.01969v4), Theorem 4.5. -/
theorem IsMarkovPotential.exists_isApproxNashPolicy_gradientPlay (hΦ : G.IsMarkovPotential Φ)
    (hR : ∀ s a i, |G.payoff s a i| ≤ R) (hL₀ : 0 < L) (hL : G.smoothness R ≤ L)
    (hD : G.HasMismatchBound μ D)
    (hC : ∀ π π', (μ.iConvexComb fun s => Φ s π') - (μ.iConvexComb fun s => Φ s π) ≤ C)
    (hε : 0 ≤ ε) (π₀ : Policy S A) {T : ℕ} (hT₀ : 0 < T)
    (hT : 16 * Fintype.card S * L * C * D ^ 2 ≤ T * ((1 - G.discount) ^ 2 * ε ^ 2)) :
    ∃ t < T, G.IsApproxNashPolicy ε (G.gradientPlay μ (1 / L) π₀ t) := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT₀
  let p := G.gradientPlay μ (1 / L) π₀
  let F (t : ℕ) : ℝ := μ.iConvexComb fun s => Φ s (p t)
  let d (t : ℕ) : ℝ := sqDist (p (t + 1)) (p t)
  have hp (t : ℕ) : p (t + 1) = G.gradientStep μ (1 / L) (p t) := iterate_succ_apply' _ t π₀
  have hstep (t : ℕ) : L / 2 * d t ≤ F (t + 1) - F t := by
    simp only [F, d, hp t]
    exact hΦ.mul_sqDist_gradientStep_le hR hL₀ hL μ (p t)
  -- One of the steps is short.
  obtain ⟨t, ht, hmin⟩ := (Finset.range T).exists_min_image d ⟨0, Finset.mem_range.mpr hT₀⟩
  have hsum : T * (L / 2 * d t) ≤ C := by
    calc T * (L / 2 * d t) = ∑ _k ∈ Finset.range T, L / 2 * d t := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range T, (F (k + 1) - F k) := Finset.sum_le_sum fun k hk =>
          (mul_le_mul_of_nonneg_left (hmin k hk) (by positivity)).trans (hstep k)
      _ = F T - F 0 := Finset.sum_range_sub F T
      _ ≤ C := hC _ _
  have hD₀ : 0 ≤ D := zero_le_one.trans (hD.one_le π₀)
  have hd₀ : 0 ≤ d t := sqDist_nonneg _ _
  refine ⟨t, Finset.mem_range.mp ht, ?_⟩
  have hN := (isApproxStationary_of_gradientStep hR hL₀ hL μ (p t)).isApproxNashPolicy hD
  rw [← hp t] at hN
  refine hN.mono ?_
  rw [div_le_iff₀ hβ]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have hsq : (D * (2 * √(2 * Fintype.card S) * L * √(d t))) ^ 2 =
      8 * Fintype.card S * L ^ 2 * D ^ 2 * d t := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd₀]
    ring
  change (D * (2 * √(2 * Fintype.card S) * L * √(d t))) ^ 2 ≤ _
  rw [hsq]
  refine le_of_mul_le_mul_left ?_ hT'
  have h := mul_le_mul_of_nonneg_left hsum
    (show 0 ≤ 16 * Fintype.card S * L * D ^ 2 by positivity)
  linarith only [h, hT]

/-- The number of rounds in terms of the data only. The payoffs lie between `-R` and `R`, and
every state is the first one with probability at least `m`.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), Theorem 3. -/
theorem IsMarkovPotential.exists_isApproxNashPolicy_gradientPlay_of_le [Nonempty N]
    (hΦ : G.IsMarkovPotential Φ) (hR₀ : 0 < R) (hR : ∀ s a i, |G.payoff s a i| ≤ R) {m : ℝ}
    (hm : 0 < m) (hμ : ∀ s, m ≤ μ.weights s) (hε : 0 ≤ ε) (π₀ : Policy S A) {T : ℕ} (hT₀ : 0 < T)
    (hT : 32 * (1 + G.discount) * Fintype.card N * Fintype.card S *
      (∑ i, (Fintype.card (A i) : ℝ)) * R ^ 2 ≤ T * ((1 - G.discount) ^ 6 * m ^ 2 * ε ^ 2)) :
    ∃ t < T, G.IsApproxNashPolicy ε (G.gradientPlay μ (1 / G.smoothness R) π₀ t) := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hβ₀ := G.discount_nonneg
  have hA : 0 < ∑ i, (Fintype.card (A i) : ℝ) :=
    Finset.sum_pos (fun i _ => by exact_mod_cast Fintype.card_pos) Finset.univ_nonempty
  have hL₀ : 0 < G.smoothness R := by
    rw [smoothness]
    positivity
  refine hΦ.exists_isApproxNashPolicy_gradientPlay hR hL₀ le_rfl (G.hasMismatchBound_of_le hm hμ)
    (hΦ.iConvexComb_sub_le hR μ) hε π₀ hT₀ ?_
  have h := div_le_div_of_nonneg_right hT (show 0 ≤ (1 - G.discount) ^ 4 * m ^ 2 by positivity)
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · rw [smoothness]
    field_simp
    ring
  · field_simp

end Rate

end

end GameTheoryLib.StochasticGame

module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw
public import GameTheoryLib.Repeated.Stochastic.NPlayer.PolicyGradient

import GameTheoryLib.MathlibExtras.ProductLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quadratic bound for Markov potentials

When all players change their policies together, a Markov potential changes by the sum of the
linearized gains, up to a multiple of the squared distance of the policies. The proof lets the
players change one after the other. Each change is known exactly, and the actions of the players
who moved before affect it only through the transitions and the action values.

No derivative is used. The bound is also a consequence of the known Lipschitz bound for the
gradient.
-/

namespace GameTheoryLib.StochasticGame

public section

open Convexity Function MathlibExtras

variable {N S : Type*} {A : N → Type*} [Fintype N] [DecidableEq N]

/-- The constant `(1 + β) * R * (∑ i, |A i|) / (1 - β) ^ 3` in the quadratic bound, for payoffs
between `-R` and `R`. -/
@[expose] noncomputable def smoothness [∀ i, Fintype (A i)] (G : StochasticGame N S A) (R : ℝ) :
    ℝ :=
  (1 + G.discount) * R * (∑ i, (Fintype.card (A i) : ℝ)) / (1 - G.discount) ^ 3

omit [DecidableEq N] in
/-- Squared distances are nonnegative. -/
theorem sqDist_nonneg [Fintype S] [∀ i, Fintype (A i)] (π' π : Policy S A) : 0 ≤ sqDist π' π :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- In each state, the `ℓ¹` distance of two policies of one player is at most `√|A i|` times their
Euclidean distance over all states. -/
theorem l1Dist_le_sqrt [Fintype S] {B : Type*} [Fintype B] (q p : S → MixedStrategy B) (s : S) :
    l1Dist (q s) (p s) ≤
      √(Fintype.card B) * √(∑ s, ∑ a, ((q s).weights a - (p s).weights a) ^ 2) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.le_sqrt_of_sq_le ?_
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun a => |(q s).weights a - (p s).weights a|)
  simp only [sq_abs, Finset.card_univ] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  exact Finset.single_le_sum (f := fun s => ∑ a, ((q s).weights a - (p s).weights a) ^ 2)
    (fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _) (Finset.mem_univ s)

variable {G : StochasticGame N S A} {R σ d : ℝ} {π ρ : Policy S A} {i : N}

private theorem abs_average_le {ι : Type*} (p : StdSimplex ℝ ι) {f : ι → ℝ} {C : ℝ}
    (h : ∀ i, |f i| ≤ C) : |p.iConvexComb f| ≤ C :=
  (abs_iConvexComb_le p f).trans
    ((iConvexComb_mono fun i _ => h i).trans_eq (iConvexComb_const _ _))

private theorem abs_average_sub_le {ι : Type*} (p : StdSimplex ℝ ι) {f g : ι → ℝ} {C : ℝ}
    (h : ∀ i, |f i - g i| ≤ C) : |p.iConvexComb f - p.iConvexComb g| ≤ C := by
  rw [← iConvexComb_sub]
  exact abs_average_le p h

section OneStep

omit [Fintype N] [DecidableEq N] in
private theorem bound_nonneg (hR : ∀ s a i, |G.payoff s a i| ≤ R) (π : Policy S A) (s : S)
    (i : N) : 0 ≤ R :=
  (abs_nonneg _).trans (hR s (fun j => (π j s).nonempty.some) i)

private theorem abs_auxiliary_le (hR : ∀ s a i, |G.payoff s a i| ≤ R) (s : S) (a : ∀ j, A j)
    (i : N) : |(G.auxiliary (G.value π) s).payoff a i| ≤ R / (1 - G.discount) := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have h := abs_average_le (G.transition s a) fun y => G.abs_value_le π hR y i
  change |G.payoff s a i + G.discount * (G.transition s a).iConvexComb fun y => G.value π y i| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add (hR s a i) ?_).trans_eq
    (?_ : R + G.discount * (R / (1 - G.discount)) = _))
  · rw [abs_mul, abs_of_nonneg G.discount_nonneg]
    exact mul_le_mul_of_nonneg_left h G.discount_nonneg
  · field_simp
    ring

private theorem actionValue_eq_average (π : Policy S A) (i : N) (s : S) (a : A i) :
    G.actionValue π i s a = (independentProduct (update (fun j => π j s) i (.single a))).iConvexComb
      fun x => (G.auxiliary (G.value π) s).payoff x i :=
  (iConvexComb_independentProduct _ _).symm

/-- Action values are bounded by `R / (1 - β)`. -/
theorem abs_actionValue_le (hR : ∀ s a i, |G.payoff s a i| ≤ R) (π : Policy S A) (i : N) (s : S)
    (a : A i) : |G.actionValue π i s a| ≤ R / (1 - G.discount) := by
  rw [actionValue_eq_average]
  exact abs_average_le _ fun x => abs_auxiliary_le hR s x i

variable [Finite S] [∀ i, Fintype (A i)]

/-- Values change by at most `R * σ / (1 - β) ^ 2` if in every state the players' mixed actions
change by at most `σ` in total, in the `ℓ¹` norm. -/
theorem abs_value_sub_value_le (hR : ∀ s a i, |G.payoff s a i| ≤ R)
    (hσ : ∀ y, ∑ j, l1Dist (ρ j y) (π j y) ≤ σ) (s : S) (i : N) :
    |G.value ρ s i - G.value π s i| ≤ R * σ / (1 - G.discount) ^ 2 := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hR₀ := bound_nonneg hR π s i
  have h := congrFun (discountedSum_sub (P := G.nextState ρ) G.abs_discount_lt_one
    (fun y => (G.stateGame y).expectedPayoff (fun j => ρ j y) i) fun y => G.value π y i) s
  rw [Pi.sub_apply] at h
  change G.value ρ s i - G.value π s i = _ at h
  rw [h]
  refine (abs_discountedSum_le G.abs_discount_lt_one (C := R / (1 - G.discount) * σ)
    (fun y => ?_) s).trans_eq ?_
  · have hp (π' : Policy S A) : (G.auxiliary (G.value π) y).expectedPayoff (fun j => π' j y) i =
        (independentProduct fun j => π' j y).iConvexComb
          fun x => (G.auxiliary (G.value π) y).payoff x i :=
      (iConvexComb_independentProduct _ _).symm
    rw [← G.expectedPayoff_auxiliary ρ (G.value π) y i, G.value_eq π y i, hp, hp]
    exact (abs_iConvexComb_independentProduct_sub_le (fun x => abs_auxiliary_le hR y x i) _ _).trans
      (mul_le_mul_of_nonneg_left (hσ y) (by positivity))
  · rw [abs_of_nonneg G.discount_nonneg]
    field_simp

private theorem sum_l1Dist_update_le (p q : ∀ j, MixedStrategy (A j)) (i : N)
    (r : MixedStrategy (A i)) :
    ∑ j, l1Dist (update p i r j) (q j) ≤ l1Dist r (q i) + ∑ j, l1Dist (p j) (q j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self]
  refine add_le_add_right ?_ _
  refine (Finset.sum_congr rfl fun j hj => ?_).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.erase_subset i Finset.univ) fun j _ _ => l1Dist_nonneg (p j) (q j))
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem sum_l1Dist_update_update_le (p q : ∀ j, MixedStrategy (A j)) (i : N)
    (r : MixedStrategy (A i)) :
    ∑ j, l1Dist (update p i r j) (update q i r j) ≤ ∑ j, l1Dist (p j) (q j) := by
  refine Finset.sum_le_sum fun j _ => ?_
  rcases eq_or_ne j i with rfl | hj
  · rw [update_self, update_self]
    simpa [l1Dist] using l1Dist_nonneg (p j) (q j)
  · rw [update_of_ne hj, update_of_ne hj]

/-- Action values change by at most `R * σ / (1 - β) ^ 2` if in every state the players' mixed
actions change by at most `σ` in total, in the `ℓ¹` norm. -/
theorem abs_actionValue_sub_actionValue_le (hR : ∀ s a i, |G.payoff s a i| ≤ R)
    (hσ : ∀ y, ∑ j, l1Dist (ρ j y) (π j y) ≤ σ) (i : N) (s : S) (a : A i) :
    |G.actionValue ρ i s a - G.actionValue π i s a| ≤ R * σ / (1 - G.discount) ^ 2 := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hR₀ := bound_nonneg hR π s i
  rw [actionValue_eq_average, actionValue_eq_average]
  have h₁ := abs_iConvexComb_independentProduct_sub_le
    (fun x => abs_auxiliary_le (π := ρ) hR s x i)
    (update (fun j => ρ j s) i (.single a)) (update (fun j => π j s) i (.single a))
  have h₂ := abs_average_sub_le (independentProduct (update (fun j => π j s) i (.single a)))
    (f := fun x => (G.auxiliary (G.value ρ) s).payoff x i)
    (g := fun x => (G.auxiliary (G.value π) s).payoff x i)
    (C := G.discount * (R * σ / (1 - G.discount) ^ 2)) fun x => by
      have := abs_average_sub_le (G.transition s x) fun y => abs_value_sub_value_le hR hσ y i
      simp only [auxiliary, add_sub_add_left_eq_sub, ← mul_sub]
      rw [abs_mul, abs_of_nonneg G.discount_nonneg]
      exact mul_le_mul_of_nonneg_left this G.discount_nonneg
  have h₃ := mul_le_mul_of_nonneg_left
    ((sum_l1Dist_update_update_le (fun j => ρ j s) (fun j => π j s) i (.single a)).trans (hσ s))
    (div_nonneg hR₀ hβ.le)
  refine (abs_sub_le _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq ?_)
  field_simp
  ring

/-- If player `i` moves from `π i` to `q` after other players have moved from `π` to `ρ`, then
the change of their value is the discounted sum of the one-step gains at `π`, up to an error
of second order. -/
private theorem abs_value_update_sub_sub_le (hR : ∀ s a i, |G.payoff s a i| ≤ R)
    (hσ : ∀ y, ∑ j, l1Dist (ρ j y) (π j y) ≤ σ) (hρ : ρ i = π i) {q : S → MixedStrategy (A i)}
    (hd : ∀ y, l1Dist (q y) (π i y) ≤ d) (s : S) :
    |G.value (update ρ i q) s i - G.value ρ s i - discountedSum (G.nextState π) G.discount
      (fun y => (q y).iConvexComb (G.actionValue π i y) - G.value π y i) s| ≤
        R / (1 - G.discount) ^ 3 * (G.discount * d ^ 2 + (1 + G.discount) * d * σ) := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  have hR₀ := bound_nonneg hR π s i
  have hd₀ : 0 ≤ d := (l1Dist_nonneg _ _).trans (hd s)
  let g (ρ : Policy S A) (y : S) : ℝ := (q y).iConvexComb (G.actionValue ρ i y) - G.value ρ y i
  have hg (ρ : Policy S A) (h : ρ i = π i) (y : S) : g ρ y =
      (q y).iConvexComb (G.actionValue ρ i y) - (π i y).iConvexComb (G.actionValue ρ i y) := by
    rw [← h, ← G.value_eq_iConvexComb_actionValue]
  -- The gains at `ρ` are small.
  have hgρ (y : S) : |g ρ y| ≤ R / (1 - G.discount) * d := by
    rw [hg ρ hρ]
    exact (abs_iConvexComb_sub_le (abs_actionValue_le hR ρ i y) _ _).trans
      (mul_le_mul_of_nonneg_left (hd y) (by positivity))
  -- They differ little from the gains at `π`.
  have hgπ (y : S) : |g ρ y - g π y| ≤ R * σ / (1 - G.discount) ^ 2 * d := by
    have h := abs_iConvexComb_sub_le (abs_actionValue_sub_actionValue_le hR hσ i y) (q y) (π i y)
    have he : g ρ y - g π y =
        ((q y).iConvexComb fun a => G.actionValue ρ i y a - G.actionValue π i y a) -
          (π i y).iConvexComb fun a => G.actionValue ρ i y a - G.actionValue π i y a := by
      rw [hg ρ hρ, hg π rfl, iConvexComb_sub, iConvexComb_sub]
      ring
    rw [he]
    refine h.trans (mul_le_mul_of_nonneg_left (hd y) ?_)
    have hσ₀ : 0 ≤ σ := (Finset.sum_nonneg fun j _ => l1Dist_nonneg _ _).trans (hσ y)
    positivity
  -- The two chains are close.
  have hv := abs_discountedSum_le (P := G.nextState π) G.abs_discount_lt_one hgρ
  have hchain (y : S) :
      |(G.nextState (update ρ i q) y).iConvexComb (discountedSum (G.nextState π) G.discount (g ρ)) -
        (G.nextState π y).iConvexComb (discountedSum (G.nextState π) G.discount (g ρ))| ≤
          R / (1 - G.discount) * d / (1 - |G.discount|) * (d + σ) := by
    rw [nextState, nextState, ← iConvexComb_assoc, ← iConvexComb_assoc]
    refine (abs_iConvexComb_independentProduct_sub_le
      (fun x => abs_average_le (G.transition y x) hv) _ _).trans
        (mul_le_mul_of_nonneg_left ?_ ?_)
    · have hu : (fun j => update ρ i q j y) = update (fun j => ρ j y) i (q y) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · rw [update_self, update_self]
        · rw [update_of_ne hj, update_of_ne hj]
      have := sum_l1Dist_update_le (fun j => ρ j y) (fun j => π j y) i (q y)
      rw [← hu] at this
      exact this.trans (add_le_add (hd y) (hσ y))
    · exact (abs_nonneg _).trans (hv y)
  have h₁ := abs_discountedSum_sub_discountedSum_le G.abs_discount_lt_one hchain s
  have h₂ : |discountedSum (G.nextState π) G.discount (g ρ) s -
      discountedSum (G.nextState π) G.discount (g π) s| ≤
        R * σ / (1 - G.discount) ^ 2 * d / (1 - |G.discount|) := by
    have he : g ρ = (fun y => g ρ y - g π y) + g π := by
      funext y
      rw [Pi.add_apply, sub_add_cancel]
    have := congrFun (discountedSum_add (P := G.nextState π) G.abs_discount_lt_one
      (fun y => g ρ y - g π y) (g π)) s
    rw [← he, Pi.add_apply] at this
    rw [this, add_sub_cancel_right]
    exact abs_discountedSum_le G.abs_discount_lt_one hgπ s
  rw [value_update_sub]
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [abs_of_nonneg G.discount_nonneg]
  field_simp
  ring

end OneStep

section Potential

variable [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)] {Φ : S → Policy S A → ℝ}

/-- When all players move together from `π` to `π'`, a Markov potential changes by the sum of
the linearized gains, up to an error of second order in the `ℓ¹` changes `δ i` of the players'
mixed actions. -/
theorem IsMarkovPotential.abs_sub_sub_sum_linearGain_le_sq_sum (hΦ : G.IsMarkovPotential Φ)
    (hR : ∀ s a i, |G.payoff s a i| ≤ R) (μ : StdSimplex ℝ S) {π π' : Policy S A} {δ : N → ℝ}
    (hδ : ∀ i y, l1Dist (π' i y) (π i y) ≤ δ i) :
    |(μ.iConvexComb fun s => Φ s π') - (μ.iConvexComb fun s => Φ s π) -
      ∑ i, G.linearGain μ π i (π' i)| ≤
        (1 + G.discount) * R / (2 * (1 - G.discount) ^ 3) * (∑ i, δ i) ^ 2 := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  obtain ⟨s₀⟩ := μ.nonempty
  -- The players in `t` have moved.
  have key (t : Finset N) : |(μ.iConvexComb fun s => Φ s (t.piecewise π' π)) -
      (μ.iConvexComb fun s => Φ s π) - ∑ i ∈ t, G.linearGain μ π i (π' i)| ≤
        (1 + G.discount) * R / (2 * (1 - G.discount) ^ 3) * (∑ i ∈ t, δ i) ^ 2 := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      let ρ : Policy S A := t.piecewise π' π
      have hρ : ρ i = π i := Finset.piecewise_eq_of_notMem t π' π hi
      have hσ (y : S) : ∑ j, l1Dist (ρ j y) (π j y) ≤ ∑ j ∈ t, δ j := by
        rw [← Finset.sum_subset (Finset.subset_univ t) fun j _ hj => ?_]
        · refine Finset.sum_le_sum fun j hj => ?_
          simp only [ρ, Finset.piecewise_eq_of_mem t π' π hj]
          exact hδ j y
        · simp only [ρ, Finset.piecewise_eq_of_notMem t π' π hj]
          simp [l1Dist]
      have hstep (s : S) : Φ s (update ρ i (π' i)) - Φ s ρ =
          G.value (update ρ i (π' i)) s i - G.value ρ s i := hΦ s ρ i (π' i)
      have h : |((μ.iConvexComb fun s => Φ s (update ρ i (π' i))) -
          μ.iConvexComb fun s => Φ s ρ) - G.linearGain μ π i (π' i)| ≤
            R / (1 - G.discount) ^ 3 * (G.discount * δ i ^ 2 +
              (1 + G.discount) * δ i * ∑ j ∈ t, δ j) := by
        rw [linearGain_eq_iConvexComb, ← iConvexComb_sub]
        refine abs_average_sub_le μ fun s => ?_
        rw [hstep]
        exact abs_value_update_sub_sub_le hR hσ hρ (hδ i) s
      rw [Finset.piecewise_insert, Finset.sum_insert hi, Finset.sum_insert hi]
      have hR₀ := bound_nonneg hR π s₀ i
      have hlast : 0 ≤ R / (1 - G.discount) ^ 3 * ((1 - G.discount) / 2 * δ i ^ 2) := by
        positivity
      calc _ = |((μ.iConvexComb fun s => Φ s (update ρ i (π' i))) -
              (μ.iConvexComb fun s => Φ s ρ) - G.linearGain μ π i (π' i)) +
              ((μ.iConvexComb fun s => Φ s ρ) - (μ.iConvexComb fun s => Φ s π) -
                ∑ i ∈ t, G.linearGain μ π i (π' i))| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add h ih)
        _ ≤ _ := le_add_of_nonneg_right hlast
        _ = _ := by field_simp; ring
  simpa using key Finset.univ

/-- When all players move together from `π` to `π'`, a Markov potential changes by the sum of
the linearized gains, up to `L / 2` times the squared distance of the policies. Here
`L = (1 + β) * R * (∑ i, |A i|) / (1 - β) ^ 3`. In particular the potential is at least
its linear approximation minus this error.

This is a known result with a different proof. Zhang, Ren & Li prove that the gradient is
Lipschitz with the constant `2 * (∑ i, |A i|) / (1 - β) ^ 3` for payoffs between zero and one,
which gives the bound with `2` in place of `1 + β`. Leonardos et al. have the constant
`2 * n * β * max i, |A i| / (1 - β) ^ 3`, where the factor `β` should not be there. For
`β ≤ 1 / 10` it is too small, see `Examples/Repeated/CoordinationPlay.lean`.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), Lemma 18. Leonardos, Overman, Panageas &
Piliouras, *Global Convergence of Multi-Agent Policy Gradient in Markov Potential Games*
(arXiv:2106.01969v4), Lemma 4.4. Agarwal, Kakade, Lee & Mahajan, *On the Theory of Policy
Gradient Methods* (2021), Lemma D.3, for one player. -/
theorem IsMarkovPotential.abs_sub_sub_sum_linearGain_le (hΦ : G.IsMarkovPotential Φ)
    (hR : ∀ s a i, |G.payoff s a i| ≤ R) (μ : StdSimplex ℝ S) (π π' : Policy S A) :
    |(μ.iConvexComb fun s => Φ s π') - (μ.iConvexComb fun s => Φ s π) -
      ∑ i, G.linearGain μ π i (π' i)| ≤ G.smoothness R / 2 * sqDist π' π := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  rcases isEmpty_or_nonempty N with hN | ⟨⟨i₀⟩⟩
  · rw [Subsingleton.elim π' π]
    simp [sqDist]
  obtain ⟨s₀⟩ := μ.nonempty
  have hR₀ := bound_nonneg hR π s₀ i₀
  let D (i : N) : ℝ := ∑ s, ∑ a, ((π' i s).weights a - (π i s).weights a) ^ 2
  have hD (i : N) : 0 ≤ D i := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ => sq_nonneg _
  have hδ (i : N) (y : S) : l1Dist (π' i y) (π i y) ≤ √(Fintype.card (A i)) * √(D i) :=
    l1Dist_le_sqrt (π' i) (π i) y
  refine (hΦ.abs_sub_sub_sum_linearGain_le_sq_sum hR μ hδ).trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => √(Fintype.card (A i) : ℝ))
    fun i => √(D i)
  simp only [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (hD _)] at hcs
  have hβ₀ := G.discount_nonneg
  refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq ?_
  simp only [smoothness, sqDist, D]
  field_simp

/-- A Markov potential is at least its linear approximation minus `L / 2` times the squared
distance of the policies. See `IsMarkovPotential.abs_sub_sub_sum_linearGain_le`. -/
theorem IsMarkovPotential.sum_linearGain_sub_le (hΦ : G.IsMarkovPotential Φ)
    (hR : ∀ s a i, |G.payoff s a i| ≤ R) (μ : StdSimplex ℝ S) (π π' : Policy S A) :
    ∑ i, G.linearGain μ π i (π' i) - G.smoothness R / 2 * sqDist π' π ≤
      (μ.iConvexComb fun s => Φ s π') - μ.iConvexComb fun s => Φ s π := by
  have := (abs_le.mp (hΦ.abs_sub_sub_sum_linearGain_le hR μ π π')).1
  linarith only [this]

end Potential

end

end GameTheoryLib.StochasticGame

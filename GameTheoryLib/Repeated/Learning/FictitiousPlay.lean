module

public import GameTheoryLib.NormalForm.Potential.Approximate
public import GameTheoryLib.NormalForm.Potential.Mixed
public import GameTheoryLib.Repeated.NoRegret.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

import GameTheoryLib.MathlibExtras.MultiAffine
import GameTheoryLib.MathlibExtras.StepSizes
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fictitious play

Each player best-responds to the empirical frequencies of the opponents' past actions,
taken as independent mixed strategies. First moves are arbitrary and ties can be broken in
any way. In a finite game with a weighted or exact potential, these beliefs approach the
mixed Nash equilibria. The actions themselves need not settle down.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter Finset Function MathlibExtras NoRegret Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- Beliefs after round `t`: each player's empirical distribution over rounds `0, …, t`.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1. -/
@[expose] noncomputable def beliefs (G : StrategicGame N ℝ) (s : ℕ → G.Profile) (t : ℕ) :
    G.mixedExtension.Profile :=
  fun i => empirical t.succ_pos fun k => .single (s k i)

/-- In a fictitious play, every action after the first round is a best response to the
beliefs formed from all earlier rounds.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, equation (1.3). -/
@[expose] def IsFictitiousPlay (G : StrategicGame N ℝ) (s : ℕ → G.Profile) : Prop :=
  ∀ t i, G.mixedExtension.IsBestResponse (G.beliefs s t) i (.single (s (t + 1) i))

/-- To check a fictitious play, it is enough to compare each new action with the other pure
actions. -/
theorem isFictitiousPlay_iff {s : ℕ → G.Profile} :
    G.IsFictitiousPlay s ↔ ∀ t i, ∀ b : G.strategy i,
      G.expectedPayoff (deviate (G.beliefs s t) i (.single b)) i ≤
        G.expectedPayoff (deviate (G.beliefs s t) i (.single (s (t + 1) i))) i :=
  forall₂_congr fun t i => (G.isBestResponse_mixedExtension_iff _ i _).trans (by simp)

/-- The beliefs after round `t` depend only on the rounds `0, …, t`. -/
theorem beliefs_congr {s s' : ℕ → G.Profile} {t : ℕ} (h : ∀ k ≤ t, s k = s' k) :
    G.beliefs s t = G.beliefs s' t := by
  funext i
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  rw [← iConvexComb_weights_single (G.beliefs s t i),
    ← iConvexComb_weights_single (G.beliefs s' t i), beliefs, beliefs, iConvexComb_empirical,
    iConvexComb_empirical]
  refine congrArg (· / _) (sum_congr rfl fun k hk => ?_)
  rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

/-- In a finite game, every first profile starts a fictitious play. -/
theorem exists_isFictitiousPlay [∀ i, Finite (G.strategy i)] (σ : G.Profile) :
    ∃ s, s 0 = σ ∧ G.IsFictitiousPlay s := by
  have hbr (μ : G.mixedExtension.Profile) : ∃ τ : G.Profile, ∀ i, ∀ b : G.strategy i,
      G.expectedPayoff (deviate μ i (.single b)) i ≤
        G.expectedPayoff (deviate μ i (.single (τ i))) i := by
    have h (i : N) : ∃ a : G.strategy i, ∀ b : G.strategy i,
        G.expectedPayoff (deviate μ i (.single b)) i ≤
          G.expectedPayoff (deviate μ i (.single a)) i :=
      have : Nonempty (G.strategy i) := ⟨σ i⟩
      Finite.exists_max fun b => G.expectedPayoff (deviate μ i (.single b)) i
    choose τ hτ using h
    exact ⟨τ, hτ⟩
  choose br hbr using hbr
  -- `F t` is the play up to round `t`, and round `t + 1` answers the beliefs after `F t`.
  let F : ℕ → ℕ → G.Profile :=
    Nat.rec (fun _ => σ) fun t f => update f (t + 1) (br (G.beliefs f t))
  have hF (t k : ℕ) (hk : k ≤ t) : F t k = F k k := by
    induction t with
    | zero => rw [Nat.le_zero.mp hk]
    | succ t ih =>
      rcases hk.eq_or_lt with rfl | hlt
      · rfl
      · exact (update_of_ne hlt.ne _ _).trans (ih (Nat.lt_succ_iff.mp hlt))
  refine ⟨fun t => F t t, rfl, isFictitiousPlay_iff.mpr fun t i b => ?_⟩
  have hs : F (t + 1) (t + 1) = br (G.beliefs (F t) t) := update_self ..
  rw [beliefs_congr fun k hk => (hF t k hk).symm, hs]
  exact hbr _ i b

/-- One more round moves the beliefs a fraction `1 / (t + 2)` toward the new actions. -/
theorem iConvexComb_beliefs_succ (s : ℕ → G.Profile) (t : ℕ) (i : N) (f : G.strategy i → ℝ) :
    (G.beliefs s (t + 1) i).iConvexComb f =
      (1 - 1 / ((t : ℝ) + 2)) * (G.beliefs s t i).iConvexComb f +
        1 / ((t : ℝ) + 2) * f (s (t + 1) i) := by
  simp only [beliefs, iConvexComb_empirical, iConvexComb_single]
  rw [sum_range_succ _ (t + 1)]
  push_cast
  field_simp
  ring

/-- A bound on a function of pure profiles also bounds its expected value. -/
theorem abs_expectedValue_le {Φ : G.Profile → ℝ} {B : ℝ} (hB : ∀ σ, |Φ σ| ≤ B)
    (μ : G.mixedExtension.Profile) : |G.expectedValue Φ μ| ≤ B := by
  have h₁ := iConvexComb_le_add (independentProduct μ) (f := Φ) (g := fun _ => 0) (c := B)
    fun σ _ => by linarith only [(abs_le.mp (hB σ)).2]
  have h₂ := iConvexComb_le_add (independentProduct μ) (f := fun _ => 0) (g := Φ) (c := B)
    fun σ _ => by linarith only [(abs_le.mp (hB σ)).1]
  rw [iConvexComb_const] at h₁ h₂
  exact abs_le.mpr ⟨by simp only [expectedValue]; linarith only [h₂],
    by simp only [expectedValue]; linarith only [h₁]⟩

variable [∀ i, Finite (G.strategy i)] {w : N → ℝ} {Φ : G.Profile → ℝ} {s : ℕ → G.Profile}

/-- In a finite game with a positively weighted potential, the beliefs of every fictitious
play are eventually an `ε`-equilibrium of the mixed extension, for each `ε > 0`. In a finite
game this means that every limit point of the beliefs is an equilibrium.

Reference: Monderer & Shapley, *Potential Games* (1996), Theorem 2.4. Its source is
*Fictitious Play Property for Games with Identical Interests* (1996), Theorem A, for
identical payoffs. A weighted potential game has identical interests in the sense defined
at the end of §1. -/
theorem IsWeightedPotential.eventually_isApproxNashEquilibrium (hΦ : G.IsWeightedPotential w Φ)
    (hw : ∀ i, 0 < w i) (hs : G.IsFictitiousPlay s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t) := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ σ, |Φ σ| ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun σ => |Φ σ|).bddAbove
    exact ⟨B, fun σ => hB ⟨σ, rfl⟩⟩
  let U := G.expectedValue Φ
  let μ := G.beliefs s
  let ν : ℕ → G.mixedExtension.Profile := fun t i => .single (s (t + 1) i)
  let δ : ℕ → ℝ := fun t => 1 / ((t : ℝ) + 2)
  let a : ℕ → ℝ := fun t => ∑ i, (U (update (μ t) i (ν t i)) - U (μ t))
  have hU (ρ) : |U ρ| ≤ B := abs_expectedValue_le hB ρ
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hU (μ 0))
  have hδ (t : ℕ) : 0 ≤ δ t := by positivity
  have hmix (t : ℕ) (ρ : G.mixedExtension.Profile) (i : N) : U (update ρ i (μ (t + 1) i)) =
      (1 - δ t) * U (update ρ i (μ t i)) + δ t * U (update ρ i (ν t i)) := by
    simp only [U, μ, δ, ν]
    rw [G.expectedValue_update Φ ρ i (G.beliefs s (t + 1) i), iConvexComb_beliefs_succ,
      ← G.expectedValue_update Φ ρ i (G.beliefs s t i)]
  have hbest (t : ℕ) (i : N) (q : MixedStrategy (G.strategy i)) :
      U (update (μ t) i q) ≤ U (update (μ t) i (ν t i)) := by
    have h := hs t i q
    have h₁ := hΦ.mixedExtension (μ t) i q
    have h₂ := hΦ.mixedExtension (μ t) i (ν t i)
    simp only [smul_eq_mul] at h₁ h₂
    refine le_of_mul_le_mul_left ?_ (hw i)
    simp only [U]
    simp only [μ, ν] at h₁ h₂ ⊢
    linarith only [h, h₁, h₂]
  have hterm (t : ℕ) (i : N) : 0 ≤ U (update (μ t) i (ν t i)) - U (μ t) := by
    have := hbest t i (μ t i)
    rw [update_eq_self] at this
    exact sub_nonneg.mpr this
  have ha (t : ℕ) : 0 ≤ a t := sum_nonneg fun i _ => hterm t i
  -- The expected potential rises by the total gain, up to a second-order error.
  let C := 4 * B * (Fintype.card N : ℝ) ^ 2
  have hrise (t : ℕ) : δ t * a t ≤ U (μ (t + 1)) - U (μ t) + C * δ t ^ 2 := by
    have h := abs_piecewise_sub_sum_le (hδ t) hU (hmix t) univ
    rw [piecewise_univ, card_univ] at h
    simp only [a, C]
    linarith only [(abs_le.mp h).1]
  have hsq : Summable fun t => δ t ^ 2 := by
    have := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine this.congr fun t => ?_
    simp only [δ]
    push_cast
    rw [div_pow, one_pow]
  have hdiv : ¬ Summable δ := by
    have := (summable_nat_add_iff 2).not.mpr Real.not_summable_one_div_natCast
    refine fun h => this (h.congr fun t => ?_)
    simp [δ]
  have hδ₀ : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 2).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun t => ?_
    simp [δ]
  have hsum : Summable fun t => δ t * a t := by
    refine summable_of_sum_range_le (c := 2 * B + C * ∑' t, δ t ^ 2)
      (fun t => mul_nonneg (hδ t) (ha t)) fun n => (sum_le_sum fun t _ => hrise t).trans ?_
    rw [sum_add_distrib, sum_range_sub fun t => U (μ t), ← mul_sum]
    have h₁ := abs_le.mp (hU (μ n))
    have h₂ := abs_le.mp (hU (μ 0))
    have h₃ := mul_le_mul_of_nonneg_left (hsq.sum_le_tsum (range n) fun t _ => sq_nonneg _)
      (show 0 ≤ C by positivity)
    linarith only [h₁.2, h₂.1, h₃]
  -- The total gain cannot jump up between rounds.
  have hstep (t : ℕ) : a (t + 1) ≤ a t + 4 * B * (Fintype.card N : ℝ) ^ 2 * δ t := by
    have hone (i : N) : U (update (μ (t + 1)) i (ν (t + 1) i)) - U (μ (t + 1)) ≤
        U (update (μ t) i (ν t i)) - U (μ t) + 4 * B * δ t * Fintype.card N := by
      have h₁ := abs_piecewise_sub_le (hδ t) hU (hmix t) (univ.erase i)
        (σ := update (μ t) i (ν (t + 1) i)) fun j hj => update_of_ne (ne_of_mem_erase hj) _ _
      have hpw : (univ.erase i).piecewise (μ (t + 1)) (update (μ t) i (ν (t + 1) i)) =
          update (μ (t + 1)) i (ν (t + 1) i) := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      have h₂ := abs_piecewise_sub_le (hδ t) hU (hmix t) univ (σ := μ t) fun _ _ => rfl
      rw [hpw] at h₁
      rw [piecewise_univ, card_univ] at h₂
      have h₃ : 2 * B * δ t * (#(univ.erase i) : ℝ) ≤ 2 * B * δ t * Fintype.card N := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hδ t))
        exact_mod_cast card_le_univ _
      have h₄ := hbest t i (ν (t + 1) i)
      linarith only [(abs_le.mp h₁).2, (abs_le.mp h₂).1, h₃, h₄]
    refine (sum_le_sum fun i _ => hone i).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    ring
  have hlim := tendsto_zero_of_summable_mul hδ hδ₀ hdiv ha hstep hsum
  have hW : 0 < ∑ i, w i + 1 := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (hw i).le) one_pos
  filter_upwards [hlim.eventually_lt_const (div_pos hε hW)] with t ht i q
  rw [lt_div_iff₀ hW] at ht
  have h₁ := hΦ.mixedExtension (μ t) i q
  have h₂ := single_le_sum (f := fun i => U (update (μ t) i (ν t i)) - U (μ t))
    (fun i _ => hterm t i) (mem_univ i)
  have h₃ : w i ≤ ∑ i, w i + 1 :=
    (single_le_sum (fun i _ => (hw i).le) (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  have h₄ : w i * (U (update (μ t) i q) - U (μ t)) ≤ w i * a t :=
    mul_le_mul_of_nonneg_left ((sub_le_sub_right (hbest t i q) _).trans h₂) (hw i).le
  have h₅ := mul_le_mul_of_nonneg_right h₃ (ha t)
  simp only [smul_eq_mul] at h₁
  simp only [U, μ] at h₄ ht h₁ h₅ ⊢
  linarith only [h₁, h₄, h₅, ht]

/-- In a finite game with an exact potential, the beliefs of every fictitious play are
eventually an `ε`-equilibrium of the mixed extension, for each `ε > 0`.

Reference: Monderer & Shapley, *Potential Games* (1996), Theorem 2.4, and *Fictitious Play
Property for Games with Identical Interests* (1996), Theorem A for identical payoffs. -/
theorem IsExactPotential.eventually_isApproxNashEquilibrium (hΦ : G.IsExactPotential Φ)
    (hs : G.IsFictitiousPlay s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t) :=
  (isWeightedPotential_one_iff.mpr hΦ).eventually_isApproxNashEquilibrium
    (fun _ => one_pos) hs hε

end

end GameTheoryLib.StrategicGame

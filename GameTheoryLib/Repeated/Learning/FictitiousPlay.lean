module

public import GameTheoryLib.NormalForm.Potential.Approximate
public import GameTheoryLib.NormalForm.Potential.Mixed
public import GameTheoryLib.Repeated.NoRegret.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.MathlibExtras.MultiAffine
import GameTheoryLib.MathlibExtras.StepSizes
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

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

/-- Replace the payoff function of a strategic game while keeping its strategy types. -/
abbrev withPayoff {U V : Type*} (G : StrategicGame N U) (v : G.Profile → N → V) :
    StrategicGame N V where
  strategy := G.strategy
  payoff := v

/-- A play converges in beliefs to equilibrium when, for every `ε > 0`, the beliefs are
eventually an `ε`-equilibrium of the mixed extension.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1. The paper uses the distance to the set of equilibria and says
that this is equivalent (p. 261). The equivalence is not proved here. -/
@[expose] def ConvergesInBeliefs (G : StrategicGame N ℝ) (s : ℕ → G.Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)

/-- A play converges in beliefs to equilibrium in the Cesàro mean when, for every `ε > 0`,
the fraction of rounds whose beliefs fail to be an `ε`-equilibrium tends to zero.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, equation (1.1). -/
@[expose] noncomputable def ConvergesInBeliefsCesaro (G : StrategicGame N ℝ)
    (s : ℕ → G.Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun T : ℕ =>
      letI := Classical.decPred fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)
      (((range T).filter fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)).card : ℝ) / T)
      atTop (𝓝 0)

/-- A game has the fictitious play property (FPP) when every fictitious play converges in
beliefs to equilibrium.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1. -/
@[expose] def HasFictitiousPlayProperty (G : StrategicGame N ℝ) : Prop :=
  ∀ s, G.IsFictitiousPlay s → G.ConvergesInBeliefs s

/-- Tie-breaking rule of Monderer & Sela: a player never switches away from their previous
action if it is still a best response to the current beliefs.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Footnote 6. -/
@[expose] def StaysOnBestResponse (G : StrategicGame N ℝ) (s : ℕ → G.Profile) : Prop :=
  ∀ t i, G.mixedExtension.IsBestResponse (G.beliefs s t) i (.single (s t i)) →
    s (t + 1) i = s t i

/-- Fictitious play property in strategies (FPPS): under the tie-breaking rule of Footnote 6,
every fictitious play eventually remains at a single pure Nash equilibrium.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3 and Footnote 6. -/
@[expose] def HasFPPS (G : StrategicGame N ℝ) : Prop :=
  ∀ s, G.IsFictitiousPlay s → G.StaysOnBestResponse s →
    ∃ σ, G.IsNashEquilibrium σ ∧ ∀ᶠ t in atTop, s t = σ

/-- Two payoff assignments on the same strategy sets are best-response equivalent in mixed
strategies when every player has the same mixed best responses against every mixed profile.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, p. 263. -/
@[expose] def IsMixedBestResponseEquiv (G : StrategicGame N ℝ) (v : G.Profile → N → ℝ) : Prop :=
  ∀ (μ : G.mixedExtension.Profile) (i : N) (q : MixedStrategy (G.strategy i)),
    G.mixedExtension.IsBestResponse μ i q ↔
      (G.withPayoff v).mixedExtension.IsBestResponse μ i q

/-- A game has identical interests when it is best-response equivalent in mixed strategies to
a game in which all players share the same payoff function.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, p. 263. -/
@[expose] def HasIdenticalInterests (G : StrategicGame N ℝ) : Prop :=
  ∃ u : G.Profile → ℝ, G.IsMixedBestResponseEquiv fun σ _ => u σ

/-- In any finite strategic game, the beliefs of a sequence of pure profiles converge to
equilibrium if and only if they converge to equilibrium in the Cesàro mean.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), Lemma 1. -/
theorem convergesInBeliefs_iff_cesaro :
    G.ConvergesInBeliefs s ↔ G.ConvergesInBeliefsCesaro s := by
  constructor
  · intro h ε hε
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (h ε hε)
    have hupper : Tendsto (fun T : ℕ => (T₀ : ℝ) / T) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T₀ : ℝ)
    refine squeeze_zero (fun T => by positivity) (fun T => ?_) hupper
    let _ := Classical.decPred fun t =>
      ¬ G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg T)
    have hsub : ((range T).filter fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)) ⊆ range T₀ := by
      intro t ht
      rw [mem_filter] at ht
      exact mem_range.mpr (by by_contra hge; exact ht.2 (hT₀ t (Nat.not_lt.mp hge)))
    have hcard : (((range T).filter fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)).card) ≤ T₀ :=
      (card_le_card hsub).trans (by simp)
    exact_mod_cast hcard
  · intro h ε hε
    obtain ⟨B, hB₀, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ σ i, |G.payoff σ i| ≤ B := by
      have : Finite (G.Profile × N) := inferInstance
      obtain ⟨B, hB⟩ := (Set.finite_range fun p : G.Profile × N => |G.payoff p.1 p.2|).bddAbove
      exact ⟨max B 0, le_max_right _ _, fun σ i => (hB ⟨(σ, i), rfl⟩).trans (le_max_left _ _)⟩
    -- One-step bound on every player's unilateral deviation gain.
    let L : ℝ := 4 * B * (Fintype.card N : ℝ) + 1
    have hL : 0 < L := by positivity
    have hstep (t : ℕ) (i : N) (q : MixedStrategy (G.strategy i)) :
        (G.expectedPayoff (deviate (G.beliefs s t) i q) i -
          G.expectedPayoff (G.beliefs s t) i) -
        (G.expectedPayoff (deviate (G.beliefs s (t + 1)) i q) i -
          G.expectedPayoff (G.beliefs s (t + 1)) i) ≤ L / ((t : ℝ) + 1) := by
      let μ := G.beliefs s
      let ν : ℕ → G.mixedExtension.Profile := fun k j => .single (s (k + 1) j)
      let δ : ℝ := 1 / ((t : ℝ) + 2)
      have hδ : 0 ≤ δ := by positivity
      have hU (ρ : G.mixedExtension.Profile) : |G.expectedPayoff ρ i| ≤ B := by
        rw [G.expectedPayoff_eq_expectedValue]
        exact abs_expectedValue_le (fun σ => hB σ i) ρ
      have hmix (ρ : G.mixedExtension.Profile) (j : N) :
          G.expectedPayoff (update ρ j (μ (t + 1) j)) i =
            (1 - δ) * G.expectedPayoff (update ρ j (μ t j)) i +
              δ * G.expectedPayoff (update ρ j (ν t j)) i := by
        simp only [μ, δ, ν, G.expectedPayoff_eq_expectedValue]
        rw [G.expectedValue_update _ ρ j (G.beliefs s (t + 1) j), iConvexComb_beliefs_succ,
          ← G.expectedValue_update _ ρ j (G.beliefs s t j)]
      have h₁ := abs_piecewise_sub_le hδ hU hmix (univ.erase i)
        (σ := update (μ t) i q) fun j hj => update_of_ne (ne_of_mem_erase hj) _ _
      have hpw : (univ.erase i).piecewise (μ (t + 1)) (update (μ t) i q) =
          update (μ (t + 1)) i q := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      rw [hpw] at h₁
      have h₂ := abs_piecewise_sub_le hδ hU hmix univ (σ := μ t) fun _ _ => rfl
      rw [piecewise_univ, card_univ] at h₂
      have hcard : (#(univ.erase i) : ℝ) ≤ Fintype.card N := by exact_mod_cast card_le_univ _
      have hδle : δ ≤ 1 / ((t : ℝ) + 1) := by
        dsimp only [δ]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : 4 * B * δ * (Fintype.card N : ℝ) ≤ L / ((t : ℝ) + 1) := by
        have hpos : 0 ≤ 4 * B * (Fintype.card N : ℝ) := by positivity
        calc 4 * B * δ * (Fintype.card N : ℝ)
            = (4 * B * (Fintype.card N : ℝ)) * δ := by ring
          _ ≤ (4 * B * (Fintype.card N : ℝ)) * (1 / ((t : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hδle hpos
          _ ≤ L * (1 / ((t : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp only [L]; linarith
          _ = L / ((t : ℝ) + 1) := by ring
      have h4 : 2 * B * δ * (#(univ.erase i) : ℝ) ≤ 2 * B * δ * (Fintype.card N : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      simp only [deviate]
      linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, h3, h4]
    -- Multi-step telescoping bound starting from round `T`.
    have htele (T k : ℕ) (i : N) (q : MixedStrategy (G.strategy i)) :
        (G.expectedPayoff (deviate (G.beliefs s T) i q) i -
          G.expectedPayoff (G.beliefs s T) i) -
        (G.expectedPayoff (deviate (G.beliefs s (T + k)) i q) i -
          G.expectedPayoff (G.beliefs s (T + k)) i) ≤ (k : ℝ) * (L / ((T : ℝ) + 1)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hle : L / (((T + k : ℕ) : ℝ) + 1) ≤ L / ((T : ℝ) + 1) :=
          div_le_div_of_nonneg_left hL.le (by positivity) (by push_cast; linarith)
        have hs' := hstep (T + k) i q
        rw [← Nat.add_assoc]
        push_cast
        linarith only [ih, hs', hle]
    let c : ℝ := ε / (4 * L)
    have hc : 0 < c := by positivity
    let η : ℝ := c / (2 * (1 + c))
    have hη : 0 < η := by positivity
    have hces := (h (ε / 2) (half_pos hε)).eventually (gt_mem_nhds hη)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hces
    refine eventually_atTop.mpr ⟨max T₀ 1, fun T hT => ?_⟩
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_max_right T₀ 1).trans hT
    have hTT₀ : T₀ ≤ T := (le_max_left T₀ 1).trans hT
    by_contra hnot
    simp only [IsApproxNashEquilibrium, not_forall, not_le] at hnot
    obtain ⟨i, q, hq⟩ := hnot
    let K : ℕ := ⌊c * (T : ℝ)⌋₊
    let T' : ℕ := T + K + 1
    have hT'ge : T₀ ≤ T' := hTT₀.trans (by omega)
    have hbad (k : ℕ) (hk : k ≤ K) :
        ¬ G.mixedExtension.IsApproxNashEquilibrium (ε / 2) (G.beliefs s (T + k)) := by
      intro heq
      have h1 := heq i q
      have h2 := htele T k i q
      have hk_le : (k : ℝ) ≤ c * (T : ℝ) :=
        (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
      have hbound : (k : ℝ) * (L / ((T : ℝ) + 1)) ≤ ε / 4 := by
        have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
        have hfrac : (T : ℝ) / ((T : ℝ) + 1) ≤ 1 := (div_le_one hTpos).mpr (by linarith)
        calc (k : ℝ) * (L / ((T : ℝ) + 1))
            ≤ (c * (T : ℝ)) * (L / ((T : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ = (c * L) * ((T : ℝ) / ((T : ℝ) + 1)) := by ring
          _ ≤ (c * L) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = ε / 4 := by dsimp only [c]; field_simp
      linarith only [hq, h1, h2, hbound, hε]
    let _ := Classical.decPred fun t =>
      ¬ G.mixedExtension.IsApproxNashEquilibrium (ε / 2) (G.beliefs s t)
    have hsub : Icc T (T + K) ⊆ (range T').filter fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium (ε / 2) (G.beliefs s t) := by
      intro t ht
      rw [mem_Icc] at ht
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have hteq : t = T + (t - T) := by omega
      rw [hteq]
      exact hbad (t - T) (by omega)
    have hcard_ge : ((K + 1 : ℕ) : ℝ) ≤ (((range T').filter fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium (ε / 2) (G.beliefs s t)).card : ℝ) := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      have hsimp : T + K + 1 - T = K + 1 := by omega
      rw [hsimp] at this
      exact_mod_cast this
    have hlt := hT₀ T' hT'ge
    have hT'pos : (0 : ℝ) < T' := by positivity
    rw [div_lt_iff₀ hT'pos] at hlt
    have hKgt : c * (T : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one (c * (T : ℝ))
    have hT'le : (T' : ℝ) ≤ 2 * (1 + c) * (T : ℝ) := by
      have hKle : (K : ℝ) ≤ c * (T : ℝ) := Nat.floor_le (by positivity)
      have : (T' : ℝ) = (T : ℝ) + (K : ℝ) + 1 := by dsimp only [T']; push_cast; ring
      nlinarith only [this, hKle, hT1, hc]
    have hηT' : η * (T' : ℝ) ≤ c * (T : ℝ) := by
      calc η * (T' : ℝ) ≤ η * (2 * (1 + c) * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hT'le hη.le
        _ = c * (T : ℝ) := by dsimp only [η]; field_simp
    push_cast at hcard_ge
    linarith only [hKgt, hcard_ge, hlt, hηT']

omit [∀ i, Finite (G.strategy i)] in
/-- Mixed best-response equivalence preserves fictitious play processes. -/
theorem IsMixedBestResponseEquiv.isFictitiousPlay_iff {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) :
    G.IsFictitiousPlay s ↔ (G.withPayoff v).IsFictitiousPlay s :=
  forall₂_congr fun t i => h (G.beliefs s t) i (.single (s (t + 1) i))

omit [∀ i, Finite (G.strategy i)] in
/-- Mixed best-response equivalence preserves the set of mixed Nash equilibria. -/
theorem IsMixedBestResponseEquiv.isNashEquilibrium_mixedExtension_iff {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) (μ : G.mixedExtension.Profile) :
    G.mixedExtension.IsNashEquilibrium μ ↔
      (G.withPayoff v).mixedExtension.IsNashEquilibrium μ := by
  rw [G.mixedExtension.isNashEquilibrium_iff_isBestResponse,
    (G.withPayoff v).mixedExtension.isNashEquilibrium_iff_isBestResponse]
  exact forall_congr' fun i => h μ i (μ i)

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ x ∈ s, Continuous (f x)) :
    Continuous fun μ => ∑ x ∈ s, f x μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun x hx => hf x (mem_insert_of_mem hx))

private theorem continuous_finset_prod_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ x ∈ s, Continuous (f x)) :
    Continuous fun μ => ∏ x ∈ s, f x μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun x hx => hf x (mem_insert_of_mem hx))

/-- On finite action sets, mixed best-response equivalence transfers `ε`-equilibria:
every sufficiently tight `δ`-equilibrium of `G.withPayoff v` is an `ε`-equilibrium of `G`. -/
theorem IsMixedBestResponseEquiv.exists_isApproxNashEquilibrium {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : G.mixedExtension.Profile,
      (G.withPayoff v).mixedExtension.IsApproxNashEquilibrium δ μ →
        G.mixedExtension.IsApproxNashEquilibrium ε μ := by
  let _ : ∀ i, Fintype (G.strategy i) := fun i => Fintype.ofFinite (G.strategy i)
  have hcont_exp (w : G.Profile → N → ℝ) (i : N) :
      Continuous fun μ : G.mixedExtension.Profile =>
        (G.withPayoff w).expectedPayoff μ i := by
    have heq : (fun μ : G.mixedExtension.Profile => (G.withPayoff w).expectedPayoff μ i) =
        fun μ => ∑ a : G.Profile, (∏ j, (μ j).weights (a j)) * w a i :=
      funext fun μ => (G.withPayoff w).expectedPayoff_eq_sum μ i
    rw [heq]
    refine continuous_finset_sum_real (X := G.mixedExtension.Profile) (univ : Finset G.Profile)
      (fun a μ => (∏ j : N, (μ j).weights (a j)) * w a i) fun a _ =>
      (continuous_finset_prod_real (X := G.mixedExtension.Profile) (univ : Finset N)
        (fun j μ => (μ j).weights (a j)) fun j _ =>
        (StdSimplex.continuous_weights_apply ℝ (a j)).comp (continuous_apply j)).mul
        continuous_const
  have hcont_dev (w : G.Profile → N → ℝ) (i : N) (b : G.strategy i) :
      Continuous fun μ : G.mixedExtension.Profile =>
        (G.withPayoff w).expectedPayoff (deviate μ i (.single b)) i := by
    refine (hcont_exp w i).comp (continuous_pi fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simpa [deviate] using continuous_const
    · simpa [deviate, hj] using continuous_apply j
  -- Sum of nonnegative pure-deviation gains: continuous, vanishes iff mixed NE.
  let gap (w : G.Profile → N → ℝ) (μ : G.mixedExtension.Profile) : ℝ :=
    ∑ i : N, ∑ b : G.strategy i,
      max ((G.withPayoff w).expectedPayoff (deviate μ i (.single b)) i -
        (G.withPayoff w).expectedPayoff μ i) 0
  have hcont_gap (w : G.Profile → N → ℝ) : Continuous (gap w) :=
    continuous_finset_sum_real (X := G.mixedExtension.Profile) (univ : Finset N)
      (fun i μ => ∑ b : G.strategy i,
        max ((G.withPayoff w).expectedPayoff (deviate μ i (.single b)) i -
          (G.withPayoff w).expectedPayoff μ i) 0) fun i _ =>
      continuous_finset_sum_real (X := G.mixedExtension.Profile) (univ : Finset (G.strategy i))
        (fun b μ =>
          max ((G.withPayoff w).expectedPayoff (deviate μ i (.single b)) i -
            (G.withPayoff w).expectedPayoff μ i) 0) fun b _ =>
        ((hcont_dev w i b).sub (hcont_exp w i)).max continuous_const
  have hgap_nonneg (w : G.Profile → N → ℝ) (μ : G.mixedExtension.Profile) : 0 ≤ gap w μ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _
  have hgap_eq_zero (w : G.Profile → N → ℝ) (μ : G.mixedExtension.Profile) :
      gap w μ = 0 ↔ (G.withPayoff w).mixedExtension.IsNashEquilibrium μ := by
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => le_max_right _ _)]
    refine ⟨fun h0 i q => ?_, fun hne i _ => ?_⟩
    · have hpure (b : G.strategy i) :
          (G.withPayoff w).expectedPayoff (deviate μ i (.single b)) i ≤
            (G.withPayoff w).expectedPayoff μ i := by
        have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)).mp
          (h0 i (mem_univ i)) b (mem_univ b)
        exact sub_nonpos.mp (max_eq_right_iff.mp hi)
      change (G.withPayoff w).expectedPayoff (deviate μ i q) i ≤ (G.withPayoff w).expectedPayoff μ i
      rw [(G.withPayoff w).expectedPayoff_update μ i q]
      have := iConvexComb_le_add q (g := fun _ => (G.withPayoff w).expectedPayoff μ i) (c := 0)
        fun b _ => by simpa using hpure b
      rwa [iConvexComb_const, add_zero] at this
    · refine sum_eq_zero fun b _ => max_eq_right (sub_nonpos.mpr ?_)
      exact hne i (.single b)
  have happrox_of_gap_lt {μ : G.mixedExtension.Profile} (hμ : gap G.payoff μ < ε) :
      G.mixedExtension.IsApproxNashEquilibrium ε μ := by
    intro i q
    have hpure (b : G.strategy i) :
        G.expectedPayoff (deviate μ i (.single b)) i ≤ G.expectedPayoff μ i + ε := by
      have hinner : max (G.expectedPayoff (deviate μ i (.single b)) i - G.expectedPayoff μ i) 0 ≤
          ∑ b' : G.strategy i,
            max (G.expectedPayoff (deviate μ i (.single b')) i - G.expectedPayoff μ i) 0 :=
        single_le_sum (f := fun b' : G.strategy i =>
            max (G.expectedPayoff (deviate μ i (.single b')) i - G.expectedPayoff μ i) 0)
          (fun _ _ => le_max_right _ _) (mem_univ b)
      have houter : (∑ b' : G.strategy i,
            max (G.expectedPayoff (deviate μ i (.single b')) i - G.expectedPayoff μ i) 0) ≤
          gap G.payoff μ :=
        single_le_sum (f := fun j : N => ∑ b' : G.strategy j,
            max ((G.withPayoff G.payoff).expectedPayoff (deviate μ j (.single b')) j -
              (G.withPayoff G.payoff).expectedPayoff μ j) 0)
          (fun _ _ => sum_nonneg fun _ _ => le_max_right _ _) (mem_univ i)
      have hle : G.expectedPayoff (deviate μ i (.single b)) i - G.expectedPayoff μ i ≤
          gap G.payoff μ := (le_max_left _ _).trans (hinner.trans houter)
      linarith only [hle, hμ]
    change G.expectedPayoff (deviate μ i q) i ≤ G.expectedPayoff μ i + ε
    rw [G.expectedPayoff_update μ i q]
    have := iConvexComb_le_add q (g := fun _ => G.expectedPayoff μ i) (c := ε)
      fun b _ => hpure b
    rwa [iConvexComb_const] at this
  let S : Set G.mixedExtension.Profile := {μ | ε ≤ gap G.payoff μ}
  have hS_compact : IsCompact S := (isClosed_le continuous_const (hcont_gap G.payoff)).isCompact
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, one_pos, fun μ _ => happrox_of_gap_lt ?_⟩
    by_contra hge
    have hmem : μ ∈ S := not_lt.mp hge
    rw [hS_empty] at hmem
    exact hmem
  · obtain ⟨μ₀, hμ₀S, hμ₀min⟩ := hS_compact.exists_isMinOn hS_ne (hcont_gap v).continuousOn
    have hpos : 0 < gap v μ₀ := by
      refine (hgap_nonneg v μ₀).lt_of_ne' fun hzero => ?_
      have hne_v : (G.withPayoff v).mixedExtension.IsNashEquilibrium μ₀ :=
        (hgap_eq_zero v μ₀).mp hzero
      have hne_G : G.mixedExtension.IsNashEquilibrium μ₀ :=
        (h.isNashEquilibrium_mixedExtension_iff μ₀).mpr hne_v
      have hG0 : gap G.payoff μ₀ = 0 := (hgap_eq_zero G.payoff μ₀).mpr hne_G
      have hεle : ε ≤ gap G.payoff μ₀ := hμ₀S
      linarith only [hε, hG0, hεle]
    let C : ℝ := ∑ i : N, (Fintype.card (G.strategy i) : ℝ)
    have hC : 0 ≤ C := sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine ⟨gap v μ₀ / (C + 1), by positivity, fun μ hμ => happrox_of_gap_lt ?_⟩
    have hgap_le : gap v μ ≤ C * (gap v μ₀ / (C + 1)) := by
      have hδ0 : 0 ≤ gap v μ₀ / (C + 1) := by positivity
      calc gap v μ
          ≤ ∑ i : N, ∑ _b : G.strategy i, (gap v μ₀ / (C + 1)) := by
            refine sum_le_sum fun i _ => sum_le_sum fun b _ => max_le ?_ hδ0
            exact sub_le_iff_le_add'.mpr (by simpa [add_comm] using hμ i (.single b))
        _ = C * (gap v μ₀ / (C + 1)) := by
            simp only [C, sum_const, card_univ, nsmul_eq_mul, sum_mul]
    have hlt : gap v μ < gap v μ₀ := by
      have hlt' : C * (gap v μ₀ / (C + 1)) < gap v μ₀ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith only [hpos]
      exact hgap_le.trans_lt hlt'
    by_contra hge
    exact hlt.not_ge (hμ₀min (not_lt.mp hge))

/-- Mixed best-response equivalence preserves convergence in beliefs. -/
theorem IsMixedBestResponseEquiv.convergesInBeliefs_iff {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) :
    G.ConvergesInBeliefs s ↔ (G.withPayoff v).ConvergesInBeliefs s := by
  have hsymm : (G.withPayoff v).IsMixedBestResponseEquiv G.payoff := fun μ i q => (h μ i q).symm
  constructor
  · intro hG ε hε
    obtain ⟨δ, hδ, htr⟩ := hsymm.exists_isApproxNashEquilibrium hε
    filter_upwards [hG δ hδ] with t ht
    exact htr _ ht
  · intro hv ε hε
    obtain ⟨δ, hδ, htr⟩ := h.exists_isApproxNashEquilibrium hε
    filter_upwards [hv δ hδ] with t ht
    exact htr _ ht

/-- Mixed best-response equivalence preserves the fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, p. 263. -/
theorem IsMixedBestResponseEquiv.hasFictitiousPlayProperty_iff {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) :
    G.HasFictitiousPlayProperty ↔ (G.withPayoff v).HasFictitiousPlayProperty :=
  forall_congr' fun _ => imp_congr h.isFictitiousPlay_iff h.convergesInBeliefs_iff

/-- Every finite weighted potential game has the fictitious play property. -/
theorem IsWeightedPotential.hasFictitiousPlayProperty (hΦ : G.IsWeightedPotential w Φ)
    (hw : ∀ i, 0 < w i) : G.HasFictitiousPlayProperty :=
  fun _ hs _ hε => hΦ.eventually_isApproxNashEquilibrium hw hs hε

/-- Every finite exact potential game has the fictitious play property. -/
theorem IsExactPotential.hasFictitiousPlayProperty (hΦ : G.IsExactPotential Φ) :
    G.HasFictitiousPlayProperty :=
  fun _ hs _ hε => hΦ.eventually_isApproxNashEquilibrium hs hε

/-- Every finite game with identical interests has the fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), Theorem A and §1, p. 263. -/
theorem HasIdenticalInterests.hasFictitiousPlayProperty (h : G.HasIdenticalInterests) :
    G.HasFictitiousPlayProperty := by
  obtain ⟨u, hu⟩ := h
  rw [hu.hasFictitiousPlayProperty_iff]
  have hexact : (G.withPayoff fun σ _ => u σ).IsExactPotential u := fun _ _ _ => rfl
  exact hexact.hasFictitiousPlayProperty

end

end GameTheoryLib.StrategicGame

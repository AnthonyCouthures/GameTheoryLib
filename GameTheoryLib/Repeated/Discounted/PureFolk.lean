module

public import GameTheoryLib.Repeated.Discounted.PureMinmax

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fixed-length punishments and the pure folk theorem

A punishment starts with a fixed number of repetitions of a profile and
ends with a reward path. The tracking bound pays for temptation even when
the deviator is already on their own reward path. The two-player construction
uses a single mutual punishment and returns both players to the target.
-/

namespace GameTheoryLib.RepeatedGame

public section

open Filter MathlibExtras StrategicGame
open scoped Topology

variable {N : Type*} {G : RepeatedGame N}

/-- Play `a` for `L` periods, then switch to the reward path `y`. -/
@[expose] def punishmentPath {S : StrategicGame N ℝ} (a : S.Profile) (L : ℕ)
    (y : ℕ → S.Profile) (t : ℕ) : S.Profile := if t < L then a else y (t - L)

/-- A finite punishment mixes its stage payoff with the exact reward value. -/
theorem pathPayoff_punishmentPath (a : G.stage.Profile) (L : ℕ) (y : ℕ → G.stage.Profile)
    (i : N) (hb : G.BoundedPayoff i) :
    G.pathPayoff G.discount (punishmentPath a L y) i =
      (1 - G.discount ^ L) * G.stage.payoff a i + G.discount ^ L * G.pathPayoff G.discount y i := by
  induction L with
  | zero =>
    have he : punishmentPath a 0 y = y := by funext t; simp [punishmentPath]
    simp [he]
  | succ L ih =>
    obtain ⟨B, hB⟩ := hb
    have hs (t : ℕ) : punishmentPath a (L + 1) y (t + 1) = punishmentPath a L y t := by
      simp [punishmentPath]
    unfold pathPayoff at *
    rw [discountedAverage_eq G.discount_nonneg G.discount_lt_one (fun t => hB _)]
    simp_rw [hs]
    rw [ih, pow_succ]
    have hz : punishmentPath a (L + 1) y 0 = a := by simp [punishmentPath]
    rw [hz]
    ring

private theorem tail_punishment (a : G.stage.Profile) (L : ℕ) (y : ℕ → G.stage.Profile)
    (t : ℕ) (ht : t ≤ L) :
    G.tailPayoff (punishmentPath a L y) t =
      G.pathPayoff G.discount (punishmentPath a (L - t) y) := by
  unfold tailPayoff
  congr 1
  funext n
  unfold punishmentPath
  split_ifs <;> first | rfl | omega | congr 1; omega

private theorem tail_reward (a : G.stage.Profile) (L : ℕ) (y : ℕ → G.stage.Profile)
    (t : ℕ) (ht : L ≤ t) :
    G.tailPayoff (punishmentPath a L y) t = G.tailPayoff y (t - L) := by
  unfold tailPayoff
  congr 1
  funext n
  rw [punishmentPath, ite_eq_right (by omega), show t + n - L = t - L + n by omega]

/-- At the limit the geometric sum is the fixed length `L`. After division
by the current weight, the required margin is independent of the discount. -/
private theorem reward_incentive {u w M C : ℝ} {L : ℕ}
    (hL : M - w + C < L * (w - u)) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ),
      (1 - δ) * M + δ * ((1 - δ ^ L) * u + δ ^ L * w) ≤ w - (1 - δ) * C := by
  have hc : Continuous (fun δ : ℝ => δ * (∑ n ∈ Finset.range L, δ ^ n) * (w - u)) := by
    fun_prop
  have he : ∀ᶠ δ in 𝓝 (1 : ℝ),
      M - w + C < δ * (∑ n ∈ Finset.range L, δ ^ n) * (w - u) :=
    hc.continuousAt.eventually (lt_mem_nhds (by simpa using hL))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with δ h hδ
  have h₁ : δ < 1 := hδ
  have hm := mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr h₁.le)
  linear_combination hm + δ * (w - u) * geom_sum_mul_neg δ L

private theorem during_punishment {u w d M b r : ℝ} (L : ℕ)
    (hu : u ≤ d) (hd : d < w) (hwr : w ≤ r) (hs : b = u ∨ w < r) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ n : ℕ, n ≤ L → ∀ x : ℝ, x ≤ M → (r ≤ w → x ≤ d) →
      (1 - δ) * x + δ * ((1 - δ ^ L) * u + δ ^ L * w) ≤
        (1 - δ ^ n) * b + δ ^ n * r := by
  rcases le_or_gt r w with hrw | hlt
  · have he := hs.resolve_right (not_lt.mpr hrw)
    subst b
    have hc : Continuous (fun δ : ℝ => (1 - δ ^ L) * u + δ ^ L * w) := by fun_prop
    have he : ∀ᶠ δ in 𝓝 (1 : ℝ), d < (1 - δ ^ L) * u + δ ^ L * w :=
      hc.continuousAt.eventually (lt_mem_nhds (by simpa using hd))
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      (lt_mem_nhds zero_lt_one : ∀ᶠ δ : ℝ in 𝓝 1, 0 < δ).filter_mono nhdsWithin_le_nhds]
      with δ h hδ h₀ n hn x _ hx
    have h₁ : δ < 1 := hδ
    have hp := pow_le_pow_of_le_one h₀.le h₁.le hn
    have hx' := mul_le_mul_of_nonneg_left ((hx hrw).trans h.le) (sub_nonneg.mpr h₁.le)
    linarith only [hx', mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (hu.trans hd.le)),
      mul_le_mul_of_nonneg_left hwr (pow_nonneg h₀.le n)]
  · have he : ∀ᶠ δ in 𝓝 (1 : ℝ), ∀ n : Fin (L + 1),
        (1 - δ) * M + δ * ((1 - δ ^ L) * u + δ ^ L * w) <
          (1 - δ ^ (n : ℕ)) * b + δ ^ (n : ℕ) * r := by
      refine eventually_all.mpr fun n => ?_
      have hl : Continuous (fun δ : ℝ =>
          (1 - δ) * M + δ * ((1 - δ ^ L) * u + δ ^ L * w)) := by fun_prop
      have hr : Continuous (fun δ : ℝ =>
          (1 - δ ^ (n : ℕ)) * b + δ ^ (n : ℕ) * r) := by fun_prop
      exact hl.continuousAt.eventually_lt hr.continuousAt (by simpa using hlt)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with δ h hδ n hn x hx _
    have h₁ : δ < 1 := hδ
    exact (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h₁.le)) le_rfl).trans
      (h ⟨n, Nat.lt_succ_of_le hn⟩).le

variable [DecidableEq N] {S : StrategicGame N ℝ} {v : N → ℝ}

/-- The same penal code sustains every path whose tails stay above the floor,
and realizes every feasible target above it, including equality. -/
structure SupportsAbove (G : RepeatedGame N) (p : N → ℕ → G.stage.Profile)
    (floor : N → ℝ) : Prop where
  /-- No change to a prescribed path with sufficiently good tails is needed. -/
  path : ∀ y, (∀ t i, floor i ≤ G.tailPayoff y t i) → G.IsSubgamePerfect (G.simpleProfile y p)
  /-- The realizing path may have tails slightly below its initial payoff. -/
  realize : ∀ v ∈ G.stage.feasiblePayoffs, floor ≤ v →
    ∃ y, G.pathPayoff G.discount y = v ∧ G.IsSubgamePerfect (G.simpleProfile y p)

/-- Every feasible target weakly above the floor is a pure SPE payoff. -/
theorem SupportsAbove.mem_spePayoffs {p : N → ℕ → G.stage.Profile} {floor : N → ℝ}
    (h : G.SupportsAbove p floor) (hv : v ∈ G.stage.feasiblePayoffs) (hle : floor ≤ v) :
    v ∈ G.spePayoffs := by
  obtain ⟨y, hy, hs⟩ := h.realize v hv hle
  exact ⟨_, hs, (congrArg (G.pathPayoff G.discount) (G.outcome_simpleProfile y p)).trans hy⟩

/-- If a single profile clears the floor, it can be played in every period. -/
theorem SupportsAbove.constant {p : N → ℕ → G.stage.Profile} {floor : N → ℝ}
    (h : G.SupportsAbove p floor) {a : G.stage.Profile} (ha : floor ≤ G.stage.payoff a) :
    G.IsSubgamePerfect (G.simpleProfile (fun _ => a) p) := by
  apply h.path
  intro t i
  exact (ha i).trans_eq
    (discountedAverage_const G.discount_nonneg G.discount_lt_one (G.stage.payoff a i)).symm

/-- The fixed-length construction. The reward following player `i`'s punishment
is worst for `i` among the rewards. Ties are allowed for identical punishment
profiles, including a common punishment for everyone. Only a strict bound
on unilateral payoffs during one's own punishment is needed.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §§3.3–3.4, 3.7. -/
theorem exists_fixed_punishment_length [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (a : N → S.Profile) (w : N → N → ℝ) (hw : ∀ i, w i ∈ S.feasiblePayoffs)
    (hd : ∀ i, ∃ d < w i i, ∀ x, S.payoff (deviate (a i) i x) i ≤ d)
    (hmin : ∀ i j, w i i ≤ w j i)
    (hsep : ∀ i j, a j = a i ∨ w i i < w j i) :
    ∃ L : ℕ, ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      let H := S.repeated δ h₀ h₁
      ∃ r : N → ℕ → S.Profile, (∀ j, H.pathPayoff δ (r j) = w j) ∧
        H.SupportsAbove (fun j => punishmentPath (a j) L (r j)) (fun i => w i i) := by
  obtain ⟨C, hC⟩ := eventually_tracking S hb
  choose M hM using fun i => hb i
  choose d hlt hdev using hd
  have hu (i : N) : S.payoff (a i) i ≤ d i := by simpa using hdev i (a i i)
  have hlarge : ∀ᶠ L : ℕ in atTop, ∀ i,
      M i - w i i + C i < L * (w i i - S.payoff (a i) i) := by
    refine eventually_all.mpr fun i => ?_
    have hpos := sub_pos.mpr ((hu i).trans_lt (hlt i))
    exact (tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop ((M i - w i i + C i) / (w i i - S.payoff (a i) i)))).mono
        fun L h => (div_lt_iff₀ hpos).mp h
  obtain ⟨L, hL⟩ := hlarge.exists
  have hreward := eventually_all.mpr fun i => reward_incentive (hL i)
  have hblock := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    during_punishment (M := M i) (b := S.payoff (a j) i) L (hu i) (hlt i) (hmin i j)
      ((hsep i j).imp_left fun e => by rw [e])
  refine ⟨L, ?_⟩
  filter_upwards [hC, hreward, hblock] with δ hc hr hp h₀ h₁ H
  choose r he hrt using fun j => hc h₀ h₁ (w j) (hw j)
  let p (j : N) := punishmentPath (a j) L (r j)
  have hvp (j i : N) : H.pathPayoff δ (p j) i =
      (1 - δ ^ L) * S.payoff (a j) i + δ ^ L * w j i := by
    rw [show H.pathPayoff δ (p j) i = _ from
      pathPayoff_punishmentPath (G := H) (a j) L (r j) i (hb i), he]
  have safe (b : S.Profile) (i : N) :
      (1 - δ) * S.payoff b i + δ * H.pathPayoff δ (p i) i ≤ w i i - (1 - δ) * C i := by
    rw [hvp]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM i b))
      (sub_nonneg.mpr h₁.le)) le_rfl).trans (hr i)
  have hpun (j : N) : H.Deters (p j) p := by
    intro t i x
    rcases lt_or_ge t L with ht | ht
    · have hpt : p j t = a j := ite_eq_left ht
      change (1 - δ) * S.payoff (deviate (p j t) i x) i + δ * H.pathPayoff δ (p i) i ≤
        H.tailPayoff (punishmentPath (a j) L (r j)) t i
      rw [hpt, hvp, tail_punishment _ _ _ _ ht.le,
        pathPayoff_punishmentPath (G := H) _ _ _ i (hb i), he]
      apply hp i j (L - t) (Nat.sub_le _ _) _ ((le_abs_self _).trans (hM i _))
      intro hji
      rw [(hsep i j).resolve_right (not_lt.mpr hji)]
      exact hdev i x
    · refine (safe _ i).trans ?_
      unfold p
      rw [tail_reward _ _ _ _ ht]
      linarith only [hmin i j, (abs_le.mp (hrt j (t - L) i)).1]
  refine ⟨r, he, ?_, ?_⟩
  · intro y hy
    refine H.isSubgamePerfect_simpleProfile y p hb ?_ hpun
    intro t i x
    have hC₀ := (abs_nonneg _).trans (hrt i 0 i)
    exact (safe _ i).trans ((sub_le_self _ hC₀).trans (hy t i))
  · intro z hz hfloor
    obtain ⟨y, hy, hyt⟩ := hc h₀ h₁ z hz
    refine ⟨y, hy, H.isSubgamePerfect_simpleProfile y p hb ?_ hpun⟩
    intro t i x
    refine (safe _ i).trans ?_
    have hzi : w i i ≤ z i := hfloor i
    linarith only [hzi, (abs_le.mp (hyt t i)).1]

/-- Two players can punish each other simultaneously. The same code works
for every path whose tails weakly dominate the target.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.3.1. -/
theorem eventually_supportsAbove_two (hn : Nat.card N = 2)
    (hb : ∀ i, S.BoundedPayoff i) (hv : v ∈ S.pureIR) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      ∃ p, (S.repeated δ h₀ h₁).SupportsAbove p v := by
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  have : Nonempty S.Profile :=
    Set.range_nonempty_iff_nonempty.mp (convexHull_nonempty_iff.mp ⟨v, hv.1⟩)
  choose q d hlt hd using fun i => exists_punishment_of_pureMinmax_lt (hb i) (hv.2 i)
  have other (i : N) := (Nat.card_eq_two_iff' i).mp hn
  let a : S.Profile := fun i => q (other i).exists.choose i
  have he (i) (x : S.strategy i) : deviate a i x = deviate (q i) i x := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    rw [deviate_of_ne _ _ hj, deviate_of_ne _ _ hj]
    unfold a
    rw [(other j).unique (other j).exists.choose_spec (Ne.symm hj)]
  obtain ⟨L, hL⟩ := exists_fixed_punishment_length hb (fun _ => a) (fun _ => v)
    (fun _ => hv.1) (fun i => ⟨d i, hlt i, fun x => by rw [he]; exact hd i x⟩)
    (fun _ _ => le_rfl) (fun _ _ => Or.inl rfl)
  filter_upwards [hL] with δ h h₀ h₁
  obtain ⟨r, _, hp⟩ := h h₀ h₁
  exact ⟨_, hp⟩

/-- With two players every feasible vector strictly above pure minmax is
an exact pure SPE payoff for sufficiently high discounts.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.3.1. -/
theorem pureFolk_two (hn : Nat.card N = 2)
    (hb : ∀ i, S.BoundedPayoff i) (hv : v ∈ S.pureIR) :
    S.IsPatientSPEPayoff v := by
  unfold IsPatientSPEPayoff
  filter_upwards [eventually_supportsAbove_two hn hb hv] with δ h h₀ h₁
  obtain ⟨p, hp⟩ := h h₀ h₁
  exact hp.mem_spePayoffs hv.1 le_rfl

omit [DecidableEq N] in
/-- Each player ranks their own punishment strictly below the target and
below every other punishment in the allowed set `F`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 3.4.1. -/
@[expose] def AllowsPlayerSpecificPunishments (F : Set (N → ℝ)) (v : N → ℝ) : Prop :=
  ∃ w : N → N → ℝ, (∀ i, w i ∈ F) ∧ (∀ i, w i i < v i) ∧
    ∀ i j, i ≠ j → w i i < w j i

/-- Player-specific rewards yield a common code for all paths above the target.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.4.1. -/
theorem eventually_supportsAbove_of_playerSpecific [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (hp : AllowsPlayerSpecificPunishments S.pureIR v) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      ∃ p, (S.repeated δ h₀ h₁).SupportsAbove p v := by
  obtain ⟨w, hw, ht, hs⟩ := hp
  have punish (i : N) : ∃ (a : S.Profile) (d : ℝ), d < w i i ∧
      ∀ x, S.payoff (deviate a i x) i ≤ d := by
    have : Nonempty S.Profile :=
      Set.range_nonempty_iff_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, (hw i).1⟩)
    exact exists_punishment_of_pureMinmax_lt (hb i) ((hw i).2 i)
  choose a d hlt hd using punish
  have hmin (i j) : w i i ≤ w j i := by
    rcases eq_or_ne i j with rfl | hij
    · exact le_rfl
    · exact (hs i j hij).le
  have hsep (i j) : a j = a i ∨ w i i < w j i := by
    rcases eq_or_ne i j with rfl | hij
    · exact Or.inl rfl
    · exact Or.inr (hs i j hij)
  obtain ⟨L, hL⟩ := exists_fixed_punishment_length hb a w (fun i => (hw i).1)
    (fun i => ⟨d i, hlt i, hd i⟩) hmin hsep
  filter_upwards [hL] with δ h h₀ h₁
  obtain ⟨r, _, hp⟩ := h h₀ h₁
  exact ⟨_, fun y hy => hp.path y fun t i => (ht i).le.trans (hy t i),
    fun z hz hle => hp.realize z hz fun i => (ht i).le.trans (hle i)⟩

/-- Player-specific rewards in the strictly individually rational convex
hull sustain the target without a public randomization device.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.4.1. -/
theorem pureFolk_of_playerSpecific [Finite N] (hb : ∀ i, S.BoundedPayoff i)
    (hv : v ∈ S.feasiblePayoffs)
    (hp : AllowsPlayerSpecificPunishments S.pureIR v) : S.IsPatientSPEPayoff v := by
  unfold IsPatientSPEPayoff
  filter_upwards [eventually_supportsAbove_of_playerSpecific hb hp] with δ h h₀ h₁
  obtain ⟨p, h⟩ := h h₀ h₁
  exact h.mem_spePayoffs hv le_rfl

end

end GameTheoryLib.RepeatedGame

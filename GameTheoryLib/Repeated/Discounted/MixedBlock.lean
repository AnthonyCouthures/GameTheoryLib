module

public import GameTheoryLib.Repeated.Discounted.MixedIncentives

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixed punishments with compensation for realized actions

During a block targeting player `k`, the target's continuation depends only
on the remaining duration. Each other player's promise is adjusted after
every realization so the current payoff plus that continuation is constant.
At the end, deterministic paths pay the resulting vector exactly.
-/

namespace GameTheoryLib

public section

open MathlibExtras Convexity Filter Set
open scoped Topology

variable {N : Type*}

namespace StrategicGame

/-- A stage bound also bounds the corresponding coordinate of the feasible hull. -/
theorem abs_le_of_mem_feasiblePayoffs {S : StrategicGame N ℝ} {i : N} {M : ℝ}
    (hb : ∀ a, |S.payoff a i| ≤ M) {v : N → ℝ} (hv : v ∈ S.feasiblePayoffs) :
    |v i| ≤ M := by
  have hh : S.feasiblePayoffs ⊆ {w | w i ∈ Icc (-M) M} := by
    refine convexHull_min (forall_mem_range.mpr fun a => abs_le.mp (hb a)) ?_
    intro x hx y hy a b ha hb he
    exact convex_Icc (-M) M hx hy ha hb he
  exact abs_le.mpr (hh hv)

variable [DecidableEq N] (S : StrategicGame N ℝ)

/-- After observing `a`, carry forward the unpaid part of each punisher's
promise. The targeted player's terminal reward stays fixed.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §3.8, p. 103. -/
@[expose] noncomputable def compensate (δ : ℝ) (k : N) (c : N → ℝ) (a : S.Profile) (i : N) : ℝ :=
  if i = k then c i else (c i - (1 - δ) * S.payoff a i) / δ

/-- Every realization gives the same total return to a punisher who
continues on schedule. -/
theorem compensate_eq {δ : ℝ} (hd : 0 < δ) {k i : N} (hi : i ≠ k) (c : N → ℝ) (a : S.Profile) :
    (1 - δ) * S.payoff a i + δ * S.compensate δ k c a i = c i := by
  rw [compensate, ite_eq_right hi, mul_div_cancel₀ _ hd.ne', add_sub_cancel]

/-- Every possible sequence of at most `n` updates stays feasible, keeps
the target at its floor and leaves the other coordinates above theirs. -/
@[expose] def BlockReady (δ : ℝ) (b : N → ℝ) (k : N) : ℕ → (N → ℝ) → Prop
  | 0, c => c ∈ S.feasiblePayoffs ∧ b ≤ c ∧ c k = b k
  | n + 1, c => (c ∈ S.feasiblePayoffs ∧ b ≤ c ∧ c k = b k) ∧
      ∀ a, BlockReady δ b k n (S.compensate δ k c a)

variable {S}

private theorem BlockReady.bounds {δ : ℝ} {b : N → ℝ} {k : N} {n : ℕ} {c : N → ℝ}
    (h : S.BlockReady δ b k n c) : c ∈ S.feasiblePayoffs ∧ b ≤ c ∧ c k = b k := by
  cases n with
  | zero => exact h
  | succ => exact h.1

/-- A fixed number of compensation steps preserves feasibility for all
sufficiently high discounts. The neighborhood is uniform over realizations. -/
theorem eventually_blockReady [Finite N] [Finite S.Profile] {k : N} {b r : N → ℝ}
    (hr : r ∈ interior S.feasiblePayoffs) (hk : r k = b k)
    (hlt : ∀ i, i ≠ k → b i < r i) (n : ℕ) :
    ∀ᶠ δ in 𝓝 (1 : ℝ), S.BlockReady δ b k n r := by
  suffices aux : ∀ c : ℝ → N → ℝ, ContinuousAt c 1 → c 1 = r → (∀ δ, c δ k = b k) →
      ∀ᶠ δ in 𝓝 (1 : ℝ), S.BlockReady δ b k n (c δ) from
    aux (fun _ => r) continuousAt_const rfl (fun _ => hk)
  induction n with
  | zero =>
    intro c hc he hck
    have hl : ∀ᶠ δ in 𝓝 (1 : ℝ), ∀ i, b i ≤ c δ i := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : i = k
      · subst i
        exact Eventually.of_forall fun δ => (hck δ).ge
      have hh := (continuous_apply i).continuousAt.comp hc
      exact (hh.eventually (lt_mem_nhds (by simpa [he] using hlt i hi))).mono fun _ h => h.le
    filter_upwards [hl, hc.eventually (mem_interior_iff_mem_nhds.mp (he.symm ▸ hr))]
      with δ h₁ h₂
    exact ⟨h₂, h₁, hck δ⟩
  | succ n ih =>
    intro c hc he hck
    have ha : ∀ᶠ δ in 𝓝 (1 : ℝ), ∀ a, S.BlockReady δ b k n (S.compensate δ k (c δ) a) := by
      refine eventually_all.mpr fun a => ih (fun δ => S.compensate δ k (c δ) a) ?_ ?_ ?_
      · apply continuousAt_pi.mpr
        intro i
        simp only [compensate]
        have hci : ContinuousAt (fun δ => c δ i) 1 := (continuous_apply i).continuousAt.comp hc
        split <;> fun_prop (disch := norm_num)
      · funext i
        simp [compensate, he]
      · intro δ
        simp [compensate, hck]
    filter_upwards [ih c hc he hck, ha] with δ h h'
    exact ⟨h.bounds, h'⟩

end StrategicGame

namespace RepeatedGame

open StrategicGame

variable [Fintype N] [DecidableEq N] (G : RepeatedGame N)

/-- The target's payoff from `n` remaining periods of mixed minmax and
a terminal reward at the floor `b`. -/
@[expose] noncomputable def blockPayoff (b : N → ℝ) (n : ℕ) (i : N) : ℝ :=
  (1 - G.discount ^ n) * G.stage.mixedMinmax i + G.discount ^ n * b i

private theorem blockPayoff_succ (b : N → ℝ) (n : ℕ) (i : N) :
    G.blockPayoff b (n + 1) i = (1 - G.discount) * G.stage.mixedMinmax i +
      G.discount * G.blockPayoff b n i := by
  simp only [blockPayoff, pow_succ]
  ring

/-- Restarting a weakly longer block weakly reduces the target's payoff. -/
theorem blockPayoff_antitone {b : N → ℝ} {i : N} (h : G.stage.mixedMinmax i ≤ b i) :
    Antitone fun n => G.blockPayoff b n i := by
  intro n L hn
  have hp := pow_le_pow_of_le_one G.discount_nonneg G.discount_lt_one.le hn
  simp only [blockPayoff]
  linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h)]

private inductive Phase (G : RepeatedGame N) (b d : N → ℝ) (L : ℕ) where
  | path (y : ℕ → G.stage.Profile) (safe : ∀ t i, d i ≤ G.tailPayoff y t i)
  | block (k : N) (n : ℕ) (c : N → ℝ) (len : n ≤ L) (ready : G.stage.BlockReady G.discount b k n c)

variable {G} {b d : N → ℝ} {L : ℕ}

private noncomputable def Phase.value : Phase G b d L → N → ℝ
  | .path y _, i => G.pathPayoff G.discount y i
  | .block k n c _ _, i => if i = k then G.blockPayoff b n i else c i

private theorem phase_bounded [Finite G.stage.Profile] (i : N) :
    ∃ B : ℝ, ∀ w : Phase G b d L, |w.value i| ≤ B := by
  obtain ⟨M, hM⟩ := G.boundedPayoff_of_finite i
  let B := max M |G.stage.mixedMinmax i|
  have hm : M ≤ B := le_max_left _ _
  refine ⟨B, ?_⟩
  rintro (⟨y, _⟩ | ⟨k, n, c, _, h⟩)
  · exact (abs_discountedAverage_le G.discount_nonneg G.discount_lt_one
      (fun t => hM (y t))).trans hm
  · rw [Phase.value]
    split
    · subst k
      have h₀ := pow_nonneg G.discount_nonneg n
      have h₁ := sub_nonneg.mpr (pow_le_one₀ G.discount_nonneg G.discount_lt_one.le (n := n))
      unfold blockPayoff
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg h₁]
      have hb : |b i| ≤ M := h.bounds.2.2 ▸ abs_le_of_mem_feasiblePayoffs hM h.bounds.1
      exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_right M _) h₁)
        (mul_le_mul_of_nonneg_left (hb.trans hm) h₀)).trans_eq
          (by unfold B; ring)
    · exact (abs_le_of_mem_feasiblePayoffs hM h.bounds.1).trans hm

private theorem support_eq {X : Type*} {x y : X}
    (h : x ∈ (StdSimplex.single (R := ℝ) y).weights.support) : x = y := by simpa using h

private theorem path_enforces (p : N → Phase G b d L) (y : ℕ → G.stage.Profile)
    (hy : ∀ t i, d i ≤ G.tailPayoff y t i)
    (hs : ∀ i a, (1 - G.discount) * G.stage.payoff a i + G.discount * (p i).value i ≤ d i)
    [Finite G.stage.Profile] :
    ∃ (α : G.stage.mixedExtension.Profile) (step : G.stage.Profile → Phase G b d L),
      G.Enforces α (fun a => (step a).value) (G.pathPayoff G.discount y) := by
  let α : G.stage.mixedExtension.Profile := fun i => .single (y 0 i)
  have hy' (t : ℕ) (i : N) : d i ≤ G.tailPayoff (fun n => y (n + 1)) t i := by
    simpa only [tailPayoff, Nat.add_right_comm] using hy (t + 1) i
  let w : Phase G b d L := .path (fun n => y (n + 1)) hy'
  refine ⟨α, _, G.enforces_restart α Phase.value (fun _ => w) p _ ?_ ?_⟩
  · intro i x hx
    have he : x = y 0 i := support_eq hx
    subst x
    obtain ⟨M, hM⟩ := G.boundedPayoff_of_finite i
    unfold pureReturn α
    rw [independentProduct_single (y 0), iConvexComb_single]
    simp only [deviate_eq_self, w, Phase.value]
    exact (discountedAverage_eq G.discount_nonneg G.discount_lt_one
      (r := fun t => G.stage.payoff (y t) i) (fun t => hM _)).symm
  · intro i x _
    rw [← iConvexComb_independentProduct_deviate]
    unfold α
    rw [independentProduct_single (y 0), iConvexComb_single]
    exact (hs i _).trans (by simpa using hy 0 i)

private theorem block_enforces (p : N → Phase G b d L)
    (hp : ∀ i, (p i).value i = G.blockPayoff b L i)
    (hs : ∀ i a, (1 - G.discount) * G.stage.payoff a i + G.discount * (p i).value i ≤ d i)
    (hd : d ≤ b) (hm : ∀ i, G.stage.mixedMinmax i ≤ b i) (hδ : 0 < G.discount)
    (k : N) (α : G.stage.mixedExtension.Profile) (hα : G.stage.IsMixedMinmax k α)
    (n : ℕ) (c : N → ℝ) (hn : n + 1 ≤ L) (hc : G.stage.BlockReady G.discount b k (n + 1) c) :
    ∃ step : G.stage.Profile → Phase G b d L,
      G.Enforces α (fun a => (step a).value) (.block k (n + 1) c hn hc : Phase G b d L).value := by
  let next (a : G.stage.Profile) : Phase G b d L :=
    .block k n (G.stage.compensate G.discount k c a) (Nat.le_of_succ_le hn) (hc.2 a)
  refine ⟨_, G.enforces_restart α Phase.value next p _ ?_ ?_⟩
  · intro i x hx
    by_cases hi : i = k
    · subst i
      obtain ⟨y, hy⟩ := hα.pure
      rw [hy] at hx
      obtain rfl := support_eq hx
      rw [G.pureReturn_eq_of_const _ _ _ _ (c := G.blockPayoff b n k)
        (fun a _ => by simp [next, Phase.value]), ← hy, deviate_eq_self, hα.payoff_eq]
      rw [Phase.value, ite_eq_left rfl, blockPayoff_succ]
    · rw [Phase.value, ite_eq_right hi]
      refine (iConvexComb_congr (g := fun _ => c i) ?_).trans (iConvexComb_const _ _)
      intro a _
      simp only [next, Phase.value, ite_eq_right hi]
      exact G.stage.compensate_eq hδ hi c _
  · intro i x _
    rw [Phase.value]
    split
    · subst i
      rw [hp, blockPayoff_succ]
      exact add_le_add (mul_le_mul_of_nonneg_left (hα.best x) (sub_nonneg.mpr G.discount_lt_one.le))
        (mul_le_mul_of_nonneg_left (G.blockPayoff_antitone (hm k) (Nat.le_of_succ_le hn))
          G.discount_nonneg)
    · rw [← iConvexComb_independentProduct_deviate, ← iConvexComb_const_mul,
        ← iConvexComb_add_const]
      refine le_trans (iConvexComb_mono (g := fun _ => d i) (fun _ _ => hs i _)) ?_
      rw [iConvexComb_const]
      exact (hd i).trans (hc.bounds.2.1 i)

/-- A fixed-length mixed punishment scheme supports all targets above the
floor. Each target player can also be started in their own punishment.
The terminal paths must realize their promises and keep all tails above
the one-period deviation bounds `d`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 3.8.1. -/
theorem behavioralGeneration_of_blocks [∀ i, Finite (G.stage.strategy i)]
    [∀ i, Nonempty (G.stage.strategy i)] (hδ : 0 < G.discount)
    (hb : ∀ i, G.stage.mixedMinmax i ≤ b i) (hd : d ≤ b)
    (hr : ∀ k, ∃ r, G.stage.BlockReady G.discount b k L r)
    (hs : ∀ i a, (1 - G.discount) * G.stage.payoff a i + G.discount * G.blockPayoff b L i ≤ d i)
    (hy : ∀ v ∈ G.stage.feasiblePayoffs, b ≤ v →
      ∃ y, G.pathPayoff G.discount y = v ∧ ∀ t i, d i ≤ G.tailPayoff y t i) :
    (∀ i, ∃ z ∈ G.behavioralSPEPayoffs, z i = G.blockPayoff b L i) ∧
      ∀ v ∈ G.stage.feasiblePayoffs, b ≤ v → v ∈ G.behavioralSPEPayoffs := by
  choose r hready using hr
  let p (k : N) : Phase G b d L := .block k L (r k) le_rfl (hready k)
  have hp (k) : (p k).value k = G.blockPayoff b L k := by simp [p, Phase.value]
  have hsafe (i a) : (1 - G.discount) * G.stage.payoff a i + G.discount * (p i).value i ≤ d i := by
    rw [hp]
    exact hs i a
  have gen : ∀ w : Phase G b d L, w.value ∈ G.behavioralSPEPayoffs := by
    apply G.behavioralGeneration Phase.value phase_bounded
    rintro (⟨y, h⟩ | ⟨k, n, c, hn, hc⟩)
    · exact path_enforces p y h hsafe
    cases n with
    | zero =>
      obtain ⟨y, he, ht⟩ := hy c hc.bounds.1 hc.bounds.2.1
      have hv : (Phase.block k 0 c hn hc : Phase G b d L).value = G.pathPayoff G.discount y := by
        rw [he]
        funext i
        by_cases hi : i = k
        · subst i
          simp [Phase.value, blockPayoff, hc.bounds.2.2]
        · simp [Phase.value, hi]
      rw [hv]
      exact path_enforces p y ht hsafe
    | succ n =>
      obtain ⟨α, ha⟩ := G.stage.exists_isMixedMinmax k
      exact ⟨α, block_enforces p hp hsafe hd hb hδ k α ha n c hn hc⟩
  refine ⟨fun i => ⟨_, gen (p i), hp i⟩, ?_⟩
  intro v hv hle
  obtain ⟨y, rfl, ht⟩ := hy v hv hle
  exact gen (.path y ht)

end RepeatedGame

end

end GameTheoryLib

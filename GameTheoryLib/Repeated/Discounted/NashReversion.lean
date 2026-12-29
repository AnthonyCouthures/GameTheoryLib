module

public import GameTheoryLib.Repeated.Discounted.OneShot
public import Mathlib.Order.Bounds.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Nash reversion

Play a target profile until the first departure by anyone. Then play a fixed
stage Nash equilibrium forever. This common history test includes one's own
departures, as in Friedman's §VI, equations (6)–(7). The punishment is credible
in every subgame, including after simultaneous departures.
-/

namespace GameTheoryLib.RepeatedGame

public section

open MathlibExtras

variable {N : Type*} (G : RepeatedGame N) (a p : G.stage.Profile) {t : ℕ} {δ : ℝ}

open Classical in
/-- Revert permanently to `p` if any observed profile differed from `a`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 2.6.1. -/
@[expose] noncomputable def nashReversion : G.Profile :=
  fun i _ h => if ∀ k, h k = a then a i else p i

open Classical in
/-- All players agree on whether to revert. -/
theorem action_nashReversion (h : G.History t) :
    G.action (G.nashReversion a p) h = if ∀ k, h k = a then a else p := by
  split <;> rename_i hh <;> funext i <;> simp [action, nashReversion, hh]

private theorem clean_snoc (h : G.History t) (b : G.stage.Profile) :
    (∀ k, (Fin.snoc h b : G.History (t + 1)) k = a) ↔ (∀ k, h k = a) ∧ b = a := by
  constructor
  · intro hc
    exact ⟨fun k => by simpa using hc k.castSucc, by simpa using hc (Fin.last t)⟩
  · rintro ⟨hc, rfl⟩ k
    cases k using Fin.lastCases with
    | last => simp
    | cast j => simp [hc]

open Classical in
/-- Without further deviations, every continuation stays in its current state. -/
theorem outcome_continuation_nashReversion (h : G.History t) (n : ℕ) :
    G.outcome (G.continuation (G.nashReversion a p) h) n =
      if ∀ k, h k = a then a else p := by
  have first {m : ℕ} (k : G.History m) :
      G.outcome (G.continuation (G.nashReversion a p) k) 0 =
        if ∀ j, k j = a then a else p := by
    rw [outcome_zero, action_continuation, Fin.append_elim0]
    exact G.action_nashReversion a p k
  induction n generalizing t with
  | zero => exact first h
  | succ n ih =>
    rw [outcome_succ, ← continuation_snoc, ih, first]
    by_cases hc : ∀ k, h k = a <;> simp [G.clean_snoc, hc]

/-- Nash reversion sustains the target along the entire path from the empty history. -/
theorem outcome_nashReversion (n : ℕ) : G.outcome (G.nashReversion a p) n = a := by
  simpa using G.outcome_continuation_nashReversion a p Fin.elim0 n

open Classical in
/-- Each continuation gives the stage payoff of its prescribed profile. -/
theorem payoffAt_continuation_nashReversion (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (h : G.History t) (i : N) :
    G.payoffAt δ (G.continuation (G.nashReversion a p) h) i =
      G.stage.payoff (if ∀ k, h k = a then a else p) i := by
  unfold payoffAt pathPayoff
  simp_rw [G.outcome_continuation_nashReversion]
  exact discountedAverage_const h₀ h₁ _

variable [DecidableEq N] {a p : G.stage.Profile} {i : N}

/-- Only a genuine change of action triggers punishment. This version requires
no ordering of the target and punishment payoffs. -/
theorem isOptimalAt_nashReversion_iff_of_ne (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hb : G.BoundedPayoff i) (hp : G.stage.IsNashEquilibrium p) :
    G.IsOptimalAt δ (G.nashReversion a p) i ↔
      ∀ x : G.stage.strategy i, x ≠ a i →
        (1 - δ) * G.stage.payoff (StrategicGame.deviate a i x) i +
          δ * G.stage.payoff p i ≤ G.stage.payoff a i := by
  rw [G.isOptimalAt_iff_noOneShotGain h₀ h₁ hb]
  constructor
  · intro h x hx
    have hdev := h 0 Fin.elim0 x
    dsimp only at hdev
    rw [G.action_nashReversion, G.payoffAt_continuation_nashReversion a p h₀ h₁,
      G.payoffAt_continuation_nashReversion a p h₀ h₁] at hdev
    have he : ∀ k : Fin 0, Fin.elim0 k = a := fun k => k.elim0
    have bad := mt (G.clean_snoc a Fin.elim0 (StrategicGame.deviate a i x)).mp
      (fun hh => hx (Function.update_eq_self_iff.mp hh.2))
    rw [ite_eq_left he, ite_eq_right bad] at hdev
    exact hdev
  · intro h n k x
    dsimp only
    rw [G.action_nashReversion, G.payoffAt_continuation_nashReversion a p h₀ h₁,
      G.payoffAt_continuation_nashReversion a p h₀ h₁]
    by_cases hc : ∀ j, k j = a
    · by_cases hx : x = a i
      · subst x
        simp [G.clean_snoc, hc]
        linarith
      · simpa [G.clean_snoc, hc, StrategicGame.deviate, hx] using h x hx
    · simp [G.clean_snoc, hc]
      linarith only [mul_le_mul_of_nonneg_left (hp i x) (sub_nonneg.mpr h₁.le)]

/-- Under weak dominance, the same test can include the prescribed action. -/
theorem isOptimalAt_nashReversion_iff (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hb : G.BoundedPayoff i) (hp : G.stage.IsNashEquilibrium p)
    (ha : G.stage.payoff p i ≤ G.stage.payoff a i) :
    G.IsOptimalAt δ (G.nashReversion a p) i ↔
      ∀ x : G.stage.strategy i, (1 - δ) * G.stage.payoff (StrategicGame.deviate a i x) i +
        δ * G.stage.payoff p i ≤ G.stage.payoff a i := by
  rw [G.isOptimalAt_nashReversion_iff_of_ne h₀ h₁ hb hp]
  refine ⟨fun h x => ?_, fun h x _ => h x⟩
  by_cases hx : x = a i
  · subst x
    rw [StrategicGame.deviate_eq_self]
    linarith only [mul_le_mul_of_nonneg_left ha h₀]
  exact h x hx

/-- Friedman's fixed-discount test for Nash reversion. No best reply needs to exist.

Reference: Friedman, *A Non-cooperative Equilibrium for Supergames* (1971), §§IV, VI. -/
theorem isSubgamePerfect_nashReversion_iff (hb : ∀ j, G.BoundedPayoff j)
    (hp : G.stage.IsNashEquilibrium p) (ha : ∀ j, G.stage.payoff p j ≤ G.stage.payoff a j) :
    G.IsSubgamePerfect (G.nashReversion a p) ↔
      ∀ j (x : G.stage.strategy j),
        (1 - G.discount) * G.stage.payoff (StrategicGame.deviate a j x) j +
          G.discount * G.stage.payoff p j ≤ G.stage.payoff a j := by
  rw [G.isSubgamePerfect_iff_forall_isOptimalAt]
  exact forall_congr' fun j =>
    G.isOptimalAt_nashReversion_iff G.discount_nonneg G.discount_lt_one (hb j) hp (ha j)

/-- The set of payoffs from changing one's action against the target opponents. -/
@[expose] def deviationPayoffs (a : G.stage.Profile) (i : N) : Set ℝ :=
  Set.range fun x => G.stage.payoff (StrategicGame.deviate a i x) i

/-- The prescribed action itself gives a lower bound on the best deviation payoff. -/
theorem payoff_le_deviation {d : ℝ} (hd : IsLUB (G.deviationPayoffs a i) d) :
    G.stage.payoff a i ≤ d :=
  hd.1 ⟨a i, by simp⟩

/-- The sharp threshold for a single player, allowing an unattained supremum.

Reference: Friedman, *A Non-cooperative Equilibrium for Supergames* (1971), §IV. -/
theorem isOptimalAt_nashReversion_iff_threshold (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hb : G.BoundedPayoff i) (hp : G.stage.IsNashEquilibrium p)
    (ha : G.stage.payoff p i < G.stage.payoff a i)
    {d : ℝ} (hd : IsLUB (G.deviationPayoffs a i) d) :
    G.IsOptimalAt δ (G.nashReversion a p) i ↔
      (d - G.stage.payoff a i) / (d - G.stage.payoff p i) ≤ δ := by
  rw [G.isOptimalAt_nashReversion_iff h₀ h₁ hb hp ha.le,
    div_le_iff₀ (sub_pos.mpr (ha.trans_le (G.payoff_le_deviation hd)))]
  have hmul := hd.mul_left (sub_nonneg.mpr h₁.le)
  constructor
  · intro h
    have hu : (1 - δ) * d ≤ G.stage.payoff a i - δ * G.stage.payoff p i := by
      apply hmul.2
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact le_sub_iff_add_le.mpr (h x)
    linarith only [hu]
  · intro h x
    have hu : (1 - δ) * G.stage.payoff (StrategicGame.deviate a i x) i ≤ (1 - δ) * d :=
      hmul.1 ⟨_, ⟨x, rfl⟩, rfl⟩
    linarith only [h, hu]

/-- With individual discount factors each player faces their own threshold.

Reference: Friedman, *A Non-cooperative Equilibrium for Supergames* (1971), §IV. -/
theorem nashReversion_iff_thresholds {β d : N → ℝ} (h₀ : ∀ j, 0 ≤ β j) (h₁ : ∀ j, β j < 1)
    (hb : ∀ j, G.BoundedPayoff j) (hp : G.stage.IsNashEquilibrium p)
    (ha : ∀ j, G.stage.payoff p j < G.stage.payoff a j)
    (hd : ∀ j, IsLUB (G.deviationPayoffs a j) (d j)) :
    (∀ j, G.IsOptimalAt (β j) (G.nashReversion a p) j) ↔
      ∀ j, (d j - G.stage.payoff a j) / (d j - G.stage.payoff p j) ≤ β j :=
  forall_congr' fun j =>
    G.isOptimalAt_nashReversion_iff_threshold (h₀ j) (h₁ j) (hb j) hp (ha j) (hd j)

/-- With a common discount, all players' sharp inequalities characterize SPE.

Reference: Friedman, *A Non-cooperative Equilibrium for Supergames* (1971), §§IV, VI. -/
theorem isSubgamePerfect_nashReversion_iff_threshold {d : N → ℝ}
    (hb : ∀ j, G.BoundedPayoff j) (hp : G.stage.IsNashEquilibrium p)
    (ha : ∀ j, G.stage.payoff p j < G.stage.payoff a j)
    (hd : ∀ j, IsLUB (G.deviationPayoffs a j) (d j)) :
    G.IsSubgamePerfect (G.nashReversion a p) ↔
      ∀ j, (d j - G.stage.payoff a j) / (d j - G.stage.payoff p j) ≤ G.discount := by
  rw [G.isSubgamePerfect_iff_forall_isOptimalAt]
  exact G.nashReversion_iff_thresholds (fun _ => G.discount_nonneg)
    (fun _ => G.discount_lt_one) hb hp ha hd

/-- Friedman's theorem for a constant pure target strictly improving on a stage
Nash equilibrium. One cutoff works for every more patient common discount,
even for infinite action spaces without maximizers.

Reference: Friedman, *A Non-cooperative Equilibrium for Supergames* (1971), §§IV, VI. -/
theorem friedman [Finite N] (S : StrategicGame N ℝ) {a p : S.Profile}
    (hb : ∀ j, ∃ M : ℝ, ∀ b, |S.payoff b j| ≤ M) (hp : S.IsNashEquilibrium p)
    (ha : ∀ j, S.payoff p j < S.payoff a j) :
    ∃ δ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1), δ₀ ≤ δ →
      let H : RepeatedGame N := ⟨S, δ, h₀, h₁⟩
      H.IsSubgamePerfect (H.nashReversion a p) := by
  let := Fintype.ofFinite N
  choose M hM using hb
  let cutoff (j : N) := (M j - S.payoff a j) / (M j - S.payoff p j)
  have hpos (j : N) : 0 < M j - S.payoff p j :=
    sub_pos.mpr ((ha j).trans_le ((le_abs_self _).trans (hM j a)))
  have hlt (j : N) : cutoff j < 1 := by
    unfold cutoff
    rw [div_lt_one (hpos j)]
    exact sub_lt_sub_left (ha j) _
  let C := insert (0 : ℝ) (Finset.univ.image cutoff)
  obtain ⟨δ₀, hmem, hmax⟩ := C.exists_max_image id (by exact ⟨0, Finset.mem_insert_self ..⟩)
  have hzero : 0 ≤ δ₀ := hmax 0 (Finset.mem_insert_self ..)
  have hone : δ₀ < 1 := by
    rcases Finset.mem_insert.mp hmem with he | hm
    · rw [he]
      exact zero_lt_one
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
    exact hlt j
  refine ⟨δ₀, ⟨hzero, hone⟩, fun δ h₀ h₁ hδ => ?_⟩
  let H : RepeatedGame N := ⟨S, δ, h₀, h₁⟩
  apply (H.isSubgamePerfect_nashReversion_iff (fun j => ⟨M j, hM j⟩) hp
    (fun j => (ha j).le)).mpr
  intro j x
  have hj : cutoff j ≤ δ₀ :=
    hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem cutoff (Finset.mem_univ j)))
  have hc := (div_le_iff₀ (hpos j)).mp (hj.trans hδ)
  have hu := (le_abs_self _).trans (hM j (StrategicGame.deviate a j x))
  change (1 - δ) * S.payoff (StrategicGame.deviate a j x) j + δ * S.payoff p j ≤ S.payoff a j
  linarith only [hc, mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr h₁.le)]

end

end GameTheoryLib.RepeatedGame

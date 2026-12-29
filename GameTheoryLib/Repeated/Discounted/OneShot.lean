module

public import GameTheoryLib.Repeated.Discounted.Defs

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# One-shot deviations under perfect monitoring

Following an arbitrary deviation generates a deterministic path. At each
visited history charge the current reward and use the prescribed continuation
as a bound on future rewards. Discounting makes the terminal bound vanish.
-/

namespace GameTheoryLib

public section

open MathlibExtras Filter

variable {N : Type*}

/-- In a finite game each player's payoff is bounded over all pure profiles. -/
theorem StrategicGame.boundedPayoff_of_finite (S : StrategicGame N ℝ) [Finite S.Profile]
    (i : N) : S.BoundedPayoff i := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun a => |S.payoff a i|).bddAbove
  exact ⟨C, fun a => hC ⟨a, rfl⟩⟩

namespace RepeatedGame

variable (G : RepeatedGame N) {t : ℕ} {δ M : ℝ}

/-- Finite stage games automatically have bounded payoffs, separately for each player. -/
theorem boundedPayoff_of_finite [Finite G.stage.Profile] (i : N) : G.BoundedPayoff i :=
  G.stage.boundedPayoff_of_finite i

private theorem action_cast (σ : G.Profile) {n m : ℕ} (e : n = m) (h : G.History m) :
    G.action σ (h ∘ Fin.cast e) = G.action σ h := by
  subst m
  rfl

@[simp]
theorem continuation_empty (σ : G.Profile) : G.continuation σ Fin.elim0 = σ := by
  funext i n h
  change G.action σ (Fin.append Fin.elim0 h) i = G.action σ h i
  rw [Fin.elim0_append, G.action_cast]

@[simp]
theorem action_continuation (σ : G.Profile) (h : G.History t) {n : ℕ} (k : G.History n) :
    G.action (G.continuation σ h) k = G.action σ (Fin.append h k) := rfl

/-- Extending history by one profile is equivalent to taking one further continuation. -/
theorem continuation_snoc (σ : G.Profile) (h : G.History t) (a : G.stage.Profile) :
    G.continuation σ (Fin.snoc h a) = G.after (G.continuation σ h) a := by
  funext i n k
  change G.action σ (Fin.append (Fin.snoc h a) k) i = G.action σ (Fin.append h (Fin.cons a k)) i
  rw [Fin.append_left_snoc, G.action_cast]

@[simp]
theorem playHistory_zero (σ : G.Profile) : G.playHistory σ 0 = Fin.elim0 := rfl

/-- Play adds the actual next profile to the observed history. -/
theorem playHistory_succ (σ : G.Profile) (n : ℕ) :
    G.playHistory σ (n + 1) = Fin.snoc (G.playHistory σ n) (G.outcome σ n) := rfl

@[simp]
theorem outcome_zero (σ : G.Profile) : G.outcome σ 0 = G.action σ Fin.elim0 := rfl

/-- The path after the first move is the path of the resulting continuation. -/
theorem outcome_succ (σ : G.Profile) (n : ℕ) :
    G.outcome σ (n + 1) = G.outcome (G.after σ (G.outcome σ 0)) n := by
  have hist (k : ℕ) : G.playHistory σ (k + 1) =
      Fin.cons (G.outcome σ 0) (G.playHistory (G.after σ (G.outcome σ 0)) k) := by
    induction k with
    | zero =>
      rw [G.playHistory_succ, G.playHistory_zero, G.playHistory_zero, Fin.snoc_eq_append,
        Fin.elim0_append]
      rfl
    | succ k ih =>
      rw [G.playHistory_succ σ (k + 1), G.playHistory_succ (G.after σ (G.outcome σ 0)),
        Fin.cons_snoc_eq_snoc_cons, outcome, ih]
      rfl
  unfold outcome
  rw [hist]
  rfl

/-- A common prefix makes all possible tails uniformly negligible.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.2. -/
theorem continuousAtInfinity (h₀ : 0 ≤ δ) (h₁ : δ < 1) {i : N} (hb : G.BoundedPayoff i)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ x y : ℕ → G.stage.Profile, (∀ n < T, x n = y n) →
      |G.pathPayoff δ x i - G.pathPayoff δ y i| < ε := by
  obtain ⟨B, hB⟩ := hb
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).mul_const (2 * B)
  rw [zero_mul] at hlim
  obtain ⟨T, hT⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨T, fun x y h => lt_of_le_of_lt ?_ hT⟩
  exact abs_discountedAverage_sub_le h₀ h₁ (fun n => hB (x n)) (fun n => hB (y n))
    fun n hn => by rw [h n hn]

/-- Every continuation payoff lies within the same bound as the stage payoff. -/
theorem abs_payoffAt_le (h₀ : 0 ≤ δ) (h₁ : δ < 1) {i : N}
    (hM : ∀ a, |G.stage.payoff a i| ≤ M) (σ : G.Profile) : |G.payoffAt δ σ i| ≤ M :=
  abs_discountedAverage_le h₀ h₁ fun n => hM (G.outcome σ n)

/-- Bellman recursion at the start of any pure profile.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.2. -/
theorem payoffAt_eq (h₀ : 0 ≤ δ) (h₁ : δ < 1) {i : N} (hb : G.BoundedPayoff i)
    (σ : G.Profile) :
    G.payoffAt δ σ i = (1 - δ) * G.stage.payoff (G.outcome σ 0) i +
      δ * G.payoffAt δ (G.after σ (G.outcome σ 0)) i := by
  obtain ⟨B, hB⟩ := hb
  unfold payoffAt pathPayoff
  rw [discountedAverage_eq h₀ h₁ (fun n => hB (G.outcome σ n))]
  simp only [G.outcome_succ]

variable [DecidableEq N]

/-- At every history compare the continuation payoff to changing only the
current action and obeying the prescribed strategies thereafter. -/
@[expose] def NoOneShotGain (δ : ℝ) (σ : G.Profile) (i : N) : Prop :=
  ∀ (t : ℕ) (h : G.History t) (x : G.stage.strategy i),
    let a := StrategicGame.deviate (G.action σ h) i x
    (1 - δ) * G.stage.payoff a i + δ * G.payoffAt δ (G.continuation σ (Fin.snoc h a)) i ≤
      G.payoffAt δ (G.continuation σ h) i

/-- Replacing one plan changes only that player's current action. -/
theorem action_update (σ : G.Profile) (i : N) (τ : G.Strategy i) (h : G.History t) :
    G.action (Function.update σ i τ) h =
      StrategicGame.deviate (G.action σ h) i (τ t h) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [action]
  · simp [action, StrategicGame.deviate, hj]

/-- The one-shot deviation principle for one player at their own discount factor.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 2.2.1. -/
theorem isOptimalAt_iff_noOneShotGain (h₀ : 0 ≤ δ) (h₁ : δ < 1) {i : N}
    (hb : G.BoundedPayoff i) (σ : G.Profile) :
    G.IsOptimalAt δ σ i ↔ G.NoOneShotGain δ σ i := by
  constructor
  · intro h t k x
    let τ : G.Strategy i := fun n u => if n = 0 then x else G.continuation σ k i n u
    let ρ := Function.update (G.continuation σ k) i τ
    have ha : G.outcome ρ 0 = StrategicGame.deviate (G.action σ k) i x := by
      rw [outcome_zero, G.action_update, G.action_continuation, Fin.append_elim0, G.action_cast]
      rfl
    have htail (a : G.stage.Profile) : G.after ρ a = G.continuation σ (Fin.snoc k a) := by
      rw [G.continuation_snoc]
      funext j n u
      by_cases hj : j = i
      · subst j
        simp [after, ρ, τ]
      · simp [after, ρ, hj]
    have hdev : G.payoffAt δ ρ i ≤ _ := h t k τ
    rw [G.payoffAt_eq h₀ h₁ hb ρ, ha, htail] at hdev
    exact hdev
  · intro h t k τ
    obtain ⟨B, hB⟩ := hb
    let ρ := Function.update (G.continuation σ k) i τ
    let hist (n : ℕ) := Fin.append k (G.playHistory ρ n)
    let w (n : ℕ) := G.payoffAt δ (G.continuation σ (hist n)) i
    have hw (n : ℕ) : |w n| ≤ B := G.abs_payoffAt_le h₀ h₁ hB _
    have hstep (n : ℕ) :
        (1 - δ) * G.stage.payoff (G.outcome ρ n) i + δ * w (n + 1) ≤ w n := by
      have ha : G.outcome ρ n =
          StrategicGame.deviate (G.action σ (hist n)) i (τ n (G.playHistory ρ n)) :=
        G.action_update (G.continuation σ k) i τ _
      have hh : hist (n + 1) = Fin.snoc (hist n) (G.outcome ρ n) := by
        unfold hist
        rw [playHistory_succ, Fin.append_snoc]
      unfold w
      rw [hh, ha]
      exact h _ (hist n) _
    have hs := hasSum_discountedAverage h₀ h₁ (fun n => hB (G.outcome ρ n))
    have hw₀ : hist 0 = k := by
      unfold hist
      rw [playHistory_zero, Fin.append_elim0]
      rfl
    have hle := discounted_tsum_le h₀ h₁ hs hw hstep
    unfold w at hle
    rw [hw₀] at hle
    exact hle

/-- Perfect play amounts to optimality in every subgame for each player. -/
theorem isSubgamePerfect_iff_forall_isOptimalAt (σ : G.Profile) :
    G.IsSubgamePerfect σ ↔ ∀ i, G.IsOptimalAt G.discount σ i :=
  ⟨fun h i t k => h t k i, fun h t k i => h i t k⟩

/-- The one-shot deviation principle. It suffices to check a single action
change after each history, including histories that play never reaches.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 2.2.1. -/
theorem isSubgamePerfect_iff_noOneShotGain (hb : ∀ i, G.BoundedPayoff i) (σ : G.Profile) :
    G.IsSubgamePerfect σ ↔ ∀ i, G.NoOneShotGain G.discount σ i := by
  rw [G.isSubgamePerfect_iff_forall_isOptimalAt]
  exact forall_congr' fun i =>
    G.isOptimalAt_iff_noOneShotGain G.discount_nonneg G.discount_lt_one (hb i) σ

end RepeatedGame

end

end GameTheoryLib

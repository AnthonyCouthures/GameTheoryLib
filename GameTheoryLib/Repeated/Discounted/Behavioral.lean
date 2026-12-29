module

public import GameTheoryLib.Repeated.Discounted.OneShot
public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.MathlibExtras.DiscountedTrajectory

import GameTheoryLib.MathlibExtras.DiscountedExpectation
import GameTheoryLib.MathlibExtras.ProductLaw

/-!
# Behavioral strategies under perfect monitoring

Players independently draw actions after each realized public history.
The normalized payoff is an integral over infinite play. A one-period
test against pure actions suffices even for arbitrary behavioral deviations.
-/

namespace GameTheoryLib.RepeatedGame

public section

open MathlibExtras Convexity MeasureTheory

variable {N : Type*} (G : RepeatedGame N) {t : ℕ}

/-- A fresh mixed action conditional on the realized history.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.1.3. -/
abbrev BehavioralStrategy (i : N) :=
  (t : ℕ) → G.History t → MixedStrategy (G.stage.strategy i)

/-- A profile of independently randomized strategies. -/
abbrev BehavioralProfile := ∀ i, G.BehavioralStrategy i

/-- Play from the specified prefix, even if it has probability zero. -/
@[expose] def behavioralContinuation (σ : G.BehavioralProfile) (h : G.History t) :
    G.BehavioralProfile := fun i n k => σ i (t + n) (Fin.append h k)

/-- Play after observing the first action profile. -/
@[expose] def behavioralAfter (σ : G.BehavioralProfile) (a : G.stage.Profile) :
    G.BehavioralProfile := fun i n k => σ i (n + 1) (Fin.cons a k)

/-- Independent stage mixtures at a given history. -/
@[expose] def behavioralAction (σ : G.BehavioralProfile) (h : G.History t) :
    ∀ i, MixedStrategy (G.stage.strategy i) := fun i => σ i t h

private theorem behavioralAction_cast (σ : G.BehavioralProfile) {n m : ℕ} (e : n = m)
    (h : G.History m) : G.behavioralAction σ (h ∘ Fin.cast e) = G.behavioralAction σ h := by
  subst m
  rfl

@[simp]
theorem behavioralContinuation_empty (σ : G.BehavioralProfile) :
    G.behavioralContinuation σ Fin.elim0 = σ := by
  funext i n h
  change G.behavioralAction σ (Fin.append Fin.elim0 h) i = G.behavioralAction σ h i
  rw [Fin.elim0_append, G.behavioralAction_cast]

@[simp]
theorem behavioralAction_continuation (σ : G.BehavioralProfile) (h : G.History t) :
    G.behavioralAction (G.behavioralContinuation σ h) Fin.elim0 = G.behavioralAction σ h := by
  change G.behavioralAction σ (Fin.append h Fin.elim0) = _
  rw [Fin.append_elim0, G.behavioralAction_cast]

/-- Extending a history by one outcome advances the continuation one step. -/
theorem behavioralContinuation_snoc (σ : G.BehavioralProfile) (h : G.History t)
    (a : G.stage.Profile) :
    G.behavioralContinuation σ (Fin.snoc h a) =
      G.behavioralAfter (G.behavioralContinuation σ h) a := by
  funext i n k
  change G.behavioralAction σ (Fin.append (Fin.snoc h a) k) i =
    G.behavioralAction σ (Fin.append h (Fin.cons a k)) i
  rw [Fin.append_left_snoc, G.behavioralAction_cast]

variable [Fintype N] [DecidableEq N]

/-- Conditional distribution of the next realized profile. -/
@[expose] noncomputable def draw (σ : G.BehavioralProfile) (n : ℕ) (h : G.History n) :=
  independentProduct (G.behavioralAction σ h)

variable [Finite G.stage.Profile]

section Law

variable [MeasurableSpace G.stage.Profile] [MeasurableSingletonClass G.stage.Profile]

/-- The probability law of realized play on the infinite product space. -/
@[expose] noncomputable def behavioralLaw (σ : G.BehavioralProfile) :
    Measure (ℕ → G.stage.Profile) :=
  Trajectory.law (G.draw σ)

instance (σ : G.BehavioralProfile) : IsProbabilityMeasure (G.behavioralLaw σ) := by
  unfold behavioralLaw
  infer_instance

end Law

/-- Expected normalized discounted payoff on the finite discrete action alphabet.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.1.3. -/
@[expose] noncomputable def behavioralPayoff (σ : G.BehavioralProfile) (i : N) : ℝ :=
  letI : MeasurableSpace G.stage.Profile := ⊤
  letI : MeasurableSingletonClass G.stage.Profile := ⟨fun _ => trivial⟩
  ∫ x, ∑' n : ℕ, G.discount ^ n * ((1 - G.discount) * G.stage.payoff (x n) i)
    ∂G.behavioralLaw σ

/-- No unilateral behavioral strategy improves the payoff after any history.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.1.3. -/
@[expose] def IsBehavioralSPE (σ : G.BehavioralProfile) : Prop :=
  ∀ t (h : G.History t) i (τ : G.BehavioralStrategy i),
    G.behavioralPayoff (Function.update (G.behavioralContinuation σ h) i τ) i ≤
      G.behavioralPayoff (G.behavioralContinuation σ h) i

/-- The set of behavioral subgame-perfect payoffs. -/
@[expose] def behavioralSPEPayoffs : Set (N → ℝ) :=
  {v | ∃ σ, G.IsBehavioralSPE σ ∧ G.behavioralPayoff σ = v}

/-- A bounded system of history-dependent promises that covers the next
reward and continuation bounds the actual behavioral payoff. -/
theorem behavioralPayoff_le (σ : G.BehavioralProfile) (i : N)
    {V : (t : ℕ) → G.History t → ℝ} {M : ℝ} (hb : ∀ t h, |V t h| ≤ M)
    (hV : ∀ t h, ((G.draw σ t h).iConvexComb fun a =>
      (1 - G.discount) * G.stage.payoff a i + G.discount * V (t + 1) (Fin.snoc h a)) ≤ V t h) :
    G.behavioralPayoff σ i ≤ V 0 Fin.elim0 := by
  let : MeasurableSpace G.stage.Profile := ⊤
  let : MeasurableSingletonClass G.stage.Profile := ⟨fun _ => trivial⟩
  obtain ⟨R, hR⟩ := (Set.finite_range fun a => |(1 - G.discount) * G.stage.payoff a i|).bddAbove
  exact Trajectory.integral_tsum_le (G.draw σ)
    (r := fun _ _ a => (1 - G.discount) * G.stage.payoff a i)
    G.discount_nonneg G.discount_lt_one (fun _ _ a => hR ⟨a, rfl⟩) hb hV

/-- Exact one-step promises calculate the expected payoff. -/
theorem behavioralPayoff_eq_of_rec (σ : G.BehavioralProfile) (i : N)
    {V : (t : ℕ) → G.History t → ℝ} {M : ℝ} (hb : ∀ t h, |V t h| ≤ M)
    (hV : ∀ t h, ((G.draw σ t h).iConvexComb fun a =>
      (1 - G.discount) * G.stage.payoff a i + G.discount * V (t + 1) (Fin.snoc h a)) = V t h) :
    G.behavioralPayoff σ i = V 0 Fin.elim0 := by
  let : MeasurableSpace G.stage.Profile := ⊤
  let : MeasurableSingletonClass G.stage.Profile := ⟨fun _ => trivial⟩
  obtain ⟨R, hR⟩ := (Set.finite_range fun a => |(1 - G.discount) * G.stage.payoff a i|).bddAbove
  exact Trajectory.integral_tsum_eq (G.draw σ)
    (r := fun _ _ a => (1 - G.discount) * G.stage.payoff a i)
    G.discount_nonneg G.discount_lt_one (fun _ _ a => hR ⟨a, rfl⟩) hb hV

private theorem payoff_rec (i : N) {M : ℝ} (hb : ∀ a, |G.stage.payoff a i| ≤ M) :
    ∀ σ, |G.behavioralPayoff σ i| ≤ M ∧ G.behavioralPayoff σ i =
      (G.draw σ 0 Fin.elim0).iConvexComb fun a =>
        (1 - G.discount) * G.stage.payoff a i +
          G.discount * G.behavioralPayoff (G.behavioralAfter σ a) i := by
  obtain ⟨V, hB, hV⟩ := exists_discounted_value (fun σ => G.draw σ 0 Fin.elim0)
    G.behavioralAfter (fun _ a => G.stage.payoff a i) G.discount_nonneg G.discount_lt_one
    (fun _ => hb)
  have he (σ) : G.behavioralPayoff σ i = V σ := by
    refine (G.behavioralPayoff_eq_of_rec σ i
      (V := fun _ h => V (G.behavioralContinuation σ h)) (fun _ _ => hB _) ?_).trans (by simp)
    intro t h
    have H := hV (G.behavioralContinuation σ h)
    simp only [draw, behavioralAction_continuation] at H
    simp only [draw, behavioralContinuation_snoc]
    exact H.symm
  simp_rw [he]
  exact fun σ => ⟨hB σ, hV σ⟩

/-- The same stage bound works at every behavioral profile. -/
theorem abs_behavioralPayoff_le {i : N} {M : ℝ} (hb : ∀ a, |G.stage.payoff a i| ≤ M)
    (σ : G.BehavioralProfile) : |G.behavioralPayoff σ i| ≤ M :=
  (G.payoff_rec i hb σ).1

/-- Split the payoff into today's reward and tomorrow's continuation. -/
theorem behavioralPayoff_eq (σ : G.BehavioralProfile) (i : N) :
    G.behavioralPayoff σ i = (G.draw σ 0 Fin.elim0).iConvexComb fun a =>
      (1 - G.discount) * G.stage.payoff a i +
        G.discount * G.behavioralPayoff (G.behavioralAfter σ a) i := by
  obtain ⟨_, hb⟩ := G.boundedPayoff_of_finite i
  exact (G.payoff_rec i hb σ).2

/-- Return from choosing a pure action today against independent opponents,
given continuation promises conditional on the realized profile. -/
@[expose] noncomputable def pureReturn (α : G.stage.mixedExtension.Profile)
    (γ : G.stage.Profile → N → ℝ) (i : N) (x : G.stage.strategy i) : ℝ :=
  (independentProduct α).iConvexComb fun a =>
    let b := StrategicGame.deviate a i x
    (1 - G.discount) * G.stage.payoff b i + G.discount * γ b i

/-- At every history, even off path, no pure move followed by compliance
can improve on the continuation payoff. -/
@[expose] def NoBehavioralOneShotGain (σ : G.BehavioralProfile) : Prop :=
  ∀ t (h : G.History t) i (x : G.stage.strategy i),
    G.pureReturn (G.behavioralAction σ h)
      (fun a => G.behavioralPayoff (G.behavioralContinuation σ (Fin.snoc h a))) i x ≤
        G.behavioralPayoff (G.behavioralContinuation σ h) i

omit [Finite G.stage.Profile] in
private theorem draw_update (σ : G.BehavioralProfile) (i : N) (τ : G.BehavioralStrategy i)
    (h : G.History t) :
    G.draw (Function.update σ i τ) t h =
      independentProduct (Function.update (G.behavioralAction σ h) i (τ t h)) := by
  unfold draw
  congr 1
  funext j
  by_cases hj : j = i
  · subst j
    simp [behavioralAction]
  · simp [behavioralAction, hj]

/-- Behavioral one-shot deviation principle. The forward direction realizes
a single pure change. The reverse bounds the payoff of a complete contingent
deviation by integrating the continuation inequality after every history.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §§2.2, 2.7. -/
theorem isBehavioralSPE_iff (σ : G.BehavioralProfile) :
    G.IsBehavioralSPE σ ↔ G.NoBehavioralOneShotGain σ := by
  constructor
  · intro hs t h i x
    let ρ := G.behavioralContinuation σ h
    let τ : G.BehavioralStrategy i
      | 0, _ => .single x
      | n + 1, k => ρ i (n + 1) k
    have he (a) : G.behavioralAfter (Function.update ρ i τ) a = G.behavioralAfter ρ a := by
      funext j n k
      by_cases hj : j = i
      · subst j
        simp [behavioralAfter, τ]
      · simp [behavioralAfter, hj]
    have hi := hs t h i τ
    change G.behavioralPayoff (Function.update ρ i τ) i ≤ _ at hi
    rw [behavioralPayoff_eq, draw_update, iConvexComb_independentProduct_update,
      show τ 0 Fin.elim0 = .single x from rfl, iConvexComb_single] at hi
    simp only [he, ρ, behavioralAction_continuation] at hi
    simp only [pureReturn, behavioralContinuation_snoc]
    exact hi
  · intro hs t h i τ
    obtain ⟨M, hM⟩ := G.boundedPayoff_of_finite i
    let V (n : ℕ) (k : G.History n) :=
      G.behavioralPayoff (G.behavioralContinuation σ (Fin.append h k)) i
    have he : V 0 Fin.elim0 = G.behavioralPayoff (G.behavioralContinuation σ h) i := by
      simp [V, Fin.append_elim0]
    refine le_trans (G.behavioralPayoff_le _ i (V := V)
      (fun n k => G.abs_behavioralPayoff_le hM _) ?_) he.le
    intro n k
    rw [draw_update, iConvexComb_independentProduct_update]
    refine le_trans (iConvexComb_mono (g := fun _ => V n k) ?_) (iConvexComb_const _ _).le
    intro x _
    simp only [V, Fin.append_snoc]
    exact hs _ (Fin.append h k) i x

/-- Embed pure strategies as point masses at every history. -/
@[expose] noncomputable def toBehavioral (σ : G.Profile) : G.BehavioralProfile :=
  fun i n h => .single (σ i n h)

omit [Fintype N] [DecidableEq N] [Finite G.stage.Profile] in
@[simp]
theorem behavioralContinuation_toBehavioral (σ : G.Profile) (h : G.History t) :
    G.behavioralContinuation (G.toBehavioral σ) h = G.toBehavioral (G.continuation σ h) := rfl

@[simp]
theorem behavioralPayoff_toBehavioral (σ : G.Profile) :
    G.behavioralPayoff (G.toBehavioral σ) = G.payoffAt G.discount σ := by
  funext i
  obtain ⟨M, hM⟩ := G.boundedPayoff_of_finite i
  refine (G.behavioralPayoff_eq_of_rec _ i
    (V := fun _ h => G.payoffAt G.discount (G.continuation σ h) i)
    (fun _ _ => G.abs_payoffAt_le G.discount_nonneg G.discount_lt_one hM _) ?_).trans (by simp)
  intro n h
  have he : G.draw (G.toBehavioral σ) n h = .single (G.action σ h) :=
    independentProduct_single (G.action σ h)
  rw [he, iConvexComb_single, continuation_snoc]
  simpa [Fin.append_elim0] using
    (G.payoffAt_eq G.discount_nonneg G.discount_lt_one ⟨M, hM⟩ (G.continuation σ h)).symm

/-- At pure profiles, behavioral and pure subgame perfection agree. -/
theorem isBehavioralSPE_toBehavioral_iff (σ : G.Profile) :
    G.IsBehavioralSPE (G.toBehavioral σ) ↔ G.IsSubgamePerfect σ := by
  have he {t} (h : G.History t) :
      independentProduct (G.behavioralAction (G.toBehavioral σ) h) =
        (.single (G.action σ h) : MixedStrategy G.stage.Profile) :=
    independentProduct_single (G.action σ h)
  rw [G.isBehavioralSPE_iff, G.isSubgamePerfect_iff_noOneShotGain G.boundedPayoff_of_finite]
  simp only [NoBehavioralOneShotGain, pureReturn, he, iConvexComb_single,
    behavioralContinuation_toBehavioral, behavioralPayoff_toBehavioral, NoOneShotGain]
  exact ⟨fun h i t k => h t k i, fun h t k i => h i t k⟩

end

end GameTheoryLib.RepeatedGame

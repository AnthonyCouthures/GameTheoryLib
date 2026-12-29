module

public import GameTheoryLib.Repeated.PrivateMonitoring.Automaton

import GameTheoryLib.MathlibExtras.ProductLaw
import Mathlib.Tactic.Ring

/-!
# Belief-free verification by one-shot deviations

Check incentives pointwise at each tuple of local states. A complete private
deviation can remember all of its own actions and signals. Along its path the
other players still follow their local automata. This permits telescoping
the pointwise bounds without a posterior or any full-support assumption.
-/

namespace GameTheoryLib.PrivateGame

public section

open MathlibExtras Convexity

variable {N : Type*} {Z : N → Type*} {W : ℕ → N → Type*} {G : PrivateGame N Z}
  [Fintype N] [DecidableEq N]

omit [Fintype N] in
private theorem action_deviation (σ : G.Profile) (i : N) (τ : G.Strategy i)
    {n : ℕ} (h : Fin n → G.Outcome) :
    ∃ p, G.action (G.tails (Function.update σ i τ) h) =
      Function.update (G.action (G.tails σ h)) i p := by
  refine ⟨_, Function.eq_update_iff.mpr ⟨rfl, fun j hj => ?_⟩⟩
  suffices G.tails (Function.update σ i τ) h j = G.tails σ h j by
    rw [action, action, this]
  induction h using Fin.snocInduction with
  | elim0 => exact Function.update_of_ne hj _ _
  | snoc h o ih =>
    funext m k
    simp only [tails_snoc, after, ih]

variable [Finite G.game.stage.Profile] [Finite (∀ i, Z i)]

/-- A pure move followed by a return to the prescription has exactly the
one-period return computed using the deviating profile's report law. -/
theorem oneShot_payoff (σ : G.Profile) (i : N) (x : G.game.stage.strategy i) :
    ∃ τ : G.Strategy i, G.payoff (Function.update σ i τ) i =
      G.game.pureReturn (G.action σ) (G.promise fun o => G.payoff (G.after σ o)) i x := by
  let τ : G.Strategy i
    | 0, _ => .single x
    | n + 1, h => σ i (n + 1) h
  have ha : G.action (Function.update σ i τ) =
      Function.update (G.action σ) i (.single x) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [action, τ]
    · simp [action, hj]
  have hs (o) : G.after (Function.update σ i τ) o = G.after σ o := by
    funext j n k
    by_cases hj : j = i
    · subst j
      simp [after, τ]
    · simp [after, hj]
  refine ⟨τ, ?_⟩
  rw [payoff_eq, ha, iConvexComb_independentProduct_update, iConvexComb_single]
  simp only [hs]
  rfl

namespace Plan

variable (A : G.Plan W)

/-- A bound on each player's promises, uniform over dates and state tuples. -/
@[expose] def Bounded (V : ∀ t, (∀ i, W t i) → N → ℝ) : Prop :=
  ∀ i, ∃ M : ℝ, ∀ t w, |V t w i| ≤ M

/-- Each action in support delivers the promise. No other action improves it. -/
@[expose] def Enforces (V : ∀ t, (∀ i, W t i) → N → ℝ) : Prop :=
  ∀ t w, G.game.Enforces (A.action t w)
    (G.promise fun o => V (t + 1) (A.step t w o)) (V t w)

/-- True continuation payoffs are bounded uniformly in date and state. -/
theorem bounded_payoff : Bounded A.payoff := by
  intro i
  obtain ⟨M, hb⟩ := G.game.boundedPayoff_of_finite i
  exact ⟨M, fun _ _ => G.abs_payoff_le hb _⟩

/-- Bellman identity for local automata. -/
theorem payoff_eq (t : ℕ) (w : ∀ i, W t i) (i : N) :
    A.payoff t w i = (independentProduct (A.action t w)).iConvexComb fun a =>
      (1 - G.game.discount) * G.game.stage.payoff a i +
        G.game.discount * G.promise (fun o => A.payoff (t + 1) (A.step t w o)) a i := by
  simpa only [payoff, action_profile, after_profile] using G.payoff_eq (A.profile t w) i

variable {A} {V : ∀ t, (∀ i, W t i) → N → ℝ}

/-- Bounded, enforceable promises are exactly the expected discounted path payoffs. -/
theorem Enforces.payoff_eq (he : A.Enforces V) (hb : Bounded V) : A.payoff = V := by
  funext t w i
  unfold Plan.payoff
  obtain ⟨M, hM⟩ := hb i
  obtain ⟨B, hB⟩ := G.game.boundedPayoff_of_finite i
  refine Trajectory.expectedSum_eq _ (W := fun n h => V (t + n) (A.run t w h) i)
    G.game.discount_nonneg G.game.discount_lt_one (R := |1 - G.game.discount| * B)
    (fun _ _ o => ?_) (fun _ _ => hM _ _) ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  · intro n h
    simp only [tails_profile, action_profile, run_snoc]
    exact (G.draw_return _ (fun o => V (t + n + 1) (A.step (t + n) (A.run t w h) o)) i).trans
      ((he _ _).deliver i)

/-- Bounded promises satisfying the pure-action upper bounds control any
private strategy, including one using more memory than the plan. -/
theorem deviation_le (hb : Bounded V) (i : N)
    (hu : ∀ t w x, G.game.pureReturn (A.action t w)
      (G.promise fun o => V (t + 1) (A.step t w o)) i x ≤ V t w i)
    (t : ℕ) (w : ∀ i, W t i) (τ : G.Strategy i) :
    G.payoff (Function.update (A.profile t w) i τ) i ≤ V t w i := by
  obtain ⟨M, hM⟩ := hb i
  obtain ⟨B, hB⟩ := G.game.boundedPayoff_of_finite i
  refine Trajectory.expectedSum_le _ (W := fun n h => V (t + n) (A.run t w h) i)
    G.game.discount_nonneg G.game.discount_lt_one (R := |1 - G.game.discount| * B)
    (fun _ _ o => ?_) (fun _ _ => hM _ _) ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  · intro n h
    obtain ⟨p, hp⟩ := action_deviation (A.profile t w) i τ h
    simp only [hp, tails_profile, action_profile, run_snoc, Nat.add_succ]
    rw [G.draw_return _ (fun o => V (t + n + 1) (A.step (t + n) (A.run t w h) o)) i,
      iConvexComb_independentProduct_update]
    exact (iConvexComb_mono (g := fun _ => V (t + n) (A.run t w h) i)
      (fun x _ => hu _ _ x)).trans_eq (iConvexComb_const _ _)

/-- No gain from one pure move at any tuple of private states is equivalent
to best response against every tuple of opponents' continuation strategies.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §14.1. -/
theorem isBeliefFree_iff (A : G.Plan W) :
    A.IsBeliefFree ↔ ∀ t w i x, G.game.pureReturn (A.action t w)
      (G.promise fun o => A.payoff (t + 1) (A.step t w o)) i x ≤ A.payoff t w i := by
  constructor
  · intro ha t w i x
    obtain ⟨τ, hτ⟩ := oneShot_payoff (A.profile t w) i x
    simp only [action_profile, after_profile] at hτ
    exact hτ.ge.trans (ha t w i τ)
  · intro h t w i τ
    exact deviation_le (A := A) A.bounded_payoff i (fun s u => h s u i) t w τ

/-- At every state tuple, a belief-free plan makes all supported actions
indifferent, and the resulting enforcement condition is sufficient. -/
theorem isBeliefFree_iff_enforces (A : G.Plan W) :
    A.IsBeliefFree ↔ A.Enforces A.payoff := by
  rw [isBeliefFree_iff]
  exact ⟨fun h t w => (G.game.enforces_iff _ _ _).mpr
    ⟨fun i => (A.payoff_eq t w i).symm, h t w⟩, fun h t w => (h t w).pureReturn_le⟩

/-- Verify a belief-free plan directly from bounded enforceable promises. -/
theorem Enforces.isBeliefFree (he : A.Enforces V) (hb : Bounded V) : A.IsBeliefFree := by
  rw [isBeliefFree_iff_enforces, he.payoff_eq hb]
  exact he

end Plan

/-- Repeating a mixed stage Nash equilibrium works at every discount
and for every joint private channel.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §14.1. -/
theorem mem_beliefFreePayoffs_of_nash (G : PrivateGame N Z) [Finite G.game.stage.Profile]
    {α : G.game.stage.mixedExtension.Profile}
    (ha : G.game.stage.mixedExtension.IsNashEquilibrium α) :
    G.game.stage.expectedPayoff α ∈ G.beliefFreePayoffs := by
  let σ : G.Profile := fun i _ _ => α i
  let A := G.ofHistory σ
  let v := G.game.stage.expectedPayoff α
  have hv (i) : (1 - G.game.discount) * v i + G.game.discount * v i = v i := by ring
  have he : A.Enforces (fun _ _ => v) := by
    intro t w
    change G.game.Enforces α (G.promise fun _ => v) v
    rw [RepeatedGame.enforces_iff]
    constructor
    · intro i
      simp only [promise, iConvexComb_const, iConvexComb_add, iConvexComb_const_mul,
        iConvexComb_independentProduct α (fun a => G.game.stage.payoff a i)]
      exact hv i
    · intro i x
      simp only [RepeatedGame.pureReturn, promise, iConvexComb_const, iConvexComb_add,
        iConvexComb_const_mul, StrategicGame.iConvexComb_independentProduct_deviate]
      exact (add_le_add (mul_le_mul_of_nonneg_left (ha i (.single x))
        (sub_nonneg.mpr G.game.discount_lt_one.le)) le_rfl).trans_eq (hv i)
  have hb : Plan.Bounded (W := fun t i => G.History i t) (fun _ _ => v) :=
    fun i => ⟨_, fun _ _ => le_rfl⟩
  refine ⟨σ, he.isBeliefFree hb, ?_⟩
  simpa only [A, Plan.payoff, profile_ofHistory_empty] using
    congrFun (congrFun (he.payoff_eq hb) 0) (fun _ => Fin.elim0)

end

end GameTheoryLib.PrivateGame

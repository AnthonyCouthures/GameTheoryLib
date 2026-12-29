module

public import GameTheoryLib.Information.Experiments.Defs
public import GameTheoryLib.Repeated.Discounted.BehavioralGeneration

import GameTheoryLib.MathlibExtras.DiscountedExpectation

/-!
# Private monitoring and behavioral strategies

A step of play records the realized profile and the entire vector of signals.
Only the player's own coordinate of each enters their continuation strategy.
The stage payoff is ex ante and supplies no additional observation.
-/

namespace GameTheoryLib

@[expose] public section

open MathlibExtras Convexity

universe u v

/-- A repeated game with a joint experiment, allowing correlated private reports.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §12.2. -/
structure PrivateGame (N : Type u) (Z : N → Type*) where
  /-- Stage game and common discount. -/
  game : RepeatedGame.{u, v} N
  /-- Law of the report vector conditional on realized actions. -/
  signal : Experiment game.stage.Profile (∀ i, Z i)

namespace PrivateGame

variable {N : Type*} {Z : N → Type*} (G : PrivateGame N Z)

/-- A player's marginal experiment forgets the other reports. -/
noncomputable def marginal (i : N) : Experiment G.game.stage.Profile (Z i) :=
  G.signal.postprocess (Experiment.deterministic fun z => z i)

/-- Averaging any function of one signal uses only its marginal experiment. -/
theorem marginal_eq (i : N) (a : G.game.stage.Profile) (f : Z i → ℝ) :
    (G.marginal i a).iConvexComb f = (G.signal a).iConvexComb fun z => f (z i) := by
  rw [marginal, Experiment.postprocess, ← iConvexComb_assoc]
  simp only [Experiment.deterministic, iConvexComb_single]

/-- The player's own action and private report. -/
abbrev Observation (i : N) := G.game.stage.strategy i × Z i

/-- Private information at the beginning of date `t`. -/
abbrev History (i : N) (t : ℕ) := Fin t → G.Observation i

/-- A player can condition fresh randomization on their entire private history.

Reference: Ely, Hörner & Olszewski, *Belief-Free Equilibria in Repeated Games* (2005), §2. -/
abbrev Strategy (i : N) := (t : ℕ) → G.History i t → MixedStrategy (G.game.stage.strategy i)

/-- A profile of private behavioral strategies. -/
abbrev Profile := ∀ i, G.Strategy i

/-- The analyst's record of one period. -/
abbrev Outcome := G.game.stage.Profile × (∀ i, Z i)

/-- An individual observation extracted from a full outcome. -/
def observe (i : N) (o : G.Outcome) : G.Observation i := (o.1 i, o.2 i)

/-- The initial mixed actions. -/
def action (σ : G.Profile) : ∀ i, MixedStrategy (G.game.stage.strategy i) :=
  fun i => σ i 0 Fin.elim0

/-- Each continuation remembers just that player's observation of the first period. -/
def after (σ : G.Profile) (o : G.Outcome) : G.Profile :=
  fun i n h => σ i (n + 1) (Fin.cons (G.observe i o) h)

/-- Continuations along a finite outcome path, including impossible paths. -/
def tails (σ : G.Profile) : {n : ℕ} → (Fin n → G.Outcome) → G.Profile
  | 0, _ => σ
  | n + 1, h => G.after (tails σ (Fin.init h)) (h (Fin.last n))

@[simp]
theorem tails_snoc (σ : G.Profile) {n : ℕ} (h : Fin n → G.Outcome) (o : G.Outcome) :
    G.tails σ (Fin.snoc h o) = G.after (G.tails σ h) o := by
  simp [tails]

/-- Expected continuation conditional on the realized profile, before the signals. -/
noncomputable def promise (V : G.Outcome → N → ℝ) (a : G.game.stage.Profile) (i : N) : ℝ :=
  (G.signal a).iConvexComb fun z => V (a, z) i

variable [Fintype N] [DecidableEq N]

/-- Independent actions followed by a joint draw of private signals. -/
noncomputable def draw (α : G.game.stage.mixedExtension.Profile) : MixedStrategy G.Outcome :=
  (independentProduct α).iConvexComb fun a => (G.signal a).map (Prod.mk a)

/-- Conditioning the Bellman return on actions recovers the behavioral return. -/
theorem draw_return (α : G.game.stage.mixedExtension.Profile) (V : G.Outcome → N → ℝ) (i : N) :
    ((G.draw α).iConvexComb fun o =>
      (1 - G.game.discount) * G.game.stage.payoff o.1 i + G.game.discount * V o i) =
    (independentProduct α).iConvexComb fun a =>
      (1 - G.game.discount) * G.game.stage.payoff a i + G.game.discount * G.promise V a i := by
  rw [draw, ← iConvexComb_assoc]
  refine iConvexComb_congr fun a _ => ?_
  rw [iConvexComb_map]
  simp only [promise, iConvexComb_add, iConvexComb_const, iConvexComb_const_mul]

variable [Finite G.game.stage.Profile] [Finite (∀ i, Z i)]

/-- The normalized discounted payoff integrated over full outcome paths. -/
noncomputable def payoff (σ : G.Profile) (i : N) : ℝ :=
  Trajectory.expectedSum G.game.discount (fun _ h => G.draw (G.action (G.tails σ h)))
    fun _ _ o => (1 - G.game.discount) * G.game.stage.payoff o.1 i

/-- The strategic form allows an arbitrary private behavioral strategy as a deviation. -/
noncomputable def strategicForm : StrategicGame N ℝ where
  strategy := G.Strategy
  payoff := G.payoff

private theorem recursion (i : N) {M : ℝ} (hb : ∀ a, |G.game.stage.payoff a i| ≤ M) :
    ∀ σ, |G.payoff σ i| ≤ M ∧ G.payoff σ i = (G.draw (G.action σ)).iConvexComb fun o =>
      (1 - G.game.discount) * G.game.stage.payoff o.1 i +
        G.game.discount * G.payoff (G.after σ o) i := by
  obtain ⟨V, hB, hV⟩ := exists_discounted_value (fun σ => G.draw (G.action σ))
    G.after (fun _ o => G.game.stage.payoff o.1 i) G.game.discount_nonneg G.game.discount_lt_one
    (fun _ o => hb o.1)
  have he (σ) : G.payoff σ i = V σ := by
    refine Trajectory.expectedSum_eq _ (W := fun _ h => V (G.tails σ h))
      G.game.discount_nonneg G.game.discount_lt_one (R := |1 - G.game.discount| * M)
      (fun _ _ o => ?_) (fun _ _ => hB _) ?_
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    · intro n h
      simp only [tails_snoc]
      exact (hV _).symm
  simp_rw [he]
  exact fun σ => ⟨hB σ, hV σ⟩

/-- A stage bound holds uniformly over private strategies. -/
theorem abs_payoff_le {i : N} {M : ℝ} (hb : ∀ a, |G.game.stage.payoff a i| ≤ M)
    (σ : G.Profile) : |G.payoff σ i| ≤ M :=
  (G.recursion i hb σ).1

/-- The one-period recursion integrates the joint report under the actual action profile. -/
theorem payoff_eq (σ : G.Profile) (i : N) :
    G.payoff σ i = (independentProduct (G.action σ)).iConvexComb fun a =>
      (1 - G.game.discount) * G.game.stage.payoff a i +
        G.game.discount * G.promise (fun o => G.payoff (G.after σ o)) a i := by
  obtain ⟨_, hb⟩ := G.game.boundedPayoff_of_finite i
  exact (G.recursion i hb σ).2.trans (G.draw_return _ (fun o => G.payoff (G.after σ o)) i)

end PrivateGame

end

end GameTheoryLib

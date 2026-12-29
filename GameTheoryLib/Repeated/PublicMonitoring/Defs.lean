module

public import GameTheoryLib.Information.Experiments.Defs
public import GameTheoryLib.Repeated.Discounted.BehavioralGeneration

import GameTheoryLib.MathlibExtras.ProductLaw

/-!
# Public monitoring and decomposition

An experiment sends the realized profile to a public signal. Players observe
the signal and their own actions. All players are long-lived and the stage
payoffs are ex ante payoffs, already averaged over any output shocks.
-/

namespace GameTheoryLib

@[expose] public section

open MathlibExtras Convexity StrategicGame

universe u v

/-- A discounted game together with its public signal experiment.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §7.1. -/
structure PublicGame (N : Type u) (Y : Type*) where
  /-- The unobserved action profile still determines stage payoffs. -/
  game : RepeatedGame.{u, v} N
  /-- Conditional distribution of the public signal. -/
  signal : Experiment game.stage.Profile Y

namespace PublicGame

variable {N Y : Type*} (G : PublicGame N Y)

/-- Reveal the complete action profile. -/
noncomputable abbrev perfect (H : RepeatedGame N) : PublicGame N H.stage.Profile :=
  ⟨H, Experiment.deterministic id⟩

/-- Expected continuation given a realized profile. -/
noncomputable def promise (γ : Y → N → ℝ) (a : G.game.stage.Profile) (i : N) : ℝ :=
  (G.signal a).iConvexComb fun y => γ y i

variable [Fintype N] [DecidableEq N]

/-- Distribution of the public signal under independent actions. -/
noncomputable def signalLaw (α : G.game.stage.mixedExtension.Profile) : MixedStrategy Y :=
  (independentProduct α).iConvexComb G.signal

/-- Normalized expected current payoff plus the discounted continuation. -/
noncomputable def eval (α : G.game.stage.mixedExtension.Profile) (γ : Y → N → ℝ) (i : N) : ℝ :=
  (1 - G.game.discount) * G.game.stage.expectedPayoff α i +
    G.game.discount * (G.signalLaw α).iConvexComb (fun y => γ y i)

/-- The prescribed mixture delivers the promise, and no unilateral pure
action improves it. The signal law changes along with the action.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 7.3.1. -/
def Enforces (α : G.game.stage.mixedExtension.Profile) (γ : Y → N → ℝ) (v : N → ℝ) : Prop :=
  G.game.Enforces α (G.promise γ) v

/-- Payoffs decomposable using signal-contingent promises in `W`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 7.3.3. -/
def B (W : Set (N → ℝ)) : Set (N → ℝ) :=
  {v | ∃ (α : G.game.stage.mixedExtension.Profile) (γ : Y → N → ℝ),
    (∀ y, γ y ∈ W) ∧ G.Enforces α γ v}

/-- Enlarging the continuation set preserves every decomposition. -/
theorem monotone_B : Monotone G.B := by
  rintro _ _ h _ ⟨α, γ, hγ, he⟩
  exact ⟨α, γ, fun y => h (hγ y), he⟩

/-- Evaluate the signal before averaging over the independent stage draw. -/
theorem eval_eq (α : G.game.stage.mixedExtension.Profile) (γ : Y → N → ℝ) (i : N) :
    G.eval α γ i = (independentProduct α).iConvexComb fun a =>
      (1 - G.game.discount) * G.game.stage.payoff a i + G.game.discount * G.promise γ a i := by
  rw [eval, signalLaw, ← iConvexComb_assoc, iConvexComb_add, iConvexComb_const_mul,
    iConvexComb_const_mul, iConvexComb_independentProduct α (fun a => G.game.stage.payoff a i)]
  rfl

/-- Conditional return from one pure action. -/
theorem eval_deviate (α : G.game.stage.mixedExtension.Profile) (γ : Y → N → ℝ)
    (i : N) (x : G.game.stage.strategy i) :
    G.eval (deviate α i (.single x)) γ i = G.game.pureReturn α (G.promise γ) i x := by
  rw [eval_eq, deviate, iConvexComb_independentProduct_update, iConvexComb_single]
  rfl

/-- Enforceability is delivery and the one-shot inequalities. -/
theorem enforces_iff (α : G.game.stage.mixedExtension.Profile) (γ : Y → N → ℝ) (v : N → ℝ) :
    G.Enforces α γ v ↔ G.eval α γ = v ∧
      ∀ i x, G.eval (deviate α i (.single x)) γ i ≤ v i := by
  rw [Enforces, G.game.enforces_iff, funext_iff]
  simp_rw [eval_deviate, eval_eq]

/-- A deterministic profile induces exactly its row of the signal experiment. -/
@[simp]
theorem signalLaw_single (a : G.game.stage.Profile) :
    G.signalLaw (fun i => .single (a i)) = G.signal a := by
  rw [signalLaw, independentProduct_single a, iConvexComb_single]

/-- At a pure prescription only signal uncertainty remains after a pure change. -/
theorem eval_deviate_single (a : G.game.stage.Profile) (γ : Y → N → ℝ)
    (i : N) (x : G.game.stage.strategy i) :
    G.eval (deviate (fun j => .single (a j)) i (.single x)) γ i =
      (1 - G.game.discount) * G.game.stage.payoff (deviate a i x) i +
        G.game.discount * G.promise γ (deviate a i x) i := by
  rw [eval_deviate, RepeatedGame.pureReturn, independentProduct_single a, iConvexComb_single]

end PublicGame

end

end GameTheoryLib

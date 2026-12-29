module

public import GameTheoryLib.Repeated.PublicMonitoring.Defs

import GameTheoryLib.MathlibExtras.DiscountedExpectation
import GameTheoryLib.Repeated.Discounted.MixedMinmax
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Public strategies and equilibrium values

A public state may encode the entire history. Each period starts with a
public draw. The independent stage prescriptions can depend on that draw.
Only the draw and signal enter the next public state.
-/

namespace GameTheoryLib.PublicGame

@[expose] public section

open MathlibExtras Convexity

variable {N Y Ω W : Type*} [Fintype N] [DecidableEq N]

/-- Public strategies and a history-dependent public randomization device.
Use `Unit` as the draw type for ordinary public play.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 7.1.4. -/
structure Plan (G : PublicGame N Y) (Ω W : Type*) where
  /-- Lottery observed before actions. -/
  lottery : W → MixedStrategy Ω
  /-- Independent prescriptions conditional on the public draw. -/
  play : W → Ω → G.game.stage.mixedExtension.Profile
  /-- Update after the draw and public signal. -/
  next : W → Ω → Y → W

/-- All finite histories of public draws and public signals. -/
abbrev History (Ω Y : Type*) := Σ t : ℕ, Fin t → Ω × Y

/-- Every history-dependent public strategy and device has a state representation. -/
def ofHistory (G : PublicGame N Y) (μ : History Ω Y → MixedStrategy Ω)
    (α : History Ω Y → Ω → G.game.stage.mixedExtension.Profile) :
    Plan G Ω (History Ω Y) :=
  ⟨μ, α, fun ⟨n, h⟩ o y => ⟨n + 1, Fin.snoc h (o, y)⟩⟩

/-- An ordinary public strategy observes only the past signals.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 7.1.1. -/
abbrev PublicStrategy (G : PublicGame N Y) (i : N) :=
  (t : ℕ) → (Fin t → Y) → MixedStrategy (G.game.stage.strategy i)

/-- Public strategies without a randomization device, with every signal history as a state. -/
noncomputable def ofPublicProfile (G : PublicGame N Y) (σ : ∀ i, G.PublicStrategy i) :
    G.Plan Unit (Σ t : ℕ, Fin t → Y) where
  lottery _ := .single ()
  play h _ i := σ i h.1 h.2
  next h _ y := ⟨h.1 + 1, Fin.snoc h.2 y⟩

variable {G : PublicGame N Y}

namespace Plan

variable (σ : Plan G Ω W)

/-- State reached from `w` along an arbitrary finite public history. -/
def state (w : W) : {n : ℕ} → (Fin n → Ω × Y) → W
  | 0, _ => w
  | n + 1, h => σ.next (state w (Fin.init h)) (h (Fin.last n)).1 (h (Fin.last n)).2

@[simp]
theorem state_snoc (w : W) {n : ℕ} (h : Fin n → Ω × Y) (z : Ω × Y) :
    σ.state w (Fin.snoc h z) = σ.next (σ.state w h) z.1 z.2 := by
  simp [state]

/-- Joint public observation kernel, with the signal drawn after the actions. -/
noncomputable def draw (w : W) : MixedStrategy (Ω × Y) :=
  (σ.lottery w).iConvexComb fun o => (G.signalLaw (σ.play w o)).map (Prod.mk o)

variable [Finite Ω] [Finite Y]

/-- Normalized expected discounted payoff under the public trajectory law. -/
noncomputable def payoff (w : W) (i : N) : ℝ :=
  Trajectory.expectedSum G.game.discount (fun _ h => σ.draw (σ.state w h))
    fun _ h z => (1 - G.game.discount) * G.game.stage.expectedPayoff (σ.play (σ.state w h) z.1) i

omit [Finite Ω] [Finite Y] in
private theorem draw_eq (w : W) (i : N) (V : W → ℝ) :
    ((σ.draw w).iConvexComb fun z =>
      (1 - G.game.discount) * G.game.stage.expectedPayoff (σ.play w z.1) i +
        G.game.discount * V (σ.next w z.1 z.2)) =
      (σ.lottery w).iConvexComb fun o =>
        G.eval (σ.play w o) (fun y _ => V (σ.next w o y)) i := by
  rw [draw, ← iConvexComb_assoc]
  refine iConvexComb_congr fun o _ => ?_
  rw [iConvexComb_map]
  simp only [eval, iConvexComb_add, iConvexComb_const, iConvexComb_const_mul]

variable [∀ j, Finite (G.game.stage.strategy j)]

/-- A bounded recursion on public states delivers the actual trajectory payoff. -/
theorem payoff_eq_of_rec (i : N) {V : W → ℝ} {M : ℝ} (hb : ∀ w, |V w| ≤ M)
    (he : ∀ w, ((σ.draw w).iConvexComb fun z =>
      (1 - G.game.discount) * G.game.stage.expectedPayoff (σ.play w z.1) i +
        G.game.discount * V (σ.next w z.1 z.2)) = V w) (w : W) :
    σ.payoff w i = V w := by
  obtain ⟨B, hB⟩ := G.game.stage.mixedExtension.boundedPayoff_of_continuous
    G.game.stage.continuous_expectedPayoff i
  refine Trajectory.expectedSum_eq _ (W := fun _ h => V (σ.state w h))
    G.game.discount_nonneg G.game.discount_lt_one (R := |1 - G.game.discount| * B)
    (fun _ _ _ => ?_) (fun _ _ => hb _) ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  · intro n h
    simp only [state_snoc]
    exact he _

/-- Value just after the public draw. -/
noncomputable def conditional (w : W) (o : Ω) : N → ℝ :=
  G.eval (σ.play w o) (fun y => σ.payoff (σ.next w o y))

private theorem recursion (i : N) {M : ℝ} (hM : ∀ α, |G.game.stage.expectedPayoff α i| ≤ M) :
    ∀ w, |σ.payoff w i| ≤ M ∧
      σ.payoff w i = (σ.lottery w).iConvexComb fun o => σ.conditional w o i := by
  obtain ⟨V, hb, hv⟩ := exists_discounted_value σ.draw
    (fun w z => σ.next w z.1 z.2)
    (fun w z => G.game.stage.expectedPayoff (σ.play w z.1) i)
    G.game.discount_nonneg G.game.discount_lt_one (fun _ _ => hM _)
  have he := σ.payoff_eq_of_rec i hb (fun w => (hv w).symm)
  intro w
  refine ⟨(he w).symm ▸ hb w, ?_⟩
  rw [he, hv, draw_eq]
  simp only [conditional, eval, he]

/-- Every public continuation obeys the same bound as the mixed stage payoff. -/
theorem abs_payoff_le {i : N} {M : ℝ} (hM : ∀ α, |G.game.stage.expectedPayoff α i| ≤ M)
    (w : W) : |σ.payoff w i| ≤ M :=
  (σ.recursion i hM w).1

/-- Average the conditional values before the public draw. -/
theorem payoff_eq (w : W) (i : N) :
    σ.payoff w i = (σ.lottery w).iConvexComb fun o => σ.conditional w o i := by
  obtain ⟨M, hM⟩ := G.game.stage.mixedExtension.boundedPayoff_of_continuous
    G.game.stage.continuous_expectedPayoff i
  exact (σ.recursion i hM w).2

/-- Verify a proposed vector of public payoffs by the averaged Bellman identity. -/
theorem payoff_eq_of_eval {V : W → N → ℝ} (hb : ∀ i, ∃ M, ∀ w, |V w i| ≤ M)
    (he : ∀ w i, ((σ.lottery w).iConvexComb fun o =>
      G.eval (σ.play w o) (fun y => V (σ.next w o y)) i) = V w i) :
    σ.payoff = V := by
  funext w i
  obtain ⟨M, hM⟩ := hb i
  refine σ.payoff_eq_of_rec i (V := fun w => V w i) hM (fun u => ?_) w
  exact (σ.draw_eq u i (fun s => V s i)).trans (he u i)

end Plan

end

end GameTheoryLib.PublicGame

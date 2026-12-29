module

public import GameTheoryLib.Repeated.PublicMonitoring.Strategies

import GameTheoryLib.Repeated.Discounted.MixedMinmax
import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Private deviations against public opponents

The deviator remembers their own past moves as well as every public
observation. Once the current public draw is given, continuation incentives
depend only on the public state.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame

variable {N Y Ω W : Type*} [Fintype N] [DecidableEq N] {G : PublicGame N Y}

/-- All private observations from one date, including the player's own action. -/
abbrev Observation (G : PublicGame N Y) (Ω : Type*) (i : N) :=
  Ω × G.game.stage.strategy i × Y

/-- A deviator can act on the private history and current public draw. -/
abbrev Deviation (G : PublicGame N Y) (Ω : Type*) (i : N) :=
  (n : ℕ) → (Fin n → G.Observation Ω i) → Ω → MixedStrategy (G.game.stage.strategy i)

namespace Plan

variable (σ : Plan G Ω W)

/-- The opponents' public state ignores the deviator's private actions. -/
@[expose] def publicState (w : W) {i : N} {n : ℕ} (h : Fin n → G.Observation Ω i) : W :=
  σ.state w fun j => ((h j).1, (h j).2.2)

@[simp]
theorem publicState_snoc (w : W) {i : N} {n : ℕ} (h : Fin n → G.Observation Ω i)
    (z : G.Observation Ω i) :
    σ.publicState w (Fin.snoc h z) = σ.next (σ.publicState w h) z.1 z.2.2 := by
  unfold publicState
  refine Eq.trans ?_ (σ.state_snoc w (fun j => ((h j).1, (h j).2.2)) (z.1, z.2.2))
  apply congrArg (σ.state w)
  funext j
  cases j using Fin.lastCases <;> simp

/-- Joint law of public draw, private action and signal under a deviation. -/
@[expose] noncomputable def privateDraw (u : W) (μ : MixedStrategy Ω) (i : N)
    (p : Ω → MixedStrategy (G.game.stage.strategy i)) : MixedStrategy (G.Observation Ω i) :=
  μ.iConvexComb fun o => (p o).iConvexComb fun x =>
    (G.signalLaw (deviate (σ.play u o) i (.single x))).map fun y => (o, x, y)

/-- Current expected payoff conditional on the draw and own action. -/
@[expose] noncomputable def reward (u : W) (i : N) (z : G.Observation Ω i) : ℝ :=
  (1 - G.game.discount) *
    G.game.stage.expectedPayoff (deviate (σ.play u z.1) i (.single z.2.1)) i

private theorem draw_return (u : W) (μ : MixedStrategy Ω) (i : N)
    (p : Ω → MixedStrategy (G.game.stage.strategy i)) (V : W → N → ℝ) :
    ((σ.privateDraw u μ i p).iConvexComb fun z =>
      σ.reward u i z + G.game.discount * V (σ.next u z.1 z.2.2) i) =
      μ.iConvexComb fun o => (p o).iConvexComb fun x =>
        G.eval (deviate (σ.play u o) i (.single x)) (fun y => V (σ.next u o y)) i := by
  rw [privateDraw, ← iConvexComb_assoc]
  refine iConvexComb_congr fun o _ => ?_
  rw [← iConvexComb_assoc]
  refine iConvexComb_congr fun x _ => ?_
  rw [iConvexComb_map]
  simp only [reward, iConvexComb_add, iConvexComb_const, iConvexComb_const_mul, eval]

variable [Finite Ω] [Finite Y]

/-- Expected return from a complete private deviation starting after draw `o`.
Later lotteries follow the public device. -/
@[expose] noncomputable def privatePayoff (w : W) (o : Ω) (i : N)
    [Finite (G.game.stage.strategy i)] (τ : G.Deviation Ω i) : ℝ :=
  Trajectory.expectedSum G.game.discount
    (fun n h => σ.privateDraw (σ.publicState w h)
      (if n = 0 then .single o else σ.lottery (σ.publicState w h)) i (τ n h))
    (fun _ h => σ.reward (σ.publicState w h) i)

variable [∀ j, Finite (G.game.stage.strategy j)]

/-- No player benefits from any private strategy at any state after any
public draw. States may be all finite public histories.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 7.1.3. -/
@[expose] def IsPPE : Prop :=
  ∀ w o i (τ : G.Deviation Ω i), σ.privatePayoff w o i τ ≤ σ.conditional w o i

omit [Finite Ω] [Finite Y] in
private theorem reward_bound (i : N) : ∃ B, ∀ w z, |σ.reward w i z| ≤ B := by
  obtain ⟨M, hM⟩ := G.game.stage.mixedExtension.boundedPayoff_of_continuous
    G.game.stage.continuous_expectedPayoff i
  exact ⟨|1 - G.game.discount| * M, fun _ _ => by
    rw [reward, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)⟩

private def estimate (w : W) (i : N) (V : W → N → ℝ) (c : ℝ) (n : ℕ)
    (h : Fin n → G.Observation Ω i) :=
  if n = 0 then c else V (σ.publicState w h) i

omit [Finite Ω] [Finite Y] [∀ j, Finite (G.game.stage.strategy j)] in
private theorem estimate_bound (w : W) (i : N) (V : W → N → ℝ) {M : ℝ}
    (hM : ∀ s, |V s i| ≤ M) (c : ℝ) : ∃ B, ∀ n h, |σ.estimate w i V c n h| ≤ B := by
  refine ⟨max |c| M, fun n h => ?_⟩
  unfold estimate
  split
  · exact le_max_left _ _
  · exact (hM _).trans (le_max_right _ _)

/-- No one-period pure change can improve the conditional payoff. -/
@[expose] def NoOneShotGain : Prop :=
  ∀ w o i x, G.eval (deviate (σ.play w o) i (.single x))
    (fun y => σ.payoff (σ.next w o y)) i ≤ σ.conditional w o i

/-- A public upper value before and after the current draw bounds every private reply. -/
theorem privatePayoff_le_of_rec (i : N) (V : W → N → ℝ) (U : W → Ω → ℝ) {M : ℝ}
    (hM : ∀ w, |V w i| ≤ M) (hv : ∀ w, V w i = (σ.lottery w).iConvexComb (U w))
    (h : ∀ w o x, G.eval (deviate (σ.play w o) i (.single x))
      (fun y => V (σ.next w o y)) i ≤ U w o)
    (w : W) (o : Ω) (τ : G.Deviation Ω i) : σ.privatePayoff w o i τ ≤ U w o := by
  obtain ⟨B, hb⟩ := σ.estimate_bound w i V hM (U w o)
  obtain ⟨R, hr⟩ := σ.reward_bound i
  refine Trajectory.expectedSum_le _ G.game.discount_nonneg G.game.discount_lt_one
    (fun _ _ _ => hr _ _) hb ?_
  intro n u
  simp only [estimate, Nat.succ_ne_zero, ↓reduceIte, publicState_snoc]
  rw [draw_return]
  have hstep (b : Ω) :
      ((τ n u b).iConvexComb fun x => G.eval (deviate (σ.play (σ.publicState w u) b) i (.single x))
        (fun y => V (σ.next (σ.publicState w u) b y)) i) ≤ U (σ.publicState w u) b :=
    (iConvexComb_mono (g := fun _ => U (σ.publicState w u) b)
      (fun x _ => h _ b x)).trans_eq (iConvexComb_const _ _)
  by_cases hn : n = 0
  · simp only [hn, ↓reduceIte]
    subst n
    rw [iConvexComb_single]
    exact hstep o
  · simp only [hn, ↓reduceIte]
    rw [hv]
    exact iConvexComb_mono fun b _ => hstep b

/-- Against public opponents, one-period tests control deviations using
arbitrary private histories.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006),
Lemma 7.1.1 and Proposition 7.1.1. -/
theorem privatePayoff_le (h : σ.NoOneShotGain) : σ.IsPPE := by
  intro w o i τ
  obtain ⟨M, hM⟩ := G.game.stage.mixedExtension.boundedPayoff_of_continuous
    G.game.stage.continuous_expectedPayoff i
  exact σ.privatePayoff_le_of_rec i σ.payoff (fun s b => σ.conditional s b i)
    (σ.abs_payoff_le hM) (fun s => σ.payoff_eq s i) (fun s b => h s b i) w o τ

/-- A bounded recursion along a deviation identifies its expected payoff. -/
theorem privatePayoff_eq_of_rec (w : W) (o : Ω) (i : N) (τ : G.Deviation Ω i)
    (V : W → N → ℝ) {M : ℝ} (hM : ∀ s, |V s i| ≤ M)
    (hv : ∀ n (u : Fin n → G.Observation Ω i), n ≠ 0 →
      let s := σ.publicState w u
      ((σ.lottery s).iConvexComb fun b => (τ n u b).iConvexComb fun x =>
        G.eval (deviate (σ.play s b) i (.single x)) (fun y => V (σ.next s b y)) i) = V s i) :
    σ.privatePayoff w o i τ = (τ 0 Fin.elim0 o).iConvexComb fun x =>
      G.eval (deviate (σ.play w o) i (.single x)) (fun y => V (σ.next w o y)) i := by
  obtain ⟨B, hb⟩ := σ.estimate_bound w i V hM ((τ 0 Fin.elim0 o).iConvexComb fun x =>
    G.eval (deviate (σ.play w o) i (.single x)) (fun y => V (σ.next w o y)) i)
  obtain ⟨R, hr⟩ := σ.reward_bound i
  refine Trajectory.expectedSum_eq _ G.game.discount_nonneg G.game.discount_lt_one
    (fun _ _ _ => hr _ _) hb ?_
  intro n u
  simp only [estimate, Nat.succ_ne_zero, ↓reduceIte, publicState_snoc]
  rw [draw_return]
  by_cases hn : n = 0
  · subst n
    rw [show u = Fin.elim0 from Subsingleton.elim _ _, ite_eq_left rfl,
      iConvexComb_single, ite_eq_left rfl]
    rfl
  · simpa only [hn, ↓reduceIte] using hv n u hn

/-- Change one action, then return to the prescription at the observed state. -/
@[expose] noncomputable def oneShot (w : W) (i : N) (x : G.game.stage.strategy i) :
    G.Deviation Ω i :=
  fun n h o => if n = 0 then .single x else σ.play (σ.publicState w h) o i

/-- A pure one-shot deviation has precisely the corresponding conditional return. -/
theorem privatePayoff_oneShot (w : W) (o : Ω) (i : N) (x : G.game.stage.strategy i) :
    σ.privatePayoff w o i (σ.oneShot w i x) =
      G.eval (deviate (σ.play w o) i (.single x)) (fun y => σ.payoff (σ.next w o y)) i := by
  obtain ⟨M, hM⟩ := G.game.stage.mixedExtension.boundedPayoff_of_continuous
    G.game.stage.continuous_expectedPayoff i
  rw [σ.privatePayoff_eq_of_rec w o i _ σ.payoff (σ.abs_payoff_le hM) ?_]
  · simp [oneShot]
  · intro n u hn
    simp only [oneShot, hn, ↓reduceIte]
    rw [σ.payoff_eq _ i]
    refine iConvexComb_congr fun b _ => ?_
    simp_rw [eval_deviate]
    rw [conditional, eval_eq,
      ← iConvexComb_independentProduct_resample (σ.play (σ.publicState w u) b) i]
    rfl

/-- Behavioral deviations using private histories and the one-shot test
give the same equilibrium criterion.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 7.1.1. -/
theorem isPPE_iff : σ.IsPPE ↔ σ.NoOneShotGain := by
  refine ⟨fun h w o i x => ?_, σ.privatePayoff_le⟩
  rw [← σ.privatePayoff_oneShot]
  exact h w o i _

/-- A public equilibrium enforces its conditional payoffs at every public state. -/
theorem isPPE_iff_enforces : σ.IsPPE ↔ ∀ w o,
    G.Enforces (σ.play w o) (fun y => σ.payoff (σ.next w o y)) (σ.conditional w o) := by
  simp only [isPPE_iff, NoOneShotGain, enforces_iff, conditional, true_and]

end Plan

end

end GameTheoryLib.PublicGame

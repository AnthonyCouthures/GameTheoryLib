module

public import GameTheoryLib.Repeated.StochasticFolk.Plan

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Tactic.Linarith

/-!
# One-shot verification for public stochastic plans

A deviator can use the full history of states, public draws and actions.
Its residual strategy, the public memory and the physical state form a
Markov process even when the strategy itself has unbounded recall.
-/

namespace GameTheoryLib.StochasticGame

public section

open MathlibExtras Convexity

variable {N S W : Type*} {A : N → Type*}

/-- A behavioral reply at any history of public memories, states and actions. -/
abbrev Reply (S : Type*) (A : N → Type*) (W : Type*) (i : N) :=
  List (W × S × (∀ j, A j)) → W → S → MixedStrategy (A i)

namespace Plan

variable (P : Plan S A W) (G : StochasticGame N S A) [DecidableEq N]

private abbrev Node (S : Type*) (A : N → Type*) (W : Type*) (i : N) :=
  Reply S A W i × W × S

private noncomputable def replyKernel (i : N) (z : Node S A W i) :
    MixedStrategy (Node S A W i) :=
  (z.1 [] z.2.1 z.2.2).iConvexComb fun x =>
    let b := Function.update (P.play z.2.1 z.2.2) i x
    (P.kernel G z.2.1 z.2.2 b).map fun y =>
      ((fun h => z.1 ((z.2.1, z.2.2, b) :: h)), y)

private noncomputable def replyReward (i : N) (z : Node S A W i) : ℝ :=
  (z.1 [] z.2.1 z.2.2).iConvexComb fun x =>
    G.payoff z.2.2 (Function.update (P.play z.2.1 z.2.2) i x) i

/-- Discounted expected payoff when one player replaces the prescription. -/
noncomputable def replyValue (i : N) (τ : Reply S A W i) (w : W) (s : S) : ℝ :=
  markovAverage (P.replyKernel G i) G.discount (P.replyReward G i) (τ, w, s)

/-- Mutual best replies from every public memory and physical state.
This verifies every subgame, including those after zero-probability draws.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 5.7.2. -/
@[expose] def IsSPE : Prop :=
  ∀ w s i τ, P.replyValue G i τ w s ≤ P.value G w s i

/-- Test the controlled transition at the changed action, followed by resumption. -/
@[expose] def NoOneShotGain : Prop :=
  ∀ w s i (x : A i), P.eval G (fun u y => P.value G u y i) w s
    (Function.update (P.play w s) i x) i ≤ P.value G w s i

variable {G}

private theorem reward_bound {M : ℝ} (hb : ∀ s a i, |G.payoff s a i| ≤ M)
    (i : N) (z : Node S A W i) : |P.replyReward G i z| ≤ M :=
  (abs_iConvexComb_le _ _).trans ((iConvexComb_mono (g := fun _ => M)
    (fun _ _ => hb _ _ _)).trans_eq (iConvexComb_const _ _))

omit [DecidableEq N] in
/-- A common additive error in continuation values costs at most its discounted amount. -/
theorem eval_le_add {V U : W → S → ℝ} {K : ℝ} (h : ∀ w s, V w s ≤ U w s + K)
    (w : W) (s : S) (a : ∀ i, A i) (i : N) :
    P.eval G V w s a i ≤ P.eval G U w s a i + G.discount * K := by
  unfold eval
  rw [add_assoc, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (iConvexComb_le_add _ fun y _ =>
    iConvexComb_le_add _ fun u _ => h u y) G.discount_nonneg)

variable [Finite N] [Finite S] [Finite (∀ i, A i)]

/-- Recursion for a behavioral reply, conditioning first on its current action. -/
theorem replyValue_eq (G : StochasticGame N S A) (i : N) (τ : Reply S A W i) (w : W) (s : S) :
    P.replyValue G i τ w s = (τ [] w s).iConvexComb fun x =>
      let b := Function.update (P.play w s) i x
      P.eval G (P.replyValue G i fun h => τ ((w, s, b) :: h)) w s b i := by
  obtain ⟨_, _, hb⟩ := G.exists_payoff_bound
  rw [replyValue, markovAverage_eq G.discount_nonneg G.discount_lt_one (P.reward_bound hb i)]
  simp only [replyReward, replyKernel, ← iConvexComb_assoc, iConvexComb_map, kernel_mean,
    eval, iConvexComb_add, iConvexComb_const_mul]
  rfl

/-- Pointwise tests bound all history-dependent behavioral deviations. -/
theorem NoOneShotGain.isSPE {P : Plan S A W} (h : P.NoOneShotGain G) : P.IsSPE G := by
  intro w s i τ
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  let f (z : Node S A W i) := P.replyValue G i z.1 z.2.1 z.2.2
  let g (z : Node S A W i) := P.value G z.2.1 z.2.2 i
  refine le_of_discounted_gap (f := f) (g := g) G.discount_lt_one ⟨2 * M, ?_⟩ ?_ (τ, w, s)
  · rintro ⟨r, u, y⟩
    have hu : |P.replyValue G i r u y| ≤ M := abs_markovAverage_le
      G.discount_nonneg G.discount_lt_one (P.reward_bound hb i) _
    refine (abs_le.mp hu).2.trans ?_
    dsimp only [g]
    linarith [(abs_le.mp (P.abs_value_le G hb u y i)).1]
  · rintro K hk ⟨r, u, y⟩
    change P.replyValue G i r u y ≤ P.value G u y i + G.discount * K
    rw [replyValue_eq]
    refine (iConvexComb_mono (g := fun _ => P.value G u y i + G.discount * K) ?_).trans_eq
      (iConvexComb_const _ _)
    intro x _
    exact (P.eval_le_add (U := fun z t => P.value G z t i) (K := K)
      (fun z t => hk (_, z, t)) _ _ _ _).trans (add_le_add (h u y i x) le_rfl)

private theorem follow_le (G : StochasticGame N S A) (i : N) (w : W) (s : S) :
    P.value G w s i ≤ P.replyValue G i (fun _ u y => .single (P.play u y i)) w s := by
  let r : Reply S A W i := fun _ u y => .single (P.play u y i)
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  refine le_of_discounted_gap (f := fun z : W × S => P.value G z.1 z.2 i)
    (g := fun z => P.replyValue G i r z.1 z.2) G.discount_lt_one ⟨2 * M, ?_⟩ ?_ (w, s)
  · rintro ⟨u, y⟩
    have hu : |P.replyValue G i r u y| ≤ M := abs_markovAverage_le
      G.discount_nonneg G.discount_lt_one (P.reward_bound hb i) _
    linarith [(abs_le.mp hu).1, (abs_le.mp (P.abs_value_le G hb u y i)).2]
  · rintro K hk ⟨u, y⟩
    rw [P.value_eq, P.replyValue_eq]
    simp only [r, iConvexComb_single, Function.update_eq_self]
    exact P.eval_le_add (fun z t => hk (z, t)) u y _ i

/-- One-shot characterization at all memory and physical state pairs.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006),
Propositions 5.7.1 and 5.7.3. -/
theorem isSPE_iff (G : StochasticGame N S A) : P.IsSPE G ↔ P.NoOneShotGain G := by
  refine ⟨fun h w s i x => ?_, NoOneShotGain.isSPE⟩
  let r : Reply S A W i
    | [], _, _ => .single x
    | _ :: _, u, y => .single (P.play u y i)
  have he := h w s i r
  rw [replyValue_eq] at he
  simp only [r, iConvexComb_single] at he
  refine le_trans ?_ he
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (iConvexComb_mono fun y _ =>
    iConvexComb_mono fun u _ => P.follow_le G i u y) G.discount_nonneg)

end Plan

end

end GameTheoryLib.StochasticGame

module

public import GameTheoryLib.Repeated.StochasticFolk.Minmax
public import GameTheoryLib.Repeated.StochasticFolk.Renewal
public import GameTheoryLib.Repeated.StochasticFolk.Verification

import Mathlib.Tactic.Linarith

/-!
# Public punishments with two geometric stopping rules

Detection uses the realized action profile. During a minmax block the
target can affect the physical transition but cannot restart the block.
After release, a public lottery starts a reward plan. Later restarts use
that same state-dependent lottery.
-/

namespace GameTheoryLib.StochasticGame

@[expose] public section

open MathlibExtras Convexity

variable {N S W T : Type*} {A : N → Type*} {G : StochasticGame N S A}

/-- The public memory distinguishes the target plan, minmax and reward blocks. -/
inductive Mode (N T W : Type*) where
  /-- Undisturbed play. -/
  | main (t : T)
  /-- Minmax the identified deviator. -/
  | punish (j : N)
  /-- Play the reward for completing that minmax block. -/
  | reward (j : N) (w : W)

/-- Data for a public punishment automaton. -/
structure Scheme (G : StochasticGame N S A) (T W : Type*) where
  /-- Plan to implement. -/
  target : Plan S A T
  /-- Reward prescriptions. -/
  rewards : Plan S A W
  /-- Geometric restart clock in the reward regime. -/
  short : Clock G.discount
  /-- Geometric release clock during minmax. -/
  long : Clock G.discount
  /-- Minmax policies, one per punishment target. -/
  policy : N → S → ∀ i, A i
  /-- Lottery at the start of each new reward block. -/
  reset : N → S → MixedStrategy W

namespace Scheme

open Mode

variable (D : Scheme G T W)

/-- Prescriptions in the three modes. -/
def play : Mode N T W → S → ∀ i, A i
  | main t => D.target.play t
  | punish j => D.policy j
  | reward _ w => D.rewards.play w

/-- Release into a reward or stay in the current minmax block. -/
noncomputable def release (j : N) (y : S) : MixedStrategy (Mode N T W) :=
  mix ((D.reset j y).map (reward j)) (.single (punish j)) D.long.r

/-- Public memory distribution on the prescribed path. -/
noncomputable def obey : Mode N T W → S → S → MixedStrategy (Mode N T W)
  | main t, s, y => (D.target.next t s (D.target.play t s) y).map main
  | punish j, _, y => D.release j y
  | reward j w, s, y =>
    mix ((D.reset j y).map (reward j))
      ((D.rewards.next w s (D.rewards.play w s) y).map (reward j)) D.short.r

open scoped Classical in
/-- Ignore the target's own deviations during the minmax phase. -/
noncomputable def answer (z : Mode N T W) (y : S) (i : N) : MixedStrategy (Mode N T W) :=
  if z = punish i then D.release i y else .single (punish i)

/-- A unilateral deviation starts the corresponding punishment unless
the deviator is already being minmaxed. -/
noncomputable def plan : Plan S A (Mode N T W) where
  play := D.play
  next z s a y :=
    ((G.stateGame s).repeated G.discount G.discount_nonneg G.discount_lt_one).respond
      (D.play z s) a (D.obey z s y) (D.answer z y)

@[simp]
theorem next_obey (z : Mode N T W) (s y : S) :
    D.plan.next z s (D.play z s) y = D.obey z s y :=
  RepeatedGame.respond_self ((G.stateGame s).repeated G.discount G.discount_nonneg
    G.discount_lt_one) (D.play z s) _ (D.answer z y)

open scoped Classical in
/-- Memory after a genuine unilateral change. -/
theorem next_change [DecidableEq N] {z : Mode N T W} {s : S} {i : N} {x : A i}
    (hx : x ≠ D.play z s i) (y : S) :
    D.plan.next z s (Function.update (D.play z s) i x) y =
      if z = punish i then D.release i y else .single (punish i) := by
  exact RepeatedGame.respond_deviate ((G.stateGame s).repeated G.discount G.discount_nonneg
    G.discount_lt_one) (D.play z s) (D.obey z s y) (D.answer z y) hx

variable [Finite N] [Finite S] [Finite (∀ i, A i)]

/-- On the target path, the threat of punishment leaves values unchanged. -/
theorem value_main (t : T) (s : S) (i : N) :
    D.plan.value G (main t) s i = D.target.value G t s i :=
  Plan.value_embed D.plan main (fun _ _ => rfl) (fun t s y => D.next_obey (main t) s y) t s i

/-- Payoff just before a reward lottery is drawn. -/
noncomputable def prize (j : N) (s : S) (i : N) : ℝ :=
  (D.reset j s).iConvexComb fun w => D.plan.value G (reward j w) s i

/-- On a reward block, the exit value is the payoff from restarting. -/
theorem reward_block (j i : N) :
    D.rewards.BlockValue G D.short i (fun w s => D.plan.value G (reward j w) s i)
      (fun y => D.prize j y i) := by
  have h := Plan.blockValue_of_embed (G := G) (C := D.short) (P := D.rewards)
    D.plan (reward j) (fun y => (D.reset j y).map (reward j)) (fun _ _ => rfl)
    (fun w s y => D.next_obey (reward j w) s y) i
  simpa only [prize, iConvexComb_map] using h

/-- The minmax block continues until release, preserving the physical state. -/
theorem punishment_block (j i : N) :
    (Plan.ofPolicy (D.policy j)).BlockValue G D.long i
      (fun _ s => D.plan.value G (punish j) s i) (fun y => D.prize j y i) := by
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  refine ⟨⟨M, fun _ _ => D.plan.abs_value_le G hb _ _ _⟩, fun _ s => ?_⟩
  rw [Plan.value_eq, show D.plan.play = D.play from rfl]
  simp only [Plan.eval, next_obey]
  simp only [Plan.blockReturn, play, obey, release, prize, Plan.ofPolicy,
    iConvexComb_mix _ _ D.long.prob, iConvexComb_map, iConvexComb_single]

/-- A state-independent release payoff makes the target's punishment
value an affine function of their dynamic minmax. -/
theorem value_punish [DecidableEq N] {j : N} {v : S → ℝ} {c : ℝ}
    (hp : (G.during D.long).IsSecurityPolicy j v (D.policy j))
    (hr : ∀ s, D.prize j s j = c) (s : S) :
    D.plan.value G (punish j) s j = D.long.k * v s + (1 - D.long.k) * c := by
  have he (y) : (Plan.ofPolicy (D.policy j)).value (G.during D.long) () y j = v y := by
    rw [← pureValue_policy]
    exact (G.during D.long).pureValue_eq_of_backup _ j v (fun z => (hp z).1.symm) y
  have h := D.punishment_block j j
  have g := (Plan.ofPolicy (D.policy j)).scaled G D.long j c
  rw [← he s]
  exact le_antisymm (h.le g (fun _ hk _ y => (hr y).le.trans (le_add_of_nonneg_right hk)) () s)
    (g.le h (fun _ hk _ y => (hr y).ge.trans (le_add_of_nonneg_right hk)) () s)

/-- While being minmaxed, the target cannot profit by changing today's
payoff or the distribution of tomorrow's state. -/
theorem target_best [DecidableEq N] {j : N} {v : S → ℝ} {c : ℝ}
    (hp : (G.during D.long).IsSecurityPolicy j v (D.policy j))
    (hr : ∀ s, D.prize j s j = c) (s : S) (x : A j) (hx : x ≠ D.policy j s j) :
    D.plan.eval G (fun u y => D.plan.value G u y j) (punish j) s
      (Function.update (D.play (punish j) s) j x) j ≤ D.plan.value G (punish j) s j := by
  have hx' : x ≠ D.play (punish j) s j := hx
  have hm (y) : ((D.reset j y).iConvexComb fun u => D.plan.value G (reward j u) y j) = c := hr y
  simp only [Plan.eval, D.next_change hx', ↓reduceIte, release,
    iConvexComb_mix _ _ D.long.prob, iConvexComb_map, iConvexComb_single, hm,
    D.value_punish hp hr, iConvexComb_add, iConvexComb_const, iConvexComb_const_mul]
  rw [← D.long.rescale]
  exact add_le_add (mul_le_mul_of_nonneg_left ((hp s).2.1 x) D.long.share.1) le_rfl

/-- It suffices to check a common upper bound on the payoff from starting
a fresh punishment against every value outside the target's minmax block. -/
theorem isSPE [DecidableEq N] {v : N → S → ℝ} {c u : N → ℝ} {M : ℝ}
    (hb : ∀ s a i, |G.payoff s a i| ≤ M)
    (hp : ∀ i, (G.during D.long).IsSecurityPolicy i (v i) (D.policy i))
    (hr : ∀ i s, D.prize i s i = c i)
    (hu : ∀ i s, D.long.k * v i s + (1 - D.long.k) * c i ≤ u i)
    (hl : ∀ i z s, z ≠ punish i →
      (1 - G.discount) * M + G.discount * u i ≤ D.plan.value G z s i) :
    D.plan.IsSPE G := by
  apply Plan.NoOneShotGain.isSPE
  intro z s i x
  by_cases hx : x = D.play z s i
  · subst x
    change D.plan.eval G _ z s (Function.update (D.plan.play z s) i (D.plan.play z s i)) i ≤ _
    rw [Function.update_eq_self]
    exact (D.plan.value_eq G z s i).ge
  by_cases hz : z = punish i
  · subst z
    exact D.target_best (hp i) (hr i) s x hx
  refine le_trans ?_ (hl i z s hz)
  rw [show D.plan.play = D.play from rfl]
  simp only [Plan.eval, D.next_change hx, ite_eq_right hz, iConvexComb_single]
  refine add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp (hb _ _ _)).2
    (sub_nonneg.mpr G.discount_lt_one.le)) (mul_le_mul_of_nonneg_left ?_ G.discount_nonneg)
  exact (iConvexComb_mono (g := fun _ => u i)
    (fun y _ => (D.value_punish (hp i) (hr i) y).le.trans (hu i y))).trans_eq
    (iConvexComb_const _ _)

/-- Sufficient inequalities for the whole punishment scheme. The two
floors cover reward histories and other players' minmax blocks, respectively. -/
theorem isSPE_of_bounds [DecidableEq N] {c l h : N → ℝ} {M : ℝ}
    (hb : ∀ s a i, |G.payoff s a i| ≤ M)
    (hp : ∀ i, (G.during D.long).IsSecurityPolicy i
      ((G.during D.long).pureMinmax i) (D.policy i))
    (hm : ∀ i s, (G.during D.long).pureMinmax i s ≤ l i)
    (hc : ∀ i, c i ≤ h i)
    (he : ∀ i s, ((D.reset i s).iConvexComb fun w =>
      D.rewards.value (G.during D.short) w s i) = c i)
    (ho : ∀ i j, i ≠ j → ∀ s, h i ≤ (D.reset j s).iConvexComb fun w =>
      D.rewards.value (G.during D.short) w s i)
    (ht : ∀ i t s, D.short.k * (-M) + (1 - D.short.k) * c i ≤ D.target.value G t s i)
    (hs : ∀ i, (1 - G.discount) * M + G.discount * (D.long.k * l i + (1 - D.long.k) * c i) ≤
      D.short.k * (-M) + (1 - D.short.k) * c i)
    (hl : ∀ i, (1 - G.discount) * M + G.discount * (D.long.k * l i + (1 - D.long.k) * c i) ≤
      D.long.k * (-M) + (1 - D.long.k) * h i) :
    D.plan.IsSPE G := by
  refine D.isSPE (c := c) (u := fun i => D.long.k * l i + (1 - D.long.k) * c i) hb hp
    (fun i => (D.reward_block i i).restart_eq (he i)) (fun i s =>
      add_le_add (mul_le_mul_of_nonneg_left (hm i s) D.long.share.1) le_rfl) ?_
  intro i z s hn
  cases z with
  | main t =>
    rw [value_main]
    exact (hs i).trans (ht i t s)
  | punish j =>
    have hij : i ≠ j := by rintro rfl; exact hn rfl
    have hu : ∀ y, h i ≤ D.prize j y i := ((D.reward_block j i).restart_lower (ho i j hij)).2
    have H := (Plan.ofPolicy (D.policy j)).scaled G D.long i (h i)
    refine (hl i).trans (le_trans ?_ (H.le (D.punishment_block j i)
      (fun _ hk _ y => (hu y).trans (le_add_of_nonneg_right hk)) () s))
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp
      ((Plan.ofPolicy (D.policy j)).abs_value_le (G.during D.long) hb () s i)).1
      D.long.share.1) le_rfl
  | reward j w =>
    have hu (y) : c i ≤ (D.reset j y).iConvexComb fun z =>
        D.rewards.value (G.during D.short) z y i := by
      by_cases hij : i = j
      · subst j; exact (he i y).ge
      · exact (hc i).trans (ho i j hij y)
    refine (hs i).trans (le_trans ?_ (((D.reward_block j i).restart_lower hu).1 w s))
    exact add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp
      (D.rewards.abs_value_le (G.during D.short) hb w s i)).1 D.short.share.1) le_rfl

end Scheme

end

end GameTheoryLib.StochasticGame

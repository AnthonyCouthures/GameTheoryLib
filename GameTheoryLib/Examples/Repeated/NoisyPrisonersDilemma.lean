module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.Repeated.PublicMonitoring.BlackwellOrder
public import GameTheoryLib.Repeated.PublicMonitoring.Compact

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noisy public monitoring of the prisoners' dilemma

A good signal is more likely with joint effort. Grim trigger never
forgives a bad signal. The forgiving strategy forgets all but the last
signal. In either plan the bad state may be reached without a deviation.
-/

namespace GameTheoryLib.Examples.NoisyPrisonersDilemma

@[expose] public section

open Convexity MathlibExtras StrategicGame PotentialPrisonersDilemma
open PublicGame (promise signalLaw_single eval_deviate_single)

/-- Probabilities of good output with two, one or zero efforts.
Boundary probabilities allow uninformative experiments as well.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (7.2.1). -/
structure Noise where
  /-- Two cooperating players. -/
  p : Set.Icc (0 : ℝ) 1
  /-- Exactly one cooperating player. -/
  q : Set.Icc (0 : ℝ) 1
  /-- Two defectors. -/
  r : Set.Icc (0 : ℝ) 1

/-- The expected payoffs from Figure 7.2.1. The action `false` means effort. -/
noncomputable abbrev stage : StrategicGame Bool ℝ where
  strategy _ := Bool
  payoff := (game (3 : ℝ) 2 0 (-1)).payoff

variable (c : Noise) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)

/-- The first coordinate is the probability of a good signal. -/
noncomputable def coin (p : Set.Icc (0 : ℝ) 1) : MixedStrategy Bool :=
  .duple true false p.2.1 (sub_nonneg.mpr p.2.2) (add_sub_cancel _ _)

/-- The public experiment keeps the expected stage payoff matrix fixed. -/
noncomputable def channel : Experiment stage.Profile Bool :=
  fun a => coin (if a true then (if a false then c.r else c.q)
    else (if a false then c.q else c.p))

/-- The repeated dilemma with binary public output. -/
noncomputable abbrev monitored : PublicGame Bool Bool :=
  ⟨stage.repeated δ h₀ h₁, channel c⟩

/-- Both players exert effort at `false` and shirk at `true`. With forgiveness
the next state simply records whether the current output is bad. -/
noncomputable def policy (forgive : Bool) : (monitored c h₀ h₁).Plan Unit Bool where
  lottery _ := .single ()
  play s _ _ := .single s
  next s _ y := if s && !forgive then true else !y

private theorem coin_eq (p : Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    (coin p).iConvexComb f = p.val * f true + (1 - p.val) * f false := by
  rw [iConvexComb_eq_univ_sum, Fintype.sum_bool]
  simp [coin, StdSimplex.duple]

private theorem onPath (b s : Bool) (V : Bool → ℝ) (i : Bool) :
    (monitored c h₀ h₁).eval ((policy c h₀ h₁ b).play s ())
      (fun y _ => V ((policy c h₀ h₁ b).next s () y)) i =
    if s then (if b then δ * (c.r.val * V false + (1 - c.r.val) * V true) else δ * V true)
    else (1 - δ) * 2 + δ * (c.p.val * V false + (1 - c.p.val) * V true) := by
  unfold PublicGame.eval
  rw [show (policy c h₀ h₁ b).play s () = (fun _ => .single s) from rfl,
    signalLaw_single (monitored c h₀ h₁) (fun _ => s),
    expectedPayoff_single stage (fun _ => s)]
  simp only [monitored, channel, coin_eq]
  cases s <;> cases b <;> cases i <;>
    simp [policy, stage, game, pairPayoff] <;> ring_nf <;> simp

private theorem changeAction (b s : Bool) (V : Bool → ℝ) (i : Bool) :
    (monitored c h₀ h₁).eval (deviate ((policy c h₀ h₁ b).play s ()) i (.single (!s)))
      (fun y _ => V ((policy c h₀ h₁ b).next s () y)) i =
    if s then -(1 - δ) + (if b then δ * (c.q.val * V false + (1 - c.q.val) * V true)
      else δ * V true)
    else (1 - δ) * 3 + δ * (c.q.val * V false + (1 - c.q.val) * V true) := by
  rw [show (policy c h₀ h₁ b).play s () = (fun _ => .single s) from rfl,
    eval_deviate_single (monitored c h₀ h₁) (fun _ => s)]
  simp only [promise, monitored, channel, coin_eq]
  cases s <;> cases b <;> cases i <;>
    simp [policy, stage, game, pairPayoff] <;> ring_nf <;> simp

/-- Probability of a return to cooperation from punishment. -/
def recovery (b : Bool) : ℝ := if b then c.r.val else 0

/-- State values for both policies, parametrized by the recovery probability.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (7.2.2), (7.2.8). -/
noncomputable def value (δ : ℝ) (b s : Bool) : ℝ :=
  (if s then 2 * δ * recovery c b else 2 * (1 - δ + δ * recovery c b)) /
    (1 - δ * (c.p.val - recovery c b))

include h₀ h₁ in
private theorem denom_pos (b : Bool) : 0 < 1 - δ * (c.p.val - recovery c b) := by
  have hr : 0 ≤ recovery c b := by cases b <;> simp [recovery, c.r.2.1]
  exact sub_pos.mpr ((mul_le_of_le_one_right h₀
    ((sub_le_self _ hr).trans c.p.2.2)).trans_lt h₁)

/-- The closed forms solve the two public Bellman equations. -/
theorem policy_payoff (b : Bool) :
    (policy c h₀ h₁ b).payoff = fun s _ => value c δ b s := by
  apply PublicGame.Plan.payoff_eq_of_eval
  · intro i
    obtain ⟨M, hM⟩ := (Set.finite_range fun s => |value c δ b s|).bddAbove
    exact ⟨M, fun s => hM ⟨s, rfl⟩⟩
  · intro s i
    change ((.single () : MixedStrategy Unit).iConvexComb _) = _
    rw [iConvexComb_single, onPath c h₀ h₁ b s (value c δ b)]
    have hd := denom_pos c h₀ h₁ b
    cases b <;> cases s <;> simp [value, recovery] at hd ⊢ <;> field_simp <;> ring

private theorem policy_iff (b : Bool) : (policy c h₀ h₁ b).IsPPE ↔
    (1 - δ) ≤ δ * (c.p.val - c.q.val) * (value c δ b false - value c δ b true) ∧
    (b = true → δ * (c.q.val - c.r.val) * (value c δ b false - value c δ b true) ≤ 1 - δ) := by
  rw [PublicGame.Plan.isPPE_iff, PublicGame.Plan.NoOneShotGain]
  simp only [PublicGame.Plan.conditional, policy_payoff]
  have aux (s : Bool) (i : Bool) :
      (monitored c h₀ h₁).eval (deviate ((policy c h₀ h₁ b).play s ()) i (.single (!s)))
        (fun y _ => value c δ b ((policy c h₀ h₁ b).next s () y)) i ≤
      (monitored c h₀ h₁).eval ((policy c h₀ h₁ b).play s ())
        (fun y _ => value c δ b ((policy c h₀ h₁ b).next s () y)) i ↔
      if s then (b = true →
        δ * (c.q.val - c.r.val) * (value c δ b false - value c δ b true) ≤ 1 - δ)
      else (1 - δ) ≤ δ * (c.p.val - c.q.val) * (value c δ b false - value c δ b true) := by
    rw [changeAction, onPath]
    cases s <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, true_implies,
      false_implies, iff_true] <;> first | linarith | constructor <;> intro h <;> linarith
  constructor
  · intro h
    exact ⟨(aux false false).mp (h false () false true),
      (aux true false).mp (h true () false false)⟩
  · rintro ⟨hc, hp⟩ s ⟨⟩ i x
    change Bool at x
    by_cases h : x = s
    · subst x
      rw [show (StdSimplex.single s : MixedStrategy Bool) =
        (policy c h₀ h₁ b).play s () i from rfl, deviate_eq_self]
    · have h' : x = !s := by cases x <;> cases s <;> simp at h ⊢
      subst x
      apply (aux s i).mpr
      cases s
      · exact hc
      · exact hp

private theorem gap (δ : ℝ) (b : Bool) :
    value c δ b false - value c δ b true = 2 * (1 - δ) / (1 - δ * (c.p.val - recovery c b)) := by
  simp only [value, Bool.false_eq_true, ↓reduceIte, ← sub_div]
  ring

/-- Grim trigger is credible exactly when discounting and signal precision
cover the gain from shirking.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §7.2.1. -/
theorem grim_iff : (policy c h₀ h₁ false).IsPPE ↔
    1 ≤ δ * (3 * c.p.val - 2 * c.q.val) := by
  rw [policy_iff, gap]
  have hd := denom_pos c h₀ h₁ false
  rw [← mul_div_assoc, le_div_iff₀ hd]
  simp only [Bool.false_eq_true, false_implies, and_true, recovery, ↓reduceIte]
  have h := sub_pos.mpr h₁
  conv_rhs => rw [← mul_le_mul_iff_left₀ h]
  constructor <;> intro he <;> linarith only [he]

/-- One-period memory also needs to deter effort while in the punishment state.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §7.2.2. -/
theorem forgiving_iff : (policy c h₀ h₁ true).IsPPE ↔
    1 ≤ δ * (3 * c.p.val - 2 * c.q.val - c.r.val) ∧
    δ * (c.p.val + 2 * c.q.val - 3 * c.r.val) ≤ 1 := by
  rw [policy_iff, gap]
  have hd := denom_pos c h₀ h₁ true
  rw [← mul_div_assoc, le_div_iff₀ hd, ← mul_div_assoc, div_le_iff₀ hd]
  simp only [true_implies, recovery, ↓reduceIte]
  have h := sub_pos.mpr h₁
  apply and_congr <;> (conv_rhs => rw [← mul_le_mul_iff_left₀ h]) <;>
    constructor <;> intro he <;> linarith only [he]

private theorem shirk (α : stage.mixedExtension.Profile) (i : Bool) :
    stage.expectedPayoff (deviate α i (.single true)) i =
      stage.expectedPayoff (deviate α i (.single false)) i + 1 := by
  rw [← iConvexComb_independentProduct_deviate, ← iConvexComb_independentProduct_deviate,
    ← iConvexComb_add_const]
  refine iConvexComb_congr fun a _ => ?_
  simp only [stage, game, pairPayoff, deviate]
  cases i <;> simp <;> split <;> norm_num

private theorem nash_zero (α : stage.mixedExtension.Profile)
    (hn : stage.mixedExtension.IsNashEquilibrium α) (i : Bool) : stage.expectedPayoff α i = 0 := by
  have he : α = (fun _ => .single true) := by
    funext j
    have supp (x : Bool) (hx : x ∈ (α j).weights.support) : x = true := by
      cases x
      · have hb := (stage.isNashEquilibrium_mixedExtension_iff α).mp hn j false hx true
        linarith only [hb, shirk α j]
      · rfl
    apply StdSimplex.support_weights_eq_singleton.mp
    obtain ⟨x, hx⟩ := (α j).support_weights_nonempty
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨supp x hx ▸ hx, supp⟩
  rw [he, expectedPayoff_single stage (fun _ => true)]
  cases i <;> rfl

/-- Informative output, with good-signal probabilities 90%, 20%, and 10%. -/
noncomputable def informative : Noise :=
  ⟨⟨9/10, by constructor <;> norm_num⟩, ⟨1/5, by constructor <;> norm_num⟩,
    ⟨1/10, by constructor <;> norm_num⟩⟩

/-- Replacing output by a fresh fair coin removes all information. -/
noncomputable def blind : Noise :=
  let p : Set.Icc (0 : ℝ) 1 := ⟨1/2, by constructor <;> norm_num⟩
  ⟨p, p, p⟩

/-- The fair coin can be simulated after any public experiment. -/
theorem blind_garbling : (channel blind).IsGarblingOf (channel c) := by
  refine ⟨fun _ => coin blind.p, ?_⟩
  funext a
  simp [Experiment.postprocess, channel, blind, iConvexComb_const]

/-- At discount one half, the informative game sustains a positive payoff.
After erasing the signal, grim trigger fails at every admissible discount. -/
theorem grim_separation : (policy informative (δ := 1/2) (by norm_num) (by norm_num) false).IsPPE ∧
    ¬ (policy blind h₀ h₁ false).IsPPE := by
  rw [grim_iff, grim_iff]
  norm_num [informative, blind]
  linarith

/-- At discount one half, the garbling strictly shrinks the entire
correlated payoff set. The informative grim payoff is `20/11` per player. -/
theorem strict_garbling :
    (monitored blind (δ := 1/2) (by norm_num) (by norm_num)).correlatedPayoffs ⊂
      (monitored informative (δ := 1/2) (by norm_num) (by norm_num)).correlatedPayoffs := by
  have hd : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hl : (1 / 2 : ℝ) < 1 := by norm_num
  let D := monitored blind hd hl
  let F := monitored informative hd hl
  refine ⟨PublicGame.correlatedPayoffs_subset_of_garbling (stage.repeated _ hd hl)
    (blind_garbling informative), ?_⟩
  intro hs
  have hv := (policy informative hd hl false).mem_payoffs (grim_separation hd hl).1 false
  have hu := hs (F.payoffs_subset_correlatedPayoffs Unit hv)
  have hc : ∀ a, D.signal a = coin blind.p := by
    intro a
    simp [D, channel, blind]
  have h := D.correlatedPayoff_le_of_constant hc false
    (b := 0) (fun α hn => (nash_zero α hn false).le) hu
  rw [policy_payoff] at h
  norm_num [value, recovery, informative] at h

/-- Keep a fraction `t` of good reports. Bad reports stay bad. -/
noncomputable def thin (t : Set.Icc (0 : ℝ) 1) : Noise :=
  let scale (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
    ⟨t.val * x.val, mul_nonneg t.2.1 x.2.1, (mul_le_of_le_one_left x.2.1 t.2.2).trans x.2.2⟩
  ⟨scale c.p, scale c.q, scale c.r⟩

/-- Thinning is a Blackwell garbling independent of the action profile. -/
theorem thin_garbling (t : Set.Icc (0 : ℝ) 1) :
    (channel (thin c t)).IsGarblingOf (channel c) := by
  let L : Experiment Bool Bool := fun b => if b then coin t else .single false
  refine ⟨L, ?_⟩
  funext a
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun b => ?_)
  rw [Experiment.weights_postprocess]
  unfold channel
  rw [coin_eq]
  cases b <;> cases ht : a true <;> cases hf : a false <;>
    simp [thin, L, coin, StdSimplex.duple] <;> ring

/-- Suppressing one fifth of good reports raises the grim cutoff from
`10/23` to `25/46` while keeping the same stage payoffs. -/
theorem grim_cutoffs :
    ((policy informative h₀ h₁ false).IsPPE ↔ 10 / 23 ≤ δ) ∧
    ((policy (thin informative ⟨4/5, by constructor <;> norm_num⟩) h₀ h₁ false).IsPPE ↔
      25 / 46 ≤ δ) := by
  rw [grim_iff, grim_iff]
  norm_num [informative, thin]
  constructor <;> constructor <;> intro h <;> linarith

end

end GameTheoryLib.Examples.NoisyPrisonersDilemma

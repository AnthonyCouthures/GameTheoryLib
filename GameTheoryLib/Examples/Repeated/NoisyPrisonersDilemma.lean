module

public import GameTheoryLib.Examples.NormalForm.PotentialPrisonersDilemma
public import GameTheoryLib.Repeated.PublicMonitoring.BlackwellOrder
public import GameTheoryLib.Repeated.PublicMonitoring.Compact
public import GameTheoryLib.Repeated.PublicMonitoring.FolkTheorem

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Noisy public monitoring of the prisoners' dilemma

A good signal is more likely with joint effort. Grim trigger never
forgives a bad signal. The forgiving strategy forgets all but the last
signal. In either plan the bad state may be reached without a deviation.
With equally spaced binary probabilities the score bound gives a uniform
efficiency gap. Revealing one extra distinction restores the folk theorem.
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

/-- Evaluate an arbitrary function of the binary report. -/
theorem coin_eq (p : Set.Icc (0 : ℝ) 1) (f : Bool → ℝ) :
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

/-! ## Efficiency with two signals -/

private theorem deviation_gap (hs : c.p.val - c.q.val = c.q.val - c.r.val)
    (α : stage.mixedExtension.Profile) (i : Bool) (f : Bool → ℝ) :
    ((monitored c h₀ h₁).deviationLaw α i false).iConvexComb f -
      ((monitored c h₀ h₁).deviationLaw α i true).iConvexComb f =
        (c.p.val - c.q.val) * (f true - f false) := by
  rw [PublicGame.iConvexComb_deviationLaw, PublicGame.iConvexComb_deviationLaw, ← iConvexComb_sub]
  refine (iConvexComb_congr (g := fun _ => (c.p.val - c.q.val) * (f true - f false))
    ?_).trans (iConvexComb_const _ _)
  intro a _
  change (channel c (Function.update a i false)).iConvexComb f -
    (channel c (Function.update a i true)).iConvexComb f = _
  rw [channel, channel, coin_eq, coin_eq]
  cases i <;> cases ht : a true <;> cases hf : a false <;>
    simp [ht, hf] <;> linarith only [congrArg (· * (f true - f false)) hs]

private theorem effort_incentive (hs : c.p.val - c.q.val = c.q.val - c.r.val)
    {α : stage.mixedExtension.Profile} {x : Bool → Bool → ℝ} {v : Bool → ℝ}
    (he : (monitored c h₀ h₁).EnforcesTransfer α x v) (i : Bool)
    (hi : false ∈ (α i).weights.support) :
    1 ≤ (c.p.val - c.q.val) * (x true i - x false i) := by
  rw [← deviation_gap c h₀ h₁ hs α i (fun y => x y i)]
  have h := he.optimal i hi true
  change stage.expectedPayoff (deviate α i (.single true)) i + _ ≤
    stage.expectedPayoff (deviate α i (.single false)) i + _ at h
  linarith only [h, shirk α i]

private theorem total_eq (v : Bool → ℝ) : (1 : Bool → ℝ) ⬝ᵥ v = v true + v false := by
  simp [dotProduct]

/-- A uniform welfare bound for binary output, including asymmetric mixed
prescriptions. The two terms come from at most one effort and joint effort.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §8.4.3. -/
theorem binary_maxScore_le (hs : c.p.val - c.q.val = c.q.val - c.r.val)
    (hq : c.q.val < c.p.val) :
    (monitored c h₀ h₁).maxScore 1 ≤
      ((max 2 (4 - 2 * (1 - c.p.val) / (c.p.val - c.q.val)) : ℝ) : EReal) := by
  apply (monitored c h₀ h₁).maxScore_le_iff.mpr
  rintro v ⟨α, x, he, hx⟩
  rw [he.score_eq_average]
  refine (iConvexComb_mono (g := fun _ => max 2 (4 - 2 * (1 - c.p.val) /
    (c.p.val - c.q.val))) ?_).trans_eq (iConvexComb_const _ _)
  intro a ha
  by_cases h : a true = false ∧ a false = false
  · have hsupp (i : Bool) : false ∈ (α i).weights.support := by
      have hai : a i = false := by cases i <;> simp [h.1, h.2]
      rw [Finsupp.mem_support_iff, ← hai]
      rw [Finsupp.mem_support_iff, independentProduct_weights] at ha
      exact Finset.prod_ne_zero_iff.mp ha i (Finset.mem_univ _)
    have hgap : 2 / (c.p.val - c.q.val) ≤
        (1 : Bool → ℝ) ⬝ᵥ x true - (1 : Bool → ℝ) ⬝ᵥ x false := by
      rw [div_le_iff₀ (sub_pos.mpr hq), total_eq, total_eq]
      linarith only [effort_incentive c h₀ h₁ hs he true (hsupp true),
        effort_incentive c h₀ h₁ hs he false (hsupp false)]
    apply le_max_of_le_right
    change (1 : Bool → ℝ) ⬝ᵥ stage.payoff a +
      (channel c a).iConvexComb (fun y => (1 : Bool → ℝ) ⬝ᵥ x y) ≤ _
    have hp : (1 : Bool → ℝ) ⬝ᵥ stage.payoff a = 4 := by
      rw [total_eq]
      unfold stage game
      norm_num [pairPayoff, h.1, h.2]
    rw [hp, channel, ite_eq_right (by simp [h.1]), ite_eq_right (by simp [h.2]), coin_eq,
      mul_comm (2 : ℝ), mul_div_assoc]
    linarith only [hx true, mul_le_mul_of_nonneg_left hgap (sub_nonneg.mpr c.p.property.2)]
  · apply le_max_of_le_left
    have hcost : ((monitored c h₀ h₁).signal a).iConvexComb
        (fun y => (1 : Bool → ℝ) ⬝ᵥ x y) ≤ 0 :=
      (iConvexComb_mono (g := fun _ => 0) fun y _ => hx y).trans_eq (iConvexComb_const _ _)
    refine (add_le_of_nonpos_right hcost).trans ?_
    change (1 : Bool → ℝ) ⬝ᵥ stage.payoff a ≤ 2
    rw [total_eq]
    unfold stage game
    cases ht : a true <;> cases hf : a false
    · exact (h ⟨ht, hf⟩).elim
    all_goals norm_num [pairPayoff, ht, hf]

/-- Positive false-alarm probability rules out efficient total payoff at
every discount, even allowing public lotteries.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §8.4.3. -/
theorem binary_inefficiency (hs : c.p.val - c.q.val = c.q.val - c.r.val)
    (hq : c.q.val < c.p.val) (hp : c.p.val < 1) {v : Bool → ℝ}
    (hv : v ∈ (monitored c h₀ h₁).correlatedPayoffs) : v true + v false < 4 := by
  have h := ((monitored c h₀ h₁).correlatedPayoffs_subset_boundingSet hv 1).trans
    (binary_maxScore_le c h₀ h₁ hs hq)
  rw [EReal.coe_le_coe_iff, total_eq] at h
  exact h.trans_lt (max_lt (by norm_num)
    (sub_lt_self _ (div_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) (sub_pos.mpr hq))))

/-! ## Splitting bad reports -/

/-- Good-report probabilities when only success or failure is disclosed. -/
noncomputable def pooled : Noise :=
  ⟨⟨3/4, by constructor <;> norm_num⟩, ⟨1/2, by constructor <;> norm_num⟩,
    ⟨1/4, by constructor <;> norm_num⟩⟩

/-- Inspect one player uniformly. Success is anonymous and failure names
the inspected player. Even effort can fail, and even shirking can pass. -/
noncomputable def inspection : Experiment stage.Profile (Option Bool) :=
  fun a => (coin pooled.q).iConvexComb fun i =>
    (coin (if a i then pooled.r else pooled.p)).map (fun good => if good then none else some i)

/-- The repeated dilemma with three possible public reports. -/
noncomputable abbrev inspected : PublicGame Bool (Option Bool) :=
  ⟨stage.repeated δ h₀ h₁, inspection⟩

/-- Forgetting the identity on failure gives the equally spaced binary experiment. -/
theorem pooled_garbling : (channel pooled).IsGarblingOf inspection := by
  let L : Experiment (Option Bool) Bool := fun y => .single y.isNone
  refine ⟨L, ?_⟩
  funext a
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun b => ?_)
  rw [Experiment.weights_postprocess, inspection, ← iConvexComb_assoc, coin_eq,
    iConvexComb_map, iConvexComb_map, coin_eq, coin_eq]
  cases b <;> cases ht : a true <;> cases hf : a false <;>
    norm_num [channel, ht, hf, L, coin, StdSimplex.duple, pooled]

private theorem inspection_gap (α : stage.mixedExtension.Profile) (i : Bool)
    (f : Option Bool → ℝ) :
    ((inspected h₀ h₁).deviationLaw α i true).iConvexComb f -
      ((inspected h₀ h₁).deviationLaw α i false).iConvexComb f =
        (f (some i) - f none) / 4 := by
  rw [PublicGame.iConvexComb_deviationLaw, PublicGame.iConvexComb_deviationLaw, ← iConvexComb_sub]
  refine (iConvexComb_congr (g := fun _ => (f (some i) - f none) / 4)
    ?_).trans (iConvexComb_const _ _)
  intro a _
  change (inspection (Function.update a i true)).iConvexComb f -
    (inspection (Function.update a i false)).iConvexComb f = _
  simp only [inspection, ← iConvexComb_assoc, coin_eq, iConvexComb_map]
  cases i <;> simp [pooled] <;> ring

private theorem interpolate_inspection (α : stage.mixedExtension.Profile)
    (i : Bool) (u : Bool → ℝ) (f : Option Bool → ℝ)
    (hf : f (some i) - f none = 4 * (u true - u false))
    (hm : ((inspected h₀ h₁).signalLaw α).iConvexComb f = (α i).iConvexComb u) (a : Bool) :
    ((inspected h₀ h₁).deviationLaw α i a).iConvexComb f = u a := by
  let g (b : Bool) := ((inspected h₀ h₁).deviationLaw α i b).iConvexComb f
  have he (b : Bool) : g b - u b = g false - u false := by
    cases b
    · rfl
    · unfold g
      linarith only [inspection_gap h₀ h₁ α i f, hf]
  have h : (α i).iConvexComb (fun b => g b - u b) = 0 := by
    rw [iConvexComb_sub, show (α i).iConvexComb g = _ from
      (inspected h₀ h₁).average_deviationLaw α i f, hm, sub_self]
  rw [funext he, iConvexComb_const] at h
  exact sub_eq_zero.mp ((he a).trans h)

/-- The two failure labels give independent control of each player's
deviation returns, even at mixed prescriptions.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §8.4.4. -/
theorem inspection_pairwise (α : stage.mixedExtension.Profile) (i j : Bool) (hij : i ≠ j) :
    (inspected h₀ h₁).PairwiseFullRank α i j := by
  rw [PublicGame.pairwiseFullRank_iff_interpolate (D := inspected h₀ h₁) (i := i) (j := j)]
  intro u v huv
  let g : Option Bool → ℝ
    | none => 0
    | some k => if k = i then 4 * (u true - u false) else 4 * (v true - v false)
  let m := (α i).iConvexComb u - ((inspected h₀ h₁).signalLaw α).iConvexComb g
  let f y := g y + m
  have hm : ((inspected h₀ h₁).signalLaw α).iConvexComb f = (α i).iConvexComb u := by
    unfold f m
    rw [iConvexComb_add_const, add_sub_cancel]
  exact ⟨f, interpolate_inspection h₀ h₁ α i u f (by simp [f, g]) hm,
    interpolate_inspection h₀ h₁ α j v f (by simp [f, g, hij.symm]) (hm.trans huv)⟩

/-- Splitting failures restores the whole feasible, weakly individually
rational region as the intersection of maximal half-spaces. -/
theorem inspection_boundingSet : (inspected h₀ h₁).boundingSet = stage.weakMixedIR := by
  apply (inspected h₀ h₁).boundingSet_eq_weakMixedIR
  · exact (inspected h₀ h₁).fullRankAtExtremes_of_pure fun _ _ => inspection_pairwise h₀ h₁ _
  · intro i
    obtain ⟨α, ha⟩ := stage.exists_isMixedMinmax i
    exact ⟨α, (stage.isPureMinmax_mixedExtension_iff i α).mpr ⟨ha.payoff_eq, ha.best⟩,
      fun j hj => (inspection_pairwise h₀ h₁ α j i hj).individual⟩

open Filter Set
open scoped Topology

private theorem symmetric_interior {t : ℝ} (ht : 1 < t) (ht' : t < 2) :
    (fun _ => t) ∈ interior stage.weakMixedIR := by
  let a : Fin 3 → stage.Profile := ![fun _ => false, id, Bool.not]
  let w (v : Bool → ℝ) : Fin 3 → ℝ :=
    ![(v true + v false) / 2 - 1, 1 - (v true + 3 * v false) / 8,
      1 - (3 * v true + v false) / 8]
  have hw : ∀ᶠ v in 𝓝 (fun _ : Bool => t), ∀ j, 0 < w v j := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun v => w v j) := by
      fin_cases j <;> dsimp [w] <;> fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by fin_cases j <;> simp [w] <;> linarith))
  have hv : ∀ᶠ v in 𝓝 (fun _ : Bool => t), ∀ i, 0 < v i :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
      (lt_mem_nhds (zero_lt_one.trans ht))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hw, hv] with v hwv hp
  constructor
  · refine mem_convexHull_of_exists_fintype (w v) (fun j => stage.payoff (a j))
      (fun j => (hwv j).le) ?_ (fun _ => ⟨_, rfl⟩) ?_
    · simp [w, Fin.sum_univ_three]
      ring
    · funext i
      cases i <;> simp [w, a, Fin.sum_univ_three, stage, game, pairPayoff] <;> ring
  · intro i
    refine (stage.mixedMinmax_le_pureMinmax i).trans (le_trans ?_ (hp i).le)
    apply pureMinmax_le (stage.boundedPayoff_of_finite i) (fun _ => true)
    intro b
    change Bool at b
    unfold stage game
    cases i <;> cases b <;> norm_num [pairPayoff, deviate]

/-- Every common payoff strictly between one and two is eventually
sustainable with named failures and no public lottery. -/
theorem inspection_patient {t : ℝ} (ht : 1 < t) (ht' : t < 2) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (hd : 0 ≤ d) (hd' : d < 1),
      (fun _ => t) ∈ (inspected hd hd').ppePayoffs := by
  let D := inspected (δ := 0) le_rfl zero_lt_one
  apply D.eventually_mem_ppePayoffs
  rw [inspection_boundingSet]
  exact symmetric_interior ht ht'

/-- The same targets are impossible after pooling failures, even with a
public lottery and arbitrarily patient players. -/
theorem pooled_exclusion {t : ℝ} (ht : 1 < t) :
    (fun _ => t) ∉ (monitored pooled h₀ h₁).correlatedPayoffs := by
  intro hv
  have h := ((monitored pooled h₀ h₁).correlatedPayoffs_subset_boundingSet hv 1).trans
    (binary_maxScore_le pooled h₀ h₁ (by norm_num [pooled]) (by norm_num [pooled]))
  rw [EReal.coe_le_coe_iff, total_eq] at h
  norm_num [pooled] at h
  linarith

end

end GameTheoryLib.Examples.NoisyPrisonersDilemma

module

public import GameTheoryLib.Information.Experiments.Defs
public import GameTheoryLib.MathlibExtras.ConcaveEnvelope

import GameTheoryLib.Information.Experiments.Posterior
import GameTheoryLib.MathlibExtras.SmallSupport
import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Bayesian persuasion

A sender commits to an experiment about an unknown state. A receiver sees the signal and then
chooses an action. Both have the same prior and their own payoffs. The receiver chooses a best
action after every signal and, among several, the best one for the sender. Then the sender's best
expected payoff is the concave envelope of their payoff as a function of the receiver's belief.
The upper bound holds for every way to break ties.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Section I.
-/

namespace GameTheoryLib

public section

open Convexity MathlibExtras

/-- The payoffs of a sender and a receiver, for each state and each action of the receiver. -/
structure PersuasionGame (Ω A : Type*) where
  /-- Payoff of the sender, who chooses the experiment. -/
  senderPayoff : Ω → A → ℝ
  /-- Payoff of the receiver, who chooses the action. -/
  receiverPayoff : Ω → A → ℝ

namespace PersuasionGame

variable {Ω A S : Type*} (G : PersuasionGame Ω A)

/-- The action `a` maximizes the receiver's expected payoff if they believe `μ`. -/
@[expose]
def IsBestResponse (μ : StdSimplex ℝ Ω) (a : A) : Prop :=
  ∀ b, (μ.iConvexComb fun ω => G.receiverPayoff ω b) ≤ μ.iConvexComb fun ω => G.receiverPayoff ω a

/-- After every signal, the rule `δ` chooses an action that maximizes the receiver's expected
payoff. Payoffs are weighted by the probability of the signal, so signals of probability zero do not
matter. -/
@[expose]
def IsOptimalRule (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) (δ : S → A) : Prop :=
  ∀ s b, (μ.iConvexComb fun ω => (P ω).weights s * G.receiverPayoff ω b) ≤
    μ.iConvexComb fun ω => (P ω).weights s * G.receiverPayoff ω (δ s)

/-- The sender's expected payoff if the receiver observes `P` and uses the rule `δ`. -/
@[expose]
noncomputable def expectedSenderPayoff (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) (δ : S → A) : ℝ :=
  μ.iConvexComb fun ω => (P ω).iConvexComb fun s => G.senderPayoff ω (δ s)

/-- The sender's expected payoff if both believe `μ` and the receiver chooses a best action. If
there are several, the receiver chooses the best one for the sender. -/
@[expose]
noncomputable def senderValue (μ : StdSimplex ℝ Ω) : ℝ :=
  ⨆ a : {a // G.IsBestResponse μ a}, μ.iConvexComb fun ω => G.senderPayoff ω a

/-- The receiver can be told what to do. If they use the rule `δ`, announce its action instead of
the signal. Then it is optimal to follow the announcement, and the sender's payoff is the same.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1. -/
theorem IsOptimalRule.postprocess {G : PersuasionGame Ω A} {μ : StdSimplex ℝ Ω}
    {P : Experiment Ω S} {δ : S → A} (hδ : G.IsOptimalRule μ P δ) :
    G.IsOptimalRule μ (P.postprocess (.deterministic δ)) id := by
  classical
  have key (a : A) (f : Ω → ℝ) :
      (μ.iConvexComb fun ω => (P.postprocess (.deterministic δ) ω).weights a * f ω) =
        ∑ s ∈ (μ.iConvexComb P).weights.support with δ s = a,
          μ.iConvexComb fun ω => (P ω).weights s * f ω := by
    have h (ω : Ω) : (P.postprocess (.deterministic δ) ω).weights a * f ω =
        (P ω).iConvexComb fun s => if δ s = a then f ω else 0 := by
      rw [Experiment.postprocess, ← iConvexComb_ite, ← iConvexComb_assoc]
      simp only [Experiment.deterministic, iConvexComb_single]
    simp_rw [h]
    rw [Experiment.iConvexComb_iConvexComb_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  intro a b
  rw [key, key]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [id, ← (Finset.mem_filter.mp hs).2]
  exact hδ s b

/-- Announcing the action gives the sender the same expected payoff. -/
theorem expectedSenderPayoff_postprocess (μ : StdSimplex ℝ Ω) (P : Experiment Ω S) (δ : S → A) :
    G.expectedSenderPayoff μ (P.postprocess (.deterministic δ)) id =
      G.expectedSenderPayoff μ P δ := by
  refine iConvexComb_congr fun ω _ => ?_
  rw [Experiment.postprocess, ← iConvexComb_assoc]
  simp [Experiment.deterministic]

variable [Finite A]

/-- The receiver has a best action for every belief. -/
theorem exists_isBestResponse [Nonempty A] (μ : StdSimplex ℝ Ω) : ∃ a, G.IsBestResponse μ a :=
  Finite.exists_max fun a => μ.iConvexComb fun ω => G.receiverPayoff ω a

/-- Every best action of the receiver gives the sender at most their value at this belief. -/
theorem iConvexComb_le_senderValue {μ : StdSimplex ℝ Ω} {a : A} (ha : G.IsBestResponse μ a) :
    (μ.iConvexComb fun ω => G.senderPayoff ω a) ≤ G.senderValue μ :=
  le_ciSup (f := fun a : {a // G.IsBestResponse μ a} => μ.iConvexComb fun ω => G.senderPayoff ω a)
    (Set.finite_range _).bddAbove ⟨a, ha⟩

/-- Some best action of the receiver gives the sender their value at this belief. -/
theorem exists_isBestResponse_eq_senderValue [Nonempty A] (μ : StdSimplex ℝ Ω) :
    ∃ a, G.IsBestResponse μ a ∧ (μ.iConvexComb fun ω => G.senderPayoff ω a) = G.senderValue μ := by
  obtain ⟨a₀, ha₀⟩ := G.exists_isBestResponse μ
  have : Nonempty {a // G.IsBestResponse μ a} := ⟨⟨a₀, ha₀⟩⟩
  obtain ⟨a, ha⟩ := exists_eq_ciSup_of_finite
    (f := fun a : {a // G.IsBestResponse μ a} => μ.iConvexComb fun ω => G.senderPayoff ω a)
  exact ⟨a, a.2, ha⟩

/-- The sender's value is a bounded function of the belief. -/
theorem bddAbove_range_senderValue [Finite Ω] [Nonempty A] :
    BddAbove (Set.range G.senderValue) := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun x : Ω × A => G.senderPayoff x.1 x.2).bddAbove
  refine ⟨C, ?_⟩
  rintro _ ⟨μ, rfl⟩
  obtain ⟨a, -, ha⟩ := G.exists_isBestResponse_eq_senderValue μ
  rw [← ha]
  calc (μ.iConvexComb fun ω => G.senderPayoff ω a) ≤ μ.iConvexComb fun _ => C :=
        iConvexComb_mono fun ω _ => hC ⟨(ω, a), rfl⟩
    _ = C := iConvexComb_const μ C

/-- No experiment gives the sender more than the concave envelope of their value.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Corollary 2. -/
theorem expectedSenderPayoff_le [Finite Ω] [Nonempty A] {μ : StdSimplex ℝ Ω}
    {P : Experiment Ω S} {δ : S → A} (hδ : G.IsOptimalRule μ P δ) :
    G.expectedSenderPayoff μ P δ ≤ concaveEnvelope G.senderValue μ := by
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ P
  have h := iConvexComb_le_concaveEnvelope G.bddAbove_range_senderValue ((μ.iConvexComb P).map q)
  rw [show ((μ.iConvexComb P).map q).sConvexComb = μ from hq.iConvexComb_eq, iConvexComb_map] at h
  refine le_trans ?_ h
  rw [expectedSenderPayoff, ← hq.iConvexComb_iConvexComb fun ω s => G.senderPayoff ω (δ s)]
  refine iConvexComb_mono fun s hs => G.iConvexComb_le_senderValue fun b => ?_
  have hpos := ((μ.iConvexComb P).weights_nonneg s).lt_of_ne' (Finsupp.mem_support_iff.mp hs)
  refine le_of_mul_le_mul_left ?_ hpos
  rw [hq, hq]
  exact hδ s b

variable [Finite Ω] [Nonempty A]

/-- Among the experiments whose signals are recommendations that the receiver follows, one is the
best for the sender. -/
private theorem exists_isOptimalRule_forall_le (μ : StdSimplex ℝ Ω) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧ ∀ Q : Experiment Ω A, G.IsOptimalRule μ Q id →
      G.expectedSenderPayoff μ Q id ≤ G.expectedSenderPayoff μ P id := by
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite A
  let K : Set (Ω → StdSimplex ℝ A) := {P | G.IsOptimalRule μ P id}
  have hw (ω : Ω) (a : A) : Continuous fun P : Ω → StdSimplex ℝ A => (P ω).weights a :=
    (StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply ω)
  have hK : IsClosed K := by
    simp only [K, IsOptimalRule, Set.ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    simp only [iConvexComb_eq_univ_sum μ]
    exact isClosed_le
      (continuous_finsetSum _ fun ω _ => continuous_const.mul ((hw ω a).mul continuous_const))
      (continuous_finsetSum _ fun ω _ => continuous_const.mul ((hw ω a).mul continuous_const))
  have hne : K.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := G.exists_isBestResponse μ
    refine ⟨fun _ => .single a₀, fun a b => ?_⟩
    simp only [iConvexComb_const_mul]
    by_cases h : a = a₀
    · subst h
      exact mul_le_mul_of_nonneg_left (ha₀ b) (StdSimplex.weights_nonneg _)
    · simp [Ne.symm h]
  have hcont : Continuous fun P : Ω → StdSimplex ℝ A => G.expectedSenderPayoff μ P id := by
    simp only [expectedSenderPayoff, iConvexComb_eq_univ_sum]
    exact continuous_finsetSum _ fun ω _ => continuous_const.mul
      (continuous_finsetSum _ fun a _ => (hw ω a).mul continuous_const)
  obtain ⟨P, hP, hmax⟩ := hK.isCompact.exists_isMaxOn hne hcont.continuousOn
  exact ⟨P, hP, fun Q hQ => hmax hQ⟩

/-- Some experiment gives the sender the concave envelope of their value at the prior. -/
private theorem exists_expectedSenderPayoff_eq_aux (μ : StdSimplex ℝ Ω) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.expectedSenderPayoff μ P id = concaveEnvelope G.senderValue μ := by
  classical
  obtain ⟨P, hP, hmax⟩ := G.exists_isOptimalRule_forall_le μ
  refine ⟨P, hP, (G.expectedSenderPayoff_le hP).antisymm ?_⟩
  have : Nonempty {τ : StdSimplex ℝ (StdSimplex ℝ Ω) // τ.sConvexComb = μ} :=
    ⟨⟨.single μ, sConvexComb_single μ⟩⟩
  refine ciSup_le ?_
  rintro ⟨τ, rfl⟩
  choose δ hδ hval using G.exists_isBestResponse_eq_senderValue
  obtain ⟨Q, hlaw, hQ⟩ := Experiment.exists_isPosterior_id τ
  have hrule : G.IsOptimalRule τ.sConvexComb Q δ := fun q b => by
    rw [← hQ, ← hQ]
    exact mul_le_mul_of_nonneg_left (hδ q b) (StdSimplex.weights_nonneg _)
  calc τ.iConvexComb G.senderValue = G.expectedSenderPayoff τ.sConvexComb Q δ := by
        rw [expectedSenderPayoff, ← hQ.iConvexComb_iConvexComb fun ω q => G.senderPayoff ω (δ q),
          hlaw]
        simp only [id, hval]
    _ = _ := (G.expectedSenderPayoff_postprocess _ Q δ).symm
    _ ≤ _ := hmax _ hrule.postprocess

omit [Nonempty A] in
/-- An experiment whose signals are recommendations can be replaced by one that is at least as good
for the sender and recommends at most as many actions as there are states. -/
private theorem exists_ncard_le {μ : StdSimplex ℝ Ω} {P : Experiment Ω A}
    (hP : G.IsOptimalRule μ P id) : ∃ Q : Experiment Ω A, G.IsOptimalRule μ Q id ∧
      G.expectedSenderPayoff μ P id ≤ G.expectedSenderPayoff μ Q id ∧
      {a | ∃ ω, (Q ω).weights a ≠ 0}.ncard ≤ Nat.card Ω := by
  classical
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite A
  let x (a : A) (ω : Ω) : ℝ := μ.weights ω * (P ω).weights a
  have hx (a : A) (ω : Ω) : 0 ≤ x a ω := mul_nonneg (μ.weights_nonneg ω) ((P ω).weights_nonneg a)
  let φ : (Ω → ℝ) →ₗ[ℝ] ℝ := ∑ ω, LinearMap.proj ω
  have hφ (a : A) : φ (x a) = ∑ ω, x a ω := by simp [φ]
  -- Keep the probabilities of the actions in the same proportions, but use fewer actions.
  obtain ⟨w, hw, hw₀, hwx, hwv, hcard⟩ := exists_ncard_support_le x φ
    (fun a => ∑ ω, x a ω * G.senderPayoff ω a) (w := fun a => if x a = 0 then 0 else 1)
    (fun a => by split_ifs <;> norm_num) fun a ha => by
      have ha' : x a ≠ 0 := by simpa using ha
      obtain ⟨ω, hω⟩ := Function.ne_iff.mp ha'
      rw [hφ]
      exact Finset.sum_pos' (fun ω _ => hx a ω) ⟨ω, Finset.mem_univ ω, (hx a ω).lt_of_ne' hω⟩
  have hrow (ω : Ω) (hω : μ.weights ω ≠ 0) : (P ω).iConvexComb w = 1 := by
    have h := congrFun hwx ω
    have h₁ (a : A) : (if x a = 0 then (0 : ℝ) else 1) * x a ω = x a ω := by
      split_ifs with ha
      · simp [ha]
      · exact one_mul _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h₁] at h
    have h₂ : ∑ a, x a ω = μ.weights ω := by
      simp only [x, ← Finset.mul_sum]
      simp
    refine mul_left_cancel₀ hω ?_
    rw [mul_one, iConvexComb_eq_univ_sum, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (h.trans h₂)
    simp only [x]
    ring
  have hrows (ω : Ω) (hω : μ.weights ω ≠ 0) :
      ∃ q : StdSimplex ℝ A, ∀ a, q.weights a = w a * (P ω).weights a := by
    obtain ⟨q, hq⟩ := exists_mul_iConvexComb_eq (P ω) hw
    refine ⟨q, fun a => ?_⟩
    have h := hq fun b => if b = a then 1 else 0
    have h₁ : (fun b => w b * if b = a then 1 else 0) = fun b => if b = a then w a else 0 := by
      ext b
      split_ifs with hb <;> simp [hb]
    rw [hrow ω hω, one_mul, iConvexComb_ite, mul_one, h₁, iConvexComb_ite, mul_comm] at h
    exact h
  -- States of probability zero copy the recommendations of another state.
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, μ.weights ω ≠ 0 := by
    by_contra! h
    have := iConvexComb_const μ (1 : ℝ)
    rw [iConvexComb_eq_univ_sum] at this
    simp [h] at this
  have hrows' (ω : Ω) : ∃ q : StdSimplex ℝ A, (∀ a, q.weights a ≠ 0 → w a ≠ 0) ∧
      ∀ a, μ.weights ω * q.weights a = w a * x a ω := by
    by_cases hω : μ.weights ω = 0
    · obtain ⟨q, hq⟩ := hrows ω₀ hω₀
      exact ⟨q, fun a ha => left_ne_zero_of_mul (hq a ▸ ha), fun a => by simp [x, hω]⟩
    · obtain ⟨q, hq⟩ := hrows ω hω
      refine ⟨q, fun a ha => left_ne_zero_of_mul (hq a ▸ ha), fun a => ?_⟩
      rw [hq, mul_left_comm]
  choose Q hQ₀ hQ using hrows'
  have key (a : A) (f : Ω → ℝ) : (μ.iConvexComb fun ω => (Q ω).weights a * f ω) =
      w a * ∑ ω, x a ω * f ω := by
    rw [iConvexComb_eq_univ_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ω _ => by rw [← mul_assoc, hQ, mul_assoc]
  have hsum (R : Experiment Ω A) : G.expectedSenderPayoff μ R id =
      ∑ a, μ.iConvexComb fun ω => (R ω).weights a * G.senderPayoff ω a := by
    rw [← iConvexComb_finsetSum, expectedSenderPayoff]
    exact iConvexComb_congr fun ω _ => iConvexComb_eq_univ_sum _ _
  refine ⟨Q, fun a b => ?_, ?_, ?_⟩
  · have h := hP a b
    simp only [iConvexComb_eq_univ_sum μ, ← mul_assoc] at h
    rw [key, key]
    exact mul_le_mul_of_nonneg_left h (hw a)
  · rw [hsum, hsum]
    simp_rw [key]
    refine le_trans (Finset.sum_congr rfl fun a _ => ?_).le hwv
    split_ifs with ha
    · rw [zero_mul, iConvexComb_eq_univ_sum]
      refine Finset.sum_eq_zero fun ω _ => ?_
      rw [← mul_assoc]
      exact mul_eq_zero_of_left (congrFun ha ω) _
    · rw [one_mul, iConvexComb_eq_univ_sum]
      exact Finset.sum_congr rfl fun ω _ => (mul_assoc _ _ _).symm
  · refine (Set.ncard_le_ncard ?_).trans (hcard.trans_eq ?_)
    · rintro a ⟨ω, hω⟩
      exact hQ₀ ω a hω
    · rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- **Optimal persuasion.** Some experiment gives the sender the concave envelope of their value at
the prior. Its signals are recommended actions, and it is optimal for the receiver to follow them.
It recommends at most as many actions as there are states.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Proposition 1 and Corollary 2. The
bound by the number of states is not in the printed article. -/
theorem exists_expectedSenderPayoff_eq (μ : StdSimplex ℝ Ω) :
    ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.expectedSenderPayoff μ P id = concaveEnvelope G.senderValue μ ∧
      {a | ∃ ω, (P ω).weights a ≠ 0}.ncard ≤ Nat.card Ω := by
  obtain ⟨P, hP, hval⟩ := G.exists_expectedSenderPayoff_eq_aux μ
  obtain ⟨Q, hQ, hle, hcard⟩ := G.exists_ncard_le hP
  exact ⟨Q, hQ, (G.expectedSenderPayoff_le hQ).antisymm (hval ▸ hle), hcard⟩

/-- The sender gains from some experiment if and only if the concave envelope of their value lies
above the value at the prior.

Reference: Kamenica & Gentzkow, *Bayesian Persuasion* (2011), Corollary 2. -/
theorem exists_senderValue_lt_iff (μ : StdSimplex ℝ Ω) :
    (∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
      G.senderValue μ < G.expectedSenderPayoff μ P id) ↔
      G.senderValue μ < concaveEnvelope G.senderValue μ := by
  refine ⟨fun ⟨P, hP, h⟩ => h.trans_le (G.expectedSenderPayoff_le hP), fun h => ?_⟩
  obtain ⟨P, hP, hval, -⟩ := G.exists_expectedSenderPayoff_eq μ
  exact ⟨P, hP, hval ▸ h⟩

end PersuasionGame

end

end GameTheoryLib

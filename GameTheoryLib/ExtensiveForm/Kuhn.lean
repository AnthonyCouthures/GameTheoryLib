module

public import GameTheoryLib.ExtensiveForm.Behavioral
public import GameTheoryLib.ExtensiveForm.PerfectRecall
public import GameTheoryLib.MathlibExtras.StdSimplex

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kuhn's theorem

A lottery on complete plans and a behavioral strategy of one player are
compared through the probability that the player's own choices follow a
terminal history. If these agree on every history, the two strategies give
the same terminal law against all strategies of the other players.

Without absent-mindedness the product law of a behavioral strategy is
equivalent to it. With perfect recall, conditioning a lottery on the plans
that do not exclude an information set gives an equivalent behavioral
strategy, with a free choice wherever these plans have probability zero.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity

universe u v w

variable {N : Type u}

namespace InformationSets

variable (I : InformationSets.{u, v, w} N)

/-- The lottery on complete plans that draws an action at every information
set independently from a behavioral strategy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.11. -/
noncomputable def mixedOfBehavioral {i : N} (β : I.BehavioralStrategy i) :
    MixedStrategy (I.Strategy i) :=
  letI := Fintype.ofFinite (I.label i)
  letI := Classical.decEq (I.label i)
  independentProduct β

/-- A plan has the product of the local probabilities of its actions. -/
theorem mixedOfBehavioral_weights {i : N} [inst : Fintype (I.label i)]
    (β : I.BehavioralStrategy i) (s : I.Strategy i) :
    (I.mixedOfBehavioral β).weights s = ∏ h, (β h).weights (s h) := by
  rw [Subsingleton.elim inst (Fintype.ofFinite _)]
  rfl

private theorem indicator_inter_choice {i : N} (A : Set (I.Strategy i)) (k : I.label i)
    (a : I.action i k) (g : I.Strategy i → ℝ) :
    (A ∩ {s | s k = a}).indicator g =
      A.indicator fun s => (I.toBehavioral s k).weights a * g s := by
  classical
  funext s
  by_cases hs : s ∈ A <;> by_cases hk : s k = a <;>
    simp [Set.indicator, hs, hk, toBehavioral]

end InformationSets

namespace GameTree

variable [DecidableEq N] {I : InformationSets.{u, v, w} N} {i : N}

/-- A lottery on complete plans and a behavioral strategy of player `i` are
equivalent when they follow every terminal history with the same probability.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 6.5 and §6.2.2. -/
def RealizationEquivalent (t : GameTree I) (i : N) (μ : MixedStrategy (I.Strategy i))
    (β : I.BehavioralStrategy i) : Prop :=
  ∀ z, (μ.iConvexComb fun s => t.realization i (I.toBehavioral s) z) = t.realization i β z

/-- Equivalent strategies of one player give the same terminal law against
every behavioral profile of the others, in particular against pure plans.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 6.5. -/
theorem RealizationEquivalent.behavioralOutcome_update {t : GameTree I}
    {μ : MixedStrategy (I.Strategy i)} {β : I.BehavioralStrategy i}
    (h : t.RealizationEquivalent i μ β) (b : I.BehavioralProfile) :
    t.behavioralOutcome (Function.update b i β) =
      μ.iConvexComb fun s => t.behavioralOutcome (Function.update b i (I.toBehavioral s)) := by
  ext z
  obtain ⟨c, hc⟩ := t.exists_behavioralOutcome_update_weights b i z
  rw [weights_iConvexComb_apply, hc, ← h z, ← iConvexComb_const_mul]
  exact congrArg μ.iConvexComb (funext fun s => (hc _).symm)

/-- Without absent-mindedness, drawing a complete plan from the product law
of a behavioral strategy is equivalent to randomizing locally.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.11. -/
theorem realizationEquivalent_mixedOfBehavioral {t : GameTree I}
    (ht : t.NoAbsentMindedness i) (β : I.BehavioralStrategy i) :
    t.RealizationEquivalent i (I.mixedOfBehavioral β) β := by
  induction t with
  | terminal u => exact fun z => iConvexComb_const _ _
  | chance p next ih =>
    rintro ⟨c, z⟩
    exact ih c (ht c) z
  | decision j k next ih =>
    rintro ⟨a, z⟩
    obtain ⟨hk, ha⟩ := ht a
    simp only [realization_decision]
    by_cases hj : j = i
    · subst hj
      simp only [I.localWeight_self]
      rw [← ih a ha z, ← iConvexComb_weights_single (β k) a]
      let := Fintype.ofFinite (I.label j)
      let := Classical.decEq (I.label j)
      refine iConvexComb_independentProduct_mul β k
        (fun x => (StdSimplex.single (R := ℝ) x).weights a) _ fun s x => ?_
      refine realization_congr _ (fun h hh => ?_) z
      have hne : h ≠ k := fun hhk => hk rfl (hhk ▸ hh)
      exact congrArg StdSimplex.single (Function.update_of_ne hne x s)
    · simp only [I.localWeight_of_ne hj, one_mul]
      exact ih a ha z

private theorem conditional_aux {μ : MixedStrategy (I.Strategy i)} {β : I.BehavioralStrategy i}
    (R : I.label i → Set (I.Strategy i))
    (hβ : ∀ h a, eventWeight μ (R h) * (β h).weights a = eventWeight μ (R h ∩ {s | s h = a}))
    (t : GameTree I) (e : List (I.Move i))
    (hR : ∀ h e', t.Experience i h e e' → I.agreeing e' = R h) (z : t.Leaf) :
    eventWeight μ (I.agreeing e) * t.realization i β z =
      μ.iConvexComb ((I.agreeing e).indicator fun s => t.realization i (I.toBehavioral s) z) := by
  induction t generalizing e with
  | terminal u => exact mul_one _
  | chance p next ih =>
    obtain ⟨c, z⟩ := z
    exact ih c e (fun h e' he => hR h e' ⟨c, he⟩) z
  | decision j k next ih =>
    obtain ⟨a, z⟩ := z
    have hchild := ih a (I.record i k a e) (fun h e' he => hR h e' (Or.inr ⟨a, he⟩)) z
    simp only [realization_decision]
    by_cases hj : j = i
    · subst hj
      rw [I.record_self, I.agreeing_append_singleton] at hchild
      simp only [I.localWeight_self]
      rw [← I.indicator_inter_choice, ← hchild, ← mul_assoc]
      congr 1
      rw [hR k e (Or.inl ⟨rfl, rfl⟩)]
      exact hβ k a
    · rw [I.record_of_ne hj] at hchild
      simpa only [I.localWeight_of_ne hj, one_mul] using hchild

/-- With perfect recall, a behavioral strategy that agrees at every
information set with the conditional law of the action given the plans that do
not exclude it is equivalent to the lottery. The condition is void where these
plans have probability zero, so the choice there is free.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.15. -/
theorem PerfectRecall.realizationEquivalent {t : GameTree I} (ht : t.PerfectRecall i)
    {μ : MixedStrategy (I.Strategy i)} {β : I.BehavioralStrategy i}
    (hβ : ∀ h a, eventWeight μ (t.reaching i h) * (β h).weights a =
      eventWeight μ (t.reaching i h ∩ {s | s h = a})) :
    t.RealizationEquivalent i μ β := by
  intro z
  have h := conditional_aux (t.reaching i) hβ t [] (fun _ _ he => (ht.reaching_eq he).symm) z
  rw [I.agreeing_nil, eventWeight_univ, one_mul, Set.indicator_univ] at h
  exact h.symm

/-- The behavioral strategy that draws each action from the lottery
conditioned on the plans that do not exclude the information set. Where these
plans have probability zero it uses the unconditioned lottery.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.15. -/
noncomputable def conditionalBehavioral (t : GameTree I) (μ : MixedStrategy (I.Strategy i)) :
    I.BehavioralStrategy i :=
  fun h => (condOn μ (t.reaching i h)).iConvexComb fun s => I.toBehavioral s h

/-- The conditional behavioral strategy satisfies the product rule at every
information set, including those of probability zero. -/
theorem eventWeight_mul_conditionalBehavioral (t : GameTree I)
    (μ : MixedStrategy (I.Strategy i)) (h : I.label i) (a : I.action i h) :
    eventWeight μ (t.reaching i h) * (t.conditionalBehavioral μ h).weights a =
      eventWeight μ (t.reaching i h ∩ {s | s h = a}) := by
  rw [conditionalBehavioral, weights_iConvexComb_apply, eventWeight_mul_iConvexComb_condOn,
    eventWeight, I.indicator_inter_choice]
  simp only [mul_one]

/-- At an information set of positive probability the local lottery is the
conditional probability of the action. -/
theorem conditionalBehavioral_weights (t : GameTree I) (μ : MixedStrategy (I.Strategy i))
    (h : I.label i) (a : I.action i h) (hμ : eventWeight μ (t.reaching i h) ≠ 0) :
    (t.conditionalBehavioral μ h).weights a =
      eventWeight μ (t.reaching i h ∩ {s | s h = a}) / eventWeight μ (t.reaching i h) :=
  eq_div_of_mul_eq hμ ((mul_comm _ _).trans (t.eventWeight_mul_conditionalBehavioral μ h a))

/-- With perfect recall, conditioning a lottery on complete plans at each
information set gives an equivalent behavioral strategy.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.15. -/
theorem PerfectRecall.realizationEquivalent_conditionalBehavioral {t : GameTree I}
    (ht : t.PerfectRecall i) (μ : MixedStrategy (I.Strategy i)) :
    t.RealizationEquivalent i μ (t.conditionalBehavioral μ) :=
  ht.realizationEquivalent (t.eventWeight_mul_conditionalBehavioral μ)

end GameTree

namespace ExtensiveGame

variable [DecidableEq N] (G : ExtensiveGame N)

/-- A lottery on complete plans and a behavioral strategy of player `i`
follow every terminal history with the same probability.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 6.5 and §6.2.2. -/
abbrev RealizationEquivalent (i : N) (μ : MixedStrategy (G.Strategy i))
    (β : G.BehavioralStrategy i) : Prop :=
  G.tree.RealizationEquivalent i μ β

/-- **Kuhn's theorem.** For a player with perfect recall, every lottery on
complete plans has an equivalent behavioral strategy and every behavioral
strategy has an equivalent lottery on complete plans.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorems 6.11 and 6.15. -/
theorem kuhn {i : N} (hi : G.PerfectRecall i) :
    (∀ μ : MixedStrategy (G.Strategy i), ∃ β, G.RealizationEquivalent i μ β) ∧
      ∀ β : G.BehavioralStrategy i, ∃ μ, G.RealizationEquivalent i μ β :=
  ⟨fun μ => ⟨_, hi.realizationEquivalent_conditionalBehavioral μ⟩,
    fun β => ⟨_, GameTree.realizationEquivalent_mixedOfBehavioral hi.noAbsentMindedness β⟩⟩

variable [Fintype N]

/-- Independent lotteries on complete plans give a terminal history nature's
weight times every player's probability of following it. -/
theorem mixedOutcome_weights_eq_prod (μ : G.MixedProfile) (z : G.Leaf) :
    (G.mixedOutcome μ).weights z =
      G.tree.chanceWeight z *
        ∏ i, (μ i).iConvexComb fun s => G.tree.realization i (G.info.toBehavioral s) z := by
  rw [mixedOutcome, weights_iConvexComb_apply, iConvexComb_independentProduct]
  simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← G.behavioralOutcome_toBehavioral s, GameTree.behavioralOutcome_weights,
    Finset.prod_mul_distrib]
  exact mul_left_comm _ _ _

/-- If every player's behavioral strategy is equivalent to their lottery on
complete plans, both profiles have the same terminal law. -/
theorem behavioralOutcome_eq_mixedOutcome {μ : G.MixedProfile} {b : G.BehavioralProfile}
    (h : ∀ i, G.RealizationEquivalent i (μ i) (b i)) :
    G.behavioralOutcome b = G.mixedOutcome μ := by
  ext z
  rw [G.mixedOutcome_weights_eq_prod, GameTree.behavioralOutcome_weights]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => (h i z).symm)

/-- In a game of perfect recall every profile of independent lotteries on
complete plans has the terminal law of a behavioral profile.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.15. -/
theorem exists_behavioralOutcome_eq_mixedOutcome (hG : ∀ i, G.PerfectRecall i)
    (μ : G.MixedProfile) : ∃ b : G.BehavioralProfile, G.behavioralOutcome b = G.mixedOutcome μ :=
  ⟨fun i => G.tree.conditionalBehavioral (μ i), G.behavioralOutcome_eq_mixedOutcome fun i =>
    (hG i).realizationEquivalent_conditionalBehavioral (μ i)⟩

/-- Without absent-mindedness the product laws of a behavioral profile have
its terminal law.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.11. -/
theorem mixedOutcome_mixedOfBehavioral (hG : ∀ i, G.NoAbsentMindedness i)
    (b : G.BehavioralProfile) :
    G.mixedOutcome (fun i => G.info.mixedOfBehavioral (b i)) = G.behavioralOutcome b :=
  (G.behavioralOutcome_eq_mixedOutcome fun i =>
    GameTree.realizationEquivalent_mixedOfBehavioral (hG i) (b i)).symm

/-- In a game of perfect recall every payoff vector of the mixed extension
of the strategic form is the expected payoff of a behavioral profile.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 6.7 and Theorem 6.15. -/
theorem exists_behavioral_payoff_eq (hG : ∀ i, G.PerfectRecall i) (μ : G.MixedProfile) :
    ∃ b : G.BehavioralProfile, ∀ i,
      ((G.behavioralOutcome b).iConvexComb fun z => G.tree.payoff z i) =
        G.toNormalForm.mixedExtension.payoff μ i := by
  obtain ⟨b, hb⟩ := G.exists_behavioralOutcome_eq_mixedOutcome hG μ
  exact ⟨b, fun i => by rw [hb, G.mixedExtension_payoff]⟩

end ExtensiveGame

end

end GameTheoryLib

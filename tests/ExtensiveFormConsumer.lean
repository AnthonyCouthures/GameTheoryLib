import GameTheoryLib.ExtensiveForm

open GameTheoryLib Convexity

section Reduction

variable {N : Type*} (G : ExtensiveGame N) (s : G.Profile) (i : N)

example : Finite (G.Strategy i) := inferInstance
example : Nonempty (G.Strategy i) := inferInstance
example : Finite G.Leaf := inferInstance

example : G.toNormalForm.payoff s i = (G.outcome s).iConvexComb (fun z => G.tree.payoff z i) :=
  (G.toNormalForm_payoff s i).trans (G.tree.expectedPayoff_eq s i)

example [Fintype G.Leaf] :
    G.toNormalForm.payoff s i = ∑ z : G.Leaf, (G.outcome s).weights z * G.tree.payoff z i :=
  G.toNormalForm_payoff_eq_sum s i

variable [DecidableEq N]

example : G.IsNashEquilibrium s ↔ G.toNormalForm.IsNashEquilibrium s :=
  G.isNashEquilibrium_iff s

variable [Fintype N] (μ ν : G.MixedProfile)

example : Finite G.Profile := inferInstance

example [Fintype G.Profile] (z : G.Leaf) :
    (G.mixedOutcome μ).weights z =
      ∑ a : G.Profile, (∏ j, (μ j).weights (a j)) * (G.outcome a).weights z :=
  G.mixedOutcome_weights μ z

example (f : G.Leaf → ℝ) :
    (G.mixedOutcome μ).iConvexComb f =
      ∑ a ∈ Fintype.piFinset (fun j => (μ j).weights.support),
        (∏ j, (μ j).weights (a j)) * (G.outcome a).iConvexComb f :=
  G.mixedOutcome_expectation μ f

example : G.toNormalForm.expectedPayoff μ i =
    (G.mixedOutcome μ).iConvexComb (fun z => G.tree.payoff z i) :=
  G.mixedExtension_payoff μ i

example [Fintype G.Leaf] :
    G.toNormalForm.mixedExtension.payoff μ i =
      ∑ z : G.Leaf, (G.mixedOutcome μ).weights z * G.tree.payoff z i :=
  G.mixedExtension_payoff_eq_sum μ i

example (h : G.mixedOutcome μ = G.mixedOutcome ν) :
    G.toNormalForm.expectedPayoff μ i = G.toNormalForm.expectedPayoff ν i :=
  congrFun (G.mixedExtension_payoff_eq_of_mixedOutcome_eq h) i

example : G.IsMixedNashEquilibrium μ ↔ G.toNormalForm.mixedExtension.IsNashEquilibrium μ :=
  G.isMixedNashEquilibrium_iff μ

example (hn : G.IsMixedNashEquilibrium μ) {a : G.Strategy i} (ha : a ∈ (μ i).weights.support)
    (b : G.Strategy i) :
    (G.mixedOutcome (Function.update μ i (.single b))).iConvexComb
        (fun z => G.tree.payoff z i) ≤
      (G.mixedOutcome (Function.update μ i (.single a))).iConvexComb
        (fun z => G.tree.payoff z i) :=
  (G.isMixedNashEquilibrium_iff_support μ).mp hn i a ha b

example : G.mixedOutcome (fun j => .single (s j)) = G.outcome s :=
  G.mixedOutcome_single s

example (h : G.toNormalForm.IsNashEquilibrium s) :
    G.IsMixedNashEquilibrium (fun j => .single (s j)) :=
  (G.isMixedNashEquilibrium_single_iff s).mpr ((G.isNashEquilibrium_iff s).mpr h)

end Reduction

section Kuhn

variable {N : Type*} [DecidableEq N] (G : ExtensiveGame N) (i : N)

example (s : G.Profile) : G.behavioralOutcome (fun j => G.info.toBehavioral (s j)) = G.outcome s :=
  G.behavioralOutcome_toBehavioral s

example (hi : G.PerfectRecall i) : G.NoAbsentMindedness i := hi.noAbsentMindedness

-- A lottery on plans can be replaced by local randomization against any opponents.
example (hi : G.PerfectRecall i) (μ : MixedStrategy (G.Strategy i)) :
    ∃ β : G.BehavioralStrategy i, ∀ b : G.BehavioralProfile,
      G.behavioralOutcome (Function.update b i β) =
        μ.iConvexComb fun s =>
          G.behavioralOutcome (Function.update b i (G.info.toBehavioral s)) :=
  ((G.kuhn hi).1 μ).imp fun _ h => h.behavioralOutcome_update

-- The converse only needs each information set to be met at most once.
example (hi : G.NoAbsentMindedness i) (β : G.BehavioralStrategy i) (b : G.BehavioralProfile) :
    G.behavioralOutcome (Function.update b i β) =
      (G.info.mixedOfBehavioral β).iConvexComb fun s =>
        G.behavioralOutcome (Function.update b i (G.info.toBehavioral s)) :=
  (GameTree.realizationEquivalent_mixedOfBehavioral hi β).behavioralOutcome_update b

example [Fintype (G.info.label i)] (β : G.BehavioralStrategy i) (s : G.Strategy i) :
    (G.info.mixedOfBehavioral β).weights s = ∏ h, (β h).weights (s h) :=
  G.info.mixedOfBehavioral_weights β s

-- The product rule leaves the lottery free where the plans reaching `h` have weight zero.
example (hi : G.PerfectRecall i) (μ : MixedStrategy (G.Strategy i)) (β : G.BehavioralStrategy i)
    (hβ : ∀ h a, eventWeight μ (G.tree.reaching i h) * (β h).weights a =
      eventWeight μ (G.tree.reaching i h ∩ {s | s h = a})) :
    G.RealizationEquivalent i μ β :=
  hi.realizationEquivalent hβ

example (μ : MixedStrategy (G.Strategy i)) (h : G.info.label i) (a : G.info.action i h)
    (hμ : eventWeight μ (G.tree.reaching i h) ≠ 0) :
    (G.tree.conditionalBehavioral μ h).weights a =
      eventWeight μ (G.tree.reaching i h ∩ {s | s h = a}) / eventWeight μ (G.tree.reaching i h) :=
  G.tree.conditionalBehavioral_weights μ h a hμ

variable [Fintype N]

example (b : G.BehavioralProfile) (z : G.Leaf) :
    (G.behavioralOutcome b).weights z =
      G.tree.chanceWeight z * ∏ j, G.tree.realization j (b j) z :=
  G.tree.behavioralOutcome_weights b z

example (hG : ∀ j, G.PerfectRecall j) (μ : G.MixedProfile) :
    ∃ b : G.BehavioralProfile, G.behavioralOutcome b = G.mixedOutcome μ :=
  G.exists_behavioralOutcome_eq_mixedOutcome hG μ

example (hG : ∀ j, G.NoAbsentMindedness j) (b : G.BehavioralProfile) :
    G.mixedOutcome (fun j => G.info.mixedOfBehavioral (b j)) = G.behavioralOutcome b :=
  G.mixedOutcome_mixedOfBehavioral hG b

example (hG : ∀ j, G.PerfectRecall j) (μ : G.MixedProfile) :
    ∃ b : G.BehavioralProfile, ∀ j,
      ((G.behavioralOutcome b).iConvexComb fun z => G.tree.payoff z j) =
        G.toNormalForm.expectedPayoff μ j :=
  G.exists_behavioral_payoff_eq hG μ

end Kuhn

namespace HiddenCoin

-- Nature chooses a bit. The two decision nodes share the same information set.
-- Equal terminal payoffs must not collapse distinct histories.
abbrev info : InformationSets Unit where
  label _ := Unit
  action _ _ := Bool

noncomputable def guess (bit : Bool) : GameTree info :=
  .decision () () fun a => .terminal fun _ => if a = bit then 1 else 0

noncomputable def game (p : MixedStrategy Bool) : ExtensiveGame Unit where
  info := info
  tree := .chance p guess
  occurs _ _ := ⟨true, Or.inl rfl⟩

example (p : MixedStrategy Bool) (bit a : Bool) :
    ((game p).outcome (fun _ _ => true)).weights ⟨bit, a, PUnit.unit⟩ =
      if a then p.weights bit else 0 := by
  change ((GameTree.chance p guess).outcome (fun _ _ => true)).weights
    ⟨bit, a, PUnit.unit⟩ = _
  erw [GameTree.outcome_chance_weights]
  unfold guess
  erw [GameTree.outcome_decision_weights]
  cases a <;> simp
  erw [StdSimplex.weights_single, Finsupp.single_eq_same, mul_one]

-- The same information set can recur on one path. A lottery over complete
-- plans can never switch from false to true between the two visits.
noncomputable abbrev repeated : ExtensiveGame Unit where
  info := info
  tree := .decision () () guess
  occurs _ _ := Or.inl rfl

example (μ : repeated.MixedProfile) :
    (repeated.mixedOutcome μ).weights ⟨false, true, PUnit.unit⟩ = 0 := by
  have zero (s : repeated.Profile) :
      (repeated.outcome s).weights ⟨false, true, PUnit.unit⟩ = 0 := by
    change ((GameTree.decision (I := info) () () guess).outcome s).weights
      ⟨false, true, PUnit.unit⟩ = 0
    erw [GameTree.outcome_decision_weights]
    unfold guess
    erw [GameTree.outcome_decision_weights]
    cases (s () () : Bool) <;> simp
  erw [ExtensiveGame.mixedOutcome, weights_iConvexComb_apply]
  exact (congrArg (fun f : repeated.Profile → ℝ => (independentProduct μ).iConvexComb f)
    (funext zero)).trans (iConvexComb_const _ _)

-- Local randomization draws afresh at the second visit, so it can switch.
example : ¬ repeated.NoAbsentMindedness () := fun h => (h true).1 rfl (Or.inl rfl)

def switch : repeated.Leaf := ⟨false, true, PUnit.unit⟩

example : (repeated.behavioralOutcome fun _ _ => .barycenter).weights switch = 1 / 4 := by
  rw [ExtensiveGame.behavioralOutcome, GameTree.behavioralOutcome_weights, Fintype.prod_unique]
  change 1 * (info.localWeight () (fun _ => .barycenter) () () false *
    (info.localWeight () (fun _ => .barycenter) () () true * 1)) = _
  simp only [info.localWeight_self, StdSimplex.weights_barycenter_apply, Fintype.card_bool]
  norm_num

-- Nature's hidden bit is the only chance edge on a history.
example (p : MixedStrategy Bool) (bit a : Bool) :
    (game p).tree.chanceWeight ⟨bit, a, PUnit.unit⟩ = p.weights bit :=
  mul_one _

-- The player never moves twice on a history and has nothing to remember.
example (p : MixedStrategy Bool) : (game p).PerfectRecall () := by
  have key : ∀ e, (game p).tree.Experience () () [] e → e = [] := by
    rintro e ⟨bit, ⟨-, rfl⟩ | ⟨a, ha⟩⟩
    · rfl
    · exact ha.elim
  intro h e₁ e₂ h₁ h₂
  rw [key e₁ h₁, key e₂ h₂]

end HiddenCoin
